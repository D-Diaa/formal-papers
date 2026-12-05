module

public import PaperLib.Probability.RandomWalk.BoxConfinement

import PaperLib.Probability.RandomWalk.SymmetricLazyWalk

/-!
# Symmetric Box-Exit Random Walk Estimates and Simple Random Walk Exit-Law Coupling

This module develops three foundational box-exit estimates for lattice random walks on
`Fin d → ℤ` (`d ≥ 1`):

1. The class `IsSymmetricBoxStep d m μ` of probability measures supported on the `ℓ_∞`-sphere
   `{x | intLInfNorm x = m}` invariant under all coordinate sign-flips and coordinate permutations,
   with exact moment identities (`0` mean, `0` cross-covariance, uniform coordinate second moment
   `σ² ∈ [m² / d, m²]`) and positive/negative witnesses.
2. Stopped trajectory positions `stoppedPos B k ω` and the uniform quadratic mean exit-time bound
   `𝔼_u[τ] ≤ d ((n + m) / m)²` for additive walks with step law in `IsSymmetricBoxStep d m`,
   implying almost-sure finiteness of box exit times.
3. The uniform exponential-weight truncation estimate comparing `𝔼_u[φ^(τ ∧ T) f(X_{τ ∧ T})]` with
   `𝔼_u[f(X_τ)]` uniformly across scales with `n / m ≤ A` and all `IsSymmetricBoxStep d m` laws.
4. Exit-law oscillation decay for the simple symmetric lattice walk `latticeWalk d`: for fixed
   `ℓ ≥ 1` and `η > 0`, for all sufficiently large `L` and all bounded nonnegative observables `f`,
   `|𝔼_u[f(X_{τ_L})] - 𝔼_v[f(X_{τ_L})]| ≤ η M` uniformly over `u, v ∈ Λ_ℓ`, proved via an explicit
   reflection coupling on `ℕ → Fin d × Bool` and `SymmetricLazyWalk`.

## Main declarations

- `ProbabilityTheory.IsSymmetricBoxStep`, `ProbabilityTheory.isSymmetricBoxStep_def`,
  `ProbabilityTheory.isSymmetricBoxStep_iff`, `ProbabilityTheory.coordSecondMoment`,
  `ProbabilityTheory.integral_coord_eq_zero`, `ProbabilityTheory.integral_coord_mul_eq_zero`,
  `ProbabilityTheory.integral_coord_sq_eq_coordSecondMoment`,
  `ProbabilityTheory.div_le_coordSecondMoment`, `ProbabilityTheory.coordSecondMoment_le`,
  `ProbabilityTheory.isSymmetricBoxStep_latticeStepMeasure`,
  `ProbabilityTheory.not_isSymmetricBoxStep_dirac`:
  symmetric `ℓ_∞`-sphere step measures, moment identities/bounds, and positive/negative witnesses.
- `ProbabilityTheory.stoppedPos`, `ProbabilityTheory.stoppedPos_def`,
  `ProbabilityTheory.stoppedPos_zero`, `ProbabilityTheory.stoppedPos_eq_of_le`,
  `ProbabilityTheory.stoppedPos_eq_of_lt`, `ProbabilityTheory.stoppedPos_eq_of_le_boxExitTime`,
  `ProbabilityTheory.stoppedPos_succ_sub`, `ProbabilityTheory.measurable_stoppedPos`,
  `ProbabilityTheory.intLInfNorm_stoppedPos_le`:
  stopped trajectory position at `boxExitTime B ∧ k` and its pathwise norm bound.
- `ProbabilityTheory.mean_boxExitTime_le`, `ProbabilityTheory.ae_boxExitTime_lt_top`,
  `ProbabilityTheory.integral_toNat_boxExitTime_le`:
  uniform quadratic mean exit-time bound and almost-sure exit-time finiteness.
- `ProbabilityTheory.exists_truncation_exp_weight_bound`:
  uniform exponential-weight truncation estimate for symmetric box-step random walks.
- `ProbabilityTheory.exists_srw_boxExit_osc_le`:
  simple symmetric random walk exit-law oscillation decay across boxes `Λ_ℓ ⊂ Λ_L`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Combinatorics.Grid TauCeti.Probability PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### Symmetric Boundary-Supported Lattice Steps (`IsSymmetricBoxStep`) -/

section SymmetricBoxStep

/-- A probability measure `μ` on `Fin d → ℤ` is a **symmetric box step** of radius `m : ℕ` if it
is a probability measure supported on `{x | intLInfNorm x = m}` and invariant under every
coordinate sign-flip `flipCoords σ` and every coordinate permutation `π : Equiv.Perm (Fin d)`. -/
def IsSymmetricBoxStep (d m : ℕ) (μ : Measure (Fin d → ℤ)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ {x : Fin d → ℤ | intLInfNorm x ≠ m} = 0 ∧
    (∀ σ : Fin d → Bool, μ.map (flipCoords σ) = μ) ∧
    (∀ π : Equiv.Perm (Fin d), μ.map (fun x i ↦ x (π i)) = μ)

/-- Definitional expansion of `IsSymmetricBoxStep`. -/
theorem isSymmetricBoxStep_def (d m : ℕ) (μ : Measure (Fin d → ℤ)) :
    IsSymmetricBoxStep d m μ =
      (IsProbabilityMeasure μ ∧
        μ {x : Fin d → ℤ | intLInfNorm x ≠ m} = 0 ∧
        (∀ σ : Fin d → Bool, μ.map (flipCoords σ) = μ) ∧
        (∀ π : Equiv.Perm (Fin d), μ.map (fun x i ↦ x (π i)) = μ)) := (rfl)

@[simp, grind =]
theorem isSymmetricBoxStep_iff {d m : ℕ} {μ : Measure (Fin d → ℤ)} :
    IsSymmetricBoxStep d m μ ↔
      IsProbabilityMeasure μ ∧
        μ {x : Fin d → ℤ | intLInfNorm x ≠ m} = 0 ∧
        (∀ σ : Fin d → Bool, μ.map (flipCoords σ) = μ) ∧
        (∀ π : Equiv.Perm (Fin d), μ.map (fun x i ↦ x (π i)) = μ) := Iff.rfl

/-- Every symmetric box-step measure is a probability measure. -/
theorem IsSymmetricBoxStep.isProbabilityMeasure {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) : IsProbabilityMeasure μ := hμ.1

/-- A symmetric box-step measure assigns zero mass outside the `ℓ_∞`-sphere of radius `m`. -/
theorem IsSymmetricBoxStep.measure_intLInfNorm_ne {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) : μ {x : Fin d → ℤ | intLInfNorm x ≠ m} = 0 := hμ.2.1

/-- Under a symmetric box-step measure of radius `m`, almost every increment has `ℓ_∞` norm `m`. -/
theorem IsSymmetricBoxStep.ae_intLInfNorm_eq {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) : ∀ᵐ x ∂μ, intLInfNorm x = m := ae_iff.mpr hμ.2.1

/-- Coordinate sign-flip invariance of a symmetric box-step measure. -/
theorem IsSymmetricBoxStep.map_flipCoords {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (σ : Fin d → Bool) : μ.map (flipCoords σ) = μ := hμ.2.2.1 σ

/-- Coordinate permutation invariance of a symmetric box-step measure. -/
theorem IsSymmetricBoxStep.map_perm {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (π : Equiv.Perm (Fin d)) :
    μ.map (fun x i ↦ x (π i)) = μ := hμ.2.2.2 π

private lemma real_abs_coord_le {d r : ℕ} {x : Fin d → ℤ} (hx : intLInfNorm x ≤ r) (i : Fin d) :
    |(x i : ℝ)| ≤ (r : ℝ) := by
  have hnat : (x i).natAbs ≤ r := (natAbs_le_intLInfNorm x i).trans hx
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact_mod_cast hnat

/-- Coordinate projections are integrable under any symmetric box-step measure. -/
theorem IsSymmetricBoxStep.integrable_coord {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (i : Fin d) :
    Integrable (fun x : Fin d → ℤ ↦ (x i : ℝ)) μ := by
  have := hμ.isProbabilityMeasure
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (m : ℝ) ?_
  filter_upwards [hμ.ae_intLInfNorm_eq] with x hx
  simpa [Real.norm_eq_abs] using real_abs_coord_le hx.le i

/-- Pairwise coordinate products are integrable under any symmetric box-step measure. -/
theorem IsSymmetricBoxStep.integrable_coord_mul {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (i j : Fin d) :
    Integrable (fun x : Fin d → ℤ ↦ (x i : ℝ) * (x j : ℝ)) μ := by
  have := hμ.isProbabilityMeasure
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ((m : ℝ) ^ 2) ?_
  filter_upwards [hμ.ae_intLInfNorm_eq] with x hx
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul (real_abs_coord_le hx.le i) (real_abs_coord_le hx.le j)
    (abs_nonneg _) (Nat.cast_nonneg m)

/-- Squared coordinate projections are integrable under any symmetric box-step measure. -/
theorem IsSymmetricBoxStep.integrable_coord_sq {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (i : Fin d) :
    Integrable (fun x : Fin d → ℤ ↦ (x i : ℝ) ^ 2) μ := by
  simpa only [sq] using hμ.integrable_coord_mul i i

/-- Every coordinate projection has zero mean under a symmetric box-step measure. -/
theorem integral_coord_eq_zero {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (i : Fin d) : ∫ x, (x i : ℝ) ∂μ = 0 := by
  have hneg : ∫ x, (x i : ℝ) ∂μ = -(∫ x, (x i : ℝ) ∂μ) :=
    calc ∫ x, (x i : ℝ) ∂μ
        = ∫ x, (x i : ℝ) ∂(μ.map (flipCoords (fun _ ↦ true))) := by rw [hμ.map_flipCoords]
      _ = ∫ x, ((flipCoords (fun _ ↦ true) x i : ℤ) : ℝ) ∂μ :=
          integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable
      _ = ∫ x, -(x i : ℝ) ∂μ := by simp [flipCoords_apply]
      _ = -(∫ x, (x i : ℝ) ∂μ) := integral_neg _
  linarith

/-- Distinct coordinate projections are uncorrelated under a symmetric box-step measure. -/
theorem integral_coord_mul_eq_zero {d m : ℕ} {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) {i j : Fin d} (hij : i ≠ j) :
    ∫ x, (x i : ℝ) * (x j : ℝ) ∂μ = 0 := by
  classical
  let σ : Fin d → Bool := fun k ↦ decide (k = i)
  have hneg : ∫ x, (x i : ℝ) * (x j : ℝ) ∂μ = -(∫ x, (x i : ℝ) * (x j : ℝ) ∂μ) :=
    calc ∫ x, (x i : ℝ) * (x j : ℝ) ∂μ
        = ∫ x, (x i : ℝ) * (x j : ℝ) ∂(μ.map (flipCoords σ)) := by rw [hμ.map_flipCoords]
      _ = ∫ x, ((flipCoords σ x i : ℤ) : ℝ) * ((flipCoords σ x j : ℤ) : ℝ) ∂μ :=
          integral_map Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aestronglyMeasurable
      _ = ∫ x, -((x i : ℝ) * (x j : ℝ)) ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp [σ, flipCoords_apply, hij.symm])
      _ = -(∫ x, (x i : ℝ) * (x j : ℝ) ∂μ) := integral_neg _
  linarith

/-- Coordinate second moment `∫ x, (x 0 : ℝ) ^ 2 ∂μ` of a step measure on `Fin d → ℤ` for
`d ≥ 1` (`[NeZero d]`). -/
def coordSecondMoment {d : ℕ} [NeZero d] (μ : Measure (Fin d → ℤ)) : ℝ :=
  ∫ x, (x 0 : ℝ) ^ 2 ∂μ

/-- Definitional expansion of `coordSecondMoment`. -/
theorem coordSecondMoment_def {d : ℕ} [NeZero d] (μ : Measure (Fin d → ℤ)) :
    coordSecondMoment μ = ∫ x, (x 0 : ℝ) ^ 2 ∂μ := (rfl)

/-- Under a symmetric box-step measure, every coordinate has second moment `coordSecondMoment μ`. -/
theorem integral_coord_sq_eq_coordSecondMoment {d m : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) (i : Fin d) :
    ∫ x, (x i : ℝ) ^ 2 ∂μ = coordSecondMoment μ := by
  classical
  have hmap := integral_map (μ := μ) (φ := fun (x : Fin d → ℤ) k ↦ x (Equiv.swap (0 : Fin d) i k))
    (f := fun x : Fin d → ℤ ↦ (x 0 : ℝ) ^ 2)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  rw [hμ.map_perm] at hmap
  simpa [coordSecondMoment_def] using hmap.symm

/-- Uniform lower bound `m² / d ≤ coordSecondMoment μ` for any symmetric box-step measure of
radius `m` in dimension `d ≥ 1`. -/
theorem div_le_coordSecondMoment {d m : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) : (m : ℝ) ^ 2 / (d : ℝ) ≤ coordSecondMoment μ := by
  have := hμ.isProbabilityMeasure
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hae : ∀ᵐ x ∂μ, (m : ℝ) ^ 2 ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 := by
    filter_upwards [hμ.ae_intLInfNorm_eq] with x hx
    obtain ⟨j, hj⟩ := exists_natAbs_eq_intLInfNorm (Nat.pos_of_ne_zero (NeZero.ne d)) x
    have hjm : (x j : ℝ) ^ 2 = (m : ℝ) ^ 2 := by
      have habs : |(x j : ℝ)| = (m : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, hj, hx, Int.cast_natCast]
      rw [← sq_abs (x j : ℝ), habs]
    exact hjm.symm.le.trans (Finset.single_le_sum (f := fun i : Fin d ↦ (x i : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  have hsum : (m : ℝ) ^ 2 ≤ (d : ℝ) * coordSecondMoment μ :=
    calc (m : ℝ) ^ 2 = ∫ _, (m : ℝ) ^ 2 ∂μ := by simp
      _ ≤ ∫ x, ∑ i : Fin d, (x i : ℝ) ^ 2 ∂μ :=
          integral_mono_ae (integrable_const _)
            (integrable_finsetSum Finset.univ fun i _ ↦ hμ.integrable_coord_sq i) hae
      _ = ∑ i : Fin d, ∫ x, (x i : ℝ) ^ 2 ∂μ :=
          integral_finsetSum Finset.univ fun i _ ↦ hμ.integrable_coord_sq i
      _ = (d : ℝ) * coordSecondMoment μ := by simp [integral_coord_sq_eq_coordSecondMoment hμ]
  exact (div_le_iff₀ hd_pos).mpr (by linarith)

/-- Uniform upper bound `coordSecondMoment μ ≤ m²` for any symmetric box-step measure of radius
`m` in dimension `d ≥ 1`. -/
theorem coordSecondMoment_le {d m : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    (hμ : IsSymmetricBoxStep d m μ) : coordSecondMoment μ ≤ (m : ℝ) ^ 2 := by
  have := hμ.isProbabilityMeasure
  rw [coordSecondMoment_def]
  calc ∫ x, (x 0 : ℝ) ^ 2 ∂μ
      ≤ ∫ _, (m : ℝ) ^ 2 ∂μ :=
        integral_mono_ae (hμ.integrable_coord_sq 0) (integrable_const _) (by
          filter_upwards [hμ.ae_intLInfNorm_eq] with x hx
          rw [← sq_abs (x 0 : ℝ)]
          exact pow_le_pow_left₀ (abs_nonneg _) (real_abs_coord_le hx.le 0) 2)
    _ = (m : ℝ) ^ 2 := by simp

private lemma uniformOn_map_equiv {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (e : α ≃ α) :
    (uniformOn (Set.univ : Set α)).map e = uniformOn (Set.univ : Set α) := by
  have := Fintype.ofFinite α
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, uniformOn_univ, uniformOn_univ,
    Measure.count_apply (hs.preimage Measurable.of_discrete), Measure.count_apply hs]
  congr 1; rw [← e.image_symm_eq_preimage, e.symm.injective.encard_image]

private lemma intLInfNorm_latticeSignedBasis (d : ℕ) (p : Fin d × Bool) :
    intLInfNorm (latticeSignedBasis d p) = 1 := by
  rcases p with ⟨i, b⟩
  refine le_antisymm (intLInfNorm_le_iff.mpr fun j ↦ ?_) ?_
  · by_cases hj : j = i
    · subst hj; cases b <;> simp [latticeSignedBasis_apply]
    · simp [latticeSignedBasis_apply, hj]
  · have h := natAbs_le_intLInfNorm (latticeSignedBasis d (i, b)) i
    cases b <;> simpa [latticeSignedBasis_apply] using h

/-- Positive witness: `latticeStepMeasure d` is a symmetric box step of radius `1` for `d ≥ 1`. -/
theorem isSymmetricBoxStep_latticeStepMeasure (d : ℕ) [NeZero d] :
    IsSymmetricBoxStep d 1 (latticeStepMeasure d) := by
  have hmap_of_equiv (f : (Fin d → ℤ) → (Fin d → ℤ)) (e : (Fin d × Bool) ≃ (Fin d × Bool))
      (hc : f ∘ latticeSignedBasis d = latticeSignedBasis d ∘ e) :
      (latticeStepMeasure d).map f = latticeStepMeasure d := by
    rw [latticeStepMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete, hc,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, uniformOn_map_equiv e]
  refine ⟨inferInstance, ?_, fun σ ↦ ?_, fun π ↦ ?_⟩
  · rw [latticeStepMeasure_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show latticeSignedBasis d ⁻¹' {x : Fin d → ℤ | intLInfNorm x ≠ 1} = ∅ by
        ext p; simp [intLInfNorm_latticeSignedBasis], measure_empty]
  · let e : (Fin d × Bool) ≃ (Fin d × Bool) :=
      { toFun := fun p ↦ (p.1, xor (σ p.1) p.2), invFun := fun p ↦ (p.1, xor (σ p.1) p.2)
        left_inv := fun ⟨i, b⟩ ↦ by ext <;> [rfl; (cases h : σ i <;> cases b <;> simp [h])]
        right_inv := fun ⟨i, b⟩ ↦ by ext <;> [rfl; (cases h : σ i <;> cases b <;> simp [h])] }
    refine hmap_of_equiv (flipCoords σ) e ?_
    ext ⟨i, b⟩ j; simp only [Function.comp_apply, flipCoords_apply, latticeSignedBasis_apply, e]
    by_cases hj : j = i
    · subst hj; cases h : σ j <;> cases b <;> simp [h]
    · cases σ j <;> simp [hj]
  · refine hmap_of_equiv (fun x i ↦ x (π i))
      { toFun := fun p ↦ (π.symm p.1, p.2), invFun := fun p ↦ (π p.1, p.2)
        left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp } ?_
    ext ⟨i, b⟩ j; simp only [Function.comp_apply, latticeSignedBasis_apply, Equiv.coe_fn_mk]
    by_cases hj : j = π.symm i
    · simp [hj]
    · simp [hj, mt (Equiv.eq_symm_apply π).mpr hj]

/-- Negative witness: for `d ≥ 1` and `m ≥ 1`, the Dirac mass at `m e_0` fails
`IsSymmetricBoxStep d m`. -/
theorem not_isSymmetricBoxStep_dirac {d m : ℕ} [NeZero d] (hm : 1 ≤ m) :
    ¬ IsSymmetricBoxStep d m (Measure.dirac (Pi.single (0 : Fin d) (m : ℤ))) := by
  intro h
  have h0 := integral_coord_eq_zero h 0
  rw [integral_dirac] at h0
  simp only [Pi.single_eq_same, Int.cast_natCast] at h0
  linarith [Nat.cast_pos (α := ℝ).mpr (by omega : 0 < m)]

end SymmetricBoxStep

/-! ### Stopped Trajectory Positions (`stoppedPos`) -/

section StoppedPos
/-- Position of trajectory `ω : ℕ → V` stopped upon first exit from `B : Set V`, evaluated at
time `k : ℕ`, defined as `ω (min (boxExitTime B ω) (k : ℕ∞)).toNat`. -/
def stoppedPos {V : Type*} (B : Set V) (k : ℕ) (ω : ℕ → V) : V :=
  ω (min (boxExitTime B ω) (k : ℕ∞)).toNat

/-- Definitional expansion of `stoppedPos`. -/
theorem stoppedPos_def {V : Type*} (B : Set V) (k : ℕ) (ω : ℕ → V) :
    stoppedPos B k ω = ω (min (boxExitTime B ω) (k : ℕ∞)).toNat := (rfl)

/-- At time `0`, `stoppedPos B 0 ω` equals the initial position `ω 0`. -/
@[simp, grind =]
theorem stoppedPos_zero {V : Type*} (B : Set V) (ω : ℕ → V) :
    stoppedPos B 0 ω = ω 0 := by simp [stoppedPos_def]

/-- Once `boxExitTime B ω ≤ k`, `stoppedPos B k ω` stays frozen at `ω (boxExitTime B ω).toNat`. -/
theorem stoppedPos_eq_of_le {V : Type*} (B : Set V) {k : ℕ} {ω : ℕ → V}
    (h : boxExitTime B ω ≤ (k : ℕ∞)) : stoppedPos B k ω = ω (boxExitTime B ω).toNat := by
  rw [stoppedPos_def, min_eq_left h]

/-- Before exit (`k ≤ boxExitTime B ω`), `stoppedPos B k ω` equals `ω k`. -/
theorem stoppedPos_eq_of_le_boxExitTime {V : Type*} (B : Set V) {k : ℕ} {ω : ℕ → V}
    (h : (k : ℕ∞) ≤ boxExitTime B ω) : stoppedPos B k ω = ω k := by
  rw [stoppedPos_def, min_eq_right h, ENat.toNat_natCast]

/-- Strictly before exit (`k < boxExitTime B ω`), `stoppedPos B k ω` equals `ω k`. -/
theorem stoppedPos_eq_of_lt {V : Type*} (B : Set V) {k : ℕ} {ω : ℕ → V}
    (h : (k : ℕ∞) < boxExitTime B ω) : stoppedPos B k ω = ω k :=
  stoppedPos_eq_of_le_boxExitTime B h.le

/-- One-step increment of `stoppedPos` in an additive group: equals `ω (k + 1) - ω k` when
`k < boxExitTime B ω` and `0` otherwise. -/
theorem stoppedPos_succ_sub {V : Type*} [AddGroup V] (B : Set V) (k : ℕ) (ω : ℕ → V) :
    stoppedPos B (k + 1) ω - stoppedPos B k ω =
      @ite _ ((k : ℕ∞) < boxExitTime B ω) (Classical.propDecidable _) (ω (k + 1) - ω k) 0 := by
  by_cases h : (k : ℕ∞) < boxExitTime B ω
  · have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ boxExitTime B ω :=
      (le_boxExitTime_iff B ω (k + 1)).mpr fun j hj ↦
        (lt_boxExitTime_iff B ω k).mp h j (Nat.lt_succ_iff.mp hj)
    rw [ite_eq_left h, stoppedPos_eq_of_le_boxExitTime B hsucc, stoppedPos_eq_of_lt B h]
  · have hle : boxExitTime B ω ≤ (k : ℕ∞) := le_of_not_gt h
    rw [ite_eq_right h, stoppedPos_eq_of_le B (hle.trans (by exact_mod_cast Nat.le_succ k)),
      stoppedPos_eq_of_le B hle, sub_self]

private lemma measurable_min_boxExitTime_toNat {V : Type*} [MeasurableSpace V] {B : Set V}
    (hB : MeasurableSet B) (k : ℕ) :
    Measurable fun ω : ℕ → V ↦ (min (boxExitTime B ω) (k : ℕ∞)).toNat :=
  (measurable_of_countable fun t : ℕ∞ ↦ (min t (k : ℕ∞)).toNat).comp (measurable_boxExitTime hB)

/-- Measurability of `stoppedPos B k` for any measurable set `B` on a discrete measurable space. -/
theorem measurable_stoppedPos {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V]
    {B : Set V} (hB : MeasurableSet B) (k : ℕ) : Measurable (stoppedPos B k) := by
  intro s _
  rw [show stoppedPos B k ⁻¹' s =
      ⋃ j : ℕ, ((fun ω : ℕ → V ↦ (min (boxExitTime B ω) (k : ℕ∞)).toNat) ⁻¹' {j} ∩
        ((fun ω : ℕ → V ↦ ω j) ⁻¹' s)) by ext ω; simp [stoppedPos_def]]
  exact MeasurableSet.iUnion fun j ↦
    ((measurableSet_singleton j).preimage (measurable_min_boxExitTime_toNat hB k)).inter
      (MeasurableSet.of_discrete.preimage (measurable_pi_apply j))

/-- Pathwise `ℓ_∞`-norm bound for `stoppedPos`: if `intLInfNorm (ω 0) ≤ n` and every step before
time `k` has `ℓ_∞` norm at most `m`, then `intLInfNorm (stoppedPos {x | intLInfNorm x ≤ n} k ω) ≤
n + m`. -/
theorem intLInfNorm_stoppedPos_le {d n m : ℕ} (k : ℕ) {ω : ℕ → (Fin d → ℤ)}
    (h0 : intLInfNorm (ω 0) ≤ n) (hstep : ∀ j < k, intLInfNorm (ω (j + 1) - ω j) ≤ m) :
    intLInfNorm (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} k ω) ≤ n + m := by
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  change intLInfNorm (ω (min (boxExitTime B ω) (k : ℕ∞)).toNat) ≤ n + m
  set t : ℕ := (min (boxExitTime B ω) (k : ℕ∞)).toNat
  have hne : min (boxExitTime B ω) (k : ℕ∞) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top k))
  have ht_coe : (t : ℕ∞) = min (boxExitTime B ω) (k : ℕ∞) := ENat.natCast_toNat hne
  have ht_le_k : t ≤ k := ENat.toNat_le_of_le_natCast (min_le_right _ _)
  cases ht : t with
  | zero => exact h0.trans (Nat.le_add_right n m)
  | succ j =>
    have hj_lt_tau : (j : ℕ∞) < boxExitTime B ω :=
      lt_of_lt_of_le (by rw [ht]; exact_mod_cast Nat.lt_succ_self j) (ht_coe ▸ min_le_left _ _)
    have hj_in : intLInfNorm (ω j) ≤ n := (lt_boxExitTime_iff B ω j).mp hj_lt_tau j le_rfl
    rw [show ω (j + 1) = ω j + (ω (j + 1) - ω j) by abel]
    exact (intLInfNorm_add_le _ _).trans (Nat.add_le_add hj_in (hstep j (by omega)))

end StoppedPos

/-! ### Uniform Quadratic Mean Exit Time Bound -/

section MeanExitTime
private lemma ae_step_intLInfNorm_eq {d m : ℕ} {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ]
    (hμ : IsSymmetricBoxStep d m μ) (u : Fin d → ℤ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      ∀ k : ℕ, intLInfNorm (ω (k + 1) - ω k) = m := by
  let κ := Measure.additiveWalk μ
  rw [ae_all_iff]; intro k; rw [ae_iff]
  have hmp : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (ω k, ω (k + 1)) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  let S : Set ((Fin d → ℤ) × (Fin d → ℤ)) := {p | intLInfNorm (p.2 - p.1) ≠ m}
  change markovChainLaw (Measure.dirac u) κ ((fun ω ↦ (ω k, ω (k + 1))) ⁻¹' S) = 0
  rw [← Measure.map_apply hmp MeasurableSet.of_discrete,
    markovChainLaw_map_pair_succ (Measure.dirac u) κ k,
    Measure.compProd_apply MeasurableSet.of_discrete]
  refine (lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left MeasurableSet.of_discrete)).mpr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  change (Measure.additiveWalk μ x) (Prod.mk x ⁻¹' S) = 0
  rw [Measure.additiveWalk_apply' μ x MeasurableSet.of_discrete,
    show (fun z : Fin d → ℤ ↦ x + z) ⁻¹' (Prod.mk x ⁻¹' S) = {z | intLInfNorm z ≠ m} by
      ext z; simp [S]]
  exact hμ.measure_intLInfNorm_ne

private lemma intLInfNorm_exit_le_of_step {d n m : ℕ} {ω : ℕ → (Fin d → ℤ)}
    (h0 : intLInfNorm (ω 0) ≤ n + m)
    (hstep : ∀ k : ℕ, intLInfNorm (ω (k + 1) - ω k) ≤ m) :
    intLInfNorm (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω).toNat) ≤ n + m := by
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  cases hτ : boxExitTime B ω with
  | top => simpa [ENat.toNat_top] using h0
  | coe t =>
    simp only [ENat.toNat_natCast]
    cases t with
    | zero => exact h0
    | succ j =>
      have hj_lt : (j : ℕ∞) < boxExitTime B ω := by rw [hτ]; exact_mod_cast Nat.lt_succ_self j
      have hj_in : intLInfNorm (ω j) ≤ n := (lt_boxExitTime_iff B ω j).mp hj_lt j le_rfl
      rw [show ω (j + 1) = ω j + (ω (j + 1) - ω j) by abel]
      exact (intLInfNorm_add_le _ _).trans (Nat.add_le_add hj_in (hstep j))

private lemma ae_intLInfNorm_exit_le {d m n : ℕ} {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ]
    (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ n + m) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      intLInfNorm (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω).toNat) ≤ n + m := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (Measure.additiveWalk μ) u,
    ae_step_intLInfNorm_eq hμ u] with ω h0 hstep
  exact intLInfNorm_exit_le_of_step (h0 ▸ hu) fun k ↦ (hstep k).le

private lemma measurable_eval_boxExitTime_toNat {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] {B : Set V} (hB : MeasurableSet B) :
    Measurable fun ω : ℕ → V ↦ ω (boxExitTime B ω).toNat := by
  have ht : Measurable fun ω : ℕ → V ↦ (boxExitTime B ω).toNat :=
    (measurable_of_countable ENat.toNat).comp (measurable_boxExitTime hB)
  intro s _
  rw [show (fun ω : ℕ → V ↦ ω (boxExitTime B ω).toNat) ⁻¹' s =
      ⋃ k : ℕ, ((fun ω : ℕ → V ↦ (boxExitTime B ω).toNat) ⁻¹' {k} ∩
        ((fun ω : ℕ → V ↦ ω k) ⁻¹' s)) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦
    ((measurableSet_singleton k).preimage ht).inter
      (MeasurableSet.of_discrete.preimage (measurable_pi_apply k))

private lemma measurableSet_lt_boxExitTime {V : Type*} [MeasurableSpace V] {B : Set V}
    (hB : MeasurableSet B) (k : ℕ) :
    MeasurableSet {ω : ℕ → V | (k : ℕ∞) < boxExitTime B ω} := by
  rw [show {ω : ℕ → V | (k : ℕ∞) < boxExitTime B ω} =
      {ω : ℕ → V | ((k + 1 : ℕ) : ℕ∞) ≤ boxExitTime B ω} by
    ext ω; simp only [Set.mem_ofPred_eq, lt_boxExitTime_iff, le_boxExitTime_iff]
    exact ⟨fun h j hj ↦ h j (Nat.lt_succ_iff.mp hj), fun h j hj ↦ h j (Nat.lt_succ_of_le hj)⟩]
  exact measurableSet_le_boxExitTime hB (k + 1)

private lemma enat_toENNReal_eq_tsum (t : ℕ∞) :
    t.toENNReal = ∑' k : ℕ, if (k : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  cases t with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ↓reduceIte]
    symm; rw [ENNReal.tsum_eq_iSup_nat]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    refine le_antisymm le_top (le_iSup_iff.mpr fun b hb ↦ ?_)
    by_cases htop : b = ⊤
    · simp [htop]
    · exfalso; obtain ⟨N, hN⟩ := exists_nat_gt b.toReal
      linarith [show (N : ℝ) ≤ b.toReal by simpa using ENNReal.toReal_mono htop (hb N)]
  | coe r =>
    simp only [ENat.toENNReal_coe, Nat.cast_lt]
    rw [tsum_eq_sum (s := Finset.range r) fun k hk ↦ by rw [Finset.mem_range] at hk; simp [hk],
      Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.mp hk)]; simp

private lemma ae_stoppedPos_coord_sq_le {d m n : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ n) (j : ℕ) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} j ω 0 : ℝ) ^ 2 ≤
        ((n : ℝ) + (m : ℝ)) ^ 2 := by
  filter_upwards [markovChainLaw_dirac_ae_apply_zero (Measure.additiveWalk μ) u,
    ae_step_intLInfNorm_eq hμ u] with ω h0 hstep
  have hnorm := intLInfNorm_stoppedPos_le j (h0 ▸ hu) fun r _ ↦ (hstep r).le
  have habs : |(stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} j ω 0 : ℝ)| ≤ (n : ℝ) + (m : ℝ) := by
    simpa [Nat.cast_add] using real_abs_coord_le hnorm 0
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2

private lemma integrable_stoppedPos_coord_sq {d m n : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ n) (j : ℕ) :
    Integrable (fun ω : ℕ → (Fin d → ℤ) ↦
        (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} j ω 0 : ℝ) ^ 2)
      (markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) :=
  Integrable.of_bound
    ((Measurable.of_discrete (f := fun x : Fin d → ℤ ↦ (x 0 : ℝ) ^ 2)).comp
      (measurable_stoppedPos MeasurableSet.of_discrete j)).aestronglyMeasurable
    (((n : ℝ) + (m : ℝ)) ^ 2)
    ((ae_stoppedPos_coord_sq_le hμ hu j).mono fun _ h ↦ by
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])

private lemma integral_stoppedPos_sq_step {d m n : ℕ} [NeZero d] {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ n) (k : ℕ) :
    ∫ ω, (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} (k + 1) ω 0 : ℝ) ^ 2
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) -
      ∫ ω, (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} k ω 0 : ℝ) ^ 2
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) =
      coordSecondMoment μ *
        (markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)).real
          {ω | (k : ℕ∞) < boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω} := by
  classical
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  let κ := Measure.additiveWalk μ
  let P := markovChainLaw (Measure.dirac u) κ
  change ∫ ω, (stoppedPos B (k + 1) ω 0 : ℝ) ^ 2 ∂P - ∫ ω, (stoppedPos B k ω 0 : ℝ) ^ 2 ∂P =
    coordSecondMoment μ * P.real {ω | (k : ℕ∞) < boxExitTime B ω}
  rw [← integral_sub (integrable_stoppedPos_coord_sq hμ hu (k + 1))
    (integrable_stoppedPos_coord_sq hμ hu k)]
  let stay : (Fin (k + 1) → Fin d → ℤ) → Prop := fun w ↦ ∀ j : Fin (k + 1), w j ∈ B
  let g : (Fin (k + 1) → Fin d → ℤ) × (Fin d → ℤ) → ℝ :=
    fun p ↦ if stay p.1 then (p.2 0 : ℝ) ^ 2 - (p.1 (Fin.last k) 0 : ℝ) ^ 2 else 0
  let πk : (ℕ → Fin d → ℤ) → (Fin (k + 1) → Fin d → ℤ) := fun ω j ↦ ω j.1
  have hπk : Measurable πk := by fun_prop
  have hpm : Measurable fun ω : ℕ → (Fin d → ℤ) ↦ (πk ω, ω (k + 1)) :=
    hπk.prodMk (measurable_pi_apply (k + 1))
  have hdiff_eq (ω : ℕ → (Fin d → ℤ)) :
      (stoppedPos B (k + 1) ω 0 : ℝ) ^ 2 - (stoppedPos B k ω 0 : ℝ) ^ 2 = g (πk ω, ω (k + 1)) := by
    have hstay_iff : stay (πk ω) ↔ (k : ℕ∞) < boxExitTime B ω := by
      rw [lt_boxExitTime_iff]
      exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩
    dsimp only [g]
    by_cases h : (k : ℕ∞) < boxExitTime B ω
    · have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ boxExitTime B ω :=
        (le_boxExitTime_iff B ω (k + 1)).mpr fun j hj ↦
          (lt_boxExitTime_iff B ω k).mp h j (Nat.lt_succ_iff.mp hj)
      rw [ite_eq_left (hstay_iff.mpr h), stoppedPos_eq_of_le_boxExitTime B hsucc,
        stoppedPos_eq_of_lt B h]; simp [πk]
    · have hle : boxExitTime B ω ≤ (k : ℕ∞) := le_of_not_gt h
      rw [ite_eq_right (mt hstay_iff.mp h),
        stoppedPos_eq_of_le B (hle.trans (by exact_mod_cast Nat.le_succ k)),
        stoppedPos_eq_of_le B hle, sub_self]
  have hstep_int (x : Fin d → ℤ) :
      ∫ y, ((y 0 : ℝ) ^ 2 - (x 0 : ℝ) ^ 2) ∂(κ x) = coordSecondMoment μ := by
    rw [Measure.additiveWalk_apply,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
      show (fun z : Fin d → ℤ ↦ (((x + z) 0 : ℤ) : ℝ) ^ 2 - (x 0 : ℝ) ^ 2) =
        fun z ↦ 2 * (x 0 : ℝ) * (z 0 : ℝ) + (z 0 : ℝ) ^ 2 by
          funext z; simp only [Pi.add_apply, Int.cast_add]; ring,
      integral_add ((hμ.integrable_coord 0).const_mul _) (hμ.integrable_coord_sq 0),
      integral_const_mul, integral_coord_eq_zero hμ 0, mul_zero, zero_add, coordSecondMoment_def]
  let ηk : Kernel (Fin (k + 1) → Fin d → ℤ) (Fin d → ℤ) :=
    κ.comap (fun w : Fin (k + 1) → Fin d → ℤ ↦ w (Fin.last k)) (measurable_pi_apply _)
  have hint_cp : Integrable g ((P.map πk) ⊗ₘ ηk) := by
    rw [← markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac u) κ k]
    exact (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hpm.aemeasurable).mpr
      (((integrable_stoppedPos_coord_sq hμ hu (k + 1)).sub
        (integrable_stoppedPos_coord_sq hμ hu k)).congr (Filter.Eventually.of_forall hdiff_eq))
  calc ∫ ω, ((stoppedPos B (k + 1) ω 0 : ℝ) ^ 2 - (stoppedPos B k ω 0 : ℝ) ^ 2) ∂P
      = ∫ ω, g (πk ω, ω (k + 1)) ∂P := by simp_rw [hdiff_eq]
    _ = ∫ p, g p ∂(P.map fun ω ↦ (πk ω, ω (k + 1))) :=
        (integral_map hpm.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂((P.map πk) ⊗ₘ ηk) := by
        rw [markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac u) κ k]
    _ = ∫ w, ∫ y, g (w, y) ∂(ηk w) ∂(P.map πk) := Measure.integral_compProd hint_cp
    _ = ∫ w, ({w : Fin (k + 1) → Fin d → ℤ | stay w}).indicator
          (fun _ ↦ coordSecondMoment μ) w ∂(P.map πk) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
          simp only [ηk, Kernel.comap_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          by_cases hw : stay w
          · simp only [g, ite_eq_left hw]; exact hstep_int (w (Fin.last k))
          · simp [g, hw])
    _ = coordSecondMoment μ * (P.map πk).real {w | stay w} := by
        rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm]
    _ = coordSecondMoment μ * P.real {ω | (k : ℕ∞) < boxExitTime B ω} := by
        congr 1
        rw [measureReal_def, measureReal_def, Measure.map_apply hπk MeasurableSet.of_discrete]
        congr 2; ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, lt_boxExitTime_iff, stay, πk]
        exact ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩

/-- **Uniform quadratic mean exit-time bound**: for a symmetric box-step measure `μ` of radius
`m ≥ 1` in dimension `d ≥ 1` and any starting vertex `u` in the closed `ℓ_∞`-box of radius `n`,
the expected exit time from `{x | intLInfNorm x ≤ n}` is at most `d * ((n + m) / m) ^ 2`. -/
theorem mean_boxExitTime_le {d m n : ℕ} [NeZero d] (hm : 1 ≤ m) {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ n) :
    ∫⁻ ω, (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω).toENNReal
      ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) ≤
      ENNReal.ofReal ((d : ℝ) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2) := by
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  let κ := Measure.additiveWalk μ
  let P := markovChainLaw (Measure.dirac u) κ
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hσ_lb : (m : ℝ) ^ 2 / (d : ℝ) ≤ coordSecondMoment μ := div_le_coordSecondMoment hμ
  have hσ_pos : 0 < coordSecondMoment μ := lt_of_lt_of_le (by positivity) hσ_lb
  have hfin_sum (N : ℕ) :
      ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime B ω} ≤
        (d : ℝ) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 := by
    have htele : coordSecondMoment μ *
        ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime B ω} =
        ∫ ω, (stoppedPos B N ω 0 : ℝ) ^ 2 ∂P - ∫ ω, (stoppedPos B 0 ω 0 : ℝ) ^ 2 ∂P := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ ↦ (integral_stoppedPos_sq_step hμ hu k).symm]
      exact Finset.sum_range_sub (fun k ↦ ∫ ω, (stoppedPos B k ω 0 : ℝ) ^ 2 ∂P) N
    have hN_le : ∫ ω, (stoppedPos B N ω 0 : ℝ) ^ 2 ∂P ≤ ((n : ℝ) + (m : ℝ)) ^ 2 :=
      (integral_mono_ae (integrable_stoppedPos_coord_sq hμ hu N) (integrable_const _)
        (ae_stoppedPos_coord_sq_le hμ hu N)).trans_eq (by rw [integral_const]; simp [Measure.real])
    have h0_nn : 0 ≤ ∫ ω, (stoppedPos B 0 ω 0 : ℝ) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    calc ∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime B ω}
        ≤ ((n : ℝ) + (m : ℝ)) ^ 2 / coordSecondMoment μ := (le_div_iff₀ hσ_pos).mpr (by linarith)
      _ ≤ ((n : ℝ) + (m : ℝ)) ^ 2 / ((m : ℝ) ^ 2 / (d : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hσ_lb
      _ = (d : ℝ) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 := by field_simp
  have hmeas_lt (k : ℕ) : MeasurableSet {ω : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B ω} :=
    measurableSet_lt_boxExitTime MeasurableSet.of_discrete k
  have hlint : ∫⁻ ω, (boxExitTime B ω).toENNReal ∂P =
      ∑' k : ℕ, P {ω | (k : ℕ∞) < boxExitTime B ω} := by
    rw [show (fun ω : ℕ → (Fin d → ℤ) ↦ (boxExitTime B ω).toENNReal) =
        fun ω ↦ ∑' k : ℕ, ({ω' : ℕ → (Fin d → ℤ) | (k : ℕ∞) < boxExitTime B ω'}).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) ω by
      funext ω; rw [enat_toENNReal_eq_tsum]; exact tsum_congr fun k ↦ by
        by_cases hk : (k : ℕ∞) < boxExitTime B ω
        · rw [ite_eq_left hk, Set.indicator_of_mem hk]
        · rw [ite_eq_right hk, Set.indicator_of_notMem hk],
      lintegral_tsum fun k ↦ (measurable_const.indicator (hmeas_lt k)).aemeasurable]
    exact tsum_congr fun k ↦ lintegral_indicator_one (hmeas_lt k)
  rw [hlint, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  rw [show ∑ k ∈ Finset.range N, P {ω | (k : ℕ∞) < boxExitTime B ω} =
      ENNReal.ofReal (∑ k ∈ Finset.range N, P.real {ω | (k : ℕ∞) < boxExitTime B ω}) by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ measureReal_nonneg]
        exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm]
  exact ENNReal.ofReal_le_ofReal (hfin_sum N)

/-- Almost-sure finiteness of the box exit time for any symmetric box-step walk of radius `m ≥ 1`
started inside the closed `ℓ_∞`-box of radius `n`. -/
theorem ae_boxExitTime_lt_top {d m n : ℕ} [NeZero d] (hm : 1 ≤ m) {μ : Measure (Fin d → ℤ)}
    [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ) {u : Fin d → ℤ}
    (hu : intLInfNorm u ≤ n) :
    ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)),
      boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω < ⊤ :=
  (ae_lt_top ((measurable_of_countable ENat.toENNReal).comp
      (measurable_boxExitTime MeasurableSet.of_discrete))
    (ne_of_lt (lt_of_le_of_lt (mean_boxExitTime_le hm hμ hu) ENNReal.ofReal_lt_top))).mono
    fun _ hω ↦ ENat.toENNReal_lt_top.mp hω

/-- Real-valued Bochner-integral form of the uniform quadratic mean exit-time bound. -/
theorem integral_toNat_boxExitTime_le {d m n : ℕ} [NeZero d] (hm : 1 ≤ m)
    {μ : Measure (Fin d → ℤ)} [IsProbabilityMeasure μ] (hμ : IsSymmetricBoxStep d m μ)
    {u : Fin d → ℤ} (hu : intLInfNorm u ≤ n) :
    ∫ ω, ((boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω).toNat : ℝ)
      ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) ≤
      (d : ℝ) * (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 := by
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
    ((measurable_of_countable fun t : ℕ∞ ↦ (t.toNat : ℝ)).comp
      (measurable_boxExitTime MeasurableSet.of_discrete)).aestronglyMeasurable]
  have hle : ∫⁻ ω, ENNReal.ofReal ((boxExitTime B ω).toNat : ℝ)
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) ≤
      ∫⁻ ω, (boxExitTime B ω).toENNReal
        ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) :=
    lintegral_mono fun ω ↦ by cases boxExitTime B ω <;> simp
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hle.trans (mean_boxExitTime_le hm hμ hu))
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal

end MeanExitTime

/-! ### Uniform Exponential-Weight Truncation Estimate -/

section TruncationExpWeight
private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]

private lemma abs_pow_sub_one_le_of_mem_Icc {T k : ℕ} {ε φ : ℝ} (hε0 : 0 ≤ ε)
    (hTε : (T : ℝ) * ε ≤ 1 / 2) (hT1 : 1 ≤ T) (hk : k ≤ T)
    (hφ_lo : 1 - ε ≤ φ) (hφ_hi : φ ≤ 1 + ε) :
    (1 + ε) ^ T ≤ 2 ∧ |φ ^ k - 1| ≤ 2 * (T : ℝ) * ε := by
  have hε_le : ε ≤ 1 / 2 := by
    have hT_ge : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    nlinarith
  have hbern : 1 - (T : ℝ) * ε ≤ (1 - ε) ^ T := one_sub_mul_le_pow_real (by linarith) T
  have hprod : (1 + ε) ^ T * (1 - ε) ^ T ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpow_le2 : (1 + ε) ^ T ≤ 2 := by nlinarith
  refine ⟨hpow_le2, ?_⟩
  have h1p_sub : (1 + ε) ^ T - 1 ≤ 2 * (T : ℝ) * ε := by
    have hmul := (mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) T)).trans hprod
    have hTε_nn : 0 ≤ (T : ℝ) * ε := by positivity
    nlinarith
  have hφ_upper : φ ^ k ≤ (1 + ε) ^ T :=
    (pow_le_pow_left₀ (by linarith) hφ_hi k).trans (pow_le_pow_right₀ (by linarith) hk)
  have hφ_lower : (1 - ε) ^ T ≤ φ ^ k :=
    (pow_le_pow_of_le_one (by linarith) (by linarith) hk).trans
      (pow_le_pow_left₀ (by linarith) hφ_lo k)
  rw [abs_le]; constructor <;> linarith

/-- **Uniform exponential-weight truncation estimate**: for every `d ≥ 1`, aspect-ratio bound
`A ≥ 1`, and tolerance `η > 0`, there exist `T ≥ 1` and `ε > 0` with `(1 + ε) ^ T ≤ 2` such that
for all `m ≥ 1`, `n` with `n / m ≤ A`, all symmetric box-step laws `μ` of radius `m`, all
`φ ∈ [1 - ε, 1 + ε]`, all nonnegative `f` bounded by `M` on `Λ_{n + m}`, and all `u ∈ Λ_n`,
`|𝔼_u[φ ^ (τ ∧ T) * f(X_{τ ∧ T})] - 𝔼_u[f(X_τ)]| ≤ η * M`. -/
theorem exists_truncation_exp_weight_bound (d : ℕ) [NeZero d] {A η : ℝ}
    (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ T : ℕ, 1 ≤ T ∧ ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ T ≤ 2 ∧
      ∀ (m n : ℕ), 1 ≤ m → (n : ℝ) / (m : ℝ) ≤ A →
      ∀ (μ : Measure (Fin d → ℤ)) [IsProbabilityMeasure μ], IsSymmetricBoxStep d m μ →
      ∀ (φ : ℝ), 1 - ε ≤ φ → φ ≤ 1 + ε →
      ∀ (f : (Fin d → ℤ) → ℝ) (M : ℝ), 0 ≤ M →
        (∀ w, 0 ≤ f w) → (∀ w, intLInfNorm w ≤ n + m → f w ≤ M) →
      ∀ (u : Fin d → ℤ), intLInfNorm u ≤ n →
        |∫ ω, φ ^ (min (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω) (T : ℕ∞)).toNat *
            f (stoppedPos {x : Fin d → ℤ | intLInfNorm x ≤ n} T ω)
            ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ)) -
          ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ n} ω).toNat)
            ∂(markovChainLaw (Measure.dirac u) (Measure.additiveWalk μ))| ≤ η * M := by
  let T : ℕ := max 1 (Nat.ceil (16 * (d : ℝ) * A ^ 2 / η))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hT_ge : 16 * (d : ℝ) * A ^ 2 / η ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  let ε : ℝ := min (1 / (2 * (T : ℝ))) (η / (4 * (T : ℝ)))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hTε_half : (T : ℝ) * ε ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hT_pos.le).trans_eq (by field_simp)
  have h2Tε : 2 * (T : ℝ) * ε ≤ η / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp; ring)
  have hpow2 : (1 + ε) ^ T ≤ 2 :=
    (abs_pow_sub_one_le_of_mem_Icc hε_pos.le hTε_half hT1 le_rfl (by linarith) le_rfl).1
  refine ⟨T, hT1, ε, hε_pos, hpow2, ?_⟩
  intro m n hm hnm μ _ hμ φ hφ_lo hφ_hi f M hM hf0 hfM u hu
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ n}
  let κ := Measure.additiveWalk μ
  let P := markovChainLaw (Measure.dirac u) κ
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hε_le : ε ≤ 1 / 2 := by
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast hT1
    nlinarith
  have hφ_nn : 0 ≤ φ := by linarith
  let g₁ : (ℕ → Fin d → ℤ) → ℝ :=
    fun ω ↦ φ ^ (min (boxExitTime B ω) (T : ℕ∞)).toNat * f (stoppedPos B T ω)
  let g₂ : (ℕ → Fin d → ℤ) → ℝ := fun ω ↦ f (ω (boxExitTime B ω).toNat)
  have hmeas_g₁ : Measurable g₁ :=
    (Measurable.of_discrete.comp (measurable_min_boxExitTime_toNat hB T)).mul
      (Measurable.of_discrete.comp (measurable_stoppedPos hB T))
  have hmeas_g₂ : Measurable g₂ :=
    Measurable.of_discrete.comp (measurable_eval_boxExitTime_toNat hB)
  have hφk (ω : ℕ → (Fin d → ℤ)) : φ ^ (min (boxExitTime B ω) (T : ℕ∞)).toNat ≤ 2 :=
    ((pow_le_pow_left₀ hφ_nn hφ_hi _).trans
      (pow_le_pow_right₀ (by linarith) (ENat.toNat_le_of_le_natCast (min_le_right _ _)))).trans
      hpow2
  have hg₁_le : ∀ᵐ ω ∂P, g₁ ω ≤ 2 * M := by
    filter_upwards [markovChainLaw_dirac_ae_apply_zero κ u, ae_step_intLInfNorm_eq hμ u]
      with ω h0 hstep
    exact mul_le_mul (hφk ω)
      (hfM _ (intLInfNorm_stoppedPos_le T (h0 ▸ hu) fun r _ ↦ (hstep r).le)) (hf0 _) (by norm_num)
  have hg₂_le : ∀ᵐ ω ∂P, g₂ ω ≤ M := by
    filter_upwards [ae_intLInfNorm_exit_le hμ (hu.trans (Nat.le_add_right n m))] with ω hnorm
    exact hfM _ hnorm
  have hint_g₁ : Integrable g₁ P := Integrable.of_bound hmeas_g₁.aestronglyMeasurable (2 * M)
    (hg₁_le.mono fun ω h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hφ_nn _) (hf0 _))]; exact h)
  have hint_g₂ : Integrable g₂ P := Integrable.of_bound hmeas_g₂.aestronglyMeasurable M
    (hg₂_le.mono fun ω h ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact h)
  have hmeas_gt : MeasurableSet {ω : ℕ → (Fin d → ℤ) | (T : ℕ∞) < boxExitTime B ω} :=
    measurableSet_lt_boxExitTime hB T
  have hpt : ∀ᵐ ω ∂P, |g₁ ω - g₂ ω| ≤
      (η / 2) * M + {ω' : ℕ → (Fin d → ℤ) | (T : ℕ∞) < boxExitTime B ω'}.indicator
        (fun _ ↦ 2 * M) ω := by
    filter_upwards [hg₁_le, hg₂_le] with ω h1_le h2_le
    by_cases hgt : (T : ℕ∞) < boxExitTime B ω
    · rw [Set.indicator_of_mem hgt]
      have h1_nn : 0 ≤ g₁ ω := mul_nonneg (pow_nonneg hφ_nn _) (hf0 _)
      have h2_nn : 0 ≤ g₂ ω := hf0 _
      have habs : |g₁ ω - g₂ ω| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [show 0 ≤ (η / 2) * M by positivity]
    · rw [Set.indicator_of_notMem hgt, add_zero]
      have hle : boxExitTime B ω ≤ (T : ℕ∞) := le_of_not_gt hgt
      have hk_le : (boxExitTime B ω).toNat ≤ T := ENat.toNat_le_of_le_natCast hle
      dsimp only [g₁, g₂] at h2_le ⊢
      rw [min_eq_left hle, stoppedPos_eq_of_le B hle,
        show φ ^ (boxExitTime B ω).toNat * f (ω (boxExitTime B ω).toNat) -
            f (ω (boxExitTime B ω).toNat) =
          (φ ^ (boxExitTime B ω).toNat - 1) * f (ω (boxExitTime B ω).toNat) by ring,
        abs_mul, abs_of_nonneg (hf0 _)]
      exact mul_le_mul ((abs_pow_sub_one_le_of_mem_Icc hε_pos.le hTε_half hT1 hk_le hφ_lo
        hφ_hi).2.trans h2Tε) h2_le (hf0 _) (by positivity)
  have hmarkov : P.real {ω | (T : ℕ∞) < boxExitTime B ω} ≤ η / 4 := by
    have hmul_enn : (T : ℝ≥0∞) * P {ω | (T : ℕ∞) < boxExitTime B ω} ≤
        ∫⁻ ω, (boxExitTime B ω).toENNReal ∂P :=
      (setLIntegral_const _ _).symm.trans_le
        ((setLIntegral_mono' hmeas_gt fun _ hω ↦ (ENat.natCast_lt_toENNReal.mpr hω).le).trans
          (setLIntegral_le_lintegral _ _))
    have hmean_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hmul_enn.trans (mean_boxExitTime_le hm hμ hu))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def,
      ENNReal.toReal_ofReal (by positivity)] at hmean_real
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hratio : ((n : ℝ) + (m : ℝ)) / (m : ℝ) ≤ 2 * A := by
      rw [add_div, div_self hm_pos.ne']; linarith
    have hsq : (((n : ℝ) + (m : ℝ)) / (m : ℝ)) ^ 2 ≤ 4 * A ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hratio 2; linarith
    have hT_mul : (T : ℝ) * P.real {ω | (T : ℕ∞) < boxExitTime B ω} ≤ 4 * (d : ℝ) * A ^ 2 := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; nlinarith
    have hTη : 16 * (d : ℝ) * A ^ 2 ≤ (T : ℝ) * η := (div_le_iff₀ hη).mp hT_ge
    exact ((le_div_iff₀ hT_pos).mpr (by linarith :
        P.real {ω | (T : ℕ∞) < boxExitTime B ω} * (T : ℝ) ≤ 4 * (d : ℝ) * A ^ 2)).trans
      ((div_le_iff₀ hT_pos).mpr (by linarith))
  calc |∫ ω, g₁ ω ∂P - ∫ ω, g₂ ω ∂P|
      = |∫ ω, (g₁ ω - g₂ ω) ∂P| := by rw [integral_sub hint_g₁ hint_g₂]
    _ ≤ ∫ ω, |g₁ ω - g₂ ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((η / 2) * M + {ω' : ℕ → (Fin d → ℤ) | (T : ℕ∞) < boxExitTime B ω'}.indicator
          (fun _ ↦ 2 * M) ω) ∂P :=
        integral_mono_ae (hint_g₁.sub hint_g₂).abs
          ((integrable_const _).add ((integrable_const _).indicator hmeas_gt)) hpt
    _ = (η / 2) * M + 2 * M * P.real {ω | (T : ℕ∞) < boxExitTime B ω} := by
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hmeas_gt),
          integral_const, integral_indicator_const _ hmeas_gt]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]; ring
    _ ≤ η * M := by nlinarith

end TruncationExpWeight

/-! ### Simple Random Walk Exit-Law Oscillation Decay -/

section SRWExitOscillation
private lemma markovChainLaw_latticeWalk_eq (d : ℕ) [NeZero d] (ν : Measure (Fin d → ℤ)) :
    markovChainLaw ν (latticeWalk d) =
      markovChainLaw ν (Measure.additiveWalk (latticeStepMeasure d)) := by
  have h : latticeWalk d = Measure.additiveWalk (latticeStepMeasure d) := latticeWalk_def d; congr

private lemma boxExitTime_eq_of_mem_of_eq_ge {V : Type*} (B : Set V) {N : ℕ} {ω₁ ω₂ : ℕ → V}
    (h1 : ∀ k ≤ N, ω₁ k ∈ B) (h2 : ∀ k ≤ N, ω₂ k ∈ B) (heq : ∀ k ≥ N, ω₁ k = ω₂ k) :
    boxExitTime B ω₁ = boxExitTime B ω₂ := by
  have hle (u v : ℕ∞) (h : ∀ r : ℕ, (r : ℕ∞) ≤ u → (r : ℕ∞) ≤ v) : u ≤ v := by
    cases u with
    | top =>
      cases v with
      | top => exact le_rfl
      | coe m => exact absurd (h (m + 1) le_top) (by norm_cast; omega)
    | coe r => exact h r le_rfl
  refine le_antisymm (hle _ _ fun r hr ↦ (le_boxExitTime_iff B ω₂ r).mpr fun k hk ↦ ?_)
    (hle _ _ fun r hr ↦ (le_boxExitTime_iff B ω₁ r).mpr fun k hk ↦ ?_)
  · by_cases hkN : k ≤ N
    · exact h2 k hkN
    · rw [← heq k (by omega)]; exact (le_boxExitTime_iff B ω₁ r).mp hr k hk
  · by_cases hkN : k ≤ N
    · exact h1 k hkN
    · rw [heq k (by omega)]; exact (le_boxExitTime_iff B ω₂ r).mp hr k hk

private lemma map_uniformOn_eq_lazyWalkStepMeasure {d : ℕ} [NeZero d] {q : ℝ}
    {stepVal : Fin d × Bool → ℤ}
    (hval : ∀ p, stepVal p = -1 ∨ stepVal p = 0 ∨ stepVal p = 1)
    (h1 : (((Finset.univ : Finset (Fin d × Bool)).filter fun p ↦ stepVal p = 1).card : ℝ) /
        (2 * (d : ℝ)) = q / 2)
    (hneg : (((Finset.univ : Finset (Fin d × Bool)).filter fun p ↦ stepVal p = -1).card : ℝ) /
        (2 * (d : ℝ)) = q / 2)
    (h0 : (((Finset.univ : Finset (Fin d × Bool)).filter fun p ↦ stepVal p = 0).card : ℝ) /
        (2 * (d : ℝ)) = 1 - q) :
    (uniformOn (Set.univ : Set (Fin d × Bool))).map stepVal = lazyWalkStepMeasure q := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  apply Measure.ext_iff_singleton.mpr; intro z
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z), uniformOn_univ,
    show stepVal ⁻¹' {z} =
        ↑((Finset.univ : Finset (Fin d × Bool)).filter fun p ↦ stepVal p = z) by ext p; simp,
    Measure.count_apply_finset,
    show (Fintype.card (Fin d × Bool) : ℝ≥0∞) = ENNReal.ofReal (2 * (d : ℝ)) by
      simp [Fintype.card_prod, ENNReal.ofReal_mul, mul_comm],
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
  by_cases hz1 : z = 1
  · subst hz1; rw [h1, lazyWalkStepMeasure_singleton_one]
  · by_cases hzm1 : z = -1
    · subst hzm1; rw [hneg, lazyWalkStepMeasure_singleton_neg_one]
    · by_cases hz0 : z = 0
      · subst hz0; rw [h0, lazyWalkStepMeasure_singleton_zero]
      · have hempty : ((Finset.univ : Finset (Fin d × Bool)).filter fun p ↦ stepVal p = z) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ by rcases hval p with h | h | h <;> omega
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, ENNReal.ofReal_zero,
          lazyWalkStepMeasure_singleton_of_not_mem hzm1 hz0 hz1]

private lemma srw_coupling_exit_diff_le {d R L : ℕ} [NeZero d] (hRL : R + 2 ≤ L)
    (σ : (Fin d × Bool) ≃ (Fin d × Bool)) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {δ : Fin d → ℤ} (stepVal : Fin d × Bool → ℤ)
    (hval : ∀ p, stepVal p = -1 ∨ stepVal p = 0 ∨ stepVal p = 1)
    (hdiff : ∀ p, latticeSignedBasis d p - latticeSignedBasis d (σ p) = stepVal p • δ)
    (hlaw : (uniformOn (Set.univ : Set (Fin d × Bool))).map stepVal = lazyWalkStepMeasure q)
    {f : (Fin d → ℤ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ w, 0 ≤ f w)
    (hfM : ∀ w, intLInfNorm w ≤ L → f w ≤ M) {u v : Fin d → ℤ}
    (hu : intLInfNorm u ≤ R) (hv : intLInfNorm v ≤ R) (huv : u - v = δ) :
    |∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) -
      ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac v) (latticeWalk d))| ≤
      2 / Real.sqrt (q * ((L - R - 1 : ℕ) : ℝ)) * M := by
  classical
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ L - 1}
  let ρ : Measure (Fin d × Bool) := uniformOn (Set.univ : Set (Fin d × Bool))
  let Q : Measure (ℕ → Fin d × Bool) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let stepPair : ((Fin d → ℤ) × (Fin d → ℤ)) → (Fin d × Bool) → ((Fin d → ℤ) × (Fin d → ℤ)) :=
    fun s p ↦
      (s.1 + latticeSignedBasis d p, s.2 + latticeSignedBasis d (if s.1 = s.2 then p else σ p))
  let κc : Kernel ((Fin d → ℤ) × (Fin d → ℤ)) ((Fin d → ℤ) × (Fin d → ℤ)) :=
    ⟨fun s ↦ ρ.map (stepPair s), Measurable.of_discrete⟩
  have hκc : IsMarkovKernel κc :=
    ⟨fun s ↦ by change IsProbabilityMeasure (ρ.map (stepPair s)); infer_instance⟩
  let Z : (ℕ → Fin d × Bool) → ℕ → ((Fin d → ℤ) × (Fin d → ℤ)) :=
    randomizedChain (fun _ ↦ (u, v)) stepPair
  have hZ : HasLaw Z (markovChainLaw (Measure.dirac (u, v)) κc) Q :=
    hasLaw_randomizedChain measurable_const Measurable.of_discrete (fun i ↦ measurable_pi_apply i)
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
      (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩)
      (Measure.dirac (u, v)) κc (by rw [Measure.map_const, measure_univ, one_smul]) fun _ ↦ rfl
  let X₁ : (ℕ → Fin d × Bool) → ℕ → (Fin d → ℤ) := fun w k ↦ (Z w k).1
  let X₂ : (ℕ → Fin d × Bool) → ℕ → (Fin d → ℤ) := fun w k ↦ (Z w k).2
  have hmeas_Z : Measurable Z := measurable_randomizedChain measurable_const Measurable.of_discrete
  have hmeas_X₁ : Measurable X₁ :=
    (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)).comp hmeas_Z
  have hmeas_X₂ : Measurable X₂ :=
    (measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)).comp hmeas_Z
  have hproj_law (proj : (Fin d → ℤ) × (Fin d → ℤ) → Fin d → ℤ)
      (hstep : ∀ s, (κc s).map proj = latticeWalk d (proj s)) :
      HasLaw (fun w k ↦ proj (Z w k))
        (markovChainLaw (Measure.dirac (proj (u, v))) (latticeWalk d)) Q := by
    have hmap := Measure.markovChainLaw_map_comp (Measure.dirac (u, v)) κc (latticeWalk d)
      Measurable.of_discrete hstep
    rw [Measure.map_dirac' Measurable.of_discrete] at hmap
    rw [← hmap]
    exact (hasLaw_map (measurable_pi_iff.mpr fun k ↦
      Measurable.of_discrete.comp (measurable_pi_apply k)).aemeasurable).comp hZ
  have hX₁ : HasLaw X₁ (markovChainLaw (Measure.dirac u) (latticeWalk d)) Q :=
    hproj_law Prod.fst fun s ↦ by
      change (ρ.map (stepPair s)).map Prod.fst = latticeWalk d s.1
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, latticeWalk_apply,
        latticeStepMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete]; rfl
  have hX₂ : HasLaw X₂ (markovChainLaw (Measure.dirac v) (latticeWalk d)) Q :=
    hproj_law Prod.snd fun s ↦ by
      change (ρ.map (stepPair s)).map Prod.snd = latticeWalk d s.2
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, latticeWalk_apply,
        latticeStepMeasure_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      by_cases hEq : s.1 = s.2
      · rw [show Prod.snd ∘ stepPair s = (fun z ↦ s.2 + z) ∘ latticeSignedBasis d by
          ext p; simp [stepPair, hEq]]
      · rw [show Prod.snd ∘ stepPair s = ((fun z ↦ s.2 + z) ∘ latticeSignedBasis d) ∘ σ by
          ext p; simp [stepPair, hEq],
          ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, uniformOn_map_equiv σ]
  have hstep1 (w : ℕ → Fin d × Bool) (k : ℕ) : intLInfNorm (X₁ w (k + 1) - X₁ w k) = 1 := by
    simp only [X₁, Z, randomizedChain_succ, stepPair, add_sub_cancel_left]
    exact intLInfNorm_latticeSignedBasis d _
  have hstep2 (w : ℕ → Fin d × Bool) (k : ℕ) : intLInfNorm (X₂ w (k + 1) - X₂ w k) = 1 := by
    simp only [X₂, Z, randomizedChain_succ, stepPair, add_sub_cancel_left]
    exact intLInfNorm_latticeSignedBasis d _
  have hnorm (X : (ℕ → Fin d × Bool) → ℕ → (Fin d → ℤ)) (h0 : ∀ w, intLInfNorm (X w 0) ≤ R)
      (hs : ∀ w k, intLInfNorm (X w (k + 1) - X w k) = 1) (w : ℕ → Fin d × Bool) (k : ℕ) :
      intLInfNorm (X w k) ≤ R + k := by
    induction k with
    | zero => simpa using h0 w
    | succ k ih =>
      rw [show X w (k + 1) = X w k + (X w (k + 1) - X w k) by abel]
      exact (intLInfNorm_add_le _ _).trans (by rw [hs]; omega)
  have hnorm1 := hnorm X₁ (fun w ↦ by simpa [X₁, Z] using hu) hstep1
  have hnorm2 := hnorm X₂ (fun w ↦ by simpa [X₂, Z] using hv) hstep2
  have hpersist (w : ℕ → Fin d × Bool) {k m : ℕ} (hkm : k ≤ m) (hEq : X₁ w k = X₂ w k) :
      X₁ w m = X₂ w m := by
    obtain ⟨r, rfl⟩ : ∃ r, m = k + r := ⟨m - k, by omega⟩
    induction r with
    | zero => simpa using hEq
    | succ r ih =>
      have hprev : (Z w (k + r)).1 = (Z w (k + r)).2 := ih (Nat.le_add_right k r)
      have hsucc : k + (r + 1) = (k + r) + 1 := by omega
      change (Z w (k + (r + 1))).1 = (Z w (k + (r + 1))).2
      rw [hsucc, show Z w ((k + r) + 1) = stepPair (Z w (k + r)) (w ((k + r) + 1)) from
        randomizedChain_succ _ _ _ _]
      dsimp only [stepPair]; rw [ite_eq_left hprev, hprev]
  let N : ℕ := L - R - 1
  let V : ℕ → (ℕ → Fin d × Bool) → ℤ := fun k w ↦ stepVal (w (k + 1))
  have hV_indep : iIndepFun V Q := by
    have h0 : iIndepFun (fun (i : ℕ) (w : ℕ → Fin d × Bool) ↦ w i) Q :=
      iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
    exact (h0.precomp Nat.succ_injective).comp (fun _ ↦ stepVal) fun _ ↦ Measurable.of_discrete
  have hV_law (k : ℕ) : HasLaw (V k) (lazyWalkStepMeasure q) Q := by
    refine ⟨(Measurable.of_discrete.comp (measurable_pi_apply (k + 1))).aemeasurable, ?_⟩
    have hm := Measure.map_map (μ := Q) (f := fun w : ℕ → Fin d × Bool ↦ w (k + 1)) (g := stepVal)
      Measurable.of_discrete (measurable_pi_apply (k + 1))
    rw [Measure.infinitePi_map_eval _ (k + 1), hlaw] at hm; exact hm.symm
  have hsub_ne : {w : ℕ → Fin d × Bool | X₁ w N ≠ X₂ w N} ⊆
      {w : ℕ → Fin d × Bool | ∀ k ≤ N, -1 < ∑ j ∈ Finset.range k, V j w} := by
    intro w hw
    have hne_all : ∀ k ≤ N, X₁ w k ≠ X₂ w k := fun k hk hEq ↦ hw (hpersist w hk hEq)
    have hind : ∀ k ≤ N,
        X₁ w k - X₂ w k = (1 + ∑ j ∈ Finset.range k, V j w) • δ ∧
          0 < 1 + ∑ j ∈ Finset.range k, V j w := by
      intro k
      induction k with
      | zero => intro _; simp [X₁, X₂, Z, huv]
      | succ k ih =>
        intro hk1
        obtain ⟨hdiff_k, hpos_k⟩ := ih (Nat.le_of_succ_le hk1)
        have hne_k : X₁ w k ≠ X₂ w k := hne_all k (Nat.le_of_succ_le hk1)
        have hdiff_succ : X₁ w (k + 1) - X₂ w (k + 1) =
            (1 + ∑ j ∈ Finset.range (k + 1), V j w) • δ := by
          have hstep_eq : X₁ w (k + 1) - X₂ w (k + 1) =
              (X₁ w k - X₂ w k) +
                (latticeSignedBasis d (w (k + 1)) - latticeSignedBasis d (σ (w (k + 1)))) := by
            simp only [X₁, X₂, Z, randomizedChain_succ, stepPair, ite_eq_right hne_k]; abel
          rw [hstep_eq, hdiff_k, hdiff, Finset.sum_range_succ, ← add_smul, ← add_assoc]
        refine ⟨hdiff_succ, ?_⟩
        have hnz : 1 + ∑ j ∈ Finset.range (k + 1), V j w ≠ 0 := fun hzero ↦
          hne_all (k + 1) hk1 (sub_eq_zero.mp (by rw [hdiff_succ, hzero, zero_smul]))
        have hvk : V k w = -1 ∨ V k w = 0 ∨ V k w = 1 := hval (w (k + 1))
        rw [Finset.sum_range_succ] at hnz ⊢; rcases hvk with h1 | h0 | h2 <;> omega
    intro k hk; have := (hind k hk).2; omega
  have hQ_ne : Q.real {w | X₁ w N ≠ X₂ w N} ≤ 2 / Real.sqrt (q * (N : ℝ)) :=
    (measureReal_mono hsub_ne (measure_ne_top _ _)).trans
      (measureReal_forall_le_neg_one_lt_sum_le_of_lazyWalk_pos hq0 hq1 hV_indep hV_law (by omega))
  let g : (ℕ → Fin d → ℤ) → ℝ := fun ω ↦ f (ω (boxExitTime B ω).toNat)
  have hmeas_g : Measurable g :=
    Measurable.of_discrete.comp (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)
  have hbound (X : (ℕ → Fin d × Bool) → ℕ → (Fin d → ℤ)) (h0 : ∀ w, intLInfNorm (X w 0) ≤ R)
      (hs : ∀ w k, intLInfNorm (X w (k + 1) - X w k) = 1) (w : ℕ → Fin d × Bool) :
      f (X w (boxExitTime B (X w)).toNat) ≤ M :=
    hfM _ ((intLInfNorm_exit_le_of_step (n := L - 1) (m := 1) ((h0 w).trans (by omega))
      fun k ↦ (hs w k).le).trans (by omega))
  have hbound1 := hbound X₁ (fun w ↦ by simpa [X₁, Z] using hu) hstep1
  have hbound2 := hbound X₂ (fun w ↦ by simpa [X₂, Z] using hv) hstep2
  have hint (X : (ℕ → Fin d × Bool) → ℕ → (Fin d → ℤ)) (hm : Measurable X)
      (hb : ∀ w, f (X w (boxExitTime B (X w)).toNat) ≤ M) : Integrable (fun w ↦ g (X w)) Q :=
    Integrable.of_bound (hmeas_g.comp hm).aestronglyMeasurable M (Filter.Eventually.of_forall
      fun w ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hb w)
  have hint1 := hint X₁ hmeas_X₁ hbound1; have hint2 := hint X₂ hmeas_X₂ hbound2
  have hmeas_ne : MeasurableSet {w : ℕ → Fin d × Bool | X₁ w N ≠ X₂ w N} :=
    (MeasurableSet.of_discrete (s := {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ≠ p.2})).preimage
      (((measurable_pi_apply N).comp hmeas_X₁).prodMk ((measurable_pi_apply N).comp hmeas_X₂))
  have hQ_fin2 : ∀ᵐ w ∂Q, boxExitTime B (X₂ w) < ⊤ := by
    have hPv : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac v) (latticeWalk d)), boxExitTime B ω < ⊤ :=
      markovChainLaw_latticeWalk_eq d (Measure.dirac v) ▸
        ae_boxExitTime_lt_top (n := L - 1) (m := 1) le_rfl
          (isSymmetricBoxStep_latticeStepMeasure d) (hv.trans (by omega))
    have hmeas_top : MeasurableSet {ω : ℕ → (Fin d → ℤ) | ¬ boxExitTime B ω < ⊤} :=
      (show {ω : ℕ → (Fin d → ℤ) | ¬ boxExitTime B ω < ⊤} = boxExitTime B ⁻¹' {⊤} by
        ext ω; simp [lt_top_iff_ne_top]) ▸
          (measurableSet_singleton _).preimage (measurable_boxExitTime MeasurableSet.of_discrete)
    rw [ae_iff] at hPv ⊢
    change Q (X₂ ⁻¹' {ω : ℕ → (Fin d → ℤ) | ¬ boxExitTime B ω < ⊤}) = 0
    rw [← Measure.map_apply hmeas_X₂ hmeas_top, hX₂.map_eq]; exact hPv
  have hpt : ∀ᵐ w ∂Q, |g (X₁ w) - g (X₂ w)| ≤
      ({w' : ℕ → Fin d × Bool | X₁ w' N ≠ X₂ w' N}).indicator (fun _ ↦ M) w := by
    filter_upwards [hQ_fin2] with w hfin2
    by_cases hne : X₁ w N ≠ X₂ w N
    · rw [Set.indicator_of_mem hne, abs_le]
      exact ⟨by linarith [hf0 (X₁ w (boxExitTime B (X₁ w)).toNat), hbound2 w],
        by linarith [hf0 (X₂ w (boxExitTime B (X₂ w)).toNat), hbound1 w]⟩
    · push Not at hne; rw [Set.indicator_of_notMem (not_not.mpr hne)]
      have hstay1 : ∀ k ≤ N, X₁ w k ∈ B := fun k hk ↦ (hnorm1 w k).trans (by omega)
      have hstay2 : ∀ k ≤ N, X₂ w k ∈ B := fun k hk ↦ (hnorm2 w k).trans (by omega)
      have hge_eq : ∀ k ≥ N, X₁ w k = X₂ w k := fun k hk ↦ hpersist w hk hne
      have hpos_eq : X₁ w (boxExitTime B (X₁ w)).toNat = X₂ w (boxExitTime B (X₂ w)).toNat := by
        rw [boxExitTime_eq_of_mem_of_eq_ge B hstay1 hstay2 hge_eq]
        cases hτ : boxExitTime B (X₂ w) with
        | top => exact absurd hτ hfin2.ne
        | coe t =>
          simp only [ENat.toNat_natCast]
          have hle : (N : ℕ∞) < boxExitTime B (X₂ w) := (lt_boxExitTime_iff B (X₂ w) N).mpr hstay2
          rw [hτ] at hle; exact hge_eq t (Nat.le_of_lt (Nat.cast_lt.mp hle))
      simp [g, hpos_eq]
  calc |∫ ω, g ω ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) -
          ∫ ω, g ω ∂(markovChainLaw (Measure.dirac v) (latticeWalk d))|
      = |∫ w, (g (X₁ w) - g (X₂ w)) ∂Q| := by
        rw [← hX₁.map_eq, ← hX₂.map_eq,
          integral_map hmeas_X₁.aemeasurable hmeas_g.aestronglyMeasurable,
          integral_map hmeas_X₂.aemeasurable hmeas_g.aestronglyMeasurable, integral_sub hint1 hint2]
    _ ≤ ∫ w, |g (X₁ w) - g (X₂ w)| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ w, ({w' : ℕ → Fin d × Bool | X₁ w' N ≠ X₂ w' N}).indicator (fun _ ↦ M) w ∂Q :=
        integral_mono_ae (hint1.sub hint2).abs ((integrable_const M).indicator hmeas_ne) hpt
    _ = M * Q.real {w | X₁ w N ≠ X₂ w N} := by
        rw [integral_indicator_const _ hmeas_ne, smul_eq_mul, mul_comm]
    _ ≤ 2 / Real.sqrt (q * ((L - R - 1 : ℕ) : ℝ)) * M := by
        have := mul_le_mul_of_nonneg_left hQ_ne hM; linarith

private lemma srw_exit_diff_le_pair {d R L : ℕ} [NeZero d] (hRL : R + 2 ≤ L)
    (i j : Fin d) (b : Bool) (hb : i = j → b = true) {f : (Fin d → ℤ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf0 : ∀ w, 0 ≤ f w) (hfM : ∀ w, intLInfNorm w ≤ L → f w ≤ M) {u v : Fin d → ℤ}
    (hu : intLInfNorm u ≤ R) (hv : intLInfNorm v ≤ R)
    (huv : ∀ r : Fin d, u r - v r =
      (if r = i then (1 : ℤ) else 0) + (if r = j then (if b then 1 else -1) else 0)) :
    |∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) -
      ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac v) (latticeWalk d))| ≤
      2 * Real.sqrt (d : ℝ) / Real.sqrt ((L - R - 1 : ℕ) : ℝ) * M := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  let δ : Fin d → ℤ := fun r ↦
    (if r = i then (1 : ℤ) else 0) + (if r = j then (if b then 1 else -1) else 0)
  have hσ_inv : Function.Involutive
      (fun p : Fin d × Bool ↦
        if p.1 = i then (j, xor b p.2) else if p.1 = j then (i, xor b p.2) else p) := by
    rintro ⟨k, c⟩
    by_cases hki : k = i
    · subst hki; by_cases hij : k = j
      · subst hij; cases hb rfl; cases c <;> simp
      · cases b <;> cases c <;> simp [Ne.symm hij]
    · by_cases hkj : k = j
      · subst hkj; cases b <;> cases c <;> simp [hki]
      · simp [hki, hkj]
  let σ : (Fin d × Bool) ≃ (Fin d × Bool) := hσ_inv.toPerm _
  let stepVal : Fin d × Bool → ℤ := fun p ↦
    if p.1 = i then (if p.2 then 1 else -1)
    else if p.1 = j then (if xor (!b) p.2 then 1 else -1) else 0
  have hval : ∀ p, stepVal p = -1 ∨ stepVal p = 0 ∨ stepVal p = 1 := fun ⟨_, _⟩ ↦ by
    dsimp only [stepVal]; split_ifs <;> simp
  have hdiff : ∀ p, latticeSignedBasis d p - latticeSignedBasis d (σ p) = stepVal p • δ := by
    rintro ⟨k, c⟩; ext r
    simp only [σ, stepVal, δ, Function.Involutive.coe_toPerm, Pi.sub_apply, Pi.smul_apply,
      zsmul_eq_mul, latticeSignedBasis_apply]
    by_cases hij : i = j
    · subst hij; cases hb rfl
      by_cases hki : k = i
      · subst hki; cases c <;> by_cases hri : r = k <;> simp [hri]
      · simp [hki]
    · by_cases hki : k = i
      · subst hki; cases b <;> cases c <;> by_cases hri : r = k <;> by_cases hrj : r = j <;>
          simp [hri, hrj, hij, Ne.symm hij]
      · by_cases hkj : k = j
        · subst hkj; cases b <;> cases c <;> by_cases hri : r = i <;> by_cases hrj : r = k <;>
            simp [hri, hrj, hij, Ne.symm hij]
        · simp [hki, hkj]
  let m : ℕ := ({i, j} : Finset (Fin d)).card
  have hm_ge1 : 1 ≤ m := Finset.card_pos.mpr ⟨i, Finset.mem_insert_self i _⟩
  have hm_le_d : m ≤ d := by simpa using Finset.card_le_univ ({i, j} : Finset (Fin d))
  have hq0 : (0 : ℝ) < (m : ℝ) / (d : ℝ) := by positivity
  have hq1 : (m : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hm_le_d)
  have hcard_pair (c₁ c₂ : Bool) (hc : i = j → c₁ = c₂) :
      ({(i, c₁), (j, c₂)} : Finset (Fin d × Bool)).card = m := by
    by_cases hij : i = j
    · subst hij; rw [hc rfl]; simp [m]
    · dsimp only [m]; rw [Finset.card_pair (fun h ↦ hij (Prod.mk.inj h).1), Finset.card_pair hij]
  have hfilt :
      (Finset.univ.filter fun p ↦ stepVal p = 1) = {(i, true), (j, b)} ∧
      (Finset.univ.filter fun p ↦ stepVal p = -1) = {(i, false), (j, !b)} ∧
      (Finset.univ.filter fun p ↦ stepVal p = 0) =
        ({i, j} : Finset (Fin d))ᶜ ×ˢ (Finset.univ : Finset Bool) := by
    by_cases hij : i = j
    · subst hij; cases hb rfl
      refine ⟨?_, ?_, ?_⟩ <;> (ext ⟨k, c⟩; by_cases hki : k = i <;> cases c <;> simp [stepVal, hki])
    · refine ⟨?_, ?_, ?_⟩ <;>
        (ext ⟨k, c⟩; by_cases hki : k = i <;> by_cases hkj : k = j <;> cases b <;> cases c <;>
          simp [stepVal, hki, hkj, hij, Ne.symm hij])
  have hlaw : (uniformOn (Set.univ : Set (Fin d × Bool))).map stepVal =
      lazyWalkStepMeasure ((m : ℝ) / (d : ℝ)) := by
    refine map_uniformOn_eq_lazyWalkStepMeasure hval ?_ ?_ ?_
    · rw [hfilt.1, hcard_pair true b fun h ↦ (hb h).symm]; field_simp
    · rw [hfilt.2.1, hcard_pair false (!b) fun h ↦ by simp [hb h]]; field_simp
    · rw [hfilt.2.2, Finset.card_product, Finset.card_compl, Fintype.card_fin, Finset.card_univ,
        Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm_le_d]; field_simp
  refine (srw_coupling_exit_diff_le hRL σ hq0 hq1 stepVal hval hdiff hlaw hM hf0 hfM
    hu hv (funext huv)).trans (mul_le_mul_of_nonneg_right ?_ hM)
  have hN_pos : (0 : ℝ) < ((L - R - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_le : Real.sqrt (1 / (d : ℝ) * ((L - R - 1 : ℕ) : ℝ)) ≤
      Real.sqrt ((m : ℝ) / (d : ℝ) * ((L - R - 1 : ℕ) : ℝ)) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast hm_ge1) hd_pos.le) hN_pos.le)
  exact (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    hsqrt_le).trans_eq (by rw [one_div_mul_eq_div, Real.sqrt_div hN_pos.le, div_div_eq_mul_div])

private lemma srw_exit_diff_le_same_parity {d R L : ℕ} [NeZero d] (hRL : R + 2 ≤ L)
    {f : (Fin d → ℤ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf0 : ∀ w, 0 ≤ f w)
    (hfM : ∀ w, intLInfNorm w ≤ L → f w ≤ M) {u v : Fin d → ℤ}
    (hu : intLInfNorm u ≤ R) (hv : intLInfNorm v ≤ R)
    (hpar : Even (∑ i : Fin d, (u i - v i))) :
    |∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) -
      ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac v) (latticeWalk d))| ≤
      (intL1Dist u v : ℝ) * (2 * Real.sqrt (d : ℝ) / Real.sqrt ((L - R - 1 : ℕ) : ℝ) * M) := by
  classical
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ L - 1}
  let E (x : Fin d → ℤ) : ℝ :=
    ∫ ω, f (ω (boxExitTime B ω).toNat) ∂(markovChainLaw (Measure.dirac x) (latticeWalk d))
  let C : ℝ := 2 * Real.sqrt (d : ℝ) / Real.sqrt ((L - R - 1 : ℕ) : ℝ) * M
  have hC_nn : 0 ≤ C := by positivity
  suffices h : ∀ k : ℕ, ∀ u v : Fin d → ℤ, intLInfNorm u ≤ R → intLInfNorm v ≤ R →
      Even (∑ i : Fin d, (u i - v i)) → intL1Dist u v ≤ k → |E u - E v| ≤ (k : ℝ) * C from
    h (intL1Dist u v) u v hu hv hpar le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hu hv hpar hdist
    by_cases heq : u = v
    · subst heq; simp only [sub_self, abs_zero]; positivity
    · have hdist_pos : 0 < intL1Dist u v :=
        Nat.pos_of_ne_zero fun h0 ↦ heq (intL1Dist_eq_zero_iff.mp h0)
      have hdist_ge2 : 2 ≤ intL1Dist u v := by
        rcases hpar with ⟨m, hm⟩
        have hdvd : (2 : ℤ) ∣ (intL1Dist u v : ℤ) - ∑ i : Fin d, (u i - v i) := by
          rw [natCast_intL1Dist, ← Finset.sum_sub_distrib]
          exact Finset.dvd_sum fun i _ ↦ by
            rcases le_total 0 (u i - v i) with hpos | hneg
            · rw [abs_of_nonneg hpos, sub_self]; exact dvd_zero 2
            · rw [abs_of_nonpos hneg]; exact ⟨-(u i - v i), by ring⟩
        rcases hdvd with ⟨q, hq⟩; omega
      have hclose (i j : Fin d) (s₁ s₂ : ℤ) (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
          (hij_eq : i = j → s₁ = s₂)
          (hu' : intLInfNorm (fun r ↦ u r - (if r = i then s₁ else 0) -
            (if r = j then s₂ else 0)) ≤ R)
          (hdist' : intL1Dist (fun r ↦ u r - (if r = i then s₁ else 0) -
            (if r = j then s₂ else 0)) v + 2 = intL1Dist u v) : |E u - E v| ≤ (k : ℝ) * C := by
        let u' : Fin d → ℤ := fun r ↦ u r - (if r = i then s₁ else 0) - (if r = j then s₂ else 0)
        have hpar' : Even (∑ r : Fin d, (u' r - v r)) := by
          rcases hpar with ⟨m, hm⟩
          have hsum_eq : ∑ r : Fin d, (u' r - v r) = (∑ r : Fin d, (u r - v r)) - s₁ - s₂ := by
            have hpt (r : Fin d) : u' r - v r =
                (u r - v r) - (if r = i then s₁ else 0) - (if r = j then s₂ else 0) := by
              dsimp only [u']; ring
            simp only [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2 <;>
            [exact ⟨m - 1, by omega⟩; exact ⟨m, by omega⟩;
             exact ⟨m, by omega⟩; exact ⟨m + 1, by omega⟩]
        have hstep : |E u - E u'| ≤ C := by
          rcases hs₁ with h1 | h1
          · refine srw_exit_diff_le_pair hRL i j (decide (s₂ = 1))
              (fun h ↦ by simp [← hij_eq h, h1]) hM hf0 hfM hu hu' fun r ↦ ?_
            dsimp only [u']; rcases hs₂ with h2 | h2 <;>
              (rw [h1, h2]; norm_num; split_ifs <;> ring)
          · rw [abs_sub_comm]
            refine srw_exit_diff_le_pair hRL i j (decide (s₂ = -1))
              (fun h ↦ by simp [← hij_eq h, h1]) hM hf0 hfM hu' hu fun r ↦ ?_
            dsimp only [u']; rcases hs₂ with h2 | h2 <;>
              (rw [h1, h2]; norm_num; split_ifs <;> ring)
        have hdist_u' : intL1Dist u' v + 2 = intL1Dist u v := hdist'
        have hrec := ih (k - 2) (by omega) u' v hu' hv hpar' (by omega)
        have htri := abs_sub_le (E u) (E u') (E v)
        have hk2 : ((k - 2 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast (show k - 2 + 1 ≤ k by omega)
        calc |E u - E v| ≤ (((k - 2 : ℕ) : ℝ) + 1) * C := by linarith
          _ ≤ (k : ℝ) * C := mul_le_mul_of_nonneg_right hk2 hC_nn
      by_cases hbig : ∃ i : Fin d, 2 ≤ (u i - v i).natAbs
      · rcases hbig with ⟨i, hi⟩
        let s : ℤ := if u i < v i then -1 else 1
        have hs_cases : (u i < v i ∧ s = -1) ∨ (v i < u i ∧ s = 1) := by
          rcases lt_or_gt_of_ne (show u i ≠ v i by omega) with hlt | hgt
          · exact Or.inl ⟨hlt, ite_eq_left hlt⟩
          · exact Or.inr ⟨hgt, ite_eq_right (not_lt.mpr hgt.le)⟩
        refine hclose i i s s (by rcases hs_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h])
          (by rcases hs_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]) (fun _ ↦ rfl) ?_ ?_
        · refine intLInfNorm_le_iff.mpr fun r ↦ ?_
          have hur := (natAbs_le_intLInfNorm u r).trans hu
          have hvr := (natAbs_le_intLInfNorm v r).trans hv
          by_cases hri : r = i
          · subst hri; simp only [↓reduceIte]
            rcases hs_cases with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega
          · simp [hri, hur]
        · simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          have hrest : ∑ r ∈ Finset.univ.erase i,
              (u r - (if r = i then s else 0) - (if r = i then s else 0) - v r).natAbs =
              ∑ r ∈ Finset.univ.erase i, (u r - v r).natAbs :=
            Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_erase.mp hr).1]
          rw [hrest]; simp only [↓reduceIte]
          rcases hs_cases with ⟨_, hs⟩ | ⟨_, hs⟩ <;> rw [hs] <;> omega
      · push Not at hbig
        obtain ⟨i, hi⟩ : ∃ i : Fin d, (u i - v i).natAbs = 1 := by
          by_contra hall; push Not at hall
          have h0 : intL1Dist u v = 0 := by
            rw [intL1Dist_def, intL1Norm_def]
            exact Finset.sum_eq_zero fun r _ ↦ by
              simp only [Pi.sub_apply]; have := hbig r; have := hall r; omega
          omega
        obtain ⟨j, hj_ne, hj⟩ : ∃ j : Fin d, j ≠ i ∧ (u j - v j).natAbs = 1 := by
          by_contra hall; push Not at hall
          have h1 : intL1Dist u v = 1 := by
            simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
              Finset.sum_eq_zero fun r hr ↦ by
                have := hbig r; have := hall r (Finset.mem_erase.mp hr).1; omega,
              add_zero, hi]
          omega
        refine hclose i j (u i - v i) (u j - v j) (by omega) (by omega)
          (fun h ↦ absurd h.symm hj_ne) ?_ ?_
        · refine intLInfNorm_le_iff.mpr fun r ↦ ?_
          by_cases hri : r = i
          · subst hri; simp [hj_ne.symm, (natAbs_le_intLInfNorm v r).trans hv]
          · by_cases hrj : r = j
            · subst hrj; simp [hri, (natAbs_le_intLInfNorm v r).trans hv]
            · simp [hri, hrj, (natAbs_le_intLInfNorm u r).trans hu]
        · let pair : Finset (Fin d) := {i, j}
          simp only [intL1Dist_def, intL1Norm_def, Pi.sub_apply]
          rw [← Finset.sum_add_sum_compl pair, ← Finset.sum_add_sum_compl pair]
          have hrest : ∑ r ∈ pairᶜ,
              (u r - (if r = i then u i - v i else 0) - (if r = j then u j - v j else 0) -
                v r).natAbs = ∑ r ∈ pairᶜ, (u r - v r).natAbs :=
            Finset.sum_congr rfl fun r hr ↦ by
              have hnot : r ∉ pair := Finset.mem_compl.mp hr
              have hri : r ≠ i := fun h ↦ hnot (by simp [pair, h])
              have hrj : r ≠ j := fun h ↦ hnot (by simp [pair, h])
              simp [hri, hrj]
          rw [hrest, show ∑ r ∈ pair,
                (u r - (if r = i then u i - v i else 0) - (if r = j then u j - v j else 0) -
                  v r).natAbs = 0 by simp [pair, Finset.sum_pair hj_ne.symm, hj_ne, hj_ne.symm],
            show ∑ r ∈ pair, (u r - v r).natAbs = 2 by rw [Finset.sum_pair hj_ne.symm, hi, hj]]
          omega

private lemma srw_exit_one_step_markov {d L : ℕ} [NeZero d] (hL1 : 1 ≤ L)
    {f : (Fin d → ℤ) → ℝ} {M : ℝ} (hf0 : ∀ w, 0 ≤ f w)
    (hfM : ∀ w, intLInfNorm w ≤ L → f w ≤ M) {u : Fin d → ℤ} (hu : intLInfNorm u ≤ L - 1) :
    ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
        ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) =
      (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
        (∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
            ∂(markovChainLaw (Measure.dirac (u + Pi.single i 1)) (latticeWalk d)) +
          ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
            ∂(markovChainLaw (Measure.dirac (u - Pi.single i 1)) (latticeWalk d))) := by
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ L - 1}
  let g : (ℕ → Fin d → ℤ) → ℝ := fun ω ↦ f (ω (boxExitTime B ω).toNat)
  have hmeas_g : Measurable g :=
    Measurable.of_discrete.comp (measurable_eval_boxExitTime_toNat MeasurableSet.of_discrete)
  have hPu_shift : (markovChainLaw (Measure.dirac u) (latticeWalk d)).map (shift (Fin d → ℤ)) =
      markovChainLaw (latticeWalk d u) (latticeWalk d) := by
    have h := Measure.markovChainLaw_map_shift_iterate (Measure.dirac u) (latticeWalk d) 1
    rw [Function.iterate_one, pow_one, Measure.dirac_bind (Kernel.measurable _) u] at h; exact h
  have hae_eq : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)),
      g ω = g (shift (Fin d → ℤ) ω) := by
    have hfin : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)),
        boxExitTime B ω < ⊤ := by
      rw [markovChainLaw_latticeWalk_eq]
      exact ae_boxExitTime_lt_top (n := L - 1) (m := 1) le_rfl
        (isSymmetricBoxStep_latticeStepMeasure d) hu
    filter_upwards [markovChainLaw_dirac_ae_apply_zero (latticeWalk d) u, hfin] with ω h0 hlt
    have hτ_pos : boxExitTime B ω ≠ 0 := fun h0τ ↦ by
      obtain ⟨k, hk0, hk_out⟩ := (boxExitTime_le_iff B ω 0).mp h0τ.le
      rw [Nat.le_zero.mp hk0] at hk_out; exact hk_out (h0 ▸ hu)
    cases hτ : boxExitTime B ω with
    | top => exact absurd hτ hlt.ne
    | coe t =>
      cases t with
      | zero => exact absurd hτ hτ_pos
      | succ s =>
        have hs_shift : boxExitTime B (shift (Fin d → ℤ) ω) = (s : ℕ∞) := by
          have hall : ∀ k ≤ s, ω k ∈ B :=
            (lt_boxExitTime_iff B ω s).mp (hτ ▸ by exact_mod_cast Nat.lt_succ_self s)
          have hout : ω (s + 1) ∉ B := by
            obtain ⟨k, hks, hkout⟩ := (boxExitTime_le_iff B ω (s + 1)).mp hτ.le
            have : k = s + 1 := by by_contra hne; exact hkout (hall k (by omega))
            exact this ▸ hkout
          refine le_antisymm
            ((boxExitTime_le_iff B _ s).mpr ⟨s, le_rfl, by simpa [shift_apply, Nat.add_comm]⟩)
            ((le_boxExitTime_iff B _ s).mpr fun k hk ↦ by
              simpa [shift_apply, Nat.add_comm] using hall (k + 1) (by omega))
        simp only [g, hτ, hs_shift, ENat.toNat_natCast, shift_apply]
  have hint_pt (w : Fin d → ℤ) (hw : intLInfNorm w ≤ L) :
      Integrable g (markovChainLaw (Measure.dirac w) (latticeWalk d)) := by
    refine Integrable.of_bound hmeas_g.aestronglyMeasurable M ?_
    have hae_exit : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac w) (latticeWalk d)),
        intLInfNorm (ω (boxExitTime B ω).toNat) ≤ L := by
      rw [markovChainLaw_latticeWalk_eq]
      have h0 := ae_intLInfNorm_exit_le (n := L - 1) (m := 1)
        (isSymmetricBoxStep_latticeStepMeasure d) (by omega : intLInfNorm w ≤ L - 1 + 1)
      simpa [show L - 1 + 1 = L by omega] using h0
    filter_upwards [hae_exit] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hfM _ hω
  have hnorm_pm (i : Fin d) (b : Bool) : intLInfNorm (u + latticeSignedBasis d (i, b)) ≤ L :=
    (intLInfNorm_add_le _ _).trans (by rw [intLInfNorm_latticeSignedBasis]; omega)
  have hlaw_sum : markovChainLaw (latticeWalk d u) (latticeWalk d) =
      (2 * (d : ℝ≥0∞))⁻¹ • ∑ i : Fin d,
        (markovChainLaw (Measure.dirac (u + Pi.single i 1)) (latticeWalk d) +
          markovChainLaw (Measure.dirac (u - Pi.single i 1)) (latticeWalk d)) := by
    rw [Measure.markovChainLaw_eq_comp, latticeWalk_apply_eq_sum, Measure.comp_smul]
    congr 1; ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_finsetSum_measure, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_add_measure, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
      lintegral_dirac' _ (Kernel.measurable_coe _ hs), Kernel.markovChainKernel_apply,
      Kernel.markovChainKernel_apply, add_apply]
  have hint_pair (i : Fin d) :
      Integrable g (markovChainLaw (Measure.dirac (u + Pi.single i 1)) (latticeWalk d)) ∧
        Integrable g (markovChainLaw (Measure.dirac (u - Pi.single i 1)) (latticeWalk d)) :=
    ⟨hint_pt _ (by simpa [latticeSignedBasis_true] using hnorm_pm i true),
      hint_pt _ (by simpa [latticeSignedBasis_false, sub_eq_add_neg] using hnorm_pm i false)⟩
  calc ∫ ω, g ω ∂(markovChainLaw (Measure.dirac u) (latticeWalk d))
      = ∫ ω, g ω ∂(markovChainLaw (latticeWalk d u) (latticeWalk d)) := by
        have hms : Measurable (shift (Fin d → ℤ)) := by
          simpa only [Function.iterate_one] using measurable_shift_iterate (α := Fin d → ℤ) 1
        rw [integral_congr_ae hae_eq, ← integral_map hms.aemeasurable hmeas_g.aestronglyMeasurable,
          hPu_shift]
    _ = (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
          (∫ ω, g ω ∂(markovChainLaw (Measure.dirac (u + Pi.single i 1)) (latticeWalk d)) +
            ∫ ω, g ω ∂(markovChainLaw (Measure.dirac (u - Pi.single i 1)) (latticeWalk d))) := by
        rw [hlaw_sum, integral_smul_measure,
          integral_finsetSum_measure fun i _ ↦ (hint_pair i).1.add_measure (hint_pair i).2]
        simp only [smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
          ENNReal.toReal_natCast, one_div]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦
          integral_add_measure (hint_pair i).1 (hint_pair i).2

/-- **Simple random walk exit-law oscillation decay**: for every dimension `d ≥ 1`, inner box
radius `ℓ ≥ 1`, and tolerance `η > 0`, there exists `L₀ > ℓ` such that for all `L ≥ L₀`, all
nonnegative functions `f` bounded by `M` on `Λ_L`, and all `u, v ∈ Λ_ℓ`,
`|𝔼_u[f(X_{τ_L})] - 𝔼_v[f(X_{τ_L})]| ≤ η * M`, where `τ_L` is the first exit time from `Λ_{L-1}`. -/
theorem exists_srw_boxExit_osc_le (d ℓ : ℕ) [NeZero d] (hℓ : 1 ≤ ℓ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ℓ < L₀ ∧ ∀ L ≥ L₀,
      ∀ (f : (Fin d → ℤ) → ℝ) (M : ℝ), 0 ≤ M →
        (∀ w, 0 ≤ f w) → (∀ w, intLInfNorm w ≤ L → f w ≤ M) →
      ∀ (u v : Fin d → ℤ), intLInfNorm u ≤ ℓ → intLInfNorm v ≤ ℓ →
        |∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
            ∂(markovChainLaw (Measure.dirac u) (latticeWalk d)) -
          ∫ ω, f (ω (boxExitTime {x : Fin d → ℤ | intLInfNorm x ≤ L - 1} ω).toNat)
            ∂(markovChainLaw (Measure.dirac v) (latticeWalk d))| ≤ η * M := by
  let K : ℝ := 8 * (d : ℝ) * (ℓ : ℝ) * Real.sqrt (d : ℝ)
  let L₀ : ℕ := (ℓ + 3) + Nat.ceil ((K / η) ^ 2)
  refine ⟨L₀, by omega, fun L hL f M hM hf0 hfM u v hu hv ↦ ?_⟩
  let B : Set (Fin d → ℤ) := {x | intLInfNorm x ≤ L - 1}
  let E (x : Fin d → ℤ) : ℝ :=
    ∫ ω, f (ω (boxExitTime B ω).toNat) ∂(markovChainLaw (Measure.dirac x) (latticeWalk d))
  have hRL : (ℓ + 1) + 2 ≤ L := by omega
  have hN_pos : (0 : ℝ) < ((L - (ℓ + 1) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_div_le : K / Real.sqrt ((L - (ℓ + 1) - 1 : ℕ) : ℝ) ≤ η := by
    have hN_ge : (K / η) ^ 2 ≤ ((L - (ℓ + 1) - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
    have hsqrt_ge : K / η ≤ Real.sqrt ((L - (ℓ + 1) - 1 : ℕ) : ℝ) := by
      have := Real.sqrt_le_sqrt hN_ge; rwa [Real.sqrt_sq (by positivity)] at this
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)]; linarith [(div_le_iff₀ hη).mp hsqrt_ge]
  have hsame (x y : Fin d → ℤ) (hx : intLInfNorm x ≤ ℓ + 1) (hy : intLInfNorm y ≤ ℓ + 1)
      (hpar : Even (∑ i : Fin d, (x i - y i))) : |E x - E y| ≤ η * M := by
    have hdist_le : (intL1Dist x y : ℝ) ≤ 4 * (d : ℝ) * (ℓ : ℝ) := by
      have hinf : intLInfDist x y ≤ 4 * ℓ := by
        rw [intLInfDist_def, sub_eq_add_neg]
        exact ((intLInfNorm_add_le x (-y)).trans (by rw [intLInfNorm_neg])).trans (by omega)
      have hnat : intL1Dist x y ≤ 4 * d * ℓ :=
        (intL1Dist_le_mul_intLInfDist x y).trans ((Nat.mul_le_mul_left d hinf).trans_eq (by ring))
      exact_mod_cast hnat
    calc |E x - E y|
        ≤ (intL1Dist x y : ℝ) *
            (2 * Real.sqrt (d : ℝ) / Real.sqrt ((L - (ℓ + 1) - 1 : ℕ) : ℝ) * M) :=
          srw_exit_diff_le_same_parity hRL hM hf0 hfM hx hy hpar
      _ ≤ (K / Real.sqrt ((L - (ℓ + 1) - 1 : ℕ) : ℝ)) * M :=
          (mul_le_mul_of_nonneg_right hdist_le (by positivity)).trans_eq (by dsimp [K]; ring)
      _ ≤ η * M := mul_le_mul_of_nonneg_right hK_div_le hM
  by_cases hpar : Even (∑ i : Fin d, (u i - v i))
  · exact hsame u v (hu.trans (Nat.le_succ ℓ)) (hv.trans (Nat.le_succ ℓ)) hpar
  · have hmarkov : E u = (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
        (E (u + Pi.single i 1) + E (u - Pi.single i 1)) :=
      srw_exit_one_step_markov (by omega) hf0 hfM (hu.trans (by omega))
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hnbr (i : Fin d) (b : Bool) : |E (u + latticeSignedBasis d (i, b)) - E v| ≤ η * M := by
      refine hsame _ v ((intLInfNorm_add_le _ _).trans
        (by rw [intLInfNorm_latticeSignedBasis]; omega)) (hv.trans (Nat.le_succ ℓ)) ?_
      rw [show ∑ k : Fin d, ((u + latticeSignedBasis d (i, b)) k - v k) =
            (∑ k : Fin d, (u k - v k)) + ∑ k : Fin d, latticeSignedBasis d (i, b) k by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [Pi.add_apply]; ring,
        sum_latticeSignedBasis]
      rcases Int.not_even_iff_odd.mp hpar with ⟨m, hm⟩
      cases b <;> [exact ⟨m, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩;
        exact ⟨m + 1, by simp only [↓reduceIte]; omega⟩]
    change |E u - E v| ≤ η * M
    rw [show E u - E v = (1 / (2 * (d : ℝ))) * ∑ i : Fin d,
          ((E (u + Pi.single i 1) - E v) + (E (u - Pi.single i 1) - E v)) by
        rw [hmarkov]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; ring,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))]
    calc (1 / (2 * (d : ℝ))) *
            |∑ i : Fin d, ((E (u + Pi.single i 1) - E v) + (E (u - Pi.single i 1) - E v))|
        ≤ (1 / (2 * (d : ℝ))) * ∑ _i : Fin d, (η * M + η * M) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
            fun i _ ↦ (abs_add_le _ _).trans (add_le_add
              (by simpa [latticeSignedBasis_true] using hnbr i true)
              (by simpa [latticeSignedBasis_false, sub_eq_add_neg] using hnbr i false))))
            (by positivity)
      _ = η * M := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp; ring

end SRWExitOscillation

end ProbabilityTheory
