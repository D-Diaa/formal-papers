module

public import PaperLib.Dynamics.Ergodic.SpectralMultiplicity.CyclicSpectralIsometry
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Maximal Spectral Measures and the Hahn–Hellinger Theorem on `UnitAddCircle`

For a unitary operator `U : H →L[ℂ] H` (`hU : U ∈ unitary (H →L[ℂ] H)`) on a separable complex
Hilbert space `H` (`[SecondCountableTopology H]`), this module constructs the maximal spectral
measure `PaperLib.MeasureTheory.unitaryMaximalSpectralMeasure U hU`, defines the Borel spectral
multiplicity `PaperLib.MeasureTheory.unitaryMultiplicity U hU : UnitAddCircle → ℕ∞`, proves the
Hahn–Hellinger nested-set classification `PaperLib.MeasureTheory.hahnHellingerEquiv U hU`,
and establishes uniqueness and unitary invariance of spectral multiplicity.

## Main declarations

- Maximal spectral measure and spectral multiplicity (`PaperLib.MeasureTheory`):
  `unitaryMaximalSeq`, `norm_unitaryMaximalSeq_le`, `summable_unitaryMaximalSeq`,
  `unitaryMaximalSeq_zpow_orthog`, `unitaryMaximalSeq_proj_orthog`,
  `iSup_unitaryCyclicSubspace_unitaryMaximalSeq`, `unitaryMaximalVector`,
  `unitaryMaximalSpectralMeasure`, `unitaryMaximalSpectralMeasure_eq_sum`,
  `unitaryMaximalSpectralMeasure_eq_zero_iff_proj_eq_zero`,
  `unitarySpectralMeasure_absolutelyContinuous_maximal`,
  `absolutelyContinuous_unitaryMaximalSpectralMeasure_iff`,
  `unitaryMaximalSpectralMeasure_intertwine`, `unitaryRnSupport`, `measurableSet_unitaryRnSupport`,
  `unitaryMultiplicity`, `unitaryMultiplicityLevel`, `antitone_unitaryMultiplicityLevel`,
  `measurableSet_unitaryMultiplicityLevel`, `measurable_unitaryMultiplicity`,
  `ae_one_le_unitaryMultiplicity`, `card_unitaryMultiplicityLevel`.
- Hahn–Hellinger nested-set equivalence and uniqueness (`PaperLib.MeasureTheory`):
  `hahnHellingerEquiv`, `hahnHellingerEquiv_apply_unitary`,
  `ae_le_unitaryMultiplicity_of_orthogonal_cyclic`, `unitaryMultiplicity_ae_eq_of_hahnHellinger`,
  `unitaryMultiplicity_intertwine_ae_eq`.

## References

- P. R. Halmos, *Introduction to Hilbert Space: And the Theory of Spectral Multiplicity*,
  AMS Chelsea Publishing (1998), ISBN `978-0-8218-1378-2`.
- M. G. Nadkarni, *Spectral Theory of Dynamical Systems*, Birkhäuser (1998),
  DOI `10.1007/978-3-0348-8841-7`.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I (1972),
  DOI `10.1016/b978-0-12-585001-8.x5001-6`.
- I. P. Cornfeld, S. V. Fomin, and Y. G. Sinai, *Ergodic Theory*, Springer (1982),
  DOI `10.1007/978-1-4615-6927-5`.
-/

public section
noncomputable section
open _root_.MeasureTheory Filter Function Set TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace
namespace PaperLib.MeasureTheory
private lemma norm_fourier_int (k : ℤ) (θ : UnitAddCircle) : ‖fourier k θ‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _
private lemma withDensity_enorm_sq_univ {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f : Lp ℂ 2 ν) : (ν.withDensity fun x ↦ ‖(f : X → ℂ) x‖ₑ ^ 2) Set.univ = ‖f‖ₑ ^ 2 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]
  exact lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]
private lemma integral_fourier_withDensity_enorm_sq {ν : Measure UnitAddCircle}
    (f : Lp ℂ 2 ν) (k : ℤ) :
    ∫ θ, fourier k θ ∂(ν.withDensity fun θ ↦ ‖(f : UnitAddCircle → ℂ) θ‖ₑ ^ 2) =
      ⟪fourierMulLp ν (-k) f, f⟫_ℂ := by
  let w : UnitAddCircle → ℝ≥0∞ := fun θ ↦ ‖(f : UnitAddCircle → ℂ) θ‖ₑ ^ 2
  have hw_meas : AEMeasurable w ν :=
    ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2).aemeasurable
  have hw_lt_top : ∀ᵐ θ ∂ν, w θ < ∞ := Eventually.of_forall fun _ ↦ by simp [w, eNorm_lt_top]
  rw [L2.inner_def, integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt_top]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierMulLp ν (-k) f] with θ hθ
  dsimp only [w]
  simp only [RCLike.inner_apply, hθ, map_mul, ← fourier_neg, neg_neg, Complex.real_smul,
    ENNReal.toReal_pow, toReal_eNorm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-! ### 3. Maximal spectral measure and spectral multiplicity -/

section MaximalSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private def unitaryMaximalStep (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) (rec : ∀ k, k < n → H) : H :=
  have : Nonempty H := ⟨0⟩
  let M : Submodule ℂ H :=
    (⨆ k : Fin n, unitaryCyclicSubspace U hU (rec k.1 k.2)).topologicalClosure
  have hM : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace ↥M := hM.completeSpace_coe
  let w := TopologicalSpace.denseSeq H n - M.starProjection (TopologicalSpace.denseSeq H n)
  (((2 : ℝ)⁻¹ ^ n * (‖w‖ + 1)⁻¹ : ℝ) : ℂ) • w
/-- Inductive orthogonalized sequence `u : ℕ → H` on `[SecondCountableTopology H]` with
`‖u n‖ ≤ 2⁻ⁿ`, pairwise orthogonal cyclic subspaces, and dense linear span. -/
def unitaryMaximalSeq (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) : H :=
  WellFounded.fix Nat.lt_wfRel.wf (unitaryMaximalStep U hU) n
private lemma unitaryMaximalSeq_eq (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) :
    unitaryMaximalSeq U hU n =
      unitaryMaximalStep U hU n (fun k _ ↦ unitaryMaximalSeq U hU k) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (unitaryMaximalStep U hU) n
/-- Geometric norm bound `‖unitaryMaximalSeq U hU n‖ ≤ (2 : ℝ)⁻¹ ^ n`. -/
theorem norm_unitaryMaximalSeq_le (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) :
    ‖unitaryMaximalSeq U hU n‖ ≤ (2 : ℝ)⁻¹ ^ n := by
  rw [unitaryMaximalSeq_eq]; dsimp only [unitaryMaximalStep]
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_of_le_one_right (by positivity) (inv_mul_le_one_of_le₀ ?_ (by positivity))
  linarith [norm_nonneg
    (let _ : Nonempty H := ⟨0⟩
     let M : Submodule ℂ H :=
       (⨆ k : Fin n, unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU k.1)).topologicalClosure
     let _ : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
     TopologicalSpace.denseSeq H n - M.starProjection (TopologicalSpace.denseSeq H n))]
/-- `PaperLib.MeasureTheory.unitaryMaximalSeq U hU` is summable in `H`. -/
theorem summable_unitaryMaximalSeq (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] : Summable (unitaryMaximalSeq U hU) :=
  .of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_unitaryMaximalSeq_le U hU n).trans_eq (by rw [inv_pow, one_div_pow, one_div]))
    summable_geometric_two
/-- Pairwise cyclic orthogonality of `PaperLib.MeasureTheory.unitaryMaximalSeq U hU`. -/
theorem unitaryMaximalSeq_zpow_orthog (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] {m n : ℕ} (hmn : m ≠ n) (k : ℤ) :
    ⟪unitaryMaximalSeq U hU m,
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H)
        (unitaryMaximalSeq U hU n)⟫_ℂ = 0 := by
  have hlt : ∀ {a b : ℕ}, a < b → ∀ r : ℤ,
      ⟪unitaryMaximalSeq U hU a,
        (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ r : unitary _) : H →L[ℂ] H)
          (unitaryMaximalSeq U hU b)⟫_ℂ = 0 := by
    intro a b hab r; rw [unitaryMaximalSeq_eq U hU b]
    have : Nonempty H := ⟨0⟩
    let M : Submodule ℂ H :=
      (⨆ i : Fin b, unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU i.1)).topologicalClosure
    let _ : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let w := TopologicalSpace.denseSeq H b - M.starProjection (TopologicalSpace.denseSeq H b)
    change ⟪unitaryMaximalSeq U hU a,
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ r : unitary _) : H →L[ℂ] H)
        ((((2 : ℝ)⁻¹ ^ b * (‖w‖ + 1)⁻¹ : ℝ) : ℂ) • w)⟫_ℂ = 0
    rw [map_smul, inner_smul_right]
    let ur : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ r
    have hur_inv : (ur⁻¹ : unitary (H →L[ℂ] H)) = ⟨U, hU⟩ ^ (-r) := (zpow_neg _ r).symm
    have hmem : ((ur⁻¹ : unitary _) : H →L[ℂ] H) (unitaryMaximalSeq U hU a) ∈ M := by
      rw [hur_inv]
      exact Submodule.le_topologicalClosure _ <| Submodule.mem_iSup_of_mem (⟨a, hab⟩ : Fin b)
        (zpow_mem_unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU a) (-r))
    have hinner : ⟪unitaryMaximalSeq U hU a, (ur : H →L[ℂ] H) w⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← Unitary.coe_star, Unitary.star_eq_inv]
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _) _ hmem
    change _ * ⟪unitaryMaximalSeq U hU a, (ur : H →L[ℂ] H) w⟫_ℂ = 0
    rw [hinner, mul_zero]
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt h k
  · exact absurd rfl hmn
  · let uk : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ k
    change ⟪unitaryMaximalSeq U hU m, (uk : H →L[ℂ] H) (unitaryMaximalSeq U hU n)⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← Unitary.coe_star, Unitary.star_eq_inv, ← inner_conj_symm _ (unitaryMaximalSeq U hU n)]
    simpa [uk] using congrArg star (hlt h (-k))
/-- Pairwise PVM-projection orthogonality of `PaperLib.MeasureTheory.unitaryMaximalSeq U hU`. -/
theorem unitaryMaximalSeq_proj_orthog (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] {m n : ℕ} (hmn : m ≠ n) (B₁ B₂ : Set UnitAddCircle)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    ⟪(unitaryAddCirclePVM U hU).proj B₁ hB₁ (unitaryMaximalSeq U hU m),
      (unitaryAddCirclePVM U hU).proj B₂ hB₂ (unitaryMaximalSeq U hU n)⟫_ℂ = 0 := by
  have h1 := cyclicSpectralIsometry_indicatorConstLp U hU (unitaryMaximalSeq U hU m) hB₁
    (measure_ne_top _ B₁) 1
  have h2 := cyclicSpectralIsometry_indicatorConstLp U hU (unitaryMaximalSeq U hU n) hB₂
    (measure_ne_top _ B₂) 1
  rw [one_smul] at h1 h2; rw [← h1, ← h2]
  exact inner_cyclicSpectralIsometry_eq_zero_of_zpow_orthog U hU
    (unitaryMaximalSeq_zpow_orthog U hU hmn) _ _
/-- The cyclic subspaces generated by `unitaryMaximalSeq U hU` span a dense subspace of `H`. -/
theorem iSup_unitaryCyclicSubspace_unitaryMaximalSeq (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] :
    (⨆ n : ℕ, unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU n)).topologicalClosure = ⊤ := by
  have : Nonempty H := ⟨0⟩
  let S := (⨆ n : ℕ, unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU n)).topologicalClosure
  have hS_closed : IsClosed (S : Set H) := Submodule.isClosed_topologicalClosure _
  have hmem (n : ℕ) : TopologicalSpace.denseSeq H n ∈ S := by
    have heq := unitaryMaximalSeq_eq U hU n
    let M : Submodule ℂ H :=
      (⨆ i : Fin n, unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU i.1)).topologicalClosure
    let _ : CompleteSpace ↥M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    let x := TopologicalSpace.denseSeq H n
    let w := x - M.starProjection x
    let c : ℝ := (2 : ℝ)⁻¹ ^ n * (‖w‖ + 1)⁻¹
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hw : w = (c : ℂ)⁻¹ • unitaryMaximalSeq U hU n := by
      rw [heq]; change w = (c : ℂ)⁻¹ • ((c : ℂ) • w)
      rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hwS : w ∈ S := hw ▸ S.smul_mem _ (Submodule.le_topologicalClosure _
      (Submodule.mem_iSup_of_mem n (self_mem_unitaryCyclicSubspace U hU _)))
    have hMS : M ≤ S := Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦
      (le_iSup (fun m : ℕ ↦ unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU m)) i.1).trans
        (Submodule.le_topologicalClosure _)) hS_closed
    have hx_eq : TopologicalSpace.denseSeq H n =
        (M.starProjection (TopologicalSpace.denseSeq H n) : H) + w := (add_sub_cancel _ _).symm
    rw [hx_eq]
    exact S.add_mem (hMS (Submodule.starProjection_apply_mem M x)) hwS
  rw [eq_top_iff]; intro y _
  exact hS_closed.closure_subset (closure_mono (range_subset_iff.mpr hmem)
    (TopologicalSpace.denseRange_denseSeq H y))
/-- The **maximal spectral vector** `∑' n, unitaryMaximalSeq U hU n` on separable `H`. -/
def unitaryMaximalVector (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] : H :=
  ∑' n : ℕ, unitaryMaximalSeq U hU n
/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryMaximalVector`. -/
lemma unitaryMaximalVector_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    unitaryMaximalVector U hU = ∑' n : ℕ, unitaryMaximalSeq U hU n := by rfl
/-- The **maximal spectral measure** on `UnitAddCircle` of `U` on `[SecondCountableTopology H]`. -/
def unitaryMaximalSpectralMeasure (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] : Measure UnitAddCircle :=
  unitarySpectralMeasure U hU (unitaryMaximalVector U hU)
/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryMaximalSpectralMeasure`. -/
lemma unitaryMaximalSpectralMeasure_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    unitaryMaximalSpectralMeasure U hU =
      unitarySpectralMeasure U hU (unitaryMaximalVector U hU) := by rfl

instance instIsFiniteMeasureUnitaryMaximalSpectralMeasure (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] :
    IsFiniteMeasure (unitaryMaximalSpectralMeasure U hU) := by
  rw [unitaryMaximalSpectralMeasure_def]; infer_instance
/-- `unitaryMaximalSpectralMeasure U hU` equals the countable sum of the scalar spectral measures
along `unitaryMaximalSeq U hU`. -/
theorem unitaryMaximalSpectralMeasure_eq_sum (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    unitaryMaximalSpectralMeasure U hU =
      Measure.sum (fun n : ℕ ↦ unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)) := by
  ext B hB
  let P := unitaryAddCirclePVM U hU
  let u := unitaryMaximalSeq U hU
  let v := unitaryMaximalVector U hU
  rw [Measure.sum_apply _ hB, unitaryMaximalSpectralMeasure_def]
  have hhas : HasSum (fun n ↦ P.proj B hB (u n)) (P.proj B hB v) :=
    (summable_unitaryMaximalSeq U hU).hasSum.map (P.proj B hB) (P.proj B hB).continuous
  have hpyth (N : ℕ) :
      ‖∑ k ∈ Finset.range N, P.proj B hB (u k)‖ ^ 2 =
        ∑ k ∈ Finset.range N, ‖P.proj B hB (u k)‖ ^ 2 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
      have horth : ⟪∑ k ∈ Finset.range N, P.proj B hB (u k), P.proj B hB (u N)⟫_ℂ = 0 := by
        rw [sum_inner]
        exact Finset.sum_eq_zero fun k hk ↦
          unitaryMaximalSeq_proj_orthog U hU (Finset.mem_range.mp hk).ne B B hB hB
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hlim_enn : Tendsto (fun N ↦ ENNReal.ofReal (∑ k ∈ Finset.range N, ‖P.proj B hB (u k)‖ ^ 2))
      atTop (𝓝 (ENNReal.ofReal (‖P.proj B hB v‖ ^ 2))) := by
    simp_rw [← hpyth]
    exact (ENNReal.continuous_ofReal.tendsto _).comp
      (((continuous_pow 2).comp continuous_norm).tendsto _ |>.comp hhas.tendsto_sum_nat)
  have hterm (ξ : H) : ENNReal.ofReal (‖P.proj B hB ξ‖ ^ 2) = unitarySpectralMeasure U hU ξ B := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← P.diag_univ,
      P.diag_proj hB ξ, Measure.restrict_apply_univ, unitarySpectralMeasure_def]
  have hlim_meas : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, unitarySpectralMeasure U hU (u k) B)
      atTop (𝓝 (unitarySpectralMeasure U hU v B)) := by
    rw [← hterm v]
    exact hlim_enn.congr fun N ↦ by
      simp only [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, hterm]
  exact tendsto_nhds_unique hlim_meas (ENNReal.tendsto_nat_tsum _)
/-- A measurable set `B` has zero `unitaryMaximalSpectralMeasure` iff its spectral projection
vanishes. -/
theorem unitaryMaximalSpectralMeasure_eq_zero_iff_proj_eq_zero (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] {B : Set UnitAddCircle}
    (hB : MeasurableSet B) :
    unitaryMaximalSpectralMeasure U hU B = 0 ↔ (unitaryAddCirclePVM U hU).proj B hB = 0 := by
  let P := unitaryAddCirclePVM U hU
  refine ⟨fun h0 ↦ ?_, fun hproj ↦ ?_⟩
  · rw [unitaryMaximalSpectralMeasure_eq_sum, Measure.sum_apply _ hB, tsum_eq_zero_iff] at h0
    have hker_n (n : ℕ) :
        unitaryCyclicSubspace U hU (unitaryMaximalSeq U hU n) ≤ (P.proj B hB).ker := by
      rw [unitaryCyclicSubspace_eq_topologicalClosure_span_proj]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (P.proj B hB).isClosed_ker
      rintro _ ⟨B', hB', rfl⟩; rw [SetLike.mem_coe, LinearMap.mem_ker]
      have h0n : (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)) B = 0 := h0 n
      rw [unitarySpectralMeasure_def] at h0n
      change P.proj B hB (P.proj B' hB' (unitaryMaximalSeq U hU n)) = 0
      rw [← mul_apply_eq_comp, P.proj_mul_comm B B' hB hB', mul_apply_eq_comp,
        (pvm_diag_apply_eq_zero_iff P hB _).mp h0n, map_zero]
    have htop : (⊤ : Submodule ℂ H) ≤ (P.proj B hB).ker := by
      rw [← iSup_unitaryCyclicSubspace_unitaryMaximalSeq U hU]
      exact Submodule.topologicalClosure_minimal _ (iSup_le hker_n) (P.proj B hB).isClosed_ker
    ext ξ; exact LinearMap.mem_ker.mp (htop (Submodule.mem_top : ξ ∈ ⊤))
  · rw [unitaryMaximalSpectralMeasure_def, unitarySpectralMeasure_def,
      pvm_diag_apply_eq_zero_iff P hB, hproj, zero_apply]
/-- Every scalar spectral measure `unitarySpectralMeasure U hU ξ` is absolutely continuous with
respect to `unitaryMaximalSpectralMeasure U hU`. -/
theorem unitarySpectralMeasure_absolutelyContinuous_maximal (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (ξ : H) :
    unitarySpectralMeasure U hU ξ ≪ unitaryMaximalSpectralMeasure U hU :=
  Measure.AbsolutelyContinuous.mk fun _ hB h0 ↦ by
    rw [unitarySpectralMeasure_def, pvm_diag_apply_eq_zero_iff (unitaryAddCirclePVM U hU) hB,
      (unitaryMaximalSpectralMeasure_eq_zero_iff_proj_eq_zero U hU hB).mp h0,
      zero_apply]
/-- A measure `ν` dominates `unitaryMaximalSpectralMeasure U hU` iff it dominates every scalar
spectral measure `unitarySpectralMeasure U hU ξ`. -/
theorem absolutelyContinuous_unitaryMaximalSpectralMeasure_iff (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (ν : Measure UnitAddCircle) :
    unitaryMaximalSpectralMeasure U hU ≪ ν ↔
      ∀ ξ : H, unitarySpectralMeasure U hU ξ ≪ ν :=
  ⟨fun h ξ ↦ (unitarySpectralMeasure_absolutelyContinuous_maximal U hU ξ).trans h,
    fun h ↦ h (unitaryMaximalVector U hU)⟩
/-- Under a unitary intertwiner `V : H₁ ≃ₗᵢ[ℂ] H₂`, the maximal spectral measures of `U₁` and `U₂`
are mutually absolutely continuous. -/
theorem unitaryMaximalSpectralMeasure_intertwine {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SecondCountableTopology H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] {U₁ : H₁ →L[ℂ] H₁} (hU₁ : U₁ ∈ unitary (H₁ →L[ℂ] H₁))
    {U₂ : H₂ →L[ℂ] H₂} (hU₂ : U₂ ∈ unitary (H₂ →L[ℂ] H₂)) (V : H₁ ≃ₗᵢ[ℂ] H₂)
    (hV : ∀ x, V (U₁ x) = U₂ (V x)) :
    unitaryMaximalSpectralMeasure U₁ hU₁ ≪ unitaryMaximalSpectralMeasure U₂ hU₂ ∧
      unitaryMaximalSpectralMeasure U₂ hU₂ ≪ unitaryMaximalSpectralMeasure U₁ hU₁ := by
  refine ⟨(absolutelyContinuous_unitaryMaximalSpectralMeasure_iff U₁ hU₁ _).mpr fun ξ₁ ↦ ?_,
    (absolutelyContinuous_unitaryMaximalSpectralMeasure_iff U₂ hU₂ _).mpr fun ξ₂ ↦ ?_⟩
  · rw [← unitarySpectralMeasure_intertwine hU₁ hU₂ V hV ξ₁]
    exact unitarySpectralMeasure_absolutelyContinuous_maximal U₂ hU₂ (V ξ₁)
  · have hVsymm : ∀ y, V.symm (U₂ y) = U₁ (V.symm y) := fun y ↦
      V.injective (by rw [V.apply_symm_apply, hV, V.apply_symm_apply])
    rw [← unitarySpectralMeasure_intertwine hU₂ hU₁ V.symm hVsymm ξ₂]
    exact unitarySpectralMeasure_absolutelyContinuous_maximal U₁ hU₁ (V.symm ξ₂)
/-- Borel Radon–Nikodym support set of `unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)`
with respect to `unitaryMaximalSpectralMeasure U hU`. -/
def unitaryRnSupport (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) : Set UnitAddCircle :=
  {θ : UnitAddCircle |
    0 < (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
      (unitaryMaximalSpectralMeasure U hU) θ ∧
    (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
      (unitaryMaximalSpectralMeasure U hU) θ < ∞}
/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryRnSupport`. -/
lemma unitaryRnSupport_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) :
    unitaryRnSupport U hU n =
      {θ : UnitAddCircle |
        0 < (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
          (unitaryMaximalSpectralMeasure U hU) θ ∧
        (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
          (unitaryMaximalSpectralMeasure U hU) θ < ∞} := by rfl
/-- Membership characterization for `PaperLib.MeasureTheory.unitaryRnSupport`. -/
@[grind =]
lemma mem_unitaryRnSupport_iff {U : H →L[ℂ] H} {hU : U ∈ unitary (H →L[ℂ] H)}
    [SecondCountableTopology H] {n : ℕ} {θ : UnitAddCircle} :
    θ ∈ unitaryRnSupport U hU n ↔
      0 < (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
        (unitaryMaximalSpectralMeasure U hU) θ ∧
      (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
        (unitaryMaximalSpectralMeasure U hU) θ < ∞ := Iff.rfl

/-- Every `unitaryRnSupport U hU n` is Borel measurable. -/
theorem measurableSet_unitaryRnSupport (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) :
    MeasurableSet (unitaryRnSupport U hU n) :=
  (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).inter
    (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
private lemma unitarySpectralMeasure_seq_eq_restrict_withDensity (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (n : ℕ) :
    unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n) =
      ((unitaryMaximalSpectralMeasure U hU).restrict (unitaryRnSupport U hU n)).withDensity
        (fun θ ↦ ENNReal.ofReal
          (((unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv
            (unitaryMaximalSpectralMeasure U hU) θ).toReal)) := by
  let μn := unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)
  let σ := unitaryMaximalSpectralMeasure U hU
  let r := μn.rnDeriv σ
  have hac : μn ≪ σ := unitarySpectralMeasure_absolutelyContinuous_maximal U hU _
  rw [← withDensity_indicator (measurableSet_unitaryRnSupport U hU n)]; symm
  refine (withDensity_congr_ae ?_).trans (Measure.withDensity_rnDeriv_eq μn σ hac)
  filter_upwards [Measure.rnDeriv_lt_top μn σ] with θ htop
  by_cases hpos : 0 < r θ
  · have hm : θ ∈ unitaryRnSupport U hU n := ⟨hpos, htop⟩
    rw [Set.indicator_of_mem hm, ENNReal.ofReal_toReal htop.ne]
  · have hm : θ ∉ unitaryRnSupport U hU n := fun h ↦ hpos h.1
    have hr0 : μn.rnDeriv σ θ = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hpos)
    rw [Set.indicator_of_notMem hm, hr0]
private lemma unitarySpectralMeasure_seq_compl_rnSupport (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (n : ℕ) :
    unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n) (unitaryRnSupport U hU n)ᶜ = 0 := by
  rw [unitarySpectralMeasure_seq_eq_restrict_withDensity U hU n,
    withDensity_apply _ (measurableSet_unitaryRnSupport U hU n).compl,
    Measure.restrict_restrict (measurableSet_unitaryRnSupport U hU n).compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- The **spectral multiplicity function** `UnitAddCircle → ℕ∞` of `U` on
`[SecondCountableTopology H]`. -/
def unitaryMultiplicity (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (θ : UnitAddCircle) : ℕ∞ :=
  ENat.card {n : ℕ // θ ∈ unitaryRnSupport U hU n}

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryMultiplicity`. -/
lemma unitaryMultiplicity_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (θ : UnitAddCircle) :
    unitaryMultiplicity U hU θ = ENat.card {n : ℕ // θ ∈ unitaryRnSupport U hU n} := by rfl

/-- The `k`-th nested multiplicity level set `{θ | k + 1 ≤ unitaryMultiplicity U hU θ}`. -/
def unitaryMultiplicityLevel (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (k : ℕ) : Set UnitAddCircle :=
  {θ : UnitAddCircle | ((k + 1 : ℕ) : ℕ∞) ≤ unitaryMultiplicity U hU θ}

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryMultiplicityLevel`. -/
lemma unitaryMultiplicityLevel_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (k : ℕ) :
    unitaryMultiplicityLevel U hU k =
      {θ : UnitAddCircle | ((k + 1 : ℕ) : ℕ∞) ≤ unitaryMultiplicity U hU θ} := by rfl

/-- Membership characterization for `PaperLib.MeasureTheory.unitaryMultiplicityLevel`. -/
@[simp, grind =]
lemma mem_unitaryMultiplicityLevel_iff {U : H →L[ℂ] H} {hU : U ∈ unitary (H →L[ℂ] H)}
    [SecondCountableTopology H] {k : ℕ} {θ : UnitAddCircle} :
    θ ∈ unitaryMultiplicityLevel U hU k ↔ ((k + 1 : ℕ) : ℕ∞) ≤ unitaryMultiplicity U hU θ := Iff.rfl

/-- `unitaryMultiplicityLevel U hU` is antitone in `k`. -/
theorem antitone_unitaryMultiplicityLevel (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] : Antitone (unitaryMultiplicityLevel U hU) :=
  fun _ _ hkl _ (hθ : ((_ + 1 : ℕ) : ℕ∞) ≤ unitaryMultiplicity U hU _) ↦
    le_trans (Nat.cast_le.mpr (Nat.add_le_add_right hkl 1)) hθ
private lemma setOf_le_card_eq_iUnion {X : Type*} (A : ℕ → Set X) (k : ℕ) :
    {x : X | (k : ℕ∞) ≤ ENat.card {n : ℕ // x ∈ A n}} =
      ⋃ s : {s : Finset ℕ // s.card = k}, ⋂ n ∈ s.1, A n := by
  ext x; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter, Subtype.exists]
  constructor
  · intro hk
    by_cases hfin : ({n : ℕ | x ∈ A n}).Finite
    · have : Fintype {n : ℕ // x ∈ A n} := hfin.fintype
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hk
      have hcard_eq : Fintype.card {n : ℕ // x ∈ A n} = ({n : ℕ | x ∈ A n}).toFinset.card :=
        (Set.toFinset_card {n : ℕ | x ∈ A n}).symm
      rw [hcard_eq] at hk
      obtain ⟨s, hs_sub, rfl⟩ := Finset.exists_subset_card_eq hk
      exact ⟨s, rfl, fun n hn ↦ (Set.mem_toFinset (s := {n : ℕ | x ∈ A n})).mp (hs_sub hn)⟩
    · obtain ⟨s, hs_sub, rfl⟩ := Set.Infinite.exists_subset_card_eq hfin k
      exact ⟨s, rfl, fun n hn ↦ hs_sub hn⟩
  · rintro ⟨s, rfl, hs⟩
    have hinj : Injective (fun m : s ↦ (⟨m.1, hs m.1 m.2⟩ : {n : ℕ // x ∈ A n})) :=
      fun a b hab ↦ Subtype.ext (congrArg (Subtype.val : {n : ℕ // x ∈ A n} → ℕ) hab)
    simpa using ENat.card_le_card_of_injective hinj

/-- Every level set `unitaryMultiplicityLevel U hU k` is Borel measurable. -/
theorem measurableSet_unitaryMultiplicityLevel (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (k : ℕ) :
    MeasurableSet (unitaryMultiplicityLevel U hU k) := by
  change MeasurableSet {θ : UnitAddCircle |
    ((k + 1 : ℕ) : ℕ∞) ≤ ENat.card {n : ℕ // θ ∈ unitaryRnSupport U hU n}}
  rw [setOf_le_card_eq_iUnion]
  exact MeasurableSet.iUnion fun s ↦
    MeasurableSet.biInter s.1.countable_toSet fun n _ ↦ measurableSet_unitaryRnSupport U hU n

/-- `unitaryMultiplicity U hU` is Borel measurable into `ℕ∞`. -/
@[fun_prop]
theorem measurable_unitaryMultiplicity (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    Measurable (unitaryMultiplicity U hU) := by
  refine ENat.measurable_iff.mpr fun k ↦ ?_
  have hge (m : ℕ) : MeasurableSet {θ : UnitAddCircle | (m : ℕ∞) ≤ unitaryMultiplicity U hU θ} := by
    change MeasurableSet {θ : UnitAddCircle |
      (m : ℕ∞) ≤ ENat.card {n : ℕ // θ ∈ unitaryRnSupport U hU n}}
    rw [setOf_le_card_eq_iUnion]
    exact MeasurableSet.iUnion fun s ↦
      MeasurableSet.biInter s.1.countable_toSet fun n _ ↦ measurableSet_unitaryRnSupport U hU n
  have hpre : unitaryMultiplicity U hU ⁻¹' {(k : ℕ∞)} =
      {θ | (k : ℕ∞) ≤ unitaryMultiplicity U hU θ} \
        {θ | ((k + 1 : ℕ) : ℕ∞) ≤ unitaryMultiplicity U hU θ} := by
    ext θ; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq, not_le]
    cases h : unitaryMultiplicity U hU θ with
    | top => simp
    | coe m => norm_cast; omega
  rw [hpre]; exact (hge k).diff (hge (k + 1))

/-- Almost everywhere with respect to `unitaryMaximalSpectralMeasure U hU`, the spectral
multiplicity is at least `1`. -/
theorem ae_one_le_unitaryMultiplicity (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    ∀ᵐ θ ∂(unitaryMaximalSpectralMeasure U hU), 1 ≤ unitaryMultiplicity U hU θ := by
  rw [ae_iff]
  have hcompl : {θ : UnitAddCircle | ¬ 1 ≤ unitaryMultiplicity U hU θ} =
      (⋃ n : ℕ, unitaryRnSupport U hU n)ᶜ := by
    ext θ; simp [unitaryMultiplicity_def, ENat.one_le_card_iff_nonempty]
  rw [hcompl, unitaryMaximalSpectralMeasure_eq_sum,
    Measure.sum_apply _ (MeasurableSet.iUnion (measurableSet_unitaryRnSupport U hU)).compl,
    tsum_eq_zero_iff]
  exact fun n ↦ measure_mono_null (compl_subset_compl.mpr (subset_iUnion _ n))
    (unitarySpectralMeasure_seq_compl_rnSupport U hU n)
private lemma card_antitone_ge_iff {X : Type*} {D : ℕ → Set X} (hanti : Antitone D) (x : X)
    (k : ℕ) : ((k + 1 : ℕ) : ℕ∞) ≤ ENat.card {m : ℕ // x ∈ D m} ↔ x ∈ D k := by
  constructor
  · intro hk; by_contra hnot
    have hinj : Injective (fun m : {m : ℕ // x ∈ D m} ↦
        (⟨m.1, lt_of_not_ge fun hge ↦ hnot (hanti hge m.2)⟩ : Fin k)) :=
      fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hle : ENat.card {m : ℕ // x ∈ D m} ≤ (k : ℕ∞) := by
      simpa using ENat.card_le_card_of_injective hinj
    exact absurd (hk.trans hle) (by norm_cast; omega)
  · intro hx
    have hinj : Injective (fun i : Fin (k + 1) ↦
        (⟨i.1, hanti (Nat.lt_succ_iff.mp i.2) hx⟩ : {m : ℕ // x ∈ D m})) :=
      fun a b hab ↦ Fin.ext (congrArg Subtype.val hab)
    simpa using ENat.card_le_card_of_injective hinj
private lemma enat_eq_of_forall_add_one_le_iff {a b : ℕ∞}
    (h : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ a ↔ ((k + 1 : ℕ) : ℕ∞) ≤ b) : a = b := by
  have hle {x y : ℕ∞} (hxy : ∀ k : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ x → ((k + 1 : ℕ) : ℕ∞) ≤ y) :
      x ≤ y := by
    cases x with
    | top =>
      rw [top_le_iff, ENat.eq_top_iff_forall_ne]; intro m
      have hm := hxy m le_top
      cases y with
      | top => exact ENat.natCast_ne_top m
      | coe n => rw [Nat.cast_le] at hm; exact_mod_cast (by omega : m ≠ n)
    | coe m =>
      cases m with
      | zero => exact bot_le
      | succ k => exact hxy k le_rfl
  exact le_antisymm (hle fun k ↦ (h k).mp) (hle fun k ↦ (h k).mpr)

/-- Counting the antitone level sets containing `θ` recovers `unitaryMultiplicity U hU θ`. -/
theorem card_unitaryMultiplicityLevel (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (θ : UnitAddCircle) :
    ENat.card {k : ℕ // θ ∈ unitaryMultiplicityLevel U hU k} = unitaryMultiplicity U hU θ :=
  enat_eq_of_forall_add_one_le_iff fun k ↦
    card_antitone_ge_iff (antitone_unitaryMultiplicityLevel U hU) θ k

end MaximalSpectralMeasure

/-! ### 4. Hahn–Hellinger nested-set equivalence, uniqueness, and concrete witnesses -/

section HahnHellinger
private instance instSecondCountableTopologyLpTwo {ι : Type*} [Countable ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, SecondCountableTopology (E i)] : SecondCountableTopology (lp E 2) := by
  have : TopologicalSpace.SeparableSpace (lp E 2) :=
    lp.separableSpace (p := 2) ENNReal.ofNat_ne_top
  exact UniformSpace.secondCountable_of_separable (lp E 2)
private lemma memℓp_two_iff_tsum_enorm_sq_lt_top {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] (f : ∀ i, G i) :
    Memℓp f 2 ↔ ∑' i, ‖f i‖ₑ ^ 2 < ∞ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hterm (i : ι) : ‖f i‖ₑ ^ 2 = ENNReal.ofReal (‖f i‖ ^ (2 : ℝ≥0∞).toReal) := by
    simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨fun hf ↦ ?_, fun hlt ↦ memℓp_gen ?_⟩
  · have hs := hf.summable hp
    rw [show ∑' i, ‖f i‖ₑ ^ 2 = ENNReal.ofReal (∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal) from by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]; exact tsum_congr hterm]
    exact ENNReal.ofReal_lt_top
  · exact (ENNReal.summable_toReal hlt.ne).congr fun i ↦ by
      rw [hterm i, ENNReal.toReal_ofReal (by positivity)]
private lemma enorm_sq_lp_two {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)]
    (x : lp G 2) : ‖x‖ₑ ^ 2 = ∑' i, ‖x i‖ₑ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hs := (lp.memℓp x).summable hp
  have hnorm : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum hp x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hnorm,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (by simpa using hs)]
  exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
private def lpSwapFun {G : ℕ → ℕ → Type*} [∀ i j, NormedAddCommGroup (G i j)]
    (x : lp (fun i : ℕ ↦ lp (fun j : ℕ ↦ G i j) 2) 2) :
    lp (fun j : ℕ ↦ lp (fun i : ℕ ↦ G i j) 2) 2 := by
  have h1 (j : ℕ) : Memℓp (fun i : ℕ ↦ x i j) 2 := by
    rw [memℓp_two_iff_tsum_enorm_sq_lt_top]
    have htot : ∑' j', ∑' i, ‖x i j'‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
      rw [tsum_comm, enorm_sq_lp_two]
      exact tsum_congr fun i ↦ (enorm_sq_lp_two (x i)).symm
    exact (le_tsum (fun j' ↦ ∑' i, ‖x i j'‖ₑ ^ 2) j).trans_lt
      (htot.trans_lt (by simp [eNorm_lt_top]))
  refine ⟨fun j ↦ ⟨fun i ↦ x i j, h1 j⟩, ?_⟩
  change Memℓp (fun j ↦ (⟨fun i ↦ x i j, h1 j⟩ : lp (fun i : ℕ ↦ G i j) 2)) 2
  rw [memℓp_two_iff_tsum_enorm_sq_lt_top]
  have htot : ∑' j, ‖(⟨fun i ↦ x i j, h1 j⟩ : lp (fun i : ℕ ↦ G i j) 2)‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
    simp_rw [enorm_sq_lp_two]; rw [tsum_comm]
  exact htot.trans_lt (by simp [eNorm_lt_top])
private def lpSwap {G : ℕ → ℕ → Type*} [∀ i j, NormedAddCommGroup (G i j)]
    [∀ i j, NormedSpace ℂ (G i j)] :
    lp (fun i : ℕ ↦ lp (fun j : ℕ ↦ G i j) 2) 2 ≃ₗᵢ[ℂ]
      lp (fun j : ℕ ↦ lp (fun i : ℕ ↦ G i j) 2) 2 where
  toFun := lpSwapFun
  invFun := lpSwapFun (G := fun j i ↦ G i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := by ext i j; rfl
  right_inv _ := by ext j i; rfl
  norm_map' x := by
    have heq : ‖lpSwapFun x‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
      rw [enorm_sq_lp_two, enorm_sq_lp_two]; simp_rw [enorm_sq_lp_two]; exact tsum_comm
    have hreal := congrArg ENNReal.toReal heq
    simp only [ENNReal.toReal_pow, toReal_eNorm] at hreal
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hreal
private lemma lpSwap_apply {G : ℕ → ℕ → Type*} [∀ i j, NormedAddCommGroup (G i j)]
    [∀ i j, NormedSpace ℂ (G i j)]
    (x : lp (fun i : ℕ ↦ lp (fun j : ℕ ↦ G i j) 2) 2) (j i : ℕ) :
    (lpSwap x j) i = (x i) j := rfl
private lemma isHilbertSum_extendByZeroLp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = S) :
    IsHilbertSum ℂ (fun i : ℕ ↦ Lp ℂ 2 (μ.restrict (A i)))
      (fun i ↦ TauCeti.extendByZeroLpₗᵢ (F := ℂ) ℂ μ (hA i).nullMeasurableSet
        (hcov ▸ subset_iUnion A i) (p := 2)) := by
  have hsub (i : ℕ) : A i ⊆ S := hcov ▸ subset_iUnion A i
  let V (i : ℕ) := TauCeti.extendByZeroLpₗᵢ (F := ℂ) ℂ μ (hA i).nullMeasurableSet (hsub i) (p := 2)
  refine IsHilbertSum.mk (fun i j hij fi fj ↦ ?_) ?_
  · rw [L2.inner_def]; refine (integral_congr_ae ?_).trans (integral_zero X ℂ)
    filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hA i).nullMeasurableSet (hsub i) fi (p := 2),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hA j).nullMeasurableSet (hsub j) fj (p := 2)] with x hxi hxj
    rw [RCLike.inner_apply, hxi, hxj]
    by_cases hx : x ∈ A i
    · simp [Disjoint.notMem_of_mem_left (hdisj hij) hx]
    · simp [hx]
  · rw [← eq_top_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    have hzero (i : ℕ) : (g : X → ℂ) =ᵐ[μ.restrict (A i)] 0 := by
      let gi : Lp ℂ 2 (μ.restrict (A i)) :=
        ((Lp.memLp g).mono_measure (Measure.restrict_mono (hsub i) le_rfl)).toLp g
      have hgi_ae : (gi : X → ℂ) =ᵐ[μ.restrict (A i)] g :=
        ((Lp.memLp g).mono_measure (Measure.restrict_mono (hsub i) le_rfl)).coeFn_toLp
      have h0 : ⟪V i gi, g⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hg _ (Submodule.mem_iSup_of_mem i ⟨gi, rfl⟩)
      have heq : ⟪V i gi, g⟫_ℂ = ⟪gi, gi⟫_ℂ := by
        rw [L2.inner_def, L2.inner_def]
        have hres : ∫ a, ⟪(gi : X → ℂ) a, (gi : X → ℂ) a⟫_ℂ ∂(μ.restrict (A i)) =
            ∫ a, ⟪(gi : X → ℂ) a, (gi : X → ℂ) a⟫_ℂ ∂((μ.restrict S).restrict (A i)) := by
          congr 1; exact (Measure.restrict_restrict_of_subset (hsub i)).symm
        rw [hres, ← integral_indicator (hA i)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hA i).nullMeasurableSet (hsub i) gi
            (p := 2),
          ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq (hA i)).mp hgi_ae)] with x h1 h2
        rw [h1]
        by_cases hx : x ∈ A i
        · have hgx : (gi : X → ℂ) x = (g : X → ℂ) x := by simpa [hx] using h2
          simp [hx, hgx]
        · simp [hx]
      rw [heq, inner_self_eq_zero] at h0
      exact hgi_ae.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℂ 2 _)
    refine Lp.ext ?_
    have hae : (g : X → ℂ) =ᵐ[μ.restrict (⋃ i, A i)] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iUnion_iff]; exact hzero
    rw [hcov] at hae; exact hae.trans (Lp.coeFn_zero ℂ 2 _).symm
private def partitionL2Equiv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S : Set X} {A : ℕ → Set X} (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = S) :
    Lp ℂ 2 (μ.restrict S) ≃ₗᵢ[ℂ] lp (fun i : ℕ ↦ Lp ℂ 2 (μ.restrict (A i))) 2 :=
  (isHilbertSum_extendByZeroLp μ hA hdisj hcov).linearIsometryEquiv
private lemma partitionL2Equiv_intertwine_fourier {μ : Measure UnitAddCircle}
    {S : Set UnitAddCircle} {A : ℕ → Set UnitAddCircle}
    (hA : ∀ i, MeasurableSet (A i)) (hdisj : Pairwise (Disjoint on A)) (hcov : (⋃ i, A i) = S)
    (g : Lp ℂ 2 (μ.restrict S)) :
    partitionL2Equiv μ hA hdisj hcov (fourierNegOneMulLp (μ.restrict S) g) =
      fourierNegOneMulLpSum (fun i ↦ μ.restrict (A i)) (partitionL2Equiv μ hA hdisj hcov g) := by
  let hHS := isHilbertSum_extendByZeroLp μ hA hdisj hcov
  let Φ := partitionL2Equiv μ hA hdisj hcov
  have hsub (i : ℕ) : A i ⊆ S := hcov ▸ subset_iUnion A i
  let V (i : ℕ) := TauCeti.extendByZeroLpₗᵢ (F := ℂ) ℂ μ (hA i).nullMeasurableSet (hsub i) (p := 2)
  have hV_mul (i : ℕ) (f : Lp ℂ 2 (μ.restrict (A i))) :
      fourierNegOneMulLp (μ.restrict S) (V i f) =
        V i (fourierNegOneMulLp (μ.restrict (A i)) f) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fourierNegOneMulLp (μ.restrict S) (V i f),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hA i).nullMeasurableSet (hsub i) f (p := 2),
      TauCeti.coeFn_extendByZeroLpₗᵢ ℂ (hA i).nullMeasurableSet (hsub i)
        (fourierNegOneMulLp (μ.restrict (A i)) f) (p := 2),
      ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq (hA i)).mp
        (coeFn_fourierNegOneMulLp (μ.restrict (A i)) f))] with θ h1 h2 h3 h4
    rw [h1, h2, h3, h4]; by_cases hθ : θ ∈ A i <;> simp [hθ]
  have hhas1 : HasSum (fun i ↦ V i (fourierNegOneMulLp (μ.restrict (A i)) (Φ g i)))
      (fourierNegOneMulLp (μ.restrict S) (Φ.symm (Φ g))) :=
    ((hHS.hasSum_linearIsometryEquiv_symm (Φ g)).map (fourierNegOneMulLp (μ.restrict S))
      (fourierNegOneMulLp (μ.restrict S)).continuous).congr_fun fun i ↦ (hV_mul i (Φ g i)).symm
  have hhas2 := (hHS.hasSum_linearIsometryEquiv_symm
    (fourierNegOneMulLpSum (fun i ↦ μ.restrict (A i)) (Φ g))).congr_fun
    fun i ↦ congrArg (V i) (fourierNegOneMulLpSum_apply _ (Φ g) i).symm
  dsimp only [V, Φ] at hhas1 hhas2
  have heq := hhas1.unique hhas2
  rw [(partitionL2Equiv μ hA hdisj hcov).symm_apply_apply g] at heq
  change (partitionL2Equiv μ hA hdisj hcov) ((fourierNegOneMulLp (μ.restrict S)) g) =
    (fourierNegOneMulLpSum fun i ↦ μ.restrict (A i)) ((partitionL2Equiv μ hA hdisj hcov) g)
  rw [heq]; exact hHS.linearIsometryEquiv.apply_symm_apply _

section ModelConstruction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private def hahnHellingerPiece (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (k n : ℕ) : Set UnitAddCircle :=
  {θ ∈ unitaryRnSupport U hU n |
    (∑ m ∈ Finset.range n, (unitaryRnSupport U hU m).indicator (1 : UnitAddCircle → ℕ) θ) = k}
private lemma measurableSet_hahnHellingerPiece (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (k n : ℕ) :
    MeasurableSet (hahnHellingerPiece U hU k n) :=
  (measurableSet_unitaryRnSupport U hU n).inter <|
    (Finset.measurable_sum (Finset.range n) fun m _ ↦
      measurable_const.indicator (measurableSet_unitaryRnSupport U hU m))
        (measurableSet_singleton k)
private lemma hahnHellingerPiece_partition_rnSupport (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (n : ℕ) :
    Pairwise (Disjoint on fun k ↦ hahnHellingerPiece U hU k n) ∧
      (⋃ k : ℕ, hahnHellingerPiece U hU k n) = unitaryRnSupport U hU n :=
  ⟨fun _ _ hk ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hk (h₁.2.symm.trans h₂.2),
    by ext θ; simp [hahnHellingerPiece]⟩
private lemma hahnHellingerPiece_partition_level (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] (k : ℕ) :
    Pairwise (Disjoint on fun n ↦ hahnHellingerPiece U hU k n) ∧
      (⋃ n : ℕ, hahnHellingerPiece U hU k n) = unitaryMultiplicityLevel U hU k := by
  classical
  let E := unitaryRnSupport U hU
  let cnt (n : ℕ) (θ : UnitAddCircle) : ℕ :=
    ∑ m ∈ Finset.range n, (E m).indicator (1 : UnitAddCircle → ℕ) θ
  have hdisj : Pairwise (Disjoint on fun n ↦ hahnHellingerPiece U hU k n) := by
    have hlt {n₁ n₂ : ℕ} (hn : n₁ < n₂) {θ : UnitAddCircle}
        (h₁ : θ ∈ hahnHellingerPiece U hU k n₁)
        (h₂ : θ ∈ hahnHellingerPiece U hU k n₂) : False := by
      have hle : cnt (n₁ + 1) θ ≤ cnt n₂ θ :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hn))
      have h1m : θ ∈ E n₁ := h₁.1
      have h1c : ∑ m ∈ Finset.range n₁, (E m).indicator (1 : UnitAddCircle → ℕ) θ = k := h₁.2
      have hsucc : cnt (n₁ + 1) θ = k + 1 := by
        simp only [cnt, Finset.sum_range_succ, Set.indicator_of_mem h1m, Pi.one_apply, h1c]
      have h2 : cnt n₂ θ = k := h₂.2
      omega
    intro n₁ n₂ hne; refine Set.disjoint_left.mpr fun θ h₁ h₂ ↦ ?_
    rcases lt_trichotomy n₁ n₂ with h | rfl | h
    · exact hlt h h₁ h₂
    · exact hne rfl
    · exact hlt h h₂ h₁
  refine ⟨hdisj, ?_⟩
  ext θ; simp only [mem_iUnion, hahnHellingerPiece, unitaryMultiplicityLevel_def,
    unitaryMultiplicity_def]
  rw [show {θ' : UnitAddCircle | ((k + 1 : ℕ) : ℕ∞) ≤ ENat.card {n : ℕ // θ' ∈ E n}} =
      ⋃ s : {s : Finset ℕ // s.card = k + 1}, ⋂ n ∈ s.1, E n from setOf_le_card_eq_iUnion E (k + 1)]
  simp only [Set.mem_ofPred_eq, mem_iUnion, mem_iInter, Subtype.exists]
  constructor
  · rintro ⟨n, hθn, hcnt⟩
    let s := (Finset.range n).filter fun m ↦ θ ∈ E m
    have hs_card : s.card = k := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      have hsum_ind : ∑ x ∈ Finset.range n, (if θ ∈ E x then (1 : ℕ) else 0) =
          ∑ m ∈ Finset.range n, (E m).indicator (1 : UnitAddCircle → ℕ) θ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : θ ∈ E m <;> simp [hm]
      rw [hsum_ind]; exact hcnt
    refine ⟨insert n s, by rw [Finset.card_insert_of_notMem (by simp [s]), hs_card], fun m hm ↦ ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · exact hθn
    · exact (Finset.mem_filter.mp hms).2
  · rintro ⟨t, hcard, ht⟩
    have hex : ∃ N : ℕ, k + 1 ≤ cnt N θ := by
      refine ⟨t.sup id + 1, ?_⟩
      have hsub : t ⊆ (Finset.range (t.sup id + 1)).filter (fun m ↦ θ ∈ E m) := fun m hm ↦
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)), ht m hm⟩
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_eq_sum_ones, Finset.sum_filter] at hle
      have hsum_ind : ∑ x ∈ Finset.range (t.sup id + 1), (if θ ∈ E x then (1 : ℕ) else 0) =
          cnt (t.sup id + 1) θ := by
        dsimp only [cnt]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases hm : θ ∈ E m <;> simp [hm]
      rwa [hsum_ind] at hle
    let N₀ := Nat.find hex
    have hN₀_spec : k + 1 ≤ cnt N₀ θ := Nat.find_spec hex
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 ↦ by
      have hN0 : N₀ = 0 := h0
      rw [hN0] at hN₀_spec; simp [cnt] at hN₀_spec)
    have hmin : ¬ (k + 1 ≤ cnt n θ) := Nat.find_min hex (by omega)
    dsimp only [cnt, E] at hmin hN₀_spec
    have hN0_eq : N₀ = n + 1 := hn
    rw [hN0_eq, Finset.sum_range_succ] at hN₀_spec
    by_cases hmem : θ ∈ unitaryRnSupport U hU n
    · rw [Set.indicator_of_mem hmem, Pi.one_apply] at hN₀_spec; exact ⟨n, hmem, by omega⟩
    · rw [Set.indicator_of_notMem hmem] at hN₀_spec; omega
private lemma isHilbertSum_cyclicSpectralIsometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    IsHilbertSum ℂ
      (fun n : ℕ ↦ Lp ℂ 2 (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)))
      (fun n : ℕ ↦ cyclicSpectralIsometry U hU (unitaryMaximalSeq U hU n)) :=
  IsHilbertSum.mk
    (fun _ _ hmn ↦ inner_cyclicSpectralIsometry_eq_zero_of_zpow_orthog U hU
      (unitaryMaximalSeq_zpow_orthog U hU hmn))
    (by simp_rw [range_cyclicSpectralIsometry]
        exact (iSup_unitaryCyclicSubspace_unitaryMaximalSeq U hU).ge)
private def stepBEquiv (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ) :
    Lp ℂ 2 (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((unitaryMaximalSpectralMeasure U hU).restrict (unitaryRnSupport U hU n)) :=
  let σ := unitaryMaximalSpectralMeasure U hU
  let E := unitaryRnSupport U hU n
  let wn : UnitAddCircle → ℝ := fun θ ↦
    ((unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv σ θ).toReal
  (TauCeti.castLpₗᵢ (unitarySpectralMeasure_seq_eq_restrict_withDensity U hU n)).trans
    (TauCeti.weightL2Isometry ℂ (σ.restrict E) wn
      ((ae_restrict_mem (measurableSet_unitaryRnSupport U hU n)).mono fun _ hθ ↦
        ENNReal.toReal_pos hθ.1.ne' hθ.2.ne)
      (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable)
private lemma stepBEquiv_intertwine (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (n : ℕ)
    (f : Lp ℂ 2 (unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n))) :
    stepBEquiv U hU n (fourierNegOneMulLp _ f) =
      fourierNegOneMulLp _ (stepBEquiv U hU n f) := by
  let σ := unitaryMaximalSpectralMeasure U hU
  let E := unitaryRnSupport U hU n
  let wn : UnitAddCircle → ℝ := fun θ ↦
    ((unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)).rnDeriv σ θ).toReal
  have hwpos : ∀ᵐ θ ∂(σ.restrict E), 0 < wn θ :=
    (ae_restrict_mem (measurableSet_unitaryRnSupport U hU n)).mono fun _ hθ ↦
      ENNReal.toReal_pos hθ.1.ne' hθ.2.ne
  have hwm : AEMeasurable wn (σ.restrict E) :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.aemeasurable
  have heq := unitarySpectralMeasure_seq_eq_restrict_withDensity U hU n
  have hac : σ.restrict E ≪ unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n) := by
    rw [heq]
    refine Measure.AbsolutelyContinuous.mk fun B hBm h0 ↦ ?_
    rw [withDensity_apply _ hBm,
      lintegral_eq_zero_iff (Measure.measurable_rnDeriv _ _).ennreal_toReal.ennreal_ofReal] at h0
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hBm] at h0
    rw [Measure.restrict_apply' (measurableSet_unitaryRnSupport U hU n)] at h0 ⊢
    refine measure_mono_null (fun θ hθ ↦ ?_) h0
    refine ⟨⟨fun hne ↦ ?_, hθ.1⟩, hθ.2⟩
    have hpos := ENNReal.toReal_pos hθ.2.1.ne' hθ.2.2.ne
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hne; linarith
  refine Lp.ext ?_
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ (σ.restrict E) wn hwpos hwm
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) heq (fourierNegOneMulLp _ f)),
    coeFn_fourierNegOneMulLp (σ.restrict E) (stepBEquiv U hU n f),
    TauCeti.coeFn_weightL2Isometry ℂ (σ.restrict E) wn hwpos hwm
      (TauCeti.castLpₗᵢ (𝕜 := ℂ) (E := ℂ) heq f),
    (coeFn_fourierNegOneMulLp _ f).filter_mono hac.ae_le] with θ h1 h2 h3 h4
  change (TauCeti.weightL2Isometry ℂ (σ.restrict E) wn hwpos hwm
      (TauCeti.castLpₗᵢ heq (fourierNegOneMulLp _ f)) : UnitAddCircle → ℂ) θ = _
  rw [h1, h2]
  change √(wn θ) • ((TauCeti.castLpₗᵢ heq (fourierNegOneMulLp _ f) : Lp ℂ 2 _) :
      UnitAddCircle → ℂ) θ =
    fourier (-1) θ * (TauCeti.weightL2Isometry ℂ (σ.restrict E) wn hwpos hwm
      (TauCeti.castLpₗᵢ heq f) : UnitAddCircle → ℂ) θ
  rw [TauCeti.coeFn_castLpₗᵢ, h3, TauCeti.coeFn_castLpₗᵢ, h4, Complex.real_smul, Complex.real_smul]
  ring

/-- The **Hahn–Hellinger nested-set unitary equivalence** from a separable complex Hilbert space `H`
onto the `ℓ²` direct sum of `Lp ℂ 2 ((unitaryMaximalSpectralMeasure U hU).restrict (C k))`, where
`C k = unitaryMultiplicityLevel U hU k`. -/
def hahnHellingerEquiv (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] :
    H ≃ₗᵢ[ℂ]
      lp (fun k : ℕ ↦ Lp ℂ 2 ((unitaryMaximalSpectralMeasure U hU).restrict
        (unitaryMultiplicityLevel U hU k))) 2 :=
  let σ := unitaryMaximalSpectralMeasure U hU
  let stepA := (isHilbertSum_cyclicSpectralIsometry U hU).linearIsometryEquiv
  let stepB := lpCongrRight (stepBEquiv U hU)
  let stepC₁ := lpCongrRight fun n ↦
    partitionL2Equiv σ (fun k ↦ measurableSet_hahnHellingerPiece U hU k n)
      (hahnHellingerPiece_partition_rnSupport U hU n).1
      (hahnHellingerPiece_partition_rnSupport U hU n).2
  let stepC₂ := lpCongrRight fun k ↦
    partitionL2Equiv σ (fun n ↦ measurableSet_hahnHellingerPiece U hU k n)
      (hahnHellingerPiece_partition_level U hU k).1
      (hahnHellingerPiece_partition_level U hU k).2
  stepA.trans (stepB.trans (stepC₁.trans (lpSwap.trans stepC₂.symm)))

private lemma stepC_intertwine (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H]
    (y : lp (fun n : ℕ ↦ Lp ℂ 2 ((unitaryMaximalSpectralMeasure U hU).restrict
      (unitaryRnSupport U hU n))) 2) :
    let σ := unitaryMaximalSpectralMeasure U hU
    let stepC₁ := lpCongrRight fun n ↦
      partitionL2Equiv σ (fun k ↦ measurableSet_hahnHellingerPiece U hU k n)
        (hahnHellingerPiece_partition_rnSupport U hU n).1
        (hahnHellingerPiece_partition_rnSupport U hU n).2
    let stepC₂ := lpCongrRight fun k ↦
      partitionL2Equiv σ (fun n ↦ measurableSet_hahnHellingerPiece U hU k n)
        (hahnHellingerPiece_partition_level U hU k).1
        (hahnHellingerPiece_partition_level U hU k).2
    stepC₂.symm (lpSwap (stepC₁
      (fourierNegOneMulLpSum (fun n ↦ σ.restrict (unitaryRnSupport U hU n)) y))) =
      fourierNegOneMulLpSum (fun k ↦ σ.restrict (unitaryMultiplicityLevel U hU k))
        (stepC₂.symm (lpSwap (stepC₁ y))) := by
  intro σ stepC₁ stepC₂
  have hStepC₁ : stepC₁ (fourierNegOneMulLpSum _ y) =
      lpCongrRight (fun n ↦ fourierNegOneMulLpSum
        (fun k ↦ σ.restrict (hahnHellingerPiece U hU k n))) (stepC₁ y) := by
    refine lp.ext (funext fun n ↦ lp.ext (funext fun k ↦ ?_))
    simp only [stepC₁, lpCongrRight_apply]
    have hpt := congrArg (fun z ↦ z k) <| partitionL2Equiv_intertwine_fourier
      (fun k ↦ measurableSet_hahnHellingerPiece U hU k n)
      (hahnHellingerPiece_partition_rnSupport U hU n).1
      (hahnHellingerPiece_partition_rnSupport U hU n).2 (y n)
    simpa only [fourierNegOneMulLpSum_apply] using hpt
  have hSwap : lpSwap (lpCongrRight (fun n ↦ fourierNegOneMulLpSum
      (fun k ↦ σ.restrict (hahnHellingerPiece U hU k n))) (stepC₁ y)) =
      lpCongrRight (fun k ↦ fourierNegOneMulLpSum
        (fun n ↦ σ.restrict (hahnHellingerPiece U hU k n))) (lpSwap (stepC₁ y)) := by
    refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
    simp only [lpSwap_apply, lpCongrRight_apply, fourierNegOneMulLpSum_apply]
  have hComb : lpSwap (stepC₁
      (fourierNegOneMulLpSum (fun n ↦ σ.restrict (unitaryRnSupport U hU n)) y)) =
      lpCongrRight (fun k ↦ fourierNegOneMulLpSum
        (fun n ↦ σ.restrict (hahnHellingerPiece U hU k n))) (lpSwap (stepC₁ y)) :=
    (congrArg lpSwap hStepC₁).trans hSwap
  have hStepC₂ : lpCongrRight (fun k ↦ fourierNegOneMulLpSum
      (fun n ↦ σ.restrict (hahnHellingerPiece U hU k n))) (lpSwap (stepC₁ y)) =
      stepC₂ (fourierNegOneMulLpSum (fun k ↦ σ.restrict (unitaryMultiplicityLevel U hU k))
        (stepC₂.symm (lpSwap (stepC₁ y)))) := by
    conv_lhs => rw [← stepC₂.apply_symm_apply (lpSwap (stepC₁ y))]
    refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
    simp only [stepC₂, lpCongrRight_apply, fourierNegOneMulLpSum_apply]
    simpa only [fourierNegOneMulLpSum_apply] using
      (congrArg (fun u ↦ u n) <| partitionL2Equiv_intertwine_fourier
        (fun n ↦ measurableSet_hahnHellingerPiece U hU k n)
        (hahnHellingerPiece_partition_level U hU k).1
        (hahnHellingerPiece_partition_level U hU k).2
        (stepC₂.symm (lpSwap (stepC₁ y)) k)).symm
  have h_eq : stepC₂ (stepC₂.symm (lpSwap (stepC₁
      (fourierNegOneMulLpSum (fun n ↦ σ.restrict (unitaryRnSupport U hU n)) y)))) =
      stepC₂ (fourierNegOneMulLpSum (fun k ↦ σ.restrict (unitaryMultiplicityLevel U hU k))
        (stepC₂.symm (lpSwap (stepC₁ y)))) := by
    rw [stepC₂.apply_symm_apply]
    refine lp.ext (funext fun k ↦ lp.ext (funext fun n ↦ ?_))
    have h1 := congrArg (fun w ↦ (w k) n) hComb
    have h2 := congrArg (fun w ↦ (w k) n) hStepC₂
    exact h1.trans h2
  generalize stepC₂ = e at h_eq ⊢
  exact e.injective h_eq
/-- `PaperLib.MeasureTheory.hahnHellingerEquiv U hU` intertwines `U` with coordinatewise
multiplication by `fourier (-1)`. -/
theorem hahnHellingerEquiv_apply_unitary (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] (x : H) :
    hahnHellingerEquiv U hU (U x) =
      fourierNegOneMulLpSum
        (fun k : ℕ ↦ (unitaryMaximalSpectralMeasure U hU).restrict
          (unitaryMultiplicityLevel U hU k))
        (hahnHellingerEquiv U hU x) := by
  let σ := unitaryMaximalSpectralMeasure U hU
  let hHS := isHilbertSum_cyclicSpectralIsometry U hU
  let stepA := hHS.linearIsometryEquiv
  have hStepA : stepA (U x) =
      fourierNegOneMulLpSum
        (fun n ↦ unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n)) (stepA x) := by
    have hhas1 : HasSum (fun n ↦ cyclicSpectralIsometry U hU (unitaryMaximalSeq U hU n)
        (fourierNegOneMulLp _ (stepA x n))) (U x) := by
      have h0 := (hHS.hasSum_linearIsometryEquiv_symm (stepA x)).map U U.continuous
      rw [stepA.symm_apply_apply x] at h0
      exact h0.congr_fun fun n ↦
        (unitary_cyclicSpectralIsometry U hU (unitaryMaximalSeq U hU n) (stepA x n)).symm
    have hhas2 := (hHS.hasSum_linearIsometryEquiv_symm
      (fourierNegOneMulLpSum (fun n ↦ unitarySpectralMeasure U hU (unitaryMaximalSeq U hU n))
        (stepA x))).congr_fun fun n ↦
      congrArg (cyclicSpectralIsometry U hU (unitaryMaximalSeq U hU n))
        (fourierNegOneMulLpSum_apply _ (stepA x) n).symm
    have heq := hhas1.unique hhas2
    exact hHS.linearIsometryEquiv.symm.injective
      (by rw [hHS.linearIsometryEquiv.symm_apply_apply]; exact heq)
  dsimp only [hahnHellingerEquiv]
  simp only [LinearIsometryEquiv.trans_apply]
  rw [hStepA]
  have hStepB : lpCongrRight (stepBEquiv U hU) (fourierNegOneMulLpSum _ (stepA x)) =
      fourierNegOneMulLpSum (fun n ↦ σ.restrict (unitaryRnSupport U hU n))
        (lpCongrRight (stepBEquiv U hU) (stepA x)) := by
    refine lp.ext (funext fun n ↦ ?_)
    simp only [lpCongrRight_apply, fourierNegOneMulLpSum_apply]
    exact stepBEquiv_intertwine U hU n (stepA x n)
  rw [hStepB]
  exact stepC_intertwine U hU (lpCongrRight (stepBEquiv U hU) (stepA x))
private lemma intertwine_fourierMulLpSum_zpow {μ : ℕ → Measure UnitAddCircle}
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (Φ : H →ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (μ k)) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum μ (Φ x)) (m : ℤ) (y : H) :
    Φ ((((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ m : unitary _) : H →L[ℂ] H) y) =
      fourierMulLpSum μ (-m) (Φ y) := by
  have hpow (n : ℕ) (w : H) : Φ ((U ^ n) w) = fourierMulLpSum μ (-(n : ℤ)) (Φ w) := by
    induction n with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, neg_zero]
      refine lp.ext (funext fun k ↦ ?_)
      simp only [fourierMulLpSum_apply]; exact (fourierMulLp_zero (μ k) (Φ w k)).symm
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, hΦ, ih]
      refine lp.ext (funext fun k ↦ ?_)
      simp only [fourierNegOneMulLpSum_apply, fourierMulLpSum_apply, fourierNegOneMulLp_def]
      rw [fourierMulLp_add]; congr 2; omega
  induction m using Int.induction_on with
  | zero =>
    simp only [zpow_zero, OneMemClass.coe_one, one_apply_eq_self, neg_zero]
    refine lp.ext (funext fun k ↦ ?_)
    simp only [fourierMulLpSum_apply]; exact (fourierMulLp_zero (μ k) (Φ y k)).symm
  | succ n _ =>
    rw [← Nat.cast_succ, zpow_natCast, SubmonoidClass.coe_pow]; exact hpow (n + 1) y
  | pred n _ =>
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
    let u₁ : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ (n + 1)
    let w : H := ((u₁⁻¹ : unitary _) : H →L[ℂ] H) y
    have hw : (U ^ (n + 1)) w = y := by
      change (u₁ : H →L[ℂ] H) (((u₁⁻¹ : unitary _) : H →L[ℂ] H) y) = y
      rw [← mul_apply_eq_comp, ← MulMemClass.coe_mul, mul_inv_cancel,
        OneMemClass.coe_one, one_apply_eq_self]
    have h1 := hpow (n + 1) w; rw [hw] at h1
    apply (fourierMulLpSum μ (-((n + 1 : ℕ) : ℤ))).injective; rw [← h1]
    refine lp.ext (funext fun k ↦ ?_)
    simp only [fourierMulLpSum_apply]
    change Φ y k = fourierMulLp (μ k) (-↑(n + 1)) (fourierMulLp (μ k) (- -↑(n + 1)) (Φ y k))
    rw [fourierMulLp_add, neg_add_cancel, fourierMulLp_zero]
private lemma spectralMeasure_eq_sum_of_intertwine {μ : ℕ → Measure UnitAddCircle}
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (Φ : H →ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (μ k)) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum μ (Φ x)) (x : H) :
    unitarySpectralMeasure U hU x =
      Measure.sum (fun k : ℕ ↦ (μ k).withDensity fun θ ↦ ‖(Φ x k : UnitAddCircle → ℂ) θ‖ₑ ^ 2) := by
  let μs (k : ℕ) := (μ k).withDensity fun θ ↦ ‖(Φ x k : UnitAddCircle → ℂ) θ‖ₑ ^ 2
  have hmass : (Measure.sum μs) Set.univ = ‖Φ x‖ₑ ^ 2 := by
    rw [Measure.sum_apply _ MeasurableSet.univ, enorm_sq_lp_two]
    exact tsum_congr fun k ↦ withDensity_enorm_sq_univ (Φ x k)
  have : IsFiniteMeasure (Measure.sum μs) := ⟨hmass.trans_lt (ENNReal.pow_lt_top eNorm_lt_top)⟩
  refine eq_of_forall_integral_fourier_eq fun m ↦ ?_
  have hint : Integrable (fourier m) (Measure.sum μs) :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← inner_unitary_zpow_left_eq_integral_fourier U hU m x, ← Φ.inner_map_map,
    intertwine_fourierMulLpSum_zpow hU Φ hΦ m x, lp.inner_eq_tsum, integral_sum_measure hint]
  refine tsum_congr fun k ↦ ?_
  rw [fourierMulLpSum_apply]; exact (integral_fourier_withDensity_enorm_sq (Φ x k) m).symm
private lemma mul_enorm_inv_sqrt_sq {r : ℝ≥0∞} (hpos : 0 < r) (htop : r < ∞) :
    r * ‖(((r.toReal)⁻¹.sqrt : ℝ) : ℂ)‖ₑ ^ 2 = 1 := by
  have hr : 0 < r.toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (inv_nonneg.mpr hr.le),
    ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal htop.ne,
    ENNReal.mul_inv_cancel hpos.ne' htop.ne]
private lemma measure_diff_eq_zero_of_orthogonal_cyclic_intertwine [SecondCountableTopology H]
    {ν : Measure UnitAddCircle} [SigmaFinite ν] {D : ℕ → Set UnitAddCircle}
    (hDm : ∀ k, MeasurableSet (D k)) (hDanti : Antitone D)
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (Φ : H →ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (ν.restrict (D k))) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum (fun k ↦ ν.restrict (D k)) (Φ x))
    {d : ℕ} (e : Fin (d + 1) → H)
    (horth : Pairwise fun i j ↦ ∀ k : ℤ,
      ⟪e i, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H) (e j)⟫_ℂ = 0)
    {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (hpos : ∀ i : Fin (d + 1),
      ∀ᵐ θ ∂((unitaryMaximalSpectralMeasure U hU).restrict S),
        0 < (unitarySpectralMeasure U hU (e i)).rnDeriv (unitaryMaximalSpectralMeasure U hU) θ) :
    unitaryMaximalSpectralMeasure U hU (S \ D d) = 0 := by
  let σ := unitaryMaximalSpectralMeasure U hU
  by_contra hB_ne
  let B := S \ D d
  have hBm : MeasurableSet B := hS.diff (hDm d)
  let r (i : Fin (d + 1)) := (unitarySpectralMeasure U hU (e i)).rnDeriv σ
  let B' := B ∩ ⋂ i : Fin (d + 1), {θ : UnitAddCircle | 0 < r i θ ∧ r i θ < ∞}
  have hB'm : MeasurableSet B' := hBm.inter <| MeasurableSet.iInter fun _ ↦
    (measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)).inter
      (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
  have hB'_ae : ∀ᵐ θ ∂(σ.restrict B), ∀ i : Fin (d + 1), 0 < r i θ ∧ r i θ < ∞ :=
    ae_all_iff.mpr fun i ↦
      ((hpos i).filter_mono (ae_mono (Measure.restrict_mono Set.sdiff_subset le_rfl))).and
        (ae_restrict_of_ae (Measure.rnDeriv_lt_top _ _))
  have hBB' : σ (B \ B') = 0 := by
    have h0 := ae_iff.mp hB'_ae; rw [Measure.restrict_apply' hBm] at h0
    exact measure_mono_null (fun θ (hθ : θ ∈ B \ B') ↦ by
      simp only [Set.mem_sdiff, B', mem_inter_iff, mem_iInter] at hθ ⊢
      exact ⟨fun hi ↦ hθ.2 ⟨hθ.1, hi⟩, hθ.1⟩) h0
  have hB'_pos : 0 < σ B' := by
    have hle : σ B ≤ σ B' + σ (B \ B') := (measure_mono fun θ hθ ↦ by
      by_cases h : θ ∈ B' <;> [exact Or.inl h; exact Or.inr ⟨hθ, h⟩]).trans
        (measure_union_le _ _)
    rw [hBB', add_zero] at hle
    exact pos_iff_ne_zero.mpr fun h0 ↦ hB_ne (le_antisymm (hle.trans_eq h0) bot_le)
  let g (i : Fin (d + 1)) : UnitAddCircle → ℂ :=
    B'.indicator fun θ ↦ (((r i θ).toReal)⁻¹.sqrt : ℂ)
  have hmemLp (i : Fin (d + 1)) : MemLp (g i) 2 (unitarySpectralMeasure U hU (e i)) := by
    let μi := unitarySpectralMeasure U hU (e i)
    have hac : μi ≪ σ := unitarySpectralMeasure_absolutelyContinuous_maximal U hU (e i)
    have hgm : Measurable (g i) :=
      (Complex.continuous_ofReal.measurable.comp
        ((Measure.measurable_rnDeriv _ _).ennreal_toReal.inv.sqrt)).indicator hB'm
    have hprod : (fun θ ↦ r i θ * ‖g i θ‖ₑ ^ (2 : ℝ≥0∞).toReal) = B'.indicator 1 := by
      ext θ; simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
      by_cases hθ : θ ∈ B'
      · have hi := mem_iInter.mp hθ.2 i
        simp only [g, Set.indicator_of_mem hθ, Pi.one_apply]
        exact mul_enorm_inv_sqrt_sq hi.1 hi.2
      · simp [g, Set.indicator_of_notMem hθ]
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hgm.aestronglyMeasurable,
      ← Measure.withDensity_rnDeriv_eq (unitarySpectralMeasure U hU (e i)) σ hac,
      lintegral_withDensity_eq_lintegral_mul₀ (Measure.measurable_rnDeriv _ _).aemeasurable
        (hgm.eNorm.pow_const _).aemeasurable]
    simp only [Pi.mul_apply]
    rw [hprod, lintegral_indicator hB'm]
    simp only [Pi.one_apply, setLIntegral_one]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_ne_top σ B')
  let e' (i : Fin (d + 1)) : H := cyclicSpectralIsometry U hU (e i) ((hmemLp i).toLp (g i))
  have hmeas_e' (i : Fin (d + 1)) : unitarySpectralMeasure U hU (e' i) = σ.restrict B' := by
    have hac : unitarySpectralMeasure U hU (e i) ≪ σ :=
      unitarySpectralMeasure_absolutelyContinuous_maximal U hU (e i)
    have hwd : unitarySpectralMeasure U hU (e i) = σ.withDensity (r i) :=
      (Measure.withDensity_rnDeriv_eq _ σ hac).symm
    rw [unitarySpectralMeasure_cyclicSpectralIsometry]
    conv_lhs => enter [1]; rw [hwd]
    dsimp only [r]
    rw [← withDensity_mul σ (Measure.measurable_rnDeriv _ _)
      ((Lp.stronglyMeasurable _).measurable.eNorm.pow_const 2)]
    have hae : ((unitarySpectralMeasure U hU (e i)).rnDeriv σ *
          fun θ ↦ ‖((hmemLp i).toLp (g i) : UnitAddCircle → ℂ) θ‖ₑ ^ 2)
        =ᵐ[σ] B'.indicator 1 := by
      have hcoe : (↑((hmemLp i).toLp (g i)) : UnitAddCircle → ℂ) =ᵐ[σ.withDensity (r i)] g i :=
        hwd ▸ (hmemLp i).coeFn_toLp
      dsimp only [r] at hcoe
      rw [Filter.EventuallyEq, ae_withDensity_iff
        (Measure.measurable_rnDeriv (unitarySpectralMeasure U hU (e i)) σ)] at hcoe
      filter_upwards [hcoe] with θ hθ_eq
      simp only [Pi.mul_apply]
      by_cases hθ : θ ∈ B'
      · have hi := mem_iInter.mp hθ.2 i
        rw [hθ_eq hi.1.ne', Set.indicator_of_mem hθ, Pi.one_apply]
        simpa only [g, Set.indicator_of_mem hθ] using mul_enorm_inv_sqrt_sq hi.1 hi.2
      · by_cases hr0 : (unitarySpectralMeasure U hU (e i)).rnDeriv σ θ = 0
        · simp [hr0, Set.indicator_of_notMem hθ]
        · rw [hθ_eq hr0]; simp [g, Set.indicator_of_notMem hθ]
    rw [withDensity_congr_ae hae, withDensity_indicator hB'm, withDensity_one]
  have horth_e' : Pairwise fun i j ↦ ∀ m : ℤ,
      ⟪e' i, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ m : unitary _) : H →L[ℂ] H) (e' j)⟫_ℂ = 0 :=
    fun _ _ hij m ↦ by
      dsimp only [e']; rw [unitary_zpow_cyclicSpectralIsometry]
      exact inner_cyclicSpectralIsometry_eq_zero_of_zpow_orthog U hU (horth hij) _ _
  let v (i : Fin (d + 1)) := Φ (e' i)
  have hsum_i (i : Fin (d + 1)) :
      σ.restrict B' = Measure.sum (fun k : ℕ ↦
        (ν.restrict (D k)).withDensity fun θ ↦ ‖(v i k : UnitAddCircle → ℂ) θ‖ₑ ^ 2) := by
    rw [← hmeas_e' i]; exact spectralMeasure_eq_sum_of_intertwine U hU Φ hΦ (e' i)
  have hv_zero (i : Fin (d + 1)) {k : ℕ} (hk : d ≤ k) : v i k = 0 := by
    have h0 : (σ.restrict B') (D d) = 0 := by
      rw [Measure.restrict_apply (hDm d)]
      exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ h2.1.2 h1) measure_empty
    rw [hsum_i i, Measure.sum_apply _ (hDm d), tsum_eq_zero_iff] at h0
    have hk0 := h0 k
    rw [withDensity_apply _ (hDm d), Measure.restrict_restrict (hDm d),
      Set.inter_eq_right.mpr (hDanti hk)] at hk0
    have huniv : ((ν.restrict (D k)).withDensity fun θ ↦
        ‖(v i k : UnitAddCircle → ℂ) θ‖ₑ ^ 2) Set.univ = 0 := by
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hk0
    rwa [withDensity_enorm_sq_univ, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero] at huniv
  have hac_B' : σ.restrict B' ≪ ν := Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ by
    rw [hsum_i ⟨0, Nat.zero_lt_succ d⟩, Measure.sum_apply _ hNm, tsum_eq_zero_iff]
    exact fun _ ↦ withDensity_absolutelyContinuous _ _
      (Measure.restrict_le_self.absolutelyContinuous hN0)
  let ρ := (σ.restrict B').rnDeriv ν
  have hρ_eq : ν.withDensity ρ = σ.restrict B' := Measure.withDensity_rnDeriv_eq _ ν hac_B'
  let F (i j : Fin (d + 1)) (θ : UnitAddCircle) : ℂ :=
    ∑ k : Fin d, (D k.1).indicator
      (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) * (v j k.1 : UnitAddCircle → ℂ) θ) θ
  have hint_Fk (i j : Fin (d + 1)) (k : Fin d) : Integrable ((D k.1).indicator
      (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) * (v j k.1 : UnitAddCircle → ℂ) θ)) ν := by
    refine (integrable_indicator_iff (hDm k.1)).mpr ?_
    simpa only [IntegrableOn, RCLike.inner_apply, Complex.star_def, mul_comm] using
      L2.integrable_inner (𝕜 := ℂ) (v i k.1) (v j k.1)
  have hint_ρ : Integrable (fun θ ↦ ((ρ θ).toReal : ℂ)) ν :=
    Integrable.ofReal <|
      integrable_toReal_of_lintegral_ne_top
        (Measure.measurable_rnDeriv (σ.restrict B') ν).aemeasurable
        (by
          have hwd : (ν.withDensity ρ) Set.univ = ∫⁻ x, (σ.restrict B').rnDeriv ν x ∂ν := by
            rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          rw [← hwd, hρ_eq]; exact measure_ne_top _ _)
  have hF_ae (i j : Fin (d + 1)) :
      F i j =ᵐ[ν] fun θ ↦ if i = j then ((ρ θ).toReal : ℂ) else 0 := by
    let target : UnitAddCircle → ℂ := fun θ ↦ if i = j then ((ρ θ).toReal : ℂ) else 0
    have hint_t : Integrable target ν := by by_cases hij : i = j <;> simp [target, hij, hint_ρ]
    have hint_F : Integrable (F i j) ν := by
      change Integrable (fun θ ↦ ∑ k : Fin d, (D k.1).indicator
        (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) * (v j k.1 : UnitAddCircle → ℂ) θ) θ) ν
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hint_Fk i j a).add ih
    have hdiff := ae_eq_zero_of_forall_integral_fourier_mul_eq_zero (hint_F.sub hint_t) fun m ↦ by
      simp_rw [Pi.sub_apply, mul_sub]
      have hfmF : Integrable (fun θ ↦ fourier m θ * F i j θ) ν :=
        hint_F.bdd_smul 1 (fourier m).continuous.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by rw [norm_fourier_int])
      have hfmt : Integrable (fun θ ↦ fourier m θ * target θ) ν :=
        hint_t.bdd_smul 1 (fourier m).continuous.aestronglyMeasurable
          (Eventually.of_forall fun _ ↦ by rw [norm_fourier_int])
      rw [integral_sub hfmF hfmt, sub_eq_zero]
      have hlhs : ∫ θ, fourier m θ * F i j θ ∂ν =
          ⟪v i, fourierMulLpSum (fun k ↦ ν.restrict (D k)) m (v j)⟫_ℂ := by
        rw [lp.inner_eq_tsum, tsum_eq_sum (s := Finset.range d) fun k hk ↦ by
          rw [hv_zero i (Nat.le_of_not_lt fun hlt ↦ hk (Finset.mem_range.mpr hlt)),
            inner_zero_left]]
        simp_rw [F, Finset.mul_sum]
        have hfmFk (k : Fin d) : Integrable (fun θ ↦ fourier m θ * (D k.1).indicator
            (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) *
              (v j k.1 : UnitAddCircle → ℂ) θ) θ) ν :=
          (hint_Fk i j k).bdd_smul 1 (fourier m).continuous.aestronglyMeasurable
            (Eventually.of_forall fun _ ↦ by rw [norm_fourier_int])
        have hsum_int_gen (s : Finset (Fin d)) :
            Integrable (fun θ ↦ ∑ k ∈ s, fourier m θ * (D k.1).indicator
              (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) *
                (v j k.1 : UnitAddCircle → ℂ) θ) θ) ν ∧
            ∫ θ, ∑ k ∈ s, fourier m θ * (D k.1).indicator
              (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) *
                (v j k.1 : UnitAddCircle → ℂ) θ) θ ∂ν =
            ∑ k ∈ s, ∫ θ, fourier m θ * (D k.1).indicator
              (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) *
                (v j k.1 : UnitAddCircle → ℂ) θ) θ ∂ν := by
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s' ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact ⟨(hfmFk a).add ih.1, (integral_add (hfmFk a) ih.1).trans (by rw [ih.2])⟩
        rw [(hsum_int_gen Finset.univ).2, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmul_ind : (fun θ ↦ fourier m θ * (D k.1).indicator
            (fun θ ↦ star ((v i k.1 : UnitAddCircle → ℂ) θ) * (v j k.1 : UnitAddCircle → ℂ) θ) θ) =
            (D k.1).indicator (fun θ ↦ fourier m θ *
              (star ((v i k.1 : UnitAddCircle → ℂ) θ) * (v j k.1 : UnitAddCircle → ℂ) θ)) := by
          ext θ; by_cases hθ : θ ∈ D k.1 <;> simp [hθ]
        rw [hmul_ind, integral_indicator (hDm k.1), fourierMulLpSum_apply, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_fourierMulLp (ν.restrict (D k.1)) m (v j k.1)] with θ hθ
        rw [RCLike.inner_apply, hθ, Complex.star_def]; ring
      have hΦ_m := intertwine_fourierMulLpSum_zpow hU Φ hΦ (-m) (e' j)
      rw [neg_neg] at hΦ_m; rw [hlhs, ← hΦ_m, Φ.inner_map_map]
      by_cases hij : i = j
      · subst hij
        rw [inner_unitary_zpow_eq_integral_fourier_neg U hU (-m) (e' i), neg_neg, hmeas_e' i,
          ← hρ_eq, integral_withDensity_eq_integral_toReal_smul₀
            (Measure.measurable_rnDeriv (σ.restrict B') ν).aemeasurable
            (Measure.rnDeriv_lt_top (σ.restrict B') ν)]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
          simp only [target, ↓reduceIte, Complex.real_smul]; ring)
      · rw [horth_e' hij (-m)]; simp [target, hij]
    filter_upwards [hdiff] with _ hθ; exact sub_eq_zero.mp hθ
  have hall : ∀ᵐ θ ∂ν, ∀ i j : Fin (d + 1),
      F i j θ = if i = j then ((ρ θ).toReal : ℂ) else 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hF_ae i j
  have hρ_pos_meas : ν {θ : UnitAddCircle | 0 < ρ θ ∧ ρ θ < ∞} ≠ 0 := fun hnull ↦ by
    have h0 : (ν.withDensity ρ) Set.univ = 0 := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_eq_zero_iff (Measure.measurable_rnDeriv (σ.restrict B') ν)]
      filter_upwards [Measure.rnDeriv_lt_top (σ.restrict B') ν,
        ae_iff.mpr (by simpa only [not_not] using hnull :
          ν {θ | ¬ ¬ (0 < ρ θ ∧ ρ θ < ∞)} = 0)] with θ htop hnot
      by_contra hne; exact hnot ⟨pos_iff_ne_zero.mpr hne, htop⟩
    rw [hρ_eq, Measure.restrict_apply_univ] at h0; exact hB'_pos.ne' h0
  obtain ⟨θ₀, ⟨hρ0_pos, hρ0_top⟩, hgram⟩ : ∃ θ₀ : UnitAddCircle, (0 < ρ θ₀ ∧ ρ θ₀ < ∞) ∧
      ∀ i j : Fin (d + 1), F i j θ₀ = if i = j then ((ρ θ₀).toReal : ℂ) else 0 := by
    by_contra hno; push Not at hno
    exact hρ_pos_meas (measure_mono_null
      (s := {θ | 0 < ρ θ ∧ ρ θ < ∞})
      (t := {θ | ¬ ∀ i j : Fin (d + 1), F i j θ = if i = j then ((ρ θ).toReal : ℂ) else 0})
      (fun θ hθ hall_θ ↦ by obtain ⟨i, j, hij⟩ := hno θ hθ; exact hij (hall_θ i j))
      (ae_iff.mp hall))
  have hr0 : 0 < (ρ θ₀).toReal := ENNReal.toReal_pos hρ0_pos.ne' hρ0_top.ne
  let c : ℝ := ((ρ θ₀).toReal).sqrt
  let w (i : Fin (d + 1)) : EuclideanSpace ℂ (Fin d) :=
    WithLp.toLp 2 fun k : Fin d ↦
      ((c⁻¹ : ℝ) : ℂ) * (D k.1).indicator (fun θ ↦ (v i k.1 : UnitAddCircle → ℂ) θ) θ₀
  have hortho : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]; intro i j; rw [PiLp.inner_apply]
    have hsum : ∑ k : Fin d, ⟪(w i).ofLp k, (w j).ofLp k⟫_ℂ = ((c⁻¹ ^ 2 : ℝ) : ℂ) * F i j θ₀ := by
      simp_rw [F, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [RCLike.inner_apply]
      by_cases hk : θ₀ ∈ D k.1
      · simp only [w, hk, Set.indicator_of_mem, Complex.star_def, map_mul, Complex.conj_ofReal,
          Complex.ofReal_pow]; ring
      · simp [w, hk]
    rw [hsum, hgram i j]; split_ifs with hij
    · rw [← Complex.ofReal_mul, inv_pow, Real.sq_sqrt hr0.le, inv_mul_cancel₀ hr0.ne',
        Complex.ofReal_one]
    · simp
  have hcard := hortho.linearIndependent.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard; omega

/-- **Gram-rank lower bound on spectral multiplicity**: if `e : Fin m → H` have pairwise orthogonal
cyclic subspaces and positive Radon–Nikodym derivatives almost everywhere on a measurable set `S`,
then `(m : ℕ∞) ≤ unitaryMultiplicity U hU θ` for `unitaryMaximalSpectralMeasure U hU`-a.e. `θ ∈ S`.
-/
theorem ae_le_unitaryMultiplicity_of_orthogonal_cyclic (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) [SecondCountableTopology H] {m : ℕ} (e : Fin m → H)
    (horth : Pairwise fun i j ↦ ∀ k : ℤ,
      ⟪e i, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H) (e j)⟫_ℂ = 0)
    {S : Set UnitAddCircle} (hS : MeasurableSet S)
    (hpos : ∀ i : Fin m,
      ∀ᵐ θ ∂((unitaryMaximalSpectralMeasure U hU).restrict S),
        0 < (unitarySpectralMeasure U hU (e i)).rnDeriv (unitaryMaximalSpectralMeasure U hU) θ) :
    ∀ᵐ θ ∂((unitaryMaximalSpectralMeasure U hU).restrict S),
      (m : ℕ∞) ≤ unitaryMultiplicity U hU θ := by
  cases m with
  | zero => exact Eventually.of_forall fun _ ↦ bot_le
  | succ d =>
    have h0 := measure_diff_eq_zero_of_orthogonal_cyclic_intertwine
      (measurableSet_unitaryMultiplicityLevel U hU) (antitone_unitaryMultiplicityLevel U hU)
      U hU (hahnHellingerEquiv U hU).toLinearIsometry (hahnHellingerEquiv_apply_unitary U hU)
      e horth hS hpos
    rw [ae_iff, Measure.restrict_apply' hS]
    exact measure_mono_null (fun θ (hθ : θ ∈ {a | ¬ _} ∩ S) ↦ by
      simp only [mem_inter_iff, Set.mem_sdiff] at hθ ⊢; exact ⟨hθ.2, hθ.1⟩) h0
private lemma ae_rnDeriv_restrict_pos_of_mutuallyAC {μ σ : Measure UnitAddCircle} [SigmaFinite μ]
    [IsFiniteMeasure σ] (hμσ : μ ≪ σ) (hσμ : σ ≪ μ) {S : Set UnitAddCircle}
    (hS : MeasurableSet S) : ∀ᵐ θ ∂(σ.restrict S), 0 < (μ.restrict S).rnDeriv σ θ := by
  let Z := S ∩ {θ : UnitAddCircle | (μ.restrict S).rnDeriv σ θ = 0}
  have hZm : MeasurableSet Z :=
    hS.inter (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const)
  have hμZ : μ Z = 0 := by
    have h1 : (μ.restrict S) Z = 0 := by
      rw [← Measure.setLIntegral_rnDeriv (Measure.restrict_le_self.absolutelyContinuous.trans hμσ),
        setLIntegral_eq_zero_iff hZm (Measure.measurable_rnDeriv _ _)]
      exact Eventually.of_forall fun _ hθ ↦ hθ.2
    rwa [Measure.restrict_apply hZm, Set.inter_eq_self_of_subset_left inter_subset_left] at h1
  rw [ae_iff, Measure.restrict_apply' hS]
  exact measure_mono_null (fun θ (hθ : θ ∈ {a | ¬ _} ∩ S) ↦ by
    simp only [mem_inter_iff] at hθ ⊢
    exact ⟨hθ.2, nonpos_iff_eq_zero.mp (not_lt.mp hθ.1)⟩) (hσμ hμZ)
private lemma single_intertwine_orthog {μ : ℕ → Measure UnitAddCircle}
    (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (Φ : H ≃ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (μ k)) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum μ (Φ x))
    {d : ℕ} (f : ∀ i : Fin (d + 1), Lp ℂ 2 (μ i.1)) :
    Pairwise fun i j : Fin (d + 1) ↦ ∀ m : ℤ,
      ⟪Φ.symm (lp.single 2 i.1 (f i)),
        (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ m : unitary _) : H →L[ℂ] H)
          (Φ.symm (lp.single 2 j.1 (f j)))⟫_ℂ = 0 := by
  intro i j hij m
  rw [← Φ.toLinearIsometry.inner_map_map,
    intertwine_fourierMulLpSum_zpow hU Φ.toLinearIsometry hΦ m]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, Φ.apply_symm_apply]
  have hk0 (k : ℕ) :
      ⟪(lp.single (E := fun r ↦ Lp ℂ 2 (μ r)) 2 i.1 (f i)) k,
        (fourierMulLpSum μ (-m) (lp.single (E := fun r ↦ Lp ℂ 2 (μ r)) 2 j.1 (f j))) k⟫_ℂ = 0 := by
    simp only [fourierMulLpSum_apply]
    by_cases hki : k = i.1
    · subst hki
      have hkj : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have h0 : (lp.single (E := fun r ↦ Lp ℂ 2 (μ r)) 2 j.1 (f j)) i.1 = 0 := by
        simp [lp.single_apply, hkj]
      rw [h0, map_zero, inner_zero_right]
    · have h0 : (lp.single (E := fun r ↦ Lp ℂ 2 (μ r)) 2 i.1 (f i)) k = 0 := by
        simp [lp.single_apply, hki]
      rw [h0, inner_zero_left]
  rw [lp.inner_eq_tsum]; simp_rw [hk0, tsum_zero]
private lemma single_spectralMeasure_eq {ν : Measure UnitAddCircle}
    {D : ℕ → Set UnitAddCircle} (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (Φ : H ≃ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (ν.restrict (D k))) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum (fun k ↦ ν.restrict (D k)) (Φ x))
    (k : ℕ) {F : Set UnitAddCircle} (hFm : MeasurableSet F) (hFD : F ⊆ D k) (hFfin : ν F ≠ ∞) :
    unitarySpectralMeasure U hU
      (Φ.symm (lp.single 2 k (indicatorConstLp 2 hFm
        ((Measure.restrict_le_self F).trans_lt hFfin.lt_top).ne (1 : ℂ)))) = ν.restrict F := by
  have hFfin' : (ν.restrict (D k)) F ≠ ∞ := ((Measure.restrict_le_self F).trans_lt hFfin.lt_top).ne
  let w := lp.single (E := fun j ↦ Lp ℂ 2 (ν.restrict (D j))) 2 k (indicatorConstLp 2 hFm hFfin' 1)
  rw [spectralMeasure_eq_sum_of_intertwine U hU Φ.toLinearIsometry hΦ (Φ.symm w)]
  ext B hB; rw [Measure.sum_apply _ hB]
  have hΦw : ∀ j : ℕ, Φ.toLinearIsometry (Φ.symm w) j = w j :=
    fun j ↦ congrFun (congrArg Subtype.val (Φ.apply_symm_apply w)) j
  have hterm_eq (j : ℕ) :
      ((ν.restrict (D j)).withDensity fun θ ↦
        ‖(Φ.toLinearIsometry (Φ.symm w) j : UnitAddCircle → ℂ) θ‖ₑ ^ 2) B =
      ((ν.restrict (D j)).withDensity fun θ ↦
        ‖(w j : UnitAddCircle → ℂ) θ‖ₑ ^ 2) B := by rw [hΦw j]
  rw [tsum_congr hterm_eq, tsum_eq_single k fun j hj ↦ by
    have h0 : w j = 0 := by simp [w, lp.single_apply, hj]
    rw [h0, withDensity_apply _ hB]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [(Lp.coeFn_zero ℂ 2 (ν.restrict (D j))).filter_mono
      (ae_mono Measure.restrict_le_self)] with θ hθ
    rw [hθ]; simp]
  rw [withDensity_apply _ hB, Measure.restrict_restrict hB,
    show w k = indicatorConstLp 2 hFm hFfin' 1 by simp [w],
    lintegral_congr_ae (show (fun θ ↦ ‖(indicatorConstLp 2 hFm hFfin' (1 : ℂ) :
      UnitAddCircle → ℂ) θ‖ₑ ^ 2) =ᵐ[ν.restrict (B ∩ D k)] F.indicator 1 from by
        filter_upwards [(indicatorConstLp_coeFn (p := 2) (hμs := hFfin') (c := (1 : ℂ))).filter_mono
          (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with θ hθ
        rw [hθ]; by_cases hmem : θ ∈ F <;> simp [hmem]),
    lintegral_indicator hFm, Measure.restrict_restrict hFm]
  simp only [Pi.one_apply, setLIntegral_one, Measure.restrict_apply hB]
  exact congrArg ν (by ext θ; simp only [mem_inter_iff]; tauto)

/-- **Uniqueness of the Hahn–Hellinger nested representation**: any `ℂ`-linear isometric equivalence
`H ≃ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (ν.restrict (D k))) 2` intertwining `U` with coordinatewise
multiplication by `fourier (-1)` for an antitone measurable family `D` on a `σ`-finite measure `ν`
with `ν (D 0)ᶜ = 0` has `ν` mutually absolutely continuous with `unitaryMaximalSpectralMeasure U hU`
and `(fun θ ↦ ENat.card {k : ℕ // θ ∈ D k}) =ᵐ[unitaryMaximalSpectralMeasure U hU]
unitaryMultiplicity U hU`. -/
theorem unitaryMultiplicity_ae_eq_of_hahnHellinger (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    [SecondCountableTopology H] {ν : Measure UnitAddCircle} [SigmaFinite ν]
    {D : ℕ → Set UnitAddCircle} (hDm : ∀ k, MeasurableSet (D k)) (hDanti : Antitone D)
    (hD0 : ν (D 0)ᶜ = 0)
    (Φ : H ≃ₗᵢ[ℂ] lp (fun k : ℕ ↦ Lp ℂ 2 (ν.restrict (D k))) 2)
    (hΦ : ∀ x : H, Φ (U x) = fourierNegOneMulLpSum (fun k ↦ ν.restrict (D k)) (Φ x)) :
    (ν ≪ unitaryMaximalSpectralMeasure U hU ∧ unitaryMaximalSpectralMeasure U hU ≪ ν) ∧
      (fun θ ↦ ENat.card {k : ℕ // θ ∈ D k}) =ᵐ[unitaryMaximalSpectralMeasure U hU]
        unitaryMultiplicity U hU := by
  let σ := unitaryMaximalSpectralMeasure U hU
  have hσ_ac : σ ≪ ν := (absolutelyContinuous_unitaryMaximalSpectralMeasure_iff U hU ν).mpr
    fun ξ ↦ Measure.AbsolutelyContinuous.mk fun B hB hνB ↦ by
      rw [spectralMeasure_eq_sum_of_intertwine U hU Φ.toLinearIsometry hΦ ξ,
        Measure.sum_apply _ hB, tsum_eq_zero_iff]
      exact fun _ ↦ withDensity_absolutelyContinuous _ _
        (Measure.restrict_le_self.absolutelyContinuous hνB)
  have hν_ac : ν ≪ σ := Measure.AbsolutelyContinuous.mk fun B hB hσB ↦ by
    have hcover : B = (B \ D 0) ∪ ⋃ n : ℕ, (B ∩ D 0 ∩ spanningSets ν n) := by
      ext θ; simp only [mem_union, Set.mem_sdiff, mem_inter_iff, ← inter_iUnion,
        iUnion_spanningSets, inter_univ]; by_cases h0 : θ ∈ D 0 <;> simp [h0]
    rw [hcover]; refine measure_union_null
      (measure_mono_null (sdiff_subset_compl (s := B) (t := D 0)) hD0)
      (measure_iUnion_null fun n ↦ ?_)
    let F := B ∩ D 0 ∩ spanningSets ν n
    have hFm : MeasurableSet F := (hB.inter (hDm 0)).inter (measurableSet_spanningSets ν n)
    have hFfin : ν F ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne
    have hm := single_spectralMeasure_eq U hU Φ hΦ 0 hFm
      (inter_subset_left.trans inter_subset_right) hFfin
    have h0 : (ν.restrict F) F = 0 := hm ▸ unitarySpectralMeasure_absolutelyContinuous_maximal
      U hU _ (measure_mono_null (inter_subset_left.trans inter_subset_left) hσB)
    rwa [Measure.restrict_apply_self] at h0
  refine ⟨⟨hν_ac, hσ_ac⟩, ?_⟩
  let C := unitaryMultiplicityLevel U hU
  have hDC (d : ℕ) : σ (D d \ C d) = 0 := by
    rw [show D d \ C d = ⋃ n : ℕ, ((D d ∩ spanningSets ν n) \ C d) by
      ext θ; simp only [Set.mem_sdiff, mem_iUnion, mem_inter_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_spanningSets ν ▸ mem_univ θ)
      exact ⟨n, ⟨h1, hn⟩, h2⟩]
    refine measure_iUnion_null fun n ↦ ?_
    let S := D d ∩ spanningSets ν n
    have hSm : MeasurableSet S := (hDm d).inter (measurableSet_spanningSets ν n)
    have hSfin : ν S ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν n)).ne
    exact measure_diff_eq_zero_of_orthogonal_cyclic_intertwine
      (measurableSet_unitaryMultiplicityLevel U hU) (antitone_unitaryMultiplicityLevel U hU)
      U hU (hahnHellingerEquiv U hU).toLinearIsometry (hahnHellingerEquiv_apply_unitary U hU)
      (fun i : Fin (d + 1) ↦ Φ.symm (lp.single 2 i.1 (indicatorConstLp 2 hSm
        ((Measure.restrict_le_self S).trans_lt hSfin.lt_top).ne 1)))
      (single_intertwine_orthog U hU Φ hΦ _) hSm fun i ↦ by
        rw [single_spectralMeasure_eq U hU Φ hΦ i.1 hSm
          (inter_subset_left.trans (hDanti (Nat.lt_succ_iff.mp i.2))) hSfin]
        exact ae_rnDeriv_restrict_pos_of_mutuallyAC hν_ac hσ_ac hSm
  have hCD (d : ℕ) : σ (C d \ D d) = 0 := by
    let Ψ := hahnHellingerEquiv U hU
    have hCm : MeasurableSet (C d) := measurableSet_unitaryMultiplicityLevel U hU d
    exact measure_diff_eq_zero_of_orthogonal_cyclic_intertwine hDm hDanti U hU
      Φ.toLinearIsometry hΦ
      (fun i : Fin (d + 1) ↦ Ψ.symm (lp.single 2 i.1 (indicatorConstLp 2 hCm
        ((Measure.restrict_le_self (C d)).trans_lt (measure_lt_top σ (C d))).ne 1)))
      (single_intertwine_orthog U hU Ψ (hahnHellingerEquiv_apply_unitary U hU) _) hCm fun i ↦ by
        rw [single_spectralMeasure_eq U hU Ψ (hahnHellingerEquiv_apply_unitary U hU) i.1 hCm
          (antitone_unitaryMultiplicityLevel U hU (Nat.lt_succ_iff.mp i.2)) (measure_ne_top σ _)]
        exact ae_rnDeriv_restrict_pos_of_mutuallyAC .rfl .rfl hCm
  have hall : ∀ᵐ θ ∂σ, ∀ d : ℕ, (θ ∈ D d ↔ θ ∈ C d) := by
    rw [ae_all_iff]; intro d; rw [ae_iff]
    refine measure_mono_null (fun θ hθ ↦ ?_) (measure_union_null (hDC d) (hCD d))
    by_cases h1 : θ ∈ D d
    · exact Or.inl ⟨h1, fun h2 ↦ hθ ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
    · exact Or.inr ⟨by by_contra h2; exact hθ ⟨fun hd ↦ absurd hd h1, fun hc ↦ absurd hc h2⟩, h1⟩
  filter_upwards [hall] with θ hθ
  exact enat_eq_of_forall_add_one_le_iff fun k ↦ (card_antitone_ge_iff hDanti θ k).trans (hθ k)

/-- **Unitary invariance of spectral multiplicity**: under a unitary intertwiner `V : H₁ ≃ₗᵢ[ℂ] H₂`,
`unitaryMultiplicity U₁ hU₁ =ᵐ[unitaryMaximalSpectralMeasure U₁ hU₁] unitaryMultiplicity U₂ hU₂`. -/
theorem unitaryMultiplicity_intertwine_ae_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SecondCountableTopology H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [SecondCountableTopology H₂] {U₁ : H₁ →L[ℂ] H₁} (hU₁ : U₁ ∈ unitary (H₁ →L[ℂ] H₁))
    {U₂ : H₂ →L[ℂ] H₂} (hU₂ : U₂ ∈ unitary (H₂ →L[ℂ] H₂)) (V : H₁ ≃ₗᵢ[ℂ] H₂)
    (hV : ∀ x, V (U₁ x) = U₂ (V x)) :
    unitaryMultiplicity U₁ hU₁ =ᵐ[unitaryMaximalSpectralMeasure U₁ hU₁]
      unitaryMultiplicity U₂ hU₂ := by
  have h := (unitaryMultiplicity_ae_eq_of_hahnHellinger U₁ hU₁
    (measurableSet_unitaryMultiplicityLevel U₂ hU₂) (antitone_unitaryMultiplicityLevel U₂ hU₂)
    (by convert ae_iff.mp (ae_one_le_unitaryMultiplicity U₂ hU₂) using 2
        ext θ; simp [unitaryMultiplicityLevel_def])
    (V.trans (hahnHellingerEquiv U₂ hU₂)) fun x ↦ by
      change hahnHellingerEquiv U₂ hU₂ (V (U₁ x)) = _
      rw [hV, hahnHellingerEquiv_apply_unitary]; rfl).2
  filter_upwards [h] with θ hθ; rw [← hθ, card_unitaryMultiplicityLevel]

end ModelConstruction
end HahnHellinger
end PaperLib.MeasureTheory
