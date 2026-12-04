module

public import PaperLib.Dynamics.NilfactorGowers.HostKraCube
public import PaperLib.Dynamics.NilfactorGowers.HostKraFactor
public import PaperLib.Dynamics.Ergodic.KroneckerSigmaAlgebra.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Progressive Systems: Host–Kra $U^2$ Seminorm Control and Kronecker Orthogonality

Host–Kra $U^2$ seminorm control of Kronecker orthogonality, $\mathcal{K}_T \le \mathcal{Z}_1(X)$
factor inclusion on standard Borel probability-preserving systems, vanishing correlation with
bounded Koopman eigenfunctions, and non-degenerate Bernoulli shift witnesses, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Dynamics.AvilaHochmanCore.IsKroneckerOrthogonal`: $L^2(\mu)$ observables whose
  conditional expectation onto $\mathcal{K}_T$ vanishes $\mu$-a.e.

## Main results

All declarations below live in `PaperLib.Dynamics.AvilaHochmanCore`:

- `hostKraCubicSeminorm_pos_of_norm_integral_pos`,
  `hostKraCubicSeminorm_two_pos_of_norm_integral_pos`.
- `isKroneckerOrthogonal_iff_mem_orthogonal`,
  `integral_mul_eigenfunction_eq_zero_of_isKroneckerOrthogonal`,
  `integral_mul_conj_eigenfunction_eq_zero_of_isKroneckerOrthogonal`.
- `isKroneckerOrthogonal_of_hostKraCubicSeminorm_two_eq_zero`,
  `hostKraCubicSeminorm_two_pos_of_not_isKroneckerOrthogonal`.
- `kroneckerSigmaAlgebra_le_hostKraFactorSubSigmaAlgebra_one`,
  `isKroneckerOrthogonal_of_condExp_hostKraFactor_one_eq_zero`.

## References

- B. Host and B. Kra, *Nonconventional ergodic averages and nilmanifolds*, Ann. of Math. (2)
  **161** (2005), no. 1, 397–488.
- N. Frantzikinakis and B. Kuca, *Joint ergodicity for commuting transformations and
  applications to polynomial sequences*, Invent. Math. **239** (2025), no. 2, 621–706.
- B. Kra, J. Moreira, F. K. Richter, and D. Robertson, *Problems on infinite sumsets in
  ergodic theory and combinatorics*, Invent. Math. **243** (2026), no. 1, 1–31.
-/

public section

open Filter Finset Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology

namespace PaperLib.Dynamics.AvilaHochmanCore

section KroneckerAndHostKraControl

/-- Positivity of $\|f\|_{U^k(X, \mu, T)}$ for $k \ge 1$ when $0 < \|\int_X f \, d\mu\|$. -/
theorem hostKraCubicSeminorm_pos_of_norm_integral_pos {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (T : X → X) {k : ℕ}
    (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) (hpos : 0 < ‖∫ x, f x ∂μ‖) :
    0 < MeasureTheory.hostKraCubicSeminorm μ T k f :=
  lt_of_lt_of_le hpos ((MeasureTheory.norm_integral_le_hostKraCubicSeminorm_one μ T hf).trans
    (MeasureTheory.hostKraCubicSeminorm_mono μ T le_rfl hk hf))

/-- Positivity of $\|f\|_{U^2(X, \mu, T)}$ when $0 < \|\int_X f \, d\mu\|$. -/
theorem hostKraCubicSeminorm_two_pos_of_norm_integral_pos {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] (T : X → X) {f : X → ℂ}
    (hf : MemLp f ⊤ μ) (hpos : 0 < ‖∫ x, f x ∂μ‖) :
    0 < MeasureTheory.hostKraCubicSeminorm μ T 2 f :=
  hostKraCubicSeminorm_pos_of_norm_integral_pos T (by norm_num) hf hpos

/-- An observable $f : X \to \mathbb{C}$ is **Kronecker orthogonal** for $(X, \mu, T)$ when
$f \in L^2(\mu)$ and $\mathbb{E}_\mu[f \mid \mathcal{K}_T] = 0$ $\mu$-a.e. -/
def IsKroneckerOrthogonal {X : Type*} [mX : MeasurableSpace X] (T : X → X) (μ : Measure X)
    (f : X → ℂ) : Prop :=
  MemLp f 2 μ ∧ μ[f | MeasureTheory.kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0

/-- Definitional unfolding of `PaperLib.Dynamics.AvilaHochmanCore.IsKroneckerOrthogonal`. -/
theorem isKroneckerOrthogonal_def {X : Type*} [mX : MeasurableSpace X] (T : X → X)
    (μ : Measure X) (f : X → ℂ) :
    IsKroneckerOrthogonal T μ f =
      (MemLp f 2 μ ∧ μ[f | MeasureTheory.kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0) := by rfl

/-- Logical characterization of `PaperLib.Dynamics.AvilaHochmanCore.IsKroneckerOrthogonal`. -/
@[grind =]
theorem isKroneckerOrthogonal_iff {X : Type*} [mX : MeasurableSpace X] {T : X → X}
    {μ : Measure X} {f : X → ℂ} :
    IsKroneckerOrthogonal T μ f ↔
      MemLp f 2 μ ∧ μ[f | MeasureTheory.kroneckerSigmaAlgebra mX T μ] =ᵐ[μ] 0 := by rfl

/-- Equivalence between `IsKroneckerOrthogonal T μ f` and orthogonality of `hf.toLp f` to
`MeasureTheory.kroneckerSubspace T μ hT` on finite measure spaces. -/
theorem isKroneckerOrthogonal_iff_mem_orthogonal {X : Type*} [mX : MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    IsKroneckerOrthogonal T μ f ↔ hf.toLp f ∈ (MeasureTheory.kroneckerSubspace T μ hT)ᗮ := by
  rw [isKroneckerOrthogonal_iff,
    MeasureTheory.mem_kroneckerSubspace_orthogonal_iff_condExp_ae_eq_zero hT hf]
  exact and_iff_right hf

private lemma integral_mul_condExp_of_memLp_two {X : Type*} {m : MeasurableSpace X}
    [mX : MeasurableSpace X] (hm : m ≤ mX) {μ : Measure X} [IsFiniteMeasure μ]
    {f g : X → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hgm : AEStronglyMeasurable[m] g μ) :
    ∫ x, f x * g x ∂μ = ∫ x, μ[f | m] x * g x ∂μ := by
  have : @SigmaFinite X m (μ.trim hm) :=
    @IsFiniteMeasure.toSigmaFinite X m (μ.trim hm) (isFiniteMeasure_trim hm)
  have hpull : μ[fun x ↦ f x * g x | m] =ᵐ[μ] fun x ↦ μ[f | m] x * g x :=
    MeasureTheory.condExp_bilin_of_aestronglyMeasurable_right (.mul ℝ ℂ)
      hgm (hf.integrable_mul hg) (hf.integrable one_le_two)
  rw [← MeasureTheory.integral_condExp hm]; exact integral_congr_ae hpull

/-- If $f$ is Kronecker orthogonal for $(X, \mu, T)$ on a finite measure space, then
$\int_X f(x) \varphi(x) \, d\mu(x) = 0$ for every bounded measurable Koopman eigenfunction
$\varphi$. -/
theorem integral_mul_eigenfunction_eq_zero_of_isKroneckerOrthogonal {X : Type*}
    [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {f φ : X → ℂ}
    {c : ℂ} (hf : IsKroneckerOrthogonal T μ f) (hφm : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) (hφ : MeasureTheory.IsKoopmanEigenfunction T μ c φ) :
    ∫ x, f x * φ x ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hφ_mK :=
    MeasureTheory.measurable_kroneckerSigmaAlgebra_of_isKoopmanEigenfunction hφm ⟨C, hC⟩ hφ
  have hφ_top := memLp_top_of_bound (μ := μ) hφm.aestronglyMeasurable C (Eventually.of_forall hC)
  rw [isKroneckerOrthogonal_iff] at hf
  rw [integral_mul_condExp_of_memLp_two (MeasureTheory.kroneckerSigmaAlgebra_le mX T μ)
    hf.1 (hφ_top.mono_exponent le_top) hφ_mK.stronglyMeasurable.aestronglyMeasurable]
  refine integral_eq_zero_of_ae ?_; filter_upwards [hf.2] with x hx; rw [hx, Pi.zero_apply,
    zero_mul]

/-- Conjugate form of `integral_mul_eigenfunction_eq_zero_of_isKroneckerOrthogonal`. -/
theorem integral_mul_conj_eigenfunction_eq_zero_of_isKroneckerOrthogonal {X : Type*}
    [mX : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {T : X → X} {f φ : X → ℂ}
    {c : ℂ} (hf : IsKroneckerOrthogonal T μ f) (hφm : Measurable φ)
    (hbdd : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C) (hφ : MeasureTheory.IsKoopmanEigenfunction T μ c φ) :
    ∫ x, f x * starRingEnd ℂ (φ x) ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  exact integral_mul_eigenfunction_eq_zero_of_isKroneckerOrthogonal hf
    (continuous_star.measurable.comp hφm) ⟨C, fun x ↦ by simpa using hC x⟩ hφ.conj

private lemma memLp_top_indicator {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    {A : Set Y} (hA : MeasurableSet A) :
    MemLp (A.indicator fun _ ↦ (1 : ℂ)) ⊤ ν :=
  memLp_top_of_bound (stronglyMeasurable_const.indicator hA).aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ A <;> simp [hy])

private lemma exists_invariants_measurable_ae_eq_of_comp_ae_eq {Y : Type*} [MeasurableSpace Y]
    {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {ν : Measure Y} {S : Y → Y} (hS : MeasurePreserving S ν ν)
    {F : Y → E} (hFm : AEMeasurable F ν) (hinv : F ∘ S =ᵐ[ν] F) :
    ∃ G : Y → E, Measurable[MeasurableSpace.invariants S] G ∧ G =ᵐ[ν] F := by
  let F₀ : Y → E := hFm.mk F; have hF₀m : Measurable F₀ := hFm.measurable_mk
  have hF₀ae : F =ᵐ[ν] F₀ := hFm.ae_eq_mk
  have hF₀inv : F₀ ∘ S =ᵐ[ν] F₀ :=
    (hS.quasiMeasurePreserving.ae_eq_comp hF₀ae.symm).trans (hinv.trans hF₀ae)
  have hiter (n : ℕ) : F₀ ∘ S^[n] =ᵐ[ν] F₀ := by
    induction n with
    | zero => exact EventuallyEq.rfl
    | succ n ih =>
      rw [show F₀ ∘ S^[n + 1] =
        (F₀ ∘ S^[n]) ∘ S by ext y; exact congrArg F₀ (iterate_succ_apply S n y)]
      exact (hS.quasiMeasurePreserving.ae_eq_comp ih).trans hF₀inv
  let Eset : Set Y := {y : Y | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → F₀ (S^[n] y) = F₀ (S^[N] y)}
  have hEm : MeasurableSet Eset := by
    rw [show Eset = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {y : Y | F₀ (S^[n] y) = F₀ (S^[N] y)} by
      ext y; simp [Eset]]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    rw [show {y : Y | F₀ (S^[n] y) = F₀ (S^[N] y)} =
        (fun y ↦ F₀ (S^[n] y) - F₀ (S^[N] y)) ⁻¹' {0} by ext y; simp [sub_eq_zero]]
    exact (measurableSet_singleton (0 : E)).preimage
      ((hF₀m.comp (hS.measurable.iterate n)).sub (hF₀m.comp (hS.measurable.iterate N)))
  have hEinv : S ⁻¹' Eset = Eset := by
    ext y; simp only [Set.mem_preimage, Eset, Set.mem_ofPred_eq]
    refine ⟨fun ⟨N, hN⟩ ↦ ⟨N + 1, fun n hn ↦ ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun n hn ↦ ?_⟩⟩
    · rw [show n = (n - 1) + 1 by omega, iterate_succ_apply S (n - 1) y, iterate_succ_apply S N y]
      exact hN (n - 1) (by omega)
    · rw [← iterate_succ_apply S n y, ← iterate_succ_apply S N y]
      exact (hN (n + 1) (by omega)).trans (hN (N + 1) (by omega)).symm
  classical
  let G : Y → E := fun y ↦ if hy : y ∈ Eset then F₀ (S^[Nat.find hy] y) else 0
  have hGinv (y : Y) : G (S y) = G y := by
    by_cases hy : y ∈ Eset
    · have hSy : S y ∈ Eset := by rwa [← Set.mem_preimage, hEinv]
      simp only [G, hy, hSy, ↓reduceDIte]
      set N₁ := Nat.find hy; set N₂ := Nat.find hSy; set M := max N₁ (N₂ + 1)
      have h1 := Nat.find_spec hy M (le_max_left _ _); have h2 :=
        Nat.find_spec hSy (M - 1) (by omega)
      rw [← iterate_succ_apply S (M - 1) y, show (M - 1).succ =
        M by omega] at h2; exact h2.symm.trans h1
    · simp [G, hy, show S y ∉ Eset by rwa [← Set.mem_preimage, hEinv]]
  have hGm : Measurable G := by
    refine measurable_of_tendsto_metrizable (f := fun n y ↦ Eset.indicator (fun z ↦ F₀ (S^[n] z)) y)
      (fun n ↦ (hF₀m.comp (hS.measurable.iterate n)).indicator hEm) (tendsto_pi_nhds.mpr fun y ↦ ?_)
    by_cases hy : y ∈ Eset
    · refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨Nat.find hy, fun n hn ↦ ?_⟩)
      simp only [Eset.indicator_of_mem hy, G, hy, ↓reduceDIte]; exact (Nat.find_spec hy n hn).symm
    · simp only [Eset.indicator_of_notMem hy, G, hy, ↓reduceDIte, tendsto_const_nhds]
  refine ⟨G, fun B hB ↦ ⟨hB.preimage hGm, by ext y; simp only [Set.mem_preimage, hGinv]⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr hiter, hF₀ae] with y hy hFy
  have hyE : y ∈ Eset := ⟨0, fun n _ ↦ hy n⟩; simp only [G, hyE, ↓reduceDIte]
  exact (hy (Nat.find hyE)).trans hFy.symm

private lemma condExp_invariants_ae_eq_self {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : MeasurePreserving S ν ν)
    {F : Y → ℂ} (hF : Integrable F ν) (hinv : F ∘ S =ᵐ[ν] F) :
    ν[F | MeasurableSpace.invariants S] =ᵐ[ν] F := by
  obtain ⟨G, hGm, hGae⟩ :=
    exists_invariants_measurable_ae_eq_of_comp_ae_eq hS hF.aestronglyMeasurable.aemeasurable hinv
  exact ((condExp_congr_ae hGae.symm).trans (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
    (MeasurableSpace.invariants_le S) hGm.stronglyMeasurable (hF.congr hGae.symm)))).trans hGae

private lemma integral_cubeSlice {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ) (b : Bool)
    {F : ((Fin k → Bool) → X) → ℂ} (hF : MemLp F ⊤ (MeasureTheory.hostKraCubeMeasure μ T k)) :
    ∫ x, F (if b then MeasureTheory.cubeSliceTrue x else MeasureTheory.cubeSliceFalse x)
        ∂MeasureTheory.hostKraCubeMeasure μ T (k + 1) =
      ∫ y, F y ∂MeasureTheory.hostKraCubeMeasure μ T k := by
  have : IsProbabilityMeasure (MeasureTheory.hostKraCubeMeasure μ T k) :=
    MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T k
  cases b
  · have hmul :=
      MeasureTheory.integral_mul_hostKraCubeMeasure_succ μ T k hF (memLp_top_const (1 : ℂ))
    simp only [mul_one, Bool.false_eq_true, ↓reduceIte] at hmul ⊢
    rw [hmul, condExp_const (MeasurableSpace.invariants_le _) (1 : ℂ)]
    simp_rw [mul_one]; exact integral_condExp (MeasurableSpace.invariants_le _)
  · have hmul :=
      MeasureTheory.integral_mul_hostKraCubeMeasure_succ μ T k (memLp_top_const (1 : ℂ)) hF
    simp only [one_mul, ↓reduceIte] at hmul ⊢
    rw [hmul, condExp_const (MeasurableSpace.invariants_le _) (1 : ℂ)]
    simp_rw [one_mul]; exact integral_condExp (MeasurableSpace.invariants_le _)

private lemma measurePreserving_cubeSlice {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ) (b : Bool) :
    MeasurePreserving
      (fun x ↦ if b then MeasureTheory.cubeSliceTrue (X := X) (k := k) x
        else MeasureTheory.cubeSliceFalse (X := X) (k := k) x)
      (MeasureTheory.hostKraCubeMeasure μ T (k + 1))
      (MeasureTheory.hostKraCubeMeasure μ T k) := by
  let ν := MeasureTheory.hostKraCubeMeasure μ T k
  let ν' := MeasureTheory.hostKraCubeMeasure μ T (k + 1)
  have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T k
  have : IsProbabilityMeasure ν' :=
    MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T (k + 1)
  let sl := fun x ↦ if b then MeasureTheory.cubeSliceTrue (X := X) (k := k) x
    else MeasureTheory.cubeSliceFalse (X := X) (k := k) x
  have hm : Measurable sl := by
    cases b <;> exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  change Measure.map sl ν' s = ν s; rw [Measure.map_apply hm hs]
  let ind : ((Fin k → Bool) → X) → ℂ := s.indicator fun _ ↦ (1 : ℂ)
  have hint := integral_cubeSlice μ T k b (memLp_top_indicator ν hs)
  rw [show (fun x ↦ ind (sl x)) = (sl ⁻¹' s).indicator fun _ ↦ (1 : ℂ) by
    ext x; by_cases hx : sl x ∈ s <;> simp [ind, hx],
    integral_indicator (hs.preimage hm), integral_indicator hs,
    setIntegral_const, setIntegral_const] at hint
  have hre := congrArg Complex.re hint
  simp only [Complex.real_smul, Complex.ofReal_re, mul_one] at hre
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν' _) (measure_ne_top ν _)).mp hre

private lemma ae_eq_cubeSlice_of_comp_ae_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    (k : ℕ) {F : ((Fin k → Bool) → X) → ℂ}
    (hF : MemLp F ⊤ (MeasureTheory.hostKraCubeMeasure μ T k))
    (hinv : F ∘ MeasureTheory.cubeDiagMap T k =ᵐ[MeasureTheory.hostKraCubeMeasure μ T k] F) :
    (fun x ↦ F (MeasureTheory.cubeSliceFalse x)) =ᵐ[MeasureTheory.hostKraCubeMeasure μ T (k + 1)]
      fun x ↦ F (MeasureTheory.cubeSliceTrue x) := by
  let ν := MeasureTheory.hostKraCubeMeasure μ T k
  let ν' := MeasureTheory.hostKraCubeMeasure μ T (k + 1)
  have : IsProbabilityMeasure ν := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T k
  have : IsProbabilityMeasure ν' :=
    MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T (k + 1)
  have hS := MeasureTheory.measurePreserving_cubeDiagMap_hostKraCubeMeasure hT k
  have hFc : MemLp (starRingEnd ℂ ∘ F) ⊤ ν := hF.star
  have hF_sq : MemLp (fun y ↦ F y * starRingEnd ℂ (F y)) ⊤ ν :=
    hF.fun_mul (p := ⊤) (q := ⊤) hFc
  have hceF := condExp_invariants_ae_eq_self hS (hF.integrable le_top) hinv
  have hceFc := condExp_invariants_ae_eq_self hS (hFc.integrable le_top)
    (hinv.mono fun y hy ↦ congrArg (starRingEnd ℂ) hy)
  have h00 : ∫ x, F (MeasureTheory.cubeSliceFalse x) *
      starRingEnd ℂ (F (MeasureTheory.cubeSliceFalse x)) ∂ν' =
      ∫ y, F y * starRingEnd ℂ (F y) ∂ν := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using integral_cubeSlice μ T k false hF_sq
  have h11 : ∫ x, F (MeasureTheory.cubeSliceTrue x) *
      starRingEnd ℂ (F (MeasureTheory.cubeSliceTrue x)) ∂ν' =
      ∫ y, F y * starRingEnd ℂ (F y) ∂ν := by
    simpa only [↓reduceIte] using integral_cubeSlice μ T k true hF_sq
  have h01 : ∫ x, F (MeasureTheory.cubeSliceFalse x) *
      starRingEnd ℂ (F (MeasureTheory.cubeSliceTrue x)) ∂ν' =
      ∫ y, F y * starRingEnd ℂ (F y) ∂ν := by
    change ∫ x, F (MeasureTheory.cubeSliceFalse x) *
        (starRingEnd ℂ ∘ F) (MeasureTheory.cubeSliceTrue x) ∂ν' = _
    rw [MeasureTheory.integral_mul_hostKraCubeMeasure_succ μ T k hF hFc]
    refine integral_congr_ae ?_; filter_upwards [hceF, hceFc] with y hy1 hy2; rw [hy1, hy2]; rfl
  have h10 : ∫ x, F (MeasureTheory.cubeSliceTrue x) *
      starRingEnd ℂ (F (MeasureTheory.cubeSliceFalse x)) ∂ν' =
      ∫ y, F y * starRingEnd ℂ (F y) ∂ν := by
    rw [integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)]
    change ∫ x, (starRingEnd ℂ ∘ F) (MeasureTheory.cubeSliceFalse x) *
        F (MeasureTheory.cubeSliceTrue x) ∂ν' = _
    rw [MeasureTheory.integral_mul_hostKraCubeMeasure_succ μ T k hFc hF]
    refine integral_congr_ae ?_
    filter_upwards [hceFc, hceF] with y hy1 hy2; rw [hy1, hy2, mul_comm]; rfl
  have hmpF : MeasurePreserving MeasureTheory.cubeSliceFalse ν' ν := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using measurePreserving_cubeSlice μ T k false
  have hmpT : MeasurePreserving MeasureTheory.cubeSliceTrue ν' ν := by
    simpa only [↓reduceIte] using measurePreserving_cubeSlice μ T k true
  let F0 := F ∘ MeasureTheory.cubeSliceFalse; let F1 := F ∘ MeasureTheory.cubeSliceTrue
  have hF0_top : MemLp F0 ⊤ ν' := hF.comp_measurePreserving hmpF
  have hF1_top : MemLp F1 ⊤ ν' := hF.comp_measurePreserving hmpT
  have hint_top {G0 G1 : ((Fin (k + 1) → Bool) → X) → ℂ}
      (h0 : MemLp G0 ⊤ ν') (h1 : MemLp G1 ⊤ ν') :
      Integrable (fun x ↦ G0 x * starRingEnd ℂ (G1 x)) ν' := by
    simpa only [Pi.star_apply, Complex.star_def] using
      (h0.fun_mul (p := ⊤) (q := ⊤) h1.star).integrable le_top
  have hI0 : Integrable (fun x ↦ F0 x * starRingEnd ℂ (F0 x) - F0 x * starRingEnd ℂ (F1 x)) ν' :=
    (hint_top hF0_top hF0_top).sub (hint_top hF0_top hF1_top)
  have hI1 : Integrable (fun x ↦ F1 x * starRingEnd ℂ (F0 x) - F1 x * starRingEnd ℂ (F1 x)) ν' :=
    (hint_top hF1_top hF0_top).sub (hint_top hF1_top hF1_top)
  have hint_zero : ∫ x, (F0 x - F1 x) * starRingEnd ℂ (F0 x - F1 x) ∂ν' = 0 := by
    have hexp : (fun x ↦ (F0 x - F1 x) * starRingEnd ℂ (F0 x - F1 x)) =
        fun x ↦ (F0 x * starRingEnd ℂ (F0 x) - F0 x * starRingEnd ℂ (F1 x)) -
          (F1 x * starRingEnd ℂ (F0 x) - F1 x * starRingEnd ℂ (F1 x)) := by
      ext x; rw [map_sub]; ring
    rw [hexp, integral_sub hI0 hI1, integral_sub (hint_top hF0_top hF0_top)
      (hint_top hF0_top hF1_top), integral_sub (hint_top hF1_top hF0_top)
      (hint_top hF1_top hF1_top)]
    dsimp only [F0, F1, Function.comp_apply]; rw [h00, h01, h10, h11]; ring
  have hdiff : MemLp (fun x ↦ F0 x - F1 x) ⊤ ν' := hF0_top.sub hF1_top
  have hnorm_zero : ∫ x, ‖F0 x - F1 x‖ ^ 2 ∂ν' = 0 := by
    have hre := congrArg Complex.re hint_zero
    have heq : (fun x ↦ ‖F0 x - F1 x‖ ^ 2) =
        fun x ↦ Complex.reCLM ((F0 x - F1 x) * starRingEnd ℂ (F0 x - F1 x)) := by
      ext x; rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re]
    rw [heq, Complex.reCLM.integral_comp_comm (hint_top hdiff hdiff)]; simpa using hre
  have hae_sq := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    ((hdiff.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)).integrable_norm_pow
      (by norm_num))).mp hnorm_zero
  filter_upwards [hae_sq] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hx))

private lemma ae_eq_cube_two_of_comp_ae_eq {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    {w : X → ℂ} (hw : MemLp w ⊤ μ) (hinv : w ∘ T =ᵐ[μ] w) (ω : Fin 2 → Bool) :
    (fun x : (Fin 2 → Bool) → X ↦ w (x ω)) =ᵐ[MeasureTheory.hostKraCubeMeasure μ T 2]
      fun x ↦ w (x (fun _ ↦ false)) := by
  let ν₁ := MeasureTheory.hostKraCubeMeasure μ T 1
  let ν₂ := MeasureTheory.hostKraCubeMeasure μ T 2
  let η₀ : Fin 1 → Bool := fun _ ↦ false; let η₁ : Fin 1 → Bool := fun _ ↦ true
  have : IsProbabilityMeasure (MeasureTheory.hostKraCubeMeasure μ T 0) :=
    MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 0
  have : IsProbabilityMeasure ν₁ := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 1
  have : IsProbabilityMeasure ν₂ := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 2
  have hmp0 : MeasurePreserving (fun y : (Fin 0 → Bool) → X ↦ y (fun _ ↦ false))
      (MeasureTheory.hostKraCubeMeasure μ T 0) μ :=
    ⟨measurable_pi_apply _, MeasureTheory.map_eval_hostKraCubeMeasure μ T 0 (fun _ ↦ false)⟩
  have h1 : (fun y : (Fin 1 → Bool) → X ↦ w (y η₀)) =ᵐ[ν₁] fun y ↦ w (y η₁) := by
    have hslice := ae_eq_cubeSlice_of_comp_ae_eq hT 0 (hw.comp_measurePreserving hmp0)
      (hmp0.quasiMeasurePreserving.ae_eq_comp hinv)
    filter_upwards [hslice] with y hy
    have hy0 : MeasureTheory.cubeSliceFalse y (fun _ ↦ false) = y η₀ :=
      congrArg y (by ext i; fin_cases i; rfl)
    have hy1 : MeasureTheory.cubeSliceTrue y (fun _ ↦ false) = y η₁ :=
      congrArg y (by ext i; fin_cases i; rfl)
    dsimp only [Function.comp_apply] at hy; simpa only [hy0, hy1] using hy
  have hmp1 (η : Fin 1 → Bool) : MeasurePreserving (fun y : (Fin 1 → Bool) → X ↦ y η) ν₁ μ :=
    ⟨measurable_pi_apply _, MeasureTheory.map_eval_hostKraCubeMeasure μ T 1 η⟩
  have hslice0 := ae_eq_cubeSlice_of_comp_ae_eq hT 1 (hw.comp_measurePreserving (hmp1 η₀))
    ((hmp1 η₀).quasiMeasurePreserving.ae_eq_comp hinv)
  have hslice1 := ae_eq_cubeSlice_of_comp_ae_eq hT 1 (hw.comp_measurePreserving (hmp1 η₁))
    ((hmp1 η₁).quasiMeasurePreserving.ae_eq_comp hinv)
  have hmpF1 : MeasurePreserving MeasureTheory.cubeSliceFalse ν₂ ν₁ := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using measurePreserving_cubeSlice μ T 1 false
  have hs (b₀ b₁ : Bool) : Fin.snoc (fun _ : Fin 1 ↦ b₀) b₁ = ![b₀, b₁] := by
    ext i; fin_cases i <;> rfl
  filter_upwards [hslice0, hslice1, hmpF1.quasiMeasurePreserving.ae_eq_comp h1] with x hx0 hx1 hx01
  have h00_01 : w (x ![false, false]) = w (x ![false, true]) := by
    dsimp only [Function.comp_apply, MeasureTheory.cubeSliceFalse_apply,
      MeasureTheory.cubeSliceTrue_apply] at hx0; rwa [hs false false, hs false true] at hx0
  have h10_11 : w (x ![true, false]) = w (x ![true, true]) := by
    dsimp only [Function.comp_apply, MeasureTheory.cubeSliceFalse_apply,
      MeasureTheory.cubeSliceTrue_apply] at hx1; rwa [hs true false, hs true true] at hx1
  have h00_10 : w (x ![false, false]) = w (x ![true, false]) := by
    dsimp only [Function.comp_apply, MeasureTheory.cubeSliceFalse_apply] at hx01
    rwa [hs false false, hs true false] at hx01
  rw [show (fun _ : Fin 2 ↦ false) = ![false, false] by ext i; fin_cases i <;> rfl]
  cases h0 : ω 0 <;> cases h1 : ω 1
  · rw [show ω = ![false, false] by ext i; fin_cases i <;> simp [h0, h1]]
  · rw [show ω = ![false, true] by ext i; fin_cases i <;> simp [h0, h1]]; exact h00_01.symm
  · rw [show ω = ![true, false] by ext i; fin_cases i <;> simp [h0, h1]]; exact h00_10.symm
  · rw [show ω = ![true, true] by ext i; fin_cases i <;> simp [h0, h1]]
    exact (h00_10.trans h10_11).symm

private lemma hostKraCubicProd_two_apply {X : Type*} (h : X → ℂ) (x : (Fin 2 → Bool) → X) :
    MeasureTheory.hostKraCubicProd 2 h x =
      h (x ![false, false]) * starRingEnd ℂ (h (x ![true, false])) *
        starRingEnd ℂ (h (x ![false, true])) * h (x ![true, true]) := by
  have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![true, false], ![false, true], ![true, true]} := by decide
  rw [MeasureTheory.hostKraCubicProd_def, huniv, Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  have hw00 : AddCommGroup.cubeWeight ![false, false] = 0 := by decide
  have hw10 : AddCommGroup.cubeWeight ![true, false] = 1 := by decide
  have hw01 : AddCommGroup.cubeWeight ![false, true] = 1 := by decide
  have hw11 : AddCommGroup.cubeWeight ![true, true] = 2 := by decide
  rw [hw00, hw10, hw01, hw11, AddCommGroup.parityConj_zero,
    AddCommGroup.parityConj_of_even even_two]
  simp_rw [AddCommGroup.parityConj_one]; ring

private lemma indicator_comp_ae_eq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) {S : Set Y}
    {g : Y → Y} (hg : g ⁻¹' S = S) :
    (S.indicator fun _ ↦ (1 : ℂ)) ∘ g =ᵐ[ν] S.indicator fun _ ↦ (1 : ℂ) :=
  Eventually.of_forall fun y ↦ by
    have hmem : g y ∈ S ↔ y ∈ S := by rw [← Set.mem_preimage, hg]
    dsimp only [Function.comp_apply]; by_cases hy : y ∈ S <;> simp [hy, hmem.mpr, mt hmem.mp]

private lemma hostKraCubicSeminorm_two_indicator_eq_zero {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {A : Set X} (hA : MeasurableSet A) (hA_inv : T ⁻¹' A = A)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) (hf0 : MeasureTheory.hostKraCubicSeminorm μ T 2 f = 0) :
    MeasureTheory.hostKraCubicSeminorm μ T 2
      (fun x ↦ A.indicator (fun _ ↦ (1 : ℂ)) x * f x) = 0 := by
  let wA : X → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let wAc : X → ℂ := Aᶜ.indicator fun _ ↦ (1 : ℂ)
  have hwA_top := memLp_top_indicator μ hA; have hwAc_top := memLp_top_indicator μ hA.compl
  let ν₂ := MeasureTheory.hostKraCubeMeasure μ T 2
  have : IsProbabilityMeasure ν₂ := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 2
  have hallA := ae_all_iff.mpr
    (ae_eq_cube_two_of_comp_ae_eq hT hwA_top (indicator_comp_ae_eq μ hA_inv))
  have hallAc := ae_all_iff.mpr (ae_eq_cube_two_of_comp_ae_eq hT hwAc_top
    (indicator_comp_ae_eq μ (by rw [Set.preimage_compl, hA_inv])))
  let ω₀ : Fin 2 → Bool := fun _ ↦ false
  have hsum_ae : (fun x ↦ MeasureTheory.hostKraCubicProd 2 (fun u ↦ wA u * f u) x +
        MeasureTheory.hostKraCubicProd 2 (fun u ↦ wAc u * f u) x) =ᵐ[ν₂]
      MeasureTheory.hostKraCubicProd 2 f := by
    filter_upwards [hallA, hallAc] with x hxA hxAc
    have hprod_ind (S : Set X) (hS : ∀ ω : Fin 2 → Bool,
        (S.indicator fun _ ↦ (1 : ℂ)) (x ω) = (S.indicator fun _ ↦ (1 : ℂ)) (x ω₀)) :
        MeasureTheory.hostKraCubicProd 2 (fun u ↦ (S.indicator fun _ ↦ (1 : ℂ)) u * f u) x =
          (S.indicator fun _ ↦ (1 : ℂ)) (x ω₀) * MeasureTheory.hostKraCubicProd 2 f x := by
      have hconj : starRingEnd ℂ (S.indicator (fun _ ↦ (1 : ℂ)) (x ω₀)) =
          S.indicator (fun _ ↦ (1 : ℂ)) (x ω₀) := by by_cases hz : x ω₀ ∈ S <;> simp [hz]
      have hpow4 : (S.indicator (fun _ ↦ (1 : ℂ)) (x ω₀)) ^ 4 =
          S.indicator (fun _ ↦ (1 : ℂ)) (x ω₀) := by by_cases hz : x ω₀ ∈ S <;> simp [hz]
      have hmul (ω : Fin 2 → Bool) : AddCommGroup.parityConj (AddCommGroup.cubeWeight ω)
            (S.indicator (fun _ ↦ (1 : ℂ)) (x ω) * f (x ω)) =
          S.indicator (fun _ ↦ (1 : ℂ)) (x ω₀) *
            AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω)) := by
        rw [hS ω]
        rcases Nat.even_or_odd (AddCommGroup.cubeWeight ω) with hev | hod
        · simp [AddCommGroup.parityConj_of_even hev]
        · simp_rw [AddCommGroup.parityConj_of_odd hod]; rw [map_mul, hconj]
      simp_rw [MeasureTheory.hostKraCubicProd_def, hmul, Finset.prod_mul_distrib,
        Finset.prod_const, show (Finset.univ : Finset (Fin 2 → Bool)).card = 4 by decide, hpow4]
    rw [hprod_ind A hxA, hprod_ind Aᶜ hxAc, ← add_mul,
      show wA (x ω₀) + wAc (x ω₀) = 1 by dsimp only [wA, wAc]; by_cases hx : x ω₀ ∈ A <;> simp [hx],
      one_mul]
  have hfA_top : MemLp (fun u ↦ wA u * f u) ⊤ μ := hwA_top.fun_mul (p := ⊤) (q := ⊤) hf
  have hfAc_top : MemLp (fun u ↦ wAc u * f u) ⊤ μ := hwAc_top.fun_mul (p := ⊤) (q := ⊤) hf
  have hint_sum : MeasureTheory.hostKraCubicIntegral μ T 2 (fun u ↦ wA u * f u) +
      MeasureTheory.hostKraCubicIntegral μ T 2 (fun u ↦ wAc u * f u) =
      MeasureTheory.hostKraCubicIntegral μ T 2 f := by
    simp only [MeasureTheory.hostKraCubicIntegral_def]
    rw [← integral_add ((MeasureTheory.memLp_top_hostKraCubicProd μ T 2 hfA_top).integrable le_top)
      ((MeasureTheory.memLp_top_hostKraCubicProd μ T 2 hfAc_top).integrable le_top)]
    exact integral_congr_ae hsum_ae
  have hre_sum : (MeasureTheory.hostKraCubicIntegral μ T 2 (fun u ↦ wA u * f u)).re +
      (MeasureTheory.hostKraCubicIntegral μ T 2 (fun u ↦ wAc u * f u)).re = 0 := by
    have hf_re : (MeasureTheory.hostKraCubicIntegral μ T 2 f).re = 0 := by
      rw [← MeasureTheory.hostKraCubicSeminorm_pow_two_pow μ T (by norm_num) hf, hf0]; norm_num
    simpa [hf_re] using congrArg Complex.re hint_sum
  have hreA := MeasureTheory.hostKraCubicIntegral_re_nonneg μ T (by norm_num : 1 ≤ 2) hfA_top
  have hreAc := MeasureTheory.hostKraCubicIntegral_re_nonneg μ T (by norm_num : 1 ≤ 2) hfAc_top
  rw [MeasureTheory.hostKraCubicSeminorm_def, show
    (MeasureTheory.hostKraCubicIntegral μ T 2 (fun u ↦ wA u * f u)).re = 0 by linarith]; norm_num

private lemma setIntegral_mul_unitEigen_eq_zero {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) {f u e : X → ℂ} (hf : MemLp f ⊤ μ)
    (hf0 : MeasureTheory.hostKraCubicSeminorm μ T 2 f = 0) (hu_top : MemLp u ⊤ μ)
    {c : ℂ} (hc1 : ‖c‖ = 1) (hu_comp : u ∘ T =ᵐ[μ] fun x ↦ c * u x)
    (hu_conj : ∀ x, starRingEnd ℂ (u x) * u x = e x) {E₀ : Set X} (hE₀_m : MeasurableSet E₀)
    (hE₀_inv : T ⁻¹' E₀ = E₀) (he_E₀ : e =ᵐ[μ] E₀.indicator fun _ ↦ (1 : ℂ))
    {A : Set X} (hA_inv_m : MeasurableSet[MeasurableSpace.invariants T] A) :
    ∫ x in A, f x * starRingEnd ℂ (u x) ∂μ = 0 := by
  obtain ⟨hA_m, hA_inv⟩ := hA_inv_m
  let ν₁ := MeasureTheory.hostKraCubeMeasure μ T 1
  let ν₂ := MeasureTheory.hostKraCubeMeasure μ T 2
  have : IsProbabilityMeasure ν₁ := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 1
  have : IsProbabilityMeasure ν₂ := MeasureTheory.isProbabilityMeasure_hostKraCubeMeasure μ T 2
  let η₀ : Fin 1 → Bool := fun _ ↦ false; let η₁ : Fin 1 → Bool := fun _ ↦ true
  have hmp1 (η : Fin 1 → Bool) : MeasurePreserving (fun y : (Fin 1 → Bool) → X ↦ y η) ν₁ μ :=
    ⟨measurable_pi_apply _, MeasureTheory.map_eval_hostKraCubeMeasure μ T 1 η⟩
  let I : ((Fin 1 → Bool) → X) → ℂ := fun y ↦ starRingEnd ℂ (u (y η₀)) * u (y η₁)
  have hI_top : MemLp I ⊤ ν₁ :=
    (hu_top.comp_measurePreserving (hmp1 η₀)).star.fun_mul (p := ⊤) (q := ⊤)
      (hu_top.comp_measurePreserving (hmp1 η₁))
  have hI_inv : I ∘ MeasureTheory.cubeDiagMap T 1 =ᵐ[ν₁] I := by
    filter_upwards [(hmp1 η₀).quasiMeasurePreserving.ae_eq_comp hu_comp,
      (hmp1 η₁).quasiMeasurePreserving.ae_eq_comp hu_comp] with y hy₀ hy₁
    dsimp only [Function.comp_apply, I, MeasureTheory.cubeDiagMap_apply] at hy₀ hy₁ ⊢
    rw [hy₀, hy₁, map_mul]
    have hcc : starRingEnd ℂ c * c = 1 := by
      rw [Complex.conj_mul', hc1, Complex.ofReal_one, one_pow]
    calc starRingEnd ℂ c * starRingEnd ℂ (u (y η₀)) * (c * u (y η₁))
      _ = (starRingEnd ℂ c * c) * (starRingEnd ℂ (u (y η₀)) * u (y η₁)) := by ring
      _ = starRingEnd ℂ (u (y η₀)) * u (y η₁) := by rw [hcc, one_mul]
  have hI_slice := ae_eq_cubeSlice_of_comp_ae_eq hT 1 hI_top hI_inv
  have hmp2 (ω : Fin 2 → Bool) : MeasurePreserving (fun x : (Fin 2 → Bool) → X ↦ x ω) ν₂ μ :=
    ⟨measurable_pi_apply _, MeasureTheory.map_eval_hostKraCubeMeasure μ T 2 ω⟩
  let AE := A ∩ E₀; have hAE_m : MeasurableSet AE := hA_m.inter hE₀_m
  have hAE_semi := hostKraCubicSeminorm_two_indicator_eq_zero hT hAE_m
    (by ext x; simp [AE, Set.preimage_inter, hA_inv, hE₀_inv]) hf hf0
  let wA : X → ℂ := A.indicator fun _ ↦ (1 : ℂ)
  let wE : X → ℂ := E₀.indicator fun _ ↦ (1 : ℂ)
  let wAE : X → ℂ := AE.indicator fun _ ↦ (1 : ℂ)
  let gA : X → ℂ := fun x ↦ wA x * f x * starRingEnd ℂ (u x)
  let gAE : X → ℂ := fun x ↦ wAE x * f x
  have hgA_top : MemLp gA ⊤ μ :=
    ((memLp_top_indicator μ hA_m).fun_mul (p := ⊤) (q := ⊤) hf).fun_mul (p := ⊤) (q := ⊤)
      hu_top.star
  have hu_conj_u (x : X) : u x * starRingEnd ℂ (u x) = e x := by rw [mul_comm, hu_conj]
  have hs (b₀ b₁ : Bool) : Fin.snoc (fun _ : Fin 1 ↦ b₀) b₁ = ![b₀, b₁] := by
    ext i; fin_cases i <;> rfl
  have hcube_ae : MeasureTheory.hostKraCubicProd 2 gA =ᵐ[ν₂]
      MeasureTheory.hostKraCubicProd 2 gAE := by
    have hallE := ae_all_iff.mpr (ae_eq_cube_two_of_comp_ae_eq hT
      (memLp_top_indicator μ hE₀_m) (indicator_comp_ae_eq μ hE₀_inv))
    have he_all := ae_all_iff.mpr fun ω : Fin 2 → Bool ↦
      (hmp2 ω).quasiMeasurePreserving.ae_eq_comp he_E₀
    filter_upwards [hI_slice, hallE, he_all] with x hxI hxE hx_e
    have hI_eq : starRingEnd ℂ (u (x ![false, false])) * u (x ![true, false]) =
        starRingEnd ℂ (u (x ![false, true])) * u (x ![true, true]) := by
      simpa only [I, MeasureTheory.cubeSliceFalse_apply, MeasureTheory.cubeSliceTrue_apply,
        η₀, η₁, hs] using hxI
    have hwE_all (ω : Fin 2 → Bool) : wE (x ω) = wE (x ![false, false]) := by
      dsimp only [wE]; rw [hxE ω, hxE ![false, false]]
    have he_pt (ω : Fin 2 → Bool) : e (x ω) = wE (x ω) := by
      simpa only [Function.comp_apply, wE] using hx_e ω
    have hwA_conj (z : X) : starRingEnd ℂ (wA z) = wA z := by
      dsimp only [wA]; by_cases hz : z ∈ A <;> simp [hz]
    have hwE_conj (z : X) : starRingEnd ℂ (wE z) = wE z := by
      dsimp only [wE]; by_cases hz : z ∈ E₀ <;> simp [hz]
    have hwAE_eq (z : X) : wAE z = wA z * wE z := by
      by_cases hzA : z ∈ A <;> by_cases hzE : z ∈ E₀ <;> simp [wAE, wA, wE, AE, hzA, hzE]
    rw [hostKraCubicProd_two_apply gA x, hostKraCubicProd_two_apply gAE x]
    simp only [gA, gAE, map_mul, starRingEnd_self_apply, hwAE_eq, hwA_conj, hwE_conj]
    have hu4 : starRingEnd ℂ (u (x ![false, false])) * u (x ![true, false]) *
          u (x ![false, true]) * starRingEnd ℂ (u (x ![true, true])) =
        wE (x ![false, false]) * wE (x ![true, false]) *
          wE (x ![false, true]) * wE (x ![true, true]) := by
      have h1 : (starRingEnd ℂ (u (x ![false, false])) * u (x ![true, false])) *
            (u (x ![false, true]) * starRingEnd ℂ (u (x ![true, true]))) =
          e (x ![false, true]) * e (x ![true, true]) := by
        rw [hI_eq, show (starRingEnd ℂ (u (x ![false, true])) * u (x ![true, true])) *
            (u (x ![false, true]) * starRingEnd ℂ (u (x ![true, true]))) =
            (starRingEnd ℂ (u (x ![false, true])) * u (x ![false, true])) *
              (u (x ![true, true]) * starRingEnd ℂ (u (x ![true, true]))) by ring,
          hu_conj, hu_conj_u]
      have h2 : e (x ![false, true]) * e (x ![true, true]) =
          wE (x ![false, false]) * wE (x ![true, false]) *
            wE (x ![false, true]) * wE (x ![true, true]) := by
        rw [he_pt, he_pt, hwE_all ![false, true], hwE_all ![true, true], hwE_all ![true, false]]
        dsimp only [wE]; by_cases hz : x ![false, false] ∈ E₀ <;> simp [hz]
      calc _ = (starRingEnd ℂ (u (x ![false, false])) * u (x ![true, false])) *
            (u (x ![false, true]) * starRingEnd ℂ (u (x ![true, true]))) := by ring
        _ = _ := h1.trans h2
    calc _ = (wA (x ![false, false]) * wA (x ![true, false]) * wA (x ![false, true]) *
            wA (x ![true, true])) * (f (x ![false, false]) * starRingEnd ℂ (f (x ![true, false])) *
            starRingEnd ℂ (f (x ![false, true])) * f (x ![true, true])) *
          (starRingEnd ℂ (u (x ![false, false])) * u (x ![true, false]) *
            u (x ![false, true]) * starRingEnd ℂ (u (x ![true, true]))) := by ring
      _ = _ := by rw [hu4]; ring
  have hgA_semi : MeasureTheory.hostKraCubicSeminorm μ T 2 gA = 0 := by
    rw [MeasureTheory.hostKraCubicSeminorm_def, show MeasureTheory.hostKraCubicIntegral μ T 2 gA =
      MeasureTheory.hostKraCubicIntegral μ T 2 gAE from integral_congr_ae hcube_ae]
    simpa [MeasureTheory.hostKraCubicSeminorm_def, gAE] using hAE_semi
  have hnorm0 : ‖∫ x, gA x ∂μ‖ = 0 := by
    have hle := (MeasureTheory.norm_integral_le_hostKraCubicSeminorm_one μ T hgA_top).trans
      (MeasureTheory.hostKraCubicSeminorm_mono μ T le_rfl (by norm_num : 1 ≤ 2) hgA_top)
    rw [hgA_semi] at hle; exact le_antisymm hle (norm_nonneg _)
  rw [← integral_indicator hA_m, show A.indicator (fun x ↦ f x * starRingEnd ℂ (u x)) = gA by
    ext x; by_cases hx : x ∈ A <;> simp [gA, wA, hx]]
  exact norm_eq_zero.mp hnorm0

/-- **Host–Kra $U^2$ control of the Kronecker factor:** on any standard Borel
probability-preserving system $(X, \mu, T)$, if $f \in L^\infty(\mu)$ has
$\|f\|_{U^2(X, \mu, T)} = 0$, then $f$ is Kronecker orthogonal. -/
theorem isKroneckerOrthogonal_of_hostKraCubicSeminorm_two_eq_zero {X : Type*}
    [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hf0 : MeasureTheory.hostKraCubicSeminorm μ T 2 f = 0) :
    IsKroneckerOrthogonal T μ f := by
  have hf₂ : MemLp f 2 μ := hf.mono_exponent le_top
  rw [isKroneckerOrthogonal_iff_mem_orthogonal hT hf₂,
    MeasureTheory.mem_kroneckerSubspace_orthogonal_iff_forall_inner_eq_zero hT]
  intro c φ hφ_eig
  by_cases hφ0 : φ = 0
  · subst hφ0; simp
  have hφ_ke := hT.isKoopmanEigenfunction_of_koopman_smul hφ0 hφ_eig
  have hc1 : ‖c‖ = 1 := hT.norm_eq_one_of_isKoopmanEigenfunction hφ_ke
  have hc_ne : c ≠ 0 := by intro h0; simp [h0] at hc1
  let ψ : X → ℂ := hφ_ke.aestronglyMeasurable.aemeasurable.mk (φ : X → ℂ)
  have hψ_meas : Measurable ψ := hφ_ke.aestronglyMeasurable.aemeasurable.measurable_mk
  have hψ_ae : (φ : X → ℂ) =ᵐ[μ] ψ := hφ_ke.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hψ_mem2 : MemLp ψ 2 μ := (Lp.memLp φ).ae_eq hψ_ae
  have hψ_comp : ψ ∘ T =ᵐ[μ] fun x ↦ c * ψ x :=
    (hT.quasiMeasurePreserving.ae_eq_comp hψ_ae.symm).trans
      (hφ_ke.comp_ae_eq.trans (hψ_ae.mono fun x hx ↦ by dsimp only; rw [hx]))
  let u : X → ℂ := fun x ↦ if ψ x = 0 then 0 else ψ x / (‖ψ x‖ : ℂ)
  have hu_meas : Measurable u := Measurable.ite (hψ_meas (measurableSet_singleton 0))
    measurable_const (hψ_meas.div (Complex.continuous_ofReal.measurable.comp
      (continuous_norm.measurable.comp hψ_meas)))
  have hu_top : MemLp u ⊤ μ := memLp_top_of_bound hu_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : ψ x = 0 <;> simp [u, hx])
  have hu_comp : u ∘ T =ᵐ[μ] fun x ↦ c * u x := by
    filter_upwards [hψ_comp] with x hx
    dsimp only [Function.comp_apply, u] at hx ⊢; rw [hx]
    by_cases hψx : ψ x = 0 <;> simp [hψx, hc_ne, hc1]; ring
  let e : X → ℂ := fun x ↦ if ψ x = 0 then 0 else 1
  have he_meas : Measurable e :=
    Measurable.ite (hψ_meas (measurableSet_singleton 0)) measurable_const measurable_const
  have he_comp : e ∘ T =ᵐ[μ] e := by
    filter_upwards [hψ_comp] with x hx
    dsimp only [Function.comp_apply, e] at hx ⊢; rw [hx]; by_cases hψx : ψ x =
      0 <;> simp [hψx, hc_ne]
  obtain ⟨e₀, he₀_m, he₀_ae⟩ :=
    exists_invariants_measurable_ae_eq_of_comp_ae_eq hT he_meas.aemeasurable he_comp
  let E₀ : Set X := {x : X | e₀ x = 1}
  have hE₀_m : MeasurableSet E₀ :=
    he₀_m.mono (MeasurableSpace.invariants_le T) le_rfl (measurableSet_singleton 1)
  have hE₀_inv : T ⁻¹' E₀ = E₀ := by
    ext x; have hm := he₀_m (measurableSet_singleton (e₀ x))
    have hpre : e₀ (T x) = e₀ x := by change x ∈ T ⁻¹' (e₀ ⁻¹' {e₀ x}); rw [hm.2]; rfl
    simp [E₀, hpre]
  have he_E₀ : e =ᵐ[μ] E₀.indicator fun _ ↦ (1 : ℂ) := by
    filter_upwards [he₀_ae] with x hx
    by_cases hψx : ψ x = 0
    · simp [e, hψx, show x ∉ E₀ by simp [E₀, show e₀ x = 0 by simpa [e, hψx] using hx]]
    · simp [e, hψx, show x ∈ E₀ by simp [E₀, show e₀ x = 1 by simpa [e, hψx] using hx]]
  have hconj_u (x : X) : starRingEnd ℂ (u x) * u x = e x := by
    by_cases hx : ψ x = 0
    · simp [u, e, hx]
    · simp only [u, e, hx, ↓reduceIte, map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← sq]
      exact div_self (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  have hf_u_top : MemLp (fun x ↦ f x * starRingEnd ℂ (u x)) ⊤ μ :=
    hf.fun_mul (p := ⊤) (q := ⊤) hu_top.star
  have hce_zero : μ[fun x ↦ f x * starRingEnd ℂ (u x) | MeasurableSpace.invariants T] =ᵐ[μ] 0 := by
    have : SigmaFinite (μ.trim (MeasurableSpace.invariants_le T)) :=
      (isFiniteMeasure_trim (MeasurableSpace.invariants_le T)).toSigmaFinite
    refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le T)
      (hf_u_top.integrable le_top) (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_)
      aestronglyMeasurable_zero).symm
    simp only [integral_zero]
    exact (setIntegral_mul_unitEigen_eq_zero hT hf hf0 hu_top hc1 hu_comp hconj_u
      hE₀_m hE₀_inv he_E₀ hA).symm
  let r : X → ℝ := fun x ↦ ‖ψ x‖
  have hr_comp : r ∘ T =ᵐ[μ] r := by
    filter_upwards [hψ_comp] with x hx
    dsimp only [Function.comp_apply, r] at hx ⊢; rw [hx, norm_mul, hc1, one_mul]
  obtain ⟨r₀, hr₀_m, hr₀_ae⟩ := exists_invariants_measurable_ae_eq_of_comp_ae_eq hT
    (continuous_norm.measurable.comp hψ_meas).aemeasurable hr_comp
  let rC : X → ℂ := Complex.ofRealCLM ∘ r₀
  have hinner_eq : ⟪φ, hf₂.toLp f⟫_ℂ = ∫ x, (f x * starRingEnd ℂ (u x)) * rC x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hψ_ae, hr₀_ae] with x hxf hxψ hxr
    rw [hxf, hxψ, RCLike.inner_apply]
    have hψ_fact : ψ x = (r x : ℂ) * u x := by
      by_cases hx0 : ψ x = 0
      · simp [r, u, hx0]
      · simp only [r, u, hx0, ↓reduceIte]
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0))]
    dsimp only [Function.comp_apply] at hxr; rw [hψ_fact, map_mul, Complex.conj_ofReal]
    dsimp only [rC, Function.comp_apply, Complex.ofRealCLM_apply]; rw [hxr]; dsimp only [r]; ring
  rw [hinner_eq, integral_mul_condExp_of_memLp_two (MeasurableSpace.invariants_le T)
    (hf_u_top.mono_exponent le_top) (Complex.ofRealCLM.comp_memLp' (hψ_mem2.norm.ae_eq hr₀_ae.symm))
    (Complex.ofRealCLM.continuous.measurable.comp hr₀_m).stronglyMeasurable.aestronglyMeasurable]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hce_zero] with x hx; rw [hx, Pi.zero_apply, zero_mul]

/-- Contrapositive form of `isKroneckerOrthogonal_of_hostKraCubicSeminorm_two_eq_zero`: if
$f \in L^\infty(\mu)$ is not Kronecker orthogonal, then $0 < \|f\|_{U^2(X, \mu, T)}$. -/
theorem hostKraCubicSeminorm_two_pos_of_not_isKroneckerOrthogonal {X : Type*}
    [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {f : X → ℂ} (hf : MemLp f ⊤ μ)
    (hnot : ¬ IsKroneckerOrthogonal T μ f) :
    0 < MeasureTheory.hostKraCubicSeminorm μ T 2 f := by
  have hnn := MeasureTheory.hostKraCubicSeminorm_nonneg μ T (by norm_num : 1 ≤ 2) hf
  refine lt_of_le_of_ne hnn fun h0 ↦
    hnot (isKroneckerOrthogonal_of_hostKraCubicSeminorm_two_eq_zero hT hf h0.symm)

/-- On an ergodic standard Borel probability system $(X, \mu, T)$, the Kronecker $\sigma$-algebra
is contained in the first Host–Kra factor $\sigma$-algebra $\mathcal{Z}_1(X)$. -/
theorem kroneckerSigmaAlgebra_le_hostKraFactorSubSigmaAlgebra_one {X : Type*}
    [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : Ergodic T μ) :
    MeasureTheory.kroneckerSigmaAlgebra mX T μ ≤
      MeasureTheory.hostKraFactorSubSigmaAlgebra μ T 1 := by
  rw [MeasureTheory.kroneckerSigmaAlgebra_def]
  refine iSup_le fun _ ↦ iSup_le fun φ ↦ iSup_le fun hφm ↦ iSup_le fun _ ↦ iSup_le fun hφ ↦ ?_
  obtain ⟨g, hgm, _, hφg⟩ :=
    MeasureTheory.exists_measurable_hostKraFactor_one_ae_eq_of_isKoopmanEigenfunction hT hφ
  exact (MeasureTheory.measurable_hostKraFactorSubSigmaAlgebra_of_ae_eq μ T 1
    hgm hφm hφg.symm).comap_le

/-- On an ergodic standard Borel probability system $(X, \mu, T)$, any $f \in L^2(\mu)$ with
$\mathbb{E}_\mu[f \mid \mathcal{Z}_1(X)] = 0$ $\mu$-a.e.\ is Kronecker orthogonal. -/
theorem isKroneckerOrthogonal_of_condExp_hostKraFactor_one_eq_zero {X : Type*}
    [mX : MeasurableSpace X] [StandardBorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : Ergodic T μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (hce : μ[f | MeasureTheory.hostKraFactorSubSigmaAlgebra μ T 1] =ᵐ[μ] 0) :
    IsKroneckerOrthogonal T μ f := by
  rw [isKroneckerOrthogonal_iff]
  refine ⟨hf, ?_⟩
  have hle₁ := kroneckerSigmaAlgebra_le_hostKraFactorSubSigmaAlgebra_one hT
  have hle₂ : MeasureTheory.hostKraFactorSubSigmaAlgebra μ T 1 ≤ mX :=
    MeasureTheory.hostKraFactorSubSigmaAlgebra_le μ T 1
  have : @SigmaFinite X (MeasureTheory.hostKraFactorSubSigmaAlgebra μ T 1) (μ.trim hle₂) :=
    @IsFiniteMeasure.toSigmaFinite X _ (μ.trim hle₂) (isFiniteMeasure_trim hle₂)
  exact ((MeasureTheory.condExp_condExp_of_le hle₁ hle₂).symm.trans
    (condExp_congr_ae hce)).trans (EventuallyEq.of_eq MeasureTheory.condExp_zero)

end KroneckerAndHostKraControl

section Witnesses

/-- **Bernoulli shift Kronecker orthogonality witness:** on `ℕ → Bool`, there exist a weakly
mixing `(μ, T)` and bounded `f, g` with `f ≠ 0` a.e., `‖f‖_{U^2} = 0`,
`IsKroneckerOrthogonal T μ f`, `0 < ‖g‖_{U^2}`, and `¬ IsKroneckerOrthogonal T μ g`. -/
example :
    ∃ (μ : Measure (ℕ → Bool)) (T : (ℕ → Bool) → (ℕ → Bool)) (f g : (ℕ → Bool) → ℂ),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
        IsWeaklyMixing T μ ∧ MemLp f ⊤ μ ∧ ¬ (f =ᵐ[μ] 0) ∧
        MeasureTheory.hostKraCubicSeminorm μ T 2 f = 0 ∧ IsKroneckerOrthogonal T μ f ∧
        MemLp g ⊤ μ ∧ 0 < MeasureTheory.hostKraCubicSeminorm μ T 2 g ∧
        ¬ IsKroneckerOrthogonal T μ g := by
  obtain ⟨μ, T, hprob, ⟨A, hAm, hA0, hAc0⟩, hsm⟩ := MeasureTheory.exists_nontrivial_isStronglyMixing
  have hwm := hsm.isWeaklyMixing; have hT := hwm.measurePreserving
  let c : ℂ := ((μ.real A : ℝ) : ℂ)
  let f : (ℕ → Bool) → ℂ := fun x ↦ A.indicator (fun _ ↦ (1 : ℂ)) x - c
  let g : (ℕ → Bool) → ℂ := fun _ ↦ (1 : ℂ)
  have hind_top := memLp_top_indicator μ hAm
  have hf_top : MemLp f ⊤ μ := hind_top.sub (memLp_top_const c)
  have hg_top : MemLp g ⊤ μ := memLp_top_const (1 : ℂ)
  have hint_f : ∫ x, f x ∂μ = 0 := by
    have hint_ind : ∫ x, A.indicator (fun _ ↦ (1 : ℂ)) x ∂μ = c := by
      rw [integral_indicator hAm, setIntegral_const]; simp [Complex.real_smul, c]
    rw [integral_sub (hind_top.integrable le_top) (integrable_const c), hint_ind,
      integral_const, probReal_univ, one_smul, sub_self]
  have hf_ne0 : ¬ (f =ᵐ[μ] 0) := fun h0 ↦ by
    have hμA_lt : μ.real A < 1 := by
      have hlt : μ A < 1 :=
        lt_of_le_of_ne prob_le_one fun h1 ↦ hAc0 ((prob_compl_eq_zero_iff hAm).mpr h1)
      rw [measureReal_def]; simpa using ENNReal.toReal_strict_mono (by simp) hlt
    have hsub : A ⊆ {x | f x ≠ 0} := fun x hx hfx ↦ by
      have hce : (1 : ℝ) - μ.real A = 0 := by
        simpa [c] using congrArg Complex.re (by simpa [f, hx] using hfx : (1 : ℂ) - c = 0)
      linarith
    exact hA0 (measure_mono_null hsub (ae_iff.mp h0))
  have hf_hk : MeasureTheory.hostKraCubicSeminorm μ T 2 f = 0 := by
    rw [MeasureTheory.hostKraCubicSeminorm_eq_norm_integral_of_isWeaklyMixing hwm (by norm_num)
      hf_top, hint_f, norm_zero]
  have hg_not : ¬ IsKroneckerOrthogonal T μ g := fun hgo ↦ by
    have h0 := integral_mul_eigenfunction_eq_zero_of_isKroneckerOrthogonal hgo measurable_const
      ⟨1, fun _ ↦ by simp⟩
      (MeasureTheory.isKoopmanEigenfunction_const_one T (IsProbabilityMeasure.ne_zero μ))
    have h1 : ∫ x, g x * (1 : ℂ) ∂μ = 1 := by simp [g]
    exact one_ne_zero (h1 ▸ h0)
  exact ⟨μ, T, f, g, inferInstance, hprob, hT, hwm, hf_top, hf_ne0, hf_hk,
    isKroneckerOrthogonal_of_hostKraCubicSeminorm_two_eq_zero hT hf_top hf_hk,
    hg_top, hostKraCubicSeminorm_two_pos_of_norm_integral_pos T hg_top (by simp [g]), hg_not⟩

end Witnesses

end PaperLib.Dynamics.AvilaHochmanCore
