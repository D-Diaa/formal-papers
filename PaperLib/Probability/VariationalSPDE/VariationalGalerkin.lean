module

public import PaperLib.Probability.VariationalSPDE.VariationalProj

import PaperLib.Probability.VariationalSPDE.GalerkinLimit

/-!
# Infinite-Dimensional Galerkin Weak Limit for Variational SPDEs

Extracts a subsequence of exact finite-dimensional Galerkin SDE solutions
(`exists_galerkin_sde_solution`) along a dense sequence `d : ℕ → V` converging weakly to a
quadruple `(u, η, Z, X)` satisfying the weak evolution equation, the pathwise Krylov–Rozovskii
variational Itô formula, the exponentially weighted expected energy identity on
`prodAmbMeasure P T`, and weak convergence of the terminal state `ι (u_n(T)) ⇀ X(T)` in `L^2(P; H)`.

## Main declarations

* `ProbabilityTheory.galerkin_infdim_weak_limit`
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

section GalerkinWeakLimit

/-- **Infinite-dimensional Galerkin weak limit extraction**: constructs a subsequence of exact
finite-dimensional Galerkin SDE solutions along `d := TopologicalSpace.denseSeq V` together with
strongly progressive weak limits `(u, η, Z)`, the cylindrical HS Wiener integral `I`, the
continuous `H`-valued semimartingale modification `X` (via the Krylov–Rozovskii variational Itô
formula `exists_variational_ito_solution`), and the scalar inner integral `M`, satisfying all
exponential energy bounds and weak-convergence identities needed for the infinite-dimensional
Minty monotonicity argument. -/
theorem galerkin_infdim_weak_limit {Ω κ U V H : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [TopologicalSpace.SeparableSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {ι : V →L[ℝ] H}
    {A : ℝ≥0 → Ω → V → StrongDual ℝ V} {B : ℝ≥0 → Ω → V → (U →L[ℝ] H)}
    {p θ K Cgrow : ℝ} {f : ℝ≥0 → Ω → ℝ}
    (hadm : IsCoerciveMonotoneVariationalSPDE ℱ P β T ι A B p θ K Cgrow f)
    {X₀ : Ω → H} (hX₀_meas : StronglyMeasurable[ℱ 0] X₀) (hX₀_lp : MemLp X₀ 2 P) :
    let d : ℕ → V := TopologicalSpace.denseSeq V
    ∃ (φ : ℕ → ℕ) (un : ℕ → ℝ≥0 → Ω → V) (u : ℝ≥0 → Ω → V)
      (η : ℝ≥0 → Ω → StrongDual ℝ V) (Z : ℝ≥0 → Ω → (U →L[ℝ] H))
      (I : ℝ≥0 → Ω → H) (X : ℝ≥0 → Ω → H) (M : ℝ≥0 → Ω → ℝ),
      StrictMono φ ∧
      (∀ k, IsStronglyProgressiveOn ℱ T (un k)) ∧
      (∀ k, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖un k s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      (∀ k, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖un k s.toNNReal ω‖ ^ p) P) ∧
      (∀ k, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (un k s.toNNReal ω)‖ ^ 2) (Icc (0 : ℝ) T)) ∧
      (∀ k, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (un k s.toNNReal ω)‖ ^ 2) P) ∧
      (∀ k, MemLp (fun ω ↦ ι (un k T ω)) 2 P) ∧
      (∀ k, Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι d (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T)) ∧
      (∀ k, Real.exp (-K * (T : ℝ)) * (∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) ≤
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι d (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T)) ∧
      IsStronglyProgressiveOn ℱ T u ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖u s.toNNReal ω‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖u s.toNNReal ω‖ ^ p) P ∧
      IsStronglyProgressiveOn ℱ T η ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖η s.toNNReal ω‖ ^ (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖η s.toNNReal ω‖ ^ (p / (p - 1))) P ∧
      IsCylindricalHSWienerIntegral ℱ P β e T Z I ∧
      HasContinuousSupMoment ℱ P T 2 X ∧
      (∀ᵐ q : ℝ × Ω ∂(volume.restrict (Icc (0 : ℝ) T)).prod P,
        X q.1.toNNReal q.2 = ι (u q.1.toNNReal q.2)) ∧
      IsCylindricalInnerIntegral ℱ P β e T X Z M ∧
      (∀ v : V, ∀ᵐ ω ∂P, ∀ t ≤ T,
        ⟪X t ω, ι v⟫_ℝ = ⟪X₀ ω, ι v⟫_ℝ +
          (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω v) + ⟪I t ω, ι v⟫_ℝ) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        ‖X t ω‖ ^ 2 = ‖X₀ ω‖ ^ 2 +
          2 * (∫ r in Icc (0 : ℝ) t, η r.toNNReal ω (u r.toNNReal ω)) +
          2 * M t ω +
          ∫ r in Icc (0 : ℝ) t, (Z r.toNNReal ω).hilbertSchmidtNorm ^ 2) ∧
      Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (u q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T) ∧
      (Real.exp (-K * (T : ℝ)) * (∫ ω, ‖X T ω‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) =
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * η q.1.1 q.2 (u q.1.1 q.2) + (Z q.1.1 q.2).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (u q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T)) ∧
      (∀ ψ : Set.Iic T × Ω → StrongDual ℝ V,
        MemLp ψ (ENNReal.ofReal (p / (p - 1))) (prodAmbMeasure P T) →
        Tendsto (fun k ↦ ∫ q, ψ q (un k q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, ψ q (u q.1.1 q.2) ∂(prodAmbMeasure P T)))) ∧
      (∀ v : Set.Iic T × Ω → V,
        MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
        Tendsto (fun k ↦ ∫ q, A q.1.1 q.2 (un k q.1.1 q.2) (v q) ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, η q.1.1 q.2 (v q) ∂(prodAmbMeasure P T)))) ∧
      (∀ Ψ : ℝ≥0 → Ω → (U →L[ℝ] H), IsStronglyProgressiveOn ℱ T Ψ →
        (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
        Tendsto (fun k ↦ ∫ q,
            ⟪hsToColumns e ((galerkinProj ι d (φ k)).comp (B q.1.1 q.2 (un k q.1.1 q.2))),
              hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ
            ∂(prodAmbMeasure P T)))) ∧
      (∀ w : ℝ≥0 → Ω → H, IsStronglyProgressiveOn ℱ T w →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) P →
        Tendsto (fun k ↦ ∫ q, ⟪ι (un k q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T)) atTop
          (𝓝 (∫ q, ⟪ι (u q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T)))) ∧
      Tendsto (fun k ↦ ∫ ω, ⟪ι (un k T ω), X T ω⟫_ℝ ∂P) atTop (𝓝 (∫ ω, ‖X T ω‖ ^ 2 ∂P)) := by
  classical
  let d : ℕ → V := TopologicalSpace.denseSeq V
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq V
  have hβ := hadm.isNormalCylindricalBrownian
  let _ : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hp : 1 < p := hadm.one_lt_exp
  have hp_pos : 0 < p := by linarith
  let q_exp : ℝ := p / (p - 1)
  have hq_gt : 1 < q_exp := by dsimp only [q_exp]; rw [one_lt_div (by linarith)]; linarith
  have hq_pos : 0 < q_exp := by linarith
  let E₀ : ℝ := ∫ ω, ‖X₀ ω‖ ^ 2 ∂P
  let Ef : ℝ := ∫ ω, (∫ s in Icc (0 : ℝ) T, f s.toNNReal ω) ∂P
  let CH : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef)
  let CV : ℝ := Real.exp (K * (T : ℝ)) * (E₀ + Ef) / θ
  let CA : ℝ := Ef + Cgrow * CV
  let CB : ℝ := K * (T : ℝ) * CH + 3 * Ef + (2 * Cgrow + 2) * CV
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hEf_nn : 0 ≤ Ef := integral_nonneg fun ω ↦
    setIntegral_nonneg measurableSet_Icc fun s hs ↦
      hadm.forcing_nonneg (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω
  have hCH_nn : 0 ≤ CH := mul_nonneg (Real.exp_nonneg _) (add_nonneg hE₀_nn hEf_nn)
  have hCV_nn : 0 ≤ CV := div_nonneg hCH_nn hadm.coercivityConst_pos.le
  have hCA_nn : 0 ≤ CA := add_nonneg hEf_nn (mul_nonneg hadm.growthConst_nonneg hCV_nn)
  have hCB_nn : 0 ≤ CB := by
    have h1 : 0 ≤ K * (T : ℝ) * CH :=
      mul_nonneg (mul_nonneg hadm.monotonicityConst_nonneg (NNReal.coe_nonneg T)) hCH_nn
    have h2 : 0 ≤ (2 * Cgrow + 2) * CV :=
      mul_nonneg (by linarith [hadm.growthConst_nonneg]) hCV_nn
    linarith
  -- Step 1: Choose finite-dimensional Galerkin SDE solutions `(Xn n, In n)` for every `n : ℕ`
  have hsol : ∀ n : ℕ, ∃ (X I : ℝ≥0 → Ω → galerkinHilbert ι d n),
      HasContinuousSupMoment ℱ P T 2 X ∧
      IsStronglyProgressiveOn ℱ T
        (fun s ω ↦ galerkinDriftVec ι hadm.injective_embed d n (A s ω) (X s ω)) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω))
        (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        |⟪galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω),
          X s.toNNReal ω⟫_ℝ|) P ∧
      IsCylindricalHSWienerIntegral ℱ P β e T
        (fun s ω ↦ galerkinDiffOp ι hadm.injective_embed d n (B s ω) (X s ω)) I ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T,
        X t ω = (galerkinHilbert ι d n).orthogonalProjectionOnto (X₀ ω) +
          (∫ s in Icc (0 : ℝ) t,
            galerkinDriftVec ι hadm.injective_embed d n (A s.toNNReal ω) (X s.toNNReal ω)) +
          I t ω) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) P ∧
      (∀ t ≤ T, ∫ ω, ‖X t ω‖ ^ 2 ∂P ≤ CH) ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω)‖ ^ p) ∂P ≤ CV) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        ‖A s.toNNReal ω (galerkinLift ι hadm.injective_embed d n (X s.toNNReal ω))‖ ^
          (p / (p - 1))) ∂P ≤ CA) ∧
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) (Icc (0 : ℝ) T)) ∧
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) P ∧
      (∫ ω, (∫ s in Icc (0 : ℝ) T,
        (B s.toNNReal ω (galerkinLift ι hadm.injective_embed d n
          (X s.toNNReal ω))).hilbertSchmidtNorm ^ 2) ∂P ≤ CB) :=
    fun n ↦ exists_galerkin_sde_solution hadm e d n hX₀_meas hX₀_lp
  choose Xn In hXn_sup hbn_prog hbn_ae hbnX_int hIn hXn_rep
    hu0_ae hu0_int hXn_CH hu0_CV hη0_ae hη0_int hη0_CA hB0_ae hB0_int hB0_CB using hsol
  let u0 : ℕ → ℝ≥0 → Ω → V := fun n s ω ↦
    galerkinLift ι hadm.injective_embed d n (Xn n s ω)
  let η0 : ℕ → ℝ≥0 → Ω → StrongDual ℝ V := fun n s ω ↦ A s ω (u0 n s ω)
  let Z0 : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H) := fun n s ω ↦
    (galerkinProj ι d n).comp (B s ω (u0 n s ω))
  let I0 : ℕ → ℝ≥0 → Ω → H := fun n t ω ↦ (galerkinHilbert ι d n).subtypeL (In n t ω)
  have hu0_prog : ∀ n, IsStronglyProgressiveOn ℱ T (u0 n) := fun n ↦
    (hXn_sup n).isStronglyProgressiveOn.comp_continuous
      (galerkinLift ι hadm.injective_embed d n).continuous
  have hη0_prog : ∀ n, IsStronglyProgressiveOn ℱ T (η0 n) := fun n ↦
    isStronglyProgressiveOn_strongDual_of_eval hadm.surjective_inclusionInDoubleDual
      fun w ↦ hadm.isStronglyProgressiveOn_drift_comp (hu0_prog n) w
  have hI0 : ∀ n, IsCylindricalHSWienerIntegral ℱ P β e T (Z0 n) (I0 n) := fun n ↦ by
    have hcomp := (hIn n).comp_left hβ (galerkinHilbert ι d n).subtypeL
    have heq : (fun s ω ↦ (galerkinHilbert ι d n).subtypeL.comp
        (galerkinDiffOp ι hadm.injective_embed d n (B s ω) (Xn n s ω))) = Z0 n := by
      ext s ω u_arg
      simp only [Z0, u0, galerkinProj_eq_subtypeL_comp, ContinuousLinearMap.comp_apply]
      rfl
    rwa [heq] at hcomp
  have hZ0_norm_le : ∀ n s, s ≤ T → ∀ ω,
      (Z0 n s ω).hilbertSchmidtNorm ^ 2 ≤ (B s ω (u0 n s ω)).hilbertSchmidtNorm ^ 2 :=
    fun n s hs ω ↦ pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
      (isHilbertSchmidt_comp_left_of_norm_le_one (norm_galerkinProj_le_one ι d n)
        ((hadm.isVariationalMonotone hs ω).isHilbertSchmidt _)).2 2
  have hZ0_CB : ∀ n,
      ∫ ω, (∫ s in Icc (0 : ℝ) T, (Z0 n s.toNNReal ω).hilbertSchmidtNorm ^ 2) ∂P ≤ CB := fun n ↦
    (integral_mono_ae (hI0 n).integrable_integral_hilbertSchmidtNorm_sq (hB0_int n)
      ((hI0 n).ae_integrableOn_hilbertSchmidtNorm_sq.and (hB0_ae n) |>.mono fun ω ⟨h1, h2⟩ ↦
        setIntegral_mono_on h1 h2 measurableSet_Icc fun s hs ↦
          hZ0_norm_le n s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2) ω)).trans (hB0_CB n)
  -- `L^2(H)` bounds for `ι ∘ u0 n`
  have hH0_prog : ∀ n, IsStronglyProgressiveOn ℱ T (fun s ω ↦ ι (u0 n s ω)) := fun n ↦
    (hu0_prog n).comp_continuous ι.continuous
  have hH0_all : ∀ n ω, IntegrableOn (fun s : ℝ ↦ ‖ι (u0 n s.toNNReal ω)‖ ^ 2)
      (Icc (0 : ℝ) T) := fun n ω ↦ by
    have heq : (fun s : ℝ ↦ ‖ι (u0 n s.toNNReal ω)‖ ^ 2) =
        fun s : ℝ ↦ ‖Xn n s.toNNReal ω‖ ^ 2 := by
      ext s; simp [u0, embed_galerkinLift]
    rw [heq]
    exact ((continuous_norm.pow 2).comp_continuousOn (((hXn_sup n).continuousOn_path ω).comp
      continuous_real_toNNReal.continuousOn fun s (hs : s ∈ Icc (0 : ℝ) T) ↦
        Real.toNNReal_le_iff_le_coe.mpr hs.2)).integrableOn_Icc
  have hH0_ae : ∀ n, ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖ι (u0 n s.toNNReal ω)‖ ^ 2)
      (Icc (0 : ℝ) T) := fun n ↦ Eventually.of_forall (hH0_all n)
  have hH0_int : ∀ n, Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖ι (u0 n s.toNNReal ω)‖ ^ 2) P :=
    fun n ↦ by
      have hsm := ((hH0_prog n).comp_continuous (continuous_norm.pow 2)
        |>.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
      refine ((hXn_sup n).memLp_sSup_norm.integrable_sq.const_mul (T : ℝ)).mono'
        hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
      have heq : (fun s : ℝ ↦ ‖ι (u0 n s.toNNReal ω)‖ ^ 2) =
          fun s : ℝ ↦ ‖Xn n s.toNNReal ω‖ ^ 2 := by ext s; simp [u0, embed_galerkinLift]
      rw [heq]
      calc ∫ s in Icc (0 : ℝ) T, ‖Xn n s.toNNReal ω‖ ^ 2
          ≤ ∫ _ in Icc (0 : ℝ) T, (sSup ((fun t : ℝ≥0 ↦ ‖Xn n t ω‖) '' Iic T)) ^ 2 :=
            setIntegral_mono_on (by rw [← heq]; exact hH0_all n ω)
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc fun s hs ↦ pow_le_pow_left₀ (norm_nonneg _)
                (norm_le_sSup_image_Iic (Real.toNNReal_le_iff_le_coe.mpr hs.2)
                  ((hXn_sup n).continuousOn_path ω)) 2
        _ = (T : ℝ) * (sSup ((fun t : ℝ≥0 ↦ ‖Xn n t ω‖) '' Iic T)) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  -- Step 2: Nested subsequence extraction `(φ₁, φ₂, φ₃, φ₄, φ₅)`
  have hH0_bd : ∀ n, ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖ι (u0 n s.toNNReal ω)‖ ^ 2) ∂P ≤
      (T : ℝ) * CH := fun n ↦ by
    have hsq_prog : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ‖ι (u0 n s ω)‖ ^ 2) :=
      (hH0_prog n).comp_continuous (continuous_norm.pow 2)
    have hsw := integral_setIntegral_swap_abs hsq_prog
      ((hH0_ae n).mono fun _ h ↦ h.abs)
      ((hH0_int n).congr (Eventually.of_forall fun ω ↦
        setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ (abs_of_nonneg (sq_nonneg _)).symm))
    rw [hsw.2.2 T le_rfl]
    calc ∫ s in Icc (0 : ℝ) T, (∫ ω, ‖ι (u0 n s.toNNReal ω)‖ ^ 2 ∂P)
        ≤ ∫ _ in Icc (0 : ℝ) T, CH := by
          refine setIntegral_mono_on (hsw.2.1.mono_set Subset.rfl)
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦ ?_
          have heq : (fun ω ↦ ‖ι (u0 n s.toNNReal ω)‖ ^ 2) =
              fun ω ↦ ‖Xn n s.toNNReal ω‖ ^ 2 := by ext ω; simp [u0, embed_galerkinLift]
          rw [heq]; exact hXn_CH n s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2)
      _ = (T : ℝ) * CH := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
  -- 2a: weak limit `u` in `L^p(V)`
  obtain ⟨φ₁, u, hφ₁, hu_prog, hu_ae, hu_int, _, hweak_u1⟩ :=
    exists_subseq_tendsto_weak_bochner_prog hadm.surjective_inclusionInDoubleDual hp
      (Real.rpow_nonneg hCV_nn (1 / p)) hu0_prog hu0_ae hu0_int (fun n ↦ by
        rw [← Real.rpow_mul hCV_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        exact hu0_CV n)
  -- 2b: weak limit `η` in `L^q(V*)`
  obtain ⟨φ₂, η, hφ₂, hη_prog, hη_ae, hη_int, _, hweak_η2⟩ :=
    exists_subseq_tendsto_weak_bochner_dual_prog hadm.surjective_inclusionInDoubleDual hp
      (Real.rpow_nonneg hCA_nn (1 / q_exp)) (fun n ↦ hη0_prog (φ₁ n)) (fun n ↦ hη0_ae (φ₁ n))
      (fun n ↦ hη0_int (φ₁ n)) (fun n ↦ by
        change ∫ ω, (∫ s in Icc (0 : ℝ) T, ‖η0 (φ₁ n) s.toNNReal ω‖ ^ q_exp) ∂P ≤
          (CA ^ (1 / q_exp)) ^ q_exp
        rw [← Real.rpow_mul hCA_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        exact hη0_CA (φ₁ n))
  let φ₁₂ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ₁₂ : StrictMono φ₁₂ := hφ₁.comp hφ₂
  -- 2c: weak limit `Z` in `L^2(HS)` + Wiener integral `I_Z`
  obtain ⟨φ₃, Z, hφ₃, hZ_prog, hZ_hs, hZ_ae, hZ_int, _, hweak_Z3, hweak_I3⟩ :=
    exists_subseq_tendsto_weak_hs hβ e (Real.sqrt_nonneg CB)
      (fun n ↦ (hI0 (φ₁₂ n)).isStronglyProgressiveOn)
      (fun n s hs ω ↦ (hI0 (φ₁₂ n)).isHilbertSchmidt hs ω)
      (fun n ↦ (hI0 (φ₁₂ n)).ae_integrableOn_hilbertSchmidtNorm_sq)
      (fun n ↦ (hI0 (φ₁₂ n)).integrable_integral_hilbertSchmidtNorm_sq)
      (fun n ↦ by rw [Real.sq_sqrt hCB_nn]; exact hZ0_CB (φ₁₂ n))
  obtain ⟨I_Z, hIZ, _, _, _⟩ :=
    hβ.exists_isCylindricalHSWienerIntegral e T hZ_prog hZ_hs hZ_ae hZ_int
  let φ₁₂₃ : ℕ → ℕ := φ₁₂ ∘ φ₃
  have hφ₁₂₃ : StrictMono φ₁₂₃ := hφ₁₂.comp hφ₃
  -- 2d: weak limit `w_H` of `ι ∘ u0` in `L^2(prog; H)`
  obtain ⟨φ₄, wH, hφ₄, hwH_prog, hwH_ae, hwH_int, _, hweak_H4⟩ :=
    exists_subseq_tendsto_weak_hilbert_prog (Real.sqrt_nonneg ((T : ℝ) * CH))
      (fun n ↦ hH0_prog (φ₁₂₃ n)) (fun n ↦ hH0_ae (φ₁₂₃ n)) (fun n ↦ hH0_int (φ₁₂₃ n))
      (fun n ↦ by
        rw [Real.sq_sqrt (mul_nonneg (NNReal.coe_nonneg T) hCH_nn)]
        exact hH0_bd (φ₁₂₃ n))
  let φ₁₂₃₄ : ℕ → ℕ := φ₁₂₃ ∘ φ₄
  have hφ₁₂₃₄ : StrictMono φ₁₂₃₄ := hφ₁₂₃.comp hφ₄
  -- 2e: weak limit `ξT` of `ι (u0 n T)` in `L^2(P; H)`
  have hXT0_lp : ∀ n, MemLp (fun ω ↦ ι (u0 n T ω)) 2 P := fun n ↦
    ((hXn_sup n).memLp_eval le_rfl).norm.mono'
      (((galerkinHilbert ι d n).subtypeL.continuous.comp_stronglyMeasurable
        (((hXn_sup n).stronglyAdapted (t := T) le_rfl).mono (ℱ.le T))).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦ by simp [u0, embed_galerkinLift]))
      (Eventually.of_forall fun ω ↦ by simp [u0, embed_galerkinLift])
  let XT_lp : ℕ → Lp H 2 P := fun n ↦ (hXT0_lp (φ₁₂₃₄ n)).toLp _
  have hXT_norm_bd : ∀ n, ‖XT_lp n‖ ≤ Real.sqrt CH := fun n ↦ by
    have hsq : ‖XT_lp n‖ ^ 2 ≤ CH := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcon : ∫ ω, ⟪XT_lp n ω, XT_lp n ω⟫_ℝ ∂P = ∫ ω, ‖Xn (φ₁₂₃₄ n) T ω‖ ^ 2 ∂P :=
        integral_congr_ae ((hXT0_lp (φ₁₂₃₄ n)).coeFn_toLp.mono fun ω hω ↦ by
          dsimp only [XT_lp]; rw [hω, real_inner_self_eq_norm_sq]; simp [u0, embed_galerkinLift])
      rw [hcon]; exact hXn_CH (φ₁₂₃₄ n) T le_rfl
    exact Real.le_sqrt_of_sq_le hsq
  have h2gt1 : (1 : ℝ≥0∞) < 2 := by norm_num
  obtain ⟨φ₅, ξT, hφ₅, _, hweak_ξ5⟩ :=
    exists_subseq_tendsto_weak_lp_of_uniformConvex (p := 2) h2gt1 ENNReal.ofNat_ne_top hXT_norm_bd
  let φ : ℕ → ℕ := φ₁₂₃₄ ∘ φ₅
  have hφ : StrictMono φ := hφ₁₂₃₄.comp hφ₅
  let un : ℕ → ℝ≥0 → Ω → V := fun k ↦ u0 (φ k)
  let ηn : ℕ → ℝ≥0 → Ω → StrongDual ℝ V := fun k ↦ η0 (φ k)
  let Zn : ℕ → ℝ≥0 → Ω → (U →L[ℝ] H) := fun k ↦ Z0 (φ k)
  let In_amb : ℕ → ℝ≥0 → Ω → H := fun k ↦ I0 (φ k)
  -- Pull back all 5 weak convergences along `φ`
  have hweak_u : ∀ ψ : Set.Iic T × Ω → StrongDual ℝ V,
      MemLp ψ (ENNReal.ofReal q_exp) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ q, ψ q (un k q.1.1 q.2) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ψ q (u q.1.1 q.2) ∂(prodAmbMeasure P T))) := fun ψ hψ ↦
    (hweak_u1 ψ hψ).comp (hφ₂.comp (hφ₃.comp (hφ₄.comp hφ₅))).tendsto_atTop
  have hweak_η : ∀ v : Set.Iic T × Ω → V,
      MemLp v (ENNReal.ofReal p) (prodAmbMeasure P T) →
      Tendsto (fun k ↦ ∫ q, ηn k q.1.1 q.2 (v q) ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, η q.1.1 q.2 (v q) ∂(prodAmbMeasure P T))) := fun v hv ↦
    (hweak_η2 v hv).comp (hφ₃.comp (hφ₄.comp hφ₅)).tendsto_atTop
  have hweak_Z : ∀ Ψ : ℝ≥0 → Ω → (U →L[ℝ] H), IsStronglyProgressiveOn ℱ T Ψ →
      (∀ t ≤ T, ∀ ω, (Ψ t ω).IsHilbertSchmidt) →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
        (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
      Tendsto (fun k ↦ ∫ q,
          ⟪hsToColumns e (Zn k q.1.1 q.2), hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ ∂(prodAmbMeasure P T))
        atTop (𝓝 (∫ q, ⟪hsToColumns e (Z q.1.1 q.2), hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ
          ∂(prodAmbMeasure P T))) := by
    intro Ψ hΨp hΨhs hΨae hΨint
    have hrew : ∀ (Φ : ℝ≥0 → Ω → (U →L[ℝ] H)), IsStronglyProgressiveOn ℱ T Φ →
        (∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2)
          (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) P →
        ∫ q, ⟪hsToColumns e (Φ q.1.1 q.2), hsToColumns e (Ψ q.1.1 q.2)⟫_ℝ ∂(prodAmbMeasure P T) =
          ∫ ω, (∫ s in Icc (0 : ℝ) T,
            ⟪hsToColumns e (Φ s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ) ∂P := by
      intro Φ hΦp hΦhs hΦae hΦint
      have hg_prog : IsStronglyProgressiveOn ℱ T
          (fun s ω ↦ ⟪hsToColumns e (Φ s ω), hsToColumns e (Ψ s ω)⟫_ℝ) := fun t ht ↦
        (hΦp.comp_hsToColumns e hΦhs t ht).inner (hΨp.comp_hsToColumns e hΨhs t ht)
      have hg_ae : ∀ᵐ ω ∂P, IntegrableOn
          (fun s : ℝ ↦ |⟪hsToColumns e (Φ s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ|)
          (Icc (0 : ℝ) T) := by
        filter_upwards [hΦae, hΨae] with ω hΦω hΨω
        refine (hΦω.fun_add hΨω).mono'
          (stronglyMeasurable_eval_of_progressive hg_prog ω).norm
          (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun s hs ↦ ?_)
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 := abs_real_inner_le_norm (hsToColumns e (Φ s.toNNReal ω))
          (hsToColumns e (Ψ s.toNNReal ω))
        rw [norm_hsToColumns e (hΦhs _ hsT ω), norm_hsToColumns e (hΨhs _ hsT ω)] at h1
        nlinarith [sq_nonneg ((Φ s.toNNReal ω).hilbertSchmidtNorm -
          (Ψ s.toNNReal ω).hilbertSchmidtNorm)]
      have hg_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          |⟪hsToColumns e (Φ s.toNNReal ω), hsToColumns e (Ψ s.toNNReal ω)⟫_ℝ|) P := by
        have hsm := (hg_prog.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine (hΦint.fun_add hΨint).mono' hsm.aestronglyMeasurable ?_
        filter_upwards [hΦae, hΨae, hg_ae] with ω hΦω hΨω hgω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
          ← integral_add hΦω hΨω]
        refine setIntegral_mono_on hgω (hΦω.fun_add hΨω) measurableSet_Icc fun s hs ↦ ?_
        have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
        have h1 := abs_real_inner_le_norm (hsToColumns e (Φ s.toNNReal ω))
          (hsToColumns e (Ψ s.toNNReal ω))
        rw [norm_hsToColumns e (hΦhs _ hsT ω), norm_hsToColumns e (hΨhs _ hsT ω)] at h1
        nlinarith [sq_nonneg ((Φ s.toNNReal ω).hilbertSchmidtNorm -
          (Ψ s.toNNReal ω).hilbertSchmidtNorm)]
      exact (integrable_prodAmb_of_iterated_abs hg_prog hg_ae hg_int).2
    simp_rw [hrew (Zn _) (hI0 _).isStronglyProgressiveOn
        (fun s hs ω ↦ (hI0 _).isHilbertSchmidt hs ω)
        (hI0 _).ae_integrableOn_hilbertSchmidtNorm_sq
        (hI0 _).integrable_integral_hilbertSchmidtNorm_sq,
      hrew Z hZ_prog hZ_hs hZ_ae hZ_int]
    exact (hweak_Z3 Ψ hΨp hΨhs hΨae hΨint).comp (hφ₄.comp hφ₅).tendsto_atTop
  have hweak_I : ∀ t ≤ T, ∀ Y : Ω → H, MemLp Y 2 P →
      Tendsto (fun k ↦ ∫ ω, ⟪In_amb k t ω, Y ω⟫_ℝ ∂P) atTop (𝓝 (∫ ω, ⟪I_Z t ω, Y ω⟫_ℝ ∂P)) :=
    fun t ht Y hY ↦
      (hweak_I3 (fun n ↦ I0 (φ₁₂ n)) I_Z (fun n ↦ hI0 (φ₁₂ n)) hIZ t ht Y hY).comp
        (hφ₄.comp hφ₅).tendsto_atTop
  have hweak_ξ : ∀ Y : Ω → H, MemLp Y 2 P →
      Tendsto (fun k ↦ ∫ ω, ⟪ι (un k T ω), Y ω⟫_ℝ ∂P) atTop
        (𝓝 (∫ ω, ⟪ξT ω, Y ω⟫_ℝ ∂P)) := fun Y hY ↦ by
    let Ylp : Lp H 2 P := hY.toLp Y
    let L : StrongDual ℝ (Lp H 2 P) := innerSL ℝ Ylp
    have hlim := (tendsto_toWeakSpace_iff_forall_dual.mp hweak_ξ5) L
    have hrew_n : ∀ k, L (XT_lp (φ₅ k)) = ∫ ω, ⟪ι (un k T ω), Y ω⟫_ℝ ∂P := fun k ↦ by
      change ⟪Ylp, XT_lp (φ₅ k)⟫_ℝ = _
      rw [real_inner_comm, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hXT0_lp (φ₁₂₃₄ (φ₅ k))).coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
      dsimp only [XT_lp, Ylp, un, φ, Function.comp_apply]; rw [h1, h2]
    have hrew_lim : L ξT = ∫ ω, ⟪ξT ω, Y ω⟫_ℝ ∂P := by
      change ⟪Ylp, ξT⟫_ℝ = _
      rw [real_inner_comm, L2.inner_def]
      refine integral_congr_ae (hY.coeFn_toLp.mono fun ω h2 ↦ by dsimp only [Ylp]; rw [h2])
    simpa only [hrew_n, hrew_lim] using hlim
  -- Identify `wH =ᵐ ι ∘ u` on `prodAmbMeasure P T` and deduce `hweak_H`
  have hwH_eq_u : ∀ᵐ q : Set.Iic T × Ω ∂(prodAmbMeasure P T), wH q.1.1 q.2 = ι (u q.1.1 q.2) := by
    let μp : @Measure (Set.Iic T × Ω) (progMeasurableSpace ℱ T) := progMeasure ℱ P T
    let _ : @IsFiniteMeasure _ (progMeasurableSpace ℱ T) μp := isFiniteMeasure_progMeasure ℱ P T
    let dH : ℕ → H := TopologicalSpace.denseSeq H
    have hdH : DenseRange dH := TopologicalSpace.denseRange_denseSeq H
    have hcoord : ∀ j : ℕ, ∀ᵐ q : Set.Iic T × Ω ∂(prodAmbMeasure P T),
        ⟪wH q.1.1 q.2, dH j⟫_ℝ = ⟪ι (u q.1.1 q.2), dH j⟫_ℝ := by
      intro j
      have hf_sm : StronglyMeasurable[progMeasurableSpace ℱ T]
          (fun q : Set.Iic T × Ω ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ) := by
        have h1 := (hwH_prog.comp_continuous (innerSL ℝ (dH j)).continuous).stronglyMeasurable_prog
        have heq : (fun q : Set.Iic T × Ω ↦ innerSL ℝ (dH j) (wH q.1.1 q.2)) =
            fun q ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ := by ext q; simp [real_inner_comm]
        rwa [heq] at h1
      have hg_sm : StronglyMeasurable[progMeasurableSpace ℱ T]
          (fun q : Set.Iic T × Ω ↦ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ) := by
        have h1 := (hu_prog.comp_continuous
          ((innerSL ℝ (dH j)).comp ι).continuous).stronglyMeasurable_prog
        have heq : (fun q : Set.Iic T × Ω ↦ ((innerSL ℝ (dH j)).comp ι) (u q.1.1 q.2)) =
            fun q ↦ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ := by ext q; simp [real_inner_comm]
        rwa [heq] at h1
      have hf_int : Integrable (fun q : Set.Iic T × Ω ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ) μp := by
        have hlp := (memLp_prog_and_amb_of_iterated_rpow two_pos hwH_prog
          (hwH_ae.mono fun _ h ↦ h.congr_fun (fun _ _ ↦ (Real.rpow_two _).symm) measurableSet_Icc)
          (hwH_int.congr (Eventually.of_forall fun _ ↦ setIntegral_congr_fun measurableSet_Icc
            fun _ _ ↦ (Real.rpow_two _).symm))).1
        have h1 : Integrable (fun q : Set.Iic T × Ω ↦ wH q.1.1 q.2) μp :=
          hlp.integrable (by norm_num)
        exact ((innerSL ℝ (dH j)).integrable_comp h1).congr
          (Eventually.of_forall fun q ↦ by simp [real_inner_comm])
      have hg_int : Integrable (fun q : Set.Iic T × Ω ↦ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ) μp := by
        have hlp := (memLp_prog_and_amb_of_iterated_rpow hp_pos hu_prog hu_ae hu_int).1
        have h1 : Integrable (fun q : Set.Iic T × Ω ↦ u q.1.1 q.2) μp :=
          hlp.integrable (by
            rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
            exact ENNReal.ofReal_le_ofReal hp.le)
        exact (((innerSL ℝ (dH j)).comp ι).integrable_comp h1).congr
          (Eventually.of_forall fun q ↦ by simp [real_inner_comm])
      have hae_p : (fun q : Set.Iic T × Ω ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ) =ᵐ[μp]
          (fun q : Set.Iic T × Ω ↦ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ) := by
        refine @ae_eq_of_forall_setIntegral_eq_real (Set.Iic T × Ω) (progMeasurableSpace ℱ T) μp
          _ _ hf_int hg_int fun W hW ↦ ?_
        let wW : ℝ≥0 → Ω → H := fun t ω ↦
          if ht : t ≤ T then W.indicator (fun _ ↦ dH j) (⟨t, ht⟩, ω) else 0
        have hwW_prog : IsStronglyProgressiveOn ℱ T wW :=
          isStronglyProgressiveOn_of_stronglyMeasurable_prog (stronglyMeasurable_const.indicator hW)
        have hwW_all : ∀ ω, IntegrableOn (fun s : ℝ ↦ ‖wW s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
          fun ω ↦ (integrableOn_const (C := ‖dH j‖ ^ 2) (hs := measure_Icc_lt_top.ne)).mono'
            ((stronglyMeasurable_eval_of_progressive hwW_prog ω).norm.pow 2)
            (Eventually.of_forall fun s ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              dsimp only [wW]; split_ifs with ht
              · by_cases hmem : (⟨s.toNNReal, Set.mem_Iic.mpr ht⟩, ω) ∈ W <;> simp [hmem]
              · simp)
        have hwW_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖wW s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T) :=
          Eventually.of_forall hwW_all
        have hwW_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖wW s.toNNReal ω‖ ^ 2) P := by
          have hsm := ((hwW_prog.comp_continuous
            (continuous_norm.pow 2)).stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
          refine (integrable_const ((T : ℝ) * ‖dH j‖ ^ 2)).mono' hsm.aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _)]
          calc ∫ s in Icc (0 : ℝ) T, ‖wW s.toNNReal ω‖ ^ 2
              ≤ ∫ _ in Icc (0 : ℝ) T, ‖dH j‖ ^ 2 :=
                setIntegral_mono_on (hwW_all ω)
                  (integrableOn_const (hs := measure_Icc_lt_top.ne))
                  measurableSet_Icc fun s _ ↦ by
                  dsimp only [wW]; split_ifs with ht
                  · by_cases hmem : (⟨s.toNNReal, Set.mem_Iic.mpr ht⟩, ω) ∈ W <;> simp [hmem]
                  · simp
            _ = (T : ℝ) * ‖dH j‖ ^ 2 := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                  ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
        -- Compare limit via `wH` and limit via `u`
        have hlim1 := (hweak_H4 wW hwW_prog hwW_ae hwW_int).comp hφ₅.tendsto_atTop
        let ψW : Set.Iic T × Ω → StrongDual ℝ V :=
          W.indicator (fun _ ↦ (innerSL ℝ (dH j)).comp ι)
        have hW_amb : MeasurableSet W := progMeasurableSpace_le ℱ T W hW
        have hψW_lp : MemLp ψW (ENNReal.ofReal q_exp) (prodAmbMeasure P T) :=
          MemLp.of_bound (stronglyMeasurable_const.indicator hW_amb).aestronglyMeasurable
            ‖(innerSL ℝ (dH j)).comp ι‖ (Eventually.of_forall fun q ↦ by
              dsimp only [ψW]; by_cases h : q ∈ W <;> simp [h, norm_nonneg])
        have hlim2 := hweak_u ψW hψW_lp
        have hrew_n : ∀ k, (∫ ω, (∫ s in Icc (0 : ℝ) T,
              ⟪ι (un k s.toNNReal ω), wW s.toNNReal ω⟫_ℝ) ∂P) =
            ∫ q, ψW q (un k q.1.1 q.2) ∂(prodAmbMeasure P T) := fun k ↦ by
          have hg_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ⟪ι (un k s ω), wW s ω⟫_ℝ) :=
            fun t ht ↦ (hH0_prog (φ k) t ht).inner (hwW_prog t ht)
          have hg_ae : ∀ᵐ ω ∂P, IntegrableOn
              (fun s : ℝ ↦ |⟪ι (un k s.toNNReal ω), wW s.toNNReal ω⟫_ℝ|) (Icc (0 : ℝ) T) := by
            filter_upwards [hH0_ae (φ k)] with ω hω
            refine (hω.fun_add (integrableOn_const (C := ‖dH j‖ ^ 2)
              (hs := measure_Icc_lt_top.ne))).mono'
              (stronglyMeasurable_eval_of_progressive hg_p ω).norm
              (Eventually.of_forall fun s ↦ ?_)
            rw [Real.norm_of_nonneg (abs_nonneg _)]
            have hwle : ‖wW s.toNNReal ω‖ ≤ ‖dH j‖ := by
              dsimp only [wW]; split_ifs with ht
              · by_cases h : (⟨s.toNNReal, Set.mem_Iic.mpr ht⟩, ω) ∈ W <;>
                  simp [h, norm_nonneg]
              · simp [norm_nonneg]
            have h1 := (abs_real_inner_le_norm (ι (un k s.toNNReal ω)) (wW s.toNNReal ω)).trans
              (mul_le_mul_of_nonneg_left hwle (norm_nonneg _))
            dsimp only [un] at h1 ⊢
            nlinarith [sq_nonneg (‖ι (u0 (φ k) s.toNNReal ω)‖ - ‖dH j‖)]
          have hg_i : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
              |⟪ι (un k s.toNNReal ω), wW s.toNNReal ω⟫_ℝ|) P := by
            have hsm := (hg_p.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
            refine ((hH0_int (φ k)).fun_add (integrable_const ((T : ℝ) * ‖dH j‖ ^ 2))).mono'
              hsm.aestronglyMeasurable ?_
            filter_upwards [hH0_ae (φ k), hg_ae] with ω hω hgω
            rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)]
            have hconst : (T : ℝ) * ‖dH j‖ ^ 2 = ∫ _ in Icc (0 : ℝ) T, ‖dH j‖ ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
                ENNReal.toReal_ofReal (NNReal.coe_nonneg T)]
            have hc_i := integrableOn_const (C := ‖dH j‖ ^ 2) (s := Icc (0 : ℝ) T)
              (μ := volume) (hs := measure_Icc_lt_top.ne)
            rw [hconst, ← integral_add hω hc_i]
            refine setIntegral_mono_on hgω (hω.fun_add hc_i) measurableSet_Icc
              fun s _ ↦ ?_
            have hwle : ‖wW s.toNNReal ω‖ ≤ ‖dH j‖ := by
              dsimp only [wW]; split_ifs with ht
              · by_cases h : (⟨s.toNNReal, Set.mem_Iic.mpr ht⟩, ω) ∈ W <;>
                  simp [h, norm_nonneg]
              · simp [norm_nonneg]
            have h1 := (abs_real_inner_le_norm (ι (un k s.toNNReal ω)) (wW s.toNNReal ω)).trans
              (mul_le_mul_of_nonneg_left hwle (norm_nonneg _))
            dsimp only [un] at h1 ⊢
            nlinarith [sq_nonneg (‖ι (u0 (φ k) s.toNNReal ω)‖ - ‖dH j‖)]
          rw [← (integrable_prodAmb_of_iterated_abs hg_p hg_ae hg_i).2]
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          dsimp only [wW, ψW]
          rw [dite_eq_left (Set.mem_Iic.mp q.1.2)]
          by_cases hqW : q ∈ W <;> simp [hqW, real_inner_comm]
        have hrew_wH : (∫ ω, (∫ s in Icc (0 : ℝ) T,
              ⟪wH s.toNNReal ω, wW s.toNNReal ω⟫_ℝ) ∂P) =
            ∫ q in W, ⟪wH q.1.1 q.2, dH j⟫_ℝ ∂μp := by
          rw [← integral_indicator hW]
          have hsm_ind : StronglyMeasurable[progMeasurableSpace ℱ T]
              (W.indicator (fun q : Set.Iic T × Ω ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ)) :=
            hf_sm.indicator hW
          rw [integral_progMeasure_eq_iterated hsm_ind (hf_int.indicator hW)]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦
            setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_)
          dsimp only [wW]
          have hto : (toIic T s, ω) = (⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, ω) :=
            Prod.ext (Subtype.ext (toIic_val_of_mem hs)) rfl
          simp only [Real.toNNReal_le_iff_le_coe.mpr hs.2, ↓reduceDIte, hto]
          by_cases hmem : (⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩, ω) ∈ W <;>
            simp [hmem]
        have hrew_u : (∫ q, ψW q (u q.1.1 q.2) ∂(prodAmbMeasure P T)) =
            ∫ q in W, ⟪ι (u q.1.1 q.2), dH j⟫_ℝ ∂μp := by
          have hμp : μp = (prodAmbMeasure P T).trim (progMeasurableSpace_le ℱ T) := rfl
          rw [← integral_indicator hW, hμp,
            ← integral_trim (progMeasurableSpace_le ℱ T) (hg_sm.indicator hW)]
          refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
          dsimp only [ψW]
          by_cases hqW : q ∈ W <;> simp [hqW, real_inner_comm]
        rw [← hrew_wH, ← hrew_u]
        exact tendsto_nhds_unique (hlim1.congr hrew_n) hlim2
      -- Lift `=ᵐ[μp]` to `=ᵐ[prodAmbMeasure P T]` via `trim_measurableSet_eq`
      have hmeas_ne : MeasurableSet[progMeasurableSpace ℱ T]
          {q : Set.Iic T × Ω | ⟪wH q.1.1 q.2, dH j⟫_ℝ ≠ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ} := by
        have heq : {q : Set.Iic T × Ω | ⟪wH q.1.1 q.2, dH j⟫_ℝ ≠ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ} =
            ((fun q : Set.Iic T × Ω ↦ ⟪wH q.1.1 q.2, dH j⟫_ℝ - ⟪ι (u q.1.1 q.2), dH j⟫_ℝ) ⁻¹'
              {0})ᶜ := by ext q; simp [sub_eq_zero]
        rw [heq]; exact ((hf_sm.sub hg_sm).measurable (measurableSet_singleton 0)).compl
      rw [ae_iff]
      change (prodAmbMeasure P T)
        {q : Set.Iic T × Ω | ⟪wH q.1.1 q.2, dH j⟫_ℝ ≠ ⟪ι (u q.1.1 q.2), dH j⟫_ℝ} = 0
      rw [← MeasureTheory.trim_measurableSet_eq (progMeasurableSpace_le ℱ T) hmeas_ne]
      exact ae_iff.mp hae_p
    filter_upwards [ae_all_iff.mpr hcoord] with q hq
    have hsub0 : ∀ z : H, ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), z⟫_ℝ = 0 := fun z ↦ by
      have hcl : IsClosed {y : H | ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), y⟫_ℝ = 0} :=
        isClosed_eq (innerSL ℝ _).continuous continuous_const
      have hsub : range dH ⊆ {y : H | ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), y⟫_ℝ = 0} := by
        rintro _ ⟨j, rfl⟩
        change ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), dH j⟫_ℝ = 0
        rw [inner_sub_left, hq j, sub_self]
      have huniv : {y : H | ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), y⟫_ℝ = 0} = univ := by
        rw [← hcl.closure_eq]
        exact subset_antisymm (subset_univ _) (hdH.closure_eq ▸ closure_mono hsub)
      have hz : z ∈ {y : H | ⟪wH q.1.1 q.2 - ι (u q.1.1 q.2), y⟫_ℝ = 0} :=
        huniv.symm ▸ mem_univ z
      exact hz
    have h0 := hsub0 (wH q.1.1 q.2 - ι (u q.1.1 q.2))
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hweak_H : ∀ w : ℝ≥0 → Ω → H, IsStronglyProgressiveOn ℱ T w →
      (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖w s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
      Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖w s.toNNReal ω‖ ^ 2) P →
      Tendsto (fun k ↦ ∫ q, ⟪ι (un k q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T)) atTop
        (𝓝 (∫ q, ⟪ι (u q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T))) := by
    intro w hwp hwae hwint
    have hrew : ∀ (g : ℝ≥0 → Ω → H), IsStronglyProgressiveOn ℱ T g →
        (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖g s.toNNReal ω‖ ^ 2) (Icc (0 : ℝ) T)) →
        Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T, ‖g s.toNNReal ω‖ ^ 2) P →
        ∫ q, ⟪g q.1.1 q.2, w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T) =
          ∫ ω, (∫ s in Icc (0 : ℝ) T, ⟪g s.toNNReal ω, w s.toNNReal ω⟫_ℝ) ∂P := by
      intro g hgp hgae hgint
      have hgw_p : IsStronglyProgressiveOn ℱ T (fun s ω ↦ ⟪g s ω, w s ω⟫_ℝ) := fun t ht ↦
        (hgp t ht).inner (hwp t ht)
      have hgw_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ |⟪g s.toNNReal ω, w s.toNNReal ω⟫_ℝ|)
          (Icc (0 : ℝ) T) := by
        filter_upwards [hgae, hwae] with ω hgω hwω
        refine (hgω.fun_add hwω).mono'
          (stronglyMeasurable_eval_of_progressive hgw_p ω).norm
          (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have h1 := abs_real_inner_le_norm (g s.toNNReal ω) (w s.toNNReal ω)
        nlinarith [sq_nonneg (‖g s.toNNReal ω‖ - ‖w s.toNNReal ω‖)]
      have hgw_int : Integrable (fun ω ↦ ∫ s in Icc (0 : ℝ) T,
          |⟪g s.toNNReal ω, w s.toNNReal ω⟫_ℝ|) P := by
        have hsm := (hgw_p.norm.stronglyMeasurable_setIntegral_Icc le_rfl).mono (ℱ.le T)
        refine (hgint.fun_add hwint).mono' hsm.aestronglyMeasurable ?_
        filter_upwards [hgae, hwae, hgw_ae] with ω hgω hwω hgwω
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _),
          ← integral_add hgω hwω]
        refine setIntegral_mono_on hgwω (hgω.fun_add hwω) measurableSet_Icc fun s _ ↦ ?_
        have h1 := abs_real_inner_le_norm (g s.toNNReal ω) (w s.toNNReal ω)
        nlinarith [sq_nonneg (‖g s.toNNReal ω‖ - ‖w s.toNNReal ω‖)]
      exact (integrable_prodAmb_of_iterated_abs hgw_p hgw_ae hgw_int).2
    have hlim := (hweak_H4 w hwp hwae hwint).comp hφ₅.tendsto_atTop
    have heq_n : (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪ι (u0 (φ₁₂₃ (φ₄ (φ₅ k))) s.toNNReal ω), w s.toNNReal ω⟫_ℝ) ∂P) =
        fun k ↦ ∫ q, ⟪ι (un k q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T) :=
      funext fun k ↦ (hrew (fun s ω ↦ ι (un k s ω)) (hH0_prog (φ k)) (hH0_ae (φ k))
        (hH0_int (φ k))).symm
    change Tendsto (fun k ↦ ∫ ω, (∫ s in Icc (0 : ℝ) T,
          ⟪ι (u0 (φ₁₂₃ (φ₄ (φ₅ k))) s.toNNReal ω), w s.toNNReal ω⟫_ℝ) ∂P) atTop _ at hlim
    rw [heq_n, ← hrew wH hwH_prog hwH_ae hwH_int] at hlim
    have heq_lim : ∫ q, ⟪wH q.1.1 q.2, w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T) =
        ∫ q, ⟪ι (u q.1.1 q.2), w q.1.1 q.2⟫_ℝ ∂(prodAmbMeasure P T) :=
      integral_congr_ae (hwH_eq_u.mono fun q hq ↦ by dsimp only; rw [hq])
    rwa [heq_lim] at hlim
  -- Step 3: Galerkin weak equation for `k < φ m`
  have hgal : ∀ m k, k < φ m → ∀ᵐ ω ∂P, ∀ t ≤ T,
      ⟪ι (un m t ω), ι (d k)⟫_ℝ = ⟪X₀ ω, ι (d k)⟫_ℝ +
        (∫ r in Icc (0 : ℝ) t, ηn m r.toNNReal ω (d k)) + ⟪In_amb m t ω, ι (d k)⟫_ℝ := by
    intro m k hkm
    let Hn := galerkinHilbert ι d (φ m)
    let wk : Hn := ⟨ι (d k), ⟨d k, mem_galerkinSubspace_of_lt d hkm, rfl⟩⟩
    filter_upwards [hXn_rep (φ m), hbn_ae (φ m)] with ω hrep hbae t ht
    have hrep_t := hrep t ht
    have hinner := congrArg (fun x : Hn ↦ ⟪x, wk⟫_ℝ) hrep_t
    simp only [inner_add_left] at hinner
    have hLHS : ⟪Xn (φ m) t ω, wk⟫_ℝ = ⟪ι (un m t ω), ι (d k)⟫_ℝ := by
      change ⟪(Xn (φ m) t ω).1, ι (d k)⟫_ℝ = _
      simp [un, u0, embed_galerkinLift]
    have h0 : ⟪Hn.orthogonalProjectionOnto (X₀ ω), wk⟫_ℝ = ⟪X₀ ω, ι (d k)⟫_ℝ := by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    have h1 : ⟪∫ s in Icc (0 : ℝ) t,
          galerkinDriftVec ι hadm.injective_embed d (φ m) (A s.toNNReal ω) (Xn (φ m) s.toNNReal ω),
        wk⟫_ℝ = ∫ s in Icc (0 : ℝ) t, ηn m s.toNNReal ω (d k) := by
      rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) wk,
        ← (innerSL ℝ wk).integral_comp_comm
          (hbae.mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr ht)))]
      refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
      rw [innerSL_apply_apply, real_inner_comm, inner_galerkinDriftVec,
        galerkinLift_mk_embed ι hadm.injective_embed d (φ m) (mem_galerkinSubspace_of_lt d hkm)]
    have h2 : ⟪In (φ m) t ω, wk⟫_ℝ = ⟪In_amb m t ω, ι (d k)⟫_ℝ := rfl
    rw [hLHS, h0, h1, h2] at hinner
    exact hinner
  -- Step 4: Pass to the limit in the weak equation & invoke Krylov–Rozovskii Variational Itô
  have hweak_prod := galerkin_weak_eq_passes_to_limit hβ hp hd hφ hX₀_lp
    (fun m ↦ hu0_prog (φ m)) (fun m ↦ hu0_ae (φ m)) (fun m ↦ hu0_int (φ m))
    (fun m ↦ hη0_prog (φ m)) (fun m ↦ hη0_ae (φ m)) (fun m ↦ hη0_int (φ m))
    (fun m ↦ hI0 (φ m)) (fun m ↦ hZ0_CB (φ m))
    hu_prog hu_ae hu_int hη_prog hη_ae hη_int hIZ hgal hweak_u hweak_η hweak_I
  obtain ⟨X, M, hX_sup, hX_ae, hM, hweak_X, hito_X, hexp_X_all⟩ :=
    exists_variational_ito_solution hβ hadm.denseRange_embed hp hX₀_meas hX₀_lp
      hu_prog hu_ae hu_int hη_prog hη_ae hη_int hIZ hweak_prod
  obtain ⟨hexp_X_int, hexp_X_prod⟩ := galerkin_exp_energy_prodAmb_of_ito (e := e) hp K
    hu_prog hu_ae hu_int hη_prog hη_ae hη_int hZ_prog hZ_hs hZ_ae hZ_int
    hX_sup hX_ae (hexp_X_all K)
  have hweak_XT := galerkin_identify_terminal_limit hβ hadm.denseRange_embed hp hd hφ hX₀_lp
    (fun m ↦ hη0_prog (φ m)) (fun m ↦ hη0_ae (φ m)) (fun m ↦ hη0_int (φ m))
    (fun m ↦ hI0 (φ m)) hη_prog hη_ae hη_int hIZ hX_sup hgal hweak_X hweak_η hweak_I hweak_ξ
  -- Step 5: Exponential Itô inequality for every Galerkin level `k`
  have hgal_exp : ∀ k,
      Integrable (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι d (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2)) (prodAmbMeasure P T) ∧
      Real.exp (-K * (T : ℝ)) * (∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P) - (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) ≤
        ∫ q : Set.Iic T × Ω, Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι d (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2) ∂(prodAmbMeasure P T) := by
    intro k
    have hrep0 : ∀ᵐ ω ∂P, ∀ r ≤ T,
        Xn (φ k) r ω = Xn (φ k) 0 ω +
          (∫ s in Icc (0 : ℝ) r,
            galerkinDriftVec ι hadm.injective_embed d (φ k) (A s.toNNReal ω)
              (Xn (φ k) s.toNNReal ω)) +
          In (φ k) r ω := by
      filter_upwards [hXn_rep (φ k)] with ω hω r hr
      have h0 := hω 0 (zero_le : (0 : ℝ≥0) ≤ T)
      have hI00 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0),
          galerkinDriftVec ι hadm.injective_embed d (φ k) (A s.toNNReal ω)
            (Xn (φ k) s.toNNReal ω)) = 0 := by simp
      rw [hI00, (hIn (φ k)).eval_zero ω, add_zero, add_zero] at h0
      rw [h0]; exact hω r hr
    obtain ⟨hint_k, heq_k⟩ := integral_exp_neg_mul_norm_sq_prodAmb hβ K
      (hXn_sup (φ k)) (hbn_prog (φ k)) (hbn_ae (φ k)) (hbnX_int (φ k)) (hIn (φ k)) hrep0
    have hfun_eq : (fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * ⟪galerkinDriftVec ι hadm.injective_embed d (φ k) (A q.1.1 q.2)
              (Xn (φ k) q.1.1 q.2), Xn (φ k) q.1.1 q.2⟫_ℝ +
            (galerkinDiffOp ι hadm.injective_embed d (φ k) (B q.1.1 q.2)
              (Xn (φ k) q.1.1 q.2)).hilbertSchmidtNorm ^ 2 -
            K * ‖Xn (φ k) q.1.1 q.2‖ ^ 2)) =
        fun q : Set.Iic T × Ω ↦ Real.exp (-K * (q.1.1 : ℝ)) *
          (2 * A q.1.1 q.2 (un k q.1.1 q.2) (un k q.1.1 q.2) +
            ((galerkinProj ι d (φ k)).comp
              (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm ^ 2 -
            K * ‖ι (un k q.1.1 q.2)‖ ^ 2) := by
      ext q
      have h1 := inner_galerkinDriftVec ι hadm.injective_embed d (φ k) (A q.1.1 q.2)
        (Xn (φ k) q.1.1 q.2) (Xn (φ k) q.1.1 q.2)
      have h2 : (galerkinDiffOp ι hadm.injective_embed d (φ k) (B q.1.1 q.2)
          (Xn (φ k) q.1.1 q.2)).hilbertSchmidtNorm =
          ((galerkinProj ι d (φ k)).comp (B q.1.1 q.2 (un k q.1.1 q.2))).hilbertSchmidtNorm :=
        (hilbertSchmidtNorm_galerkinProj_comp_eq e ι d (φ k)
          ((hadm.isVariationalMonotone q.1.2 q.2).isHilbertSchmidt (un k q.1.1 q.2))).symm
      have h3 : ‖Xn (φ k) q.1.1 q.2‖ = ‖ι (un k q.1.1 q.2)‖ := by
        simp [un, u0, embed_galerkinLift]
      rw [h1, h2, h3]
    rw [hfun_eq] at hint_k heq_k
    refine ⟨hint_k, ?_⟩
    have hT_eq : ∫ ω, ‖ι (un k T ω)‖ ^ 2 ∂P = ∫ ω, ‖Xn (φ k) T ω‖ ^ 2 ∂P := by
      congr 1; ext ω; simp [un, u0, embed_galerkinLift]
    have h0_le : ∫ ω, ‖Xn (φ k) 0 ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X₀ ω‖ ^ 2 ∂P := by
      refine integral_mono_ae
        ((hXn_sup (φ k)).memLp_eval (zero_le : (0 : ℝ≥0) ≤ T)).norm.integrable_sq
        hX₀_lp.norm.integrable_sq ?_
      filter_upwards [hXn_rep (φ k)] with ω hω
      have h0 := hω 0 (zero_le : (0 : ℝ≥0) ≤ T)
      have hI00 : (∫ s in Icc (0 : ℝ) (0 : ℝ≥0),
          galerkinDriftVec ι hadm.injective_embed d (φ k) (A s.toNNReal ω)
            (Xn (φ k) s.toNNReal ω)) = 0 := by simp
      rw [hI00, (hIn (φ k)).eval_zero ω, add_zero, add_zero] at h0
      rw [h0]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((galerkinHilbert ι d (φ k)).orthogonalProjectionOnto.le_opNorm (X₀ ω)).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (galerkinHilbert ι d (φ k)).orthogonalProjectionOnto_norm_le)) 2
    rw [hT_eq]; linarith
  exact ⟨φ, un, u, η, Z, I_Z, X, M, hφ,
    fun k ↦ hu0_prog (φ k), fun k ↦ hu0_ae (φ k), fun k ↦ hu0_int (φ k),
    fun k ↦ hH0_ae (φ k), fun k ↦ hH0_int (φ k),
    fun k ↦ hXT0_lp (φ k), fun k ↦ (hgal_exp k).1, fun k ↦ (hgal_exp k).2,
    hu_prog, hu_ae, hu_int, hη_prog, hη_ae, hη_int, hIZ, hX_sup, hX_ae, hM,
    hweak_X, hito_X, hexp_X_int, hexp_X_prod, hweak_u, hweak_η, hweak_Z, hweak_H, hweak_XT⟩

end GalerkinWeakLimit

end ProbabilityTheory
