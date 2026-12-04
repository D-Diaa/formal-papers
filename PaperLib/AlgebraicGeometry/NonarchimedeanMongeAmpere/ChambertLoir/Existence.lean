module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.MeasureFamily

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.IBPLipschitz
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SemipositiveMeasure
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.SnapperMultilinear
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Uniqueness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BerkovichRegular
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ProjectionReduction
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ModelDensity
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Existence and Uniqueness of Chambert–Loir Measures

Constructs the canonical Chambert–Loir measure family `chambertLoirFamily K X` on any integral
proper `K`-variety `X` over a nontrivially valued ultrametric field `K` with compact Berkovich
analytification `X^{\mathrm{an}}`, verifies all eight axioms of `IsChambertLoirMeasureFamily`,
and combines existence with `eq_of_isChambertLoirMeasureFamily_pure` to prove
`chambert_loir_measure_existence_uniqueness_proof`.
-/

public section

universe u

open CategoryTheory Filter MeasureTheory MonoidalCategory Opposite TopologicalSpace
open PaperLib.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped BigOperators ENNReal NNReal Topology

namespace AlgebraicGeometry

section MetricAndMeasureHelpers

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private lemma metricDist_pow_eq {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) (k : ℕ) :
    (m₁.pow k).metricDist (m₂.pow k) = (k : ℝ) * m₁.metricDist m₂ := by
  rw [ContinuousMetric.metricDist_def, ContinuousMetric.relPotential_pow,
    ContinuousMetric.metricDist_def, Real.mul_iSup_of_nonneg (Nat.cast_nonneg k)]
  refine congrArg iSup (funext fun p ↦ ?_)
  simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
    Pi.natCast_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]

omit [IsUltrametricDist K] in
private lemma metricDist_tensorProduct_le {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    {L₁ L₂ : InvertibleSheaf X} (m₁ m₁' : ContinuousMetric K L₁)
    (m₂ m₂' : ContinuousMetric K L₂) :
    (m₁.tensorProduct m₂).metricDist (m₁'.tensorProduct m₂') ≤
      m₁.metricDist m₁' + m₂.metricDist m₂' := by
  rw [ContinuousMetric.metricDist_def, ContinuousMetric.relPotential_tensorProduct]
  refine Real.iSup_le (fun p ↦ ?_)
    (add_nonneg (ContinuousMetric.metricDist_nonneg _ _) (ContinuousMetric.metricDist_nonneg _ _))
  rw [ContinuousMap.add_apply]
  exact (abs_add_le _ _).trans (add_le_add
    (ContinuousMetric.abs_relPotential_le_metricDist _ _ p)
    (ContinuousMetric.abs_relPotential_le_metricDist _ _ p))

private lemma isContinuousSemipositive_tensorProduct {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    [CompactSpace (X.BerkovichAnalytification K)]
    {L₁ L₂ : InvertibleSheaf X}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hm₁ : IsContinuousSemipositive K m₁) (hm₂ : IsContinuousSemipositive K m₂) :
    IsContinuousSemipositive K (m₁.tensorProduct m₂) := by
  rw [isContinuousSemipositive_iff] at hm₁ hm₂ ⊢
  intro ε hε
  obtain ⟨n₁, hn₁, hd₁⟩ := hm₁ (ε / 2) (by positivity)
  obtain ⟨n₂, hn₂, hd₂⟩ := hm₂ (ε / 2) (by positivity)
  exact ⟨n₁.tensorProduct n₂, hn₁.tensorProduct hn₂,
    (metricDist_tensorProduct_le n₁ m₁ n₂ m₂).trans_lt (by linarith)⟩

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma finiteMeasure_integralContinuous_nnreal_smul {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (c : ℝ≥0) (ν : FiniteMeasure α) (h : C(α, ℝ)) :
    (c • ν).integralContinuous h = (c : ℝ) * ν.integralContinuous h := by
  rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def,
    FiniteMeasure.toMeasure_smul]
  change ∫ x, h x ∂((c : ℝ≥0∞) • (ν : Measure α)) = _
  rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma integralContinuous_sub_abs_le {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (ν : FiniteMeasure α) (f g : C(α, ℝ)) :
    |ν.integralContinuous f - ν.integralContinuous g| ≤
      ‖f - g‖ * (ν : Measure α).real Set.univ := by
  rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def]
  have hint_f : Integrable f (ν : Measure α) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g : Integrable g (ν : Measure α) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_sub hint_f hint_g]
  have hle : ∀ x, |f x - g x| ≤ ‖f - g‖ := fun x ↦ by
    simpa only [Real.norm_eq_abs, ContinuousMap.sub_apply] using
      ContinuousMap.norm_coe_le_norm (f - g) x
  have hint_abs : Integrable (fun x ↦ |f x - g x|) (ν : Measure α) :=
    (hint_f.sub hint_g).abs
  have hint_const : Integrable (fun _ : α ↦ ‖f - g‖) (ν : Measure α) :=
    integrable_const _
  have hnorm : |∫ x, (f x - g x) ∂(ν : Measure α)| ≤
      ∫ x, |f x - g x| ∂(ν : Measure α) := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun x ↦ f x - g x)
  refine hnorm.trans ((integral_mono hint_abs hint_const hle).trans ?_)
  simp [smul_eq_mul, mul_comm]

end MetricAndMeasureHelpers

section ModelMeasureLipschitz

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
private lemma pred_heq_metric {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))]
    {P : ∀ {L : InvertibleSheaf X}, ContinuousMetric K L → Prop}
    {L₁ L₂ : InvertibleSheaf X}
    {m₁ : ContinuousMetric K L₁} {m₂ : ContinuousMetric K L₂}
    (hL : L₁ = L₂) (hm : HEq m₁ m₂) (hP : P m₂) : P m₁ := by
  subst hL; rw [eq_of_heq hm]; exact hP

omit [IsUltrametricDist K] in
private lemma updateMetric_apply_heq_ex {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] {n : ℕ}
    {Ls : Fin n → InvertibleSheaf X} (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n)
    {L' : InvertibleSheaf X} (m' : ContinuousMetric K L') (k : Fin n) :
    (k = i → HEq (updateMetric ms i m' k) m') ∧
      (k ≠ i → HEq (updateMetric ms i m' k) (ms k)) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h
    have hdef : updateMetric ms k m' k =
        (by rw [Function.update_self]; exact m') := by
      change (if h' : k = k then _ else _) = _
      simp only [↓reduceDIte]
    rw [hdef]; exact cast_heq _ _
  · have hdef : updateMetric ms i m' k =
        (by rw [Function.update_of_ne h]; exact ms k) := by
      change (if h' : k = i then _ else _) = _
      simp only [h, ↓reduceDIte]
    rw [hdef]; exact cast_heq _ _

private lemma semipositiveModelMeasure_congr_metrics {X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [IsIntegral X] [X.IsProperVarietyOver K]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    {ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i)}
    (hms₁ : ∀ i, IsSemipositiveModelMetric K (ms₁ i))
    (hms₂ : ∀ i, IsSemipositiveModelMetric K (ms₂ i))
    (h : ms₁ = ms₂) :
    semipositiveModelMeasure K Ls ms₁ hms₁ = semipositiveModelMeasure K Ls ms₂ hms₂ := by
  subst h; rfl

private lemma semipositiveModelMeasure_integralContinuous_zModel_lipschitz_slot
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K]
    {n : ℕ} (hn : X.varietyDim K = n + 1)
    {X_h : Scheme.{u}} [Scheme.Over X_h (Spec (.of K))] [IsIntegral X_h]
    [IsProper (X_h ↘ Spec (.of K))] (hn_Xh : X_h.varietyDim K = n + 1)
    (φ_h : X_h ⟶ X)
    (L_B_h : InvertibleSheaf X_h)
    (h : C(X.BerkovichAnalytification K, ℝ))
    (hbnd : ∀ (Ls' : Fin (X.varietyDim K) → InvertibleSheaf X)
      (ms₁' ms₂' : ∀ i, ContinuousMetric K (Ls' i))
      (hms₁' : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₁' i))
      (hms₂' : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms₂' i)),
      (∀ i : Fin (X.varietyDim K), i ≠ finCongr hn.symm 0 → ms₁' i = ms₂' i) →
      |∫ x, h x ∂(algModelMeasure K Ls' ms₁' hms₁' :
          Measure (X.BerkovichAnalytification K)) -
        ∫ x, h x ∂(algModelMeasure K Ls' ms₂' hms₂' :
          Measure (X.BerkovichAnalytification K))| ≤
        2 * |(snapperIntersection K (n + 1) (Fin.cons L_B_h
          (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
            (Ls' (finCongr hn.symm k.succ)))) : ℝ)| *
          (ms₁' (finCongr hn.symm 0)).metricDist (ms₂' (finCongr hn.symm 0)))
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (j : Fin (X.varietyDim K))
    (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
    (hms₁ : ∀ i, IsSemipositiveModelMetric K (ms₁ i))
    (hms₂ : ∀ i, IsSemipositiveModelMetric K (ms₂ i))
    (hsame : ∀ i : Fin (X.varietyDim K), i ≠ j → ms₁ i = ms₂ i) :
    |(semipositiveModelMeasure K Ls ms₁ hms₁).integralContinuous h -
      (semipositiveModelMeasure K Ls ms₂ hms₂).integralContinuous h| ≤
      2 * |(snapperIntersection K (n + 1) (Fin.cons L_B_h
        (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
          ((Ls ∘ Equiv.swap (finCongr hn.symm 0) j) (finCongr hn.symm k.succ)))) : ℝ)| *
        (ms₁ j).metricDist (ms₂ j) := by
  let i₀ : Fin (X.varietyDim K) := finCongr hn.symm 0
  let σ : Equiv.Perm (Fin (X.varietyDim K)) := Equiv.swap i₀ j
  let Ls' : Fin (X.varietyDim K) → InvertibleSheaf X := Ls ∘ σ
  let ms₁' : ∀ i, ContinuousMetric K (Ls' i) := fun i ↦ ms₁ (σ i)
  let ms₂' : ∀ i, ContinuousMetric K (Ls' i) := fun i ↦ ms₂ (σ i)
  let hms₁' : ∀ i, IsSemipositiveModelMetric K (ms₁' i) := fun i ↦ hms₁ (σ i)
  let hms₂' : ∀ i, IsSemipositiveModelMetric K (ms₂' i) := fun i ↦ hms₂ (σ i)
  rw [← semipositiveModelMeasure_perm σ Ls ms₁ hms₁,
    ← semipositiveModelMeasure_perm σ Ls ms₂ hms₂]
  have h1 := fun i ↦ (isSemipositiveModelMetric_iff K (ms₁' i)).mp (hms₁' i)
  have h2 := fun i ↦ (isSemipositiveModelMetric_iff K (ms₂' i)).mp (hms₂' i)
  let k₁ : Fin (X.varietyDim K) → ℕ := fun i ↦ (h1 i).choose
  let k₂ : Fin (X.varietyDim K) → ℕ := fun i ↦ (h2 i).choose
  have hk₁_pos : ∀ i, 0 < k₁ i := fun i ↦ (h1 i).choose_spec.1
  have hk₂_pos : ∀ i, 0 < k₂ i := fun i ↦ (h2 i).choose_spec.1
  have hk₁_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms₁' i).pow (k₁ i)) :=
    fun i ↦ (h1 i).choose_spec.2
  have hk₂_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms₂' i).pow (k₂ i)) :=
    fun i ↦ (h2 i).choose_spec.2
  let ks : Fin (X.varietyDim K) → ℕ := fun i ↦ k₁ i * k₂ i
  have hks_pos : ∀ i, 0 < ks i := fun i ↦ Nat.mul_pos (hk₁_pos i) (hk₂_pos i)
  have hks_alg₁ :
      ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms₁' i).pow (ks i)) := fun i ↦ by
    dsimp only [ks]
    rw [← ModelMetric.pow_mul_eq_ofIso (ms₁' i) (k₁ i) (k₂ i)]
    exact ((hk₁_alg i).pow (k₂ i)).ofIso _
  have hks_alg₂ :
      ∀ i, IsAlgebraicSemipositiveModelMetric K ((ms₂' i).pow (ks i)) := fun i ↦ by
    dsimp only [ks]
    rw [Nat.mul_comm, ← ModelMetric.pow_mul_eq_ofIso (ms₂' i) (k₂ i) (k₁ i)]
    exact ((hk₂_alg i).pow (k₁ i)).ofIso _
  let P : ℕ := ∏ i : Fin (X.varietyDim K), ks i
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ hks_pos i
  have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP_pos.ne'
  let Ls'' : Fin (X.varietyDim K) → InvertibleSheaf X := fun i ↦ (Ls' i).npow (ks i)
  rw [semipositiveModelMeasure_eq_inv_smul_algModelMeasure
      K Ls' ms₁' hms₁' ks hks_pos hks_alg₁,
    semipositiveModelMeasure_eq_inv_smul_algModelMeasure
      K Ls' ms₂' hms₂' ks hks_pos hks_alg₂,
    finiteMeasure_integralContinuous_nnreal_smul, finiteMeasure_integralContinuous_nnreal_smul,
    ← mul_sub, abs_mul]
  have hcoef : |((P⁻¹ : ℝ≥0) : ℝ)| = (P : ℝ)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_natCast, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg P))]
  rw [hcoef]
  have hsame'' : ∀ i : Fin (X.varietyDim K), i ≠ i₀ →
      (ms₁' i).pow (ks i) = (ms₂' i).pow (ks i) := fun i hi ↦ by
    have hne : σ i ≠ j :=
      fun heq ↦ hi (σ.injective (heq.trans (Equiv.swap_apply_left i₀ j).symm))
    change (ms₁ (σ i)).pow (ks i) = (ms₂ (σ i)).pow (ks i)
    rw [hsame (σ i) hne]
  have hbnd' := hbnd Ls'' (fun i ↦ (ms₁' i).pow (ks i)) (fun i ↦ (ms₂' i).pow (ks i))
    hks_alg₁ hks_alg₂ hsame''
  simp only [← FiniteMeasure.integralContinuous_def] at hbnd'
  let Ms : Fin (n + 1) → InvertibleSheaf X_h :=
    Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h
      (fun k ↦ (InvertibleSheaf.pullback φ_h).obj (Ls' (finCongr hn.symm k.succ)))
  let as : Fin (n + 1) → ℕ := Fin.cons 1 (fun k ↦ ks (finCongr hn.symm k.succ))
  have he_npow : ∀ r : Fin (n + 1),
      (Ms r).npow (as r) ≅
        (Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h
          (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
            (Ls'' (finCongr hn.symm k.succ)))) r := fun r ↦
    Fin.cases
      (motive := fun t ↦ (Ms t).npow (as t) ≅
        (Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h
          (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
            (Ls'' (finCongr hn.symm k.succ)))) t)
      (by dsimp only [Ms, as]; exact ModelMetric.tensorTrivialLeft L_B_h)
      (fun k ↦ by
        dsimp only [Ms, as]
        exact (pullbackPowIso φ_h (Ls' (finCongr hn.symm k.succ))
          (ks (finCongr hn.symm k.succ))).symm) r
  have hsnap_eq :
      snapperIntersection K (n + 1)
          (Fin.cons (α := fun _ ↦ InvertibleSheaf X_h) L_B_h (fun k ↦
            (InvertibleSheaf.pullback φ_h).obj (Ls'' (finCongr hn.symm k.succ)))) =
        (∏ k : Fin n, (ks (finCongr hn.symm k.succ) : ℤ)) *
          snapperIntersection K (n + 1) Ms := by
    rw [← snapperIntersection_congr_iso K fun r ↦ (he_npow r).symm]
    have hkrull : topologicalKrullDim X_h ≤ ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [Scheme.topologicalKrullDim_eq_varietyDim K, hn_Xh]
    rw [snapperIntersection_npow_all K hkrull Ms as, Fin.prod_univ_succ]
    simp [as]
  have hP_eq : (P : ℝ) =
      (ks i₀ : ℝ) * ∏ k : Fin n, (ks (finCongr hn.symm k.succ) : ℝ) := by
    dsimp only [P]
    rw [← (Fintype.prod_equiv (finCongr hn.symm)
        (fun k ↦ (ks (finCongr hn.symm k))) (fun i ↦ ks i) (fun _ ↦ rfl)),
      Fin.prod_univ_succ, Nat.cast_mul, Nat.cast_prod]
  have hdist_eq : ((ms₁' i₀).pow (ks i₀)).metricDist ((ms₂' i₀).pow (ks i₀)) =
      (ks i₀ : ℝ) * (ms₁ j).metricDist (ms₂ j) := by
    rw [metricDist_pow_eq]
    have hi₀_swap : σ i₀ = j := Equiv.swap_apply_left i₀ j
    have hcongr : ∀ a b : Fin (X.varietyDim K), a = b →
        (ms₁ a).metricDist (ms₂ a) = (ms₁ b).metricDist (ms₂ b) := by
      rintro a _ rfl; rfl
    exact congrArg ((ks i₀ : ℝ) * ·) (hcongr (σ i₀) j hi₀_swap)
  refine (mul_le_mul_of_nonneg_left hbnd' (inv_nonneg.mpr (Nat.cast_nonneg P))).trans_eq ?_
  rw [hsnap_eq, Int.cast_mul, Int.cast_prod, abs_mul, hdist_eq]
  simp only [Int.cast_natCast]
  have hprod_nn : 0 ≤ ∏ k : Fin n, (ks (finCongr hn.symm k.succ) : ℝ) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [abs_of_nonneg hprod_nn, hP_eq]
  have hk₀_ne : (ks i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hks_pos i₀).ne'
  have hprod_ne : (∏ k : Fin n, (ks (finCongr hn.symm k.succ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (hks_pos _).ne'
  field_simp [hk₀_ne, hprod_ne]
  dsimp only [Ms]
  ring

private lemma semipositiveModelMeasure_integralContinuous_zModel_lipschitz
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (h : C(X.BerkovichAnalytification K, ℝ)) (hh : h ∈ zModelFunctions K X)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X) :
    ∃ C : Fin (X.varietyDim K) → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
        (hms₁ : ∀ i, IsSemipositiveModelMetric K (ms₁ i))
        (hms₂ : ∀ i, IsSemipositiveModelMetric K (ms₂ i)),
        |(semipositiveModelMeasure K Ls ms₁ hms₁).integralContinuous h -
          (semipositiveModelMeasure K Ls ms₂ hms₂).integralContinuous h| ≤
          ∑ j : Fin (X.varietyDim K), C j * (ms₁ j).metricDist (ms₂ j) := by
  by_cases hdim0 : X.varietyDim K = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun ms₁ ms₂ hms₁ hms₂ ↦ ?_⟩
    have hms_eq : ms₁ = ms₂ := funext fun i ↦ Fin.elim0 (hdim0 ▸ i)
    subst hms_eq
    simp
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim0
  obtain ⟨X_h, _, _, _, φ_h, _, hn_Xh, L_B_h, hbnd⟩ :=
    IBPLipschitz.algModelMeasure_integralContinuous_zModel_lipschitz_zero hn h hh
  let C : Fin (X.varietyDim K) → ℝ := fun j ↦
    2 * |(snapperIntersection K (n + 1) (Fin.cons L_B_h
      (fun k ↦ (InvertibleSheaf.pullback φ_h).obj
        ((Ls ∘ Equiv.swap (finCongr hn.symm 0) j) (finCongr hn.symm k.succ)))) : ℝ)|
  refine ⟨C, fun j ↦ by positivity, fun ms₁ ms₂ hms₁ hms₂ ↦ ?_⟩
  have htel : ∀ m : ℕ, m ≤ X.varietyDim K →
      let mix : ∀ i, ContinuousMetric K (Ls i) := fun i ↦ if i.val < m then ms₁ i else ms₂ i
      let hmix : ∀ i, IsSemipositiveModelMetric K (mix i) := fun i ↦ by
        dsimp only [mix]; split_ifs
        · exact hms₁ i
        · exact hms₂ i
      |(semipositiveModelMeasure K Ls mix hmix).integralContinuous h -
        (semipositiveModelMeasure K Ls ms₂ hms₂).integralContinuous h| ≤
        ∑ j : Fin (X.varietyDim K),
          if j.val < m then C j * (ms₁ j).metricDist (ms₂ j) else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      rw [semipositiveModelMeasure_congr_metrics Ls _ hms₂ rfl, sub_self, abs_zero]
    | succ m ih =>
      intro hm_le
      let jm : Fin (X.varietyDim K) := ⟨m, hm_le⟩
      let mix₁ : ∀ i, ContinuousMetric K (Ls i) :=
        fun i ↦ if i.val < m + 1 then ms₁ i else ms₂ i
      let mix₀ : ∀ i, ContinuousMetric K (Ls i) :=
        fun i ↦ if i.val < m then ms₁ i else ms₂ i
      have hmix₁ : ∀ i, IsSemipositiveModelMetric K (mix₁ i) := fun i ↦ by
        dsimp only [mix₁]; split_ifs <;> [exact hms₁ i; exact hms₂ i]
      have hmix₀ : ∀ i, IsSemipositiveModelMetric K (mix₀ i) := fun i ↦ by
        dsimp only [mix₀]; split_ifs <;> [exact hms₁ i; exact hms₂ i]
      have hsame : ∀ i : Fin (X.varietyDim K), i ≠ jm → mix₁ i = mix₀ i := fun i hi ↦ by
        dsimp only [mix₁, mix₀]
        have hne : i.val ≠ m := fun heq ↦ hi (Fin.ext heq)
        have hiff : (i.val < m + 1) ↔ (i.val < m) := by omega
        by_cases h₁ : i.val < m + 1
        · simp only [h₁, ↓reduceIte, hiff.mp h₁]
        · have h₂ : ¬ i.val < m := fun hlt ↦ h₁ (hiff.mpr hlt)
          simp only [h₁, h₂, ↓reduceIte]
      have hstep := semipositiveModelMeasure_integralContinuous_zModel_lipschitz_slot
        hn hn_Xh φ_h L_B_h h hbnd Ls jm mix₁ mix₀ hmix₁ hmix₀ hsame
      have hj_eq : (mix₁ jm).metricDist (mix₀ jm) ≤ (ms₁ jm).metricDist (ms₂ jm) := by
        dsimp only [mix₁, mix₀, jm]
        simp only [Nat.lt_succ_self, lt_irrefl, ↓reduceIte, le_rfl]
      have hstep' :
          |(semipositiveModelMeasure K Ls mix₁ hmix₁).integralContinuous h -
            (semipositiveModelMeasure K Ls mix₀ hmix₀).integralContinuous h| ≤
            C jm * (ms₁ jm).metricDist (ms₂ jm) :=
        hstep.trans (mul_le_mul_of_nonneg_left hj_eq (by positivity))
      have ih' := ih (Nat.le_of_succ_le hm_le)
      have hsum_eq :
          (∑ j : Fin (X.varietyDim K), if j.val < m + 1 then C j * (ms₁ j).metricDist (ms₂ j)
            else 0) =
          (∑ j : Fin (X.varietyDim K), if j.val < m then C j * (ms₁ j).metricDist (ms₂ j)
            else 0) + C jm * (ms₁ jm).metricDist (ms₂ jm) := by
        have hsingle : C jm * (ms₁ jm).metricDist (ms₂ jm) =
            ∑ j : Fin (X.varietyDim K),
              if j = jm then C j * (ms₁ j).metricDist (ms₂ j) else 0 := by
          simp
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j = jm
        · subst hj; simp [jm]
        · have hne : j.val ≠ m := fun heq ↦ hj (Fin.ext heq)
          have hiff : (j.val < m + 1) ↔ (j.val < m) := by omega
          simp [hj, hiff]
      rw [hsum_eq]
      exact (abs_sub_le _
        ((semipositiveModelMeasure K Ls mix₀ hmix₀).integralContinuous h) _).trans
        (by linarith [hstep', ih'])
  have hfull := htel (X.varietyDim K) le_rfl
  have hmix_eq :
      (fun i : Fin (X.varietyDim K) ↦ if i.val < X.varietyDim K then ms₁ i else ms₂ i) =
      ms₁ := funext fun i ↦ by simp [i.isLt]
  have hmeas_eq := semipositiveModelMeasure_congr_metrics Ls
    (fun i ↦ by split_ifs <;> [exact hms₁ i; exact hms₂ i]) hms₁ hmix_eq
  dsimp only at hfull
  rw [hmeas_eq] at hfull
  refine hfull.trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt])

private lemma semipositiveModelMeasure_integralContinuous_model_lipschitz
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (h : C(X.BerkovichAnalytification K, ℝ)) (hh : h ∈ modelFunctions K X)
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X) :
    ∃ C : Fin (X.varietyDim K) → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ (ms₁ ms₂ : ∀ i, ContinuousMetric K (Ls i))
        (hms₁ : ∀ i, IsSemipositiveModelMetric K (ms₁ i))
        (hms₂ : ∀ i, IsSemipositiveModelMetric K (ms₂ i)),
        |(semipositiveModelMeasure K Ls ms₁ hms₁).integralContinuous h -
          (semipositiveModelMeasure K Ls ms₂ hms₂).integralContinuous h| ≤
          ∑ j : Fin (X.varietyDim K), C j * (ms₁ j).metricDist (ms₂ j) := by
  obtain ⟨m, hm_pos, hm_z⟩ := (mem_modelFunctions_iff_exists_nat_smul K).mp hh
  obtain ⟨C, hC_nn, hC_bnd⟩ :=
    semipositiveModelMeasure_integralContinuous_zModel_lipschitz (m • h) hm_z Ls
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  refine ⟨fun j ↦ C j / m, fun j ↦ div_nonneg (hC_nn j) hm_r_pos.le,
    fun ms₁ ms₂ hms₁ hms₂ ↦ ?_⟩
  have hscale : ∀ (ms : ∀ i, ContinuousMetric K (Ls i))
      (hms : ∀ i, IsSemipositiveModelMetric K (ms i)),
      (semipositiveModelMeasure K Ls ms hms).integralContinuous (m • h) =
        (m : ℝ) * (semipositiveModelMeasure K Ls ms hms).integralContinuous h := fun ms hms ↦ by
    rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def]
    simp only [nsmul_eq_mul, ContinuousMap.coe_mul, ContinuousMap.coe_natCast, Pi.mul_apply,
      Pi.natCast_apply, integral_const_mul]
  have hbnd := hC_bnd ms₁ ms₂ hms₁ hms₂
  rw [hscale ms₁ hms₁, hscale ms₂ hms₂, ← mul_sub, abs_mul,
    abs_of_pos hm_r_pos] at hbnd
  have hdiv := div_le_div_of_nonneg_right hbnd hm_r_pos.le
  rw [mul_div_cancel_left₀ _ hm_r_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ModelMeasureLipschitz

section ContinuousSemipositiveExtension

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private lemma semipositiveModelMeasure_integralContinuous_sub_tendsto_zero
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (seq₁ seq₂ : ∀ i, ℕ → ContinuousMetric K (Ls i))
    (hseq₁ : ∀ i j, IsSemipositiveModelMetric K (seq₁ i j))
    (hseq₂ : ∀ i j, IsSemipositiveModelMetric K (seq₂ i j))
    (htend₁ : ∀ i, Tendsto (fun j ↦ (seq₁ i j).metricDist (ms i)) atTop (𝓝 0))
    (htend₂ : ∀ i, Tendsto (fun j ↦ (seq₂ i j).metricDist (ms i)) atTop (𝓝 0))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    Tendsto (fun j ↦
      (semipositiveModelMeasure K Ls
          (fun i ↦ seq₁ i j) (fun i ↦ hseq₁ i j)).integralContinuous f -
      (semipositiveModelMeasure K Ls
          (fun i ↦ seq₂ i j) (fun i ↦ hseq₂ i j)).integralContinuous f)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := |(snapperIntersection K (X.varietyDim K) Ls : ℝ)| + 1
  have hM_pos : 0 < M := by positivity
  have hδ_pos : 0 < ε / (3 * M) := div_pos hε (by positivity)
  obtain ⟨h, hfh, hh⟩ := Metric.dense_iff.mp (gubler_model_function_density_proof K X)
    f (ε / (3 * M)) hδ_pos
  have hfh' : ‖f - h‖ < ε / (3 * M) := by
    simpa only [Metric.mem_ball, dist_comm, dist_eq_norm] using hfh
  obtain ⟨C, hC_nn, hC_bnd⟩ :=
    semipositiveModelMeasure_integralContinuous_model_lipschitz h hh Ls
  have hsum_tend : Tendsto (fun j ↦ ∑ r : Fin (X.varietyDim K),
      C r * ((seq₁ r j).metricDist (ms r) + (seq₂ r j).metricDist (ms r))) atTop (𝓝 0) := by
    have ht := tendsto_finset_sum_real Finset.univ (a := fun _ ↦ (0 : ℝ)) fun r _ ↦ by
      simpa only [mul_zero, add_zero] using
        (tendsto_const_nhds (x := C r)).mul ((htend₁ r).add (htend₂ r))
    simpa only [Finset.sum_const_zero] using ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_tend (ε / 3) (by positivity)
  refine ⟨N, fun j hj ↦ ?_⟩
  let ν₁ := semipositiveModelMeasure K Ls (fun i ↦ seq₁ i j) (fun i ↦ hseq₁ i j)
  let ν₂ := semipositiveModelMeasure K Ls (fun i ↦ seq₂ i j) (fun i ↦ hseq₂ i j)
  have hmass₁ : (ν₁ : Measure (X.BerkovichAnalytification K)).real Set.univ ≤ M := by
    rw [semipositiveModelMeasure_totalMass]
    exact (le_abs_self _).trans (by linarith [le_refl M])
  have hmass₂ : (ν₂ : Measure (X.BerkovichAnalytification K)).real Set.univ ≤ M := by
    rw [semipositiveModelMeasure_totalMass]
    exact (le_abs_self _).trans (by linarith [le_refl M])
  have h1 : |ν₁.integralContinuous f - ν₁.integralContinuous h| < ε / 3 := by
    refine (integralContinuous_sub_abs_le ν₁ f h).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hmass₁ (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right hfh' hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have h2 : |ν₂.integralContinuous h - ν₂.integralContinuous f| < ε / 3 := by
    rw [abs_sub_comm]
    refine (integralContinuous_sub_abs_le ν₂ f h).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hmass₂ (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right hfh' hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have h3 : |ν₁.integralContinuous h - ν₂.integralContinuous h| < ε / 3 := by
    have htri := hC_bnd (fun i ↦ seq₁ i j) (fun i ↦ seq₂ i j)
      (fun i ↦ hseq₁ i j) (fun i ↦ hseq₂ i j)
    have hle : ∑ r : Fin (X.varietyDim K), C r * (seq₁ r j).metricDist (seq₂ r j) ≤
        ∑ r : Fin (X.varietyDim K),
          C r * ((seq₁ r j).metricDist (ms r) + (seq₂ r j).metricDist (ms r)) := by
      refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hC_nn r)
      rw [ContinuousMetric.metricDist_symm (seq₂ r j) (ms r)]
      exact ContinuousMetric.metricDist_triangle (seq₁ r j) (ms r) (seq₂ r j)
    have hsum_nn : 0 ≤ ∑ r : Fin (X.varietyDim K),
        C r * ((seq₁ r j).metricDist (ms r) + (seq₂ r j).metricDist (ms r)) :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hC_nn r)
        (add_nonneg (ContinuousMetric.metricDist_nonneg _ _)
          (ContinuousMetric.metricDist_nonneg _ _))
    have hN' := hN j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hN'
    exact (htri.trans hle).trans_lt hN'
  have htri_all : |ν₁.integralContinuous f - ν₂.integralContinuous f| ≤
      |ν₁.integralContinuous f - ν₁.integralContinuous h| +
      |ν₁.integralContinuous h - ν₂.integralContinuous h| +
      |ν₂.integralContinuous h - ν₂.integralContinuous f| := by
    have h12 := abs_add_le (ν₁.integralContinuous f - ν₁.integralContinuous h)
      ((ν₁.integralContinuous h - ν₂.integralContinuous h) +
        (ν₂.integralContinuous h - ν₂.integralContinuous f))
    have h23 := abs_add_le (ν₁.integralContinuous h - ν₂.integralContinuous h)
      (ν₂.integralContinuous h - ν₂.integralContinuous f)
    calc |ν₁.integralContinuous f - ν₂.integralContinuous f|
        = |(ν₁.integralContinuous f - ν₁.integralContinuous h) +
            ((ν₁.integralContinuous h - ν₂.integralContinuous h) +
              (ν₂.integralContinuous h - ν₂.integralContinuous f))| := by ring_nf
      _ ≤ |ν₁.integralContinuous f - ν₁.integralContinuous h| +
            |(ν₁.integralContinuous h - ν₂.integralContinuous h) +
              (ν₂.integralContinuous h - ν₂.integralContinuous f)| := h12
      _ ≤ _ := by linarith [h23]
  rw [Real.dist_eq, sub_zero]
  exact htri_all.trans_lt (by linarith)

private lemma semipositiveModelMeasure_integralContinuous_cauchy
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
    (hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j))
    (htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    CauchySeq (fun j ↦
      (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
        f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℝ := |(snapperIntersection K (X.varietyDim K) Ls : ℝ)| + 1
  have hM_pos : 0 < M := by positivity
  have hδ_pos : 0 < ε / (3 * M) := div_pos hε (by positivity)
  obtain ⟨h, hfh, hh⟩ := Metric.dense_iff.mp (gubler_model_function_density_proof K X)
    f (ε / (3 * M)) hδ_pos
  have hfh' : ‖f - h‖ < ε / (3 * M) := by
    simpa only [Metric.mem_ball, dist_comm, dist_eq_norm] using hfh
  obtain ⟨C, hC_nn, hC_bnd⟩ :=
    semipositiveModelMeasure_integralContinuous_model_lipschitz h hh Ls
  have hsum_tend : Tendsto (fun j ↦ ∑ r : Fin (X.varietyDim K),
      C r * (seq r j).metricDist (ms r)) atTop (𝓝 0) := by
    have ht := tendsto_finset_sum_real Finset.univ (a := fun _ ↦ (0 : ℝ)) fun r _ ↦ by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C r)).mul (htend r)
    simpa only [Finset.sum_const_zero] using ht
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum_tend (ε / 6) (by positivity)
  refine ⟨N, fun m hm k hk ↦ ?_⟩
  let νm := semipositiveModelMeasure K Ls (fun i ↦ seq i m) (fun i ↦ hseq i m)
  let νk := semipositiveModelMeasure K Ls (fun i ↦ seq i k) (fun i ↦ hseq i k)
  have hmass_m : (νm : Measure (X.BerkovichAnalytification K)).real Set.univ ≤ M := by
    rw [semipositiveModelMeasure_totalMass]
    exact (le_abs_self _).trans (by linarith [le_refl M])
  have hmass_k : (νk : Measure (X.BerkovichAnalytification K)).real Set.univ ≤ M := by
    rw [semipositiveModelMeasure_totalMass]
    exact (le_abs_self _).trans (by linarith [le_refl M])
  have h1 : |νm.integralContinuous f - νm.integralContinuous h| < ε / 3 := by
    refine (integralContinuous_sub_abs_le νm f h).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hmass_m (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right hfh' hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have h2 : |νk.integralContinuous h - νk.integralContinuous f| < ε / 3 := by
    rw [abs_sub_comm]
    refine (integralContinuous_sub_abs_le νk f h).trans_lt ?_
    refine (mul_le_mul_of_nonneg_left hmass_k (norm_nonneg _)).trans_lt ?_
    exact (mul_lt_mul_of_pos_right hfh' hM_pos).trans_eq (by field_simp [hM_pos.ne'])
  have hsum_nn : ∀ n, 0 ≤ ∑ r : Fin (X.varietyDim K), C r * (seq r n).metricDist (ms r) :=
    fun n ↦ Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hC_nn r) (ContinuousMetric.metricDist_nonneg _ _)
  have hNm := hN m hm
  have hNk := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsum_nn m)] at hNm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsum_nn k)] at hNk
  have h3 : |νm.integralContinuous h - νk.integralContinuous h| < ε / 3 := by
    have htri :=
      hC_bnd (fun i ↦ seq i m) (fun i ↦ seq i k) (fun i ↦ hseq i m) (fun i ↦ hseq i k)
    have hle : ∑ r : Fin (X.varietyDim K), C r * (seq r m).metricDist (seq r k) ≤
        (∑ r : Fin (X.varietyDim K), C r * (seq r m).metricDist (ms r)) +
        (∑ r : Fin (X.varietyDim K), C r * (seq r k).metricDist (ms r)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hC_nn r)
      rw [ContinuousMetric.metricDist_symm (seq r k) (ms r)]
      exact ContinuousMetric.metricDist_triangle (seq r m) (ms r) (seq r k)
    exact (htri.trans hle).trans_lt (by linarith)
  have htri_all : |νm.integralContinuous f - νk.integralContinuous f| ≤
      |νm.integralContinuous f - νm.integralContinuous h| +
      |νm.integralContinuous h - νk.integralContinuous h| +
      |νk.integralContinuous h - νk.integralContinuous f| := by
    have h12 := abs_add_le (νm.integralContinuous f - νm.integralContinuous h)
      ((νm.integralContinuous h - νk.integralContinuous h) +
        (νk.integralContinuous h - νk.integralContinuous f))
    have h23 := abs_add_le (νm.integralContinuous h - νk.integralContinuous h)
      (νk.integralContinuous h - νk.integralContinuous f)
    calc |νm.integralContinuous f - νk.integralContinuous f|
        = |(νm.integralContinuous f - νm.integralContinuous h) +
            ((νm.integralContinuous h - νk.integralContinuous h) +
              (νk.integralContinuous h - νk.integralContinuous f))| := by ring_nf
      _ ≤ |νm.integralContinuous f - νm.integralContinuous h| +
            |(νm.integralContinuous h - νk.integralContinuous h) +
              (νk.integralContinuous h - νk.integralContinuous f)| := h12
      _ ≤ _ := by linarith [h23]
  rw [Real.dist_eq]
  exact htri_all.trans_lt (by linarith)

private lemma exists_semipositiveModelMeasure_integralContinuous_limit
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    ∃ l : ℝ, ∀ (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
      (hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j)),
      (∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0)) →
      Tendsto (fun j ↦
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
          f)
        atTop (𝓝 l) := by
  have hex : ∀ i : Fin (X.varietyDim K), ∃ seq : ℕ → ContinuousMetric K (Ls i),
      (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
      Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
  let seq₀ : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
  have hseq₀ : ∀ i j, IsSemipositiveModelMetric K (seq₀ i j) :=
    fun i j ↦ (hex i).choose_spec.1 j
  have htend₀ : ∀ i, Tendsto (fun j ↦ (seq₀ i j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (hex i).choose_spec.2
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (semipositiveModelMeasure_integralContinuous_cauchy Ls ms seq₀ hseq₀ htend₀ f)
  refine ⟨l, fun seq hseq htend ↦ ?_⟩
  have hsub := semipositiveModelMeasure_integralContinuous_sub_tendsto_zero
    Ls ms seq seq₀ hseq hseq₀ htend htend₀ f
  have hadd := hsub.add hl
  simpa only [sub_add_cancel, zero_add] using hadd

private noncomputable def chambertLoirFunctional
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    C(X.BerkovichAnalytification K, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (exists_semipositiveModelMeasure_integralContinuous_limit Ls ms hms f).choose
  map_add' f g := by
    have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
        (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
        Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
    let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
    have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) :=
      fun i j ↦ (hex i).choose_spec.1 j
    have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (hex i).choose_spec.2
    have hfg := (exists_semipositiveModelMeasure_integralContinuous_limit
      Ls ms hms (f + g)).choose_spec seq hseq htend
    have hf := (exists_semipositiveModelMeasure_integralContinuous_limit
      Ls ms hms f).choose_spec seq hseq htend
    have hg := (exists_semipositiveModelMeasure_integralContinuous_limit
      Ls ms hms g).choose_spec seq hseq htend
    have heq : ∀ j,
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
          (f + g) =
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
          f +
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
          g := fun j ↦ by
      rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def,
        FiniteMeasure.integralContinuous_def]
      have hf_int : Integrable f (semipositiveModelMeasure K Ls
          (fun i ↦ seq i j) (fun i ↦ hseq i j) : Measure (X.BerkovichAnalytification K)) :=
        f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg_int : Integrable g (semipositiveModelMeasure K Ls
          (fun i ↦ seq i j) (fun i ↦ hseq i j) : Measure (X.BerkovichAnalytification K)) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      exact integral_add hf_int hg_int
    exact tendsto_nhds_unique (hfg.congr heq) (hf.add hg)
  map_smul' c f := by
    have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
        (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
        Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
    let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
    have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) :=
      fun i j ↦ (hex i).choose_spec.1 j
    have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (hex i).choose_spec.2
    have hcf := (exists_semipositiveModelMeasure_integralContinuous_limit
      Ls ms hms (c • f)).choose_spec seq hseq htend
    have hf := (exists_semipositiveModelMeasure_integralContinuous_limit
      Ls ms hms f).choose_spec seq hseq htend
    have heq : ∀ j,
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
          (c • f) =
        c * (semipositiveModelMeasure K Ls (fun i ↦ seq i j)
          (fun i ↦ hseq i j)).integralContinuous f := fun j ↦ by
      rw [FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def]
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact tendsto_nhds_unique (hcf.congr heq) ((tendsto_const_nhds (x := c)).mul hf)

private lemma chambertLoirFunctional_tendsto
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
    (hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j))
    (htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    Tendsto (fun j ↦
      (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous f)
      atTop (𝓝 (chambertLoirFunctional Ls ms hms f)) :=
  (exists_semipositiveModelMeasure_integralContinuous_limit Ls ms hms f).choose_spec seq hseq htend

private lemma chambertLoirFunctional_nonneg
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) (hf : 0 ≤ f) :
    0 ≤ chambertLoirFunctional Ls ms hms f := by
  have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
      (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
      Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
  let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
  have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) := fun i j ↦ (hex i).choose_spec.1 j
  have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
    fun i ↦ (hex i).choose_spec.2
  have hlim := chambertLoirFunctional_tendsto Ls ms hms seq hseq htend f
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun j ↦ by
    rw [FiniteMeasure.integralContinuous_def]
    exact integral_nonneg fun x ↦ hf x)

private lemma exists_chambertLoirMeasure
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    ∃ μ : FiniteMeasure (X.BerkovichAnalytification K),
      (μ : Measure (X.BerkovichAnalytification K)).Regular ∧
      ∀ f : C(X.BerkovichAnalytification K, ℝ),
        μ.integralContinuous f = chambertLoirFunctional Ls ms hms f := by
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  obtain ⟨μ₀, hreg, hint⟩ := LinearMap.exists_regular_integral_eq
    (chambertLoirFunctional Ls ms hms) (chambertLoirFunctional_nonneg Ls ms hms)
  let hfin : IsFiniteMeasure μ₀ := ⟨isCompact_univ.measure_lt_top⟩
  refine ⟨⟨μ₀, hfin⟩, hreg, fun f ↦ ?_⟩
  change ∫ x, f x ∂μ₀ = _
  exact hint f

private noncomputable def chambertLoirMeasure
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  (exists_chambertLoirMeasure Ls ms hms).choose

private lemma chambertLoirMeasure_regular
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    (chambertLoirMeasure Ls ms hms : Measure (X.BerkovichAnalytification K)).Regular :=
  (exists_chambertLoirMeasure Ls ms hms).choose_spec.1

private lemma chambertLoirMeasure_integralContinuous
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    (chambertLoirMeasure Ls ms hms).integralContinuous f =
      chambertLoirFunctional Ls ms hms f :=
  (exists_chambertLoirMeasure Ls ms hms).choose_spec.2 f

private lemma chambertLoirMeasure_tendsto
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i))
    (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
    (hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j))
    (htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0))
    (f : C(X.BerkovichAnalytification K, ℝ)) :
    Tendsto (fun j ↦
      (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous f)
      atTop (𝓝 ((chambertLoirMeasure Ls ms hms).integralContinuous f)) := by
  rw [chambertLoirMeasure_integralContinuous]
  exact chambertLoirFunctional_tendsto Ls ms hms seq hseq htend f

omit [NontriviallyNormedField K] [IsUltrametricDist K] in
private lemma testAgainstNN_coe_eq_integralContinuous {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α]
    (ν : FiniteMeasure α) (f : BoundedContinuousFunction α ℝ≥0) :
    ((ν.testAgainstNN f : ℝ≥0) : ℝ) =
      ν.integralContinuous
        ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩ := by
  let fℝ : C(α, ℝ) := ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
  have h_nn : (0 : α → ℝ) ≤ᵐ[(ν : Measure α)] fℝ :=
    Filter.Eventually.of_forall fun x ↦ NNReal.coe_nonneg (f x)
  rw [FiniteMeasure.integralContinuous_def,
    integral_eq_lintegral_of_nonneg_ae h_nn fℝ.continuous.aestronglyMeasurable]
  have heq : (∫⁻ x, ENNReal.ofReal (fℝ x) ∂(ν : Measure α)) =
      ((ν.testAgainstNN f : ℝ≥0) : ℝ≥0∞) := by
    rw [FiniteMeasure.testAgainstNN_coe_eq]
    refine lintegral_congr fun x ↦ ?_
    exact ENNReal.ofReal_coe_nnreal
  rw [heq, ENNReal.coe_toReal]

omit [IsUltrametricDist K] in
private lemma chambertLoirMeasure_eq_of_integralContinuous_eq
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsSeparated (X ↘ Spec (.of K))]
    [CompactSpace (X.BerkovichAnalytification K)]
    (μ₁ μ₂ : FiniteMeasure (X.BerkovichAnalytification K))
    (hreg₁ : (μ₁ : Measure (X.BerkovichAnalytification K)).Regular)
    (hreg₂ : (μ₂ : Measure (X.BerkovichAnalytification K)).Regular)
    (hint : ∀ f : C(X.BerkovichAnalytification K, ℝ),
      μ₁.integralContinuous f = μ₂.integralContinuous f) :
    μ₁ = μ₂ := by
  let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
  let _ : (μ₁ : Measure (X.BerkovichAnalytification K)).Regular := hreg₁
  let _ : (μ₂ : Measure (X.BerkovichAnalytification K)).Regular := hreg₂
  apply Subtype.ext
  refine measure_eq_of_testAgainstNN_eq
    (μ := (μ₁ : Measure (X.BerkovichAnalytification K)))
    (ν := (μ₂ : Measure (X.BerkovichAnalytification K))) fun f ↦ ?_
  have hnn : μ₁.testAgainstNN f = μ₂.testAgainstNN f := NNReal.coe_injective <| by
    rw [testAgainstNN_coe_eq_integralContinuous, testAgainstNN_coe_eq_integralContinuous]
    exact hint _
  rw [← FiniteMeasure.testAgainstNN_coe_eq, ← FiniteMeasure.testAgainstNN_coe_eq, hnn]

private lemma chambertLoirMeasure_eq_semipositiveModelMeasure
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
    (ms : ∀ i, ContinuousMetric K (Ls i))
    (hms_model : ∀ i, IsSemipositiveModelMetric K (ms i))
    (hms : ∀ i, IsContinuousSemipositive K (ms i)) :
    chambertLoirMeasure Ls ms hms = semipositiveModelMeasure K Ls ms hms_model := by
  refine chambertLoirMeasure_eq_of_integralContinuous_eq _ _
    (chambertLoirMeasure_regular Ls ms hms) (semipositiveModelMeasure_regular Ls ms hms_model)
    fun f ↦ ?_
  have hlim := chambertLoirMeasure_tendsto Ls ms hms (fun i _ ↦ ms i) (fun i _ ↦ hms_model i)
    (fun i ↦ by simp only [ContinuousMetric.metricDist_self]; exact tendsto_const_nhds) f
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end ContinuousSemipositiveExtension

section ChambertLoirAxioms

private lemma isContinuousSemipositive_metricDist_add_const
    {K : Type u} [NontriviallyNormedField K]
    {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [CompactSpace (X.BerkovichAnalytification K)]
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) (c₁ c₂ : ℝ) :
    ((m₁.twist (ContinuousMap.const _ c₁)).metricDist
        (m₂.twist (ContinuousMap.const _ c₂))) ≤
      m₁.metricDist m₂ + |c₂ - c₁| := by
  rw [ContinuousMetric.metricDist_def]
  refine Real.iSup_le (fun p ↦ ?_)
    (add_nonneg (ContinuousMetric.metricDist_nonneg _ _) (abs_nonneg _))
  have hrel : (m₁.twist (ContinuousMap.const _ c₁)).relPotential
      (m₂.twist (ContinuousMap.const _ c₂)) p = m₁.relPotential m₂ p + (c₂ - c₁) := by
    rw [← ContinuousMetric.relPotential_add_relPotential (m₁.twist _) m₁ (m₂.twist _),
      ContinuousMetric.relPotential_symm m₁ (m₁.twist _), ContinuousMetric.relPotential_twist,
      ← ContinuousMetric.relPotential_add_relPotential m₁ m₂ (m₂.twist _),
      ContinuousMetric.relPotential_twist]
    simp only [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.const_apply]
    ring
  rw [hrel]
  exact (abs_add_le _ _).trans
    (add_le_add (ContinuousMetric.abs_relPotential_le_metricDist m₁ m₂ p) le_rfl)

/-- The canonical Chambert–Loir measure family on an integral proper `K`-variety `X`. -/
noncomputable def chambertLoirFamily (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    ChambertLoirFamily K X (X.varietyDim K) := fun Ls ms ↦ by
  classical
  exact if h : ∀ i, IsContinuousSemipositive K (ms i) then chambertLoirMeasure Ls ms h else 0

private lemma chambertLoirFamily_apply_pos {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
    (h : ∀ i, IsContinuousSemipositive K (ms i)) :
    chambertLoirFamily K X Ls ms = chambertLoirMeasure Ls ms h := by
  classical
  change (if h' : ∀ i, IsContinuousSemipositive K (ms i) then
      chambertLoirMeasure Ls ms h' else 0) =
    chambertLoirMeasure Ls ms h
  rw [dite_eq_left_of_eq_true (eq_true h)]

private lemma chambertLoirFamily_apply_neg {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X : Scheme.{u}} [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)]
    (Ls : Fin (X.varietyDim K) → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
    (h : ¬ ∀ i, IsContinuousSemipositive K (ms i)) :
    chambertLoirFamily K X Ls ms = 0 := by
  classical
  change (if h' : ∀ i, IsContinuousSemipositive K (ms i) then
      chambertLoirMeasure Ls ms h' else 0) = 0
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- Verification of all eight axioms of `IsChambertLoirMeasureFamily` for `chambertLoirFamily`. -/
theorem isChambertLoirMeasureFamily_chambertLoirFamily
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [Scheme.Over X (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    IsChambertLoirMeasureFamily K (X.varietyDim K) (chambertLoirFamily K X) := by
  rw [isChambertLoirMeasureFamily_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Axiom 1: permutation invariance
    intro σ Ls ms
    by_cases h : ∀ i, IsContinuousSemipositive K (ms i)
    · have hσ : ∀ i, IsContinuousSemipositive K (ms (σ i)) := fun i ↦ h (σ i)
      rw [chambertLoirFamily_apply_pos (Ls ∘ σ) (fun i ↦ ms (σ i)) hσ,
        chambertLoirFamily_apply_pos Ls ms h]
      refine chambertLoirMeasure_eq_of_integralContinuous_eq _ _
        (chambertLoirMeasure_regular _ _ hσ) (chambertLoirMeasure_regular _ _ h) fun f ↦ ?_
      have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
          (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
          Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
        fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (h i)
      let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
      have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) :=
        fun i j ↦ (hex i).choose_spec.1 j
      have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
        fun i ↦ (hex i).choose_spec.2
      have hlim₁ := chambertLoirMeasure_tendsto (Ls ∘ σ) (fun i ↦ ms (σ i)) hσ
        (fun i j ↦ seq (σ i) j) (fun i j ↦ hseq (σ i) j) (fun i ↦ htend (σ i)) f
      have hlim₂ := chambertLoirMeasure_tendsto Ls ms h seq hseq htend f
      have heq : ∀ j,
          (semipositiveModelMeasure K (Ls ∘ σ) (fun i ↦ seq (σ i) j)
            (fun i ↦ hseq (σ i) j)).integralContinuous f =
          (semipositiveModelMeasure K Ls (fun i ↦ seq i j)
            (fun i ↦ hseq i j)).integralContinuous f := fun j ↦ by
        rw [semipositiveModelMeasure_perm σ Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)]
      exact tendsto_nhds_unique (hlim₁.congr heq) hlim₂
    · have hσ : ¬ ∀ i, IsContinuousSemipositive K (ms (σ i)) := fun h' ↦ h fun i ↦ by
        have hi := h' (σ.symm i)
        rwa [Equiv.apply_symm_apply] at hi
      rw [chambertLoirFamily_apply_neg (Ls ∘ σ) (fun i ↦ ms (σ i)) hσ,
        chambertLoirFamily_apply_neg Ls ms h]
  · -- Axiom 2: isomorphism invariance
    intro Ls Ls' e ms
    by_cases h : ∀ i, IsContinuousSemipositive K (ms i)
    · have he : ∀ i, IsContinuousSemipositive K ((ms i).ofIso (e i)) :=
        fun i ↦ (h i).ofIso (e i)
      rw [chambertLoirFamily_apply_pos _ _ he, chambertLoirFamily_apply_pos _ _ h]
      refine chambertLoirMeasure_eq_of_integralContinuous_eq _ _
        (chambertLoirMeasure_regular _ _ he) (chambertLoirMeasure_regular _ _ h) fun f ↦ ?_
      have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
          (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
          Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
        fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (h i)
      let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
      have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) :=
        fun i j ↦ (hex i).choose_spec.1 j
      have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
        fun i ↦ (hex i).choose_spec.2
      have htend' : ∀ i, Tendsto (fun j ↦ ((seq i j).ofIso (e i)).metricDist
          ((ms i).ofIso (e i))) atTop (𝓝 0) := fun i ↦ by
        refine (htend i).congr fun j ↦ ?_
        rw [ContinuousMetric.metricDist_def, ContinuousMetric.metricDist_def]
        refine congrArg iSup (funext fun p ↦ ?_)
        obtain ⟨U, t, hpU⟩ := Scheme.Modules.exists_mem_trivialization (Ls' i).obj p.point
        let s₂ := Scheme.Modules.trivializationGenerator (Ls' i).obj t
        have hs₂ : p.point ∈ (Ls' i).obj.nonvanishingLocus s₂ := by
          rw [Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact hpU
        have hs₁ : p.point ∈ (Ls i).obj.nonvanishingLocus ((e i).inv.hom.app U s₂) := by
          let e' : (Ls' i).obj ≅ (Ls i).obj :=
            ⟨(e i).inv.hom, (e i).hom.hom,
              congrArg (fun f ↦ f.hom) (e i).inv_hom_id,
              congrArg (fun f ↦ f.hom) (e i).hom_inv_id⟩
          change p.point ∈ (Ls i).obj.nonvanishingLocus (e'.hom.app U s₂)
          rwa [Scheme.Modules.nonvanishingLocus_hom_app e' s₂]
        rw [ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus
            ((seq i j).ofIso (e i)) ((ms i).ofIso (e i)) hs₂,
          ContinuousMetric.ofIso_norm, ContinuousMetric.ofIso_norm,
          ← ContinuousMetric.relPotential_apply_of_mem_nonvanishingLocus (seq i j) (ms i) hs₁]
      have hlim₁ := chambertLoirMeasure_tendsto Ls' (fun i ↦ (ms i).ofIso (e i)) he
        (fun i j ↦ (seq i j).ofIso (e i)) (fun i j ↦ (hseq i j).ofIso (e i)) htend' f
      have hlim₂ := chambertLoirMeasure_tendsto Ls ms h seq hseq htend f
      have heq : ∀ j,
          (semipositiveModelMeasure K Ls' (fun i ↦ (seq i j).ofIso (e i))
            (fun i ↦ (hseq i j).ofIso (e i))).integralContinuous f =
          (semipositiveModelMeasure K Ls (fun i ↦ seq i j)
            (fun i ↦ hseq i j)).integralContinuous f := fun j ↦ by
        rw [semipositiveModelMeasure_congr_iso Ls Ls' e (fun i ↦ seq i j) (fun i ↦ hseq i j)]
      exact tendsto_nhds_unique (hlim₁.congr heq) hlim₂
    · have he : ¬ ∀ i, IsContinuousSemipositive K ((ms i).ofIso (e i)) :=
        fun h' ↦ h fun i ↦ by
          have h1 := (h' i).ofIso (e i).symm
          rwa [ContinuousMetric.ofIso_ofIso, Iso.self_symm_id,
            ContinuousMetric.ofIso_refl] at h1
      rw [chambertLoirFamily_apply_neg _ _ he, chambertLoirFamily_apply_neg _ _ h]
  · -- Axiom 3: tensor-product coordinate additivity
    intro Ls ms i L' L'' m' m'' hms hm' hm''
    have hupd_sp : ∀ {A : InvertibleSheaf X} {mA : ContinuousMetric K A},
        IsContinuousSemipositive K mA →
        ∀ k, IsContinuousSemipositive K (updateMetric ms i mA k) := fun {A mA} hmA k ↦ by
      by_cases hk : k = i
      · exact pred_heq_metric (hk.symm ▸ Function.update_self i A Ls)
          ((updateMetric_apply_heq_ex ms i mA k).1 hk) hmA
      · exact pred_heq_metric (Function.update_of_ne hk A Ls)
          ((updateMetric_apply_heq_ex ms i mA k).2 hk) (hms k)
    have htp := hupd_sp (isContinuousSemipositive_tensorProduct hm' hm'')
    have hl := hupd_sp hm'
    have hr := hupd_sp hm''
    rw [chambertLoirFamily_apply_pos _ _ htp, chambertLoirFamily_apply_pos _ _ hl,
      chambertLoirFamily_apply_pos _ _ hr]
    let _ : T2Space (X.BerkovichAnalytification K) := t2Space_berkovichAnalytification
    have hreg_add : ((chambertLoirMeasure (Function.update Ls i L')
        (updateMetric ms i m') hl + chambertLoirMeasure (Function.update Ls i L'')
        (updateMetric ms i m'') hr : FiniteMeasure (X.BerkovichAnalytification K)) :
        Measure (X.BerkovichAnalytification K)).Regular := by
      let μ₁ := (chambertLoirMeasure (Function.update Ls i L')
        (updateMetric ms i m') hl : Measure (X.BerkovichAnalytification K))
      let μ₂ := (chambertLoirMeasure (Function.update Ls i L'')
        (updateMetric ms i m'') hr : Measure (X.BerkovichAnalytification K))
      have _ := chambertLoirMeasure_regular (Function.update Ls i L') (updateMetric ms i m') hl
      have _ := chambertLoirMeasure_regular (Function.update Ls i L'') (updateMetric ms i m'') hr
      have _ : μ₁.InnerRegular :=
        ⟨fun _ hs _ hr ↦ hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ₁ _) hr⟩
      have _ : μ₂.InnerRegular :=
        ⟨fun _ hs _ hr ↦ hs.exists_lt_isCompact_of_ne_top (measure_ne_top μ₂ _) hr⟩
      have hIR : (μ₁ + μ₂).InnerRegular := inferInstance
      have hOR : (μ₁ + μ₂).OuterRegular := by
        refine ⟨fun A _ r hr ↦ ?_⟩
        by_cases htop : r = ∞
        · exact ⟨Set.univ, Set.subset_univ A, isOpen_univ,
            htop ▸ measure_lt_top (μ₁ + μ₂) Set.univ⟩
        have hε : r - (μ₁ A + μ₂ A) ≠ 0 := (tsub_pos_of_lt hr).ne'
        have hhalf : (r - (μ₁ A + μ₂ A)) / 2 ≠ 0 :=
          ENNReal.half_pos hε |>.ne'
        obtain ⟨U₁, hAU₁, hU₁_open, hU₁_lt⟩ :=
          Set.exists_isOpen_lt_add A (measure_ne_top μ₁ A) hhalf
        obtain ⟨U₂, hAU₂, hU₂_open, hU₂_lt⟩ :=
          Set.exists_isOpen_lt_add A (measure_ne_top μ₂ A) hhalf
        refine ⟨U₁ ∩ U₂, Set.subset_inter hAU₁ hAU₂, hU₁_open.inter hU₂_open, ?_⟩
        have hle : (μ₁ + μ₂) (U₁ ∩ U₂) ≤ μ₁ U₁ + μ₂ U₂ :=
          add_le_add (measure_mono Set.inter_subset_left) (measure_mono Set.inter_subset_right)
        refine hle.trans_lt ((ENNReal.add_lt_add hU₁_lt hU₂_lt).trans_le ?_)
        let d := r - (μ₁ A + μ₂ A)
        calc (μ₁ A + d / 2) + (μ₂ A + d / 2)
            = (μ₁ A + μ₂ A) + (d / 2 + d / 2) := by ring
          _ = (μ₁ A + μ₂ A) + d := by rw [ENNReal.add_halves]
          _ ≤ r := (add_tsub_cancel_of_le hr.le).le
      exact {
        toOuterRegular := hOR
        innerRegular := fun U hU r hr ↦ hIR.innerRegular hU.measurableSet r hr }
    refine chambertLoirMeasure_eq_of_integralContinuous_eq _ _
      (chambertLoirMeasure_regular _ _ htp) hreg_add fun f ↦ ?_
    have hex : ∀ k, ∃ seq : ℕ → ContinuousMetric K (Ls k),
        (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
        Tendsto (fun j ↦ (seq j).metricDist (ms k)) atTop (𝓝 0) :=
      fun k ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms k)).mp (hms k)
    let seq : ∀ k, ℕ → ContinuousMetric K (Ls k) := fun k ↦ (hex k).choose
    have hseq : ∀ k j, IsSemipositiveModelMetric K (seq k j) :=
      fun k j ↦ (hex k).choose_spec.1 j
    have htend : ∀ k, Tendsto (fun j ↦ (seq k j).metricDist (ms k)) atTop (𝓝 0) :=
      fun k ↦ (hex k).choose_spec.2
    obtain ⟨seq', hseq', htend'⟩ :=
      (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := m')).mp hm'
    obtain ⟨seq'', hseq'', htend''⟩ :=
      (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := m'')).mp hm''
    have hupd_model : ∀ {A : InvertibleSheaf X} {sA : ℕ → ContinuousMetric K A},
        (∀ j, IsSemipositiveModelMetric K (sA j)) →
        ∀ k j, IsSemipositiveModelMetric K (updateMetric (fun r ↦ seq r j) i (sA j) k) :=
      fun {A sA} hsA k j ↦ by
        by_cases hk : k = i
        · exact pred_heq_metric (hk.symm ▸ Function.update_self i A Ls)
            ((updateMetric_apply_heq_ex (fun r ↦ seq r j) i (sA j) k).1 hk) (hsA j)
        · exact pred_heq_metric (Function.update_of_ne hk A Ls)
            ((updateMetric_apply_heq_ex (fun r ↦ seq r j) i (sA j) k).2 hk) (hseq k j)
    have hupd_tend : ∀ {A : InvertibleSheaf X} {mA : ContinuousMetric K A}
        {sA : ℕ → ContinuousMetric K A},
        Tendsto (fun j ↦ (sA j).metricDist mA) atTop (𝓝 0) →
        ∀ k, Tendsto (fun j ↦ (updateMetric (fun r ↦ seq r j) i (sA j) k).metricDist
          (updateMetric ms i mA k)) atTop (𝓝 0) := fun {A mA sA} htA k ↦ by
      by_cases hk : k = i
      · subst hk
        refine htA.congr fun j ↦ ?_
        have h1 : ∀ {B C : InvertibleSheaf X} (hBC : B = C)
            (m₁ m₂ : ContinuousMetric K C) (n₁ n₂ : ContinuousMetric K B),
            HEq n₁ m₁ → HEq n₂ m₂ → n₁.metricDist n₂ = m₁.metricDist m₂ := by
          rintro B _ rfl m₁ m₂ n₁ n₂ hn₁ hn₂
          rw [eq_of_heq hn₁, eq_of_heq hn₂]
        exact (h1 (Function.update_self k A Ls) _ _ _ _
          ((updateMetric_apply_heq_ex (fun r ↦ seq r j) k (sA j) k).1 rfl)
          ((updateMetric_apply_heq_ex ms k mA k).1 rfl)).symm
      · refine (htend k).congr fun j ↦ ?_
        have h1 : ∀ {B C : InvertibleSheaf X} (hBC : B = C)
            (m₁ m₂ : ContinuousMetric K C) (n₁ n₂ : ContinuousMetric K B),
            HEq n₁ m₁ → HEq n₂ m₂ → n₁.metricDist n₂ = m₁.metricDist m₂ := by
          rintro B _ rfl m₁ m₂ n₁ n₂ hn₁ hn₂
          rw [eq_of_heq hn₁, eq_of_heq hn₂]
        exact (h1 (Function.update_of_ne hk A Ls) _ _ _ _
          ((updateMetric_apply_heq_ex (fun r ↦ seq r j) i (sA j) k).2 hk)
          ((updateMetric_apply_heq_ex ms i mA k).2 hk)).symm
    have htend_tp : Tendsto (fun j ↦ ((seq' j).tensorProduct (seq'' j)).metricDist
        (m'.tensorProduct m'')) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ContinuousMetric.metricDist_nonneg _ _)
        (fun j ↦ metricDist_tensorProduct_le (seq' j) m' (seq'' j) m'') ?_
      simpa only [add_zero] using htend'.add htend''
    have hlim_tp := chambertLoirMeasure_tendsto (Function.update Ls i (L'.tensorProduct L''))
      (updateMetric ms i (m'.tensorProduct m'')) htp
      (fun k j ↦ updateMetric (fun r ↦ seq r j) i ((seq' j).tensorProduct (seq'' j)) k)
      (hupd_model (fun j ↦ (hseq' j).tensorProduct (hseq'' j))) (hupd_tend htend_tp) f
    have hlim_l := chambertLoirMeasure_tendsto (Function.update Ls i L')
      (updateMetric ms i m') hl
      (fun k j ↦ updateMetric (fun r ↦ seq r j) i (seq' j) k)
      (hupd_model hseq') (hupd_tend htend') f
    have hlim_r := chambertLoirMeasure_tendsto (Function.update Ls i L'')
      (updateMetric ms i m'') hr
      (fun k j ↦ updateMetric (fun r ↦ seq r j) i (seq'' j) k)
      (hupd_model hseq'') (hupd_tend htend'') f
    have heq_add : ∀ j,
        (semipositiveModelMeasure K (Function.update Ls i (L'.tensorProduct L''))
          (fun k ↦ updateMetric (fun r ↦ seq r j) i ((seq' j).tensorProduct (seq'' j)) k)
          (fun k ↦ hupd_model (fun j ↦ (hseq' j).tensorProduct (hseq'' j))
            k j)).integralContinuous f =
        (semipositiveModelMeasure K (Function.update Ls i L')
          (fun k ↦ updateMetric (fun r ↦ seq r j) i (seq' j) k)
          (fun k ↦ hupd_model hseq' k j)).integralContinuous f +
        (semipositiveModelMeasure K (Function.update Ls i L'')
          (fun k ↦ updateMetric (fun r ↦ seq r j) i (seq'' j) k)
          (fun k ↦ hupd_model hseq'' k j)).integralContinuous f := fun j ↦ by
      let ν₁ := semipositiveModelMeasure K (Function.update Ls i L')
        (fun k ↦ updateMetric (fun r ↦ seq r j) i (seq' j) k) (fun k ↦ hupd_model hseq' k j)
      let ν₂ := semipositiveModelMeasure K (Function.update Ls i L'')
        (fun k ↦ updateMetric (fun r ↦ seq r j) i (seq'' j) k) (fun k ↦ hupd_model hseq'' k j)
      have hmeas' :
          semipositiveModelMeasure K (Function.update Ls i (L'.tensorProduct L''))
            (fun k ↦ updateMetric (fun r ↦ seq r j) i ((seq' j).tensorProduct (seq'' j)) k)
            (fun k ↦ hupd_model (fun j ↦ (hseq' j).tensorProduct (hseq'' j)) k j) =
          ν₁ + ν₂ := by
        have hmeas := semipositiveModelMeasure_update_tensorProduct Ls (fun r ↦ seq r j)
          (fun r ↦ hseq r j) i (seq' j) (seq'' j) (hseq' j) (hseq'' j)
        convert hmeas
      rw [hmeas', FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def,
        FiniteMeasure.integralContinuous_def]
      exact integral_add_measure
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hlim_sum := tendsto_nhds_unique (hlim_tp.congr heq_add) (hlim_l.add hlim_r)
    rw [hlim_sum, FiniteMeasure.integralContinuous_def, FiniteMeasure.integralContinuous_def,
      FiniteMeasure.integralContinuous_def]
    change _ = ∫ x, f x ∂(_ + _)
    have hf₁ : Integrable f (chambertLoirMeasure (Function.update Ls i L')
        (updateMetric ms i m') hl : Measure (X.BerkovichAnalytification K)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf₂ : Integrable f (chambertLoirMeasure (Function.update Ls i L'')
        (updateMetric ms i m'') hr : Measure (X.BerkovichAnalytification K)) :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (integral_add_measure hf₁ hf₂).symm
  · -- Axiom 4: Snapper-Kleiman total mass
    intro Ls ms hms
    rw [chambertLoirFamily_apply_pos _ _ hms]
    have hex : ∀ i, ∃ seq : ℕ → ContinuousMetric K (Ls i),
        (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
        Tendsto (fun j ↦ (seq j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms i)).mp (hms i)
    let seq : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
    have hseq : ∀ i j, IsSemipositiveModelMetric K (seq i j) :=
      fun i j ↦ (hex i).choose_spec.1 j
    have htend : ∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0) :=
      fun i ↦ (hex i).choose_spec.2
    have hlim := chambertLoirMeasure_tendsto Ls ms hms seq hseq htend 1
    have hconst : ∀ j,
        (semipositiveModelMeasure K Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)).integralContinuous
            1 =
          (snapperIntersection K (X.varietyDim K) Ls : ℝ) := fun j ↦ by
      rw [FiniteMeasure.integralContinuous_def]
      simp only [ContinuousMap.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one]
      exact semipositiveModelMeasure_totalMass Ls (fun i ↦ seq i j) (fun i ↦ hseq i j)
    have heq := tendsto_nhds_unique (hlim.congr hconst) tendsto_const_nhds
    rw [FiniteMeasure.integralContinuous_def] at heq
    simpa only [ContinuousMap.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one] using
      heq
  · -- Axiom 5: constant-twist invariance
    intro Ls ms i c hms
    let ms_tw : ∀ k, ContinuousMetric K (Ls k) :=
      fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ c) else ms k
    have hms_tw : ∀ k, IsContinuousSemipositive K (ms_tw k) := fun k ↦ by
      dsimp only [ms_tw]; split_ifs
      · exact (hms k).twist_const c
      · exact hms k
    rw [chambertLoirFamily_apply_pos _ _ hms_tw, chambertLoirFamily_apply_pos _ _ hms]
    refine chambertLoirMeasure_eq_of_integralContinuous_eq _ _
      (chambertLoirMeasure_regular _ _ hms_tw) (chambertLoirMeasure_regular _ _ hms) fun f ↦ ?_
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx; linarith
    let a : Kˣ := Units.mk0 x hx0
    have hlog : 0 < Real.log ‖(a : K)‖ := Real.log_pos hx
    have hq_ex : ∀ j : ℕ, ∃ q : ℚ,
        (c - ((j : ℝ) + 1)⁻¹) / Real.log ‖(a : K)‖ < (q : ℝ) ∧
        (q : ℝ) < (c + ((j : ℝ) + 1)⁻¹) / Real.log ‖(a : K)‖ := fun j ↦
      exists_rat_btwn (div_lt_div_of_pos_right (by
        have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        linarith) hlog)
    let q : ℕ → ℚ := fun j ↦ (hq_ex j).choose
    let c₀ : ℕ → ℝ := fun j ↦ (q j : ℝ) * Real.log ‖(a : K)‖
    have hc₀_bnd : ∀ j : ℕ, |c - c₀ j| < ((j : ℝ) + 1)⁻¹ := fun j ↦ by
      have h1 := (div_lt_iff₀ hlog).mp (hq_ex j).choose_spec.1
      have h2 := (lt_div_iff₀ hlog).mp (hq_ex j).choose_spec.2
      rw [abs_lt]
      constructor <;> linarith
    have hex : ∀ k, ∃ seq : ℕ → ContinuousMetric K (Ls k),
        (∀ j, IsSemipositiveModelMetric K (seq j)) ∧
        Tendsto (fun j ↦ (seq j).metricDist (ms k)) atTop (𝓝 0) :=
      fun k ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist (m := ms k)).mp (hms k)
    let seq : ∀ k, ℕ → ContinuousMetric K (Ls k) := fun k ↦ (hex k).choose
    have hseq : ∀ k j, IsSemipositiveModelMetric K (seq k j) :=
      fun k j ↦ (hex k).choose_spec.1 j
    have htend : ∀ k, Tendsto (fun j ↦ (seq k j).metricDist (ms k)) atTop (𝓝 0) :=
      fun k ↦ (hex k).choose_spec.2
    let seq_tw : ∀ k, ℕ → ContinuousMetric K (Ls k) := fun k j ↦
      if k = i then (seq k j).twist (ContinuousMap.const _ (c₀ j)) else seq k j
    have hseq_tw : ∀ k j, IsSemipositiveModelMetric K (seq_tw k j) := fun k j ↦ by
      dsimp only [seq_tw]; split_ifs
      · exact (hseq k j).twist_const_rat_mul_log_norm (q j) a
      · exact hseq k j
    have htend_tw : ∀ k, Tendsto (fun j ↦ (seq_tw k j).metricDist (ms_tw k)) atTop (𝓝 0) :=
      fun k ↦ by
        by_cases hk : k = i
        · subst hk
          have hc_tend : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          refine squeeze_zero (g := fun j ↦ (seq k j).metricDist (ms k) + ((j : ℝ) + 1)⁻¹)
            (fun _ ↦ ContinuousMetric.metricDist_nonneg _ _) (fun j ↦ ?_) ?_
          · dsimp only [seq_tw, ms_tw]
            simp only [↓reduceIte]
            exact (isContinuousSemipositive_metricDist_add_const (seq k j) (ms k) (c₀ j) c).trans
              (add_le_add le_rfl (hc₀_bnd j).le)
          · simpa only [add_zero] using (htend k).add hc_tend
        · refine (htend k).congr fun j ↦ ?_
          dsimp only [seq_tw, ms_tw]
          simp only [eq_false hk, ↓reduceIte]
    have hlim₁ := chambertLoirMeasure_tendsto Ls ms_tw hms_tw seq_tw hseq_tw htend_tw f
    have hlim₂ := chambertLoirMeasure_tendsto Ls ms hms seq hseq htend f
    have heq : ∀ j,
        (semipositiveModelMeasure K Ls (fun k ↦ seq_tw k j)
          (fun k ↦ hseq_tw k j)).integralContinuous f =
        (semipositiveModelMeasure K Ls (fun k ↦ seq k j)
          (fun k ↦ hseq k j)).integralContinuous f := fun j ↦ by
      have htw := semipositiveModelMeasure_twist_const_rat_mul_log_norm Ls (fun k ↦ seq k j)
        (fun k ↦ hseq k j) i (q j) a
      have htw' : semipositiveModelMeasure K Ls (fun k ↦ seq_tw k j) (fun k ↦ hseq_tw k j) =
          semipositiveModelMeasure K Ls (fun k ↦ seq k j) (fun k ↦ hseq k j) := by
        convert htw using 2
      rw [htw']
    exact tendsto_nhds_unique (hlim₁.congr heq) hlim₂
  · -- Axiom 6: weak continuity
    intro Ls seq ms hseq_csp hms htend f
    let fℝ : C(X.BerkovichAnalytification K, ℝ) :=
      ⟨fun x ↦ (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩
    have hlim_real : Tendsto (fun j ↦
        (chambertLoirMeasure Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)).integralContinuous
          fℝ)
        atTop (𝓝 ((chambertLoirMeasure Ls ms hms).integralContinuous fℝ)) := by
      have happrox : ∀ j : ℕ, ∃ s : ∀ i, ContinuousMetric K (Ls i),
          ∃ hs : ∀ i, IsSemipositiveModelMetric K (s i),
          (∀ i, (s i).metricDist (seq i j) < ((j : ℝ) + 1)⁻¹) ∧
          |(semipositiveModelMeasure K Ls s hs).integralContinuous fℝ -
            (chambertLoirMeasure Ls (fun i ↦ seq i j)
              (fun i ↦ hseq_csp i j)).integralContinuous fℝ| < ((j : ℝ) + 1)⁻¹ := by
        intro j
        have hex : ∀ i, ∃ u : ℕ → ContinuousMetric K (Ls i),
            (∀ k, IsSemipositiveModelMetric K (u k)) ∧
            Tendsto (fun k ↦ (u k).metricDist (seq i j)) atTop (𝓝 0) :=
          fun i ↦ (isContinuousSemipositive_iff_exists_tendsto_metricDist
            (m := seq i j)).mp (hseq_csp i j)
        let u : ∀ i, ℕ → ContinuousMetric K (Ls i) := fun i ↦ (hex i).choose
        have hu : ∀ i k, IsSemipositiveModelMetric K (u i k) :=
          fun i k ↦ (hex i).choose_spec.1 k
        have hut : ∀ i, Tendsto (fun k ↦ (u i k).metricDist (seq i j)) atTop (𝓝 0) :=
          fun i ↦ (hex i).choose_spec.2
        have hlim_j := chambertLoirMeasure_tendsto Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)
          u hu hut fℝ
        have hpos : (0 : ℝ) < ((j : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
        have hev_dist :
            ∀ᶠ k in atTop, ∀ i, (u i k).metricDist (seq i j) < ((j : ℝ) + 1)⁻¹ := by
          refine Filter.eventually_all.mpr fun i ↦ ?_
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hut i) ((j : ℝ) + 1)⁻¹ hpos
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have hk' := hN k hk
          rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousMetric.metricDist_nonneg _ _)]
            at hk'
        have hev_int : ∀ᶠ k in atTop,
            |(semipositiveModelMeasure K Ls (fun i ↦ u i k) (fun i ↦ hu i k)).integralContinuous
                fℝ -
              (chambertLoirMeasure Ls (fun i ↦ seq i j)
                (fun i ↦ hseq_csp i j)).integralContinuous fℝ| < ((j : ℝ) + 1)⁻¹ := by
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_j ((j : ℝ) + 1)⁻¹ hpos
          refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
          have hk' := hN k hk
          rwa [Real.dist_eq] at hk'
        obtain ⟨k, hk1, hk2⟩ := (hev_dist.and hev_int).exists
        exact ⟨fun i ↦ u i k, fun i ↦ hu i k, hk1, hk2⟩
      choose s hs hs_dist hs_int using happrox
      have hs_tend :
          ∀ i, Tendsto (fun j ↦ (s j i).metricDist (ms i)) atTop (𝓝 0) := fun i ↦ by
        refine squeeze_zero (fun _ ↦ ContinuousMetric.metricDist_nonneg _ _)
          (fun j ↦ (ContinuousMetric.metricDist_triangle (s j i) (seq i j) (ms i)).trans
            (add_le_add (hs_dist j i).le le_rfl)) ?_
        have hc : Tendsto (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [add_zero] using hc.add (htend i)
      have hlim_s := chambertLoirMeasure_tendsto Ls ms hms (fun i j ↦ s j i)
        (fun i j ↦ hs j i) hs_tend fℝ
      have hsub_tend : Tendsto (fun j ↦
          (chambertLoirMeasure Ls (fun i ↦ seq i j)
            (fun i ↦ hseq_csp i j)).integralContinuous fℝ -
          (semipositiveModelMeasure K Ls (s j) (hs j)).integralContinuous fℝ)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
        refine ⟨N, fun j hj ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_sub_comm]
        have h1 : ((j : ℝ) + 1)⁻¹ < ε := by
          rw [inv_lt_comm₀ (by positivity) hε]
          have hjN : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          linarith
        exact (hs_int j).trans h1
      have hadd := hsub_tend.add hlim_s
      simpa only [sub_add_cancel, zero_add] using hadd
    have hlim_nn : Tendsto (fun j ↦
        (chambertLoirMeasure Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)).testAgainstNN f)
        atTop (𝓝 ((chambertLoirMeasure Ls ms hms).testAgainstNN f)) := by
      have hc := (continuous_real_toNNReal.tendsto
        ((chambertLoirMeasure Ls ms hms).integralContinuous fℝ)).comp hlim_real
      have heq_f : ∀ j,
          ((chambertLoirMeasure Ls (fun i ↦ seq i j)
            (fun i ↦ hseq_csp i j)).integralContinuous fℝ).toNNReal =
          (chambertLoirMeasure Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)).testAgainstNN f :=
        fun j ↦ by rw [← testAgainstNN_coe_eq_integralContinuous, Real.toNNReal_coe]
      have heq_lim :
          ((chambertLoirMeasure Ls ms hms).integralContinuous fℝ).toNNReal =
          (chambertLoirMeasure Ls ms hms).testAgainstNN f := by
        rw [← testAgainstNN_coe_eq_integralContinuous, Real.toNNReal_coe]
      exact heq_lim ▸ (hc.congr heq_f)
    have h_lhs : ∀ j,
        (chambertLoirMeasure Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)).testAgainstNN f =
        (chambertLoirFamily K X Ls (fun i ↦ seq i j)).testAgainstNN f := fun j ↦
      congrArg (fun ν : FiniteMeasure (X.BerkovichAnalytification K) ↦ ν.testAgainstNN f)
        (chambertLoirFamily_apply_pos Ls (fun i ↦ seq i j) (fun i ↦ hseq_csp i j)).symm
    have h_rhs : chambertLoirMeasure Ls ms hms = chambertLoirFamily K X Ls ms :=
      (chambertLoirFamily_apply_pos Ls ms hms).symm
    rw [← h_rhs]
    exact hlim_nn.congr h_lhs
  · -- Axiom 7: special-fiber model-metric localization
    intro 𝒳 _ j h𝒳 Ls ms ℒs es hnef hind
    have _ : IsIntegral 𝒳 := isIntegral_of_isProperFlatModelOver K h𝒳
    have hms_alg : ∀ i, IsAlgebraicSemipositiveModelMetric K (ms i) := fun i ↦
      (isAlgebraicSemipositiveModelMetric_iff K (ms i)).mpr
        ⟨𝒳, inferInstance, j, h𝒳, ℒs i, es i, hnef i, hind i⟩
    have hms_model : ∀ i, IsSemipositiveModelMetric K (ms i) :=
      fun i ↦ (hms_alg i).isSemipositiveModelMetric
    have hms : ∀ i, IsContinuousSemipositive K (ms i) :=
      fun i ↦ IsSemipositiveModelMetric.isContinuousSemipositive (hms_model i)
    have heq : chambertLoirFamily K X Ls ms = semipositiveModelMeasure K Ls ms hms_model := by
      rw [chambertLoirFamily_apply_pos _ _ hms]
      exact chambertLoirMeasure_eq_semipositiveModelMeasure Ls ms hms_model hms
    rw [heq]
    exact semipositiveModelMeasure_localization h𝒳 Ls ms ℒs es hnef hind
  · -- Axiom 8: Radon regularity
    intro Ls ms hms
    rw [chambertLoirFamily_apply_pos _ _ hms]
    exact chambertLoirMeasure_regular Ls ms hms

end ChambertLoirAxioms

section MainExistenceUniqueness

/-- Complete proof (under standard Lean axioms) of `chambert_loir_measure_existence_uniqueness`. -/
theorem chambert_loir_measure_existence_uniqueness_proof
    (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsIntegral X]
    [X.IsProperVarietyOver K] [CompactSpace (X.BerkovichAnalytification K)] :
    ∃ μ : ChambertLoirFamily K X (X.varietyDim K),
      IsChambertLoirMeasureFamily K (X.varietyDim K) μ ∧
      ∀ μ' : ChambertLoirFamily K X (X.varietyDim K),
        IsChambertLoirMeasureFamily K (X.varietyDim K) μ' →
        ∀ (Ls : Fin (X.varietyDim K) → InvertibleSheaf X)
          (ms : ∀ i, ContinuousMetric K (Ls i)),
          (∀ i, IsContinuousSemipositive K (ms i)) → μ' Ls ms = μ Ls ms :=
  ⟨chambertLoirFamily K X, isChambertLoirMeasureFamily_chambertLoirFamily K X,
    fun _ hμ' Ls ms hms ↦ eq_of_isChambertLoirMeasureFamily_pure
      hμ' (isChambertLoirMeasureFamily_chambertLoirFamily K X) Ls ms hms⟩

end MainExistenceUniqueness

end AlgebraicGeometry
