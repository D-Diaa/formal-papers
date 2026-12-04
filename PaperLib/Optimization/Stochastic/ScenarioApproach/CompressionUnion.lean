module

public import PaperLib.Optimization.Stochastic.ScenarioApproach.Basic
public import PaperLib.Optimization.Stochastic.ScenarioApproach.TailCalibration
public import PaperLib.Optimization.Stochastic.ScenarioApproach.ExactFeasibility
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Sample Compression Union Bounds and Uniform Sharpness in Scenario Optimization

General finite-sample compression bounds and sharp lower-bound witnesses for scenario programs
over an arbitrary measurable decision space `X` and probability uncertainty space `(Ξ, P)`:

1. **Finite-sample compression union bound
   (`PaperLib.Optimization.compression_union_prob_violation_gt_le`)**: without permutation
   invariance or consistency, any measurable event `Ω_le` admitting a compression subset `I` of
   cardinality at most `j` satisfies `(P^N).real {ω ∈ Ω_le | ε < scenarioViolationProb P Xset (sol
   N ω)} ≤` `∑ s ∈ Finset.range (j + 1), N.choose s * (1 - ε) ^ (N - s)`.
2. **One-dimensional uniform sharpness witness
   (`PaperLib.Optimization.uniformMaxSolver_prob_violation_gt_eq`)**: on `X = ℝ`, `Ξ = ℝ` with
   `P = volume.restrict [0, 1]` and `Xset ξ = Set.Ici ξ`, the sample maximum attains
   `(1 - ε) ^ N = scenarioBinomialTail N 1 ε` identically on `[0, 1]`.

## Main declarations

- `PaperLib.Optimization.compression_union_prob_violation_gt_le`.
- `PaperLib.Optimization.uniformUnitIntervalMeasure`, `PaperLib.Optimization.uniformMaxSolver`,
  `PaperLib.Optimization.uniformMaxSolver_prob_violation_gt_eq`,
  `PaperLib.Optimization.uniformMaxSolver_prob_violation_gt_eq_pow`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.Optimization

section UnionHelpers

private lemma mem_finset_iff_orderEmbOfFin {M k : ℕ} {I : Finset (Fin M)} (hI : I.card = k)
    {x : Fin M} : x ∈ I ↔ ∃ r : Fin k, I.orderEmbOfFin hI r = x := by
  rw [← SetLike.mem_coe, ← Finset.range_orderEmbOfFin I hI, Set.mem_range]

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simpa [Measure.real] using measureReal_mono (μ := μ) (Set.subset_univ s)

private lemma measurePreserving_perm {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {M : ℕ} (σ : Equiv.Perm (Fin M)) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ σ)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin M ↦ P)) :=
  (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm

private lemma measurePreserving_castLE {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (hk : k ≤ M) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ fun j : Fin k ↦ ω (Fin.castLE hk j))
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) :=
  (measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin k ⊕ Fin (M - k) ↦ P))).comp (measurePreserving_piCongrLeft
      (fun _ : Fin M ↦ P) (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk)))).symm

private lemma measurePreserving_comp_injective {Ξ : Type*} [MeasurableSpace Ξ] {P : Measure Ξ}
    [IsProbabilityMeasure P] {k M : ℕ} (f : Fin k → Fin M) (hf : Function.Injective f) :
    MeasurePreserving (fun ω : Fin M → Ξ ↦ ω ∘ f)
      (Measure.pi (fun _ : Fin M ↦ P)) (Measure.pi (fun _ : Fin k ↦ P)) := by
  have hk : k ≤ M := by simpa using Fintype.card_le_of_injective f hf
  let I : Finset (Fin M) := Finset.univ.image f
  have hI : I.card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let Ic : Finset (Fin M) := Finset.univ \ I
  have hIc : Ic.card = M - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin, hI]
  let σFun : Fin M → Fin M := fun m ↦
    if hm : m.1 < k then f ⟨m.1, hm⟩ else Ic.orderEmbOfFin hIc ⟨m.1 - k, by omega⟩
  have hσInj : Function.Injective σFun := fun a b hab ↦ by
    dsimp only [σFun] at hab; split_ifs at hab with ha hb hb
    · ext; simpa using congrArg Fin.val (hf hab)
    · exfalso; have h1 : f ⟨a.1, ha⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hab] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h1
    · exfalso; have h2 : f ⟨b.1, hb⟩ ∈ I := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← hab] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc _)).2 h2
    · have hval : a.1 - k = b.1 - k := congrArg Fin.val ((Ic.orderEmbOfFin hIc).injective hab)
      have _ha' := Nat.le_of_not_lt ha; have _hb' := Nat.le_of_not_lt hb; ext; omega
  let σ := Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, rfl⟩)
  rw [show (fun ω : Fin M → Ξ ↦ ω ∘ f) =
      (fun η : Fin M → Ξ ↦ fun j : Fin k ↦ η (Fin.castLE hk j)) ∘ (fun ω ↦ ω ∘ σ) by
    funext ω j; dsimp [σ, σFun]; simp [j.2]]
  exact (measurePreserving_castLE hk).comp (measurePreserving_perm σ)

private lemma measurableSet_feasibleFiber {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) (x : X) :
    MeasurableSet {ξ : Ξ | x ∈ Xset ξ} :=
  hXset.preimage (measurable_const.prodMk measurable_id)

private lemma measureReal_split_forall_mem {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2})
    {M a b : ℕ} (I : Finset (Fin M)) (hI : I.card = a) (hIc : (Finset.univ \ I).card = b)
    {f : (Fin a → Ξ) → X} (hf : Measurable f) {S : Set X} (hS : MeasurableSet S) :
    (Measure.pi (fun _ : Fin M ↦ P)).real
        {ω : Fin M → Ξ | f (subSample I hI ω) ∈ S ∧ ∀ j ∉ I, f (subSample I hI ω) ∈ Xset (ω j)} =
      ∫ ω₁ in (f ⁻¹' S),
        (1 - scenarioViolationProb P Xset (f ω₁)) ^ b ∂Measure.pi (fun _ : Fin a ↦ P) := by
  let Ic := Finset.univ \ I
  have hab : a + b = M := by
    have hIle : I.card ≤ M := (Finset.card_le_univ I).trans_eq (Fintype.card_fin M)
    rw [← hI, ← hIc, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ,
      Fintype.card_fin]; exact Nat.add_sub_of_le hIle
  let σFun : Fin a ⊕ Fin b → Fin M := Sum.elim (I.orderEmbOfFin hI) (Ic.orderEmbOfFin hIc)
  have hσInj : Function.Injective σFun := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl ((I.orderEmbOfFin hI).injective h)
    · exfalso; have h1 := Finset.orderEmbOfFin_mem I hI r₁
      change I.orderEmbOfFin hI r₁ = Ic.orderEmbOfFin hIc r₂ at h
      rw [h] at h1; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₂)).2 h1
    · exfalso; have h2 := Finset.orderEmbOfFin_mem I hI r₂
      change Ic.orderEmbOfFin hIc r₁ = I.orderEmbOfFin hI r₂ at h
      rw [← h] at h2; exact (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r₁)).2 h2
    · exact congrArg Sum.inr ((Ic.orderEmbOfFin hIc).injective h)
  let σ := Equiv.ofBijective σFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσInj, by simp [hab]⟩)
  let Φ := ((MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ Ξ) σ).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ Ξ))
  have hΦ : MeasurePreserving Φ (Measure.pi (fun _ : Fin M ↦ P))
      ((Measure.pi (fun _ : Fin a ↦ P)).prod (Measure.pi (fun _ : Fin b ↦ P))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b ↦ P)).comp
      (measurePreserving_piCongrLeft (fun _ : Fin M ↦ P) σ).symm
  let E : Set ((Fin a → Ξ) × (Fin b → Ξ)) := {p | f p.1 ∈ S ∧ ∀ r : Fin b, f p.1 ∈ Xset (p.2 r)}
  have hE_meas : MeasurableSet E := by
    rw [show E = ((f ⁻¹' S) ×ˢ (Set.univ : Set (Fin b → Ξ))) ∩
        ⋂ r : Fin b, {p | f p.1 ∈ Xset (p.2 r)} by ext p; simp [E]]
    exact ((hS.preimage hf).prod MeasurableSet.univ).inter (MeasurableSet.iInter fun r ↦
      hXset.preimage ((hf.comp measurable_fst).prodMk
        ((measurable_pi_apply r).comp measurable_snd)))
  have hpre : {ω : Fin M → Ξ | f (subSample I hI ω) ∈ S ∧
      ∀ j ∉ I, f (subSample I hI ω) ∈ Xset (ω j)} = Φ ⁻¹' E := by
    ext ω; simp only [mem_ofPred_eq, mem_preimage, E]; refine and_congr_right fun _ ↦ ⟨fun h r ↦
        h _ (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem Ic hIc r)).2, fun h j hj ↦ ?_⟩
    obtain ⟨r, rfl⟩ := (mem_finset_iff_orderEmbOfFin hIc).mp
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩); exact h r
  rw [hpre, hΦ.measureReal_preimage hE_meas.nullMeasurableSet, Measure.real,
    Measure.prod_apply hE_meas]
  let g : (Fin a → Ξ) → ℝ :=
    (f ⁻¹' S).indicator fun ω₁ ↦ (1 - scenarioViolationProb P Xset (f ω₁)) ^ b
  have hg_meas : Measurable g := (Measurable.pow_const ((measurable_const.sub
    ((measurable_scenarioViolationProb P hXset).comp hf))) b).indicator (hS.preimage hf)
  have hg_eq : ∀ ω₁, ENNReal.ofReal (g ω₁) = Measure.pi (fun _ : Fin b ↦ P) (Prod.mk ω₁ ⁻¹' E) :=
    fun ω₁ ↦ by
      by_cases hω₁ : ω₁ ∈ f ⁻¹' S
      · simp only [g, indicator_of_mem hω₁]
        rw [show Prod.mk ω₁ ⁻¹' E = Set.univ.pi (fun _ : Fin b ↦ {ξ : Ξ | f ω₁ ∈ Xset ξ}) by
            ext ω₂; simp [E, mem_preimage.mp hω₁],
          Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          scenarioViolationProb_eq_one_sub P (measurableSet_feasibleFiber hXset (f ω₁)),
          sub_sub_cancel, ENNReal.ofReal_pow measureReal_nonneg,
          Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
      · simp only [g, indicator_of_notMem hω₁, ENNReal.ofReal_zero]
        rw [show Prod.mk ω₁ ⁻¹' E = ∅ by
          ext ω₂; simp only [E, mem_preimage, mem_empty_iff_false, iff_false]
          exact fun h ↦ absurd h.1 hω₁, measure_empty]
  have hint := integral_eq_lintegral_of_nonneg_ae (μ := Measure.pi (fun _ : Fin a ↦ P))
    (ae_of_all _ fun ω₁ ↦ indicator_nonneg (fun ω₁ _ ↦
      pow_nonneg (by linarith [scenarioViolationProb_le_one P Xset (f ω₁)]) b) ω₁)
    hg_meas.aestronglyMeasurable
  rw [← integral_indicator (hS.preimage hf), lintegral_congr fun ω₁ ↦ (hg_eq ω₁).symm, ← hint]

end UnionHelpers

/-! ### 1. Finite-sample compression union bound -/

section CompressionUnion

/-- **Finite-Sample Compression Union Bound**:
Without permutation invariance or consistency, for any `N, j : ℕ`, measurable sample maps
`sol s : (Fin s → Ξ) → X` (`s ≤ N`) with `P^N`-almost-sure scenario feasibility of `sol N`, and any
measurable event `Ω_le : Set (Fin N → Ξ)` on which every sample admits a compression subset
`I : Finset (Fin N)` with `I.card ≤ j` and `sol N ω = sol I.card (subSample I rfl ω)`, for every
`ε ∈ [0, 1]`,
`(P^N).real {ω ∈ Ω_le | ε < scenarioViolationProb P Xset (sol N ω)}` is bounded above by
`∑ s ∈ Finset.range (j + 1), (N.choose s : ℝ) * (1 - ε) ^ (N - s)`. -/
theorem compression_union_prob_violation_gt_le
    {X Ξ : Type*} [MeasurableSpace X] [MeasurableSpace Ξ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {Xset : Ξ → Set X} (hXset : MeasurableSet {p : X × Ξ | p.1 ∈ Xset p.2}) {N j : ℕ}
    (sol : (s : ℕ) → (Fin s → Ξ) → X) (hMeas : ∀ s : ℕ, s ≤ N → Measurable (sol s))
    (hFeas : ∀ᵐ ω ∂Measure.pi (fun _ : Fin N ↦ P), ∀ i : Fin N, sol N ω ∈ Xset (ω i))
    {Ω_le : Set (Fin N → Ξ)} (_hΩ_meas : MeasurableSet Ω_le)
    (hCompress : ∀ ω ∈ Ω_le, ∃ I : Finset (Fin N),
      I.card ≤ j ∧ sol N ω = sol I.card (subSample I rfl ω))
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin N ↦ P)).real
        {ω ∈ Ω_le | ε < scenarioViolationProb P Xset (sol N ω)} ≤
      ∑ s ∈ Finset.range (j + 1), (N.choose s : ℝ) * (1 - ε) ^ (N - s) := by
  let μN := Measure.pi (fun _ : Fin N ↦ P)
  let bad : Finset (Fin N) → Set (Fin N → Ξ) := fun I ↦
    {ω | ε < scenarioViolationProb P Xset (sol I.card (subSample I rfl ω)) ∧
      ∀ m ∉ I, sol I.card (subSample I rfl ω) ∈ Xset (ω m)}
  have hbad_le : ∀ (s : ℕ) (I : Finset (Fin N)), I.card = s →
      μN.real (bad I) ≤ (1 - ε) ^ (N - s) := fun s I hIs ↦ by
    have hs_le : s ≤ N := hIs ▸ ((Finset.card_le_univ I).trans_eq (Fintype.card_fin N))
    have hIc : (Finset.univ \ I).card = N - s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin, hIs]
    let S_ε : Set X := {x | ε < scenarioViolationProb P Xset x}
    have hS_ε : MeasurableSet S_ε :=
      measurableSet_Ioi.preimage (measurable_scenarioViolationProb P hXset)
    have hsplit := measureReal_split_forall_mem (P := P) hXset I hIs hIc (hMeas s hs_le) hS_ε
    rw [show μN.real (bad I) = ∫ ω₁ in ((sol s) ⁻¹' S_ε),
        (1 - scenarioViolationProb P Xset (sol s ω₁)) ^ (N - s) ∂Measure.pi (fun _ : Fin s ↦ P) by
      subst hIs; exact hsplit]
    refine (setIntegral_mono_on ?_ (integrableOn_const (C := (1 - ε) ^ (N - s)))
      (hS_ε.preimage (hMeas s hs_le)) fun ω₁ hω₁ ↦ pow_le_pow_left₀
        (by linarith [scenarioViolationProb_le_one P Xset (sol s ω₁)])
        (by have : ε < scenarioViolationProb P Xset (sol s ω₁) := hω₁; linarith) (N - s)).trans ?_
    · refine (Integrable.of_bound ((measurable_const.sub
        ((measurable_scenarioViolationProb P hXset).comp (hMeas s hs_le))).pow_const
          (N - s)).aestronglyMeasurable 1 ?_).integrableOn
      filter_upwards with ω₁; dsimp only [Pi.sub_apply, Function.comp_apply]
      have h0 : 0 ≤ 1 - scenarioViolationProb P Xset (sol s ω₁) := by
        linarith [scenarioViolationProb_le_one P Xset (sol s ω₁)]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 _)]
      exact pow_le_one₀ h0 (by linarith [scenarioViolationProb_nonneg P Xset (sol s ω₁)])
    · rw [setIntegral_const, smul_eq_mul]
      simpa using mul_le_mul_of_nonneg_right
        (measureReal_le_one _ _) (pow_nonneg (sub_nonneg.mpr hε.2) _)
  let U : Set (Fin N → Ξ) :=
    ⋃ s ∈ Finset.range (j + 1), ⋃ I ∈ (Finset.univ : Finset (Fin N)).powersetCard s, bad I
  have hae_sub : ({ω ∈ Ω_le | ε < scenarioViolationProb P Xset (sol N ω)} : Set (Fin N → Ξ)) ≤ᵐ[μN]
      U := by
    filter_upwards [hFeas] with ω hωFeas ⟨hωΩ, hgt⟩
    obtain ⟨I, hIj, hsolI⟩ := hCompress ω hωΩ
    simp only [U, mem_iUnion, Finset.mem_range, Finset.mem_powersetCard, exists_prop]
    exact ⟨I.card, Nat.lt_succ_of_le hIj, I, ⟨Finset.subset_univ I, rfl⟩,
      by rwa [← hsolI], fun m _ ↦ by rw [← hsolI]; exact hωFeas m⟩
  refine (ENNReal.toReal_mono (measure_ne_top μN U) (measure_mono_ae hae_sub)).trans
    ((measureReal_biUnion_finset_le (Finset.range (j + 1)) _).trans
      (Finset.sum_le_sum fun s _ ↦ (measureReal_biUnion_finset_le
        ((Finset.univ : Finset (Fin N)).powersetCard s) bad).trans ?_))
  refine (Finset.sum_le_sum fun I hI ↦ hbad_le s I (Finset.mem_powersetCard.mp hI).2).trans ?_; simp

end CompressionUnion

/-! ### 2. One-dimensional uniform sharpness witness -/

section UniformOneDimWitness

/-- Uniform probability measure on `[0, 1]` realized as `Measure.restrict volume (Set.Icc 0 1)`. -/
@[expose] noncomputable def uniformUnitIntervalMeasure : Measure ℝ :=
  Measure.restrict volume (Icc (0 : ℝ) 1)

/-- Unfolded definition of `PaperLib.Optimization.uniformUnitIntervalMeasure`. -/
theorem uniformUnitIntervalMeasure_def :
    uniformUnitIntervalMeasure = Measure.restrict volume (Icc (0 : ℝ) 1) := rfl

instance instIsProbabilityMeasureUniformUnitIntervalMeasure :
    IsProbabilityMeasure uniformUnitIntervalMeasure where
  measure_univ := by simp [uniformUnitIntervalMeasure_def, Real.volume_Icc]

/-- Sample maximum solver `ω ↦ max_{i < N} ω_i` (with default value `0` at `N = 0`). -/
@[expose] def uniformMaxSolver (N : ℕ) (ω : Fin N → ℝ) : ℝ :=
  if hN : 0 < N then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) ω
  else 0

/-- Unfolded definition of `PaperLib.Optimization.uniformMaxSolver`. -/
theorem uniformMaxSolver_def (N : ℕ) (ω : Fin N → ℝ) :
    uniformMaxSolver N ω = if hN : 0 < N then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) ω else 0 := rfl

/-- For `0 < N`, `uniformMaxSolver N ω` equals `Finset.univ.sup' _ ω`. -/
theorem uniformMaxSolver_eq_sup' {N : ℕ} (hN : 0 < N) (ω : Fin N → ℝ) :
    uniformMaxSolver N ω =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)) ω := by
  simp [uniformMaxSolver_def, hN]

/-- Measurability of `uniformMaxSolver N`. -/
@[fun_prop]
theorem measurable_uniformMaxSolver (N : ℕ) : Measurable (uniformMaxSolver N) := by
  by_cases hN : 0 < N
  · refine measurable_of_Iic fun c ↦ ?_
    rw [show uniformMaxSolver N ⁻¹' Iic c = ⋂ i : Fin N, {ω : Fin N → ℝ | ω i ≤ c} by
      ext ω; simp [uniformMaxSolver_eq_sup' hN, Finset.sup'_le_iff]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (measurable_pi_apply i)
  · rw [show uniformMaxSolver N = fun _ ↦ (0 : ℝ) from funext fun _ ↦ by
      simp [uniformMaxSolver_def, hN]]; exact measurable_const

/-- Exact violation probability `1 - x` on `[0, 1]` for `Xset ξ = Set.Ici ξ` under
`uniformUnitIntervalMeasure`. -/
theorem scenarioViolationProb_uniformUnitIntervalMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scenarioViolationProb uniformUnitIntervalMeasure (fun ξ : ℝ ↦ Ici ξ) x = 1 - x := by
  rw [scenarioViolationProb_def, show {ξ : ℝ | x ∉ Ici ξ} = Ioi x by ext ξ; simp,
    uniformUnitIntervalMeasure_def, Measure.real, Measure.restrict_apply measurableSet_Ioi,
    show Ioi x ∩ Icc (0 : ℝ) 1 = Ioc x 1 by
      ext ξ; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hx.1.trans h1.le, h2⟩⟩,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

/-- **One-Dimensional Uniform Sharpness Witness (Binomial Tail Identity)**:
For `1 ≤ N` and `ε ∈ [0, 1]`, the sample maximum solver on `X = ℝ`, `Ξ = ℝ` with
`P = uniformUnitIntervalMeasure` and `Xset ξ = Set.Ici ξ` satisfies
`(P^N).real {ω | ε < scenarioViolationProb P Xset (uniformMaxSolver N ω)} =`
`scenarioBinomialTail N 1 ε`. -/
theorem uniformMaxSolver_prob_violation_gt_eq {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin N ↦ uniformUnitIntervalMeasure)).real
        {ω | ε < scenarioViolationProb uniformUnitIntervalMeasure (fun ξ : ℝ ↦ Ici ξ)
          (uniformMaxSolver N ω)} = scenarioBinomialTail N 1 ε := by
  have hpos : 0 < N := hN; let μN := Measure.pi (fun _ : Fin N ↦ uniformUnitIntervalMeasure)
  have hae_box : ∀ᵐ ω ∂μN, ∀ i : Fin N, ω i ∈ Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]; intro i
    refine (measurePreserving_eval
      (fun _ : Fin N ↦ uniformUnitIntervalMeasure) i).quasiMeasurePreserving.ae ?_
    rw [uniformUnitIntervalMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun _ hξ ↦ hξ
  have hae_eq : ({ω : Fin N → ℝ | ε < scenarioViolationProb uniformUnitIntervalMeasure
      (fun ξ : ℝ ↦ Ici ξ) (uniformMaxSolver N ω)} : Set (Fin N → ℝ)) =ᵐ[μN]
      Set.univ.pi (fun _ : Fin N ↦ Iio (1 - ε)) := by
    filter_upwards [hae_box] with ω hω
    have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hpos)
    have hmax_mem : uniformMaxSolver N ω ∈ Icc (0 : ℝ) 1 := by
      rw [uniformMaxSolver_eq_sup' hpos]
      exact ⟨(hω ⟨0, hpos⟩).1.trans (Finset.le_sup' ω (Finset.mem_univ _)),
        Finset.sup'_le hne ω fun i _ ↦ (hω i).2⟩
    rw [scenarioViolationProb_uniformUnitIntervalMeasure hmax_mem, uniformMaxSolver_eq_sup' hpos]
    simp only [Set.mem_pi, mem_univ, mem_Iio, forall_true_left]
    exact ⟨fun h i ↦ by have := Finset.le_sup' ω (Finset.mem_univ i); linarith,
      fun h ↦ by have := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ h i; linarith⟩
  rw [measureReal_congr hae_eq, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, scenarioBinomialTail_one_right]; congr 1
  rw [uniformUnitIntervalMeasure_def, Measure.restrict_apply measurableSet_Iio,
    show Iio (1 - ε) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (1 - ε) by
      ext ξ; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
      exact ⟨fun ⟨h1, h0, _⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h1, h0, by linarith [hε.1]⟩⟩,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (sub_nonneg.mpr hε.2)]

/-- **One-Dimensional Uniform Sharpness Witness (Power Identity)**:
For `1 ≤ N` and `ε ∈ [0, 1]`, the violation exceedance probability of `uniformMaxSolver N` equals
`(1 - ε) ^ N`. -/
theorem uniformMaxSolver_prob_violation_gt_eq_pow {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin N ↦ uniformUnitIntervalMeasure)).real
        {ω | ε < scenarioViolationProb uniformUnitIntervalMeasure (fun ξ : ℝ ↦ Ici ξ)
          (uniformMaxSolver N ω)} = (1 - ε) ^ N :=
  (uniformMaxSolver_prob_violation_gt_eq hN hε).trans (scenarioBinomialTail_one_right N ε)

end UniformOneDimWitness

end PaperLib.Optimization
