module

public import PaperLib.Probability.ParabolicSPDE.ShigaTightness
public import PaperLib.Probability.VariationalSPDE.CylindricalNoise
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Canonical Limit Brownian Motions, Past Filtration, and Cylindrical Independence

This module equips `ShigaPathSpace` with its canonical glued Brownian motions `shigaLimBeta` and
`shigaLimW` and its canonical past filtration `shigaFiltration`, and establishes:

1. **Glued limit Brownian motions**: pathwise and state-space continuity of `shigaLimBeta` and
   `shigaLimW`, and exact identification with `shigaWalkBeta` / `shigaWalkW` along `shigaCanonMap`.
2. **Canonical filtration & π-λ cylinder transfer**: `ShigaPastCoord`, `shigaPastEval`,
   `shigaFiltration`, pre-limit `FactorsThroughSet` factorization for every bounded continuous
   past cylinder, and the universal conditional-expectation transfer theorems
   `shiga_condExp_eq_of_forall_cylinder` and `shiga_condExp_eq_of_forall_nonneg_cylinder`.
3. **Joint Wiener law & cylindrical Brownian property**: identification of the walk-block
   marginal of any weak limit `P` as `Measure.infinitePi (fun _ ↦ wienerMeasure 1)`, and full
   proof of `IsCylindricalPreBrownian shigaFiltration (Sum.elim shigaLimBeta shigaLimW) P`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Glued Limit Brownian Motions on `ShigaPathSpace` -/

section LimitBrownian

/-- Canonical first-channel glued Brownian motion on `ShigaPathSpace`. -/
def shigaLimBeta (k : ℕ) (t : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  gluedWienerProcess t (fun m ↦ z.2 (k, m, false))

/-- Canonical second-channel glued Brownian motion on `ShigaPathSpace`. -/
def shigaLimW (k : ℕ) (t : ℝ≥0) (z : ShigaPathSpace) : ℝ :=
  gluedWienerProcess t (fun m ↦ z.2 (k, m, true))

@[simp] lemma shigaLimBeta_zero (k : ℕ) (z : ShigaPathSpace) :
    shigaLimBeta k 0 z = 0 :=
  gluedWienerProcess_zero _

@[simp] lemma shigaLimW_zero (k : ℕ) (z : ShigaPathSpace) :
    shigaLimW k 0 z = 0 :=
  gluedWienerProcess_zero _

@[simp] lemma shigaLimBeta_canonMap (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaLimBeta k t (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaWalkBeta b M_h n k t ω := rfl

@[simp] lemma shigaLimW_canonMap (γ : ℝ) (u₀ : ℝ → ℝ)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    (h : ℕ → ℝ → ℝ) (M_h : ℝ)
    (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hh_meas : ∀ k, Measurable (h k)) (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n k : ℕ) (t : ℝ≥0) (ω : ShigaCoin) :
    shigaLimW k t (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω) =
      shigaWalkW b M_h n k t ω := rfl

lemma continuous_shigaLimBeta_path (k : ℕ) (z : ShigaPathSpace) :
    Continuous (fun t : ℝ≥0 ↦ shigaLimBeta k t z) :=
  continuous_gluedWienerProcess _

lemma continuous_shigaLimW_path (k : ℕ) (z : ShigaPathSpace) :
    Continuous (fun t : ℝ≥0 ↦ shigaLimW k t z) :=
  continuous_gluedWienerProcess _

lemma continuous_gluedWienerProcess_state (t : ℝ≥0) :
    Continuous (gluedWienerProcess t) := by
  have heval : ∀ (m : ℕ) (u : unitInterval),
      Continuous (fun ω : ℕ → C(unitInterval, ℝ) ↦ ω m u) := fun m u ↦
    (continuous_eval_const u).comp (continuous_apply m)
  rw [show gluedWienerProcess t = _ from funext (gluedWienerProcess_def t)]
  exact (continuous_finsetSum (Finset.range ⌊(t : ℝ)⌋₊) fun m _ ↦
    (heval m 1).sub (heval m 0)).add ((heval _ _).sub (heval _ 0))

lemma continuous_shigaLimBeta_eval (k : ℕ) (t : ℝ≥0) :
    Continuous (shigaLimBeta k t) :=
  (continuous_gluedWienerProcess_state t).comp
    (continuous_pi fun m ↦ (continuous_apply (k, m, false)).comp continuous_snd)

lemma continuous_shigaLimW_eval (k : ℕ) (t : ℝ≥0) :
    Continuous (shigaLimW k t) :=
  (continuous_gluedWienerProcess_state t).comp
    (continuous_pi fun m ↦ (continuous_apply (k, m, true)).comp continuous_snd)

end LimitBrownian

/-! ### Section 2: Canonical Past Filtration and π-λ Cylinder Upgrade -/

section CanonicalFiltration

/-- Index type for continuous past coordinate evaluations up to time `t`. -/
inductive ShigaPastCoord (t : ℝ≥0) : Type where
  | beta (k : ℕ) (s : ℝ≥0) (hs : s ≤ t)
  | w (k : ℕ) (s : ℝ≥0) (hs : s ≤ t)
  | box (T : ℕ) (k : ℤ) (r y : unitInterval)
      (hr : ((T + 1 : ℕ) : ℝ) * (r : ℝ) ≤ (t : ℝ))

/-- Evaluation of a canonical past coordinate on `ShigaPathSpace`. -/
def shigaPastEval {t : ℝ≥0} : ShigaPastCoord t → ShigaPathSpace → ℝ
  | .beta k s _ => shigaLimBeta k s
  | .w k s _ => shigaLimW k s
  | .box T k r y _ => fun z ↦ z.1 (T, k) (r, y)

/-- Monotone lifting of a past coordinate from time `s` to `t ≥ s`. -/
def ShigaPastCoord.mono {s t : ℝ≥0} (hst : s ≤ t) : ShigaPastCoord s → ShigaPastCoord t
  | .beta k r hr => .beta k r (hr.trans hst)
  | .w k r hr => .w k r (hr.trans hst)
  | .box T k r y hr => .box T k r y (hr.trans (NNReal.coe_le_coe.2 hst))

@[simp] lemma shigaPastEval_mono {s t : ℝ≥0} (hst : s ≤ t) (c : ShigaPastCoord s) :
    shigaPastEval (c.mono hst) = shigaPastEval c := by
  cases c <;> rfl

lemma continuous_shigaPastEval {t : ℝ≥0} (c : ShigaPastCoord t) :
    Continuous (shigaPastEval c) := by
  cases c with
  | beta k s _ => exact continuous_shigaLimBeta_eval k s
  | w k s _ => exact continuous_shigaLimW_eval k s
  | box T k r y _ =>
    exact (continuous_eval_const (r, y)).comp
      ((continuous_apply (T, k)).comp continuous_fst)

/-- Pre-limit past-coin factorization of every past coordinate evaluation. -/
lemma factorsThroughSet_shigaPastEval_canonMap
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) {t : ℝ≥0} (c : ShigaPastCoord t) :
    FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1))
      (fun ω ↦ shigaPastEval c
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) := by
  cases c with
  | beta k s hs =>
    have hlt : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ <
        ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (Nat.cast_nonneg _)))
    exact factorsThroughSet_shigaWalkBeta b M_h n k hlt
  | w k s hs =>
    have hlt : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ <
        ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 :=
      Nat.lt_succ_of_le (Nat.floor_mono
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hs) (Nat.cast_nonneg _)))
    exact factorsThroughSet_shigaWalkW b M_h n k hlt
  | box T k r y hr =>
    let rt : ℝ≥0 := ⟨((T + 1 : ℕ) : ℝ) * (r : ℝ),
      mul_nonneg (Nat.cast_nonneg _) r.2.1⟩
    have hle : ⌊(shigaStepsPerUnit b M_h n : ℝ) * (rt : ℝ)⌋₊ + 1 ≤
        ⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1 :=
      Nat.add_le_add_right (Nat.floor_mono
        (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))) 1
    have heq : (fun ω ↦ shigaPastEval (.box T k r y hr)
          (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) =
        fun ω ↦ shigaInterpZ γ u₀ b h M_h n rt ω
          ((k : ℝ) + ((k : ℝ) + 1 - (k : ℝ)) * (y : ℝ)) := by
      ext ω
      simp only [shigaPastEval, shigaCanonMap_fst, shigaBoxMap_apply, rt]
    rw [heq]
    exact factorsThroughSet_shigaInterpZ γ hu₀_cont hu₀_nn b hh_meas hh_bdd n hle _

/-- Pre-limit past-coin factorization of any finite past-cylinder functional `G ∘ π_past`. -/
lemma factorsThroughSet_cylinder_canonMap
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    (n : ℕ) {t : ℝ≥0} {m : ℕ} (cs : Fin m → ShigaPastCoord t)
    (G : (Fin m → ℝ) →ᵇ ℝ) :
    FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1))
      (fun ω ↦ G (fun i ↦ shigaPastEval (cs i)
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω))) := by
  have htuple : FactorsThroughSet
      (shigaPastSet (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1))
      (fun ω (i : Fin m) ↦ shigaPastEval (cs i)
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) := by
    have hcomp : ∀ i : Fin m, ∃ H : (↥(shigaPastSet
        (⌊(shigaStepsPerUnit b M_h n : ℝ) * (t : ℝ)⌋₊ + 1)) → Bool) → ℝ,
        Measurable H ∧
        (fun ω ↦ shigaPastEval (cs i)
          (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n ω)) =
          H ∘ (shigaPastSet _).domRestrict := fun i ↦
      factorsThroughSet_shigaPastEval_canonMap hu₀_cont hu₀_nn b hh_meas hh_bdd n (cs i)
    choose H hHm hHeq using hcomp
    refine ⟨fun v i ↦ H i v, Measurable.of_eval hHm, ?_⟩
    ext ω i
    exact congrFun (hHeq i) ω
  exact htuple.comp G.continuous.measurable

/-- Canonical filtration on `ShigaPathSpace` generated by all past box and Brownian coordinates. -/
def shigaFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace ShigaPathSpace) where
  seq t := ⨆ c : ShigaPastCoord t, MeasurableSpace.comap (shigaPastEval c) inferInstance
  mono' s t hst := iSup_le fun c ↦ by
    rw [← shigaPastEval_mono hst c]
    exact le_iSup (fun c' : ShigaPastCoord t ↦
      MeasurableSpace.comap (shigaPastEval c') inferInstance) (c.mono hst)
  le' t := iSup_le fun c ↦ (continuous_shigaPastEval c).measurable.comap_le

lemma measurable_shigaPastEval_filtration {t : ℝ≥0} (c : ShigaPastCoord t) :
    Measurable[shigaFiltration t] (shigaPastEval c) :=
  Measurable.of_comap_le (le_iSup (fun c' : ShigaPastCoord t ↦
    MeasurableSpace.comap (shigaPastEval c') inferInstance) c)

/-- The generating π-system of closed finite-dimensional past cylinders at time `s`. -/
def shigaPastClosedCyl (s : ℝ≥0) : Set (Set ShigaPathSpace) :=
  {A | ∃ (m : ℕ) (cs : Fin m → ShigaPastCoord s) (B : Set (Fin m → ℝ)),
    IsClosed B ∧ A = (fun z i ↦ shigaPastEval (cs i) z) ⁻¹' B}

lemma isPiSystem_shigaPastClosedCyl (s : ℝ≥0) : IsPiSystem (shigaPastClosedCyl s) := by
  rintro A₁ ⟨m₁, cs₁, B₁, hB₁, rfl⟩ A₂ ⟨m₂, cs₂, B₂, hB₂, rfl⟩ _
  let cs : Fin (m₁ + m₂) → ShigaPastCoord s := Fin.append cs₁ cs₂
  let p₁ : (Fin (m₁ + m₂) → ℝ) → (Fin m₁ → ℝ) :=
    fun x i ↦ x (Fin.castAdd m₂ i)
  let p₂ : (Fin (m₁ + m₂) → ℝ) → (Fin m₂ → ℝ) :=
    fun x j ↦ x (Fin.natAdd m₁ j)
  have hp₁ : Continuous p₁ := continuous_pi fun i ↦ continuous_apply _
  have hp₂ : Continuous p₂ := continuous_pi fun j ↦ continuous_apply _
  refine ⟨m₁ + m₂, cs, p₁ ⁻¹' B₁ ∩ p₂ ⁻¹' B₂,
    (hB₁.preimage hp₁).inter (hB₂.preimage hp₂), ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, p₁, p₂, cs, Fin.append_left, Fin.append_right]

lemma shigaFiltration_eq_generateFrom_closedCyl (s : ℝ≥0) :
    shigaFiltration s = MeasurableSpace.generateFrom (shigaPastClosedCyl s) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun c ↦ ?_
    have hborel : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom {F : Set ℝ | IsClosed F} := by
      rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed]
    rw [hborel, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨F, hF, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ?_
    refine ⟨1, fun _ ↦ c, (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' F,
      hF.preimage (continuous_apply 0), ?_⟩
    ext z; simp
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A ⟨m, cs, B, hB, rfl⟩
    have hproj : Measurable[shigaFiltration s]
        (fun z (i : Fin m) ↦ shigaPastEval (cs i) z) :=
      @Measurable.of_eval ShigaPathSpace (Fin m) (fun _ ↦ ℝ) (shigaFiltration s) _ _ fun i ↦
        measurable_shigaPastEval_filtration (cs i)
    exact hproj hB.measurableSet

/-- Universal π-λ conditional-expectation transfer from bounded continuous past cylinders. -/
theorem shiga_condExp_eq_of_forall_cylinder {P : Measure ShigaPathSpace} [IsFiniteMeasure P]
    {s : ℝ≥0} {X Y : ShigaPathSpace → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (hYm : StronglyMeasurable[shigaFiltration s] Y)
    (hcyl : ∀ (m : ℕ) (cs : Fin m → ShigaPastCoord s) (G : (Fin m → ℝ) →ᵇ ℝ),
      ∫ z, G (fun i ↦ shigaPastEval (cs i) z) * X z ∂P =
        ∫ z, G (fun i ↦ shigaPastEval (cs i) z) * Y z ∂P) :
    P[X | shigaFiltration s] =ᵐ[P] Y := by
  have hm_le : shigaFiltration s ≤ (inferInstance : MeasurableSpace ShigaPathSpace) :=
    shigaFiltration.le s
  have hset_eq : ∀ A : Set ShigaPathSpace, MeasurableSet[shigaFiltration s] A →
      ∫ z in A, X z ∂P = ∫ z in A, Y z ∂P := by
    intro A hA
    have huniv : ∫ z, X z ∂P = ∫ z, Y z ∂P := by
      simpa using hcyl 0 Fin.elim0 (BoundedContinuousFunction.const (Fin 0 → ℝ) 1)
    induction A, hA using MeasurableSpace.induction_on_inter
      (shigaFiltration_eq_generateFrom_closedCyl s) (isPiSystem_shigaPastClosedCyl s) with
    | empty => simp
    | basic A hA_cyl =>
      rcases hA_cyl with ⟨m, cs, B, hB, rfl⟩
      let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
      have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
      let G : ℕ → (Fin m → ℝ) →ᵇ ℝ := fun n ↦
        BoundedContinuousFunction.mkOfBound
          ⟨fun x ↦ (hB.apprSeq n x : ℝ),
            NNReal.continuous_coe.comp (hB.apprSeq n).continuous⟩ 1
          fun x y ↦ by
            rw [Real.dist_eq]
            have hx0 : (0 : ℝ) ≤ hB.apprSeq n x := (hB.apprSeq n x).2
            have hy0 : (0 : ℝ) ≤ hB.apprSeq n y := (hB.apprSeq n y).2
            have hx1 : (hB.apprSeq n x : ℝ) ≤ 1 := by
              exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hB n x
            have hy1 : (hB.apprSeq n y : ℝ) ≤ 1 := by
              exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hB n y
            exact abs_sub_le_of_nonneg_of_le hx0 hx1 hy0 hy1
      have hG_le : ∀ n x, |G n x| ≤ 1 := fun n x ↦ by
        change |(hB.apprSeq n x : ℝ)| ≤ 1
        rw [abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hB n x
      have hG_lim : ∀ x, Tendsto (fun n ↦ G n x) atTop
          (𝓝 (B.indicator (fun _ ↦ (1 : ℝ)) x)) := by
        intro x
        have h1 := (NNReal.continuous_coe.tendsto _).comp
          (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hB) x)
        have hval : ((B.indicator (fun _ ↦ (1 : ℝ≥0)) x : ℝ≥0) : ℝ) =
            B.indicator (fun _ ↦ (1 : ℝ)) x := by
          by_cases hx : x ∈ B <;> simp [hx]
        rw [hval] at h1
        exact h1
      have hlim_Z : ∀ {Z : ShigaPathSpace → ℝ}, Integrable Z P →
          Tendsto (fun n ↦ ∫ z, G n (proj z) * Z z ∂P) atTop
            (𝓝 (∫ z in proj ⁻¹' B, Z z ∂P)) := by
        intro Z hZ
        have hrew : ∫ z in proj ⁻¹' B, Z z ∂P =
            ∫ z, B.indicator (fun _ ↦ (1 : ℝ)) (proj z) * Z z ∂P := by
          rw [← integral_indicator (hproj_cont.measurable hB.measurableSet)]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          by_cases hz : proj z ∈ B <;> simp [hz]
        rw [hrew]
        refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖Z z‖)
          (fun n ↦ ((G n).continuous.comp hproj_cont).aestronglyMeasurable.mul hZ.1)
          hZ.norm (fun n ↦ .of_forall fun z ↦ ?_)
          (.of_forall fun z ↦ (hG_lim (proj z)).mul tendsto_const_nhds)
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hG_le n (proj z))
      have hX_lim := hlim_Z hX
      have hY_lim := hlim_Z hY
      have heq_n : (fun n ↦ ∫ z, G n (proj z) * X z ∂P) =
          fun n ↦ ∫ z, G n (proj z) * Y z ∂P :=
        funext fun n ↦ hcyl m cs (G n)
      rw [heq_n] at hX_lim
      exact tendsto_nhds_unique hX_lim hY_lim
    | compl A hAm ih =>
      have hAm' : MeasurableSet A := hm_le A hAm
      have hX_add := integral_add_compl hAm' hX
      have hY_add := integral_add_compl hAm' hY
      linarith
    | iUnion f hdisj hfm ih =>
      have hfm' : ∀ i, MeasurableSet (f i) := fun i ↦ hm_le (f i) (hfm i)
      rw [integral_iUnion hfm' hdisj hX.integrableOn, integral_iUnion hfm' hdisj hY.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm_le hX
    (fun A _ _ ↦ hY.integrableOn)
    (fun A hA _ ↦ (hset_eq A hA).symm) hYm.aestronglyMeasurable).symm

/-- Nonnegative-test variant of `shiga_condExp_eq_of_forall_cylinder` (splitting `G = G₊ - G₋`).
-/
theorem shiga_condExp_eq_of_forall_nonneg_cylinder {P : Measure ShigaPathSpace} [IsFiniteMeasure P]
    {s : ℝ≥0} {X Y : ShigaPathSpace → ℝ}
    (hX : Integrable X P) (hY : Integrable Y P)
    (hYm : StronglyMeasurable[shigaFiltration s] Y)
    (hcyl : ∀ (m : ℕ) (cs : Fin m → ShigaPastCoord s) (G : (Fin m → ℝ) →ᵇ ℝ),
      (∀ x, 0 ≤ G x) →
      ∫ z, G (fun i ↦ shigaPastEval (cs i) z) * X z ∂P =
        ∫ z, G (fun i ↦ shigaPastEval (cs i) z) * Y z ∂P) :
    P[X | shigaFiltration s] =ᵐ[P] Y := by
  refine shiga_condExp_eq_of_forall_cylinder hX hY hYm fun m cs G ↦ ?_
  let proj : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  have hproj_cont : Continuous proj := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  let Gp : (Fin m → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (G x) 0, G.continuous.max continuous_const⟩ ‖G‖ fun x y ↦ by
      rw [Real.dist_eq]
      exact abs_sub_le_of_nonneg_of_le (le_max_right _ _)
        (max_le ((le_abs_self _).trans (G.norm_coe_le_norm x)) (norm_nonneg _))
        (le_max_right _ _)
        (max_le ((le_abs_self _).trans (G.norm_coe_le_norm y)) (norm_nonneg _))
  let Gm : (Fin m → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-G x) 0, G.continuous.neg.max continuous_const⟩ ‖G‖ fun x y ↦ by
      rw [Real.dist_eq]
      have hle : ∀ u, -G u ≤ ‖G‖ := fun u ↦
        (neg_le_abs _).trans (G.norm_coe_le_norm u)
      exact abs_sub_le_of_nonneg_of_le (le_max_right _ _) (max_le (hle x) (norm_nonneg _))
        (le_max_right _ _) (max_le (hle y) (norm_nonneg _))
  have hsplit : ∀ x, G x = Gp x - Gm x := fun x ↦ by
    change G x = max (G x) 0 - max (-G x) 0
    rcases le_total 0 (G x) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
  have hint_mul : ∀ (H : (Fin m → ℝ) →ᵇ ℝ) {Z : ShigaPathSpace → ℝ},
      Integrable Z P → Integrable (fun z ↦ H (proj z) * Z z) P := fun H Z hZ ↦
    hZ.bdd_mul (H.continuous.comp hproj_cont).aestronglyMeasurable
      (.of_forall fun z ↦ H.norm_coe_le_norm (proj z))
  have h1 := hcyl m cs Gp (fun x ↦ le_max_right _ _)
  have h2 := hcyl m cs Gm (fun x ↦ le_max_right _ _)
  have hrew : ∀ Z : ShigaPathSpace → ℝ,
      (fun z ↦ G (proj z) * Z z) = fun z ↦ Gp (proj z) * Z z - Gm (proj z) * Z z := fun Z ↦ by
    ext z; rw [hsplit (proj z)]; ring
  rw [hrew X, hrew Y, integral_sub (hint_mul Gp hX) (hint_mul Gm hX),
    integral_sub (hint_mul Gp hY) (hint_mul Gm hY), h1, h2]

end CanonicalFiltration

/-! ### Section 3: Joint Wiener Block Law and Cylindrical Pre-Brownian Property -/

section CylindricalBrownian

/-- Product of finite bounded continuous evaluations on a finite index set determines a finite
measure on `Π i : ι, X i`. -/
private lemma eq_of_integral_finset_prod_bcf {ι : Type*} [Fintype ι] {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {μ ν : Measure (ι → X)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : ι → X →ᵇ ℝ,
      ∫ x, ∏ i : ι, f i (x i) ∂μ = ∫ x, ∏ i : ι, f i (x i) ∂ν) :
    μ = ν := by
  have hprod : μ.prod (Measure.dirac ()) = ν.prod (Measure.dirac ()) := by
    refine Measure.ext_of_integral_prod_mul_boundedContinuousFunction fun f g ↦ ?_
    rw [integral_prod_mul (f := fun x : ι → X ↦ ∏ i : ι, f i (x i))
        (g := fun u : Unit ↦ g u),
      integral_prod_mul (f := fun x : ι → X ↦ ∏ i : ι, f i (x i))
        (g := fun u : Unit ↦ g u),
      h f]
  have hfst := congrArg (Measure.map Prod.fst) hprod
  simpa only [Measure.map_fst_prod, measure_univ, one_smul] using hfst

/-- Along any weakly convergent subsequence `shigaCanonLaw ... (φ_sub j) → P`, the second
marginal `P.map Prod.snd` is the countable i.i.d. product of standard Wiener measure `1`. -/
theorem shiga_map_snd_eq_infinitePi
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P)) :
    (P : Measure ShigaPathSpace).map Prod.snd =
      Measure.infinitePi (fun _ : ShigaWalkIdx ↦
        (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))) := by
  let W : Measure C(unitInterval, ℝ) :=
    (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))
  refine Measure.eq_infinitePi (fun _ : ShigaWalkIdx ↦ W) fun s t ht ↦ ?_
  let restr : (ShigaWalkIdx → C(unitInterval, ℝ)) → (↥s → C(unitInterval, ℝ)) :=
    fun y i ↦ y i.1
  have hrestr_meas : Measurable restr := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  let μ₁ : Measure (↥s → C(unitInterval, ℝ)) :=
    ((P : Measure ShigaPathSpace).map Prod.snd).map restr
  let μ₂ : Measure (↥s → C(unitInterval, ℝ)) := Measure.pi (fun _ : ↥s ↦ W)
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    ⟨by
      dsimp only [μ₁]
      rw [Measure.map_apply hrestr_meas MeasurableSet.univ, Set.preimage_univ,
        Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ_eq : μ₁ = μ₂ := by
    refine eq_of_integral_finset_prod_bcf fun f ↦ ?_
    let G : ShigaPathSpace →ᵇ ℝ :=
      ∏ i : ↥s, (f i).compContinuous ⟨fun z : ShigaPathSpace ↦ z.2 i.1,
        (continuous_apply i.1).comp continuous_snd⟩
    have hG_apply : ∀ z : ShigaPathSpace, G z = ∏ i : ↥s, f i (z.2 i.1) := fun z ↦ by
      simp [G]
    have hlim₁ : Tendsto
        (fun j ↦ ∫ ω, ∏ i : ↥s, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω)
          ∂shigaCoinMeasure) atTop (𝓝 (∫ x, ∏ i : ↥s, f i (x i) ∂μ₁)) := by
      have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) G
      have hlhs : ∀ j,
          ∫ z, G z
            ∂shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) =
          ∫ ω, ∏ i : ↥s, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω)
            ∂shigaCoinMeasure := by
        intro j
        have hcm : AEMeasurable
            (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))
            shigaCoinMeasure :=
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd
            (φ_sub j)).aemeasurable
        have hmap := integral_map hcm G.continuous.aestronglyMeasurable
        exact hmap.trans (integral_congr_ae (.of_forall fun ω ↦ by simp [hG_apply]))
      have hrhs : ∫ z, G z ∂(P : Measure ShigaPathSpace) =
          ∫ x, ∏ i : ↥s, f i (x i) ∂μ₁ := by
        have hcomp : μ₁ = (P : Measure ShigaPathSpace).map (restr ∘ Prod.snd) := by
          dsimp only [μ₁]
          rw [Measure.map_map hrestr_meas measurable_snd]
        have hcont : Continuous
            (fun x : ↥s → C(unitInterval, ℝ) ↦ ∏ i : ↥s, f i (x i)) :=
          continuous_finsetProd Finset.univ fun i _ ↦ (f i).continuous.comp (continuous_apply i)
        rw [hcomp, integral_map (hrestr_meas.comp measurable_snd).aemeasurable
          hcont.aestronglyMeasurable]
        exact integral_congr_ae (.of_forall fun z ↦ hG_apply z)
      rw [hrhs] at h1
      exact h1.congr fun j ↦ hlhs j
    have hlim₂ : Tendsto
        (fun j ↦ ∫ ω, ∏ i : ↥s, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω)
          ∂shigaCoinMeasure) atTop (𝓝 (∫ x, ∏ i : ↥s, f i (x i) ∂μ₂)) := by
      have hprod_eq : ∀ j,
          ∫ ω, ∏ i : ↥s, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω) ∂shigaCoinMeasure =
            ∏ i : ↥s, ∫ ω, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω)
              ∂shigaCoinMeasure := by
        intro j
        have hind : iIndepFun (fun i : ↥s ↦ shigaBlockFamily b M_h (φ_sub j) i.1)
            shigaCoinMeasure :=
          (iIndepFun_shigaBlockFamily b M_h (φ_sub j)).precomp Subtype.val_injective
        exact hind.integral_fun_prod_comp
          (fun i ↦ (measurable_shigaBlockFamily b M_h (φ_sub j) i.1).aemeasurable)
          (fun i ↦ (f i).continuous.aestronglyMeasurable)
      have hcoord_lim : ∀ i : ↥s, Tendsto
          (fun j ↦ ∫ ω, f i (shigaBlockFamily b M_h (φ_sub j) i.1 ω) ∂shigaCoinMeasure)
          atTop (𝓝 (∫ γ, f i γ ∂W)) := by
        intro i
        have hstep_tend : Tendsto (fun j ↦ shigaStepsPerUnit b M_h (φ_sub j)) atTop atTop :=
          (tendsto_atTop_mono (fun n ↦ Nat.le_trans (Nat.le_succ n)
            (shigaStepsPerUnit_ge b M_h n)) tendsto_id).comp hφ_mono.tendsto_atTop
        have hdonsker := (tendsto_donskerWalk_wienerMeasure
          (P := shigaCoinMeasure) (X := shigaStdXi) (v := 1)
          iIndepFun_shigaStdXi identDistrib_shigaStdXi memLp_shigaStdXi
          integral_shigaStdXi (by simpa [NNReal.coe_one] using variance_shigaStdXi)).comp
          hstep_tend
        have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hdonsker) (f i)
        refine h1.congr fun j ↦ ?_
        have hid := identDistrib_shigaBlockFamily b M_h (φ_sub j) i.1
        have hlaw : shigaCoinMeasure.map (shigaBlockFamily b M_h (φ_sub j) i.1) =
            shigaCoinMeasure.map (donskerWalk (shigaStepsPerUnit b M_h (φ_sub j)) shigaStdXi) :=
          hid.map_eq
        change ∫ γ, f i γ ∂(shigaCoinMeasure.map
            (donskerWalk (shigaStepsPerUnit b M_h (φ_sub j)) shigaStdXi)) = _
        rw [← hlaw, integral_map
          (measurable_shigaBlockFamily b M_h (φ_sub j) i.1).aemeasurable
          (f i).continuous.aestronglyMeasurable]
      simp_rw [hprod_eq]
      rw [show ∫ x, ∏ i : ↥s, f i (x i) ∂μ₂ = ∏ i : ↥s, ∫ γ, f i γ ∂W from
        integral_fintype_prod_eq_prod (fun i γ ↦ f i γ)]
      exact tendsto_finsetProd Finset.univ fun i _ ↦ hcoord_lim i
    exact tendsto_nhds_unique hlim₁ hlim₂
  have hpi_set : Set.pi (↑s) t = restr ⁻¹' (Set.univ.pi fun i : ↥s ↦ t i.1) := by
    ext y
    simp only [Set.mem_pi, Set.mem_preimage, Set.mem_univ, forall_const, restr, Subtype.forall,
      Finset.mem_coe]
  rw [hpi_set, ← Measure.map_apply hrestr_meas (MeasurableSet.univ_pi fun i ↦ ht i.1),
    show ((P : Measure ShigaPathSpace).map Prod.snd).map restr = μ₂ from hμ_eq,
    Measure.pi_pi, Finset.univ_eq_attach, Finset.prod_attach s (fun i ↦ W (t i))]

private def shigaWalkChannelIdx : (ℕ ⊕ ℕ) → ℕ → ShigaWalkIdx
  | Sum.inl k, m => (k, m, false)
  | Sum.inr k, m => (k, m, true)

private lemma shigaWalkChannelIdx_injective (j : ℕ ⊕ ℕ) :
    Function.Injective (shigaWalkChannelIdx j) := by
  intro m₁ m₂ h
  cases j <;> simp only [shigaWalkChannelIdx, Prod.mk.injEq, and_true, true_and] at h <;> exact h

private lemma shigaWalkChannelIdx_disjoint {j₁ j₂ : ℕ ⊕ ℕ} (h : j₁ ≠ j₂) :
    Disjoint (Set.range (shigaWalkChannelIdx j₁)) (Set.range (shigaWalkChannelIdx j₂)) := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, rfl⟩ ⟨m₂, hm₂⟩
  cases j₁ <;> cases j₂ <;> simp only [shigaWalkChannelIdx, Prod.mk.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_false] at hm₂
  · exact h (congrArg Sum.inl hm₂.1.symm)
  · exact h (congrArg Sum.inr hm₂.1.symm)

private lemma sum_elim_shigaLim_eq_glued (j : ℕ ⊕ ℕ) (t : ℝ≥0) (z : ShigaPathSpace) :
    Sum.elim shigaLimBeta shigaLimW j t z =
      gluedWienerProcess t (fun m ↦ z.2 (shigaWalkChannelIdx j m)) := by
  cases j <;> rfl

/-- Each coordinate mode of `Sum.elim shigaLimBeta shigaLimW` is a standard real pre-Brownian
motion under `P`. -/
lemma isPreBrownianReal_sum_elim_shigaLim
    {P : Measure ShigaPathSpace}
    (hsnd : P.map Prod.snd =
      Measure.infinitePi (fun _ : ShigaWalkIdx ↦
        (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))))
    (j : ℕ ⊕ ℕ) :
    IsPreBrownianReal (Sum.elim shigaLimBeta shigaLimW j) P := by
  let W : Measure C(unitInterval, ℝ) :=
    (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))
  let proj : ShigaPathSpace → (ℕ → C(unitInterval, ℝ)) :=
    fun z m ↦ z.2 (shigaWalkChannelIdx j m)
  have hproj_meas : Measurable proj :=
    Measurable.of_eval fun m ↦ (measurable_pi_apply _).comp measurable_snd
  have hproj_map : P.map proj = Measure.infinitePi (fun _ : ℕ ↦ W) := by
    have hcomp : proj = (fun (y : ShigaWalkIdx → C(unitInterval, ℝ)) (m : ℕ) ↦
        y (shigaWalkChannelIdx j m)) ∘ Prod.snd := rfl
    rw [hcomp,
      ← Measure.map_map (Measurable.of_eval fun m ↦ measurable_pi_apply _) measurable_snd, hsnd]
    exact Measure.map_infinitePi_infinitePi_of_inj (shigaWalkChannelIdx_injective j)
  have hmp : MeasurePreserving proj P (Measure.infinitePi fun _ : ℕ ↦ W) :=
    ⟨hproj_meas, hproj_map⟩
  have hglued : IsPreBrownianReal gluedWienerProcess (Measure.infinitePi fun _ : ℕ ↦ W) :=
    (isWienerMeasure_wienerMeasure 1).isPreBrownianReal_gluedWienerProcess
  refine ⟨fun I ↦ ?_⟩
  have hcomp_I : (fun z ↦ I.restrict (Sum.elim shigaLimBeta shigaLimW j · z)) =
      (fun y ↦ I.restrict (gluedWienerProcess · y)) ∘ proj := by
    ext z t
    exact sum_elim_shigaLim_eq_glued j t.1 z
  rw [hcomp_I]
  exact (hglued.hasLaw I).comp hmp.hasLaw

/-- Every coordinate mode of `Sum.elim shigaLimBeta shigaLimW` is adapted to `shigaFiltration`. -/
lemma adapted_sum_elim_shigaLim (j : ℕ ⊕ ℕ) :
    Adapted shigaFiltration (Sum.elim shigaLimBeta shigaLimW j) := by
  intro t
  cases j with
  | inl k => exact measurable_shigaPastEval_filtration (.beta k t le_rfl)
  | inr k => exact measurable_shigaPastEval_filtration (.w k t le_rfl)

/-- Distinct modes of `Sum.elim shigaLimBeta shigaLimW` have pairwise independent increments. -/
lemma indepFun_sub_sum_elim_shigaLim_of_ne
    {P : Measure ShigaPathSpace}
    (hsnd : P.map Prod.snd =
      Measure.infinitePi (fun _ : ShigaWalkIdx ↦
        (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))))
    {j₁ j₂ : ℕ ⊕ ℕ} (hne : j₁ ≠ j₂) (s t : ℝ≥0) :
    IndepFun (Sum.elim shigaLimBeta shigaLimW j₁ t - Sum.elim shigaLimBeta shigaLimW j₁ s)
      (Sum.elim shigaLimBeta shigaLimW j₂ t - Sum.elim shigaLimBeta shigaLimW j₂ s) P := by
  let W : Measure C(unitInterval, ℝ) :=
    (wienerMeasure (1 : ℝ≥0) : Measure C(unitInterval, ℝ))
  let S₁ : Set ShigaWalkIdx := Set.range (shigaWalkChannelIdx j₁)
  let S₂ : Set ShigaWalkIdx := Set.range (shigaWalkChannelIdx j₂)
  have hdisj : Disjoint S₁ S₂ := shigaWalkChannelIdx_disjoint hne
  have hind_inf : IndepFun S₁.domRestrict S₂.domRestrict
      (Measure.infinitePi (fun _ : ShigaWalkIdx ↦ W)) :=
    TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ ↦ W) hdisj
  let g₁ : (↥S₁ → C(unitInterval, ℝ)) → ℝ := fun v ↦
    gluedWienerProcess t (fun m ↦ v ⟨shigaWalkChannelIdx j₁ m, m, rfl⟩) -
      gluedWienerProcess s (fun m ↦ v ⟨shigaWalkChannelIdx j₁ m, m, rfl⟩)
  let g₂ : (↥S₂ → C(unitInterval, ℝ)) → ℝ := fun v ↦
    gluedWienerProcess t (fun m ↦ v ⟨shigaWalkChannelIdx j₂ m, m, rfl⟩) -
      gluedWienerProcess s (fun m ↦ v ⟨shigaWalkChannelIdx j₂ m, m, rfl⟩)
  have hproj₁ : Measurable (fun (v : ↥S₁ → C(unitInterval, ℝ)) (m : ℕ) ↦
      v ⟨shigaWalkChannelIdx j₁ m, m, rfl⟩) :=
    Measurable.of_eval fun m ↦
      measurable_pi_apply (a := (⟨shigaWalkChannelIdx j₁ m, m, rfl⟩ : ↥S₁))
  have hproj₂ : Measurable (fun (v : ↥S₂ → C(unitInterval, ℝ)) (m : ℕ) ↦
      v ⟨shigaWalkChannelIdx j₂ m, m, rfl⟩) :=
    Measurable.of_eval fun m ↦
      measurable_pi_apply (a := (⟨shigaWalkChannelIdx j₂ m, m, rfl⟩ : ↥S₂))
  have hg₁ : Measurable g₁ :=
    ((measurable_gluedWienerProcess t).comp hproj₁).sub
      ((measurable_gluedWienerProcess s).comp hproj₁)
  have hg₂ : Measurable g₂ :=
    ((measurable_gluedWienerProcess t).comp hproj₂).sub
      ((measurable_gluedWienerProcess s).comp hproj₂)
  let r₁ : (ShigaWalkIdx → C(unitInterval, ℝ)) → (↥S₁ → C(unitInterval, ℝ)) :=
    S₁.domRestrict
  let r₂ : (ShigaWalkIdx → C(unitInterval, ℝ)) → (↥S₂ → C(unitInterval, ℝ)) :=
    S₂.domRestrict
  have hind_y :
      IndepFun (g₁ ∘ r₁) (g₂ ∘ r₂) (P.map Prod.snd) := by
    rw [hsnd]
    exact hind_inf.comp hg₁ hg₂
  have h1_eq : (Sum.elim shigaLimBeta shigaLimW j₁ t - Sum.elim shigaLimBeta shigaLimW j₁ s) =
      (g₁ ∘ r₁) ∘ Prod.snd := by
    ext z
    simp only [Pi.sub_apply, Function.comp_apply, g₁, r₁, Set.domRestrict_apply,
      sum_elim_shigaLim_eq_glued]
  have h2_eq : (Sum.elim shigaLimBeta shigaLimW j₂ t - Sum.elim shigaLimBeta shigaLimW j₂ s) =
      (g₂ ∘ r₂) ∘ Prod.snd := by
    ext z
    simp only [Pi.sub_apply, Function.comp_apply, g₂, r₂, Set.domRestrict_apply,
      sum_elim_shigaLim_eq_glued]
  rw [h1_eq, h2_eq, indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hdom₁ : Measurable r₁ := Measurable.of_eval fun i : ↥S₁ ↦ measurable_pi_apply i.1
  have hdom₂ : Measurable r₂ := Measurable.of_eval fun i : ↥S₂ ↦ measurable_pi_apply i.1
  have hA' : MeasurableSet ((g₁ ∘ r₁) ⁻¹' A) := (hg₁.comp hdom₁) hA
  have hB' : MeasurableSet ((g₂ ∘ r₂) ⁻¹' B) := (hg₂.comp hdom₂) hB
  have hstep := indepFun_iff_measure_inter_preimage_eq_mul.1 hind_y A B hA hB
  rw [Measure.map_apply measurable_snd (hA'.inter hB'),
    Measure.map_apply measurable_snd hA', Measure.map_apply measurable_snd hB'] at hstep
  simpa only [Set.preimage_inter, Set.preimage_comp] using hstep

private lemma norm_pi_sq_le_sum_sq {r : ℕ} (x : Fin r → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ i : Fin r, (x i) ^ 2 := by
  have hle : ‖x‖ ≤ √(∑ i : Fin r, (x i) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
  calc ‖x‖ ^ 2 ≤ (√(∑ i : Fin r, (x i) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ i : Fin r, (x i) ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))

/-- Joint independence of all finite-dimensional future Brownian increments from finite past
cylinders under any weak limit `P`. -/
private lemma indepFun_pastCyl_futCyl
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    {s t : ℝ≥0} (hst : s ≤ t)
    {m r : ℕ} (cs : Fin m → ShigaPastCoord s) (js : Fin r → ℕ ⊕ ℕ) :
    IndepFun (fun z (i : Fin m) ↦ shigaPastEval (cs i) z)
      (fun z (i : Fin r) ↦ Sum.elim shigaLimBeta shigaLimW (js i) t z -
        Sum.elim shigaLimBeta shigaLimW (js i) s z) (P : Measure ShigaPathSpace) := by
  let π_p : ShigaPathSpace → Fin m → ℝ := fun z i ↦ shigaPastEval (cs i) z
  let π_f : ShigaPathSpace → Fin r → ℝ := fun z i ↦
    Sum.elim shigaLimBeta shigaLimW (js i) t z - Sum.elim shigaLimBeta shigaLimW (js i) s z
  have hπ_p_cont : Continuous π_p := continuous_pi fun i ↦ continuous_shigaPastEval (cs i)
  have hπ_f_cont : Continuous π_f := continuous_pi fun i ↦ by
    dsimp only [π_f]
    cases js i with
    | inl k => exact (continuous_shigaLimBeta_eval k t).sub (continuous_shigaLimBeta_eval k s)
    | inr k => exact (continuous_shigaLimW_eval k t).sub (continuous_shigaLimW_eval k s)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · change IndepFun π_p π_f (P : Measure ShigaPathSpace)
    have hzero : π_f = fun _ ↦ (0 : Fin r → ℝ) := by
      ext z i; simp [π_f]
    rw [hzero, indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B _ _
    by_cases h0 : (0 : Fin r → ℝ) ∈ B <;> simp [h0]
  rw [indepFun_iff_map_prod_eq_prod_map_map hπ_p_cont.measurable.aemeasurable
    hπ_f_cont.measurable.aemeasurable]
  have : IsProbabilityMeasure ((P : Measure ShigaPathSpace).map π_p) :=
    ⟨by rw [Measure.map_apply hπ_p_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((P : Measure ShigaPathSpace).map π_f) :=
    ⟨by rw [Measure.map_apply hπ_f_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure ((P : Measure ShigaPathSpace).map (fun z ↦ (π_p z, π_f z))) :=
    ⟨by rw [Measure.map_apply (hπ_p_cont.prodMk hπ_f_cont).measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  refine Measure.eq_prod_of_integral_mul_boundedContinuousFunction fun f g ↦ ?_
  have hfg_cont : Continuous (fun p : (Fin m → ℝ) × (Fin r → ℝ) ↦ f p.1 * g p.2) :=
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  rw [integral_map (hπ_p_cont.prodMk hπ_f_cont).measurable.aemeasurable
      hfg_cont.aestronglyMeasurable,
    integral_map hπ_p_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hπ_f_cont.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  let X : ℕ → ShigaCoin → ShigaPathSpace :=
    fun n ↦ shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n
  let W_n : ℕ → (ℕ ⊕ ℕ) → ℝ≥0 → ShigaCoin → ℝ :=
    fun n ↦ Sum.elim (shigaWalkBeta b M_h n) (shigaWalkW b M_h n)
  let s_grid : ℕ → ℝ≥0 := fun n ↦
    shigaGridTime b M_h n (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1)
  let π_f_sh : ℕ → ShigaCoin → Fin r → ℝ := fun n ω i ↦
    W_n n (js i) t ω - W_n n (js i) (s_grid n) ω
  have hW_canon : ∀ n j u ω, Sum.elim shigaLimBeta shigaLimW j u (X n ω) = W_n n j u ω := by
    intro n j u ω; cases j <;> rfl
  have hW_meas : ∀ n j u, Measurable (W_n n j u) := by
    intro n j u; cases j with
    | inl k => exact measurable_shigaWalkBeta b M_h n k u
    | inr k => exact measurable_shigaWalkW b M_h n k u
  have hW_shift : ∀ n j ω,
      |W_n n j (s_grid n) ω - W_n n j s ω| ≤ √(shigaStepSize b M_h n) := by
    intro n j ω; cases j with
    | inl k => exact abs_shigaWalkBeta_sub_grid_succ_le b M_h n k s ω
    | inr k => exact abs_shigaWalkW_sub_grid_succ_le b M_h n k s ω
  have hW_mom : ∀ n j u, ∫ ω, (W_n n j u ω) ^ 2 ∂shigaCoinMeasure ≤
      rademacherBdgConst 1 * ((u : ℝ) + 1) := by
    intro n j u; cases j with
    | inl k =>
      dsimp only [W_n, Sum.elim_inl]
      simpa using shigaWalkBeta_moment_bound b M_h n k u (p := 1) le_rfl
    | inr k =>
      dsimp only [W_n, Sum.elim_inr]
      simpa using shigaWalkW_moment_bound b M_h n k u (p := 1) le_rfl
  have hW_bdd : ∀ n j u, ∃ CW : ℝ, ∀ ω, |W_n n j u ω| ≤ CW := by
    intro n j u; cases j with
    | inl k => exact ⟨_, abs_shigaWalkBeta_le b M_h n k u⟩
    | inr k => exact ⟨_, abs_shigaWalkW_le b M_h n k u⟩
  have hπ_f_sh_meas : ∀ n, Measurable (π_f_sh n) := fun n ↦
    Measurable.of_eval fun i ↦ (hW_meas n (js i) t).sub (hW_meas n (js i) (s_grid n))
  have hδ_lim : Tendsto (fun j ↦ √(shigaStepSize b M_h (φ_sub j))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ shigaStepSize b M_h n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (shigaStepSize_pos b M_h n).le) (shigaStepSize_le_inv b M_h)
        (tendsto_one_div_add_atTop_nhds_zero_nat)
    have h2 : Tendsto ((fun x : ℝ ↦ √x) ∘ (fun n ↦ shigaStepSize b M_h n) ∘ φ_sub)
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp (h1.comp hφ_mono.tendsto_atTop)
    exact h2
  -- Step 1: L¹ convergence of g(π_f(X n)) - g(π_f_sh n) to 0
  have hL1_shift : Tendsto (fun j ↦ ∫ ω,
      |g (π_f (X (φ_sub j) ω)) - g (π_f_sh (φ_sub j) ω)|
        ∂shigaCoinMeasure) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C_tail : ℝ := (r : ℝ) * (2 * rademacherBdgConst 1 * ((t : ℝ) + 1) +
      2 * rademacherBdgConst 1 * ((s : ℝ) + 1))
    have hCtail0 : 0 ≤ C_tail := by
      have : 0 ≤ rademacherBdgConst 1 := by
        have h := shigaWalkBeta_moment_bound b M_h 0 0 0 (p := 1) le_rfl
        simp only [mul_one, NNReal.coe_zero, zero_add, pow_one] at h
        have h0 : 0 ≤ ∫ ω, (shigaWalkBeta b M_h 0 0 0 ω) ^ 2 ∂shigaCoinMeasure :=
          integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      positivity
    let R : ℝ := max 1 (√(4 * (‖g‖ + 1) * (C_tail + 1) / ε))
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hRsq : 4 * (‖g‖ + 1) * (C_tail + 1) / ε ≤ R ^ 2 := by
      have h1 : √(4 * (‖g‖ + 1) * (C_tail + 1) / ε) ≤ R := le_max_right _ _
      calc 4 * (‖g‖ + 1) * (C_tail + 1) / ε
          = (√(4 * (‖g‖ + 1) * (C_tail + 1) / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have huc := (isCompact_closedBall (0 : Fin r → ℝ) (R + 1)).uniformContinuousOn_of_continuous
      g.continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := huc (ε / 2) (by linarith)
    let η : ℝ := min 1 η₀
    have hη_pos : 0 < η := lt_min zero_lt_one hη₀_pos
    obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.1 hδ_lim) η hη_pos
    refine ⟨J, fun j hj ↦ ?_⟩
    set n : ℕ := φ_sub j
    have hδ_lt : √(shigaStepSize b M_h n) < η := by
      have := hJ j hj
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    have hdist_le : ∀ ω,
        dist (π_f (X n ω)) (π_f_sh n ω) ≤ √(shigaStepSize b M_h n) := fun ω ↦ by
      refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i ↦ ?_
      rw [Real.dist_eq]
      have heq : π_f (X n ω) i - π_f_sh n ω i =
          W_n n (js i) (s_grid n) ω - W_n n (js i) s ω := by
        simp only [π_f, π_f_sh, hW_canon]; ring
      rw [heq]
      exact hW_shift n (js i) ω
    have hsq_int : ∀ i : Fin r,
        Integrable (fun ω ↦ (π_f (X n ω) i) ^ 2) shigaCoinMeasure := by
      intro i
      obtain ⟨Ct, hCt⟩ := hW_bdd n (js i) t
      obtain ⟨Cs, hCs⟩ := hW_bdd n (js i) s
      have hmeas_i : Measurable (fun ω ↦ π_f (X n ω) i) := by
        have hfun : (fun ω ↦ π_f (X n ω) i) =
            fun ω ↦ W_n n (js i) t ω - W_n n (js i) s ω :=
          funext fun ω ↦ by simp only [π_f, hW_canon]
        rw [hfun]
        exact (hW_meas n (js i) t).sub (hW_meas n (js i) s)
      refine shiga_integrable_sq_of_bdd hmeas_i (C := Ct + Cs) fun ω ↦ ?_
      simp only [π_f, hW_canon]
      exact (abs_sub _ _).trans (add_le_add (hCt ω) (hCs ω))
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin r, (π_f (X n ω) i) ^ 2) shigaCoinMeasure :=
      integrable_finsetSum Finset.univ fun i _ ↦ hsq_int i
    have hsum_bd :
        ∫ ω, (∑ i : Fin r, (π_f (X n ω) i) ^ 2) ∂shigaCoinMeasure ≤ C_tail := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hsq_int i]
      calc ∑ i : Fin r, ∫ ω, (π_f (X n ω) i) ^ 2 ∂shigaCoinMeasure
          ≤ ∑ _i : Fin r, (2 * rademacherBdgConst 1 * ((t : ℝ) + 1) +
              2 * rademacherBdgConst 1 * ((s : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            obtain ⟨Ct, hCt⟩ := hW_bdd n (js i) t
            obtain ⟨Cs, hCs⟩ := hW_bdd n (js i) s
            have ht2 := shiga_integrable_sq_of_bdd (hW_meas n (js i) t) hCt
            have hs2 := shiga_integrable_sq_of_bdd (hW_meas n (js i) s) hCs
            calc ∫ ω, (π_f (X n ω) i) ^ 2 ∂shigaCoinMeasure
                ≤ ∫ ω, (2 * (W_n n (js i) t ω) ^ 2 + 2 * (W_n n (js i) s ω) ^ 2)
                    ∂shigaCoinMeasure := by
                  refine integral_mono (hsq_int i) ((ht2.const_mul 2).add (hs2.const_mul 2))
                    fun ω ↦ ?_
                  simp only [π_f, hW_canon]
                  nlinarith [sq_nonneg (W_n n (js i) t ω + W_n n (js i) s ω)]
              _ = 2 * (∫ ω, (W_n n (js i) t ω) ^ 2 ∂shigaCoinMeasure) +
                  2 * (∫ ω, (W_n n (js i) s ω) ^ 2 ∂shigaCoinMeasure) := by
                  rw [integral_add (ht2.const_mul 2) (hs2.const_mul 2),
                    integral_const_mul, integral_const_mul]
              _ ≤ 2 * (rademacherBdgConst 1 * ((t : ℝ) + 1)) +
                  2 * (rademacherBdgConst 1 * ((s : ℝ) + 1)) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hW_mom n (js i) t) zero_le_two)
                    (mul_le_mul_of_nonneg_left (hW_mom n (js i) s) zero_le_two)
              _ = _ := by ring
        _ = C_tail := by simp [C_tail]; ring
    have hdiff_int :
        Integrable (fun ω ↦ |g (π_f (X n ω)) - g (π_f_sh n ω)|) shigaCoinMeasure :=
      (shiga_integrable_of_bdd_meas
        ((g.continuous.measurable.comp (hπ_f_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))).sub
          (g.continuous.measurable.comp (hπ_f_sh_meas n)))
        (C := 2 * ‖g‖) fun ω ↦ by
          calc |g (π_f (X n ω)) - g (π_f_sh n ω)|
              ≤ |g (π_f (X n ω))| + |g (π_f_sh n ω)| := abs_sub _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            _ = 2 * ‖g‖ := by ring).abs
    have hpt : ∀ ω, |g (π_f (X n ω)) - g (π_f_sh n ω)| ≤
        ε / 2 + (2 * ‖g‖ / R ^ 2) * ∑ i : Fin r, (π_f (X n ω) i) ^ 2 := fun ω ↦ by
      by_cases hnorm : ‖π_f (X n ω)‖ ≤ R
      · have hmem1 : π_f (X n ω) ∈ Metric.closedBall (0 : Fin r → ℝ) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hmem2 : π_f_sh n ω ∈ Metric.closedBall (0 : Fin r → ℝ) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri := dist_triangle (π_f_sh n ω) (π_f (X n ω)) 0
          rw [dist_zero_right, dist_zero_right, dist_comm (π_f_sh n ω)] at htri
          have hstep_le : dist (π_f (X n ω)) (π_f_sh n ω) ≤ 1 :=
            (hdist_le ω).trans (hδ_lt.le.trans (min_le_left _ _))
          linarith
        have hlt_η₀ : dist (π_f (X n ω)) (π_f_sh n ω) < η₀ :=
          (hdist_le ω).trans_lt (hδ_lt.trans_le (min_le_right _ _))
        have hg_lt : |g (π_f (X n ω)) - g (π_f_sh n ω)| < ε / 2 := by
          simpa [Real.dist_eq] using hη₀ _ hmem1 _ hmem2 hlt_η₀
        have hnn : 0 ≤ (2 * ‖g‖ / R ^ 2) * ∑ i : Fin r, (π_f (X n ω) i) ^ 2 :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        linarith
      · replace hnorm : R < ‖π_f (X n ω)‖ := not_le.mp hnorm
        have h1 : 1 ≤ (∑ i : Fin r, (π_f (X n ω) i) ^ 2) / R ^ 2 := by
          rw [one_le_div (pow_pos hRpos 2)]
          exact (pow_le_pow_left₀ hRpos.le hnorm.le 2).trans (norm_pi_sq_le_sum_sq _)
        have h2 : |g (π_f (X n ω)) - g (π_f_sh n ω)| ≤ 2 * ‖g‖ := by
          calc _ ≤ |g (π_f (X n ω))| + |g (π_f_sh n ω)| := abs_sub _ _
            _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
            _ = 2 * ‖g‖ := by ring
        have h3 : 2 * ‖g‖ ≤ (2 * ‖g‖ / R ^ 2) * ∑ i : Fin r, (π_f (X n ω) i) ^ 2 := by
          have hr : (2 * ‖g‖ / R ^ 2) * ∑ i : Fin r, (π_f (X n ω) i) ^ 2 =
              (2 * ‖g‖) * ((∑ i : Fin r, (π_f (X n ω) i) ^ 2) / R ^ 2) := by ring
          rw [hr]
          exact le_mul_of_one_le_right (by positivity) h1
        linarith
    have hint_le : ∫ ω, |g (π_f (X n ω)) - g (π_f_sh n ω)| ∂shigaCoinMeasure ≤
        ε / 2 + (2 * ‖g‖ / R ^ 2) * C_tail := by
      calc ∫ ω, |g (π_f (X n ω)) - g (π_f_sh n ω)| ∂shigaCoinMeasure
          ≤ ∫ ω, (ε / 2 + (2 * ‖g‖ / R ^ 2) * ∑ i : Fin r, (π_f (X n ω) i) ^ 2)
              ∂shigaCoinMeasure :=
            integral_mono hdiff_int ((integrable_const _).add (hsum_int.const_mul _)) hpt
        _ = ε / 2 + (2 * ‖g‖ / R ^ 2) *
              ∫ ω, (∑ i : Fin r, (π_f (X n ω) i) ^ 2) ∂shigaCoinMeasure := by
            rw [integral_add (integrable_const _) (hsum_int.const_mul _),
              integral_const, integral_const_mul]
            simp [Measure.real]
        _ ≤ ε / 2 + (2 * ‖g‖ / R ^ 2) * C_tail :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_bd (by positivity))
    have h2nd_lt : (2 * ‖g‖ / R ^ 2) * C_tail < ε / 2 := by
      have hnum : 2 * ‖g‖ * C_tail < 2 * (‖g‖ + 1) * (C_tail + 1) := by
        nlinarith [norm_nonneg g]
      have hR2_pos : 0 < R ^ 2 := pow_pos hRpos 2
      have hε2 : 2 * (‖g‖ + 1) * (C_tail + 1) ≤ (ε / 2) * R ^ 2 := by
        have hmul := (div_le_iff₀ hε).1 hRsq
        linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hR2_pos]
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    linarith
  -- Step 2: weak limits of LHS, f-factor, g-factor
  let F_bcf : ShigaPathSpace →ᵇ ℝ := f.compContinuous ⟨π_p, hπ_p_cont⟩
  let G_bcf : ShigaPathSpace →ᵇ ℝ := g.compContinuous ⟨π_f, hπ_f_cont⟩
  have hX_meas : ∀ j, AEMeasurable (X (φ_sub j)) shigaCoinMeasure := fun j ↦
    (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd
      (φ_sub j)).aemeasurable
  have hlim_fg : Tendsto
      (fun j ↦ ∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f (X (φ_sub j) ω))
        ∂shigaCoinMeasure)
      atTop (𝓝 (∫ z, f (π_p z) * g (π_f z) ∂(P : Measure ShigaPathSpace))) := by
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) (F_bcf * G_bcf)
    refine h1.congr fun j ↦ ?_
    exact integral_map (hX_meas j) (F_bcf * G_bcf).continuous.aestronglyMeasurable
  have hlim_f : Tendsto (fun j ↦ ∫ ω, f (π_p (X (φ_sub j) ω)) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, f (π_p z) ∂(P : Measure ShigaPathSpace))) := by
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) F_bcf
    refine h1.congr fun j ↦ ?_
    exact integral_map (hX_meas j) F_bcf.continuous.aestronglyMeasurable
  have hlim_g : Tendsto (fun j ↦ ∫ ω, g (π_f (X (φ_sub j) ω)) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, g (π_f z) ∂(P : Measure ShigaPathSpace))) := by
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hweak) G_bcf
    refine h1.congr fun j ↦ ?_
    exact integral_map (hX_meas j) G_bcf.continuous.aestronglyMeasurable
  -- Step 3: shifted pre-limit integrals factor by past-future coin independence
  have hlim_g_sh : Tendsto (fun j ↦ ∫ ω, g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure) atTop
      (𝓝 (∫ z, g (π_f z) ∂(P : Measure ShigaPathSpace))) := by
    have hdiff_zero : Tendsto (fun j ↦ (∫ ω, g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure) -
        ∫ ω, g (π_f (X (φ_sub j) ω)) ∂shigaCoinMeasure) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_) hL1_shift
      set n : ℕ := φ_sub j
      have hg1 : Integrable (fun ω ↦ g (π_f (X n ω))) shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (g.continuous.measurable.comp (hπ_f_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)))
          (fun ω ↦ g.norm_coe_le_norm _)
      have hg2 : Integrable (fun ω ↦ g (π_f_sh n ω)) shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (g.continuous.measurable.comp (hπ_f_sh_meas n))
          (fun ω ↦ g.norm_coe_le_norm _)
      rw [Real.norm_eq_abs, abs_sub_comm, ← integral_sub hg1 hg2]
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun ω ↦ g (π_f (X n ω)) - g (π_f_sh n ω))
    simpa [sub_add_cancel] using hdiff_zero.add hlim_g
  have hlim_fg_sh : Tendsto
      (fun j ↦ ∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure)
      atTop (𝓝 (∫ z, f (π_p z) * g (π_f z) ∂(P : Measure ShigaPathSpace))) := by
    have hdiff_zero : Tendsto (fun j ↦
        (∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure) -
        ∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f (X (φ_sub j) ω)) ∂shigaCoinMeasure)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
        (by simpa [mul_zero] using hL1_shift.const_mul ‖f‖)
      set n : ℕ := φ_sub j
      have hf_m : Measurable (fun ω ↦ f (π_p (X n ω))) :=
        f.continuous.measurable.comp (hπ_p_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n))
      have hg1 : Integrable (fun ω ↦ g (π_f (X n ω))) shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (g.continuous.measurable.comp (hπ_f_cont.measurable.comp
          (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd n)))
          (fun ω ↦ g.norm_coe_le_norm _)
      have hg2 : Integrable (fun ω ↦ g (π_f_sh n ω)) shigaCoinMeasure :=
        shiga_integrable_of_bdd_meas (g.continuous.measurable.comp (hπ_f_sh_meas n))
          (fun ω ↦ g.norm_coe_le_norm _)
      have hsub := shiga_abs_integral_mul_sub_le hf_m (fun ω ↦ f.norm_coe_le_norm _) hg2 hg1
      rw [Real.norm_eq_abs]
      refine hsub.trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg f))
      exact integral_congr_ae (.of_forall fun ω ↦ abs_sub_comm _ _)
    simpa [sub_add_cancel] using hdiff_zero.add hlim_fg
  have hlim_prod : Tendsto (fun j ↦ ∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f_sh (φ_sub j) ω)
      ∂shigaCoinMeasure) atTop
      (𝓝 ((∫ z, f (π_p z) ∂(P : Measure ShigaPathSpace)) *
        ∫ z, g (π_f z) ∂(P : Measure ShigaPathSpace))) := by
    have hprod_ev : ∀ᶠ j in atTop,
        ∫ ω, f (π_p (X (φ_sub j) ω)) * g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure =
          (∫ ω, f (π_p (X (φ_sub j) ω)) ∂shigaCoinMeasure) *
            ∫ ω, g (π_f_sh (φ_sub j) ω) ∂shigaCoinMeasure := by
      have hts_pos : (0 : ℝ) < (t : ℝ) - (s : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hlt)
      have hstep_zero : Tendsto (fun j ↦ shigaStepSize b M_h (φ_sub j)) atTop (𝓝 0) :=
        (squeeze_zero (fun n ↦ (shigaStepSize_pos b M_h n).le) (shigaStepSize_le_inv b M_h)
          tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
      filter_upwards [hstep_zero.eventually (gt_mem_nhds hts_pos)] with j hδ_lt
      set n : ℕ := φ_sub j
      set m_s : ℕ := ⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ + 1
      have hs_grid_le : s_grid n ≤ t := by
        rw [← NNReal.coe_le_coe]
        have hNpos : (0 : ℝ) < (shigaStepsPerUnit b M_h n : ℝ) :=
          Nat.cast_pos.2 (shigaStepsPerUnit_pos b M_h n)
        have h1 : (s_grid n : ℝ) = (m_s : ℝ) * shigaStepSize b M_h n := rfl
        have h2 : (⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤
            (shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ) :=
          Nat.floor_le (mul_nonneg hNpos.le s.2)
        have hNδ : (shigaStepsPerUnit b M_h n : ℝ) * shigaStepSize b M_h n = 1 := by
          rw [shigaStepSize_eq_inv]; exact mul_inv_cancel₀ hNpos.ne'
        have h3 : (s_grid n : ℝ) ≤ (s : ℝ) + shigaStepSize b M_h n := by
          rw [h1]
          push_cast [m_s]
          calc ((⌊(shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1) *
                shigaStepSize b M_h n
              ≤ ((shigaStepsPerUnit b M_h n : ℝ) * (s : ℝ) + 1) * shigaStepSize b M_h n :=
                mul_le_mul_of_nonneg_right (by linarith) (shigaStepSize_pos b M_h n).le
            _ = ((shigaStepsPerUnit b M_h n : ℝ) * shigaStepSize b M_h n) * (s : ℝ) +
                  shigaStepSize b M_h n := by ring
            _ = (s : ℝ) + shigaStepSize b M_h n := by rw [hNδ, one_mul]
        linarith
      have hfp := factorsThroughSet_cylinder_canonMap (γ := γ) hu₀_cont hu₀_nn b hh_meas
        hh_bdd n cs f
      have hff : FactorsThroughSet (shigaFutureSet m_s) (fun ω ↦ g (π_f_sh n ω)) := by
        have hcomp : ∀ i : Fin r,
            FactorsThroughSet (shigaFutureSet m_s) (fun ω ↦ π_f_sh n ω i) := by
          intro i
          cases hj_i : js i with
          | inl k =>
            simpa only [π_f_sh, W_n, s_grid, m_s, hj_i, Sum.elim_inl] using
              factorsThroughSet_shigaWalkBeta_future_sub b M_h n k m_s hs_grid_le
          | inr k =>
            simpa only [π_f_sh, W_n, s_grid, m_s, hj_i, Sum.elim_inr] using
              factorsThroughSet_shigaWalkW_future_sub b M_h n k m_s hs_grid_le
        choose H hHm hHeq using hcomp
        have htuple : FactorsThroughSet (shigaFutureSet m_s) (π_f_sh n) :=
          ⟨fun v i ↦ H i v, Measurable.of_eval hHm, by ext ω i; exact congrFun (hHeq i) ω⟩
        exact htuple.comp g.continuous.measurable
      have hind := hfp.indepFun (disjoint_shigaPastSet_shigaFutureSet m_s) hff
      exact hind.integral_fun_mul_eq_mul_integral
        hfp.measurable.aestronglyMeasurable hff.measurable.aestronglyMeasurable
    exact (hlim_f.mul hlim_g_sh).congr' (hprod_ev.mono fun j hj ↦ hj.symm)
  exact tendsto_nhds_unique hlim_fg_sh hlim_prod

/-- Joint independence of all future increments of `Sum.elim shigaLimBeta shigaLimW` from
`shigaFiltration s`. -/
lemma indep_pi_sub_shigaFiltration
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (.comap (fun z (j : ℕ ⊕ ℕ) ↦ Sum.elim shigaLimBeta shigaLimW j t z -
      Sum.elim shigaLimBeta shigaLimW j s z) inferInstance) (shigaFiltration s)
      (P : Measure ShigaPathSpace) := by
  let W_inc : ShigaPathSpace → (ℕ ⊕ ℕ) → ℝ := fun z j ↦
    Sum.elim shigaLimBeta shigaLimW j t z - Sum.elim shigaLimBeta shigaLimW j s z
  have hW_inc_cont : Continuous W_inc := continuous_pi fun j ↦ by
    cases j with
    | inl k => exact (continuous_shigaLimBeta_eval k t).sub (continuous_shigaLimBeta_eval k s)
    | inr k => exact (continuous_shigaLimW_eval k t).sub (continuous_shigaLimW_eval k s)
  let C_fut : Set (Set ShigaPathSpace) :=
    {A | ∃ (r : ℕ) (js : Fin r → ℕ ⊕ ℕ) (E : Set (Fin r → ℝ)),
      IsClosed E ∧ A = (fun z i ↦ W_inc z (js i)) ⁻¹' E}
  have hC_fut_pi : IsPiSystem C_fut := by
    rintro A₁ ⟨r₁, js₁, E₁, hE₁, rfl⟩ A₂ ⟨r₂, js₂, E₂, hE₂, rfl⟩ _
    let js : Fin (r₁ + r₂) → ℕ ⊕ ℕ := Fin.append js₁ js₂
    let p₁ : (Fin (r₁ + r₂) → ℝ) → (Fin r₁ → ℝ) :=
      fun x i ↦ x (Fin.castAdd r₂ i)
    let p₂ : (Fin (r₁ + r₂) → ℝ) → (Fin r₂ → ℝ) :=
      fun x j ↦ x (Fin.natAdd r₁ j)
    refine ⟨r₁ + r₂, js, p₁ ⁻¹' E₁ ∩ p₂ ⁻¹' E₂,
      (hE₁.preimage (continuous_pi fun _ ↦ continuous_apply _)).inter
        (hE₂.preimage (continuous_pi fun _ ↦ continuous_apply _)), ?_⟩
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, p₁, p₂, js,
      Fin.append_left, Fin.append_right]
  have hC_fut_gen : MeasurableSpace.comap W_inc inferInstance =
      MeasurableSpace.generateFrom C_fut := by
    refine le_antisymm ?_ ?_
    · change MeasurableSpace.comap W_inc (⨆ j : ℕ ⊕ ℕ,
        MeasurableSpace.comap (fun x : (ℕ ⊕ ℕ) → ℝ ↦ x j) inferInstance) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun j ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have hborel : (inferInstance : MeasurableSpace ℝ) =
          MeasurableSpace.generateFrom {F : Set ℝ | IsClosed F} := by
        rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_isClosed]
      rw [hborel, MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨F, hF, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨1, fun _ ↦ j, (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' F,
        hF.preimage (continuous_apply 0), ?_⟩
      ext z; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro A ⟨r, js, E, hE, rfl⟩
      have hproj : Measurable (fun x : (ℕ ⊕ ℕ) → ℝ ↦ fun i : Fin r ↦ x (js i)) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply (js i)
      exact ⟨(fun x : (ℕ ⊕ ℕ) → ℝ ↦ fun i : Fin r ↦ x (js i)) ⁻¹' E,
        hproj hE.measurableSet, rfl⟩
  refine IndepSets.indep hW_inc_cont.measurable.comap_le (shigaFiltration.le s)
    hC_fut_pi (isPiSystem_shigaPastClosedCyl s) hC_fut_gen
    (shigaFiltration_eq_generateFrom_closedCyl s) ?_
  rintro A B ⟨r, js, E, hE, rfl⟩ ⟨m, cs, D, hD, rfl⟩
  have hind := indepFun_pastCyl_futCyl hu₀_cont hu₀_nn b hh_meas hh_bdd hφ_mono hweak hst cs js
  have hmul := indepFun_iff_measure_inter_preimage_eq_mul.1 hind D E
    hD.measurableSet hE.measurableSet
  rw [Set.inter_comm, mul_comm] at hmul
  exact .of_forall fun _ ↦ hmul

/-- **Full cylindrical filtered pre-Brownian property** of `(shigaLimBeta, shigaLimW)` relative to
`shigaFiltration` under any weak limit law `P`. -/
theorem isCylindricalPreBrownian_shigaLim
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P)) :
    IsCylindricalPreBrownian shigaFiltration (Sum.elim shigaLimBeta shigaLimW)
      (P : Measure ShigaPathSpace) := by
  have hsnd := shiga_map_snd_eq_infinitePi hu₀_cont hu₀_nn b hh_meas hh_bdd hφ_mono hweak
  exact ⟨fun j ↦ isPreBrownianReal_sum_elim_shigaLim hsnd j,
    fun j ↦ adapted_sum_elim_shigaLim j,
    fun _ _ hst ↦ indep_pi_sub_shigaFiltration hu₀_cont hu₀_nn b hh_meas hh_bdd
      hφ_mono hweak hst,
    fun _ _ hne s t _ ↦ indepFun_sub_sum_elim_shigaLim_of_ne hsnd hne s t⟩

end CylindricalBrownian

end ProbabilityTheory.Shiga
