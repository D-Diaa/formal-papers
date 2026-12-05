module

public import PaperLib.Analysis.LectureErgodicTransformations.ProductMixing
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm
public import PaperLib.Dynamics.NilfactorGowers.HostKraSeminorm
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Probability.Kernel.Condexp

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Host–Kra Cubic Measures, Dynamical Uniformity Seminorms, and Characteristic Factors

Foundations (under standard Lean axioms) for invertible measure-preserving transformations `T : X ≃ᵐ
X`, factor
sub-$\sigma$-algebras, multiple ergodic averages, $L^2$-characteristic factors, the inductive
Host–Kra cubic probability measures $\mu^{[k]}$ on $X^{\{0, 1\}^k}$, the cubic uniformity
seminorms $\|f\|_{U^k(X, \mu, T)}$, and weak-mixing collapse to independent product measures.

## Main declarations
- `MeasureTheory.zpow_natCast_apply`, `MeasureTheory.measurable_zpow_measurableEquiv`,
  `MeasureTheory.measurePreserving_zpow_of_measurableEquiv`.
- `MeasureTheory.IsFactorSubSigmaAlgebra`, `MeasureTheory.condExp_comp_ae_eq`,
  `MeasureTheory.multipleErgodicAverage`, `MeasureTheory.IsCharacteristicFactorL2`.
- `MeasureTheory.cubeDiagMap`, `MeasureTheory.cubeDiagEquiv`,
  `MeasureTheory.cubeJoinMeasurableEquiv`, `MeasureTheory.hostKraStepKernel`,
  `MeasureTheory.hostKraStepMeasure`, `MeasureTheory.hostKraCubeMeasure`,
  `MeasureTheory.eq_hostKraCubeMeasure_succ_of_integral_mul`,
  `MeasureTheory.map_eval_hostKraCubeMeasure`,
  `MeasureTheory.measurePreserving_cubeDiagMap_hostKraCubeMeasure`.
- `MeasureTheory.hostKraCubicProd`, `MeasureTheory.hostKraCubicIntegral`,
  `MeasureTheory.hostKraCubicSeminorm`, `MeasureTheory.hostKraCubicSeminorm_mono`,
  `MeasureTheory.hostKraCubicSeminorm_le_eLpNormEssSup`,
  `MeasureTheory.hostKraCubicSeminorm_pow_le_l1_mul_linf`.
- `MeasureTheory.hostKraCubeMeasure_eq_pi_of_isWeaklyMixing`,
  `MeasureTheory.hostKraCubicSeminorm_eq_norm_integral_of_isWeaklyMixing`.
-/

@[expose] public section

open Filter Function ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace MeasureTheory

/-! ### 1. Integer Iterates of Bimeasurable Bijections -/
section MeasurableEquivZPow
variable {X : Type*} [MeasurableSpace X]

/-- Nonnegative integer powers of a bimeasurable bijection agree with natural-number iteration. -/
theorem zpow_natCast_apply (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    (T.toEquiv ^ (n : ℤ)) x = T^[n] x := by simp [Equiv.Perm.coe_pow]

/-- Every integer power of a bimeasurable bijection is measurable. -/
theorem measurable_zpow_measurableEquiv (T : X ≃ᵐ X) (m : ℤ) : Measurable (⇑(T.toEquiv ^ m)) := by
  cases m with
  | ofNat n => simpa [Equiv.Perm.coe_pow] using T.measurable.iterate n
  | negSucc n => simpa [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow] using
      T.symm.measurable.iterate (n + 1)

/-- Every integer power of a measure-preserving bimeasurable bijection preserves the measure. -/
theorem measurePreserving_zpow_of_measurableEquiv {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) (m : ℤ) : MeasurePreserving (⇑(T.toEquiv ^ m)) μ μ := by
  cases m with
  | ofNat n => simpa [Equiv.Perm.coe_pow] using hT.iterate n
  | negSucc n => simpa [zpow_negSucc, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow] using
      (hT.symm T).iterate (n + 1)
end MeasurableEquivZPow

/-! ### 2. Factor Sub-$\sigma$-Algebras, Multiple Ergodic Averages, and Characteristic Factors -/
section FactorSubSigmaAlgebras
variable {X : Type*}

/-- A sub-$\sigma$-algebra $m \le m_0$ is a $T$-factor sub-$\sigma$-algebra on $(X, \mu, T)$ if
$T^{-1} m = m$ up to $\mu$-null sets. -/
def IsFactorSubSigmaAlgebra (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    (μ : Measure X) (T : X → X) : Prop :=
  m ≤ m₀ ∧ (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ (T ⁻¹' A : Set X) =ᵐ[μ] B) ∧
    (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] (T ⁻¹' B : Set X))

lemma isFactorSubSigmaAlgebra_def (m : MeasurableSpace X) [m₀ : MeasurableSpace X] (μ : Measure X)
    (T : X → X) : IsFactorSubSigmaAlgebra m μ T = (m ≤ m₀ ∧
      (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ (T ⁻¹' A : Set X) =ᵐ[μ] B) ∧
      (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] (T ⁻¹' B : Set X))) := rfl

@[simp, grind =] lemma isFactorSubSigmaAlgebra_iff (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    (μ : Measure X) (T : X → X) : IsFactorSubSigmaAlgebra m μ T ↔ (m ≤ m₀ ∧
      (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ (T ⁻¹' A : Set X) =ᵐ[μ] B) ∧
      (∀ A, MeasurableSet[m] A → ∃ B, MeasurableSet[m] B ∧ A =ᵐ[μ] (T ⁻¹' B : Set X))) := Iff.rfl

lemma IsFactorSubSigmaAlgebra.le {m : MeasurableSpace X} [m₀ : MeasurableSpace X]
    {μ : Measure X} {T : X → X} (h : IsFactorSubSigmaAlgebra m μ T) : m ≤ m₀ := h.1

/-- The trivial sub-$\sigma$-algebra $\bot$ is a $T$-factor sub-$\sigma$-algebra. -/
theorem isFactorSubSigmaAlgebra_bot [MeasurableSpace X] (μ : Measure X) (T : X → X) :
    IsFactorSubSigmaAlgebra ⊥ μ T := by
  refine ⟨bot_le, fun A hA ↦ ⟨A, hA, ?_⟩, fun A hA ↦ ⟨A, hA, ?_⟩⟩ <;>
    (rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> rfl)

/-- The ambient $\sigma$-algebra $m_0$ is a $T$-factor sub-$\sigma$-algebra for any
bimeasurable bijection $T : X \simeq^m X$. -/
theorem isFactorSubSigmaAlgebra_top [m₀ : MeasurableSpace X] (μ : Measure X) (T : X ≃ᵐ X) :
    IsFactorSubSigmaAlgebra m₀ μ T :=
  ⟨le_rfl, fun A hA ↦ ⟨T ⁻¹' A, T.measurable hA, by rfl⟩,
    fun A hA ↦ ⟨T.symm ⁻¹' A, T.symm.measurable hA, by
      rw [← Set.preimage_comp, T.symm_comp_self, Set.preimage_id]⟩⟩

/-- The invariant sub-$\sigma$-algebra `MeasurableSpace.invariants T` is a $T$-factor
sub-$\sigma$-algebra. -/
theorem isFactorSubSigmaAlgebra_invariants [MeasurableSpace X] (μ : Measure X) (T : X → X) :
    IsFactorSubSigmaAlgebra (MeasurableSpace.invariants T) μ T :=
  ⟨MeasurableSpace.invariants_le T, fun A hA ↦ ⟨A, hA, by rw [hA.2]⟩,
    fun A hA ↦ ⟨A, hA, by rw [hA.2]⟩⟩

private lemma exists_stronglyMeasurable_comp_simpleFunc {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] {μ : Measure X} {T : X → X} (hm : IsFactorSubSigmaAlgebra m μ T)
    (φ : @SimpleFunc X m ℂ) : ∃ h : X → ℂ, StronglyMeasurable[m] h ∧ (⇑φ ∘ T : X → ℂ) =ᵐ[μ] h := by
  refine @SimpleFunc.induction X ℂ m _
    (fun ψ ↦ ∃ h : X → ℂ, StronglyMeasurable[m] h ∧ (⇑ψ ∘ T : X → ℂ) =ᵐ[μ] h)
    (fun c s hs ↦ ?_) (fun _ _ _ ⟨h₁, hh₁m, hh₁⟩ ⟨h₂, hh₂m, hh₂⟩ ↦
      ⟨h₁ + h₂, hh₁m.add hh₂m, hh₁.add hh₂⟩) φ
  obtain ⟨B, hBm, hBae⟩ := hm.2.1 s hs
  refine ⟨B.indicator fun _ ↦ c, stronglyMeasurable_const.indicator hBm, ?_⟩
  rw [show (⇑(@SimpleFunc.piecewise X ℂ m s hs (@SimpleFunc.const X ℂ m c)
      (@SimpleFunc.const X ℂ m 0)) ∘ T : X → ℂ) = (T ⁻¹' s).indicator (fun _ ↦ c) by
    ext x; classical simp [SimpleFunc.coe_piecewise, Set.indicator_apply]]
  filter_upwards [hBae] with x hx
  by_cases hxs : x ∈ T ⁻¹' s <;> simp [hxs, hx.mp, mt hx.mpr]

private lemma aestronglyMeasurable_comp_of_isFactorSubSigmaAlgebra {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] {μ : Measure X} {T : X → X} (hm : IsFactorSubSigmaAlgebra m μ T)
    {g : X → ℂ} (hg : StronglyMeasurable[m] g) : @AEStronglyMeasurable X ℂ _ m m₀ (g ∘ T) μ := by
  choose h hh_meas hh_ae using fun n : ℕ ↦
    exists_stronglyMeasurable_comp_simpleFunc hm (hg.approx n)
  let S : Set X := {x : X | CauchySeq (fun n : ℕ ↦ h n x)}
  have hSm : MeasurableSet[m] S := by
    rw [show S = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n),
        {x : X | dist (h n x) (h N x) < (1 : ℝ) / ((k : ℝ) + 1)} by
      ext x; simp only [S, Set.mem_ofPred_eq, Metric.cauchySeq_iff', Set.mem_iInter, Set.mem_iUnion]
      refine ⟨fun hc k ↦ hc _ (by positivity), fun hc ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; obtain ⟨N, hN⟩ := hc k
      exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_lt ((hh_meas n).dist (hh_meas N)).measurable measurable_const
  let hLim : X → ℂ := fun x ↦ by
    classical exact if hx : x ∈ S then Classical.choose (cauchySeq_tendsto_of_complete hx) else 0
  have hpt (x : X) : Tendsto (fun n : ℕ ↦ S.indicator (h n) x) atTop (nhds (hLim x)) := by
    classical by_cases hx : x ∈ S
    · simpa only [S.indicator_of_mem hx, hLim, hx, ↓reduceDIte] using
        Classical.choose_spec (cauchySeq_tendsto_of_complete hx)
    · simp only [S.indicator_of_notMem hx, hLim, hx, ↓reduceDIte, tendsto_const_nhds]
  refine ⟨hLim, @stronglyMeasurable_of_tendsto X ℂ ℕ m _ _ atTop _ _ (fun n ↦ S.indicator (h n))
    hLim (fun n ↦ (hh_meas n).indicator hSm) (tendsto_pi_nhds.mpr hpt), ?_⟩
  filter_upwards [ae_all_iff.mpr hh_ae] with x hx
  have htend : Tendsto (fun n : ℕ ↦ h n x) atTop (nhds (g (T x))) :=
    (hg.tendsto_approx (T x)).congr fun n ↦ hx n
  exact tendsto_nhds_unique (by
    simp only [S.indicator_of_mem htend.cauchySeq, Function.comp_apply]; exact htend) (hpt x)

/-- On any finite measure space $(X, \mu)$ with measure-preserving $T : X \to X$ and $T$-factor
sub-$\sigma$-algebra $m$, conditional expectation $\mathbb{E}_\mu[\cdot \mid m]$ intertwines
composition with $T$ almost everywhere for every integrable $f : X \to \mathbb{C}$. -/
theorem condExp_comp_ae_eq {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ)
    (hm : IsFactorSubSigmaAlgebra m μ T) {f : X → ℂ} (hf : Integrable f μ) :
    (fun x ↦ μ[f | m] (T x)) =ᵐ[μ] μ[fun x ↦ f (T x) | m] := by
  have : SigmaFinite (μ.trim hm.le) := (isFiniteMeasure_trim hm.le).toSigmaFinite
  refine ae_eq_condExp_of_forall_setIntegral_eq hm.le (hT.integrable_comp_of_integrable hf)
    (fun _ _ _ ↦ (hT.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hsm _ ↦ ?_)
    (aestronglyMeasurable_comp_of_isFactorSubSigmaAlgebra hm stronglyMeasurable_condExp)
  obtain ⟨B, hBm, hAB⟩ := hm.2.2 s hsm
  have hmap {u : X → ℂ} (hu : Integrable u μ) : ∫ x in T ⁻¹' B, u (T x) ∂μ = ∫ y in B, u y ∂μ := by
    have h1 := setIntegral_map (hm.le B hBm) (hT.map_eq.symm ▸ hu.aestronglyMeasurable)
      hT.measurable.aemeasurable
    rw [hT.map_eq] at h1; exact h1.symm
  exact (setIntegral_congr_set hAB).trans ((hmap integrable_condExp).trans
    ((setIntegral_condExp hm.le hf hBm).trans
      ((hmap hf).symm.trans (setIntegral_congr_set hAB.symm))))

/-- Positive nontrivial witness: on $\mathbb{Z}/2\mathbb{Z}$ with uniform measure and $(+1)$, the
trivial sub-$\sigma$-algebra $\bot$ is a proper factor sub-$\sigma$-algebra. -/
theorem exists_nontrivial_isFactorSubSigmaAlgebra :
    ∃ (m : MeasurableSpace (ZMod 2)), Nontrivial (ZMod 2) ∧ m < (⊤ : MeasurableSpace (ZMod 2)) ∧
      @IsFactorSubSigmaAlgebra (ZMod 2) m (ZMod.instMeasurableSpace 2)
        (ZMod.uniformMeasure 2) (· + 1) := by
  refine ⟨⊥, inferInstance, lt_of_le_of_ne bot_le fun heq ↦ ?_,
    isFactorSubSigmaAlgebra_bot (ZMod.uniformMeasure 2) (· + 1)⟩
  rcases MeasurableSpace.measurableSet_bot_iff.mp (show MeasurableSet[(⊥ : MeasurableSpace
      (ZMod 2))] ({0} : Set (ZMod 2)) by rw [heq]; trivial) with h | h
  · exact Set.singleton_ne_empty (0 : ZMod 2) h
  · exact (by decide : (1 : ZMod 2) ≠ 0) (Set.mem_singleton_iff.mp (h ▸ trivial))

/-- Negative nontrivial witness: on $\mathbb{Z}/3\mathbb{Z}$ with uniform measure and $(+1)$, the
sub-$\sigma$-algebra generated by $\mathbf{1}_{\{0\}}$ is not a factor sub-$\sigma$-algebra. -/
theorem not_isFactorSubSigmaAlgebra_comap_zmodThree :
    ¬ IsFactorSubSigmaAlgebra
      (MeasurableSpace.comap (fun x : ZMod 3 ↦ decide (x = 0)) inferInstance)
      (ZMod.uniformMeasure 3) (· + 1) := by
  intro h; let f : ZMod 3 → Bool := fun x ↦ decide (x = 0)
  obtain ⟨_, ⟨S, _, rfl⟩, hBae⟩ := h.2.1 {0} ⟨{true}, trivial, by ext x; simp⟩
  obtain ⟨hdiff1, hdiff2⟩ := ae_eq_set.mp hBae
  have h12 : (1 : ZMod 3) ∈ f ⁻¹' S ↔ (2 : ZMod 3) ∈ f ⁻¹' S := by
    simp only [Set.mem_preimage, show f 1 = f 2 by decide]
  have hbot {A : Set (ZMod 3)} (h0 : ZMod.uniformMeasure 3 A = 0) {z : ZMod 3} (hz : z ∈ A) :
      False := by
    have hle := (ZMod.uniformMeasure_singleton 3 z).symm.le.trans
      (measure_mono (Set.singleton_subset_iff.mpr hz))
    rw [h0] at hle; exact absurd hle (by norm_num)
  by_cases hS : (2 : ZMod 3) ∈ f ⁻¹' S
  · exact hbot hdiff2 (z := 1) ⟨h12.mpr hS, fun h0 ↦ (by decide : (1 + 1 : ZMod 3) ≠ 0) h0⟩
  · exact hbot hdiff1 (z := 2) ⟨(by decide : (2 + 1 : ZMod 3) = 0), hS⟩

/-- Multiple ergodic average $M_N^{(c)}(f_0, \dots, f_{k-1})(x) = \frac{1}{N} \sum_{n=0}^{N-1}
\prod_{j=0}^{k-1} f_j(T^{c_j n} x)$ for $T : X \simeq^m X$ and $c : \mathrm{Fin}\,k \to \mathbb{Z}$
(set to $0$ at $N = 0$). -/
noncomputable def multipleErgodicAverage [MeasurableSpace X] (T : X ≃ᵐ X) {k : ℕ}
    (c : Fin k → ℤ) (f : Fin k → X → ℂ) (N : ℕ) (x : X) : ℂ :=
  if N = 0 then 0
  else ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∏ j : Fin k, f j ((T.toEquiv ^ (c j * (n : ℤ))) x)

lemma multipleErgodicAverage_def [MeasurableSpace X] (T : X ≃ᵐ X) {k : ℕ} (c : Fin k → ℤ)
    (f : Fin k → X → ℂ) (N : ℕ) (x : X) : multipleErgodicAverage T c f N x = if N = 0 then 0 else
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∏ j : Fin k, f j ((T.toEquiv ^ (c j * (n : ℤ))) x) := rfl

@[simp, grind =] lemma multipleErgodicAverage_zero [MeasurableSpace X] (T : X ≃ᵐ X) {k : ℕ}
    (c : Fin k → ℤ) (f : Fin k → X → ℂ) (x : X) : multipleErgodicAverage T c f 0 x = 0 := rfl

lemma multipleErgodicAverage_of_ne_zero [MeasurableSpace X] (T : X ≃ᵐ X) {k : ℕ} (c : Fin k → ℤ)
    (f : Fin k → X → ℂ) {N : ℕ} (hN : N ≠ 0) (x : X) : multipleErgodicAverage T c f N x =
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N, ∏ j : Fin k, f j ((T.toEquiv ^ (c j * (n : ℤ))) x) := by
  simp [multipleErgodicAverage, hN]

private lemma ae_norm_le_toReal_eLpNorm_top [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f ⊤ μ) : ∀ᵐ x ∂μ, ‖f x‖ ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, ← ofReal_norm] at hx
  simpa [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hf.eLpNorm_lt_top.ne hx

/-- For a measure-preserving bimeasurable bijection $T : X \simeq^m X$ and bounded observables
$f_0, \dots, f_{k-1} \in L^\infty(\mu)$, every multiple ergodic average lies in $L^\infty(\mu)$. -/
theorem memLp_top_multipleErgodicAverage [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
    (hT : MeasurePreserving T μ μ) {k : ℕ} (c : Fin k → ℤ) {f : Fin k → X → ℂ}
    (hf : ∀ j : Fin k, MemLp (f j) ⊤ μ) (N : ℕ) : MemLp (multipleErgodicAverage T c f N) ⊤ μ := by
  by_cases hN : N = 0
  · subst hN; exact (funext (multipleErgodicAverage_zero T c f)).symm ▸ MemLp.zero
  · rw [show multipleErgodicAverage T c f N = fun x ↦ ((N : ℂ)⁻¹) * ∑ n ∈ Finset.range N,
        ∏ j : Fin k, f j ((T.toEquiv ^ (c j * (n : ℤ))) x) from
      funext (multipleErgodicAverage_of_ne_zero T c f hN)]
    have hprod (n : ℕ) (_ : n ∈ Finset.range N) :
        MemLp (fun x ↦ ∏ j : Fin k, f j ((T.toEquiv ^ (c j * (n : ℤ))) x)) ⊤ μ := by
      let g : Fin k → X → ℂ := fun j x ↦ f j ((T.toEquiv ^ (c j * (n : ℤ))) x)
      have hg (j : Fin k) : MemLp (g j) ⊤ μ :=
        (hf j).comp_measurePreserving (measurePreserving_zpow_of_measurableEquiv hT (c j * (n : ℤ)))
      refine memLp_top_of_bound (Finset.univ.aestronglyMeasurable_fun_prod fun j _ ↦
        (hg j).aestronglyMeasurable) (∏ j : Fin k, (eLpNorm (g j) ⊤ μ).toReal) ?_
      filter_upwards [ae_all_iff.mpr fun j ↦ ae_norm_le_toReal_eLpNorm_top (hg j)] with x hx
      rw [norm_prod]; gcongr with j; exact hx j
    simpa [Finset.sum_apply] using (memLp_finsetSum' (Finset.range N) hprod).const_mul ((N : ℂ)⁻¹)

/-- On a finite measure space, every multiple ergodic average of $L^\infty(\mu)$ observables lies
in $L^2(\mu)$. -/
theorem memLp_two_multipleErgodicAverage [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) {k : ℕ} (c : Fin k → ℤ) {f : Fin k → X → ℂ}
    (hf : ∀ j : Fin k, MemLp (f j) ⊤ μ) (N : ℕ) : MemLp (multipleErgodicAverage T c f N) 2 μ :=
  (memLp_top_multipleErgodicAverage hT c hf N).mono_exponent le_top

/-- A $T$-factor sub-$\sigma$-algebra $m$ is $L^2(\mu)$-characteristic for the multiple ergodic
averages with nonzero exponents $c : \mathrm{Fin}\,k \to \mathbb{Z}$ ($k \ge 1$) if replacing every
$f_j \in L^\infty(\mu)$ by $\mathbb{E}_\mu[f_j \mid m]$ changes the average by $o_{L^2(\mu)}(1)$. -/
def IsCharacteristicFactorL2 (m : MeasurableSpace X) [m₀ : MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) {k : ℕ} (c : Fin k → ℤ) : Prop :=
  1 ≤ k ∧ (∀ j : Fin k, c j ≠ 0) ∧ IsFactorSubSigmaAlgebra m μ T ∧
    ∀ f : Fin k → X → ℂ, (∀ j : Fin k, MemLp (f j) ⊤ μ) →
      Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ multipleErgodicAverage T c f N x -
        multipleErgodicAverage T c (fun j ↦ μ[f j | m]) N x) 2 μ) atTop (nhds 0)

lemma isCharacteristicFactorL2_def (m : MeasurableSpace X) [m₀ : MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) {k : ℕ} (c : Fin k → ℤ) : IsCharacteristicFactorL2 m μ T c = (1 ≤ k ∧
      (∀ j : Fin k, c j ≠ 0) ∧ IsFactorSubSigmaAlgebra m μ T ∧ ∀ f : Fin k → X → ℂ,
      (∀ j : Fin k, MemLp (f j) ⊤ μ) → Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
        multipleErgodicAverage T c f N x - multipleErgodicAverage T c (fun j ↦ μ[f j | m]) N x)
        2 μ) atTop (nhds 0)) := rfl

@[simp, grind =] lemma isCharacteristicFactorL2_iff (m : MeasurableSpace X) [m₀ : MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) {k : ℕ} (c : Fin k → ℤ) : IsCharacteristicFactorL2 m μ T c ↔
      (1 ≤ k ∧ (∀ j : Fin k, c j ≠ 0) ∧ IsFactorSubSigmaAlgebra m μ T ∧ ∀ f : Fin k → X → ℂ,
      (∀ j : Fin k, MemLp (f j) ⊤ μ) → Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦
        multipleErgodicAverage T c f N x - multipleErgodicAverage T c (fun j ↦ μ[f j | m]) N x)
        2 μ) atTop (nhds 0)) := Iff.rfl

private lemma zpow_addRight_one_zmodTwo (n : ℕ) (x : ZMod 2) :
    ((MeasurableEquiv.addRight (1 : ZMod 2)).toEquiv ^ (n : ℤ)) x = x + (n : ZMod 2) := by
  rw [zpow_natCast_apply]; induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, MeasurableEquiv.coe_addRight, Nat.cast_succ]
    dsimp only; rw [add_assoc]

private lemma integral_zmodTwo_uniform (g : ZMod 2 → ℂ) :
    ∫ x, g x ∂(ZMod.uniformMeasure 2) = (2⁻¹ : ℂ) * g 0 + (2⁻¹ : ℂ) * g 1 := by
  rw [ZMod.integral_uniformMeasure, Finset.expect_univ, ZMod.card,
    show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), ← NNRat.cast_smul_eq_nnqsmul ℝ,
    Complex.real_smul]; push_cast; ring

/-- Positive nontrivial witness: on $\mathbb{Z}/2\mathbb{Z}$ with uniform measure and $(+1)$, the
trivial factor $\bot$ is $L^2$-characteristic for single-term ergodic averages ($c = [1]$). -/
theorem isCharacteristicFactorL2_bot_one_zmodTwo :
    IsCharacteristicFactorL2 (⊥ : MeasurableSpace (ZMod 2)) (ZMod.uniformMeasure 2)
      (MeasurableEquiv.addRight (1 : ZMod 2)) ![(1 : ℤ)] := by
  let T : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  refine ⟨le_rfl, fun j ↦ by fin_cases j; exact one_ne_zero,
    isFactorSubSigmaAlgebra_bot _ _, fun f _ ↦ ?_⟩
  let g := f 0; let μg : ℂ := (2⁻¹ : ℂ) * g 0 + (2⁻¹ : ℂ) * g 1
  let C : ℝ := ‖g 0 - μg‖ + ‖g 1 - μg‖
  have hcond : (ZMod.uniformMeasure 2)[g | ⊥] = fun _ ↦ μg :=
    funext fun _ ↦ (congrFun (condExp_bot g) _).trans (integral_zmodTwo_uniform g)
  have hcast2 (m : ℕ) : ((2 * m : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
  have hsum_even (m : ℕ) (x : ZMod 2) :
      ∑ n ∈ Finset.range (2 * m), (g ((T.toEquiv ^ (n : ℤ)) x) - μg) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, zero_add,
        zpow_addRight_one_zmodTwo, zpow_addRight_one_zmodTwo, Nat.cast_add, hcast2, zero_add,
        add_zero, Nat.cast_one]
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
      · simp only [zero_add, μg]; ring
      · simp only [show (1 + 1 : ZMod 2) = 0 by decide, μg]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ENNReal.ofReal_zero ▸
    ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := C)).div_atTop tendsto_natCast_atTop_atTop))
    (Eventually.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN0 : N ≠ 0 := by omega
  refine (eLpNorm_le_of_ae_bound (C := C / (N : ℝ))
    StronglyMeasurable.of_discrete.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)).trans
    (by simp)
  rw [show multipleErgodicAverage T ![(1 : ℤ)] f N x - multipleErgodicAverage T ![(1 : ℤ)]
      (fun j ↦ (ZMod.uniformMeasure 2)[f j | ⊥]) N x = (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
        (g ((T.toEquiv ^ (n : ℤ)) x) - μg) by
    simp only [multipleErgodicAverage, hN0, ↓reduceIte, Fin.prod_univ_one, Fin.isValue,
      Matrix.cons_val_zero, one_mul, hcond, ← mul_sub, ← Finset.sum_sub_distrib, g],
    norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr; conv_lhs => rw [(Nat.div_add_mod N 2).symm]
  rw [Finset.sum_range_add, hsum_even (N / 2) x, zero_add]
  rcases Nat.mod_two_eq_zero_or_one N with hmod | hmod
  · rw [hmod]; simp [show 0 ≤ C from add_nonneg (norm_nonneg _) (norm_nonneg _)]
  · rw [hmod, Finset.sum_range_one, add_zero, zpow_addRight_one_zmodTwo, hcast2, add_zero]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)

/-- Negative nontrivial witness: on $\mathbb{Z}/2\mathbb{Z}$ with uniform measure and $(+1)$, the
trivial factor $\bot$ fails `IsCharacteristicFactorL2` for $c = [1, 1]$. -/
theorem not_isCharacteristicFactorL2_bot_two_zmodTwo :
    ¬ IsCharacteristicFactorL2 (⊥ : MeasurableSpace (ZMod 2)) (ZMod.uniformMeasure 2)
      (MeasurableEquiv.addRight (1 : ZMod 2)) ![(1 : ℤ), 1] := by
  let T : ZMod 2 ≃ᵐ ZMod 2 := MeasurableEquiv.addRight (1 : ZMod 2)
  intro ⟨_, _, _, hconv⟩; let g : ZMod 2 → ℂ := fun x ↦ if x = 0 then 1 else -1
  have hcond : (ZMod.uniformMeasure 2)[g | ⊥] = 0 := by
    ext x; rw [Pi.zero_apply, congrFun (condExp_bot g) x, integral_zmodTwo_uniform]
    simp only [g, ↓reduceIte, (by decide : (1 : ZMod 2) ≠ 0)]; ring
  have hsq (y : ZMod 2) : g y * g y = 1 := by by_cases h0 : y = 0 <;> simp [g, h0]
  refine one_ne_zero (tendsto_nhds_unique tendsto_const_nhds
    ((hconv (fun _ ↦ g) (fun _ ↦ MemLp.of_discrete)).congr' (eventually_atTop.mpr ⟨1, ?_⟩)))
  intro N hN; have hN0 : N ≠ 0 := by omega
  have hae : (fun x ↦ multipleErgodicAverage T ![(1 : ℤ), 1] (fun _ ↦ g) N x -
        multipleErgodicAverage T ![(1 : ℤ), 1]
          (fun _ ↦ (ZMod.uniformMeasure 2)[g | ⊥]) N x) =ᵐ[ZMod.uniformMeasure 2]
      fun _ ↦ (1 : ℂ) := Eventually.of_forall fun x ↦ by
    simp only [multipleErgodicAverage, hN0, ↓reduceIte, Fin.prod_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hcond, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, sub_zero, hsq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN0)
  rw [eLpNorm_congr_ae hae, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _)]; simp
end FactorSubSigmaAlgebras

/-! ### 3. Host–Kra Cubic Measures $\mu^{[k]}$ -/
section CubeMaps
variable {X : Type*}

/-- Diagonal cube map $T^{[k]} : X^{\{0, 1\}^k} \to X^{\{0, 1\}^k}$ acting coordinatewise by $T$. -/
def cubeDiagMap (T : X → X) (k : ℕ) (x : (Fin k → Bool) → X) : (Fin k → Bool) → X := fun ω ↦ T (x ω)

lemma cubeDiagMap_def (T : X → X) (k : ℕ) (x : (Fin k → Bool) → X) :
    cubeDiagMap T k x = fun ω ↦ T (x ω) := rfl

@[simp, grind =] lemma cubeDiagMap_apply (T : X → X) (k : ℕ) (x : (Fin k → Bool) → X)
    (ω : Fin k → Bool) : cubeDiagMap T k x ω = T (x ω) := rfl

lemma measurable_cubeDiagMap [MeasurableSpace X] {T : X → X} (hT : Measurable T) (k : ℕ) :
    Measurable (cubeDiagMap T k) := Measurable.of_eval fun ω ↦ hT.comp (measurable_pi_apply ω)

/-- Diagonal cube measurable equivalence $T^{[k]} : X^{\{0, 1\}^k} \simeq^m X^{\{0, 1\}^k}$
induced by a bimeasurable bijection $T : X \simeq^m X$. -/
def cubeDiagEquiv [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℕ) :
    ((Fin k → Bool) → X) ≃ᵐ ((Fin k → Bool) → X) where
  toFun := cubeDiagMap T k
  invFun := cubeDiagMap T.symm k
  left_inv x := by ext ω; exact T.symm_apply_apply (x ω)
  right_inv x := by ext ω; exact T.apply_symm_apply (x ω)
  measurable_toFun := measurable_cubeDiagMap T.measurable k
  measurable_invFun := measurable_cubeDiagMap T.symm.measurable k

@[simp, grind =] lemma cubeDiagEquiv_apply [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℕ)
    (x : (Fin k → Bool) → X) : cubeDiagEquiv T k x = cubeDiagMap T k x := rfl

@[simp, grind =] lemma cubeDiagEquiv_symm_apply [MeasurableSpace X] (T : X ≃ᵐ X) (k : ℕ)
    (x : (Fin k → Bool) → X) : (cubeDiagEquiv T k).symm x = cubeDiagMap T.symm k x := rfl

/-- Lower (`false`) face restriction $x_{\cdot, 0}$ of $x \in X^{\{0, 1\}^{k+1}}$. -/
def cubeSliceFalse {k : ℕ} (x : (Fin (k + 1) → Bool) → X) (η : Fin k → Bool) : X :=
  x (Fin.snoc η false)

lemma cubeSliceFalse_def {k : ℕ} (x : (Fin (k + 1) → Bool) → X) :
    cubeSliceFalse x = fun η ↦ x (Fin.snoc η false) := rfl

@[simp, grind =] lemma cubeSliceFalse_apply {k : ℕ} (x : (Fin (k + 1) → Bool) → X)
    (η : Fin k → Bool) : cubeSliceFalse x η = x (Fin.snoc η false) := rfl

/-- Upper (`true`) face restriction $x_{\cdot, 1}$ of $x \in X^{\{0, 1\}^{k+1}}$. -/
def cubeSliceTrue {k : ℕ} (x : (Fin (k + 1) → Bool) → X) (η : Fin k → Bool) : X :=
  x (Fin.snoc η true)

lemma cubeSliceTrue_def {k : ℕ} (x : (Fin (k + 1) → Bool) → X) :
    cubeSliceTrue x = fun η ↦ x (Fin.snoc η true) := rfl

@[simp, grind =] lemma cubeSliceTrue_apply {k : ℕ} (x : (Fin (k + 1) → Bool) → X)
    (η : Fin k → Bool) : cubeSliceTrue x η = x (Fin.snoc η true) := rfl

/-- Canonical gluing map $X^{\{0, 1\}^k} \times X^{\{0, 1\}^k} \to X^{\{0, 1\}^{k+1}}$ inverse to
$x \mapsto (x_{\cdot, 0}, x_{\cdot, 1})$. -/
def cubeJoin {k : ℕ} (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X))
    (ω : Fin (k + 1) → Bool) : X :=
  if ω (Fin.last k) then p.2 (Fin.init ω) else p.1 (Fin.init ω)

lemma cubeJoin_def {k : ℕ} (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) :
    cubeJoin p = fun ω ↦ if ω (Fin.last k) then p.2 (Fin.init ω) else p.1 (Fin.init ω) := rfl

@[simp, grind =] lemma cubeJoin_snoc_false {k : ℕ}
    (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) (η : Fin k → Bool) :
    cubeJoin p (Fin.snoc η false) = p.1 η := by simp [cubeJoin]

@[simp, grind =] lemma cubeJoin_snoc_true {k : ℕ}
    (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) (η : Fin k → Bool) :
    cubeJoin p (Fin.snoc η true) = p.2 η := by simp [cubeJoin]

@[simp, grind =] lemma cubeSliceFalse_cubeJoin {k : ℕ}
    (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) : cubeSliceFalse (cubeJoin p) = p.1 :=
  funext (cubeJoin_snoc_false p)

@[simp, grind =] lemma cubeSliceTrue_cubeJoin {k : ℕ}
    (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) : cubeSliceTrue (cubeJoin p) = p.2 :=
  funext (cubeJoin_snoc_true p)

lemma measurable_cubeJoin [MeasurableSpace X] (k : ℕ) :
    Measurable (cubeJoin (X := X) (k := k)) := by
  refine Measurable.of_eval fun ω ↦ ?_
  cases hω : ω (Fin.last k) <;> simp only [cubeJoin, hω, Bool.false_eq_true, ↓reduceIte]
  · exact (measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (Fin.init ω)).comp measurable_fst
  · exact (measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (Fin.init ω)).comp measurable_snd

/-- Measurable equivalence $X^{\{0, 1\}^k} \times X^{\{0, 1\}^k} \simeq^m X^{\{0, 1\}^{k+1}}$
splitting a $(k+1)$-cube into its `false` and `true` $k$-faces. -/
def cubeJoinMeasurableEquiv (X : Type*) [MeasurableSpace X] (k : ℕ) :
    (((Fin k → Bool) → X) × ((Fin k → Bool) → X)) ≃ᵐ ((Fin (k + 1) → Bool) → X) where
  toFun := cubeJoin
  invFun x := (cubeSliceFalse x, cubeSliceTrue x)
  left_inv p := by ext <;> simp
  right_inv x := by ext ω; rw [← Fin.snoc_init_self ω]; cases ω (Fin.last k) <;> simp
  measurable_toFun := measurable_cubeJoin k
  measurable_invFun :=
    (Measurable.of_eval fun η ↦
      measurable_pi_apply (X := fun _ : Fin (k + 1) → Bool ↦ X) (Fin.snoc η false)).prodMk
      (Measurable.of_eval fun η ↦
        measurable_pi_apply (X := fun _ : Fin (k + 1) → Bool ↦ X) (Fin.snoc η true))

@[simp, grind =] lemma cubeJoinMeasurableEquiv_apply (X : Type*) [MeasurableSpace X] (k : ℕ)
    (p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X)) :
    cubeJoinMeasurableEquiv X k p = cubeJoin p := rfl

@[simp, grind =] lemma cubeJoinMeasurableEquiv_symm_apply (X : Type*) [MeasurableSpace X] (k : ℕ)
    (x : (Fin (k + 1) → Bool) → X) :
    (cubeJoinMeasurableEquiv X k).symm x = (cubeSliceFalse x, cubeSliceTrue x) := rfl
end CubeMaps

section HostKraStep
variable {Y : Type*} [mY : MeasurableSpace Y] [StandardBorelSpace Y]

/-- Regular conditional probability kernel for `MeasurableSpace.invariants S` on a standard Borel
finite measure space $(Y, \nu)$. -/
noncomputable def hostKraStepKernel (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) : Kernel Y Y :=
  Kernel.comap (condExpKernel ν (MeasurableSpace.invariants S)) id
    (measurable_id'' (MeasurableSpace.invariants_le S))

lemma hostKraStepKernel_def (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    hostKraStepKernel ν S = Kernel.comap (condExpKernel ν (MeasurableSpace.invariants S)) id
      (measurable_id'' (MeasurableSpace.invariants_le S)) := rfl

lemma isMarkovKernel_hostKraStepKernel (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    IsMarkovKernel (hostKraStepKernel ν S) := by unfold hostKraStepKernel; infer_instance

private lemma hostKraStepKernel_comp (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    hostKraStepKernel ν S ∘ₘ ν = ν := by
  let hm := MeasurableSpace.invariants_le S
  refine (?_ : hostKraStepKernel ν S ∘ₘ ν =
      condExpKernel ν (MeasurableSpace.invariants S) ∘ₘ ν.trim hm).trans
    (condExpKernel_comp_trim hm)
  ext s hs; rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    @Measure.bind_apply Y Y (MeasurableSpace.invariants S) mY _ _ _ hs
      (Kernel.measurable _).aemeasurable, trim_eq_map hm,
    @lintegral_map Y Y mY (MeasurableSpace.invariants S) _ _ _
      (Kernel.measurable_coe _ hs) (measurable_id'' hm)]; rfl

/-- Relatively independent self-joining of $\nu$ over `MeasurableSpace.invariants S` on $Y \times Y$
(returning $0$ if $\nu$ is not a finite measure). -/
noncomputable def hostKraStepMeasure (ν : Measure Y) (S : Y → Y) : Measure (Y × Y) := by
  classical
  exact if h : IsFiniteMeasure ν then (hostKraStepKernel ν S ×ₖ hostKraStepKernel ν S) ∘ₘ ν else 0

lemma hostKraStepMeasure_of_isFiniteMeasure (ν : Measure Y) [h : IsFiniteMeasure ν] (S : Y → Y) :
    hostKraStepMeasure ν S = (hostKraStepKernel ν S ×ₖ hostKraStepKernel ν S) ∘ₘ ν := by
  simp [hostKraStepMeasure, h]

/-- Finiteness of the Host–Kra relative independent self-joining measure. -/
theorem isFiniteMeasure_hostKraStepMeasure (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    IsFiniteMeasure (hostKraStepMeasure ν S) := by
  rw [hostKraStepMeasure_of_isFiniteMeasure]
  have := isMarkovKernel_hostKraStepKernel ν S; infer_instance

/-- The Host–Kra relative independent self-joining of a probability measure is a probability
measure. -/
theorem isProbabilityMeasure_hostKraStepMeasure (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y → Y) : IsProbabilityMeasure (hostKraStepMeasure ν S) := by
  rw [hostKraStepMeasure_of_isFiniteMeasure]
  have := isMarkovKernel_hostKraStepKernel ν S; infer_instance

private lemma map_proj_hostKraStepMeasure (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y)
    {π : Y × Y → Y} (hπ : Measurable π)
    (hrect : ∀ (s : Set Y) (μ : Measure Y) [IsProbabilityMeasure μ], μ.prod μ (π ⁻¹' s) = μ s) :
    Measure.map π (hostKraStepMeasure ν S) = ν := by
  have := isMarkovKernel_hostKraStepKernel ν S; rw [hostKraStepMeasure_of_isFiniteMeasure]
  ext s hs; rw [Measure.map_apply hπ hs,
    Measure.bind_apply (hπ hs) (Kernel.measurable _).aemeasurable]
  refine (lintegral_congr fun y ↦ ?_).trans ((Measure.bind_apply hs
    (Kernel.measurable _).aemeasurable).symm.trans (by rw [hostKraStepKernel_comp ν S]))
  rw [Kernel.prod_apply, hrect s]

private lemma map_fst_hostKraStepMeasure (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    Measure.map Prod.fst (hostKraStepMeasure ν S) = ν :=
  map_proj_hostKraStepMeasure ν S measurable_fst fun s _ _ ↦ by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Y) by ext p; simp, Measure.prod_prod,
      measure_univ, mul_one]

private lemma map_snd_hostKraStepMeasure (ν : Measure Y) [IsFiniteMeasure ν] (S : Y → Y) :
    Measure.map Prod.snd (hostKraStepMeasure ν S) = ν :=
  map_proj_hostKraStepMeasure ν S measurable_snd fun s _ _ ↦ by
    rw [show Prod.snd ⁻¹' s = (Set.univ : Set Y) ×ˢ s by ext p; simp, Measure.prod_prod,
      measure_univ, one_mul]

private lemma integral_mul_hostKraStepMeasure {𝕜 : Type*} [RCLike 𝕜] (ν : Measure Y)
    [IsFiniteMeasure ν] (S : Y → Y) {F₀ F₁ : Y → 𝕜} (hF₀ : MemLp F₀ ⊤ ν) (hF₁ : MemLp F₁ ⊤ ν) :
    ∫ p, F₀ p.1 * F₁ p.2 ∂hostKraStepMeasure ν S =
      ∫ y, ν[F₀ | MeasurableSpace.invariants S] y * ν[F₁ | MeasurableSpace.invariants S] y ∂ν := by
  have := isMarkovKernel_hostKraStepKernel ν S; have := isFiniteMeasure_hostKraStepMeasure ν S
  have hint : Integrable (fun p : Y × Y ↦ F₀ p.1 * F₁ p.2) (hostKraStepMeasure ν S) :=
    ((hF₀.comp_measurePreserving ⟨measurable_fst, map_fst_hostKraStepMeasure ν S⟩).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      ((hF₁.comp_measurePreserving ⟨measurable_snd, map_snd_hostKraStepMeasure ν S⟩).mono_exponent
        (le_top : (2 : ℝ≥0∞) ≤ ⊤))
  rw [hostKraStepMeasure_of_isFiniteMeasure, Measure.comp_eq_comp_const_apply] at hint ⊢
  rw [Kernel.integral_comp hint, Kernel.const_apply]; refine integral_congr_ae ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel (MeasurableSpace.invariants_le S)
      (hF₀.integrable le_top), condExp_ae_eq_integral_condExpKernel
      (MeasurableSpace.invariants_le S) (hF₁.integrable le_top)] with y hy₀ hy₁
  rw [Kernel.prod_apply, integral_prod_mul]
  simp only [hostKraStepKernel, Kernel.comap_apply, id_eq, ← hy₀, ← hy₁]

private lemma eq_hostKraStepMeasure_of_integral_mul (ν : Measure Y) [IsProbabilityMeasure ν]
    (S : Y → Y) (ρ : Measure (Y × Y)) [IsFiniteMeasure ρ]
    (hρ : ∀ {F₀ F₁ : Y → ℂ}, MemLp F₀ ⊤ ν → MemLp F₁ ⊤ ν → ∫ p, F₀ p.1 * F₁ p.2 ∂ρ =
      ∫ y, ν[F₀ | MeasurableSpace.invariants S] y * ν[F₁ | MeasurableSpace.invariants S] y ∂ν) :
    ρ = hostKraStepMeasure ν S := by
  have := isProbabilityMeasure_hostKraStepMeasure ν S
  refine Measure.ext_prod fun {B₁ B₂} hB₁ hB₂ ↦ ?_
  have hmem (B : Set Y) (hB : MeasurableSet B) : MemLp (B.indicator (1 : Y → ℂ)) ⊤ ν :=
    memLp_top_of_bound (stronglyMeasurable_const.indicator hB).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by by_cases hy : y ∈ B <;> simp [hy])
  have hint (τ : Measure (Y × Y)) : ∫ p, B₁.indicator (1 : Y → ℂ) p.1 * B₂.indicator 1 p.2 ∂τ =
      ((τ (B₁ ×ˢ B₂)).toReal : ℂ) := by
    rw [show (fun p : Y × Y ↦ B₁.indicator (1 : Y → ℂ) p.1 * B₂.indicator 1 p.2) =
        (B₁ ×ˢ B₂).indicator (fun _ ↦ (1 : ℂ)) by
      ext p; by_cases hp₁ : p.1 ∈ B₁ <;> by_cases hp₂ : p.2 ∈ B₂ <;> simp [hp₁, hp₂],
      integral_indicator_const (1 : ℂ) (hB₁.prod hB₂)]; simp [Measure.real]
  have heq := (hρ (hmem B₁ hB₁) (hmem B₂ hB₂)).trans
    (integral_mul_hostKraStepMeasure ν S (hmem B₁ hB₁) (hmem B₂ hB₂)).symm
  rw [hint ρ, hint (hostKraStepMeasure ν S)] at heq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (Complex.ofReal_injective heq)

private lemma measurePreserving_prodMap_hostKraStepMeasure (ν : Measure Y) [IsProbabilityMeasure ν]
    {S : Y → Y} (hS : MeasurePreserving S ν ν) :
    MeasurePreserving (Prod.map S S) (hostKraStepMeasure ν S) (hostKraStepMeasure ν S) := by
  have := isProbabilityMeasure_hostKraStepMeasure ν S
  have hm : Measurable (Prod.map S S) := hS.measurable.prodMap hS.measurable
  have : IsFiniteMeasure (Measure.map (Prod.map S S) (hostKraStepMeasure ν S)) :=
    Measure.isFiniteMeasure_map _ _
  refine ⟨hm, eq_hostKraStepMeasure_of_integral_mul ν S _ fun {F₀ F₁} hF₀ hF₁ ↦ ?_⟩
  have hmp {π : Y × Y → Y} (hπ : Measurable π) (hcomm : π ∘ Prod.map S S = S ∘ π)
      (hmapπ : Measure.map π (hostKraStepMeasure ν S) = ν) :
      MeasurePreserving π (Measure.map (Prod.map S S) (hostKraStepMeasure ν S)) ν :=
    ⟨hπ, by rw [Measure.map_map hπ hm, hcomm, ← Measure.map_map hS.measurable hπ, hmapπ, hS.map_eq]⟩
  have hmap : ∫ p, F₀ p.1 * F₁ p.2 ∂Measure.map (Prod.map S S) (hostKraStepMeasure ν S) =
      ∫ p, (F₀ ∘ S) p.1 * (F₁ ∘ S) p.2 ∂hostKraStepMeasure ν S :=
    integral_map hm.aemeasurable (((hF₀.comp_measurePreserving (hmp measurable_fst rfl
      (map_fst_hostKraStepMeasure ν S))).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_mul
      ((hF₁.comp_measurePreserving (hmp measurable_snd rfl (map_snd_hostKraStepMeasure ν S))
      ).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤))).aestronglyMeasurable
  rw [hmap, integral_mul_hostKraStepMeasure ν S (hF₀.comp_measurePreserving hS)
    (hF₁.comp_measurePreserving hS)]
  have hae : (fun y ↦ ν[F₀ ∘ S | MeasurableSpace.invariants S] y *
        ν[F₁ ∘ S | MeasurableSpace.invariants S] y) =ᵐ[ν] fun y ↦
      ν[F₀ | MeasurableSpace.invariants S] (S y) * ν[F₁ | MeasurableSpace.invariants S] (S y) := by
    filter_upwards [condExp_comp_ae_eq hS (isFactorSubSigmaAlgebra_invariants ν S)
        (hF₀.integrable le_top), condExp_comp_ae_eq hS (isFactorSubSigmaAlgebra_invariants ν S)
        (hF₁.integrable le_top)] with y hy₀ hy₁
    exact congrArg₂ (· * ·) hy₀.symm hy₁.symm
  rw [integral_congr_ae hae]
  have hG : Integrable (fun y ↦ ν[F₀ | MeasurableSpace.invariants S] y *
        ν[F₁ | MeasurableSpace.invariants S] y) (Measure.map S ν) := hS.map_eq.symm ▸
    (((hF₀.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).condExp (by norm_num)).integrable_mul
      ((hF₁.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).condExp (by norm_num)))
  exact (integral_map hS.measurable.aemeasurable hG.aestronglyMeasurable).symm.trans
    (by rw [hS.map_eq])
end HostKraStep

private lemma measurable_const_pi_zero {X : Type*} [MeasurableSpace X] :
    Measurable (fun (x : X) (_ : Fin 0 → Bool) ↦ x) :=
  Measurable.of_eval (X := fun _ : Fin 0 → Bool ↦ X) fun _ ↦ measurable_id

section HostKraCubeMeasures
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Inductive Host–Kra cubic measures $\mu^{[k]}$ on $X^{\{0, 1\}^k}$: $\mu^{[0]}$ identifies
$X^{\{0, 1\}^0}$ with $(X, \mu)$, and $\mu^{[k+1]}$ is the relatively independent self-joining of
$\mu^{[k]}$ over `MeasurableSpace.invariants (cubeDiagMap T k)`. -/
noncomputable def hostKraCubeMeasure (μ : Measure X) (T : X → X) :
    (k : ℕ) → Measure ((Fin k → Bool) → X)
  | 0 => Measure.map (fun x (_ : Fin 0 → Bool) ↦ x) μ
  | k + 1 => Measure.map cubeJoin (hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k))

@[simp, grind =] lemma hostKraCubeMeasure_zero (μ : Measure X) (T : X → X) :
    hostKraCubeMeasure μ T 0 = Measure.map (fun x (_ : Fin 0 → Bool) ↦ x) μ := rfl

@[simp, grind =] lemma hostKraCubeMeasure_succ (μ : Measure X) (T : X → X) (k : ℕ) :
    hostKraCubeMeasure μ T (k + 1) =
      Measure.map cubeJoin (hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k)) := rfl

/-- Every Host–Kra cubic measure $\mu^{[k]}$ is a probability measure whenever $\mu$ is. -/
theorem isProbabilityMeasure_hostKraCubeMeasure (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (k : ℕ) : IsProbabilityMeasure (hostKraCubeMeasure μ T k) := by
  induction k with
  | zero => exact ⟨by rw [hostKraCubeMeasure_zero, Measure.map_apply measurable_const_pi_zero .univ,
      preimage_univ, measure_univ]⟩
  | succ k ih =>
    have := isProbabilityMeasure_hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k)
    exact ⟨by rw [hostKraCubeMeasure_succ, Measure.map_apply (measurable_cubeJoin k) .univ,
      preimage_univ, measure_univ]⟩

/-- Defining conditional-expectation product identity for $\mu^{[k+1]}$ on bounded measurable
functions $F_0, F_1 \in L^\infty(\mu^{[k]})$. -/
theorem integral_mul_hostKraCubeMeasure_succ {𝕜 : Type*} [RCLike 𝕜] (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (k : ℕ) {F₀ F₁ : ((Fin k → Bool) → X) → 𝕜}
    (hF₀ : MemLp F₀ ⊤ (hostKraCubeMeasure μ T k))
    (hF₁ : MemLp F₁ ⊤ (hostKraCubeMeasure μ T k)) :
    ∫ x, F₀ (cubeSliceFalse x) * F₁ (cubeSliceTrue x) ∂hostKraCubeMeasure μ T (k + 1) =
      ∫ y, (hostKraCubeMeasure μ T k)[F₀ | MeasurableSpace.invariants (cubeDiagMap T k)] y *
        (hostKraCubeMeasure μ T k)[F₁ | MeasurableSpace.invariants (cubeDiagMap T k)] y
        ∂hostKraCubeMeasure μ T k := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  have := isProbabilityMeasure_hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k)
  have heq := (cubeJoinMeasurableEquiv X k).measurableEmbedding.integral_map
    (μ := hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k))
    (fun x : (Fin (k + 1) → Bool) → X ↦ F₀ (cubeSliceFalse x) * F₁ (cubeSliceTrue x))
  simp only [cubeJoinMeasurableEquiv_apply, cubeSliceFalse_cubeJoin, cubeSliceTrue_cubeJoin] at heq
  exact heq.trans (integral_mul_hostKraStepMeasure _ _ hF₀ hF₁)

/-- Uniqueness of $\mu^{[k+1]}$: any finite Borel measure $\nu$ on $X^{\{0, 1\}^{k+1}}$ satisfying
the conditional-expectation face-product identity on $L^\infty(\mu^{[k]})$ equals $\mu^{[k+1]}$. -/
theorem eq_hostKraCubeMeasure_succ_of_integral_mul (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (k : ℕ) (ν : Measure ((Fin (k + 1) → Bool) → X)) [IsFiniteMeasure ν]
    (hν : ∀ {F₀ F₁ : ((Fin k → Bool) → X) → ℂ},
      MemLp F₀ ⊤ (hostKraCubeMeasure μ T k) → MemLp F₁ ⊤ (hostKraCubeMeasure μ T k) →
      ∫ x, F₀ (cubeSliceFalse x) * F₁ (cubeSliceTrue x) ∂ν =
        ∫ y, (hostKraCubeMeasure μ T k)[F₀ | MeasurableSpace.invariants (cubeDiagMap T k)] y *
          (hostKraCubeMeasure μ T k)[F₁ | MeasurableSpace.invariants (cubeDiagMap T k)] y
          ∂hostKraCubeMeasure μ T k) : ν = hostKraCubeMeasure μ T (k + 1) := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k; let e := cubeJoinMeasurableEquiv X k
  have : IsFiniteMeasure (Measure.map e.symm ν) := Measure.isFiniteMeasure_map _ _
  have hstep : Measure.map e.symm ν =
      hostKraStepMeasure (hostKraCubeMeasure μ T k) (cubeDiagMap T k) :=
    eq_hostKraStepMeasure_of_integral_mul _ _ _ fun {F₀ F₁} hF₀ hF₁ ↦ by
      have heq := e.symm.measurableEmbedding.integral_map (μ := ν)
        (fun p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X) ↦ F₀ p.1 * F₁ p.2)
      simp only [e, cubeJoinMeasurableEquiv_symm_apply] at heq; exact heq.trans (hν hF₀ hF₁)
  calc ν = Measure.map e (Measure.map e.symm ν) := by
          rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
    _ = hostKraCubeMeasure μ T (k + 1) := by rw [hstep]; rfl

/-- Vertex marginal preservation: every coordinate pushforward of $\mu^{[k]}$ equals $\mu$. -/
theorem map_eval_hostKraCubeMeasure (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (k : ℕ) (ω : Fin k → Bool) :
    Measure.map (fun x : (Fin k → Bool) → X ↦ x ω) (hostKraCubeMeasure μ T k) = μ := by
  induction k with
  | zero => rw [hostKraCubeMeasure_zero, Measure.map_map
      (measurable_pi_apply (X := fun _ : Fin 0 → Bool ↦ X) ω) measurable_const_pi_zero]; exact
        Measure.map_id
  | succ k ih =>
    have := isProbabilityMeasure_hostKraCubeMeasure μ T k
    rw [hostKraCubeMeasure_succ, Measure.map_map
      (measurable_pi_apply (X := fun _ : Fin (k + 1) → Bool ↦ X) ω) (measurable_cubeJoin k)]
    cases hω : ω (Fin.last k)
    · rw [show ((fun x : (Fin (k + 1) → Bool) → X ↦ x ω) ∘ cubeJoin) =
          (fun y : (Fin k → Bool) → X ↦ y (Fin.init ω)) ∘ Prod.fst by ext p; simp [cubeJoin, hω],
        ← Measure.map_map (measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (Fin.init ω))
          measurable_fst, map_fst_hostKraStepMeasure]; exact ih (Fin.init ω)
    · rw [show ((fun x : (Fin (k + 1) → Bool) → X ↦ x ω) ∘ cubeJoin) =
          (fun y : (Fin k → Bool) → X ↦ y (Fin.init ω)) ∘ Prod.snd by ext p; simp [cubeJoin, hω],
        ← Measure.map_map (measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) (Fin.init ω))
          measurable_snd, map_snd_hostKraStepMeasure]; exact ih (Fin.init ω)

/-- Diagonal $T^{[k]}$-invariance of $\mu^{[k]}$ for any measure-preserving $T$ on $(X, \mu)$. -/
theorem measurePreserving_cubeDiagMap_hostKraCubeMeasure {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) (k : ℕ) :
    MeasurePreserving (cubeDiagMap T k) (hostKraCubeMeasure μ T k) (hostKraCubeMeasure μ T k) := by
  induction k with
  | zero =>
    refine ⟨measurable_cubeDiagMap hT.measurable 0, ?_⟩
    rw [hostKraCubeMeasure_zero, Measure.map_map (measurable_cubeDiagMap hT.measurable 0)
      measurable_const_pi_zero, show cubeDiagMap T 0 ∘ (fun (x : X) (_ : Fin 0 → Bool) ↦ x) =
        (fun (x : X) (_ : Fin 0 → Bool) ↦ x) ∘ T from rfl,
      ← Measure.map_map measurable_const_pi_zero hT.measurable, hT.map_eq]
  | succ k ih =>
    have := isProbabilityMeasure_hostKraCubeMeasure μ T k
    have hstep := measurePreserving_prodMap_hostKraStepMeasure (hostKraCubeMeasure μ T k) ih
    refine ⟨measurable_cubeDiagMap hT.measurable (k + 1), ?_⟩
    rw [hostKraCubeMeasure_succ, Measure.map_map (measurable_cubeDiagMap hT.measurable (k + 1))
      (measurable_cubeJoin k), show cubeDiagMap T (k + 1) ∘ cubeJoin = cubeJoin ∘
        Prod.map (cubeDiagMap T k) (cubeDiagMap T k) by
        ext p ω; cases hω : ω (Fin.last k) <;> simp [cubeJoin, hω],
      ← Measure.map_map (measurable_cubeJoin k) hstep.measurable, hstep.map_eq]
end HostKraCubeMeasures

/-! ### 4. Host–Kra Cubic Uniformity Functional and Seminorms -/
section HostKraCubicProd
variable {X : Type*}

/-- Pointwise cubic integrand $\prod_{\omega \in \{0, 1\}^k} \mathcal{C}^{|\omega|_1} f(x_\omega)$
on $X^{\{0, 1\}^k}$, reusing `AddCommGroup.cubeWeight` and `AddCommGroup.parityConj`. -/
noncomputable def hostKraCubicProd (k : ℕ) (f : X → ℂ) (x : (Fin k → Bool) → X) : ℂ :=
  ∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω))

lemma hostKraCubicProd_def (k : ℕ) (f : X → ℂ) (x : (Fin k → Bool) → X) : hostKraCubicProd k f x =
    ∏ ω : Fin k → Bool, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω)) := rfl

/-- At order $k = 0$, the Host–Kra cubic product evaluates $f$ at the unique vertex. -/
theorem hostKraCubicProd_zero (f : X → ℂ) (x : (Fin 0 → Bool) → X) :
    hostKraCubicProd 0 f x = f (x (fun _ ↦ false)) := by
  rw [hostKraCubicProd_def, Fintype.prod_unique, AddCommGroup.cubeWeight_zero,
    AddCommGroup.parityConj_zero]; exact congrArg (f ∘ x) (Subsingleton.elim _ _)

/-- Recursive $(k+1)$-cube factorization of `hostKraCubicProd` into its `false` and `true`
$k$-faces. -/
theorem hostKraCubicProd_succ (k : ℕ) (f : X → ℂ) (x : (Fin (k + 1) → Bool) → X) :
    hostKraCubicProd (k + 1) f x = hostKraCubicProd k f (cubeSliceFalse x) *
      starRingEnd ℂ (hostKraCubicProd k f (cubeSliceTrue x)) := by
  unfold hostKraCubicProd
  let e : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun ω ↦ (Fin.init ω, ω (Fin.last k)),
      fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, e, Equiv.coe_fn_mk, Finset.prod_mul_distrib, mul_comm,
    AddCommGroup.cubeWeight_snoc_false, AddCommGroup.cubeWeight_snoc_true, map_prod]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun η _ ↦ ?_)
  rw [add_comm, AddCommGroup.parityConj_add, AddCommGroup.parityConj_one]; rfl

/-- Continuity of `AddCommGroup.parityConj m` on `ℂ` (identity for even `m`, conjugation for odd
`m`). -/
theorem continuous_parityConj (m : ℕ) : Continuous (AddCommGroup.parityConj m) := by
  by_cases hm : Even m
  · exact (funext (AddCommGroup.parityConj_of_even hm)).symm ▸ continuous_id
  · exact (funext (AddCommGroup.parityConj_of_odd
      (Nat.not_even_iff_odd.mp hm))).symm ▸ Complex.continuous_conj
end HostKraCubicProd

section HostKraCubicSeminorms
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- Boundedness of the cubic integrand `hostKraCubicProd k f` in $L^\infty(\mu^{[k]})$. -/
theorem memLp_top_hostKraCubicProd (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (k : ℕ)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) : MemLp (hostKraCubicProd k f) ⊤ (hostKraCubeMeasure μ T k) := by
  have := isProbabilityMeasure_hostKraCubeMeasure μ T k; classical
  suffices ∀ s : Finset (Fin k → Bool), MemLp (fun x : (Fin k → Bool) → X ↦
      ∏ ω ∈ s, AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω))) ⊤
      (hostKraCubeMeasure μ T k) from this Finset.univ
  intro s; refine Finset.induction_on s (by simpa using memLp_top_const (1 : ℂ)) fun a s has ih ↦ ?_
  have hfa := hf.comp_measurePreserving
    ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) a, map_eval_hostKraCubeMeasure μ T k a⟩
  have ha := hfa.of_le ((continuous_parityConj
    (AddCommGroup.cubeWeight a)).comp_aestronglyMeasurable hfa.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp)
  simpa only [Finset.prod_insert has, Function.comp_apply] using ha.fun_mul (p := ⊤) (q := ⊤) ih

/-- The $k$-th Host–Kra cubic integral
$\int_{X^{\{0, 1\}^k}} \prod_{\omega} \mathcal{C}^{|\omega|_1} f(x_\omega) \, d\mu^{[k]}(x)$. -/
noncomputable def hostKraCubicIntegral (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) : ℂ :=
  ∫ x, hostKraCubicProd k f x ∂hostKraCubeMeasure μ T k

lemma hostKraCubicIntegral_def (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) :
    hostKraCubicIntegral μ T k f = ∫ x, hostKraCubicProd k f x ∂hostKraCubeMeasure μ T k := rfl

/-- The $k$-th Host–Kra dynamical cubic uniformity seminorm
$\|f\|_{U^k(X, \mu, T)} = (\mathrm{Re}\,\Lambda_{U^k}(f))^{1/2^k}$. -/
noncomputable def hostKraCubicSeminorm (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) : ℝ :=
  (hostKraCubicIntegral μ T k f).re ^ ((1 : ℝ) / (2 ^ k : ℝ))

lemma hostKraCubicSeminorm_def (μ : Measure X) (T : X → X) (k : ℕ) (f : X → ℂ) :
    hostKraCubicSeminorm μ T k f =
      (hostKraCubicIntegral μ T k f).re ^ ((1 : ℝ) / (2 ^ k : ℝ)) := rfl

/-- At order $k = 0$, the Host–Kra cubic integral equals $\int f\,d\mu$. -/
theorem hostKraCubicIntegral_zero (μ : Measure X) (T : X → X) (f : X → ℂ) :
    hostKraCubicIntegral μ T 0 f = ∫ x, f x ∂μ := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 0 → Bool ↦ X)
  have hcoe : ⇑e.symm = fun (x : X) (_ : Fin 0 → Bool) ↦ x := rfl
  rw [hostKraCubicIntegral_def, hostKraCubeMeasure_zero, ← hcoe,
    e.symm.measurableEmbedding.integral_map (μ := μ) (hostKraCubicProd 0 f)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hostKraCubicProd_zero,
    hcoe])

private lemma hostKraCubicIntegral_succ_eq_ofReal_integral_norm_sq (μ : Measure X)
    [IsProbabilityMeasure μ] (T : X → X) (k : ℕ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicIntegral μ T (k + 1) f = ((∫ y, ‖(hostKraCubeMeasure μ T k)[hostKraCubicProd k f |
        MeasurableSpace.invariants (cubeDiagMap T k)] y‖ ^ 2 ∂hostKraCubeMeasure μ T k : ℝ) : ℂ) :=
  by
  let ν := hostKraCubeMeasure μ T k; have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  let F := hostKraCubicProd k f; have hF : MemLp F ⊤ ν := memLp_top_hostKraCubicProd μ T k hf
  have hF_conj : MemLp (starRingEnd ℂ ∘ F) ⊤ ν :=
    hF.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hF.aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by simp)
  rw [hostKraCubicIntegral_def, show (fun x ↦ hostKraCubicProd (k + 1) f x) =
      fun x ↦ F (cubeSliceFalse x) * (starRingEnd ℂ ∘ F) (cubeSliceTrue x) from
    funext fun x ↦ hostKraCubicProd_succ k f x, integral_mul_hostKraCubeMeasure_succ μ T k hF
    hF_conj]
  refine (integral_congr_ae ?_).trans integral_ofReal
  filter_upwards [ContinuousLinearMap.comp_condExp_comm (m := MeasurableSpace.invariants
      (cubeDiagMap T k)) (hF.integrable le_top) Complex.conjCLE.toContinuousLinearMap] with y hy
  change starRingEnd ℂ (ν[F | MeasurableSpace.invariants (cubeDiagMap T k)] y) =
    ν[starRingEnd ℂ ∘ F | MeasurableSpace.invariants (cubeDiagMap T k)] y at hy
  rw [← hy, Complex.mul_conj']; norm_cast

/-- For every $k \ge 1$ and $f \in L^\infty(\mu)$, the $k$-th Host–Kra cubic integral is real. -/
theorem hostKraCubicIntegral_im_eq_zero (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    (hostKraCubicIntegral μ T k f).im = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hostKraCubicIntegral_succ_eq_ofReal_integral_norm_sq μ T m hf, Complex.ofReal_im]

/-- For every $k \ge 1$ and $f \in L^\infty(\mu)$, the real part of the $k$-th Host–Kra cubic
integral is nonnegative. -/
theorem hostKraCubicIntegral_re_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    0 ≤ (hostKraCubicIntegral μ T k f).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hostKraCubicIntegral_succ_eq_ofReal_integral_norm_sq μ T m hf, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Nonnegativity $\|f\|_{U^k} \ge 0$ of the Host–Kra cubic seminorm for $k \ge 1$. -/
theorem hostKraCubicSeminorm_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) : 0 ≤ hostKraCubicSeminorm μ T k f :=
  Real.rpow_nonneg (hostKraCubicIntegral_re_nonneg μ T hk hf) _

/-- The $2^k$-th power of the $k$-th Host–Kra cubic seminorm equals the real part of the cubic
integral. -/
theorem hostKraCubicSeminorm_pow_two_pow (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicSeminorm μ T k f ^ (2 ^ k) = (hostKraCubicIntegral μ T k f).re := by
  rw [hostKraCubicSeminorm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (hostKraCubicIntegral_re_nonneg μ T hk hf)]
  push_cast; rw [one_div_mul_cancel (by positivity), Real.rpow_one]

private lemma rpow_pow_two_pow_inv {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    (a ^ (2 ^ k)) ^ ((1 : ℝ) / (2 ^ k : ℝ)) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

private lemma norm_hostKraCubicIntegral_sq_le_succ_re (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (k : ℕ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ‖hostKraCubicIntegral μ T k f‖ ^ 2 ≤ (hostKraCubicIntegral μ T (k + 1) f).re := by
  let ν := hostKraCubeMeasure μ T k; have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  let F := hostKraCubicProd k f; let g := fun y ↦ ‖ν[F | MeasurableSpace.invariants
    (cubeDiagMap T k)] y‖
  have hce2 : MemLp (ν[F | MeasurableSpace.invariants (cubeDiagMap T k)]) 2 ν :=
    ((memLp_top_hostKraCubicProd μ T k hf).mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).condExp
      (by norm_num)
  have hg : Integrable g ν := (hce2.integrable (by norm_num)).norm
  have hg2 : Integrable (fun y ↦ g y ^ 2) ν := hce2.integrable_norm_pow (by norm_num)
  have hnorm_le : ‖hostKraCubicIntegral μ T k f‖ ≤ ∫ y, g y ∂ν := by
    rw [show hostKraCubicIntegral μ T k f = ∫ y, ν[F | MeasurableSpace.invariants
        (cubeDiagMap T k)] y ∂ν from
      (integral_condExp (MeasurableSpace.invariants_le (cubeDiagMap T k))).symm]
    exact norm_integral_le_integral_norm _
  rw [hostKraCubicIntegral_succ_eq_ofReal_integral_norm_sq μ T k hf, Complex.ofReal_re]
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans ?_
  set c : ℝ := ∫ y, g y ∂ν
  have hnn : 0 ≤ ∫ y, (g y - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub : Integrable (fun y ↦ g y ^ 2 - (2 * c) * g y) ν := hg2.sub (hg.const_mul (2 * c))
  rw [show (fun y ↦ (g y - c) ^ 2) = fun y ↦ (g y ^ 2 - (2 * c) * g y) + c ^ 2 by ext y; ring,
    integral_add hsub (integrable_const (c ^ 2)), integral_sub hg2 (hg.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn; nlinarith

/-- Lower bound $\left|\int_X f \, d\mu\right| \le \|f\|_{U^1(X, \mu, T)}$ for
$f \in L^\infty(\mu)$. -/
theorem norm_integral_le_hostKraCubicSeminorm_one (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) {f : X → ℂ} (hf : MemLp f ⊤ μ) : ‖∫ x, f x ∂μ‖ ≤ hostKraCubicSeminorm μ T 1 f := by
  have hsq := norm_hostKraCubicIntegral_sq_le_succ_re μ T 0 hf
  rw [hostKraCubicIntegral_zero, ← hostKraCubicSeminorm_pow_two_pow μ T (le_rfl : 1 ≤ 1) hf,
    pow_one] at hsq
  nlinarith [hostKraCubicSeminorm_nonneg μ T (le_rfl : 1 ≤ 1) hf, norm_nonneg (∫ x, f x ∂μ)]

/-- One-step monotonicity $\|f\|_{U^k(X, \mu, T)} \le \|f\|_{U^{k+1}(X, \mu, T)}$ for all $k \ge 1$
and $f \in L^\infty(\mu)$. -/
theorem hostKraCubicSeminorm_mono_succ (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicSeminorm μ T k f ≤ hostKraCubicSeminorm μ T (k + 1) f := by
  have hre_nn := hostKraCubicIntegral_re_nonneg μ T hk hf
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) ((pow_le_pow_left₀ hre_nn
      (Complex.re_le_norm _) 2).trans (norm_hostKraCubicIntegral_sq_le_succ_re μ T k hf))
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ (k + 1) : ℝ))
  have hlhs : ((hostKraCubicIntegral μ T k f).re ^ 2) ^ ((1 : ℝ) / (2 ^ (k + 1) : ℝ)) =
      hostKraCubicSeminorm μ T k f := by
    rw [hostKraCubicSeminorm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hre_nn]
    congr 1; push_cast; rw [pow_succ']; field_simp
  rwa [hlhs] at hrpow

/-- Transitive monotonicity $\|f\|_{U^j(X, \mu, T)} \le \|f\|_{U^k(X, \mu, T)}$ for all
$1 \le j \le k$ and $f \in L^\infty(\mu)$. -/
theorem hostKraCubicSeminorm_mono (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicSeminorm μ T j f ≤ hostKraCubicSeminorm μ T k f :=
  Nat.le_induction le_rfl
    (fun _ hjm ih ↦ ih.trans (hostKraCubicSeminorm_mono_succ μ T (hj.trans hjm) hf)) k hjk

/-- Mixed $L^1$–$L^\infty$ upper bound
$\|f\|_{U^k(X, \mu, T)}^{2^k} \le \|f\|_{L^1(\mu)} \|f\|_{L^\infty(\mu)}^{2^k - 1}$ for $k \ge 1$
and $f \in L^\infty(\mu)$. -/
theorem hostKraCubicSeminorm_pow_le_l1_mul_linf (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicSeminorm μ T k f ^ (2 ^ k) ≤
      (∫ x, ‖f x‖ ∂μ) * (eLpNorm f ⊤ μ).toReal ^ (2 ^ k - 1) := by
  classical
  let ν := hostKraCubeMeasure μ T k; have := isProbabilityMeasure_hostKraCubeMeasure μ T k
  let M : ℝ := (eLpNorm f ⊤ μ).toReal; let ω₀ : Fin k → Bool := fun _ ↦ false
  have hmp (ω : Fin k → Bool) : MeasurePreserving (fun x : (Fin k → Bool) → X ↦ x ω) ν μ :=
    ⟨measurable_pi_apply (X := fun _ : Fin k → Bool ↦ X) ω, map_eval_hostKraCubeMeasure μ T k ω⟩
  have hae_prod : ∀ᵐ x ∂ν, ‖hostKraCubicProd k f x‖ ≤ ‖f (x ω₀)‖ * M ^ (2 ^ k - 1) := by
    filter_upwards [ae_all_iff.mpr fun ω ↦ (hmp ω).quasiMeasurePreserving.ae
      (ae_norm_le_toReal_eLpNorm_top hf)] with x hx
    rw [hostKraCubicProd_def, norm_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ω₀),
      AddCommGroup.norm_parityConj]
    refine mul_le_mul_of_nonneg_left ((?_ : ∏ ω ∈ Finset.univ.erase ω₀,
        ‖AddCommGroup.parityConj (AddCommGroup.cubeWeight ω) (f (x ω))‖ ≤
        ∏ _ ∈ Finset.univ.erase ω₀, M).trans_eq ?_) (norm_nonneg _)
    · gcongr with ω; rw [AddCommGroup.norm_parityConj]; exact hx ω
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; simp
  have hint_rhs : Integrable (fun x : (Fin k → Bool) → X ↦ ‖f (x ω₀)‖ * M ^ (2 ^ k - 1)) ν :=
    (((hf.comp_measurePreserving (hmp ω₀)).integrable le_top).norm).mul_const _
  have hint_0 : ∫ x : (Fin k → Bool) → X, ‖f (x ω₀)‖ ∂ν = ∫ u, ‖f u‖ ∂μ :=
    (integral_map (hmp ω₀).measurable.aemeasurable ((hmp ω₀).map_eq.symm ▸
      ((hf.integrable le_top).norm).aestronglyMeasurable)).symm.trans (by rw [(hmp ω₀).map_eq])
  rw [hostKraCubicSeminorm_pow_two_pow μ T hk hf]
  exact (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    ((integral_mono_ae ((memLp_top_hostKraCubicProd μ T k hf).integrable le_top).norm hint_rhs
      hae_prod).trans_eq ((integral_mul_const _ _).trans (by rw [hint_0]))))

/-- Upper bound $\|f\|_{U^k(X, \mu, T)} \le \|f\|_{L^\infty(\mu)}$ for $k \ge 1$ and
$f \in L^\infty(\mu)$. -/
theorem hostKraCubicSeminorm_le_eLpNormEssSup (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {k : ℕ} (hk : 1 ≤ k) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    hostKraCubicSeminorm μ T k f ≤ (eLpNorm f ⊤ μ).toReal := by
  let M : ℝ := (eLpNorm f ⊤ μ).toReal; have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hl1 : ∫ x, ‖f x‖ ∂μ ≤ M := (integral_mono_ae ((hf.integrable le_top).norm)
    (integrable_const M) (ae_norm_le_toReal_eLpNorm_top hf)).trans_eq (by simp)
  have hbound : (hostKraCubicIntegral μ T k f).re ≤ M ^ (2 ^ k) := by
    rw [← hostKraCubicSeminorm_pow_two_pow μ T hk hf]
    exact (hostKraCubicSeminorm_pow_le_l1_mul_linf μ T hk hf).trans
      ((mul_le_mul_of_nonneg_right hl1 (pow_nonneg hM_nn _)).trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 2 (by omega))]))
  simpa only [hostKraCubicSeminorm_def, rpow_pow_two_pow_inv hM_nn k, M] using Real.rpow_le_rpow
    (hostKraCubicIntegral_re_nonneg μ T hk hf) hbound
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ k : ℝ))
end HostKraCubicSeminorms

/-! ### 5. Weak-Mixing Collapse of Cubic Measures and Seminorms -/
section WeakMixingCollapse
private lemma map_const_pi_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    Measure.map (fun (x : X) (_ : Fin 0 → Bool) ↦ x) μ = Measure.pi fun _ : Fin 0 → Bool ↦ μ := by
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply measurable_const_pi_zero (MeasurableSet.univ_pi hs),
    show (fun (x : X) (_ : Fin 0 → Bool) ↦ x) ⁻¹' Set.univ.pi s = s (fun _ ↦ false) by
      ext x; exact ⟨fun h ↦ h _ trivial, fun h ω _ ↦ Subsingleton.elim (fun _ ↦ false) ω ▸ h⟩,
    Fintype.prod_unique]
  exact congrArg (fun ω ↦ μ (s ω)) (Subsingleton.elim (α := Fin 0 → Bool) _ _)

private lemma measurePreserving_cubeJoinMeasurableEquiv_pi {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (cubeJoinMeasurableEquiv X k)
      ((Measure.pi fun _ : Fin k → Bool ↦ μ).prod (Measure.pi fun _ : Fin k → Bool ↦ μ))
      (Measure.pi fun _ : Fin (k + 1) → Bool ↦ μ) := by
  refine ⟨(cubeJoinMeasurableEquiv X k).measurable, ?_⟩
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (cubeJoinMeasurableEquiv X k).measurable (MeasurableSet.univ_pi hs)]
  let s₀ := fun η ↦ s (Fin.snoc η false); let s₁ := fun η ↦ s (Fin.snoc η true)
  have hpre : (cubeJoinMeasurableEquiv X k) ⁻¹' Set.univ.pi s =
      (Set.univ.pi s₀) ×ˢ (Set.univ.pi s₁) := by
    ext ⟨y₀, y₁⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, cubeJoinMeasurableEquiv_apply,
      cubeJoin, s₀, s₁]
    refine ⟨fun h ↦ ⟨fun η ↦ by simpa using h (Fin.snoc η false),
        fun η ↦ by simpa using h (Fin.snoc η true)⟩, fun ⟨h₀, h₁⟩ ω ↦ ?_⟩
    rw [← Fin.snoc_init_self ω]; cases ω (Fin.last k)
    · simpa using h₀ (Fin.init ω)
    · simpa using h₁ (Fin.init ω)
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  let eqv : (Fin k → Bool) ⊕ (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
    ⟨Sum.elim (fun η ↦ Fin.snoc η false) (fun η ↦ Fin.snoc η true),
      fun ω ↦ if ω (Fin.last k) then Sum.inr (Fin.init ω) else Sum.inl (Fin.init ω),
      fun q ↦ by cases q <;> simp, fun ω ↦ by
        dsimp only; cases hω : ω (Fin.last k) <;> simp only [Bool.false_eq_true, ↓reduceIte,
          Sum.elim_inl, Sum.elim_inr] <;> rw [← hω, Fin.snoc_init_self]⟩
  rw [← Equiv.prod_comp eqv]; simp [Fintype.prod_sum_type, eqv, s₀, s₁]

private lemma isWeaklyMixing_cubeDiagMap_pi {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hWM : IsWeaklyMixing T μ) (k : ℕ) :
    IsWeaklyMixing (cubeDiagMap T k) (Measure.pi fun _ : Fin k → Bool ↦ μ) := by
  induction k with
  | zero =>
    exact (⟨measurable_const_pi_zero, map_const_pi_zero μ⟩ : MeasurePreserving
      (fun (x : X) (_ : Fin 0 → Bool) ↦ x) μ (Measure.pi fun _ : Fin 0 → Bool ↦ μ)
      ).isWeaklyMixing_of_semiconj hWM
      (measurable_cubeDiagMap hWM.measurePreserving.measurable 0) (fun _ ↦ rfl)
  | succ k ih =>
    exact (measurePreserving_cubeJoinMeasurableEquiv_pi μ k).isWeaklyMixing_of_semiconj
      (ih.prod ih) (measurable_cubeDiagMap hWM.measurePreserving.measurable (k + 1)) fun p ↦ by
        ext ω; cases hω : ω (Fin.last k) <;> simp [cubeJoin, cubeDiagMap, hω]

private lemma condExp_invariants_ae_eq_const_of_ergodic {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {S : Y → Y} (hS : Ergodic S ν) {F : Y → ℂ}
    (hF : Integrable F ν) : ν[F | MeasurableSpace.invariants S] =ᵐ[ν] fun _ ↦ ∫ y, F y ∂ν := by
  have : SigmaFinite (ν.trim (MeasurableSpace.invariants_le S)) :=
    (isFiniteMeasure_trim (MeasurableSpace.invariants_le S)).toSigmaFinite
  refine (ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.invariants_le S) hF
    (fun _ _ _ ↦ integrableOn_const) (fun s hs _ ↦ ?_) aestronglyMeasurable_const).symm
  rcases hS.measure_self_or_compl_eq_zero hs.1.nullMeasurableSet (by rw [hs.2]) with h0 | hc0
  · simp [Measure.restrict_eq_zero.mpr h0]
  · have hμs : ν s = 1 := by
      have h1 := measure_compl hs.1 (measure_ne_top ν s); rw [hc0, measure_univ] at h1
      exact (tsub_eq_zero_iff_le.mp h1.symm).antisymm' prob_le_one
    have hadd := integral_add_compl hs.1 hF
    rw [Measure.restrict_eq_zero.mpr hc0, integral_zero_measure, add_zero] at hadd
    rw [hadd, setIntegral_const, Measure.real, hμs, ENNReal.toReal_one, one_smul]
variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- **Weak-mixing collapse of cubic measures:** on a weakly mixing standard Borel probability
system $(X, \mu, T)$, every Host–Kra cubic measure $\mu^{[k]}$ ($k \in \mathbb{N}$) equals the
independent product measure $\mu^{\otimes \{0, 1\}^k}$. -/
theorem hostKraCubeMeasure_eq_pi_of_isWeaklyMixing {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hWM : IsWeaklyMixing T μ) (k : ℕ) :
    hostKraCubeMeasure μ T k = Measure.pi (fun _ : Fin k → Bool ↦ μ) := by
  induction k with
  | zero => exact map_const_pi_zero μ
  | succ k ih =>
    symm; refine eq_hostKraCubeMeasure_succ_of_integral_mul μ T k _ fun {F₀ F₁} hF₀ hF₁ ↦ ?_
    have := isProbabilityMeasure_hostKraCubeMeasure μ T k; set ν := hostKraCubeMeasure μ T k
    have hlhs := ((measurePreserving_cubeJoinMeasurableEquiv_pi μ k).symm
      (cubeJoinMeasurableEquiv X k)).integral_comp'
      (fun p : ((Fin k → Bool) → X) × ((Fin k → Bool) → X) ↦ F₀ p.1 * F₁ p.2)
    simp only [cubeJoinMeasurableEquiv_symm_apply] at hlhs
    have herg : Ergodic (cubeDiagMap T k) ν :=
      ih.symm ▸ (isWeaklyMixing_cubeDiagMap_pi hWM k).ergodic
    have hmul_ae : (fun y ↦ ν[F₀ | MeasurableSpace.invariants (cubeDiagMap T k)] y *
          ν[F₁ | MeasurableSpace.invariants (cubeDiagMap T k)] y) =ᵐ[ν]
        fun _ ↦ (∫ y, F₀ y ∂ν) * (∫ y, F₁ y ∂ν) := by
      filter_upwards [condExp_invariants_ae_eq_const_of_ergodic herg (hF₀.integrable le_top),
        condExp_invariants_ae_eq_const_of_ergodic herg (hF₁.integrable le_top)] with y hy₀ hy₁
      exact congrArg₂ (· * ·) hy₀ hy₁
    rw [hlhs, integral_prod_mul, integral_congr_ae hmul_ae, integral_const, probReal_univ,
      one_smul, ih]

private lemma norm_hostKraCubicIntegral_of_isWeaklyMixing {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hWM : IsWeaklyMixing T μ) {f : X → ℂ} (hf : MemLp f ⊤ μ) :
    ∀ k : ℕ, ‖hostKraCubicIntegral μ T k f‖ = ‖∫ x, f x ∂μ‖ ^ (2 ^ k)
  | 0 => by simp [hostKraCubicIntegral_zero]
  | k + 1 => by
    have := isProbabilityMeasure_hostKraCubeMeasure μ T k
    have hpi := hostKraCubeMeasure_eq_pi_of_isWeaklyMixing hWM k; set ν := hostKraCubeMeasure μ T k
    have herg : Ergodic (cubeDiagMap T k) ν :=
      hpi.symm ▸ (isWeaklyMixing_cubeDiagMap_pi hWM k).ergodic
    have hae : (fun y ↦ ‖ν[hostKraCubicProd k f | MeasurableSpace.invariants (cubeDiagMap T k)]
        y‖ ^ 2) =ᵐ[ν] fun _ ↦ ‖hostKraCubicIntegral μ T k f‖ ^ 2 := by
      filter_upwards [condExp_invariants_ae_eq_const_of_ergodic herg
        ((memLp_top_hostKraCubicProd μ T k hf).integrable le_top)] with y hy
      rw [hy, hostKraCubicIntegral_def]
    rw [hostKraCubicIntegral_succ_eq_ofReal_integral_norm_sq μ T k hf, integral_congr_ae hae,
      integral_const, probReal_univ, one_smul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), norm_hostKraCubicIntegral_of_isWeaklyMixing hWM hf k,
      ← pow_mul, mul_comm, ← pow_succ']

/-- **Weak-mixing collapse of Host–Kra cubic seminorms:** on a weakly mixing standard Borel
probability system $(X, \mu, T)$, for every $k \ge 1$ and $f \in L^\infty(\mu)$,
$\|f\|_{U^k(X, \mu, T)} = \left|\int_X f \, d\mu\right|$. -/
theorem hostKraCubicSeminorm_eq_norm_integral_of_isWeaklyMixing {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hWM : IsWeaklyMixing T μ) {k : ℕ} (hk : 1 ≤ k)
    {f : X → ℂ} (hf : MemLp f ⊤ μ) : hostKraCubicSeminorm μ T k f = ‖∫ x, f x ∂μ‖ := by
  have hc : hostKraCubicIntegral μ T k f = ((hostKraCubicIntegral μ T k f).re : ℂ) :=
    Complex.ext rfl (by simp [hostKraCubicIntegral_im_eq_zero μ T hk hf])
  have hre : (hostKraCubicIntegral μ T k f).re = ‖∫ x, f x ∂μ‖ ^ (2 ^ k) := by
    rw [← norm_hostKraCubicIntegral_of_isWeaklyMixing hWM hf k]; conv_rhs => rw [hc]
    rw [Complex.norm_real, Real.norm_of_nonneg (hostKraCubicIntegral_re_nonneg μ T hk hf)]
  rw [hostKraCubicSeminorm_def, hre, rpow_pow_two_pow_inv (norm_nonneg _) k]
end WeakMixingCollapse
end MeasureTheory
