module

public import PaperLib.Probability.StatisticalMechanics.SubcriticalIsingCoding.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Probability.Percolation.BernoulliProduct
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Base Cases, Symmetries, Peierls Bounds, and Sharpness Counterexamples

This module establishes unconditional results (under standard Lean axioms) for infinite-volume
Ising Dobrushin–Lanford–Ruelle (DLR) measures, finitary factor-of-i.i.d. codings, $+$-cluster
percolation, and planar sign-change geodesics on $\mathbb{Z}^d$:

1. **Infinite-temperature ($\beta = 0$) DLR existence, uniqueness, and exact finitary coding**:
   `PaperLib.ProbabilityTheory.isIsingDLRMeasure_zero_beta`,
   `PaperLib.ProbabilityTheory.eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta`,
   `PaperLib.ProbabilityTheory.existsUnique_isIsingDLRMeasure_zero_beta`,
   `PaperLib.ProbabilityTheory.zero_le_isingDLRBetaC`,
   `PaperLib.ProbabilityTheory.not_isIsingDLRMeasure_dirac`,
   `PaperLib.ProbabilityTheory.exists_zero_beta_site_finitary_coding`, and
   `PaperLib.ProbabilityTheory.exists_zero_beta_bond_finitary_coding`.
2. **Bipartite spin-flip involution and antiferromagnetic-ferromagnetic DLR duality**:
   `PaperLib.ProbabilityTheory.bipartiteSpinFlip`,
   `PaperLib.ProbabilityTheory.bipartiteSpinFlip_involutive`,
   `PaperLib.ProbabilityTheory.measurable_bipartiteSpinFlip`, and
   `PaperLib.ProbabilityTheory.isIsingDLRMeasure_map_bipartiteSpinFlip_iff`.
3. **Self-avoiding walk Peierls bound and finiteness $h_c(d, \beta) > -\infty$**:
   `PaperLib.ProbabilityTheory.measureReal_all_true_le_pow`,
   `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_cond_le`,
   `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_neg_field`, and
   `PaperLib.ProbabilityTheory.isingPlusCriticalField_ge_of_pos_beta`.
4. **Asymptotic decorrelation of finitary factors and sharpness on phase-coexistence mixtures**:
   `PaperLib.ProbabilityTheory.abs_cov_bool_le_of_finitary_coding`,
   `PaperLib.ProbabilityTheory.tendsto_cov_bool_axis_zero_of_finitary_coding`,
   `PaperLib.ProbabilityTheory.isingPhaseCoexistenceMixture`, and
   `PaperLib.ProbabilityTheory.not_exists_finitary_coding_isingPhaseCoexistenceMixture`.
5. **Planar U-shaped barrier sharpness counterexample for sign-change geodesics**:
   `PaperLib.ProbabilityTheory.planarDetourConfig` and
   `PaperLib.ProbabilityTheory.not_satisfiesIntBondGeodesicTail_planarDetourConfig`.

## Main definitions

- `PaperLib.ProbabilityTheory.fairHalfUnit`: canonical fair Bernoulli parameter $1/2 \in [0, 1]$.
- `PaperLib.ProbabilityTheory.bipartiteSpinFlip`: coordinate-sum parity involution on
  `(Fin d → ℤ) → Bool`.
- `PaperLib.ProbabilityTheory.isingPhaseCoexistenceMixture`: symmetric translation-invariant
  mixture $\frac{1}{2} \delta_{\mathbf{true}} + \frac{1}{2} \delta_{\mathbf{false}}$.
- `PaperLib.ProbabilityTheory.planarDetourConfig`: U-shaped planar $+$-spin barrier
  configuration on $\mathbb{Z}^2$.

## Main results

- `PaperLib.ProbabilityTheory.fairHalfUnit_def`,
  `PaperLib.ProbabilityTheory.coe_fairHalfUnit`,
  `PaperLib.ProbabilityTheory.isIsingDLRMeasure_zero_beta`,
  `PaperLib.ProbabilityTheory.eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta`,
  `PaperLib.ProbabilityTheory.existsUnique_isIsingDLRMeasure_zero_beta`,
  `PaperLib.ProbabilityTheory.zero_le_isingDLRBetaC`,
  `PaperLib.ProbabilityTheory.not_isIsingDLRMeasure_dirac`,
  `PaperLib.ProbabilityTheory.exists_zero_beta_site_finitary_coding`,
  `PaperLib.ProbabilityTheory.exists_zero_beta_bond_finitary_coding`.
- `PaperLib.ProbabilityTheory.bipartiteSpinFlip_def`,
  `PaperLib.ProbabilityTheory.bipartiteSpinFlip_involutive`,
  `PaperLib.ProbabilityTheory.bipartiteSpinFlip_bipartiteSpinFlip`,
  `PaperLib.ProbabilityTheory.measurable_bipartiteSpinFlip`,
  `PaperLib.ProbabilityTheory.isIsingDLRMeasure_map_bipartiteSpinFlip_iff`.
- `PaperLib.ProbabilityTheory.measureReal_all_true_le_pow`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_cond_le`,
  `PaperLib.ProbabilityTheory.intPlusPercolationProb_eq_zero_of_neg_field`,
  `PaperLib.ProbabilityTheory.isingPlusCriticalField_ge_of_pos_beta`.
- `PaperLib.ProbabilityTheory.abs_cov_bool_le_of_finitary_coding`,
  `PaperLib.ProbabilityTheory.tendsto_cov_bool_axis_zero_of_finitary_coding`,
  `PaperLib.ProbabilityTheory.isingPhaseCoexistenceMixture_def`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureIsingPhaseCoexistenceMixture`,
  `PaperLib.ProbabilityTheory.isLatticeSiteTransInvariant_isingPhaseCoexistenceMixture`,
  `PaperLib.ProbabilityTheory.not_exists_finitary_coding_isingPhaseCoexistenceMixture`.
- `PaperLib.ProbabilityTheory.planarDetourConfig_def`,
  `PaperLib.ProbabilityTheory.not_satisfiesIntBondGeodesicTail_planarDetourConfig`.

## References

- R. Peierls (1936), "On Ising's model of ferromagnetism",
  *Math. Proc. Cambridge Philos. Soc.* **32**, no. 3, 477–481
  (DOI: `10.1017/S0305004100019174`).
- Y. Higuchi (1993), "Coexistence of infinite $(\ast)$-clusters II. Ising percolation in two
  dimensions", *Probab. Theory Related Fields* **97**, no. 1–2, 1–33
  (DOI: `10.1007/BF01199310`).
- J. van den Berg and J. E. Steif (1999), "On the existence and nonexistence of finitary codings
  for a class of random fields", *Ann. Probab.* **27**, no. 3, 1501–1522
  (DOI: `10.1214/aop/1022677456`).
- H.-O. Georgii (2011), *Gibbs Measures and Phase Transitions*, 2nd ed., Walter de Gruyter
  (DOI: `10.1515/9783110250329`).
- G. Grimmett (1999), *Percolation*, 2nd ed., Springer, Berlin
  (DOI: `10.1007/978-3-662-03981-6`).
-/

public section

open Combinatorics.Grid Filter MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology PaperLib.ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Section 1: Infinite-Temperature ($\beta = 0$) DLR Uniqueness and Finitary Coding -/

section ZeroBetaBaseCase

/-- Canonical fair probability $1/2 \in [0, 1]$. -/
noncomputable def fairHalfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `fairHalfUnit`. -/
lemma fairHalfUnit_def : fairHalfUnit = ⟨1 / 2, by norm_num, by norm_num⟩ := by rfl

@[simp, grind =]
lemma coe_fairHalfUnit : ((fairHalfUnit : unitInterval) : ℝ) = 1 / 2 := by rfl

private lemma toNNReal_fairHalfUnit :
    (unitInterval.toNNReal fairHalfUnit : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  have hcoe : unitInterval.toNNReal fairHalfUnit = (1 / 2 : NNReal) := by
    ext; simp [fairHalfUnit]
  simp [hcoe]

private lemma toNNReal_symm_fairHalfUnit :
    (unitInterval.toNNReal (unitInterval.symm fairHalfUnit) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  have hcoe : unitInterval.toNNReal (unitInterval.symm fairHalfUnit) = (1 / 2 : NNReal) := by
    ext; simp [fairHalfUnit, unitInterval.coe_symm_eq]; norm_num
  simp [hcoe]

private lemma bernoulliHomMeasure_fair_singleton {V : Type*} (v : V) (b : Bool) :
    bernoulliHomMeasure V fairHalfUnit {ω : V → Bool | ω v = b} = (1 / 2 : ℝ≥0∞) := by
  cases b
  · rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eval_false, toNNReal_symm_fairHalfUnit]
  · rw [bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true, toNNReal_fairHalfUnit]

/-- **Unconditional $\beta = 0$ DLR existence**: for any locally finite simple graph $G$ and any
external field $h \in \mathbb{R}$, the homogeneous fair Bernoulli product measure
`bernoulliHomMeasure V fairHalfUnit` satisfies `IsIsingDLRMeasure G 0 h`. -/
theorem isIsingDLRMeasure_zero_beta {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (h : ℝ) :
    IsIsingDLRMeasure G 0 h (bernoulliHomMeasure V fairHalfUnit) := by
  rw [isIsingDLRMeasure_def]
  refine ⟨inferInstance, fun v b A hA ↦ ?_⟩
  have hindep_fun : iIndepFun (fun (u : V) (ω : V → Bool) ↦ ω u)
      (bernoulliHomMeasure V fairHalfUnit) := by
    rw [bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hindep : Indep (spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v)
      (MeasurableSpace.comap (fun ω : V → Bool ↦ ω v) inferInstance)
      (bernoulliHomMeasure V fairHalfUnit) := by
    have h1 := indep_iSup_of_disjoint
      (m := fun u : V ↦ MeasurableSpace.comap (fun ω : V → Bool ↦ ω u) inferInstance)
      (fun u ↦ (measurable_pi_apply u).comap_le) hindep_fun.iIndep
      (S := ({v}ᶜ : Set V)) (T := {v}) disjoint_compl_left
    rwa [← spinComplementMeasurableSpace_def, iSup_singleton] at h1
  have hvb : MeasurableSet[MeasurableSpace.comap (fun ω : V → Bool ↦ ω v) inferInstance]
      {ω : V → Bool | ω v = b} :=
    ⟨{b}, measurableSet_singleton b, rfl⟩
  have hmul : bernoulliHomMeasure V fairHalfUnit (A ∩ {ω : V → Bool | ω v = b}) =
      bernoulliHomMeasure V fairHalfUnit A *
        bernoulliHomMeasure V fairHalfUnit {ω : V → Bool | ω v = b} :=
    ((Indep_iff _ _ _).mp hindep) A {ω : V → Bool | ω v = b} hA hvb
  simp only [isingGraphCondProb_zero_beta, setIntegral_const, smul_eq_mul]
  rw [measureReal_def, measureReal_def, hmul, bernoulliHomMeasure_fair_singleton v b,
    ENNReal.toReal_mul]
  norm_num

/-- **Unconditional $\beta = 0$ DLR uniqueness**: every infinite-volume Ising DLR measure on $G$
at $\beta = 0$ and external field $h \in \mathbb{R}$ equals `bernoulliHomMeasure V fairHalfUnit`. -/
theorem eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {h : ℝ} {μ : Measure (V → Bool)} (hμ : IsIsingDLRMeasure G 0 h μ) :
    μ = bernoulliHomMeasure V fairHalfUnit := by
  classical
  let ν : Measure Bool := bernoulliMeasure true false fairHalfUnit
  rw [isIsingDLRMeasure_def] at hμ
  rcases hμ with ⟨hprob, hdlr⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  refine ext_of_generate_finite
    (squareCylinders fun _ : V ↦ {s : Set Bool | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ)) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨F, t, _, rfl⟩
  rw [Measure.infinitePi_pi _ (fun v _ ↦ DiscreteMeasurableSpace.forall_measurableSet (t v))]
  induction F using Finset.induction_on with
  | empty => simp [measure_univ]
  | @insert v F hv ih =>
    rw [Finset.prod_insert hv, ← ih]
    let A : Set (V → Bool) := (F : Set V).pi t
    have hA_comp :
        MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A := by
      have hAe : A = ⋂ u : F, (fun ω : V → Bool ↦ ω u.1) ⁻¹' t u.1 := by ext ω; simp [A]
      rw [hAe]
      refine MeasurableSet.iInter fun u ↦ ?_
      have hne : u.1 ≠ v := fun heq ↦ hv (heq ▸ u.2)
      exact measurable_spinComplement_eval (fun x (ω : V → Bool) ↦ ω x) hne
        (DiscreteMeasurableSpace.forall_measurableSet (t u.1))
    have hsplit : (↑(insert v F) : Set V).pi t = A ∩ {ω : V → Bool | ω v ∈ t v} := by
      ext ω
      simp only [Finset.coe_insert, Set.mem_pi, Set.mem_insert_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, A, Finset.mem_coe]
      exact ⟨fun h1 ↦ ⟨fun u hu ↦ h1 u (Or.inr hu), h1 v (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ u hu ↦ hu.elim (fun huv ↦ huv ▸ h2) (h1 u)⟩
    have hdlr_val : ∀ b : Bool, μ.real (A ∩ {ω : V → Bool | ω v = b}) = (1 / 2 : ℝ) * μ.real A :=
      fun b ↦ by
        rw [hdlr v b A hA_comp]
        simp only [isingGraphCondProb_zero_beta, setIntegral_const, smul_eq_mul]
        ring
    have hν_sing : ∀ b : Bool, ν.real {b} = 1 / 2 := fun b ↦ by
      cases b
      · rw [measureReal_def, bernoulliMeasure_apply_of_notMem_of_mem fairHalfUnit
          (measurableSet_singleton false) (by simp) rfl]
        simp [unitInterval.coe_symm_eq]
        norm_num
      · rw [measureReal_def, bernoulliMeasure_apply_of_mem_of_notMem fairHalfUnit
          (measurableSet_singleton true) rfl (by simp)]
        simp
    have hreal_eq : μ.real (A ∩ {ω : V → Bool | ω v ∈ t v}) = ν.real (t v) * μ.real A := by
      by_cases ht : true ∈ t v <;> by_cases hf : false ∈ t v
      · have htv : t v = Set.univ := by ext b; cases b <;> simp [ht, hf]
        have heq : A ∩ {ω : V → Bool | ω v ∈ t v} = A := by simp [htv]
        rw [heq, htv, measureReal_def (μ := ν), measure_univ, ENNReal.toReal_one, one_mul]
      · have htv : t v = {true} := by ext b; cases b <;> simp [ht, hf]
        have heq : A ∩ {ω : V → Bool | ω v ∈ t v} = A ∩ {ω : V → Bool | ω v = true} := by
          simp [htv]
        rw [heq, htv, hdlr_val true, hν_sing true]
      · have htv : t v = {false} := by ext b; cases b <;> simp [ht, hf]
        have heq : A ∩ {ω : V → Bool | ω v ∈ t v} = A ∩ {ω : V → Bool | ω v = false} := by
          simp [htv]
        rw [heq, htv, hdlr_val false, hν_sing false]
      · have htv : t v = ∅ := by ext b; cases b <;> simp [ht, hf]
        have heq : A ∩ {ω : V → Bool | ω v ∈ t v} = ∅ := by simp [htv]
        rw [heq, htv]; simp
    rw [hsplit, ← ofReal_measureReal (μ := μ), hreal_eq,
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (μ := ν),
      ofReal_measureReal (μ := μ)]

/-- Existence and uniqueness of infinite-volume Ising DLR measures at $\beta = 0$. -/
theorem existsUnique_isIsingDLRMeasure_zero_beta {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (h : ℝ) :
    ∃! μ : Measure (V → Bool), IsIsingDLRMeasure G 0 h μ :=
  ⟨bernoulliHomMeasure V fairHalfUnit, isIsingDLRMeasure_zero_beta G h,
    fun _ hμ ↦ eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta hμ⟩

/-- On every locally finite simple graph $G$, the DLR critical inverse temperature satisfies
$0 \le \beta_c(G)$ because uniqueness holds unconditionally at $\beta = 0$. -/
theorem zero_le_isingDLRBetaC {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    (0 : EReal) ≤ isingDLRBetaC G := by
  rw [isingDLRBetaC_def]
  refine le_sSup ?_
  intro β' hβ'₀ hβ'le h μ₁ μ₂ h₁ h₂
  have hβ'eq : β' = 0 := le_antisymm (by exact_mod_cast hβ'le) hβ'₀
  subst hβ'eq
  exact (eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta h₁).trans
    (eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta h₂).symm

/-- No Dirac point-mass measure on a nonempty locally finite simple graph satisfies the Ising DLR
specification, since single-site flip probabilities are strictly positive. -/
theorem not_isIsingDLRMeasure_dirac {V : Type*} [Nonempty V] (G : SimpleGraph V)
    [G.LocallyFinite] (β h : ℝ) (σ : V → Bool) :
    ¬ IsIsingDLRMeasure G β h (Measure.dirac σ) := by
  intro hdirac
  rw [isIsingDLRMeasure_def] at hdirac
  obtain ⟨v⟩ := ‹Nonempty V›
  have hdlr := hdirac.2 v (!σ v) Set.univ MeasurableSet.univ
  have hs_meas : MeasurableSet {ω : V → Bool | ω v = !σ v} :=
    show MeasurableSet ((fun ω : V → Bool ↦ ω v) ⁻¹' {!σ v}) from
      (measurable_pi_apply v) (measurableSet_singleton (!σ v))
  have hnot : σ ∉ {ω : V → Bool | ω v = !σ v} := by
    simp only [Set.mem_ofPred_eq]
    cases σ v <;> simp
  have hlhs : (Measure.dirac σ).real (Set.univ ∩ {ω : V → Bool | ω v = !σ v}) = 0 := by
    rw [Set.univ_inter, measureReal_def, Measure.dirac_apply' σ hs_meas,
      Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
  have hrhs : ∫ ω in Set.univ, isingGraphCondProb G β h v ω (!σ v) ∂Measure.dirac σ =
      isingGraphCondProb G β h v σ (!σ v) := by
    rw [setIntegral_univ]
    exact MeasureTheory.integral_dirac' _ σ
      (measurable_isingGraphCondProb G β h v (!σ v)).stronglyMeasurable
  rw [hlhs, hrhs] at hdlr
  have hpos := isingGraphCondProb_pos G β h v σ (!σ v)
  linarith

private lemma map_fairCoin_decide_eq_bernoulliHomMeasure {V : Type*} (ι : V → ℕ)
    (hι_inj : Function.Injective ι) :
    let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
      (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
    let ν : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    Measure.map (fun (x : ℕ → Fin 2) (v : V) ↦ decide (x (ι v) = 1)) ν =
      bernoulliHomMeasure V fairHalfUnit := by
  classical
  intro p ν
  let decode : V → (ℕ → Fin 2) → Bool := fun v x ↦ decide (x (ι v) = 1)
  have hdec_meas : Measurable (fun (x : ℕ → Fin 2) (v : V) ↦ decode v x) :=
    Measurable.of_eval fun v ↦
      (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι v))
  have : IsProbabilityMeasure (Measure.map (fun x v ↦ decode v x) ν) :=
    (Measure.isProbabilityMeasure_map_iff hdec_meas.aemeasurable).mpr inferInstance
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  refine ext_of_generate_finite
    (squareCylinders fun _ : V ↦ {s : Set Bool | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
      (fun _ ↦ Set.mem_ofPred.mpr MeasurableSet.univ)) ?_ (by rw [measure_univ, measure_univ])
  rintro _ ⟨F, t, _, rfl⟩
  have hcyl_meas : MeasurableSet ((F : Set V).pi t) :=
    MeasurableSet.pi F.countable_toSet fun v _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  rw [Measure.map_apply hdec_meas hcyl_meas,
    Measure.infinitePi_pi _ (fun v _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  let f1 : Fin 2 → Bool := fun a ↦ decide (a = 1)
  have hpre : (fun (x : ℕ → Fin 2) (v : V) ↦ decode v x) ⁻¹' ((F : Set V).pi t) =
      ((F.image ι : Finset ℕ) : Set ℕ).pi
        (fun m ↦ if hm : ∃ v ∈ F, ι v = m then f1 ⁻¹' (t hm.choose) else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro hx m ⟨v, hvF, rfl⟩
      have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2]
      exact hx v hvF
    · intro hx v hvF
      have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
      have hm := hx (ι v) ⟨v, hvF, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2] at hm
      exact hm
  rw [hpre, Measure.infinitePi_pi _ (fun m _ ↦ DiscreteMeasurableSpace.forall_measurableSet _),
    Finset.prod_image (fun u _ v _ huv ↦ hι_inj huv)]
  refine Finset.prod_congr rfl fun v hvF ↦ ?_
  have hex : ∃ u ∈ F, ι u = ι v := ⟨v, hvF, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex), hι_inj hex.choose_spec.2]
  have hp_half : ∀ a : Fin 2, p.toMeasure {a} = (1 / 2 : ℝ≥0∞) := fun a ↦ by
    rw [PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a)]
    simp [p]
  by_cases ht : true ∈ t v <;> by_cases hf : false ∈ t v
  · have htv : t v = Set.univ := by ext b; cases b <;> simp [ht, hf]
    rw [htv, Set.preimage_univ, measure_univ, measure_univ]
  · have htv : t v = {true} := by ext b; cases b <;> simp [ht, hf]
    have hf1 : f1 ⁻¹' {true} = {(1 : Fin 2)} := by ext a; fin_cases a <;> simp [f1]
    rw [htv, hf1, hp_half 1, bernoulliMeasure_apply_of_mem_of_notMem fairHalfUnit
      (measurableSet_singleton true) rfl (by simp), toNNReal_fairHalfUnit]
  · have htv : t v = {false} := by ext b; cases b <;> simp [ht, hf]
    have hf1 : f1 ⁻¹' {false} = {(0 : Fin 2)} := by ext a; fin_cases a <;> simp [f1]
    rw [htv, hf1, hp_half 0, bernoulliMeasure_apply_of_notMem_of_mem fairHalfUnit
      (measurableSet_singleton false) (by simp) rfl, toNNReal_symm_fairHalfUnit]
  · have htv : t v = ∅ := by ext b; cases b <;> simp [ht, hf]
    simp [htv]

private lemma satisfiesStretchedExpLookback_fairCoin_decide {κ : Type*} (ι : κ → ℕ)
    (ν : Measure (ℕ → Fin 2)) :
    SatisfiesStretchedExpLookback ν (fun k x ↦ x k)
      (fun v x ↦ decide (x (ι v) = 1)) (fun v _ ↦ ι v) 1 1 1 := by
  rw [satisfiesStretchedExpLookback_def]
  refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun v k hk ↦ ?_⟩
  have hdet : ∀ x : ℕ → Fin 2,
      DeterminesOnFinset (exploredPrefix (fun v _ ↦ ι v) v k)
        (fun x ↦ decide (x (ι v) = 1)) x := by
    intro x
    rw [determinesOnFinset_iff]
    intro x' hx'
    have hmem : ι v ∈ exploredPrefix (fun v _ ↦ ι v) v k := mem_exploredPrefix.mpr ⟨0, hk, rfl⟩
    simp [hx' (ι v) hmem]
  have hempty : {x : ℕ → Fin 2 |
      ¬ DeterminesOnFinset (exploredPrefix (fun v _ ↦ ι v) v k)
        (fun x ↦ decide (x (ι v) = 1)) x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (hdet x)
  rw [hempty, measureReal_empty]
  positivity

/-- **Site Base Case (under standard Lean axioms)**: at $\beta = 0$ and any external field
$h \in \mathbb{R}$ on $\mathbb{Z}^d$, the unique infinite-volume Ising DLR measure admits an
explicit $2$-letter `ℕ → Fin 2` finitary coding with stretched-exponential lookback tails,
linear cone disjointness of slope $1$, and site translation invariance. -/
theorem exists_zero_beta_site_finitary_coding (d : ℕ) (h : ℝ)
    (μ : Measure ((Fin d → ℤ) → Bool))
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) 0 h μ) :
    ∃ (n : ℕ) (p : PMF (Fin n)) (decode : (Fin d → ℤ) → (ℕ → Fin n) → Bool)
      (seq : (Fin d → ℤ) → ℕ → ℕ) (c₀ ε₀ ε₁ c : ℝ),
      let ν : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
      (∀ v : Fin d → ℤ, Measurable (decode v)) ∧
      SatisfiesStretchedExpLookback ν (fun k x ↦ x k) decode seq c₀ ε₀ ε₁ ∧
      SatisfiesSiteConeDisjoint seq c ∧
      IsLatticeSiteTransInvariant ν decode ∧
      Measure.map (fun (x : ℕ → Fin n) (v : Fin d → ℤ) ↦ decode v x) ν = μ := by
  have hμ_eq := eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta hμ
  obtain ⟨ι, hι_inj⟩ := Countable.exists_injective_nat (Fin d → ℤ)
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
  let decode : (Fin d → ℤ) → (ℕ → Fin 2) → Bool := fun v x ↦ decide (x (ι v) = 1)
  let seq : (Fin d → ℤ) → ℕ → ℕ := fun v _ ↦ ι v
  let ν : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  have hdec_meas : Measurable (fun (x : ℕ → Fin 2) (v : Fin d → ℤ) ↦ decode v x) :=
    Measurable.of_eval fun v ↦
      (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι v))
  have hpush : Measure.map (fun (x : ℕ → Fin 2) (v : Fin d → ℤ) ↦ decode v x) ν =
      bernoulliHomMeasure (Fin d → ℤ) fairHalfUnit :=
    map_fairCoin_decide_eq_bernoulliHomMeasure ι hι_inj
  refine ⟨2, p, decode, seq, 1, 1, 1, 1, ?_, ?_, ?_, ?_, hpush.trans hμ_eq.symm⟩
  · intro v
    exact (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι v))
  · exact satisfiesStretchedExpLookback_fairCoin_decide ι ν
  · rw [satisfiesSiteConeDisjoint_def]
    refine ⟨zero_lt_one, fun u v k hk ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      rw [intL1Dist_self, Nat.cast_zero, mul_zero] at hk
      exact absurd hk (not_lt.mpr (Nat.cast_nonneg k))
    · refine Finset.disjoint_left.mpr fun j hju hjv ↦ ?_
      rcases mem_exploredPrefix.mp hju with ⟨_, _, rfl⟩
      rcases mem_exploredPrefix.mp hjv with ⟨_, _, hseq⟩
      exact huv (hι_inj hseq.symm)
  · rw [isLatticeSiteTransInvariant_def]
    intro z
    have hshift_meas : Measurable (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω (v + z)) :=
      Measurable.of_eval fun v ↦ measurable_pi_apply (v + z)
    have hcomp : (fun (x : ℕ → Fin 2) (v : Fin d → ℤ) ↦ decode (v + z) x) =
        (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω (v + z)) ∘
          (fun (x : ℕ → Fin 2) (v : Fin d → ℤ) ↦ decode v x) := rfl
    rw [hcomp, ← Measure.map_map hshift_meas hdec_meas, hpush]
    have heq_equiv : (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω (v + z)) =
        MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.addRight z).symm := by
      ext ω v
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [heq_equiv, bernoulliHomMeasure_def,
      map_piCongrLeft_bernoulliProdMeasure (fun _ : Fin d → ℤ ↦ fairHalfUnit)
        (Equiv.addRight z).symm]

/-- **Bond Base Case (under standard Lean axioms)**: at $\beta = 0$ and any external field
$h \in \mathbb{R}$ on the line graph of $\mathbb{Z}^d$, the unique infinite-volume Ising DLR
measure admits an explicit $2$-letter `ℕ → Fin 2` finitary coding with stretched-exponential
lookback tails, bond cone disjointness of slope $1$, and bond translation invariance. -/
theorem exists_zero_beta_bond_finitary_coding (d : ℕ) (h : ℝ)
    (μ : Measure ((SimpleGraph.intLatticeGraph d).edgeSet → Bool))
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d).lineGraph 0 h μ) :
    ∃ (n : ℕ) (p : PMF (Fin n)) (decode : Sym2 (Fin d → ℤ) → (ℕ → Fin n) → Bool)
      (seq : Sym2 (Fin d → ℤ) → ℕ → ℕ) (c₀ ε₀ ε₁ c : ℝ),
      let ν : Measure (ℕ → Fin n) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
      (∀ e : Sym2 (Fin d → ℤ), Measurable (decode e)) ∧
      SatisfiesStretchedExpLookback ν (fun k x ↦ x k) decode seq c₀ ε₀ ε₁ ∧
      SatisfiesBondConeDisjoint seq c ∧
      IsLatticeBondTransInvariant ν decode ∧
      Measure.map (fun (x : ℕ → Fin n) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
        decode e.1 x) ν = μ := by
  have hμ_eq := eq_bernoulliHomMeasure_of_isIsingDLRMeasure_zero_beta hμ
  obtain ⟨ι, hι_inj⟩ := Countable.exists_injective_nat (Sym2 (Fin d → ℤ))
  let p : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
  let decode : Sym2 (Fin d → ℤ) → (ℕ → Fin 2) → Bool := fun e x ↦ decide (x (ι e) = 1)
  let seq : Sym2 (Fin d → ℤ) → ℕ → ℕ := fun e _ ↦ ι e
  let ν : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
  have hdec_all_meas : Measurable (fun (x : ℕ → Fin 2) (e : Sym2 (Fin d → ℤ)) ↦ decode e x) :=
    Measurable.of_eval fun e ↦
      (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι e))
  have hpush_all : Measure.map (fun (x : ℕ → Fin 2) (e : Sym2 (Fin d → ℤ)) ↦ decode e x) ν =
      bernoulliHomMeasure (Sym2 (Fin d → ℤ)) fairHalfUnit :=
    map_fairCoin_decide_eq_bernoulliHomMeasure ι hι_inj
  have hpush_edge :
      Measure.map (fun (x : ℕ → Fin 2) (e : (SimpleGraph.intLatticeGraph d).edgeSet) ↦
        decode e.1 x) ν =
        bernoulliHomMeasure ((SimpleGraph.intLatticeGraph d).edgeSet) fairHalfUnit :=
    map_fairCoin_decide_eq_bernoulliHomMeasure
      (fun e : (SimpleGraph.intLatticeGraph d).edgeSet ↦ ι e.1)
      (hι_inj.comp Subtype.coe_injective)
  refine ⟨2, p, decode, seq, 1, 1, 1, 1, ?_, ?_, ?_, ?_, hpush_edge.trans hμ_eq.symm⟩
  · intro e
    exact (measurable_of_finite (fun a : Fin 2 ↦ decide (a = 1))).comp (measurable_pi_apply (ι e))
  · exact satisfiesStretchedExpLookback_fairCoin_decide ι ν
  · rw [satisfiesBondConeDisjoint_def]
    refine ⟨zero_lt_one, fun e₁ _ e₂ _ k hk ↦ ?_⟩
    by_cases he : e₁ = e₂
    · subst he
      rw [intBondDist_self, Nat.cast_zero, mul_zero] at hk
      exact absurd hk (not_lt.mpr (Nat.cast_nonneg k))
    · refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
      rcases mem_exploredPrefix.mp hj₁ with ⟨_, _, rfl⟩
      rcases mem_exploredPrefix.mp hj₂ with ⟨_, _, hseq⟩
      exact he (hι_inj hseq.symm)
  · rw [isLatticeBondTransInvariant_def]
    intro z
    have hshift_meas : Measurable
        (fun (ω : Sym2 (Fin d → ℤ) → Bool) (e : Sym2 (Fin d → ℤ)) ↦ ω (Sym2.map (· + z) e)) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply (Sym2.map (· + z) e)
    have hcomp :
        (fun (x : ℕ → Fin 2) (e : Sym2 (Fin d → ℤ)) ↦ decode (Sym2.map (· + z) e) x) =
          (fun (ω : Sym2 (Fin d → ℤ) → Bool) (e : Sym2 (Fin d → ℤ)) ↦
            ω (Sym2.map (· + z) e)) ∘
            (fun (x : ℕ → Fin 2) (e : Sym2 (Fin d → ℤ)) ↦ decode e x) := rfl
    rw [hcomp, ← Measure.map_map hshift_meas hdec_all_meas, hpush_all]
    let eZ : Equiv (Sym2 (Fin d → ℤ)) (Sym2 (Fin d → ℤ)) :=
      { toFun := Sym2.map (· - z)
        invFun := Sym2.map (· + z)
        left_inv := fun e ↦ by rw [Sym2.map_map]; simp
        right_inv := fun e ↦ by rw [Sym2.map_map]; simp }
    have heq_equiv :
        (fun (ω : Sym2 (Fin d → ℤ) → Bool) (e : Sym2 (Fin d → ℤ)) ↦ ω (Sym2.map (· + z) e)) =
          MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eZ := by
      ext ω e
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eZ]
    rw [heq_equiv, bernoulliHomMeasure_def,
      map_piCongrLeft_bernoulliProdMeasure (fun _ : Sym2 (Fin d → ℤ) ↦ fairHalfUnit) eZ]

end ZeroBetaBaseCase

/-! ### Section 2: Bipartite Spin-Flip Involution and Antiferromagnetic Duality -/

section BipartiteSpinFlip

/-- Coordinate-sum parity involution $\Psi_d$ on `(Fin d → ℤ) → Bool`: preserves $\omega_v$ when
$\sum_i v_i$ is even and flips $\omega_v$ when $\sum_i v_i$ is odd. -/
def bipartiteSpinFlip {d : ℕ} (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) : Bool :=
  if (∑ i : Fin d, v i) % 2 = 0 then ω v else !ω v

/-- Definitional unfolding of `bipartiteSpinFlip`. -/
lemma bipartiteSpinFlip_def {d : ℕ} (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) :
    bipartiteSpinFlip ω v = if (∑ i : Fin d, v i) % 2 = 0 then ω v else !ω v := by rfl

/-- `bipartiteSpinFlip` is an involution on `(Fin d → ℤ) → Bool`. -/
theorem bipartiteSpinFlip_involutive (d : ℕ) :
    Function.Involutive (bipartiteSpinFlip (d := d)) := fun ω ↦ by
  ext v
  simp only [bipartiteSpinFlip_def]
  split_ifs <;> simp

@[simp, grind =]
lemma bipartiteSpinFlip_bipartiteSpinFlip {d : ℕ} (ω : (Fin d → ℤ) → Bool) :
    bipartiteSpinFlip (bipartiteSpinFlip ω) = ω :=
  bipartiteSpinFlip_involutive d ω

/-- Measurability of `bipartiteSpinFlip` on `(Fin d → ℤ) → Bool`. -/
theorem measurable_bipartiteSpinFlip (d : ℕ) :
    Measurable (bipartiteSpinFlip (d := d)) := by
  refine Measurable.of_eval fun v ↦ ?_
  by_cases hp : (∑ i : Fin d, v i) % 2 = 0
  · have heq : (fun c : (Fin d → ℤ) → Bool ↦ bipartiteSpinFlip c v) = fun c ↦ c v := by
      ext c; simp [bipartiteSpinFlip_def, hp]
    rw [heq]
    exact measurable_pi_apply v
  · have heq : (fun c : (Fin d → ℤ) → Bool ↦ bipartiteSpinFlip c v) =
        Bool.not ∘ fun c ↦ c v := by
      ext c; simp [bipartiteSpinFlip_def, hp]
    rw [heq]
    exact (measurable_of_finite Bool.not).comp (measurable_pi_apply v)

private lemma measurable_spinComplement_bipartiteSpinFlip {d : ℕ} (v : Fin d → ℤ) :
    @Measurable ((Fin d → ℤ) → Bool) ((Fin d → ℤ) → Bool)
      (spinComplementMeasurableSpace (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) v)
      (spinComplementMeasurableSpace (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) v)
      (bipartiteSpinFlip (d := d)) := by
  rw [spinComplementMeasurableSpace_def]
  refine measurable_iff_comap_le.mpr ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun w ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hw ↦ ?_
  rw [MeasurableSpace.comap_comp]
  refine measurable_iff_comap_le.mp ?_
  rw [← spinComplementMeasurableSpace_def]
  by_cases hp : (∑ i : Fin d, w i) % 2 = 0
  · have heq : ((fun ω : (Fin d → ℤ) → Bool ↦ ω w) ∘ bipartiteSpinFlip) = fun ω ↦ ω w := by
      ext ω; simp [bipartiteSpinFlip_def, hp]
    rw [heq]
    exact measurable_spinComplement_eval (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) hw
  · have heq : ((fun ω : (Fin d → ℤ) → Bool ↦ ω w) ∘ bipartiteSpinFlip) =
        Bool.not ∘ (fun ω ↦ ω w) := by
      ext ω; simp [bipartiteSpinFlip_def, hp]
    rw [heq]
    exact @Measurable.comp _ _ _
      (spinComplementMeasurableSpace (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) v) _ _
      Bool.not (fun ω ↦ ω w) (measurable_of_finite Bool.not)
      (measurable_spinComplement_eval (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) hw)

private lemma sum_coord_mod_two_ne_of_adj {d : ℕ} {v w : Fin d → ℤ}
    (hadj : (SimpleGraph.intLatticeGraph d).Adj v w) :
    ((∑ i : Fin d, v i) % 2 = 0) ↔ ((∑ i : Fin d, w i) % 2 ≠ 0) := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def] at hadj
  have hcast : ∑ i : Fin d, |v i - w i| = 1 := by
    have h1 := natCast_intL1Norm (v - w)
    rw [hadj] at h1
    exact h1.symm
  have hdiff_parity : (∑ i : Fin d, (v i - w i)) % 2 ≠ 0 := by
    have hcong : (∑ i : Fin d, (v i - w i)) % 2 = (∑ i : Fin d, |v i - w i|) % 2 := by
      have hterm : ∀ x : ℤ, (x - |x|) % 2 = 0 := fun x ↦ by
        rcases le_total 0 x with hx | hx
        · simp [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx]; omega
      have hdvd : (2 : ℤ) ∣ ∑ i : Fin d, ((v i - w i) - |v i - w i|) :=
        Finset.dvd_sum fun i _ ↦ Int.dvd_of_emod_eq_zero (hterm (v i - w i))
      rw [Finset.sum_sub_distrib] at hdvd
      omega
    rw [hcong, hcast]
    decide
  rw [Finset.sum_sub_distrib] at hdiff_parity
  omega

private lemma isingGraphNeighborSum_bipartiteSpinFlip {d : ℕ} (v : Fin d → ℤ)
    (ω : (Fin d → ℤ) → Bool) :
    isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v (bipartiteSpinFlip ω) =
      if (∑ i : Fin d, v i) % 2 = 0 then
        -isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω
      else
        isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω := by
  rw [isingGraphNeighborSum_def, isingGraphNeighborSum_def]
  split_ifs with hp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj := ((SimpleGraph.intLatticeGraph d).mem_neighborFinset v w).mp hw
    have hwp : (∑ i : Fin d, w i) % 2 ≠ 0 := (sum_coord_mod_two_ne_of_adj hadj).mp hp
    simp [bipartiteSpinFlip_def, hwp]
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hadj := ((SimpleGraph.intLatticeGraph d).mem_neighborFinset v w).mp hw
    have hwp : (∑ i : Fin d, w i) % 2 = 0 := by
      have hiff := sum_coord_mod_two_ne_of_adj hadj
      by_contra hne
      exact hp (hiff.mpr hne)
    simp [bipartiteSpinFlip_def, hwp]

/-- **Bipartite antiferromagnetic-ferromagnetic DLR duality**: for every $d \in \mathbb{N}$,
$\beta \in \mathbb{R}$, and Borel measure $\mu$ on `(Fin d → ℤ) → Bool`,
$\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, -\beta, 0)$ if and only if
$(\Psi_d)_* \mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, 0)$. -/
theorem isIsingDLRMeasure_map_bipartiteSpinFlip_iff {d : ℕ} {β : ℝ}
    {μ : Measure ((Fin d → ℤ) → Bool)} :
    IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β 0
        (Measure.map bipartiteSpinFlip μ) ↔
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) (-β) 0 μ := by
  have himp : ∀ (β' : ℝ) (ν : Measure ((Fin d → ℤ) → Bool)),
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) (-β') 0 ν →
      IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β' 0
        (Measure.map bipartiteSpinFlip ν) := by
    intro β' ν hν
    rw [isIsingDLRMeasure_def] at hν ⊢
    rcases hν with ⟨hprob, hdlr⟩
    have hmeas_flip := measurable_bipartiteSpinFlip d
    refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas_flip.aemeasurable).mpr hprob,
      fun v b A hA_comp ↦ ?_⟩
    have hA_meas : MeasurableSet A :=
      (spinComplementMeasurableSpace_le (fun u ↦ measurable_pi_apply u) v) A hA_comp
    have hinter_meas : MeasurableSet (A ∩ {ω | ω v = b}) :=
      hA_meas.inter (show MeasurableSet ((fun ω : (Fin d → ℤ) → Bool ↦ ω v) ⁻¹' {b}) from
        (measurable_pi_apply v) (measurableSet_singleton b))
    have hpre_comp :
        MeasurableSet[spinComplementMeasurableSpace (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) v]
          (bipartiteSpinFlip ⁻¹' A) :=
      measurable_spinComplement_bipartiteSpinFlip v hA_comp
    rw [measureReal_def, Measure.map_apply hmeas_flip hinter_meas,
      setIntegral_map hA_meas
        (measurable_isingGraphCondProb _ β' 0 v b).aestronglyMeasurable
        hmeas_flip.aemeasurable]
    by_cases hp : (∑ i : Fin d, v i) % 2 = 0
    · have hpre_inter : bipartiteSpinFlip ⁻¹' (A ∩ {ω | ω v = b}) =
          (bipartiteSpinFlip ⁻¹' A) ∩ {ω | ω v = b} := by
        ext ω; simp [bipartiteSpinFlip_def, hp]
      have hker : ∀ ω : (Fin d → ℤ) → Bool,
          isingGraphCondProb (SimpleGraph.intLatticeGraph d) β' 0 v (bipartiteSpinFlip ω) b =
            isingGraphCondProb (SimpleGraph.intLatticeGraph d) (-β') 0 v ω b := fun ω ↦ by
        rw [isingGraphCondProb_def, isingGraphCondProb_def,
          isingGraphNeighborSum_bipartiteSpinFlip v ω]
        simp only [hp, ↓reduceIte, zero_add, mul_neg, neg_mul, neg_neg]
      rw [hpre_inter, ← measureReal_def, hdlr v b (bipartiteSpinFlip ⁻¹' A) hpre_comp]
      exact setIntegral_congr_fun (hmeas_flip hA_meas) fun ω _ ↦ (hker ω).symm
    · have hpre_inter : bipartiteSpinFlip ⁻¹' (A ∩ {ω | ω v = b}) =
          (bipartiteSpinFlip ⁻¹' A) ∩ {ω | ω v = !b} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
          bipartiteSpinFlip_def, hp, ↓reduceIte]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ by cases b <;> cases hω : ω v <;> simp_all,
          fun h ↦ by cases b <;> cases hω : ω v <;> simp_all⟩
      have hker : ∀ ω : (Fin d → ℤ) → Bool,
          isingGraphCondProb (SimpleGraph.intLatticeGraph d) β' 0 v (bipartiteSpinFlip ω) b =
            isingGraphCondProb (SimpleGraph.intLatticeGraph d) (-β') 0 v ω (!b) := fun ω ↦ by
        rw [isingGraphCondProb_def, isingGraphCondProb_def,
          isingGraphNeighborSum_bipartiteSpinFlip v ω]
        simp only [hp, ↓reduceIte, isingSpin_not, zero_add, neg_mul, mul_neg, neg_neg]
        rw [add_comm (Real.exp (-(β' * _)))]
      rw [hpre_inter, ← measureReal_def, hdlr v (!b) (bipartiteSpinFlip ⁻¹' A) hpre_comp]
      exact setIntegral_congr_fun (hmeas_flip hA_meas) fun ω _ ↦ (hker ω).symm
  refine ⟨fun hmap ↦ ?_, himp β μ⟩
  have hmap2 := himp (-β) (Measure.map bipartiteSpinFlip μ) (by simpa using hmap)
  rw [Measure.map_map (measurable_bipartiteSpinFlip d) (measurable_bipartiteSpinFlip d),
    show (bipartiteSpinFlip ∘ bipartiteSpinFlip :
      ((Fin d → ℤ) → Bool) → ((Fin d → ℤ) → Bool)) = id from
      funext (bipartiteSpinFlip_involutive d),
    Measure.map_id] at hmap2
  exact hmap2

end BipartiteSpinFlip

/-! ### Section 3: Self-Avoiding Walk Peierls Bound and $h_c(d, \beta) > -\infty$ -/

section PeierlsBound

/-- Single-site conditional domination $\mu(A \cap \{\omega_v = \mathrm{true}\}) \le p \mu(A)$
implies $\mu(\{\forall u \in U, \omega_u = \mathrm{true}\}) \le p^{|U|}$ for every finite set $U$.
-/
theorem measureReal_all_true_le_pow {V : Type*} {μ : Measure (V → Bool)}
    [IsProbabilityMeasure μ] {p : ℝ} (hp₀ : 0 ≤ p)
    (hdom : ∀ (v : V) (A : Set (V → Bool)),
      MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A →
      μ.real (A ∩ {ω : V → Bool | ω v = true}) ≤ p * μ.real A)
    (U : Finset V) :
    μ.real {ω : V → Bool | ∀ u ∈ U, ω u = true} ≤ p ^ U.card := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v U hv ih =>
    let A : Set (V → Bool) := {ω : V → Bool | ∀ u ∈ U, ω u = true}
    have hA_comp :
        MeasurableSet[spinComplementMeasurableSpace (fun u (ω : V → Bool) ↦ ω u) v] A := by
      have hAe : A = ⋂ u : U, (fun ω : V → Bool ↦ ω u.1) ⁻¹' {true} := by
        ext ω; simp [A]
      rw [hAe]
      refine MeasurableSet.iInter fun u ↦ ?_
      have hne : u.1 ≠ v := fun heq ↦ hv (heq ▸ u.2)
      exact measurable_spinComplement_eval (fun x (ω : V → Bool) ↦ ω x) hne
        (measurableSet_singleton true)
    have hsplit : {ω : V → Bool | ∀ u ∈ insert v U, ω u = true} =
        A ∩ {ω : V → Bool | ω v = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_inter_iff, A]
      exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Or.inr hu), h v (Or.inl rfl)⟩,
        fun ⟨h1, h2⟩ u hu ↦ hu.elim (fun huv ↦ huv ▸ h2) (h1 u)⟩
    rw [hsplit, Finset.card_insert_of_notMem hv, pow_succ']
    exact (hdom v A hA_comp).trans (mul_le_mul_of_nonneg_left ih hp₀)

private lemma exists_isPath_length_eq {V : Type*} {G : SimpleGraph V}
    {u w : V} {n : ℕ} (q : G.Walk u w) (hq : q.IsPath) (hlen : n ≤ q.length) :
    ∃ (z : V) (p : G.Walk u z), p.IsPath ∧ p.length = n ∧ ∀ x ∈ p.support, x ∈ q.support := by
  classical
  induction n generalizing u q with
  | zero =>
    exact ⟨u, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl,
      fun x hx ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ SimpleGraph.Walk.start_mem_support q⟩
  | succ n ih =>
    cases q with
    | nil => simp at hlen
    | @cons _ b _ hadj q' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hlen
      obtain ⟨z, p, hp_path, hp_len, hp_sub⟩ := ih q' hq.1 hlen
      have hnotMem : u ∉ p.support := fun hu ↦ hq.2 (hp_sub u hu)
      refine ⟨z, SimpleGraph.Walk.cons hadj p,
        (SimpleGraph.Walk.cons_isPath_iff hadj p).mpr ⟨hp_path, hnotMem⟩,
        by simp [hp_len], fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx ⊢
      exact hx.imp id (hp_sub x)

/-- **Self-avoiding walk Peierls bound**: if single-site conditional $+$-probabilities under $\mu$
are uniformly bounded by $p \ge 0$ with $(2d) p < 1$, then $\theta^+(\mu) = 0$. -/
theorem intPlusPercolationProb_eq_zero_of_cond_le {d : ℕ} {μ : Measure ((Fin d → ℤ) → Bool)}
    [IsProbabilityMeasure μ] {p : ℝ} (hp₀ : 0 ≤ p) (hp_lt : (2 * (d : ℝ)) * p < 1)
    (hdom : ∀ (v : Fin d → ℤ) (A : Set ((Fin d → ℤ) → Bool)),
      MeasurableSet[spinComplementMeasurableSpace (fun u (ω : (Fin d → ℤ) → Bool) ↦ ω u) v] A →
      μ.real (A ∩ {ω : (Fin d → ℤ) → Bool | ω v = true}) ≤ p * μ.real A) :
    intPlusPercolationProb μ = 0 := by
  have hbound : ∀ n : ℕ, intPlusPercolationProb μ ≤ p * ((2 * (d : ℝ)) * p) ^ n := fun n ↦ by
    let P_fin := ((SimpleGraph.intLatticeGraph d).finsetRootedWalkLength n 0).filter
      fun γ ↦ γ.2.IsPath
    have hsub : {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ 0} ⊆
        ⋃ γ ∈ P_fin, {σ : (Fin d → ℤ) → Bool | ∀ u ∈ γ.2.support.toFinset, σ u = true} := by
      intro σ hσ
      obtain ⟨w, hdist, hw_mem⟩ :=
        (inInfiniteIntPlusCluster_iff_forall_exists_intL1Dist_ge.mp hσ) n
      obtain ⟨q, hq_plus⟩ := mem_intPlusCluster_iff.mp hw_mem
      let q_path := q.bypass
      have hq_path_isPath : q_path.IsPath := q.bypass_isPath
      have hq_path_sub : ∀ x ∈ q_path.support, x ∈ q.support := fun x hx ↦
        q.support_bypass_subset_support hx
      have hq_path_len : n ≤ q_path.length := by
        have h1 : intL1Dist 0 w ≤ q_path.length := by
          rw [← SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
          exact SimpleGraph.dist_le q_path
        exact hdist.trans h1
      obtain ⟨z, γ, hγ_path, hγ_len, hγ_sub⟩ :=
        exists_isPath_length_eq q_path hq_path_isPath hq_path_len
      have hmem_P : (⟨z, γ⟩ : Σ z, (SimpleGraph.intLatticeGraph d).Walk 0 z) ∈ P_fin :=
        Finset.mem_filter.mpr ⟨SimpleGraph.mem_finsetRootedWalkLength.mpr hγ_len, hγ_path⟩
      refine Set.mem_biUnion hmem_P fun u hu ↦ ?_
      exact hq_plus u (hq_path_sub u (hγ_sub u (List.mem_toFinset.mp hu)))
    have hterm : ∀ γ ∈ P_fin,
        μ.real {σ : (Fin d → ℤ) → Bool | ∀ u ∈ γ.2.support.toFinset, σ u = true} ≤
          p ^ (n + 1) := fun γ hγ ↦ by
      rcases Finset.mem_filter.mp hγ with ⟨hγ_len, hγ_path⟩
      rw [SimpleGraph.mem_finsetRootedWalkLength] at hγ_len
      have hcard : γ.2.support.toFinset.card = n + 1 := by
        rw [List.toFinset_card_of_nodup hγ_path.support_nodup, SimpleGraph.Walk.length_support,
          hγ_len]
      simpa only [hcard] using measureReal_all_true_le_pow hp₀ hdom γ.2.support.toFinset
    have hcard_P : P_fin.card ≤ (2 * d) ^ n :=
      (Finset.card_filter_le _ _).trans
        (SimpleGraph.card_finsetRootedWalkLength_intLatticeGraph_le d n 0)
    rw [intPlusPercolationProb_def]
    calc μ.real {σ : (Fin d → ℤ) → Bool | InInfiniteIntPlusCluster d σ 0}
        ≤ μ.real (⋃ γ ∈ P_fin,
            {σ : (Fin d → ℤ) → Bool | ∀ u ∈ γ.2.support.toFinset, σ u = true}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ γ ∈ P_fin,
            μ.real {σ : (Fin d → ℤ) → Bool | ∀ u ∈ γ.2.support.toFinset, σ u = true} :=
          measureReal_biUnion_finset_le P_fin _
      _ ≤ ∑ _γ ∈ P_fin, p ^ (n + 1) := Finset.sum_le_sum hterm
      _ = (P_fin.card : ℝ) * p ^ (n + 1) := by simp
      _ ≤ (((2 * d) ^ n : ℕ) : ℝ) * p ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_P) (pow_nonneg hp₀ _)
      _ = p * ((2 * (d : ℝ)) * p) ^ n := by
          push_cast
          rw [pow_succ, mul_pow]
          ring
  have htend : Tendsto (fun n : ℕ ↦ p * ((2 * (d : ℝ)) * p) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hp_lt).const_mul p
  exact le_antisymm (ge_of_tendsto' htend hbound) (intPlusPercolationProb_nonneg μ)

/-- Strongly negative external field $h \le -2d - \frac{\log(2d)}{2\beta}$ ($\beta > 0, d \ge 1$)
forces $\theta^+(\mu) = 0$ for every $\mu \in \mathcal{G}_{\mathrm{DLR}}(\mathbb{G}_d, \beta, h)$.
-/
theorem intPlusPercolationProb_eq_zero_of_neg_field {d : ℕ} (hd : 1 ≤ d) {β h : ℝ}
    (hβ : 0 < β) (hh : h ≤ -2 * (d : ℝ) - Real.log (2 * (d : ℝ)) / (2 * β))
    {μ : Measure ((Fin d → ℤ) → Bool)}
    (hμ : IsIsingDLRMeasure (SimpleGraph.intLatticeGraph d) β h μ) :
    intPlusPercolationProb μ = 0 := by
  rw [isIsingDLRMeasure_def] at hμ
  have : IsProbabilityMeasure μ := hμ.1
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
  let p : ℝ := 1 / (2 * (d : ℝ) + 1)
  have hp₀ : 0 ≤ p := by positivity
  have hp_lt : (2 * (d : ℝ)) * p < 1 := by
    dsimp only [p]
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  refine intPlusPercolationProb_eq_zero_of_cond_le hp₀ hp_lt fun v A hA ↦ ?_
  rw [hμ.2 v true A hA]
  have hker_le : ∀ ω : (Fin d → ℤ) → Bool,
      isingGraphCondProb (SimpleGraph.intLatticeGraph d) β h v ω true ≤ p := fun ω ↦ by
    have hS_abs := abs_isingGraphNeighborSum_le (SimpleGraph.intLatticeGraph d) v ω
    rw [SimpleGraph.intLatticeGraph_degree] at hS_abs
    have hS_le : isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω ≤ 2 * (d : ℝ) := by
      have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
      rw [hcast] at hS_abs
      exact (abs_le.mp hS_abs).2
    have hlin_le : 2 * β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω) ≤
        -Real.log (2 * (d : ℝ)) := by
      have h1 : h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω ≤
          -(Real.log (2 * (d : ℝ)) / (2 * β)) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * β by positivity)
      have h3 : 2 * β * -(Real.log (2 * (d : ℝ)) / (2 * β)) = -Real.log (2 * (d : ℝ)) := by
        field_simp
      linarith
    have hexp_ge : 2 * (d : ℝ) ≤
        Real.exp (-(2 * β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω))) := by
      rw [← Real.exp_log hd_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrew : isingGraphCondProb (SimpleGraph.intLatticeGraph d) β h v ω true =
        1 / (1 + Real.exp
          (-(2 * β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω)))) := by
      rw [isingGraphCondProb_true]
      have he : Real.exp
          (-(2 * β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω))) =
          Real.exp (-(β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω))) /
            Real.exp (β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω)) := by
        rw [← Real.exp_sub]; congr 1; ring
      rw [he]
      have hp_exp : Real.exp (β * (h + isingGraphNeighborSum (SimpleGraph.intLatticeGraph d) v ω))
          ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    rw [hrew]
    dsimp only [p]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hmeas_A : MeasurableSet A :=
    (spinComplementMeasurableSpace_le (fun u ↦ measurable_pi_apply u) v) A hA
  have hint : IntegrableOn
      (fun ω ↦ isingGraphCondProb (SimpleGraph.intLatticeGraph d) β h v ω true) A μ :=
    (Integrable.of_bound
      (measurable_isingGraphCondProb _ β h v true).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (isingGraphCondProb_nonneg _ β h v ω true)]
        exact isingGraphCondProb_le_one _ β h v ω true)).integrableOn
  calc ∫ ω in A, isingGraphCondProb (SimpleGraph.intLatticeGraph d) β h v ω true ∂μ
      ≤ ∫ _ω in A, p ∂μ := setIntegral_mono_on hint (integrableOn_const (measure_ne_top μ A))
          hmeas_A fun ω _ ↦ hker_le ω
    _ = p * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Lower Bound on $h_c(d, \beta)$ (under standard Lean axioms)**: for every $d \ge 1$ and
$\beta > 0$, $(-2d - \frac{\log(2d)}{2\beta} : \overline{\mathbb{R}}) \le h_c(d, \beta)$, and in
particular $\bot < h_c(d, \beta)$. -/
theorem isingPlusCriticalField_ge_of_pos_beta {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ((-2 * (d : ℝ) - Real.log (2 * (d : ℝ)) / (2 * β) : ℝ) : EReal) ≤
      isingPlusCriticalField d β := by
  rw [isingPlusCriticalField_def]
  refine le_sSup ?_
  intro h' hh' μ hμ
  exact intPlusPercolationProb_eq_zero_of_neg_field hd hβ (EReal.coe_le_coe_iff.mp hh') hμ

end PeierlsBound

/-! ### Section 4: Asymptotic Decorrelation and Sharpness on Phase-Coexistence Mixtures -/

section SharpnessPhaseCoexistence

private lemma abs_measureReal_sub_le_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B : Set Ω} :
    |μ.real A - μ.real B| ≤ μ.real {ω : Ω | ¬ (ω ∈ A ↔ ω ∈ B)} := by
  have hAB : A ⊆ B ∪ {ω : Ω | ¬ (ω ∈ A ↔ ω ∈ B)} := fun ω hω ↦
    by_cases Or.inl fun hnotB ↦ Or.inr fun hiff ↦ hnotB (hiff.mp hω)
  have hBA : B ⊆ A ∪ {ω : Ω | ¬ (ω ∈ A ↔ ω ∈ B)} := fun ω hω ↦
    by_cases Or.inl fun hnotA ↦ Or.inr fun hiff ↦ hnotA (hiff.mpr hω)
  have h1 : μ.real A ≤ μ.real B + μ.real {ω : Ω | ¬ (ω ∈ A ↔ ω ∈ B)} :=
    (measureReal_mono hAB (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  have h2 : μ.real B ≤ μ.real A + μ.real {ω : Ω | ¬ (ω ∈ A ↔ ω ∈ B)} :=
    (measureReal_mono hBA (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Quantitative covariance decay for finitary factors of independent fields**: under a mutually
independent finite-alphabet family $X$ with stretched-exponential lookback tails and positive-speed
cone disjointness, spin correlations decay stretched-exponentially in `intL1Dist u v`. -/
theorem abs_cov_bool_le_of_finitary_coding {d : ℕ} {Ω I S : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → S}
    (hindep : iIndepFun X μ) (hX_meas : ∀ i : I, Measurable (X i))
    {decode : (Fin d → ℤ) → (I → S) → Bool} {seq : (Fin d → ℤ) → ℕ → I}
    {c₀ ε₀ ε₁ c : ℝ}
    (hlook : SatisfiesStretchedExpLookback μ X decode seq c₀ ε₀ ε₁)
    (hcone : SatisfiesSiteConeDisjoint seq c)
    {u v : Fin d → ℤ} {k : ℕ} (hk1 : 1 ≤ k) (hkc : (k : ℝ) < c * (intL1Dist u v : ℝ)) :
    |μ.real {ω : Ω | decode u (fun i ↦ X i ω) = true ∧ decode v (fun i ↦ X i ω) = true} -
      μ.real {ω : Ω | decode u (fun i ↦ X i ω) = true} *
        μ.real {ω : Ω | decode v (fun i ↦ X i ω) = true}| ≤
      4 * c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) := by
  rw [satisfiesStretchedExpLookback_def] at hlook
  rw [satisfiesSiteConeDisjoint_def] at hcone
  have ht_pos : 0 ≤ 4 * c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) :=
    mul_nonneg (mul_nonneg (by norm_num) hlook.1.le) (Real.exp_nonneg _)
  by_cases hI : Nonempty I
  · rcases hI with ⟨i₀⟩
    have hΩ_ne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    let s₀ : S := X i₀ (Classical.choice hΩ_ne)
    let Wu : Finset I := exploredPrefix seq u k
    let Wv : Finset I := exploredPrefix seq v k
    have hdisj : Disjoint (Wu : Set I) (Wv : Set I) :=
      Finset.disjoint_coe.mpr (hcone.2 u v k hkc)
    let approx (w : Fin d → ℤ) (W : Finset I) (ω : Ω) : Bool :=
      decode w (fun i ↦ if i ∈ W then X i ω else s₀)
    have happrox_block : ∀ (w : Fin d → ℤ) (W : Finset I),
        Measurable[TauCeti.Probability.blockSigma X (W : Set I)] (approx w W) := fun w W ↦ by
      let proj : Ω → (W → S) := fun ω j ↦ X j.1 ω
      have hproj : Measurable[TauCeti.Probability.blockSigma X (W : Set I)] proj :=
        (@measurable_pi_iff Ω W (fun _ ↦ S)
          (TauCeti.Probability.blockSigma X (W : Set I)) _ proj).mpr fun j ↦
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := (W : Set I)) j.2
      let g : (W → S) → Bool := fun η ↦ decode w (fun i ↦ if hi : i ∈ W then η ⟨i, hi⟩ else s₀)
      have hfun : approx w W = g ∘ proj := by
        ext ω
        dsimp [approx, g, proj]
      rw [hfun]
      exact @Measurable.comp Ω (W → S) Bool
        (TauCeti.Probability.blockSigma X (W : Set I)) _ _ g proj
        (measurable_of_finite g) hproj
    have hindep_approx : IndepFun (approx u Wu) (approx v Wv) μ := by
      have hindep_sub : iIndepFun (fun i : ↥((Wu : Set I) ∪ (Wv : Set I)) ↦ X i) μ :=
        hindep.precomp Subtype.val_injective
      exact TauCeti.Probability.indepFun_of_measurable_blockSigma hindep_sub
        (fun i _ ↦ hX_meas i) hdisj (happrox_block u Wu) (happrox_block v Wv)
    let Au : Set Ω := {ω : Ω | decode u (fun i ↦ X i ω) = true}
    let Av : Set Ω := {ω : Ω | decode v (fun i ↦ X i ω) = true}
    let Bu : Set Ω := approx u Wu ⁻¹' {true}
    let Bv : Set Ω := approx v Wv ⁻¹' {true}
    have hBuBv_mul : μ.real (Bu ∩ Bv) = μ.real Bu * μ.real Bv := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        hindep_approx.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton true)
          (measurableSet_singleton true),
        ENNReal.toReal_mul]
    have herr_u : μ.real {ω : Ω | ¬ (ω ∈ Au ↔ ω ∈ Bu)} ≤
        c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) := by
      have hsub_u : {ω : Ω | ¬ (ω ∈ Au ↔ ω ∈ Bu)} ⊆
          {ω : Ω | ¬ DeterminesOnFinset Wu (decode u) (fun i ↦ X i ω)} := by
        intro ω hdiff hdet
        have heq : decode u (fun i ↦ if i ∈ Wu then X i ω else s₀) =
            decode u (fun i ↦ X i ω) :=
          hdet.eq_of_eqOn fun i hi ↦ by simp [hi]
        exact hdiff (by simp [Au, Bu, approx, heq])
      exact (measureReal_mono hsub_u (measure_ne_top μ _)).trans (hlook.2.2.2 u k hk1)
    have herr_v : μ.real {ω : Ω | ¬ (ω ∈ Av ↔ ω ∈ Bv)} ≤
        c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) := by
      have hsub_v : {ω : Ω | ¬ (ω ∈ Av ↔ ω ∈ Bv)} ⊆
          {ω : Ω | ¬ DeterminesOnFinset Wv (decode v) (fun i ↦ X i ω)} := by
        intro ω hdiff hdet
        have heq : decode v (fun i ↦ if i ∈ Wv then X i ω else s₀) =
            decode v (fun i ↦ X i ω) :=
          hdet.eq_of_eqOn fun i hi ↦ by simp [hi]
        exact hdiff (by simp [Av, Bv, approx, heq])
      exact (measureReal_mono hsub_v (measure_ne_top μ _)).trans (hlook.2.2.2 v k hk1)
    have hdu : |μ.real Au - μ.real Bu| ≤ c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) :=
      (abs_measureReal_sub_le_symmDiff μ).trans herr_u
    have hdv : |μ.real Av - μ.real Bv| ≤ c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) :=
      (abs_measureReal_sub_le_symmDiff μ).trans herr_v
    have hd_inter : |μ.real (Au ∩ Av) - μ.real (Bu ∩ Bv)| ≤
        2 * (c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)) := by
      have hsub : {ω : Ω | ¬ (ω ∈ Au ∩ Av ↔ ω ∈ Bu ∩ Bv)} ⊆
          {ω : Ω | ¬ (ω ∈ Au ↔ ω ∈ Bu)} ∪ {ω : Ω | ¬ (ω ∈ Av ↔ ω ∈ Bv)} := fun ω h ↦ by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        exact h (and_congr hnot.1 hnot.2)
      calc |μ.real (Au ∩ Av) - μ.real (Bu ∩ Bv)|
          ≤ μ.real {ω : Ω | ¬ (ω ∈ Au ∩ Av ↔ ω ∈ Bu ∩ Bv)} := abs_measureReal_sub_le_symmDiff μ
        _ ≤ μ.real ({ω : Ω | ¬ (ω ∈ Au ↔ ω ∈ Bu)} ∪ {ω : Ω | ¬ (ω ∈ Av ↔ ω ∈ Bv)}) :=
            measureReal_mono hsub (measure_ne_top μ _)
        _ ≤ μ.real {ω : Ω | ¬ (ω ∈ Au ↔ ω ∈ Bu)} +
              μ.real {ω : Ω | ¬ (ω ∈ Av ↔ ω ∈ Bv)} := measureReal_union_le _ _
        _ ≤ 2 * (c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)) := by linarith
    have hd_prod : |μ.real Au * μ.real Av - μ.real Bu * μ.real Bv| ≤
        2 * (c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)) := by
      calc |μ.real Au * μ.real Av - μ.real Bu * μ.real Bv|
          = |(μ.real Au - μ.real Bu) * μ.real Av + μ.real Bu * (μ.real Av - μ.real Bv)| := by
            ring_nf
        _ ≤ |(μ.real Au - μ.real Bu) * μ.real Av| +
              |μ.real Bu * (μ.real Av - μ.real Bv)| := abs_add_le _ _
        _ = |μ.real Au - μ.real Bu| * μ.real Av +
              μ.real Bu * |μ.real Av - μ.real Bv| := by
            rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
              abs_of_nonneg (a := μ.real Bu) measureReal_nonneg]
        _ ≤ |μ.real Au - μ.real Bu| * 1 + 1 * |μ.real Av - μ.real Bv| :=
            add_le_add (mul_le_mul_of_nonneg_left measureReal_le_one (abs_nonneg _))
              (mul_le_mul_of_nonneg_right measureReal_le_one (abs_nonneg _))
        _ ≤ 2 * (c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)) := by linarith
    change |μ.real (Au ∩ Av) - μ.real Au * μ.real Av| ≤ 4 * c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁)
    rw [hBuBv_mul] at hd_inter
    calc |μ.real (Au ∩ Av) - μ.real Au * μ.real Av|
        = |(μ.real (Au ∩ Av) - μ.real Bu * μ.real Bv) -
            (μ.real Au * μ.real Av - μ.real Bu * μ.real Bv)| := by ring_nf
      _ ≤ |μ.real (Au ∩ Av) - μ.real Bu * μ.real Bv| +
            |μ.real Au * μ.real Av - μ.real Bu * μ.real Bv| := abs_sub _ _
      _ ≤ 4 * c₀ * Real.exp (-ε₀ * (k : ℝ) ^ ε₁) := by linarith
  · have hEmpty : IsEmpty I := not_nonempty_iff.mp hI
    have hconst_u : ∀ ω₁ ω₂ : Ω, decode u (fun i ↦ X i ω₁) = decode u (fun i ↦ X i ω₂) :=
      fun _ _ ↦ congrArg (decode u) (Subsingleton.elim _ _)
    have hconst_v : ∀ ω₁ ω₂ : Ω, decode v (fun i ↦ X i ω₁) = decode v (fun i ↦ X i ω₂) :=
      fun _ _ ↦ congrArg (decode v) (Subsingleton.elim _ _)
    have hΩ_ne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
    let ω₀ := Classical.choice hΩ_ne
    have hcov_zero :
        μ.real {ω : Ω | decode u (fun i ↦ X i ω) = true ∧ decode v (fun i ↦ X i ω) = true} -
          μ.real {ω : Ω | decode u (fun i ↦ X i ω) = true} *
            μ.real {ω : Ω | decode v (fun i ↦ X i ω) = true} = 0 := by
      have hu_eq : {ω : Ω | decode u (fun i ↦ X i ω) = true} =
          if decode u (fun i ↦ X i ω₀) = true then Set.univ else ∅ := by
        ext ω; simp [hconst_u ω ω₀]
      have hv_eq : {ω : Ω | decode v (fun i ↦ X i ω) = true} =
          if decode v (fun i ↦ X i ω₀) = true then Set.univ else ∅ := by
        ext ω; simp [hconst_v ω ω₀]
      have huv_eq : {ω : Ω | decode u (fun i ↦ X i ω) = true ∧
            decode v (fun i ↦ X i ω) = true} =
          {ω : Ω | decode u (fun i ↦ X i ω) = true} ∩
            {ω : Ω | decode v (fun i ↦ X i ω) = true} := rfl
      rw [huv_eq, hu_eq, hv_eq]
      split_ifs <;> simp
    rw [hcov_zero, abs_zero]
    exact ht_pos

/-- Along the first coordinate axis $n e_0 \in \mathbb{Z}^d$ ($d \ge 1$), spin covariances of any
finitary factor satisfying stretched-exponential lookback and linear cone disjointness vanish as
$n \to \infty$. -/
theorem tendsto_cov_bool_axis_zero_of_finitary_coding {d : ℕ} (hd : 1 ≤ d) {Ω I S : Type*}
    [MeasurableSpace Ω] [DecidableEq I] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : I → Ω → S}
    (hindep : iIndepFun X μ) (hX_meas : ∀ i : I, Measurable (X i))
    {decode : (Fin d → ℤ) → (I → S) → Bool} {seq : (Fin d → ℤ) → ℕ → I}
    {c₀ ε₀ ε₁ c : ℝ}
    (hlook : SatisfiesStretchedExpLookback μ X decode seq c₀ ε₀ ε₁)
    (hcone : SatisfiesSiteConeDisjoint seq c) :
    Tendsto (fun n : ℕ ↦
      μ.real {ω : Ω | decode 0 (fun i ↦ X i ω) = true ∧
          decode (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) (fun i ↦ X i ω) = true} -
        μ.real {ω : Ω | decode 0 (fun i ↦ X i ω) = true} *
          μ.real {ω : Ω | decode (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) (fun i ↦ X i ω) = true})
      atTop (𝓝 0) := by
  have hlook' := hlook
  have hcone' := hcone
  rw [satisfiesStretchedExpLookback_def] at hlook'
  rw [satisfiesSiteConeDisjoint_def] at hcone'
  let kn (n : ℕ) : ℕ := ⌊c * (n : ℝ) / 2⌋₊
  have hc_pos : 0 < c := hcone'.1
  have hkn_top : Tendsto (fun n : ℕ ↦ (kn n : ℝ)) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ c * (n : ℝ) / 2 - 1) atTop atTop :=
      Tendsto.atTop_add
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hc_pos).atTop_mul_const (by norm_num))
        tendsto_const_nhds
    exact tendsto_atTop_mono (fun n ↦ (Nat.sub_one_lt_floor _).le) hlin
  have hrpow_top : Tendsto (fun n : ℕ ↦ (kn n : ℝ) ^ ε₁) atTop atTop :=
    (tendsto_rpow_atTop hlook'.2.2.1).comp hkn_top
  have hexp_zero : Tendsto (fun n : ℕ ↦ 4 * c₀ * Real.exp (-ε₀ * (kn n : ℝ) ^ ε₁))
      atTop (𝓝 0) := by
    have hneg : Tendsto (fun n : ℕ ↦ -ε₀ * (kn n : ℝ) ^ ε₁) atTop atBot := by
      have hpos_top : Tendsto (fun n : ℕ ↦ ε₀ * (kn n : ℝ) ^ ε₁) atTop atTop :=
        Tendsto.const_mul_atTop hlook'.2.1 hrpow_top
      have hneg' := Filter.tendsto_neg_atTop_atBot.comp hpos_top
      simpa only [Function.comp_def, neg_mul] using hneg'
    have hexp_bot := (Real.tendsto_exp_atBot.comp hneg).const_mul (4 * c₀)
    simpa only [Function.comp_def, mul_zero] using hexp_bot
  refine squeeze_zero_norm' ?_ hexp_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / c))
  refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_gt : 2 / c < (n : ℝ) := hN n (le_of_max_le_left hn)
  have hcn2 : (1 : ℕ) ≤ c * (n : ℝ) / 2 := by
    have h1 := mul_lt_mul_of_pos_left hn_gt hc_pos
    have h2 : c * (2 / c) = 2 := by field_simp
    norm_num
    linarith
  have hkn_ge1 : 1 ≤ kn n := Nat.le_floor hcn2
  have hdist_eq : intL1Dist (0 : Fin d → ℤ) (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) = n := by
    rw [intL1Dist_zero_left, intL1Norm_intAxisPoint, Int.natAbs_natCast]
  have hkn_lt :
      (kn n : ℝ) < c * (intL1Dist (0 : Fin d → ℤ) (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) : ℝ) :=
    calc (kn n : ℝ) ≤ c * (n : ℝ) / 2 := Nat.floor_le (by positivity)
      _ < c * (n : ℝ) := by linarith
      _ = c * (intL1Dist (0 : Fin d → ℤ) (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) : ℝ) := by
          rw [hdist_eq]
  rw [Real.norm_eq_abs]
  exact abs_cov_bool_le_of_finitary_coding hindep hX_meas hlook hcone hkn_ge1 hkn_lt

/-- Symmetric translation-invariant phase-coexistence mixture
$\mu_{\mathrm{mix}} = \frac{1}{2}\delta_{\mathbf{true}} + \frac{1}{2}\delta_{\mathbf{false}}$ on
`(Fin d → ℤ) → Bool`. -/
noncomputable def isingPhaseCoexistenceMixture (d : ℕ) : Measure ((Fin d → ℤ) → Bool) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ true) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ false)

/-- Definitional unfolding of `isingPhaseCoexistenceMixture`. -/
lemma isingPhaseCoexistenceMixture_def (d : ℕ) :
    isingPhaseCoexistenceMixture d =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ true) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (fun _ ↦ false) := by rfl

/-- `isingPhaseCoexistenceMixture d` is a probability measure. -/
instance instIsProbabilityMeasureIsingPhaseCoexistenceMixture (d : ℕ) :
    IsProbabilityMeasure (isingPhaseCoexistenceMixture d) where
  measure_univ := by
    rw [isingPhaseCoexistenceMixture_def]
    simp only [add_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    exact ENNReal.add_halves 1

/-- `isingPhaseCoexistenceMixture d` is site translation-invariant. -/
theorem isLatticeSiteTransInvariant_isingPhaseCoexistenceMixture (d : ℕ) :
    IsLatticeSiteTransInvariant (isingPhaseCoexistenceMixture d)
      (fun v (ω : (Fin d → ℤ) → Bool) ↦ ω v) := by
  rw [isLatticeSiteTransInvariant_def]
  intro z
  have hshift_meas : Measurable (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω (v + z)) :=
    Measurable.of_eval fun v ↦ measurable_pi_apply (v + z)
  have hid : (fun (ω : (Fin d → ℤ) → Bool) (v : Fin d → ℤ) ↦ ω v) = id := rfl
  rw [hid, Measure.map_id]
  ext s hs
  simp only [isingPhaseCoexistenceMixture_def, Measure.map_apply hshift_meas hs, add_apply,
    smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hshift_meas hs), smul_eq_mul]
  rfl

/-- **Sharpness of Subcriticality**: on $\mathbb{Z}^d$ ($d \ge 1$), the translation-invariant
symmetric phase-coexistence mixture `isingPhaseCoexistenceMixture d` cannot be represented as the
pushforward of any finite-alphabet mutually independent family satisfying stretched-exponential
lookback tails and positive-speed cone disjointness. -/
theorem not_exists_finitary_coding_isingPhaseCoexistenceMixture {d : ℕ} (hd : 1 ≤ d)
    {Ω I S : Type*} [MeasurableSpace Ω] [DecidableEq I] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Finite S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → S) (hindep : iIndepFun X μ) (hX_meas : ∀ i : I, Measurable (X i))
    (decode : (Fin d → ℤ) → (I → S) → Bool) (seq : (Fin d → ℤ) → ℕ → I)
    (hdec_meas : ∀ v : Fin d → ℤ, Measurable (fun ω ↦ decode v (fun i ↦ X i ω)))
    {c₀ ε₀ ε₁ c : ℝ} :
    ¬ (SatisfiesStretchedExpLookback μ X decode seq c₀ ε₀ ε₁ ∧
        SatisfiesSiteConeDisjoint seq c ∧
        Measure.map (fun (ω : Ω) (v : Fin d → ℤ) ↦ decode v (fun i ↦ X i ω)) μ =
          isingPhaseCoexistenceMixture d) := by
  rintro ⟨hlook, hcone, hpush⟩
  let Φ : Ω → ((Fin d → ℤ) → Bool) := fun ω v ↦ decode v (fun i ↦ X i ω)
  have hΦ_meas : Measurable Φ := Measurable.of_eval hdec_meas
  have hsing_prob : ∀ v : Fin d → ℤ,
      μ.real {ω : Ω | decode v (fun i ↦ X i ω) = true} = 1 / 2 := fun v ↦ by
    have hset : {ω : Ω | decode v (fun i ↦ X i ω) = true} =
        Φ ⁻¹' {σ : (Fin d → ℤ) → Bool | σ v = true} := rfl
    have hms : MeasurableSet {σ : (Fin d → ℤ) → Bool | σ v = true} :=
      show MeasurableSet ((fun σ : (Fin d → ℤ) → Bool ↦ σ v) ⁻¹' {true}) from
        (measurable_pi_apply v) (measurableSet_singleton true)
    rw [hset, measureReal_def, ← Measure.map_apply hΦ_meas hms, hpush,
      isingPhaseCoexistenceMixture_def]
    simp [Measure.dirac_apply' _ hms]
  have hpair_prob : ∀ v : Fin d → ℤ,
      μ.real {ω : Ω | decode 0 (fun i ↦ X i ω) = true ∧ decode v (fun i ↦ X i ω) = true} =
        1 / 2 := fun v ↦ by
    have hset : {ω : Ω | decode 0 (fun i ↦ X i ω) = true ∧ decode v (fun i ↦ X i ω) = true} =
        Φ ⁻¹' ({σ : (Fin d → ℤ) → Bool | σ 0 = true} ∩
          {σ : (Fin d → ℤ) → Bool | σ v = true}) := rfl
    have hms0 : MeasurableSet {σ : (Fin d → ℤ) → Bool | σ 0 = true} :=
      show MeasurableSet ((fun σ : (Fin d → ℤ) → Bool ↦ σ 0) ⁻¹' {true}) from
        (measurable_pi_apply (0 : Fin d → ℤ)) (measurableSet_singleton true)
    have hmsv : MeasurableSet {σ : (Fin d → ℤ) → Bool | σ v = true} :=
      show MeasurableSet ((fun σ : (Fin d → ℤ) → Bool ↦ σ v) ⁻¹' {true}) from
        (measurable_pi_apply v) (measurableSet_singleton true)
    have hms : MeasurableSet ({σ : (Fin d → ℤ) → Bool | σ 0 = true} ∩
        {σ : (Fin d → ℤ) → Bool | σ v = true}) := hms0.inter hmsv
    rw [hset, measureReal_def, ← Measure.map_apply hΦ_meas hms, hpush,
      isingPhaseCoexistenceMixture_def]
    simp [Measure.dirac_apply' _ hms]
  have htend := tendsto_cov_bool_axis_zero_of_finitary_coding hd hindep hX_meas hlook hcone
  have hconst : (fun n : ℕ ↦
      μ.real {ω : Ω | decode 0 (fun i ↦ X i ω) = true ∧
          decode (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) (fun i ↦ X i ω) = true} -
        μ.real {ω : Ω | decode 0 (fun i ↦ X i ω) = true} *
          μ.real {ω : Ω | decode (intAxisPoint d ⟨0, hd⟩ (n : ℤ)) (fun i ↦ X i ω) = true}) =
      fun _ : ℕ ↦ (1 / 4 : ℝ) := by
    ext n
    rw [hpair_prob, hsing_prob, hsing_prob]
    norm_num
  rw [hconst] at htend
  have heq : (1 / 4 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  norm_num at heq

end SharpnessPhaseCoexistence

/-! ### Section 5: Planar U-Shaped Barrier Sharpness Counterexample for Sign-Change Geodesics -/

section PlanarBarrierSharpness

/-- Explicit U-shaped $+$-spin barrier configuration on $\mathbb{Z}^2$ connecting $(0, 0)$ to
$(2, 0)$ exclusively through $(1, 2)$. -/
def planarDetourConfig (u : Fin 2 → ℤ) : Bool :=
  (u 0 = 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ 2) ∨ (u 1 = 2 ∧ 0 ≤ u 0 ∧ u 0 ≤ 2) ∨
    (u 0 = 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ 2)

/-- Definitional unfolding of `planarDetourConfig`. -/
lemma planarDetourConfig_def (u : Fin 2 → ℤ) :
    planarDetourConfig u =
      decide ((u 0 = 0 ∧ 0 ≤ u 1 ∧ u 1 ≤ 2) ∨ (u 1 = 2 ∧ 0 ≤ u 0 ∧ u 0 ≤ 2) ∨
        (u 0 = 2 ∧ 0 ≤ u 1 ∧ u 1 ≤ 2)) := by rfl

private lemma planarDetourConfig_walk_contains_bridge
    {p : (SimpleGraph.intLatticeGraph 2).Walk 0 (intAxisPoint 2 0 2)}
    (hp : ∀ x ∈ p.support, planarDetourConfig x = true) :
    (![1, 2] : Fin 2 → ℤ) ∈ p.support := by
  have hconn : ∀ (u w : Fin 2 → ℤ) (q : (SimpleGraph.intLatticeGraph 2).Walk u w),
      u 0 ≤ 1 → 1 ≤ w 0 → (∀ x ∈ q.support, planarDetourConfig x = true) →
      (![1, 2] : Fin 2 → ℤ) ∈ q.support := by
    intro u w q
    induction q with
    | @nil u =>
      intro hu hw hq
      have hu1 : u 0 = 1 := le_antisymm hu hw
      have hdet : planarDetourConfig u = true := hq u (SimpleGraph.Walk.start_mem_support _)
      simp only [planarDetourConfig, decide_eq_true_eq] at hdet
      have hu2 : u 1 = 2 := by omega
      have heq : u = (![1, 2] : Fin 2 → ℤ) := by ext i; fin_cases i <;> simp [hu1, hu2]
      exact heq ▸ SimpleGraph.Walk.start_mem_support _
    | @cons a b c hadj q' ih =>
      intro ha hc hq
      have ha_det : planarDetourConfig a = true := hq a List.mem_cons_self
      have hq' : ∀ x ∈ q'.support, planarDetourConfig x = true :=
        fun x hx ↦ hq x (List.mem_cons_of_mem a hx)
      rcases (by omega : a 0 = 1 ∨ a 0 ≤ 0) with ha1 | ha0
      · simp only [planarDetourConfig, decide_eq_true_eq] at ha_det
        have ha2 : a 1 = 2 := by omega
        have heq : a = (![1, 2] : Fin 2 → ℤ) := by ext i; fin_cases i <;> simp [ha1, ha2]
        exact heq ▸ List.mem_cons_self
      · have hstep_le : |a 0 - b 0| ≤ 1 := by
          rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj
          have h1nonneg : 0 ≤ |a 1 - b 1| := abs_nonneg _
          linarith
        have hb0 : b 0 ≤ 1 := by
          have habs := abs_le.mp hstep_le
          omega
        exact List.mem_cons_of_mem a (ih hb0 hc hq')
  exact hconn 0 (intAxisPoint 2 0 2) p (by simp) (by simp) hp

/-- **Sharpness of $|h| < h_c(\beta)$ for planar sign-change geodesics**: under
`Measure.dirac planarDetourConfig`, every sign-change geodesic from $(0, 0)$ to $(2, 0)$ has
length at least $6 > 2 \cdot \|(2, 0) - (0, 0)\|_1$, refuting `SatisfiesIntBondGeodesicTail` at
$(c_1, c_2, c_3) = (2, 1/2, 1)$. -/
theorem not_satisfiesIntBondGeodesicTail_planarDetourConfig :
    ¬ SatisfiesIntBondGeodesicTail (Measure.dirac planarDetourConfig)
      (fun e ω ↦ isingSignChangeEdgeWeight ω e) 2 (1 / 2) 1 := by
  intro htail
  rw [satisfiesIntBondGeodesicTail_def] at htail
  let v₂ : Fin 2 → ℤ := intAxisPoint 2 0 2
  have hv₂_eq : v₂ = (![2, 0] : Fin 2 → ℤ) := by
    ext i; fin_cases i <;> simp [v₂]
  have hbound := htail.2.2.2 0 v₂
  have hdist : intL1Dist (0 : Fin 2 → ℤ) v₂ = 2 := by
    rw [intL1Dist_zero_left, intL1Norm_intAxisPoint]; rfl
  have hadj_mk : ∀ a b : Fin 2 → ℤ, intL1Dist a b = 1 → (SimpleGraph.intLatticeGraph 2).Adj a b :=
    fun a b h ↦ SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mpr h
  have hd01 : intL1Dist (0 : Fin 2 → ℤ) (![0, 1] : Fin 2 → ℤ) = 1 := by
    simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  have hd12 : intL1Dist (![0, 1] : Fin 2 → ℤ) (![0, 2] : Fin 2 → ℤ) = 1 := by
    simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  have hd2m : intL1Dist (![0, 2] : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ) = 1 := by
    simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  have hdm2 : intL1Dist (![1, 2] : Fin 2 → ℤ) (![2, 2] : Fin 2 → ℤ) = 1 := by
    simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  have hd21 : intL1Dist (![2, 2] : Fin 2 → ℤ) (![2, 1] : Fin 2 → ℤ) = 1 := by
    simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  have hd10 : intL1Dist (![2, 1] : Fin 2 → ℤ) v₂ = 1 := by
    rw [hv₂_eq]; simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
  let pdetour : (SimpleGraph.intLatticeGraph 2).Walk 0 v₂ :=
    SimpleGraph.Walk.cons (hadj_mk _ _ hd01)
      (SimpleGraph.Walk.cons (hadj_mk _ _ hd12)
        (SimpleGraph.Walk.cons (hadj_mk _ _ hd2m)
          (SimpleGraph.Walk.cons (hadj_mk _ _ hdm2)
            (SimpleGraph.Walk.cons (hadj_mk _ _ hd21)
              (SimpleGraph.Walk.cons (hadj_mk _ _ hd10) SimpleGraph.Walk.nil)))))
  have hdetour_true : ∀ x ∈ pdetour.support, planarDetourConfig x = true := by
    intro x hx
    simp only [pdetour, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [planarDetourConfig, hv₂_eq]
  have hp_zero : intWalkBondPassageTime (isingSignChangeEdgeWeight planarDetourConfig) pdetour =
      0 := by
    rw [intWalkBondPassageTime_def]
    have hmap0 : ∀ e ∈ pdetour.edges, isingSignChangeEdgeWeight planarDetourConfig e = 0 := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        simp [isingSignChangeWeight_def,
          hdetour_true a (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he),
          hdetour_true b (SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he)]
    rw [List.map_congr_left hmap0, List.map_const', List.sum_replicate, smul_zero]
  have hno_short : ¬ ∃ p : (SimpleGraph.intLatticeGraph 2).Walk 0 v₂,
      IsIntBondGeodesic (isingSignChangeEdgeWeight planarDetourConfig) p ∧
        (p.length : ℝ) ≤ 2 * (intL1Dist (0 : Fin 2 → ℤ) v₂ : ℝ) := by
    rintro ⟨p, hp_geo, hp_len⟩
    rw [isIntBondGeodesic_def] at hp_geo
    have hp_nonneg : 0 ≤
        intWalkBondPassageTime (isingSignChangeEdgeWeight planarDetourConfig) p := by
      rw [intWalkBondPassageTime_def]
      refine List.sum_nonneg fun r hr ↦ ?_
      rcases List.mem_map.mp hr with ⟨e, _, rfl⟩
      exact isingSignChangeEdgeWeight_nonneg _ e
    have hp_val : intWalkBondPassageTime (isingSignChangeEdgeWeight planarDetourConfig) p = 0 :=
      le_antisymm ((hp_geo pdetour).trans_eq hp_zero) hp_nonneg
    rw [intWalkBondPassageTime_def] at hp_val
    have hp_edges_zero : ∀ e ∈ p.edges, isingSignChangeEdgeWeight planarDetourConfig e = 0 := by
      have hlist : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x) → l.sum = 0 → ∀ x ∈ l, x = 0 := by
        intro l hl hsum x hx
        induction l with
        | nil => cases hx
        | cons a t ih =>
          have ha : 0 ≤ a := hl a List.mem_cons_self
          have ht : 0 ≤ t.sum := List.sum_nonneg fun y hy ↦ hl y (List.mem_cons_of_mem a hy)
          simp only [List.sum_cons] at hsum
          rcases List.mem_cons.mp hx with rfl | hxt
          · linarith
          · exact ih (fun y hy ↦ hl y (List.mem_cons_of_mem a hy)) (by linarith) hxt
      intro e he
      exact hlist _ (fun r hr ↦ by
        rcases List.mem_map.mp hr with ⟨e', _, rfl⟩
        exact isingSignChangeEdgeWeight_nonneg _ e') hp_val _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    have hp_true : ∀ x ∈ p.support, planarDetourConfig x = true := by
      have hwalk_eq : ∀ (u w : Fin 2 → ℤ) (q : (SimpleGraph.intLatticeGraph 2).Walk u w),
          (∀ e ∈ q.edges, isingSignChangeEdgeWeight planarDetourConfig e = 0) →
          planarDetourConfig u = true → ∀ x ∈ q.support, planarDetourConfig x = true := by
        intro u w q
        induction q with
        | nil =>
          intro _ hu x hx
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
          exact hx ▸ hu
        | @cons a b c _ q' ih =>
          intro hqe ha x hx
          have hqb : planarDetourConfig b = true := by
            have he0 := hqe s(a, b) List.mem_cons_self
            simp only [isingSignChangeEdgeWeight_mk, isingSignChangeWeight_def, ha] at he0
            cases hb : planarDetourConfig b
            · rw [hb] at he0; norm_num at he0
            · rfl
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact ha
          · exact ih (fun e he ↦ hqe e (List.mem_cons_of_mem _ he)) hqb x hx'
      exact hwalk_eq 0 v₂ p hp_edges_zero (by simp [planarDetourConfig])
    obtain ⟨q₁, q₂, hq⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp
      (planarDetourConfig_walk_contains_bridge hp_true)
    have hlen_p : p.length = q₁.length + q₂.length := by
      simpa [SimpleGraph.Walk.length_append] using congrArg SimpleGraph.Walk.length hq
    have hq₁ : 3 ≤ q₁.length := by
      have h1 : intL1Dist (0 : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ) ≤ q₁.length := by
        rw [← SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
        exact SimpleGraph.dist_le q₁
      have hm1 : intL1Dist (0 : Fin 2 → ℤ) (![1, 2] : Fin 2 → ℤ) = 3 := by
        simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
      omega
    have hq₂ : 3 ≤ q₂.length := by
      have h2 : intL1Dist (![1, 2] : Fin 2 → ℤ) v₂ ≤ q₂.length := by
        rw [← SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]
        exact SimpleGraph.dist_le q₂
      have hm2 : intL1Dist (![1, 2] : Fin 2 → ℤ) v₂ = 3 := by
        rw [hv₂_eq]; simp [intL1Dist_def, intL1Norm_def, Fin.sum_univ_two]
      omega
    rw [hdist] at hp_len
    norm_num at hp_len
    linarith [hp_len, show (6 : ℝ) ≤ (p.length : ℝ) by exact_mod_cast (show 6 ≤ p.length by omega)]
  have hmem_bad : planarDetourConfig ∈ {ω : (Fin 2 → ℤ) → Bool |
      ¬ ∃ p : (SimpleGraph.intLatticeGraph 2).Walk 0 v₂,
        IsIntBondGeodesic (isingSignChangeEdgeWeight ω) p ∧
          (p.length : ℝ) ≤ 2 * (intL1Dist (0 : Fin 2 → ℤ) v₂ : ℝ)} := hno_short
  rw [measureReal_def, Measure.dirac_apply_of_mem hmem_bad, ENNReal.toReal_one, hdist] at hbound
  norm_num at hbound
  have hexp : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

end PlanarBarrierSharpness

end PaperLib.ProbabilityTheory
