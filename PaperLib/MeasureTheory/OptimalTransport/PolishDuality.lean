/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.Duality.SchachermayerTeichmann

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.MeasureTheory.OptimalTransport.CTransform.CyclicalMonotonicity

/-!
# Villani's Polish Cyclical-Monotonicity Equivalence

This module establishes Villani's full cyclical-monotonicity equivalence on Polish Borel spaces
for nonnegative lower semicontinuous costs `c : X × Y → ℝ≥0∞` that are finite-valued and admit
finite optimal transport cost (`Theorem 5.10(ii)` in Villani 2009), together with closed-set
and topological-support upgrades for continuous costs and concrete quadratic and sharpness
examples on `ℝ`.

Given Polish Borel spaces `X` and `Y`, Borel probability measures `μ` on `X` and `ν` on `Y`, and
a finite-valued lower semicontinuous cost `c : X × Y → ℝ≥0∞` with `transportCost c μ ν ≠ ⊤`,
we construct a single measurable `c`-cyclically monotone set `Γ ⊆ X × Y` (independent of any
particular coupling) such that for every coupling `π` of `μ` and `ν`, the following are
equivalent:
1. `π` is an optimal coupling (`IsOptimalCoupling c π μ ν`);
2. `π` is concentrated on some `c`-cyclically monotone set `S`;
3. `π` is concentrated on the universal measurable `c`-cyclically monotone set `Γ`;
4. `π` is concentrated on the `c`-superdifferential of a nontrivial `c`-concave potential
   `φ : X → EReal`.

When `c` is continuous, replacing `Γ` by its closure yields a closed `c`-cyclically monotone set
satisfying the same equivalence, and equivalently `π.support ⊆ Γ`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

- `PaperLib.MeasureTheory.exists_measurableSet_isCyclicallyMonotone_forall_isOptimalCoupling`:
  existence of a universal measurable `c`-cyclically monotone set concentrating every optimal
  coupling.
- `PaperLib.MeasureTheory.exists_isCyclicallyMonotone_tfae_of_lowerSemicontinuous`: Villani's
  four-way cyclical-monotonicity equivalence for finite-valued lower semicontinuous costs on
  Polish spaces.
- `PaperLib.MeasureTheory.exists_isClosed_isCyclicallyMonotone_tfae_of_continuous`: closed-set
  refinement of the four-way equivalence for finite-valued continuous costs.
- `PaperLib.MeasureTheory.exists_isClosed_isCyclicallyMonotone_support_tfae_of_continuous`:
  five-way equivalence adding topological-support inclusion `π.support ⊆ Γ` for continuous costs.
- `PaperLib.MeasureTheory.quadratic_dirac_polishDuality`: positive example on `ℝ` for the
  quadratic cost on Dirac marginals verifying all four TFAE conditions.
- `PaperLib.MeasureTheory.quadratic_twoPoint_polishDuality`: positive and non-optimal two-point
  example on `ℝ` for the quadratic cost.
- `PaperLib.MeasureTheory.ambrosioPratelli_real_not_isOptimalCoupling_of_isCyclicallyMonotone`:
  sharpness counterexample on `ℝ` showing finite-valuedness `∀ z, c z ≠ ⊤` cannot be dropped.
- `PaperLib.MeasureTheory.quadratic_infiniteCost_isOptimalCoupling_not_cyclicallyMonotone`:
  sharpness counterexample on `ℝ` showing finite optimal cost `transportCost c μ ν ≠ ⊤` cannot
  be dropped.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer-Verlag, Berlin, 2009, Theorem 5.10(ii) and Remark 5.11,
  `doi:10.1007/978-3-540-71050-9`.
* C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics **58**,
  American Mathematical Society, Providence, RI, 2003, `doi:10.1090/gsm/058`.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows: In Metric Spaces and in the Space of
  Probability Measures*, 2nd ed., Lectures in Mathematics ETH Zürich, Birkhäuser, Basel, 2008,
  `doi:10.1007/978-3-7643-8722-8`.
* W. Gangbo and R. J. McCann, *The geometry of optimal transportation*, Acta Mathematica **177**
  (1996), 113–161, `doi:10.1007/bf02392620`.

## Tags

optimal transport, cyclical monotonicity, Kantorovich duality, Polish space, Ambrosio-Pratelli
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Universal measurable contact set and Polish cyclical-monotonicity equivalence -/

section TendstoAE

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {c : X × Y → ℝ≥0∞}

/-- For any optimal coupling `π` of finite cost, a sequence of integrable dual-feasible pairs with
summable duality gaps `(2⁻¹) ^ k` converges pointwise to `(c z).toReal` almost everywhere under
`π`. -/
private lemma ae_tendsto_add_toReal_of_isOptimalCoupling
    (hc : Measurable c) (hctop : ∀ z, c z ≠ ⊤) (hOT : transportCost c μ ν ≠ ⊤)
    {φ : ℕ → X → ℝ} {ψ : ℕ → Y → ℝ}
    (hφ : ∀ k, Integrable (φ k) μ) (hψ : ∀ k, Integrable (ψ k) ν)
    (hfeas : ∀ k, DualFeasible (fun z ↦ (c z : EReal)) (φ k) (ψ k))
    (hgap : ∀ k, (transportCost c μ ν).toReal - kantorovichDualValue μ ν (φ k) (ψ k) <
      (2⁻¹ : ℝ) ^ k)
    {π : Measure (X × Y)} (hopt : IsOptimalCoupling c π μ ν) :
    ∀ᵐ z ∂π, Tendsto (fun k ↦ φ k z.1 + ψ k z.2) atTop (𝓝 (c z).toReal) := by
  -- Step 1: Bound the `π`-integrals of the nonnegative duality residuals `D k`.
  have hπ := hopt.toIsCoupling
  have hπfin : ∫⁻ z, c z ∂π ≠ ⊤ := hopt.lintegral_eq.symm ▸ hOT
  have hlt : ∀ᵐ z ∂π, c z < ⊤ := ae_lt_top hc hπfin
  have hcint : Integrable (fun z ↦ (c z).toReal) π :=
    integrable_toReal_of_lintegral_ne_top hc.aemeasurable hπfin
  have hle : ∀ (k : ℕ) (z : X × Y), φ k z.1 + ψ k z.2 ≤ (c z).toReal := fun k z ↦
    (ENNReal.ofReal_le_iff_le_toReal (hctop z)).1 ((hfeas k).ofReal_add_le z.1 z.2)
  let D : ℕ → X × Y → ℝ≥0∞ := fun k z ↦ ENNReal.ofReal ((c z).toReal - (φ k z.1 + ψ k z.2))
  have hsumInt (k : ℕ) : Integrable (fun z : X × Y ↦ φ k z.1 + ψ k z.2) π :=
    hπ.integrable_add_split (hφ k) (hψ k)
  have hDint (k : ℕ) : Integrable (fun z ↦ (c z).toReal - (φ k z.1 + ψ k z.2)) π :=
    hcint.sub (hsumInt k)
  have hDm (k : ℕ) : AEMeasurable (D k) π :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hDint k).aemeasurable
  have hDle (k : ℕ) : ∫⁻ z, D k z ∂π ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    have hnn : ∀ z, 0 ≤ (c z).toReal - (φ k z.1 + ψ k z.2) := fun z ↦ sub_nonneg.2 (hle k z)
    rw [← ofReal_integral_eq_lintegral_ofReal (hDint k) (ae_of_all _ hnn),
      integral_sub hcint (hsumInt k), integral_toReal hc.aemeasurable hlt, hopt.lintegral_eq,
      ← kantorovichDualValue_eq_integral hπ (hφ k) (hψ k)]
    refine (ENNReal.ofReal_le_ofReal (hgap k).le).trans_eq ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  -- Step 2: Summability of `∫⁻ D k ∂π` implies `D k z → 0` for `π`-a.e. `z`.
  have hsum : ∫⁻ z, ∑' k, D k z ∂π ≠ ⊤ := by
    rw [lintegral_tsum hDm]
    have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) = 2 := by simp
    exact ((tsum_le_tsum hDle).trans_eq hgeom |>.trans_lt (by norm_num)).ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hDm) hsum] with z hz
  have ht0 : Tendsto (fun k ↦ D k z) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
  have htReal : Tendsto (fun k ↦ (D k z).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun _ ↦ ENNReal.ofReal_ne_top).2 ht0
  have heq : (fun k ↦ φ k z.1 + ψ k z.2) = fun k ↦ (c z).toReal - (D k z).toReal := by
    funext k
    simp only [D, ENNReal.toReal_ofReal (sub_nonneg.2 (hle k z))]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub htReal

end TendstoAE

section LowerSemicontinuous

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {c : X × Y → ℝ≥0∞}

/-- From strong Polish Kantorovich duality for a lower semicontinuous cost of finite optimal value,
extract a sequence of integrable dual-feasible pairs whose optimality gaps are bounded by
`(2⁻¹ : ℝ) ^ k`. -/
private lemma exists_summable_gap_dual_sequence (hc : LowerSemicontinuous c)
    (hOT : transportCost c μ ν ≠ ⊤) :
    ∃ (φ : ℕ → X → ℝ) (ψ : ℕ → Y → ℝ),
      (∀ k, Integrable (φ k) μ) ∧ (∀ k, Integrable (ψ k) ν) ∧
      (∀ k, DualFeasible (fun z ↦ (c z : EReal)) (φ k) (ψ k)) ∧
      ∀ k, (transportCost c μ ν).toReal - kantorovichDualValue μ ν (φ k) (ψ k) <
        (2⁻¹ : ℝ) ^ k := by
  obtain ⟨φ₀, ψ₀, hφ₀, hψ₀, hf₀, hlim⟩ :=
    exists_seq_tendsto_kantorovichDualValue_of_lowerSemicontinuous hc hOT
  have hpick : ∀ k : ℕ, ∃ n : ℕ,
      (transportCost c μ ν).toReal - kantorovichDualValue μ ν (φ₀ n) (ψ₀ n) <
        (2⁻¹ : ℝ) ^ k := by
    intro k
    have hε : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ((2⁻¹ : ℝ) ^ k) hε
    refine ⟨N, ?_⟩
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (le_abs_self _).trans_lt hdist
  choose n hn using hpick
  exact ⟨fun k ↦ φ₀ (n k), fun k ↦ ψ₀ (n k), fun k ↦ hφ₀ (n k), fun k ↦ hψ₀ (n k),
    fun k ↦ hf₀ (n k), hn⟩

/-- **Universal measurable contact set for a Polish lower semicontinuous transport problem.**
There exists a single Borel measurable `c`-cyclically monotone set `Γ ⊆ X × Y` on which every
optimal coupling of `μ` and `ν` is concentrated. -/
theorem exists_measurableSet_isCyclicallyMonotone_forall_isOptimalCoupling
    (hc : LowerSemicontinuous c) (hctop : ∀ z, c z ≠ ⊤) (hOT : transportCost c μ ν ≠ ⊤) :
    ∃ Γ : Set (X × Y), MeasurableSet Γ ∧ IsCyclicallyMonotone c Γ ∧
      ∀ π : Measure (X × Y), IsOptimalCoupling c π μ ν → ∀ᵐ z ∂π, z ∈ Γ := by
  classical
  -- Step 1: Extract a summable-gap dual sequence and Borel representatives on full-measure sets.
  obtain ⟨φ, ψ, hφ, hψ, hfeas, hgap⟩ := exists_summable_gap_dual_sequence hc hOT
  let φ' : ℕ → X → ℝ := fun k ↦ (hφ k).aestronglyMeasurable.mk (φ k)
  let ψ' : ℕ → Y → ℝ := fun k ↦ (hψ k).aestronglyMeasurable.mk (ψ k)
  have hφ'm : ∀ k, Measurable (φ' k) := fun k ↦
    (hφ k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hψ'm : ∀ k, Measurable (ψ' k) := fun k ↦
    (hψ k).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let Ak : ℕ → Set X := fun k ↦ (toMeasurable μ {x | φ k x ≠ φ' k x})ᶜ
  let Bk : ℕ → Set Y := fun k ↦ (toMeasurable ν {y | ψ k y ≠ ψ' k y})ᶜ
  let A : Set X := ⋂ k, Ak k
  let B : Set Y := ⋂ k, Bk k
  have hAm : MeasurableSet A := MeasurableSet.iInter fun k ↦ (measurableSet_toMeasurable _ _).compl
  have hBm : MeasurableSet B := MeasurableSet.iInter fun k ↦ (measurableSet_toMeasurable _ _).compl
  have hμA : μ Aᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun k ↦ ?_
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 (hφ k).aestronglyMeasurable.ae_eq_mk
  have hνB : ν Bᶜ = 0 := by
    rw [Set.compl_iInter]
    refine measure_iUnion_null fun k ↦ ?_
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 (hψ k).aestronglyMeasurable.ae_eq_mk
  have hφ'eq : ∀ k, ∀ x ∈ A, φ' k x = φ k x := by
    intro k x hx
    by_contra hne
    exact (Set.mem_iInter.1 hx k) (subset_toMeasurable _ _ (Ne.symm hne))
  have hψ'eq : ∀ k, ∀ y ∈ B, ψ' k y = ψ k y := by
    intro k y hy
    by_contra hne
    exact (Set.mem_iInter.1 hy k) (subset_toMeasurable _ _ (Ne.symm hne))
  -- Step 2: Define the universal contact set `Γ` and verify Borel measurability.
  let Γ : Set (X × Y) :=
    (A ×ˢ B) ∩ {z : X × Y | Tendsto (fun k ↦ φ' k z.1 + ψ' k z.2) atTop (𝓝 (c z).toReal)}
  have hΓm : MeasurableSet Γ := by
    refine (hAm.prod hBm).inter ?_
    exact MeasureTheory.measurableSet_tendsto_fun
      (fun k ↦ ((hφ'm k).comp measurable_fst).add ((hψ'm k).comp measurable_snd))
      hc.measurable.ennreal_toReal
  -- Step 3: Deduce `c`-cyclical monotonicity from `TauCeti.isCyclicallyMonotone_setOf_tendsto`.
  have hΓcm : IsCyclicallyMonotone c Γ := by
    refine (isCyclicallyMonotone_setOf_tendsto (l := atTop) hfeas).mono fun z hz ↦ ?_
    refine ⟨hctop z, hz.2.congr fun k ↦ ?_⟩
    rw [hφ'eq k z.1 hz.1.1, hψ'eq k z.2 hz.1.2]
  -- Step 4: Show every optimal coupling is concentrated on `Γ`.
  refine ⟨Γ, hΓm, hΓcm, fun π hopt ↦ ?_⟩
  have hπ := hopt.toIsCoupling
  have haeA : ∀ᵐ z ∂π, z.1 ∈ A :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hμA |>.mono fun _ h ↦ by simpa using h)
  have haeB : ∀ᵐ z ∂π, z.2 ∈ B :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hνB |>.mono fun _ h ↦ by simpa using h)
  have haeTend := ae_tendsto_add_toReal_of_isOptimalCoupling hc.measurable hctop hOT
    hφ hψ hfeas hgap hopt
  filter_upwards [haeA, haeB, haeTend] with z hzA hzB hzT
  refine ⟨⟨hzA, hzB⟩, ?_⟩
  refine hzT.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [hφ'eq k z.1 hzA, hψ'eq k z.2 hzB]

/-- **Villani's Polish cyclical-monotonicity equivalence** (Theorem 5.10(ii) in Villani 2009).
For a lower semicontinuous, finite-valued cost `c : X × Y → ℝ≥0∞` on Polish Borel spaces whose
optimal transport cost between probability measures `μ` and `ν` is finite, there exists a
measurable `c`-cyclically monotone set `Γ` such that for every coupling `π` of `μ` and `ν`,
optimality, concentration on some `c`-cyclically monotone set, concentration on `Γ`, and
concentration on the `c`-superdifferential of a nontrivial `c`-concave potential are all
equivalent. -/
theorem exists_isCyclicallyMonotone_tfae_of_lowerSemicontinuous
    (hc : LowerSemicontinuous c) (hctop : ∀ z, c z ≠ ⊤) (hOT : transportCost c μ ν ≠ ⊤) :
    ∃ Γ : Set (X × Y), MeasurableSet Γ ∧ IsCyclicallyMonotone c Γ ∧
      ∀ π : Measure (X × Y), IsCoupling π μ ν →
        List.TFAE
          [ IsOptimalCoupling c π μ ν,
            ∃ S : Set (X × Y), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S,
            ∀ᵐ z ∂π, z ∈ Γ,
            ∃ φ : X → EReal, IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
              ∀ᵐ z ∂π,
                φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 =
                  ((c z).toReal : EReal) ] := by
  obtain ⟨Γ, hΓm, hΓcm, hΓopt⟩ :=
    exists_measurableSet_isCyclicallyMonotone_forall_isOptimalCoupling hc hctop hOT
  refine ⟨Γ, hΓm, hΓcm, fun π hπ ↦ ?_⟩
  have hcr : (fun z ↦ ENNReal.ofReal (c z).toReal) = c :=
    funext fun z ↦ ENNReal.ofReal_toReal (hctop z)
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  tfae_have 1 → 3 := fun hopt ↦ hΓopt π hopt
  tfae_have 3 → 2 := fun hπΓ ↦ ⟨Γ, hΓcm, hπΓ⟩
  tfae_have 2 → 1 := by
    rintro ⟨S, hS, hπS⟩
    exact hπ.isOptimalCoupling_of_isCyclicallyMonotone hc.measurable hctop hS hπS
  tfae_have 2 → 4 := by
    rintro ⟨S, hS, hπS⟩
    have hSr : IsCyclicallyMonotone (fun z ↦ (c z).toReal) S := by
      rw [← isCyclicallyMonotone_ofReal_iff (fun _ ↦ ENNReal.toReal_nonneg), hcr]
      exact hS
    obtain ⟨φ, hφ, hsub⟩ := hSr.exists_isCConcave_subset_cSuperdifferential
    obtain ⟨z₀, hz₀⟩ := hπS.exists
    have hne : φ z₀.1 ≠ ⊥ :=
      ne_bot_left_of_mem_contactSet (cSuperdifferential_def (fun z ↦ (c z).toReal) φ ▸ hsub hz₀)
    exact ⟨φ, hφ, ⟨z₀.1, hne⟩, hπS.mono fun z hz ↦ (mem_cSuperdifferential_iff.1 (hsub hz))⟩
  tfae_have 4 → 2 := by
    rintro ⟨φ, -, -, hcontact⟩
    refine ⟨cSuperdifferential (fun z ↦ (c z).toReal) φ, ?_, ?_⟩
    · conv_lhs => rw [← hcr]
      rw [isCyclicallyMonotone_ofReal_iff (fun _ ↦ ENNReal.toReal_nonneg)]
      exact isCyclicallyMonotone_cSuperdifferential (fun z ↦ (c z).toReal) φ
    · exact hcontact.mono fun z hz ↦ mem_cSuperdifferential_iff.2 hz
  tfae_finish

end LowerSemicontinuous

/-! ### 2. Closed-set and topological-support refinements for continuous costs -/

section Continuous

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {c : X × Y → ℝ≥0∞}

/-- **Closed-set refinement for continuous finite costs.** When `c` is continuous and everywhere
finite with finite optimal cost, the universal `c`-cyclically monotone set in Villani's equivalence
can be chosen closed (by taking the topological closure of the measurable set). -/
theorem exists_isClosed_isCyclicallyMonotone_tfae_of_continuous
    (hc : Continuous c) (hctop : ∀ z, c z ≠ ⊤) (hOT : transportCost c μ ν ≠ ⊤) :
    ∃ Γ : Set (X × Y), IsClosed Γ ∧ IsCyclicallyMonotone c Γ ∧
      ∀ π : Measure (X × Y), IsCoupling π μ ν →
        List.TFAE
          [ IsOptimalCoupling c π μ ν,
            ∃ S : Set (X × Y), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S,
            ∀ᵐ z ∂π, z ∈ Γ,
            ∃ φ : X → EReal, IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
              ∀ᵐ z ∂π,
                φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 =
                  ((c z).toReal : EReal) ] := by
  obtain ⟨Γ₀, -, hΓ₀cm, htfae⟩ :=
    exists_isCyclicallyMonotone_tfae_of_lowerSemicontinuous hc.lowerSemicontinuous hctop hOT
  refine ⟨closure Γ₀, isClosed_closure, hΓ₀cm.closure hc, fun π hπ ↦ ?_⟩
  have h0 := htfae π hπ
  have h13 : IsOptimalCoupling c π μ ν ↔ ∀ᵐ z ∂π, z ∈ Γ₀ := h0.out 1 3
  have h21 : (∃ S : Set (X × Y), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S) ↔
      IsOptimalCoupling c π μ ν := h0.out 2 1
  have h14 : IsOptimalCoupling c π μ ν ↔
      ∃ φ : X → EReal, IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
        ∀ᵐ z ∂π, φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal) :=
    h0.out 1 4
  tfae_have 1 → 3 := fun hopt ↦ (h13.1 hopt).mono fun _ hz ↦ subset_closure hz
  tfae_have 3 → 2 := fun hπcl ↦ ⟨closure Γ₀, hΓ₀cm.closure hc, hπcl⟩
  tfae_have 2 → 1 := h21.1
  tfae_have 1 ↔ 4 := h14
  tfae_finish

/-- **Topological-support refinement for continuous finite costs.** On Polish spaces, a coupling
is concentrated on a closed set `Γ` if and only if `π.support ⊆ Γ`, adding support inclusion to
Villani's cyclical-monotonicity equivalence. -/
theorem exists_isClosed_isCyclicallyMonotone_support_tfae_of_continuous
    (hc : Continuous c) (hctop : ∀ z, c z ≠ ⊤) (hOT : transportCost c μ ν ≠ ⊤) :
    ∃ Γ : Set (X × Y), IsClosed Γ ∧ IsCyclicallyMonotone c Γ ∧
      ∀ π : Measure (X × Y), IsCoupling π μ ν →
        List.TFAE
          [ IsOptimalCoupling c π μ ν,
            ∃ S : Set (X × Y), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S,
            ∀ᵐ z ∂π, z ∈ Γ,
            π.support ⊆ Γ,
            ∃ φ : X → EReal, IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
              ∀ᵐ z ∂π,
                φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 =
                  ((c z).toReal : EReal) ] := by
  obtain ⟨Γ, hΓclosed, hΓcm, htfae⟩ :=
    exists_isClosed_isCyclicallyMonotone_tfae_of_continuous hc hctop hOT
  refine ⟨Γ, hΓclosed, hΓcm, fun π hπ ↦ ?_⟩
  have h0 := htfae π hπ
  have h12 : IsOptimalCoupling c π μ ν ↔
      ∃ S : Set (X × Y), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S := h0.out 1 2
  have h13 : IsOptimalCoupling c π μ ν ↔ ∀ᵐ z ∂π, z ∈ Γ := h0.out 1 3
  have h15 : IsOptimalCoupling c π μ ν ↔
      ∃ φ : X → EReal, IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
        ∀ᵐ z ∂π, φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal) :=
    h0.out 1 4
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 5 := h15
  tfae_have 3 → 4 := fun hae ↦ Measure.support_subset_of_isClosed hΓclosed hae
  tfae_have 4 → 3 := fun hsub ↦
    Filter.Eventually.mono (Measure.support_mem_ae (μ := π)) fun _ hz ↦ hsub hz
  tfae_finish

end Continuous

/-! ### 3. Concrete quadratic examples and hypothesis-sharpness counterexamples on `ℝ` -/

section Examples

private lemma isProbabilityMeasure_half_dirac_add_half_dirac (a b : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩

private lemma continuous_ofReal_sub_sq :
    Continuous fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2) :=
  ENNReal.continuous_ofReal.comp ((continuous_fst.sub continuous_snd).pow 2)

private lemma mem_of_ae_mem_of_measure_singleton_ne_zero {α : Type*} [MeasurableSpace α]
    {π : Measure α} {S : Set α} (hS : ∀ᵐ z ∂π, z ∈ S) {z : α} (hz : π {z} ≠ 0) : z ∈ S := by
  by_contra hn
  exact hz (measure_mono_null (singleton_subset_iff.2 hn) (ae_iff.1 hS))

private lemma cTransform_sub_sq_linear (k y : ℝ) :
    cTransform (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (fun x ↦ ((k * x : ℝ) : EReal)) y =
      ((-k * y - k ^ 2 / 4 : ℝ) : EReal) := by
  have hident : ∀ x : ℝ,
      (x - y) ^ 2 - k * x = (x - (y + k / 2)) ^ 2 + (-k * y - k ^ 2 / 4) :=
    fun x ↦ by ring
  refine le_antisymm ?_ ?_
  · refine (cTransform_le _ _ (y + k / 2) y).trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hident (y + k / 2)]
    simp
  · refine le_cTransform fun x ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hident x]
    linarith [sq_nonneg (x - (y + k / 2))]

private lemma cTransformSymm_sub_sq_linear (k x : ℝ) :
    cTransformSymm (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (fun y ↦ ((-k * y - k ^ 2 / 4 : ℝ) : EReal)) x = ((k * x : ℝ) : EReal) := by
  have hident : ∀ y : ℝ,
      (x - y) ^ 2 - (-k * y - k ^ 2 / 4) = (y - (x - k / 2)) ^ 2 + k * x :=
    fun y ↦ by ring
  refine le_antisymm ?_ ?_
  · refine (cTransformSymm_le _ _ x (x - k / 2)).trans ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hident (x - k / 2)]
    simp
  · refine le_cTransformSymm fun y ↦ ?_
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hident y]
    linarith [sq_nonneg (y - (x - k / 2))]

/-- **Positive Dirac example on `ℝ`.** For the quadratic cost `c (x, y) = (x - y)^2` and Dirac
marginals `δ_a`, `δ_b`, the unique coupling `δ_{(a, b)}` satisfies all four conditions of Villani's
equivalence, with closed `c`-cyclically monotone support `{(a, b)}` and explicit affine
`c`-concave potential `φ x = 2(a - b)x`. -/
theorem quadratic_dirac_polishDuality (a b : ℝ) :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)
    let μ : Measure ℝ := Measure.dirac a
    let ν : Measure ℝ := Measure.dirac b
    let π : Measure (ℝ × ℝ) := Measure.dirac (a, b)
    let Γ : Set (ℝ × ℝ) := {(a, b)}
    let φ : ℝ → EReal := fun x ↦ ((2 * (a - b) * x : ℝ) : EReal)
    Continuous c ∧ (∀ z, c z ≠ ⊤) ∧ transportCost c μ ν ≠ ⊤ ∧
      IsCoupling π μ ν ∧ IsClosed Γ ∧ IsCyclicallyMonotone c Γ ∧
      IsOptimalCoupling c π μ ν ∧ (∀ᵐ z ∂π, z ∈ Γ) ∧ π.support ⊆ Γ ∧
      IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
      ∀ᵐ z ∂π,
        φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal) := by
  intro c μ ν π Γ φ
  have hc : Continuous c := continuous_ofReal_sub_sq
  have hctop : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hπ : IsCoupling π μ ν := isCoupling_dirac_dirac a b
  have hopt : IsOptimalCoupling c π μ ν := hπ.isOptimalCoupling_dirac_left
  have hOT : transportCost c μ ν ≠ ⊤ := by
    rw [← hopt.lintegral_eq, lintegral_dirac]
    exact ENNReal.ofReal_ne_top
  have hΓclosed : IsClosed Γ := isClosed_singleton
  have hΓcm : IsCyclicallyMonotone c Γ := by
    rw [isCyclicallyMonotone_iff]
    intro n x y hmem σ
    have hx : ∀ i, x i = a := fun i ↦ congrArg Prod.fst (hmem i)
    have hy : ∀ i, y i = b := fun i ↦ congrArg Prod.snd (hmem i)
    simp only [hx, hy, le_refl]
  have haeΓ : ∀ᵐ z ∂π, z ∈ Γ := by
    dsimp only [π]
    rw [Filter.Eventually, ae_dirac_eq]
    exact rfl
  have hsupp : π.support ⊆ Γ := Measure.support_subset_of_isClosed hΓclosed haeΓ
  have hcr : (fun z : ℝ × ℝ ↦ (c z).toReal) = fun z ↦ (z.1 - z.2) ^ 2 :=
    funext fun z ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have hcc : IsCConcave (fun z ↦ (c z).toReal) φ := by
    rw [hcr, isCConcave_iff]
    funext x
    have h1 : cTransform (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) φ =
        fun y ↦ ((-(2 * (a - b)) * y - (2 * (a - b)) ^ 2 / 4 : ℝ) : EReal) :=
      funext fun y ↦ cTransform_sub_sq_linear (2 * (a - b)) y
    rw [h1]
    exact cTransformSymm_sub_sq_linear (2 * (a - b)) x
  have hne : ∃ x, φ x ≠ ⊥ := ⟨a, EReal.coe_ne_bot _⟩
  have haeφ : ∀ᵐ z ∂π,
      φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal) := by
    dsimp only [π]
    rw [Filter.Eventually, ae_dirac_eq, Filter.mem_pure]
    change φ (a, b).1 + cTransform (fun z ↦ (c z).toReal) φ (a, b).2 = ((c (a, b)).toReal : EReal)
    have htr : cTransform (fun z ↦ (c z).toReal) φ b =
        ((-(2 * (a - b)) * b - (2 * (a - b)) ^ 2 / 4 : ℝ) : EReal) := by
      simpa only [hcr] using cTransform_sub_sq_linear (2 * (a - b)) b
    have hcab : (c (a, b)).toReal = (a - b) ^ 2 := by simp [c, sq_nonneg]
    rw [htr, hcab]
    simp only [φ, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  exact ⟨hc, hctop, hOT, hπ, hΓclosed, hΓcm, hopt, haeΓ, hsupp, hcc, hne, haeφ⟩

private lemma isCyclicallyMonotone_ofReal_sub_sq_twoPoint :
    IsCyclicallyMonotone (fun z : ℝ × ℝ ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)) {(0, 0), (1, 2)} := by
  rw [isCyclicallyMonotone_iff]
  intro n x y hmem σ
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy : ∀ i, y i = 2 * x i := by
    intro i
    rcases hmem i with h | h
    · have hx0 : x i = 0 := congrArg Prod.fst h
      have hy0 : y i = 0 := congrArg Prod.snd h
      rw [hx0, hy0]; ring
    · rw [mem_singleton_iff] at h
      have hx1 : x i = 1 := congrArg Prod.fst h
      have hy2 : y i = 2 := congrArg Prod.snd h
      rw [hx1, hy2]; ring
  have hsq1 : ∑ i, (x i - y i) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y i + ∑ i, y i ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hsq2 :
      ∑ i, (x i - y (σ i)) ^ 2 = ∑ i, x i ^ 2 - 2 * ∑ i, x i * y (σ i) + ∑ i, y (σ i) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsq1, hsq2, Equiv.sum_comp σ fun i ↦ y i ^ 2]
  have hcross : ∑ i, x i * y (σ i) ≤ ∑ i, x i * y i := by
    simp_rw [hy, ← mul_assoc, mul_comm (x _) 2, mul_assoc, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hle2 : 2 * ∑ i, x i * x (σ i) ≤ ∑ i, (x i ^ 2 + x (σ i) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [mul_assoc] using two_mul_le_add_sq (x i) (x (σ i))
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ fun i ↦ x i ^ 2, ← two_mul] at hle2
    have hsqeq : (∑ i, x i * x i) = ∑ i, x i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq (x i)).symm
    rw [hsqeq]
    linarith
  linarith

private lemma twoPoint_potential_evals :
    let cr : ℝ × ℝ → ℝ := fun z ↦ (ENNReal.ofReal ((z.1 - z.2) ^ 2)).toReal
    let ψ : ℝ → EReal := fun y ↦ if y = 0 then (0 : EReal) else if y = 2 then (2 : EReal) else ⊥
    let φ : ℝ → EReal := cTransformSymm cr ψ
    φ 0 = 0 ∧ φ 1 = -1 ∧ cTransform cr φ 0 = 0 ∧ cTransform cr φ 2 = 2 := by
  intro cr ψ φ
  have hcr : ∀ a b : ℝ, cr (a, b) = (a - b) ^ 2 := fun a b ↦
    ENNReal.toReal_ofReal (sq_nonneg _)
  have hc00 : cr (0, 0) = 0 := by simp [hcr]
  have hc12 : cr (1, 2) = 1 := by rw [hcr]; norm_num
  have hc02 : cr (0, 2) = 4 := by rw [hcr]; norm_num
  have hc10 : cr (1, 0) = 1 := by rw [hcr]; norm_num
  have hcoe2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  have hcoeneg1 : (-1 : EReal) = ((-1 : ℝ) : EReal) := rfl
  have hφ0 : φ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine (cTransformSymm_le _ ψ 0 0).trans ?_
      simp [hc00, ψ]
    · refine le_cTransformSymm fun y ↦ ?_
      by_cases hy0 : y = 0
      · subst hy0; simp [hc00, ψ]
      · by_cases hy2 : y = 2
        · subst hy2
          simp only [ψ, hy0, ↓reduceIte, hc02, hcoe2, ← EReal.coe_sub, EReal.coe_nonneg]
          norm_num
        · simp [ψ, hy0, hy2]
  have hφ1 : φ 1 = -1 := by
    refine le_antisymm ?_ ?_
    · refine (cTransformSymm_le _ ψ 1 2).trans ?_
      simp only [hc12, ψ, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte, hcoe2, hcoeneg1,
        ← EReal.coe_sub, EReal.coe_le_coe_iff]
      norm_num
    · refine le_cTransformSymm fun y ↦ ?_
      by_cases hy0 : y = 0
      · subst hy0
        simp only [ψ, ↓reduceIte, hc10, sub_zero, hcoeneg1, EReal.coe_le_coe_iff]
        norm_num
      · by_cases hy2 : y = 2
        · subst hy2
          simp only [ψ, hy0, ↓reduceIte, hc12, hcoe2, hcoeneg1, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          norm_num
        · simp [ψ, hy0, hy2]
  have hψ0 : cTransform cr φ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine (cTransform_le _ φ 0 0).trans ?_
      rw [hφ0, hc00]
      simp
    · simpa [ψ] using le_cTransform_cTransformSymm cr ψ 0
  have hψ2 : cTransform cr φ 2 = 2 := by
    refine le_antisymm ?_ ?_
    · refine (cTransform_le _ φ 1 2).trans ?_
      rw [hφ1, hc12, hcoeneg1, hcoe2, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      norm_num
    · simpa [ψ] using le_cTransform_cTransformSymm cr ψ 2
  exact ⟨hφ0, hφ1, hψ0, hψ2⟩

/-- **Positive and non-optimal two-point example on `ℝ`.** For the quadratic cost `(x - y)^2`
between `μ = (1/2) δ_0 + (1/2) δ_1` and `ν = (1/2) δ_0 + (1/2) δ_2`, the monotone plan
`(1/2) δ_{(0, 0)} + (1/2) δ_{(1, 2)}` satisfies all four TFAE conditions (with explicit
`c`-concave transform potential), while the crossed plan `(1/2) δ_{(0, 2)} + (1/2) δ_{(1, 0)}`
violates optimality, cyclical monotonicity, and potential contact. -/
theorem quadratic_twoPoint_polishDuality :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)
    let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
    let πOpt : Measure (ℝ × ℝ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 0) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 2)
    let πCross : Measure (ℝ × ℝ) :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (0, 2) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 0)
    let Γ : Set (ℝ × ℝ) := {(0, 0), (1, 2)}
    let ψ : ℝ → EReal := fun y ↦ if y = 0 then (0 : EReal) else if y = 2 then (2 : EReal) else ⊥
    let φ : ℝ → EReal := cTransformSymm (fun z ↦ (c z).toReal) ψ
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Continuous c ∧ (∀ z, c z ≠ ⊤) ∧ transportCost c μ ν = 2⁻¹ ∧
      IsCoupling πOpt μ ν ∧ IsClosed Γ ∧ IsCyclicallyMonotone c Γ ∧
      IsOptimalCoupling c πOpt μ ν ∧ (∀ᵐ z ∂πOpt, z ∈ Γ) ∧
      IsCConcave (fun z ↦ (c z).toReal) φ ∧ (∃ x, φ x ≠ ⊥) ∧
      (∀ᵐ z ∂πOpt,
        φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal)) ∧
      IsCoupling πCross μ ν ∧ ¬ IsOptimalCoupling c πCross μ ν ∧
      ¬ (∃ S : Set (ℝ × ℝ), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂πCross, z ∈ S) := by
  intro c μ ν πOpt πCross Γ ψ φ
  -- Step 1: Verify marginal, continuity, and coupling properties.
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_half_dirac_add_half_dirac 0 1
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_half_dirac_add_half_dirac 0 2
  have hc : Continuous c := continuous_ofReal_sub_sq
  have hctop : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hπOpt : IsCoupling πOpt μ ν :=
    ((isCoupling_dirac_dirac (0 : ℝ) (0 : ℝ)).smul 2⁻¹).add
      ((isCoupling_dirac_dirac (1 : ℝ) (2 : ℝ)).smul 2⁻¹)
  have hπCross : IsCoupling πCross μ ν := by
    have h := ((isCoupling_dirac_dirac (0 : ℝ) (2 : ℝ)).smul 2⁻¹).add
      ((isCoupling_dirac_dirac (1 : ℝ) (0 : ℝ)).smul 2⁻¹)
    simpa only [add_comm ((2⁻¹ : ℝ≥0∞) • Measure.dirac (2 : ℝ))] using h
  -- Step 2: Establish optimality and cyclical monotonicity of the monotone plan `πOpt`.
  have hΓclosed : IsClosed Γ := isClosed_singleton.union isClosed_singleton
  have hΓcm : IsCyclicallyMonotone c Γ := isCyclicallyMonotone_ofReal_sub_sq_twoPoint
  have haeΓ : ∀ᵐ z ∂πOpt, z ∈ Γ := by
    rw [ae_iff]
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Γ := Or.inl rfl
    have h1 : ((1 : ℝ), (2 : ℝ)) ∈ Γ := Or.inr rfl
    simp [πOpt, h0, h1]
  have hopt : IsOptimalCoupling c πOpt μ ν :=
    hπOpt.isOptimalCoupling_of_isCyclicallyMonotone hc.measurable hctop hΓcm haeΓ
  have hcostOpt : ∫⁻ z, c z ∂πOpt = 2⁻¹ := by
    simp only [πOpt, c, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    norm_num
  have hOT : transportCost c μ ν = 2⁻¹ := hopt.lintegral_eq.symm.trans hcostOpt
  -- Step 3: Verify `c`-concavity and almost-everywhere contact for the `c`-transform pair `(φ,
  -- φ^c)`.
  obtain ⟨hφ0, hφ1, hψ0, hψ2⟩ := twoPoint_potential_evals
  have hcc : IsCConcave (fun z ↦ (c z).toReal) φ := isCConcave_cTransformSymm _ ψ
  have haeφ : ∀ᵐ z ∂πOpt,
      φ z.1 + cTransform (fun z ↦ (c z).toReal) φ z.2 = ((c z).toReal : EReal) := by
    have hc00 : (c (0, 0)).toReal = 0 := by simp [c]
    have hc12 : (c (1, 2)).toReal = 1 := by simp [c]; norm_num
    have h00 : φ 0 + cTransform (fun z ↦ (c z).toReal) φ 0 = ((c (0, 0)).toReal : EReal) := by
      dsimp only [φ, ψ, c]; rw [hφ0, hψ0, hc00]; simp
    have h12 : φ 1 + cTransform (fun z ↦ (c z).toReal) φ 2 = ((c (1, 2)).toReal : EReal) := by
      dsimp only [φ, ψ, c]; rw [hφ1, hψ2, hc12]
      rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl,
        show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      norm_num
    filter_upwards [haeΓ] with z hz
    rw [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact h00
    · exact h12
  -- Step 4: Rule out optimality and cyclical-monotone concentration for the crossed plan `πCross`.
  have hcostCross : ∫⁻ z, c z ∂πCross = 5 / 2 := by
    simp only [πCross, c, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul]
    have h02 : ENNReal.ofReal (((0 : ℝ) - 2) ^ 2) = 4 := by norm_num
    have h10 : ENNReal.ofReal (((1 : ℝ) - 0) ^ 2) = 1 := by norm_num
    rw [h02, h10, div_eq_mul_inv]
    ring
  have hnotOpt : ¬ IsOptimalCoupling c πCross μ ν := by
    intro h
    have heq := h.lintegral_eq
    rw [hcostCross, hOT] at heq
    have h2 := congrArg ENNReal.toReal heq
    norm_num at h2
  have hnotCM : ¬ ∃ S : Set (ℝ × ℝ), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂πCross, z ∈ S := by
    rintro ⟨S, hScm, hSae⟩
    have hmem02 : ((0 : ℝ), (2 : ℝ)) ∈ S :=
      mem_of_ae_mem_of_measure_singleton_ne_zero hSae (by
        simp [πCross, Measure.dirac_apply' _ (measurableSet_singleton _)])
    have hmem10 : ((1 : ℝ), (0 : ℝ)) ∈ S :=
      mem_of_ae_mem_of_measure_singleton_ne_zero hSae (by
        simp [πCross, Measure.dirac_apply' _ (measurableSet_singleton _)])
    have hswap := hScm.add_le_add_swap hmem02 hmem10
    simp only [c] at hswap
    have h5 : ENNReal.ofReal (((0 : ℝ) - 2) ^ 2) + ENNReal.ofReal (((1 : ℝ) - 0) ^ 2) = 5 := by
      norm_num
    have h1 : ENNReal.ofReal (((0 : ℝ) - 0) ^ 2) + ENNReal.ofReal (((1 : ℝ) - 2) ^ 2) = 1 := by
      norm_num
    rw [h5, h1] at hswap
    norm_num at hswap
  exact ⟨hμ, hν, hc, hctop, hOT, hπOpt, hΓclosed, hΓcm, hopt, haeΓ, hcc,
    ⟨0, by dsimp only [φ, ψ, c]; rw [hφ0]; simp⟩, haeφ, hπCross, hnotOpt, hnotCM⟩

private lemma measure_restrict_Ico_map_irrational_shift (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    let μ : Measure ℝ := volume.restrict (Ico 0 1)
    let T : ℝ → ℝ := fun x ↦ if x + α < 1 then x + α else x + α - 1
    μ.map T = μ := by
  intro μ T
  have hTm : Measurable T :=
    Measurable.ite (measurableSet_lt (measurable_id.add_const α) measurable_const)
      (measurable_id.add_const α) ((measurable_id.add_const α).sub_const 1)
  ext s hs
  rw [Measure.map_apply hTm hs, Measure.restrict_apply hs, Measure.restrict_apply (hTm hs)]
  have hsplit : Ico (0 : ℝ) 1 = Ico 0 (1 - α) ∪ Ico (1 - α) 1 :=
    (Ico_union_Ico_eq_Ico (by linarith) (by linarith)).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (1 - α)) (Ico (1 - α) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hinter : T ⁻¹' s ∩ Ico 0 1 =
      (T ⁻¹' s ∩ Ico 0 (1 - α)) ∪ (T ⁻¹' s ∩ Ico (1 - α) 1) := by
    rw [hsplit, inter_union_distrib_left]
  have hinter_disj : Disjoint (T ⁻¹' s ∩ Ico 0 (1 - α)) (T ⁻¹' s ∩ Ico (1 - α) 1) :=
    hdisj.mono inter_subset_right inter_subset_right
  rw [hinter, measure_union hinter_disj ((hTm hs).inter measurableSet_Ico)]
  have h1 : T ⁻¹' s ∩ Ico 0 (1 - α) = (fun x ↦ x + α) ⁻¹' (s ∩ Ico α 1) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico, T]
    constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hlt : x + α < 1 := by linarith
      simp only [hlt, ↓reduceIte] at hsx
      exact ⟨hsx, by linarith, hlt⟩
    · rintro ⟨hsx, hxα, hx1⟩
      have hlt : x + α < 1 := hx1
      refine ⟨?_, by linarith, by linarith⟩
      simpa only [hlt, ↓reduceIte] using hsx
  have h2 : T ⁻¹' s ∩ Ico (1 - α) 1 = (fun x ↦ x + (α - 1)) ⁻¹' (s ∩ Ico 0 α) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ico, T]
    constructor
    · rintro ⟨hsx, hx0, hx1⟩
      have hnot : ¬ x + α < 1 := by linarith
      simp only [hnot, ↓reduceIte] at hsx
      refine ⟨?_, by linarith, by linarith⟩
      convert hsx using 2
      ring
    · rintro ⟨hsx, hx0, hxα⟩
      have hnot : ¬ x + α < 1 := by linarith
      refine ⟨?_, by linarith, by linarith⟩
      simp only [hnot, ↓reduceIte]
      convert hsx using 2
      ring
  rw [h1, h2, measure_preimage_add_right volume α (s ∩ Ico α 1),
    measure_preimage_add_right volume (α - 1) (s ∩ Ico 0 α)]
  have hsplit' : Ico (0 : ℝ) 1 = Ico 0 α ∪ Ico α 1 :=
    (Ico_union_Ico_eq_Ico hα0.le hα1.le).symm
  have hdisj' : Disjoint (Ico (0 : ℝ) α) (Ico α 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2.not_ge h2.1
  rw [add_comm, ← measure_union (hdisj'.mono inter_subset_right inter_subset_right)
    (hs.inter measurableSet_Ico), ← inter_union_distrib_left, ← hsplit']

private lemma lowerSemicontinuous_ambrosioPratelli_cost (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    LowerSemicontinuous fun z : ℝ × ℝ ↦
      if z.1 = z.2 then (1 : ℝ≥0∞) else if z.2 = z.1 + α ∨ z.2 = z.1 + α - 1 then 0 else ⊤ := by
  let c : ℝ × ℝ → ℝ≥0∞ :=
    fun z ↦ if z.1 = z.2 then 1 else if z.2 = z.1 + α ∨ z.2 = z.1 + α - 1 then 0 else ⊤
  let S : Set (ℝ × ℝ) := {z | z.1 = z.2}
  let G : Set (ℝ × ℝ) := {z | z.2 = z.1 + α ∨ z.2 = z.1 + α - 1}
  have hGclosed : IsClosed G :=
    (isClosed_eq continuous_snd (continuous_fst.add continuous_const)).union
      (isClosed_eq continuous_snd ((continuous_fst.add continuous_const).sub continuous_const))
  have hSclosed : IsClosed S := isClosed_eq continuous_fst continuous_snd
  refine lowerSemicontinuous_iff_isOpen_preimage.2 fun r ↦ ?_
  change IsOpen {z : ℝ × ℝ | r < c z}
  by_cases hr : r < 1
  · have heq : {z : ℝ × ℝ | r < c z} = Gᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_compl_iff, G, c]
      by_cases h1 : z.1 = z.2
      · simp only [h1, ↓reduceIte, hr, true_iff]
        rintro (h | h) <;> linarith
      · by_cases h2 : z.2 = z.1 + α ∨ z.2 = z.1 + α - 1
        · simp [h1, h2]
        · simp [h1, h2, hr.trans_le le_top]
    rw [heq]
    exact hGclosed.isOpen_compl
  · have h1r : 1 ≤ r := le_of_not_gt hr
    rcases eq_or_ne r ⊤ with rfl | hrtop
    · simp [c]
    · have heq : {z : ℝ × ℝ | r < c z} = (S ∪ G)ᶜ := by
        ext z
        simp only [mem_ofPred_eq, mem_compl_iff, mem_union, S, G, c]
        by_cases h1 : z.1 = z.2
        · simp [h1, not_lt.2 h1r]
        · by_cases h2 : z.2 = z.1 + α ∨ z.2 = z.1 + α - 1
          · simp [h1, h2]
          · simp [h1, h2, lt_top_iff_ne_top.2 hrtop]
      rw [heq]
      exact (hSclosed.union hGclosed).isOpen_compl

private lemma isCyclicallyMonotone_ambrosioPratelli_diagonal (α : ℝ) (hα_irr : Irrational α) :
    IsCyclicallyMonotone
      (fun z : ℝ × ℝ ↦
        if z.1 = z.2 then (1 : ℝ≥0∞) else if z.2 = z.1 + α ∨ z.2 = z.1 + α - 1 then 0 else ⊤)
      {z : ℝ × ℝ | z.1 = z.2} := by
  let c : ℝ × ℝ → ℝ≥0∞ :=
    fun z ↦ if z.1 = z.2 then 1 else if z.2 = z.1 + α ∨ z.2 = z.1 + α - 1 then 0 else ⊤
  rw [isCyclicallyMonotone_iff]
  intro n x y hmem σ
  have hy : ∀ i, y i = x i := fun i ↦ (hmem i).symm
  have hlhs : ∑ i, c (x i, y i) = (n : ℝ≥0∞) := by simp [hy, c]
  rw [hlhs]
  by_contra! hlt
  have hfin : ∀ i, c (x i, y (σ i)) ≠ ⊤ := fun i htop ↦ by
    have hle : (⊤ : ℝ≥0∞) ≤ ∑ j, c (x j, y (σ j)) :=
      htop ▸ Finset.single_le_sum (f := fun j ↦ c (x j, y (σ j)))
        (fun _ _ ↦ bot_le) (Finset.mem_univ i)
    exact hlt.not_ge (le_top.trans hle)
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ x (σ i) = x i + α
  let B : Finset (Fin n) := Finset.univ.filter fun i ↦ x (σ i) = x i + α - 1
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [Finset.mem_filter] at hiA hiB
    linarith
  have hnot_all_eq : ∃ i, x i ≠ x (σ i) := by
    by_contra! heq
    have hrhs : ∑ i, c (x i, y (σ i)) = (n : ℝ≥0∞) := by
      calc ∑ i, c (x i, y (σ i)) = ∑ _i : Fin n, (1 : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [c]
            rw [hy (σ i), ← heq i]
            simp
        _ = (n : ℝ≥0∞) := by simp
    exact hlt.ne hrhs
  have hAB_nonempty : A.Nonempty ∨ B.Nonempty := by
    obtain ⟨i, hi⟩ := hnot_all_eq
    have hfi := hfin i
    by_cases hA : x (σ i) = x i + α
    · exact Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hA⟩⟩
    · by_cases hB : x (σ i) = x i + α - 1
      · exact Or.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hB⟩⟩
      · exfalso
        apply hfi
        simp [c, hy, hi, hA, hB]
  have hdiff : ∀ i : Fin n, x (σ i) - x i =
      (if i ∈ A then α else 0) + (if i ∈ B then α - 1 else 0) := by
    intro i
    by_cases hiA : i ∈ A
    · have hiB : i ∉ B := Finset.disjoint_left.1 hAB_disj hiA
      have hval : x (σ i) = x i + α := (Finset.mem_filter.1 hiA).2
      simp [hiA, hiB, hval]
    · by_cases hiB : i ∈ B
      · have hval : x (σ i) = x i + α - 1 := (Finset.mem_filter.1 hiB).2
        simp only [hiA, ↓reduceIte, zero_add, hiB]
        linarith
      · have hnoA : x (σ i) ≠ x i + α := fun h ↦ hiA (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        have hnoB : x (σ i) ≠ x i + α - 1 :=
          fun h ↦ hiB (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
        have heq : x i = x (σ i) := by
          by_contra hne
          apply hfin i
          simp [c, hy, hne, hnoA, hnoB]
        simp [hiA, hiB, heq]
  have hsum0 : ∑ i : Fin n, (x (σ i) - x i) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ x, sub_self]
  simp_rw [hdiff, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at hsum0
  have hpos : (A.card + B.card : ℤ) ≠ 0 := by
    rcases hAB_nonempty with ⟨i, hi⟩ | ⟨i, hi⟩
    · have := Finset.card_pos.2 ⟨i, hi⟩; omega
    · have := Finset.card_pos.2 ⟨i, hi⟩; omega
  have hrat : α = (B.card : ℤ) / ((A.card + B.card : ℤ) : ℝ) := by
    have hposR : ((A.card + B.card : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hpos
    field_simp [hposR]
    push_cast
    linarith
  exact hα_irr.ne_rational B.card (A.card + B.card) hrat

/-- **Sharpness of finite-valuedness (`∀ z, c z ≠ ⊤`) on `ℝ` (Ambrosio--Pratelli witness).**
Taking Lebesgue measure on `[0, 1) ⊆ ℝ` as both marginals and `c (x, y)` equal to `1` on the
diagonal, `0` along the irrational circle shift `y - x ∈ {α, α - 1}` (`α = √2 - 1`), and `⊤`
elsewhere gives a lower semicontinuous cost with optimal value `0 ≠ ⊤` for which the diagonal
plan is concentrated on the closed `c`-cyclically monotone diagonal `{(x, x)}`, yet fails to be
optimal. -/
theorem ambrosioPratelli_real_not_isOptimalCoupling_of_isCyclicallyMonotone :
    let α : ℝ := Real.sqrt 2 - 1
    let c : ℝ × ℝ → ℝ≥0∞ :=
      fun z ↦ if z.1 = z.2 then 1 else if z.2 = z.1 + α ∨ z.2 = z.1 + α - 1 then 0 else ⊤
    let μ : Measure ℝ := volume.restrict (Ico 0 1)
    let S : Set (ℝ × ℝ) := {z | z.1 = z.2}
    let π : Measure (ℝ × ℝ) := μ.diagonalCoupling
    IsProbabilityMeasure μ ∧ LowerSemicontinuous c ∧ transportCost c μ μ = 0 ∧
      IsClosed S ∧ IsCyclicallyMonotone c S ∧ IsCoupling π μ μ ∧
      (∀ᵐ z ∂π, z ∈ S) ∧ ¬ IsOptimalCoupling c π μ μ := by
  intro α c μ S π
  -- Step 1: Verify `α ∈ (0, 1)` irrational and `μ` is a probability measure.
  have hsqrt_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hα0 : 0 < α := sub_pos.2 hsqrt_gt
  have hα1 : α < 1 := sub_lt_iff_lt_add.2 (by linarith)
  have hα_irr : Irrational α := by
    simpa [α] using irrational_sqrt_two.sub_intCast 1
  have hμ : IsProbabilityMeasure μ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
    norm_num⟩
  -- Step 2: Check lower semicontinuity of `c` and show the irrational shift achieves cost `0`.
  have hc_lsc : LowerSemicontinuous c := lowerSemicontinuous_ambrosioPratelli_cost α hα0 hα1
  let T : ℝ → ℝ := fun x ↦ if x + α < 1 then x + α else x + α - 1
  have hTm : Measurable T :=
    Measurable.ite (measurableSet_lt (measurable_id.add_const α) measurable_const)
      (measurable_id.add_const α) ((measurable_id.add_const α).sub_const 1)
  have hTmap : μ.map T = μ := measure_restrict_Ico_map_irrational_shift α hα0 hα1
  have hOT : transportCost c μ μ = 0 := by
    refine le_antisymm ?_ bot_le
    let π' : Measure (ℝ × ℝ) := μ.map fun x ↦ (x, T x)
    have hπ' : IsCoupling π' μ μ :=
      isCoupling_map_prodMk_of_measurePreserving (MeasurePreserving.id μ) ⟨hTm, hTmap⟩
    refine (transportCost_le_lintegral hπ' c).trans_eq ?_
    dsimp only [π']
    rw [lintegral_map hc_lsc.measurable (measurable_id'.prodMk hTm)]
    refine (lintegral_eq_zero_iff (hc_lsc.measurable.comp (measurable_id'.prodMk hTm))).2 ?_
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x + α < 1
    · have hne : x ≠ x + α := by linarith
      simp [T, hx, c, hne]
    · have hne : x ≠ x + α - 1 := by linarith
      simp [T, hx, c, hne]
  -- Step 3: Prove the diagonal `S` is closed and `c`-cyclically monotone by irrationality of `α`.
  have hSclosed : IsClosed S := isClosed_eq continuous_fst continuous_snd
  have hScm : IsCyclicallyMonotone c S := isCyclicallyMonotone_ambrosioPratelli_diagonal α hα_irr
  -- Step 4: Verify the diagonal coupling concentrates on `S` yet has cost `1 ≠ 0`.
  have hπ : IsCoupling π μ μ := μ.isCoupling_diagonalCoupling
  have haeS : ∀ᵐ z ∂π, z ∈ S := by
    dsimp only [π]
    change μ.diagonalCoupling Sᶜ = 0
    rw [Measure.diagonalCoupling_apply μ hSclosed.measurableSet.compl]
    have hnull : {x : ℝ | (x, x) ∈ Sᶜ} = ∅ := by ext x; simp [S]
    rw [hnull, measure_empty]
  have hnotOpt : ¬ IsOptimalCoupling c π μ μ := by
    intro hopt
    have heq := hopt.lintegral_eq
    have hcost1 : ∫⁻ z, c z ∂π = 1 := by
      dsimp only [π]
      rw [← (μ.measurePreserving_diagonal).lintegral_comp hc_lsc.measurable]
      simp [c]
    rw [hcost1, hOT] at heq
    exact one_ne_zero heq
  exact ⟨hμ, hc_lsc, hOT, hSclosed, hScm, hπ, haeS, hnotOpt⟩

private lemma isProbabilityMeasure_sum_half_pow_dirac :
    IsProbabilityMeasure
      (Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))) :=
  ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      pow_succ', ENNReal.tsum_mul_left]
    have hgeom : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) = 2 := by simp
    rw [hgeom, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma sum_half_pow_dirac_singleton_pos (k : ℕ) :
    0 < (Measure.sum fun n : ℕ ↦
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))) {(2 : ℝ) ^ (k + 1)} := by
  rw [Measure.sum_apply _ (measurableSet_singleton _)]
  refine lt_of_lt_of_le (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) (k + 1)) ?_
  have hk := le_tsum (f := fun n : ℕ ↦
    ((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))) {(2 : ℝ) ^ (k + 1)}) k
  simpa using hk

private lemma transportCost_infiniteCost_eq_top :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)
    let μ : Measure ℝ :=
      Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    transportCost c μ ν = ⊤ := by
  intro c μ ν
  refine eq_top_iff.2 (le_transportCost fun σ hσ ↦ ?_)
  have hB : ν ({0, 1} : Set ℝ)ᶜ = 0 := by simp [ν]
  have hA : μ {x : ℝ | 2 ≤ x}ᶜ = 0 := by
    have hmA : MeasurableSet ({x : ℝ | 2 ≤ x}ᶜ) :=
      (measurableSet_le measurable_const measurable_id).compl
    dsimp only [μ]
    rw [Measure.sum_apply _ hmA]
    refine tsum_eq_zero_iff.2 fun n ↦ ?_
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 n)
    simp [Measure.dirac_apply' _ hmA, h2n]
  have haeA : ∀ᵐ z ∂σ, 2 ≤ z.1 :=
    hσ.measurePreserving_fst.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hA |>.mono fun _ h ↦ by simpa using h)
  have haeB : ∀ᵐ z ∂σ, z.2 = 0 ∨ z.2 = 1 := by
    filter_upwards [hσ.measurePreserving_snd.quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.1 hB)] with z hz
    by_cases h0 : z.2 = 0 <;> simp_all
  let f : ℝ → ℝ≥0∞ := fun x ↦ if 2 ≤ x then ENNReal.ofReal (x / 2) else 0
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
  have hle : ∀ᵐ z ∂σ, f z.1 ≤ c z := by
    filter_upwards [haeA, haeB] with z hz1 hz2
    have h2le : 2 ≤ z.1 := hz1
    have hy1 : z.2 ≤ 1 := by
      rcases hz2 with h0 | h1
      · rw [h0]; norm_num
      · rw [h1]
    simp only [f, h2le, ↓reduceIte, c]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  have hlow : ∫⁻ x, f x ∂μ = ⊤ := by
    dsimp only [μ]
    rw [lintegral_sum_measure]
    have hterm : ∀ n : ℕ,
        ∫⁻ x, f x ∂((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))) = 2⁻¹ := by
      intro n
      rw [lintegral_smul_measure, lintegral_dirac' _ hfm]
      have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 1 n)
      simp only [f, h2n, ↓reduceIte, smul_eq_mul]
      have hpow : (2 : ℝ) ^ (n + 1) / 2 = (2 : ℝ) ^ n := by
        rw [pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
      rw [hpow]
      have hcoe : ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
      rw [hcoe, pow_succ', mul_assoc, ← mul_pow,
        ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]
    simp_rw [hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)
  calc (⊤ : ℝ≥0∞) = ∫⁻ x, f x ∂μ := hlow.symm
    _ = ∫⁻ z, f z.1 ∂σ := (hσ.lintegral_comp_fst hfm.aemeasurable).symm
    _ ≤ ∫⁻ z, c z ∂σ := lintegral_mono_ae hle

/-- **Sharpness of finite optimal cost (`transportCost c μ ν ≠ ⊤`) on `ℝ`.** For the continuous
finite-valued quadratic cost `(x - y)^2`, taking `μ = ∑_{n ≥ 0} 2^{-(n+1)} δ_{2^{n+1}}` and
`ν = (1/2) δ_0 + (1/2) δ_1` yields `transportCost c μ ν = ⊤`, so the product plan `μ ⊗ ν` is
optimal yet is not concentrated on any `c`-cyclically monotone set. -/
theorem quadratic_infiniteCost_isOptimalCoupling_not_cyclicallyMonotone :
    let c : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.1 - z.2) ^ 2)
    let μ : Measure ℝ :=
      Measure.sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac ((2 : ℝ) ^ (n + 1))
    let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
    let π : Measure (ℝ × ℝ) := μ.prod ν
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Continuous c ∧ (∀ z, c z ≠ ⊤) ∧ transportCost c μ ν = ⊤ ∧
      IsCoupling π μ ν ∧ IsOptimalCoupling c π μ ν ∧
      ¬ (∃ S : Set (ℝ × ℝ), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S) := by
  intro c μ ν π
  -- Step 1: Verify probability marginals, continuity, and `transportCost c μ ν = ⊤`.
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_sum_half_pow_dirac
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_half_dirac_add_half_dirac 0 1
  have hc : Continuous c := continuous_ofReal_sub_sq
  have hctop : ∀ z, c z ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hOT : transportCost c μ ν = ⊤ := transportCost_infiniteCost_eq_top
  -- Step 2: Observe the product plan `μ ⊗ ν` is trivially optimal since optimal value is `⊤`.
  have hπ : IsCoupling π μ ν := isCoupling_prod μ ν
  have hopt : IsOptimalCoupling c π μ ν :=
    ⟨hπ, le_antisymm (hOT ▸ le_top) (hOT ▸ transportCost_le_lintegral hπ c)⟩
  -- Step 3: Rule out concentration on any `c`-cyclically monotone set using `(2, 1)` and `(4, 0)`.
  have hnotCM : ¬ ∃ S : Set (ℝ × ℝ), IsCyclicallyMonotone c S ∧ ∀ᵐ z ∂π, z ∈ S := by
    rintro ⟨S, hScm, hSae⟩
    have hμ2 : 0 < μ {2} := by
      simpa only [zero_add, pow_one] using sum_half_pow_dirac_singleton_pos 0
    have hμ4 : 0 < μ {4} := by
      simpa only [show ((2 : ℝ) ^ (1 + 1)) = 4 by norm_num] using
        sum_half_pow_dirac_singleton_pos 1
    have hν0 : 0 < ν {0} := by simp [ν]
    have hν1 : 0 < ν {1} := by simp [ν]
    have hmem21 : ((2 : ℝ), (1 : ℝ)) ∈ S :=
      mem_of_ae_mem_of_measure_singleton_ne_zero hSae (by
        have hprod : π {((2 : ℝ), (1 : ℝ))} = μ {2} * ν {1} := by
          simpa [π, singleton_prod_singleton] using
            Measure.prod_prod (μ := μ) (ν := ν) ({2} : Set ℝ) ({1} : Set ℝ)
        rw [hprod]
        exact (ENNReal.mul_pos hμ2.ne' hν1.ne').ne')
    have hmem40 : ((4 : ℝ), (0 : ℝ)) ∈ S :=
      mem_of_ae_mem_of_measure_singleton_ne_zero hSae (by
        have hprod : π {((4 : ℝ), (0 : ℝ))} = μ {4} * ν {0} := by
          simpa [π, singleton_prod_singleton] using
            Measure.prod_prod (μ := μ) (ν := ν) ({4} : Set ℝ) ({0} : Set ℝ)
        rw [hprod]
        exact (ENNReal.mul_pos hμ4.ne' hν0.ne').ne')
    have hswap := hScm.add_le_add_swap hmem21 hmem40
    simp only [c] at hswap
    have h17 : ENNReal.ofReal (((2 : ℝ) - 1) ^ 2) + ENNReal.ofReal (((4 : ℝ) - 0) ^ 2) = 17 := by
      norm_num
    have h13 : ENNReal.ofReal (((2 : ℝ) - 0) ^ 2) + ENNReal.ofReal (((4 : ℝ) - 1) ^ 2) = 13 := by
      norm_num
    rw [h17, h13] at hswap
    norm_num at hswap
  exact ⟨hμ, hν, hc, hctop, hOT, hπ, hopt, hnotCM⟩

end Examples

end PaperLib.MeasureTheory
