module

public import PaperLib.Probability.EmpiricalProcess.CubeContinuousApprox
public import PaperLib.Probability.Copula.Multivariate.Transform
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import TauCeti.Data.Fin.Tuple.OrderStatistic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.ContinuousMap
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multivariate Empirical Copula Process and Vervaat's Lemma

This module develops the multivariate empirical copula process on `Cube01 d := Fin d → I` and
proves multivariate Vervaat's lemma and compatible continuous mapping in
`ℓ^∞(Cube01 d, ℝ) := lp (fun _ : Cube01 d ↦ ℝ) ⊤` under standard Lean axioms (see
`EmpiricalCopulaLimit` for the empirical copula weak convergence limit theorem):

1. **Continuous-marginal tie-freeness and strict CDF order**:
   `measure_prod_lt_and_cdf_eq_zero`, `measure_prod_cdf_eq_zero`, `ae_mem_Ioo_cdf`, and
   `ae_pair_ne_and_cdf_le_iff_le`.
2. **Coordinatewise rank vectors, empirical copula, and tie-free quantile inversion**:
   `coordRank`, `normCoordRank`, `empiricalCopula`, `empiricalCopulaMeasure`,
   `normCoordRank_eq_empiricalCdf`, `empQuantile`, `empQuantileVec`,
   `empiricalCopula_eq_cubeEmpiricalCdf_empQuantile_ae`, and
   `abs_marginalEmpCdf_empQuantile_sub_le_ae`.
3. **Continuous partial derivatives on `Cube01 d` and coordinate-telescoping MVT**:
   `HasContinuousPartialDerivs`, `hasContinuousPartialDerivs_indep`,
   `abs_sub_linear_le_of_hasContinuousPartialDerivs_of_bound`, and
   `abs_sub_linear_le_of_hasContinuousPartialDerivs`.
4. **Limiting Gaussian copula projection operators and law**:
   `empCopulaProjOpCont`, `empCopulaProjOpLInf`, `empCopulaLimitLaw`, and
   `TendstoWeaklyLInf.continuous_map_comp`.
5. **Empirical copula process, PIT pushforward, and Vervaat's lemma**:
   `empiricalCopulaProcess`, `empiricalCopulaProcessLInf`,
   `map_cdfUnit_eq_unitProbMeasure`, and `tendsto_measureReal_sup_abs_empQuantile_add`.
-/

public section

noncomputable section

universe u

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### 1. Continuous-Marginal Tie-Freeness and Strict CDF Order -/

section TieFreeCdf

private lemma measure_prod_eq_zero_of_nullSingleton (Q : Measure ℝ) [IsProbabilityMeasure Q]
    [NullSingletonClass Q] : (Q.prod Q) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.prod_apply hS]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mpr
    (Eventually.of_forall fun x ↦ ?_)
  change Q (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
  rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
    measure_singleton]

/-- Under `Q.prod Q`, pairs `(x, y)` with `x < y` and `cdf Q x = cdf Q y` form a null set. -/
theorem measure_prod_lt_and_cdf_eq_zero (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (Q.prod Q) {p : ℝ × ℝ | p.1 < p.2 ∧ cdf Q p.1 = cdf Q p.2} = 0 := by
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2 ∧ cdf Q p.1 = cdf Q p.2} :=
    (measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_eq_fun
      ((monotone_cdf Q).measurable.comp measurable_fst)
      ((monotone_cdf Q).measurable.comp measurable_snd))
  rw [Measure.prod_apply hS]
  exact (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mpr
    (Eventually.of_forall fun x ↦ Measure.measure_plateau_eq_zero (ν := Q) (y := x))

/-- For an atomless probability measure `Q` on `ℝ`, `{(x, y) | cdf Q x = cdf Q y}` is
`(Q.prod Q)`-null. -/
theorem measure_prod_cdf_eq_zero (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    (Q.prod Q) {p : ℝ × ℝ | cdf Q p.1 = cdf Q p.2} = 0 := by
  let S_lt : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2 ∧ cdf Q p.1 = cdf Q p.2}
  let S_gt : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1 ∧ cdf Q p.2 = cdf Q p.1}
  have hsub : {p : ℝ × ℝ | cdf Q p.1 = cdf Q p.2} ⊆ S_lt ∪ S_gt ∪ {p : ℝ × ℝ | p.1 = p.2} := by
    rintro ⟨x, y⟩ hxy; rcases lt_trichotomy x y with h | rfl | h
    exacts [Or.inl (Or.inl ⟨h, hxy⟩), Or.inr rfl, Or.inl (Or.inr ⟨h, hxy.symm⟩)]
  have hlt : (Q.prod Q) S_lt = 0 := measure_prod_lt_and_cdf_eq_zero Q
  have hS_lt : MeasurableSet S_lt := (measurableSet_lt measurable_fst measurable_snd).inter
    (measurableSet_eq_fun ((monotone_cdf Q).measurable.comp measurable_fst)
      ((monotone_cdf Q).measurable.comp measurable_snd))
  have hgt : (Q.prod Q) S_gt = 0 := by
    rw [show S_gt = Prod.swap ⁻¹' S_lt by ext p; simp [S_gt, S_lt],
      ← Measure.map_apply measurable_swap hS_lt, Measure.prod_swap, hlt]
  exact measure_mono_null hsub (by simp [hlt, hgt, measure_prod_eq_zero_of_nullSingleton Q])

/-- For an atomless probability measure `Q` on `ℝ`, `Q`-almost every point `x` satisfies
`cdf Q x ∈ Set.Ioo 0 1`. -/
theorem ae_mem_Ioo_cdf (Q : Measure ℝ) [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    ∀ᵐ x ∂Q, cdf Q x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : Q {x : ℝ | ¬ 0 < cdf Q x} = 0 := by
    simpa only [not_lt, ENNReal.ofReal_zero] using Q.cdf_sublevel_measure 0 zero_lt_one
  have h1 : Q {x : ℝ | ¬ cdf Q x < 1} = 0 := by
    rw [← measureReal_eq_zero_iff (measure_ne_top Q _)]
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ ?_) measureReal_nonneg
    let t : ℝ := 1 - 1 / ((m : ℝ) + 1); have hlt1 : t < 1 := sub_lt_self 1 (by positivity)
    have hc := measureReal_mono (show {x : ℝ | ¬ cdf Q x < 1} ⊆ {x : ℝ | cdf Q x ≤ t}ᶜ from
      fun x hx hle ↦ not_lt.mpr ((not_lt.mp hx).trans hle) hlt1) (measure_ne_top Q _)
    rwa [measureReal_compl (measurableSet_le (monotone_cdf Q).measurable measurable_const),
      measureReal_def (s := Set.univ), measure_univ, ENNReal.toReal_one,
      measureReal_def (s := {x : ℝ | cdf Q x ≤ t}), Q.cdf_sublevel_measure t hlt1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_self zero_le_one (by linarith))),
      sub_sub_cancel] at hc
  filter_upwards [ae_iff.mpr h0, ae_iff.mpr h1] with x hx0 hx1 using ⟨hx0, hx1⟩

/-- For pairwise independent coordinates on `< k` with atomless marginal laws `Q j`, almost surely
there are no coordinate ties (`X i ω j ≠ X l ω j`, `cdf (Q j) (X i ω j) ≠ cdf (Q j) (X l ω j)`),
all transformed values lie strictly in `(0, 1)`, and `X l ω j ≤ X i ω j ↔ cdf (Q j) (X l ω j) ≤
cdf (Q j) (X i ω j)`. -/
theorem ae_pair_ne_and_cdf_le_iff_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (k : ℕ)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ i < k, Measurable (X i))
    {Q : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (Q j)] [∀ j, NullSingletonClass (Q j)]
    (hmap : ∀ i < k, ∀ j : Fin d, P.map (fun ω ↦ X i ω j) = Q j)
    (hpair : ∀ i < k, ∀ l < k, i ≠ l →
      ∀ j : Fin d, IndepFun (fun ω ↦ X i ω j) (fun ω ↦ X l ω j) P) :
    ∀ᵐ ω ∂P, ∀ i < k, ∀ l < k, ∀ j : Fin d,
      (i ≠ l → X i ω j ≠ X l ω j ∧ cdf (Q j) (X i ω j) ≠ cdf (Q j) (X l ω j)) ∧
      cdf (Q j) (X i ω j) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (X l ω j ≤ X i ω j ↔ cdf (Q j) (X l ω j) ≤ cdf (Q j) (X i ω j)) := by
  have hall_Ioo : ∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin d),
      cdf (Q j) (X i.1 ω j) ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
    ((ae_map_iff ((measurable_pi_apply j).comp (hX i.1 i.2)).aemeasurable
      (measurableSet_Ioo.preimage (monotone_cdf (Q j)).measurable)).mp
      ((hmap i.1 i.2 j).symm ▸ ae_mem_Ioo_cdf (Q j)))
  have hall_pair : ∀ᵐ ω ∂P, ∀ (i l : Fin k) (j : Fin d), i.1 ≠ l.1 →
      X i.1 ω j ≠ X l.1 ω j ∧ cdf (Q j) (X i.1 ω j) ≠ cdf (Q j) (X l.1 ω j) := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hil : i.1 ≠ l.1
    · have hmi : Measurable (fun ω ↦ X i.1 ω j) := (measurable_pi_apply j).comp (hX i.1 i.2)
      have hml : Measurable (fun ω ↦ X l.1 ω j) := (measurable_pi_apply j).comp (hX l.1 l.2)
      have hprod : P.map (fun ω ↦ (X i.1 ω j, X l.1 ω j)) = (Q j).prod (Q j) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hmi.aemeasurable hml.aemeasurable).mp
          (hpair i.1 i.2 l.1 l.2 hil j), hmap i.1 i.2 j, hmap l.1 l.2 j]
      have hdiag (f : ℝ → ℝ) (hf : Measurable f)
          (hnull : ((Q j).prod (Q j)) {p : ℝ × ℝ | f p.1 = f p.2} = 0) :
          ∀ᵐ ω ∂P, f (X i.1 ω j) ≠ f (X l.1 ω j) := ae_iff.mpr <| by
        have hS : MeasurableSet {p : ℝ × ℝ | f p.1 = f p.2} :=
          measurableSet_eq_fun (hf.comp measurable_fst) (hf.comp measurable_snd)
        rw [show {ω | ¬ f (X i.1 ω j) ≠ f (X l.1 ω j)} =
            (fun ω ↦ (X i.1 ω j, X l.1 ω j)) ⁻¹' {p : ℝ × ℝ | f p.1 = f p.2} by ext; simp,
          ← Measure.map_apply (hmi.prodMk hml) hS, hprod, hnull]
      filter_upwards [hdiag id measurable_id (measure_prod_eq_zero_of_nullSingleton (Q j)),
        hdiag (cdf (Q j)) (monotone_cdf (Q j)).measurable (measure_prod_cdf_eq_zero (Q j))]
        with ω h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h ↦ (hil h).elim
  filter_upwards [hall_Ioo, hall_pair] with ω hIooω hpairω i hi l hl j
  refine ⟨fun hil ↦ hpairω ⟨i, hi⟩ ⟨l, hl⟩ j hil, hIooω ⟨i, hi⟩ j,
    ⟨fun hle ↦ monotone_cdf (Q j) hle, fun hcdf ↦ by_contra fun hnot ↦ ?_⟩⟩
  have hlt : X i ω j < X l ω j := lt_of_not_ge hnot
  exact (hpairω ⟨i, hi⟩ ⟨l, hl⟩ j (by rintro rfl; exact lt_irrefl _ hlt)).2
    (le_antisymm (monotone_cdf (Q j) hlt.le) hcdf)

end TieFreeCdf

/-! ### 2. Coordinatewise Ranks, Empirical Copula, and Tie-Free Quantile Inversion -/

section EmpiricalCopulaDef

/-- Coordinatewise rank of the `i`-th sample in coordinate `j` among the first `n` observations:
`∑ l ∈ Finset.range n, (Set.Iic (X i j)).indicator (fun _ ↦ 1) (X l j)`. -/
def coordRank {n d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) (j : Fin d) : ℕ :=
  ∑ l ∈ Finset.range n, (Set.Iic (X i j)).indicator (fun _ ↦ 1) (X l j)

theorem coordRank_def {n d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) (j : Fin d) :
    coordRank (n := n) X i j =
      ∑ l ∈ Finset.range n, (Set.Iic (X i j)).indicator (fun _ ↦ 1) (X l j) := by rfl

theorem coordRank_pos {n d : ℕ} (X : ℕ → (Fin d → ℝ)) {i : ℕ} (hi : i < n) (j : Fin d) :
    1 ≤ coordRank (n := n) X i j := by
  simpa [coordRank_def] using Finset.single_le_sum (f := fun l ↦
    (Set.Iic (X i j)).indicator (fun _ ↦ 1) (X l j)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr hi)

theorem coordRank_le {n d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) (j : Fin d) :
    coordRank (n := n) X i j ≤ n := by
  classical
  rw [coordRank_def]
  exact (Finset.sum_le_sum fun l _ ↦ show (Set.Iic (X i j)).indicator (fun _ ↦ (1 : ℕ))
    (X l j) ≤ 1 by by_cases h : X l j ≤ X i j <;> simp [h]).trans_eq (by simp)

/-- Normalized coordinatewise rank vector in `Cube01 d := Fin d → unitInterval`. -/
def normCoordRank (n : ℕ) {d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) : Cube01 d :=
  fun j ↦ Set.projIcc 0 1 zero_le_one ((coordRank (n := n) X i j : ℝ) / (n : ℝ))

theorem normCoordRank_def (n : ℕ) {d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) :
    normCoordRank n X i =
      fun j ↦ Set.projIcc 0 1 zero_le_one ((coordRank (n := n) X i j : ℝ) / (n : ℝ)) := by rfl

theorem normCoordRank_coe_apply {n d : ℕ} (hn : 1 ≤ n) (X : ℕ → (Fin d → ℝ)) (i : ℕ)
    (j : Fin d) :
    (normCoordRank n X i j : ℝ) = (coordRank (n := n) X i j : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem : (coordRank (n := n) X i j : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      (div_le_one hn_pos).mpr (by exact_mod_cast coordRank_le (n := n) X i j)⟩
  rw [normCoordRank_def, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

theorem normCoordRank_coe_eq_empiricalCdfOfFintype {n d : ℕ} (hn : 1 ≤ n)
    (X : ℕ → (Fin d → ℝ)) (i : ℕ) (j : Fin d) :
    (normCoordRank n X i j : ℝ) =
      @empiricalCdfOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩ (fun l : Fin n ↦ X l.1 j) (X i j) := by
  classical
  rw [normCoordRank_coe_apply hn,
    @empiricalCdfOfFintype_apply (Fin n) _ ⟨⟨0, hn⟩⟩ (fun l : Fin n ↦ X l.1 j) (X i j),
    Fintype.card_fin, div_eq_inv_mul, coordRank_def, Nat.cast_sum,
    Fin.sum_univ_eq_sum_range (fun l ↦ (Set.Iic (X i j)).indicator (1 : ℝ → ℝ) (X l j))]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by by_cases h : X l j ≤ X i j <;> simp [h]

/-- Normalized coordinatewise ranks agree with the 1D empirical CDF `empiricalCdf` (at sample size
`m + 1`). -/
theorem normCoordRank_eq_empiricalCdf {m d : ℕ} (X : ℕ → (Fin d → ℝ)) (i : ℕ) (j : Fin d) :
    (normCoordRank (m + 1) X i j : ℝ) = empiricalCdf (fun l ↦ X l j) m (X i j) := by
  rw [normCoordRank_coe_eq_empiricalCdfOfFintype (Nat.succ_pos m),
    empiricalCdf_eq_empiricalCdfOfFintype]

theorem coordRank_comp_eq_of_le_iff {n d : ℕ} (X : ℕ → (Fin d → ℝ)) (f : Fin d → ℝ → ℝ)
    {i : ℕ} {j : Fin d} (hiff : ∀ l < n, X l j ≤ X i j ↔ f j (X l j) ≤ f j (X i j)) :
    coordRank (n := n) (fun l j' ↦ f j' (X l j')) i j = coordRank (n := n) X i j := by
  classical
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  by_cases h : X l j ≤ X i j
  · simp [h, (hiff l (Finset.mem_range.mp hl)).mp h]
  · simp [h, mt (hiff l (Finset.mem_range.mp hl)).mpr h]

/-- Almost surely, normalized coordinatewise ranks of `X` coincide with those of the transformed
values `U l ω j := cdf (Q j) (X l ω j)`. -/
theorem normCoordRank_eq_cdf_ae {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (k : ℕ)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ i < k, Measurable (X i))
    {Q : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (Q j)] [∀ j, NullSingletonClass (Q j)]
    (hmap : ∀ i < k, ∀ j : Fin d, P.map (fun ω ↦ X i ω j) = Q j)
    (hpair : ∀ i < k, ∀ l < k, i ≠ l →
      ∀ j : Fin d, IndepFun (fun ω ↦ X i ω j) (fun ω ↦ X l ω j) P) :
    ∀ᵐ ω ∂P, ∀ i < k, normCoordRank k (fun l ↦ X l ω) i =
      normCoordRank k (fun l j ↦ cdf (Q j) (X l ω j)) i := by
  filter_upwards [ae_pair_ne_and_cdf_le_iff_le k hX hmap hpair] with ω hω i hi
  ext j; simp only [normCoordRank_def]
  rw [coordRank_comp_eq_of_le_iff (fun l ↦ X l ω) (fun j' ↦ cdf (Q j'))
    (fun l hl ↦ (hω i hi l hl j).2.2)]

/-- The empirical copula `C_n(ω, u)` of `X : ℕ → Ω → (Fin d → ℝ)` evaluated on `Cube01 d`:
`n⁻¹ ∑_{i < n} 1_{normCoordRank n (X · ω) i ≤ u}`. -/
def empiricalCopula (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : ℝ :=
  cubeEmpiricalCdf n (fun i ω ↦ normCoordRank n (fun l ↦ X l ω) i) ω u

theorem empiricalCopula_def (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : empiricalCopula n X ω u =
      cubeEmpiricalCdf n (fun i ω ↦ normCoordRank n (fun l ↦ X l ω) i) ω u := by rfl

theorem empiricalCopula_apply (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : empiricalCopula n X ω u =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        cubeQuadrantIndicator u (normCoordRank n (fun l ↦ X l ω) i) := by
  rw [empiricalCopula_def, cubeEmpiricalCdf_def]

@[simp, grind =]
theorem empiricalCopula_zero {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : empiricalCopula 0 X ω u = 0 := by
  rw [empiricalCopula_def, cubeEmpiricalCdf_zero]

theorem empiricalCopula_nonneg (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : 0 ≤ empiricalCopula n X ω u := cubeEmpiricalCdf_nonneg n _ ω u

theorem empiricalCopula_le_one (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) (u : Cube01 d) : empiricalCopula n X ω u ≤ 1 := cubeEmpiricalCdf_le_one n _ ω u

theorem monotone_empiricalCopula (n : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (ω : Ω) : Monotone (empiricalCopula n X ω) := monotone_cubeEmpiricalCdf n _ ω

theorem empiricalCopula_one {n d : ℕ} {Ω : Type*} (hn : 1 ≤ n)
    (X : ℕ → Ω → (Fin d → ℝ)) (ω : Ω) : empiricalCopula n X ω 1 = 1 :=
  cubeEmpiricalCdf_one hn _ ω

/-- The empirical copula measure on `Cube01 d`, assigning mass `n⁻¹` to each normalized rank
vector `normCoordRank n X i` (`i < n`). -/
def empiricalCopulaMeasure (n : ℕ) {d : ℕ} (X : ℕ → (Fin d → ℝ)) : Measure (Cube01 d) :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (normCoordRank n X i)

theorem empiricalCopulaMeasure_def (n : ℕ) {d : ℕ} (X : ℕ → (Fin d → ℝ)) :
    empiricalCopulaMeasure n X =
      ((n : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range n, Measure.dirac (normCoordRank n X i) := by rfl

theorem isProbabilityMeasure_empiricalCopulaMeasure {n d : ℕ} (hn : 1 ≤ n)
    (X : ℕ → (Fin d → ℝ)) : IsProbabilityMeasure (empiricalCopulaMeasure n X) := by
  refine ⟨?_⟩
  rw [empiricalCopulaMeasure_def, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)

theorem cubeCdf_empiricalCopulaMeasure (n : ℕ) {d : ℕ} {Ω : Type*}
    (X : ℕ → Ω → (Fin d → ℝ)) (ω : Ω) (u : Cube01 d) :
    cubeCdf (empiricalCopulaMeasure n (fun l ↦ X l ω)) u = empiricalCopula n X ω u := by
  classical
  rw [cubeCdf_def, measureReal_def, empiricalCopulaMeasure_def, smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    empiricalCopula_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_cubeQuadrant u), cubeQuadrantIndicator_def]
  by_cases hi : normCoordRank n (fun l ↦ X l ω) i ∈ cubeQuadrant u <;> simp [hi]

private lemma floor_mul_le_self (n : ℕ) (t : unitInterval) : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
  (Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)).trans_eq
    (Nat.floor_natCast n)

/-- Coordinatewise empirical quantile `empQuantile n U j t` on `unitInterval`: equal to `0` if
`⌊n * t⌋₊ = 0`, and otherwise the `(⌊n * t⌋₊ - 1)`-th (0-indexed) order statistic of
`fun l : Fin n ↦ U l.1 j`. -/
def empQuantile (n : ℕ) {d : ℕ} (U : ℕ → Cube01 d) (j : Fin d) (t : unitInterval) :
    unitInterval :=
  if hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ = 0 then 0
  else TauCeti.orderStatistic ⟨⌊(n : ℝ) * (t : ℝ)⌋₊ - 1,
    (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one).trans_le
      ((Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)).trans_eq
        (Nat.floor_natCast n))⟩
    (fun l : Fin n ↦ U l.1 j)

theorem empQuantile_def (n : ℕ) {d : ℕ} (U : ℕ → Cube01 d) (j : Fin d) (t : unitInterval) :
    empQuantile n U j t =
      if hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ = 0 then 0
      else TauCeti.orderStatistic ⟨⌊(n : ℝ) * (t : ℝ)⌋₊ - 1,
        (Nat.sub_lt (Nat.pos_of_ne_zero hk) Nat.zero_lt_one).trans_le
          ((Nat.floor_mono (mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)).trans_eq
            (Nat.floor_natCast n))⟩
        (fun l : Fin n ↦ U l.1 j) := by rfl

/-- Vector-valued empirical quantile `empQuantileVec n U u : Cube01 d` applying `empQuantile`
coordinatewise. -/
def empQuantileVec (n : ℕ) {d : ℕ} (U : ℕ → Cube01 d) (u : Cube01 d) : Cube01 d :=
  fun j ↦ empQuantile n U j (u j)

theorem empQuantileVec_def (n : ℕ) {d : ℕ} (U : ℕ → Cube01 d) (u : Cube01 d) :
    empQuantileVec n U u = fun j ↦ empQuantile n U j (u j) := by rfl

@[simp, grind =]
theorem empQuantileVec_apply (n : ℕ) {d : ℕ} (U : ℕ → Cube01 d) (u : Cube01 d) (j : Fin d) :
    empQuantileVec n U u j = empQuantile n U j (u j) := by rfl

private lemma card_filter_le_orderStatistic_eq {n : ℕ} (y : Fin n → unitInterval)
    (hinj : Function.Injective y) (m : Fin n) :
    (Finset.univ.filter fun l : Fin n ↦ y l ≤ TauCeti.orderStatistic m y).card = m.1 + 1 := by
  have hstrict : StrictMono (y ∘ Tuple.sort y) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hinj.comp (Tuple.sort y).injective)
  rw [show Finset.univ.filter (fun l : Fin n ↦ y l ≤ TauCeti.orderStatistic m y) =
      Finset.map (Tuple.sort y).toEmbedding (Finset.Iic m) from by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Finset.mem_Iic, TauCeti.orderStatistic_def]
    exact ⟨fun hl ↦ ⟨(Tuple.sort y).symm l, hstrict.le_iff_le.mp (by simpa using hl), by simp⟩,
      fun ⟨s, _, hls⟩ ↦ hls ▸ hstrict.monotone ‹_›⟩, Finset.card_map, Fin.card_Iic]

private lemma card_filter_le_iff_le_orderStatistic {n : ℕ} (y : Fin n → unitInterval)
    (hinj : Function.Injective y) (i m : Fin n) :
    (Finset.univ.filter fun l : Fin n ↦ y l ≤ y i).card ≤ m.1 + 1 ↔
      y i ≤ TauCeti.orderStatistic m y := by
  have hcard := card_filter_le_orderStatistic_eq y hinj m
  refine ⟨fun hle ↦ by_contra fun hnot ↦ ?_, fun hle ↦ hcard ▸ Finset.card_le_card fun l hl ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.trans hle⟩⟩
  have hlt : TauCeti.orderStatistic m y < y i := lt_of_not_ge hnot
  have hlt_card := (Finset.card_le_card (show Finset.univ.filter
      (fun l : Fin n ↦ y l ≤ TauCeti.orderStatistic m y) ⊆
      (Finset.univ.filter fun l : Fin n ↦ y l ≤ y i).erase i from fun l hl ↦
        Finset.mem_erase.mpr ⟨fun hli ↦ not_le_of_gt hlt (hli ▸ (Finset.mem_filter.mp hl).2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ l,
            (Finset.mem_filter.mp hl).2.trans hlt.le⟩⟩)).trans_lt
    (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))
  omega

private lemma normCoordRank_le_iff_le_empQuantile {n d : ℕ} (hn : 1 ≤ n)
    (U : ℕ → Cube01 d) (j : Fin d) (hdist : ∀ i < n, ∀ l < n, i ≠ l → U i j ≠ U l j)
    (hIoo : ∀ l < n, (U l j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) {i : ℕ} (hi : i < n) (t : unitInterval) :
    normCoordRank n (fun l j' ↦ (U l j' : ℝ)) i j ≤ t ↔ U i j ≤ empQuantile n U j t := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let y : Fin n → unitInterval := fun l ↦ U l.1 j
  have hinj : Function.Injective y := fun a b hab ↦
    by_contra fun hne ↦ hdist a.1 a.2 b.1 b.2 (Fin.val_ne_of_ne hne) hab
  have hrank : coordRank (n := n) (fun l j' ↦ (U l j' : ℝ)) i j =
      (Finset.univ.filter fun l : Fin n ↦ y l ≤ y ⟨i, hi⟩).card := by
    rw [coordRank_def, ← Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      (Set.Iic (U i j : ℝ)).indicator (fun _ ↦ 1) (U l j : ℝ)), Finset.sum_congr rfl fun l _ ↦
      (by by_cases h : U l.1 j ≤ U i j <;> simp [y, h, Subtype.coe_le_coe] :
        (Set.Iic (U i j : ℝ)).indicator (fun _ ↦ 1) (U l.1 j : ℝ) =
          if y l ≤ y ⟨i, hi⟩ then 1 else 0),
      ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← Subtype.coe_le_coe, normCoordRank_coe_apply hn, hrank, div_le_iff₀ hn_pos, mul_comm,
    ← Nat.le_floor_iff (mul_nonneg (Nat.cast_nonneg n) t.2.1), empQuantile_def]
  by_cases hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ = 0
  · simp only [hk, ↓reduceDIte]
    have hpos_card := hrank ▸ coordRank_pos (fun l j' ↦ (U l j' : ℝ)) hi j
    have hnot0 : ¬ U i j ≤ (0 : unitInterval) := by
      rw [← Subtype.coe_le_coe, Set.Icc.coe_zero, not_le]; exact (hIoo i hi).1
    simp only [hnot0, iff_false, not_le]; omega
  · simp only [hk, ↓reduceDIte]
    have hm := card_filter_le_iff_le_orderStatistic y hinj ⟨i, hi⟩
      ⟨⌊(n : ℝ) * (t : ℝ)⌋₊ - 1, by have := floor_mul_le_self n t; omega⟩
    dsimp only at hm; rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at hm

/-- For tie-free interior points `U : ℕ → Cube01 d`, the empirical CDF of normalized coordinate
ranks equals the empirical CDF of `U` evaluated at the coordinatewise empirical quantile vector. -/
theorem cubeEmpiricalCdf_normCoordRank_eq_empQuantile {n d : ℕ} (U : ℕ → Cube01 d)
    (hdist : ∀ i < n, ∀ l < n, i ≠ l → ∀ j : Fin d, U i j ≠ U l j)
    (hIoo : ∀ i < n, ∀ j : Fin d, (U i j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (u : Cube01 d) :
    cubeEmpiricalCdf n (fun i _ ↦ normCoordRank n (fun l j ↦ (U l j : ℝ)) i) () u =
      cubeEmpiricalCdf n (fun i _ ↦ U i) () (empQuantileVec n U u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cubeEmpiricalCdf_zero]
  · simp only [cubeEmpiricalCdf_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiff : normCoordRank n (fun l j ↦ (U l j : ℝ)) i ∈ cubeQuadrant u ↔
        U i ∈ cubeQuadrant (empQuantileVec n U u) := forall_congr' fun j ↦ by
      simpa [empQuantileVec_apply] using normCoordRank_le_iff_le_empQuantile hn U j
        (fun a ha b hb hab ↦ hdist a ha b hb hab j) (fun l hl ↦ hIoo l hl j)
        (Finset.mem_range.mp hi) (u j)
    classical
    rw [cubeQuadrantIndicator_def, cubeQuadrantIndicator_def, Set.indicator_apply,
      Set.indicator_apply]
    simp [hiff]

private lemma abs_marginalEmpCdf_empQuantile_sub_le {n d : ℕ} (hn : 1 ≤ n)
    (U : ℕ → Cube01 d) (j : Fin d) (hdist : ∀ i < n, ∀ l < n, i ≠ l → U i j ≠ U l j)
    (hIoo : ∀ i < n, (U i j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (t : unitInterval) :
    |cubeEmpiricalCdf n (fun i _ ↦ U i) () (Function.update 1 j (empQuantile n U j t)) -
        (t : ℝ)| ≤ 1 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let y : Fin n → unitInterval := fun l ↦ U l.1 j
  have hinj : Function.Injective y := fun a b hab ↦
    by_contra fun hne ↦ hdist a.1 a.2 b.1 b.2 (Fin.val_ne_of_ne hne) hab
  have hcdf_eq (q : unitInterval) :
      cubeEmpiricalCdf n (fun i _ ↦ U i) () (Function.update 1 j q) =
        (n : ℝ)⁻¹ * ((Finset.univ.filter fun l : Fin n ↦ y l ≤ q).card : ℝ) := by
    rw [cubeEmpiricalCdf_def, ← Fin.sum_univ_eq_sum_range (fun i ↦
      cubeQuadrantIndicator (Function.update 1 j q) (U i))]
    have hsum : (∑ i : Fin n, cubeQuadrantIndicator (Function.update 1 j q) (U i)) =
        ∑ i : Fin n, (if y i ≤ q then (1 : ℝ) else 0) := Finset.sum_congr rfl fun i _ ↦ by
      rw [cubeQuadrantIndicator_def, cubeQuadrant_update_one]
      by_cases h : U i.1 j ≤ q <;> simp [y, h]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcdf_eq, empQuantile_def]
  by_cases hk : ⌊(n : ℝ) * (t : ℝ)⌋₊ = 0
  · simp only [hk, ↓reduceDIte]
    have hemp : Finset.univ.filter (fun l : Fin n ↦ y l ≤ (0 : unitInterval)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun l _ ↦ by
        rw [← Subtype.coe_le_coe, Set.Icc.coe_zero, not_le]; exact (hIoo l.1 l.2).1
    rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg t.2.1]
    have h1 := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ)); rw [hk, Nat.cast_zero, zero_add] at h1
    exact ((lt_div_iff₀' hn_pos).mpr h1).le
  · simp only [hk, ↓reduceDIte]
    have hcard := card_filter_le_orderStatistic_eq y hinj
      ⟨⌊(n : ℝ) * (t : ℝ)⌋₊ - 1, by have := floor_mul_le_self n t; omega⟩
    dsimp only at hcard; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)] at hcard
    rw [hcard, ← div_eq_inv_mul, abs_sub_le_iff]
    have hlo := Nat.floor_le (mul_nonneg hn_pos.le t.2.1)
    have hhi := Nat.lt_floor_add_one ((n : ℝ) * (t : ℝ))
    constructor <;> rw [sub_le_iff_le_add]
    · linarith [(div_le_iff₀ hn_pos).mpr (show (⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) * (n : ℝ)
        by linarith), show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    · rw [← add_div, le_div_iff₀ hn_pos]; linarith

/-- Almost sure tie-free inversion of the empirical copula:
`empiricalCopula k X ω u = cubeEmpiricalCdf k U ω (empQuantileVec k (U · ω) u)`, where
`U i ω j := cdfUnit (Q j) (X i ω j)`. -/
theorem empiricalCopula_eq_cubeEmpiricalCdf_empQuantile_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (k : ℕ)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ i < k, Measurable (X i))
    {Q : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (Q j)] [∀ j, NullSingletonClass (Q j)]
    (hmap : ∀ i < k, ∀ j : Fin d, P.map (fun ω ↦ X i ω j) = Q j)
    (hpair : ∀ i < k, ∀ l < k, i ≠ l →
      ∀ j : Fin d, IndepFun (fun ω ↦ X i ω j) (fun ω ↦ X l ω j) P) :
    ∀ᵐ ω ∂P, ∀ u : Cube01 d, empiricalCopula k X ω u =
      cubeEmpiricalCdf k (fun i ω j ↦ cdfUnit (Q j) (X i ω j)) ω
        (empQuantileVec k (fun l j ↦ cdfUnit (Q j) (X l ω j)) u) := by
  let U : ℕ → Ω → Cube01 d := fun i ω j ↦ cdfUnit (Q j) (X i ω j)
  filter_upwards [ae_pair_ne_and_cdf_le_iff_le k hX hmap hpair,
    normCoordRank_eq_cdf_ae k hX hmap hpair] with ω hω hrk u
  rw [empiricalCopula_def, show cubeEmpiricalCdf k (fun i ω ↦ normCoordRank k (fun l ↦ X l ω) i)
      ω u = cubeEmpiricalCdf k (fun i _ ↦ normCoordRank k (fun l j ↦ (U l ω j : ℝ)) i) () u from
    by simp only [cubeEmpiricalCdf_def]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
       have heq := hrk i (Finset.mem_range.mp hi); simp only [U, coe_cdfUnit] at *; rw [heq]]
  simpa only [U, cubeEmpiricalCdf_def] using cubeEmpiricalCdf_normCoordRank_eq_empQuantile
    (fun l ↦ U l ω) (fun i hi l hl hil j hEq ↦ ((hω i hi l hl j).1 hil).2 <| by
      simpa only [U, coe_cdfUnit] using congrArg Subtype.val hEq)
    (fun i hi j ↦ by simpa only [U, coe_cdfUnit] using (hω i hi i hi j).2.1) u

/-- Almost sure marginal empirical CDF inversion error bound `≤ 1 / k` (`1 ≤ k`). -/
theorem abs_marginalEmpCdf_empQuantile_sub_le_ae {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k)
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ i < k, Measurable (X i))
    {Q : Fin d → Measure ℝ} [∀ j, IsProbabilityMeasure (Q j)] [∀ j, NullSingletonClass (Q j)]
    (hmap : ∀ i < k, ∀ j : Fin d, P.map (fun ω ↦ X i ω j) = Q j)
    (hpair : ∀ i < k, ∀ l < k, i ≠ l →
      ∀ j : Fin d, IndepFun (fun ω ↦ X i ω j) (fun ω ↦ X l ω j) P) :
    ∀ᵐ ω ∂P, ∀ (j : Fin d) (t : unitInterval),
      |cubeEmpiricalCdf k (fun i ω j' ↦ cdfUnit (Q j') (X i ω j')) ω
          (Function.update 1 j (empQuantile k (fun l j' ↦ cdfUnit (Q j') (X l ω j')) j t)) -
          (t : ℝ)| ≤ 1 / (k : ℝ) := by
  let U : ℕ → Ω → Cube01 d := fun i ω j ↦ cdfUnit (Q j) (X i ω j)
  filter_upwards [ae_pair_ne_and_cdf_le_iff_le k hX hmap hpair] with ω hω j t
  simpa only [U, cubeEmpiricalCdf_def] using abs_marginalEmpCdf_empQuantile_sub_le hk
    (fun l ↦ U l ω) j (fun i hi l hl hil hEq ↦ ((hω i hi l hl j).1 hil).2 <| by
      simpa only [U, coe_cdfUnit] using congrArg Subtype.val hEq)
    (fun i hi ↦ by simpa only [U, coe_cdfUnit] using (hω i hi i hi j).2.1) t

end EmpiricalCopulaDef

/-! ### 3. Continuous Partial Derivatives on `Cube01 d` and MVT Bound -/

section PartialDerivatives

/-- Predicate asserting that `f : Cube01 d → ℝ` has continuous first-order partial derivatives
`D : Fin d → Cube01 d → ℝ` along every coordinate segment in `Cube01 d`. -/
def HasContinuousPartialDerivs {d : ℕ} (f : Cube01 d → ℝ) (D : Fin d → Cube01 d → ℝ) : Prop :=
  ∀ i : Fin d, Continuous (D i) ∧
    ∀ (u : Cube01 d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun s : ℝ ↦ f (Function.update u i (Set.projIcc 0 1 zero_le_one s)))
        (D i (Function.update u i (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) t

theorem hasContinuousPartialDerivs_iff {d : ℕ} (f : Cube01 d → ℝ) (D : Fin d → Cube01 d → ℝ) :
    HasContinuousPartialDerivs f D ↔
      ∀ i : Fin d, Continuous (D i) ∧
        ∀ (u : Cube01 d) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          HasDerivWithinAt (fun s : ℝ ↦ f (Function.update u i (Set.projIcc 0 1 zero_le_one s)))
            (D i (Function.update u i (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) t := by rfl

theorem HasContinuousPartialDerivs.continuous_partial {d : ℕ} {f : Cube01 d → ℝ}
    {D : Fin d → Cube01 d → ℝ} (h : HasContinuousPartialDerivs f D) (i : Fin d) :
    Continuous (D i) := (h i).1

theorem HasContinuousPartialDerivs.hasDerivWithinAt {d : ℕ} {f : Cube01 d → ℝ}
    {D : Fin d → Cube01 d → ℝ} (h : HasContinuousPartialDerivs f D) (i : Fin d)
    (u : Cube01 d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ ↦ f (Function.update u i (Set.projIcc 0 1 zero_le_one s)))
      (D i (Function.update u i (Set.projIcc 0 1 zero_le_one t))) (Set.Icc 0 1) t :=
  (h i).2 u t ht

/-- The independence copula `MultivariateCopula.indep d` has continuous first partial derivatives
`D_i(u) = ∏_{j ≠ i} u_j`. -/
theorem hasContinuousPartialDerivs_indep (d : ℕ) :
    HasContinuousPartialDerivs (fun u : Cube01 d ↦ MultivariateCopula.indep d u)
      (fun i u ↦ ∏ j ∈ Finset.univ.erase i, (u j : ℝ)) := by
  intro i
  refine ⟨continuous_finsetProd _ fun j _ ↦
    continuous_subtype_val.comp (continuous_apply j), fun u t ht ↦ ?_⟩
  let c : ℝ := ∏ j ∈ Finset.univ.erase i, (u j : ℝ)
  have hD : (∏ j ∈ Finset.univ.erase i,
      ((Function.update u i (Set.projIcc 0 1 zero_le_one t) j : unitInterval) : ℝ)) = c :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  dsimp only; rw [hD]
  refine (by simpa only [id_eq, one_mul] using
    ((hasDerivAt_id t).mul_const c).hasDerivWithinAt :
    HasDerivWithinAt (fun s : ℝ ↦ s * c) c (Set.Icc 0 1) t).congr (fun s hs ↦ ?_) ?_
  · rw [MultivariateCopula.indep_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Set.coe_projIcc, min_eq_right hs.2, max_eq_right hs.1]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [MultivariateCopula.indep_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      Function.update_self, Set.coe_projIcc, min_eq_right ht.2, max_eq_right ht.1, hD]

private def coordPathPt {d : ℕ} (u v : Cube01 d) (k : ℕ) : Cube01 d :=
  fun j ↦ if j.1 < k then v j else u j

private lemma coordPathPt_eq_update {d : ℕ} (u v : Cube01 d) (i : Fin d) :
    coordPathPt u v i.1 = Function.update (coordPathPt u v i.1) i (u i) ∧
    coordPathPt u v (i.1 + 1) = Function.update (coordPathPt u v i.1) i (v i) := by
  refine ⟨by ext j; rcases eq_or_ne j i with rfl | hji <;> simp [coordPathPt, *], by
    ext j; rcases eq_or_ne j i with rfl | hji
    · simp [coordPathPt]
    · have hlt : (j.1 < i.1 + 1) ↔ (j.1 < i.1) := by have := Fin.val_ne_of_ne hji; omega
      simp [coordPathPt, hji, hlt]⟩

private lemma dist_update_coordPathPt_le {d : ℕ} (u v : Cube01 d) (i : Fin d)
    {t : ℝ} (ht : t ∈ Set.uIcc (u i : ℝ) (v i : ℝ)) :
    dist (Function.update (coordPathPt u v i.1) i (Set.projIcc 0 1 zero_le_one t)) u ≤
      dist v u := by
  have ht_Icc := Set.uIcc_subset_Icc (u i).2 (v i).2 ht
  rw [dist_pi_le_iff dist_nonneg]; intro j
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self]
    change |(Set.projIcc 0 1 zero_le_one t : ℝ) - (u j : ℝ)| ≤ dist v u
    rw [Set.coe_projIcc, min_eq_right ht_Icc.2, max_eq_right ht_Icc.1]
    have hle : |t - (u j : ℝ)| ≤ |(v j : ℝ) - (u j : ℝ)| := by
      rcases le_total (u j : ℝ) (v j : ℝ) with huv | hvu
      · rw [Set.uIcc_of_le huv] at ht
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr huv)]
        linarith [ht.2]
      · rw [Set.uIcc_of_ge hvu] at ht
        rw [abs_sub_comm t _, abs_sub_comm (v j : ℝ) _,
          abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg (sub_nonneg.mpr hvu)]
        linarith [ht.1]
    exact hle.trans (dist_le_pi_dist v u j)
  · rw [Function.update_of_ne hji]
    by_cases h : j.1 < i.1
    · simpa [coordPathPt, h] using dist_le_pi_dist v u j
    · simp [coordPathPt, h, dist_nonneg]

/-- Coordinate-telescoping mean-value linearization bound with explicit directional derivative
oscillation bounds `ε i`. -/
theorem abs_sub_linear_le_of_hasContinuousPartialDerivs_of_bound {d : ℕ} {f : Cube01 d → ℝ}
    {D : Fin d → Cube01 d → ℝ} (hD : HasContinuousPartialDerivs f D) (u v : Cube01 d)
    {ε : Fin d → ℝ} (hε : ∀ (i : Fin d) (w : Cube01 d), dist w u ≤ dist v u →
      |D i w - D i u| ≤ ε i) :
    |f v - f u - ∑ i : Fin d, D i u * ((v i : ℝ) - u i)| ≤
      ∑ i : Fin d, |(v i : ℝ) - u i| * ε i := by
  have h0 : coordPathPt u v 0 = u := by ext j; simp [coordPathPt]
  have hd : coordPathPt u v d = v := by ext j; simp [coordPathPt, j.2]
  rw [show f v - f u = ∑ k ∈ Finset.range d,
      (f (coordPathPt u v (k + 1)) - f (coordPathPt u v k)) from by
    rw [Finset.sum_range_sub (fun k ↦ f (coordPathPt u v k)), hd, h0],
    ← Fin.sum_univ_eq_sum_range (fun k ↦ f (coordPathPt u v (k + 1)) - f (coordPathPt u v k)),
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  let p := coordPathPt u v i.1
  let φ : ℝ → ℝ := fun s ↦ f (Function.update p i (Set.projIcc 0 1 zero_le_one s)) - D i u * s
  let sSet : Set ℝ := Set.uIcc (u i : ℝ) (v i : ℝ)
  have hs_sub := Set.uIcc_subset_Icc (u i).2 (v i).2
  have hmvt := (convex_uIcc (u i : ℝ) (v i : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((hD.hasDerivWithinAt i p (hs_sub ht)).mono hs_sub).sub
      (by simpa only [mul_one, id_eq] using
        ((hasDerivAt_id t).const_mul (D i u)).hasDerivWithinAt))
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact hε i _ (dist_update_coordPathPt_le u v i ht))
    Set.left_mem_uIcc Set.right_mem_uIcc
  have hpt := coordPathPt_eq_update u v i
  have hφ_diff : φ (v i : ℝ) - φ (u i : ℝ) =
      (f (coordPathPt u v (i.1 + 1)) - f (coordPathPt u v i.1)) - D i u * ((v i : ℝ) - u i) := by
    dsimp only [φ, p]
    rw [Set.projIcc_of_mem zero_le_one (u i).2, Set.projIcc_of_mem zero_le_one (v i).2,
      ← hpt.1, ← hpt.2]; ring
  change |φ (v i : ℝ) - φ (u i : ℝ)| ≤ ε i * |(v i : ℝ) - (u i : ℝ)| at hmvt
  rw [hφ_diff, mul_comm (ε i)] at hmvt; exact hmvt

/-- Coordinate-telescoping MVT bound for functions with continuous partial derivatives on
`Cube01 d`. -/
theorem abs_sub_linear_le_of_hasContinuousPartialDerivs {d : ℕ} {f : Cube01 d → ℝ}
    {D : Fin d → Cube01 d → ℝ} (hD : HasContinuousPartialDerivs f D) (u v : Cube01 d) :
    |f v - f u - ∑ i : Fin d, D i u * ((v i : ℝ) - u i)| ≤
      ∑ i : Fin d, |(v i : ℝ) - u i| *
        sSup {r : ℝ | ∃ w : Cube01 d, dist w u ≤ dist v u ∧ r = |D i w - D i u|} := by
  refine abs_sub_linear_le_of_hasContinuousPartialDerivs_of_bound hD u v fun i w hw ↦ ?_
  let DiC : C(Cube01 d, ℝ) := ⟨D i, hD.continuous_partial i⟩
  refine le_csSup ⟨2 * ‖DiC‖, ?_⟩ ⟨w, hw, rfl⟩
  rintro _ ⟨w', _, rfl⟩
  have hnorm (z) : |D i z| ≤ ‖DiC‖ := by
    change |DiC z| ≤ ‖DiC‖; simpa [Real.norm_eq_abs] using DiC.norm_coe_le_norm z
  linarith [abs_sub (D i w') (D i u), hnorm w', hnorm u]

end PartialDerivatives

/-! ### 4. Limiting Gaussian Copula Projection Operators and Law -/

section LimitProjection

private lemma continuous_finset_sum_univ {d : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin d → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin d, f i x) := by
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih

private lemma abs_sub_sum_proj_le {d : ℕ} (D : Fin d → Cube01 d → ℝ) (hD : ∀ i, Continuous (D i))
    (g : Cube01 d → ℝ) {B : ℝ} (hB : ∀ x, |g x| ≤ B) (u : Cube01 d) :
    |g u - ∑ i : Fin d, D i u * g (Function.update 1 i (u i))| ≤
      (1 + ∑ i : Fin d, ‖(⟨D i, hD i⟩ : C(Cube01 d, ℝ))‖) * B := by
  have hsum : |∑ i : Fin d, D i u * g (Function.update 1 i (u i))| ≤
      (∑ i : Fin d, ‖(⟨D i, hD i⟩ : C(Cube01 d, ℝ))‖) * B :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using
        (⟨D i, hD i⟩ : C(Cube01 d, ℝ)).norm_coe_le_norm u) (hB _) (abs_nonneg _)
        (norm_nonneg _)).trans_eq (Finset.sum_mul _ _ _).symm)
  linarith [abs_sub (g u) (∑ i : Fin d, D i u * g (Function.update 1 i (u i))), hB u, hsum]

/-- Bounded linear projection operator on `C(Cube01 d, ℝ)` associated with first partial
derivatives `D`: `(T_D f)(u) = f(u) - ∑ i, D_i(u) f(1_{-i}, u_i)`. -/
def empCopulaProjOpCont {d : ℕ} (D : Fin d → Cube01 d → ℝ) (hD : ∀ i, Continuous (D i)) :
    C(Cube01 d, ℝ) →L[ℝ] C(Cube01 d, ℝ) :=
  let M : ℝ := ∑ i : Fin d, ‖(⟨D i, hD i⟩ : C(Cube01 d, ℝ))‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun u ↦ f u - ∑ i : Fin d, D i u * f (Function.update 1 i (u i)),
          f.continuous.sub (continuous_finset_sum_univ _ fun i ↦
            (hD i).mul (f.continuous.comp (continuous_pi fun j ↦ by
              rcases eq_or_ne j i with rfl | hji
              · simpa using continuous_apply j
              · simpa [hji] using continuous_const)))⟩
      map_add' := fun f g ↦ by
        ext u; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Finset.sum_add_distrib,
          mul_add]; ring
      map_smul' := fun c f ↦ by
        ext u; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]; simp_rw [mul_left_comm (D _ u) c]; rw [← Finset.mul_sum, ← mul_sub] }
    (1 + M) (fun f ↦ (ContinuousMap.norm_le _ (by positivity)).mpr fun u ↦ by
      rw [Real.norm_eq_abs]; exact abs_sub_sum_proj_le D hD f
        (fun x ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x) u)

@[simp, grind =]
theorem empCopulaProjOpCont_apply {d : ℕ} (D : Fin d → Cube01 d → ℝ)
    (hD : ∀ i, Continuous (D i)) (f : C(Cube01 d, ℝ)) (u : Cube01 d) :
    empCopulaProjOpCont D hD f u =
      f u - ∑ i : Fin d, D i u * f (Function.update 1 i (u i)) := by rfl

/-- Bounded linear projection operator on `lp (fun _ : Cube01 d ↦ ℝ) ⊤` extending
`empCopulaProjOpCont`. -/
def empCopulaProjOpLInf {d : ℕ} (D : Fin d → Cube01 d → ℝ) (hD : ∀ i, Continuous (D i)) :
    lp (fun _ : Cube01 d ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : Cube01 d ↦ ℝ) ⊤ :=
  let M : ℝ := ∑ i : Fin d, ‖(⟨D i, hD i⟩ : C(Cube01 d, ℝ))‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun u ↦ g u - ∑ i : Fin d, D i u * g (Function.update 1 i (u i)),
          memℓp_infty ⟨(1 + M) * ‖g‖, fun _ ⟨u, hu⟩ ↦ by
            rw [← hu]; dsimp only; rw [Real.norm_eq_abs]
            exact abs_sub_sum_proj_le D hD g (fun x ↦ by
              simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g x) u⟩⟩
      map_add' := fun g₁ g₂ ↦ by
        ext u; simp only [lp.coeFn_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]; ring
      map_smul' := fun c g ↦ by
        ext u; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (D _ u) c]; rw [← Finset.mul_sum, ← mul_sub] }
    (1 + M) (fun g ↦ lp.norm_le_of_forall_le (by positivity) fun u ↦ by
      rw [Real.norm_eq_abs]; exact abs_sub_sum_proj_le D hD g (fun x ↦ by
        simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g x) u)

@[simp, grind =]
theorem empCopulaProjOpLInf_apply {d : ℕ} (D : Fin d → Cube01 d → ℝ)
    (hD : ∀ i, Continuous (D i)) (g : lp (fun _ : Cube01 d ↦ ℝ) ⊤) (u : Cube01 d) :
    empCopulaProjOpLInf D hD g u =
      g u - ∑ i : Fin d, D i u * g (Function.update 1 i (u i)) := by rfl

theorem empCopulaProjOpLInf_cubeContinuousToLInf {d : ℕ} (D : Fin d → Cube01 d → ℝ)
    (hD : ∀ i, Continuous (D i)) (f : C(Cube01 d, ℝ)) :
    empCopulaProjOpLInf D hD (cubeContinuousToLInf d f) =
      cubeContinuousToLInf d (empCopulaProjOpCont D hD f) := by
  ext u; simp [empCopulaProjOpLInf_apply, empCopulaProjOpCont_apply, cubeContinuousToLInf_apply]

theorem cubeCdf_unitProbMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d) (u : Cube01 d) :
    cubeCdf (C.unitProbMeasure : Measure (Cube01 d)) u = C u := by
  rw [cubeCdf_def, cubeQuadrant_def]; exact C.unitProbMeasure_measureReal_forall_le u

theorem continuous_cubeCdf_unitProbMeasure {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    Continuous (cubeCdf (C.unitProbMeasure : Measure (Cube01 d))) := by
  rw [show cubeCdf (C.unitProbMeasure : Measure (Cube01 d)) = C from
    funext (cubeCdf_unitProbMeasure C)]; exact C.continuous

/-- Limiting Gaussian copula process law $\mathbb{G}_C$ on `C(Cube01 d, ℝ)`, defined as the
pushforward of the `C`-pinned Gaussian bridge law under `empCopulaProjOpCont D`. -/
def empCopulaLimitLaw {d : ℕ} [NeZero d] (C : MultivariateCopula d) (D : Fin d → Cube01 d → ℝ)
    (hD : HasContinuousPartialDerivs C D) : ProbabilityMeasure C(Cube01 d, ℝ) :=
  (pinnedBridgeLaw (C.unitProbMeasure : Measure (Cube01 d))
    (continuous_cubeCdf_unitProbMeasure C)).map
      (empCopulaProjOpCont D fun i ↦ hD.continuous_partial i)

theorem empCopulaLimitLaw_def {d : ℕ} [NeZero d] (C : MultivariateCopula d)
    (D : Fin d → Cube01 d → ℝ) (hD : HasContinuousPartialDerivs C D) :
    empCopulaLimitLaw C D hD =
      (pinnedBridgeLaw (C.unitProbMeasure : Measure (Cube01 d))
        (continuous_cubeCdf_unitProbMeasure C)).map
          (empCopulaProjOpCont D fun i ↦ hD.continuous_partial i) := by rfl

/-- Continuous mapping principle for Hoffmann–Jørgensen weak convergence in `ℓ^∞(Cube01 d)` along
a compatible pair of continuous maps on `ℓ^∞` and `C(Cube01 d, ℝ)`. -/
theorem TendstoWeaklyLInf.continuous_map_comp {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {G : (n : ℕ) → Ω n → lp (fun _ : Cube01 d ↦ ℝ) ⊤}
    {P : (n : ℕ) → Measure (Ω n)}
    {W : ProbabilityMeasure C(Cube01 d, ℝ)} (hG : TendstoWeaklyLInf G P W)
    {ΦL : lp (fun _ : Cube01 d ↦ ℝ) ⊤ → lp (fun _ : Cube01 d ↦ ℝ) ⊤} (hΦL : Continuous ΦL)
    {ΦC : C(Cube01 d, ℝ) → C(Cube01 d, ℝ)} (hΦC : Continuous ΦC)
    (hcomm : ∀ f : C(Cube01 d, ℝ),
      ΦL (cubeContinuousToLInf d f) = cubeContinuousToLInf d (ΦC f)) :
    TendstoWeaklyLInf (fun n ω ↦ ΦL (G n ω)) P (W.map ΦC) := by
  rw [tendstoWeaklyLInf_def] at hG ⊢; intro F
  let F' : lp (fun _ : Cube01 d ↦ ℝ) ⊤ →ᵇ ℝ := F.compContinuous ⟨ΦL, hΦL⟩
  have hint :
      (∫ f : C(Cube01 d, ℝ), F' (cubeContinuousToLInf d f) ∂(W : Measure C(Cube01 d, ℝ))) =
        ∫ g : C(Cube01 d, ℝ), F (cubeContinuousToLInf d g)
          ∂((W.map ΦC : ProbabilityMeasure C(Cube01 d, ℝ)) : Measure C(Cube01 d, ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map,
      show (fun g ↦ F (cubeContinuousToLInf d g)) = F ∘ cubeContinuousToLInf d from rfl,
      integral_map hΦC.aemeasurable
        (F.continuous.comp (continuous_cubeContinuousToLInf d)).measurable.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun f ↦ by
      change F (ΦL (cubeContinuousToLInf d f)) = F (cubeContinuousToLInf d (ΦC f)); rw [hcomm f])
  simpa only [F', BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ← hint]
    using hG F'

end LimitProjection

/-! ### 5. Empirical Copula Process, PIT Pushforward, and Vervaat's Lemma -/

section EmpiricalCopulaWeakConvergence

/-- Empirical copula process `√k * (C_k(ω, u) - C(u))` on `Cube01 d`. -/
def empiricalCopulaProcess (k : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (C : MultivariateCopula d) (ω : Ω) (u : Cube01 d) : ℝ :=
  √(k : ℝ) * (empiricalCopula k X ω u - C u)

theorem empiricalCopulaProcess_def (k : ℕ) {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (C : MultivariateCopula d) (ω : Ω) (u : Cube01 d) :
    empiricalCopulaProcess k X C ω u = √(k : ℝ) * (empiricalCopula k X ω u - C u) := by rfl

@[simp, grind =]
theorem empiricalCopulaProcess_zero {d : ℕ} {Ω : Type*} (X : ℕ → Ω → (Fin d → ℝ))
    (C : MultivariateCopula d) (ω : Ω) (u : Cube01 d) :
    empiricalCopulaProcess 0 X C ω u = 0 := by simp [empiricalCopulaProcess_def]

theorem abs_empiricalCopulaProcess_le (k : ℕ) {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℕ → Ω → (Fin d → ℝ)) (C : MultivariateCopula d) (ω : Ω) (u : Cube01 d) :
    |empiricalCopulaProcess k X C ω u| ≤ √(k : ℝ) := by
  rw [empiricalCopulaProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : |empiricalCopula k X ω u - C u| ≤ 1 := abs_le.mpr
    ⟨by linarith [empiricalCopula_nonneg k X ω u, C.le_one u],
     by linarith [empiricalCopula_le_one k X ω u, C.nonneg u]⟩
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1

private lemma abs_cubeEmpiricalProcess_le (k : ℕ) {d : ℕ} {Ω : Type*}
    (Y : ℕ → Ω → Cube01 d) {J : Cube01 d → ℝ} (hJ0 : ∀ x, 0 ≤ J x) (hJ1 : ∀ x, J x ≤ 1)
    (ω : Ω) (x : Cube01 d) : |cubeEmpiricalProcess k Y J ω x| ≤ √(k : ℝ) := by
  rw [cubeEmpiricalProcess_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (abs_le.mpr
    ⟨by linarith [cubeEmpiricalCdf_nonneg k Y ω x, hJ1 x],
     by linarith [cubeEmpiricalCdf_le_one k Y ω x, hJ0 x]⟩)

/-- `ℓ^∞(Cube01 d, ℝ)`-valued empirical copula process `√k * (C_k(ω, ·) - C)`. -/
def empiricalCopulaProcessLInf (k : ℕ) {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℕ → Ω → (Fin d → ℝ)) (C : MultivariateCopula d) (ω : Ω) :
    lp (fun _ : Cube01 d ↦ ℝ) ⊤ :=
  cubeBoundedFunToLInf (empiricalCopulaProcess k X C ω) (abs_empiricalCopulaProcess_le k X C ω)

@[simp, grind =]
theorem empiricalCopulaProcessLInf_apply (k : ℕ) {d : ℕ} [NeZero d] {Ω : Type*}
    (X : ℕ → Ω → (Fin d → ℝ)) (C : MultivariateCopula d) (ω : Ω) (u : Cube01 d) :
    empiricalCopulaProcessLInf k X C ω u = empiricalCopulaProcess k X C ω u :=
  cubeBoundedFunToLInf_apply _ _ u

private lemma measurable_cdfUnit (μ : Measure ℝ) : Measurable (cdfUnit μ) := by
  rw [show cdfUnit μ = fun x ↦ Set.projIcc 0 1 zero_le_one (cdf μ x) from
    funext fun x ↦ (projIcc_cdf μ x).symm]
  exact continuous_projIcc.measurable.comp (monotone_cdf μ).measurable

/-- Pushing forward a continuous-marginal probability measure `π` on `Fin d → ℝ` by the
coordinatewise probability integral transform `x ↦ (cdfUnit (π_j) (x_j))_j` yields the unit-cube
copula measure `(multivariateSklarCopula π).unitProbMeasure`. -/
theorem map_cdfUnit_eq_unitProbMeasure {d : ℕ} [NeZero d] (π : Measure (Fin d → ℝ))
    [IsProbabilityMeasure π] [∀ j : Fin d, NullSingletonClass (π.map (fun x ↦ x j))] :
    π.map (fun x j ↦ cdfUnit (π.map (fun y ↦ y j)) (x j)) =
      ((multivariateSklarCopula π).unitProbMeasure : Measure (Cube01 d)) := by
  let Q : Fin d → Measure ℝ := fun j ↦ π.map (fun y ↦ y j)
  let T : (Fin d → ℝ) → Cube01 d := fun x j ↦ cdfUnit (Q j) (x j)
  let ι : Cube01 d → (Fin d → ℝ) := fun u j ↦ (u j : ℝ)
  have hT : Measurable T := measurable_pi_iff.mpr fun j ↦
    (measurable_cdfUnit (Q j)).comp (measurable_pi_apply j)
  have hι_cont : Continuous ι :=
    continuous_pi fun j ↦ continuous_subtype_val.comp (continuous_apply j)
  refine (hι_cont.isClosedEmbedding fun _ _ h ↦
    funext fun j ↦ Subtype.ext (congrFun h j)).measurableEmbedding.map_injective ?_
  rw [Measure.map_map hι_cont.measurable hT, ← MultivariateCopula.measure_def]
  have hpm : IsProbabilityMeasure (π.map (ι ∘ T)) :=
    (Measure.isProbabilityMeasure_map_iff (hι_cont.measurable.comp hT).aemeasurable).mpr
      inferInstance
  refine MultivariateCopula.eq_measure_iff_forall_Iic.mpr fun x ↦ ?_
  let u : Cube01 d := fun j ↦ Set.projIcc 0 1 zero_le_one (x j)
  have hae : ∀ᵐ y ∂π, ∀ j : Fin d, cdf (Q j) (y j) ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun j ↦ (ae_map_iff (measurable_pi_apply j).aemeasurable
      (measurableSet_Ioo.preimage (monotone_cdf (Q j)).measurable)).mp (ae_mem_Ioo_cdf (Q j))
  have hset : (ι ∘ T) ⁻¹' Set.Iic x =ᵐ[π]
      {y : Fin d → ℝ | ∀ j, cdfUnit (Q j) (y j) ≤ u j} := by
    refine hae.mono fun y hy ↦ forall_congr' fun j ↦ ?_
    change (cdfUnit (Q j) (y j) : ℝ) ≤ x j ↔
      cdfUnit (Q j) (y j) ≤ Set.projIcc 0 1 zero_le_one (x j)
    rw [coe_cdfUnit]
    rcases lt_or_ge (x j) 0 with hxj0 | hxj0
    · rw [Set.projIcc_of_le_left zero_le_one hxj0.le, ← Subtype.coe_le_coe, coe_cdfUnit]
      exact iff_of_false (not_le.mpr (hxj0.trans (hy j).1)) (not_le.mpr (hy j).1)
    · rcases le_or_gt (x j) 1 with hxj1 | hxj1
      · rw [← Subtype.coe_le_coe, coe_cdfUnit, Set.coe_projIcc, min_eq_right hxj1,
          max_eq_right hxj0]
      · rw [Set.projIcc_of_right_le zero_le_one hxj1.le]
        exact iff_of_true ((hy j).2.le.trans hxj1.le) unitInterval.le_one'
  rw [measureReal_def, Measure.map_apply (hι_cont.measurable.comp hT) measurableSet_Iic,
    ← measureReal_def, measureReal_congr hset]
  exact (multivariateSklarCopula_apply π u).symm

private def ratOneUnitSet : Set unitInterval :=
  {t | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) ∪ {(1 : ℝ)}}

private lemma countable_ratOneUnitSet : ratOneUnitSet.Countable :=
  ((Set.countable_range _).union (Set.countable_singleton _)).preimage Subtype.coe_injective

private lemma exists_antitone_ratOneUnitSet_tendsto (t : unitInterval) :
    ∃ s : ℕ → unitInterval, (∀ m, s m ∈ ratOneUnitSet) ∧ (∀ m, t ≤ s m) ∧ Antitone s ∧
      Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (t : ℝ)) := by
  rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
  · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ ↦ unitInterval.le_one',
      fun _ _ _ ↦ le_rfl, by simp [ht1]⟩
  · choose q₀ hgt hlt using fun m : ℕ ↦ exists_rat_btwn (lt_min ht1
      (lt_add_of_pos_right (t : ℝ) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))))
    let sℚ (m : ℕ) : ℚ :=
      Finset.inf' (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
    have hb (m : ℕ) : (t : ℝ) ≤ sℚ m ∧ (sℚ m : ℝ) ≤ 1 := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf'
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩ q₀
      change sℚ m = q₀ j at hj
      exact ⟨hj ▸ (hgt j).le, hj ▸ (hlt j).le.trans (min_le_left _ _)⟩
    exact ⟨fun m ↦ ⟨sℚ m, t.2.1.trans (hb m).1, (hb m).2⟩, fun m ↦ Or.inl ⟨sℚ m, rfl⟩,
      fun m ↦ (hb m).1, fun _ _ h ↦ Rat.cast_le.mpr
        (Finset.inf'_mono q₀ (Finset.range_mono (Nat.succ_le_succ h)) _),
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using
        ((tendsto_const_nhds (x := (t : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat))
        (Eventually.of_forall fun m ↦ (hb m).1) (Eventually.of_forall fun m ↦ (Rat.cast_le.mpr
          (Finset.inf'_le q₀ (Finset.mem_range.mpr (Nat.lt_succ_self m)))).trans
          ((hlt m).le.trans (min_le_right _ _)))⟩

private def ratOneCubeSet (d : ℕ) : Set (Cube01 d) := {x | ∀ j : Fin d, x j ∈ ratOneUnitSet}

private lemma countable_ratOneCubeSet (d : ℕ) : (ratOneCubeSet d).Countable := by
  rw [show ratOneCubeSet d = Set.univ.pi (fun _ : Fin d ↦ ratOneUnitSet) by
    ext x; simp [ratOneCubeSet]]
  exact Set.countable_univ_pi fun _ ↦ countable_ratOneUnitSet

private lemma exists_antitone_ratOneCubeSet_tendsto {d : ℕ} (u : Cube01 d) :
    ∃ q : ℕ → Cube01 d, (∀ m, q m ∈ ratOneCubeSet d) ∧ (∀ m, u ≤ q m) ∧ Antitone q ∧
      ∀ j : Fin d, Tendsto (fun m ↦ (q m j : ℝ)) atTop (𝓝 (u j : ℝ)) := by
  choose s hm hg ha ht using fun j ↦ exists_antitone_ratOneUnitSet_tendsto (u j)
  exact ⟨fun m j ↦ s j m, fun m j ↦ hm j m, fun m j ↦ hg j m, fun _ _ h j ↦ ha j h, ht⟩

private lemma update_one_antitone_tendsto {d : ℕ} (j : Fin d) {s : ℕ → unitInterval}
    {t : unitInterval} (hs_ge : ∀ m, t ≤ s m) (hs_anti : Antitone s)
    (hs_tend : Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (t : ℝ))) :
    (∀ m, Function.update (1 : Cube01 d) j t ≤ Function.update (1 : Cube01 d) j (s m)) ∧
    Antitone (fun m ↦ Function.update (1 : Cube01 d) j (s m)) ∧
    ∀ j', Tendsto (fun m ↦ (Function.update (1 : Cube01 d) j (s m) j' : ℝ)) atTop
      (𝓝 ((Function.update (1 : Cube01 d) j t j' : unitInterval) : ℝ)) :=
  ⟨fun m j' ↦ by rcases eq_or_ne j' j with rfl | h <;> simp [hs_ge m, *],
   fun _ _ h j' ↦ by rcases eq_or_ne j' j with rfl | h' <;> simp [hs_anti h, *],
   fun j' ↦ by rcases eq_or_ne j' j with rfl | h; exacts [by simpa using hs_tend, by simp [h]]⟩

private lemma cubeQuadrant_iInter_eq {d : ℕ} {q : ℕ → Cube01 d} {u : Cube01 d}
    (hq_ge : ∀ m, u ≤ q m)
    (hq_tend : ∀ j : Fin d, Tendsto (fun m ↦ (q m j : ℝ)) atTop (𝓝 (u j : ℝ))) :
    (⋂ m : ℕ, cubeQuadrant (q m)) = cubeQuadrant u := by
  ext z; simp only [Set.mem_iInter, mem_cubeQuadrant]
  exact ⟨fun hz j ↦ Subtype.coe_le_coe.mp (le_of_tendsto_of_tendsto'
      (tendsto_const_nhds (x := (z j : ℝ))) (hq_tend j) fun m ↦ Subtype.coe_le_coe.mpr (hz m j)),
    fun hz m j ↦ (hz j).trans (hq_ge m j)⟩

private lemma tendsto_cubeEmpiricalCdf_of_antitone {d : ℕ} (k : ℕ) (Y : ℕ → Cube01 d)
    {q : ℕ → Cube01 d} {u : Cube01 d} (hq_ge : ∀ m, u ≤ q m) (hq_anti : Antitone q)
    (hq_tend : ∀ j : Fin d, Tendsto (fun m ↦ (q m j : ℝ)) atTop (𝓝 (u j : ℝ))) :
    Tendsto (fun m ↦ cubeEmpiricalCdf k (fun i _ ↦ Y i) () (q m)) atTop
      (𝓝 (cubeEmpiricalCdf k (fun i _ ↦ Y i) () u)) := by
  have hInter := cubeQuadrant_iInter_eq hq_ge hq_tend
  have hind (i : ℕ) : Tendsto (fun m ↦ cubeQuadrantIndicator (q m) (Y i)) atTop
      (𝓝 (cubeQuadrantIndicator u (Y i))) := by
    by_cases hz : Y i ∈ cubeQuadrant u
    · exact tendsto_const_nhds.congr fun m ↦ by simp [hz, cubeQuadrant_mono (hq_ge m) hz]
    · obtain ⟨M, hM⟩ := by
        have := hInter.symm ▸ hz; simpa only [Set.mem_iInter, not_forall] using this
      exact tendsto_const_nhds.congr' ((eventually_ge_atTop M).mono fun m hm ↦ by
        simp [hz, show Y i ∉ cubeQuadrant (q m) from
          fun hm' ↦ hM (cubeQuadrant_mono (hq_anti hm) hm')])
  have hsum : ∀ j, Tendsto (fun m ↦ ∑ i ∈ Finset.range j, cubeQuadrantIndicator (q m) (Y i))
      atTop (𝓝 (∑ i ∈ Finset.range j, cubeQuadrantIndicator u (Y i))) :=
    Nat.rec tendsto_const_nhds fun i ih ↦ by simpa [Finset.sum_range_succ] using ih.add (hind i)
  simp_rw [cubeEmpiricalCdf_def]; exact tendsto_const_nhds.mul (hsum k)

private lemma tendsto_cubeCdf_of_antitone {d : ℕ} (ν : Measure (Cube01 d)) [IsFiniteMeasure ν]
    {q : ℕ → Cube01 d} {u : Cube01 d} (hq_ge : ∀ m, u ≤ q m) (hq_anti : Antitone q)
    (hq_tend : ∀ j : Fin d, Tendsto (fun m ↦ (q m j : ℝ)) atTop (𝓝 (u j : ℝ))) :
    Tendsto (fun m ↦ cubeCdf ν (q m)) atTop (𝓝 (cubeCdf ν u)) := by
  have ht := tendsto_measure_iInter_atTop
    (fun m ↦ (measurableSet_cubeQuadrant (q m)).nullMeasurableSet)
    (fun _ _ h ↦ cubeQuadrant_mono (hq_anti h)) ⟨0, measure_ne_top ν _⟩
  rw [cubeQuadrant_iInter_eq hq_ge hq_tend] at ht
  simpa only [Function.comp_def, ← measureReal_def, ← cubeCdf_def] using
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp ht

private lemma tendsto_empQuantile_of_antitone {k d : ℕ} (U : ℕ → Cube01 d) (j : Fin d)
    {s : ℕ → unitInterval} {t : unitInterval} (hs_ge : ∀ m, t ≤ s m)
    (hs_tend : Tendsto (fun m ↦ (s m : ℝ)) atTop (𝓝 (t : ℝ))) :
    Tendsto (fun m ↦ (empQuantile k U j (s m) : ℝ)) atTop (𝓝 (empQuantile k U j t : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [empQuantile_def]
  · let n₀ : ℕ := ⌊(k : ℝ) * (t : ℝ)⌋₊
    have hev : ∀ᶠ m in atTop, (k : ℝ) * (s m : ℝ) < (n₀ : ℝ) + 1 :=
      (tendsto_const_nhds.mul hs_tend).eventually (gt_mem_nhds (Nat.lt_floor_add_one _))
    refine tendsto_const_nhds.congr' (hev.mono fun m hm ↦ ?_)
    have hfl : ⌊(k : ℝ) * (s m : ℝ)⌋₊ = n₀ := (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg k)
      (s m).2.1)).mpr ⟨(Nat.floor_le (mul_nonneg (Nat.cast_nonneg k) t.2.1)).trans
        (mul_le_mul_of_nonneg_left (hs_ge m) (Nat.cast_nonneg k)), hm⟩
    simp only [empQuantile_def, hfl]; rfl

private lemma measurable_normCoordRank {k d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → (Fin d → ℝ)} (hX : ∀ i < k, Measurable (X i)) {i : ℕ} (hi : i < k) :
    Measurable (fun ω ↦ normCoordRank k (fun l ↦ X l ω) i) := by
  classical
  refine measurable_pi_iff.mpr fun j ↦ continuous_projIcc.measurable.comp
    ((measurable_from_top.comp ?_).div_const _)
  simp_rw [coordRank_def]
  refine Finset.measurable_sum _ fun l hl ↦ ?_
  rw [show (fun ω ↦ (Set.Iic (X i ω j)).indicator (fun _ ↦ (1 : ℕ)) (X l ω j)) =
      fun ω ↦ if X l ω j ≤ X i ω j then 1 else 0 from by
    ext ω; by_cases h : X l ω j ≤ X i ω j <;> simp [h]]
  exact measurable_const.ite (measurableSet_le ((measurable_pi_apply j).comp
    (hX l (Finset.mem_range.mp hl))) ((measurable_pi_apply j).comp (hX i hi))) measurable_const

private lemma measurable_empQuantile {k d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {U : ℕ → Ω → Cube01 d} (hU : ∀ i < k, Measurable (U i)) (j : Fin d) (t : unitInterval) :
    Measurable (fun ω ↦ (empQuantile k (fun l ↦ U l ω) j t : ℝ)) := by
  rw [funext fun ω ↦ congrArg Subtype.val (empQuantile_def k (fun l ↦ U l ω) j t)]
  by_cases hk : ⌊(k : ℝ) * (t : ℝ)⌋₊ = 0
  · simp [hk]
  · simp only [hk, ↓reduceDIte]
    exact continuous_subtype_val.measurable.comp ((TauCeti.measurable_orderStatistic _).comp
      (measurable_pi_iff.mpr fun l ↦ (measurable_pi_apply j).comp (hU l.1 l.2)))

private lemma lp_norm_eq_sSup_abs {d : ℕ} (g : lp (fun _ : Cube01 d ↦ ℝ) ⊤) :
    ‖g‖ = sSup (Set.range fun u : Cube01 d ↦ |g u|) := by
  have hbdd : BddAbove (Set.range fun u : Cube01 d ↦ |g u|) := ⟨‖g‖, by
    rintro _ ⟨u, rfl⟩
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g u⟩
  exact le_antisymm (lp.norm_le_of_forall_le (le_csSup_of_le hbdd ⟨1, rfl⟩ (abs_nonneg _))
    fun u ↦ by rw [Real.norm_eq_abs]; exact le_csSup hbdd ⟨u, rfl⟩)
    (csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ hu ▸ (by
      simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero g u))

private lemma measurable_sSup_countable {ι Ω : Type*} [MeasurableSpace Ω] [Countable ι]
    [Nonempty ι] {f : ι → Ω → ℝ} (hm : ∀ i, Measurable (f i))
    (hb : ∀ ω, BddAbove (Set.range fun i ↦ f i ω)) (hnn : ∀ i ω, 0 ≤ f i ω) :
    Measurable (fun ω ↦ sSup (Set.range fun i ↦ f i ω)) := by
  rw [show (fun ω ↦ sSup (Set.range fun i ↦ f i ω)) =
      fun ω ↦ (⨆ i : ι, ENNReal.ofReal (f i ω)).toReal from by
    ext ω
    have htop : (⨆ i : ι, ENNReal.ofReal (f i ω)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (le_csSup (hb ω) ⟨i, rfl⟩))
    have hen :
        ENNReal.ofReal (sSup (Set.range fun i ↦ f i ω)) = ⨆ i : ι, ENNReal.ofReal (f i ω) :=
      le_antisymm ((ENNReal.ofReal_le_iff_le_toReal htop).mpr <| csSup_le (Set.range_nonempty _)
        fun _ ⟨i, hi⟩ ↦ hi ▸ (ENNReal.ofReal_le_iff_le_toReal htop).mp
          (le_iSup (fun j ↦ ENNReal.ofReal (f j ω)) i))
        (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal (le_csSup (hb ω) ⟨i, rfl⟩))
    rw [← hen, ENNReal.toReal_ofReal
      (le_csSup_of_le (hb ω) ⟨Classical.arbitrary ι, rfl⟩ (hnn _ ω))]]
  exact ENNReal.measurable_toReal.comp
    (Measurable.iSup fun i ↦ ENNReal.measurable_ofReal.comp (hm i))

private lemma sSup_range_eq_sSup_ratOneCube {d : ℕ} {f : Cube01 d → ℝ}
    (hb : BddAbove (Set.range f))
    (hrc : ∀ u (q : ℕ → Cube01 d), (∀ m, u ≤ q m) → Antitone q →
      (∀ j, Tendsto (fun m ↦ (q m j : ℝ)) atTop (𝓝 (u j : ℝ))) →
      Tendsto (fun m ↦ f (q m)) atTop (𝓝 (f u))) :
    sSup (Set.range f) = sSup (Set.range fun q : ratOneCubeSet d ↦ f q.1) := by
  have hbddS : BddAbove (Set.range fun q : ratOneCubeSet d ↦ f q.1) :=
    hb.mono (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, rfl⟩)
  refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ ?_)
    (csSup_le ⟨_, ⟨⟨1, fun _ ↦ Or.inr rfl⟩, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ le_csSup hb ⟨q.1, rfl⟩)
  obtain ⟨q, hq_mem, hq_ge, hq_anti, hq_tend⟩ := exists_antitone_ratOneCubeSet_tendsto u
  exact hu ▸ le_of_tendsto (hrc u q hq_ge hq_anti hq_tend)
    (Eventually.of_forall fun m ↦ le_csSup hbddS ⟨⟨q m, hq_mem m⟩, rfl⟩)

private lemma nullSingletonClass_map_eval_of_uniform_marginals {d : ℕ} (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ]
    (hunif : ∀ (j : Fin d) (t : unitInterval), cubeMarginalCdf μ j t = (t : ℝ)) (j : Fin d) :
    NullSingletonClass (μ.map (fun z : Cube01 d ↦ (z j : ℝ))) := by
  constructor; intro c
  have hm : Measurable (fun z : Cube01 d ↦ (z j : ℝ)) :=
    continuous_subtype_val.measurable.comp (measurable_pi_apply j)
  rw [Measure.map_apply hm (measurableSet_singleton c)]
  by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
  · rw [← measureReal_eq_zero_iff (measure_ne_top μ _)]
    rcases eq_or_lt_of_le hc.1 with rfl | hc_pos
    · have h0 : μ.real {z : Cube01 d | z j ≤ 0} = 0 := by
        rw [← cubeMarginalCdf_eq_measureReal, hunif j 0, Set.Icc.coe_zero]
      exact le_antisymm ((measureReal_mono (show (fun z : Cube01 d ↦ (z j : ℝ)) ⁻¹' {0} ⊆
          {z : Cube01 d | z j ≤ 0} from fun z (hz : (z j : ℝ) = 0) ↦ Subtype.coe_le_coe.mp hz.le)
        (measure_ne_top μ _)).trans_eq h0) measureReal_nonneg
    · refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat fun m ↦ ?_) measureReal_nonneg
      let a : unitInterval := Set.projIcc 0 1 zero_le_one (c - 1 / ((m : ℝ) + 1))
      have ha_lt : (a : ℝ) < c := by
        dsimp only [a]; rw [Set.coe_projIcc]
        exact max_lt hc_pos ((min_le_right _ _).trans_lt (sub_lt_self c (by positivity)))
      have hle1 := (measureReal_mono (show (fun z : Cube01 d ↦ (z j : ℝ)) ⁻¹' {c} ⊆
          {z : Cube01 d | a < z j ∧ z j ≤ (⟨c, hc⟩ : unitInterval)} from
          fun z (hz : (z j : ℝ) = c) ↦ ⟨Subtype.coe_lt_coe.mp (hz ▸ ha_lt),
            Subtype.coe_le_coe.mp hz.le⟩) (measure_ne_top μ _)).trans
        ((hasLipschitzCubeMarginals_of_uniform_marginals hunif) j (b := ⟨c, hc⟩)
          (Subtype.coe_le_coe.mp ha_lt.le))
      have ha_ge : c - 1 / ((m : ℝ) + 1) ≤ (a : ℝ) := by
        dsimp only [a]; rw [Set.coe_projIcc, min_eq_right (by
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith [hc.2])]
        exact le_max_right _ _
      exact hle1.trans (by change c - (a : ℝ) ≤ _; linarith)
  · rw [show (fun z : Cube01 d ↦ (z j : ℝ)) ⁻¹' {c} = ∅ from by
      ext z; exact ⟨fun hz ↦ hc ((Set.mem_preimage.mp hz : (z j : ℝ) = c) ▸ (z j).2),
        False.elim⟩, measure_empty]

private lemma ae_tie_free_uniform_cube {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (k : ℕ) {U : ℕ → Ω → Cube01 d}
    (hU : ∀ i < k, Measurable (U i)) (hindep : iIndepFun ((Finset.range k).restrict U) P)
    {μ : Measure (Cube01 d)} [IsProbabilityMeasure μ] (hmap : ∀ i < k, P.map (U i) = μ)
    (hunif : ∀ (j : Fin d) (t : unitInterval), cubeMarginalCdf μ j t = (t : ℝ)) :
    ∀ᵐ ω ∂P, ∀ i < k, ∀ l < k, ∀ j : Fin d,
      (i ≠ l → U i ω j ≠ U l ω j) ∧ (U i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hns := nullSingletonClass_map_eval_of_uniform_marginals μ hunif
  have hg (j : Fin d) : Measurable (fun z : Cube01 d ↦ (z j : ℝ)) :=
    continuous_subtype_val.measurable.comp (continuous_apply j).measurable
  have hmap' (i : ℕ) (hi : i < k) (j : Fin d) :
      P.map (fun ω ↦ (U i ω j : ℝ)) = μ.map (fun z : Cube01 d ↦ (z j : ℝ)) := by
    rw [show (fun ω ↦ (U i ω j : ℝ)) = (fun z ↦ (z j : ℝ)) ∘ U i from rfl,
      ← Measure.map_map (hg j) (hU i hi), hmap i hi]
  have hae_ne : ∀ᵐ ω ∂P, ∀ (i l : Fin k) (j : Fin d), i.1 ≠ l.1 → U i.1 ω j ≠ U l.1 ω j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun l ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hil : i.1 ≠ l.1
      · have hmi : Measurable (fun ω ↦ (U i.1 ω j : ℝ)) := (hg j).comp (hU i.1 i.2)
        have hml : Measurable (fun ω ↦ (U l.1 ω j : ℝ)) := (hg j).comp (hU l.1 l.2)
        have hprod : P.map (fun ω ↦ ((U i.1 ω j : ℝ), (U l.1 ω j : ℝ))) =
            (μ.map fun z ↦ (z j : ℝ)).prod (μ.map fun z ↦ (z j : ℝ)) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map hmi.aemeasurable hml.aemeasurable).mp
            ((hindep.indepFun (show (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range k) ≠
              ⟨l.1, Finset.mem_range.mpr l.2⟩ from
                fun h ↦ hil (congrArg Subtype.val h))).comp (hg j) (hg j)),
            hmap' i.1 i.2 j, hmap' l.1 l.2 j]
        have hS : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hnull : P {ω | ¬ U i.1 ω j ≠ U l.1 ω j} = 0 := by
          rw [show {ω | ¬ U i.1 ω j ≠ U l.1 ω j} =
            (fun ω ↦ ((U i.1 ω j : ℝ), (U l.1 ω j : ℝ))) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by
              ext ω; simp [Subtype.ext_iff],
            ← Measure.map_apply (hmi.prodMk hml) hS, hprod,
            measure_prod_eq_zero_of_nullSingleton (μ.map fun z : Cube01 d ↦ (z j : ℝ))]
        exact (ae_iff.mpr hnull).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ (hil h).elim
  have hae_Ioo : ∀ᵐ ω ∂P, ∀ (i : Fin k) (j : Fin d), (U i.1 ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      have h01 (c : ℝ) : ∀ᵐ ω ∂P, (U i.1 ω j : ℝ) ≠ c := ae_iff.mpr (by
        have hmi : Measurable (fun ω ↦ (U i.1 ω j : ℝ)) := (hg j).comp (hU i.1 i.2)
        rw [show {ω | ¬ (U i.1 ω j : ℝ) ≠ c} = (fun ω ↦ (U i.1 ω j : ℝ)) ⁻¹' {c} by ext; simp,
          ← Measure.map_apply hmi (measurableSet_singleton c), hmap' i.1 i.2 j]
        exact measure_singleton c)
      filter_upwards [h01 0, h01 1] with ω h0 h1
      exact ⟨lt_of_le_of_ne (U i.1 ω j).2.1 (Ne.symm h0), lt_of_le_of_ne (U i.1 ω j).2.2 h1⟩
  filter_upwards [hae_ne, hae_Ioo] with ω hne hIoo i hi l hl j
  exact ⟨fun hil ↦ hne ⟨i, hi⟩ ⟨l, hl⟩ j hil, hIoo ⟨i, hi⟩ j⟩

private lemma exists_norm_and_osc_bounds_of_tendstoInDistribution {d : ℕ} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {W_hat : (n : ℕ) → Ω n → C(Cube01 d, ℝ)}
    (hW_meas : ∀ n, Measurable (W_hat n)) {W : ProbabilityMeasure C(Cube01 d, ℝ)}
    (hW_dist : TendstoInDistribution W_hat atTop id P (W : Measure C(Cube01 d, ℝ)))
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ R > 0, ∃ δ > 0, (∀ n, (P n).real {p | R ≤ ‖W_hat n p‖} ≤ η) ∧ (∀ n, (P n).real
      {p | ∃ s t : Cube01 d, dist s t < δ ∧ c ≤ dist (W_hat n p s) (W_hat n p t)} ≤ η) := by
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (W_hat n)) :=
    (tendstoInDistribution_continuousMap_iff_isTightMeasureSet_and_forall_finset.mp hW_dist).1
  obtain ⟨K, hK_comp, hK_meas⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    hTight (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨R, hR_ball⟩ := hK_comp.isBounded.subset_ball 0
  obtain ⟨δ, hδ, hmod⟩ := hTight.exists_measure_continuity_modulus_le c hc
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), δ, hδ, fun n ↦ ?_, fun n ↦ ?_⟩
  · have hsub : {p | max R 1 ≤ ‖W_hat n p‖} ⊆ W_hat n ⁻¹' Kᶜ := fun p hp hmem ↦ by
      have hlt : ‖W_hat n p‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_ball hmem
      linarith [le_max_left R 1, show max R 1 ≤ ‖W_hat n p‖ from hp]
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le ((measure_mono hsub).trans
      ((Measure.le_map_apply (hW_meas n).aemeasurable Kᶜ).trans (hK_meas _ ⟨n, rfl⟩)))
  · rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal hη.le
      ((Measure.le_map_apply (hW_meas n).aemeasurable _).trans (hmod _ ⟨n, rfl⟩))

private lemma tendsto_sqrt_nat_atTop {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Tendsto (fun n ↦ √(k n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hk.eventually
      (eventually_ge_atTop (Nat.ceil (max M 0 ^ 2))))
    exact ⟨N, fun n hn ↦ (le_max_left M 0).trans
      (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hN n hn)))⟩

private lemma vervaat_deterministic_bound {d : ℕ} {k : ℕ} (hk : 1 ≤ k) (U : ℕ → Cube01 d)
    (μ : Measure (Cube01 d)) [IsProbabilityMeasure μ]
    (hunif : ∀ (j : Fin d) (t : unitInterval), cubeMarginalCdf μ j t = (t : ℝ))
    (hdist : ∀ i < k, ∀ l < k, i ≠ l → ∀ j : Fin d, U i j ≠ U l j)
    (hIoo : ∀ i < k, ∀ j : Fin d, (U i j : ℝ) ∈ Set.Ioo (0 : ℝ) 1) (W : C(Cube01 d, ℝ))
    {δ c : ℝ} (hW_osc : ∀ s t : Cube01 d, dist s t < δ → |W s - W t| < c)
    (hδ_lt : (sSup (Set.range fun x : Cube01 d ↦
      |√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () x - cubeCdf μ x) - W x|) + ‖W‖ +
        1 / √(k : ℝ)) / √(k : ℝ) < δ) (j : Fin d) (t : unitInterval) :
    |√(k : ℝ) * ((empQuantile k U j t : ℝ) - (t : ℝ)) +
        √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () (Function.update 1 j t) -
          cubeCdf μ (Function.update 1 j t))| ≤
      1 / √(k : ℝ) + 2 * sSup (Set.range fun x : Cube01 d ↦
        |√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () x - cubeCdf μ x) - W x|) + c := by
  let V (x : Cube01 d) : ℝ := √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () x - cubeCdf μ x)
  let D : ℝ := sSup (Set.range fun x : Cube01 d ↦ |V x - W x|)
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hW_le (x : Cube01 d) : |W x| ≤ ‖W‖ := by simpa [Real.norm_eq_abs] using W.norm_coe_le_norm x
  have hbdd : BddAbove (Set.range fun x : Cube01 d ↦ |V x - W x|) := ⟨√(k : ℝ) + ‖W‖, by
    rintro _ ⟨x, rfl⟩
    have hV1 : |V x| ≤ √(k : ℝ) := abs_cubeEmpiricalProcess_le k (fun i _ ↦ U i)
      (fun z ↦ cubeCdf_nonneg μ z) (fun z ↦ cubeCdf_le_one μ z) () x
    linarith [abs_sub (V x) (W x), hW_le x]⟩
  have hD (x : Cube01 d) : |V x - W x| ≤ D := le_csSup hbdd ⟨x, rfl⟩
  let q : unitInterval := empQuantile k U j t
  let qt : Cube01 d := Function.update 1 j t; let qq : Cube01 d := Function.update 1 j q
  have h1 : |√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (t : ℝ))| ≤ 1 / √(k : ℝ) := by
    rw [abs_mul, abs_of_nonneg hsqrt_pos.le, show 1 / √(k : ℝ) = √(k : ℝ) * (1 / (k : ℝ)) from by
      field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt (Nat.cast_nonneg k)]]
    exact mul_le_mul_of_nonneg_left (abs_marginalEmpCdf_empQuantile_sub_le hk U j
      (fun i hi l hl hil ↦ hdist i hi l hl hil j) (fun i hi ↦ hIoo i hi j) t) hsqrt_pos.le
  have hVq : V qq = √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (q : ℝ)) := by
    dsimp only [V, qq]; rw [← cubeMarginalCdf_def, hunif j q]
  have hqt : |(q : ℝ) - (t : ℝ)| ≤ (D + ‖W‖ + 1 / √(k : ℝ)) / √(k : ℝ) := by
    refine (le_div_iff₀ hsqrt_pos).mpr ?_; nth_rw 1 [← abs_of_pos hsqrt_pos]
    rw [← abs_mul, mul_comm _ (√(k : ℝ)), show √(k : ℝ) * ((q : ℝ) - (t : ℝ)) =
      √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (t : ℝ)) - V qq by rw [hVq]; ring]
    have hab := abs_sub_le (V qq) (W qq) 0; simp only [sub_zero] at hab
    linarith [abs_sub (√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (t : ℝ))) (V qq),
      hD qq, hW_le qq]
  have hdist_lt : dist qt qq < δ := ((dist_pi_le_iff (abs_nonneg _)).mpr fun j' ↦ by
    rcases eq_or_ne j' j with rfl | hne
    · simp [qt, qq, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    · simp [qt, qq, hne]).trans_lt (hqt.trans_lt hδ_lt)
  have hV_diff : |V qt - V qq| ≤ 2 * D + c := by
    have hW_diff := hW_osc _ _ hdist_lt
    linarith [abs_sub_le (V qt) (W qt) (V qq), abs_sub_le (W qt) (W qq) (V qq),
      abs_sub_comm (W qq) (V qq) ▸ hD qq, hD qt]
  change |√(k : ℝ) * ((q : ℝ) - (t : ℝ)) + V qt| ≤ 1 / √(k : ℝ) + 2 * D + c
  rw [show √(k : ℝ) * ((q : ℝ) - (t : ℝ)) + V qt =
    √(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (t : ℝ)) + (V qt - V qq) by
      rw [hVq]; ring]
  linarith [abs_add_le (√(k : ℝ) * (cubeEmpiricalCdf k (fun i _ ↦ U i) () qq - (t : ℝ)))
    (V qt - V qq), h1, hV_diff]

private lemma measurable_vervaat_sup {k d : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    {U : ℕ → Ω → Cube01 d} (hU : ∀ i < k, Measurable (U i)) (μ : Measure (Cube01 d))
    [IsProbabilityMeasure μ] :
    Measurable (fun ω ↦ sSup (Set.range fun p : Fin d × unitInterval ↦
      |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
        cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 p.1 p.2)|)) := by
  let f (ω : Ω) (j : Fin d) (t : unitInterval) : ℝ :=
    |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)) +
      cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t)|
  have hbdd (ω : Ω) : BddAbove (Set.range fun p : Fin d × unitInterval ↦ f ω p.1 p.2) := by
    refine ⟨2 * √(k : ℝ), ?_⟩; rintro _ ⟨⟨j, t⟩, rfl⟩
    have h1 : |(empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)| ≤ 1 := abs_le.mpr
      ⟨by linarith [(empQuantile k (fun l ↦ U l ω) j t).2.1, t.2.2],
       by linarith [(empQuantile k (fun l ↦ U l ω) j t).2.2, t.2.1]⟩
    have h2 : |cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t)| ≤ √(k : ℝ) :=
      abs_cubeEmpiricalProcess_le k U (cubeCdf_nonneg μ) (cubeCdf_le_one μ) ω _
    have h3 : |√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ))| ≤ √(k : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h1
    linarith [abs_add_le (√(k : ℝ) * ((empQuantile k (fun l ↦ U l ω) j t : ℝ) - (t : ℝ)))
      (cubeEmpiricalProcess k U (cubeCdf μ) ω (Function.update 1 j t))]
  rw [show (fun ω ↦ sSup (Set.range fun p : Fin d × unitInterval ↦ f ω p.1 p.2)) =
      fun ω ↦ sSup (Set.range fun p : Fin d × ratOneUnitSet ↦ f ω p.1 p.2.1) from by
    ext ω
    have hbddQ : BddAbove (Set.range fun p : Fin d × ratOneUnitSet ↦ f ω p.1 p.2.1) :=
      (hbdd ω).mono (by rintro _ ⟨⟨j, q⟩, rfl⟩; exact ⟨(j, q.1), rfl⟩)
    refine le_antisymm (csSup_le (Set.range_nonempty _) fun _ ⟨⟨j, t⟩, ht⟩ ↦ ?_)
      (csSup_le ⟨_, ⟨(0, ⟨1, Or.inr rfl⟩), rfl⟩⟩ fun _ ⟨p, hp⟩ ↦
        hp ▸ le_csSup (hbdd ω) ⟨(p.1, p.2.1), rfl⟩)
    obtain ⟨s, hs_mem, hs_ge, hs_anti, hs_tend⟩ := exists_antitone_ratOneUnitSet_tendsto t
    obtain ⟨hq_ge, hq_anti, hq_tend⟩ := update_one_antitone_tendsto j hs_ge hs_anti hs_tend
    have hlim : Tendsto (fun m ↦ f ω j (s m)) atTop (𝓝 (f ω j t)) := by
      dsimp only [f]; simp only [cubeEmpiricalProcess_def]
      exact continuous_abs.continuousAt.tendsto.comp ((tendsto_const_nhds.mul
        ((tendsto_empQuantile_of_antitone (fun l ↦ U l ω) j hs_ge hs_tend).sub hs_tend)).add
        (tendsto_const_nhds.mul ((tendsto_cubeEmpiricalCdf_of_antitone k (fun l ↦ U l ω)
          hq_ge hq_anti hq_tend).sub (tendsto_cubeCdf_of_antitone μ hq_ge hq_anti hq_tend))))
    exact ht ▸ le_of_tendsto hlim
      (Eventually.of_forall fun m ↦ le_csSup hbddQ ⟨(j, ⟨s m, hs_mem m⟩), rfl⟩)]
  have : Countable ratOneUnitSet := countable_ratOneUnitSet.to_subtype
  have : Nonempty ratOneUnitSet := ⟨⟨1, Or.inr rfl⟩⟩
  refine measurable_sSup_countable (fun p ↦ continuous_abs.measurable.comp ?_)
    (fun ω ↦ (hbdd ω).mono (by rintro _ ⟨⟨j, q⟩, rfl⟩; exact ⟨(j, q.1), rfl⟩))
    (fun _ _ ↦ abs_nonneg _)
  simp only [cubeEmpiricalProcess_def, cubeEmpiricalCdf_def]
  exact (measurable_const.mul ((measurable_empQuantile hU p.1 p.2.1).sub measurable_const)).add
    (measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun i hi ↦
      (measurable_cubeQuadrantIndicator _).comp (hU i (Finset.mem_range.mp hi)))).sub
        measurable_const))

/-- **Vervaat's Lemma** on `Cube01 d`: for row-wise i.i.d. arrays `U n i : Ω n → Cube01 d` with
common law `μ` having continuous joint CDF and uniform marginals,
`sup_{j, t} |√(k n) (Q_{n,j}(t) - t) + √(k n) (F_{n,j}(t) - t)| → 0` in probability. -/
theorem tendsto_measureReal_sup_abs_empQuantile_add {d : ℕ} [NeZero d] {Ω : ℕ → Type u}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {U : (n : ℕ) → ℕ → Ω n → Cube01 d}
    (hU_meas : ∀ n, ∀ i < k n, Measurable (U n i))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (U n)) (P n))
    {μ : Measure (Cube01 d)} [IsProbabilityMeasure μ]
    (hmap : ∀ n, ∀ i < k n, (P n).map (U n i) = μ) (hcont : Continuous (cubeCdf μ))
    (hunif : ∀ (j : Fin d) (t : unitInterval), cubeMarginalCdf μ j t = (t : ℝ)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω : Ω n | ε ≤
      sSup (Set.range fun p : Fin d × unitInterval ↦
        |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
          cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 p.1 p.2)|)})
      atTop (𝓝 0) := by
  intro ε hε
  have hiid : ∀ n, ∀ i < k n, (P n).map (U n i) = (P n).map (U n 0) :=
    fun n i hi ↦ by rw [hmap n i hi, hmap n 0 (lt_of_le_of_lt (Nat.zero_le i) hi)]
  have hJ : TendstoUniformly (fun n ↦ cubeCdf ((P n).map (U n 0))) (cubeCdf μ) atTop :=
    Metric.tendstoUniformly_iff.mpr fun ρ hρ ↦ (hk.eventually (eventually_ge_atTop 1)).mono
      fun n hn x ↦ by rw [hmap n 0 hn, dist_self]; exact hρ
  obtain ⟨Θ, _, Q, _, W_hat, hW_meas, hW_dist, hdisc⟩ :=
    exists_coupled_continuous_approx_cube hk hU_meas hindep hiid hcont hJ
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, _, δ, hδ, hP_R, hP_osc⟩ := exists_norm_and_osc_bounds_of_tendstoInDistribution
    hW_meas hW_dist (c := ε / 4) (by positivity) (by positivity : 0 < η / 4)
  have hsqrt_tend := tendsto_sqrt_nat_atTop hk
  have hinv_tend : Tendsto (fun n ↦ 1 / √(k n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_tend
  have hdel_tend : Tendsto (fun n ↦ (ε / 8 + R + 1 / √(k n : ℝ)) / √(k n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.add hinv_tend).div_atTop hsqrt_tend
  filter_upwards [hk.eventually (eventually_ge_atTop 1),
    hinv_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
    hdel_tend.eventually (gt_mem_nhds hδ),
    (hdisc (ε / 8) (by positivity)).eventually (gt_mem_nhds (by positivity : 0 < η / 4))] with
    n hk1 hinv_lt hdel_lt hdisc_lt
  let P_big : Measure (Ω n × Θ n) := (P n).prod (Q n)
  let R_v (ω : Ω n) : ℝ := sSup (Set.range fun p : Fin d × unitInterval ↦
    |√(k n : ℝ) * ((empQuantile (k n) (fun l ↦ U n l ω) p.1 p.2 : ℝ) - (p.2 : ℝ)) +
      cubeEmpiricalProcess (k n) (U n) (cubeCdf μ) ω (Function.update 1 p.1 p.2)|)
  have hR_meas : Measurable R_v := measurable_vervaat_sup (hU_meas n) μ
  have hae_tie := ae_tie_free_uniform_cube (k n) (hU_meas n) (hindep n) (hmap n) hunif
  let E_null : Set (Ω n × Θ n) := Prod.fst ⁻¹' {ω | ¬ (∀ i < k n, ∀ l < k n, ∀ j : Fin d,
    (i ≠ l → U n i ω j ≠ U n l ω j) ∧ (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1)}
  let E_disc : Set (Ω n × Θ n) := {p | ε / 8 ≤ sSup (Set.range fun x : Cube01 d ↦
    |cubeEmpiricalProcess (k n) (U n) (cubeCdf ((P n).map (U n 0))) p.1 x - W_hat n p x|)}
  let E_R : Set (Ω n × Θ n) := {p | R ≤ ‖W_hat n p‖}
  let E_osc : Set (Ω n × Θ n) := {p | ∃ s t : Cube01 d,
    dist s t < δ ∧ ε / 4 ≤ dist (W_hat n p s) (W_hat n p t)}
  have hsub : Prod.fst ⁻¹' {ω : Ω n | ε ≤ R_v ω} ⊆ E_null ∪ E_disc ∪ E_R ∪ E_osc := by
    rintro ⟨ω, θ⟩ hω
    by_cases h0 : (ω, θ) ∈ E_null; · exact Or.inl (Or.inl (Or.inl h0))
    by_cases h1 : (ω, θ) ∈ E_disc; · exact Or.inl (Or.inl (Or.inr h1))
    by_cases h2 : (ω, θ) ∈ E_R; · exact Or.inl (Or.inr h2)
    by_cases h3 : (ω, θ) ∈ E_osc; · exact Or.inr h3
    exfalso
    have hgood : ∀ i < k n, ∀ l < k n, ∀ j : Fin d,
        (i ≠ l → U n i ω j ≠ U n l ω j) ∧ (U n i ω j : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      by_contra hnot; exact h0 hnot
    have hD_lt : sSup (Set.range fun x : Cube01 d ↦
        |√(k n : ℝ) * (cubeEmpiricalCdf (k n) (fun i _ ↦ U n i ω) () x - cubeCdf μ x) -
          W_hat n (ω, θ) x|) < ε / 8 := by
      change ¬ (ε / 8 ≤ _) at h1; rw [not_le] at h1
      simpa only [cubeEmpiricalProcess_def, hmap n 0 hk1, cubeEmpiricalCdf_def] using h1
    have hW_lt : ‖W_hat n (ω, θ)‖ < R := not_le.mp h2
    have hW_osc : ∀ s t : Cube01 d, dist s t < δ →
        |W_hat n (ω, θ) s - W_hat n (ω, θ) t| < ε / 4 := fun s t hst ↦ by
      have hnot : ¬ (∃ s t : Cube01 d,
          dist s t < δ ∧ ε / 4 ≤ dist (W_hat n (ω, θ) s) (W_hat n (ω, θ) t)) := h3
      push Not at hnot; simpa [Real.dist_eq] using hnot s t hst
    have hδ_lt : (sSup (Set.range fun x : Cube01 d ↦
        |√(k n : ℝ) * (cubeEmpiricalCdf (k n) (fun i _ ↦ U n i ω) () x - cubeCdf μ x) -
          W_hat n (ω, θ) x|) + ‖W_hat n (ω, θ)‖ + 1 / √(k n : ℝ)) / √(k n : ℝ) < δ :=
      lt_trans (div_lt_div_of_pos_right (by linarith)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1))) hdel_lt
    have hbd_all : R_v ω ≤ 3 * ε / 4 := csSup_le (Set.range_nonempty _) fun _ ⟨⟨j, t⟩, ht⟩ ↦
      ht ▸ (vervaat_deterministic_bound hk1 (fun l ↦ U n l ω) μ hunif
        (fun i hi l hl hil j' ↦ (hgood i hi l hl j').1 hil)
        (fun i hi j' ↦ (hgood i hi i hi j').2)
        (W_hat n (ω, θ)) hW_osc hδ_lt j t).trans (by linarith)
    have hge : ε ≤ R_v ω := hω
    linarith
  have hmp : MeasurePreserving Prod.fst P_big (P n) := measurePreserving_fst
  have hE_null_real : P_big.real E_null = 0 := by
    rw [measureReal_def, hmp.measure_preimage (NullMeasurableSet.of_null (ae_iff.mp hae_tie)),
      ae_iff.mp hae_tie, ENNReal.toReal_zero]
  have hdisc_real : P_big.real E_disc < η / 4 := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, E_disc] using hdisc_lt
  have hreal_lt : (P n).real {ω : Ω n | ε ≤ R_v ω} < η := by
    rw [measureReal_def, ← hmp.measure_preimage
      (measurableSet_le measurable_const hR_meas).nullMeasurableSet, ← measureReal_def]
    have h1 := (measureReal_mono hsub (measure_ne_top P_big _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl))
    linarith [hP_R n, hP_osc n]
  simpa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hreal_lt

end EmpiricalCopulaWeakConvergence

end ProbabilityTheory
