module

public import PaperLib.Optimization.InventoryControl.BaseStock
public import PaperLib.Optimization.InventoryControl.TerminalBound

import PaperLib.Optimization.InventoryControl.KConvexity
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stochastic Inventory Control: Bellman Verification and Finite-Horizon Optimality

Past-future demand disintegration along causal rollout kernels, coordinate stage-cost
disintegration and multi-location lower bounds, and finite-horizon Bellman verification of Scarf
$(s, S)$ and base-stock optimality under independent bounded demands.

## Main declarations

- **Past-future demand disintegration**: `truncDemand`, `futDemand`, `invState_truncDemand`,
  `rolloutKernel_truncDemand`, `rolloutKernel_map_castLE`, `lintegral_truncDemand_futDemand`,
  `lintegral_coord_step_eq`, `sum_coord_stage_le_expectedFiniteCostENN`.
- **Finite-horizon Bellman optimality**: `exists_finite_optimal_sSPolicy`,
  `exists_finite_optimal_baseStockPolicy`, `exists_finite_optimal_decoupledBaseStockPolicy`,
  `twoLocationBernoulli_finite_optimal_witness`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Optimization.InventoryControl

/-! ### 1. Past-future demand truncation and causal rollout disintegration -/

section Disintegration

/-- Truncation of a multi-location demand path retaining periods `t < k` and zeroing `t ≥ k`. -/
def truncDemand (k : ℕ) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) : ℕ → Fin M → ℝ≥0 :=
  fun t i ↦ if t < k then w t i else 0

lemma truncDemand_def (k : ℕ) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) :
    truncDemand k w = fun t i ↦ if t < k then w t i else 0 := by rfl

@[simp, grind =]
lemma truncDemand_apply_of_lt {k t : ℕ} (ht : t < k) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    truncDemand k w t i = w t i := by simp [truncDemand, ht]

@[simp, grind =]
lemma truncDemand_apply_of_ge {k t : ℕ} (ht : k ≤ t) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    truncDemand k w t i = 0 := by simp [truncDemand, Nat.not_lt.mpr ht]

/-- Measurability of `truncDemand k`. -/
@[fun_prop]
lemma measurable_truncDemand (k : ℕ) {M : ℕ} :
    Measurable (truncDemand k (M := M)) := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
  by_cases ht : t < k
  · simp_rw [truncDemand_apply_of_lt ht]
    exact (measurable_pi_apply i).comp (measurable_pi_apply t)
  · simp_rw [truncDemand_apply_of_ge (Nat.le_of_not_lt ht)]
    exact measurable_const

/-- Windowed future demand path retaining periods `k ≤ t < N` and zeroing outside `[k, N)`. -/
def futDemand (k N : ℕ) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) : ℕ → Fin M → ℝ≥0 :=
  fun t i ↦ if k ≤ t ∧ t < N then w t i else 0

lemma futDemand_def (k N : ℕ) {M : ℕ} (w : ℕ → Fin M → ℝ≥0) :
    futDemand k N w = fun t i ↦ if k ≤ t ∧ t < N then w t i else 0 := by rfl

@[simp, grind =]
lemma futDemand_apply_of_mem {k N t : ℕ} (hkt : k ≤ t) (htN : t < N) {M : ℕ}
    (w : ℕ → Fin M → ℝ≥0) (i : Fin M) :
    futDemand k N w t i = w t i := by simp [futDemand, hkt, htN]

/-- Measurability of `futDemand k N`. -/
@[fun_prop]
lemma measurable_futDemand (k N : ℕ) {M : ℕ} :
    Measurable (futDemand k N (M := M)) := by
  refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
  by_cases ht : k ≤ t ∧ t < N
  · simp_rw [futDemand_apply_of_mem ht.1 ht.2]
    exact (measurable_pi_apply i).comp (measurable_pi_apply t)
  · have hzero : ∀ w : ℕ → Fin M → ℝ≥0, futDemand k N w t i = 0 := fun w ↦ by
      simp [futDemand, ht]
    simp_rw [hzero]; exact measurable_const

/-- `invState` at step `n ≤ k` depends only on `truncDemand k w`. -/
lemma invState_truncDemand {M : ℕ} (x₀ : Fin M → ℝ) {n k : ℕ} (hn : n ≤ k)
    (u : Fin n → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0) :
    invState x₀ n u (truncDemand k w) = invState x₀ n u w := by
  ext i
  simp only [invState_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [truncDemand_apply_of_lt (lt_of_lt_of_le j.isLt hn)]

/-- Causal `rolloutKernel` up to length `n ≤ k + 1` depends only on `truncDemand k w`. -/
theorem rolloutKernel_truncDemand {M : ℕ} (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)]
    (x₀ : Fin M → ℝ) {k : ℕ} (w : ℕ → Fin M → ℝ≥0) :
    ∀ {n : ℕ}, n ≤ k + 1 → rolloutKernel π x₀ n (truncDemand k w) = rolloutKernel π x₀ n w
  | 0, _ => by simp [rolloutKernel_zero, Kernel.deterministic_apply]
  | n + 1, hn => by
    have hn_le : n ≤ k := Nat.le_of_succ_le_succ hn
    have ih := rolloutKernel_truncDemand π x₀ w (Nat.le_succ_of_le hn_le)
    refine Measure.ext fun s hs ↦ ?_
    let ind : (Fin (n + 1) → Fin M → ℝ≥0) → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
    have hind : Measurable ind := measurable_one.indicator hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs]
    change ∫⁻ v, ind v ∂(rolloutKernel π x₀ (n + 1) (truncDemand k w)) =
      ∫⁻ v, ind v ∂(rolloutKernel π x₀ (n + 1) w)
    rw [lintegral_rolloutKernel_succ _ _ _ _ hind, lintegral_rolloutKernel_succ _ _ _ _ hind, ih]
    refine lintegral_congr fun u ↦ ?_
    rw [invState_truncDemand x₀ hn_le u w]

/-- Marginalizing `rolloutKernel π x₀ N` onto the first `k ≤ N` periods recovers
`rolloutKernel π x₀ k`. -/
theorem rolloutKernel_map_castLE {M : ℕ} (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)]
    (x₀ : Fin M → ℝ) {k N : ℕ} (hk : k ≤ N) :
    (rolloutKernel π x₀ N).map (fun u j ↦ u (Fin.castLE hk j)) = rolloutKernel π x₀ k := by
  induction N with
  | zero =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    have hid : (fun (u : Fin 0 → Fin M → ℝ≥0) (j : Fin 0) ↦ u (Fin.castLE le_rfl j)) = id := by
      ext u j; exact j.elim0
    rw [hid, Kernel.map_id]
  | succ N ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · have hid : (fun (u : Fin (N + 1) → Fin M → ℝ≥0) (j : Fin (N + 1)) ↦
          u (Fin.castLE le_rfl j)) = id := by ext u j; rfl
      rw [hid, Kernel.map_id]
    · have hkN : k ≤ N := Nat.lt_succ_iff.mp hlt
      have hcomp : (fun (u : Fin (N + 1) → Fin M → ℝ≥0) (j : Fin k) ↦ u (Fin.castLE hk j)) =
          (fun (v : Fin N → Fin M → ℝ≥0) (j : Fin k) ↦ v (Fin.castLE hkN j)) ∘ Fin.init := by
        ext u j; simp [Fin.init_def]
      have hm_init : Measurable (@Fin.init N (fun _ ↦ (Fin M → ℝ≥0))) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
      have hm_cast : Measurable (fun (v : Fin N → Fin M → ℝ≥0) (j : Fin k) ↦
          v (Fin.castLE hkN j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hkN j)
      rw [hcomp, Kernel.map_comp_right _ hm_init hm_cast, rolloutKernel_restrict_eq, ih hkN]

/-- Pointwise evaluation of `rolloutKernel_map_castLE` at a demand path `w`. -/
lemma rolloutKernel_map_castLE_apply {M : ℕ} (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)]
    (x₀ : Fin M → ℝ) {k N : ℕ} (hk : k ≤ N) (w : ℕ → Fin M → ℝ≥0) :
    (rolloutKernel π x₀ N w).map (fun u j ↦ u (Fin.castLE hk j)) = rolloutKernel π x₀ k w := by
  have hm_cast : Measurable (fun (u : Fin N → Fin M → ℝ≥0) (j : Fin k) ↦
      u (Fin.castLE hk j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hk j)
  rw [← Kernel.map_apply _ hm_cast, rolloutKernel_map_castLE π x₀ hk]

/-- Under `IsIndependentBoundedDemand`, `truncDemand k` and `futDemand k N` are independent,
so Lebesgue integrals of measurable functions of `(truncDemand k w, futDemand k N w)` factor as
iterated integrals. -/
theorem lintegral_truncDemand_futDemand {M : ℕ} {μ : Measure (ℕ → Fin M → ℝ≥0)}
    (hdem : IsIndependentBoundedDemand μ) (k N : ℕ)
    {G : (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G (truncDemand k w, futDemand k N w) ∂μ =
      ∫⁻ w₁, ∫⁻ w₂, G (truncDemand k w₁, futDemand k N w₂) ∂μ ∂μ := by
  obtain ⟨hprob, hind, _⟩ := isIndependentBoundedDemand_iff.mp hdem
  let sPast : Finset (ℕ × Fin M) := Finset.range k ×ˢ Finset.univ
  let sFut : Finset (ℕ × Fin M) := Finset.Ico k N ×ˢ Finset.univ
  have hdisj : Disjoint sPast sFut := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 < k := Finset.mem_range.mp (Finset.mem_product.mp hp1).1
    have h2 : k ≤ p.1 := (Finset.mem_Ico.mp (Finset.mem_product.mp hp2).1).1
    omega
  have hind_st :
      (fun (w : ℕ → Fin M → ℝ≥0) (p : sPast) ↦ w p.1.1 p.1.2) ⟂ᵢ[μ]
      (fun (w : ℕ → Fin M → ℝ≥0) (p : sFut) ↦ w p.1.1 p.1.2) :=
    hind.indepFun_finset sPast sFut hdisj fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  let rebuildPast : (sPast → ℝ≥0) → (ℕ → Fin M → ℝ≥0) := fun z t i ↦
    if ht : t < k then
      z ⟨(t, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_univ i⟩⟩
    else 0
  let rebuildFut : (sFut → ℝ≥0) → (ℕ → Fin M → ℝ≥0) := fun z t i ↦
    if ht : k ≤ t ∧ t < N then
      z ⟨(t, i), Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ht, Finset.mem_univ i⟩⟩
    else 0
  have hm_rP : Measurable rebuildPast := by
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
    by_cases ht : t < k <;> simp only [rebuildPast, ht, ↓reduceDIte]
    · exact measurable_pi_apply _
    · exact measurable_const
  have hm_rF : Measurable rebuildFut := by
    refine measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ ?_
    by_cases ht : k ≤ t ∧ t < N <;> simp only [rebuildFut, ht, ↓reduceDIte]
    · exact measurable_pi_apply _
    · exact measurable_const
  have hP_eq : truncDemand k (M := M) =
      rebuildPast ∘ fun w (p : sPast) ↦ w p.1.1 p.1.2 := by
    ext w t i; by_cases ht : t < k <;> simp [truncDemand, rebuildPast, ht]
  have hF_eq : futDemand k N (M := M) =
      rebuildFut ∘ fun w (p : sFut) ↦ w p.1.1 p.1.2 := by
    ext w t i; by_cases ht : k ≤ t ∧ t < N <;> simp [futDemand, rebuildFut, ht]
  have hind_TF : truncDemand k (M := M) ⟂ᵢ[μ] futDemand k N (M := M) := by
    rw [hP_eq, hF_eq]; exact hind_st.comp hm_rP hm_rF
  have hmT := measurable_truncDemand k (M := M)
  have hmF := measurable_futDemand k N (M := M)
  have hmap :=
    (indepFun_iff_map_prod_eq_prod_map_map hmT.aemeasurable hmF.aemeasurable).mp hind_TF
  have : IsProbabilityMeasure (μ.map (truncDemand k)) :=
    (Measure.isProbabilityMeasure_map_iff hmT.aemeasurable).mpr hprob
  have : IsProbabilityMeasure (μ.map (futDemand k N)) :=
    (Measure.isProbabilityMeasure_map_iff hmF.aemeasurable).mpr hprob
  calc ∫⁻ w, G (truncDemand k w, futDemand k N w) ∂μ
      = ∫⁻ p, G p ∂(μ.map (fun w ↦ (truncDemand k w, futDemand k N w))) :=
          (MeasureTheory.lintegral_map hG (hmT.prodMk hmF)).symm
    _ = ∫⁻ p, G p ∂((μ.map (truncDemand k)).prod (μ.map (futDemand k N))) := by rw [hmap]
    _ = ∫⁻ x, ∫⁻ y, G (x, y) ∂(μ.map (futDemand k N)) ∂(μ.map (truncDemand k)) :=
          MeasureTheory.lintegral_prod G hG.aemeasurable
    _ = ∫⁻ w₁, ∫⁻ y, G (truncDemand k w₁, y) ∂(μ.map (futDemand k N)) ∂μ := by
          have hm_in : Measurable (fun x ↦ ∫⁻ y, G (x, y) ∂(μ.map (futDemand k N))) :=
            hG.lintegral_prod_right'
          exact MeasureTheory.lintegral_map hm_in hmT
    _ = ∫⁻ w₁, ∫⁻ w₂, G (truncDemand k w₁, futDemand k N w₂) ∂μ ∂μ := by
          refine lintegral_congr fun w₁ ↦ ?_
          exact MeasureTheory.lintegral_map (hG.comp (measurable_const.prodMk measurable_id)) hmF

/-- Disintegration of single-step coordinate ordering, holding, and continuation value along a
causal rollout kernel under `IsIndependentBoundedDemand`. -/
theorem lintegral_coord_step_eq {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr : IsRegularHoldingCost (P.r i))
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (x₀ : Fin M → ℝ)
    {k N : ℕ} (hk : k < N) {V : ℝ → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ z, 0 ≤ V z)
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) :
    let ν_k := P.demandLaw.map (fun w ↦ w k i)
    ∫⁻ w, ∫⁻ u,
        (ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
          m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ (k + 1) u w i)) +
          ENNReal.ofReal (V (invState x₀ (k + 1) u w i)))
        ∂(rolloutKernel π x₀ (k + 1) w) ∂P.demandLaw =
      ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal
          (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
            m * (u (Fin.last k) i : ℝ) +
            expectedHoldingCost (P.r i) ν_k
              (invState x₀ k (Fin.init u) w i + (u (Fin.last k) i : ℝ)) +
            ∫ v : ℝ≥0, V (invState x₀ k (Fin.init u) w i + (u (Fin.last k) i : ℝ) - (v : ℝ))
              ∂ν_k)
        ∂(rolloutKernel π x₀ (k + 1) w) ∂P.demandLaw := by
  intro ν_k
  obtain ⟨hprob, _, hB_all⟩ := isIndependentBoundedDemand_iff.mp hdem
  obtain ⟨B_k, hB_k⟩ := hB_all k i
  have hm_eval : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  have : IsProbabilityMeasure ν_k :=
    (Measure.isProbabilityMeasure_map_iff hm_eval.aemeasurable).mpr hprob
  have hν_bdd : ∃ M₀ : ℝ≥0, ∀ᵐ v ∂ν_k, v ≤ M₀ := by
    refine ⟨Real.toNNReal (max 0 B_k), ?_⟩
    have hms : MeasurableSet {v : ℝ≥0 | v ≤ Real.toNNReal (max 0 B_k)} :=
      measurableSet_le measurable_id measurable_const
    refine (ae_map_iff hm_eval.aemeasurable hms).mpr ?_
    filter_upwards [hB_k] with w hw
    exact (Real.le_toNNReal_iff_coe_le (by positivity)).mpr (hw.trans (le_max_right 0 B_k))
  let Φ : (Fin (k + 1) → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) → ℝ≥0∞ :=
    fun q ↦
      let u := q.1
      let x := invState x₀ k (Fin.init u) q.2.1 i
      let a := (u (Fin.last k) i : ℝ)
      let wk := (q.2.2 k i : ℝ)
      ENNReal.ofReal (K * (if 0 < a then 1 else 0) + m * a + P.r i (x + a - wk)) +
        ENNReal.ofReal (V (x + a - wk))
  have hm_x : Measurable (fun q : (Fin (k + 1) → Fin M → ℝ≥0) ×
      (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦ invState x₀ k (Fin.init q.1) q.2.1 i) := by
    have hm_init : Measurable (@Fin.init k (fun _ ↦ (Fin M → ℝ≥0))) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    exact (measurable_pi_apply i).comp (measurable_invState.comp
      (measurable_const.prodMk ((hm_init.comp measurable_fst).prodMk measurable_snd.fst)))
  have hm_a : Measurable (fun q : (Fin (k + 1) → Fin M → ℝ≥0) ×
      (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦ (q.1 (Fin.last k) i : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp measurable_fst))
  have hm_wk : Measurable (fun q : (Fin (k + 1) → Fin M → ℝ≥0) ×
      (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) ↦ (q.2.2 k i : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hm_eval.comp measurable_snd.snd)
  have hm_Φ : Measurable Φ := by
    refine (ENNReal.measurable_ofReal.comp ?_).add
      (ENNReal.measurable_ofReal.comp (hV_cont.measurable.comp ((hm_x.add hm_a).sub hm_wk)))
    exact ((measurable_const.mul (measurable_const.ite
      (measurableSet_lt measurable_const hm_a) measurable_const)).add
      (measurable_const.mul hm_a)).add (hr.measurable.comp ((hm_x.add hm_a).sub hm_wk))
  let G : (ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0) → ℝ≥0∞ :=
    fun p ↦ ∫⁻ u, Φ (u, p.1, p.2) ∂(rolloutKernel π x₀ (k + 1) p.1)
  have hm_G : Measurable G := by
    let κ : Kernel ((ℕ → Fin M → ℝ≥0) × (ℕ → Fin M → ℝ≥0)) (Fin (k + 1) → Fin M → ℝ≥0) :=
      (rolloutKernel π x₀ (k + 1)).comap Prod.fst measurable_fst
    have hEq : G = fun p ↦ ∫⁻ u, Φ (u, p.1, p.2) ∂(κ p) := rfl
    rw [hEq]
    exact (hm_Φ.comp (measurable_snd.prodMk measurable_fst)).lintegral_kernel_prod_right'
  have hLHS : (∫⁻ w, ∫⁻ u,
      (ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
        m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ (k + 1) u w i)) +
        ENNReal.ofReal (V (invState x₀ (k + 1) u w i)))
      ∂(rolloutKernel π x₀ (k + 1) w) ∂P.demandLaw) =
      ∫⁻ w, G (truncDemand k w, futDemand k N w) ∂P.demandLaw := by
    refine lintegral_congr fun w ↦ ?_
    dsimp only [G]
    rw [rolloutKernel_truncDemand π x₀ w le_rfl]
    refine lintegral_congr fun u ↦ ?_
    dsimp only [Φ]
    rw [invState_succ_init, invState_truncDemand x₀ le_rfl (Fin.init u) w,
      futDemand_apply_of_mem le_rfl hk]
  rw [hLHS, lintegral_truncDemand_futDemand hdem k N hm_G]
  refine lintegral_congr fun w₁ ↦ ?_
  dsimp only [G]
  rw [rolloutKernel_truncDemand π x₀ w₁ le_rfl]
  have hm_Φ2 : Measurable (fun pair : (ℕ → Fin M → ℝ≥0) × (Fin (k + 1) → Fin M → ℝ≥0) ↦
      Φ (pair.2, truncDemand k w₁, futDemand k N pair.1)) :=
    hm_Φ.comp (measurable_snd.prodMk
      (measurable_const.prodMk ((measurable_futDemand k N).comp measurable_fst)))
  rw [lintegral_lintegral_swap hm_Φ2.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  set x := invState x₀ k (Fin.init u) w₁ i
  set a := (u (Fin.last k) i : ℝ)
  set c_ord := K * (if 0 < a then 1 else 0) + m * a
  have hc_ord_nn : 0 ≤ c_ord := by dsimp only [c_ord]; split_ifs <;> positivity
  have hpt : ∀ w₂ : ℕ → Fin M → ℝ≥0,
      Φ (u, truncDemand k w₁, futDemand k N w₂) =
        ENNReal.ofReal (c_ord + P.r i (x + a - (w₂ k i : ℝ)) + V (x + a - (w₂ k i : ℝ))) := by
    intro w₂
    dsimp only [Φ]
    rw [invState_truncDemand x₀ le_rfl (Fin.init u) w₁, futDemand_apply_of_mem le_rfl hk]
    exact (ENNReal.ofReal_add (add_nonneg hc_ord_nn ((isRegularHoldingCost_iff.mp hr).1 _))
      (hV_nn _)).symm
  simp_rw [hpt]
  have hr_int : Integrable (fun v : ℝ≥0 ↦ P.r i (x + a - (v : ℝ))) ν_k :=
    integrable_sub_of_continuous ν_k hr.continuous hν_bdd (x + a)
  have hV_int : Integrable (fun v : ℝ≥0 ↦ V (x + a - (v : ℝ))) ν_k :=
    integrable_sub_of_continuous ν_k hV_cont hν_bdd (x + a)
  have htot_int : Integrable (fun v : ℝ≥0 ↦ c_ord + P.r i (x + a - (v : ℝ)) +
      V (x + a - (v : ℝ))) ν_k := ((integrable_const c_ord).add hr_int).add hV_int
  have hm_inner : Measurable (fun v : ℝ≥0 ↦
      ENNReal.ofReal (c_ord + P.r i (x + a - (v : ℝ)) + V (x + a - (v : ℝ)))) :=
    ENNReal.measurable_ofReal.comp (((measurable_const.add
      (hr.measurable.comp (measurable_const.sub NNReal.continuous_coe.measurable))).add
      (hV_cont.measurable.comp (measurable_const.sub NNReal.continuous_coe.measurable))))
  calc ∫⁻ w₂, ENNReal.ofReal (c_ord + P.r i (x + a - (w₂ k i : ℝ)) +
          V (x + a - (w₂ k i : ℝ))) ∂P.demandLaw
      = ∫⁻ v, ENNReal.ofReal (c_ord + P.r i (x + a - (v : ℝ)) + V (x + a - (v : ℝ))) ∂ν_k :=
          (MeasureTheory.lintegral_map hm_inner hm_eval).symm
    _ = ENNReal.ofReal (∫ v, (c_ord + P.r i (x + a - (v : ℝ)) + V (x + a - (v : ℝ))) ∂ν_k) :=
          (ofReal_integral_eq_lintegral_ofReal htot_int (Eventually.of_forall fun v ↦
            add_nonneg (add_nonneg hc_ord_nn ((isRegularHoldingCost_iff.mp hr).1 _))
              (hV_nn _))).symm
    _ = ENNReal.ofReal (c_ord + expectedHoldingCost (P.r i) ν_k (x + a) +
          ∫ v, V (x + a - (v : ℝ)) ∂ν_k) := by
          congr 1
          have h1 := integral_add ((integrable_const c_ord).add hr_int) hV_int
          have h2 := integral_add (integrable_const c_ord) hr_int
          simp only [Pi.add_apply, integral_const, measureReal_def, measure_univ,
            ENNReal.toReal_one, one_smul] at h1 h2
          rw [h1, h2, expectedHoldingCost_apply]

/-- Coordinatewise stage-cost lower bound on `expectedFiniteCostENN P π x₀ N` whenever `P.c`
dominates the sum of fixed-plus-linear ordering costs over a location subset `S`. -/
theorem sum_coord_stage_le_expectedFiniteCostENN {M : ℕ} (P : InventoryProblem M)
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (x₀ : Fin M → ℝ) (N : ℕ)
    {S : Finset (Fin M)} {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hc : ∀ u : Fin M → ℝ≥0,
      ∑ i ∈ S, (K * (if 0 < (u i : ℝ) then 1 else 0) + m * (u i : ℝ)) ≤ P.c (∑ j, (u j : ℝ)))
    (hr_nn : ∀ j z, 0 ≤ P.r j z) (hr_meas : ∀ j, Measurable (P.r j)) :
    (1 / (N : ℝ≥0∞)) * ∑ i ∈ S, ∑ k : Fin N,
        ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
            m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) u w i))
          ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) ∂P.demandLaw ≤
      expectedFiniteCostENN P π x₀ N := by
  have hm_term : ∀ (i : Fin M) (k : ℕ),
      Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (k + 1) → Fin M → ℝ≥0) ↦
        ENNReal.ofReal (K * (if 0 < (p.2 (Fin.last k) i : ℝ) then 1 else 0) +
          m * (p.2 (Fin.last k) i : ℝ) + P.r i (invState x₀ (k + 1) p.2 p.1 i))) := fun i k ↦ by
    have hm_a : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (k + 1) → Fin M → ℝ≥0) ↦
        (p.2 (Fin.last k) i : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last k)).comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (((measurable_const.mul (measurable_const.ite
      (measurableSet_lt measurable_const hm_a) measurable_const)).add
      (measurable_const.mul hm_a)).add
      ((hr_meas i).comp ((measurable_pi_apply i).comp (measurable_invState_traj x₀))))
  have hpull : ∀ (i : Fin M) (k : Fin N) (w : ℕ → Fin M → ℝ≥0),
      ∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
          m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) u w i))
          ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) =
        ∫⁻ u, ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) +
          m * (u k i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1)
            (fun j ↦ u (Fin.castLE k.isLt j)) w i))
          ∂(rolloutKernel π x₀ N w) := by
    intro i k w
    have hm_cast : Measurable (fun (u : Fin N → Fin M → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
        u (Fin.castLE k.isLt j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
    have hm_u : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin M → ℝ≥0 ↦
        ENNReal.ofReal (K * (if 0 < (v (Fin.last k) i : ℝ) then 1 else 0) +
          m * (v (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) v w i))) :=
      (hm_term i k).comp (measurable_const.prodMk measurable_id)
    rw [← rolloutKernel_map_castLE_apply π x₀ k.isLt w, MeasureTheory.lintegral_map hm_u hm_cast]
    refine lintegral_congr fun u ↦ ?_
    simp only [show Fin.castLE k.isLt (Fin.last (k : ℕ)) = k by ext; simp]
  simp_rw [hpull]
  have hm_cast_pair : ∀ (i : Fin M) (k : Fin N),
      Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
        ENNReal.ofReal (K * (if 0 < (p.2 k i : ℝ) then 1 else 0) + m * (p.2 k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ p.2 (Fin.castLE k.isLt j)) p.1 i))) := by
    intro i k
    let castMap : (Fin N → Fin M → ℝ≥0) → (Fin ((k : ℕ) + 1) → Fin M → ℝ≥0) :=
      fun u j ↦ u (Fin.castLE k.isLt j)
    have hm_cast : Measurable castMap :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
    have hEq : (fun p : (ℕ → Fin M → ℝ≥0) × (Fin N → Fin M → ℝ≥0) ↦
        ENNReal.ofReal (K * (if 0 < (p.2 k i : ℝ) then 1 else 0) + m * (p.2 k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (castMap p.2) p.1 i))) =
        (fun q : (ℕ → Fin M → ℝ≥0) × (Fin ((k : ℕ) + 1) → Fin M → ℝ≥0) ↦
          ENNReal.ofReal (K * (if 0 < (q.2 (Fin.last k) i : ℝ) then 1 else 0) +
            m * (q.2 (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) q.2 q.1 i))) ∘
          fun p ↦ (p.1, castMap p.2) := by
      ext p
      dsimp only [Function.comp_apply, castMap]
      simp only [show Fin.castLE k.isLt (Fin.last (k : ℕ)) = k by ext; simp]
    exact hEq ▸ (hm_term i k).comp (measurable_fst.prodMk (hm_cast.comp measurable_snd))
  rw [Finset.sum_comm]
  have hm_outer : ∀ (k : Fin N) (i : Fin M), Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
      ∫⁻ u, ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
        P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))
        ∂(rolloutKernel π x₀ N w)) := fun k i ↦
    (hm_cast_pair i k).lintegral_kernel_prod_right'
  have hsum_w : (∑ k : Fin N, ∑ i ∈ S, ∫⁻ w, ∫⁻ u,
      ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
        P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))
        ∂(rolloutKernel π x₀ N w) ∂P.demandLaw) =
      ∫⁻ w, ∫⁻ u, ∑ k : Fin N, ∑ i ∈ S,
        ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))
        ∂(rolloutKernel π x₀ N w) ∂P.demandLaw := by
    simp_rw [← lintegral_finsetSum S fun i _ ↦ hm_outer _ i]
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦
      Finset.measurable_sum S fun i _ ↦ hm_outer k i]
    refine lintegral_congr fun w ↦ ?_
    have hm_u_k : ∀ (k : Fin N) (i : Fin M), Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦
        ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))) :=
      fun k i ↦ (hm_cast_pair i k).comp (measurable_const.prodMk measurable_id)
    simp_rw [← lintegral_finsetSum S fun i _ ↦ hm_u_k _ i]
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦
      Finset.measurable_sum S fun i _ ↦ hm_u_k k i]
  have hm_sum_w : Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦
      ∫⁻ u, ∑ k : Fin N, ∑ i ∈ S,
        ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))
        ∂(rolloutKernel π x₀ N w)) :=
    (Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum S fun i _ ↦ hm_cast_pair i k).lintegral_kernel_prod_right'
  rw [hsum_w, ← lintegral_const_mul _ hm_sum_w, expectedFiniteCostENN_def]
  refine lintegral_mono fun w ↦ ?_
  have hm_sum_u : Measurable (fun u : Fin N → Fin M → ℝ≥0 ↦
      ∑ k : Fin N, ∑ i ∈ S,
        ENNReal.ofReal (K * (if 0 < (u k i : ℝ) then 1 else 0) + m * (u k i : ℝ) +
          P.r i (invState x₀ ((k : ℕ) + 1) (fun j ↦ u (Fin.castLE k.isLt j)) w i))) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum S fun i _ ↦
        (hm_cast_pair i k).comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ hm_sum_u]
  refine lintegral_mono fun u ↦ ?_
  rw [finiteAvgCostENN_def]
  refine mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ ?_) _
  rw [stageCostENN_eq_ofReal_invState,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ add_nonneg
      (add_nonneg (by split_ifs <;> positivity) (mul_nonneg hm (NNReal.coe_nonneg _)))
      (hr_nn i _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlast : Fin.castLE k.isLt (Fin.last (k : ℕ)) = k := by ext; simp
  rw [hlast, Finset.sum_add_distrib]
  exact add_le_add (hc (u k))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ hr_nn j _)

end Disintegration

/-! ### 2. Finite-horizon Bellman verification and $(s, S)$ / base-stock optimality -/

section FiniteHorizonOptimality

private lemma expectedFiniteCostENN_congr_pol {M : ℕ} (P : InventoryProblem M)
    {π₁ π₂ : CausalPolicy M} [∀ t, IsMarkovKernel (π₁ t)] [∀ t, IsMarkovKernel (π₂ t)]
    (h : π₁ = π₂) (x₀ : Fin M → ℝ) (N : ℕ) :
    expectedFiniteCostENN P π₁ x₀ N = expectedFiniteCostENN P π₂ x₀ N := by
  subst h; rfl

private lemma invState_ge_floor {M : ℕ} (x₀ : Fin M → ℝ) (i : Fin M) {B : ℝ}
    {k : ℕ} (u : Fin k → Fin M → ℝ≥0) (w : ℕ → Fin M → ℝ≥0)
    (hw : ∀ j : Fin k, (w j i : ℝ) ≤ B) :
    x₀ i - (k : ℝ) * B ≤ invState x₀ k u w i := by
  rw [invState_apply]
  have hsum : ∑ _j : Fin k, (-B) ≤ ∑ j : Fin k, ((u j i : ℝ) - (w j i : ℝ)) :=
    Finset.sum_le_sum fun j _ ↦ by linarith [NNReal.coe_nonneg (u j i), hw j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

private lemma modifiedStage_props {r : ℝ → ℝ} {ν : Measure ℝ≥0} [IsProbabilityMeasure ν]
    (hr : IsRegularHoldingCost r) (hν : ∃ B : ℝ, ∀ᵐ w : ℝ≥0 ∂ν, (w : ℝ) ≤ B)
    (m x_min : ℝ) (hm : 0 ≤ m) :
    let L_mod := fun y ↦ expectedHoldingCost r ν y + (m + 1) * max 0 (x_min - 1 - y)
    (∀ y, 0 ≤ L_mod y) ∧
    ConvexOn ℝ Set.univ L_mod ∧
    Tendsto (fun y ↦ m * y + L_mod y) (cocompact ℝ) atTop ∧
    (∀ y ≥ x_min, L_mod y = expectedHoldingCost r ν y) := by
  intro L_mod
  have hL_nn : ∀ y, 0 ≤ expectedHoldingCost r ν y := expectedHoldingCost_nonneg hr
  have hL_conv : ConvexOn ℝ Set.univ (expectedHoldingCost r ν) :=
    expectedHoldingCost_convexOn hr hν
  have hL_lim : Tendsto (expectedHoldingCost r ν) (cocompact ℝ) atTop :=
    expectedHoldingCost_tendsto_cocompact hr hν
  have hpen_conv : ConvexOn ℝ Set.univ (fun y : ℝ ↦ (m + 1) * max 0 (x_min - 1 - y)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hmax : max 0 (x_min - 1 - (a * x + b * y)) ≤
        a * max 0 (x_min - 1 - x) + b * max 0 (x_min - 1 - y) := by
      refine max_le (by positivity) ?_
      have hid : x_min - 1 - (a * x + b * y) = a * (x_min - 1 - x) + b * (x_min - 1 - y) := by
        have hb' : b = 1 - a := by linarith
        subst hb'; ring
      rw [hid]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb)
    nlinarith
  refine ⟨fun y ↦ add_nonneg (hL_nn y) (by positivity), hL_conv.add hpen_conv, ?_, fun y hy ↦ ?_⟩
  · rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨tendsto_atBot_atTop.mpr fun A ↦ ?_, tendsto_atTop_atTop.mpr fun A ↦ ?_⟩
    · refine ⟨min (x_min - 1) ((m + 1) * (x_min - 1) - A), fun y hy ↦ ?_⟩
      have hy1 : y ≤ x_min - 1 := le_trans hy (min_le_left _ _)
      have hy2 : y ≤ (m + 1) * (x_min - 1) - A := le_trans hy (min_le_right _ _)
      dsimp only [L_mod]
      rw [max_eq_right (by linarith : 0 ≤ x_min - 1 - y)]
      linarith [hL_nn y]
    · obtain ⟨R, hR⟩ := eventually_atTop.mp
        ((hL_lim.mono_left atTop_le_cocompact).eventually (eventually_ge_atTop A))
      refine ⟨max 0 R, fun y hy ↦ ?_⟩
      have hy0 : 0 ≤ y := le_trans (le_max_left 0 R) hy
      have hyR : R ≤ y := le_trans (le_max_right 0 R) hy
      dsimp only [L_mod]
      have hpen0 : 0 ≤ (m + 1) * max 0 (x_min - 1 - y) := by positivity
      nlinarith [hR y hyR]
  · dsimp only [L_mod]
    rw [max_eq_left (by linarith : x_min - 1 - y ≤ 0), mul_zero, add_zero]

private lemma marginal_demand_props {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hprob : IsProbabilityMeasure P.demandLaw) {B : ℝ} {N : ℕ} (hN : 0 < N)
    (hB_ae : ∀ k < N, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B) :
    let ν := fun k ↦ P.demandLaw.map (fun w ↦ w k i)
    0 ≤ B ∧
    (∀ k < N, IsProbabilityMeasure (ν k)) ∧
    (∀ k < N, ∃ B' : ℝ, ∀ᵐ v : ℝ≥0 ∂(ν k), (v : ℝ) ≤ B') ∧
    (∀ k < N, ∃ M₀ : ℝ≥0, ∀ᵐ v : ℝ≥0 ∂(ν k), v ≤ M₀) := by
  intro ν
  obtain ⟨w0, hw0⟩ := (hB_ae 0 hN).exists
  have hB_nn : 0 ≤ B := (w0 0 i).coe_nonneg.trans hw0
  have hm : ∀ k, Measurable (fun w : ℕ → Fin M → ℝ≥0 ↦ w k i) := fun k ↦
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  refine ⟨hB_nn, fun k _ ↦ (Measure.isProbabilityMeasure_map_iff (hm k).aemeasurable).mpr hprob,
    fun k hk ↦ ⟨B, ?_⟩, fun k hk ↦ ⟨Real.toNNReal B, ?_⟩⟩
  · have hms : MeasurableSet {v : ℝ≥0 | (v : ℝ) ≤ B} :=
      measurableSet_le NNReal.continuous_coe.measurable measurable_const
    change ∀ᵐ v : ℝ≥0 ∂(ν k), (fun x : ℝ≥0 ↦ (x : ℝ) ≤ B) v
    exact (ae_map_iff (hm k).aemeasurable hms).mpr (hB_ae k hk)
  · have hms : MeasurableSet {v : ℝ≥0 | v ≤ Real.toNNReal B} :=
      measurableSet_le measurable_id measurable_const
    refine (ae_map_iff (hm k).aemeasurable hms).mpr ?_
    filter_upwards [hB_ae k hk] with w hw using (Real.le_toNNReal_iff_coe_le hB_nn).mpr hw

private lemma lintegral_stage_add_val_eq {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr_i : IsRegularHoldingCost (P.r i))
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] (x₀ : Fin M → ℝ)
    {n N : ℕ} (hn_lt : n < N) {V : ℝ → ℝ} (hV_cont : Continuous V) (hV_nn : ∀ z, 0 ≤ V z)
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) :
    let ν_n := P.demandLaw.map (fun w ↦ w n i)
    (∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
          m * (u (Fin.last n) i : ℝ) + P.r i (invState x₀ (n + 1) u w i))
        ∂(rolloutKernel π x₀ (n + 1) w) ∂P.demandLaw) +
      (∫⁻ w, ∫⁻ u, ENNReal.ofReal (V (invState x₀ (n + 1) u w i))
        ∂(rolloutKernel π x₀ (n + 1) w) ∂P.demandLaw) =
      ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal
          (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
            m * (u (Fin.last n) i : ℝ) +
            expectedHoldingCost (P.r i) ν_n
              (invState x₀ n (Fin.init u) w i + (u (Fin.last n) i : ℝ)) +
            ∫ v : ℝ≥0, V (invState x₀ n (Fin.init u) w i + (u (Fin.last n) i : ℝ) - (v : ℝ))
              ∂ν_n)
        ∂(rolloutKernel π x₀ (n + 1) w) ∂P.demandLaw := by
  intro ν_n
  have hm_p : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (n + 1) → Fin M → ℝ≥0) ↦
      ENNReal.ofReal (K * (if 0 < (p.2 (Fin.last n) i : ℝ) then 1 else 0) +
        m * (p.2 (Fin.last n) i : ℝ) + P.r i (invState x₀ (n + 1) p.2 p.1 i))) := by
    have hm_a : Measurable (fun p : (ℕ → Fin M → ℝ≥0) × (Fin (n + 1) → Fin M → ℝ≥0) ↦
        (p.2 (Fin.last n) i : ℝ)) :=
      NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply (Fin.last n)).comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (((measurable_const.mul (measurable_const.ite
      (measurableSet_lt measurable_const hm_a) measurable_const)).add
      (measurable_const.mul hm_a)).add
      (hr_i.measurable.comp ((measurable_pi_apply i).comp (measurable_invState_traj x₀))))
  rw [← lintegral_add_left hm_p.lintegral_kernel_prod_right']
  have hadd_w : ∀ w : ℕ → Fin M → ℝ≥0,
      (∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
          m * (u (Fin.last n) i : ℝ) + P.r i (invState x₀ (n + 1) u w i))
          ∂(rolloutKernel π x₀ (n + 1) w)) +
        (∫⁻ u, ENNReal.ofReal (V (invState x₀ (n + 1) u w i))
          ∂(rolloutKernel π x₀ (n + 1) w)) =
      ∫⁻ u, (ENNReal.ofReal (K * (if 0 < (u (Fin.last n) i : ℝ) then 1 else 0) +
          m * (u (Fin.last n) i : ℝ) + P.r i (invState x₀ (n + 1) u w i)) +
        ENNReal.ofReal (V (invState x₀ (n + 1) u w i)))
        ∂(rolloutKernel π x₀ (n + 1) w) := fun w ↦
    (lintegral_add_left (hm_p.comp (measurable_const.prodMk measurable_id)) _).symm
  simp_rw [hadd_w]
  exact lintegral_coord_step_eq P i hdem hr_i π x₀ hn_lt hV_cont hV_nn hK hm

private lemma bellman_lower_bound_coord {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr_i : IsRegularHoldingCost (P.r i))
    {K m B : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (x₀ : Fin M → ℝ) (N : ℕ)
    (hB_ae : ∀ k < N, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B)
    (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)] :
    let x_min := x₀ i - (N : ℝ) * B
    let ν := fun k ↦ P.demandLaw.map (fun w ↦ w k i)
    let L_mod := fun k y ↦
      expectedHoldingCost (P.r i) (ν k) y + (m + 1) * max 0 (x_min - 1 - y)
    ∀ n ≤ N,
      ENNReal.ofReal (bellmanVal K m 1 L_mod ν N 0 (x₀ i)) ≤
        (∑ k : Fin n, ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (K * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
            m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) u w i))
          ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) ∂P.demandLaw) +
        ∫⁻ w, ∫⁻ u,
          ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState x₀ n u w i))
          ∂(rolloutKernel π x₀ n w) ∂P.demandLaw := by
  intro x_min ν L_mod
  obtain ⟨hprob, _, _⟩ := isIndependentBoundedDemand_iff.mp hdem
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, invState_zero,
      lintegral_const, measure_univ, mul_one, le_rfl]
  obtain ⟨hB_nn, hν_prob, hν_bdd_R, hν_bdd⟩ := marginal_demand_props P i hprob hN hB_ae
  have hmod : ∀ k < N, (∀ y, 0 ≤ L_mod k y) ∧ ConvexOn ℝ Set.univ (L_mod k) ∧
      Tendsto (fun y ↦ m * y + L_mod k y) (cocompact ℝ) atTop ∧
      (∀ y ≥ x_min, L_mod k y = expectedHoldingCost (P.r i) (ν k) y) := fun k hk ↦ by
    have := hν_prob k hk
    exact modifiedStage_props hr_i (hν_bdd_R k hk) m x_min hm
  obtain ⟨_, hV_C, hV_nn, h_opt⟩ := bellmanVal_finite_horizon_sS_optimality
    (K := K) (m := m) (β := 1) (L := L_mod) (ν := ν) (N := N) hK hm ⟨zero_le_one, le_rfl⟩
    (fun k hk ↦ (hmod k hk).1) (fun k hk ↦ (hmod k hk).2.1) (fun k hk ↦ (hmod k hk).2.2.1)
    hν_prob hν_bdd
  intro n hn
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have h0 : ∀ (w : ℕ → Fin M → ℝ≥0) (u : Fin 0 → Fin M → ℝ≥0),
        invState x₀ 0 u w i = x₀ i := fun _ _ ↦ by rw [invState_zero]
    simp_rw [h0, lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
    exact le_rfl
  | succ n ih =>
    have hn_lt : n < N := hn
    refine (ih hn_lt.le).trans ?_
    rw [Fin.sum_univ_castSucc, add_assoc]
    refine add_le_add le_rfl ?_
    simp only [Fin.val_last]
    have hm_init : Measurable (@Fin.init n (fun _ ↦ (Fin M → ℝ≥0))) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hpull_V : ∀ w : ℕ → Fin M → ℝ≥0,
        ∫⁻ u, ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState x₀ n u w i))
            ∂(rolloutKernel π x₀ n w) =
          ∫⁻ v, ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState x₀ n (Fin.init v) w i))
            ∂(rolloutKernel π x₀ (n + 1) w) := fun w ↦ by
      have hm_u : Measurable (fun u : Fin n → Fin M → ℝ≥0 ↦
          ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState x₀ n u w i))) :=
        ENNReal.measurable_ofReal.comp ((hV_C n hn_lt.le).measurable.comp
          ((measurable_pi_apply i).comp
            ((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id))))
      rw [← rolloutKernel_restrict_apply_eq π x₀ n w, MeasureTheory.lintegral_map hm_u hm_init]
    simp_rw [hpull_V]
    rw [lintegral_stage_add_val_eq P i hdem hr_i π x₀ hn_lt (hV_C (n + 1) hn)
      (hV_nn (n + 1) hn) hK hm]
    have hae_past : ∀ᵐ w ∂P.demandLaw, ∀ j : Fin n, (w j i : ℝ) ≤ B := by
      rw [ae_all_iff]; intro j; exact hB_ae j (lt_trans j.isLt hn_lt)
    refine lintegral_mono_ae ?_
    filter_upwards [hae_past] with w hw
    refine lintegral_mono fun v ↦ ENNReal.ofReal_le_ofReal ?_
    set x := invState x₀ n (Fin.init v) w i
    set a := (v (Fin.last n) i : ℝ)
    have hx_ge : x_min ≤ x := by
      have h1 := invState_ge_floor x₀ i (Fin.init v) w hw
      have h2 : (n : ℝ) * B ≤ (N : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le) hB_nn
      dsimp only [x_min, x]; linarith
    have ha_nn : 0 ≤ a := NNReal.coe_nonneg _
    have hz_ge : x_min ≤ x + a := by linarith
    obtain ⟨s_n, S_n, _, hopt_n⟩ := h_opt n hn_lt
    have hstep := (hopt_n x).2.2 (x + a) (by linarith)
    rw [(hmod n hn_lt).2.2.2 (x + a) hz_ge, one_mul, add_sub_cancel_left] at hstep
    have hif : (if x < x + a then K else 0) = K * (if 0 < a then 1 else 0) := by
      by_cases ha0 : 0 < a
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by linarith)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h ha0).elim), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (ha0 (by linarith)).elim),
          ite_eq_right_iff.mpr (fun h ↦ (ha0 h).elim), mul_zero]
    rw [hif] at hstep
    exact hstep

private lemma bellman_eq_det_sS (P : InventoryProblem 1)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr : IsRegularHoldingCost (P.r 0))
    {K m B : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (x₀ : ℝ) (N : ℕ)
    (hB_ae : ∀ k < N, ∀ᵐ w ∂P.demandLaw, (w k 0 : ℝ) ≤ B)
    (s S : ℕ → ℝ) (hsS : ∀ k, s k ≤ S k)
    (hatt : ∀ k < N, ∀ x ≥ x₀ - (N : ℝ) * B,
      let y := if x < s k then S k else x
      let x_min := x₀ - (N : ℝ) * B
      let ν := fun t ↦ P.demandLaw.map (fun w ↦ w t 0)
      let L_mod := fun t z ↦
        expectedHoldingCost (P.r 0) (ν t) z + (m + 1) * max 0 (x_min - 1 - z)
      bellmanVal K m 1 L_mod ν N k x =
        (if x < y then K else 0) + m * (y - x) + L_mod k y +
          ∫ v : ℝ≥0, bellmanVal K m 1 L_mod ν N (k + 1) (y - (v : ℝ)) ∂(ν k)) :
    let x_min := x₀ - (N : ℝ) * B
    let ν := fun t ↦ P.demandLaw.map (fun w ↦ w t 0)
    let L_mod := fun t z ↦
      expectedHoldingCost (P.r 0) (ν t) z + (m + 1) * max 0 (x_min - 1 - z)
    ∀ n ≤ N,
      (∑ k : Fin n, ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
          m * (u (Fin.last k) 0 : ℝ) + P.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
        ∂(rolloutKernel (sSPolicy s S).toMulti.toCausal (fun _ ↦ x₀) ((k : ℕ) + 1) w)
        ∂P.demandLaw) +
      ∫⁻ w, ∫⁻ u,
        ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState (fun _ ↦ x₀) n u w 0))
        ∂(rolloutKernel (sSPolicy s S).toMulti.toCausal (fun _ ↦ x₀) n w) ∂P.demandLaw =
      ENNReal.ofReal (bellmanVal K m 1 L_mod ν N 0 x₀) := by
  intro x_min ν L_mod
  obtain ⟨hprob, _, _⟩ := isIndependentBoundedDemand_iff.mp hdem
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro n hn
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, invState_zero,
      lintegral_const, measure_univ, mul_one]
  obtain ⟨hB_nn, hν_prob, hν_bdd_R, hν_bdd⟩ := marginal_demand_props P 0 hprob hN hB_ae
  have hmod : ∀ k < N, (∀ y, 0 ≤ L_mod k y) ∧ ConvexOn ℝ Set.univ (L_mod k) ∧
      Tendsto (fun y ↦ m * y + L_mod k y) (cocompact ℝ) atTop ∧
      (∀ y ≥ x_min, L_mod k y = expectedHoldingCost (P.r 0) (ν k) y) := fun k hk ↦ by
    have := hν_prob k hk
    exact modifiedStage_props hr (hν_bdd_R k hk) m x_min hm
  obtain ⟨_, hV_C, hV_nn, _⟩ := bellmanVal_finite_horizon_sS_optimality
    (K := K) (m := m) (β := 1) (L := L_mod) (ν := ν) (N := N) hK hm ⟨zero_le_one, le_rfl⟩
    (fun k hk ↦ (hmod k hk).1) (fun k hk ↦ (hmod k hk).2.1) (fun k hk ↦ (hmod k hk).2.2.1)
    hν_prob hν_bdd
  set π_sS := (sSPolicy s S).toMulti.toCausal
  let f : (k : ℕ) → (Fin 1 → ℝ) → (Fin k → Fin 1 → ℝ≥0) → (Fin 1 → ℝ≥0) :=
    fun k x _ _ ↦ sSFeedback s S k (x 0)
  have hf_m : ∀ k, Measurable (fun (x : Fin 1 → ℝ) (_ : Fin 1) ↦ sSFeedback s S k (x 0)) :=
    fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_sSFeedback s S k).comp (measurable_pi_apply 0)
  have hf : ∀ k, Measurable (Function.uncurry (f k)) := fun k ↦ (hf_m k).comp measurable_fst
  have hpol : π_sS = deterministicCausalPolicy f hf := by
    dsimp only [π_sS]
    rw [sSPolicy_toMulti_eq_deterministic s S hf_m, deterministicMarkovPolicy_toCausal _ hf_m hf]
  intro n hn
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    have h0 : ∀ (w : ℕ → Fin 1 → ℝ≥0) (u : Fin 0 → Fin 1 → ℝ≥0),
        invState (fun _ ↦ x₀) 0 u w 0 = x₀ := fun _ _ ↦ by rw [invState_zero]
    simp_rw [h0, lintegral_const, measure_univ, mul_one, lintegral_const, measure_univ, mul_one]
  | succ n ih =>
    have hn_lt : n < N := hn
    rw [Fin.sum_univ_castSucc, add_assoc, ← ih hn_lt.le]
    congr 1
    simp only [Fin.val_last]
    have hm_init : Measurable (@Fin.init n (fun _ ↦ (Fin 1 → ℝ≥0))) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc
    have hpull_V : ∀ w : ℕ → Fin 1 → ℝ≥0,
        ∫⁻ u, ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState (fun _ ↦ x₀) n u w 0))
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) n w) =
          ∫⁻ v, ENNReal.ofReal
              (bellmanVal K m 1 L_mod ν N n (invState (fun _ ↦ x₀) n (Fin.init v) w 0))
            ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w) := fun w ↦ by
      have hm_u : Measurable (fun u : Fin n → Fin 1 → ℝ≥0 ↦
          ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n (invState (fun _ ↦ x₀) n u w 0))) :=
        ENNReal.measurable_ofReal.comp ((hV_C n hn_lt.le).measurable.comp
          ((measurable_pi_apply 0).comp
            ((measurable_invState_pair w).comp (measurable_const.prodMk measurable_id))))
      rw [← rolloutKernel_restrict_apply_eq π_sS (fun _ ↦ x₀) n w,
        MeasureTheory.lintegral_map hm_u hm_init]
    rw [lintegral_stage_add_val_eq P 0 hdem hr π_sS (fun _ ↦ x₀) hn_lt (hV_C (n + 1) hn)
      (hV_nn (n + 1) hn) hK hm]
    refine (?_ : _ = ∫⁻ w, ∫⁻ v, ENNReal.ofReal
        (bellmanVal K m 1 L_mod ν N n (invState (fun _ ↦ x₀) n (Fin.init v) w 0))
        ∂(rolloutKernel π_sS (fun _ ↦ x₀) (n + 1) w) ∂P.demandLaw).trans
      (lintegral_congr fun w ↦ (hpull_V w).symm)
    have hae_past : ∀ᵐ w ∂P.demandLaw, ∀ j : Fin n, (w j 0 : ℝ) ≤ B := by
      rw [ae_all_iff]; intro j; exact hB_ae j (lt_trans j.isLt hn_lt)
    refine lintegral_congr_ae ?_
    filter_upwards [hae_past] with w hw
    have hm_lhs : Measurable (fun v : Fin (n + 1) → Fin 1 → ℝ≥0 ↦
        ENNReal.ofReal (K * (if 0 < (v (Fin.last n) 0 : ℝ) then 1 else 0) +
          m * (v (Fin.last n) 0 : ℝ) +
          expectedHoldingCost (P.r 0) (ν n)
            (invState (fun _ ↦ x₀) n (Fin.init v) w 0 + (v (Fin.last n) 0 : ℝ)) +
          ∫ u', bellmanVal K m 1 L_mod ν N (n + 1)
            (invState (fun _ ↦ x₀) n (Fin.init v) w 0 + (v (Fin.last n) 0 : ℝ) - (u' : ℝ))
            ∂(ν n))) := by
      have := hν_prob n hn_lt
      have hm_x : Measurable (fun v : Fin (n + 1) → Fin 1 → ℝ≥0 ↦
          invState (fun _ ↦ x₀) n (Fin.init v) w 0) :=
        (measurable_pi_apply 0).comp ((measurable_invState_pair w).comp
          (measurable_const.prodMk hm_init))
      have hm_a : Measurable (fun v : Fin (n + 1) → Fin 1 → ℝ≥0 ↦ (v (Fin.last n) 0 : ℝ)) :=
        NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply 0).comp (measurable_pi_apply (Fin.last n)))
      have hc1 : Continuous (expectedHoldingCost (P.r 0) (ν n)) :=
        expectedHoldingCost_continuous hr (hν_bdd_R n hn_lt)
      have hc2 : Continuous (fun y ↦ ∫ u', bellmanVal K m 1 L_mod ν N (n + 1) (y - (u' : ℝ))
          ∂(ν n)) := continuous_integral_sub (ν n) (hV_C (n + 1) hn) (hν_bdd n hn_lt)
      exact ENNReal.measurable_ofReal.comp ((((measurable_const.mul (measurable_const.ite
        (measurableSet_lt measurable_const hm_a) measurable_const)).add
        (measurable_const.mul hm_a)).add (hc1.measurable.comp (hm_x.add hm_a))).add
        (hc2.measurable.comp (hm_x.add hm_a)))
    have hm_rhs : Measurable (fun v : Fin (n + 1) → Fin 1 → ℝ≥0 ↦
        ENNReal.ofReal (bellmanVal K m 1 L_mod ν N n
          (invState (fun _ ↦ x₀) n (Fin.init v) w 0))) :=
      ENNReal.measurable_ofReal.comp ((hV_C n hn_lt.le).measurable.comp
        ((measurable_pi_apply 0).comp ((measurable_invState_pair w).comp
          (measurable_const.prodMk hm_init))))
    rw [rolloutKernel_congr hpol (fun _ ↦ x₀) (n + 1),
      rolloutKernel_deterministic f hf (fun _ ↦ x₀) (n + 1) w,
      lintegral_dirac' _ hm_lhs, lintegral_dirac' _ hm_rhs]
    set u_det := deterministicTrajectory f (fun _ ↦ x₀) n w
    have hinit_eq : Fin.init (deterministicTrajectory f (fun _ ↦ x₀) (n + 1) w) = u_det := by
      rw [deterministicTrajectory_succ, Fin.init_snoc]
    have hlast_eq : deterministicTrajectory f (fun _ ↦ x₀) (n + 1) w (Fin.last n) 0 =
        sSFeedback s S n (invState (fun _ ↦ x₀) n u_det w 0) := by
      rw [deterministicTrajectory_succ, Fin.snoc_last]
    rw [hinit_eq, hlast_eq]
    set x := invState (fun _ ↦ x₀) n u_det w 0
    have hx_ge : x_min ≤ x := by
      have h1 := invState_ge_floor (fun _ : Fin 1 ↦ x₀) 0 u_det w hw
      have h2 : (n : ℝ) * B ≤ (N : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn_lt.le) hB_nn
      dsimp only [x_min, x] at *; linarith
    set y := if x < s n then S n else x
    have ha_eq : x + (sSFeedback s S n x : ℝ) = y := by
      dsimp only [y]; rw [sSFeedback_apply]
      split_ifs with hlt
      · rw [Real.coe_toNNReal _ (by linarith [hsS n])]; ring
      · simp
    have hy_ge : x_min ≤ y := by
      dsimp only [y]; split_ifs with hlt
      · linarith [hsS n]
      · exact hx_ge
    have hsub : (sSFeedback s S n x : ℝ) = y - x := by linarith [ha_eq]
    have hif : K * (if 0 < (sSFeedback s S n x : ℝ) then 1 else 0) =
        if x < y then K else 0 := by
      rw [hsub]
      by_cases hxy : x < y
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h (sub_pos.mpr hxy)).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hxy).elim), mul_one]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hxy (sub_pos.mp h)).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hxy h).elim), mul_zero]
    rw [ha_eq, hif, hsub, ← (hmod n hn_lt).2.2.2 y hy_ge]
    exact congrArg ENNReal.ofReal (hatt n hn_lt x hx_ge).symm

private lemma single_loc_finite_bellman_thresholds (P_loc : InventoryProblem 1)
    (hdem_loc : IsIndependentBoundedDemand P_loc.demandLaw) (hr : IsRegularHoldingCost (P_loc.r 0))
    {K m B : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hc_loc : P_loc.c = fun z ↦ K * (if 0 < z then 1 else 0) + m * z)
    (x₀ : ℝ) {N : ℕ} (hN : 0 < N)
    (hB_loc : ∀ k < N, ∀ᵐ w' ∂P_loc.demandLaw, (w' k 0 : ℝ) ≤ B) :
    let x_min := x₀ - (N : ℝ) * B
    let ν := fun k ↦ P_loc.demandLaw.map (fun w' ↦ w' k 0)
    let L_mod := fun k y ↦
      expectedHoldingCost (P_loc.r 0) (ν k) y + (m + 1) * max 0 (x_min - 1 - y)
    ∃ s S : ℕ → ℝ, (∀ k, s k ≤ S k) ∧
      expectedFiniteCostENN P_loc (sSPolicy s S).toMulti.toCausal (fun _ ↦ x₀) N =
        (1 / (N : ℝ≥0∞)) * ENNReal.ofReal (bellmanVal K m 1 L_mod ν N 0 x₀) ∧
      (K = 0 →
        expectedFiniteCostENN P_loc (baseStockPolicy S).toMulti.toCausal (fun _ ↦ x₀) N =
          (1 / (N : ℝ≥0∞)) * ENNReal.ofReal (bellmanVal K m 1 L_mod ν N 0 x₀)) := by
  intro x_min ν L_mod
  obtain ⟨hprob, _, _⟩ := isIndependentBoundedDemand_iff.mp hdem_loc
  obtain ⟨_, hν_prob, hν_bdd_R, hν_bdd⟩ := marginal_demand_props P_loc 0 hprob hN hB_loc
  have hmod : ∀ k < N, (∀ y, 0 ≤ L_mod k y) ∧ ConvexOn ℝ Set.univ (L_mod k) ∧
      Tendsto (fun y ↦ m * y + L_mod k y) (cocompact ℝ) atTop ∧
      (∀ y ≥ x_min, L_mod k y = expectedHoldingCost (P_loc.r 0) (ν k) y) := fun k hk ↦ by
    have := hν_prob k hk
    exact modifiedStage_props hr (hν_bdd_R k hk) m x_min hm
  obtain ⟨_, _, _, h_opt⟩ := bellmanVal_finite_horizon_sS_optimality
    (K := K) (m := m) (β := 1) (L := L_mod) (ν := ν) (N := N) hK hm ⟨zero_le_one, le_rfl⟩
    (fun k hk ↦ (hmod k hk).1) (fun k hk ↦ (hmod k hk).2.1) (fun k hk ↦ (hmod k hk).2.2.1)
    hν_prob hν_bdd
  classical
  let s : ℕ → ℝ := fun k ↦ if hk : k < N then (h_opt k hk).choose else 0
  let S : ℕ → ℝ := fun k ↦ if hk : k < N then (h_opt k hk).choose_spec.choose else 0
  have hsS : ∀ k, s k ≤ S k := fun k ↦ by
    dsimp only [s, S]; split_ifs with hk
    · exact (h_opt k hk).choose_spec.choose_spec.1
    · exact le_rfl
  have heval : ∀ (s' S' : ℕ → ℝ), (∀ k, s' k ≤ S' k) →
      (∀ k < N, ∀ x ≥ x_min,
        let y := if x < s' k then S' k else x
        bellmanVal K m 1 L_mod ν N k x =
          (if x < y then K else 0) + m * (y - x) + L_mod k y +
            ∫ v : ℝ≥0, bellmanVal K m 1 L_mod ν N (k + 1) (y - (v : ℝ)) ∂(ν k)) →
      expectedFiniteCostENN P_loc (sSPolicy s' S').toMulti.toCausal (fun _ ↦ x₀) N =
        (1 / (N : ℝ≥0∞)) * ENNReal.ofReal (bellmanVal K m 1 L_mod ν N 0 x₀) := by
    intro s' S' hsS' hatt'
    have heqN := bellman_eq_det_sS P_loc hdem_loc hr hK hm x₀ N hB_loc s' S' hsS' hatt' N le_rfl
    simp only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, add_zero] at heqN
    have hle := sum_coord_stage_le_expectedFiniteCostENN P_loc
      (sSPolicy s' S').toMulti.toCausal (fun _ ↦ x₀) N (S := {0}) hK hm
      (fun u ↦ by simp [hc_loc])
      (fun j z ↦ by rw [Subsingleton.elim j 0]; exact (isRegularHoldingCost_iff.mp hr).1 z)
      (fun j ↦ by rw [Subsingleton.elim j 0]; exact hr.measurable)
    simp only [Finset.sum_singleton] at hle
    refine le_antisymm ?_ (by rw [← heqN]; exact hle)
    rw [← heqN, expectedFiniteCostENN_def]
    have hc_meas : Measurable P_loc.c := by
      rw [hc_loc]
      exact (isRegularOrderingCost_iff.mp (isRegularOrderingCost_fixedPlusLinear hK hm)).2.1
    have hr_meas : ∀ j, Measurable (P_loc.r j) := fun j ↦ by
      rw [Subsingleton.elim j 0]; exact hr.measurable
    have hpull : ∀ (k : Fin N) (w : ℕ → Fin 1 → ℝ≥0),
        ∫⁻ u, ENNReal.ofReal (K * (if 0 < (u (Fin.last k) 0 : ℝ) then 1 else 0) +
            m * (u (Fin.last k) 0 : ℝ) + P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) u w 0))
            ∂(rolloutKernel (sSPolicy s' S').toMulti.toCausal (fun _ ↦ x₀) ((k : ℕ) + 1) w) =
          ∫⁻ u, stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w
            ∂(rolloutKernel (sSPolicy s' S').toMulti.toCausal (fun _ ↦ x₀) N w) := fun k w ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      have hm_u : Measurable (fun v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0 ↦
          stageCostENN P_loc (fun _ ↦ x₀) k v w) :=
        (measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
          (measurable_id.prodMk measurable_const)
      have hstg_eq : ∀ v : Fin ((k : ℕ) + 1) → Fin 1 → ℝ≥0,
          ENNReal.ofReal (K * (if 0 < (v (Fin.last k) 0 : ℝ) then 1 else 0) +
            m * (v (Fin.last k) 0 : ℝ) + P_loc.r 0 (invState (fun _ ↦ x₀) ((k : ℕ) + 1) v w 0)) =
          stageCostENN P_loc (fun _ ↦ x₀) k v w := fun v ↦ by
        rw [stageCostENN_eq_ofReal_invState]
        simp [hc_loc]
      simp_rw [hstg_eq]
      rw [← rolloutKernel_map_castLE_apply _ _ k.isLt w, MeasureTheory.lintegral_map hm_u hm_cast]
    simp_rw [hpull]
    have hm_outer : ∀ k : Fin N, Measurable (fun w : ℕ → Fin 1 → ℝ≥0 ↦
        ∫⁻ u, stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w
          ∂(rolloutKernel (sSPolicy s' S').toMulti.toCausal (fun _ ↦ x₀) N w)) := fun k ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      exact ((measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
        ((hm_cast.comp measurable_snd).prodMk measurable_fst)).lintegral_kernel_prod_right'
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_outer k,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦ hm_outer k)]
    refine lintegral_mono fun w ↦ ?_
    have hm_in : ∀ k : Fin N, Measurable (fun u : Fin N → Fin 1 → ℝ≥0 ↦
        stageCostENN P_loc (fun _ ↦ x₀) k (fun j ↦ u (Fin.castLE k.isLt j)) w) := fun k ↦ by
      have hm_cast : Measurable (fun (u : Fin N → Fin 1 → ℝ≥0) (j : Fin ((k : ℕ) + 1)) ↦
          u (Fin.castLE k.isLt j)) :=
        measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE k.isLt j)
      exact (measurable_stageCostENN P_loc (fun _ ↦ x₀) k hc_meas hr_meas).comp
        (hm_cast.prodMk measurable_const)
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hm_in k,
      ← lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun k _ ↦ hm_in k)]
    simp_rw [finiteAvgCostENN_def]
    exact le_rfl
  refine ⟨s, S, hsS, heval s S hsS fun k hk x _ ↦ ?_, fun hK0 ↦ ?_⟩
  · have hspec := (h_opt k hk).choose_spec.choose_spec.2 x
    simp only [s, S, hk, ↓reduceDIte] at hspec ⊢
    simpa only [one_mul] using hspec.2.1
  · rw [expectedFiniteCostENN_congr_pol P_loc
      (congrArg MarkovPolicy.toCausal (congrArg SingleMarkovPolicy.toMulti (sSPolicy_self S).symm))
      (fun _ ↦ x₀) N]
    refine heval S S (fun _ ↦ le_rfl) fun k hk x _ ↦ ?_
    subst hK0
    have hsS_k : s k ≤ S k := hsS k
    have hcs : (h_opt k hk).choose = s k := by simp [s, hk]
    have hcS : (h_opt k hk).choose_spec.choose = S k := by simp [S, hk]
    have hspec_x := (h_opt k hk).choose_spec.choose_spec.2 x
    dsimp only at hspec_x ⊢
    rw [hcS, hcs] at hspec_x
    simp only [ite_self, zero_add, one_mul] at hspec_x ⊢
    by_cases hxs : x < s k
    · have hxS : x < S k := lt_of_lt_of_le hxs hsS_k
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxs).elim] at hspec_x
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxS).elim]
      exact hspec_x.2.1
    · rw [ite_eq_right_iff.mpr fun h ↦ (hxs h).elim] at hspec_x
      by_cases hxS : x < S k
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxS).elim]
        refine le_antisymm (hspec_x.2.2 (S k) hxS.le) ?_
        have hlow := (h_opt k hk).choose_spec.choose_spec.2 (s k - 1)
        dsimp only at hlow
        rw [hcS, hcs, ite_eq_left_iff.mpr fun h ↦ (h (by linarith : s k - 1 < s k)).elim] at hlow
        simp only [ite_self, zero_add, one_mul] at hlow
        have hle_x := hlow.2.2 x (by linarith)
        linarith [hlow.2.1, hspec_x.2.1]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hxS h).elim]
        exact hspec_x.2.1

/-- Finite-horizon Scarf `(s, S)` optimality and multi-location coordinate lower bound:
for any `M`-location problem `P` with independent bounded demands, regular holding cost at
location `i`, `0 ≤ K`, `0 ≤ m`, initial state `x₀`, and horizon `N`, there exist thresholds
`s, S : ℕ → ℝ` with `s k ≤ S k` such that `(sSPolicy s S).toMulti.toCausal` attains the optimal
single-location cost on `P.loc i` under ordering cost `K * 1_{z > 0} + m * z`, and every
`M`-location causal Markov policy `π` on any problem `Q` whose stage ordering cost dominates
location `i`'s fixed-plus-linear ordering cost incurs expected cost at least as large. -/
theorem exists_finite_optimal_sSPolicy {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr_i : IsRegularHoldingCost (P.r i))
    {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m) (x₀ : Fin M → ℝ) (N : ℕ) :
    let P_loc : InventoryProblem 1 :=
      { P.loc i with c := fun z ↦ K * (if 0 < z then 1 else 0) + m * z }
    ∃ s S : ℕ → ℝ, (∀ k, s k ≤ S k) ∧
      (∀ (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedFiniteCostENN P_loc (sSPolicy s S).toMulti.toCausal (fun _ ↦ x₀ i) N ≤
          expectedFiniteCostENN P_loc π' (fun _ ↦ x₀ i) N) ∧
      (∀ (Q : InventoryProblem M),
        (∀ u : Fin M → ℝ≥0, K * (if 0 < (u i : ℝ) then 1 else 0) + m * (u i : ℝ) ≤
          Q.c (∑ j, (u j : ℝ))) →
        (∀ j z, 0 ≤ Q.r j z) → (∀ j, Measurable (Q.r j)) →
        Q.r i = P.r i → Q.demandLaw = P.demandLaw →
        ∀ (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)],
          expectedFiniteCostENN P_loc (sSPolicy s S).toMulti.toCausal (fun _ ↦ x₀ i) N ≤
            expectedFiniteCostENN Q π x₀ N) := by
  intro P_loc
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦ by simp,
      fun _ _ _ _ _ _ _ _ ↦ by simp⟩
  obtain ⟨B_raw, hB_le⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N) |>.2
  set B : ℝ := max 0 B_raw
  have hB_ae : ∀ k < N, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B := fun k hk ↦ by
    filter_upwards [hB_le k hk i] with w hw using hw.trans (le_max_right 0 B_raw)
  have hm_proj : Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply k)
  have hd_loc : P_loc.demandLaw = (P.loc i).demandLaw := rfl
  have hr_loc : ∀ j, P_loc.r j = P.r i := fun j ↦ by
    change (P.loc i).r j = P.r i; exact congrFun (InventoryProblem.loc_r P i) j
  have hB_loc : ∀ k < N, ∀ᵐ w' ∂P_loc.demandLaw, (w' k 0 : ℝ) ≤ B := fun k hk ↦ by
    have hms : MeasurableSet {w' : ℕ → Fin 1 → ℝ≥0 | (w' k 0 : ℝ) ≤ B} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply k))) measurable_const
    rw [hd_loc, InventoryProblem.loc_demandLaw]
    exact (ae_map_iff hm_proj.aemeasurable hms).mpr (hB_ae k hk)
  have hdem_loc : IsIndependentBoundedDemand P_loc.demandLaw := by
    rw [hd_loc]; exact isIndependentBoundedDemand_loc P i hdem
  have hr_loc0 : IsRegularHoldingCost (P_loc.r 0) := by rw [hr_loc 0]; exact hr_i
  obtain ⟨s, S, hsS, hcost_sS, _⟩ := single_loc_finite_bellman_thresholds P_loc hdem_loc
    hr_loc0 hK hm rfl (x₀ i) hN hB_loc
  have hν_eq : (fun k ↦ P_loc.demandLaw.map (fun w' ↦ w' k 0)) =
      fun k ↦ P.demandLaw.map (fun w ↦ w k i) := by
    ext1 k
    have hm_ev : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' k 0) :=
      (measurable_pi_apply 0).comp (measurable_pi_apply k)
    rw [hd_loc, InventoryProblem.loc_demandLaw, Measure.map_map hm_ev hm_proj]
    rfl
  refine ⟨s, S, hsS, fun π' _ ↦ ?_, fun Q hc_Q hr_Q_nn hr_Q_meas hri_eq hd_eq π _ ↦ ?_⟩
  · rw [hcost_sS]
    have hlow := bellman_lower_bound_coord P_loc 0 hdem_loc hr_loc0
      hK hm (fun _ ↦ x₀ i) N hB_loc π' N le_rfl
    simp only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, add_zero] at hlow
    refine (mul_le_mul_right hlow (1 / (N : ℝ≥0∞))).trans ?_
    simpa only [Finset.sum_singleton] using
      sum_coord_stage_le_expectedFiniteCostENN P_loc π' (fun _ ↦ x₀ i) N (S := {0}) hK hm
        (fun u ↦ by simp [P_loc])
        (fun j z ↦ by rw [hr_loc j]; exact (isRegularHoldingCost_iff.mp hr_i).1 z)
        (fun j ↦ by rw [hr_loc j]; exact hr_i.measurable)
  · rw [hcost_sS]
    have hdem_Q : IsIndependentBoundedDemand Q.demandLaw := by rwa [hd_eq]
    have hr_Qi : IsRegularHoldingCost (Q.r i) := by rwa [hri_eq]
    have hB_Q : ∀ k < N, ∀ᵐ w ∂Q.demandLaw, (w k i : ℝ) ≤ B := by rw [hd_eq]; exact hB_ae
    have hlow := bellman_lower_bound_coord Q i hdem_Q hr_Qi hK hm x₀ N hB_Q π N le_rfl
    simp only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, add_zero] at hlow
    have hνQ : (fun k ↦ Q.demandLaw.map (fun w ↦ w k i)) =
        fun k ↦ P_loc.demandLaw.map (fun w' ↦ w' k 0) := by
      rw [hν_eq]; ext1 k; rw [hd_eq]
    have hLQ : (fun k y ↦ expectedHoldingCost (Q.r i) (Q.demandLaw.map (fun w ↦ w k i)) y +
        (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y)) =
        fun k y ↦ expectedHoldingCost (P_loc.r 0) (P_loc.demandLaw.map (fun w' ↦ w' k 0)) y +
          (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y) := by
      funext k y
      rw [hri_eq, ← hr_loc 0, congrFun hνQ k]
    have hV_eq : bellmanVal K m 1
        (fun k y ↦ expectedHoldingCost (Q.r i) (Q.demandLaw.map (fun w ↦ w k i)) y +
          (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y))
        (fun k ↦ Q.demandLaw.map (fun w ↦ w k i)) N 0 (x₀ i) =
        bellmanVal K m 1
        (fun k y ↦ expectedHoldingCost (P_loc.r 0) (P_loc.demandLaw.map (fun w' ↦ w' k 0)) y +
          (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y))
        (fun k ↦ P_loc.demandLaw.map (fun w' ↦ w' k 0)) N 0 (x₀ i) := by
      rw [hLQ, hνQ]
    rw [hV_eq] at hlow
    refine (mul_le_mul_right hlow (1 / (N : ℝ≥0∞))).trans ?_
    simpa only [Finset.sum_singleton] using
      sum_coord_stage_le_expectedFiniteCostENN Q π x₀ N (S := {i}) hK hm
        (fun u ↦ by simpa only [Finset.sum_singleton] using hc_Q u) hr_Q_nn hr_Q_meas

/-- Finite-horizon single-location base-stock optimality when `K = 0` (`c(z) = m * z`):
there exists `S : ℕ → ℝ` such that `(baseStockPolicy S).toMulti.toCausal` attains the optimal
finite-horizon expected cost on `P.loc i`. -/
theorem exists_finite_optimal_baseStockPolicy {M : ℕ} (P : InventoryProblem M) (i : Fin M)
    (hdem : IsIndependentBoundedDemand P.demandLaw) (hr_i : IsRegularHoldingCost (P.r i))
    {m : ℝ} (hm : 0 ≤ m) (x₀ : Fin M → ℝ) (N : ℕ) :
    let P_loc : InventoryProblem 1 := { P.loc i with c := fun z ↦ m * z }
    ∃ S : ℕ → ℝ,
      ∀ (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedFiniteCostENN P_loc (baseStockPolicy S).toMulti.toCausal (fun _ ↦ x₀ i) N ≤
          expectedFiniteCostENN P_loc π' (fun _ ↦ x₀ i) N := by
  intro P_loc
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩
  obtain ⟨B_raw, hB_le⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N) |>.2
  set B : ℝ := max 0 B_raw
  have hB_ae : ∀ k < N, ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B := fun k hk ↦ by
    filter_upwards [hB_le k hk i] with w hw using hw.trans (le_max_right 0 B_raw)
  have hm_proj : Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply k)
  let P_loc0 : InventoryProblem 1 :=
    { P.loc i with c := fun z ↦ (0 : ℝ) * (if 0 < z then 1 else 0) + m * z }
  have hP0_eq : ∀ (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
      expectedFiniteCostENN P_loc π' (fun _ ↦ x₀ i) N =
        expectedFiniteCostENN P_loc0 π' (fun _ ↦ x₀ i) N := fun π' _ ↦
    (expectedFiniteCostENN_mono_ordering P_loc P_loc0 π' _ N (fun _ _ ↦ by simp [P_loc, P_loc0])
      rfl rfl).antisymm
      (expectedFiniteCostENN_mono_ordering P_loc0 P_loc π' _ N (fun _ _ ↦ by simp [P_loc, P_loc0])
        rfl rfl)
  have hd_loc0 : P_loc0.demandLaw = (P.loc i).demandLaw := rfl
  have hr_loc0 : ∀ j, P_loc0.r j = P.r i := fun j ↦ by
    change (P.loc i).r j = P.r i; exact congrFun (InventoryProblem.loc_r P i) j
  have hB_loc : ∀ k < N, ∀ᵐ w' ∂P_loc0.demandLaw, (w' k 0 : ℝ) ≤ B := fun k hk ↦ by
    have hms : MeasurableSet {w' : ℕ → Fin 1 → ℝ≥0 | (w' k 0 : ℝ) ≤ B} :=
      measurableSet_le (NNReal.continuous_coe.measurable.comp
        ((measurable_pi_apply 0).comp (measurable_pi_apply k))) measurable_const
    rw [hd_loc0, InventoryProblem.loc_demandLaw]
    exact (ae_map_iff hm_proj.aemeasurable hms).mpr (hB_ae k hk)
  have hdem_loc : IsIndependentBoundedDemand P_loc0.demandLaw := by
    rw [hd_loc0]; exact isIndependentBoundedDemand_loc P i hdem
  have hr0 : IsRegularHoldingCost (P_loc0.r 0) := by rw [hr_loc0 0]; exact hr_i
  obtain ⟨_, S, _, _, hcost_bs⟩ := single_loc_finite_bellman_thresholds P_loc0 hdem_loc
    hr0 le_rfl hm rfl (x₀ i) hN hB_loc
  refine ⟨S, fun π' _ ↦ ?_⟩
  rw [hP0_eq, hP0_eq, hcost_bs rfl]
  have hlow := bellman_lower_bound_coord P_loc0 0 hdem_loc hr0
    le_rfl hm (fun _ ↦ x₀ i) N hB_loc π' N le_rfl
  simp only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, add_zero] at hlow
  refine (mul_le_mul_right hlow (1 / (N : ℝ≥0∞))).trans ?_
  simpa only [Finset.sum_singleton] using
    sum_coord_stage_le_expectedFiniteCostENN P_loc0 π' (fun _ ↦ x₀ i) N (S := {0}) le_rfl hm
      (fun u ↦ by simp [P_loc0])
      (fun j z ↦ by rw [hr_loc0 j]; exact (isRegularHoldingCost_iff.mp hr_i).1 z)
      (fun j ↦ by rw [hr_loc0 j]; exact hr_i.measurable)

/-- Multi-location finite-horizon decoupled base-stock optimality under linear ordering cost
`P.c(z) = m * z` (`0 ≤ m`): there exists `S : Fin M → ℕ → ℝ` such that
`(decoupledBaseStockPolicy S).toCausal` minimizes `expectedFiniteCostENN P · x₀ N` over all
causal Markov policies (coupled or decoupled) and optimizes each single-location projection. -/
theorem exists_finite_optimal_decoupledBaseStockPolicy {M : ℕ} (P : InventoryProblem M)
    (hdem : IsIndependentBoundedDemand P.demandLaw)
    (hr : ∀ i, IsRegularHoldingCost (P.r i))
    {m : ℝ} (hm : 0 ≤ m) (hc : ∀ z ≥ 0, P.c z = m * z) (x₀ : Fin M → ℝ) (N : ℕ) :
    ∃ S : Fin M → ℕ → ℝ,
      (∀ (i : Fin M) (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedFiniteCostENN (P.loc i) (baseStockPolicy (S i)).toMulti.toCausal
            (fun _ ↦ x₀ i) N ≤
          expectedFiniteCostENN (P.loc i) π' (fun _ ↦ x₀ i) N) ∧
      (∀ (π : CausalPolicy M) [∀ t, IsMarkovKernel (π t)],
        expectedFiniteCostENN P (decoupledBaseStockPolicy S).toCausal x₀ N ≤
          expectedFiniteCostENN P π x₀ N) := by
  let P_loc0 : Fin M → InventoryProblem 1 := fun i ↦
    { P.loc i with c := fun z ↦ (0 : ℝ) * (if 0 < z then 1 else 0) + m * z }
  let P_locm : Fin M → InventoryProblem 1 := fun i ↦
    { P.loc i with c := fun z ↦ m * z }
  have hloc_c_eq : ∀ (i : Fin M) (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
      expectedFiniteCostENN (P_loc0 i) π' (fun _ ↦ x₀ i) N =
        expectedFiniteCostENN (P.loc i) π' (fun _ ↦ x₀ i) N := fun i π' _ ↦
    (expectedFiniteCostENN_mono_ordering (P_loc0 i) (P.loc i) π' (fun _ ↦ x₀ i) N
      (fun z hz ↦ by simp [P_loc0, InventoryProblem.loc_c, hc z hz]) rfl rfl).antisymm
      (expectedFiniteCostENN_mono_ordering (P.loc i) (P_loc0 i) π' (fun _ ↦ x₀ i) N
        (fun z hz ↦ by simp [P_loc0, InventoryProblem.loc_c, hc z hz]) rfl rfl)
  have hcoord : ∀ i : Fin M, ∃ S_i : ℕ → ℝ,
      (∀ (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedFiniteCostENN (P.loc i) (baseStockPolicy S_i).toMulti.toCausal (fun _ ↦ x₀ i) N ≤
          expectedFiniteCostENN (P.loc i) π' (fun _ ↦ x₀ i) N) := fun i ↦ by
    obtain ⟨S_i, hS_i⟩ := exists_finite_optimal_baseStockPolicy P i hdem (hr i) hm x₀ N
    have hEq : ∀ (π' : CausalPolicy 1) [∀ t, IsMarkovKernel (π' t)],
        expectedFiniteCostENN (P_locm i) π' (fun _ ↦ x₀ i) N =
          expectedFiniteCostENN (P.loc i) π' (fun _ ↦ x₀ i) N := fun π' _ ↦ by
      rw [← hloc_c_eq i π']
      exact (expectedFiniteCostENN_mono_ordering (P_locm i) (P_loc0 i) π' (fun _ ↦ x₀ i) N
        (fun _ _ ↦ by simp [P_locm, P_loc0]) rfl rfl).antisymm
        (expectedFiniteCostENN_mono_ordering (P_loc0 i) (P_locm i) π' (fun _ ↦ x₀ i) N
          (fun _ _ ↦ by simp [P_locm, P_loc0]) rfl rfl)
    refine ⟨S_i, fun π' _ ↦ ?_⟩
    rw [← hEq (baseStockPolicy S_i).toMulti.toCausal, ← hEq π']
    exact hS_i π'
  choose S hS using hcoord
  refine ⟨S, hS, fun π _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨B_raw, hB_le⟩ := (isBoundedDemandUpTo_iff N).mp (hdem.isBoundedDemandUpTo N) |>.2
  set B : ℝ := max 0 B_raw
  have hB_ae : ∀ (i : Fin M) (k : ℕ), k < N → ∀ᵐ w ∂P.demandLaw, (w k i : ℝ) ≤ B :=
    fun i k hk ↦ by
      filter_upwards [hB_le k hk i] with w hw using hw.trans (le_max_right 0 B_raw)
  rw [expectedFiniteCostENN_congr_pol P
      (congrArg MarkovPolicy.toCausal (decoupledBaseStockPolicy_def S)) x₀ N,
    expectedFiniteCostENN_decoupled_eq_sum_of_linear P (fun i ↦ baseStockPolicy (S i)) x₀ N hm hc
      (fun i z ↦ (isRegularHoldingCost_iff.mp (hr i)).1 z) (fun i ↦ (hr i).measurable)]
  let V_i : Fin M → ℝ := fun i ↦
    bellmanVal 0 m 1
      (fun k y ↦ expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w k i)) y +
        (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y))
      (fun k ↦ P.demandLaw.map (fun w ↦ w k i)) N 0 (x₀ i)
  have hle_V : ∀ i : Fin M,
      expectedFiniteCostENN (P.loc i) (baseStockPolicy (S i)).toMulti.toCausal (fun _ ↦ x₀ i) N ≤
        (1 / (N : ℝ≥0∞)) * ENNReal.ofReal (V_i i) := fun i ↦ by
    have hm_proj : Measurable (fun (w : ℕ → Fin M → ℝ≥0) (k : ℕ) (_ : Fin 1) ↦ w k i) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply k)
    have hd_loc0 : (P_loc0 i).demandLaw = (P.loc i).demandLaw := rfl
    have hr_loc0 : (P_loc0 i).r 0 = P.r i := by
      change (P.loc i).r 0 = P.r i; exact congrFun (InventoryProblem.loc_r P i) 0
    have hB_loc : ∀ k < N, ∀ᵐ w' ∂(P_loc0 i).demandLaw, (w' k 0 : ℝ) ≤ B := fun k hk ↦ by
      have hms : MeasurableSet {w' : ℕ → Fin 1 → ℝ≥0 | (w' k 0 : ℝ) ≤ B} :=
        measurableSet_le (NNReal.continuous_coe.measurable.comp
          ((measurable_pi_apply 0).comp (measurable_pi_apply k))) measurable_const
      rw [hd_loc0, InventoryProblem.loc_demandLaw]
      exact (ae_map_iff hm_proj.aemeasurable hms).mpr (hB_ae i k hk)
    obtain ⟨s', S', _, hcost_s', _⟩ := single_loc_finite_bellman_thresholds (P_loc0 i)
      (by rw [hd_loc0]; exact isIndependentBoundedDemand_loc P i hdem)
      (by rw [hr_loc0]; exact hr i) le_rfl hm rfl (x₀ i) hN hB_loc
    have hν_eq : (fun k ↦ (P_loc0 i).demandLaw.map (fun w' ↦ w' k 0)) =
        fun k ↦ P.demandLaw.map (fun w ↦ w k i) := by
      ext1 k
      have hm_ev : Measurable (fun w' : ℕ → Fin 1 → ℝ≥0 ↦ w' k 0) :=
        (measurable_pi_apply 0).comp (measurable_pi_apply k)
      rw [hd_loc0, InventoryProblem.loc_demandLaw, Measure.map_map hm_ev hm_proj]
      rfl
    refine (hS i (sSPolicy s' S').toMulti.toCausal).trans ?_
    rw [← hloc_c_eq i, hcost_s']
    have hL_eq : (fun k y ↦ expectedHoldingCost ((P_loc0 i).r 0)
        ((P_loc0 i).demandLaw.map (fun w' ↦ w' k 0)) y +
        (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y)) =
        fun k y ↦ expectedHoldingCost (P.r i) (P.demandLaw.map (fun w ↦ w k i)) y +
          (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y) := by
      funext k y
      rw [hr_loc0, congrFun hν_eq k]
    have hV_eq : bellmanVal 0 m 1
        (fun k y ↦ expectedHoldingCost ((P_loc0 i).r 0)
            ((P_loc0 i).demandLaw.map (fun w' ↦ w' k 0)) y +
          (m + 1) * max 0 (x₀ i - (N : ℝ) * B - 1 - y))
        (fun k ↦ (P_loc0 i).demandLaw.map (fun w' ↦ w' k 0)) N 0 (x₀ i) = V_i i := by
      dsimp only [V_i]
      rw [hL_eq, hν_eq]
    rw [hV_eq]
  calc ∑ i : Fin M,
        expectedFiniteCostENN (P.loc i) (baseStockPolicy (S i)).toMulti.toCausal (fun _ ↦ x₀ i) N
      ≤ ∑ i : Fin M, (1 / (N : ℝ≥0∞)) * ENNReal.ofReal (V_i i) :=
        Finset.sum_le_sum fun i _ ↦ hle_V i
    _ = (1 / (N : ℝ≥0∞)) * ∑ i : Fin M, ENNReal.ofReal (V_i i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (N : ℝ≥0∞)) * ∑ i : Fin M, ∑ k : Fin N,
          ∫⁻ w, ∫⁻ u,
            ENNReal.ofReal (0 * (if 0 < (u (Fin.last k) i : ℝ) then 1 else 0) +
              m * (u (Fin.last k) i : ℝ) + P.r i (invState x₀ ((k : ℕ) + 1) u w i))
            ∂(rolloutKernel π x₀ ((k : ℕ) + 1) w) ∂P.demandLaw := by
        refine mul_le_mul_right (Finset.sum_le_sum fun i _ ↦ ?_) _
        have hlow := bellman_lower_bound_coord P i hdem (hr i) le_rfl hm x₀ N (hB_ae i) π N le_rfl
        simpa only [bellmanVal_base, ENNReal.ofReal_zero, lintegral_zero, add_zero, V_i] using hlow
    _ ≤ expectedFiniteCostENN P π x₀ N :=
        sum_coord_stage_le_expectedFiniteCostENN P π x₀ N (S := Finset.univ) le_rfl hm
          (fun u ↦ by
            rw [hc _ (Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _), Finset.mul_sum]
            exact Finset.sum_le_sum fun _ _ ↦ by simp)
          (fun j z ↦ (isRegularHoldingCost_iff.mp (hr j)).1 z)
          (fun j ↦ (hr j).measurable)

/-- Non-vacuity witness: the two-location Bernoulli problem with linear ordering cost `c(z) = 2 * z`
admits a decoupled base-stock policy with finite optimal finite-horizon expected cost. -/
theorem twoLocationBernoulli_finite_optimal_witness (N : ℕ) :
    let P_lin : InventoryProblem 2 := { twoLocationBernoulliProblem with c := fun z ↦ 2 * z }
    ∃ S : Fin 2 → ℕ → ℝ,
      expectedFiniteCostENN P_lin (decoupledBaseStockPolicy S).toCausal 0 N < ⊤ ∧
      ∀ (π : CausalPolicy 2) [∀ t, IsMarkovKernel (π t)],
        expectedFiniteCostENN P_lin (decoupledBaseStockPolicy S).toCausal 0 N ≤
          expectedFiniteCostENN P_lin π 0 N := by
  intro P_lin
  obtain ⟨_, hr, _, hind, hbdd⟩ := twoLocationBernoulliProblem_regular
  obtain ⟨S, _, hopt⟩ := exists_finite_optimal_decoupledBaseStockPolicy P_lin hind hr
    zero_le_two (fun _ _ ↦ rfl) 0 N
  have hc_reg : IsRegularOrderingCost P_lin.c := by
    have hEq : P_lin.c = fun z ↦ (0 : ℝ) * (if 0 < z then 1 else 0) + 2 * z := by
      ext z; simp [P_lin]
    rw [hEq]; exact isRegularOrderingCost_fixedPlusLinear le_rfl zero_le_two
  refine ⟨S, ?_, hopt⟩
  exact (hopt (deterministicMarkovPolicy (fun _ _ _ ↦ 0) (fun _ ↦ measurable_const)).toCausal)
    |>.trans_lt (expectedFiniteCostENN_zeroPolicy_lt_top P_lin hc_reg hr 0 N (hbdd N))

end FiniteHorizonOptimality

end Optimization.InventoryControl
