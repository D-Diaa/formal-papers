module

public import PaperLib.Probability.Control.Inventory.SingleSupplier.Basic
import PaperLib.Probability.Control.Inventory.LNaturalConvex

/-!
# Lost-Sales Single-Supplier Inventory: Lower Bounds and Discounted Bellman Theory

Lost-sales single-supplier stochastic inventory theory building on
`PaperLib.Probability.Control.Inventory.SingleSupplier.Basic`:

1. **Janakiraman--Seshadri--Shanthikumar (2007) Theorem 5**:
   `PaperLib.ProbabilityTheory.compensatedLostSalesPolicy`,
   `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_div_le_lostSalesOptCostENNReal`, and
   `PaperLib.ProbabilityTheory.backloggedOptCost_div_le_lostSalesOptCost`.
2. **Abelian / Cesàro Upper Bound**:
   `PaperLib.ProbabilityTheory.limsup_discounted_le_limsup_avg`.
3. **Finite-Horizon Discounted Lost-Sales Bellman Value Function**:
   `PaperLib.ProbabilityTheory.lostSalesStep`, `PaperLib.ProbabilityTheory.lostSalesStateCost`,
   `PaperLib.ProbabilityTheory.lostSalesDiscValue`, continuity, nonnegativity, attainment,
   `p`-Lipschitz lower bound, and horizon monotonicity.

## Main declarations

- `PaperLib.ProbabilityTheory.compensatedLostSalesPolicy`,
  `PaperLib.ProbabilityTheory.backloggedOptCostENNReal_div_le_lostSalesOptCostENNReal`,
  `PaperLib.ProbabilityTheory.backloggedOptCost_div_le_lostSalesOptCost`
- `PaperLib.ProbabilityTheory.limsup_discounted_le_limsup_avg`
- `PaperLib.ProbabilityTheory.lostSalesStep`, `PaperLib.ProbabilityTheory.lostSalesStateCost`,
  `PaperLib.ProbabilityTheory.lostSalesDiscValue`,
  `PaperLib.ProbabilityTheory.exists_isMinOn_lostSalesDiscValue_step`,
  `PaperLib.ProbabilityTheory.lostSalesDiscValue_sub_le`,
  `PaperLib.ProbabilityTheory.monotone_lostSalesDiscValue`
-/

public section

open Filter MeasureTheory Finset
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Janakiraman--Seshadri--Shanthikumar (2007) Lower Bound -/

section JSSLowerBound

/-- Extend a finite demand prefix `Fin n → ℝ` to `ℕ → ℝ` by padding with `0`. -/
private def extendHistory (n : ℕ) (hist : Fin n → ℝ) : ℕ → ℝ :=
  fun s ↦ if hs : s < n then hist ⟨s, hs⟩ else 0

@[fun_prop]
private lemma measurable_extendHistory (n : ℕ) : Measurable (extendHistory n) := by
  refine measurable_pi_iff.mpr fun s ↦ ?_
  by_cases hs : s < n
  · simp only [extendHistory, hs, ↓reduceDIte]
    exact measurable_pi_apply (⟨s, hs⟩ : Fin n)
  · simp only [extendHistory, hs, ↓reduceDIte]
    exact measurable_const

private lemma demandPrefix_eq_of_eqOn {t : ℕ} {ω₁ ω₂ : ℕ → ℝ}
    (h : ∀ s < t, ω₁ s = ω₂ s) : demandPrefix t ω₁ = demandPrefix t ω₂ := by
  ext i
  rw [demandPrefix_apply, demandPrefix_apply]
  exact h i.1 i.2

private lemma lostSalesPreLevel_eq_of_eqOn (l : ℕ) (π : SingleSupplierPolicy) :
    ∀ {t : ℕ} {ω₁ ω₂ : ℕ → ℝ}, (∀ s < t, ω₁ s = ω₂ s) →
      lostSalesPreLevel l π ω₁ t = lostSalesPreLevel l π ω₂ t
  | 0, _, _, _ => by simp
  | t + 1, ω₁, ω₂, h => by
    have ht : ∀ s < t, ω₁ s = ω₂ s := fun s hs ↦ h s (Nat.lt_succ_of_lt hs)
    have hpre := lostSalesPreLevel_eq_of_eqOn l π ht
    have hord_t : π.orderAt t ω₁ = π.orderAt t ω₂ := by
      rw [SingleSupplierPolicy.orderAt_apply, SingleSupplierPolicy.orderAt_apply,
        demandPrefix_eq_of_eqOn ht]
    have hav : lostSalesAvailLevel l π ω₁ t = lostSalesAvailLevel l π ω₂ t := by
      rw [lostSalesAvailLevel_def, lostSalesAvailLevel_def, hpre]
      split_ifs <;> simp only [hord_t, add_zero]
    rw [lostSalesPreLevel_succ, lostSalesPreLevel_succ, hav, h t (Nat.lt_succ_self t)]
    split_ifs with hlt
    · have hord_arr : π.orderAt (t + 1 - l) ω₁ = π.orderAt (t + 1 - l) ω₂ := by
        rw [SingleSupplierPolicy.orderAt_apply, SingleSupplierPolicy.orderAt_apply,
          demandPrefix_eq_of_eqOn (fun s hs ↦ h s (by omega))]
      rw [hord_arr]
    · rfl

private lemma lostSalesAvailLevel_eq_of_eqOn (l : ℕ) (π : SingleSupplierPolicy) {t : ℕ}
    {ω₁ ω₂ : ℕ → ℝ} (h : ∀ s < t, ω₁ s = ω₂ s) :
    lostSalesAvailLevel l π ω₁ t = lostSalesAvailLevel l π ω₂ t := by
  rw [lostSalesAvailLevel_def, lostSalesAvailLevel_def, lostSalesPreLevel_eq_of_eqOn l π h]
  split_ifs
  · rw [SingleSupplierPolicy.orderAt_apply, SingleSupplierPolicy.orderAt_apply,
      demandPrefix_eq_of_eqOn h]
  · rfl

/-- Causal shifted-lost-sales compensation policy associated with `π` at lead time `l`:
orders `π.order 0 hist` at `t = 0` and adds period-`t` realized lost sales to `π.order (t + 1)`
at `t + 1`. -/
def compensatedLostSalesPolicy (l : ℕ) (π : SingleSupplierPolicy) : SingleSupplierPolicy where
  order
    | 0, hist => π.order 0 hist
    | t + 1, hist => π.order (t + 1) hist +
        max (hist (Fin.last t) -
          lostSalesAvailLevel l π (fun s ↦ if hs : s < t + 1 then hist ⟨s, hs⟩ else 0) t) 0

@[simp, grind =]
lemma compensatedLostSalesPolicy_order_zero (l : ℕ) (π : SingleSupplierPolicy) (hist : Fin 0 → ℝ) :
    (compensatedLostSalesPolicy l π).order 0 hist = π.order 0 hist := by rfl

@[simp, grind =]
lemma compensatedLostSalesPolicy_order_succ (l : ℕ) (π : SingleSupplierPolicy) (t : ℕ)
    (hist : Fin (t + 1) → ℝ) :
    (compensatedLostSalesPolicy l π).order (t + 1) hist = π.order (t + 1) hist +
      max (hist (Fin.last t) -
        lostSalesAvailLevel l π (fun s ↦ if hs : s < t + 1 then hist ⟨s, hs⟩ else 0) t) 0 := by
  rfl

@[grind =]
lemma compensatedLostSalesPolicy_orderAt_zero (l : ℕ) (π : SingleSupplierPolicy) (ω : ℕ → ℝ) :
    (compensatedLostSalesPolicy l π).orderAt 0 ω = π.orderAt 0 ω := by
  simp [SingleSupplierPolicy.orderAt_apply]

@[grind =]
lemma compensatedLostSalesPolicy_orderAt_succ (l : ℕ) (π : SingleSupplierPolicy) (t : ℕ)
    (ω : ℕ → ℝ) :
    (compensatedLostSalesPolicy l π).orderAt (t + 1) ω =
      π.orderAt (t + 1) ω + max (ω t - lostSalesAvailLevel l π ω t) 0 := by
  rw [SingleSupplierPolicy.orderAt_apply, compensatedLostSalesPolicy_order_succ,
    SingleSupplierPolicy.orderAt_apply, demandPrefix_apply, Fin.val_last]
  congr 2
  rw [lostSalesAvailLevel_eq_of_eqOn l π
    (ω₁ := fun s ↦ if hs : s < t + 1 then demandPrefix (t + 1) ω ⟨s, hs⟩ else 0) (ω₂ := ω)
    fun s hs ↦ by simp [Nat.lt_succ_of_lt hs]]

/-- Admissibility of `compensatedLostSalesPolicy l π` whenever `π` is admissible. -/
theorem isAdmissibleSingleSupplierPolicy_compensatedLostSalesPolicy (l : ℕ)
    {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) :
    IsAdmissibleSingleSupplierPolicy (compensatedLostSalesPolicy l π) := by
  rw [isAdmissibleSingleSupplierPolicy_iff]
  intro t
  cases t with
  | zero => exact ⟨hπ.nonneg 0, hπ.measurable 0⟩
  | succ t =>
    refine ⟨fun hist ↦ add_nonneg (hπ.nonneg (t + 1) hist) (le_max_right _ _), ?_⟩
    have hm1 : Measurable (π.order (t + 1)) := hπ.measurable (t + 1)
    have hm2 : Measurable (fun hist : Fin (t + 1) → ℝ ↦
        lostSalesAvailLevel l π (extendHistory (t + 1) hist) t) :=
      (measurable_lostSalesAvailLevel l hπ t).comp (measurable_extendHistory (t + 1))
    exact hm1.add (((measurable_pi_apply (Fin.last t)).sub hm2).max measurable_const)

private lemma sum_range_compensatedLostSalesPolicy_orderAt (l : ℕ) (π : SingleSupplierPolicy)
    (ω : ℕ → ℝ) : ∀ n : ℕ,
    ∑ s ∈ Finset.range n, (compensatedLostSalesPolicy l π).orderAt s ω =
      ∑ s ∈ Finset.range n, π.orderAt s ω +
        ∑ s ∈ Finset.range (n - 1), max (ω s - lostSalesAvailLevel l π ω s) 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', compensatedLostSalesPolicy_orderAt_zero]
    simp_rw [compensatedLostSalesPolicy_orderAt_succ]
    rw [Finset.sum_add_distrib, show n + 1 - 1 = n by omega]
    ring

/-- Pathwise inventory comparison between `π` under lost sales and
`compensatedLostSalesPolicy l π` under backlogging: the lost-sales available stock exceeds the
backlogged available stock by the lead-time window of recent lost sales. -/
theorem lostSalesAvailLevel_eq_backloggedAvailLevel_compensated_add (l : ℕ)
    (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    lostSalesAvailLevel l π ω t =
      backloggedAvailLevel l (compensatedLostSalesPolicy l π) ω t +
        ∑ s ∈ Finset.Ico (t - l) t, max (ω s - lostSalesAvailLevel l π ω s) 0 := by
  rw [backloggedAvailLevel_eq_sum_sub_sum, sum_range_compensatedLostSalesPolicy_orderAt,
    show t + 1 - l - 1 = t - l by omega, lostSales_conservation,
    backloggedAvailLevel_eq_sum_sub_sum]
  have hsplit : ∑ s ∈ Finset.range t, max (ω s - lostSalesAvailLevel l π ω s) 0 =
      ∑ s ∈ Finset.range (t - l), max (ω s - lostSalesAvailLevel l π ω s) 0 +
        ∑ s ∈ Finset.Ico (t - l) t, max (ω s - lostSalesAvailLevel l π ω s) 0 :=
    (Finset.sum_range_add_sum_Ico _ (Nat.sub_le t l)).symm
  linarith

private lemma backloggedPeriodCost_compensated_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (l : ℕ)
    (π : SingleSupplierPolicy) (ω : ℕ → ℝ) (t : ℕ) :
    backloggedPeriodCost (p / ((l : ℝ) + 1)) h l (compensatedLostSalesPolicy l π) ω t ≤
      h * max (lostSalesAvailLevel l π ω t - ω t) 0 +
        (p / ((l : ℝ) + 1)) * ∑ s ∈ Finset.Ico (t - l) (t + 1),
          max (ω s - lostSalesAvailLevel l π ω s) 0 := by
  let L : ℕ → ℝ := fun s ↦ max (ω s - lostSalesAvailLevel l π ω s) 0
  have hL_nn : ∀ s, 0 ≤ L s := fun s ↦ le_max_right _ _
  have hav := lostSalesAvailLevel_eq_backloggedAvailLevel_compensated_add l π ω t
  have hble : backloggedAvailLevel l (compensatedLostSalesPolicy l π) ω t ≤
      lostSalesAvailLevel l π ω t := by
    rw [hav]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ hL_nn s)
  have hhold : max (backloggedAvailLevel l (compensatedLostSalesPolicy l π) ω t - ω t) 0 ≤
      max (lostSalesAvailLevel l π ω t - ω t) 0 :=
    max_le_max_right 0 (sub_le_sub_right hble (ω t))
  have hshort : max (ω t - backloggedAvailLevel l (compensatedLostSalesPolicy l π) ω t) 0 ≤
      ∑ s ∈ Finset.Ico (t - l) (t + 1), L s := by
    have hsplit : ∑ s ∈ Finset.Ico (t - l) (t + 1), L s =
        ∑ s ∈ Finset.Ico (t - l) t, L s + L t :=
      Finset.sum_Ico_succ_top (Nat.sub_le t l) L
    refine max_le ?_ (Finset.sum_nonneg fun s _ ↦ hL_nn s)
    rw [hsplit]
    have hsub : ω t - backloggedAvailLevel l (compensatedLostSalesPolicy l π) ω t =
        (ω t - lostSalesAvailLevel l π ω t) + ∑ s ∈ Finset.Ico (t - l) t, L s := by linarith
    linarith [le_max_left (ω t - lostSalesAvailLevel l π ω t) (0 : ℝ)]
  rw [backloggedPeriodCost_def]
  exact add_le_add (mul_le_mul_of_nonneg_left hhold hh)
    (mul_le_mul_of_nonneg_left hshort (div_nonneg hp (by positivity)))

private lemma sum_Icc_backloggedPeriodCost_compensated_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π)
    (ω : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
        backloggedPeriodCost (p / ((l : ℝ) + 1)) h l (compensatedLostSalesPolicy l π) ω t ≤
      p * |ω 0| + ∑ t ∈ Finset.Icc 1 T, lostSalesPeriodCost p h l π ω t := by
  let L : ℕ → ℝ := fun s ↦ max (ω s - lostSalesAvailLevel l π ω s) 0
  have hL_nn : ∀ s, 0 ≤ L s := fun s ↦ le_max_right _ _
  have hstep := Finset.sum_le_sum fun t (_ : t ∈ Finset.Icc 1 T) ↦
    backloggedPeriodCost_compensated_le hp hh l π ω t
  rw [Finset.sum_add_distrib] at hstep
  simp_rw [← Finset.mul_sum] at hstep
  have hswap : ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Ico (t - l) (t + 1), L s ≤
      ((l : ℝ) + 1) * ∑ s ∈ Finset.Icc 0 T, L s := by
    calc ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Ico (t - l) (t + 1), L s
        = ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Icc 0 T,
            (if s ∈ Finset.Ico (t - l) (t + 1) then L s else 0) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr]
          intro s hs
          rw [Finset.mem_Ico] at hs
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le s, by omega⟩
      _ = ∑ s ∈ Finset.Icc 0 T, ∑ t ∈ Finset.Icc 1 T,
            (if s ∈ Finset.Ico (t - l) (t + 1) then L s else 0) := Finset.sum_comm
      _ ≤ ∑ s ∈ Finset.Icc 0 T, ((l : ℝ) + 1) * L s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [← Finset.sum_filter]
          have hsub : (Finset.Icc 1 T).filter (fun t ↦ s ∈ Finset.Ico (t - l) (t + 1)) ⊆
              Finset.Icc s (s + l) := by
            intro t ht
            rw [Finset.mem_filter, Finset.mem_Ico] at ht
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hcard : (((Finset.Icc 1 T).filter
              (fun t ↦ s ∈ Finset.Ico (t - l) (t + 1))).card : ℝ) ≤ (l : ℝ) + 1 := by
            have hle : ((Finset.Icc 1 T).filter
                (fun t ↦ s ∈ Finset.Ico (t - l) (t + 1))).card ≤ (Finset.Icc s (s + l)).card :=
              Finset.card_le_card hsub
            rw [Nat.card_Icc, show s + l + 1 - s = l + 1 by omega] at hle
            exact_mod_cast hle
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (hL_nn s)
      _ = ((l : ℝ) + 1) * ∑ s ∈ Finset.Icc 0 T, L s := (Finset.mul_sum _ _ _).symm
  have hIcc0 : ∑ s ∈ Finset.Icc 0 T, L s = L 0 + ∑ s ∈ Finset.Icc 1 T, L s := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le T)]
    rfl
  have hlpos : (l : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (p / ((l : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Ico (t - l) (t + 1), L s ≤
      p * L 0 + p * ∑ s ∈ Finset.Icc 1 T, L s := by
    calc (p / ((l : ℝ) + 1)) * ∑ t ∈ Finset.Icc 1 T, ∑ s ∈ Finset.Ico (t - l) (t + 1), L s
        ≤ (p / ((l : ℝ) + 1)) * (((l : ℝ) + 1) * ∑ s ∈ Finset.Icc 0 T, L s) :=
          mul_le_mul_of_nonneg_left hswap (div_nonneg hp (by positivity))
      _ = p * (L 0 + ∑ s ∈ Finset.Icc 1 T, L s) := by
          rw [hIcc0, ← mul_assoc, div_mul_cancel₀ _ hlpos]
      _ = p * L 0 + p * ∑ s ∈ Finset.Icc 1 T, L s := mul_add _ _ _
  have hL0 : L 0 ≤ |ω 0| := by
    have hav0 := lostSalesAvailLevel_nonneg l hπ ω 0
    exact max_le ((by linarith : ω 0 - lostSalesAvailLevel l π ω 0 ≤ ω 0).trans (le_abs_self (ω 0)))
      (abs_nonneg _)
  have hcost : ∑ t ∈ Finset.Icc 1 T, lostSalesPeriodCost p h l π ω t =
      h * ∑ t ∈ Finset.Icc 1 T, max (lostSalesAvailLevel l π ω t - ω t) 0 +
        p * ∑ s ∈ Finset.Icc 1 T, L s := by
    simp only [lostSalesPeriodCost_def, Finset.sum_add_distrib, ← Finset.mul_sum, L]
  linarith [mul_le_mul_of_nonneg_left hL0 hp]

private lemma const_div_natCast_eventually_le (C₀ : ℝ≥0∞) (hC₀ : C₀ ≠ ⊤)
    {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ T : ℕ in Filter.atTop, C₀ / (T : ℝ≥0∞) ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (C₀.toReal / (ε : ℝ))
  refine Filter.eventually_atTop.2 ⟨max N 1, fun T hT ↦ ?_⟩
  have hT0 : (T : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTtop : (T : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top T
  refine (ENNReal.div_le_iff_le_mul (Or.inl hT0) (Or.inl hTtop)).mpr ?_
  have hC₀_eq : C₀ = ENNReal.ofReal C₀.toReal := (ENNReal.ofReal_toReal hC₀).symm
  rw [hC₀_eq, show (ε : ℝ≥0∞) * (T : ℝ≥0∞) = ENNReal.ofReal ((ε : ℝ) * (T : ℝ)) by
    rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]]
  refine ENNReal.ofReal_le_ofReal ?_
  have hN' : C₀.toReal / (ε : ℝ) < (T : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_trans (le_max_left N 1) hT))
  exact (div_lt_iff₀' (NNReal.coe_pos.mpr hε)).mp hN' |>.le

private lemma limsup_add_le_of_eventually_le {u v : ℕ → ℝ≥0∞}
    (hu : ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in Filter.atTop, u n ≤ ε) :
    Filter.limsup (fun n ↦ u n + v n) Filter.atTop ≤ Filter.limsup v Filter.atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 : ∀ᶠ n in Filter.atTop, u n ≤ ↑(ε / 2) := hu (ε / 2) hε2
  have hlt : Filter.limsup v Filter.atTop < Filter.limsup v Filter.atTop + ↑(ε / 2) :=
    ENNReal.lt_add_right htop.ne (ENNReal.coe_ne_zero.mpr hε2.ne')
  have h2 : ∀ᶠ n in Filter.atTop, v n < Filter.limsup v Filter.atTop + ↑(ε / 2) :=
    Filter.eventually_lt_of_limsup_lt hlt
  refine Filter.limsup_le_of_le (h := ?_)
  filter_upwards [h1, h2] with n hn1 hn2
  calc u n + v n ≤ ↑(ε / 2) + (Filter.limsup v Filter.atTop + ↑(ε / 2)) := add_le_add hn1 hn2.le
    _ = Filter.limsup v Filter.atTop + (↑(ε / 2) + ↑(ε / 2)) := by ring
    _ = Filter.limsup v Filter.atTop + ↑ε := by norm_cast; rw [add_halves]

/-- **Janakiraman--Seshadri--Shanthikumar (2007) Theorem 5 (`ℝ≥0∞` form)**: for every admissible
policy `π`, its compensated policy `compensatedLostSalesPolicy l π` achieves backlogged average
cost under shortage penalty `p / (l + 1)` at most the lost-sales average cost of `π` under `p`. -/
theorem backloggedAvgCostENNReal_compensated_le_lostSalesAvgCostENNReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) {π : SingleSupplierPolicy} (hπ : IsAdmissibleSingleSupplierPolicy π) :
    backloggedAvgCostENNReal μ (p / ((l : ℝ) + 1)) h l (compensatedLostSalesPolicy l π) ≤
      lostSalesAvgCostENNReal μ p h l π := by
  let π' := compensatedLostSalesPolicy l π
  have hπ' := isAdmissibleSingleSupplierPolicy_compensatedLostSalesPolicy l hπ
  let C₀ : ℝ≥0∞ := ENNReal.ofReal (p * ∫ x, |x| ∂μ)
  have hC₀_eq : ∫⁻ ω, ENNReal.ofReal (p * |ω 0|) ∂iidDemandMeasure μ = C₀ := by
    have hint : Integrable (fun ω : ℕ → ℝ ↦ p * |ω 0|) (iidDemandMeasure μ) :=
      (integrable_eval_iidDemandMeasure hμ 0).abs.const_mul p
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg hp (abs_nonneg _))]
    congr 1
    rw [integral_const_mul]
    congr 1
    exact (hasLaw_eval_iidDemandMeasure μ 0).integral_comp
      continuous_abs.measurable.aestronglyMeasurable
  have hsum_le (T : ℕ) :
      (∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (backloggedPeriodCost (p / ((l : ℝ) + 1)) h l π' ω t) ∂iidDemandMeasure μ) /
        (T : ℝ≥0∞) ≤
        C₀ / (T : ℝ≥0∞) + (∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞) := by
    rw [← ENNReal.add_div]
    refine ENNReal.div_le_div_right ?_ _
    have hp' : 0 ≤ p / ((l : ℝ) + 1) := div_nonneg hp (by positivity)
    have hlhs : ∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (backloggedPeriodCost (p / ((l : ℝ) + 1)) h l π' ω t) ∂iidDemandMeasure μ =
        ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.Icc 1 T,
          backloggedPeriodCost (p / ((l : ℝ) + 1)) h l π' ω t) ∂iidDemandMeasure μ := by
      rw [← lintegral_finsetSum (Finset.Icc 1 T)
        (f := fun t ω ↦ ENNReal.ofReal (backloggedPeriodCost (p / ((l : ℝ) + 1)) h l π' ω t))
        (fun t _ ↦ ENNReal.measurable_ofReal.comp
          (measurable_backloggedPeriodCost (p / ((l : ℝ) + 1)) h l hπ' t))]
      refine lintegral_congr fun ω ↦ (ENNReal.ofReal_sum_of_nonneg fun t _ ↦
        backloggedPeriodCost_nonneg hp' hh l π' ω t).symm
    have hrhs : C₀ + ∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ =
        ∫⁻ ω, ENNReal.ofReal (p * |ω 0| + ∑ t ∈ Finset.Icc 1 T,
          lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ := by
      rw [← hC₀_eq, ← lintegral_finsetSum (Finset.Icc 1 T)
        (f := fun t ω ↦ ENNReal.ofReal (lostSalesPeriodCost p h l π ω t))
        (fun t _ ↦ ENNReal.measurable_ofReal.comp (measurable_lostSalesPeriodCost p h l hπ t)),
        ← lintegral_add_left (f := fun ω : ℕ → ℝ ↦ ENNReal.ofReal (p * |ω 0|))
          (ENNReal.measurable_ofReal.comp
            (measurable_const.mul (continuous_abs.measurable.comp (measurable_pi_apply 0))))]
      refine lintegral_congr fun ω ↦ ?_
      rw [ENNReal.ofReal_add (mul_nonneg hp (abs_nonneg _))
        (Finset.sum_nonneg fun t _ ↦ lostSalesPeriodCost_nonneg hp hh l π ω t),
        ENNReal.ofReal_sum_of_nonneg fun t _ ↦ lostSalesPeriodCost_nonneg hp hh l π ω t]
    rw [hlhs, hrhs]
    exact lintegral_mono fun ω ↦
      ENNReal.ofReal_le_ofReal (sum_Icc_backloggedPeriodCost_compensated_le hp hh l hπ ω T)
  rw [backloggedAvgCostENNReal_def, lostSalesAvgCostENNReal_def]
  calc Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (backloggedPeriodCost (p / ((l : ℝ) + 1)) h l π' ω t) ∂iidDemandMeasure μ) /
        (T : ℝ≥0∞)) Filter.atTop
      ≤ Filter.limsup (fun T : ℕ ↦ C₀ / (T : ℝ≥0∞) + (∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞)) Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hsum_le)
    _ ≤ Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, ∫⁻ ω, ENNReal.ofReal
          (lostSalesPeriodCost p h l π ω t) ∂iidDemandMeasure μ) / (T : ℝ≥0∞)) Filter.atTop :=
        limsup_add_le_of_eventually_le fun ε hε ↦
          const_div_natCast_eventually_le C₀ ENNReal.ofReal_ne_top hε

/-- **Janakiraman--Seshadri--Shanthikumar (2007) Theorem 5 (`ℝ≥0∞` form)**: optimal backlogged
long-run average cost with shortage penalty `p / (l + 1)` is at most the optimal lost-sales
long-run average cost with shortage penalty `p`. -/
theorem backloggedOptCostENNReal_div_le_lostSalesOptCostENNReal {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) :
    backloggedOptCostENNReal μ (p / ((l : ℝ) + 1)) h l ≤ lostSalesOptCostENNReal μ p h l := by
  rw [lostSalesOptCostENNReal_def]
  refine le_iInf fun ⟨π, hπ⟩ ↦ ?_
  exact (backloggedOptCostENNReal_le μ (p / ((l : ℝ) + 1)) h l
    (isAdmissibleSingleSupplierPolicy_compensatedLostSalesPolicy l hπ)).trans
    (backloggedAvgCostENNReal_compensated_le_lostSalesAvgCostENNReal hμ hp hh l hπ)

/-- **Janakiraman--Seshadri--Shanthikumar (2007) Theorem 5**: under nonnegative integrable demand,
the optimal backlogged real average cost with shortage penalty `p / (l + 1)` is at most the
optimal lost-sales real average cost with shortage penalty `p`. -/
theorem backloggedOptCost_div_le_lostSalesOptCost {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ x ∂μ, 0 ≤ x) (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (l : ℕ) :
    backloggedOptCost μ (p / ((l : ℝ) + 1)) h l ≤ lostSalesOptCost μ p h l := by
  rw [backloggedOptCost_def, lostSalesOptCost_def]
  exact ENNReal.toReal_mono (lostSalesOptCostENNReal_ne_top hμ_nn hμ p h l)
    (backloggedOptCostENNReal_div_le_lostSalesOptCostENNReal hμ hp hh l)

end JSSLowerBound

/-! ### 2. Abelian / Cesàro Upper Bound -/

section AbelianCesaro

private lemma one_sub_mul_sum_range_eq_sum_by_parts (a : ℕ → ℝ) (γ : ℝ) : ∀ N : ℕ,
    (1 - γ) * ∑ t ∈ Finset.range (N + 1), γ ^ t * a t =
      (1 - γ) * a 0 +
        (1 - γ) ^ 2 * ∑ T ∈ Finset.range N, γ ^ T * (∑ t ∈ Finset.Icc 1 T, a t) +
        (1 - γ) * γ ^ N * (∑ t ∈ Finset.Icc 1 N, a t)
  | 0 => by simp
  | N + 1 => by
    have ih := one_sub_mul_sum_range_eq_sum_by_parts a γ N
    have hsplit : ∑ t ∈ Finset.Icc 1 (N + 1), a t =
        ∑ t ∈ Finset.Icc 1 N, a t + a (N + 1) :=
      Finset.sum_Icc_succ_top (Nat.le_add_left 1 N) a
    rw [Finset.sum_range_succ (fun t ↦ γ ^ t * a t), mul_add, ih,
      Finset.sum_range_succ (fun T ↦ γ ^ T * ∑ t ∈ Finset.Icc 1 T, a t), hsplit]
    ring

/-- **Abelian / Cesàro upper bound**: if `a : ℕ → ℝ` is nonnegative and its Cesàro averages
`(∑ t ∈ Finset.Icc 1 T, a t) / T` are bounded above with `limsup ≤ C`, then the Abel
discounted averages `(1 - γ) * ∑' t, γ ^ t * a t` satisfy `limsup ≤ C` as `γ → 1⁻`. -/
theorem limsup_discounted_le_limsup_avg {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) {C : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, a t) / (T : ℝ)))
    (hlim : Filter.limsup (fun T : ℕ ↦ (∑ t ∈ Finset.Icc 1 T, a t) / (T : ℝ)) Filter.atTop ≤ C) :
    Filter.limsup (fun γ : ℝ ↦ (1 - γ) * ∑' t : ℕ, γ ^ t * a t) (𝓝[<] 1) ≤ C := by
  let S : ℕ → ℝ := fun T ↦ ∑ t ∈ Finset.Icc 1 T, a t
  have hS_nn : ∀ T, 0 ≤ S T := fun T ↦ Finset.sum_nonneg fun t _ ↦ ha t
  have bound_of_lt {M : ℝ} (hM : Filter.limsup (fun T : ℕ ↦ S T / (T : ℝ)) Filter.atTop < M) :
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧
        ∀ γ : ℝ, 0 ≤ γ → γ < 1 → (1 - γ) * ∑' t : ℕ, γ ^ t * a t ≤ (1 - γ) * B₀ + M := by
    have hev := Filter.eventually_lt_of_limsup_lt hM hbdd
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T₀, hT₀⟩ := hev
    have hM_nn : 0 ≤ M := by
      have h1 := hT₀ (max T₀ 1) (le_max_left _ _)
      have hpos : (0 : ℝ) < (max T₀ 1 : ℕ) := by exact_mod_cast (le_max_right T₀ 1)
      exact (div_nonneg (hS_nn _) hpos.le).trans h1.le
    let C₀ : ℝ := ∑ T ∈ Finset.range (max T₀ 1), S T
    have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun T _ ↦ hS_nn T
    have hS_bound : ∀ T : ℕ, S T ≤ C₀ + M * (T : ℝ) := fun T ↦ by
      by_cases hT : max T₀ 1 ≤ T
      · have hTpos : (0 : ℝ) < T := by exact_mod_cast ((le_max_right T₀ 1).trans hT)
        have hle := (div_lt_iff₀ hTpos).mp (hT₀ T (le_trans (le_max_left _ _) hT))
        linarith [hC₀_nn]
      · have hmem : T ∈ Finset.range (max T₀ 1) := Finset.mem_range.mpr (lt_of_not_ge hT)
        have hle : S T ≤ C₀ := Finset.single_le_sum (fun k _ ↦ hS_nn k) hmem
        linarith [mul_nonneg hM_nn (Nat.cast_nonneg T)]
    refine ⟨a 0 + C₀, add_nonneg (ha 0) hC₀_nn, fun γ hγ0 hγ1 ↦ ?_⟩
    have hnorm : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ0]
    have hsum_geom : Summable (fun T : ℕ ↦ γ ^ T) := summable_geometric_of_lt_one hγ0 hγ1
    have hsum_lin : Summable (fun T : ℕ ↦ (T : ℝ) * γ ^ T) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm |>.congr fun T ↦ by simp
    have hsum_S : Summable (fun T : ℕ ↦ γ ^ T * S T) := by
      refine Summable.of_nonneg_of_le (fun T ↦ mul_nonneg (pow_nonneg hγ0 T) (hS_nn T))
        (fun T ↦ ?_) ((hsum_geom.mul_left C₀).add (hsum_lin.mul_left M))
      calc γ ^ T * S T ≤ γ ^ T * (C₀ + M * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (hS_bound T) (pow_nonneg hγ0 T)
        _ = C₀ * γ ^ T + M * ((T : ℝ) * γ ^ T) := by ring
    have hsum_a : Summable (fun t : ℕ ↦ γ ^ t * a t) := by
      refine Summable.of_nonneg_of_le (fun t ↦ mul_nonneg (pow_nonneg hγ0 t) (ha t))
        (fun t ↦ ?_) ((hsum_geom.mul_left (a 0 + C₀)).add (hsum_lin.mul_left M))
      cases t with
      | zero => simp; linarith [hC₀_nn]
      | succ t =>
        have hmem : t + 1 ∈ Finset.Icc 1 (t + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        have ha_le : a (t + 1) ≤ S (t + 1) := Finset.single_le_sum (fun k _ ↦ ha k) hmem
        calc γ ^ (t + 1) * a (t + 1) ≤ γ ^ (t + 1) * S (t + 1) :=
              mul_le_mul_of_nonneg_left ha_le (pow_nonneg hγ0 _)
          _ ≤ γ ^ (t + 1) * (C₀ + M * ((t + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (hS_bound (t + 1)) (pow_nonneg hγ0 _)
          _ ≤ (a 0 + C₀) * γ ^ (t + 1) + M * (((t + 1 : ℕ) : ℝ) * γ ^ (t + 1)) := by
              nlinarith [ha 0, pow_nonneg hγ0 (t + 1)]
    have hlim_a : Filter.Tendsto (fun N : ℕ ↦ (1 - γ) * ∑ t ∈ Finset.range (N + 1), γ ^ t * a t)
        Filter.atTop (𝓝 ((1 - γ) * ∑' t : ℕ, γ ^ t * a t)) :=
      ((hsum_a.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (1 - γ))
    have hlim_tail : Filter.Tendsto (fun N : ℕ ↦ (1 - γ) * γ ^ N * S N) Filter.atTop (𝓝 0) := by
      have hS_tend : Filter.Tendsto (fun N : ℕ ↦ γ ^ N * S N) Filter.atTop (𝓝 0) := by
        have ht0 : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop (𝓝 0) := tendsto_const_nhds
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 hsum_S.tendsto_atTop_zero
          (fun N ↦ mul_nonneg (pow_nonneg hγ0 N) (hS_nn N)) (fun _ ↦ le_rfl)
      simpa [mul_assoc] using hS_tend.const_mul (1 - γ)
    have hlim_rhs : Filter.Tendsto (fun N : ℕ ↦ (1 - γ) * a 0 +
          (1 - γ) ^ 2 * ∑ T ∈ Finset.range N, γ ^ T * S T + (1 - γ) * γ ^ N * S N)
        Filter.atTop (𝓝 ((1 - γ) * a 0 + (1 - γ) ^ 2 * ∑' T : ℕ, γ ^ T * S T + 0)) :=
      ((tendsto_const_nhds.add ((hsum_S.hasSum.tendsto_sum_nat).const_mul ((1 - γ) ^ 2))).add
        hlim_tail)
    have hid_eq : (1 - γ) * ∑' t : ℕ, γ ^ t * a t =
        (1 - γ) * a 0 + (1 - γ) ^ 2 * ∑' T : ℕ, γ ^ T * S T := by
      have hfn : (fun N : ℕ ↦ (1 - γ) * ∑ t ∈ Finset.range (N + 1), γ ^ t * a t) =
          (fun N : ℕ ↦ (1 - γ) * a 0 +
            (1 - γ) ^ 2 * ∑ T ∈ Finset.range N, γ ^ T * S T + (1 - γ) * γ ^ N * S N) :=
        funext (one_sub_mul_sum_range_eq_sum_by_parts a γ)
      rw [hfn] at hlim_a
      simpa using tendsto_nhds_unique hlim_a hlim_rhs
    have htsum_le : ∑' T : ℕ, γ ^ T * S T ≤ C₀ * (1 - γ)⁻¹ + M * (γ / (1 - γ) ^ 2) := by
      have hterm : ∀ T : ℕ, γ ^ T * S T ≤ C₀ * γ ^ T + M * ((T : ℝ) * γ ^ T) := fun T ↦ by
        calc γ ^ T * S T ≤ γ ^ T * (C₀ + M * (T : ℝ)) :=
              mul_le_mul_of_nonneg_left (hS_bound T) (pow_nonneg hγ0 T)
          _ = C₀ * γ ^ T + M * ((T : ℝ) * γ ^ T) := by ring
      calc ∑' T : ℕ, γ ^ T * S T
          ≤ ∑' T : ℕ, (C₀ * γ ^ T + M * ((T : ℝ) * γ ^ T)) :=
            hsum_S.tsum_le_tsum hterm ((hsum_geom.mul_left C₀).add (hsum_lin.mul_left M))
        _ = C₀ * ∑' T : ℕ, γ ^ T + M * ∑' T : ℕ, (T : ℝ) * γ ^ T := by
            rw [Summable.tsum_add (hsum_geom.mul_left C₀) (hsum_lin.mul_left M),
              tsum_mul_left, tsum_mul_left]
        _ = C₀ * (1 - γ)⁻¹ + M * (γ / (1 - γ) ^ 2) := by
            rw [tsum_geometric_of_lt_one hγ0 hγ1, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
    have h1g_pos : 0 < 1 - γ := sub_pos.mpr hγ1
    calc (1 - γ) * ∑' t : ℕ, γ ^ t * a t
        = (1 - γ) * a 0 + (1 - γ) ^ 2 * ∑' T : ℕ, γ ^ T * S T := hid_eq
      _ ≤ (1 - γ) * a 0 + (1 - γ) ^ 2 * (C₀ * (1 - γ)⁻¹ + M * (γ / (1 - γ) ^ 2)) := by
          gcongr
      _ = (1 - γ) * (a 0 + C₀) + M * γ := by field_simp; ring
      _ ≤ (1 - γ) * (a 0 + C₀) + M := by nlinarith
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ))
      (fun γ : ℝ ↦ (1 - γ) * ∑' t : ℕ, γ ^ t * a t) := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
    have hev : ∀ᶠ γ : ℝ in 𝓝[<] 1, γ ∈ Set.Ioo 0 1 := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with γ hγ0 hγ1
      exact ⟨hγ0, hγ1⟩
    exact hev.mono fun γ ⟨hγ0, hγ1⟩ ↦
      mul_nonneg (sub_nonneg.mpr hγ1.le)
        (tsum_nonneg fun t ↦ mul_nonneg (pow_nonneg hγ0.le t) (ha t))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨B₀, hB₀_nn, hbound⟩ :=
    bound_of_lt (hlim.trans_lt (lt_add_of_pos_right C (half_pos hε)))
  refine Filter.limsup_le_of_le hcobdd ?_
  rw [eventually_nhdsWithin_iff]
  have hlow : ∀ᶠ γ : ℝ in 𝓝 (1 : ℝ), max 0 (1 - ε / (2 * (B₀ + 1))) < γ :=
    eventually_gt_nhds (max_lt zero_lt_one (sub_lt_self 1 (by positivity)))
  filter_upwards [hlow] with γ hγ_low hγ_lt
  have hγ0 : 0 ≤ γ := (le_max_left 0 _).trans hγ_low.le
  have hγ1 : γ < 1 := hγ_lt
  have h1g : 1 - γ < ε / (2 * (B₀ + 1)) := by
    linarith [le_max_right (0 : ℝ) (1 - ε / (2 * (B₀ + 1))), hγ_low]
  have hB : (1 - γ) * B₀ ≤ ε / 2 := by
    calc (1 - γ) * B₀ ≤ (1 - γ) * (B₀ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (sub_nonneg.mpr hγ1.le)
      _ ≤ (ε / (2 * (B₀ + 1))) * (B₀ + 1) := by
          gcongr
      _ = ε / 2 := by field_simp
  linarith [hbound γ hγ0 hγ1]

end AbelianCesaro

/-! ### 3. Finite-Horizon Discounted Lost-Sales Bellman Value Function -/

section DiscountedBellman

/-- One-step state transition for the `(m + 1)`-period lead-time lost-sales dynamic program:
coordinate `0` receives leftover on-hand stock `max (x 0 - d) 0` plus arriving order (either `q`
when `m = 0` or `x 1` when `m ≥ 1`), and pipeline slots shift left with `q` entering the end. -/
def lostSalesStep (m : ℕ) (x : Fin (m + 1) → ℝ) (q d : ℝ) : Fin (m + 1) → ℝ :=
  Pi.single 0 (max (x 0 - d) 0) + Fin.tail (Fin.snoc (α := fun _ ↦ ℝ) x q)

lemma lostSalesStep_def (m : ℕ) (x : Fin (m + 1) → ℝ) (q d : ℝ) :
    lostSalesStep m x q d =
      Pi.single 0 (max (x 0 - d) 0) + Fin.tail (Fin.snoc (α := fun _ ↦ ℝ) x q) := by rfl

@[simp, grind =]
lemma lostSalesStep_apply (m : ℕ) (x : Fin (m + 1) → ℝ) (q d : ℝ) (i : Fin (m + 1)) :
    lostSalesStep m x q d i =
      (if i = 0 then max (x 0 - d) 0 else 0) +
        (if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q) := by
  classical
  rw [lostSalesStep_def, Pi.add_apply, Pi.single_apply]
  congr 1
  change Fin.snoc (α := fun _ ↦ ℝ) x q i.succ = _
  cases i using Fin.lastCases with
  | last =>
    have hnot : ¬ (Fin.last m).1 < m := by simp
    simp only [hnot, ↓reduceDIte, Fin.succ_last, Fin.snoc_last]
  | cast j =>
    have hj : (j.castSucc : Fin (m + 1)).1 < m := j.isLt
    simp only [hj, ↓reduceDIte, Fin.succ_castSucc, Fin.snoc_castSucc]
    rfl

/-- Nonnegativity of `lostSalesStep` under nonnegative state `x` and order `q`. -/
lemma lostSalesStep_nonneg {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : ∀ i, 0 ≤ x i) {q : ℝ}
    (hq : 0 ≤ q) (d : ℝ) (i : Fin (m + 1)) : 0 ≤ lostSalesStep m x q d i := by
  rw [lostSalesStep_apply]
  refine add_nonneg (by split_ifs <;> [exact le_max_right _ _; exact le_rfl]) ?_
  split_ifs <;> [exact hx _; exact hq]

/-- Monotonicity of `lostSalesStep` in state `x` and order `q`. -/
lemma lostSalesStep_mono {m : ℕ} {x y : Fin (m + 1) → ℝ} (hxy : x ≤ y) {q₁ q₂ : ℝ}
    (hq : q₁ ≤ q₂) (d : ℝ) : lostSalesStep m x q₁ d ≤ lostSalesStep m y q₂ d := by
  intro i
  rw [lostSalesStep_apply, lostSalesStep_apply]
  refine add_le_add ?_ ?_
  · split_ifs
    · exact max_le_max_right 0 (sub_le_sub_right (hxy 0) d)
    · exact le_rfl
  · split_ifs
    · exact hxy _
    · exact hq

/-- Coordinate sum conservation under `lostSalesStep`. -/
lemma sum_lostSalesStep (m : ℕ) (x : Fin (m + 1) → ℝ) (q d : ℝ) :
    ∑ i, lostSalesStep m x q d i = max (x 0 - d) 0 + (∑ i, x i - x 0) + q := by
  let f : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) x q
  have h1 : ∑ i, f i = x 0 + ∑ i, Fin.tail f i := by
    rw [Fin.sum_univ_succ]
    rfl
  have h2 : ∑ i, f i = ∑ i, x i + q := by simp [f, Fin.sum_univ_castSucc]
  have htail : ∑ i, Fin.tail f i = ∑ i, x i - x 0 + q := by linarith
  classical
  rw [lostSalesStep_def]
  simp_rw [Pi.add_apply]
  rw [Finset.sum_add_distrib, Finset.sum_pi_single']
  simp only [Finset.mem_univ, ↓reduceIte]
  change max (x 0 - d) 0 + ∑ i, Fin.tail f i = max (x 0 - d) 0 + (∑ i, x i - x 0) + q
  linarith

private lemma sum_abs_lostSalesStep_sub_le (m : ℕ) (x y : Fin (m + 1) → ℝ) (q₁ q₂ d : ℝ) :
    ∑ i, |lostSalesStep m x q₁ d i - lostSalesStep m y q₂ d i| ≤
      ∑ i, |x i - y i| + |q₁ - q₂| := by
  have hmax : |max (x 0 - d) 0 - max (y 0 - d) 0| ≤ |x 0 - y 0| := by
    have hsub (a b : ℝ) : max (a - d) 0 - max (b - d) 0 ≤ |a - b| := by
      rcases le_total (a - d) 0 with ha | ha
      · rw [max_eq_right ha]; exact (sub_nonpos.mpr (le_max_right _ _)).trans (abs_nonneg _)
      · rw [max_eq_left ha]
        calc a - d - max (b - d) 0 ≤ a - d - (b - d) := sub_le_sub_left (le_max_left _ _) _
          _ = a - b := by ring
          _ ≤ |a - b| := le_abs_self _
    have h1 := hsub (x 0) (y 0)
    have h2 : max (y 0 - d) 0 - max (x 0 - d) 0 ≤ |x 0 - y 0| := by
      rw [abs_sub_comm]; exact hsub (y 0) (x 0)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hsum_tail : ∑ i : Fin (m + 1),
      |(if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
        (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂)| =
      (∑ i : Fin (m + 1), |x i - y i| - |x 0 - y 0|) + |q₁ - q₂| := by
    let f : Fin (m + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ |x i - y i|) |q₁ - q₂|
    have hs1 : ∑ i : Fin (m + 2), f i = |x 0 - y 0| + ∑ i : Fin (m + 1), f i.succ := by
      rw [Fin.sum_univ_succ]; rfl
    have hs2 : ∑ i : Fin (m + 2), f i = ∑ i : Fin (m + 1), |x i - y i| + |q₁ - q₂| := by
      simp [f, Fin.sum_univ_castSucc]
    have hsucc : ∀ i : Fin (m + 1),
        |(if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
          (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂)| = f i.succ := fun i ↦ by
      cases i using Fin.lastCases with
      | last =>
        have hnot : ¬ (Fin.last m).1 < m := by simp
        simp only [hnot, ↓reduceDIte, f, Fin.succ_last, Fin.snoc_last]
      | cast j =>
        have hj : (j.castSucc : Fin (m + 1)).1 < m := j.isLt
        simp only [hj, ↓reduceDIte, f, Fin.succ_castSucc, Fin.snoc_castSucc]
        rfl
    simp_rw [hsucc]
    linarith
  calc ∑ i, |lostSalesStep m x q₁ d i - lostSalesStep m y q₂ d i|
      ≤ ∑ i : Fin (m + 1),
          ((if i = 0 then |max (x 0 - d) 0 - max (y 0 - d) 0| else 0) +
            |(if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
              (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂)|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [lostSalesStep_apply, lostSalesStep_apply]
        calc |(if i = 0 then max (x 0 - d) 0 else 0) +
                (if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
              ((if i = 0 then max (y 0 - d) 0 else 0) +
                (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂))|
            = |((if i = 0 then max (x 0 - d) 0 else 0) -
                (if i = 0 then max (y 0 - d) 0 else 0)) +
              ((if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
                (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂))| := by
              congr 1; ring
          _ ≤ |(if i = 0 then max (x 0 - d) 0 else 0) -
                (if i = 0 then max (y 0 - d) 0 else 0)| +
              |(if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
                (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂)| := abs_add_le _ _
          _ = (if i = 0 then |max (x 0 - d) 0 - max (y 0 - d) 0| else 0) +
              |(if hi : i.1 < m then x ⟨i.1 + 1, by omega⟩ else q₁) -
                (if hi : i.1 < m then y ⟨i.1 + 1, by omega⟩ else q₂)| := by
              split_ifs <;> simp
    _ = |max (x 0 - d) 0 - max (y 0 - d) 0| +
          ((∑ i : Fin (m + 1), |x i - y i| - |x 0 - y 0|) + |q₁ - q₂|) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hsum_tail]
    _ ≤ ∑ i, |x i - y i| + |q₁ - q₂| := by linarith

@[continuity, fun_prop]
private lemma continuous_lostSalesStep (m : ℕ) :
    Continuous (fun p : (Fin (m + 1) → ℝ) × ℝ × ℝ ↦ lostSalesStep m p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ ?_
  simp only [lostSalesStep_apply]
  refine Continuous.add ?_ ?_
  · split_ifs
    · exact (((continuous_apply 0).comp continuous_fst).sub
        (continuous_snd.comp continuous_snd)).max continuous_const
    · exact continuous_const
  · split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact continuous_fst.comp continuous_snd

/-- One-period expected holding and shortage cost at state `x : Fin (m + 1) → ℝ` under demand
law `μ`, shortage penalty `p`, and holding cost `h`. -/
noncomputable def lostSalesStateCost {m : ℕ} (μ : Measure ℝ) (p h : ℝ)
    (x : Fin (m + 1) → ℝ) : ℝ :=
  ∫ d, (h * max (x 0 - d) 0 + p * max (d - x 0) 0) ∂μ

lemma lostSalesStateCost_def {m : ℕ} (μ : Measure ℝ) (p h : ℝ) (x : Fin (m + 1) → ℝ) :
    lostSalesStateCost μ p h x = ∫ d, (h * max (x 0 - d) 0 + p * max (d - x 0) 0) ∂μ := by rfl

/-- Integrability of the one-period holding and shortage integrand under finite measure `μ`. -/
lemma integrable_lostSalesStateCostIntegrand {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (p h a : ℝ) :
    Integrable (fun d ↦ h * max (a - d) 0 + p * max (d - a) 0) μ := by
  refine ((integrable_const ((|h| + |p|) * |a|)).add
    (hμ.norm.const_mul (|h| + |p|))).mono' (by fun_prop) (Filter.Eventually.of_forall fun d ↦ ?_)
  have hmax (u v : ℝ) : |max (u - v) 0| ≤ |u| + |v| := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans ((abs_sub u v).trans (by linarith [abs_nonneg u])))
      (add_nonneg (abs_nonneg u) (abs_nonneg v))
  have h1 := hmax a d
  have h2 : |max (d - a) 0| ≤ |a| + |d| := by simpa only [add_comm |d| |a|] using hmax d a
  calc ‖h * max (a - d) 0 + p * max (d - a) 0‖
      = |h * max (a - d) 0 + p * max (d - a) 0| := Real.norm_eq_abs _
    _ ≤ |h| * |max (a - d) 0| + |p| * |max (d - a) 0| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |h| * (|a| + |d|) + |p| * (|a| + |d|) := by gcongr
    _ = (|h| + |p|) * |a| + (|h| + |p|) * ‖d‖ := by rw [Real.norm_eq_abs]; ring

/-- Nonnegativity of `lostSalesStateCost μ p h x` for `0 ≤ p` and `0 ≤ h`. -/
lemma lostSalesStateCost_nonneg {m : ℕ} (μ : Measure ℝ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (x : Fin (m + 1) → ℝ) : 0 ≤ lostSalesStateCost μ p h x :=
  integral_nonneg fun _ ↦ add_nonneg (mul_nonneg hh (le_max_right _ _))
    (mul_nonneg hp (le_max_right _ _))

private lemma abs_lostSalesStateCost_sub_le {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (x y : Fin (m + 1) → ℝ) :
    |lostSalesStateCost μ p h x - lostSalesStateCost μ p h y| ≤ (h + p) * |x 0 - y 0| := by
  have hint_x := integrable_lostSalesStateCostIntegrand hμ p h (x 0)
  have hint_y := integrable_lostSalesStateCostIntegrand hμ p h (y 0)
  rw [lostSalesStateCost_def, lostSalesStateCost_def, ← integral_sub hint_x hint_y]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ d, |(h * max (x 0 - d) 0 + p * max (d - x 0) 0) -
          (h * max (y 0 - d) 0 + p * max (d - y 0) 0)| ∂μ
      ≤ ∫ _d, (h + p) * |x 0 - y 0| ∂μ := by
        refine integral_mono (hint_x.sub hint_y).abs (integrable_const _) fun d ↦ ?_
        have h1 : |max (x 0 - d) 0 - max (y 0 - d) 0| ≤ |x 0 - y 0| := by
          rw [abs_sub_le_iff]
          constructor <;>
          · rcases le_total (x 0 - d) 0 with hx | hx <;>
              rcases le_total (y 0 - d) 0 with hy | hy <;>
              simp [*] <;> linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        have h2 : |max (d - x 0) 0 - max (d - y 0) 0| ≤ |x 0 - y 0| := by
          rw [abs_sub_le_iff]
          constructor <;>
          · rcases le_total (d - x 0) 0 with hx | hx <;>
              rcases le_total (d - y 0) 0 with hy | hy <;>
              simp [*] <;> linarith [le_abs_self (x 0 - y 0), neg_le_abs (x 0 - y 0)]
        calc |(h * max (x 0 - d) 0 + p * max (d - x 0) 0) -
                (h * max (y 0 - d) 0 + p * max (d - y 0) 0)|
            = |h * (max (x 0 - d) 0 - max (y 0 - d) 0) +
                p * (max (d - x 0) 0 - max (d - y 0) 0)| := by congr 1; ring
          _ ≤ h * |max (x 0 - d) 0 - max (y 0 - d) 0| +
                p * |max (d - x 0) 0 - max (d - y 0) 0| := by
              refine (abs_add_le _ _).trans ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hp]
          _ ≤ h * |x 0 - y 0| + p * |x 0 - y 0| := by gcongr
          _ = (h + p) * |x 0 - y 0| := by ring
    _ = (h + p) * |x 0 - y 0| := by simp

/-- Linear growth upper bound on `lostSalesStateCost` in `|x 0|` and `∫ |d|`. -/
lemma lostSalesStateCost_le {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (x : Fin (m + 1) → ℝ) :
    lostSalesStateCost μ p h x ≤ (h + p) * |x 0| + (h + p) * ∫ d, |d| ∂μ := by
  have hint := integrable_lostSalesStateCostIntegrand hμ p h (x 0)
  have habs : Integrable (fun d : ℝ ↦ |d|) μ := hμ.abs
  rw [lostSalesStateCost_def]
  calc ∫ d, (h * max (x 0 - d) 0 + p * max (d - x 0) 0) ∂μ
      ≤ ∫ d, ((h + p) * |x 0| + (h + p) * |d|) ∂μ := by
        refine integral_mono hint ((integrable_const _).add (habs.const_mul (h + p))) fun d ↦ ?_
        have h1 : max (x 0 - d) 0 ≤ |x 0| + |d| :=
          max_le ((le_abs_self _).trans ((abs_sub (x 0) d).trans (by linarith [abs_nonneg (x 0)])))
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
        have h2 : max (d - x 0) 0 ≤ |d| + |x 0| :=
          max_le ((le_abs_self _).trans ((abs_sub d (x 0)).trans (by linarith [abs_nonneg d])))
            (add_nonneg (abs_nonneg _) (abs_nonneg _))
        have h3 := mul_le_mul_of_nonneg_left h1 hh
        have h4 := mul_le_mul_of_nonneg_left h2 hp
        linarith
    _ = (h + p) * |x 0| + (h + p) * ∫ d, |d| ∂μ := by
        rw [integral_add (integrable_const _) (habs.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]

/-- Finite-horizon `γ`-discounted Bellman value function for the `(m + 1)`-period lead-time
lost-sales inventory system. -/
noncomputable def lostSalesDiscValue {m : ℕ} (μ : Measure ℝ) (p h γ : ℝ) :
    ℕ → (Fin (m + 1) → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, x => lostSalesStateCost μ p h x + γ * sInf
      ((fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ) '' Set.Ici 0)

@[simp, grind =]
lemma lostSalesDiscValue_zero {m : ℕ} (μ : Measure ℝ) (p h γ : ℝ) (x : Fin (m + 1) → ℝ) :
    lostSalesDiscValue μ p h γ 0 x = 0 := by rfl

@[simp, grind =]
lemma lostSalesDiscValue_succ {m : ℕ} (μ : Measure ℝ) (p h γ : ℝ) (n : ℕ)
    (x : Fin (m + 1) → ℝ) :
    lostSalesDiscValue μ p h γ (n + 1) x = lostSalesStateCost μ p h x + γ * sInf
      ((fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ) '' Set.Ici 0) := by
  rfl

/-- Nonnegativity of `lostSalesDiscValue` for `0 ≤ p`, `0 ≤ h`, `0 ≤ γ`. -/
theorem lostSalesDiscValue_nonneg {m : ℕ} (μ : Measure ℝ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hγ : 0 ≤ γ) : ∀ (n : ℕ) (x : Fin (m + 1) → ℝ), 0 ≤ lostSalesDiscValue μ p h γ n x
  | 0, _ => le_rfl
  | n + 1, x => by
    rw [lostSalesDiscValue_succ]
    refine add_nonneg (lostSalesStateCost_nonneg μ hp hh x) (mul_nonneg hγ ?_)
    refine le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
    rintro _ ⟨q, _, rfl⟩
    exact integral_nonneg fun d ↦ lostSalesDiscValue_nonneg μ hp hh hγ n _

/-- The Bellman minimization objective over `Set.Ici 0` is bounded below by `0`. -/
theorem bddBelow_lostSalesDiscValue_step {m : ℕ} (μ : Measure ℝ) {p h γ : ℝ} (hp : 0 ≤ p)
    (hh : 0 ≤ h) (hγ : 0 ≤ γ) (n : ℕ) (x : Fin (m + 1) → ℝ) :
    BddBelow ((fun q ↦
      ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ) '' Set.Ici 0) :=
  ⟨0, by
    rintro _ ⟨q, _, rfl⟩
    exact integral_nonneg fun d ↦ lostSalesDiscValue_nonneg μ hp hh hγ n _⟩

private def discLip (p h γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (h + p) + γ * discLip p h γ n

private lemma discLip_nonneg {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    ∀ n : ℕ, 0 ≤ discLip p h γ n
  | 0 => le_rfl
  | n + 1 => add_nonneg (add_nonneg hh hp) (mul_nonneg hγ (discLip_nonneg hp hh hγ n))

private lemma one_sub_mul_discLip_le {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1) : ∀ n : ℕ, (1 - γ) * discLip p h γ n ≤ h + p
  | 0 => by simp only [discLip, mul_zero]; positivity
  | n + 1 => by
    have ih := one_sub_mul_discLip_le hp hh hγ0 hγ1 n
    have hnn := discLip_nonneg hp hh hγ0 n
    rw [discLip]
    nlinarith

private lemma continuous_of_sum_abs_lip {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |f x - f y| ≤ L * ∑ i, |x i - y i|) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let K : ℝ := L + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos hL zero_lt_one
  refine ⟨ε / (K * (m + 1)), div_pos hε (mul_pos hK (by positivity)), fun {y} hy ↦ ?_⟩
  have hcoord : ∑ i : Fin (m + 1), |y i - x i| < ε / K := by
    have hle : ∑ i : Fin (m + 1), |y i - x i| ≤ (m + 1 : ℝ) * dist y x := by
      calc ∑ i : Fin (m + 1), |y i - x i|
          ≤ ∑ _i : Fin (m + 1), dist y x := Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist y x i
        _ = (m + 1 : ℝ) * dist y x := by simp
    have hlt : (m + 1 : ℝ) * dist y x < (m + 1 : ℝ) * (ε / (K * (m + 1))) :=
      mul_lt_mul_of_pos_left hy (by positivity)
    have hmne : (m : ℝ) + 1 ≠ 0 := by positivity
    calc ∑ i, |y i - x i| ≤ (m + 1 : ℝ) * dist y x := hle
      _ < (m + 1 : ℝ) * (ε / (K * (m + 1))) := hlt
      _ = ε / K := by field_simp
  rw [Real.dist_eq]
  calc |f y - f x| ≤ L * ∑ i, |y i - x i| := hlip y x
    _ ≤ K * ∑ i, |y i - x i| := by gcongr; linarith
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hcoord hK
    _ = ε := mul_div_cancel₀ _ hK.ne'

private lemma abs_lostSalesDiscValue_sub_le_and_integrable {m : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hγ : 0 ≤ γ) :
    ∀ n : ℕ,
      (∀ x y : Fin (m + 1) → ℝ,
        |lostSalesDiscValue μ p h γ n x - lostSalesDiscValue μ p h γ n y| ≤
          discLip p h γ n * ∑ i, |x i - y i|) ∧
      (∀ x : Fin (m + 1) → ℝ, ∀ q : ℝ,
        Integrable (fun d ↦ lostSalesDiscValue μ p h γ n (lostSalesStep m x q d)) μ)
  | 0 => ⟨fun x y ↦ by simp [discLip], fun _ _ ↦ by simp⟩
  | n + 1 => by
    obtain ⟨ih_lip, ih_int⟩ := abs_lostSalesDiscValue_sub_le_and_integrable hμ hp hh hγ n
    let L := discLip p h γ n
    have hL_nn : 0 ≤ L := discLip_nonneg hp hh hγ n
    have hQ_lip (x y : Fin (m + 1) → ℝ) (q₁ q₂ : ℝ) :
        |∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q₁ d) ∂μ -
          ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m y q₂ d) ∂μ| ≤
          L * (∑ i, |x i - y i| + |q₁ - q₂|) := by
      rw [← integral_sub (ih_int x q₁) (ih_int y q₂)]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ d, |lostSalesDiscValue μ p h γ n (lostSalesStep m x q₁ d) -
              lostSalesDiscValue μ p h γ n (lostSalesStep m y q₂ d)| ∂μ
          ≤ ∫ _d, L * (∑ i, |x i - y i| + |q₁ - q₂|) ∂μ := by
            refine integral_mono ((ih_int x q₁).sub (ih_int y q₂)).abs (integrable_const _)
              fun d ↦ (ih_lip _ _).trans ?_
            exact mul_le_mul_of_nonneg_left (sum_abs_lostSalesStep_sub_le m x y q₁ q₂ d) hL_nn
        _ = L * (∑ i, |x i - y i| + |q₁ - q₂|) := by simp
    have hV_lip (x y : Fin (m + 1) → ℝ) :
        |lostSalesDiscValue μ p h γ (n + 1) x - lostSalesDiscValue μ p h γ (n + 1) y| ≤
          discLip p h γ (n + 1) * ∑ i, |x i - y i| := by
      let Q (z : Fin (m + 1) → ℝ) (q : ℝ) : ℝ :=
        ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m z q d) ∂μ
      have hinf_one (u v : Fin (m + 1) → ℝ) :
          sInf (Q u '' Set.Ici 0) - sInf (Q v '' Set.Ici 0) ≤ L * ∑ i, |u i - v i| := by
        rw [sub_le_comm]
        refine le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
        rintro _ ⟨q, hq, rfl⟩
        have hle1 : sInf (Q u '' Set.Ici 0) ≤ Q u q :=
          csInf_le (bddBelow_lostSalesDiscValue_step μ hp hh hγ n u) ⟨q, hq, rfl⟩
        have hle2 := (abs_le.mp (hQ_lip u v q q)).2
        simp only [sub_self, abs_zero, add_zero] at hle2
        linarith
      have hinf_abs : |sInf (Q x '' Set.Ici 0) - sInf (Q y '' Set.Ici 0)| ≤ L * ∑ i, |x i - y i| :=
        abs_le.mpr ⟨by simpa [abs_sub_comm, sub_neg_eq_add] using
          (neg_le_neg (hinf_one y x)), hinf_one x y⟩
      have hst : |lostSalesStateCost μ p h x - lostSalesStateCost μ p h y| ≤
          (h + p) * ∑ i, |x i - y i| := by
        refine (abs_lostSalesStateCost_sub_le hμ hp hh x y).trans ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i - y i)) (Finset.mem_univ 0))
          (add_nonneg hh hp)
      rw [lostSalesDiscValue_succ, lostSalesDiscValue_succ, discLip]
      calc |(lostSalesStateCost μ p h x + γ * sInf (Q x '' Set.Ici 0)) -
              (lostSalesStateCost μ p h y + γ * sInf (Q y '' Set.Ici 0))|
          = |(lostSalesStateCost μ p h x - lostSalesStateCost μ p h y) +
              γ * (sInf (Q x '' Set.Ici 0) - sInf (Q y '' Set.Ici 0))| := by congr 1; ring
        _ ≤ |lostSalesStateCost μ p h x - lostSalesStateCost μ p h y| +
              γ * |sInf (Q x '' Set.Ici 0) - sInf (Q y '' Set.Ici 0)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg hγ]
        _ ≤ ((h + p) + γ * L) * ∑ i, |x i - y i| := by
            have := mul_le_mul_of_nonneg_left hinf_abs hγ
            linarith
    have hV_cont : Continuous (lostSalesDiscValue μ p h γ (n + 1)) :=
      continuous_of_sum_abs_lip (discLip_nonneg hp hh hγ (n + 1)) hV_lip
    refine ⟨hV_lip, fun x q ↦ ?_⟩
    let c0 := |lostSalesDiscValue (m := m) μ p h γ (n + 1) 0|
    let L1 := discLip p h γ (n + 1)
    have hL1_nn : 0 ≤ L1 := discLip_nonneg hp hh hγ (n + 1)
    have habs : Integrable (fun d : ℝ ↦ |d|) μ := hμ.abs
    have hbound_int : Integrable (fun d : ℝ ↦ c0 + L1 * (∑ i, |x i| + |q| + |d|)) μ :=
      (integrable_const _).add (((integrable_const _).add habs).const_mul L1)
    refine hbound_int.mono' (hV_cont.comp ((continuous_lostSalesStep m).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun d ↦ ?_)
    have hnorm : ‖lostSalesDiscValue μ p h γ (n + 1) (lostSalesStep m x q d)‖ ≤
        c0 + L1 * ∑ i, |lostSalesStep m x q d i| := by
      rw [Real.norm_eq_abs]
      calc |lostSalesDiscValue μ p h γ (n + 1) (lostSalesStep m x q d)|
          = |(lostSalesDiscValue μ p h γ (n + 1) (lostSalesStep m x q d) -
                lostSalesDiscValue (m := m) μ p h γ (n + 1) 0) +
              lostSalesDiscValue (m := m) μ p h γ (n + 1) 0| := by congr 1; ring
        _ ≤ |lostSalesDiscValue μ p h γ (n + 1) (lostSalesStep m x q d) -
              lostSalesDiscValue (m := m) μ p h γ (n + 1) 0| + c0 := abs_add_le _ _
        _ ≤ L1 * ∑ i, |lostSalesStep m x q d i - 0| + c0 := by
            gcongr; exact hV_lip _ _
        _ = c0 + L1 * ∑ i, |lostSalesStep m x q d i| := by simp [add_comm]
    refine hnorm.trans ?_
    have hstep_sum : ∑ i, |lostSalesStep m x q d i| ≤ ∑ i, |x i| + |q| + |d| := by
      have h1 := sum_abs_lostSalesStep_sub_le m x 0 q 0 d
      simp only [Pi.zero_apply, sub_zero] at h1
      have h2 : ∑ i, |lostSalesStep m 0 0 d i| ≤ |d| := by
        classical
        have hzero : lostSalesStep m 0 0 d = Pi.single 0 (max (-d) 0) := by
          ext i
          rw [lostSalesStep_apply, Pi.single_apply]
          simp
        rw [hzero]
        have hsingle : ∑ i : Fin (m + 1), |(Pi.single 0 (max (-d) 0) : Fin (m + 1) → ℝ) i| =
            |max (-d) 0| := by
          trans ∑ i : Fin (m + 1), (Pi.single 0 |max (-d) 0| : Fin (m + 1) → ℝ) i
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i = 0 <;> simp [hi]
          · simp
        rw [hsingle, abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs d) (abs_nonneg d)
      calc ∑ i, |lostSalesStep m x q d i|
          ≤ ∑ i, |lostSalesStep m x q d i - lostSalesStep m 0 0 d i| +
              ∑ i, |lostSalesStep m 0 0 d i| := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa using abs_add_le (lostSalesStep m x q d i - lostSalesStep m 0 0 d i)
              (lostSalesStep m 0 0 d i)
        _ ≤ (∑ i, |x i| + |q|) + |d| := by linarith
        _ = ∑ i, |x i| + |q| + |d| := by ring
    gcongr

/-- Integrability of `d ↦ lostSalesDiscValue μ p h γ n (lostSalesStep m x q d)` under `μ`. -/
lemma integrable_lostSalesDiscValue_step {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (n : ℕ)
    (x : Fin (m + 1) → ℝ) (q : ℝ) :
    Integrable (fun d ↦ lostSalesDiscValue μ p h γ n (lostSalesStep m x q d)) μ :=
  (abs_lostSalesDiscValue_sub_le_and_integrable (m := m) hμ hp hh hγ n).2 x q

/-- Continuity of `lostSalesDiscValue μ p h γ n` on `Fin (m + 1) → ℝ`. -/
theorem continuous_lostSalesDiscValue {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (n : ℕ) :
    Continuous (lostSalesDiscValue (m := m) μ p h γ n) :=
  continuous_of_sum_abs_lip (discLip_nonneg hp hh hγ n)
    (abs_lostSalesDiscValue_sub_le_and_integrable (m := m) hμ hp hh hγ n).1

/-- Continuity of the one-step Bellman continuation `(x, q) ↦ ∫ d, V_n (step m x q d) ∂μ`. -/
theorem continuous_integral_lostSalesDiscValue_step {m : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hγ : 0 ≤ γ) (n : ℕ) :
    Continuous (fun z : (Fin (m + 1) → ℝ) × ℝ ↦
      ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m z.1 z.2 d) ∂μ) := by
  have hlip := (abs_lostSalesDiscValue_sub_le_and_integrable (m := m) hμ hp hh hγ n).1
  have hint := (abs_lostSalesDiscValue_sub_le_and_integrable (m := m) hμ hp hh hγ n).2
  refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let K : ℝ := discLip p h γ n + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (discLip_nonneg hp hh hγ n) zero_lt_one
  refine ⟨ε / (K * (m + 2)), div_pos hε (mul_pos hK (by positivity)), fun {w} hw ↦ ?_⟩
  rw [Prod.dist_eq] at hw
  have hdist1 : dist w.1 z.1 < ε / (K * (m + 2)) := (le_max_left _ _).trans_lt hw
  have hdist2 : |w.2 - z.2| < ε / (K * (m + 2)) := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt hw
  have hsum : ∑ i, |w.1 i - z.1 i| + |w.2 - z.2| < ε / K := by
    have hle : ∑ i : Fin (m + 1), |w.1 i - z.1 i| ≤ (m + 1 : ℝ) * dist w.1 z.1 := by
      calc ∑ i : Fin (m + 1), |w.1 i - z.1 i|
          ≤ ∑ _i : Fin (m + 1), dist w.1 z.1 :=
            Finset.sum_le_sum fun i _ ↦ dist_le_pi_dist w.1 z.1 i
        _ = (m + 1 : ℝ) * dist w.1 z.1 := by simp
    have hlt : (m + 1 : ℝ) * dist w.1 z.1 + |w.2 - z.2| <
        (m + 1 : ℝ) * (ε / (K * (m + 2))) + ε / (K * (m + 2)) := by gcongr
    have hmne : (m : ℝ) + 2 ≠ 0 := by positivity
    calc ∑ i, |w.1 i - z.1 i| + |w.2 - z.2|
        ≤ (m + 1 : ℝ) * dist w.1 z.1 + |w.2 - z.2| := by gcongr
      _ < (m + 1 : ℝ) * (ε / (K * (m + 2))) + ε / (K * (m + 2)) := hlt
      _ = ε / K := by field_simp; ring
  rw [Real.dist_eq, ← integral_sub (hint w.1 w.2) (hint z.1 z.2)]
  refine abs_integral_le_integral_abs.trans_lt ?_
  calc ∫ d, |lostSalesDiscValue μ p h γ n (lostSalesStep m w.1 w.2 d) -
          lostSalesDiscValue μ p h γ n (lostSalesStep m z.1 z.2 d)| ∂μ
      ≤ ∫ _d, discLip p h γ n * (∑ i, |w.1 i - z.1 i| + |w.2 - z.2|) ∂μ := by
        refine integral_mono ((hint w.1 w.2).sub (hint z.1 z.2)).abs (integrable_const _)
          fun d ↦ (hlip _ _).trans ?_
        exact mul_le_mul_of_nonneg_left (sum_abs_lostSalesStep_sub_le m w.1 z.1 w.2 z.2 d)
          (discLip_nonneg hp hh hγ n)
    _ = discLip p h γ n * (∑ i, |w.1 i - z.1 i| + |w.2 - z.2|) := by simp
    _ ≤ K * (∑ i, |w.1 i - z.1 i| + |w.2 - z.2|) := by gcongr; linarith
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hsum hK
    _ = ε := mul_div_cancel₀ _ hK.ne'

/-- For horizons `n ≤ m + 1`, `lostSalesDiscValue μ p h γ n x` depends only on coordinates `< n`. -/
theorem lostSalesDiscValue_eq_of_eqOn_lt {m : ℕ} (μ : Measure ℝ) (p h γ : ℝ) :
    ∀ {n : ℕ}, n ≤ m + 1 → ∀ {x y : Fin (m + 1) → ℝ},
      (∀ i : Fin (m + 1), i.1 < n → x i = y i) →
        lostSalesDiscValue μ p h γ n x = lostSalesDiscValue μ p h γ n y
  | 0, _, _, _, _ => rfl
  | n + 1, hn, x, y, hxy => by
    have h0 : x 0 = y 0 := hxy 0 (by simp)
    have hst : lostSalesStateCost μ p h x = lostSalesStateCost μ p h y := by
      simp [lostSalesStateCost_def, h0]
    have hstep (q d : ℝ) : ∀ i : Fin (m + 1), i.1 < n →
        lostSalesStep m x q d i = lostSalesStep m y q d i := fun i hi ↦ by
      rw [lostSalesStep_apply, lostSalesStep_apply]
      have him : i.1 < m := by omega
      simp only [him, ↓reduceDIte]
      have hsucc : x ⟨i.1 + 1, by omega⟩ = y ⟨i.1 + 1, by omega⟩ :=
        hxy ⟨i.1 + 1, by omega⟩ (Nat.succ_lt_succ hi)
      have hif0 : (if i = 0 then max (x 0 - d) 0 else 0) =
          (if i = 0 then max (y 0 - d) 0 else 0) := by split_ifs <;> simp [h0]
      rw [hif0, hsucc]
    rw [lostSalesDiscValue_succ, lostSalesDiscValue_succ, hst]
    congr 2
    refine congrArg sInf ?_
    ext v
    simp only [Set.mem_image]
    constructor <;> rintro ⟨q, hq, rfl⟩ <;>
      refine ⟨q, hq, integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)⟩
    · exact (lostSalesDiscValue_eq_of_eqOn_lt μ p h γ (by omega) (hstep q d)).symm
    · exact lostSalesDiscValue_eq_of_eqOn_lt μ p h γ (by omega) (hstep q d)

/-- Coercivity lower bound: `lostSalesDiscValue μ p h γ n y` dominates `γ^k * h * (y k - ∫ |d|)`
for `k ≤ m` and `k + 1 ≤ n`. -/
theorem lostSalesDiscValue_ge_pow_mul {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    ∀ k : ℕ, (hk : k ≤ m) → ∀ n : ℕ, k + 1 ≤ n → ∀ y : Fin (m + 1) → ℝ,
      γ ^ k * h * (y ⟨k, by omega⟩ - ∫ d, |d| ∂μ) ≤ lostSalesDiscValue μ p h γ n y
  | 0, _, n + 1, _, y => by
    have hst : h * (y 0 - ∫ d, |d| ∂μ) ≤ lostSalesStateCost μ p h y := by
      have habs : Integrable (fun d : ℝ ↦ |d|) μ := hμ.abs
      have hint : Integrable (fun d : ℝ ↦ h * (y 0 - |d|)) μ :=
        ((integrable_const _).sub habs).const_mul h
      have hint_cost := integrable_lostSalesStateCostIntegrand hμ p h (y 0)
      have hle : ∀ d : ℝ, h * (y 0 - |d|) ≤ h * max (y 0 - d) 0 + p * max (d - y 0) 0 := fun d ↦ by
        have hd : y 0 - |d| ≤ max (y 0 - d) 0 :=
          le_max_of_le_left (sub_le_sub_left (le_abs_self d) (y 0))
        linarith [mul_le_mul_of_nonneg_left hd hh, mul_nonneg hp (le_max_right (d - y 0) 0)]
      calc h * (y 0 - ∫ d, |d| ∂μ)
          = ∫ d, h * (y 0 - |d|) ∂μ := by
            rw [integral_const_mul, integral_sub (integrable_const _) habs, integral_const,
              probReal_univ, one_smul]
        _ ≤ lostSalesStateCost μ p h y := integral_mono hint hint_cost hle
    have hinf_nn : 0 ≤ sInf
        ((fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m y q d) ∂μ) '' Set.Ici 0) :=
      le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) fun _ ⟨q, _, hq⟩ ↦
        hq ▸ integral_nonneg fun d ↦ lostSalesDiscValue_nonneg μ hp hh hγ n _
    rw [pow_zero, one_mul, lostSalesDiscValue_succ]
    change h * (y 0 - ∫ d, |d| ∂μ) ≤ lostSalesStateCost μ p h y + γ * _
    linarith [mul_nonneg hγ hinf_nn]
  | k + 1, hk, n + 1, hn, y => by
    have ih := lostSalesDiscValue_ge_pow_mul hμ hp hh hγ k (Nat.le_of_succ_le hk) n
      (Nat.le_of_succ_le_succ hn)
    have hinf : γ ^ k * h * (y ⟨k + 1, by omega⟩ - ∫ d, |d| ∂μ) ≤
        sInf ((fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m y q d) ∂μ) ''
          Set.Ici 0) := by
      refine le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
      rintro _ ⟨q, _, rfl⟩
      have hcoord (d : ℝ) : y ⟨k + 1, by omega⟩ ≤ lostSalesStep m y q d ⟨k, by omega⟩ := by
        rw [lostSalesStep_apply]
        have hkm : k < m := hk
        simp only [hkm, ↓reduceDIte]
        by_cases hk0 : (⟨k, by omega⟩ : Fin (m + 1)) = 0
        · simp only [hk0, ↓reduceIte]
          have h0 : k = 0 := congrArg Fin.val hk0
          subst h0
          linarith [le_max_right (y 0 - d) 0]
        · simp only [hk0, ↓reduceIte, zero_add]; rfl
      have hpt (d : ℝ) : γ ^ k * h * (y ⟨k + 1, by omega⟩ - ∫ d', |d'| ∂μ) ≤
          lostSalesDiscValue μ p h γ n (lostSalesStep m y q d) := by
        refine le_trans ?_ (ih (lostSalesStep m y q d))
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hcoord d) _)
          (mul_nonneg (pow_nonneg hγ k) hh)
      calc γ ^ k * h * (y ⟨k + 1, by omega⟩ - ∫ d', |d'| ∂μ)
          = ∫ _d, γ ^ k * h * (y ⟨k + 1, by omega⟩ - ∫ d', |d'| ∂μ) ∂μ := by simp
        _ ≤ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m y q d) ∂μ :=
            integral_mono (integrable_const _)
              (integrable_lostSalesDiscValue_step hμ hp hh hγ n y q) hpt
    rw [lostSalesDiscValue_succ]
    have := lostSalesStateCost_nonneg μ hp hh y
    have := mul_le_mul_of_nonneg_left hinf hγ
    linarith [show γ * (γ ^ k * h * (y ⟨k + 1, by omega⟩ - ∫ d, |d| ∂μ)) =
      γ ^ (k + 1) * h * (y ⟨k + 1, by omega⟩ - ∫ d, |d| ∂μ) by ring]

/-- Attainment of the Bellman `sInf` over `q ∈ Set.Ici 0` when `0 < h`. -/
theorem exists_isMinOn_lostSalesDiscValue_step {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 < h) (hγ : 0 ≤ γ) (n : ℕ)
    (x : Fin (m + 1) → ℝ) :
    ∃ q₀ ∈ Set.Ici (0 : ℝ), IsMinOn
      (fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ) (Set.Ici 0) q₀ := by
  let Q : ℝ → ℝ := fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ
  have hconst_zero : (∀ q ≥ 0, Q q = Q 0) → ∃ q₀ ∈ Set.Ici (0 : ℝ), IsMinOn Q (Set.Ici 0) q₀ :=
    fun hconst ↦ ⟨0, Set.mem_Ici.mpr le_rfl, fun q hq ↦ (hconst q hq).ge⟩
  by_cases hflat : n ≤ m ∨ (γ = 0 ∧ 1 ≤ m)
  · refine hconst_zero fun q _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun d ↦ ?_)
    rcases hflat with hnm | ⟨rfl, hm1⟩
    · refine lostSalesDiscValue_eq_of_eqOn_lt μ p h γ (by omega) fun i hi ↦ ?_
      rw [lostSalesStep_apply, lostSalesStep_apply]
      have him : i.1 < m := by omega
      simp [him]
    · cases n with
      | zero => rfl
      | succ k =>
        simp only [lostSalesDiscValue_succ, zero_mul, add_zero, lostSalesStateCost_def]
        have h0 : lostSalesStep m x q d 0 = lostSalesStep m x 0 d 0 := by
          rw [lostSalesStep_apply, lostSalesStep_apply]
          have hm0 : (0 : Fin (m + 1)).1 < m := by rw [Fin.val_zero]; exact hm1
          simp only [hm0, ↓reduceDIte]
        rw [h0]
  · push Not at hflat
    have hmn : m + 1 ≤ n := by omega
    have hc_pos : 0 < (if γ = 0 then 1 else γ ^ m) * h := by
      split_ifs with h0
      · simpa using hh
      · exact mul_pos (pow_pos (lt_of_le_of_ne hγ (Ne.symm h0)) m) hh
    have hcoercive (q : ℝ) : (if γ = 0 then 1 else γ ^ m) * h * (q - ∫ d, |d| ∂μ) ≤ Q q := by
      have hge (d : ℝ) : (if γ = 0 then 1 else γ ^ m) * h * (q - ∫ d', |d'| ∂μ) ≤
          lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) := by
        have hqm : q ≤ lostSalesStep m x q d ⟨m, Nat.lt_succ_self m⟩ := by
          rw [lostSalesStep_apply]
          have hnot : ¬ (m < m) := lt_irrefl m
          simp only [hnot, ↓reduceDIte]
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ 0 := by
              intro h; exact hm0 (congrArg Fin.val h)
            simp [hne]
        split_ifs with h0
        · subst h0
          have hm0 : m = 0 := Nat.lt_one_iff.mp (hflat.2 rfl)
          subst hm0
          have hge0 := lostSalesDiscValue_ge_pow_mul hμ hp hh.le hγ 0 le_rfl n hmn
            (lostSalesStep 0 x q d)
          simp only [pow_zero, one_mul] at hge0 ⊢
          exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hqm _) hh.le) hge0
        · have hgem := lostSalesDiscValue_ge_pow_mul hμ hp hh.le hγ m le_rfl n hmn
            (lostSalesStep m x q d)
          exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hqm _)
            (mul_nonneg (pow_nonneg hγ m) hh.le)) hgem
      calc (if γ = 0 then 1 else γ ^ m) * h * (q - ∫ d', |d'| ∂μ)
          = ∫ _d, (if γ = 0 then 1 else γ ^ m) * h * (q - ∫ d', |d'| ∂μ) ∂μ := by simp
        _ ≤ Q q := integral_mono (integrable_const _)
            (integrable_lostSalesDiscValue_step hμ hp hh.le hγ n x q) hge
    let M : ℝ := max 0 (Q 0 / ((if γ = 0 then 1 else γ ^ m) * h) + ∫ d, |d| ∂μ + 1)
    have hcont : Continuous Q :=
      (continuous_integral_lostSalesDiscValue_step hμ hp hh.le hγ n).comp
        (continuous_const.prodMk continuous_id)
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr (le_max_left _ _)⟩ hcont.continuousOn
    refine ⟨q₀, hq₀_mem.1, fun q hq ↦ ?_⟩
    by_cases hqM : q ≤ M
    · exact hq₀_min ⟨hq, hqM⟩
    · push Not at hqM
      have hq₀_le_Q0 : Q q₀ ≤ Q 0 := hq₀_min ⟨le_rfl, le_max_left _ _⟩
      have hM_gt : Q 0 < Q q := by
        have h1 : Q 0 / ((if γ = 0 then 1 else γ ^ m) * h) + ∫ d, |d| ∂μ < q := by
          linarith [le_max_right 0 (Q 0 / ((if γ = 0 then 1 else γ ^ m) * h) + ∫ d, |d| ∂μ + 1)]
        have h2 : Q 0 < (if γ = 0 then 1 else γ ^ m) * h * (q - ∫ d, |d| ∂μ) := by
          have := mul_lt_mul_of_pos_left (by linarith : Q 0 / ((if γ = 0 then 1 else γ ^ m) * h) <
            q - ∫ d, |d| ∂μ) hc_pos
          rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
        exact h2.trans_le (hcoercive q)
      exact hq₀_le_Q0.trans hM_gt.le

/-- Evaluation of `lostSalesDiscValue` at an attained minimizer `q₀` of the Bellman step. -/
theorem lostSalesDiscValue_succ_eq_of_isMinOn {m : ℕ} (μ : Measure ℝ) (p h γ : ℝ) (n : ℕ)
    {x : Fin (m + 1) → ℝ} {q₀ : ℝ} (hq₀ : q₀ ∈ Set.Ici (0 : ℝ))
    (hmin : IsMinOn (fun q ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ)
      (Set.Ici 0) q₀) :
    lostSalesDiscValue μ p h γ (n + 1) x = lostSalesStateCost μ p h x +
      γ * ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q₀ d) ∂μ := by
  rw [lostSalesDiscValue_succ]
  congr 2
  exact le_antisymm (csInf_le ⟨_, Set.forall_mem_image.2 hmin⟩ ⟨q₀, hq₀, rfl⟩)
    (le_csInf (Set.Nonempty.image _ ⟨q₀, hq₀⟩) (Set.forall_mem_image.2 hmin))

/-- `p`-Lipschitz lower bound on `lostSalesDiscValue`: for `x ≤ y` and `0 ≤ γ ≤ 1`,
`V_n x - V_n y ≤ p * ∑ i, (y i - x i)`. -/
theorem lostSalesDiscValue_sub_le {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ (n : ℕ) {x y : Fin (m + 1) → ℝ}, x ≤ y →
      lostSalesDiscValue μ p h γ n x - lostSalesDiscValue μ p h γ n y ≤ p * ∑ i, (y i - x i)
  | 0, x, y, hxy => by
    simp only [lostSalesDiscValue_zero, sub_self]
    exact mul_nonneg hp (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hxy i))
  | n + 1, x, y, hxy => by
    have ih := fun {u v : Fin (m + 1) → ℝ} (huv : u ≤ v) ↦
      lostSalesDiscValue_sub_le hμ hp hh hγ0 hγ1 n huv
    have hdiff_id (d : ℝ) :
        (h * max (x 0 - d) 0 + p * max (d - x 0) 0) -
          (h * max (y 0 - d) 0 + p * max (d - y 0) 0) ≤
          p * (y 0 - x 0) - p * (max (y 0 - d) 0 - max (x 0 - d) 0) := by
      have hmax_sub : max (x 0 - d) 0 ≤ max (y 0 - d) 0 :=
        max_le_max_right 0 (sub_le_sub_right (hxy 0) d)
      have hid1 : max (d - x 0) 0 - max (x 0 - d) 0 = d - x 0 := by
        rcases le_total d (x 0) with hdx | hxd
        · rw [max_eq_right (sub_nonpos.mpr hdx), max_eq_left (sub_nonneg.mpr hdx)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hxd), max_eq_right (sub_nonpos.mpr hxd)]; ring
      have hid2 : max (d - y 0) 0 - max (y 0 - d) 0 = d - y 0 := by
        rcases le_total d (y 0) with hdy | hyd
        · rw [max_eq_right (sub_nonpos.mpr hdy), max_eq_left (sub_nonneg.mpr hdy)]; ring
        · rw [max_eq_left (sub_nonneg.mpr hyd), max_eq_right (sub_nonpos.mpr hyd)]; ring
      have hshort : max (d - x 0) 0 - max (d - y 0) 0 =
          (y 0 - x 0) - (max (y 0 - d) 0 - max (x 0 - d) 0) := by linarith
      nlinarith [mul_nonneg hh (sub_nonneg.mpr hmax_sub)]
    let Δ (d : ℝ) : ℝ := max (y 0 - d) 0 - max (x 0 - d) 0
    have hΔ_nn (d : ℝ) : 0 ≤ Δ d :=
      sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_right (hxy 0) d))
    have hΔ_int : Integrable Δ μ :=
      ((integrable_lostSalesStateCostIntegrand hμ 0 1 (y 0)).sub
        (integrable_lostSalesStateCostIntegrand hμ 0 1 (x 0))).congr
        (Filter.Eventually.of_forall fun d ↦ by simp [Δ])
    have hst : lostSalesStateCost μ p h x - lostSalesStateCost μ p h y ≤
        p * (y 0 - x 0) - p * ∫ d, Δ d ∂μ := by
      have hint_x := integrable_lostSalesStateCostIntegrand hμ p h (x 0)
      have hint_y := integrable_lostSalesStateCostIntegrand hμ p h (y 0)
      have hrhs_int : Integrable (fun d ↦ p * (y 0 - x 0) - p * Δ d) μ :=
        (integrable_const _).sub (hΔ_int.const_mul p)
      rw [lostSalesStateCost_def, lostSalesStateCost_def, ← integral_sub hint_x hint_y]
      refine (integral_mono (hint_x.sub hint_y) hrhs_int hdiff_id).trans_eq ?_
      rw [integral_sub (integrable_const _) (hΔ_int.const_mul p), integral_const, probReal_univ,
        one_smul, integral_const_mul]
    have hQ_sub (q : ℝ) :
        ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ -
          ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m y q d) ∂μ ≤
          p * (∫ d, Δ d ∂μ + (∑ i, (y i - x i) - (y 0 - x 0))) := by
      have hint_x := integrable_lostSalesDiscValue_step hμ hp hh hγ0 n x q
      have hint_y := integrable_lostSalesDiscValue_step hμ hp hh hγ0 n y q
      have hrhs_int : Integrable (fun d ↦ p * (Δ d + (∑ i, (y i - x i) - (y 0 - x 0)))) μ :=
        (hΔ_int.add (integrable_const _)).const_mul p
      rw [← integral_sub hint_x hint_y]
      refine (integral_mono (hint_x.sub hint_y) hrhs_int fun d ↦ ?_).trans_eq ?_
      · refine (ih (lostSalesStep_mono hxy le_rfl d)).trans_eq ?_
        have hsum_x := sum_lostSalesStep m x q d
        have hsum_y := sum_lostSalesStep m y q d
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        dsimp only [Δ]
        congr 1
        linarith
      · rw [integral_const_mul, integral_add hΔ_int (integrable_const _), integral_const,
          probReal_univ, one_smul]
    let Q (z : Fin (m + 1) → ℝ) (q : ℝ) : ℝ :=
      ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m z q d) ∂μ
    have hinf_sub : sInf (Q x '' Set.Ici 0) - sInf (Q y '' Set.Ici 0) ≤
        p * (∫ d, Δ d ∂μ + (∑ i, (y i - x i) - (y 0 - x 0))) := by
      rw [sub_le_comm]
      refine le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩
      have hle1 : sInf (Q x '' Set.Ici 0) ≤ Q x q :=
        csInf_le (bddBelow_lostSalesDiscValue_step μ hp hh hγ0 n x) ⟨q, hq, rfl⟩
      linarith [hQ_sub q]
    have hΔ_int_nn : 0 ≤ ∫ d, Δ d ∂μ := integral_nonneg hΔ_nn
    have hrest_nn : 0 ≤ ∑ i, (y i - x i) - (y 0 - x 0) := by
      have hle : y 0 - x 0 ≤ ∑ i, (y i - x i) :=
        Finset.single_le_sum (fun i _ ↦ sub_nonneg.mpr (hxy i)) (Finset.mem_univ 0)
      linarith
    rw [lostSalesDiscValue_succ, lostSalesDiscValue_succ]
    calc (lostSalesStateCost μ p h x + γ * sInf (Q x '' Set.Ici 0)) -
          (lostSalesStateCost μ p h y + γ * sInf (Q y '' Set.Ici 0))
        = (lostSalesStateCost μ p h x - lostSalesStateCost μ p h y) +
            γ * (sInf (Q x '' Set.Ici 0) - sInf (Q y '' Set.Ici 0)) := by ring
      _ ≤ (p * (y 0 - x 0) - p * ∫ d, Δ d ∂μ) +
            γ * (p * (∫ d, Δ d ∂μ + (∑ i, (y i - x i) - (y 0 - x 0)))) := by gcongr
      _ = p * (y 0 - x 0) - (1 - γ) * (p * ∫ d, Δ d ∂μ) +
            γ * (p * (∑ i, (y i - x i) - (y 0 - x 0))) := by ring
      _ ≤ p * (y 0 - x 0) + 1 * (p * (∑ i, (y i - x i) - (y 0 - x 0))) := by
          have h1 : 0 ≤ (1 - γ) * (p * ∫ d, Δ d ∂μ) :=
            mul_nonneg (sub_nonneg.mpr hγ1) (mul_nonneg hp hΔ_int_nn)
          have h2 : γ * (p * (∑ i, (y i - x i) - (y 0 - x 0))) ≤
              1 * (p * (∑ i, (y i - x i) - (y 0 - x 0))) :=
            mul_le_mul_of_nonneg_right hγ1 (mul_nonneg hp hrest_nn)
          linarith
      _ = p * ∑ i, (y i - x i) := by ring

/-- Monotonicity of `lostSalesDiscValue` in the horizon `n`. -/
theorem lostSalesDiscValue_le_succ {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) :
    ∀ (n : ℕ) (x : Fin (m + 1) → ℝ),
      lostSalesDiscValue μ p h γ n x ≤ lostSalesDiscValue μ p h γ (n + 1) x
  | 0, x => lostSalesDiscValue_nonneg μ hp hh hγ 1 x
  | n + 1, x => by
    have ih := lostSalesDiscValue_le_succ (m := m) hμ hp hh hγ n
    rw [lostSalesDiscValue_succ, lostSalesDiscValue_succ]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hγ)
    refine le_csInf (Set.Nonempty.image _ ⟨0, Set.mem_Ici.mpr le_rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    have hle1 : sInf ((fun q' ↦ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q' d) ∂μ) ''
        Set.Ici 0) ≤ ∫ d, lostSalesDiscValue μ p h γ n (lostSalesStep m x q d) ∂μ :=
      csInf_le (bddBelow_lostSalesDiscValue_step μ hp hh hγ n x) ⟨q, hq, rfl⟩
    exact hle1.trans (integral_mono (integrable_lostSalesDiscValue_step hμ hp hh hγ n x q)
      (integrable_lostSalesDiscValue_step hμ hp hh hγ (n + 1) x q) fun d ↦ ih _)

/-- Monotonicity of `n ↦ lostSalesDiscValue μ p h γ n x`. -/
theorem monotone_lostSalesDiscValue {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ)
    (x : Fin (m + 1) → ℝ) : Monotone (fun n ↦ lostSalesDiscValue (m := m) μ p h γ n x) :=
  monotone_nat_of_le_succ fun n ↦ lostSalesDiscValue_le_succ hμ hp hh hγ n x

/-- Horizon-uniform Lipschitz bound `(h + p) / (1 - γ)` for `lostSalesDiscValue` when
`0 ≤ γ < 1`. -/
theorem abs_lostSalesDiscValue_sub_le_one_sub_div {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (n : ℕ) (x y : Fin (m + 1) → ℝ) :
    |lostSalesDiscValue (m := m) μ p h γ n x - lostSalesDiscValue (m := m) μ p h γ n y| ≤
      ((h + p) / (1 - γ)) * ∑ i, |x i - y i| := by
  have hlip := (abs_lostSalesDiscValue_sub_le_and_integrable (m := m) hμ hp hh hγ0 n).1 x y
  have hbd : discLip p h γ n ≤ (h + p) / (1 - γ) :=
    (le_div_iff₀' (sub_pos.mpr hγ1)).mpr (one_sub_mul_discLip_le hp hh hγ0 hγ1.le n)
  exact hlip.trans (mul_le_mul_of_nonneg_right hbd (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Horizon-uniform upper bound at `0`:
`lostSalesDiscValue μ p h γ n 0 ≤ (p * ∫ d, d ∂μ) / (1 - γ)`. -/
theorem lostSalesDiscValue_zero_le_div {m : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_nn : ∀ᵐ d ∂μ, 0 ≤ d) {p h γ : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∀ n : ℕ, lostSalesDiscValue (m := m) μ p h γ n 0 ≤ (p * ∫ d, d ∂μ) / (1 - γ)
  | 0 => div_nonneg (mul_nonneg hp (integral_nonneg_of_ae hμ_nn)) (sub_pos.mpr hγ1).le
  | n + 1 => by
    have ih := lostSalesDiscValue_zero_le_div (m := m) hμ_nn hp hh hγ0 hγ1 n
    have hst0 : lostSalesStateCost (m := m) μ p h 0 = p * ∫ d, d ∂μ := by
      rw [lostSalesStateCost_def, ← integral_const_mul]
      refine integral_congr_ae (hμ_nn.mono fun d hd ↦ ?_)
      simp [max_eq_right (neg_nonpos.mpr hd), max_eq_left hd]
    have hstep0 : ∀ᵐ d ∂μ, lostSalesStep m 0 0 d = 0 := hμ_nn.mono fun d hd ↦ by
      ext i; rw [lostSalesStep_apply]; simp [max_eq_right (neg_nonpos.mpr hd)]
    have hinf0 : sInf ((fun q ↦ ∫ d, lostSalesDiscValue (m := m) μ p h γ n
          (lostSalesStep m 0 q d) ∂μ) '' Set.Ici 0) ≤
        lostSalesDiscValue (m := m) μ p h γ n 0 := by
      have hle := csInf_le (bddBelow_lostSalesDiscValue_step μ hp hh hγ0 n (0 : Fin (m + 1) → ℝ))
        ⟨0, Set.mem_Ici.mpr le_rfl, rfl⟩
      refine hle.trans_eq ?_
      dsimp only
      rw [integral_congr_ae (hstep0.mono fun d hd ↦ by rw [hd])]
      simp
    have h1g : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
    calc lostSalesDiscValue (m := m) μ p h γ (n + 1) 0
        ≤ p * ∫ d, d ∂μ + γ * lostSalesDiscValue (m := m) μ p h γ n 0 := by
          rw [lostSalesDiscValue_succ, hst0]; gcongr
      _ ≤ p * ∫ d, d ∂μ + γ * ((p * ∫ d, d ∂μ) / (1 - γ)) := by gcongr
      _ = (p * ∫ d, d ∂μ) / (1 - γ) := by field_simp; ring

end DiscountedBellman

end PaperLib.ProbabilityTheory
