module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsek
public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekLimit
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Log
import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekEnergy
import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.LaaksoVicsekPoincare

/-!
# Cutoff Sobolev Inequality and Prescribed-Exponent Realization on `ℕ`

For every pair of real exponents `1 ≤ α` and `2 ≤ β ≤ α + 1`, this module verifies the
scale-invariant discrete cutoff Sobolev inequality `CS(β)` on metric annuli for the infinite
direct-limit Laakso–Vicsek graph `(InfVert M hM op, infWeight M hM op)`, and transports the
resulting standard weighted graph along a bijection `InfVert M hM op ≃ ℕ` to obtain
`exists_laaksoVicsek_realization` under standard Lean axioms alone.

## Main results

* `PaperLib.ProbabilityTheory.WeightedGraphWalk.laaksoVicsekSchedule_bounds`: uniform two-sided
  power-law bounds $E_n \asymp (2^n)^\alpha$ and $E_n R_n \asymp (2^n)^\beta$ for the greedy
  schedule `laaksoVicsekSchedule α β`.
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.infWeight_cutoffSobolev`: scale-invariant discrete
  cutoff Sobolev inequality $\mathrm{CS}(\beta)$ for the infinite Laakso–Vicsek graph.
* `PaperLib.ProbabilityTheory.WeightedGraphWalk.exists_laaksoVicsek_realization`: standard weighted
  graph `(ℕ, μ)` satisfying $V(\alpha)$, $\mathrm{PI}(\beta)$, and $\mathrm{CS}(\beta)$ for all
  `1 ≤ α`, `2 ≤ β`, and `β ≤ α + 1`.

## References

* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, `doi:10.4171/RMI/378`.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, LMS Lecture Note Ser. **438**,
  Cambridge Univ. Press, 2017, `doi:10.1017/9781107415690`.
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Discrete Cutoff Sobolev Inequality $\mathrm{CS}(\beta)$ -/

section CutoffSobolev

private lemma exists_pow_two_add_two_le_lt {r : ℝ} (hr : 8 ≤ r) :
    ∃ n : ℕ, (2 : ℝ) ^ (n + 2) ≤ r ∧ r < (2 : ℝ) ^ (n + 3) := by
  let m := Nat.log 2 (Nat.floor r)
  have hm2 : 2 ≤ m := by
    apply Nat.le_log_of_pow_le (by norm_num)
    have : 8 ≤ Nat.floor r := Nat.le_floor hr
    omega
  refine ⟨m - 2, ?_, ?_⟩
  · have hsub : m - 2 + 2 = m := by omega
    rw [hsub]
    have hne : Nat.floor r ≠ 0 := by
      have : 8 ≤ Nat.floor r := Nat.le_floor hr
      omega
    have hle : 2 ^ m ≤ Nat.floor r := Nat.pow_log_le_self 2 hne
    have hleR : ((2 ^ m : ℕ) : ℝ) ≤ (Nat.floor r : ℝ) := by exact_mod_cast hle
    have hfl : (Nat.floor r : ℝ) ≤ r := Nat.floor_le (by linarith)
    push_cast at hleR
    linarith
  · have hsub : m - 2 + 3 = m + 1 := by omega
    rw [hsub]
    have hlt : Nat.floor r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) (Nat.floor r)
    have hltR : ((Nat.floor r + 1 : ℕ) : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    have hfl : r < (Nat.floor r : ℝ) + 1 := Nat.lt_floor_add_one r
    push_cast at hltR
    linarith

private lemma tsum_indicator_set_eq_sum_finset {V : Type*} (A : Set V) (g : V → ℝ)
    (hfin : A.Finite) :
    ∑' x : V, Set.indicator A g x = ∑ x ∈ hfin.toFinset, g x := by
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hx) _
  · exact fun x hx ↦ Set.indicator_of_notMem (by rwa [← hfin.mem_toFinset]) _

private lemma clamp01_lip (a b : ℝ) :
    |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have h1 : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |min 1 a - min 1 b| := by
    rw [abs_le]
    have hab := abs_le.mp (le_refl |min 1 a - min 1 b|)
    rcases le_total 0 (min 1 a) with ha | ha <;> rcases le_total 0 (min 1 b) with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact hab
    · rw [max_eq_right ha, max_eq_left hb]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_right hb]; constructor <;> linarith
    · rw [max_eq_left ha, max_eq_left hb]; constructor <;> linarith [abs_nonneg (min 1 a - min 1 b)]
  have h2 : |min 1 a - min 1 b| ≤ |a - b| := by
    rw [abs_le]
    have hab := abs_le.mp (le_refl |a - b|)
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]; constructor <;> linarith [abs_nonneg (a - b)]
    · rw [min_eq_left ha, min_eq_right hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_left hb]; constructor <;> linarith
    · rw [min_eq_right ha, min_eq_right hb]; exact hab
  exact h1.trans h2

/-- Scale-invariant discrete cutoff Sobolev inequality $\mathrm{CS}(\beta)$ for the infinite
Laakso–Vicsek graph `(InfVert M hM op, infWeight M hM op)` whenever
$C_1 (2^n)^\beta \le E_n R_n$. -/
theorem infWeight_cutoffSobolev {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) {β C₁ : ℝ}
    (hβ : 2 ≤ β) (hC₁ : 0 < C₁)
    (hER_lo : ∀ n : ℕ, C₁ * ((2 ^ n : ℕ) : ℝ) ^ β ≤
      (lvEdgeCount M op n : ℝ) * lvCellRes M op n) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (x₀ : InfVert M hM op) (R r : ℝ), 0 < R → 0 < r →
        ∃ φ : InfVert M hM op → ℝ,
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
          (∀ x ∈ closedBall (infWeight M hM op) x₀ R, φ x = 1) ∧
          (∀ x, x ∉ closedBall (infWeight M hM op) x₀ (R + r) → φ x = 0) ∧
          ∀ f : InfVert M hM op → ℝ,
            let A := {z : InfVert M hM op |
              R - 1 ≤ (graphDist (infWeight M hM op) x₀ z : ℝ) ∧
              (graphDist (infWeight M hM op) x₀ z : ℝ) ≤ R + r + 1}
            ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A
                (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y) y) x ≤
            K₁ * ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A
                (fun y ↦ (f x - f y) ^ 2 * infWeight M hM op x y) y) x +
            (K₂ / r ^ β) * ∑' x, Set.indicator A
              (fun x ↦ f x ^ 2 * vertexWeight (infWeight M hM op) x) x := by
  classical
  have hstd := isStandardWeightedGraph_infWeight hM op
  have hμ := hstd.isWeightedGraph
  have hconn := hstd.connected
  let K₂ : ℝ := max ((8 : ℝ) ^ (β - 2)) (2 * (8 : ℝ) ^ β / C₁)
  refine ⟨4, K₂, by norm_num, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun x₀ R r hR hr ↦ ?_⟩
  let A : Set (InfVert M hM op) :=
    {z : InfVert M hM op |
      R - 1 ≤ (graphDist (infWeight M hM op) x₀ z : ℝ) ∧
      (graphDist (infWeight M hM op) x₀ z : ℝ) ≤ R + r + 1}
  have hfinA : A.Finite :=
    (hstd.finite_closedBall x₀ (R + r + 1)).subset fun _ hz ↦ (mem_closedBall_iff _ _ _ _).mpr hz.2
  have hrewrite : ∀ (φ f : InfVert M hM op → ℝ),
      (∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
          f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y ≤
        4 * ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
          (f x - f y) ^ 2 * infWeight M hM op x y +
        (K₂ / r ^ β) * ∑ x ∈ hfinA.toFinset,
          f x ^ 2 * vertexWeight (infWeight M hM op) x) →
      (∑' x, Set.indicator A
          (fun x ↦ ∑' y, Set.indicator A
            (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y) y) x ≤
        4 * ∑' x, Set.indicator A
          (fun x ↦ ∑' y, Set.indicator A
            (fun y ↦ (f x - f y) ^ 2 * infWeight M hM op x y) y) x +
        (K₂ / r ^ β) * ∑' x, Set.indicator A
          (fun x ↦ f x ^ 2 * vertexWeight (infWeight M hM op) x) x) := by
    intro φ f hineq
    rw [tsum_indicator_set_eq_sum_finset A _ hfinA,
      tsum_indicator_set_eq_sum_finset A _ hfinA,
      tsum_indicator_set_eq_sum_finset A _ hfinA]
    simp_rw [tsum_indicator_set_eq_sum_finset A _ hfinA]
    exact hineq
  by_cases hr8 : r < 8
  · let φ : InfVert M hM op → ℝ :=
      fun x ↦ max 0 (min 1 ((R + r - (graphDist (infWeight M hM op) x₀ x : ℝ)) / r))
    refine ⟨φ, ?_, ?_, ?_, fun f ↦ hrewrite φ f ?_⟩
    · intro x
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · intro x hx
      have hd : (graphDist (infWeight M hM op) x₀ x : ℝ) ≤ R := (mem_closedBall_iff _ _ _ _).mp hx
      have hge1 : 1 ≤ (R + r - (graphDist (infWeight M hM op) x₀ x : ℝ)) / r := by
        rw [le_div_iff₀ hr]; linarith
      dsimp only [φ]
      rw [min_eq_left hge1, max_eq_right zero_le_one]
    · intro x hx
      rw [mem_closedBall_iff] at hx
      push Not at hx
      have hlt0 : (R + r - (graphDist (infWeight M hM op) x₀ x : ℝ)) / r < 0 :=
        div_neg_of_neg_of_pos (by linarith) hr
      dsimp only [φ]
      rw [min_eq_right (by linarith), max_eq_left hlt0.le]
    · have hlip : ∀ x y, infWeight M hM op x y ≠ 0 → (φ x - φ y) ^ 2 ≤ K₂ / r ^ β := by
        intro x y hne
        have hor : x = y ∨ infAdj x y := by
          by_contra h
          exact hne (infWeight_eq_zero_of h)
        rcases hor with rfl | hadj
        · rw [sub_self, zero_pow two_ne_zero]
          have hK₂ : 0 < K₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
          exact div_nonneg hK₂.le (Real.rpow_nonneg hr.le _)
        · have hadjG : (graphAdj (infWeight M hM op)).Adj x y :=
            (graphAdj_infWeight_iff M hM op x y).mpr hadj
          have h1 : graphDist (infWeight M hM op) x y = 1 :=
            (graphDist_eq_one_iff _ _ _).mpr hadjG
          have htri1 := graphDist_triangle hconn x₀ x y
          have htri2 := graphDist_triangle hconn x₀ y x
          rw [graphDist_comm _ y x] at htri2
          have hdiff : |(graphDist (infWeight M hM op) x₀ x : ℝ) -
              (graphDist (infWeight M hM op) x₀ y : ℝ)| ≤ 1 := by
            rw [abs_le]
            have h1R : (graphDist (infWeight M hM op) x₀ y : ℝ) ≤
                (graphDist (infWeight M hM op) x₀ x : ℝ) + 1 := by exact_mod_cast (by omega)
            have h2R : (graphDist (infWeight M hM op) x₀ x : ℝ) ≤
                (graphDist (infWeight M hM op) x₀ y : ℝ) + 1 := by exact_mod_cast (by omega)
            constructor <;> linarith
          have hφ_lip : |φ x - φ y| ≤ 1 / r := by
            refine (clamp01_lip _ _).trans ?_
            have hsub : (R + r - (graphDist (infWeight M hM op) x₀ x : ℝ)) / r -
                (R + r - (graphDist (infWeight M hM op) x₀ y : ℝ)) / r =
                ((graphDist (infWeight M hM op) x₀ y : ℝ) -
                  (graphDist (infWeight M hM op) x₀ x : ℝ)) / r := by ring
            rw [hsub, abs_div, abs_of_pos hr, abs_sub_comm]
            exact div_le_div_of_nonneg_right hdiff hr.le
          have hsq : (φ x - φ y) ^ 2 ≤ 1 / r ^ 2 := by
            have := sq_le_sq' (by linarith [abs_nonneg (φ x - φ y)]) hφ_lip
            rw [sq_abs] at this
            simpa [one_div, inv_pow] using this
          have hrpow_eq : r ^ β = r ^ (β - 2) * r ^ (2 : ℝ) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          have hrβ2 : r ^ (β - 2) ≤ (8 : ℝ) ^ (β - 2) :=
            Real.rpow_le_rpow hr.le hr8.le (by linarith)
          have h8le : (8 : ℝ) ^ (β - 2) ≤ K₂ := le_max_left _ _
          have hr2_pos : 0 < r ^ 2 := pow_pos hr 2
          have hrβ_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr β
          have hdiv_le : 1 / r ^ 2 ≤ K₂ / r ^ β := by
            rw [div_le_div_iff₀ hr2_pos hrβ_pos, one_mul, hrpow_eq, Real.rpow_two]
            have : r ^ (β - 2) ≤ K₂ := hrβ2.trans h8le
            nlinarith
          exact hsq.trans hdiv_le
      have hfirst_nn : 0 ≤ 4 * ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
          (f x - f y) ^ 2 * infWeight M hM op x y :=
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
          mul_nonneg (sq_nonneg _) (hμ.nonneg x y))
      have hterm : ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
          f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y ≤
          (K₂ / r ^ β) * ∑ x ∈ hfinA.toFinset, f x ^ 2 * vertexWeight (infWeight M hM op) x := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have hinner : ∑ y ∈ hfinA.toFinset, f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y ≤
            (K₂ / r ^ β) * f x ^ 2 * ∑ y ∈ hfinA.toFinset, infWeight M hM op x y := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          by_cases hw : infWeight M hM op x y = 0
          · simp [hw]
          · have h1 := hlip x y hw
            have hnn : 0 ≤ f x ^ 2 * infWeight M hM op x y :=
              mul_nonneg (sq_nonneg _) (hμ.nonneg x y)
            nlinarith
        have hsum_le_vw : ∑ y ∈ hfinA.toFinset, infWeight M hM op x y ≤
            vertexWeight (infWeight M hM op) x := by
          rw [vertexWeight_def]
          exact Summable.sum_le_tsum hfinA.toFinset (fun y _ ↦ hμ.nonneg x y) (hμ.summable x)
        have hK₂ : 0 < K₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        have hcoeff_nn : 0 ≤ (K₂ / r ^ β) * f x ^ 2 :=
          mul_nonneg (div_nonneg hK₂.le (Real.rpow_nonneg hr.le _)) (sq_nonneg _)
        calc _ ≤ (K₂ / r ^ β) * f x ^ 2 * ∑ y ∈ hfinA.toFinset, infWeight M hM op x y := hinner
          _ ≤ (K₂ / r ^ β) * f x ^ 2 * vertexWeight (infWeight M hM op) x :=
              mul_le_mul_of_nonneg_left hsum_le_vw hcoeff_nn
          _ = K₂ / r ^ β * (f x ^ 2 * vertexWeight (infWeight M hM op) x) := by ring
      linarith
  · push Not at hr8
    obtain ⟨n, hlo, hhi⟩ := exists_pow_two_add_two_le_lt hr8
    obtain ⟨k, u₀, hx₀, hball⟩ := exists_level_of_closedBall hM op x₀ n (R + r + 2)
    let val : Block M op n k → ℝ := fun B ↦
      if ∃ w : Fin (lvBdySize M op n),
        ((lvGraph M op (n + k)).dist u₀ (B.1 w) : ℝ) ≤ R + (2 : ℝ) ^ (n + 1) then 1 else 0
    let ψ : LVVert M op (n + k) → ℝ := cellInterp hM op n k val
    let φ : InfVert M hM op → ℝ := fun y ↦
      if h : ∃ x : LVVert M op (n + k), y = toInf M hM op (n + k) x then
        ψ (Classical.choose h)
      else 0
    have hφ_toInf : ∀ x : LVVert M op (n + k), φ (toInf M hM op (n + k) x) = ψ x := by
      intro x
      dsimp only [φ]
      have hex : ∃ x' : LVVert M op (n + k),
          toInf M hM op (n + k) x = toInf M hM op (n + k) x' := ⟨x, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hEq : Classical.choose hex = x :=
        toInf_injective M hM op (n + k) (Classical.choose_spec hex).symm
      rw [hEq]
    have hval01 : ∀ B : Block M op n k, val B = 0 ∨ val B = 1 := fun B ↦ by
      dsimp only [val]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    refine ⟨φ, ?_, ?_, ?_, fun f ↦ hrewrite φ f ?_⟩
    · intro y
      dsimp only [φ]
      split_ifs with hex
      · set x := Classical.choose hex
        obtain ⟨c, u, hcu⟩ := embedCell_surj hM op n k x
        dsimp only [ψ]
        rw [← hcu, cellInterp_embedCell]
        have hh := lvHarm_bounds M op n u
        rcases hval01 (leftBlock M op n c) with hL | hL <;>
          rcases hval01 (rightBlock M op n c) with hR | hR <;>
          rw [hL, hR] <;> constructor <;> linarith
      · exact ⟨le_rfl, zero_le_one⟩
    · intro y hy
      have hy2 : y ∈ closedBall (infWeight M hM op) x₀ (R + r + 2) :=
        closedBall_mono _ _ (by linarith) hy
      obtain ⟨b, rfl, _, _⟩ := hball y hy2
      rw [hφ_toInf]
      obtain ⟨c, u, rfl⟩ := embedCell_surj hM op n k b
      dsimp only [ψ]
      rw [cellInterp_embedCell]
      have hd_u : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤ R := by
        rw [mem_closedBall_iff, hx₀, toInf_dist_eq] at hy
        exact hy
      let w₀ : Fin (lvBdySize M op n) := ⟨0, lvBdySize_pos hM op n⟩
      have hside : ∀ s : Bool, ((lvGraph M op (n + k)).dist u₀
          (embedCell M op n c (sideVert s w₀)) : ℝ) ≤ R + (2 : ℝ) ^ (n + 1) := by
        intro s
        have htri := (lvGraph_connected hM op (n + k)).dist_triangle
          (u := u₀) (v := embedCell M op n c u) (w := embedCell M op n c (sideVert s w₀))
        have hcell := (embedCell_dist_le hM op n c u (sideVert s w₀)).trans (Nat.sub_le _ _)
        have htriR : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s w₀)) : ℝ) ≤
            ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) +
            (2 : ℝ) ^ (n + 1) := by
          have : (lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s w₀)) ≤
              (lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) + 2 ^ (n + 1) := by omega
          exact_mod_cast this
        linarith
      have hL : val (leftBlock M op n c) = 1 :=
        ite_eq_left ⟨w₀, hside false⟩
      have hR : val (rightBlock M op n c) = 1 :=
        ite_eq_left ⟨w₀, hside true⟩
      rw [hL, hR]; ring
    · intro y hy
      dsimp only [φ]
      split_ifs with hex
      · set x := Classical.choose hex
        have hy_eq : y = toInf M hM op (n + k) x := Classical.choose_spec hex
        rw [hy_eq, mem_closedBall_iff, hx₀, toInf_dist_eq] at hy
        push Not at hy
        obtain ⟨c, u, hcu⟩ := embedCell_surj hM op n k x
        dsimp only [ψ]
        rw [← hcu] at hy ⊢
        rw [cellInterp_embedCell]
        have hno : ∀ s : Bool, ¬ ∃ w : Fin (lvBdySize M op n),
            ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s w)) : ℝ) ≤
              R + (2 : ℝ) ^ (n + 1) := by
          rintro s ⟨w, hw⟩
          have htri := (lvGraph_connected hM op (n + k)).dist_triangle
            (u := u₀) (v := embedCell M op n c (sideVert s w)) (w := embedCell M op n c u)
          have hcell := (embedCell_dist_le hM op n c (sideVert s w) u).trans (Nat.sub_le _ _)
          have htriR : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤
              ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s w)) : ℝ) +
              (2 : ℝ) ^ (n + 1) := by
            have : (lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) ≤
                (lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s w)) +
                  2 ^ (n + 1) := by omega
            exact_mod_cast this
          have hpow : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by ring
          linarith
        have hL : val (leftBlock M op n c) = 0 := ite_eq_right (hno false)
        have hR : val (rightBlock M op n c) = 0 := ite_eq_right (hno true)
        rw [hL, hR]; ring
      · rfl
    · let g : LVVert M op (n + k) → ℝ := fun x ↦ f (toInf M hM op (n + k) x)
      let Alvl : Finset (LVVert M op (n + k)) :=
        Finset.univ.filter fun b ↦
          R - 1 ≤ ((lvGraph M op (n + k)).dist u₀ b : ℝ) ∧
          ((lvGraph M op (n + k)).dist u₀ b : ℝ) ≤ R + r + 1
      have hAlvl_eq : hfinA.toFinset = Alvl.image (toInf M hM op (n + k)) := by
        ext y
        rw [hfinA.mem_toFinset, Finset.mem_image]
        constructor
        · intro hy
          have hy2 : y ∈ closedBall (infWeight M hM op) x₀ (R + r + 2) := by
            rw [mem_closedBall_iff]; linarith [hy.2]
          obtain ⟨b, rfl, _, _⟩ := hball y hy2
          refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have hy' : R - 1 ≤ (graphDist (infWeight M hM op) x₀ (toInf M hM op (n + k) b) : ℝ) ∧
              (graphDist (infWeight M hM op) x₀ (toInf M hM op (n + k) b) : ℝ) ≤ R + r + 1 := hy
          rw [hx₀, toInf_dist_eq] at hy'
          exact hy'
        · rintro ⟨b, hb, rfl⟩
          have hb_mem := (Finset.mem_filter.mp hb).2
          change R - 1 ≤ (graphDist (infWeight M hM op) x₀ (toInf M hM op (n + k) b) : ℝ) ∧
            (graphDist (infWeight M hM op) x₀ (toInf M hM op (n + k) b) : ℝ) ≤ R + r + 1
          rw [hx₀, toInf_dist_eq]
          exact hb_mem
      let T : Finset (CellIdx M op n k) :=
        Finset.univ.filter fun c ↦ val (leftBlock M op n c) ≠ val (rightBlock M op n c)
      have hT_in_Alvl : ∀ c ∈ T, ∀ u : LVVert M op n, embedCell M op n c u ∈ Alvl := by
        intro c hc u
        have hne := (Finset.mem_filter.mp hc).2
        have hone_zero : (∃ (s₁ : Bool) (w₁ : Fin (lvBdySize M op n)),
            ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s₁ w₁)) : ℝ) ≤
              R + (2 : ℝ) ^ (n + 1)) ∧
            (∃ s₂ : Bool, ∀ w₂ : Fin (lvBdySize M op n),
              R + (2 : ℝ) ^ (n + 1) <
                ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s₂ w₂)) : ℝ)) := by
          rcases hval01 (leftBlock M op n c) with hL | hL <;>
            rcases hval01 (rightBlock M op n c) with hR | hR
          · exact (hne (hL.trans hR.symm)).elim
          · constructor
            · by_contra hnot
              have h0 : val (rightBlock M op n c) = 0 :=
                ite_eq_right fun ⟨w, hw⟩ ↦ hnot ⟨true, w, hw⟩
              linarith
            · refine ⟨false, fun w ↦ ?_⟩
              by_contra hle
              push Not at hle
              have h1 : val (leftBlock M op n c) = 1 := ite_eq_left ⟨w, hle⟩
              linarith
          · constructor
            · by_contra hnot
              have h0 : val (leftBlock M op n c) = 0 :=
                ite_eq_right fun ⟨w, hw⟩ ↦ hnot ⟨false, w, hw⟩
              linarith
            · refine ⟨true, fun w ↦ ?_⟩
              by_contra hle
              push Not at hle
              have h1 : val (rightBlock M op n c) = 1 := ite_eq_left ⟨w, hle⟩
              linarith
          · exact (hne (hL.trans hR.symm)).elim
        obtain ⟨⟨s₁, w₁, hw₁⟩, ⟨s₂, hw₂⟩⟩ := hone_zero
        let w₀ : Fin (lvBdySize M op n) := ⟨0, lvBdySize_pos hM op n⟩
        have htri1 := (lvGraph_connected hM op (n + k)).dist_triangle
          (u := u₀) (v := embedCell M op n c (sideVert s₁ w₁)) (w := embedCell M op n c u)
        have htri2 := (lvGraph_connected hM op (n + k)).dist_triangle
          (u := u₀) (v := embedCell M op n c u) (w := embedCell M op n c (sideVert s₂ w₀))
        have hd1 := embedCell_dist_le hM op n c (sideVert s₁ w₁) u
        have hd2 := embedCell_dist_le hM op n c u (sideVert s₂ w₀)
        have h2pos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hub : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤ R + r + 1 := by
          have hnat : (lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) ≤
              (lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s₁ w₁)) +
                2 ^ (n + 1) := by omega
          have hRnat : ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) ≤
              ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s₁ w₁)) : ℝ) +
                (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
          have hpow : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) + (2 : ℝ) ^ (n + 1) := by ring
          linarith
        have hlb : R - 1 ≤ ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) := by
          have hnat : (lvGraph M op (n + k)).dist u₀ (embedCell M op n c (sideVert s₂ w₀)) ≤
              (lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) +
                2 ^ (n + 1) := by omega
          have hRnat : ((lvGraph M op (n + k)).dist u₀
              (embedCell M op n c (sideVert s₂ w₀)) : ℝ) ≤
              ((lvGraph M op (n + k)).dist u₀ (embedCell M op n c u) : ℝ) +
                (2 : ℝ) ^ (n + 1) := by exact_mod_cast hnat
          linarith [hw₂ w₀]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlb, hub⟩
      have hlhs_le : ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
          f x ^ 2 * (φ x - φ y) ^ 2 * infWeight M hM op x y ≤
          ∑ c ∈ T, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
            if lvAdj M op n u v then
              (g (embedCell M op n c u)) ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2
            else 0 := by
        rw [hAlvl_eq, Finset.sum_image (fun x _ y _ hxy ↦ toInf_injective M hM op (n + k) hxy)]
        have hstep1 : ∑ x ∈ Alvl, ∑ y ∈ Alvl.image (toInf M hM op (n + k)),
            f (toInf M hM op (n + k) x) ^ 2 *
              (φ (toInf M hM op (n + k) x) - φ y) ^ 2 *
              infWeight M hM op (toInf M hM op (n + k) x) y =
            ∑ x ∈ Alvl, ∑ y ∈ Alvl,
              if lvAdj M op (n + k) x y then g x ^ 2 * (ψ x - ψ y) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_image (fun a _ b _ hab ↦ toInf_injective M hM op (n + k) hab)]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hφ_toInf x, hφ_toInf y]
          by_cases hxy : x = y
          · subst hxy
            rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul, ite_eq_right (lvAdj_irrefl x)]
          · have hne : toInf M hM op (n + k) x ≠ toInf M hM op (n + k) y :=
              fun h ↦ hxy (toInf_injective M hM op (n + k) h)
            by_cases hadj : lvAdj M op (n + k) x y
            · rw [ite_eq_left hadj]
              have hw1 : infWeight M hM op (toInf M hM op (n + k) x)
                  (toInf M hM op (n + k) y) = 1 := by
                exact infWeight_eq_one_of (Or.inr ((infAdj_toInf_iff M hM op (n + k) x y).mpr hadj))
              rw [hw1, mul_one]
            · rw [ite_eq_right hadj]
              have hw0 : infWeight M hM op (toInf M hM op (n + k) x)
                  (toInf M hM op (n + k) y) = 0 := by
                exact infWeight_eq_zero_of fun h ↦ h.elim hne fun ha ↦
                  hadj ((infAdj_toInf_iff M hM op (n + k) x y).mp ha)
              rw [hw0, mul_zero]
        rw [hstep1]
        have hstep2 : (∑ x ∈ Alvl, ∑ y ∈ Alvl,
            if lvAdj M op (n + k) x y then g x ^ 2 * (ψ x - ψ y) ^ 2 else 0) ≤
            ∑ x : LVVert M op (n + k), ∑ y : LVVert M op (n + k),
              if lvAdj M op (n + k) x y then g x ^ 2 * (ψ x - ψ y) ^ 2 else 0 := by
          calc _ ≤ ∑ x ∈ Alvl, ∑ y : LVVert M op (n + k),
                  if lvAdj M op (n + k) x y then g x ^ 2 * (ψ x - ψ y) ^ 2 else 0 :=
                Finset.sum_le_sum fun x _ ↦ Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
                  split_ifs <;> [exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl]
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x ↦ Finset.sum_nonneg fun y _ ↦ by
                  split_ifs <;> [exact mul_nonneg (sq_nonneg _) (sq_nonneg _); exact le_rfl]
        refine hstep2.trans ?_
        rw [lvSum_add M op n k (fun x y ↦ g x ^ 2 * (ψ x - ψ y) ^ 2)]
        have hrestrict : ∑ c : CellIdx M op n k, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
              (if lvAdj M op n u v then
                g (embedCell M op n c u) ^ 2 *
                  (ψ (embedCell M op n c u) - ψ (embedCell M op n c v)) ^ 2 else 0) =
            ∑ c ∈ T, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
              (if lvAdj M op n u v then
                g (embedCell M op n c u) ^ 2 *
                  (lvHarm M op n u - lvHarm M op n v) ^ 2 else 0) := by
          trans (∑ c ∈ T, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
            if lvAdj M op n u v then
              g (embedCell M op n c u) ^ 2 *
                (ψ (embedCell M op n c u) - ψ (embedCell M op n c v)) ^ 2 else 0)
          · symm
            refine Finset.sum_subset (Finset.subset_univ T) fun c _ hc ↦ ?_
            have heq : val (leftBlock M op n c) = val (rightBlock M op n c) := by
              by_contra hne
              exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
            refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            split_ifs
            · dsimp only [ψ]
              rw [cellInterp_embedCell, cellInterp_embedCell, heq]
              ring
            · rfl
          · refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs
            · dsimp only [ψ]
              rw [cellInterp_embedCell, cellInterp_embedCell]
              have hne := (Finset.mem_filter.mp hc).2
              have hsq1 : (val (rightBlock M op n c) - val (leftBlock M op n c)) ^ 2 = 1 := by
                rcases hval01 (leftBlock M op n c) with hL | hL <;>
                  rcases hval01 (rightBlock M op n c) with hR | hR
                · exact (hne (hL.trans hR.symm)).elim
                · rw [hL, hR]; norm_num
                · rw [hL, hR]; norm_num
                · exact (hne (hL.trans hR.symm)).elim
              have hfac : (val (leftBlock M op n c) +
                  (val (rightBlock M op n c) - val (leftBlock M op n c)) * lvHarm M op n u -
                  (val (leftBlock M op n c) +
                    (val (rightBlock M op n c) - val (leftBlock M op n c)) * lvHarm M op n v)) ^ 2 =
                  (val (rightBlock M op n c) - val (leftBlock M op n c)) ^ 2 *
                    (lvHarm M op n u - lvHarm M op n v) ^ 2 := by ring
              rw [hfac, hsq1, one_mul]
            · rfl
        exact hrestrict.le
      have hdir_le : ∑ c ∈ T, lvDirEnergy M op n (g ∘ embedCell M op n c) ≤
          ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
            (f x - f y) ^ 2 * infWeight M hM op x y := by
        let F : LVVert M op (n + k) → LVVert M op (n + k) → ℝ :=
          fun x y ↦ if x ∈ Alvl ∧ y ∈ Alvl then (g x - g y) ^ 2 else 0
        have h1 : ∑ c ∈ T, lvDirEnergy M op n (g ∘ embedCell M op n c) ≤
            ∑ c : CellIdx M op n k, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
              if lvAdj M op n u v then F (embedCell M op n c u) (embedCell M op n c v) else 0 := by
          calc ∑ c ∈ T, lvDirEnergy M op n (g ∘ embedCell M op n c)
              = ∑ c ∈ T, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
                  if lvAdj M op n u v then
                    F (embedCell M op n c u) (embedCell M op n c v) else 0 := by
                refine Finset.sum_congr rfl fun c hc ↦ ?_
                rw [lvDirEnergy_def]
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
                have hF : F (embedCell M op n c u) (embedCell M op n c v) =
                    (g (embedCell M op n c u) - g (embedCell M op n c v)) ^ 2 :=
                  ite_eq_left ⟨hT_in_Alvl c hc u, hT_in_Alvl c hc v⟩
                rw [hF]; rfl
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun c ↦
                Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ by
                  dsimp only [F]; split_ifs <;> [exact sq_nonneg _; exact le_rfl; exact le_rfl]
        rw [← lvSum_add M op n k F] at h1
        have h2 : (∑ x : LVVert M op (n + k), ∑ y : LVVert M op (n + k),
            if lvAdj M op (n + k) x y then F x y else 0) =
            ∑ x ∈ Alvl, ∑ y ∈ Alvl,
              if lvAdj M op (n + k) x y then (g x - g y) ^ 2 else 0 := by
          trans (∑ x ∈ Alvl, ∑ y : LVVert M op (n + k),
            if lvAdj M op (n + k) x y then F x y else 0)
          · symm
            refine Finset.sum_subset (Finset.subset_univ Alvl) fun x _ hx ↦ ?_
            refine Finset.sum_eq_zero fun y _ ↦ ?_
            have hF : F x y = 0 := ite_eq_right (fun h ↦ hx h.1)
            rw [hF, ite_self]
          · refine Finset.sum_congr rfl fun x hx ↦ ?_
            trans (∑ y ∈ Alvl, if lvAdj M op (n + k) x y then F x y else 0)
            · symm
              refine Finset.sum_subset (Finset.subset_univ Alvl) fun y _ hy ↦ ?_
              have hF : F x y = 0 := ite_eq_right (fun h ↦ hy h.2)
              rw [hF, ite_self]
            · refine Finset.sum_congr rfl fun y hy ↦ ?_
              have hF : F x y = (g x - g y) ^ 2 := ite_eq_left ⟨hx, hy⟩
              rw [hF]
        rw [h2] at h1
        refine h1.trans ?_
        rw [hAlvl_eq, Finset.sum_image (fun x _ y _ hxy ↦ toInf_injective M hM op (n + k) hxy)]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.sum_image (fun a _ b _ hab ↦ toInf_injective M hM op (n + k) hab)]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hadj : lvAdj M op (n + k) x y
        · rw [ite_eq_left hadj]
          have hw1 : infWeight M hM op (toInf M hM op (n + k) x)
              (toInf M hM op (n + k) y) = 1 := by
            exact infWeight_eq_one_of (Or.inr ((infAdj_toInf_iff M hM op (n + k) x y).mpr hadj))
          rw [hw1, mul_one]
        · rw [ite_eq_right hadj]
          exact mul_nonneg (sq_nonneg _) (hμ.nonneg _ _)
      have hmass_le : ∑ c ∈ T, ∑ u : LVVert M op n,
          g (embedCell M op n c u) ^ 2 * lvDeg M op n u ≤
          ∑ x ∈ hfinA.toFinset, f x ^ 2 * vertexWeight (infWeight M hM op) x := by
        let G : LVVert M op (n + k) → ℝ := fun x ↦ if x ∈ Alvl then g x ^ 2 else 0
        have h1 : ∑ c ∈ T, ∑ u : LVVert M op n, g (embedCell M op n c u) ^ 2 * lvDeg M op n u ≤
            ∑ c : CellIdx M op n k, ∑ u : LVVert M op n,
              G (embedCell M op n c u) * lvDeg M op n u := by
          calc ∑ c ∈ T, ∑ u : LVVert M op n, g (embedCell M op n c u) ^ 2 * lvDeg M op n u
              = ∑ c ∈ T, ∑ u : LVVert M op n, G (embedCell M op n c u) * lvDeg M op n u := by
                refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun u _ ↦ ?_
                dsimp only [G]; rw [ite_eq_left (hT_in_Alvl c hc u)]
            _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun c ↦ Finset.sum_nonneg fun u _ ↦ by
                dsimp only [G]
                exact mul_nonneg (by split_ifs <;> [exact sq_nonneg _; exact le_rfl])
                  (by linarith [(lvDeg_bounds hM op n u).1])
        rw [← lvDeg_sum_add M op n k G] at h1
        have h2 : ∑ x : LVVert M op (n + k), G x * lvDeg M op (n + k) x =
            ∑ x ∈ Alvl, g x ^ 2 * lvDeg M op (n + k) x := by
          dsimp only [G]
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [h2] at h1
        refine h1.trans ?_
        rw [hAlvl_eq, Finset.sum_image (fun x _ y _ hxy ↦ toInf_injective M hM op (n + k) hxy)]
        refine Finset.sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hx_mem : toInf M hM op (n + k) x ∈ closedBall (infWeight M hM op) x₀ (R + r + 2) := by
          rw [mem_closedBall_iff, hx₀, toInf_dist_eq]
          linarith [(Finset.mem_filter.mp hx).2.2]
        obtain ⟨b', hb', _, hvw⟩ := hball _ hx_mem
        have hbx : b' = x := toInf_injective M hM op (n + k) hb'.symm
        subst hbx
        linarith
      have hcoeff_le : 2 / ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) ≤ K₂ / r ^ β := by
        have hER_pos : 0 < (lvEdgeCount M op n : ℝ) * lvCellRes M op n :=
          mul_pos (by exact_mod_cast lvEdgeCount_pos hM op n) (lvCellRes_pos hM op n)
        have hr8n : r ≤ 8 * ((2 ^ n : ℕ) : ℝ) := by
          have : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; rfl
          rw [this]
          have hpow : (2 : ℝ) ^ (n + 3) = 8 * (2 : ℝ) ^ n := by ring
          linarith
        have hrβ : r ^ β ≤ (8 : ℝ) ^ β * ((2 ^ n : ℕ) : ℝ) ^ β := by
          rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
          exact Real.rpow_le_rpow hr.le hr8n (by linarith)
        have h8pos : (0 : ℝ) < (8 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
        have hER_r : C₁ / (8 : ℝ) ^ β * r ^ β ≤ (lvEdgeCount M op n : ℝ) * lvCellRes M op n := by
          calc C₁ / (8 : ℝ) ^ β * r ^ β
              ≤ C₁ / (8 : ℝ) ^ β * ((8 : ℝ) ^ β * ((2 ^ n : ℕ) : ℝ) ^ β) :=
                mul_le_mul_of_nonneg_left hrβ (by positivity)
            _ = C₁ * ((2 ^ n : ℕ) : ℝ) ^ β := by field_simp [h8pos.ne']
            _ ≤ (lvEdgeCount M op n : ℝ) * lvCellRes M op n := hER_lo n
        have hK₂_ge : 2 * (8 : ℝ) ^ β / C₁ ≤ K₂ := le_max_right _ _
        have hrβ_pos : 0 < r ^ β := Real.rpow_pos_of_pos hr β
        rw [div_le_div_iff₀ hER_pos hrβ_pos]
        calc 2 * r ^ β = (2 * (8 : ℝ) ^ β / C₁) * (C₁ / (8 : ℝ) ^ β * r ^ β) := by
              field_simp [hC₁.ne', h8pos.ne']
          _ ≤ K₂ * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) :=
              mul_le_mul hK₂_ge hER_r (by positivity)
                (le_trans (by positivity) hK₂_ge)
      have hcell_sum : ∑ c ∈ T, ∑ u : LVVert M op n, ∑ v : LVVert M op n,
          (if lvAdj M op n u v then
            g (embedCell M op n c u) ^ 2 * (lvHarm M op n u - lvHarm M op n v) ^ 2 else 0) ≤
          4 * ∑ c ∈ T, lvDirEnergy M op n (g ∘ embedCell M op n c) +
          (2 / ((lvEdgeCount M op n : ℝ) * lvCellRes M op n)) *
            ∑ c ∈ T, ∑ u : LVVert M op n, g (embedCell M op n c u) ^ 2 * lvDeg M op n u := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun c _ ↦ lv_cell_cutoffSobolev hM op n (g ∘ embedCell M op n c)
      have hmass_nn : 0 ≤ ∑ x ∈ hfinA.toFinset, f x ^ 2 * vertexWeight (infWeight M hM op) x :=
        Finset.sum_nonneg fun x _ ↦ mul_nonneg (sq_nonneg _) (vertexWeight_nonneg hμ.nonneg x)
      have hER_pos : 0 < (lvEdgeCount M op n : ℝ) * lvCellRes M op n :=
        mul_pos (by exact_mod_cast lvEdgeCount_pos hM op n) (lvCellRes_pos hM op n)
      have hK₂_nn : 0 ≤ K₂ / r ^ β := by
        have hK₂ : 0 < K₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
        exact div_nonneg hK₂.le (Real.rpow_nonneg hr.le _)
      calc _ ≤ 4 * ∑ c ∈ T, lvDirEnergy M op n (g ∘ embedCell M op n c) +
              (2 / ((lvEdgeCount M op n : ℝ) * lvCellRes M op n)) *
                ∑ c ∈ T, ∑ u : LVVert M op n, g (embedCell M op n c u) ^ 2 * lvDeg M op n u :=
            hlhs_le.trans hcell_sum
        _ ≤ 4 * ∑ x ∈ hfinA.toFinset, ∑ y ∈ hfinA.toFinset,
                (f x - f y) ^ 2 * infWeight M hM op x y +
            (K₂ / r ^ β) * ∑ x ∈ hfinA.toFinset,
                f x ^ 2 * vertexWeight (infWeight M hM op) x := by
            refine add_le_add (mul_le_mul_of_nonneg_left hdir_le (by norm_num)) ?_
            exact (mul_le_mul_of_nonneg_left hmass_le (by positivity)).trans
              (mul_le_mul_of_nonneg_right hcoeff_le hmass_nn)

end CutoffSobolev

/-! ### Section 5: Equiv Transport and Prescribed-Exponent Realization on `ℕ` -/

section EquivTransport

private def pullWeight {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ) (x y : W) : ℝ :=
  μ (e.symm x) (e.symm y)

private lemma pullWeight_vertexWeight {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ) (x : W) :
    vertexWeight (pullWeight e μ) x = vertexWeight μ (e.symm x) := by
  rw [vertexWeight_def, vertexWeight_def]
  exact Equiv.tsum_eq e.symm (fun v ↦ μ (e.symm x) v)

private def pullWeightIso {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ) :
    graphAdj μ ≃g graphAdj (pullWeight e μ) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp [graphAdj_adj_iff, pullWeight]

private lemma pullWeight_graphDist {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ) (x y : W) :
    graphDist (pullWeight e μ) x y = graphDist μ (e.symm x) (e.symm y) := by
  rw [graphDist_def, graphDist_def]
  have h := (pullWeightIso e μ).dist_eq (e.symm x) (e.symm y)
  simpa [pullWeightIso] using h

private lemma pullWeight_mem_closedBall {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ)
    (x y : W) (r : ℝ) :
    y ∈ closedBall (pullWeight e μ) x r ↔ e.symm y ∈ closedBall μ (e.symm x) r := by
  simp [mem_closedBall_iff, pullWeight_graphDist]

private lemma pullWeight_volumeBall {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ) (x : W) (r : ℝ) :
    volumeBall (pullWeight e μ) x r = volumeBall μ (e.symm x) r := by
  rw [volumeBall_def, volumeBall_def]
  have hfn : (fun y : W ↦ Set.indicator (closedBall (pullWeight e μ) x r)
      (vertexWeight (pullWeight e μ)) y) =
      (fun y : W ↦ Set.indicator (closedBall μ (e.symm x) r) (vertexWeight μ) (e.symm y)) := by
    ext y
    by_cases hy : y ∈ closedBall (pullWeight e μ) x r
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem ((pullWeight_mem_closedBall e μ x y r).mp hy),
        pullWeight_vertexWeight]
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h ↦ hy ((pullWeight_mem_closedBall e μ x y r).mpr h))]
  rw [hfn]
  exact Equiv.tsum_eq e.symm _

private lemma pullWeight_ballAvg {V W : Type*} (e : V ≃ W) (μ : V → V → ℝ)
    (f : W → ℝ) (x : W) (r : ℝ) :
    ballAvg (pullWeight e μ) f x r = ballAvg μ (f ∘ e) (e.symm x) r := by
  rw [ballAvg_def, ballAvg_def, pullWeight_volumeBall]
  congr 1
  have hfn : (fun y : W ↦ Set.indicator (closedBall (pullWeight e μ) x r)
      (fun y ↦ f y * vertexWeight (pullWeight e μ) y) y) =
      (fun y : W ↦ Set.indicator (closedBall μ (e.symm x) r)
        (fun v ↦ (f ∘ e) v * vertexWeight μ v) (e.symm y)) := by
    ext y
    by_cases hy : y ∈ closedBall (pullWeight e μ) x r
    · rw [Set.indicator_of_mem hy,
        Set.indicator_of_mem ((pullWeight_mem_closedBall e μ x y r).mp hy),
        pullWeight_vertexWeight]
      simp
    · rw [Set.indicator_of_notMem hy,
        Set.indicator_of_notMem (fun h ↦ hy ((pullWeight_mem_closedBall e μ x y r).mpr h))]
  rw [hfn]
  exact Equiv.tsum_eq e.symm _

private lemma pullWeight_isStandardWeightedGraph {V W : Type*} (e : V ≃ W) {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) :
    IsStandardWeightedGraph (pullWeight e μ) := by
  have hμ := hstd.isWeightedGraph
  have hwg : IsWeightedGraph (pullWeight e μ) := by
    refine ⟨fun x y ↦ hμ.nonneg _ _, fun x y ↦ hμ.symm _ _, fun x ↦ ?_, fun x ↦ ?_⟩
    · exact (hμ.summable (e.symm x)).comp_injective e.symm.injective
    · rw [pullWeight_vertexWeight]; exact hμ.vertexWeight_pos _
  have hinf : Infinite W := Equiv.infinite_iff e |>.mp hstd.infinite
  have hconn : (graphAdj (pullWeight e μ)).Connected :=
    { preconnected := fun x y ↦ by
        obtain ⟨p⟩ := hstd.connected.preconnected (e.symm x) (e.symm y)
        exact ⟨(p.map (pullWeightIso e μ).toHom).copy
          (e.apply_symm_apply x) (e.apply_symm_apply y)⟩
      nonempty := ⟨e hstd.connected.nonempty.some⟩ }
  have hcw : HasControlledWeights (pullWeight e μ) := by
    obtain ⟨C, hC, hbd⟩ := hstd.hasControlledWeights
    refine ⟨C, hC, fun x y hadj ↦ ?_⟩
    have hadj' : (graphAdj μ).Adj (e.symm x) (e.symm y) := by
      simpa [pullWeightIso] using (pullWeightIso e μ).symm.map_rel_iff.mpr hadj
    have hmk : markovKernel (pullWeight e μ) x y = markovKernel μ (e.symm x) (e.symm y) := by
      rw [markovKernel_def, markovKernel_def, pullWeight_vertexWeight]; rfl
    rw [hmk]; exact hbd _ _ hadj'
  have hlazy : IsUniformlyLazy (pullWeight e μ) := by
    obtain ⟨c, hc, hbd⟩ := hstd.isUniformlyLazy
    refine ⟨c, hc, fun x ↦ ?_⟩
    have hmk : markovKernel (pullWeight e μ) x x = markovKernel μ (e.symm x) (e.symm x) := by
      rw [markovKernel_def, markovKernel_def, pullWeight_vertexWeight]; rfl
    rw [hmk]; exact hbd (e.symm x)
  exact ⟨hwg, hinf, hconn, hcw, hlazy⟩

private lemma pullWeight_hasVolumeGrowth {V W : Type*} (e : V ≃ W) {μ : V → V → ℝ} {α : ℝ}
    (hvg : HasVolumeGrowth μ α) :
    HasVolumeGrowth (pullWeight e μ) α := by
  obtain ⟨hα, C₁, C₂, hC₁, hC₂, hbd⟩ := hvg
  refine ⟨hα, C₁, C₂, hC₁, hC₂, fun x r hr ↦ ?_⟩
  rw [pullWeight_volumeBall]
  exact hbd (e.symm x) r hr

private lemma pullWeight_hasPoincareInequality {V W : Type*} (e : V ≃ W) {μ : V → V → ℝ} {β : ℝ}
    (hpi : HasPoincareInequality μ β) :
    HasPoincareInequality (pullWeight e μ) β := by
  rw [hasPoincareInequality_iff] at hpi ⊢
  obtain ⟨C_P, C', hCP, hC', hbd⟩ := hpi
  refine ⟨C_P, C', hCP, hC', fun f x₀ r hr ↦ ?_⟩
  have hspec := hbd (f ∘ e) (e.symm x₀) r hr
  have hlhs : ∑' x : W, Set.indicator (closedBall (pullWeight e μ) x₀ r)
        (fun x ↦ (f x - ballAvg (pullWeight e μ) f x₀ r) ^ 2 *
          vertexWeight (pullWeight e μ) x) x =
      ∑' v : V, Set.indicator (closedBall μ (e.symm x₀) r)
        (fun v ↦ ((f ∘ e) v - ballAvg μ (f ∘ e) (e.symm x₀) r) ^ 2 * vertexWeight μ v) v := by
    have hfn : (fun x : W ↦ Set.indicator (closedBall (pullWeight e μ) x₀ r)
        (fun x ↦ (f x - ballAvg (pullWeight e μ) f x₀ r) ^ 2 *
          vertexWeight (pullWeight e μ) x) x) =
        (fun x : W ↦ Set.indicator (closedBall μ (e.symm x₀) r)
          (fun v ↦ ((f ∘ e) v - ballAvg μ (f ∘ e) (e.symm x₀) r) ^ 2 *
            vertexWeight μ v) (e.symm x)) := by
      ext x
      by_cases hx : x ∈ closedBall (pullWeight e μ) x₀ r
      · rw [Set.indicator_of_mem hx,
          Set.indicator_of_mem ((pullWeight_mem_closedBall e μ x₀ x r).mp hx),
          pullWeight_ballAvg, pullWeight_vertexWeight]
        simp
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun h ↦ hx ((pullWeight_mem_closedBall e μ x₀ x r).mpr h))]
    rw [hfn]
    exact Equiv.tsum_eq e.symm _
  have hrhs : ∑' x : W, Set.indicator (closedBall (pullWeight e μ) x₀ (C' * r))
        (fun x ↦ ∑' y : W, Set.indicator (closedBall (pullWeight e μ) x₀ (C' * r))
          (fun y ↦ (f x - f y) ^ 2 * pullWeight e μ x y) y) x =
      ∑' u : V, Set.indicator (closedBall μ (e.symm x₀) (C' * r))
        (fun u ↦ ∑' v : V, Set.indicator (closedBall μ (e.symm x₀) (C' * r))
          (fun v ↦ ((f ∘ e) u - (f ∘ e) v) ^ 2 * μ u v) v) u := by
    have hfn : (fun x : W ↦ Set.indicator (closedBall (pullWeight e μ) x₀ (C' * r))
        (fun x ↦ ∑' y : W, Set.indicator (closedBall (pullWeight e μ) x₀ (C' * r))
          (fun y ↦ (f x - f y) ^ 2 * pullWeight e μ x y) y) x) =
        (fun x : W ↦ Set.indicator (closedBall μ (e.symm x₀) (C' * r))
          (fun u ↦ ∑' v : V, Set.indicator (closedBall μ (e.symm x₀) (C' * r))
            (fun v ↦ ((f ∘ e) u - (f ∘ e) v) ^ 2 * μ u v) v) (e.symm x)) := by
      ext x
      by_cases hx : x ∈ closedBall (pullWeight e μ) x₀ (C' * r)
      · rw [Set.indicator_of_mem hx,
          Set.indicator_of_mem ((pullWeight_mem_closedBall e μ x₀ x (C' * r)).mp hx)]
        have hinner : (fun y : W ↦ Set.indicator (closedBall (pullWeight e μ) x₀ (C' * r))
            (fun y ↦ (f x - f y) ^ 2 * pullWeight e μ x y) y) =
            (fun y : W ↦ Set.indicator (closedBall μ (e.symm x₀) (C' * r))
              (fun v ↦ ((f ∘ e) (e.symm x) - (f ∘ e) v) ^ 2 * μ (e.symm x) v) (e.symm y)) := by
          ext y
          by_cases hy : y ∈ closedBall (pullWeight e μ) x₀ (C' * r)
          · rw [Set.indicator_of_mem hy,
              Set.indicator_of_mem ((pullWeight_mem_closedBall e μ x₀ y (C' * r)).mp hy)]
            simp [pullWeight]
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem
                (fun h ↦ hy ((pullWeight_mem_closedBall e μ x₀ y (C' * r)).mpr h))]
        rw [hinner]
        exact Equiv.tsum_eq e.symm _
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem
            (fun h ↦ hx ((pullWeight_mem_closedBall e μ x₀ x (C' * r)).mpr h))]
    rw [hfn]
    exact Equiv.tsum_eq e.symm _
  rw [hlhs, hrhs]
  exact hspec

private lemma pullWeight_cutoffSobolev {V W : Type*} (e : V ≃ W) {μ : V → V → ℝ} {β : ℝ}
    (hcs : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (x₀ : V) (R r : ℝ), 0 < R → 0 < r →
        ∃ φ : V → ℝ,
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
          (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
          (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
          ∀ f : V → ℝ,
            let A := {z : V | R - 1 ≤ (graphDist μ x₀ z : ℝ) ∧
              (graphDist μ x₀ z : ℝ) ≤ R + r + 1}
            ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) y) x ≤
            K₁ * ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x +
            (K₂ / r ^ β) * ∑' x, Set.indicator A (fun x ↦ f x ^ 2 * vertexWeight μ x) x) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ (x₀ : W) (R r : ℝ), 0 < R → 0 < r →
        ∃ φ : W → ℝ,
          (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
          (∀ x ∈ closedBall (pullWeight e μ) x₀ R, φ x = 1) ∧
          (∀ x, x ∉ closedBall (pullWeight e μ) x₀ (R + r) → φ x = 0) ∧
          ∀ f : W → ℝ,
            let A := {z : W | R - 1 ≤ (graphDist (pullWeight e μ) x₀ z : ℝ) ∧
              (graphDist (pullWeight e μ) x₀ z : ℝ) ≤ R + r + 1}
            ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A
                (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * pullWeight e μ x y) y) x ≤
            K₁ * ∑' x, Set.indicator A
              (fun x ↦ ∑' y, Set.indicator A
                (fun y ↦ (f x - f y) ^ 2 * pullWeight e μ x y) y) x +
            (K₂ / r ^ β) * ∑' x, Set.indicator A
              (fun x ↦ f x ^ 2 * vertexWeight (pullWeight e μ) x) x := by
  obtain ⟨K₁, K₂, hK₁, hK₂, hbd⟩ := hcs
  refine ⟨K₁, K₂, hK₁, hK₂, fun x₀ R r hR hr ↦ ?_⟩
  obtain ⟨φ, hφ01, hφ1, hφ0, hineq⟩ := hbd (e.symm x₀) R r hR hr
  refine ⟨φ ∘ e.symm, fun x ↦ hφ01 (e.symm x),
    fun x hx ↦ hφ1 (e.symm x) ((pullWeight_mem_closedBall e μ x₀ x R).mp hx),
    fun x hx ↦ hφ0 (e.symm x) (fun h ↦ hx ((pullWeight_mem_closedBall e μ x₀ x (R + r)).mpr h)),
    fun f ↦ ?_⟩
  let A_W : Set W := {z : W | R - 1 ≤ (graphDist (pullWeight e μ) x₀ z : ℝ) ∧
    (graphDist (pullWeight e μ) x₀ z : ℝ) ≤ R + r + 1}
  let A_V : Set V := {z : V | R - 1 ≤ (graphDist μ (e.symm x₀) z : ℝ) ∧
    (graphDist μ (e.symm x₀) z : ℝ) ≤ R + r + 1}
  have hmemA : ∀ y : W, y ∈ A_W ↔ e.symm y ∈ A_V := fun y ↦ by
    simp [A_W, A_V, pullWeight_graphDist]
  have hspec := hineq (f ∘ e)
  have hdouble : ∀ (G_W : W → W → ℝ) (G_V : V → V → ℝ),
      (∀ x y : W, G_W x y = G_V (e.symm x) (e.symm y)) →
      ∑' x : W, Set.indicator A_W (fun x ↦ ∑' y : W, Set.indicator A_W (fun y ↦ G_W x y) y) x =
      ∑' u : V, Set.indicator A_V (fun u ↦ ∑' v : V, Set.indicator A_V (fun v ↦ G_V u v) v) u := by
    intro G_W G_V hG
    have hfn : (fun x : W ↦ Set.indicator A_W
        (fun x ↦ ∑' y : W, Set.indicator A_W (fun y ↦ G_W x y) y) x) =
        (fun x : W ↦ Set.indicator A_V
          (fun u ↦ ∑' v : V, Set.indicator A_V (fun v ↦ G_V u v) v) (e.symm x)) := by
      ext x
      by_cases hx : x ∈ A_W
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmemA x).mp hx)]
        have hinner : (fun y : W ↦ Set.indicator A_W (fun y ↦ G_W x y) y) =
            (fun y : W ↦ Set.indicator A_V (fun v ↦ G_V (e.symm x) v) (e.symm y)) := by
          ext y
          by_cases hy : y ∈ A_W
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hmemA y).mp hy), hG]
          · rw [Set.indicator_of_notMem hy,
              Set.indicator_of_notMem (fun h ↦ hy ((hmemA y).mpr h))]
        rw [hinner]
        exact Equiv.tsum_eq e.symm _
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx ((hmemA x).mpr h))]
    rw [hfn]
    exact Equiv.tsum_eq e.symm _
  have hsingle : ∑' x : W, Set.indicator A_W (fun x ↦ f x ^ 2 * vertexWeight (pullWeight e μ) x) x =
      ∑' u : V, Set.indicator A_V (fun u ↦ (f ∘ e) u ^ 2 * vertexWeight μ u) u := by
    have hfn : (fun x : W ↦ Set.indicator A_W
        (fun x ↦ f x ^ 2 * vertexWeight (pullWeight e μ) x) x) =
        (fun x : W ↦ Set.indicator A_V (fun u ↦ (f ∘ e) u ^ 2 * vertexWeight μ u) (e.symm x)) := by
      ext x
      by_cases hx : x ∈ A_W
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmemA x).mp hx),
          pullWeight_vertexWeight]
        simp
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx ((hmemA x).mpr h))]
    rw [hfn]
    exact Equiv.tsum_eq e.symm _
  have h1 := hdouble
    (fun x y ↦ f x ^ 2 * ((φ ∘ e.symm) x - (φ ∘ e.symm) y) ^ 2 * pullWeight e μ x y)
    (fun u v ↦ (f ∘ e) u ^ 2 * (φ u - φ v) ^ 2 * μ u v)
    (fun x y ↦ by simp [pullWeight])
  have h2 := hdouble
    (fun x y ↦ (f x - f y) ^ 2 * pullWeight e μ x y)
    (fun u v ↦ ((f ∘ e) u - (f ∘ e) v) ^ 2 * μ u v)
    (fun x y ↦ by simp [pullWeight])
  change ∑' x : W, Set.indicator A_W
      (fun x ↦ ∑' y : W, Set.indicator A_W
        (fun y ↦ f x ^ 2 * ((φ ∘ e.symm) x - (φ ∘ e.symm) y) ^ 2 * pullWeight e μ x y) y) x ≤
    K₁ * ∑' x : W, Set.indicator A_W
      (fun x ↦ ∑' y : W, Set.indicator A_W
        (fun y ↦ (f x - f y) ^ 2 * pullWeight e μ x y) y) x +
    (K₂ / r ^ β) * ∑' x : W, Set.indicator A_W
      (fun x ↦ f x ^ 2 * vertexWeight (pullWeight e μ) x) x
  rw [h1, h2, hsingle]
  exact hspec

private noncomputable def greedyState (l₀ l₁ l₂ : ℝ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 =>
    let s := greedyState l₀ l₁ l₂ n
    let e₀ := ((n + 1 : ℕ) : ℝ) * l₀ - (s.1 : ℝ)
    let e₁ := ((n + 1 : ℕ) : ℝ) * l₁ - (s.2.1 : ℝ)
    let e₂ := ((n + 1 : ℕ) : ℝ) * l₂ - (s.2.2 : ℝ)
    by
      classical
      exact if e₁ ≤ e₀ ∧ e₂ ≤ e₀ then (s.1 + 1, s.2.1, s.2.2)
        else if e₂ ≤ e₁ then (s.1, s.2.1 + 1, s.2.2)
        else (s.1, s.2.1, s.2.2 + 1)

private noncomputable def greedyOp (l₀ l₁ l₂ : ℝ) (n : ℕ) : StepKind :=
  let s := greedyState l₀ l₁ l₂ n
  let e₀ := ((n + 1 : ℕ) : ℝ) * l₀ - (s.1 : ℝ)
  let e₁ := ((n + 1 : ℕ) : ℝ) * l₁ - (s.2.1 : ℝ)
  let e₂ := ((n + 1 : ℕ) : ℝ) * l₂ - (s.2.2 : ℝ)
  by
    classical
    exact if e₁ ≤ e₀ ∧ e₂ ≤ e₀ then .series
      else if e₂ ≤ e₁ then .parallel
      else .branch

private lemma greedyState_spec {l₀ l₁ l₂ : ℝ} (h0 : 0 ≤ l₀) (h1 : 0 ≤ l₁) (h2 : 0 ≤ l₂)
    (hsum : l₀ + l₁ + l₂ = 1) (n : ℕ) :
    let s := greedyState l₀ l₁ l₂ n
    s.1 + s.2.1 + s.2.2 = n ∧
      -1 ≤ (n : ℝ) * l₀ - (s.1 : ℝ) ∧ (n : ℝ) * l₀ - (s.1 : ℝ) ≤ 1 ∧
      -1 ≤ (n : ℝ) * l₁ - (s.2.1 : ℝ) ∧ (n : ℝ) * l₁ - (s.2.1 : ℝ) ≤ 1 ∧
      -1 ≤ (n : ℝ) * l₂ - (s.2.2 : ℝ) ∧ (n : ℝ) * l₂ - (s.2.2 : ℝ) ≤ 1 := by
  classical
  induction n with
  | zero =>
    simp only [greedyState, Nat.cast_zero, zero_mul, sub_zero, add_zero, true_and]
    norm_num
  | succ n ih =>
    rcases ih with ⟨hcnt, hl0, hu0, hl1, hu1, hl2, hu2⟩
    set s := greedyState l₀ l₁ l₂ n
    set e₀ : ℝ := ((n + 1 : ℕ) : ℝ) * l₀ - (s.1 : ℝ)
    set e₁ : ℝ := ((n + 1 : ℕ) : ℝ) * l₁ - (s.2.1 : ℝ)
    set e₂ : ℝ := ((n + 1 : ℕ) : ℝ) * l₂ - (s.2.2 : ℝ)
    have hsum_e : e₀ + e₁ + e₂ = 1 := by
      have hcntR : (s.1 : ℝ) + (s.2.1 : ℝ) + (s.2.2 : ℝ) = (n : ℝ) := by exact_mod_cast hcnt
      dsimp only [e₀, e₁, e₂]; push_cast; nlinarith
    have he0_ge : -1 ≤ e₀ := by dsimp only [e₀]; push_cast; linarith
    have he1_ge : -1 ≤ e₁ := by dsimp only [e₁]; push_cast; linarith
    have he2_ge : -1 ≤ e₂ := by dsimp only [e₂]; push_cast; linarith
    have hl0_le : l₀ ≤ 1 := by linarith
    have hl1_le : l₁ ≤ 1 := by linarith
    have hl2_le : l₂ ≤ 1 := by linarith
    have he0_le2 : e₀ ≤ 2 := by dsimp only [e₀]; push_cast; linarith
    have he1_le2 : e₁ ≤ 2 := by dsimp only [e₁]; push_cast; linarith
    have he2_le2 : e₂ ≤ 2 := by dsimp only [e₂]; push_cast; linarith
    change
      let s' := if e₁ ≤ e₀ ∧ e₂ ≤ e₀ then (s.1 + 1, s.2.1, s.2.2)
        else if e₂ ≤ e₁ then (s.1, s.2.1 + 1, s.2.2)
        else (s.1, s.2.1, s.2.2 + 1)
      s'.1 + s'.2.1 + s'.2.2 = n + 1 ∧
        -1 ≤ ((n + 1 : ℕ) : ℝ) * l₀ - (s'.1 : ℝ) ∧ ((n + 1 : ℕ) : ℝ) * l₀ - (s'.1 : ℝ) ≤ 1 ∧
        -1 ≤ ((n + 1 : ℕ) : ℝ) * l₁ - (s'.2.1 : ℝ) ∧ ((n + 1 : ℕ) : ℝ) * l₁ - (s'.2.1 : ℝ) ≤ 1 ∧
        -1 ≤ ((n + 1 : ℕ) : ℝ) * l₂ - (s'.2.2 : ℝ) ∧ ((n + 1 : ℕ) : ℝ) * l₂ - (s'.2.2 : ℝ) ≤ 1
    split_ifs with h0max h1max
    · rcases h0max with ⟨h10, h20⟩
      dsimp only
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;>
        [linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring]]
    · push Not at h0max
      dsimp only
      have h0lt : e₀ < e₁ := by
        by_contra h
        push Not at h
        exact absurd (h0max h) (not_lt.mpr (h1max.trans h))
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;>
        [linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring]]
    · push Not at h0max h1max
      dsimp only
      have h0lt : e₀ < e₂ := by
        by_contra h
        push Not at h
        exact absurd (h0max (h1max.le.trans h)) (not_lt.mpr h)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;>
        [linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₀ = ((n : ℝ) + 1) * l₀ - (s.1 : ℝ) by dsimp only [e₀]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₁ = ((n : ℝ) + 1) * l₁ - (s.2.1 : ℝ) by dsimp only [e₁]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring];
         linarith [show e₂ = ((n : ℝ) + 1) * l₂ - (s.2.2 : ℝ) by dsimp only [e₂]; push_cast; ring]]

private lemma greedy_edgeCount_cellRes (P : ℕ) (l₀ l₁ l₂ : ℝ) (n : ℕ) :
    let s := greedyState l₀ l₁ l₂ n
    (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) =
        (2 : ℝ) ^ (s.1 + (P + 1) * (s.2.1 + s.2.2)) ∧
      (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
          lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n =
        (2 : ℝ) ^ (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) := by
  classical
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  induction n with
  | zero => simp [greedyState]
  | succ n ih =>
    rcases ih with ⟨hE, hER⟩
    set s := greedyState l₀ l₁ l₂ n
    set e₀ : ℝ := ((n + 1 : ℕ) : ℝ) * l₀ - (s.1 : ℝ)
    set e₁ : ℝ := ((n + 1 : ℕ) : ℝ) * l₁ - (s.2.1 : ℝ)
    set e₂ : ℝ := ((n + 1 : ℕ) : ℝ) * l₂ - (s.2.2 : ℝ)
    rw [lvEdgeCount_succ, lvCellRes_succ, Nat.cast_mul]
    have hst : greedyState l₀ l₁ l₂ (n + 1) =
        if e₁ ≤ e₀ ∧ e₂ ≤ e₀ then (s.1 + 1, s.2.1, s.2.2)
        else if e₂ ≤ e₁ then (s.1, s.2.1 + 1, s.2.2)
        else (s.1, s.2.1, s.2.2 + 1) := rfl
    have hop : greedyOp l₀ l₁ l₂ n =
        if e₁ ≤ e₀ ∧ e₂ ≤ e₀ then .series
        else if e₂ ≤ e₁ then .parallel
        else .branch := rfl
    rw [hst, hop]
    split_ifs with h0max h1max
    · simp only [stepCopyCount_series, stepResMult_series, Nat.cast_ofNat]
      refine ⟨?_, ?_⟩
      · rw [hE, show s.1 + 1 + (P + 1) * (s.2.1 + s.2.2) =
            (s.1 + (P + 1) * (s.2.1 + s.2.2)) + 1 by ring, pow_succ]; ring
      · calc (2 : ℝ) * (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
              (2 * lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n)
            = 4 * ((lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
                lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n) := by ring
          _ = 4 * (2 : ℝ) ^ (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) := by rw [hER]
          _ = (2 : ℝ) ^ (2 * (s.1 + 1 + s.2.1) + (P + 2) * s.2.2) := by
              rw [show 2 * (s.1 + 1 + s.2.1) + (P + 2) * s.2.2 =
                (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) + 2 by ring, pow_add]; ring
    · simp only [stepCopyCount_parallel, stepResMult_parallel, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      refine ⟨?_, ?_⟩
      · rw [hE, show s.1 + (P + 1) * (s.2.1 + 1 + s.2.2) =
            (s.1 + (P + 1) * (s.2.1 + s.2.2)) + P + 1 by ring, pow_succ, pow_add]; ring
      · calc (2 * (2 : ℝ) ^ P) * (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
              (2 / (2 : ℝ) ^ P * lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n)
            = ((2 * (2 : ℝ) ^ P) * (2 / (2 : ℝ) ^ P)) *
                ((lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
                  lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n) := by ring
          _ = 4 * (2 : ℝ) ^ (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) := by
              rw [hER]; field_simp [h2P_pos.ne']; ring
          _ = (2 : ℝ) ^ (2 * (s.1 + (s.2.1 + 1)) + (P + 2) * s.2.2) := by
              rw [show 2 * (s.1 + (s.2.1 + 1)) + (P + 2) * s.2.2 =
                (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) + 2 by ring, pow_add]; ring
    · simp only [stepCopyCount_branch, stepResMult_branch, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      refine ⟨?_, ?_⟩
      · rw [hE, show s.1 + (P + 1) * (s.2.1 + (s.2.2 + 1)) =
            (s.1 + (P + 1) * (s.2.1 + s.2.2)) + P + 1 by ring, pow_succ, pow_add]; ring
      · calc (2 * (2 : ℝ) ^ P) * (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
              (2 * lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n)
            = 4 * (2 : ℝ) ^ P * ((lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
                lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n) := by ring
          _ = 4 * (2 : ℝ) ^ P * (2 : ℝ) ^ (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) := by rw [hER]
          _ = (2 : ℝ) ^ (2 * (s.1 + s.2.1) + (P + 2) * (s.2.2 + 1)) := by
              rw [show 2 * (s.1 + s.2.1) + (P + 2) * (s.2.2 + 1) =
                (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) + P + 2 by ring,
                pow_add, pow_add]; ring

/-- Branching exponent $P = \max(1, \lceil \alpha \rceil)$ associated with a volume growth
exponent $\alpha \ge 1$. -/
noncomputable def laaksoVicsekParam (α : ℝ) : ℕ := max 1 (Nat.ceil α)

/-- Lower bound `1 ≤ laaksoVicsekParam α`. -/
@[simp] theorem one_le_laaksoVicsekParam (α : ℝ) : 1 ≤ laaksoVicsekParam α :=
  le_max_left 1 (Nat.ceil α)

/-- Greedy replacement schedule realizing prescribed exponents $1 \le \alpha$ and
$2 \le \beta \le \alpha + 1$ with branching parameter $M = 2^P$,
where $P = \max(1, \lceil \alpha \rceil)$. -/
noncomputable def laaksoVicsekSchedule (α β : ℝ) : ℕ → StepKind :=
  let P : ℝ := (laaksoVicsekParam α : ℝ)
  greedyOp ((P + 1 - α) / P) ((α + 1 - β) / P) ((β - 2) / P)

/-- Uniform two-sided power-law bounds $E_n \asymp (2^n)^\alpha$ and
$E_n R_n \asymp (2^n)^\beta$ for the greedy schedule `laaksoVicsekSchedule α β`. -/
theorem laaksoVicsekSchedule_bounds {α β : ℝ} (hβ : 2 ≤ β) (hβα : β ≤ α + 1) :
    let M := 2 ^ laaksoVicsekParam α
    let op := laaksoVicsekSchedule α β
    2 ≤ M ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ,
      C₁ * ((2 ^ n : ℕ) : ℝ) ^ α ≤ (lvEdgeCount M op n : ℝ) ∧
      (lvEdgeCount M op n : ℝ) ≤ C₂ * ((2 ^ n : ℕ) : ℝ) ^ α ∧
      C₁ * ((2 ^ n : ℕ) : ℝ) ^ β ≤ (lvEdgeCount M op n : ℝ) * lvCellRes M op n ∧
      (lvEdgeCount M op n : ℝ) * lvCellRes M op n ≤ C₂ * ((2 ^ n : ℕ) : ℝ) ^ β := by
  let P := laaksoVicsekParam α
  have hP1 : 1 ≤ P := one_le_laaksoVicsekParam α
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hα_le_P : α ≤ (P : ℝ) :=
    (Nat.le_ceil α).trans (by exact_mod_cast le_max_right 1 (Nat.ceil α))
  have hM2 : 2 ≤ 2 ^ P := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP1
  let l₀ : ℝ := ((P : ℝ) + 1 - α) / (P : ℝ)
  let l₁ : ℝ := (α + 1 - β) / (P : ℝ)
  let l₂ : ℝ := (β - 2) / (P : ℝ)
  have hl0 : 0 ≤ l₀ := div_nonneg (by linarith) hPpos.le
  have hl1 : 0 ≤ l₁ := div_nonneg (by linarith) hPpos.le
  have hl2 : 0 ≤ l₂ := div_nonneg (by linarith) hPpos.le
  have hlsum : l₀ + l₁ + l₂ = 1 := by
    dsimp only [l₀, l₁, l₂]; field_simp [hPpos.ne']; ring
  let E : ℝ := 2 * (P : ℝ) + 6
  refine ⟨hM2, (2 : ℝ) ^ (-E), (2 : ℝ) ^ E, by positivity, by positivity, fun n ↦ ?_⟩
  set s := greedyState l₀ l₁ l₂ n
  have hgs := greedyState_spec hl0 hl1 hl2 hlsum n
  have hpow := greedy_edgeCount_cellRes P l₀ l₁ l₂ n
  rcases hgs with ⟨_, hlo0, hhi0, hlo1, hhi1, hlo2, hhi2⟩
  rcases hpow with ⟨hE, hER⟩
  have hα_lin : (n : ℝ) * l₀ + ((P : ℝ) + 1) * ((n : ℝ) * l₁ + (n : ℝ) * l₂) = (n : ℝ) * α := by
    dsimp only [l₀, l₁, l₂]; field_simp [hPpos.ne']; ring
  have hβ_lin : 2 * ((n : ℝ) * l₀ + (n : ℝ) * l₁) + ((P : ℝ) + 2) * ((n : ℝ) * l₂) =
      (n : ℝ) * β := by
    dsimp only [l₀, l₁, l₂]; field_simp [hPpos.ne']; ring
  have hα_diff_lo : (n : ℝ) * α - E ≤ ((s.1 + (P + 1) * (s.2.1 + s.2.2) : ℕ) : ℝ) := by
    push_cast; dsimp only [E]; nlinarith
  have hα_diff_hi : ((s.1 + (P + 1) * (s.2.1 + s.2.2) : ℕ) : ℝ) ≤ (n : ℝ) * α + E := by
    push_cast; dsimp only [E]; nlinarith
  have hβ_diff_lo : (n : ℝ) * β - E ≤ ((2 * (s.1 + s.2.1) + (P + 2) * s.2.2 : ℕ) : ℝ) := by
    push_cast; dsimp only [E]; nlinarith
  have hβ_diff_hi : ((2 * (s.1 + s.2.1) + (P + 2) * s.2.2 : ℕ) : ℝ) ≤ (n : ℝ) * β + E := by
    push_cast; dsimp only [E]; nlinarith
  have h2n_rpow : ∀ γ : ℝ, ((2 ^ n : ℕ) : ℝ) ^ γ = (2 : ℝ) ^ ((n : ℝ) * γ) := fun γ ↦ by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hmono : ∀ (k : ℕ) (γ : ℝ), (n : ℝ) * γ - E ≤ (k : ℝ) → (k : ℝ) ≤ (n : ℝ) * γ + E →
      (2 : ℝ) ^ (-E) * ((2 ^ n : ℕ) : ℝ) ^ γ ≤ (2 : ℝ) ^ k ∧
      (2 : ℝ) ^ k ≤ (2 : ℝ) ^ E * ((2 ^ n : ℕ) : ℝ) ^ γ := fun k γ hlo hhi ↦ by
    rw [h2n_rpow γ, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith),
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
  have hA := hmono (s.1 + (P + 1) * (s.2.1 + s.2.2)) α hα_diff_lo hα_diff_hi
  have hB := hmono (2 * (s.1 + s.2.1) + (P + 2) * s.2.2) β hβ_diff_lo hβ_diff_hi
  change (2 : ℝ) ^ (-E) * ((2 ^ n : ℕ) : ℝ) ^ α ≤
      (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) ∧
    (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) ≤
      (2 : ℝ) ^ E * ((2 ^ n : ℕ) : ℝ) ^ α ∧
    (2 : ℝ) ^ (-E) * ((2 ^ n : ℕ) : ℝ) ^ β ≤
      (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
        lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n ∧
    (lvEdgeCount (2 ^ P) (greedyOp l₀ l₁ l₂) n : ℝ) *
        lvCellRes (2 ^ P) (greedyOp l₀ l₁ l₂) n ≤
      (2 : ℝ) ^ E * ((2 ^ n : ℕ) : ℝ) ^ β
  rw [hER, hE]
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-- **Prescribed-exponent Laakso–Vicsek realization on `ℕ`**: for all real exponents `1 ≤ α`,
`2 ≤ β`, and `β ≤ α + 1`, there exists an edge weight kernel `μ : ℕ → ℕ → ℝ` making `(ℕ, μ)` a
standard weighted graph satisfying polynomial volume growth `HasVolumeGrowth μ α`, the
scale-invariant discrete $L^2$ Poincaré inequality `HasPoincareInequality μ β`, and the discrete
cutoff Sobolev inequality $\mathrm{CS}(\beta)$. -/
theorem exists_laaksoVicsek_realization {α β : ℝ} (hα : 1 ≤ α) (hβ : 2 ≤ β) (hβα : β ≤ α + 1) :
    ∃ μ : ℕ → ℕ → ℝ,
      IsStandardWeightedGraph μ ∧
      HasVolumeGrowth μ α ∧
      HasPoincareInequality μ β ∧
      ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
        ∀ (x₀ : ℕ) (R r : ℝ), 0 < R → 0 < r →
          ∃ φ : ℕ → ℝ,
            (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧
            (∀ x ∈ closedBall μ x₀ R, φ x = 1) ∧
            (∀ x, x ∉ closedBall μ x₀ (R + r) → φ x = 0) ∧
            ∀ f : ℕ → ℝ,
              let A := {z : ℕ | R - 1 ≤ (graphDist μ x₀ z : ℝ) ∧
                (graphDist μ x₀ z : ℝ) ≤ R + r + 1}
              ∑' x, Set.indicator A
                (fun x ↦ ∑' y, Set.indicator A
                  (fun y ↦ f x ^ 2 * (φ x - φ y) ^ 2 * μ x y) y) x ≤
              K₁ * ∑' x, Set.indicator A
                (fun x ↦ ∑' y, Set.indicator A
                  (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x +
              (K₂ / r ^ β) * ∑' x, Set.indicator A (fun x ↦ f x ^ 2 * vertexWeight μ x) x := by
  let M : ℕ := 2 ^ laaksoVicsekParam α
  let op : ℕ → StepKind := laaksoVicsekSchedule α β
  obtain ⟨hM2, C₁, C₂, hC₁, hC₂, hbounds⟩ := laaksoVicsekSchedule_bounds hβ hβα
  have hM : 1 ≤ M := by omega
  have hstd := isStandardWeightedGraph_infWeight hM op
  have hvg := infWeight_hasVolumeGrowth hM op hα hC₁ hC₂ (fun n ↦ ⟨(hbounds n).1, (hbounds n).2.1⟩)
  have hpi := infWeight_hasPoincareInequality hM op hβ hC₂ (fun n ↦ (hbounds n).2.2.2)
  have hcs := infWeight_cutoffSobolev hM op hβ hC₁ (fun n ↦ (hbounds n).2.2.1)
  obtain ⟨hEnc⟩ := @nonempty_encodable (InfVert M hM op) hstd.countable
  let hDen : Denumerable (InfVert M hM op) :=
    @Denumerable.ofEncodableOfInfinite (InfVert M hM op) hEnc hstd.infinite
  let e : InfVert M hM op ≃ ℕ := @Denumerable.eqv (InfVert M hM op) hDen
  exact ⟨pullWeight e (infWeight M hM op),
    pullWeight_isStandardWeightedGraph e hstd,
    pullWeight_hasVolumeGrowth e hvg,
    pullWeight_hasPoincareInequality e hpi,
    pullWeight_cutoffSobolev e hcs⟩

end EquivTransport

end PaperLib.ProbabilityTheory.WeightedGraphWalk
