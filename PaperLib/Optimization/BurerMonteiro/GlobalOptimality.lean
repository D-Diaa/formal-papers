module

public import PaperLib.Optimization.BurerMonteiro.GenericRankDeficiency

/-!
# Generic Global Optimality of Smooth Burer–Monteiro Semidefinite Programs

Smooth Burer–Monteiro rank threshold $p^*(m) = \lfloor \sqrt{2m - 1} \rfloor + 1$ and the
Boumal–Voroninski–Bandeira theorem establishing generic absence of spurious second-order critical
points whenever $p(p + 1) / 2 > m$:

- `Optimization.bmSmoothRank`, `Optimization.bmSmoothRank_spec`, and
  `Optimization.lt_triangle_of_two_mul_le_sq`.
- `Optimization.all_secondOrderCritical_globalMin_of_colRankDeficient` and
  `Optimization.exists_secondOrderCritical_globalMin_of_compact`.
- `Optimization.ae_bm_secondOrderCritical_isGlobalMin_svec`,
  `Optimization.ae_bm_secondOrderCritical_isGlobalMin_symmFrobenius`, and
  `Optimization.ae_wigner_bm_secondOrderCritical_isGlobalMin`.

## Main declarations

- `Optimization.bmSmoothRank`, `Optimization.bmSmoothRank_spec`,
  `Optimization.lt_triangle_of_two_mul_le_sq`.
- `Optimization.all_secondOrderCritical_globalMin_of_colRankDeficient`,
  `Optimization.exists_secondOrderCritical_globalMin_of_compact`.
- `Optimization.ae_bm_secondOrderCritical_isGlobalMin_svec`,
  `Optimization.ae_bm_secondOrderCritical_isGlobalMin_symmFrobenius`,
  `Optimization.ae_wigner_bm_secondOrderCritical_isGlobalMin`.
-/

@[expose] public section

open Matrix Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Optimization

section SmoothRankThreshold

/-- Smooth Burer–Monteiro rank threshold $\mathrm{bmSmoothRank}(m) = \lfloor \sqrt{2m - 1} \rfloor +
1$, coinciding with $\lceil \sqrt{2m} \rceil$ for all $m \ge 1$ and equal to $1$ at $m = 0$. -/
def bmSmoothRank (m : ℕ) : ℕ :=
  Nat.sqrt (2 * m - 1) + 1

theorem bmSmoothRank_def (m : ℕ) : bmSmoothRank m = Nat.sqrt (2 * m - 1) + 1 := rfl

@[simp] theorem bmSmoothRank_zero : bmSmoothRank 0 = 1 := rfl

/-- For every $m \in \mathbb{N}$, $p = \mathrm{bmSmoothRank}\;m$ satisfies $1 \le p$ and the strict
dimensionality inequality $m < p(p + 1) / 2$; moreover, for $m \ge 1$, $p$ is the unique positive
integer with $(p - 1)^2 < 2m \le p^2$ ($p = \lceil \sqrt{2m} \rceil$). -/
theorem bmSmoothRank_spec (m : ℕ) :
    1 ≤ bmSmoothRank m ∧
      m < bmSmoothRank m * (bmSmoothRank m + 1) / 2 ∧
      (1 ≤ m → (bmSmoothRank m - 1) ^ 2 < 2 * m ∧ 2 * m ≤ bmSmoothRank m ^ 2) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [bmSmoothRank_zero]
  · let s := Nat.sqrt (2 * m - 1)
    have hp_eq : bmSmoothRank m = s + 1 := rfl
    have hlt_sq : 2 * m - 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * m - 1)
    have hle_sq : s * s ≤ 2 * m - 1 := Nat.sqrt_le (2 * m - 1)
    have h2m_le : 2 * m ≤ (s + 1) * (s + 1) := by omega
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (s + 1)
    have hk2 : (s + 1) * (s + 1 + 1) = 2 * k := by omega
    have hdiv : (s + 1) * (s + 1 + 1) / 2 = k := by
      rw [hk2, Nat.mul_div_right _ (by positivity)]
    refine ⟨by rw [hp_eq]; omega, ?_, fun _ ↦ ?_⟩
    · rw [hp_eq, hdiv]
      have hmul : 2 * m < (s + 1) * (s + 1 + 1) := by nlinarith
      omega
    · rw [hp_eq]
      refine ⟨?_, ?_⟩
      · simp only [Nat.add_sub_cancel]
        calc s ^ 2 = s * s := sq s
          _ ≤ 2 * m - 1 := hle_sq
          _ < 2 * m := by omega
      · exact h2m_le.trans_eq (sq (s + 1)).symm

/-- Any rank $p \ge 1$ satisfying $2 m \le p^2$ automatically satisfies $m < p(p + 1) / 2$. -/
theorem lt_triangle_of_two_mul_le_sq {m p : ℕ} (hp : 1 ≤ p) (hsq : 2 * m ≤ p ^ 2) :
    m < p * (p + 1) / 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self p
  have hk2 : p * (p + 1) = 2 * k := by omega
  rw [hk2, Nat.mul_div_right _ (by positivity)]
  have hlt : 2 * m < p * (p + 1) := by nlinarith
  omega

end SmoothRankThreshold

section DeterministicLink

/-- If `bmManifold A b τ` is regular and every first-order critical point of symmetric $C$ on
`bmManifold A b τ` has column rank strictly less than $|\tau|$, then *every* second-order critical
point $Y$ is globally optimal for both `bmObj C` on `bmManifold A b τ` and `sdpObj C` on
`sdpFeasible A b`, with `bmMultipliers A C Y` dual feasible and zero duality gap. -/
theorem all_secondOrderCritical_globalMin_of_colRankDeficient {ι κ τ : Type*} [Fintype ι]
    [Fintype κ] [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} {C : Matrix ι ι ℝ}
    (hA : ∀ k, (A k).IsSymm) (hC : C.IsSymm) (hreg : IsRegularBMManifold A b τ)
    (hrank : ∀ Y : Matrix ι τ ℝ, IsFirstOrderCritical A b C Y → Y.rank < Fintype.card τ)
    {Y : Matrix ι τ ℝ} (hsocp : IsSecondOrderCritical A b C Y) :
    Y.rank < Fintype.card τ ∧
      bmMultipliers A C Y ∈ dualSDPFeasible A C ∧
      b ⬝ᵥ bmMultipliers A C Y = bmObj C Y ∧
      IsMinOn (sdpObj C) (sdpFeasible A b) (Y * Yᵀ) ∧
      IsMinOn (bmObj C) (bmManifold A b τ) Y := by
  have hrk : Y.rank < Fintype.card τ := hrank Y hsocp.1
  have hY_reg : IsRegularBMPoint A Y := hreg Y hsocp.1.1
  exact ⟨hrk, isGlobalMin_of_colRankDeficient_secondOrderCritical hA hC hY_reg hrk hsocp⟩

/-- If `sdpFeasible A b` is nonempty and compact, `bmManifold A b τ` is regular, and
$|\kappa| \le |\tau|(|\tau| + 1) / 2$, then for every symmetric cost matrix $C$ there exists a
second-order critical point $Y^\star \in \mathrm{bmManifold}\;A\;b\;\tau$ that globally minimizes
`bmObj C` on `bmManifold A b τ` while $Y^\star (Y^\star)^\top$ globally minimizes `sdpObj C` on
`sdpFeasible A b`. -/
theorem exists_secondOrderCritical_globalMin_of_compact {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} (hA : ∀ k, (A k).IsSymm)
    {C : Matrix ι ι ℝ} (hC : C.IsSymm) (hcomp : IsCompact (sdpFeasible A b))
    (hne : (sdpFeasible A b).Nonempty) (hreg : IsRegularBMManifold A b τ)
    (hm : Fintype.card κ ≤ Fintype.card τ * (Fintype.card τ + 1) / 2) :
    ∃ Ystar ∈ bmManifold A b τ,
      IsSecondOrderCritical A b C Ystar ∧
      IsMinOn (bmObj C) (bmManifold A b τ) Ystar ∧
      IsMinOn (sdpObj C) (sdpFeasible A b) (Ystar * Ystarᵀ) := by
  obtain ⟨_, Ystar, hYs_mem, _, hYs_sdp_min, hYs_bm_min, _⟩ :=
    exists_bm_global_min_eq_sdp_of_triangle_ge hC hcomp hne hm
  exact ⟨Ystar, hYs_mem, isSecondOrderCritical_of_isMinOn hA hC hYs_mem (hreg Ystar hYs_mem)
    hYs_bm_min, hYs_bm_min, hYs_sdp_min⟩

end DeterministicLink

section GenericLandscapeTheorems

/-- **Generic global optimality of smooth Burer–Monteiro SDPs (`svec` Lebesgue form)**: if
`bmManifold A b τ` is regular and $|\kappa| < |\tau|(|\tau| + 1) / 2$, then for `volume`-almost
every upper-triangular vector $v : \mathrm{UpperTriIdx}\;(|\iota|) \to \mathbb{R}$, every
second-order critical point $Y$ of $C = \mathrm{symmMatrixOfSvec}\;e_\iota\;v$ on
`bmManifold A b τ` has deficient column rank and is globally optimal for both `bmObj C` and
`sdpObj C` with dual certificate `bmMultipliers A C Y ∈ dualSDPFeasible A C`. -/
theorem ae_bm_secondOrderCritical_isGlobalMin_svec {ι κ τ : Type*} [Fintype ι] [Fintype κ]
    [Fintype τ] {A : κ → Matrix ι ι ℝ} {b : κ → ℝ} (hA : ∀ k, (A k).IsSymm)
    (eι : Fin (Fintype.card ι) ≃ ι) (hreg : IsRegularBMManifold A b τ)
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    ∀ᵐ v ∂(volume : Measure (UpperTriIdx (Fintype.card ι) → ℝ)),
      ∀ Y : Matrix ι τ ℝ,
        IsSecondOrderCritical A b (symmMatrixOfSvec eι v) Y →
          Y.rank < Fintype.card τ ∧
            bmMultipliers A (symmMatrixOfSvec eι v) Y ∈
              dualSDPFeasible A (symmMatrixOfSvec eι v) ∧
            b ⬝ᵥ bmMultipliers A (symmMatrixOfSvec eι v) Y =
              bmObj (symmMatrixOfSvec eι v) Y ∧
            IsMinOn (sdpObj (symmMatrixOfSvec eι v)) (sdpFeasible A b) (Y * Yᵀ) ∧
            IsMinOn (bmObj (symmMatrixOfSvec eι v)) (bmManifold A b τ) Y := by
  filter_upwards [ae_firstOrderCritical_colRankDeficient_svec hA b eι hm] with v hv Y hsocp
  exact all_secondOrderCritical_globalMin_of_colRankDeficient hA (isSymm_symmMatrixOfSvec eι v)
    hreg hv hsocp

/-- **Generic global optimality of smooth Burer–Monteiro SDPs (`SymmFrobenius` Haar form)**:
for any additive Haar measure $\mu$ on
$\mathbb{S}^n = \mathrm{Matrix.SymmFrobenius}\;(\mathrm{Fin}\;n)$,
if `bmManifold A b τ` is regular and $|\kappa| < |\tau|(|\tau| + 1) / 2$, then for $\mu$-almost
every $C \in \mathrm{Matrix.SymmFrobenius}\;(\mathrm{Fin}\;n)$:
1. every second-order critical point $Y$ of `C.toMatrix` on `bmManifold A b τ` has
   $\mathrm{rank}(Y) < |\tau|$, is globally optimal for both `bmObj C.toMatrix` and
   `sdpObj C.toMatrix`, and yields a dual-optimal certificate `bmMultipliers A C.toMatrix Y`;
2. if `sdpFeasible A b` is nonempty and compact, then a second-order critical global minimizer
   exists on `bmManifold A b τ`. -/
theorem ae_bm_secondOrderCritical_isGlobalMin_symmFrobenius {n : ℕ} {κ τ : Type*}
    [Fintype κ] [Fintype τ] {A : κ → Matrix (Fin n) (Fin n) ℝ} {b : κ → ℝ}
    (hA : ∀ k, (A k).IsSymm) (hreg : IsRegularBMManifold A b τ)
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2)
    [MeasurableSpace (SymmFrobenius (Fin n))] [BorelSpace (SymmFrobenius (Fin n))]
    (μ : Measure (SymmFrobenius (Fin n))) [μ.IsAddHaarMeasure] :
    ∀ᵐ C ∂μ,
      (∀ Y : Matrix (Fin n) τ ℝ,
        IsSecondOrderCritical A b C.toMatrix Y →
          Y.rank < Fintype.card τ ∧
            bmMultipliers A C.toMatrix Y ∈ dualSDPFeasible A C.toMatrix ∧
            b ⬝ᵥ bmMultipliers A C.toMatrix Y = bmObj C.toMatrix Y ∧
            IsMinOn (sdpObj C.toMatrix) (sdpFeasible A b) (Y * Yᵀ) ∧
            IsMinOn (bmObj C.toMatrix) (bmManifold A b τ) Y) ∧
      (IsCompact (sdpFeasible A b) → (sdpFeasible A b).Nonempty →
        ∃ Ystar ∈ bmManifold A b τ,
          IsSecondOrderCritical A b C.toMatrix Ystar ∧
          IsMinOn (bmObj C.toMatrix) (bmManifold A b τ) Ystar ∧
          IsMinOn (sdpObj C.toMatrix) (sdpFeasible A b) (Ystar * Ystarᵀ)) := by
  filter_upwards [ae_firstOrderCritical_colRankDeficient_symmFrobenius hA b hm μ] with C hC
  refine ⟨fun Y hsocp ↦ all_secondOrderCritical_globalMin_of_colRankDeficient hA
    C.isSymm_toMatrix hreg hC hsocp, fun hcomp hne ↦ ?_⟩
  exact exists_secondOrderCritical_globalMin_of_compact hA C.isSymm_toMatrix hcomp hne hreg
    hm.le

/-- **Smooth-analysis / Wigner perturbation global optimality**: for any deterministic symmetric
cost matrix $C_0 \in \mathbb{S}^n$, nonzero perturbation scale $\sigma \ne 0$, and random symmetric
matrix $W : \Omega \to \mathrm{Matrix}\;(\mathrm{Fin}\;n)\;(\mathrm{Fin}\;n)\;\mathbb{R}$ whose
`svec` law is absolutely continuous with respect to Lebesgue `volume`, if `bmManifold A b τ` is
regular and $|\kappa| < |\tau|(|\tau| + 1) / 2$, then for $P$-almost every $\omega$, every
second-order critical point of $C_0 + \sigma \cdot W(\omega)$ on `bmManifold A b τ` is globally
optimal for both `bmObj` and `sdpObj` with zero duality gap. -/
theorem ae_wigner_bm_secondOrderCritical_isGlobalMin {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {κ τ : Type*} [Fintype κ] [Fintype τ]
    {A : κ → Matrix (Fin n) (Fin n) ℝ} {b : κ → ℝ} (hA : ∀ k, (A k).IsSymm)
    (hreg : IsRegularBMManifold A b τ)
    {C₀ : Matrix (Fin n) (Fin n) ℝ} (hC₀ : C₀.IsSymm) {σ : ℝ} (hσ : σ ≠ 0)
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} (hW_symm : ∀ ω, (W ω).IsSymm)
    (hW_meas : AEMeasurable (fun ω ↦ (W ω).svec) P)
    (hW_ac : P.map (fun ω ↦ (W ω).svec) ≪ (volume : Measure (UpperTriIdx n → ℝ)))
    (hm : Fintype.card κ < Fintype.card τ * (Fintype.card τ + 1) / 2) :
    ∀ᵐ ω ∂P, ∀ Y : Matrix (Fin n) τ ℝ,
      IsSecondOrderCritical A b (C₀ + σ • W ω) Y →
        Y.rank < Fintype.card τ ∧
          bmMultipliers A (C₀ + σ • W ω) Y ∈ dualSDPFeasible A (C₀ + σ • W ω) ∧
          b ⬝ᵥ bmMultipliers A (C₀ + σ • W ω) Y = bmObj (C₀ + σ • W ω) Y ∧
          IsMinOn (sdpObj (C₀ + σ • W ω)) (sdpFeasible A b) (Y * Yᵀ) ∧
          IsMinOn (bmObj (C₀ + σ • W ω)) (bmManifold A b τ) Y := by
  filter_upwards [ae_wigner_firstOrderCritical_colRankDeficient hA b hC₀ hσ hW_symm hW_meas hW_ac
    hm] with ω hω Y hsocp
  exact all_secondOrderCritical_globalMin_of_colRankDeficient hA (hC₀.add ((hW_symm ω).smul σ))
    hreg hω hsocp

end GenericLandscapeTheorems

section Fin2Witness

/-- Concrete `Fin 2` witness at the smooth rank $p = \mathrm{bmSmoothRank}\;1 = 2$ for $m = 1$
($A_0 = I_2, b_0 = 2$): `bmManifold A b (Fin 2)` is regular, `bmSmoothRank 1 = 2` satisfies
$1 < 2 \cdot 3 / 2$, and for $C = \mathrm{diag}(1, 2)$ every second-order critical point on
`bmManifold A b (Fin 2)` is globally optimal while $C_{\mathrm{bad}} = I_2$ admits a full-rank
global minimizer $Y = I_2$ that is still second-order critical. -/
theorem exists_smooth_bm_global_optimality_fin2 :
    let A : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 2
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
    bmSmoothRank 1 = 2 ∧
      IsRegularBMManifold A b (Fin (bmSmoothRank 1)) ∧
      (∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
        IsSecondOrderCritical A b C Y →
          Y.rank < Fintype.card (Fin 2) ∧ IsMinOn (bmObj C) (bmManifold A b (Fin 2)) Y ∧
            IsMinOn (sdpObj C) (sdpFeasible A b) (Y * Yᵀ)) ∧
      ∃ Y₀ ∈ bmManifold A b (Fin 2), ¬ IsSecondOrderCritical A b C Y₀ := by
  intro A b C
  have hsr : bmSmoothRank 1 = 2 := rfl
  have hA : ∀ k, (A k).IsSymm := fun _ ↦ isSymm_one
  have hC : C.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hreg : ∀ p : ℕ, IsRegularBMManifold A b (Fin p) := fun p Y hY ↦ by
    rw [isRegularBMPoint_iff]
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    intro k; fin_cases k
    have h0 : g 0 • ((1 : Matrix (Fin 2) (Fin 2) ℝ) * Y) = 0 := by
      simpa only [Fin.sum_univ_one, A] using hg
    have h1 := congr_arg (fun M ↦ (M * Yᵀ).trace) h0
    rw [Matrix.one_mul, Matrix.smul_mul, Matrix.zero_mul, trace_smul, trace_zero, smul_eq_mul]
      at h1
    have htr2 : (Y * Yᵀ).trace = 2 := by
      have hm := congr_fun (mem_bmManifold_iff.mp hY) 0
      simpa [sdpLinearMap_apply, A, b] using hm
    rw [htr2] at h1
    change g 0 = 0
    linarith
  have hgood := exists_bad_and_good_cost_fin2.2.2
  have hrank : ∀ Y : Matrix (Fin 2) (Fin 2) ℝ,
      IsFirstOrderCritical A b C Y → Y.rank < Fintype.card (Fin 2) := fun Y hfoc ↦ by
    by_contra hge
    have heq : Y.rank = Fintype.card (Fin 2) :=
      le_antisymm (rank_le_card_width Y) (not_lt.mp hge)
    apply hgood
    rw [mem_badCostFinSvecSet_iff, svecInv_svec hC]
    exact ⟨Y, hfoc, heq⟩
  let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![Real.sqrt 2, 0]]
  have hY₀_mem : Y₀ ∈ bmManifold A b (Fin 2) := by
    rw [mem_bmManifold_iff]
    ext k; fin_cases k
    simp [sdpLinearMap_apply, A, b, Y₀, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.vecHead, Function.swap]
  have hY₀_not_socp : ¬ IsSecondOrderCritical A b C Y₀ := fun hsocp ↦ by
    have hmin := (all_secondOrderCritical_globalMin_of_colRankDeficient hA hC (hreg 2) hrank
      hsocp).2.2.2.2
    let Y₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![Real.sqrt 2, 0], ![0, 0]]
    have hY₁_mem : Y₁ ∈ bmManifold A b (Fin 2) := by
      rw [mem_bmManifold_iff]
      ext k; fin_cases k
      simp [sdpLinearMap_apply, A, b, Y₁, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.vecHead, Function.swap]
    have hrt : Real.sqrt 2 * (2 * Real.sqrt 2) = 4 := by
      calc Real.sqrt 2 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = 2 * 2 := by rw [Real.mul_self_sqrt zero_le_two]
        _ = 4 := by norm_num
    have h0_val : bmObj C Y₀ = 4 := by
      simp only [bmObj_def, C, Y₀, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, transpose_apply, of_apply, cons_val_zero, cons_val_one, Fin.isValue]
      linarith
    have h1_val : bmObj C Y₁ = 2 := by
      simp only [bmObj_def, C, Y₁, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
        Matrix.mul_apply, transpose_apply, of_apply, cons_val_zero, cons_val_one, Fin.isValue]
      linarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
    have hle : bmObj C Y₀ ≤ bmObj C Y₁ := hmin hY₁_mem
    linarith
  refine ⟨hsr, hreg 2, fun Y hsocp ↦ ?_, Y₀, hY₀_mem, hY₀_not_socp⟩
  have h := all_secondOrderCritical_globalMin_of_colRankDeficient hA hC (hreg 2) hrank hsocp
  exact ⟨h.1, h.2.2.2.2, h.2.2.2.1⟩

end Fin2Witness

end Optimization
