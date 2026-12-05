module

public import PaperLib.Probability.SingularSPDE.MicroscopicLimit.PosSpaceTime

import PaperLib.Probability.SingularSPDE.MicroscopicLimit.IntervalBounds

/-!
# Piecewise-Linear Space-Time Path Approximations and $L^{32}$ Increment Estimates

Defines piecewise-linear temporal interpolation `piecewiseTimeInterp` and its positive-time variant
`piecewiseTimeInterpPos` taking values in $C([a, b], C(\mathbb{R}))$ and
$C((0, T], C(\mathbb{R}))$, establishes uniform $L^{32}$ space-time increment bounds from
`PosSpaceTime`, and proves compact-box proximity in probability to lattice càdlàg paths via
`exists_interval_osc_bound_of_upgraded`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory.MicroscopicLimit

section PiecewiseTimeInterpolation

/-- Uniform time-grid point $a + k (b - a) / M$ on $[a, b]$. -/
noncomputable def timeGridPt (a b : ℝ) (M k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / (M : ℝ))

/-- Definitional formula for `timeGridPt`. -/
@[simp] lemma timeGridPt_def (a b : ℝ) (M k : ℕ) :
    timeGridPt a b M k = a + (k : ℝ) * ((b - a) / (M : ℝ)) := rfl

/-- Monotonicity of `timeGridPt` in the grid index when `a ≤ b`. -/
lemma timeGridPt_mono {a b : ℝ} (hab : a ≤ b) (M : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    timeGridPt a b M k₁ ≤ timeGridPt a b M k₂ := by
  dsimp only [timeGridPt]
  have h1 : (0 : ℝ) ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg M)
  have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Membership of `timeGridPt a b M k` in `[a, b]` for `k ≤ M` when `a ≤ b` and `1 ≤ M`. -/
lemma timeGridPt_mem_Icc {a b : ℝ} (hab : a ≤ b) {M : ℕ} (hM : 1 ≤ M)
    {k : ℕ} (hk : k ≤ M) : timeGridPt a b M k ∈ Icc a b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : (0 : ℝ) ≤ (b - a) / (M : ℝ) := div_nonneg (sub_nonneg.mpr hab) hM_pos.le
  refine ⟨by dsimp only [timeGridPt]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
  dsimp only [timeGridPt]
  have hk' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
  calc a + (k : ℝ) * ((b - a) / (M : ℝ))
      ≤ a + (M : ℝ) * ((b - a) / (M : ℝ)) := by nlinarith
    _ = b := by field_simp [hM_pos.ne']; ring

/-- Value of `timeGridPt` at `k = M` when `1 ≤ M`. -/
lemma timeGridPt_last (a b : ℝ) {M : ℕ} (hM : 1 ≤ M) : timeGridPt a b M M = b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  dsimp only [timeGridPt]
  field_simp [hM_pos.ne']
  ring

/-- Difference between grid points `k₂` and `k₁`. -/
lemma timeGridPt_sub_timeGridPt (a b : ℝ) (M k₁ k₂ : ℕ) :
    timeGridPt a b M k₂ - timeGridPt a b M k₁ =
      ((k₂ : ℝ) - (k₁ : ℝ)) * ((b - a) / (M : ℝ)) := by
  dsimp only [timeGridPt]; ring

/-- Hat basis function centered at `timeGridPt a b M k` with mesh width `(b - a) / M`. -/
noncomputable def hatWeight (a b : ℝ) (M k : ℕ) (t : ℝ) : ℝ :=
  max 0 (1 - |t - timeGridPt a b M k| / ((b - a) / (M : ℝ)))

/-- Definitional formula for `hatWeight`. -/
@[simp] lemma hatWeight_def (a b : ℝ) (M k : ℕ) (t : ℝ) :
    hatWeight a b M k t = max 0 (1 - |t - timeGridPt a b M k| / ((b - a) / (M : ℝ))) := rfl

lemma continuous_hatWeight (a b : ℝ) (M k : ℕ) : Continuous (hatWeight a b M k) := by
  refine continuous_const.max (continuous_const.sub ?_)
  exact (continuous_abs.comp (continuous_id.sub continuous_const)).div_const _

/-- Continuity of a finite sum of continuous functions. -/
lemma continuous_finset_sum_c {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    {ι : Type*} (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Piecewise-linear temporal interpolation in `C(Icc a b, C(ℝ, ℝ))` using hat weights on the
uniform mesh of size `M`. -/
noncomputable def piecewiseTimeInterp (a b : ℝ) (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ)) :
    C(Icc a b, C(ℝ, ℝ)) :=
  ⟨fun t ↦ ∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 • f k,
    continuous_finset_sum_c Finset.univ _ fun k _ ↦
      ((continuous_hatWeight a b M k.1).comp continuous_subtype_val).smul continuous_const⟩

/-- Definitional formula for `piecewiseTimeInterp`. -/
@[simp] lemma piecewiseTimeInterp_def (a b : ℝ) (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ)) :
    piecewiseTimeInterp a b M f =
      ⟨fun t ↦ ∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 • f k,
        continuous_finset_sum_c Finset.univ _ fun k _ ↦
          ((continuous_hatWeight a b M k.1).comp continuous_subtype_val).smul
            continuous_const⟩ := rfl

/-- Pointwise evaluation of `piecewiseTimeInterp`. -/
lemma piecewiseTimeInterp_apply (a b : ℝ) (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ))
    (t : Icc a b) (x : ℝ) :
    piecewiseTimeInterp a b M f t x =
      ∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 * f k x := by
  change (∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 • f k) x = _
  simp [ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul]

/-- Every `t ∈ [a, b]` lies in some grid cell `[t_j, t_{j+1}]` (`j < M`) when `a < b` and
`1 ≤ M`. -/
lemma exists_timeGridPt_mem_Icc {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ j : ℕ, j < M ∧ t ∈ Icc (timeGridPt a b M j) (timeGridPt a b M (j + 1)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hM_pos
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · refine ⟨M - 1, by omega, ?_⟩
    have hM1 : M - 1 + 1 = M := by omega
    rw [htb_eq, hM1, timeGridPt_last a b hM]
    have hmono := timeGridPt_mono hab.le M (by omega : M - 1 ≤ M)
    rw [timeGridPt_last a b hM] at hmono
    exact ⟨hmono, le_rfl⟩
  · let u : ℝ := (t - a) / h
    have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hu_lt : u < (M : ℝ) := by
      dsimp only [u, h]
      rw [div_lt_iff₀ hh_pos]
      have hMh : (M : ℝ) * ((b - a) / (M : ℝ)) = b - a := by field_simp [hM_pos.ne']
      linarith
    let j : ℕ := ⌊u⌋₊
    have hj_le_u : (j : ℝ) ≤ u := Nat.floor_le hu_nn
    have hj_lt : j < M := by exact_mod_cast (hj_le_u.trans_lt hu_lt)
    have hu_lt_jp1 : u < ((j + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one u
    refine ⟨j, hj_lt, ?_, ?_⟩
    · dsimp only [timeGridPt]
      have h1 : (j : ℝ) * h ≤ t - a := (le_div_iff₀ hh_pos).mp hj_le_u
      linarith
    · dsimp only [timeGridPt]
      have h2 : t - a ≤ ((j + 1 : ℕ) : ℝ) * h := ((div_lt_iff₀ hh_pos).mp hu_lt_jp1).le
      linarith

private lemma hatWeight_eq_zero_of_ge_one {a b : ℝ} (hab : a < b) {M k : ℕ} (hM : 1 ≤ M)
    {t : ℝ} (ht : (b - a) / (M : ℝ) ≤ |t - timeGridPt a b M k|) :
    hatWeight a b M k t = 0 := by
  have hh_pos : 0 < (b - a) / (M : ℝ) :=
    div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
  dsimp only [hatWeight]
  have h1 : 1 ≤ |t - timeGridPt a b M k| / ((b - a) / (M : ℝ)) := (one_le_div hh_pos).mpr ht
  exact max_eq_left (by linarith)

/-- Exact convex-combination formula for `piecewiseTimeInterp` on `[t_j, t_{j+1}]`. -/
lemma piecewiseTimeInterp_eq_of_mem_Icc {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 1 ≤ M)
    (f : Fin (M + 1) → C(ℝ, ℝ)) {j : ℕ} (hj : j < M)
    {t : Icc a b} (ht : t.1 ∈ Icc (timeGridPt a b M j) (timeGridPt a b M (j + 1))) :
    let h := (b - a) / (M : ℝ)
    let θ := (t.1 - timeGridPt a b M j) / h
    piecewiseTimeInterp a b M f t =
      (1 - θ) • f ⟨j, by omega⟩ + θ • f ⟨j + 1, by omega⟩ := by
  intro h θ
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (by exact_mod_cast (by omega : 0 < M))
  have ht_gap : timeGridPt a b M (j + 1) - timeGridPt a b M j = h := by
    rw [timeGridPt_sub_timeGridPt]; push_cast; ring
  have hθ_nn : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
  have hθ_le : θ ≤ 1 := by
    dsimp only [θ]; rw [div_le_one hh_pos]; linarith [ht.2, ht_gap]
  have hw_j : hatWeight a b M j t.1 = 1 - θ := by
    dsimp only [hatWeight]
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    change max 0 (1 - (t.1 - timeGridPt a b M j) / h) = 1 - θ
    change max 0 (1 - θ) = 1 - θ
    exact max_eq_right (sub_nonneg.mpr hθ_le)
  have hw_jp1 : hatWeight a b M (j + 1) t.1 = θ := by
    dsimp only [hatWeight]
    rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    have h1 : (timeGridPt a b M (j + 1) - t.1) / h = 1 - θ := by
      dsimp only [θ]
      rw [eq_sub_iff_add_eq, ← add_div, sub_add_sub_cancel, ht_gap, div_self hh_pos.ne']
    change max 0 (1 - (timeGridPt a b M (j + 1) - t.1) / h) = θ
    rw [h1, show 1 - (1 - θ) = θ by ring]
    exact max_eq_right hθ_nn
  have hw_other : ∀ k : Fin (M + 1), k.1 ≠ j → k.1 ≠ j + 1 →
      hatWeight a b M k.1 t.1 = 0 := by
    intro k hk1 hk2
    refine hatWeight_eq_zero_of_ge_one hab hM ?_
    rcases lt_or_gt_of_ne hk1 with hlt | hgt
    · have hle : timeGridPt a b M k.1 + h ≤ timeGridPt a b M j := by
        have hsub := timeGridPt_sub_timeGridPt a b M k.1 j
        have h1 : (1 : ℝ) ≤ (j : ℝ) - (k.1 : ℝ) := by
          have hk1' : (k.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (by omega : k.1 + 1 ≤ j)
          linarith
        dsimp only [h] at hsub ⊢
        nlinarith [hh_pos]
      exact (by linarith [ht.1] : h ≤ t.1 - timeGridPt a b M k.1).trans (le_abs_self _)
    · have hjp1_lt : j + 1 < k.1 := by omega
      have hle : timeGridPt a b M (j + 1) + h ≤ timeGridPt a b M k.1 := by
        have hsub := timeGridPt_sub_timeGridPt a b M (j + 1) k.1
        have h1 : (1 : ℝ) ≤ (k.1 : ℝ) - ((j + 1 : ℕ) : ℝ) := by
          have hk' : ((j + 1 : ℕ) : ℝ) + 1 ≤ (k.1 : ℝ) := by
            exact_mod_cast (by omega : j + 2 ≤ k.1)
          linarith
        dsimp only [h] at hsub ⊢
        nlinarith [hh_pos]
      exact (by linarith [ht.2] : h ≤ timeGridPt a b M k.1 - t.1).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
  let kj : Fin (M + 1) := ⟨j, by omega⟩
  let kjp1 : Fin (M + 1) := ⟨j + 1, by omega⟩
  have hne : kj ≠ kjp1 := fun heq ↦ by
    have : kj.1 = kjp1.1 := congrArg Fin.val heq
    dsimp only [kj, kjp1] at this; omega
  have hsum : (∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 • f k) =
      hatWeight a b M kj.1 t.1 • f kj + hatWeight a b M kjp1.1 t.1 • f kjp1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kj)]
    rw [← Finset.add_sum_erase (Finset.univ.erase kj) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ kjp1⟩)]
    have hrest :
        ∑ k ∈ (Finset.univ.erase kj).erase kjp1, hatWeight a b M k.1 t.1 • f k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      have hk1 : k.1 ≠ j := fun h0 ↦ hk.2.1 (Fin.ext h0)
      have hk2 : k.1 ≠ j + 1 := fun h0 ↦ hk.1 (Fin.ext h0)
      rw [hw_other k hk1 hk2, zero_smul]
    rw [hrest, add_zero]
  change (∑ k : Fin (M + 1), hatWeight a b M k.1 t.1 • f k) = _
  rw [hsum]
  change hatWeight a b M j t.1 • f kj + hatWeight a b M (j + 1) t.1 • f kjp1 = _
  rw [hw_j, hw_jp1]

/-- Evaluation of `piecewiseTimeInterp` at a spatial point on `[t_j, t_{j+1}]`. -/
lemma piecewiseTimeInterp_apply_of_mem_Icc {a b : ℝ} (hab : a < b) {M : ℕ} (hM : 1 ≤ M)
    (f : Fin (M + 1) → C(ℝ, ℝ)) {j : ℕ} (hj : j < M)
    {t : Icc a b} (ht : t.1 ∈ Icc (timeGridPt a b M j) (timeGridPt a b M (j + 1))) (x : ℝ) :
    let h := (b - a) / (M : ℝ)
    let θ := (t.1 - timeGridPt a b M j) / h
    piecewiseTimeInterp a b M f t x =
      (1 - θ) * f ⟨j, by omega⟩ x + θ * f ⟨j + 1, by omega⟩ x := by
  rw [piecewiseTimeInterp_eq_of_mem_Icc hab hM f hj ht]
  simp [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- Positive-time extension of `piecewiseTimeInterp` to `Ioc 0 b`, constant on `(0, a]`. -/
noncomputable def piecewiseTimeInterpPos {a b : ℝ} (_ha : 0 < a) (hab : a < b)
    (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ)) : C(Ioc (0 : ℝ) b, C(ℝ, ℝ)) :=
  (piecewiseTimeInterp a b M f).comp
    ⟨fun t : Ioc (0 : ℝ) b ↦ ⟨max a t.1, le_max_left _ _, max_le hab.le t.2.2⟩,
      Continuous.subtype_mk (continuous_const.max continuous_subtype_val) _⟩

/-- Definitional formula for `piecewiseTimeInterpPos`. -/
@[simp] lemma piecewiseTimeInterpPos_def {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ)) :
    piecewiseTimeInterpPos ha hab M f =
      (piecewiseTimeInterp a b M f).comp
        ⟨fun t : Ioc (0 : ℝ) b ↦ ⟨max a t.1, le_max_left _ _, max_le hab.le t.2.2⟩,
          Continuous.subtype_mk (continuous_const.max continuous_subtype_val) _⟩ := rfl

/-- Evaluation of `piecewiseTimeInterpPos` agrees with `piecewiseTimeInterp` for `a ≤ t.1`. -/
lemma piecewiseTimeInterpPos_apply_of_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (M : ℕ) (f : Fin (M + 1) → C(ℝ, ℝ)) {t : Ioc (0 : ℝ) b} (ht : a ≤ t.1) :
    piecewiseTimeInterpPos ha hab M f t =
      piecewiseTimeInterp a b M f ⟨t.1, ht, t.2.2⟩ := by
  change piecewiseTimeInterp a b M f ⟨max a t.1, _⟩ = _
  congr 1; ext; exact max_eq_right ht

end PiecewiseTimeInterpolation

section SpatialLinearBounds

/-- Pointwise bound `|spatialLinearInterp N u x| ≤ max |u ⌊N x⌋| |u (⌊N x⌋ + 1)|`. -/
lemma abs_spatialLinearInterp_le_max {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ) (x : ℝ) :
    |spatialLinearInterp N u x| ≤ max |u ⌊(N : ℝ) * x⌋| |u (⌊(N : ℝ) * x⌋ + 1)| := by
  have hN0 : N ≠ 0 := by omega
  have h0 : 0 ≤ Int.fract ((N : ℝ) * x) := Int.fract_nonneg _
  have h1 : 0 ≤ 1 - Int.fract ((N : ℝ) * x) := sub_nonneg.mpr (Int.fract_lt_one _).le
  rw [spatialLinearInterp_apply_of_ne_zero hN0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h0]
  have hl := le_max_left |u ⌊(N : ℝ) * x⌋| |u (⌊(N : ℝ) * x⌋ + 1)|
  have hr := le_max_right |u ⌊(N : ℝ) * x⌋| |u (⌊(N : ℝ) * x⌋ + 1)|
  nlinarith

/-- Spatial increment bound on `spatialLinearInterp N u` for `x₁ ≤ x₂` across the three cell
overlap cases `m₁ = m₂`, `m₂ = m₁ + 1`, and `m₁ + 2 ≤ m₂`. -/
lemma abs_spatialLinearInterp_sub_cases {N : ℕ} (hN : 1 ≤ N) (u : ℤ → ℝ)
    {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    let m₁ := ⌊(N : ℝ) * x₁⌋
    let m₂ := ⌊(N : ℝ) * x₂⌋
    (m₂ = m₁ →
      (N : ℝ) * (x₂ - x₁) ≤ 1 ∧
      |spatialLinearInterp N u x₂ - spatialLinearInterp N u x₁| ≤
        ((N : ℝ) * (x₂ - x₁)) * |u (m₁ + 1) - u m₁|) ∧
    (m₂ = m₁ + 1 →
      (N : ℝ) * (x₂ - x₁) ≤ 2 ∧
      |spatialLinearInterp N u x₂ - spatialLinearInterp N u x₁| ≤
        ((N : ℝ) * (x₂ - x₁)) * (|u (m₁ + 2) - u (m₁ + 1)| + |u (m₁ + 1) - u m₁|)) ∧
    (m₁ + 2 ≤ m₂ →
      (N : ℝ)⁻¹ < x₂ - x₁ ∧
      |spatialLinearInterp N u x₂ - spatialLinearInterp N u x₁| ≤
        max (max |u m₂ - u m₁| |u m₂ - u (m₁ + 1)|)
          (max |u (m₂ + 1) - u m₁| |u (m₂ + 1) - u (m₁ + 1)|)) := by
  intro m₁ m₂
  have hN0 : N ≠ 0 := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdx_nn : 0 ≤ (N : ℝ) * (x₂ - x₁) := mul_nonneg hN_pos.le (sub_nonneg.mpr hx)
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hlt1 : (N : ℝ) * x₂ < (m₁ : ℝ) + 1 := by rw [← hm]; exact Int.lt_floor_add_one _
    have hm1_le : (m₁ : ℝ) ≤ (N : ℝ) * x₁ := Int.floor_le _
    refine ⟨by linarith, ?_⟩
    rw [spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
    have hm' : ⌊(N : ℝ) * x₂⌋ = m₁ := hm
    have hfl1 : ⌊(N : ℝ) * x₁⌋ = m₁ := rfl
    rw [hm', hfl1]
    have hf : Int.fract ((N : ℝ) * x₂) - Int.fract ((N : ℝ) * x₁) =
        (N : ℝ) * (x₂ - x₁) := by
      simp only [Int.fract, hm', hfl1]; ring
    have heq : (1 - Int.fract ((N : ℝ) * x₂)) * u m₁ +
          Int.fract ((N : ℝ) * x₂) * u (m₁ + 1) -
        ((1 - Int.fract ((N : ℝ) * x₁)) * u m₁ +
          Int.fract ((N : ℝ) * x₁) * u (m₁ + 1)) =
        ((N : ℝ) * (x₂ - x₁)) * (u (m₁ + 1) - u m₁) := by
      rw [← hf]; ring
    rw [heq, abs_mul, abs_of_nonneg hdx_nn]
  · have hm1_le : (m₁ : ℝ) ≤ (N : ℝ) * x₁ := Int.floor_le _
    have hx1_lt : (N : ℝ) * x₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm2_le : ((m₁ + 1 : ℤ) : ℝ) ≤ (N : ℝ) * x₂ := by
      rw [← hm]; exact Int.floor_le _
    have hx2_lt : (N : ℝ) * x₂ < ((m₁ + 1 : ℤ) : ℝ) + 1 := by
      rw [← hm]; exact Int.lt_floor_add_one _
    push_cast at hm2_le hx2_lt
    refine ⟨by linarith, ?_⟩
    rw [spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
    have hm' : ⌊(N : ℝ) * x₂⌋ = m₁ + 1 := hm
    have hfl1 : ⌊(N : ℝ) * x₁⌋ = m₁ := rfl
    rw [hm', hfl1, show m₁ + 1 + 1 = m₁ + 2 by ring]
    let α₁ := Int.fract ((N : ℝ) * x₁)
    let α₂ := Int.fract ((N : ℝ) * x₂)
    have hα2_nn : 0 ≤ α₂ := Int.fract_nonneg _
    have hα1_le : 0 ≤ 1 - α₁ := sub_nonneg.mpr (Int.fract_lt_one _).le
    have hα2_bd : α₂ ≤ (N : ℝ) * (x₂ - x₁) := by
      dsimp only [α₂, Int.fract]; rw [hm']; push_cast; linarith
    have hα1_bd : 1 - α₁ ≤ (N : ℝ) * (x₂ - x₁) := by
      dsimp only [α₁, Int.fract]; rw [hfl1]; linarith
    have heq : (1 - α₂) * u (m₁ + 1) + α₂ * u (m₁ + 2) -
        ((1 - α₁) * u m₁ + α₁ * u (m₁ + 1)) =
        α₂ * (u (m₁ + 2) - u (m₁ + 1)) + (1 - α₁) * (u (m₁ + 1) - u m₁) := by ring
    change |(1 - α₂) * u (m₁ + 1) + α₂ * u (m₁ + 2) -
      ((1 - α₁) * u m₁ + α₁ * u (m₁ + 1))| ≤ _
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hα2_nn, abs_of_nonneg hα1_le]
    nlinarith [abs_nonneg (u (m₁ + 2) - u (m₁ + 1)), abs_nonneg (u (m₁ + 1) - u m₁)]
  · have hx1_lt : (N : ℝ) * x₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
    have hm2_le : (m₂ : ℝ) ≤ (N : ℝ) * x₂ := Int.floor_le _
    have hm_diff : ((m₁ : ℝ) + 2) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    have hNdx_gt : 1 < (N : ℝ) * (x₂ - x₁) := by linarith
    have hdx_gt : (N : ℝ)⁻¹ < x₂ - x₁ := by
      rw [inv_eq_one_div, div_lt_iff₀' hN_pos]; exact hNdx_gt
    refine ⟨hdx_gt, ?_⟩
    rw [spatialLinearInterp_apply_of_ne_zero hN0, spatialLinearInterp_apply_of_ne_zero hN0]
    let α₁ := Int.fract ((N : ℝ) * x₁)
    let α₂ := Int.fract ((N : ℝ) * x₂)
    have hα1_nn : 0 ≤ α₁ := Int.fract_nonneg _
    have h1α1_nn : 0 ≤ 1 - α₁ := sub_nonneg.mpr (Int.fract_lt_one _).le
    have hα2_nn : 0 ≤ α₂ := Int.fract_nonneg _
    have h1α2_nn : 0 ≤ 1 - α₂ := sub_nonneg.mpr (Int.fract_lt_one _).le
    set M := max (max |u m₂ - u m₁| |u m₂ - u (m₁ + 1)|)
      (max |u (m₂ + 1) - u m₁| |u (m₂ + 1) - u (m₁ + 1)|)
    have hM1 : |u m₂ - u m₁| ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hM2 : |u m₂ - u (m₁ + 1)| ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hM3 : |u (m₂ + 1) - u m₁| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    have hM4 : |u (m₂ + 1) - u (m₁ + 1)| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    have heq : (1 - α₂) * u m₂ + α₂ * u (m₂ + 1) -
          ((1 - α₁) * u m₁ + α₁ * u (m₁ + 1)) =
        (1 - α₂) * ((1 - α₁) * (u m₂ - u m₁) + α₁ * (u m₂ - u (m₁ + 1))) +
        α₂ * ((1 - α₁) * (u (m₂ + 1) - u m₁) +
          α₁ * (u (m₂ + 1) - u (m₁ + 1))) := by ring
    change |(1 - α₂) * u m₂ + α₂ * u (m₂ + 1) -
        ((1 - α₁) * u m₁ + α₁ * u (m₁ + 1))| ≤ M
    rw [heq]
    have htri1 : |(1 - α₁) * (u m₂ - u m₁) + α₁ * (u m₂ - u (m₁ + 1))| ≤ M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1α1_nn, abs_of_nonneg hα1_nn]
      nlinarith
    have htri2 :
        |(1 - α₁) * (u (m₂ + 1) - u m₁) + α₁ * (u (m₂ + 1) - u (m₁ + 1))| ≤ M := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1α1_nn, abs_of_nonneg hα1_nn]
      nlinarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1α2_nn, abs_of_nonneg hα2_nn]
    nlinarith

private lemma aemeasurable_spatialLinearInterp_eval {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} {U : ℤ → Ω → ℝ}
    (hU : ∀ x : ℤ, AEMeasurable (U x) μ) (x : ℝ) :
    AEMeasurable (fun om ↦ spatialLinearInterp N (U · om) x) μ := by
  by_cases hN : N = 0
  · subst hN; simp [aemeasurable_const]
  · simp_rw [spatialLinearInterp_apply_of_ne_zero hN]
    exact ((hU _).const_mul _).add ((hU _).const_mul _)

/-- Uniform `L^{32}` moment bound on `spatialLinearInterp N (U · om) x` for `x ∈ [-K, K]`. -/
lemma integral_spatialLinearInterp_rpow32_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {U : ℤ → Ω → ℝ}
    (hU_m : ∀ x : ℤ, AEMeasurable (U x) μ)
    {C_32 κ K : ℝ} (hC32 : 0 ≤ C_32) (hκ : 0 ≤ κ) (_hK : 0 ≤ K)
    (h_int : ∀ x : ℤ, Integrable (fun om ↦ |U x om| ^ 32) μ)
    (h_bd : ∀ x : ℤ,
      ∫ om, |U x om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ)))
    {x : ℝ} (hx : |x| ≤ K) :
    Integrable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ 32) μ ∧
    ∫ om, |spatialLinearInterp N (U · om) x| ^ 32 ∂μ ≤
      2 * C_32 * Real.exp (32 * κ * (K + 1)) := by
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  let m : ℤ := ⌊(N : ℝ) * x⌋
  have hm_bd : ∀ y ∈ ({m, m + 1} : Finset ℤ), |(y : ℝ)| / (N : ℝ) ≤ K + 1 :=
    fun y hy ↦ by
    have hNx : |(N : ℝ) * x| ≤ (N : ℝ) * K := by
      rw [abs_mul, abs_of_nonneg hN_pos.le]; exact mul_le_mul_of_nonneg_left hx hN_pos.le
    have hmy : |(y : ℝ)| ≤ |(N : ℝ) * x| + 1 := by
      rcases Finset.mem_insert.mp hy with rfl | hy1
      · exact abs_le.mpr
          ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * x), neg_abs_le ((N : ℝ) * x)],
            by linarith [Int.floor_le ((N : ℝ) * x), le_abs_self ((N : ℝ) * x)]⟩
      · rw [Finset.mem_singleton] at hy1; subst hy1
        push_cast
        exact abs_le.mpr
          ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * x), neg_abs_le ((N : ℝ) * x)],
            by linarith [Int.floor_le ((N : ℝ) * x), le_abs_self ((N : ℝ) * x)]⟩
    rw [div_le_iff₀ hN_pos]; linarith
  have hpt : ∀ om, |spatialLinearInterp N (U · om) x| ^ 32 ≤
      |U m om| ^ 32 + |U (m + 1) om| ^ 32 := fun om ↦ by
    have hmax := abs_spatialLinearInterp_le_max hN (U · om) x
    change _ ≤ max |U m om| |U (m + 1) om| at hmax
    have hp := pow_le_pow_left₀ (abs_nonneg _) hmax 32
    rcases le_total |U m om| |U (m + 1) om| with hle | hle
    · rw [max_eq_right hle] at hp; exact hp.trans (le_add_of_nonneg_left (by positivity))
    · rw [max_eq_left hle] at hp; exact hp.trans (le_add_of_nonneg_right (by positivity))
  have hmeas : AEStronglyMeasurable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ 32) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_spatialLinearInterp_eval hU_m x)).pow_const 32).aestronglyMeasurable
  have hint_sum : Integrable (fun om ↦ |U m om| ^ 32 + |U (m + 1) om| ^ 32) μ :=
    (h_int m).add (h_int (m + 1))
  have hint : Integrable (fun om ↦ |spatialLinearInterp N (U · om) x| ^ 32) μ :=
    hint_sum.mono' hmeas (.of_forall fun om ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hpt om)
  refine ⟨hint, (integral_mono hint hint_sum hpt).trans ?_⟩
  rw [integral_add (h_int m) (h_int (m + 1))]
  have hbd_m : ∫ om, |U m om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * (K + 1)) := by
    refine (h_bd m).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC32)
    have h1 := hm_bd m (by simp)
    rw [show 32 * κ * |(m : ℝ)| / (N : ℝ) = 32 * κ * (|(m : ℝ)| / (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbd_mp1 : ∫ om, |U (m + 1) om| ^ 32 ∂μ ≤ C_32 * Real.exp (32 * κ * (K + 1)) := by
    refine (h_bd (m + 1)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC32)
    have h1 := hm_bd (m + 1) (by simp)
    rw [show 32 * κ * |((m + 1 : ℤ) : ℝ)| / (N : ℝ) =
      32 * κ * (|((m + 1 : ℤ) : ℝ)| / (N : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Uniform-in-`N` `L^{32}` spatial increment bound for `spatialLinearInterp`,
`∫ |I_N(U)(x₂) - I_N(U)(x₁)|^{32} ≤ C |x₂ - x₁|^8` for `x₁, x₂ ∈ [-K, K]`. -/
lemma integral_spatialLinearInterp_space_rpow32_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {U : ℤ → Ω → ℝ}
    (hU_m : ∀ x : ℤ, AEMeasurable (U x) μ)
    {A_sp κ K : ℝ} (hAsp : 0 ≤ A_sp) (hκ : 0 ≤ κ) (_hK : 0 ≤ K)
    (h_int : ∀ x x' : ℤ, Integrable (fun om ↦ |U x' om - U x om| ^ 32) μ)
    (h_bd : ∀ x x' : ℤ, ∫ om, |U x' om - U x om| ^ 32 ∂μ ≤
      A_sp * (|(x' : ℝ) - (x : ℝ)| / (N : ℝ)) ^ 8 *
        (Real.exp (32 * κ * |(x' : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(x : ℝ)| / (N : ℝ))))
    {x₁ x₂ : ℝ} (hx₁ : |x₁| ≤ K) (hx₂ : |x₂| ≤ K) :
    Integrable (fun om ↦
      |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32) μ ∧
    ∫ om,
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32 ∂μ ≤
      2 ^ 60 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
  · have h := this hx₂ hx₁ (le_of_not_ge hle)
    rw [abs_sub_comm x₁ x₂] at h
    simpa only [abs_sub_comm (spatialLinearInterp N _ x₁) (spatialLinearInterp N _ x₂)] using h
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN_ge1
  have hExp_node : ∀ z : ℝ, |z| ≤ K →
      ∀ y ∈ ({⌊(N : ℝ) * z⌋, ⌊(N : ℝ) * z⌋ + 1} : Finset ℤ),
        Real.exp (32 * κ * |(y : ℝ)| / (N : ℝ)) ≤ Real.exp (32 * κ * (K + 2)) :=
    fun z hz y hy ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hNz : |(N : ℝ) * z| ≤ (N : ℝ) * K := by
        rw [abs_mul, abs_of_nonneg hN_pos.le]; exact mul_le_mul_of_nonneg_left hz hN_pos.le
      have hy_le : |(y : ℝ)| ≤ (N : ℝ) * (K + 2) := by
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · have : |(⌊(N : ℝ) * z⌋ : ℝ)| ≤ |(N : ℝ) * z| + 1 := abs_le.mpr
            ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * z), neg_abs_le ((N : ℝ) * z)],
              by linarith [Int.floor_le ((N : ℝ) * z), le_abs_self ((N : ℝ) * z)]⟩
          linarith
        · rw [Finset.mem_singleton] at hy1; subst hy1
          push_cast
          have : |(⌊(N : ℝ) * z⌋ : ℝ) + 1| ≤ |(N : ℝ) * z| + 2 := abs_le.mpr
            ⟨by linarith [Int.sub_one_lt_floor ((N : ℝ) * z), neg_abs_le ((N : ℝ) * z)],
              by linarith [Int.floor_le ((N : ℝ) * z), le_abs_self ((N : ℝ) * z)]⟩
          linarith
      rw [show 32 * κ * |(y : ℝ)| / (N : ℝ) = 32 * κ * (|(y : ℝ)| / (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hN_pos).mpr (by linarith)) (by positivity)
  have hmeas : AEStronglyMeasurable (fun om ↦
      |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32) μ :=
    ((continuous_abs.measurable.comp_aemeasurable
      ((aemeasurable_spatialLinearInterp_eval hU_m x₂).sub
        (aemeasurable_spatialLinearInterp_eval hU_m x₁))).pow_const 32).aestronglyMeasurable
  set m₁ := ⌊(N : ℝ) * x₁⌋
  set m₂ := ⌊(N : ℝ) * x₂⌋
  have hm_mono : m₁ ≤ m₂ := Int.floor_mono (mul_le_mul_of_nonneg_left hle hN_pos.le)
  have hm1_e1 := hExp_node x₁ hx₁ m₁ (by simp [m₁])
  have hm1_e2 := hExp_node x₁ hx₁ (m₁ + 1) (by simp [m₁])
  have hm2_e1 := hExp_node x₂ hx₂ m₂ (by simp [m₂])
  have hm2_e2 := hExp_node x₂ hx₂ (m₂ + 1) (by simp [m₂])
  have hcases := fun om ↦ abs_spatialLinearInterp_sub_cases hN (U · om) hle
  have hcases0 := abs_spatialLinearInterp_sub_cases hN (fun _ ↦ 0) hle
  by_cases hm_eq : m₂ = m₁
  · have hdx_le1 : (N : ℝ) * (x₂ - x₁) ≤ 1 := (hcases0.1 hm_eq).1
    have hpt : ∀ om,
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32 ≤
          ((N : ℝ) * (x₂ - x₁)) ^ 32 * |U (m₁ + 1) om - U m₁ om| ^ 32 := fun om ↦ by
      have h1 := ((hcases om).1 hm_eq).2
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 32).trans_eq (mul_pow _ _ _)
    have hrhs_int : Integrable (fun om ↦
        ((N : ℝ) * (x₂ - x₁)) ^ 32 * |U (m₁ + 1) om - U m₁ om| ^ 32) μ :=
      (h_int m₁ (m₁ + 1)).const_mul _
    have hint : Integrable (fun om ↦
        |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32) μ :=
      hrhs_int.mono' hmeas (.of_forall fun om ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt om)
    refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
    rw [integral_const_mul]
    have hbd1 : ∫ om, |U (m₁ + 1) om - U m₁ om| ^ 32 ∂μ ≤
        2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by
      refine (h_bd m₁ (m₁ + 1)).trans ?_
      have hdiff1 : |((m₁ + 1 : ℤ) : ℝ) - (m₁ : ℝ)| = 1 := by push_cast; simp
      rw [hdiff1, one_div]
      have : Real.exp (32 * κ * |((m₁ + 1 : ℤ) : ℝ)| / (N : ℝ)) +
          Real.exp (32 * κ * |(m₁ : ℝ)| / (N : ℝ)) ≤ 2 * Real.exp (32 * κ * (K + 2)) := by
        linarith
      calc A_sp * ((N : ℝ)⁻¹) ^ 8 * (Real.exp _ + Real.exp _)
          ≤ A_sp * ((N : ℝ)⁻¹) ^ 8 * (2 * Real.exp (32 * κ * (K + 2))) := by gcongr
        _ = 2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by ring
    have hpow32_8 : ((N : ℝ) * (x₂ - x₁)) ^ 32 ≤ ((N : ℝ) * (x₂ - x₁)) ^ 8 :=
      pow_le_pow_of_le_one (mul_nonneg hN_pos.le (sub_nonneg.mpr hle)) hdx_le1 (by omega)
    have hcancel : ((N : ℝ) * (x₂ - x₁)) ^ 8 * ((N : ℝ)⁻¹) ^ 8 = |x₂ - x₁| ^ 8 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_pow, inv_pow]
      field_simp [hN_pos.ne']
    calc ((N : ℝ) * (x₂ - x₁)) ^ 32 * ∫ om, |U (m₁ + 1) om - U m₁ om| ^ 32 ∂μ
        ≤ ((N : ℝ) * (x₂ - x₁)) ^ 8 *
            (2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2))) :=
          mul_le_mul hpow32_8 hbd1 (integral_nonneg fun _ ↦ by positivity) (by positivity)
      _ = 2 * A_sp * Real.exp (32 * κ * (K + 2)) *
            (((N : ℝ) * (x₂ - x₁)) ^ 8 * ((N : ℝ)⁻¹) ^ 8) := by ring
      _ = 2 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by rw [hcancel]
      _ ≤ 2 ^ 60 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by
          have hcmp : (2 : ℝ) ≤ 2 ^ 60 := by norm_num
          gcongr
  · by_cases hm_p1 : m₂ = m₁ + 1
    · have hdx_le2 : (N : ℝ) * (x₂ - x₁) ≤ 2 := (hcases0.2.1 hm_p1).1
      have hpt : ∀ om,
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32 ≤
            2 ^ 32 * ((N : ℝ) * (x₂ - x₁)) ^ 32 *
              (|U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 + |U (m₁ + 1) om - U m₁ om| ^ 32) :=
        fun om ↦ by
          have h1 := ((hcases om).2.1 hm_p1).2
          have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 32
          rw [mul_pow] at h2
          have hadd : (|U (m₁ + 2) om - U (m₁ + 1) om| + |U (m₁ + 1) om - U m₁ om|) ^ 32 ≤
              2 ^ 32 * (|U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 +
                |U (m₁ + 1) om - U m₁ om| ^ 32) := by
            have := two_add_pow_le |U (m₁ + 2) om - U (m₁ + 1) om| |U (m₁ + 1) om - U m₁ om|
              (q := 32)
            rw [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _),
              abs_of_nonneg (by positivity)] at this
            exact this
          calc |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32
              ≤ ((N : ℝ) * (x₂ - x₁)) ^ 32 *
                  (|U (m₁ + 2) om - U (m₁ + 1) om| + |U (m₁ + 1) om - U m₁ om|) ^ 32 := h2
            _ ≤ ((N : ℝ) * (x₂ - x₁)) ^ 32 * (2 ^ 32 *
                  (|U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 +
                    |U (m₁ + 1) om - U m₁ om| ^ 32)) :=
                mul_le_mul_of_nonneg_left hadd (by positivity)
            _ = _ := by ring
      have hrhs_int : Integrable (fun om ↦ 2 ^ 32 * ((N : ℝ) * (x₂ - x₁)) ^ 32 *
          (|U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 + |U (m₁ + 1) om - U m₁ om| ^ 32)) μ :=
        ((h_int (m₁ + 1) (m₁ + 2)).add (h_int m₁ (m₁ + 1))).const_mul _
      have hint : Integrable (fun om ↦
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32) μ :=
        hrhs_int.mono' hmeas (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      rw [integral_const_mul, integral_add (h_int (m₁ + 1) (m₁ + 2)) (h_int m₁ (m₁ + 1))]
      have hm2p1_e : Real.exp (32 * κ * |((m₁ + 2 : ℤ) : ℝ)| / (N : ℝ)) ≤
          Real.exp (32 * κ * (K + 2)) := by
        simpa [hm_p1, show m₁ + 1 + 1 = m₁ + 2 by ring] using hm2_e2
      have hbd1 : ∫ om, |U (m₁ + 1) om - U m₁ om| ^ 32 ∂μ ≤
          2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by
        refine (h_bd m₁ (m₁ + 1)).trans ?_
        have hdiff1 : |((m₁ + 1 : ℤ) : ℝ) - (m₁ : ℝ)| = 1 := by push_cast; norm_num
        rw [hdiff1, one_div]
        have : Real.exp (32 * κ * |((m₁ + 1 : ℤ) : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |(m₁ : ℝ)| / (N : ℝ)) ≤
            2 * Real.exp (32 * κ * (K + 2)) := by
          linarith
        calc A_sp * ((N : ℝ)⁻¹) ^ 8 * (Real.exp _ + Real.exp _)
            ≤ A_sp * ((N : ℝ)⁻¹) ^ 8 * (2 * Real.exp (32 * κ * (K + 2))) := by gcongr
          _ = 2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by ring
      have hbd2 : ∫ om, |U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 ∂μ ≤
          2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by
        refine (h_bd (m₁ + 1) (m₁ + 2)).trans ?_
        have hdiff1 :
            |((m₁ + 2 : ℤ) : ℝ) - ((m₁ + 1 : ℤ) : ℝ)| = 1 := by push_cast; norm_num
        rw [hdiff1, one_div]
        have : Real.exp (32 * κ * |((m₁ + 2 : ℤ) : ℝ)| / (N : ℝ)) +
            Real.exp (32 * κ * |((m₁ + 1 : ℤ) : ℝ)| / (N : ℝ)) ≤
            2 * Real.exp (32 * κ * (K + 2)) := by linarith
        calc A_sp * ((N : ℝ)⁻¹) ^ 8 * (Real.exp _ + Real.exp _)
            ≤ A_sp * ((N : ℝ)⁻¹) ^ 8 * (2 * Real.exp (32 * κ * (K + 2))) := by gcongr
          _ = 2 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2)) := by ring
      have hpow_le :
          ((N : ℝ) * (x₂ - x₁)) ^ 32 ≤ 2 ^ 24 * ((N : ℝ) * (x₂ - x₁)) ^ 8 := by
        have h1 : ((N : ℝ) * (x₂ - x₁)) ^ 24 ≤ 2 ^ 24 :=
          pow_le_pow_left₀ (mul_nonneg hN_pos.le (sub_nonneg.mpr hle)) hdx_le2 24
        calc ((N : ℝ) * (x₂ - x₁)) ^ 32
            = ((N : ℝ) * (x₂ - x₁)) ^ 24 * ((N : ℝ) * (x₂ - x₁)) ^ 8 := by ring
          _ ≤ 2 ^ 24 * ((N : ℝ) * (x₂ - x₁)) ^ 8 := by gcongr
      have hcancel :
          ((N : ℝ) * (x₂ - x₁)) ^ 8 * ((N : ℝ)⁻¹) ^ 8 = |x₂ - x₁| ^ 8 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle), mul_pow, inv_pow]
        field_simp [hN_pos.ne']
      calc 2 ^ 32 * ((N : ℝ) * (x₂ - x₁)) ^ 32 *
            (∫ om, |U (m₁ + 2) om - U (m₁ + 1) om| ^ 32 ∂μ +
              ∫ om, |U (m₁ + 1) om - U m₁ om| ^ 32 ∂μ)
          ≤ 2 ^ 32 * (2 ^ 24 * ((N : ℝ) * (x₂ - x₁)) ^ 8) *
              (4 * A_sp * ((N : ℝ)⁻¹) ^ 8 * Real.exp (32 * κ * (K + 2))) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (by linarith) (add_nonneg (integral_nonneg fun _ ↦ by positivity)
                (integral_nonneg fun _ ↦ by positivity)) (by positivity)
        _ = 2 ^ 58 * A_sp * Real.exp (32 * κ * (K + 2)) *
              (((N : ℝ) * (x₂ - x₁)) ^ 8 * ((N : ℝ)⁻¹) ^ 8) := by ring
        _ = 2 ^ 58 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by rw [hcancel]
        _ ≤ 2 ^ 60 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by
            have hcmp : (2 : ℝ) ^ 58 ≤ 2 ^ 60 := by norm_num
            gcongr
    · have hm_ge : m₁ + 2 ≤ m₂ := by omega
      have hdx_gt : (N : ℝ)⁻¹ < x₂ - x₁ := (hcases0.2.2 hm_ge).1
      have hpair_bd : ∀ a b : ℤ, a ∈ ({m₂, m₂ + 1} : Finset ℤ) →
          b ∈ ({m₁, m₁ + 1} : Finset ℤ) →
          |(a : ℝ) - (b : ℝ)| / (N : ℝ) ≤ 3 * (x₂ - x₁) := fun a b ha hb ↦ by
        have ha_le : (a : ℝ) ≤ (m₂ : ℝ) + 1 := by
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · linarith
          · rw [Finset.mem_singleton] at ha1; subst ha1; push_cast; linarith
        have hb_ge : (m₁ : ℝ) ≤ (b : ℝ) := by
          rcases Finset.mem_insert.mp hb with rfl | hb1
          · linarith
          · rw [Finset.mem_singleton] at hb1; subst hb1; push_cast; linarith
        have ha_ge : (m₂ : ℝ) ≤ (a : ℝ) := by
          rcases Finset.mem_insert.mp ha with rfl | ha1
          · linarith
          · rw [Finset.mem_singleton] at ha1; subst ha1; push_cast; linarith
        have hb_le : (b : ℝ) ≤ (m₁ : ℝ) + 1 := by
          rcases Finset.mem_insert.mp hb with rfl | hb1
          · linarith
          · rw [Finset.mem_singleton] at hb1; subst hb1; push_cast; linarith
        have hab_nn : 0 ≤ (a : ℝ) - (b : ℝ) := by
          have : ((m₁ + 2 : ℤ) : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm_ge
          push_cast at this; linarith
        rw [abs_of_nonneg hab_nn, div_le_iff₀ hN_pos]
        have hx1_lt : (N : ℝ) * x₁ < (m₁ : ℝ) + 1 := Int.lt_floor_add_one _
        have hm2_le : (m₂ : ℝ) ≤ (N : ℝ) * x₂ := Int.floor_le _
        have hx2_lt : (N : ℝ) * x₂ < (m₂ : ℝ) + 1 := Int.lt_floor_add_one _
        have hm1_le : (m₁ : ℝ) ≤ (N : ℝ) * x₁ := Int.floor_le _
        have h1ltN : 1 ≤ (N : ℝ) * (x₂ - x₁) := by
          nlinarith [mul_inv_cancel₀ hN_pos.ne',
            mul_lt_mul_of_pos_left hdx_gt hN_pos]
        linarith
      have hterm_bd : ∀ a b : ℤ, a ∈ ({m₂, m₂ + 1} : Finset ℤ) →
          b ∈ ({m₁, m₁ + 1} : Finset ℤ) →
          ∫ om, |U a om - U b om| ^ 32 ∂μ ≤
            2 * 3 ^ 8 * A_sp * Real.exp (32 * κ * (K + 2)) *
              |x₂ - x₁| ^ 8 := fun a b ha hb ↦ by
        refine (h_bd b a).trans ?_
        have he1 : Real.exp (32 * κ * |(a : ℝ)| / (N : ℝ)) ≤ Real.exp (32 * κ * (K + 2)) :=
          hExp_node x₂ hx₂ a ha
        have he2 : Real.exp (32 * κ * |(b : ℝ)| / (N : ℝ)) ≤ Real.exp (32 * κ * (K + 2)) :=
          hExp_node x₁ hx₁ b hb
        have hd : (|(a : ℝ) - (b : ℝ)| / (N : ℝ)) ^ 8 ≤ (3 * |x₂ - x₁|) ^ 8 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 8
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hpair_bd a b ha hb
        calc A_sp * (|(a : ℝ) - (b : ℝ)| / (N : ℝ)) ^ 8 *
              (Real.exp (32 * κ * |(a : ℝ)| / (N : ℝ)) +
                Real.exp (32 * κ * |(b : ℝ)| / (N : ℝ)))
            ≤ A_sp * (3 * |x₂ - x₁|) ^ 8 * (2 * Real.exp (32 * κ * (K + 2))) := by
                gcongr; linarith
          _ = 2 * 3 ^ 8 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by ring
      have hpt : ∀ om,
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32 ≤
            (|U m₂ om - U m₁ om| ^ 32 + |U m₂ om - U (m₁ + 1) om| ^ 32) +
            (|U (m₂ + 1) om - U m₁ om| ^ 32 + |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32) :=
        fun om ↦ by
          have h1 := ((hcases om).2.2 hm_ge).2
          have hp := pow_le_pow_left₀ (abs_nonneg _) h1 32
          have hmax4 : ∀ p q r s : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ r → 0 ≤ s →
              (max (max p q) (max r s)) ^ 32 ≤ (p ^ 32 + q ^ 32) + (r ^ 32 + s ^ 32) :=
            fun p q r s hp0 hq0 hr0 hs0 ↦ by
              rcases le_total (max p q) (max r s) with h | h
              · rw [max_eq_right h]
                rcases le_total r s with hrs | hrs
                · rw [max_eq_right hrs]
                  linarith [pow_nonneg hp0 32, pow_nonneg hq0 32, pow_nonneg hr0 32]
                · rw [max_eq_left hrs]
                  linarith [pow_nonneg hp0 32, pow_nonneg hq0 32, pow_nonneg hs0 32]
              · rw [max_eq_left h]
                rcases le_total p q with hpq | hpq
                · rw [max_eq_right hpq]
                  linarith [pow_nonneg hp0 32, pow_nonneg hr0 32, pow_nonneg hs0 32]
                · rw [max_eq_left hpq]
                  linarith [pow_nonneg hq0 32, pow_nonneg hr0 32, pow_nonneg hs0 32]
          exact hp.trans (hmax4 _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
      have hrhs_int : Integrable (fun om ↦
          (|U m₂ om - U m₁ om| ^ 32 + |U m₂ om - U (m₁ + 1) om| ^ 32) +
          (|U (m₂ + 1) om - U m₁ om| ^ 32 + |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32)) μ :=
        ((h_int m₁ m₂).add (h_int (m₁ + 1) m₂)).add
          ((h_int m₁ (m₂ + 1)).add (h_int (m₁ + 1) (m₂ + 1)))
      have hint : Integrable (fun om ↦
          |spatialLinearInterp N (U · om) x₂ - spatialLinearInterp N (U · om) x₁| ^ 32) μ :=
        hrhs_int.mono' hmeas (.of_forall fun om ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt om)
      refine ⟨hint, (integral_mono hint hrhs_int hpt).trans ?_⟩
      have hsum_eq :
          ∫ om, ((|U m₂ om - U m₁ om| ^ 32 + |U m₂ om - U (m₁ + 1) om| ^ 32) +
            (|U (m₂ + 1) om - U m₁ om| ^ 32 + |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32)) ∂μ =
          (∫ om, |U m₂ om - U m₁ om| ^ 32 ∂μ +
            ∫ om, |U m₂ om - U (m₁ + 1) om| ^ 32 ∂μ) +
          (∫ om, |U (m₂ + 1) om - U m₁ om| ^ 32 ∂μ +
            ∫ om, |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32 ∂μ) := by
        rw [integral_add
          (f := fun om ↦ |U m₂ om - U m₁ om| ^ 32 + |U m₂ om - U (m₁ + 1) om| ^ 32)
          (g := fun om ↦
            |U (m₂ + 1) om - U m₁ om| ^ 32 + |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32)
          ((h_int m₁ m₂).add (h_int (m₁ + 1) m₂))
          ((h_int m₁ (m₂ + 1)).add (h_int (m₁ + 1) (m₂ + 1))),
          integral_add (f := fun om ↦ |U m₂ om - U m₁ om| ^ 32)
            (g := fun om ↦ |U m₂ om - U (m₁ + 1) om| ^ 32)
            (h_int m₁ m₂) (h_int (m₁ + 1) m₂),
          integral_add (f := fun om ↦ |U (m₂ + 1) om - U m₁ om| ^ 32)
            (g := fun om ↦ |U (m₂ + 1) om - U (m₁ + 1) om| ^ 32)
            (h_int m₁ (m₂ + 1)) (h_int (m₁ + 1) (m₂ + 1))]
      rw [hsum_eq]
      have h1 := hterm_bd m₂ m₁ (by simp) (by simp)
      have h2 := hterm_bd m₂ (m₁ + 1) (by simp) (by simp)
      have h3 := hterm_bd (m₂ + 1) m₁ (by simp) (by simp)
      have h4 := hterm_bd (m₂ + 1) (m₁ + 1) (by simp) (by simp)
      calc _ ≤ 4 * (2 * 3 ^ 8 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8) := by
            linarith
        _ ≤ 2 ^ 60 * A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by
            have hcmp : 4 * (2 * 3 ^ 8 : ℝ) ≤ 2 ^ 60 := by norm_num
            have hexp_nn :
                0 ≤ A_sp * Real.exp (32 * κ * (K + 2)) * |x₂ - x₁| ^ 8 := by positivity
            nlinarith

end SpatialLinearBounds

end ProbabilityTheory.MicroscopicLimit
