module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.GrowthRate
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ordered Topological Abelian Group Attached to a Growth Rate

Given a growth rate `hh : IsGrowthRate a₀ h` on `openRay a₀`, conjugation along the logarithmic
order-preserving homeomorphism `t ↦ Real.log (h t)` equips `(a₀, ∞)` with the structure of a
linearly ordered topological abelian group $(J, *)$ isomorphic to `Multiplicative ℝ`.

## Main declarations

- `PaperLib.Dynamics.growthOne`, `PaperLib.Dynamics.growthMul`, `PaperLib.Dynamics.growthInv`,
  `PaperLib.Dynamics.growthDiv`, `PaperLib.Dynamics.growthZPow`, `PaperLib.Dynamics.growthAbs`,
  `PaperLib.Dynamics.growthDist`: real-valued group, power, absolute value, and distance operations
  on `openRay a₀`, with `_def`, membership, evaluation (`apply_growth*`, `log_growth*`), group,
  order, triangle-inequality, and interval-partition (`PaperLib.Dynamics.growthZPow_partition`)
  APIs.
- `PaperLib.Dynamics.GrowthGroup`: bundled `@[ext]` structure for `{t : ℝ // t ∈ openRay a₀}`
  equipped with `CommGroup`, `LinearOrder`, `IsOrderedMonoid`, `TopologicalSpace`, `OrderTopology`,
  `IsTopologicalGroup`, `GrowthGroup.logMulEquiv`, `GrowthGroup.orderIso`,
  `GrowthGroup.orderMonoidIso`, `GrowthGroup.logOrderIso`, and `GrowthGroup.logHomeomorph`.
- `PaperLib.Dynamics.IsGrowthRate.of_homeomorph_strictMono`,
  `PaperLib.Dynamics.isGrowthRate_iff_exists_homeomorph`: characterization of growth rates as
  strictly increasing homeomorphisms `openRay a₀ ≃ₜ Set.Ioi (0 : ℝ)`.
- `PaperLib.Dynamics.IsDiffGrowthRate`, `PaperLib.Dynamics.IsDiffGrowthRate.deriv_pos`,
  `PaperLib.Dynamics.IsDiffGrowthRate.hasDerivAt_invExp`,
  `PaperLib.Dynamics.IsDiffGrowthRate.hasDerivAt_growthMul_const`: differentiable growth rates with
  nonvanishing derivative on `openRay a₀`, and differentiability of left-translation $u \mapsto u *
  T$ via `HasDerivAt.of_local_left_inverse`.
- Positive and negative witnesses for `PaperLib.Dynamics.isGrowthRate_exp`,
  `PaperLib.Dynamics.isGrowthRate_id_zero`, `PaperLib.Dynamics.isGrowthRate_sq_zero`,
  `PaperLib.Dynamics.isDiffGrowthRate_exp`, `PaperLib.Dynamics.isDiffGrowthRate_id_zero`,
  `PaperLib.Dynamics.isDiffGrowthRate_sq_zero`, and
  `PaperLib.Dynamics.not_isDiffGrowthRate_exp_cube`.
-/

public section

namespace PaperLib.Dynamics

/-! ### Real-valued group operations attached to a growth rate -/

section Operations

variable {a₀ : WithBot ℝ} {h : ℝ → ℝ}

private lemma real_exp_int_mul (k : ℤ) (x : ℝ) : Real.exp ((k : ℝ) * x) = (Real.exp x) ^ k := by
  cases k with
  | ofNat n => simp [Real.exp_nat_mul]
  | negSucc n => rw [Int.cast_negSucc, neg_mul, Real.exp_neg, zpow_negSucc, ← Real.exp_nat_mul]

/-- Group identity $e_* := h^{-1}(1)$ on `openRay a₀` attached to a growth rate `hh`. -/
noncomputable def growthOne (hh : IsGrowthRate a₀ h) : ℝ := hh.invExp 0

/-- Definitional characterization of `growthOne`. -/
theorem growthOne_def (hh : IsGrowthRate a₀ h) : growthOne hh = hh.invExp 0 := by rfl

/-- Group multiplication $t * s := h^{-1}(h(t) h(s))$ attached to a growth rate `hh`. -/
noncomputable def growthMul (hh : IsGrowthRate a₀ h) (t s : ℝ) : ℝ :=
  hh.invExp (Real.log (h t) + Real.log (h s))

/-- Definitional characterization of `growthMul`. -/
theorem growthMul_def (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthMul hh t s = hh.invExp (Real.log (h t) + Real.log (h s)) := by rfl

/-- Group inversion $t^{*-1} := h^{-1}(1 / h(t))$ attached to a growth rate `hh`. -/
noncomputable def growthInv (hh : IsGrowthRate a₀ h) (t : ℝ) : ℝ := hh.invExp (-Real.log (h t))

/-- Definitional characterization of `growthInv`. -/
theorem growthInv_def (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthInv hh t = hh.invExp (-Real.log (h t)) := by rfl

/-- Group division $t * s^{*-1} := h^{-1}(h(t) / h(s))$ attached to a growth rate `hh`. -/
noncomputable def growthDiv (hh : IsGrowthRate a₀ h) (t s : ℝ) : ℝ :=
  growthMul hh t (growthInv hh s)

/-- Definitional characterization of `growthDiv`. -/
theorem growthDiv_def (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthDiv hh t s = growthMul hh t (growthInv hh s) := by rfl

/-- Exponential inverse formula for `growthDiv`. -/
theorem growthDiv_eq_invExp (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthDiv hh t s = hh.invExp (Real.log (h t) - Real.log (h s)) := by
  rw [growthDiv_def, growthMul_def, growthInv_def, hh.log_apply_invExp, sub_eq_add_neg]

/-- Integer group power $t^{*k} := h^{-1}(h(t)^k)$ attached to a growth rate `hh`. -/
noncomputable def growthZPow (hh : IsGrowthRate a₀ h) (k : ℤ) (t : ℝ) : ℝ :=
  hh.invExp (k * Real.log (h t))

/-- Definitional characterization of `growthZPow`. -/
theorem growthZPow_def (hh : IsGrowthRate a₀ h) (k : ℤ) (t : ℝ) :
    growthZPow hh k t = hh.invExp (k * Real.log (h t)) := by rfl

/-- Group absolute value $|t|_* := \max_*(t, t^{*-1})$ attached to a growth rate `hh`. -/
noncomputable def growthAbs (hh : IsGrowthRate a₀ h) (t : ℝ) : ℝ :=
  if growthOne hh ≤ t then t else growthInv hh t

/-- Definitional characterization of `growthAbs`. -/
theorem growthAbs_def (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthAbs hh t = if growthOne hh ≤ t then t else growthInv hh t := by rfl

/-- Group distance $d(t, s) := |t * s^{*-1}|_*$ attached to a growth rate `hh`. -/
noncomputable def growthDist (hh : IsGrowthRate a₀ h) (t s : ℝ) : ℝ :=
  growthAbs hh (growthDiv hh t s)

/-- Definitional characterization of `growthDist`. -/
theorem growthDist_def (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthDist hh t s = growthAbs hh (growthDiv hh t s) := by rfl

/-- The group identity `growthOne hh` lies in `openRay a₀`. -/
theorem growthOne_mem (hh : IsGrowthRate a₀ h) : growthOne hh ∈ openRay a₀ := hh.invExp_mem 0

/-- Every product `growthMul hh t s` lies in `openRay a₀`. -/
theorem growthMul_mem (hh : IsGrowthRate a₀ h) (t s : ℝ) : growthMul hh t s ∈ openRay a₀ :=
  hh.invExp_mem _

/-- Every inverse `growthInv hh t` lies in `openRay a₀`. -/
theorem growthInv_mem (hh : IsGrowthRate a₀ h) (t : ℝ) : growthInv hh t ∈ openRay a₀ :=
  hh.invExp_mem _

/-- Every quotient `growthDiv hh t s` lies in `openRay a₀`. -/
theorem growthDiv_mem (hh : IsGrowthRate a₀ h) (t s : ℝ) : growthDiv hh t s ∈ openRay a₀ :=
  hh.invExp_mem _

/-- Every integer power `growthZPow hh k t` lies in `openRay a₀`. -/
theorem growthZPow_mem (hh : IsGrowthRate a₀ h) (k : ℤ) (t : ℝ) :
    growthZPow hh k t ∈ openRay a₀ :=
  hh.invExp_mem _

/-- Every group absolute value `growthAbs hh t` lies in `openRay a₀`. -/
theorem growthAbs_mem (hh : IsGrowthRate a₀ h) (t : ℝ) : growthAbs hh t ∈ openRay a₀ := by
  by_cases hle : growthOne hh ≤ t
  · simpa only [growthAbs_def, hle, ↓reduceIte] using mem_openRay_of_le (growthOne_mem hh) hle
  · simpa only [growthAbs_def, hle, ↓reduceIte] using growthInv_mem hh t

/-- Every group distance `growthDist hh t s` lies in `openRay a₀`. -/
theorem growthDist_mem (hh : IsGrowthRate a₀ h) (t s : ℝ) : growthDist hh t s ∈ openRay a₀ :=
  growthAbs_mem hh _

/-- Evaluating `h` at the group identity `growthOne hh` gives `1`. -/
theorem apply_growthOne (hh : IsGrowthRate a₀ h) : h (growthOne hh) = 1 := by
  rw [growthOne_def, hh.apply_invExp, Real.exp_zero]

/-- Evaluating `h` at `growthMul hh t s` gives `h t * h s` for `t, s ∈ openRay a₀`. -/
theorem apply_growthMul (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    h (growthMul hh t s) = h t * h s := by
  rw [growthMul_def, hh.apply_invExp, Real.exp_add,
    Real.exp_log (hh.pos_of_mem ht), Real.exp_log (hh.pos_of_mem hs)]

/-- Evaluating `h` at `growthInv hh t` gives `(h t)⁻¹` for `t ∈ openRay a₀`. -/
theorem apply_growthInv (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    h (growthInv hh t) = (h t)⁻¹ := by
  rw [growthInv_def, hh.apply_invExp, Real.exp_neg, Real.exp_log (hh.pos_of_mem ht)]

/-- Evaluating `h` at `growthDiv hh t s` gives `h t / h s` for `t, s ∈ openRay a₀`. -/
theorem apply_growthDiv (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    h (growthDiv hh t s) = h t / h s := by
  rw [growthDiv_def, apply_growthMul hh ht (growthInv_mem hh s), apply_growthInv hh hs,
    div_eq_mul_inv]

/-- Evaluating `h` at `growthZPow hh k t` gives `(h t) ^ k` for `t ∈ openRay a₀`. -/
theorem apply_growthZPow (hh : IsGrowthRate a₀ h) (k : ℤ) {t : ℝ} (ht : t ∈ openRay a₀) :
    h (growthZPow hh k t) = (h t) ^ k := by
  rw [growthZPow_def, hh.apply_invExp, real_exp_int_mul, Real.exp_log (hh.pos_of_mem ht)]

/-- Comparison of `t ∈ openRay a₀` with `growthOne hh` in terms of `1 ≤ h t`. -/
theorem growthOne_le_iff_one_le (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthOne hh ≤ t ↔ 1 ≤ h t := by
  rw [← hh.le_iff_le (growthOne_mem hh) ht, apply_growthOne hh]

/-- Strict comparison `t < growthOne hh` in terms of `h t < 1`. -/
theorem lt_growthOne_iff_lt_one (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    t < growthOne hh ↔ h t < 1 := by
  rw [← hh.lt_iff_lt ht (growthOne_mem hh), apply_growthOne hh]

/-- Strict comparison `growthOne hh < t` in terms of `1 < h t`. -/
theorem growthOne_lt_iff_one_lt (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthOne hh < t ↔ 1 < h t := by
  rw [← hh.lt_iff_lt (growthOne_mem hh) ht, apply_growthOne hh]

/-- Comparison `t ≤ growthOne hh` in terms of `h t ≤ 1`. -/
theorem le_growthOne_iff_le_one (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    t ≤ growthOne hh ↔ h t ≤ 1 := by
  rw [← hh.le_iff_le ht (growthOne_mem hh), apply_growthOne hh]

/-- Evaluating `h` at `growthAbs hh t` gives `max (h t) (h t)⁻¹` for `t ∈ openRay a₀`. -/
theorem apply_growthAbs (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    h (growthAbs hh t) = max (h t) (h t)⁻¹ := by
  have hpos : 0 < h t := hh.pos_of_mem ht
  by_cases hle : growthOne hh ≤ t
  · have h1 : 1 ≤ h t := (growthOne_le_iff_one_le hh ht).mp hle
    have hinv : (h t)⁻¹ ≤ h t := (inv_le_one_of_one_le₀ h1).trans h1
    simp only [growthAbs_def, hle, ↓reduceIte, max_eq_left hinv]
  · have hlt : h t < 1 := (lt_growthOne_iff_lt_one hh ht).mp (lt_of_not_ge hle)
    have hinv : h t ≤ (h t)⁻¹ := hlt.le.trans ((one_le_inv₀ hpos).mpr hlt.le)
    simp only [growthAbs_def, hle, ↓reduceIte, apply_growthInv hh ht, max_eq_right hinv]

/-- Evaluating `h` at `growthDist hh t s` gives `max (h t / h s) (h s / h t)`. -/
theorem apply_growthDist (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    h (growthDist hh t s) = max (h t / h s) (h s / h t) := by
  rw [growthDist_def, apply_growthAbs hh (growthDiv_mem hh t s), apply_growthDiv hh ht hs, inv_div]

@[simp]
theorem log_growthOne (hh : IsGrowthRate a₀ h) : Real.log (h (growthOne hh)) = 0 := by
  rw [apply_growthOne hh, Real.log_one]

@[simp]
theorem log_growthMul (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    Real.log (h (growthMul hh t s)) = Real.log (h t) + Real.log (h s) :=
  hh.log_apply_invExp _

@[simp]
theorem log_growthInv (hh : IsGrowthRate a₀ h) (t : ℝ) :
    Real.log (h (growthInv hh t)) = -Real.log (h t) :=
  hh.log_apply_invExp _

@[simp]
theorem log_growthDiv (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    Real.log (h (growthDiv hh t s)) = Real.log (h t) - Real.log (h s) := by
  rw [growthDiv_eq_invExp, hh.log_apply_invExp]

@[simp]
theorem log_growthZPow (hh : IsGrowthRate a₀ h) (k : ℤ) (t : ℝ) :
    Real.log (h (growthZPow hh k t)) = k * Real.log (h t) :=
  hh.log_apply_invExp _

/-- Exponential inverse formula for `growthAbs` on `openRay a₀`. -/
theorem growthAbs_eq_invExp (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthAbs hh t = hh.invExp |Real.log (h t)| := by
  by_cases hle : growthOne hh ≤ t
  · have hlog : 0 ≤ Real.log (h t) := Real.log_nonneg ((growthOne_le_iff_one_le hh ht).mp hle)
    simp only [growthAbs_def, hle, ↓reduceIte, abs_of_nonneg hlog, hh.invExp_log ht]
  · have hlt : h t < 1 := (lt_growthOne_iff_lt_one hh ht).mp (lt_of_not_ge hle)
    have hlog : Real.log (h t) < 0 := Real.log_neg (hh.pos_of_mem ht) hlt
    simp only [growthAbs_def, hle, ↓reduceIte, growthInv_def, abs_of_neg hlog]

@[simp]
theorem log_growthAbs (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    Real.log (h (growthAbs hh t)) = |Real.log (h t)| := by
  rw [growthAbs_eq_invExp hh ht, hh.log_apply_invExp]

/-- Exponential inverse formula for `growthDist` (unconditional via `growthDiv_mem`). -/
theorem growthDist_eq_invExp (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthDist hh t s = hh.invExp |Real.log (h t) - Real.log (h s)| := by
  rw [growthDist_def, growthAbs_eq_invExp hh (growthDiv_mem hh t s), log_growthDiv]

@[simp]
theorem log_growthDist (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    Real.log (h (growthDist hh t s)) = |Real.log (h t) - Real.log (h s)| := by
  rw [growthDist_eq_invExp, hh.log_apply_invExp]

end Operations

/-! ### Bundled ordered topological abelian group `GrowthGroup` -/

/-- The linearly ordered topological abelian group $(J, *)$ on `openRay a₀` attached to a growth
rate `hh : IsGrowthRate a₀ h`. -/
@[ext]
structure GrowthGroup {a₀ : WithBot ℝ} {h : ℝ → ℝ} (hh : IsGrowthRate a₀ h) where
  /-- Underlying real time in `openRay a₀`. -/
  val : ℝ
  /-- Membership of `val` in `openRay a₀`. -/
  mem : val ∈ openRay a₀

namespace GrowthGroup

section Instances

variable {a₀ : WithBot ℝ} {h : ℝ → ℝ}

/-- Injectivity of the underlying real coercion `GrowthGroup.val`. -/
theorem val_injective {hh : IsGrowthRate a₀ h} : Function.Injective (GrowthGroup.val (hh := hh)) :=
  fun _ _ hxy ↦ GrowthGroup.ext hxy

@[simp, grind =]
theorem mk_val {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) :
    (⟨x.val, x.mem⟩ : GrowthGroup hh) = x :=
  rfl

/-- Equivalence between `GrowthGroup hh` and the subtype `openRay a₀`. -/
def equivOpenRay (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃ openRay a₀ where
  toFun x := ⟨x.val, x.mem⟩
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivOpenRay_apply {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) :
    equivOpenRay hh x = ⟨x.val, x.mem⟩ := by rfl

@[simp]
theorem equivOpenRay_symm_apply {hh : IsGrowthRate a₀ h} (t : openRay a₀) :
    (equivOpenRay hh).symm t = ⟨t.1, t.2⟩ := by rfl

/-- Range of `GrowthGroup.val` is `openRay a₀`. -/
theorem range_val (hh : IsGrowthRate a₀ h) :
    Set.range (GrowthGroup.val (hh := hh)) = openRay a₀ := by
  ext t
  exact ⟨by rintro ⟨x, rfl⟩; exact x.mem, fun ht ↦ ⟨⟨t, ht⟩, rfl⟩⟩

/-- Multiplicative abelian group instance on `GrowthGroup hh`. -/
noncomputable instance instCommGroup (hh : IsGrowthRate a₀ h) : CommGroup (GrowthGroup hh) where
  one := ⟨growthOne hh, growthOne_mem hh⟩
  mul x y := ⟨growthMul hh x.val y.val, growthMul_mem hh x.val y.val⟩
  inv x := ⟨growthInv hh x.val, growthInv_mem hh x.val⟩
  div x y := ⟨growthDiv hh x.val y.val, growthDiv_mem hh x.val y.val⟩
  npow n x := ⟨growthZPow hh n x.val, growthZPow_mem hh n x.val⟩
  zpow k x := ⟨growthZPow hh k x.val, growthZPow_mem hh k x.val⟩
  mul_assoc x y z := by
    apply GrowthGroup.ext
    change growthMul hh (growthMul hh x.val y.val) z.val =
      growthMul hh x.val (growthMul hh y.val z.val)
    simp only [growthMul_def, hh.log_apply_invExp, add_assoc]
  one_mul x := by
    apply GrowthGroup.ext
    change growthMul hh (growthOne hh) x.val = x.val
    simp only [growthOne_def, growthMul_def, hh.log_apply_invExp, zero_add, hh.invExp_log x.mem]
  mul_one x := by
    apply GrowthGroup.ext
    change growthMul hh x.val (growthOne hh) = x.val
    simp only [growthOne_def, growthMul_def, hh.log_apply_invExp, add_zero, hh.invExp_log x.mem]
  inv_mul_cancel x := by
    apply GrowthGroup.ext
    change growthMul hh (growthInv hh x.val) x.val = growthOne hh
    simp only [growthOne_def, growthMul_def, growthInv_def, hh.log_apply_invExp, neg_add_cancel]
  mul_comm x y := by
    apply GrowthGroup.ext
    change growthMul hh x.val y.val = growthMul hh y.val x.val
    simp only [growthMul_def, add_comm]
  div_eq_mul_inv x y := by
    apply GrowthGroup.ext
    exact growthDiv_def hh x.val y.val
  npow_zero x := by
    apply GrowthGroup.ext
    change growthZPow hh (0 : ℕ) x.val = growthOne hh
    simp [growthOne_def, growthZPow_def]
  npow_succ n x := by
    apply GrowthGroup.ext
    change growthZPow hh (n + 1 : ℕ) x.val = growthMul hh (growthZPow hh n x.val) x.val
    simp only [growthZPow_def, growthMul_def, hh.log_apply_invExp]
    congr 1
    push_cast
    ring
  zpow_zero' x := by
    apply GrowthGroup.ext
    change growthZPow hh 0 x.val = growthOne hh
    simp [growthOne_def, growthZPow_def]
  zpow_succ' n x := by
    apply GrowthGroup.ext
    change growthZPow hh (Int.ofNat n.succ) x.val =
      growthMul hh (growthZPow hh (Int.ofNat n) x.val) x.val
    simp only [growthZPow_def, growthMul_def, hh.log_apply_invExp, Int.ofNat_eq_natCast]
    congr 1
    push_cast
    ring
  zpow_neg' n x := by
    apply GrowthGroup.ext
    change growthZPow hh (Int.negSucc n) x.val =
      growthInv hh (growthZPow hh (Int.ofNat n.succ) x.val)
    simp only [growthZPow_def, growthInv_def, hh.log_apply_invExp, Int.ofNat_eq_natCast]
    congr 1
    push_cast
    ring

@[simp, grind =]
theorem val_one {hh : IsGrowthRate a₀ h} : (1 : GrowthGroup hh).val = growthOne hh := by rfl

@[simp, grind =]
theorem val_mul {hh : IsGrowthRate a₀ h} (x y : GrowthGroup hh) :
    (x * y).val = growthMul hh x.val y.val := by rfl

@[simp, grind =]
theorem val_inv {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) :
    (x⁻¹).val = growthInv hh x.val := by rfl

@[simp, grind =]
theorem val_div {hh : IsGrowthRate a₀ h} (x y : GrowthGroup hh) :
    (x / y).val = growthDiv hh x.val y.val := by rfl

@[simp, grind =]
theorem val_pow {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) (n : ℕ) :
    (x ^ n).val = growthZPow hh n x.val := by rfl

@[simp, grind =]
theorem val_zpow {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) (k : ℤ) :
    (x ^ k).val = growthZPow hh k x.val := by rfl

/-- Linear order instance on `GrowthGroup hh` inherited from `ℝ`. -/
noncomputable instance instLinearOrder (hh : IsGrowthRate a₀ h) : LinearOrder (GrowthGroup hh) :=
  LinearOrder.lift' GrowthGroup.val val_injective

@[simp, grind =]
theorem val_le_val {hh : IsGrowthRate a₀ h} {x y : GrowthGroup hh} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

@[simp, grind =]
theorem val_lt_val {hh : IsGrowthRate a₀ h} {x y : GrowthGroup hh} : x < y ↔ x.val < y.val :=
  Iff.rfl

@[simp, grind =]
theorem val_max {hh : IsGrowthRate a₀ h} (x y : GrowthGroup hh) :
    (max x y).val = max x.val y.val := by
  change (if x.val ≤ y.val then y else x).val = max x.val y.val
  rw [apply_ite GrowthGroup.val, max_def]

@[simp, grind =]
theorem val_min {hh : IsGrowthRate a₀ h} (x y : GrowthGroup hh) :
    (min x y).val = min x.val y.val := by
  change (if x.val ≤ y.val then x else y).val = min x.val y.val
  rw [apply_ite GrowthGroup.val, min_def]

/-- `GrowthGroup.val` is strictly monotone. -/
theorem val_strictMono (hh : IsGrowthRate a₀ h) : StrictMono (GrowthGroup.val (hh := hh)) :=
  fun _ _ hxy ↦ hxy

/-- Ordered monoid instance on `GrowthGroup hh`. -/
instance instIsOrderedMonoid (hh : IsGrowthRate a₀ h) : IsOrderedMonoid (GrowthGroup hh) where
  mul_le_mul_left a b hab c := by
    rw [val_le_val, val_mul, val_mul, growthMul_def, growthMul_def, hh.invExp_le_invExp,
      add_le_add_iff_right, Real.log_le_log_iff (hh.pos_of_mem a.mem) (hh.pos_of_mem b.mem)]
    exact (hh.le_iff_le a.mem b.mem).mpr (val_le_val.mp hab)

@[simp, grind =]
theorem val_mabs {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) :
    (|x|ₘ).val = growthAbs hh x.val := by
  rw [mabs, val_max, val_inv]
  by_cases hle : growthOne hh ≤ x.val
  · have h1x : (1 : GrowthGroup hh) ≤ x := val_le_val.mpr (by simpa only [val_one] using hle)
    have hxinv : growthInv hh x.val ≤ x.val := by
      simpa only [val_inv] using val_le_val.mp ((inv_le_one'.mpr h1x).trans h1x)
    simp only [growthAbs_def, hle, ↓reduceIte, max_eq_left hxinv]
  · have hx1 : x ≤ 1 := val_le_val.mpr (by simpa only [val_one] using (lt_of_not_ge hle).le)
    have hxinv : x.val ≤ growthInv hh x.val := by
      simpa only [val_inv] using val_le_val.mp (hx1.trans (one_le_inv'.mpr hx1))
    simp only [growthAbs_def, hle, ↓reduceIte, max_eq_right hxinv]

/-- The `val` of `|x / y|ₘ` in `GrowthGroup hh` equals `growthDist hh x.val y.val`. -/
@[grind =]
theorem val_mabs_div {hh : IsGrowthRate a₀ h} (x y : GrowthGroup hh) :
    (|x / y|ₘ).val = growthDist hh x.val y.val := by
  rw [val_mabs, val_div, growthDist_def]

/-- Subspace topology on `GrowthGroup hh` induced by `GrowthGroup.val : GrowthGroup hh → ℝ`. -/
noncomputable instance instTopologicalSpace (hh : IsGrowthRate a₀ h) :
    TopologicalSpace (GrowthGroup hh) :=
  TopologicalSpace.induced GrowthGroup.val inferInstance

/-- `GrowthGroup.val` is a topological inducing map onto its image `openRay a₀`. -/
theorem isInducing_val (hh : IsGrowthRate a₀ h) :
    Topology.IsInducing (GrowthGroup.val (hh := hh)) := ⟨rfl⟩

/-- `GrowthGroup.val` is a topological embedding into `ℝ`. -/
theorem isEmbedding_val (hh : IsGrowthRate a₀ h) :
    Topology.IsEmbedding (GrowthGroup.val (hh := hh)) :=
  ⟨isInducing_val hh, val_injective⟩

/-- `GrowthGroup.val` is continuous. -/
theorem continuous_val (hh : IsGrowthRate a₀ h) : Continuous (GrowthGroup.val (hh := hh)) :=
  (isInducing_val hh).continuous

/-- `GrowthGroup.val` is an open embedding into `ℝ`. -/
theorem isOpenEmbedding_val (hh : IsGrowthRate a₀ h) :
    Topology.IsOpenEmbedding (GrowthGroup.val (hh := hh)) :=
  ⟨isEmbedding_val hh, by rw [range_val]; exact isOpen_openRay a₀⟩

/-- Order topology instance on `GrowthGroup hh`. -/
instance instOrderTopology (hh : IsGrowthRate a₀ h) : OrderTopology (GrowthGroup hh) :=
  ⟨(val_strictMono hh).induced_topology_eq_preorder
    (by rw [range_val]; exact ordConnected_openRay a₀)⟩

/-- Hausdorff space instance on `GrowthGroup hh`. -/
instance instT2Space (hh : IsGrowthRate a₀ h) : T2Space (GrowthGroup hh) :=
  (isEmbedding_val hh).t2Space

/-- Order isomorphism between `GrowthGroup hh` and `openRay a₀`. -/
def orderIsoOpenRay (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃o openRay a₀ where
  toEquiv := equivOpenRay hh
  map_rel_iff' := Iff.rfl

@[simp]
theorem orderIsoOpenRay_apply {hh : IsGrowthRate a₀ h} (x : GrowthGroup hh) :
    orderIsoOpenRay hh x = ⟨x.val, x.mem⟩ := by rfl

@[simp]
theorem orderIsoOpenRay_symm_apply {hh : IsGrowthRate a₀ h} (t : openRay a₀) :
    (orderIsoOpenRay hh).symm t = ⟨t.1, t.2⟩ := by rfl

/-- Multiplicative group isomorphism `GrowthGroup hh ≃* Multiplicative ℝ` given by
`x ↦ Multiplicative.ofAdd (Real.log (h x.val))`. -/
noncomputable def logMulEquiv (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log (h x.val))
  invFun s := ⟨hh.invExp s.toAdd, hh.invExp_mem s.toAdd⟩
  left_inv x := by
    ext
    exact hh.invExp_log x.mem
  right_inv s := by
    apply Multiplicative.toAdd.injective
    exact hh.log_apply_invExp s.toAdd
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    rw [val_mul]
    exact log_growthMul hh x.val y.val

@[simp]
theorem logMulEquiv_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    logMulEquiv hh x = Multiplicative.ofAdd (Real.log (h x.val)) := by rfl

@[simp]
theorem logMulEquiv_symm_apply (hh : IsGrowthRate a₀ h) (s : Multiplicative ℝ) :
    (logMulEquiv hh).symm s = ⟨hh.invExp s.toAdd, hh.invExp_mem s.toAdd⟩ := by rfl

/-- Order isomorphism `GrowthGroup hh ≃o Multiplicative ℝ` induced by `t ↦ Real.log (h t)`. -/
noncomputable def orderIso (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃o Multiplicative ℝ where
  toEquiv := (logMulEquiv hh).toEquiv
  map_rel_iff' {x y} := by
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, logMulEquiv_apply,
      Multiplicative.ofAdd_le, Real.log_le_log_iff (hh.pos_of_mem x.mem) (hh.pos_of_mem y.mem)]
    exact hh.le_iff_le x.mem y.mem

@[simp]
theorem orderIso_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    orderIso hh x = Multiplicative.ofAdd (Real.log (h x.val)) := by rfl

@[simp]
theorem orderIso_symm_apply (hh : IsGrowthRate a₀ h) (s : Multiplicative ℝ) :
    (orderIso hh).symm s = ⟨hh.invExp s.toAdd, hh.invExp_mem s.toAdd⟩ := by rfl

/-- Ordered multiplicative group isomorphism `GrowthGroup hh ≃*o Multiplicative ℝ`. -/
noncomputable def orderMonoidIso (hh : IsGrowthRate a₀ h) :
    GrowthGroup hh ≃*o Multiplicative ℝ where
  toMulEquiv := logMulEquiv hh
  map_le_map_iff' := (orderIso hh).map_rel_iff'

@[simp]
theorem orderMonoidIso_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    orderMonoidIso hh x = Multiplicative.ofAdd (Real.log (h x.val)) := by rfl

@[simp]
theorem orderMonoidIso_symm_apply (hh : IsGrowthRate a₀ h) (s : Multiplicative ℝ) :
    (orderMonoidIso hh).symm s = ⟨hh.invExp s.toAdd, hh.invExp_mem s.toAdd⟩ := by rfl

/-- Order isomorphism `GrowthGroup hh ≃o ℝ` sending `x` to `Real.log (h x.val)`. -/
noncomputable def logOrderIso (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃o ℝ :=
  (orderIsoOpenRay hh).trans hh.logOrderIso

@[simp]
theorem logOrderIso_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    logOrderIso hh x = Real.log (h x.val) :=
  hh.logOrderIso_apply ⟨x.val, x.mem⟩

@[simp]
theorem logOrderIso_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    (logOrderIso hh).symm s = ⟨hh.invExp s, hh.invExp_mem s⟩ := by
  ext
  simp [logOrderIso]

/-- Homeomorphism `GrowthGroup hh ≃ₜ openRay a₀` identifying `GrowthGroup hh` with the subspace
`openRay a₀`. -/
noncomputable def homeomorphOpenRay (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃ₜ openRay a₀ where
  toEquiv := equivOpenRay hh
  continuous_toFun := (continuous_val hh).subtype_mk _
  continuous_invFun := (isInducing_val hh).continuous_iff.mpr continuous_subtype_val

@[simp]
theorem homeomorphOpenRay_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    homeomorphOpenRay hh x = ⟨x.val, x.mem⟩ := by rfl

@[simp]
theorem homeomorphOpenRay_symm_apply (hh : IsGrowthRate a₀ h) (t : openRay a₀) :
    (homeomorphOpenRay hh).symm t = ⟨t.1, t.2⟩ := by rfl

/-- Homeomorphism `GrowthGroup hh ≃ₜ ℝ` mapping `x ↦ Real.log (h x.val)`. -/
noncomputable def logHomeomorph (hh : IsGrowthRate a₀ h) : GrowthGroup hh ≃ₜ ℝ :=
  (homeomorphOpenRay hh).trans hh.logHomeomorph

@[simp]
theorem logHomeomorph_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    logHomeomorph hh x = Real.log (h x.val) :=
  hh.logHomeomorph_apply ⟨x.val, x.mem⟩

@[simp]
theorem logHomeomorph_symm_apply (hh : IsGrowthRate a₀ h) (s : ℝ) :
    (logHomeomorph hh).symm s = ⟨hh.invExp s, hh.invExp_mem s⟩ := by
  ext
  simp [logHomeomorph]

/-- Homeomorphism `GrowthGroup hh ≃ₜ Multiplicative ℝ` underlying `logMulEquiv hh`. -/
noncomputable def logMulHomeomorph (hh : IsGrowthRate a₀ h) :
    GrowthGroup hh ≃ₜ Multiplicative ℝ where
  toEquiv := (logMulEquiv hh).toEquiv
  continuous_toFun := by
    change Continuous (fun x : GrowthGroup hh ↦ logMulEquiv hh x)
    have heq : (fun x : GrowthGroup hh ↦ logMulEquiv hh x) =
        fun x ↦ Multiplicative.ofAdd (logHomeomorph hh x) := by
      funext x
      rw [logMulEquiv_apply, logHomeomorph_apply]
    rw [heq]
    exact (logHomeomorph hh).continuous
  continuous_invFun := by
    have heq : (logMulEquiv hh).toEquiv.invFun =
        fun s : Multiplicative ℝ ↦ (logHomeomorph hh).symm s.toAdd := by
      funext s
      change (logMulEquiv hh).symm s = (logHomeomorph hh).symm s.toAdd
      rw [logMulEquiv_symm_apply, logHomeomorph_symm_apply]
    rw [heq]
    exact (logHomeomorph hh).symm.continuous

@[simp]
theorem logMulHomeomorph_apply (hh : IsGrowthRate a₀ h) (x : GrowthGroup hh) :
    logMulHomeomorph hh x = Multiplicative.ofAdd (Real.log (h x.val)) := by rfl

@[simp]
theorem logMulHomeomorph_symm_apply (hh : IsGrowthRate a₀ h) (s : Multiplicative ℝ) :
    (logMulHomeomorph hh).symm s = ⟨hh.invExp s.toAdd, hh.invExp_mem s.toAdd⟩ := by rfl

/-- Topological group instance on `GrowthGroup hh` transferred along `logMulEquiv hh`. -/
noncomputable instance instIsTopologicalGroup (hh : IsGrowthRate a₀ h) :
    IsTopologicalGroup (GrowthGroup hh) :=
  Topology.IsInducing.isTopologicalGroup (logMulEquiv hh) (logMulHomeomorph hh).isInducing

/-- Archimedean ordered multiplicative group instance on `GrowthGroup hh`. -/
instance instMulArchimedean (hh : IsGrowthRate a₀ h) : MulArchimedean (GrowthGroup hh) := by
  refine ⟨fun x y hy ↦ ?_⟩
  have hmem : (0 : ℝ) < Real.log (h y.val) := by
    have hlt : (1 : GrowthGroup hh) < y := hy
    rw [val_lt_val, val_one, growthOne_lt_iff_one_lt hh y.mem] at hlt
    exact Real.log_pos hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.log (h x.val) / Real.log (h y.val))
  refine ⟨n, ?_⟩
  rw [val_le_val, val_pow, growthZPow_def, ← hh.invExp_log x.mem, hh.invExp_le_invExp]
  exact ((div_lt_iff₀ hmem).mp hn).le

end Instances

end GrowthGroup

/-! ### Group, order, absolute-value, distance, and partition laws on `openRay a₀` -/

section Laws

variable {a₀ : WithBot ℝ} {h : ℝ → ℝ}

/-- Associativity of `growthMul`. -/
theorem growthMul_assoc (hh : IsGrowthRate a₀ h) (t s r : ℝ) :
    growthMul hh (growthMul hh t s) r = growthMul hh t (growthMul hh s r) := by
  simp only [growthMul_def, hh.log_apply_invExp, add_assoc]

/-- Commutativity of `growthMul`. -/
theorem growthMul_comm (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthMul hh t s = growthMul hh s t := by
  simp only [growthMul_def, add_comm]

@[simp, grind =]
theorem growthOne_growthMul (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthMul hh (growthOne hh) t = t := by
  simpa only [GrowthGroup.val_mul, GrowthGroup.val_one] using
    congrArg GrowthGroup.val (one_mul (⟨t, ht⟩ : GrowthGroup hh))

@[simp, grind =]
theorem growthMul_growthOne (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthMul hh t (growthOne hh) = t := by
  simpa only [GrowthGroup.val_mul, GrowthGroup.val_one] using
    congrArg GrowthGroup.val (mul_one (⟨t, ht⟩ : GrowthGroup hh))

@[simp, grind =]
theorem growthInv_growthMul_cancel (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthMul hh (growthInv hh t) t = growthOne hh := by
  simp only [growthOne_def, growthMul_def, growthInv_def, hh.log_apply_invExp, neg_add_cancel]

@[simp, grind =]
theorem growthMul_growthInv_cancel (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthMul hh t (growthInv hh t) = growthOne hh := by
  rw [growthMul_comm, growthInv_growthMul_cancel]

@[simp, grind =]
theorem growthInv_growthInv (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthInv hh (growthInv hh t) = t := by
  simpa only [GrowthGroup.val_inv] using
    congrArg GrowthGroup.val (inv_inv (⟨t, ht⟩ : GrowthGroup hh))

@[simp, grind =]
theorem growthInv_growthOne (hh : IsGrowthRate a₀ h) :
    growthInv hh (growthOne hh) = growthOne hh := by
  simpa only [GrowthGroup.val_inv, GrowthGroup.val_one] using
    congrArg GrowthGroup.val (inv_one : ((1 : GrowthGroup hh)⁻¹) = 1)

/-- Group inversion reverses (and distributes over) `growthMul`. -/
theorem growthInv_growthMul (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthInv hh (growthMul hh t s) = growthMul hh (growthInv hh t) (growthInv hh s) := by
  simp only [growthInv_def, growthMul_def, hh.log_apply_invExp]
  congr 1
  ring

@[simp, grind =]
theorem growthDiv_self (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthDiv hh t t = growthOne hh := by
  rw [growthDiv_def, growthMul_growthInv_cancel]

@[simp, grind =]
theorem growthDiv_growthOne (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthDiv hh t (growthOne hh) = t := by
  rw [growthDiv_def, growthInv_growthOne, growthMul_growthOne hh ht]

@[simp, grind =]
theorem growthOne_growthDiv (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthDiv hh (growthOne hh) t = growthInv hh t := by
  rw [growthDiv_def, growthOne_growthMul hh (growthInv_mem hh t)]

/-- Inversion swaps the arguments of `growthDiv`. -/
theorem growthInv_growthDiv (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthInv hh (growthDiv hh t s) = growthDiv hh s t := by
  simp only [growthInv_def, growthDiv_eq_invExp, hh.log_apply_invExp, neg_sub]

/-- Right cancellation for `growthDiv` and `growthMul` on `openRay a₀`. -/
theorem growthDiv_growthMul_cancel (hh : IsGrowthRate a₀ h) {t : ℝ}
    (ht : t ∈ openRay a₀) (s : ℝ) :
    growthMul hh (growthDiv hh t s) s = t := by
  rw [growthDiv_eq_invExp, growthMul_def, hh.log_apply_invExp, sub_add_cancel, hh.invExp_log ht]

@[simp, grind =]
theorem growthZPow_zero (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthZPow hh 0 t = growthOne hh := by
  simp [growthZPow_def, growthOne_def]

@[simp, grind =]
theorem growthZPow_one (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthZPow hh 1 t = t := by
  simp [growthZPow_def, hh.invExp_log ht]

@[simp, grind =]
theorem growthZPow_neg_one (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthZPow hh (-1) t = growthInv hh t := by
  simp [growthZPow_def, growthInv_def]

@[simp, grind =]
theorem growthZPow_growthOne (hh : IsGrowthRate a₀ h) (k : ℤ) :
    growthZPow hh k (growthOne hh) = growthOne hh := by
  simp [growthZPow_def, growthOne_def]

/-- Additive law for `growthZPow` in the integer exponent. -/
theorem growthZPow_add (hh : IsGrowthRate a₀ h) (m n : ℤ) (t : ℝ) :
    growthZPow hh (m + n) t = growthMul hh (growthZPow hh m t) (growthZPow hh n t) := by
  simp only [growthZPow_def, growthMul_def, hh.log_apply_invExp, Int.cast_add, add_mul]

/-- Subtraction law for `growthZPow` in the integer exponent. -/
theorem growthZPow_sub (hh : IsGrowthRate a₀ h) (m n : ℤ) (t : ℝ) :
    growthZPow hh (m - n) t = growthDiv hh (growthZPow hh m t) (growthZPow hh n t) := by
  simp only [growthZPow_def, growthDiv_eq_invExp, hh.log_apply_invExp, Int.cast_sub, sub_mul]

/-- Negation of the exponent in `growthZPow` yields `growthInv`. -/
theorem growthZPow_neg (hh : IsGrowthRate a₀ h) (k : ℤ) (t : ℝ) :
    growthZPow hh (-k) t = growthInv hh (growthZPow hh k t) := by
  simp only [growthZPow_def, growthInv_def, hh.log_apply_invExp, Int.cast_neg, neg_mul]

/-- Multiplicative law for nested `growthZPow`. -/
theorem growthZPow_mul (hh : IsGrowthRate a₀ h) (m n : ℤ) (t : ℝ) :
    growthZPow hh (m * n) t = growthZPow hh n (growthZPow hh m t) := by
  simp only [growthZPow_def, hh.log_apply_invExp, Int.cast_mul]
  congr 1
  ring

@[simp, grind =]
theorem growthOne_le_growthDiv_iff (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthOne hh ≤ growthDiv hh t s ↔ s ≤ t := by
  have h1 := one_le_div' (a := (⟨t, ht⟩ : GrowthGroup hh)) (b := ⟨s, hs⟩)
  simpa only [GrowthGroup.val_le_val, GrowthGroup.val_one, GrowthGroup.val_div] using h1

@[simp, grind =]
theorem growthOne_lt_growthDiv_iff (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthOne hh < growthDiv hh t s ↔ s < t := by
  have h1 := one_lt_div' (a := (⟨t, ht⟩ : GrowthGroup hh)) (b := ⟨s, hs⟩)
  simpa only [GrowthGroup.val_lt_val, GrowthGroup.val_one, GrowthGroup.val_div] using h1

/-- Strict monotonicity of `growthMul` in both arguments on `openRay a₀`. -/
theorem growthMul_lt_growthMul (hh : IsGrowthRate a₀ h) {t₁ t₂ s₁ s₂ : ℝ}
    (ht₁ : t₁ ∈ openRay a₀) (ht₂ : t₂ ∈ openRay a₀)
    (hs₁ : s₁ ∈ openRay a₀) (hs₂ : s₂ ∈ openRay a₀)
    (ht : t₁ < t₂) (hs : s₁ < s₂) :
    growthMul hh t₁ s₁ < growthMul hh t₂ s₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_lt_invExp]
  exact add_lt_add
    ((Real.log_lt_log_iff (hh.pos_of_mem ht₁) (hh.pos_of_mem ht₂)).mpr
      ((hh.lt_iff_lt ht₁ ht₂).mpr ht))
    ((Real.log_lt_log_iff (hh.pos_of_mem hs₁) (hh.pos_of_mem hs₂)).mpr
      ((hh.lt_iff_lt hs₁ hs₂).mpr hs))

/-- Monotonicity of `growthMul` in both arguments on `openRay a₀`. -/
theorem growthMul_le_growthMul (hh : IsGrowthRate a₀ h) {t₁ t₂ s₁ s₂ : ℝ}
    (ht₁ : t₁ ∈ openRay a₀) (ht₂ : t₂ ∈ openRay a₀)
    (hs₁ : s₁ ∈ openRay a₀) (hs₂ : s₂ ∈ openRay a₀)
    (ht : t₁ ≤ t₂) (hs : s₁ ≤ s₂) :
    growthMul hh t₁ s₁ ≤ growthMul hh t₂ s₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_le_invExp]
  exact add_le_add
    ((Real.log_le_log_iff (hh.pos_of_mem ht₁) (hh.pos_of_mem ht₂)).mpr
      ((hh.le_iff_le ht₁ ht₂).mpr ht))
    ((Real.log_le_log_iff (hh.pos_of_mem hs₁) (hh.pos_of_mem hs₂)).mpr
      ((hh.le_iff_le hs₁ hs₂).mpr hs))

@[simp, grind =]
theorem growthMul_lt_growthMul_iff_left (hh : IsGrowthRate a₀ h) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ openRay a₀) (ht₂ : t₂ ∈ openRay a₀) (s : ℝ) :
    growthMul hh t₁ s < growthMul hh t₂ s ↔ t₁ < t₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_lt_invExp, add_lt_add_iff_right,
    Real.log_lt_log_iff (hh.pos_of_mem ht₁) (hh.pos_of_mem ht₂), hh.lt_iff_lt ht₁ ht₂]

@[simp, grind =]
theorem growthMul_lt_growthMul_iff_right (hh : IsGrowthRate a₀ h) (t : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ openRay a₀) (hs₂ : s₂ ∈ openRay a₀) :
    growthMul hh t s₁ < growthMul hh t s₂ ↔ s₁ < s₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_lt_invExp, add_lt_add_iff_left,
    Real.log_lt_log_iff (hh.pos_of_mem hs₁) (hh.pos_of_mem hs₂), hh.lt_iff_lt hs₁ hs₂]

@[simp, grind =]
theorem growthMul_le_growthMul_iff_left (hh : IsGrowthRate a₀ h) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ openRay a₀) (ht₂ : t₂ ∈ openRay a₀) (s : ℝ) :
    growthMul hh t₁ s ≤ growthMul hh t₂ s ↔ t₁ ≤ t₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_le_invExp, add_le_add_iff_right,
    Real.log_le_log_iff (hh.pos_of_mem ht₁) (hh.pos_of_mem ht₂), hh.le_iff_le ht₁ ht₂]

@[simp, grind =]
theorem growthMul_le_growthMul_iff_right (hh : IsGrowthRate a₀ h) (t : ℝ) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ openRay a₀) (hs₂ : s₂ ∈ openRay a₀) :
    growthMul hh t s₁ ≤ growthMul hh t s₂ ↔ s₁ ≤ s₂ := by
  rw [growthMul_def, growthMul_def, hh.invExp_le_invExp, add_le_add_iff_left,
    Real.log_le_log_iff (hh.pos_of_mem hs₁) (hh.pos_of_mem hs₂), hh.le_iff_le hs₁ hs₂]

@[simp, grind =]
theorem growthInv_lt_growthInv_iff (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthInv hh t < growthInv hh s ↔ s < t := by
  rw [growthInv_def, growthInv_def, hh.invExp_lt_invExp, neg_lt_neg_iff,
    Real.log_lt_log_iff (hh.pos_of_mem hs) (hh.pos_of_mem ht), hh.lt_iff_lt hs ht]

/-- `growthInv` strictly reverses order on `openRay a₀`. -/
theorem growthInv_lt_growthInv (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hts : s < t) :
    growthInv hh t < growthInv hh s :=
  (growthInv_lt_growthInv_iff hh ht hs).mpr hts

@[simp, grind =]
theorem growthInv_le_growthInv_iff (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthInv hh t ≤ growthInv hh s ↔ s ≤ t := by
  rw [growthInv_def, growthInv_def, hh.invExp_le_invExp, neg_le_neg_iff,
    Real.log_le_log_iff (hh.pos_of_mem hs) (hh.pos_of_mem ht), hh.le_iff_le hs ht]

/-- `growthInv` reverses non-strict order on `openRay a₀`. -/
theorem growthInv_le_growthInv (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hts : s ≤ t) :
    growthInv hh t ≤ growthInv hh s :=
  (growthInv_le_growthInv_iff hh ht hs).mpr hts

/-- Every `growthAbs hh t` (`t ∈ openRay a₀`) dominates the identity `growthOne hh`. -/
theorem growthAbs_ge_growthOne (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthOne hh ≤ growthAbs hh t := by
  have h1 := GrowthGroup.val_le_val.mp (one_le_mabs (⟨t, ht⟩ : GrowthGroup hh))
  simpa only [GrowthGroup.val_one, GrowthGroup.val_mabs] using h1

@[simp, grind =]
theorem growthAbs_growthOne (hh : IsGrowthRate a₀ h) :
    growthAbs hh (growthOne hh) = growthOne hh := by
  simp [growthAbs_def]

@[simp, grind =]
theorem growthAbs_growthInv (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthAbs hh (growthInv hh t) = growthAbs hh t := by
  have h1 := congrArg GrowthGroup.val (mabs_inv (⟨t, ht⟩ : GrowthGroup hh))
  simpa only [GrowthGroup.val_mabs, GrowthGroup.val_inv] using h1

/-- `growthAbs hh t = growthOne hh` iff `t = growthOne hh` for `t ∈ openRay a₀`. -/
theorem growthAbs_eq_growthOne_iff (hh : IsGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    growthAbs hh t = growthOne hh ↔ t = growthOne hh := by
  rw [← GrowthGroup.val_mabs ⟨t, ht⟩, ← GrowthGroup.val_one, GrowthGroup.val_injective.eq_iff,
    mabs_eq_one, GrowthGroup.ext_iff]

/-- Submultiplicativity of `growthAbs` on `openRay a₀`: $|t * s|_* \le |t|_* * |s|_*$. -/
theorem growthAbs_growthMul_le (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthAbs hh (growthMul hh t s) ≤ growthMul hh (growthAbs hh t) (growthAbs hh s) := by
  have h1 := GrowthGroup.val_le_val.mp (mabs_mul_le (⟨t, ht⟩ : GrowthGroup hh) ⟨s, hs⟩)
  simpa only [GrowthGroup.val_mabs, GrowthGroup.val_mul] using h1

@[simp, grind =]
theorem growthDist_self (hh : IsGrowthRate a₀ h) (t : ℝ) :
    growthDist hh t t = growthOne hh := by
  rw [growthDist_def, growthDiv_self, growthAbs_growthOne]

/-- Nonnegativity (in the group order) of `growthDist`: `growthOne hh ≤ growthDist hh t s`. -/
theorem growthDist_ge_growthOne (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthOne hh ≤ growthDist hh t s :=
  growthAbs_ge_growthOne hh (growthDiv_mem hh t s)

/-- Indiscernibility of identicals for `growthDist` on `openRay a₀`. -/
theorem growthDist_eq_growthOne_iff (hh : IsGrowthRate a₀ h) {t s : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) :
    growthDist hh t s = growthOne hh ↔ t = s := by
  rw [← GrowthGroup.val_mabs_div ⟨t, ht⟩ ⟨s, hs⟩, ← GrowthGroup.val_one,
    GrowthGroup.val_injective.eq_iff, mabs_eq_one, div_eq_one, GrowthGroup.ext_iff]

/-- Symmetry of `growthDist`. -/
theorem growthDist_comm (hh : IsGrowthRate a₀ h) (t s : ℝ) :
    growthDist hh t s = growthDist hh s t := by
  rw [growthDist_eq_invExp, growthDist_eq_invExp, abs_sub_comm]

/-- Multiplicative triangle inequality for `growthDist`: $d(t, r) \le d(t, s) * d(s, r)$. -/
theorem growthDist_triangle (hh : IsGrowthRate a₀ h) (t s r : ℝ) :
    growthDist hh t r ≤ growthMul hh (growthDist hh t s) (growthDist hh s r) := by
  rw [growthDist_eq_invExp, growthDist_eq_invExp, growthDist_eq_invExp, growthMul_def,
    hh.log_apply_invExp, hh.log_apply_invExp, hh.invExp_le_invExp]
  exact abs_sub_le (Real.log (h t)) (Real.log (h s)) (Real.log (h r))

/-- Two-sided bound characterization of $|t * s^{*-1}|_* \le L$ for $L \in (a_0, \infty)$. -/
theorem growthAbs_growthDiv_le_iff (hh : IsGrowthRate a₀ h) {t s L : ℝ} (hL : L ∈ openRay a₀) :
    growthAbs hh (growthDiv hh t s) ≤ L ↔
      growthInv hh L ≤ growthDiv hh t s ∧ growthDiv hh t s ≤ L := by
  have h1 := mabs_le (a := (⟨growthDiv hh t s, growthDiv_mem hh t s⟩ : GrowthGroup hh))
    (b := ⟨L, hL⟩)
  simpa only [GrowthGroup.val_le_val, GrowthGroup.val_mabs, GrowthGroup.val_inv] using h1

/-- Ratio-interval characterization of $|t * s^{*-1}|_* \le L$:
$|t * s^{*-1}|_* \le L \iff h(L)^{-1} \le h(t) / h(s) \le h(L)$. -/
theorem growthAbs_growthDiv_le_iff_div (hh : IsGrowthRate a₀ h) {t s L : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hL : L ∈ openRay a₀) :
    growthAbs hh (growthDiv hh t s) ≤ L ↔
      (h L)⁻¹ ≤ h t / h s ∧ h t / h s ≤ h L := by
  rw [growthAbs_growthDiv_le_iff hh hL,
    ← hh.le_iff_le (growthInv_mem hh L) (growthDiv_mem hh t s),
    ← hh.le_iff_le (growthDiv_mem hh t s) hL,
    apply_growthInv hh hL, apply_growthDiv hh ht hs]

/-- Ratio-interval characterization of $|t * s^{*-1}|_* \le L$ specialized to $e_* < L$. -/
theorem growthAbs_growthDiv_le_iff_div_of_growthOne_lt (hh : IsGrowthRate a₀ h) {t s L : ℝ}
    (ht : t ∈ openRay a₀) (hs : s ∈ openRay a₀) (hL : growthOne hh < L) :
    growthAbs hh (growthDiv hh t s) ≤ L ↔
      (h L)⁻¹ ≤ h t / h s ∧ h t / h s ≤ h L :=
  growthAbs_growthDiv_le_iff_div hh ht hs (mem_openRay_of_le (growthOne_mem hh) hL.le)

/-- Unique integer-power interval partition on `openRay a₀`: for $s \in \mathbb{R}$,
$T > e_*$, and $t \in (a_0, \infty)$, there is a unique $k \in \mathbb{Z}$ with
$s * T^{*(k - 1)} \le t < s * T^{*k}$. -/
theorem growthZPow_partition (hh : IsGrowthRate a₀ h) (s : ℝ) {T t : ℝ}
    (hT : growthOne hh < T) (ht : t ∈ openRay a₀) :
    ∃! k : ℤ, growthMul hh s (growthZPow hh (k - 1) T) ≤ t ∧
      t < growthMul hh s (growthZPow hh k T) := by
  have hT_ray : T ∈ openRay a₀ := mem_openRay_of_le (growthOne_mem hh) hT.le
  have hlogT : 0 < Real.log (h T) :=
    Real.log_pos ((growthOne_lt_iff_one_lt hh hT_ray).mp hT)
  have hchar : ∀ k : ℤ,
      (growthMul hh s (growthZPow hh (k - 1) T) ≤ t ∧
        t < growthMul hh s (growthZPow hh k T)) ↔
      k = ⌊(Real.log (h t) - Real.log (h s)) / Real.log (h T)⌋ + 1 := by
    intro k
    have h1 : growthMul hh s (growthZPow hh (k - 1) T) ≤ t ↔
        k - 1 ≤ ⌊(Real.log (h t) - Real.log (h s)) / Real.log (h T)⌋ := by
      rw [growthMul_def, growthZPow_def, hh.log_apply_invExp]
      conv_lhs => rw [← hh.invExp_log ht]
      rw [hh.invExp_le_invExp, Int.le_floor, le_div_iff₀ hlogT]
      push_cast
      constructor <;> intro hle <;> linarith
    have h2 : t < growthMul hh s (growthZPow hh k T) ↔
        ⌊(Real.log (h t) - Real.log (h s)) / Real.log (h T)⌋ < k := by
      rw [growthMul_def, growthZPow_def, hh.log_apply_invExp]
      conv_lhs => rw [← hh.invExp_log ht]
      rw [hh.invExp_lt_invExp, Int.floor_lt, div_lt_iff₀ hlogT]
      constructor <;> intro hlt <;> linarith
    rw [h1, h2]
    omega
  exact ⟨_, (hchar _).mpr rfl, fun k hk ↦ (hchar k).mp hk⟩

/-- Bundled partition theorem in `GrowthGroup hh`: for `s, T, t : GrowthGroup hh` with `1 < T`,
there is a unique `k : ℤ` such that `s * T ^ (k - 1) ≤ t < s * T ^ k`. -/
theorem GrowthGroup.zpow_partition {hh : IsGrowthRate a₀ h} (s T t : GrowthGroup hh)
    (hT : 1 < T) :
    ∃! k : ℤ, s * T ^ (k - 1) ≤ t ∧ t < s * T ^ k := by
  have hT' : growthOne hh < T.val := by
    simpa only [GrowthGroup.val_lt_val, GrowthGroup.val_one] using hT
  simpa only [GrowthGroup.val_le_val, GrowthGroup.val_lt_val, GrowthGroup.val_mul,
    GrowthGroup.val_zpow] using growthZPow_partition hh s.val hT' t.mem

/-! ### Continuity of group operations on `openRay a₀` -/

/-- `growthInv hh` is continuous on `openRay a₀`. -/
theorem continuousOn_growthInv (hh : IsGrowthRate a₀ h) :
    ContinuousOn (growthInv hh) (openRay a₀) :=
  hh.invExp_continuous.comp_continuousOn hh.log_continuousOn.neg

/-- `growthMul hh` is continuous on `openRay a₀ ×ˢ openRay a₀`. -/
theorem continuousOn_growthMul (hh : IsGrowthRate a₀ h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ growthMul hh p.1 p.2) (openRay a₀ ×ˢ openRay a₀) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (h p.1)) (openRay a₀ ×ˢ openRay a₀) :=
    hh.log_continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (h p.2)) (openRay a₀ ×ˢ openRay a₀) :=
    hh.log_continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  exact hh.invExp_continuous.comp_continuousOn (h1.add h2)

/-- `fun u ↦ growthMul hh u T` is continuous on `openRay a₀` for any `T : ℝ`. -/
theorem continuousOn_growthMul_right (hh : IsGrowthRate a₀ h) (T : ℝ) :
    ContinuousOn (fun u ↦ growthMul hh u T) (openRay a₀) :=
  hh.invExp_continuous.comp_continuousOn (hh.log_continuousOn.add continuousOn_const)

/-- `fun u ↦ growthMul hh T u` is continuous on `openRay a₀` for any `T : ℝ`. -/
theorem continuousOn_growthMul_left (hh : IsGrowthRate a₀ h) (T : ℝ) :
    ContinuousOn (fun u ↦ growthMul hh T u) (openRay a₀) :=
  hh.invExp_continuous.comp_continuousOn (continuousOn_const.add hh.log_continuousOn)

/-- `growthDiv hh` is continuous on `openRay a₀ ×ˢ openRay a₀`. -/
theorem continuousOn_growthDiv (hh : IsGrowthRate a₀ h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ growthDiv hh p.1 p.2) (openRay a₀ ×ˢ openRay a₀) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (h p.1)) (openRay a₀ ×ˢ openRay a₀) :=
    hh.log_continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (h p.2)) (openRay a₀ ×ˢ openRay a₀) :=
    hh.log_continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ hp.2)
  exact (hh.invExp_continuous.comp_continuousOn (h1.sub h2)).congr
    fun p _ ↦ growthDiv_eq_invExp hh p.1 p.2

/-- `growthZPow hh k` is continuous on `openRay a₀`. -/
theorem continuousOn_growthZPow (hh : IsGrowthRate a₀ h) (k : ℤ) :
    ContinuousOn (growthZPow hh k) (openRay a₀) :=
  hh.invExp_continuous.comp_continuousOn (continuousOn_const.mul hh.log_continuousOn)

/-- `growthAbs hh` is continuous on `openRay a₀`. -/
theorem continuousOn_growthAbs (hh : IsGrowthRate a₀ h) :
    ContinuousOn (growthAbs hh) (openRay a₀) :=
  (hh.invExp_continuous.comp_continuousOn hh.log_continuousOn.abs).congr
    fun _ ht ↦ growthAbs_eq_invExp hh ht

/-- `growthDist hh` is continuous on `openRay a₀ ×ˢ openRay a₀`. -/
theorem continuousOn_growthDist (hh : IsGrowthRate a₀ h) :
    ContinuousOn (fun p : ℝ × ℝ ↦ growthDist hh p.1 p.2) (openRay a₀ ×ˢ openRay a₀) :=
  (continuousOn_growthAbs hh).comp (continuousOn_growthDiv hh)
    (fun _ _ ↦ growthDiv_mem hh _ _)

end Laws

/-! ### Homeomorphism characterization and differentiable growth rates -/

section Differentiable

/-- A function agreeing on `openRay a₀` with a strictly increasing homeomorphism
`e : openRay a₀ ≃ₜ Set.Ioi (0 : ℝ)` is a growth rate on `openRay a₀`. -/
theorem IsGrowthRate.of_homeomorph_strictMono {a₀ : WithBot ℝ} {h : ℝ → ℝ}
    (e : openRay a₀ ≃ₜ Set.Ioi (0 : ℝ)) (hmono : StrictMono e)
    (he : ∀ t : openRay a₀, h t = e t) :
    IsGrowthRate a₀ h := by
  have hstrict : StrictMonoOn h (openRay a₀) := by
    intro s hs t ht hst
    rw [he ⟨s, hs⟩, he ⟨t, ht⟩]
    exact hmono (Subtype.coe_lt_coe.mp hst)
  rw [isGrowthRate_iff]
  refine ⟨hstrict, ?_, hstrict.injOn, ?_⟩
  · intro t ht
    rw [he ⟨t, ht⟩]
    exact (e ⟨t, ht⟩).2
  · intro y hy
    refine ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2, ?_⟩
    rw [he (e.symm ⟨y, hy⟩)]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

/-- A function `h : ℝ → ℝ` is a growth rate on `openRay a₀` if and only if it restricts to a
strictly increasing homeomorphism `openRay a₀ ≃ₜ Set.Ioi (0 : ℝ)`. -/
theorem isGrowthRate_iff_exists_homeomorph (a₀ : WithBot ℝ) (h : ℝ → ℝ) :
    IsGrowthRate a₀ h ↔
      ∃ e : openRay a₀ ≃ₜ Set.Ioi (0 : ℝ), StrictMono e ∧ ∀ t : openRay a₀, h t = e t := by
  constructor
  · intro hh
    refine ⟨hh.homeomorph, ?_, fun t ↦ (hh.coe_homeomorph_apply t).symm⟩
    intro s t hst
    exact Subtype.coe_lt_coe.mp <| by
      simpa only [hh.coe_homeomorph_apply] using hh.strictMonoOn s.2 t.2 hst
  · rintro ⟨e, hmono, he⟩
    exact IsGrowthRate.of_homeomorph_strictMono e hmono he

/-- A function `h : ℝ → ℝ` is a *differentiable growth rate* on `openRay a₀` if it is a growth
rate on `openRay a₀`, differentiable on `openRay a₀`, and has nonzero derivative on `openRay a₀`. -/
def IsDiffGrowthRate (a₀ : WithBot ℝ) (h : ℝ → ℝ) : Prop :=
  IsGrowthRate a₀ h ∧ DifferentiableOn ℝ h (openRay a₀) ∧ ∀ t ∈ openRay a₀, deriv h t ≠ 0

/-- Definitional characterization of `IsDiffGrowthRate`. -/
theorem isDiffGrowthRate_def (a₀ : WithBot ℝ) (h : ℝ → ℝ) :
    IsDiffGrowthRate a₀ h ↔
      IsGrowthRate a₀ h ∧ DifferentiableOn ℝ h (openRay a₀) ∧
        ∀ t ∈ openRay a₀, deriv h t ≠ 0 :=
  Iff.rfl

@[grind =]
theorem isDiffGrowthRate_iff {a₀ : WithBot ℝ} {h : ℝ → ℝ} :
    IsDiffGrowthRate a₀ h ↔
      IsGrowthRate a₀ h ∧ DifferentiableOn ℝ h (openRay a₀) ∧
        ∀ t ∈ openRay a₀, deriv h t ≠ 0 :=
  Iff.rfl

namespace IsDiffGrowthRate

variable {a₀ : WithBot ℝ} {h : ℝ → ℝ}

/-- Underlying `IsGrowthRate` of a differentiable growth rate. -/
theorem isGrowthRate (hh : IsDiffGrowthRate a₀ h) : IsGrowthRate a₀ h := hh.1

/-- Differentiability of a differentiable growth rate on `openRay a₀`. -/
theorem differentiableOn (hh : IsDiffGrowthRate a₀ h) : DifferentiableOn ℝ h (openRay a₀) := hh.2.1

/-- Nonvanishing of `deriv h t` at every point `t ∈ openRay a₀`. -/
theorem deriv_ne_zero (hh : IsDiffGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    deriv h t ≠ 0 :=
  hh.2.2 t ht

/-- Pointwise differentiability of a differentiable growth rate at any `t ∈ openRay a₀`. -/
theorem differentiableAt (hh : IsDiffGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    DifferentiableAt ℝ h t :=
  hh.differentiableOn.differentiableAt ((isOpen_openRay a₀).mem_nhds ht)

/-- Pointwise derivative `HasDerivAt h (deriv h t) t` at any `t ∈ openRay a₀`. -/
theorem hasDerivAt (hh : IsDiffGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    HasDerivAt h (deriv h t) t :=
  (hh.differentiableAt ht).hasDerivAt

/-- Strictly positive derivative `0 < deriv h t` at every point `t ∈ openRay a₀`. -/
theorem deriv_pos (hh : IsDiffGrowthRate a₀ h) {t : ℝ} (ht : t ∈ openRay a₀) :
    0 < deriv h t := by
  have hnonneg : 0 ≤ deriv h t := by
    rw [← derivWithin_of_isOpen (isOpen_openRay a₀) ht]
    exact hh.isGrowthRate.strictMonoOn.monotoneOn.derivWithin_nonneg
  exact lt_of_le_of_ne hnonneg (hh.deriv_ne_zero ht).symm

/-- Scaling a differentiable growth rate by a positive constant preserves `IsDiffGrowthRate`. -/
theorem const_mul (hh : IsDiffGrowthRate a₀ h) {c : ℝ} (hc : 0 < c) :
    IsDiffGrowthRate a₀ (fun t ↦ c * h t) := by
  refine ⟨hh.isGrowthRate.const_mul hc, hh.differentiableOn.const_mul c, fun t ht ↦ ?_⟩
  have hd : HasDerivAt (fun u ↦ c * h u) (c * deriv h t) t := (hh.hasDerivAt ht).const_mul c
  rw [hd.deriv]
  exact mul_ne_zero hc.ne' (hh.deriv_ne_zero ht)

/-- Derivative of the exponential inverse `hh.isGrowthRate.invExp` at `s : ℝ`, obtained via
`HasDerivAt.of_local_left_inverse` applied to `Real.log ∘ h`. -/
theorem hasDerivAt_invExp (hh : IsDiffGrowthRate a₀ h) (s : ℝ) :
    HasDerivAt hh.isGrowthRate.invExp
      (Real.exp s / deriv h (hh.isGrowthRate.invExp s)) s := by
  have hmem := hh.isGrowthRate.invExp_mem s
  have hf : HasDerivAt (fun x ↦ Real.log (h x))
      (deriv h (hh.isGrowthRate.invExp s) / h (hh.isGrowthRate.invExp s))
      (hh.isGrowthRate.invExp s) :=
    (hh.hasDerivAt hmem).log (hh.isGrowthRate.ne_zero_of_mem hmem)
  have hf' : deriv h (hh.isGrowthRate.invExp s) / h (hh.isGrowthRate.invExp s) ≠ 0 :=
    div_ne_zero (hh.deriv_ne_zero hmem) (hh.isGrowthRate.ne_zero_of_mem hmem)
  have hinv := HasDerivAt.of_local_left_inverse
    (hh.isGrowthRate.invExp_continuous.continuousAt) hf hf'
    (Filter.Eventually.of_forall hh.isGrowthRate.log_apply_invExp)
  simpa only [hh.isGrowthRate.apply_invExp, inv_div] using hinv

/-- Derivative of left-multiplication `u ↦ growthMul hh.isGrowthRate u T` at `t ∈ openRay a₀`
for fixed `T ∈ openRay a₀`, obtained via `HasDerivAt.of_local_left_inverse`. -/
theorem hasDerivAt_growthMul_const (hh : IsDiffGrowthRate a₀ h) {t T : ℝ}
    (ht : t ∈ openRay a₀) (hT : T ∈ openRay a₀) :
    HasDerivAt (fun u ↦ growthMul hh.isGrowthRate u T)
      (deriv h t * h T / deriv h (growthMul hh.isGrowthRate t T)) t := by
  have hleft : HasDerivAt (fun u ↦ Real.log (h u) + Real.log (h T)) (deriv h t / h t) t :=
    ((hh.hasDerivAt ht).log (hh.isGrowthRate.ne_zero_of_mem ht)).add_const _
  have houter := hh.hasDerivAt_invExp (Real.log (h t) + Real.log (h T))
  have hcomp := houter.comp t hleft
  have hexp : Real.exp (Real.log (h t) + Real.log (h T)) = h t * h T := by
    rw [Real.exp_add, Real.exp_log (hh.isGrowthRate.pos_of_mem ht),
      Real.exp_log (hh.isGrowthRate.pos_of_mem hT)]
  have hne : h t ≠ 0 := hh.isGrowthRate.ne_zero_of_mem ht
  have hcoef : Real.exp (Real.log (h t) + Real.log (h T)) /
        deriv h (hh.isGrowthRate.invExp (Real.log (h t) + Real.log (h T))) * (deriv h t / h t) =
      deriv h t * h T / deriv h (growthMul hh.isGrowthRate t T) := by
    rw [hexp, ← growthMul_def]
    field_simp [hne]
  rw [hcoef] at hcomp
  exact hcomp

/-- Strict positivity of `deriv h t * h T / deriv h (growthMul hh.isGrowthRate t T)` for a
differentiable growth rate on `openRay a₀`. -/
theorem growthMul_deriv_pos (hh : IsDiffGrowthRate a₀ h) {t T : ℝ}
    (ht : t ∈ openRay a₀) (hT : T ∈ openRay a₀) :
    0 < deriv h t * h T / deriv h (growthMul hh.isGrowthRate t T) :=
  div_pos (mul_pos (hh.deriv_pos ht) (hh.isGrowthRate.pos_of_mem hT))
    (hh.deriv_pos (growthMul_mem hh.isGrowthRate t T))

/-- Strict positivity of `deriv (fun u ↦ growthMul hh.isGrowthRate u T) t` on `openRay a₀`. -/
theorem deriv_growthMul_const_pos (hh : IsDiffGrowthRate a₀ h) {t T : ℝ}
    (ht : t ∈ openRay a₀) (hT : T ∈ openRay a₀) :
    0 < deriv (fun u ↦ growthMul hh.isGrowthRate u T) t := by
  rw [(hh.hasDerivAt_growthMul_const ht hT).deriv]
  exact hh.growthMul_deriv_pos ht hT

end IsDiffGrowthRate

end Differentiable

/-! ### Non-vacuity positive and negative witnesses -/

section Witnesses

@[simp]
theorem growthOne_exp : growthOne isGrowthRate_exp = 0 := by simp [growthOne_def]

@[simp]
theorem growthMul_exp (t s : ℝ) : growthMul isGrowthRate_exp t s = t + s := by
  simp [growthMul_def]

@[simp]
theorem growthInv_exp (t : ℝ) : growthInv isGrowthRate_exp t = -t := by simp [growthInv_def]

@[simp]
theorem growthDiv_exp (t s : ℝ) : growthDiv isGrowthRate_exp t s = t - s := by
  simp [growthDiv_eq_invExp]

@[simp]
theorem growthZPow_exp (k : ℤ) (t : ℝ) : growthZPow isGrowthRate_exp k t = k * t := by
  simp [growthZPow_def]

@[simp]
theorem growthAbs_exp (t : ℝ) : growthAbs isGrowthRate_exp t = |t| := by
  rw [growthAbs_eq_invExp isGrowthRate_exp (by simp), invExp_exp, Real.log_exp]

@[simp]
theorem growthDist_exp (t s : ℝ) : growthDist isGrowthRate_exp t s = |t - s| := by
  simp [growthDist_def]

/-- Positive witness: `Real.exp` is a differentiable growth rate on `openRay ⊥ = Set.univ`. -/
theorem isDiffGrowthRate_exp : IsDiffGrowthRate ⊥ Real.exp := by
  refine ⟨isGrowthRate_exp, Real.differentiable_exp.differentiableOn, fun t _ ↦ ?_⟩
  rw [Real.deriv_exp]
  exact Real.exp_ne_zero t

/-- The identity function `id` is a growth rate on `(0, ∞)`. -/
theorem isGrowthRate_id_zero : IsGrowthRate (0 : WithBot ℝ) id := by
  have hcongr : Set.EqOn (fun t : ℝ ↦ t - 0) id (openRay (0 : WithBot ℝ)) := fun t _ ↦ sub_zero t
  exact (IsGrowthRate.congr hcongr).mp (isGrowthRate_sub_const 0)

@[simp]
theorem invExp_id_zero (s : ℝ) : isGrowthRate_id_zero.invExp s = Real.exp s :=
  isGrowthRate_id_zero.apply_invExp s

@[simp]
theorem growthOne_id_zero : growthOne isGrowthRate_id_zero = 1 := by simp [growthOne_def]

/-- Multiplication in the growth group attached to `id` on `(0, ∞)` is ordinary multiplication. -/
theorem growthMul_id_zero {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    growthMul isGrowthRate_id_zero t s = t * s := by
  simp only [growthMul_def, invExp_id_zero, id_eq, Real.exp_add, Real.exp_log ht, Real.exp_log hs]

/-- Positive witness: `id` is a differentiable growth rate on `(0, ∞)`. -/
theorem isDiffGrowthRate_id_zero : IsDiffGrowthRate (0 : WithBot ℝ) id := by
  refine ⟨isGrowthRate_id_zero, differentiable_id.differentiableOn, fun t _ ↦ ?_⟩
  simp

@[simp]
theorem invExp_sq_zero (s : ℝ) : isGrowthRate_sq_zero.invExp s = Real.exp (s / 2) := by
  have h1 : isGrowthRate_sq_zero.invExp s ∈ openRay (0 : WithBot ℝ) :=
    isGrowthRate_sq_zero.invExp_mem s
  have h2 : Real.exp (s / 2) ∈ openRay (0 : WithBot ℝ) :=
    mem_openRay.mpr (WithBot.coe_lt_coe.mpr (Real.exp_pos (s / 2)))
  refine isGrowthRate_sq_zero.injOn h1 h2 ?_
  rw [isGrowthRate_sq_zero.apply_invExp s, ← Real.exp_nat_mul]
  congr 1
  ring

@[simp]
theorem growthOne_sq_zero : growthOne isGrowthRate_sq_zero = 1 := by simp [growthOne_def]

/-- Multiplication in the growth group attached to `t ↦ t ^ 2` on `(0, ∞)` is `t * s`. -/
theorem growthMul_sq_zero {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    growthMul isGrowthRate_sq_zero t s = t * s := by
  have ht_ray : t ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr ht)
  have hs_ray : s ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr hs)
  have hprod : t * s ∈ openRay (0 : WithBot ℝ) :=
    mem_openRay.mpr (WithBot.coe_lt_coe.mpr (mul_pos ht hs))
  refine isGrowthRate_sq_zero.injOn (growthMul_mem _ _ _) hprod ?_
  rw [apply_growthMul isGrowthRate_sq_zero ht_ray hs_ray]
  ring

/-- Inversion in the growth group attached to `t ↦ t ^ 2` on `(0, ∞)` is `t⁻¹`. -/
theorem growthInv_sq_zero {t : ℝ} (ht : 0 < t) :
    growthInv isGrowthRate_sq_zero t = t⁻¹ := by
  have ht_ray : t ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr ht)
  have hinv : t⁻¹ ∈ openRay (0 : WithBot ℝ) :=
    mem_openRay.mpr (WithBot.coe_lt_coe.mpr (inv_pos.mpr ht))
  refine isGrowthRate_sq_zero.injOn (growthInv_mem _ _) hinv ?_
  rw [apply_growthInv isGrowthRate_sq_zero ht_ray]
  ring

/-- Division in the growth group attached to `t ↦ t ^ 2` on `(0, ∞)` is `t / s`. -/
theorem growthDiv_sq_zero {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    growthDiv isGrowthRate_sq_zero t s = t / s := by
  rw [growthDiv_def, growthInv_sq_zero hs, growthMul_sq_zero ht (inv_pos.mpr hs), div_eq_mul_inv]

/-- Integer powers in the growth group attached to `t ↦ t ^ 2` on `(0, ∞)` are `t ^ k`. -/
theorem growthZPow_sq_zero (k : ℤ) {t : ℝ} (ht : 0 < t) :
    growthZPow isGrowthRate_sq_zero k t = t ^ k := by
  have ht_ray : t ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr ht)
  have hpow : t ^ k ∈ openRay (0 : WithBot ℝ) :=
    mem_openRay.mpr (WithBot.coe_lt_coe.mpr (zpow_pos ht k))
  refine isGrowthRate_sq_zero.injOn (growthZPow_mem _ _ _) hpow ?_
  rw [apply_growthZPow isGrowthRate_sq_zero k ht_ray,
    ← zpow_natCast t 2, ← zpow_natCast (t ^ k) 2, ← zpow_mul, ← zpow_mul, mul_comm]

/-- Positive witness: `t ↦ t ^ 2` is a differentiable growth rate on `(0, ∞)`. -/
theorem isDiffGrowthRate_sq_zero : IsDiffGrowthRate (0 : WithBot ℝ) (fun t ↦ t ^ 2) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ t ^ 2) := differentiable_id.pow 2
  refine ⟨isGrowthRate_sq_zero, hdiff.differentiableOn, fun t ht ↦ ?_⟩
  have ht' : 0 < t := by simpa [WithBot.coe_zero] using ht
  have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  rw [hd.deriv]
  exact mul_ne_zero two_ne_zero ht'.ne'

/-- Derivative witness: for `h(t) = t ^ 2` on `(0, ∞)`, left-multiplication by `T > 0` has
derivative `T` at `t > 0`. -/
theorem hasDerivAt_growthMul_const_sq_zero {t T : ℝ} (ht : 0 < t) (hT : 0 < T) :
    HasDerivAt (fun u ↦ growthMul isGrowthRate_sq_zero u T) T t := by
  have ht_ray : t ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr ht)
  have hT_ray : T ∈ openRay (0 : WithBot ℝ) := mem_openRay.mpr (WithBot.coe_lt_coe.mpr hT)
  have hres := isDiffGrowthRate_sq_zero.hasDerivAt_growthMul_const ht_ray hT_ray
  have hd_t : deriv (fun u : ℝ ↦ u ^ 2) t = 2 * t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t)
    exact h1.deriv
  have hd_mul : deriv (fun u : ℝ ↦ u ^ 2) (growthMul isGrowthRate_sq_zero t T) = 2 * (t * T) := by
    rw [growthMul_sq_zero ht hT]
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (t * T)) (t * T) := by
      simpa using (hasDerivAt_pow 2 (t * T))
    exact h1.deriv
  rw [hd_t, hd_mul] at hres
  have hval : 2 * t * T ^ 2 / (2 * (t * T)) = T := by
    field_simp [ht.ne', hT.ne']
  rw [hval] at hres
  exact hres

/-- Positive witness: `t ↦ Real.exp (t ^ 3)` is a growth rate on `ℝ` (even though its derivative
vanishes at `0`). -/
theorem isGrowthRate_exp_cube : IsGrowthRate ⊥ (fun t : ℝ ↦ Real.exp (t ^ 3)) := by
  have hcube_mono : StrictMono (fun t : ℝ ↦ t ^ 3) := Odd.strictMono_pow (by decide)
  have hmono : StrictMono (fun t : ℝ ↦ Real.exp (t ^ 3)) := Real.exp_strictMono.comp hcube_mono
  rw [isGrowthRate_iff]
  refine ⟨hmono.strictMonoOn _, fun t _ ↦ Real.exp_pos _, hmono.injective.injOn, fun y hy ↦ ?_⟩
  let M : ℝ := |Real.log y| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have hM_le : M ≤ M ^ 3 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ M) (by linarith : 0 ≤ M - 1)]
  have hlo : (-M) ^ 3 ≤ Real.log y := by
    have hlog : -M ≤ Real.log y := neg_le.mp (neg_le_abs (Real.log y) |>.trans (by linarith))
    have hcube_neg : (-M) ^ 3 = -(M ^ 3) := by ring
    linarith
  have hhi : Real.log y ≤ M ^ 3 := (le_abs_self (Real.log y)).trans (by linarith)
  have hivt := intermediate_value_Icc (show (-M) ≤ M by linarith)
    ((continuous_pow 3).continuousOn) ⟨hlo, hhi⟩
  rcases hivt with ⟨t, _, ht⟩
  refine ⟨t, by simp, ?_⟩
  dsimp only at ht ⊢
  rw [ht, Real.exp_log hy]

/-- Negative witness: `t ↦ Real.exp (t ^ 3)` is a growth rate on `ℝ`, yet fails
`IsDiffGrowthRate ⊥` because its derivative vanishes at `t = 0`. -/
theorem not_isDiffGrowthRate_exp_cube : ¬ IsDiffGrowthRate ⊥ (fun t : ℝ ↦ Real.exp (t ^ 3)) := by
  intro hh
  have hne : deriv (fun t : ℝ ↦ Real.exp (t ^ 3)) 0 ≠ 0 := hh.deriv_ne_zero (by simp)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 3))
      (Real.exp ((0 : ℝ) ^ 3) * (3 * (0 : ℝ) ^ 2)) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).exp
  rw [hd.deriv] at hne
  exact hne (by simp)

end Witnesses

end PaperLib.Dynamics
