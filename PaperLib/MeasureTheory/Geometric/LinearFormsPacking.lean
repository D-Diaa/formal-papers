module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.MeasureTheory.Group.AddCircle

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Linear Forms, Torus Resonant Sets, and Multi-Round Vitali Packing

Systems of linear forms on the unit cube $[0, 1]^{nm}$ in $\mathbb{R}^{nm}$, torus resonant sets
and $\limsup$ sets over integer vectors $q \in \mathbb{Z}^n$, zero-extended gauge evaluation
`MeasureTheory.gaugeAtZero`, affine resonant-plane projections, $(6\rho)$-separated plane grids,
and multi-round Vitali packing for systems of linear forms.

## Main declarations

- `MeasureTheory.linFormSupNorm`, `MeasureTheory.linFormSupNorm_def`,
  `MeasureTheory.linFormSupNorm_eq_zero_iff`, `MeasureTheory.one_le_linFormSupNorm_iff`,
  `MeasureTheory.natAbs_le_linFormSupNorm`, `MeasureTheory.exists_natAbs_eq_linFormSupNorm`
- `MeasureTheory.linFormMul`, `MeasureTheory.linFormMul_def`, `MeasureTheory.linFormMul_apply`
- `MeasureTheory.linFormTorusProj`, `MeasureTheory.linFormTorusProj_def`,
  `MeasureTheory.linFormTorusProj_apply`
- `MeasureTheory.linFormResonantSet`, `MeasureTheory.linFormResonantSet_def`,
  `MeasureTheory.mem_linFormResonantSet_iff`
- `MeasureTheory.linFormLimsupSet`, `MeasureTheory.linFormLimsupSet_def`,
  `MeasureTheory.mem_linFormLimsupSet_iff_frequently`, `MeasureTheory.mem_linFormLimsupSet_iff`
- `MeasureTheory.gaugeAtZero`, `MeasureTheory.gaugeAtZero_def`,
  `MeasureTheory.gaugeAtZero_of_pos`, `MeasureTheory.gaugeAtZero_of_nonpos`
- `MeasureTheory.LinFormDivCtx`, `MeasureTheory.LinFormVitaliBall`,
  `MeasureTheory.LinFormVitaliBallOk`, `MeasureTheory.LinFormVitaliIdx`,
  `MeasureTheory.linFormRoundExclusion`, `MeasureTheory.LinFormDivCtx.multi_rounds`
- `MeasureTheory.exists_linFormShell_cover`
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Linear Forms, Resonant Sets, and Torus Limsup Sets -/

section LinFormBasics

/-- Supremum norm $|q|_\infty := \max_{i} |q_i|$ of an integer vector $q \in \mathbb{Z}^n$. -/
def linFormSupNorm {n : ℕ} (q : Fin n → ℤ) : ℕ := Finset.univ.sup fun i ↦ (q i).natAbs
/-- Definitional unfolding of `MeasureTheory.linFormSupNorm`. -/
theorem linFormSupNorm_def {n : ℕ} (q : Fin n → ℤ) :
    linFormSupNorm q = Finset.univ.sup fun i ↦ (q i).natAbs := rfl
/-- The supremum norm of the zero integer vector is `0`. -/
@[simp] theorem linFormSupNorm_zero (n : ℕ) : linFormSupNorm (0 : Fin n → ℤ) = 0 := by
  simp [linFormSupNorm_def]
/-- The supremum norm of an integer vector vanishes iff the vector is zero. -/
@[simp, grind =] theorem linFormSupNorm_eq_zero_iff {n : ℕ} {q : Fin n → ℤ} :
    linFormSupNorm q = 0 ↔ q = 0 := by simp [linFormSupNorm_def, Finset.sup_eq_zero, funext_iff]
/-- Equivalence between `1 ≤ linFormSupNorm q` and `q ≠ 0`. -/
theorem one_le_linFormSupNorm_iff {n : ℕ} {q : Fin n → ℤ} : 1 ≤ linFormSupNorm q ↔ q ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, linFormSupNorm_eq_zero_iff]
/-- Coordinatewise bound `|q i| ≤ linFormSupNorm q`. -/
theorem natAbs_le_linFormSupNorm {n : ℕ} (q : Fin n → ℤ) (i : Fin n) :
    (q i).natAbs ≤ linFormSupNorm q := Finset.le_sup (f := fun j ↦ (q j).natAbs) (Finset.mem_univ i)
/-- Attainment of `linFormSupNorm q` at some coordinate when `1 ≤ n`. -/
theorem exists_natAbs_eq_linFormSupNorm {n : ℕ} (hn : 1 ≤ n) (q : Fin n → ℤ) :
    ∃ i : Fin n, (q i).natAbs = linFormSupNorm q := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun j ↦ (q j).natAbs
  exact ⟨i, hi.symm⟩

/-- Action of a linear form $q \in \mathbb{Z}^n$ on a matrix $x \in \mathbb{R}^{n \times m}$,
sending $x$ to $( \sum_{i} q_i x_{i, j} )_{j \in \mathrm{Fin}\, m} \in \mathbb{R}^m$. -/
def linFormMul {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ i : Fin n, (q i : ℝ) * x (i, j)
/-- Definitional unfolding of `MeasureTheory.linFormMul`. -/
theorem linFormMul_def {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    linFormMul q x = fun j ↦ ∑ i : Fin n, (q i : ℝ) * x (i, j) := rfl
/-- Coordinate evaluation of `MeasureTheory.linFormMul`. -/
@[simp, grind =]
theorem linFormMul_apply {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) (j : Fin m) :
    linFormMul q x j = ∑ i : Fin n, (q i : ℝ) * x (i, j) := rfl

/-- Projection of $q x \in \mathbb{R}^m$ onto the $m$-torus $(\mathbb{R}/\mathbb{Z})^m$. -/
noncomputable def linFormTorusProj {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    Fin m → UnitAddCircle := fun j ↦ (linFormMul q x j : UnitAddCircle)
/-- Definitional unfolding of `MeasureTheory.linFormTorusProj`. -/
theorem linFormTorusProj_def {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) :
    linFormTorusProj q x = fun j ↦ (linFormMul q x j : UnitAddCircle) := rfl
/-- Coordinate evaluation of `MeasureTheory.linFormTorusProj`. -/
@[simp, grind =]
theorem linFormTorusProj_apply {n m : ℕ} (q : Fin n → ℤ) (x : Fin n × Fin m → ℝ) (j : Fin m) :
    linFormTorusProj q x j = (linFormMul q x j : UnitAddCircle) := rfl
/-- Continuity of `MeasureTheory.linFormMul`. -/
theorem continuous_linFormMul {n m : ℕ} (q : Fin n → ℤ) :
    Continuous (linFormMul (n := n) (m := m) q) := by
  refine continuous_pi fun j ↦ ?_; simp only [linFormMul_apply]; fun_prop
/-- Continuity of `MeasureTheory.linFormTorusProj`. -/
theorem continuous_linFormTorusProj {n m : ℕ} (q : Fin n → ℤ) :
    Continuous (linFormTorusProj (n := n) (m := m) q) :=
  continuous_pi fun j ↦
    continuous_quotient_mk'.comp ((continuous_apply j).comp (continuous_linFormMul q))
/-- Measurability of `MeasureTheory.linFormTorusProj`. -/
theorem measurable_linFormTorusProj {n m : ℕ} (q : Fin n → ℤ) :
    Measurable (linFormTorusProj (n := n) (m := m) q) := (continuous_linFormTorusProj q).measurable

/-- Resonant set in $[0, 1]^{nm}$ associated to $q \in \mathbb{Z}^n$ and target torus set
$B \subseteq (\mathbb{R}/\mathbb{Z})^m$. -/
noncomputable def linFormResonantSet (n m : ℕ) (q : Fin n → ℤ)
    (B : Set (Fin m → UnitAddCircle)) : Set (Fin n × Fin m → ℝ) :=
  Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∩ linFormTorusProj q ⁻¹' B
/-- Definitional unfolding of `MeasureTheory.linFormResonantSet`. -/
theorem linFormResonantSet_def (n m : ℕ) (q : Fin n → ℤ) (B : Set (Fin m → UnitAddCircle)) :
    linFormResonantSet n m q B =
      Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∩ linFormTorusProj q ⁻¹' B := rfl
/-- Membership characterization for `MeasureTheory.linFormResonantSet`. -/
@[simp, grind =]
theorem mem_linFormResonantSet_iff {n m : ℕ} {q : Fin n → ℤ}
    {B : Set (Fin m → UnitAddCircle)} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormResonantSet n m q B ↔
      x ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∧ linFormTorusProj q x ∈ B := Iff.rfl
/-- Inclusion `linFormResonantSet n m q B ⊆ Set.Icc 0 1`. -/
theorem linFormResonantSet_subset_Icc (n m : ℕ) (q : Fin n → ℤ) (B : Set (Fin m → UnitAddCircle)) :
    linFormResonantSet n m q B ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 := inter_subset_left
/-- Monotonicity of `linFormResonantSet` in the target torus set. -/
theorem linFormResonantSet_mono {n m : ℕ} {q : Fin n → ℤ} {B₁ B₂ : Set (Fin m → UnitAddCircle)}
    (hB : B₁ ⊆ B₂) : linFormResonantSet n m q B₁ ⊆ linFormResonantSet n m q B₂ :=
  inter_subset_inter_right _ (preimage_mono hB)
/-- Measurability of `linFormResonantSet` for measurable torus targets. -/
theorem measurableSet_linFormResonantSet {n m : ℕ} (q : Fin n → ℤ) {B : Set (Fin m → UnitAddCircle)}
    (hB : MeasurableSet B) : MeasurableSet (linFormResonantSet n m q B) :=
  measurableSet_Icc.inter (hB.preimage (measurable_linFormTorusProj q))

/-- The linear-form $\limsup$ set in $[0, 1]^{nm}$ associated to a sequence of torus targets
$\Psi : \mathbb{N} \to \mathcal{P}((\mathbb{R}/\mathbb{Z})^m)$ indexed by $|q|_\infty$. -/
noncomputable def linFormLimsupSet (n m : ℕ) (Ψ : ℕ → Set (Fin m → UnitAddCircle)) :
    Set (Fin n × Fin m → ℝ) :=
  ⋂ Q : ℕ, ⋃ (q : Fin n → ℤ) (_ : max 1 Q ≤ linFormSupNorm q),
    linFormResonantSet n m q (Ψ (linFormSupNorm q))
/-- Definitional unfolding of `MeasureTheory.linFormLimsupSet`. -/
theorem linFormLimsupSet_def (n m : ℕ) (Ψ : ℕ → Set (Fin m → UnitAddCircle)) :
    linFormLimsupSet n m Ψ = ⋂ Q : ℕ, ⋃ (q : Fin n → ℤ) (_ : max 1 Q ≤ linFormSupNorm q),
      linFormResonantSet n m q (Ψ (linFormSupNorm q)) := rfl
/-- Every linear-form $\limsup$ set is contained in $[0, 1]^{nm}$. -/
theorem linFormLimsupSet_subset_Icc (n m : ℕ) (Ψ : ℕ → Set (Fin m → UnitAddCircle)) :
    linFormLimsupSet n m Ψ ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 :=
  (iInter_subset _ 0).trans (iUnion₂_subset fun _ _ ↦ linFormResonantSet_subset_Icc n m _ _)
/-- Monotonicity of `linFormLimsupSet` in the torus target family. -/
theorem linFormLimsupSet_mono {n m : ℕ} {Ψ₁ Ψ₂ : ℕ → Set (Fin m → UnitAddCircle)}
    (hΨ : ∀ k, Ψ₁ k ⊆ Ψ₂ k) : linFormLimsupSet n m Ψ₁ ⊆ linFormLimsupSet n m Ψ₂ :=
  iInter_mono fun _ ↦ iUnion₂_mono fun _ _ ↦ linFormResonantSet_mono (hΨ _)
/-- Measurability of `linFormLimsupSet` when all target sets are measurable. -/
theorem measurableSet_linFormLimsupSet {n m : ℕ} {Ψ : ℕ → Set (Fin m → UnitAddCircle)}
    (hΨ : ∀ k, MeasurableSet (Ψ k)) : MeasurableSet (linFormLimsupSet n m Ψ) :=
  MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iUnion fun _ ↦ measurableSet_linFormResonantSet _ (hΨ _)
/-- Equivalence between membership in `linFormLimsupSet` and frequent hitting along supremum-norm
shells `linFormSupNorm q = k`. -/
theorem mem_linFormLimsupSet_iff_frequently {n m : ℕ}
    {Ψ : ℕ → Set (Fin m → UnitAddCircle)} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormLimsupSet n m Ψ ↔
      ∃ᶠ k in Filter.atTop, ∃ q : Fin n → ℤ,
        linFormSupNorm q = k ∧ x ∈ linFormResonantSet n m q (Ψ k) := by
  simp only [linFormLimsupSet_def, mem_iInter, mem_iUnion, exists_prop, Filter.frequently_atTop]
  refine ⟨fun hx Q ↦ ?_, fun hx Q ↦ ?_⟩
  · obtain ⟨q, hq, hxq⟩ := hx (max 1 Q)
    exact ⟨linFormSupNorm q, (le_max_right 1 Q).trans ((le_max_right 1 _).trans hq), q, rfl, hxq⟩
  · obtain ⟨_, hk, q, rfl, hxq⟩ := hx (max 1 Q); exact ⟨q, hk, hxq⟩

private lemma finite_linFormSupNorm_le (n Q : ℕ) : {q : Fin n → ℤ | linFormSupNorm q ≤ Q}.Finite :=
  (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-(Q : ℤ)) Q).subset fun q hq i ↦ abs_le.mp <| by
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr ((natAbs_le_linFormSupNorm q i).trans hq)

/-- Characterization of `linFormLimsupSet` in terms of infinitely many nonzero resonant integer
vectors `q : Fin n → ℤ`. -/
theorem mem_linFormLimsupSet_iff {n m : ℕ} {Ψ : ℕ → Set (Fin m → UnitAddCircle)}
    {x : Fin n × Fin m → ℝ} :
    x ∈ linFormLimsupSet n m Ψ ↔
      {q : Fin n → ℤ | q ≠ 0 ∧ x ∈ linFormResonantSet n m q (Ψ (linFormSupNorm q))}.Infinite := by
  refine ⟨fun hx hfin ↦ ?_, fun hinf ↦ ?_⟩
  · let M := hfin.toFinset.sup linFormSupNorm
    obtain ⟨_, hk, q, rfl, hxq⟩ :=
      (Filter.frequently_atTop.mp (mem_linFormLimsupSet_iff_frequently.mp hx)) (M + 1)
    have hle := Finset.le_sup (f := linFormSupNorm)
      (hfin.mem_toFinset.mpr ⟨one_le_linFormSupNorm_iff.mp (by omega), hxq⟩)
    omega
  · rw [mem_linFormLimsupSet_iff_frequently, Filter.frequently_atTop]; intro Q
    obtain ⟨q, hq_mem, hq_not⟩ := (hinf.sdiff (finite_linFormSupNorm_le n Q)).nonempty
    exact ⟨linFormSupNorm q, (not_le.mp (by simpa using hq_not)).le, q, rfl, hq_mem.2⟩

/-- Zero-extended gauge returning `g r` for `0 < r` and `0` for `r ≤ 0`. -/
noncomputable def gaugeAtZero (g : ℝ → ℝ) (r : ℝ) : ℝ := if 0 < r then g r else 0
/-- Definitional unfolding of `MeasureTheory.gaugeAtZero`. -/
theorem gaugeAtZero_def (g : ℝ → ℝ) (r : ℝ) : gaugeAtZero g r = if 0 < r then g r else 0 := rfl
/-- Positive-argument evaluation of `MeasureTheory.gaugeAtZero`. -/
@[simp, grind =] theorem gaugeAtZero_of_pos (g : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    gaugeAtZero g r = g r := by simp [gaugeAtZero_def, hr]
/-- Nonpositive-argument evaluation of `MeasureTheory.gaugeAtZero`. -/
@[simp, grind =] theorem gaugeAtZero_of_nonpos (g : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) :
    gaugeAtZero g r = 0 := by simp [gaugeAtZero_def, not_lt.mpr hr]
/-- Zero evaluation of `MeasureTheory.gaugeAtZero`. -/
theorem gaugeAtZero_zero (g : ℝ → ℝ) : gaugeAtZero g 0 = 0 := gaugeAtZero_of_nonpos g le_rfl

end LinFormBasics

/-! ### Torus Lifting, Resonant Plane Projections, and Grid Geometry -/

section ResonantGeometry

/-- Lebesgue volume of `[0, 1]^{nm}` equals `1`. -/
theorem volume_Icc_zero_one {n m : ℕ} : volume (Set.Icc (0 : Fin n × Fin m → ℝ) 1) = 1 := by
  have heq : Set.Icc (0 : Fin n × Fin m → ℝ) 1 =
      Set.pi Set.univ fun _ : Fin n × Fin m ↦ Set.Icc (0 : ℝ) 1 := by ext x; simp [Pi.le_def]
  rw [heq, volume_pi_pi]; simp [Real.volume_Icc]
private lemma volume_pi_ball_nm {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_ball x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
private lemma volume_pi_closedBall_nm {n m : ℕ} (x : Fin n × Fin m → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal ((2 * r) ^ (n * m)) := by
  rw [Real.volume_pi_closedBall x hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
/-- Ambient `nm`-dimensional Hausdorff measure of `[0, 1]^{nm}` equals `1`. -/
theorem gaugeHausdorffMeasure_rpow_dim_Icc {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    gaugeHausdorffMeasure (fun r : ℝ ↦ r ^ ((n * m : ℕ) : ℝ))
      (Set.Icc (0 : Fin n × Fin m → ℝ) 1) = 1 := by
  rw [gaugeHausdorffMeasure_rpow (by positivity), show ((n * m : ℕ) : ℝ) =
      (Fintype.card (Fin n × Fin m) : ℝ) by simp [Fintype.card_prod, Fintype.card_fin],
    hausdorffMeasure_pi_real, volume_Icc_zero_one]
/-- Every ball centered in `[0, 1]^{nm}` contains a shifted subball inside `[0, 1]^{nm}`. -/
theorem exists_shifted_ball_subset_Icc {n m : ℕ} {c_L : Fin n × Fin m → ℝ}
    (hc : c_L ∈ Set.Icc (0 : Fin n × Fin m → ℝ) 1) {r_L : ℝ} (hr_L : 0 < r_L) (hr_le : r_L ≤ 1) :
    ∃ c' : Fin n × Fin m → ℝ, Metric.closedBall c' (r_L / 4) ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 ∧
      Metric.closedBall c' (r_L / 4) ⊆ Metric.closedBall c_L (r_L / 2) := by
  let c' : Fin n × Fin m → ℝ := fun k ↦ if c_L k ≤ 1 / 2 then c_L k + r_L / 4 else c_L k - r_L / 4
  refine ⟨c', fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have hwi := (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw)
    rw [Set.mem_Icc]; constructor <;> intro k <;> simp only [Pi.zero_apply, Pi.one_apply] <;> {
      have hk := abs_le.mp (by simpa [Real.dist_eq] using hwi k)
      have hc0 : 0 ≤ c_L k := hc.1 k; have hc1 : c_L k ≤ 1 := hc.2 k
      dsimp only [c'] at hk; split_ifs at hk <;> linarith }
  · rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]; intro k
    have hwi := abs_le.mp (by simpa [Real.dist_eq] using
      (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hw) k)
    rw [Real.dist_eq, abs_le]; dsimp only [c'] at hwi; split_ifs at hwi <;> constructor <;> linarith

/-- Every element of `UnitAddCircle` lifts to a real number in `[-1/2, 1/2]`. -/
theorem exists_real_abs_le_half_coe_eq (u : UnitAddCircle) :
    ∃ t : ℝ, |t| ≤ 1 / 2 ∧ (t : UnitAddCircle) = u := by
  rcases QuotientAddGroup.mk_surjective u with ⟨t₀, rfl⟩
  refine ⟨t₀ - round t₀, abs_sub_round t₀, ?_⟩
  rw [AddCircle.coe_sub, sub_eq_self, QuotientAddGroup.eq_zero_iff]; exact ⟨round t₀, by simp⟩
/-- Torus distance `< R` lifts to an integer shift within `< R` in `ℝ`. -/
theorem exists_int_abs_sub_lt_of_dist_addCircle_lt {x t R : ℝ}
    (h : dist (x : UnitAddCircle) (t : UnitAddCircle) < R) : ∃ p : ℤ, |x - (t + p)| < R := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq] at h
  exact ⟨round (x - t), by rwa [show x - (t + (round (x - t) : ℝ)) = (x - t) - round (x - t) by
    ring]⟩
/-- Real proximity modulo `ℤ` implies torus proximity on `UnitAddCircle`. -/
theorem dist_addCircle_lt_of_abs_sub_lt {x t R : ℝ} {p : ℤ} (h : |x - (t + p)| < R) :
    dist (x : UnitAddCircle) (t : UnitAddCircle) < R := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
  exact (round_le (x - t) p).trans_lt (by rwa [show (x - t) - (p : ℝ) = x - (t + p) by ring])

/-- Coordinate projection onto the affine resonant plane `q x = c_hat + p` along `i₀`. -/
noncomputable def linFormPlaneLift {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (x : Fin n × Fin m → ℝ) : Fin n × Fin m → ℝ :=
  fun (i, j) ↦
    if i = i₀ then
      (c_hat j + (p j : ℝ) - ∑ i' ∈ Finset.univ.erase i₀, (q i' : ℝ) * x (i', j)) / (q i₀ : ℝ)
    else x (i, j)
/-- Definitional unfolding of `MeasureTheory.linFormPlaneLift`. -/
theorem linFormPlaneLift_def {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (x : Fin n × Fin m → ℝ) :
    linFormPlaneLift q i₀ c_hat p x = fun (i, j) ↦
      if i = i₀ then
        (c_hat j + (p j : ℝ) -
          ∑ i' ∈ Finset.univ.erase i₀, (q i' : ℝ) * x (i', j)) / (q i₀ : ℝ)
      else x (i, j) := rfl
/-- Evaluation of `MeasureTheory.linFormPlaneLift` along the solved row `i₀`. -/
@[simp] theorem linFormPlaneLift_apply_of_eq {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (x : Fin n × Fin m → ℝ) (j : Fin m) :
    linFormPlaneLift q i₀ c_hat p x (i₀, j) =
      (c_hat j + (p j : ℝ) -
        ∑ i' ∈ Finset.univ.erase i₀, (q i' : ℝ) * x (i', j)) / (q i₀ : ℝ) := by
  simp [linFormPlaneLift_def]
/-- Evaluation of `MeasureTheory.linFormPlaneLift` on rows `i ≠ i₀`. -/
@[simp] theorem linFormPlaneLift_apply_of_ne {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (x : Fin n × Fin m → ℝ)
    {i : Fin n} (hi : i ≠ i₀) (j : Fin m) :
    linFormPlaneLift q i₀ c_hat p x (i, j) = x (i, j) := by simp [linFormPlaneLift_def, hi]
/-- Evaluation of `linFormMul q` on `linFormPlaneLift`. -/
theorem linFormMul_linFormPlaneLift {n m : ℕ} {q : Fin n → ℤ} {i₀ : Fin n}
    (hq : q i₀ ≠ 0) (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (x : Fin n × Fin m → ℝ) (j : Fin m) :
    linFormMul q (linFormPlaneLift q i₀ c_hat p x) j = c_hat j + p j := by
  have hqR : (q i₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  rw [linFormMul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    linFormPlaneLift_apply_of_eq, mul_div_cancel₀ _ hqR]
  have hrest : ∑ i ∈ Finset.univ.erase i₀,
      (q i : ℝ) * linFormPlaneLift q i₀ c_hat p x (i, j) =
      ∑ i ∈ Finset.univ.erase i₀, (q i : ℝ) * x (i, j) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [linFormPlaneLift_apply_of_ne _ _ _ _ _ (Finset.ne_of_mem_erase hi)]
  rw [hrest]; ring
/-- Distance bound from `x` to `linFormPlaneLift q i₀ c_hat p x`. -/
theorem dist_linFormPlaneLift_lt {n m Q : ℕ} {q : Fin n → ℤ} {i₀ : Fin n}
    (hQ : 1 ≤ Q) (hi₀ : (q i₀).natAbs = Q) (c_hat : Fin m → ℝ) (p : Fin m → ℤ)
    {x : Fin n × Fin m → ℝ} {R : ℝ} (hRpos : 0 < R)
    (hR : ∀ j : Fin m, |linFormMul q x j - (c_hat j + p j)| < R) :
    dist x (linFormPlaneLift q i₀ c_hat p x) < R / Q := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqi₀ : |(q i₀ : ℝ)| = Q := by rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀]; norm_cast
  have hqR : (q i₀ : ℝ) ≠ 0 :=
    Int.cast_ne_zero.mpr (by intro h; rw [h, Int.natAbs_zero] at hi₀; omega)
  rw [dist_pi_lt_iff (div_pos hRpos hQpos)]; rintro ⟨i, j⟩
  by_cases hi : i = i₀
  · subst hi; rw [Real.dist_eq, linFormPlaneLift_apply_of_eq]
    have hnum : x (i, j) - (c_hat j + (p j : ℝ) -
        ∑ i' ∈ Finset.univ.erase i, (q i' : ℝ) * x (i', j)) / (q i : ℝ) =
        (linFormMul q x j - (c_hat j + p j)) / (q i : ℝ) := by
      rw [linFormMul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; field_simp [hqR]; ring
    rw [hnum, abs_div, hqi₀]; exact div_lt_div_of_pos_right (hR j) hQpos
  · rw [Real.dist_eq, linFormPlaneLift_apply_of_ne _ _ _ _ _ hi, sub_self, abs_zero]
    exact div_pos hRpos hQpos

private lemma linFormPlaneLift_sub_coord_le {n m Q : ℕ} {q : Fin n → ℤ} {i₀ : Fin n}
    (hQ : 1 ≤ Q) (hsup : linFormSupNorm q = Q) (hi₀ : (q i₀).natAbs = Q)
    {w z : Fin n × Fin m → ℝ} {c_hat : Fin m → ℝ} {p : Fin m → ℤ}
    (hw : ∀ j : Fin m, linFormMul q w j = c_hat j + p j)
    (hz : ∀ j : Fin m, linFormMul q z j = c_hat j + p j)
    {L : ℝ} (hL : ∀ i : Fin n, i ≠ i₀ → ∀ j : Fin m, |z (i, j) - w (i, j)| ≤ L) (j : Fin m) :
    |z (i₀, j) - w (i₀, j)| ≤ ((n - 1 : ℕ) : ℝ) * L := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqi₀ : |(q i₀ : ℝ)| = Q := by rw [← Int.cast_abs, ← Int.natCast_natAbs, hi₀]; norm_cast
  have hsum_eq : (q i₀ : ℝ) * (z (i₀, j) - w (i₀, j)) =
      -∑ i ∈ Finset.univ.erase i₀, (q i : ℝ) * (z (i, j) - w (i, j)) := by
    have h0 : linFormMul q z j - linFormMul q w j = 0 := by rw [hz j, hw j, sub_self]
    simp only [linFormMul_apply, ← Finset.sum_sub_distrib, ← mul_sub] at h0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0; linarith
  refine le_of_mul_le_mul_left ?_ hQpos
  calc Q * |z (i₀, j) - w (i₀, j)|
      = |∑ i ∈ Finset.univ.erase i₀, (q i : ℝ) * (z (i, j) - w (i, j))| := by
        rw [← hqi₀, ← abs_mul, hsum_eq, abs_neg]
    _ ≤ ∑ i ∈ Finset.univ.erase i₀, |(q i : ℝ) * (z (i, j) - w (i, j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase i₀, (Q : ℝ) * L := Finset.sum_le_sum fun i hi ↦ by
        rw [abs_mul]
        have hqi : |(q i : ℝ)| ≤ Q := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
          exact_mod_cast natAbs_le_linFormSupNorm q i
        exact mul_le_mul hqi (hL i (Finset.ne_of_mem_erase hi) j) (abs_nonneg _) hQpos.le
    _ = Q * (((n - 1 : ℕ) : ℝ) * L) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring

/-- Closed ball around an affine resonant point lies in `linFormResonantSet`. -/
theorem closedBall_subset_linFormResonantSet_ball {n m Q : ℕ}
    {q : Fin n → ℤ} (hQ : 1 ≤ Q) (hsup : linFormSupNorm q = Q)
    {c : Fin m → UnitAddCircle} {c_hat : Fin m → ℝ}
    (hc : ∀ j : Fin m, (c_hat j : UnitAddCircle) = c j)
    {p : Fin m → ℤ} {w : Fin n × Fin m → ℝ}
    (hw : ∀ j : Fin m, linFormMul q w j = c_hat j + p j)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 < R) (hbound : (n : ℝ) * Q * ρ < R)
    (hIcc : Metric.closedBall w ρ ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1) :
    Metric.closedBall w ρ ⊆ linFormResonantSet n m q (Metric.ball c R) := fun y hy ↦ by
  refine ⟨hIcc hy, ?_⟩
  rw [mem_preimage, Metric.mem_ball, dist_pi_lt_iff hR]; intro j
  rw [linFormTorusProj_apply, ← hc j]; refine dist_addCircle_lt_of_abs_sub_lt (p := p j) ?_
  have hyw : ∀ i : Fin n, |y (i, j) - w (i, j)| ≤ ρ := fun i ↦ by
    simpa [Real.dist_eq] using (dist_pi_le_iff hρ).mp (Metric.mem_closedBall.mp hy) (i, j)
  have hdiff : linFormMul q y j - (c_hat j + p j) =
      ∑ i : Fin n, (q i : ℝ) * (y (i, j) - w (i, j)) := by
    rw [← hw j, linFormMul_apply, linFormMul_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc |linFormMul q y j - (c_hat j + p j)|
      ≤ ∑ i : Fin n, |(q i : ℝ) * (y (i, j) - w (i, j))| := hdiff ▸ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (Q : ℝ) * ρ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; refine mul_le_mul ?_ (hyw i) (abs_nonneg _) (by positivity)
        rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
        exact_mod_cast natAbs_le_linFormSupNorm q i
    _ = (n : ℝ) * Q * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ < R := hbound

private noncomputable def linFormGridPt {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (w : Fin n × Fin m → ℝ) (L_g h : ℝ) {N : ℕ}
    (k : {i : Fin n // i ≠ i₀} × Fin m → Fin N) : Fin n × Fin m → ℝ :=
  linFormPlaneLift q i₀ c_hat p fun (i, j) ↦
    if hi : i = i₀ then w (i, j) else w (i, j) - L_g + (k (⟨i, hi⟩, j) : ℝ) * h

private lemma linFormGridPt_ne {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n) (c_hat : Fin m → ℝ)
    (p : Fin m → ℤ) (w : Fin n × Fin m → ℝ) (L_g h : ℝ) {N : ℕ}
    (k : {i : Fin n // i ≠ i₀} × Fin m → Fin N) {i : Fin n} (hi : i ≠ i₀) (j : Fin m) :
    linFormGridPt q i₀ c_hat p w L_g h k (i, j) = w (i, j) - L_g + (k (⟨i, hi⟩, j) : ℝ) * h := by
  simp [linFormGridPt, linFormPlaneLift_apply_of_ne, hi]

/-- Cardinality `m * (n - 1)` of free coordinates excluding row `i₀`. -/
theorem card_freeIdx {n m : ℕ} (i₀ : Fin n) :
    Fintype.card ({i : Fin n // i ≠ i₀} × Fin m) = m * (n - 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  have : Fintype.card {i : Fin n // i = i₀} = 1 := Fintype.card_unique
  rw [this, mul_comm]

private lemma linFormGridPt_dist_le {n m Q : ℕ} (hn : 1 ≤ n) {q : Fin n → ℤ} (hQ : 1 ≤ Q)
    (hsup : linFormSupNorm q = Q) {i₀ : Fin n} (hi₀ : (q i₀).natAbs = Q)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (w : Fin n × Fin m → ℝ)
    (hw : ∀ j : Fin m, linFormMul q w j = c_hat j + p j)
    {L_g h : ℝ} (hL : 0 ≤ L_g) (hh : 0 < h) (N : ℕ) (hN : N = Nat.floor (2 * L_g / h) + 1)
    (k : {i : Fin n // i ≠ i₀} × Fin m → Fin N) :
    dist (linFormGridPt q i₀ c_hat p w L_g h k) w ≤ (n : ℝ) * L_g := by
  have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
  have hz : ∀ j, linFormMul q (linFormGridPt q i₀ c_hat p w L_g h k) j = c_hat j + p j :=
    fun j ↦ linFormMul_linFormPlaneLift hqne c_hat p _ j
  have hfree : ∀ i : Fin n, i ≠ i₀ → ∀ j : Fin m,
      |linFormGridPt q i₀ c_hat p w L_g h k (i, j) - w (i, j)| ≤ L_g := fun i hi j ↦ by
    rw [linFormGridPt_ne _ _ _ _ _ _ _ _ hi]
    have hk_le : (k (⟨i, hi⟩, j) : ℝ) ≤ 2 * L_g / h :=
      (Nat.cast_le.mpr (by have := (k (⟨i, hi⟩, j)).isLt; omega)).trans
        (Nat.floor_le (div_nonneg (by linarith) hh.le))
    have hmul_le : (k (⟨i, hi⟩, j) : ℝ) * h ≤ 2 * L_g := by
      simpa [div_mul_cancel₀ _ hh.ne'] using mul_le_mul_of_nonneg_right hk_le hh.le
    have h0 : 0 ≤ (k (⟨i, hi⟩, j) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
    rw [show w (i, j) - L_g + (k (⟨i, hi⟩, j) : ℝ) * h - w (i, j) =
      (k (⟨i, hi⟩, j) : ℝ) * h - L_g by ring, abs_le]; constructor <;> linarith
  rw [dist_pi_le_iff (mul_nonneg (Nat.cast_nonneg _) hL)]; rintro ⟨i, j⟩; rw [Real.dist_eq]
  by_cases hi : i = i₀
  · subst hi; exact (linFormPlaneLift_sub_coord_le hQ hsup hi₀ hw hz hfree j).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hL)
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (hfree i hi j).trans (by nlinarith)

private lemma linFormGridPt_disjoint_three {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (w : Fin n × Fin m → ℝ) (L_g : ℝ) {ρ_c : ℝ}
    (hρc : 0 < ρ_c) {N : ℕ} {k₁ k₂ : {i : Fin n // i ≠ i₀} × Fin m → Fin N} (hne : k₁ ≠ k₂) :
    Disjoint (Metric.closedBall (linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₁) (3 * ρ_c))
      (Metric.closedBall (linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₂) (3 * ρ_c)) := by
  obtain ⟨⟨⟨i, hi⟩, j⟩, hk⟩ := Function.ne_iff.mp hne
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  have h1 : |x (i, j) - linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₁ (i, j)| ≤ 3 * ρ_c := by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₁) _
  have h2 : |x (i, j) - linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₂ (i, j)| ≤ 3 * ρ_c := by
    simpa [Real.dist_eq] using (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₂) _
  have hdiff : 1 ≤ |(k₁ (⟨i, hi⟩, j) : ℝ) - (k₂ (⟨i, hi⟩, j) : ℝ)| := by
    rcases Nat.lt_or_gt_of_ne (fun h ↦ hk (Fin.ext h)) with hlt | hgt
    · have : ((k₁ (⟨i, hi⟩, j) : ℕ) + 1 : ℝ) ≤ (k₂ (⟨i, hi⟩, j) : ℕ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((k₂ (⟨i, hi⟩, j) : ℕ) + 1 : ℝ) ≤ (k₁ (⟨i, hi⟩, j) : ℕ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hsep : 7 * ρ_c ≤ |linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₁ (i, j) -
      linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₂ (i, j)| := by
    rw [linFormGridPt_ne _ _ _ _ _ _ _ _ hi, linFormGridPt_ne _ _ _ _ _ _ _ _ hi,
      show w (i, j) - L_g + (k₁ (⟨i, hi⟩, j) : ℝ) * (7 * ρ_c) -
        (w (i, j) - L_g + (k₂ (⟨i, hi⟩, j) : ℝ) * (7 * ρ_c)) =
        ((k₁ (⟨i, hi⟩, j) : ℝ) - (k₂ (⟨i, hi⟩, j) : ℝ)) * (7 * ρ_c) by ring,
      abs_mul, abs_of_pos (mul_pos (by norm_num) hρc)]; nlinarith
  have htri := abs_sub_le (linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₁ (i, j)) (x (i, j))
    (linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k₂ (i, j))
  rw [abs_sub_comm _ (x (i, j))] at htri; linarith

private lemma linFormGridPt_meet_card_le {n m : ℕ} (q : Fin n → ℤ) (i₀ : Fin n)
    (c_hat : Fin m → ℝ) (p : Fin m → ℤ) (w : Fin n × Fin m → ℝ) (L_g : ℝ) {ρ_c : ℝ}
    (hρc : 0 < ρ_c) {N : ℕ} (y : Fin n × Fin m → ℝ) {ρ : ℝ} (hρ : ρ_c ≤ ρ)
    (Km : Finset ({i : Fin n // i ≠ i₀} × Fin m → Fin N))
    (hmeet : ∀ k ∈ Km, (Metric.closedBall (linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k) ρ_c ∩
      Metric.ball y ρ).Nonempty) :
    (Km.card : ℝ) ≤ (2 * ρ / ρ_c) ^ (m * (n - 1)) := by
  classical
  have hρ_pos : 0 < ρ := hρc.trans_le hρ
  let S : {i : Fin n // i ≠ i₀} × Fin m → Finset (Fin N) := fun α ↦ Finset.univ.filter fun a ↦
    |w (α.1.1, α.2) - L_g + (a : ℝ) * (7 * ρ_c) - y (α.1.1, α.2)| < ρ + ρ_c
  have hsub : Km ⊆ Fintype.piFinset S := fun k hk ↦ by
    obtain ⟨v, hvB, hvV⟩ := hmeet k hk
    refine Fintype.mem_piFinset.mpr fun α ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 : |v (α.1.1, α.2) - linFormGridPt q i₀ c_hat p w L_g (7 * ρ_c) k (α.1.1, α.2)| ≤ ρ_c :=
      by simpa [Real.dist_eq] using (dist_pi_le_iff hρc.le).mp (Metric.mem_closedBall.mp hvB) _
    have h2 : |v (α.1.1, α.2) - y (α.1.1, α.2)| < ρ := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hρ_pos).mp (Metric.mem_ball.mp hvV) _
    rw [linFormGridPt_ne _ _ _ _ _ _ _ _ α.1.2, abs_le] at h1; rw [abs_lt] at h2 ⊢
    constructor <;> linarith
  have hcoord : ∀ α, ((S α).card : ℝ) ≤ 2 * ρ / ρ_c := fun α ↦ by
    rcases (S α).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · let a_min := (S α).min' hne; let a_max := (S α).max' hne
      have hmin_mem := abs_lt.mp (Finset.mem_filter.mp ((S α).min'_mem hne)).2
      have hmax_mem := abs_lt.mp (Finset.mem_filter.mp ((S α).max'_mem hne)).2
      have hmin_le : a_min.1 ≤ a_max.1 := (S α).min'_le a_max ((S α).max'_mem hne)
      have hcard_le : (S α).card ≤ a_max.1 - a_min.1 + 1 := by
        have hsub_ico : (S α).image Fin.val ⊆ Finset.Icc a_min.1 a_max.1 := fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
          exact Finset.mem_Icc.mpr ⟨(S α).min'_le b hb, (S α).le_max' b hb⟩
        calc (S α).card = ((S α).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.Icc a_min.1 a_max.1).card := Finset.card_le_card hsub_ico
          _ = a_max.1 - a_min.1 + 1 := by rw [Nat.card_Icc]; omega
      have hdiff_div : ((a_max.1 - a_min.1 : ℕ) : ℝ) < ρ / ρ_c := by
        rw [Nat.cast_sub hmin_le, lt_div_iff₀ hρc]; nlinarith [hρ]
      have h1_le : (1 : ℝ) ≤ ρ / ρ_c := (one_le_div hρc).mpr hρ
      have hcast : ((S α).card : ℝ) ≤ ((a_max.1 - a_min.1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      rw [mul_div_assoc]; linarith
  calc (Km.card : ℝ) ≤ ((Fintype.piFinset S).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = ∏ α, ((S α).card : ℝ) := by simp [Fintype.card_piFinset]
    _ ≤ ∏ _α : {i : Fin n // i ≠ i₀} × Fin m, (2 * ρ / ρ_c) := by gcongr with α; exact hcoord α
    _ = (2 * ρ / ρ_c) ^ (m * (n - 1)) := by rw [Finset.prod_const, Finset.card_univ, card_freeIdx]

end ResonantGeometry

/-! ### Multi-Round Vitali Packing for Divergent-Ratio Linear Forms -/

section VitaliPacking

/-- Bundled parameters for the divergent-ratio linear-forms Vitali packing construction. -/
structure LinFormDivCtx (n m : ℕ) where
  hn : 1 ≤ n
  hm : 1 ≤ m
  /-- Target Hausdorff dimension function $f$. -/
  f : ℝ → ℝ
  /-- Reduced gauge function $g(r) = r^{-m(n-1)} f(r)$. -/
  g : ℝ → ℝ
  hf : IsDimensionFunction f
  hg : IsDimensionFunction g
  hg_eq : ∀ t : ℝ, 0 < t → g t = t ^ (-((m * (n - 1) : ℕ) : ℝ)) * f t
  hanti : AntitoneOn (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (Set.Ioi 0)
  hdiv : Filter.Tendsto (fun r : ℝ ↦ f r / r ^ ((n * m : ℕ) : ℝ)) (𝓝[>] 0) Filter.atTop
  /-- Sequence of torus ball centers $c_q \in (\mathbb{R}/\mathbb{Z})^m$. -/
  c : ℕ → Fin m → UnitAddCircle
  /-- Sequence of torus ball radii $r_q \ge 0$. -/
  r : ℕ → ℝ
  hr : ∀ q : ℕ, 0 ≤ r q
  /-- Chosen Euclidean representatives $\hat{c}_q \in \mathbb{R}^m$ of `c q`. -/
  cHat : ℕ → Fin m → ℝ
  hc_hat : ∀ q j, (cHat q j : UnitAddCircle) = c q j
  hfull : volume (linFormLimsupSet n m fun q ↦ Metric.ball (c q)
    (if r q = 0 then 0 else (q : ℝ) * (g (min (r q) (1 / 2) / q)) ^ ((1 : ℝ) / m))) = 1

/-- Scaled resonant thickness `min (r Q) (1/2) / Q`. -/
noncomputable def LinFormDivCtx.δ {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) : ℝ :=
  min (ctx.r Q) (1 / 2) / Q
/-- Transformed Vitali radius `g(δ_Q)^{1/m}`. -/
noncomputable def LinFormDivCtx.δg {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) : ℝ :=
  (ctx.g (ctx.δ Q)) ^ ((1 : ℝ) / m)
/-- Transformed torus target radius `Q * δg_Q`. -/
noncomputable def LinFormDivCtx.rTrans {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) : ℝ :=
  if ctx.r Q = 0 then 0 else (Q : ℝ) * ctx.δg Q
/-- Per-round Vitali volume fraction constant. -/
noncomputable def LinFormDivCtx.cRound {n m : ℕ} (_ctx : LinFormDivCtx n m) : ℝ :=
  1 / (4 * (160 : ℝ) ^ (n * m))
/-- Per-ball resonant grid weight constant. -/
noncomputable def LinFormDivCtx.cGrid {n m : ℕ} (_ctx : LinFormDivCtx n m) : ℝ :=
  1 / ((7 * (n : ℝ)) ^ (m * (n - 1)) * (2 * (n : ℝ)) ^ m)
/-- Combined per-round weight constant `cRound * cGrid`. -/
noncomputable def LinFormDivCtx.cR {n m : ℕ} (ctx : LinFormDivCtx n m) : ℝ := ctx.cRound * ctx.cGrid
/-- Ball-intersection constant for `le_gaugeHausdorffMeasure_of_weightedBallBranching`. -/
noncomputable def LinFormDivCtx.cBall {n m : ℕ} (ctx : LinFormDivCtx n m) : ℝ :=
  (2 : ℝ) ^ (m * (n - 1)) + 2 * (8 : ℝ) ^ (n * m) / ctx.cR
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.δ`. -/
theorem LinFormDivCtx.δ_def {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) :
    ctx.δ Q = min (ctx.r Q) (1 / 2) / Q := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.δg`. -/
theorem LinFormDivCtx.δg_def {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) :
    ctx.δg Q = (ctx.g (ctx.δ Q)) ^ ((1 : ℝ) / m) := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.rTrans`. -/
theorem LinFormDivCtx.rTrans_def {n m : ℕ} (ctx : LinFormDivCtx n m) (Q : ℕ) :
    ctx.rTrans Q = if ctx.r Q = 0 then 0 else (Q : ℝ) * ctx.δg Q := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.cRound`. -/
theorem LinFormDivCtx.cRound_def {n m : ℕ} (ctx : LinFormDivCtx n m) :
    ctx.cRound = 1 / (4 * (160 : ℝ) ^ (n * m)) := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.cGrid`. -/
theorem LinFormDivCtx.cGrid_def {n m : ℕ} (ctx : LinFormDivCtx n m) :
    ctx.cGrid = 1 / ((7 * (n : ℝ)) ^ (m * (n - 1)) * (2 * (n : ℝ)) ^ m) := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.cR`. -/
theorem LinFormDivCtx.cR_def {n m : ℕ} (ctx : LinFormDivCtx n m) :
    ctx.cR = ctx.cRound * ctx.cGrid := rfl
/-- Definitional unfolding of `MeasureTheory.LinFormDivCtx.cBall`. -/
theorem LinFormDivCtx.cBall_def {n m : ℕ} (ctx : LinFormDivCtx n m) :
    ctx.cBall = (2 : ℝ) ^ (m * (n - 1)) + 2 * (8 : ℝ) ^ (n * m) / ctx.cR := rfl
/-- Positivity of `LinFormDivCtx.cRound`. -/
theorem LinFormDivCtx.cRound_pos {n m : ℕ} (ctx : LinFormDivCtx n m) : 0 < ctx.cRound := by
  dsimp only [LinFormDivCtx.cRound]; positivity
/-- Positivity of `LinFormDivCtx.cGrid`. -/
theorem LinFormDivCtx.cGrid_pos {n m : ℕ} (ctx : LinFormDivCtx n m) : 0 < ctx.cGrid := by
  have hn : (0 : ℝ) < n := by exact_mod_cast ctx.hn
  dsimp only [LinFormDivCtx.cGrid]; positivity
/-- Positivity of `LinFormDivCtx.cR`. -/
theorem LinFormDivCtx.cR_pos {n m : ℕ} (ctx : LinFormDivCtx n m) : 0 < ctx.cR :=
  mul_pos ctx.cRound_pos ctx.cGrid_pos
/-- Lower bound `1 ≤ LinFormDivCtx.cBall`. -/
theorem LinFormDivCtx.one_le_cBall {n m : ℕ} (ctx : LinFormDivCtx n m) : 1 ≤ ctx.cBall := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m * (n - 1)) := one_le_pow₀ (by norm_num)
  have h2 : 0 ≤ 2 * (8 : ℝ) ^ (n * m) / ctx.cR := div_nonneg (by positivity) ctx.cR_pos.le
  dsimp only [LinFormDivCtx.cBall]; linarith

/-- Antitonicity of `f(r)/r^{nm}` implies `IsDoublingDimensionFunction f`. -/
theorem LinFormDivCtx.isDoublingDimensionFunction_f {n m : ℕ} (ctx : LinFormDivCtx n m) :
    IsDoublingDimensionFunction ctx.f := by
  refine ⟨ctx.hf, (2 : ℝ) ^ (n * m), (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 1).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul ctx.hn ctx.hm)), 1, zero_lt_one,
    fun r hr _ ↦ ?_⟩
  have h2r : 0 < 2 * r := by positivity
  have hanti := ctx.hanti (mem_Ioi.mpr hr) (mem_Ioi.mpr h2r) (by linarith)
  simp only [Real.rpow_natCast] at hanti
  have hmul := mul_le_mul_of_nonneg_right hanti (pow_pos h2r (n * m)).le
  rw [div_mul_cancel₀ _ (pow_pos h2r _).ne', mul_pow, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_pos hr _).ne'] at hmul; linarith

/-- Identity `f t = t^{m(n-1)} * g t` for `t > 0`. -/
theorem LinFormDivCtx.f_eq_pow_mul_g {n m : ℕ} (ctx : LinFormDivCtx n m) {t : ℝ} (ht : 0 < t) :
    ctx.f t = t ^ (m * (n - 1)) * ctx.g t := by
  rw [ctx.hg_eq t ht, ← mul_assoc, ← Real.rpow_natCast t (m * (n - 1)),
    ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul]

private lemma LinFormDivCtx.g_div_pow_eq {n m : ℕ} (ctx : LinFormDivCtx n m) {t : ℝ} (ht : 0 < t) :
    ctx.g t / t ^ m = ctx.f t / t ^ ((n * m : ℕ) : ℝ) := by
  rw [ctx.f_eq_pow_mul_g ht, ← Real.rpow_natCast t m, ← Real.rpow_natCast t (m * (n - 1))]
  have h1 : m * (n - 1) + m = n * m := by
    rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel ctx.hn, mul_comm]
  rw [← (by exact_mod_cast h1 : ((m * (n - 1) : ℕ) : ℝ) + (m : ℝ) = ((n * m : ℕ) : ℝ)),
    Real.rpow_add ht]; field_simp [(Real.rpow_pos_of_pos ht _).ne', (Real.rpow_pos_of_pos ht _).ne']

private lemma LinFormDivCtx.g_mul_le {n m : ℕ} (ctx : LinFormDivCtx n m) {k t : ℝ}
    (hk : 1 ≤ k) (ht : 0 < t) : ctx.g (k * t) ≤ k ^ m * ctx.g t := by
  have hkt : 0 < k * t := mul_pos (zero_lt_one.trans_le hk) ht
  have hanti : ctx.g (k * t) / (k * t) ^ m ≤ ctx.g t / t ^ m := by
    rw [ctx.g_div_pow_eq hkt, ctx.g_div_pow_eq ht]
    exact ctx.hanti (mem_Ioi.mpr ht) (mem_Ioi.mpr hkt) (le_mul_of_one_le_left ht.le hk)
  have hmul := mul_le_mul_of_nonneg_right hanti (pow_pos hkt m).le
  rw [div_mul_cancel₀ _ (pow_pos hkt m).ne', mul_pow, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ (pow_pos ht m).ne'] at hmul; linarith

private lemma LinFormDivCtx.exists_Q_thresholds {n m : ℕ} (ctx : LinFormDivCtx n m)
    {ε_rad M_div : ℝ} (hε : 0 < ε_rad) :
    ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀, 0 < ctx.r Q →
      ctx.δg Q ≤ ε_rad ∧ M_div ≤ ctx.g (ctx.δ Q) / (ctx.δ Q) ^ m := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast ctx.hm
  obtain ⟨t₁, ht₁, ht₁_big⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ctx.hdiv.eventually (Filter.eventually_ge_atTop M_div)))
  obtain ⟨t₂, ht₂, ht₂_small⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (ctx.hg.tendsto_zero.eventually (gt_mem_nhds (pow_pos hε m))))
  let t₀ : ℝ := min t₁ t₂; have ht₀ : 0 < t₀ := lt_min ht₁ ht₂
  refine ⟨Nat.ceil (1 / t₀) + 1, Nat.le_add_left 1 _, fun Q hQ hrQ ↦ ?_⟩
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (by omega))
  have hδ_pos : 0 < ctx.δ Q := by dsimp only [LinFormDivCtx.δ]; positivity
  have hδ_lt : ctx.δ Q < t₀ := by
    have h1 : ctx.δ Q ≤ 1 / (Q : ℝ) :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (by norm_num)) hQ_pos.le
    have h3 : 1 / t₀ < (Q : ℝ) :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : Nat.ceil (1 / t₀) < Q))
    exact h1.trans_lt ((div_lt_iff₀ hQ_pos).mpr (by linarith [(div_lt_iff₀ ht₀).mp h3]))
  have hg_lt : ctx.g (ctx.δ Q) < ε_rad ^ m := ht₂_small
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt.trans_le (min_le_right _ _))
    (mem_Ioi.mpr hδ_pos)
  refine ⟨(Real.rpow_le_rpow (ctx.hg.pos hδ_pos).le hg_lt.le (by positivity)).trans_eq ?_,
    (ctx.g_div_pow_eq hδ_pos).symm ▸ ht₁_big
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt.trans_le (min_le_left _ _))
      (mem_Ioi.mpr hδ_pos)⟩
  rw [← Real.rpow_natCast ε_rad m, ← Real.rpow_mul hε.le, mul_one_div_cancel hm_pos.ne',
    Real.rpow_one]

/-- Single Vitali ball together with its `(6 * ρc)`-separated resonant grid centers. -/
structure LinFormVitaliBall (n m : ℕ) where
  /-- Resonant integer vector $q \in \mathbb{Z}^n$. -/
  q : Fin n → ℤ
  /-- Vitali ball center $w \in \mathbb{R}^{nm}$ on the resonant plane. -/
  w : Fin n × Fin m → ℝ
  /-- Scaled torus thickness $\delta_{|q|_\infty}$. -/
  δ : ℝ
  /-- Transformed Vitali ball radius $\delta_{g, |q|_\infty}$. -/
  δg : ℝ
  /-- Child grid ball radius $\rho_c = \delta_{|q|_\infty} / (2n)$. -/
  ρc : ℝ
  /-- List of $(6\rho_c)$-separated child grid centers inside `closedBall w (δg / 2)`. -/
  points : List (Fin n × Fin m → ℝ)

/-- Invariants of a valid Vitali ball and its internal resonant plane grid. -/
structure LinFormVitaliBallOk {n m : ℕ} (ctx : LinFormDivCtx n m)
    (U : Set (Fin n × Fin m → ℝ)) (Q_min : ℕ) (η_rad : ℝ) (b : LinFormVitaliBall n m) : Prop where
  hq_min : max 1 Q_min ≤ linFormSupNorm b.q
  hδ_pos : 0 < b.δ
  hδg_pos : 0 < b.δg
  hρc_pos : 0 < b.ρc
  hδg_le : b.δg ≤ η_rad
  hρc_le_δg : 14 * n * b.ρc ≤ b.δg
  hfg_eq : ctx.f b.ρc = b.ρc ^ (m * (n - 1)) * ctx.g b.ρc
  hU : Metric.closedBall b.w (4 * b.δg) ⊆ U
  hpts_ne : b.points ≠ []
  hpts_pw : b.points.Pairwise (fun z₁ z₂ ↦
    Disjoint (Metric.closedBall z₁ (3 * b.ρc)) (Metric.closedBall z₂ (3 * b.ρc)))
  hpts_mem : ∀ z ∈ b.points,
    z ∈ Metric.closedBall b.w (b.δg / 2) ∧
    Metric.closedBall z b.ρc ⊆ Metric.closedBall b.w (4 * b.δg) ∧
    Metric.closedBall z (3 * b.ρc) ⊆ Metric.closedBall b.w (4 * b.δg) ∧
    Metric.closedBall z b.ρc ⊆
      linFormResonantSet n m b.q
        (Metric.ball (ctx.c (linFormSupNorm b.q)) (ctx.r (linFormSupNorm b.q)))
  hpts_meet : ∀ (y : Fin n × Fin m → ℝ) (ρ : ℝ) (S : List (Fin n × Fin m → ℝ)),
    b.ρc ≤ ρ → S.Sublist b.points →
    (∀ z ∈ S, (Metric.closedBall z b.ρc ∩ Metric.ball y ρ).Nonempty) →
    (S.length : ℝ) ≤ (2 * ρ / b.ρc) ^ (m * (n - 1))
  hpts_lb : ctx.cGrid * b.δg ^ (n * m) ≤ (b.points.length : ℝ) * ctx.f b.ρc
  hpts_ub : (b.points.length : ℝ) * ctx.f b.ρc ≤ b.δg ^ (n * m)
  hpts_vol : (b.points.length : ℝ) * (6 * b.ρc) ^ (n * m) ≤
    (6 : ℝ) ^ (n * m) * b.δg ^ (n * m) * (b.δ ^ m / ctx.g b.δ)

private lemma LinFormDivCtx.build_vitali_ball_counts {n m : ℕ} (ctx : LinFormDivCtx n m)
    {N : ℕ} {δ δg ρ_c : ℝ} (hδ_pos : 0 < δ) (hδg_pos : 0 < δg)
    (hρc_eq : ρ_c = δ / (2 * n)) (hδg_pow : δg ^ m = ctx.g δ)
    (hN_lb : δg / (7 * n * ρ_c) ≤ (N : ℝ)) (hN_ub : (N : ℝ) ≤ 2 * δg / (7 * n * ρ_c)) :
    let len := (N ^ (m * (n - 1)) : ℕ)
    ctx.cGrid * δg ^ (n * m) ≤ (len : ℝ) * ctx.f ρ_c ∧
    (len : ℝ) * ctx.f ρ_c ≤ δg ^ (n * m) ∧
    (len : ℝ) * (6 * ρ_c) ^ (n * m) ≤ (6 : ℝ) ^ (n * m) * δg ^ (n * m) * (δ ^ m / ctx.g δ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast ctx.hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
  have hρc_pos : 0 < ρ_c := by rw [hρc_eq]; positivity
  have hg_pos : 0 < ctx.g δ := ctx.hg.pos hδ_pos
  have hρc_le_δ : ρ_c ≤ δ := hρc_eq ▸ div_le_self hδ_pos.le (by linarith)
  have hnm_split : m * (n - 1) + m = n * m := by
    rw [show m * (n - 1) + m = m * (n - 1 + 1) by ring, Nat.sub_add_cancel ctx.hn, mul_comm]
  have hf_eq : ctx.f ρ_c = ρ_c ^ (m * (n - 1)) * ctx.g ρ_c := ctx.f_eq_pow_mul_g hρc_pos
  have h27_le : (2 / (7 * (n : ℝ))) ^ (m * (n - 1)) ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hp : ρ_c ^ (m * (n - 1)) ≠ 0 := (pow_pos hρc_pos _).ne'
  have hNpow : (δg / (7 * n * ρ_c)) ^ (m * (n - 1)) ≤ (N : ℝ) ^ (m * (n - 1)) :=
    pow_le_pow_left₀ (by positivity) hN_lb _
  have hNpow_ub : (N : ℝ) ^ (m * (n - 1)) ≤ (2 * δg / (7 * n * ρ_c)) ^ (m * (n - 1)) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hN_ub _
  have hlb : ctx.cGrid * δg ^ (n * m) ≤ (N : ℝ) ^ (m * (n - 1)) * ctx.f ρ_c := by
    have hg_lb : ctx.g δ / (2 * n) ^ m ≤ ctx.g ρ_c := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      have h2n : 2 * (n : ℝ) * ρ_c = δ := by rw [hρc_eq]; field_simp [hn_pos.ne']
      simpa [h2n] using ctx.g_mul_le (k := 2 * n) (by linarith) hρc_pos
    have h1 : δg ^ (m * (n - 1)) / (7 * n) ^ (m * (n - 1)) =
        (δg / (7 * n * ρ_c)) ^ (m * (n - 1)) * ρ_c ^ (m * (n - 1)) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow]; field_simp [hp]
    rw [hf_eq]
    calc ctx.cGrid * δg ^ (n * m)
        = (δg ^ (m * (n - 1)) / (7 * n) ^ (m * (n - 1))) * (ctx.g δ / (2 * n) ^ m) := by
          dsimp only [LinFormDivCtx.cGrid]; rw [← hnm_split, pow_add, hδg_pow]; ring
      _ ≤ ((δg / (7 * n * ρ_c)) ^ (m * (n - 1))) * (ρ_c ^ (m * (n - 1)) * ctx.g ρ_c) := by
          rw [h1, mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hg_lb (pow_pos hρc_pos _).le) (by positivity)
      _ ≤ (N : ℝ) ^ (m * (n - 1)) * (ρ_c ^ (m * (n - 1)) * ctx.g ρ_c) :=
          mul_le_mul_of_nonneg_right hNpow
            (mul_nonneg (pow_pos hρc_pos _).le (ctx.hg.pos hρc_pos).le)
  have hub : (N : ℝ) ^ (m * (n - 1)) * ctx.f ρ_c ≤ δg ^ (n * m) := by
    have hg_ub := ctx.hg.monotoneOn (mem_Ioi.mpr hρc_pos) (mem_Ioi.mpr hδ_pos) hρc_le_δ
    rw [hf_eq]
    calc (N : ℝ) ^ (m * (n - 1)) * (ρ_c ^ (m * (n - 1)) * ctx.g ρ_c)
        ≤ (2 * δg / (7 * n * ρ_c)) ^ (m * (n - 1)) * (ρ_c ^ (m * (n - 1)) * ctx.g δ) :=
          mul_le_mul hNpow_ub (mul_le_mul_of_nonneg_left hg_ub (pow_pos hρc_pos _).le)
            (mul_nonneg (pow_pos hρc_pos _).le (ctx.hg.pos hρc_pos).le) (by positivity)
      _ = (2 / (7 * (n : ℝ))) ^ (m * (n - 1)) * (δg ^ (m * (n - 1)) * ctx.g δ) := by
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]; field_simp [hp]
      _ ≤ 1 * (δg ^ (m * (n - 1)) * ctx.g δ) :=
          mul_le_mul_of_nonneg_right h27_le (mul_nonneg (pow_pos hδg_pos _).le hg_pos.le)
      _ = δg ^ (n * m) := by rw [one_mul, ← hδg_pow, ← pow_add, hnm_split]
  have hvol : (N : ℝ) ^ (m * (n - 1)) * (6 * ρ_c) ^ (n * m) ≤
      (6 : ℝ) ^ (n * m) * δg ^ (n * m) * (δ ^ m / ctx.g δ) := by
    rw [mul_pow, ← mul_assoc]
    calc (N : ℝ) ^ (m * (n - 1)) * (6 : ℝ) ^ (n * m) * ρ_c ^ (n * m)
        ≤ (2 * δg / (7 * n * ρ_c)) ^ (m * (n - 1)) * (6 : ℝ) ^ (n * m) *
            (ρ_c ^ (m * (n - 1)) * δ ^ m) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hNpow_ub (by positivity)) ?_
            (by positivity) (by positivity)
          rw [← hnm_split, pow_add]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρc_pos.le hρc_le_δ m) (by positivity)
      _ = (2 / (7 * (n : ℝ))) ^ (m * (n - 1)) * ((6 : ℝ) ^ (n * m) * δg ^ (m * (n - 1)) * δ ^ m) :=
          by rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]; field_simp [hp]
      _ ≤ 1 * ((6 : ℝ) ^ (n * m) * δg ^ (m * (n - 1)) * δ ^ m) :=
          mul_le_mul_of_nonneg_right h27_le (by positivity)
      _ = (6 : ℝ) ^ (n * m) * δg ^ (n * m) * (δ ^ m / ctx.g δ) := by
          rw [one_mul, show δg ^ (n * m) = δg ^ (m * (n - 1)) * ctx.g δ by
            rw [← hnm_split, pow_add, hδg_pow]]; field_simp [hg_pos.ne']
  simpa [Nat.cast_pow] using ⟨hlb, hub, hvol⟩

private lemma LinFormDivCtx.build_vitali_ball {n m : ℕ} (ctx : LinFormDivCtx n m)
    {U : Set (Fin n × Fin m → ℝ)} {Q_min : ℕ} {η_rad M_div : ℝ}
    (hM : 7 ^ m ≤ M_div) {q : Fin n → ℤ} (hq_min : max 1 Q_min ≤ linFormSupNorm q)
    (hr_pos : 0 < ctx.r (linFormSupNorm q)) (hδg_le : ctx.δg (linFormSupNorm q) ≤ η_rad)
    (hdiv_ge : M_div ≤ ctx.g (ctx.δ (linFormSupNorm q)) / (ctx.δ (linFormSupNorm q)) ^ m)
    {p : Fin m → ℤ} {w : Fin n × Fin m → ℝ}
    (hw_eq : ∀ j : Fin m, linFormMul q w j = ctx.cHat (linFormSupNorm q) j + p j)
    (hU : Metric.closedBall w (4 * ctx.δg (linFormSupNorm q)) ⊆ U)
    (hIcc : U ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1) :
    ∃ b : LinFormVitaliBall n m, LinFormVitaliBallOk ctx U Q_min η_rad b ∧ b.w = w ∧
      b.δ = ctx.δ (linFormSupNorm q) ∧ b.δg = ctx.δg (linFormSupNorm q) := by
  classical
  let Q := linFormSupNorm q; have hQ : 1 ≤ Q := (le_max_left 1 Q_min).trans hq_min
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast ctx.hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast ctx.hm
  let δ := ctx.δ Q; let δg := ctx.δg Q; let ρ_c := δ / (2 * n)
  have hδ_pos : 0 < δ := by dsimp only [δ, LinFormDivCtx.δ]; positivity
  have hg_pos : 0 < ctx.g δ := ctx.hg.pos hδ_pos
  have hδg_pos : 0 < δg := Real.rpow_pos_of_pos hg_pos _
  have hρc_pos : 0 < ρ_c := by positivity
  have hδg_pow : δg ^ m = ctx.g δ := by
    dsimp only [δg, LinFormDivCtx.δg]
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hg_pos.le,
      one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hρc_le_δg : 14 * n * ρ_c ≤ δg := by
    rw [show 14 * (n : ℝ) * ρ_c = 7 * δ by dsimp only [ρ_c]; field_simp [hn_pos.ne']; norm_num]
    exact le_of_pow_le_pow_left₀ (Nat.ne_of_gt ctx.hm) hδg_pos.le <| by
      rw [hδg_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_right (hM.trans hdiv_ge) (pow_pos hδ_pos m).le).trans_eq
        (div_mul_cancel₀ _ (pow_pos hδ_pos m).ne')
  obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm ctx.hn q
  let L_g : ℝ := δg / (2 * n); let h : ℝ := 7 * ρ_c; let N : ℕ := Nat.floor (2 * L_g / h) + 1
  have hrat_eq : 2 * L_g / h = δg / (7 * n * ρ_c) := by dsimp only [L_g, h]; field_simp [hn_pos.ne']
  have hN_lb : δg / (7 * n * ρ_c) ≤ (N : ℝ) := by
    rw [← hrat_eq]; dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hN_ub : (N : ℝ) ≤ 2 * δg / (7 * n * ρ_c) := by
    have hfl : (Nat.floor (2 * L_g / h) : ℝ) ≤ 2 * L_g / h := Nat.floor_le (by positivity)
    have h2 : 2 ≤ 2 * L_g / h := by rw [hrat_eq, le_div_iff₀ (by positivity)]; linarith
    rw [mul_div_assoc, ← hrat_eq]; dsimp only [N]; push_cast; linarith
  let gridPt := linFormGridPt q i₀ (ctx.cHat Q) p w L_g h (N := N)
  let points := (Finset.univ : Finset ({i : Fin n // i ≠ i₀} × Fin m → Fin N)).toList.map gridPt
  have hpts_len : points.length = N ^ (m * (n - 1)) := by
    rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, card_freeIdx]
  have hpts_ne : points ≠ [] :=
    List.length_pos_iff_ne_nil.mp (hpts_len ▸ pow_pos (Nat.succ_pos _) _)
  have hpts_pw : points.Pairwise (fun z₁ z₂ ↦
      Disjoint (Metric.closedBall z₁ (3 * ρ_c)) (Metric.closedBall z₂ (3 * ρ_c))) := by
    dsimp only [points]; rw [List.pairwise_map]
    exact Finset.univ.nodup_toList.imp fun {_ _} hne ↦
      linFormGridPt_disjoint_three q i₀ (ctx.cHat Q) p w L_g hρc_pos hne
  have hpts_mem : ∀ z ∈ points,
      z ∈ Metric.closedBall w (δg / 2) ∧ Metric.closedBall z ρ_c ⊆ Metric.closedBall w (4 * δg) ∧
      Metric.closedBall z (3 * ρ_c) ⊆ Metric.closedBall w (4 * δg) ∧
      Metric.closedBall z ρ_c ⊆ linFormResonantSet n m q (Metric.ball (ctx.c Q) (ctx.r Q)) := by
    intro z hz; rcases List.mem_map.mp hz with ⟨k, -, rfl⟩
    have hdz : dist (gridPt k) w ≤ δg / 2 :=
      (linFormGridPt_dist_le ctx.hn hQ rfl hi₀ (ctx.cHat Q) p w hw_eq
        (by positivity) (by positivity) N rfl k).trans_eq
        (by dsimp only [L_g]; field_simp [hn_pos.ne'])
    have hsub3 : Metric.closedBall (gridPt k) (3 * ρ_c) ⊆ Metric.closedBall w (4 * δg) := fun y hy ↦
      Metric.mem_closedBall.mpr <| (dist_triangle y (gridPt k) w).trans <| by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast ctx.hn
        nlinarith [Metric.mem_closedBall.mp hy, hρc_le_δg, hρc_pos]
    have hsub1 := (Metric.closedBall_subset_closedBall (by linarith : ρ_c ≤ 3 * ρ_c)).trans hsub3
    have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
    have hbd : (n : ℝ) * Q * ρ_c < ctx.r Q := by
      rw [show (n : ℝ) * Q * ρ_c = min (ctx.r Q) (1 / 2) / 2 by
        dsimp only [ρ_c, δ, LinFormDivCtx.δ]; field_simp [hn_pos.ne', hQpos.ne']]
      exact (half_lt_self (lt_min hr_pos (by norm_num))).trans_le (min_le_left _ _)
    exact ⟨Metric.mem_closedBall.mpr hdz, hsub1, hsub3,
      closedBall_subset_linFormResonantSet_ball hQ rfl (ctx.hc_hat Q)
        (fun j ↦ linFormMul_linFormPlaneLift hqne (ctx.cHat Q) p _ j) hρc_pos.le hr_pos hbd
        (hsub1.trans (hU.trans hIcc))⟩
  have hpts_meet : ∀ (y : Fin n × Fin m → ℝ) (ρ : ℝ) (S : List (Fin n × Fin m → ℝ)),
      ρ_c ≤ ρ → S.Sublist points →
      (∀ z ∈ S, (Metric.closedBall z ρ_c ∩ Metric.ball y ρ).Nonempty) →
      (S.length : ℝ) ≤ (2 * ρ / ρ_c) ^ (m * (n - 1)) := fun y ρ S hρ hS hmeet ↦ by
    have hS_nodup : S.Nodup := (hpts_pw.imp fun {z₁ _} hdisj heq ↦ by
      subst heq; exact Set.not_disjoint_iff.mpr
        ⟨z₁, Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩
        hdisj).sublist hS
    let Km : Finset ({i : Fin n // i ≠ i₀} × Fin m → Fin N) :=
      Finset.univ.filter fun k ↦ (Metric.closedBall (gridPt k) ρ_c ∩ Metric.ball y ρ).Nonempty
    have hS_sub : S.toFinset ⊆ Km.image gridPt := fun z hz ↦ by
      rcases List.mem_map.mp (hS.subset (List.mem_toFinset.mp hz)) with ⟨k, -, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hmeet _ (List.mem_toFinset.mp hz)⟩, rfl⟩
    calc (S.length : ℝ) = (S.toFinset.card : ℝ) := by rw [List.toFinset_card_of_nodup hS_nodup]
      _ ≤ (Km.card : ℝ) := by exact_mod_cast (Finset.card_le_card hS_sub).trans Finset.card_image_le
      _ ≤ (2 * ρ / ρ_c) ^ (m * (n - 1)) :=
          linFormGridPt_meet_card_le q i₀ (ctx.cHat Q) p w L_g hρc_pos y hρ Km
            fun k hk ↦ (Finset.mem_filter.mp hk).2
  obtain ⟨hlb, hub, hvol⟩ := ctx.build_vitali_ball_counts hδ_pos hδg_pos rfl hδg_pow hN_lb hN_ub
  rw [← hpts_len] at hlb hub hvol
  exact ⟨⟨q, w, δ, δg, ρ_c, points⟩, ⟨hq_min, hδ_pos, hδg_pos, hρc_pos, hδg_le, hρc_le_δg,
    ctx.f_eq_pow_mul_g hρc_pos, hU, hpts_ne, hpts_pw, hpts_mem, hpts_meet, hlb, hub, hvol⟩,
    rfl, rfl, rfl⟩

/-- Index triple `(q, p, w)` for Vitali ball selection on resonant planes. -/
abbrev LinFormVitaliIdx (n m : ℕ) := (Fin n → ℤ) × (Fin m → ℤ) × (Fin n × Fin m → ℝ)

private lemma LinFormDivCtx.vitali_round_cover {n m : ℕ} (ctx : LinFormDivCtx n m)
    {c' : Fin n × Fin m → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hIcc : Metric.closedBall c' r_L ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1)
    {U : Set (Fin n × Fin m → ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball c' (r_L / 8))
    (hU_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) ≤ volume U)
    {Q_min : ℕ} {η_rad M_div : ℝ} (hη : 0 < η_rad) :
    ∃ (Q₀ : ℕ) (I : Set (LinFormVitaliIdx n m)) (G : Finset (LinFormVitaliIdx n m)),
      (∀ Q ≥ Q₀, 0 < ctx.r Q →
        ctx.δg Q ≤ η_rad ∧ M_div ≤ ctx.g (ctx.δ Q) / (ctx.δ Q) ^ m) ∧
      (G : Set (LinFormVitaliIdx n m)) ⊆ I ∧
      (∀ idx ∈ I, max 1 Q_min ≤ linFormSupNorm idx.1 ∧ Q₀ ≤ linFormSupNorm idx.1 ∧
        0 < ctx.r (linFormSupNorm idx.1) ∧ 0 < ctx.δg (linFormSupNorm idx.1) ∧
        (∀ j, linFormMul idx.1 idx.2.2 j = ctx.cHat (linFormSupNorm idx.1) j + idx.2.1 j) ∧
        Metric.closedBall idx.2.2 (4 * ctx.δg (linFormSupNorm idx.1)) ⊆ U) ∧
      (G : Set (LinFormVitaliIdx n m)).PairwiseDisjoint (fun idx ↦
        Metric.closedBall idx.2.2 (4 * ctx.δg (linFormSupNorm idx.1))) ∧
      (1 / 4 : ℝ) * (r_L / 4) ^ (n * m) ≤
        ∑ idx ∈ G, (40 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m) := by
  classical
  have hUIcc : U ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 := hU_sub.trans
    ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hIcc)
  obtain ⟨Q₀, -, hQ₀⟩ := ctx.exists_Q_thresholds (M_div := M_div) hη
  let Q_cut := max (max 1 Q_min) Q₀
  let I : Set (LinFormVitaliIdx n m) := {idx |
    Q_cut ≤ linFormSupNorm idx.1 ∧ 0 < ctx.r (linFormSupNorm idx.1) ∧
    (∀ j, linFormMul idx.1 idx.2.2 j = ctx.cHat (linFormSupNorm idx.1) j + idx.2.1 j) ∧
    Metric.closedBall idx.2.2 (4 * ctx.δg (linFormSupNorm idx.1)) ⊆ U}
  let rad : LinFormVitaliIdx n m → ℝ := fun idx ↦ 4 * ctx.δg (linFormSupNorm idx.1)
  have hδg_pos_mem : ∀ idx ∈ I, 0 < ctx.δg (linFormSupNorm idx.1) := fun idx hidx ↦
    Real.rpow_pos_of_pos (ctx.hg.pos (by
      have hQp : (0 : ℝ) < linFormSupNorm idx.1 := by
        exact_mod_cast (le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hidx.1)
      have := hidx.2.1; dsimp only [LinFormDivCtx.δ]; positivity)) _
  obtain ⟨J, hJI, hJ_disj, hJ_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    I (fun idx ↦ idx.2.2) rad (4 * η_rad) (fun idx hidx ↦ by
      have := (hQ₀ (linFormSupNorm idx.1) ((le_max_right _ Q₀).trans hidx.1) hidx.2.1).1
      dsimp only [rad]; linarith) 5 (by norm_num)
  let W_trans := linFormLimsupSet n m fun q ↦ Metric.ball (ctx.c q) (ctx.rTrans q)
  have hcov_UW : U ∩ W_trans ⊆
      ⋃ idx ∈ J, Metric.closedBall idx.2.2 (20 * ctx.δg (linFormSupNorm idx.1)) := by
    intro x ⟨hxU, hxW⟩
    obtain ⟨ε_x, hε_x, hx_ball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨Q_x, -, hQx⟩ :=
      ctx.exists_Q_thresholds (M_div := M_div) (lt_min hη (by positivity : 0 < ε_x / 5))
    rcases mem_iUnion₂.mp (mem_iInter.mp hxW (max Q_cut Q_x)) with ⟨q, hq_ge, hxq_res⟩
    let Q := linFormSupNorm q
    have hq_cut : Q_cut ≤ Q := (le_max_left Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
    have hq_x : Q_x ≤ Q := (le_max_right Q_cut Q_x).trans ((le_max_right 1 _).trans hq_ge)
    have hQ : 1 ≤ Q := (le_max_left 1 Q_min).trans ((le_max_left _ Q₀).trans hq_cut)
    have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hr_pos : 0 < ctx.r Q := (ctx.hr Q).eq_or_lt.resolve_left fun h0 ↦ by
      have hball := (mem_linFormResonantSet_iff.mp hxq_res).2
      simp [LinFormDivCtx.rTrans, Q, ← h0] at hball
    have hδg_pos : 0 < ctx.δg Q :=
      Real.rpow_pos_of_pos (ctx.hg.pos (by dsimp only [LinFormDivCtx.δ]; positivity)) _
    have hrT_pos : 0 < ctx.rTrans Q := by
      dsimp only [LinFormDivCtx.rTrans]; split_ifs with h0
      · exact absurd h0 hr_pos.ne'
      · exact mul_pos hQpos hδg_pos
    have h_p : ∀ j : Fin m, ∃ p_j : ℤ,
        |linFormMul q x j - (ctx.cHat Q j + p_j)| < (Q : ℝ) * ctx.δg Q := fun j ↦ by
      have h1 := (dist_pi_lt_iff hrT_pos).mp
        (Metric.mem_ball.mp (mem_linFormResonantSet_iff.mp hxq_res).2) j
      dsimp only [LinFormDivCtx.rTrans] at h1; split_ifs at h1 with h0
      · exact absurd h0 hr_pos.ne'
      exact exists_int_abs_sub_lt_of_dist_addCircle_lt
        (by rw [ctx.hc_hat Q j, ← linFormTorusProj_apply]; exact h1)
    let p : Fin m → ℤ := fun j ↦ Classical.choose (h_p j)
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm ctx.hn q
    let w := linFormPlaneLift q i₀ (ctx.cHat Q) p x
    have hqne : q i₀ ≠ 0 := by intro h0; rw [h0, Int.natAbs_zero] at hi₀; omega
    have hdw : dist x w < ctx.δg Q := by
      simpa [mul_div_cancel_left₀ _ hQpos.ne'] using dist_linFormPlaneLift_lt hQ hi₀
        (ctx.cHat Q) p (mul_pos hQpos hδg_pos) fun j ↦ Classical.choose_spec (h_p j)
    have hwU : Metric.closedBall w (4 * ctx.δg Q) ⊆ U := fun y hy ↦ hx_ball <| by
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy
      have hle : ctx.δg Q ≤ ε_x / 5 := (hQx Q hq_x hr_pos).1.trans (min_le_right _ _)
      linarith [dist_triangle y w x, dist_comm w x]
    obtain ⟨idx', hidx'J, hsub⟩ := hJ_cov (q, p, w)
      ⟨hq_cut, hr_pos, fun j ↦ linFormMul_linFormPlaneLift hqne (ctx.cHat Q) p x j, hwU⟩
    exact mem_iUnion₂.mpr ⟨idx', hidx'J, Metric.mem_closedBall.mpr
      ((Metric.mem_closedBall.mp (hsub (Metric.mem_closedBall.mpr
        (by dsimp only [rad]; linarith)))).trans_eq (by dsimp only [rad]; ring))⟩
  have hJ_count : J.Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen (ι := LinFormVitaliIdx n m)
    (fun _ ha _ hb hab ↦ (hJ_disj ha hb hab).mono
      Metric.ball_subset_closedBall Metric.ball_subset_closedBall)
    (fun idx _ ↦ (Metric.isOpen_ball : IsOpen (Metric.ball idx.2.2 (rad idx)))) fun idx hidx ↦
      ⟨idx.2.2, Metric.mem_ball_self (mul_pos (by norm_num) (hδg_pos_mem idx (hJI hidx)))⟩
  have hUW_vol : volume (U ∩ W_trans) = volume U := by
    have hW_full : volume W_trans = 1 := ctx.hfull
    have hnull : volume (Set.Icc (0 : Fin n × Fin m → ℝ) 1 \ W_trans) = 0 := by
      rw [measure_sdiff (linFormLimsupSet_subset_Icc n m _)
        (measurableSet_linFormLimsupSet fun _ ↦ Metric.isOpen_ball.measurableSet).nullMeasurableSet
        (by rw [hW_full]; exact ENNReal.one_ne_top), volume_Icc_zero_one, hW_full, tsub_self]
    have hsub_u : U ⊆ (U ∩ W_trans) ∪ (Set.Icc 0 1 \ W_trans) := fun x hx ↦
      (em (x ∈ W_trans)).elim (fun h ↦ Or.inl ⟨hx, h⟩) fun h ↦ Or.inr ⟨hUIcc hx, h⟩
    exact le_antisymm (measure_mono inter_subset_left)
      ((measure_mono hsub_u).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero])))
  have hlt_tsum : ENNReal.ofReal ((1 / 4 : ℝ) * (r_L / 4) ^ (n * m)) <
      ∑' idx : J, ENNReal.ofReal ((40 * ctx.δg (linFormSupNorm idx.1.1)) ^ (n * m)) := by
    have hC : Countable J := hJ_count.to_subtype
    have hlt1 : ENNReal.ofReal ((1 / 4 : ℝ) * (r_L / 4) ^ (n * m)) <
        ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (by linarith [show (0 : ℝ) < (r_L / 4) ^ (n * m) by positivity])
    refine hlt1.trans_le ((hUW_vol ▸ hU_vol).trans ((measure_mono hcov_UW).trans ?_))
    rw [Set.biUnion_eq_iUnion]
    refine (measure_iUnion_le _).trans_eq (tsum_congr fun idx ↦ ?_)
    have hpos : 0 ≤ 20 * ctx.δg (linFormSupNorm idx.1.1) := by
      linarith [hδg_pos_mem idx.1 (hJI idx.2)]
    rw [volume_pi_closedBall_nm _ hpos]; congr 2; ring
  rw [tsum_eq_iSup_sum] at hlt_tsum; obtain ⟨G_J, hG_gt⟩ := lt_iSup_iff.mp hlt_tsum
  let G : Finset (LinFormVitaliIdx n m) := G_J.image Subtype.val
  have hG_sub : (G : Set (LinFormVitaliIdx n m)) ⊆ I := fun idx hidx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hidx) with ⟨j, -, rfl⟩; exact hJI j.2
  have hG_sum : (1 / 4 : ℝ) * (r_L / 4) ^ (n * m) ≤
      ∑ idx ∈ G, (40 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun idx _ ↦
      pow_nonneg (by linarith [hδg_pos_mem idx.1 (hJI idx.2)]) _] at hG_gt
    exact (le_of_not_ge fun hle ↦ hG_gt.not_ge (ENNReal.ofReal_le_ofReal hle)).trans_eq
      (Finset.sum_image (s := G_J) (g := Subtype.val)
        (f := fun idx : LinFormVitaliIdx n m ↦ (40 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m))
        (fun _ _ _ _ hab ↦ Subtype.ext hab)).symm
  refine ⟨Q₀, I, G, hQ₀, hG_sub, fun idx hidx ↦ ⟨(le_max_left _ Q₀).trans hidx.1,
    (le_max_right _ Q₀).trans hidx.1, hidx.2.1, hδg_pos_mem idx hidx, hidx.2.2.1, hidx.2.2.2⟩,
    fun a ha b hb hab ↦ ?_, hG_sum⟩
  rcases Finset.mem_image.mp ha with ⟨aJ, -, rfl⟩; rcases Finset.mem_image.mp hb with ⟨bJ, -, rfl⟩
  exact hJ_disj aJ.2 bJ.2 hab

private lemma LinFormDivCtx.vitali_round {n m : ℕ} (ctx : LinFormDivCtx n m)
    {c' : Fin n × Fin m → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hIcc : Metric.closedBall c' r_L ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1)
    {U : Set (Fin n × Fin m → ℝ)} (hU_open : IsOpen U) (hU_sub : U ⊆ Metric.ball c' (r_L / 8))
    (hU_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) ≤ volume U)
    {Q_min : ℕ} {η_rad M_div : ℝ} (hη : 0 < η_rad) (hM : 7 ^ m ≤ M_div) :
    ∃ balls : List (LinFormVitaliBall n m),
      balls.Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.w (4 * b₁.δg)) (Metric.closedBall b₂.w (4 * b₂.δg))) ∧
      (∀ b ∈ balls, LinFormVitaliBallOk ctx U Q_min η_rad b) ∧
      ctx.cRound * r_L ^ (n * m) ≤ (balls.map fun b ↦ b.δg ^ (n * m)).sum ∧
      (balls.map fun b ↦ (b.points.length : ℝ) * (6 * b.ρc) ^ (n * m)).sum ≤
        (6 : ℝ) ^ (n * m) * (r_L / 4) ^ (n * m) / M_div := by
  classical
  have hUIcc : U ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1 := hU_sub.trans
    ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      hIcc)
  obtain ⟨Q₀, I, G, hQ₀, hG_sub, hI_mem, hG_disj, hG_sum⟩ :=
    ctx.vitali_round_cover hr_L hIcc hU_open hU_sub hU_vol hη (M_div := M_div)
  have hbuild : ∀ idx : LinFormVitaliIdx n m, idx ∈ I → ∃ b : LinFormVitaliBall n m,
      LinFormVitaliBallOk ctx U Q_min η_rad b ∧ b.w = idx.2.2 ∧
      b.δ = ctx.δ (linFormSupNorm idx.1) ∧ b.δg = ctx.δg (linFormSupNorm idx.1) := fun idx hidx ↦ by
    obtain ⟨hq_min, hq0, hr_pos, -, hw_eq, hwU⟩ := hI_mem idx hidx
    obtain ⟨h1, h2⟩ := hQ₀ (linFormSupNorm idx.1) hq0 hr_pos
    exact ctx.build_vitali_ball hM hq_min hr_pos h1 h2 hw_eq hwU hUIcc
  let mkBall : LinFormVitaliIdx n m → LinFormVitaliBall n m := fun idx ↦
    if h : idx ∈ I then Classical.choose (hbuild idx h) else ⟨0, 0, 0, 0, 0, []⟩
  have hmk_spec : ∀ idx ∈ I, LinFormVitaliBallOk ctx U Q_min η_rad (mkBall idx) ∧
      (mkBall idx).w = idx.2.2 ∧ (mkBall idx).δ = ctx.δ (linFormSupNorm idx.1) ∧
      (mkBall idx).δg = ctx.δg (linFormSupNorm idx.1) := fun idx hidx ↦ by
    simp only [mkBall, hidx, ↓reduceDIte]; exact Classical.choose_spec (hbuild idx hidx)
  let balls := G.toList.map mkBall
  have hsum_G : ∀ g : LinFormVitaliIdx n m → ℝ, (G.toList.map g).sum = ∑ idx ∈ G, g idx := fun g ↦
    by rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  refine ⟨balls, ?_, ?_, ?_, ?_⟩
  · rw [List.pairwise_iff_get]; intro i j hij
    have hi : i.1 < G.toList.length := by simpa [balls] using i.2
    have hj : j.1 < G.toList.length := by simpa [balls] using j.2
    simp only [balls, List.get_eq_getElem, List.getElem_map]
    have ha : G.toList[i.1]'hi ∈ G := Finset.mem_toList.mp (List.getElem_mem _)
    have hb : G.toList[j.1]'hj ∈ G := Finset.mem_toList.mp (List.getElem_mem _)
    have hma := hmk_spec _ (hG_sub ha); have hmb := hmk_spec _ (hG_sub hb)
    simpa [hma.2.1, hma.2.2.2, hmb.2.1, hmb.2.2.2] using
      hG_disj ha hb ((G.nodup_toList.getElem_inj_iff).ne.mpr (by omega))
  · intro b hb; rcases List.mem_map.mp hb with ⟨idx, hidx, rfl⟩
    exact (hmk_spec idx (hG_sub (Finset.mem_toList.mp hidx))).1
  · have hsum_eq : (balls.map fun b ↦ b.δg ^ (n * m)).sum =
        ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) := by
      dsimp only [balls]; rw [List.map_map, hsum_G]
      exact Finset.sum_congr rfl fun idx hidx ↦ by simp [(hmk_spec idx (hG_sub hidx)).2.2.2]
    have hfac : (40 : ℝ) ^ (n * m) * ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) =
        ∑ idx ∈ G, (40 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]
    have hdiv := (div_le_iff₀' (by positivity)).mpr (hfac ▸ hG_sum)
    have hle : ctx.cRound * r_L ^ (n * m) =
        ((1 / 4 : ℝ) * (r_L / 4) ^ (n * m)) / (40 : ℝ) ^ (n * m) := by
      dsimp only [LinFormDivCtx.cRound]; rw [div_pow, show (160 : ℝ) = 4 * 40 by norm_num, mul_pow]
      ring
    rw [hsum_eq]; linarith
  · have hnn_δg : ∀ idx ∈ G, 0 ≤ ctx.δg (linFormSupNorm idx.1) := fun idx hidx ↦
      (hI_mem idx (hG_sub hidx)).2.2.2.1.le
    have hvol_balls : ENNReal.ofReal (∑ idx ∈ G, (8 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m)) ≤
        ENNReal.ofReal ((r_L / 4) ^ (n * m)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun idx hi ↦ pow_nonneg (by linarith [hnn_δg idx hi]) _]
      calc ∑ idx ∈ G, ENNReal.ofReal ((8 * ctx.δg (linFormSupNorm idx.1)) ^ (n * m))
          = ∑ idx ∈ G, volume (Metric.closedBall idx.2.2 (4 * ctx.δg (linFormSupNorm idx.1))) :=
            Finset.sum_congr rfl fun idx hi ↦ by
              rw [volume_pi_closedBall_nm _ (by linarith [hnn_δg idx hi]),
                show 2 * (4 * ctx.δg (linFormSupNorm idx.1)) =
                  8 * ctx.δg (linFormSupNorm idx.1) by ring]
        _ = volume (⋃ idx ∈ G, Metric.closedBall idx.2.2 (4 * ctx.δg (linFormSupNorm idx.1))) :=
            (measure_biUnion_finset hG_disj fun _ _ ↦ measurableSet_closedBall).symm
        _ ≤ ENNReal.ofReal ((r_L / 4) ^ (n * m)) :=
            (measure_mono (iUnion₂_subset fun idx hi ↦
              (hI_mem idx (hG_sub hi)).2.2.2.2.2.trans hU_sub)).trans_eq
              (by rw [volume_pi_ball_nm _ (by positivity), show 2 * (r_L / 8) = r_L / 4 by ring])
    have hsum1 : ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) ≤ (r_L / 4) ^ (n * m) :=
      (Finset.sum_le_sum fun idx hi ↦ by
        rw [mul_pow]; exact le_mul_of_one_le_left (pow_nonneg (hnn_δg idx hi) _)
          (one_le_pow₀ (by norm_num))).trans
        ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_balls)
    have hM_pos : 0 < M_div := lt_of_lt_of_le (pow_pos (by norm_num) m) hM
    calc (balls.map fun b ↦ (b.points.length : ℝ) * (6 * b.ρc) ^ (n * m)).sum
        ≤ (balls.map fun b ↦ (6 : ℝ) ^ (n * m) * b.δg ^ (n * m) / M_div).sum := by
          dsimp only [balls]; rw [List.map_map, List.map_map, hsum_G, hsum_G]
          refine Finset.sum_le_sum fun idx hidx ↦ (hmk_spec idx (hG_sub hidx)).1.hpts_vol.trans ?_
          obtain ⟨_, hq0, hr_pos, -⟩ := hI_mem idx (hG_sub hidx)
          have hinv : (mkBall idx).δ ^ m / ctx.g (mkBall idx).δ ≤ M_div⁻¹ := by
            rw [(hmk_spec idx (hG_sub hidx)).2.2.1, ← inv_div, ← one_div, ← one_div]
            exact one_div_le_one_div_of_le hM_pos (hQ₀ (linFormSupNorm idx.1) hq0 hr_pos).2
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv
            (mul_nonneg (by positivity) (pow_nonneg ((hmk_spec idx (hG_sub hidx)).1.hδg_pos).le _))
      _ = ((6 : ℝ) ^ (n * m) / M_div) * ∑ idx ∈ G, ctx.δg (linFormSupNorm idx.1) ^ (n * m) := by
          dsimp only [balls]; rw [List.map_map, hsum_G, Finset.mul_sum]
          exact Finset.sum_congr rfl fun idx hidx ↦ by
            simp only [Function.comp_apply, (hmk_spec idx (hG_sub hidx)).2.2.2]; ring
      _ ≤ ((6 : ℝ) ^ (n * m) / M_div) * (r_L / 4) ^ (n * m) :=
          mul_le_mul_of_nonneg_left hsum1 (div_nonneg (by positivity) hM_pos.le)
      _ = (6 : ℝ) ^ (n * m) * (r_L / 4) ^ (n * m) / M_div := by ring

/-- Union of `(3 * ρ_c)`-halos around grid points from the first `u` Vitali rounds. -/
noncomputable def linFormRoundExclusion {n m : ℕ}
    (rounds : List (List (LinFormVitaliBall n m))) (u : ℕ) : Set (Fin n × Fin m → ℝ) :=
  ⋃ b ∈ (rounds.take u).flatten, ⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc)

/-- Definitional unfolding of `MeasureTheory.linFormRoundExclusion`. -/
theorem linFormRoundExclusion_def {n m : ℕ}
    (rounds : List (List (LinFormVitaliBall n m))) (u : ℕ) :
    linFormRoundExclusion rounds u =
      ⋃ b ∈ (rounds.take u).flatten, ⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc) := rfl

@[simp, grind =]
theorem mem_linFormRoundExclusion_iff {n m : ℕ}
    {rounds : List (List (LinFormVitaliBall n m))} {u : ℕ} {x : Fin n × Fin m → ℝ} :
    x ∈ linFormRoundExclusion rounds u ↔
      ∃ b ∈ (rounds.take u).flatten, ∃ z ∈ b.points, x ∈ Metric.closedBall z (3 * b.ρc) := by
  simp only [linFormRoundExclusion_def, mem_iUnion, exists_prop]

private lemma isClosed_linFormRoundExclusion {n m : ℕ}
    (rounds : List (List (LinFormVitaliBall n m))) (u : ℕ) :
    IsClosed (linFormRoundExclusion rounds u) :=
  (List.finite_toSet _).isClosed_biUnion fun _ _ ↦
    (List.finite_toSet _).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall

private lemma measure_biUnion_list_le {α : Type*} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (l : List α) (S : α → Set X) :
    μ (⋃ a ∈ l, S a) ≤ (l.map fun a ↦ μ (S a)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons, iUnion_iUnion_eq_or_left, List.map_cons, List.sum_cons]
    exact (measure_union_le _ _).trans (add_le_add_right ih _)

private lemma list_sum_map_ennreal_le_ofReal {α : Type*} (l : List α) {f₁ : α → ℝ≥0∞} {f₂ : α → ℝ}
    (hle : ∀ a ∈ l, f₁ a ≤ ENNReal.ofReal (f₂ a)) (hnn : ∀ a ∈ l, 0 ≤ f₂ a) :
    (l.map f₁).sum ≤ ENNReal.ofReal (l.map f₂).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ENNReal.ofReal_add (hnn a (List.mem_cons_self ..)) (List.sum_nonneg fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩; exact hnn b (List.mem_cons_of_mem a hb))]
    exact add_le_add (hle a (List.mem_cons_self ..))
      (ih (fun b hb ↦ hle b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hnn b (List.mem_cons_of_mem a hb)))

/-- Multi-round Vitali selection constructing `t` rounds of disjoint `(4 * δg)`-balls outside prior
`(3 * ρ_c)`-grid halos while consuming at most half the ambient ball volume. -/
theorem LinFormDivCtx.multi_rounds {n m : ℕ} (ctx : LinFormDivCtx n m)
    {c' : Fin n × Fin m → ℝ} {r_L : ℝ} (hr_L : 0 < r_L)
    (hIcc : Metric.closedBall c' r_L ⊆ Set.Icc (0 : Fin n × Fin m → ℝ) 1)
    (Q_min : ℕ) {η_rad : ℝ} (hη : 0 < η_rad) (T : ℕ) (hT : 1 ≤ T) :
    ∀ t ≤ T, ∃ rounds : List (List (LinFormVitaliBall n m)),
      rounds.length = t ∧
      (∀ (u : ℕ) (hu : u < rounds.length),
        let U_u := Metric.ball c' (r_L / 8) \ linFormRoundExclusion rounds u
        (rounds[u]'hu).Pairwise (fun b₁ b₂ ↦
          Disjoint (Metric.closedBall b₁.w (4 * b₁.δg)) (Metric.closedBall b₂.w (4 * b₂.δg))) ∧
        (∀ b ∈ rounds[u]'hu, LinFormVitaliBallOk ctx U_u Q_min η_rad b) ∧
        ctx.cRound * r_L ^ (n * m) ≤ ((rounds[u]'hu).map fun b ↦ b.δg ^ (n * m)).sum) ∧
      volume (linFormRoundExclusion rounds t) ≤
        ENNReal.ofReal ((t : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
  let M_div : ℝ := max (7 ^ m) (2 * (T : ℝ) * (6 : ℝ) ^ (n * m))
  intro t; have hM : 7 ^ m ≤ M_div := le_max_left _ _
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  induction t with
  | zero =>
    exact fun _ ↦ ⟨[], rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simp [linFormRoundExclusion]⟩
  | succ t ih =>
    intro ht; obtain ⟨prev, hlen, hprev_ok, hprev_vol⟩ := ih (Nat.le_of_succ_le ht)
    let C_t := linFormRoundExclusion prev t
    have hC_closed : IsClosed C_t := isClosed_linFormRoundExclusion prev t
    let U_t := Metric.ball c' (r_L / 8) \ C_t
    have hU_vol : ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) ≤ volume U_t := by
      have hsplit : volume U_t + volume (Metric.ball c' (r_L / 8) ∩ C_t) =
          volume (Metric.ball c' (r_L / 8)) := by
        rw [add_comm, measure_inter_add_sdiff _ hC_closed.measurableSet]
      have hB_vol : volume (Metric.ball c' (r_L / 8)) = ENNReal.ofReal ((r_L / 4) ^ (n * m)) := by
        rw [volume_pi_ball_nm _ (by positivity), show 2 * (r_L / 8) = r_L / 4 by ring]
      have hCt_le : volume (Metric.ball c' (r_L / 8) ∩ C_t) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) := by
        refine (measure_mono inter_subset_right).trans
          (hprev_vol.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right ?_ (by positivity))))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (t : ℝ) ≤ T := by exact_mod_cast (Nat.le_of_succ_le ht)
        linarith
      calc ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m))
          ≤ volume (Metric.ball c' (r_L / 8)) -
              ENNReal.ofReal ((1 / 2 : ℝ) * (r_L / 4) ^ (n * m)) := by
            rw [hB_vol, ← ENNReal.ofReal_sub _ (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ volume (Metric.ball c' (r_L / 8)) - volume (Metric.ball c' (r_L / 8) ∩ C_t) :=
            tsub_le_tsub_left hCt_le _
        _ = volume U_t := by
            rw [← hsplit, ENNReal.add_sub_cancel_right (hCt_le.trans_lt ENNReal.ofReal_lt_top).ne]
    obtain ⟨balls_t, hpw_t, hok_t, hsum_t, hvol_t⟩ :=
      ctx.vitali_round hr_L hIcc (Metric.isOpen_ball.sdiff hC_closed) Set.sdiff_subset hU_vol hη hM
    let cur := prev ++ [balls_t]; have hcur_len : cur.length = t + 1 := by simp [cur, hlen]
    have hexcl_eq : ∀ u ≤ t, linFormRoundExclusion cur u = linFormRoundExclusion prev u :=
      fun u hu ↦ by simp [linFormRoundExclusion, cur, List.take_append_of_le_length (hlen ▸ hu)]
    refine ⟨cur, hcur_len, fun u hu ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (hcur_len ▸ hu) with hlt | rfl
      · have hu_prev : u < prev.length := hlen ▸ hlt
        simpa [cur, List.getElem_append_left hu_prev, hexcl_eq u hlt.le] using hprev_ok u hu_prev
      · simpa [show cur[u]'hu = balls_t by simp [cur, hlen], hexcl_eq u le_rfl] using
          ⟨hpw_t, hok_t, hsum_t⟩
    · have hcov_succ : linFormRoundExclusion cur (t + 1) =
          C_t ∪ ⋃ b ∈ balls_t, ⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc) := by
        have htake : cur.take (t + 1) = prev ++ [balls_t] := by
          simpa [cur] using List.take_of_length_le hcur_len.le
        ext x; simp only [linFormRoundExclusion, C_t, htake, List.take_of_length_le hlen.le,
          List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_append, mem_union, mem_iUnion, exists_prop]
        exact ⟨fun ⟨b, hb, hz⟩ ↦ hb.elim (fun h ↦ Or.inl ⟨b, h, hz⟩) (fun h ↦ Or.inr ⟨b, h, hz⟩),
          fun h ↦ h.elim (fun ⟨b, hb, hz⟩ ↦ ⟨b, Or.inl hb, hz⟩)
            (fun ⟨b, hb, hz⟩ ↦ ⟨b, Or.inr hb, hz⟩)⟩
      have hballs_vol : volume (⋃ b ∈ balls_t, ⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc)) ≤
          ENNReal.ofReal ((1 : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
        have h1 : ∀ b ∈ balls_t, volume (⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc)) ≤
              ENNReal.ofReal ((b.points.length : ℝ) * (6 * b.ρc) ^ (n * m)) := fun b hb ↦ by
          have hp : 0 ≤ 3 * b.ρc := mul_nonneg (by norm_num) (hok_t b hb).hρc_pos.le
          have hmap : (b.points.map fun z ↦ volume (Metric.closedBall z (3 * b.ρc))) =
              List.replicate b.points.length (ENNReal.ofReal ((6 * b.ρc) ^ (n * m))) :=
            List.ext_getElem (by simp) fun _ _ _ ↦ by
              simp [volume_pi_closedBall_nm _ hp, show 2 * (3 * b.ρc) = 6 * b.ρc by ring]
          refine (measure_biUnion_list_le volume b.points _).trans_eq ?_
          rw [hmap, List.sum_replicate, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        refine (measure_biUnion_list_le volume balls_t _).trans
          ((list_sum_map_ennreal_le_ofReal balls_t h1 fun b hb ↦ by
            have := (hok_t b hb).hρc_pos; positivity).trans (ENNReal.ofReal_le_ofReal ?_))
        refine hvol_t.trans <| (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_max_right _ _)).trans_eq ?_
        have h6 : (6 : ℝ) ^ (n * m) ≠ 0 := by positivity
        field_simp [h6, hT_pos.ne']
      calc volume (linFormRoundExclusion cur (t + 1))
          ≤ volume C_t + volume (⋃ b ∈ balls_t, ⋃ z ∈ b.points, Metric.closedBall z (3 * b.ρc)) :=
            by rw [hcov_succ]; exact measure_union_le _ _
        _ ≤ ENNReal.ofReal (((t + 1 : ℕ) : ℝ) / (2 * (T : ℝ)) * (r_L / 4) ^ (n * m)) := by
            refine (add_le_add hprev_vol hballs_vol).trans_eq ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; push_cast; ring

end VitaliPacking

/-! ### Finite Cell Cover of Resonant Shells -/

section ResonantShellCover

private lemma card_linFormShell_le {n' k : ℕ} (hk : 1 ≤ k) :
    (((Fintype.piFinset fun _ : Fin (n' + 1) ↦ Finset.Icc (-(k : ℤ)) k).filter
      (fun q ↦ linFormSupNorm q = k)).card : ℝ) ≤
      2 * ((n' + 1 : ℕ) : ℝ) * (3 * (k : ℝ)) ^ n' := by
  classical
  let B (i₀ : Fin (n' + 1)) := Fintype.piFinset fun i : Fin (n' + 1) ↦
    if i = i₀ then ({(k : ℤ), -(k : ℤ)} : Finset ℤ) else Finset.Icc (-(k : ℤ)) k
  have hsub : (Fintype.piFinset fun _ : Fin (n' + 1) ↦ Finset.Icc (-(k : ℤ)) k).filter
      (fun q ↦ linFormSupNorm q = k) ⊆ Finset.univ.biUnion B := fun q hq ↦ by
    obtain ⟨hq_pi, hq_sup⟩ := Finset.mem_filter.mp hq
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linFormSupNorm (Nat.succ_pos n') q
    refine Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
      have habs : (q i).natAbs = k := hi₀.trans hq_sup
      rcases Int.natAbs_eq (q i) with _ | _ <;> [left; right] <;> omega
    · simp only [hi, ↓reduceIte]; exact Fintype.mem_piFinset.mp hq_pi i
  have hB : ∀ i₀, ((B i₀).card : ℝ) ≤ 2 * (3 * (k : ℝ)) ^ n' := fun i₀ ↦ by
    exact_mod_cast (by
      rw [Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      refine Nat.mul_le_mul (by simp only [↓reduceIte]; exact Finset.card_le_two)
        ((Finset.prod_le_prod (g := fun _ ↦ 3 * k) fun i hi ↦ ?_).trans_eq ?_)
      · simp only [Finset.ne_of_mem_erase hi, ↓reduceIte, Int.card_Icc]; omega
      · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel] : (B i₀).card ≤ 2 * (3 * k) ^ n')
  refine (show _ ≤ ∑ i₀, ((B i₀).card : ℝ) by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun i₀ _ ↦ hB i₀).trans_eq <| by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Finite cell cover of each linear-form resonant shell $\{q \in \mathbb{Z}^n : |q|_\infty = k\}$
by sets of extended diameter at most $\delta_k = \min(r(k), 1/2) / k$, with cell count bounded by
$C k^{m + n - 1} \delta_k^{-m(n - 1)}$. -/
theorem exists_linFormShell_cover {n m : ℕ} (hn : 1 ≤ n) (c : ℕ → Fin m → UnitAddCircle)
    (r : ℕ → ℝ) :
    ∃ (ι : Type) (I : ℕ → Finset ι) (U : ℕ → ι → Set (Fin n × Fin m → ℝ)) (C : ℝ),
      0 ≤ C ∧
      (∀ k, ∀ idx ∈ I k, 1 ≤ k ∧ 0 < r k ∧ 0 < min (r k) (1 / 2) / k) ∧
      (∀ k, ∀ idx ∈ I k, Metric.ediam (U k idx) ≤ ENNReal.ofReal (min (r k) (1 / 2) / k)) ∧
      (∀ k, 1 ≤ k → (⋃ (q : Fin n → ℤ) (_ : linFormSupNorm q = k),
        linFormResonantSet n m q (Metric.ball (c k) (r k))) ⊆ ⋃ idx ∈ I k, U k idx) ∧
      (∀ k, ((I k).card : ℝ) ≤ if 1 ≤ k ∧ 0 < r k then
        C * ((k : ℝ) ^ (m + n - 1) * (min (r k) (1 / 2) / k) ^ (-((m * (n - 1) : ℕ) : ℝ)))
        else 0) := by
  classical
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Nn : ℝ := (n' + 1 : ℕ)
  have hNn_pos : 0 < Nn := by dsimp only [Nn]; positivity
  have hNn1 : (1 : ℝ) ≤ Nn := by dsimp only [Nn]; exact_mod_cast Nat.succ_pos n'
  let c_hat k j := Classical.choose (exists_real_abs_le_half_coe_eq (c k j))
  have hc_abs : ∀ k j, |c_hat k j| ≤ 1 / 2 := fun k j ↦
    (Classical.choose_spec (exists_real_abs_le_half_coe_eq (c k j))).1
  have hc_eq : ∀ k j, (c_hat k j : UnitAddCircle) = c k j := fun k j ↦
    (Classical.choose_spec (exists_real_abs_le_half_coe_eq (c k j))).2
  let ρ (k : ℕ) : ℝ := min (r k) (1 / 2) / k
  let K (k : ℕ) : ℕ := Nat.floor (2 * Nn / ρ k) + 1
  let i0 (q : Fin (n' + 1) → ℤ) := Classical.choose (exists_natAbs_eq_linFormSupNorm hn q)
  have hi0 : ∀ q, (q (i0 q)).natAbs = linFormSupNorm q := fun q ↦
    Classical.choose_spec (exists_natAbs_eq_linFormSupNorm hn q)
  let S_q (k : ℕ) := (Fintype.piFinset fun _ : Fin (n' + 1) ↦
    Finset.Icc (-(k : ℤ)) k).filter (fun q ↦ linFormSupNorm q = k)
  let S_p (k : ℕ) := Fintype.piFinset fun _ : Fin m ↦
    Finset.Icc (-(((n' + 1) * k + 1 : ℕ) : ℤ)) ((n' + 1) * k + 1)
  let S_a (k : ℕ) := Fintype.piFinset fun _ : Fin n' × Fin m ↦ Finset.range (K k)
  let ι := (Fin (n' + 1) → ℤ) × (Fin m → ℤ) × (Fin m → Fin 4) × (Fin n' × Fin m → ℕ)
  let I (k : ℕ) : Finset ι := if 1 ≤ k ∧ 0 < r k then
    (S_q k).product ((S_p k).product ((Finset.univ : Finset (Fin m → Fin 4)).product (S_a k)))
    else ∅
  let U (k : ℕ) (idx : ι) : Set (Fin (n' + 1) × Fin m → ℝ) :=
    {x | x ∈ Set.Icc 0 1 ∧
      (∀ j, linFormMul idx.1 x j - (c_hat k j + idx.2.1 j) ∈
        Set.Icc (-(k : ℝ) * ρ k + (idx.2.2.1 j : ℝ) * ((k : ℝ) * ρ k / 2))
          (-(k : ℝ) * ρ k + ((idx.2.2.1 j : ℝ) + 1) * ((k : ℝ) * ρ k / 2))) ∧
      (∀ (i' : Fin n') (j : Fin m), x ((i0 idx.1).succAbove i', j) ∈
        Set.Icc ((idx.2.2.2 (i', j) : ℝ) * (ρ k / (2 * Nn)))
          (((idx.2.2.2 (i', j) : ℝ) + 1) * (ρ k / (2 * Nn))))}
  let C_cov : ℝ := 2 * Nn * (3 : ℝ) ^ n' * (5 * Nn) ^ m * (4 : ℝ) ^ m * (4 * Nn) ^ (m * n')
  have hI_mem : ∀ k, ∀ idx ∈ I k, 1 ≤ k ∧ 0 < r k ∧ linFormSupNorm idx.1 = k := fun k idx h ↦ by
    dsimp only [I] at h; split_ifs at h with hk
    · exact ⟨hk.1, hk.2, (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2⟩
    · exact absurd h (Finset.notMem_empty _)
  refine ⟨ι, I, U, C_cov, by positivity, fun k idx hidx ↦ ?_, fun k idx hidx ↦ ?_,
    fun k hk1 x hx ↦ ?_, fun k ↦ ?_⟩
  · obtain ⟨hk1, hrk, -⟩ := hI_mem k idx hidx
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    exact ⟨hk1, hrk, by positivity⟩
  · obtain ⟨hk1, hrk, hsup⟩ := hI_mem k idx hidx
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hρk : 0 < ρ k := by dsimp only [ρ]; positivity
    refine Metric.ediam_le_iff.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ((dist_pi_le_iff hρk.le).mpr fun ⟨i, j⟩ ↦ ?_)
    rw [Real.dist_eq]
    have hfree : ∀ i' : Fin (n' + 1), i' ≠ i0 idx.1 →
        |x₁ (i', j) - x₂ (i', j)| ≤ ρ k / (2 * Nn) := fun i' hi' ↦ by
      obtain ⟨i'', rfl⟩ := Fin.exists_succAbove_eq hi'
      rw [abs_le]; constructor <;> linarith [(hx₁.2.2 i'' j).1, (hx₁.2.2 i'' j).2,
        (hx₂.2.2 i'' j).1, (hx₂.2.2 i'' j).2]
    by_cases hi : i = i0 idx.1
    · subst hi
      have hlin : |linFormMul idx.1 x₁ j - linFormMul idx.1 x₂ j| ≤ (k : ℝ) * ρ k / 2 := by
        rw [abs_le]; constructor <;> linarith [(hx₁.2.1 j).1, (hx₁.2.1 j).2,
          (hx₂.2.1 j).1, (hx₂.2.1 j).2]
      have hqi₀ : |(idx.1 (i0 idx.1) : ℝ)| = k := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, hi0, hsup]; norm_cast
      have hsum_eq : (idx.1 (i0 idx.1) : ℝ) * (x₁ (i0 idx.1, j) - x₂ (i0 idx.1, j)) =
          (linFormMul idx.1 x₁ j - linFormMul idx.1 x₂ j) -
            ∑ i' ∈ Finset.univ.erase (i0 idx.1), (idx.1 i' : ℝ) * (x₁ (i', j) - x₂ (i', j)) := by
        simp only [linFormMul_apply, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i0 idx.1))]; ring
      refine le_of_mul_le_mul_left ?_ hk_pos
      calc (k : ℝ) * |x₁ (i0 idx.1, j) - x₂ (i0 idx.1, j)|
        = |(idx.1 (i0 idx.1) : ℝ) * (x₁ (i0 idx.1, j) - x₂ (i0 idx.1, j))| := by rw [abs_mul, hqi₀]
        _ ≤ |linFormMul idx.1 x₁ j - linFormMul idx.1 x₂ j| +
            ∑ i' ∈ Finset.univ.erase (i0 idx.1), |(idx.1 i' : ℝ) * (x₁ (i', j) - x₂ (i', j))| :=
            hsum_eq ▸ (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
        _ ≤ (k : ℝ) * ρ k / 2 +
            ∑ _i' ∈ Finset.univ.erase (i0 idx.1), (k : ℝ) * (ρ k / (2 * Nn)) :=
            add_le_add hlin (Finset.sum_le_sum fun i' hi' ↦ by
              rw [abs_mul]; refine mul_le_mul ?_ (hfree i' (Finset.ne_of_mem_erase hi'))
                (abs_nonneg _) hk_pos.le
              rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
              exact_mod_cast natAbs_le_linFormSupNorm idx.1 i')
        _ = (k : ℝ) * ρ k / 2 + (n' : ℝ) * ((k : ℝ) * (ρ k / (2 * Nn))) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              Fintype.card_fin, Nat.succ_sub_one, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ρ k / 2 + Nn * ((k : ℝ) * (ρ k / (2 * Nn))) := by
            gcongr; dsimp only [Nn]; exact_mod_cast Nat.le_succ n'
        _ = (k : ℝ) * ρ k := by field_simp [hNn_pos.ne']; ring
    · exact (hfree i hi).trans (div_le_self hρk.le (by linarith))
  · rcases mem_iUnion₂.mp hx with ⟨q, hsup, hxIcc, hxBall⟩
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hrk : 0 < r k := (dist_nonneg (x := linFormTorusProj q x) (y := c k)).trans_lt
      (Metric.mem_ball.mp hxBall)
    have hρk : 0 < ρ k := by dsimp only [ρ]; positivity
    have hq_mem : q ∈ S_q k := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| abs_le.mp <| by
        simpa [Int.natCast_natAbs, hsup] using Int.ofNat_le.2 (natAbs_le_linFormSupNorm q i), hsup⟩
    let p : Fin m → ℤ := fun j ↦ round (linFormMul q x j - c_hat k j)
    have hdist_p : ∀ j, |linFormMul q x j - (c_hat k j + p j)| ≤ (k : ℝ) * ρ k := fun j ↦ by
      have h1 := (dist_pi_lt_iff hrk).mp (Metric.mem_ball.mp hxBall) j
      rw [linFormTorusProj_apply, ← hc_eq k j, dist_eq_norm, ← AddCircle.coe_sub,
        UnitAddCircle.norm_eq] at h1
      rw [← sub_sub,
        show (k : ℝ) * ρ k = min (r k) (1 / 2) by dsimp only [ρ]; field_simp [hk_pos.ne']]
      exact le_min h1.le (abs_sub_round _)
    have hp_mem : p ∈ S_p k := Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr <| by
      have hmul : |linFormMul q x j| ≤ Nn * k := by
        rw [linFormMul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (by simp [Nn] : ∑ _i : Fin (n' + 1), (k : ℝ) * 1 = Nn * k))
        rw [abs_mul]; refine mul_le_mul ?_ (by rw [abs_of_nonneg (hxIcc.1 _)]; exact hxIcc.2 _)
          (abs_nonneg _) hk_pos.le
        rw [← Int.cast_abs, ← Int.natCast_natAbs, ← hsup]
        exact_mod_cast natAbs_le_linFormSupNorm q i
      have hdp := abs_le.mp (abs_sub_round (linFormMul q x j - c_hat k j))
      have hp_abs : |(p j : ℝ)| ≤ (((n' + 1) * k + 1 : ℕ) : ℝ) := by
        rw [show (((n' + 1) * k + 1 : ℕ) : ℝ) = Nn * k + 1 by dsimp only [Nn]; push_cast; ring,
          abs_le]; dsimp only [p]
        constructor <;> linarith [(abs_le.mp (hc_abs k j)).1, (abs_le.mp (hc_abs k j)).2,
          (abs_le.mp hmul).1, (abs_le.mp hmul).2]
      exact abs_le.mp (by exact_mod_cast hp_abs : |p j| ≤ ((n' + 1) * k + 1 : ℕ))
    let s : Fin m → Fin 4 := fun j ↦ ⟨min (Nat.floor
      ((linFormMul q x j - (c_hat k j + p j) + (k : ℝ) * ρ k) / ((k : ℝ) * ρ k / 2))) 3, by omega⟩
    let a : Fin n' × Fin m → ℕ := fun ij ↦
      Nat.floor (x ((i0 q).succAbove ij.1, ij.2) / (ρ k / (2 * Nn)))
    have ha_mem : a ∈ S_a k := Fintype.mem_piFinset.mpr fun ij ↦ Finset.mem_range.mpr <|
      Nat.lt_succ_of_le <| Nat.floor_mono <| by
        rw [div_div_eq_mul_div, mul_comm]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hxIcc.2 _)) hρk.le
    refine mem_iUnion₂.mpr ⟨(q, p, s, a), ?_, hxIcc, fun j ↦ ?_, fun i' j ↦ ?_⟩
    · dsimp only [I]; simp only [hk1, hrk, and_self, ↓reduceIte]
      exact Finset.mem_product.mpr ⟨hq_mem, Finset.mem_product.mpr ⟨hp_mem,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ha_mem⟩⟩⟩
    · let t := (linFormMul q x j - (c_hat k j + p j) + (k : ℝ) * ρ k) / ((k : ℝ) * ρ k / 2)
      have hkr : 0 < (k : ℝ) * ρ k / 2 := by positivity
      have ht0 : 0 ≤ t := div_nonneg (by linarith [(abs_le.mp (hdist_p j)).1]) hkr.le
      have ht4 : t ≤ 4 := (div_le_iff₀ hkr).mpr (by linarith [(abs_le.mp (hdist_p j)).2])
      have hs_lo : ((s j : ℕ) : ℝ) ≤ t :=
        (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le ht0)
      have hs_hi : t ≤ ((s j : ℕ) : ℝ) + 1 := by
        dsimp only [s]; rcases le_or_gt (Nat.floor t) 3 with hfl | hfl
        · rw [min_eq_left hfl]; exact (Nat.lt_floor_add_one t).le
        · rw [min_eq_right hfl.le]; push_cast; linarith
      have ht_eq : t * ((k : ℝ) * ρ k / 2) =
          linFormMul q x j - (c_hat k j + p j) + (k : ℝ) * ρ k := div_mul_cancel₀ _ hkr.ne'
      constructor <;> nlinarith [mul_le_mul_of_nonneg_right hs_lo hkr.le,
        mul_le_mul_of_nonneg_right hs_hi hkr.le]
    · have hh : 0 < ρ k / (2 * Nn) := by positivity
      have hlo := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (hxIcc.1 ((i0 q).succAbove i', j)) hh.le)) hh.le
      have hhi := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one (x ((i0 q).succAbove i', j) / (ρ k / (2 * Nn)))).le hh.le
      rw [div_mul_cancel₀ _ hh.ne'] at hlo hhi; exact ⟨hlo, hhi⟩
  · split_ifs with hk
    · have hk1 := hk.1; have hrk := hk.2; have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
      have hρk : 0 < ρ k := by dsimp only [ρ]; positivity
      have hρ_le : ρ k ≤ 1 / 2 :=
        (div_le_self (by positivity) (by exact_mod_cast hk1)).trans (min_le_right _ _)
      have hK_ub : (K k : ℝ) ≤ 4 * Nn / ρ k := by
        have h1 : (1 : ℝ) ≤ 2 * Nn / ρ k := (one_le_div hρk).mpr (by linarith)
        have hfl := Nat.floor_le (show (0 : ℝ) ≤ 2 * Nn / ρ k by positivity)
        have h4 : 4 * Nn / ρ k = 2 * Nn / ρ k + 2 * Nn / ρ k := by ring
        dsimp only [K]; push_cast; linarith
      have hSp_card : ((S_p k).card : ℝ) ≤ (5 * Nn * k) ^ m := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_pow]; refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ m
        rw [Int.card_Icc, mul_assoc]; have : 1 ≤ (n' + 1) * k := Nat.mul_pos hn hk1; dsimp only [Nn]
        exact_mod_cast (by omega : ((((n' + 1) * k + 1 : ℕ) : ℤ) + 1 -
          -(((n' + 1) * k + 1 : ℕ) : ℤ)).toNat ≤ 5 * ((n' + 1) * k))
      have hI_eq : ((I k).card : ℝ) = ((S_q k).card : ℝ) * (((S_p k).card : ℝ) *
          ((4 : ℝ) ^ m * (K k : ℝ) ^ (m * n'))) := by
        have : (I k).card = (S_q k).card * ((S_p k).card * (4 ^ m * (K k) ^ (m * n'))) := by
          simp only [I, ι, hk, and_self, ↓reduceIte, Finset.product_eq_sprod, Finset.card_product,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, S_a, Fintype.card_piFinset,
            Finset.prod_const, Finset.card_range, Fintype.card_prod, mul_comm n' m]
        exact_mod_cast this
      have hK_pow : (K k : ℝ) ^ (m * n') ≤
          (4 * Nn) ^ (m * n') * (ρ k) ^ (-((m * n' : ℕ) : ℝ)) :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hK_ub _).trans_eq <| by
          rw [div_pow, div_eq_mul_inv, Real.rpow_neg hρk.le, Real.rpow_natCast]
      have hpow_k : (k : ℝ) ^ n' * (k : ℝ) ^ m = (k : ℝ) ^ (m + n'.succ - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hI_eq, Nat.succ_sub_one]
      calc ((S_q k).card : ℝ) * (((S_p k).card : ℝ) * ((4 : ℝ) ^ m * (K k : ℝ) ^ (m * n')))
          ≤ (2 * Nn * (3 * (k : ℝ)) ^ n') * ((5 * Nn * k) ^ m * ((4 : ℝ) ^ m *
                ((4 * Nn) ^ (m * n') * (ρ k) ^ (-((m * n' : ℕ) : ℝ))))) := by
            gcongr; exact card_linFormShell_le hk1
        _ = C_cov * ((k : ℝ) ^ (m + n'.succ - 1) * (ρ k) ^ (-((m * n' : ℕ) : ℝ))) := by
            rw [← hpow_k]; dsimp only [C_cov]; rw [mul_pow, mul_pow]; ring
    · simp [I, hk]

end ResonantShellCover

end MeasureTheory
