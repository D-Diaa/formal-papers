module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stabilized Local Bessel Matrix-Coefficient Integrals and Tempered Convergence

Analytic convergence, unipotent-exhaustion stabilization, sesquilinear continuity, Hermitian
symmetry, closed rational evaluations, and non-tempered divergence counterexamples for the local
Gan-Gross-Prasad Bessel matrix-coefficient integral $\alpha_v(v_1, v_2, w_1, w_2)$ following
Y. Liu (*J. Reine Angew. Math.* **717** (2016), 133-194, §2.1, Proposition 2.1 and Lemma 2.3) and
R. N. Harris (*Int. Math. Res. Not.* **2014**, 303-389, §2.3).

## Main declarations

* `DomCone`, `dominantWeight`, `dominantWeight_apply`, `antitone_dominantWeight`,
  `dominantWeight_sub_succ`, `corootCoords`, `sum_corootCoords_from`, `corootToDomConeEquiv`,
  `dominantWeightLen`, `dominantWeightLen_eq_weighted_sum`, `sum_coroot_le_dominantWeightLen`,
  `dominantWeightLen_le_mul_sum_coroot`, `sum_range_choose_add`, `summable_choose_mul_geometric`,
  `tsum_choose_mul_geometric`, `one_add_pow_le_factorial_mul_choose`,
  `summable_one_add_pow_mul_geometric`, `tsum_one_add_pow_mul_geometric_le`,
  `one_add_sum_le_prod_one_add`, `summable_fin_pi_prod_of_nonneg`, `tsum_fin_pi_prod_eq_prod`.
* `IsCartanShellVolume`, `HasTemperedShellDecay`, `isCartanShellVolume_pureRpow`,
  `hasTemperedShellDecay_pureRpow`, `localBesselSeries`, `nonArchBesselConst`,
  `nonArchShellTerm_norm_le`, `summable_norm_localBesselSeries`, `summable_localBesselSeries`,
  `tsum_norm_localBesselSeries_le`, `norm_localBesselSeries_le`, `ggpTemperedExponent₁`,
  `ggpTemperedExponent₂`, `ggpExponentMargin_eq`,
  `summable_localBesselSeries_of_theta_sum_lt_half`,
  `norm_localBesselSeries_le_of_theta_sum_lt_half`.
* `archPolyExpConst`, `one_add_pow_mul_exp_neg_le`, `integrableOn_exp_neg_mul_Ici`,
  `integral_exp_neg_mul_Ici`, `integrableOn_one_add_pow_mul_exp_Ici`,
  `integral_one_add_pow_mul_exp_Ici_le`, `IsArchJacobianBound`, `HasArchTemperedDecay`,
  `isArchJacobianBound_exp`, `hasArchTemperedDecay_exp`, `archBesselIntegral`,
  `integrableOn_archBesselIntegral`, `integrableOn_archBesselIntegral_of_continuousOn`,
  `norm_archBesselIntegral_le`, `archBesselIntegral_linear_left`,
  `archBesselIntegral_linear_right`, `conj_archBesselIntegral`,
  `tendsto_archBesselIntegral_of_dominated`, `archChamber`, `archChamber_eq_univ_pi`,
  `measurableSet_archChamber`, `IsMultiRankArchJacobian`, `HasMultiRankArchDecay`,
  `isMultiRankArchJacobian_exp`, `hasMultiRankArchDecay_exp`,
  `multiRankArchBesselIntegral`, `integrableOn_multiRankArchBesselIntegral`,
  `norm_multiRankArchBesselIntegral_le`.
* `setIntegral_eq_zero_of_right_mul_char`, `setIntegral_biUnion_finset_eq_zero_of_char`,
  `truncatedUnipotentIntegral`, `stabilizedUnipotentSection`, `CofinalExhaustions`,
  `stabilizedBesselOuterSeries`, `truncatedUnipotentIntegral_eq_of_ge`,
  `tendsto_truncatedUnipotentIntegral_of_stabilizes`, `stabilizedUnipotentSection_eq_of_ge`,
  `stabilizedUnipotentSection_congr_filtration`, `summable_stabilizedBesselOuterSeries`,
  `stabilizedBesselOuterSeries_congr_filtration`.
* `localBesselPairing`, `hilbertShellMatrixCoeff`, `localBesselPairing_linear_v₁`,
  `localBesselPairing_linear_v₂`, `localBesselPairing_conjLinear_w₁`,
  `localBesselPairing_conjLinear_w₂`, `conj_localBesselPairing`, `conj_localBesselPairing_diag`,
  `im_localBesselPairing_diag_eq_zero`, `summable_localBesselPairing`,
  `norm_localBesselPairing_le`, `hilbertShellMatrixCoeff_apply`,
  `norm_hilbertShellMatrixCoeff_le`, `conj_hilbertShellMatrixCoeff_of_selfAdjoint`.
* `rankOneGeomVol`, `rankOneGeomCoeff`, `localBesselSeries_rankOne_geom`,
  `localBesselSeries_rankOne_geom_two`, `localBesselSeries_rankOne_geom_three`,
  `rankOneLinearCoeff`, `localBesselSeries_rankOne_linear`,
  `localBesselSeries_rankOne_linear_two`, `localBesselSeries_rankOne_linear_three`,
  `cartanShellVolRankOne`, `not_summable_trivial_rankOne`, `not_summable_trivial_higherRank`,
  `not_summable_of_half_le_theta_sum`, `not_integrableOn_exp_mul_Ici_of_nonneg`,
  `not_integrableOn_exp_Ici`.
-/

@[expose] public section

namespace ClassicalGroups.TemperedBesselConvergence.StabilizedBesselIntegral

open Filter MeasureTheory
open scoped InnerProductSpace Topology

private lemma fin_prod_le_prod_of_nonneg :
    ∀ {r : ℕ} {f g : Fin r → ℝ},
      (∀ j, 0 ≤ f j) → (∀ j, f j ≤ g j) → (∏ j : Fin r, f j) ≤ ∏ j : Fin r, g j
  | 0, _, _, _, _ => le_rfl
  | r + 1, f, g, hf, hfg => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have ih := fin_prod_le_prod_of_nonneg (fun j : Fin r ↦ hf j.succ) (fun j : Fin r ↦ hfg j.succ)
    exact mul_le_mul (hfg 0) ih (Finset.prod_nonneg fun j _ ↦ hf j.succ) (le_trans (hf 0) (hfg 0))

private lemma subset_union_sdiff {α : Type*} {A B : Set α} (h : A ⊆ B) : A ∪ (B \ A) = B := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff]
  exact ⟨fun hx ↦ hx.elim (fun ha ↦ h ha) And.left,
    fun hb ↦ (Classical.em (x ∈ A)).elim Or.inl fun ha ↦ Or.inr ⟨hb, ha⟩⟩

/-! ## Section 1: Dominant Cartan Cone and Non-Archimedean Bessel Series Convergence -/

/-- The discrete dominant Cartan cone of rank `r` (`λ₀ ≥ λ₁ ≥ ⋯ ≥ λ_{r-1} ≥ 0`). -/
def DomCone (r : ℕ) : Type := {lam : Fin r → ℕ // Antitone lam}
/-- Reconstructs `λ_i(c) = ∑_{j ≥ i} c_j` from simple-coroot coordinates `c : Fin r → ℕ`. -/
def dominantWeight {r : ℕ} (c : Fin r → ℕ) (i : Fin r) : ℕ := ∑ j ∈ Finset.Ici i, c j
@[simp] theorem dominantWeight_apply {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    dominantWeight c i = ∑ j ∈ Finset.Ici i, c j := rfl
/-- For every simple-coroot tuple `c : Fin r → ℕ`, `dominantWeight c` is antitone. -/
theorem antitone_dominantWeight {r : ℕ} (c : Fin r → ℕ) : Antitone (dominantWeight c) :=
  fun _ _ hle ↦ Finset.sum_le_sum_of_subset fun _ hj ↦
    Finset.mem_Ici.mpr (le_trans hle (Finset.mem_Ici.mp hj))
private lemma notMem_Ici_succ {r : ℕ} (i : Fin r) (hi : (i : ℕ) + 1 < r) :
    i ∉ Finset.Ici (⟨(i : ℕ) + 1, hi⟩ : Fin r) :=
  fun h ↦ Nat.not_succ_le_self (i : ℕ) (Fin.le_def.mp (Finset.mem_Ici.mp h))
private lemma Ici_eq_insert_succ {r : ℕ} (i : Fin r) (hi : (i : ℕ) + 1 < r) :
    Finset.Ici i = insert i (Finset.Ici (⟨(i : ℕ) + 1, hi⟩ : Fin r)) := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
  omega
private lemma Ici_eq_singleton_of_not_lt {r : ℕ} (i : Fin r) (hi : ¬ (i : ℕ) + 1 < r) :
    Finset.Ici i = {i} := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  have hj : (j : ℕ) < r := j.isLt
  omega
/-- Adjacent differences of `dominantWeight c` recover the simple-coroot coordinates `c`. -/
theorem dominantWeight_sub_succ {r : ℕ} (c : Fin r → ℕ) (i : Fin r) (hi : (i : ℕ) + 1 < r) :
    dominantWeight c i - dominantWeight c ⟨(i : ℕ) + 1, hi⟩ = c i := by
  rw [dominantWeight_apply, dominantWeight_apply, Ici_eq_insert_succ i hi,
    Finset.sum_insert (notMem_Ici_succ i hi)]
  exact Nat.add_sub_cancel_right (c i) _
/-- Extracts simple-coroot coordinates `c_j = λ_j - λ_{j+1}` (with `c_{r-1} = λ_{r-1}`). -/
def corootCoords {r : ℕ} (lam : DomCone r) (j : Fin r) : ℕ :=
  if hj : (j : ℕ) + 1 < r then lam.1 j - lam.1 ⟨(j : ℕ) + 1, hj⟩ else lam.1 j
/-- Suffix-sum inversion identity `∑_{j ≥ i} corootCoords(λ)_j = λ_i` on `DomCone r`. -/
theorem sum_corootCoords_from {r : ℕ} (lam : DomCone r) :
    ∀ (k : ℕ) (i : Fin r), r - (i : ℕ) = k → ∑ j ∈ Finset.Ici i, corootCoords lam j = lam.1 i
  | 0, i, hk => absurd i.isLt (by omega)
  | k + 1, i, hk => by
    by_cases hi : (i : ℕ) + 1 < r
    · have hk' : r - ((⟨(i : ℕ) + 1, hi⟩ : Fin r) : ℕ) = k := by
        change r - ((i : ℕ) + 1) = k
        omega
      rw [Ici_eq_insert_succ i hi, Finset.sum_insert (notMem_Ici_succ i hi),
        sum_corootCoords_from lam k ⟨(i : ℕ) + 1, hi⟩ hk']
      have hci : corootCoords lam i = lam.1 i - lam.1 ⟨(i : ℕ) + 1, hi⟩ := by
        simp [corootCoords, hi]
      rw [hci]
      exact Nat.sub_add_cancel (lam.2 (Fin.le_def.mpr (Nat.le_succ (i : ℕ))))
    · rw [Ici_eq_singleton_of_not_lt i hi, Finset.sum_singleton]
      simp [corootCoords, hi]
/-- Canonical bijection `(Fin r → ℕ) ≃ DomCone r` via simple-coroot coordinates. -/
def corootToDomConeEquiv (r : ℕ) : (Fin r → ℕ) ≃ DomCone r where
  toFun c := ⟨dominantWeight c, antitone_dominantWeight c⟩
  invFun lam := corootCoords lam
  left_inv c := by
    ext j
    dsimp [corootCoords]
    split_ifs with hj
    · exact dominantWeight_sub_succ c j hj
    · rw [Ici_eq_singleton_of_not_lt j hj, Finset.sum_singleton]
  right_inv lam := Subtype.ext (funext fun i ↦ sum_corootCoords_from lam (r - (i : ℕ)) i rfl)
/-- Total dominant weight length `|λ(c)| = ∑_{i=0}^{r-1} λ_i(c)` in simple-coroot coordinates. -/
def dominantWeightLen {r : ℕ} (c : Fin r → ℕ) : ℕ := ∑ i : Fin r, dominantWeight c i
/-- Double-sum exchange identity `∑_{i=0}^{r-1} λ_i(c) = ∑_{j=0}^{r-1} (j + 1) c_j`. -/
theorem dominantWeightLen_eq_weighted_sum {r : ℕ} (c : Fin r → ℕ) :
    dominantWeightLen c = ∑ j : Fin r, ((j : ℕ) + 1) * c j := by
  unfold dominantWeightLen dominantWeight
  have hIci : ∀ i : Fin r, Finset.Ici i = Finset.filter (fun j : Fin r ↦ i ≤ j) Finset.univ :=
    fun i ↦ Finset.ext fun j ↦ by simp
  have hIic : ∀ j : Fin r, Finset.filter (fun i : Fin r ↦ i ≤ j) Finset.univ = Finset.Iic j :=
    fun j ↦ Finset.ext fun i ↦ by simp
  simp_rw [hIci, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter, hIic j, Finset.sum_const, smul_eq_mul, Fin.card_Iic]
/-- The coordinate sum `∑_j c_j` is bounded above by `dominantWeightLen c`. -/
theorem sum_coroot_le_dominantWeightLen {r : ℕ} (c : Fin r → ℕ) :
    ∑ j : Fin r, c j ≤ dominantWeightLen c := by
  rw [dominantWeightLen_eq_weighted_sum]
  exact Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (c j) (Nat.succ_pos (j : ℕ))
/-- `dominantWeightLen c` is bounded above by `r * ∑_j c_j`. -/
theorem dominantWeightLen_le_mul_sum_coroot {r : ℕ} (c : Fin r → ℕ) :
    dominantWeightLen c ≤ r * ∑ j : Fin r, c j := by
  rw [dominantWeightLen_eq_weighted_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (c j) j.isLt

/-- Hockey-stick identity `∑_{k=0}^n C(k + d, d) = C(n + d + 1, d + 1)`. -/
theorem sum_range_choose_add (d n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose (k + d) d = Nat.choose (n + d + 1) (d + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + d + 1 = m + 1 + d by omega,
      show m + 1 + d + 1 = (m + 1 + d) + 1 from rfl, Nat.choose_succ_succ, add_comm]

private lemma hasSum_choose_mul_geometric {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    ∀ d : ℕ, HasSum (fun n : ℕ ↦ (Nat.choose (n + d) d : ℝ) * θ ^ n) ((1 - θ)⁻¹ ^ (d + 1))
  | 0 => by
    simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact hasSum_geometric_of_lt_one hθ₀ hθ₁
  | d + 1 => by
    have ih := hasSum_choose_mul_geometric hθ₀ hθ₁ d
    have hg := hasSum_geometric_of_lt_one hθ₀ hθ₁
    have hnf := ih.summable.congr fun n ↦
      (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hθ₀ n))).symm
    have hng := hg.summable.congr fun n ↦ (Real.norm_of_nonneg (pow_nonneg hθ₀ n)).symm
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hnf hng
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun n ↦ ?_
    have hcast : (∑ k ∈ Finset.range (n + 1), (Nat.choose (k + d) d : ℝ)) =
        (Nat.choose (n + d + 1) (d + 1) : ℝ) := by exact_mod_cast sum_range_choose_add d n
    rw [show n + (d + 1) = n + d + 1 by omega, ← hcast, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).symm
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Summability of `n ↦ C(n + d, d) * θ^n` for `0 ≤ θ < 1`. -/
theorem summable_choose_mul_geometric {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ (Nat.choose (n + d) d : ℝ) * θ ^ n) :=
  (hasSum_choose_mul_geometric hθ₀ hθ₁ d).summable

/-- Closed-form negative-binomial identity `∑'_{n=0}^∞ C(n + d, d) θ^n = (1 - θ)⁻¹ ^ (d + 1)`. -/
theorem tsum_choose_mul_geometric {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (d : ℕ) :
    ∑' n : ℕ, (Nat.choose (n + d) d : ℝ) * θ ^ n = (1 - θ)⁻¹ ^ (d + 1) :=
  (hasSum_choose_mul_geometric hθ₀ hθ₁ d).tsum_eq

/-- Rising-factorial upper bound `(1 + n)^d ≤ d! * C(n + d, d)` for all `d, n : ℕ`. -/
theorem one_add_pow_le_factorial_mul_choose :
    ∀ d n : ℕ, (1 + (n : ℝ)) ^ d ≤ (Nat.factorial d : ℝ) * (Nat.choose (n + d) d : ℝ)
  | 0, _ => by simp
  | d + 1, n => by
    have ih := one_add_pow_le_factorial_mul_choose d n
    have hid := Nat.add_one_mul_choose_eq (n + d) d
    have hnat : (n + 1) * (Nat.factorial d * Nat.choose (n + d) d) ≤
        Nat.factorial (d + 1) * Nat.choose (n + (d + 1)) (d + 1) := by
      refine le_of_le_of_eq (Nat.mul_le_mul_right _ (by omega : n + 1 ≤ n + d + 1)) ?_
      rw [Nat.factorial_succ, show n + (d + 1) = n + d + 1 by omega]
      linarith [congr_arg (Nat.factorial d * ·) hid]
    have hcast : (((n + 1) * (Nat.factorial d * Nat.choose (n + d) d) : ℕ) : ℝ) ≤
        ((Nat.factorial (d + 1) * Nat.choose (n + (d + 1)) (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
      (by simpa [Nat.cast_mul, Nat.cast_add, add_comm] using hcast)

/-- Summability of `n ↦ (1 + n)^d * θ^n` for every `d : ℕ` and `0 ≤ θ < 1`. -/
theorem summable_one_add_pow_mul_geometric {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (d : ℕ) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ d * θ ^ n) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_choose_mul_geometric hθ₀ hθ₁ d).mul_left (Nat.factorial d : ℝ))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (one_add_pow_le_factorial_mul_choose d n) (pow_nonneg hθ₀ n)

/-- Quantitative `tsum` bound `∑'_{n=0}^∞ (1 + n)^d θ^n ≤ d! / (1 - θ)^(d + 1)`. -/
theorem tsum_one_add_pow_mul_geometric_le {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (d : ℕ) :
    ∑' n : ℕ, (1 + (n : ℝ)) ^ d * θ ^ n ≤ (Nat.factorial d : ℝ) / (1 - θ) ^ (d + 1) := by
  have hs := summable_one_add_pow_mul_geometric hθ₀ hθ₁ d
  have hdom := (summable_choose_mul_geometric hθ₀ hθ₁ d).mul_left (Nat.factorial d : ℝ)
  refine le_trans (hs.tsum_le_tsum (fun n ↦ ?_) hdom) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (one_add_pow_le_factorial_mul_choose d n) (pow_nonneg hθ₀ n)
  · rw [tsum_mul_left, tsum_choose_mul_geometric hθ₀ hθ₁ d, inv_pow, div_eq_mul_inv]

/-- Elementary product bound `1 + ∑_{j=0}^{r-1} a_j ≤ ∏_{j=0}^{r-1} (1 + a_j)` for `a_j ≥ 0`. -/
theorem one_add_sum_le_prod_one_add :
    ∀ {r : ℕ} (a : Fin r → ℝ), (∀ j, 0 ≤ a j) → 1 + ∑ j : Fin r, a j ≤ ∏ j : Fin r, (1 + a j)
  | 0, _, _ => by simp
  | r + 1, a, ha => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have ih := one_add_sum_le_prod_one_add (fun j : Fin r ↦ a j.succ) (fun j ↦ ha j.succ)
    have ha0 : 0 ≤ a 0 := ha 0
    have hsum : 0 ≤ ∑ j : Fin r, a j.succ := Finset.sum_nonneg fun j _ ↦ ha j.succ
    exact le_trans (by nlinarith : 1 + (a 0 + ∑ j : Fin r, a j.succ) ≤
      (1 + a 0) * (1 + ∑ j : Fin r, a j.succ)) (mul_le_mul_of_nonneg_left ih (by linarith))

/-- Coordinatewise non-negative summable factors induce a summable product on `Fin r → ℕ`. -/
theorem summable_fin_pi_prod_of_nonneg :
    ∀ {r : ℕ} (b : Fin r → ℕ → ℝ), (∀ j n, 0 ≤ b j n) → (∀ j, Summable (b j)) →
      Summable (fun c : Fin r → ℕ ↦ ∏ j : Fin r, b j (c j))
  | 0, _, _, _ => Summable.of_finite
  | r + 1, b, hnn, hs => by
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.summable_iff]
    have ih := summable_fin_pi_prod_of_nonneg (fun j : Fin r ↦ b j.succ)
      (fun j n ↦ hnn j.succ n) (fun j ↦ hs j.succ)
    refine (Summable.mul_of_nonneg (hs 0) ih (fun n ↦ hnn 0 n)
      (fun tail ↦ Finset.prod_nonneg fun j _ ↦ hnn j.succ (tail j))).congr fun p ↦ ?_
    dsimp [e, Function.comp_def]
    rw [Fin.prod_univ_succ]
    simp

/-- Multi-index Fubini-Tonelli product identity on `Fin r → ℕ`. -/
theorem tsum_fin_pi_prod_eq_prod :
    ∀ {r : ℕ} (b : Fin r → ℕ → ℝ), (∀ j n, 0 ≤ b j n) → (∀ j, Summable (b j)) →
      (∑' c : Fin r → ℕ, ∏ j : Fin r, b j (c j)) = ∏ j : Fin r, ∑' n : ℕ, b j n
  | 0, _, _, _ => by
    rw [tsum_fintype]
    simp
  | r + 1, b, hnn, hs => by
    let e : ℕ × (Fin r → ℕ) ≃ (Fin (r + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.tsum_eq]
    have ih_s := summable_fin_pi_prod_of_nonneg (fun j : Fin r ↦ b j.succ)
      (fun j n ↦ hnn j.succ n) (fun j ↦ hs j.succ)
    have ih_eq := tsum_fin_pi_prod_eq_prod (fun j : Fin r ↦ b j.succ)
      (fun j n ↦ hnn j.succ n) (fun j ↦ hs j.succ)
    have hnorm0 := (hs 0).congr fun n ↦ (Real.norm_of_nonneg (hnn 0 n)).symm
    have hnorm_tail := ih_s.congr fun tail ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hnn j.succ (tail j))).symm
    have hcongr : (∑' p : ℕ × (Fin r → ℕ), ∏ j : Fin (r + 1), b j (e p j)) =
        ∑' p : ℕ × (Fin r → ℕ), b 0 p.1 * ∏ j : Fin r, b j.succ (p.2 j) :=
      tsum_congr fun p ↦ by
        dsimp [e]
        rw [Fin.prod_univ_succ]
        simp
    rw [hcongr, ← tsum_mul_tsum_of_summable_norm hnorm0 hnorm_tail, ih_eq, Fin.prod_univ_succ]

/-- Cartan double-coset shell volume growth `0 ≤ V(c) ≤ C_V * q^{∑_i 2 ρ_H(i) λ_i(c)}`. -/
def IsCartanShellVolume {r : ℕ} (q C_V : ℝ) (ρ_H : Fin r → ℝ) (V : (Fin r → ℕ) → ℝ) : Prop :=
  ∀ c : Fin r → ℕ, 0 ≤ V c ∧ V c ≤ C_V * q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ))

/-- Harish-Chandra tempered decay `‖Φ(c)‖ ≤ C * (1 + |λ(c)|)^d * q^{- ∑_i ρ(i) λ_i(c)}`. -/
def HasTemperedShellDecay {r : ℕ} (q C : ℝ) (d : ℕ) (ρ : Fin r → ℝ)
    (Φ : (Fin r → ℕ) → ℂ) : Prop :=
  ∀ c : Fin r → ℕ, ‖Φ c‖ ≤
    C * (1 + (dominantWeightLen c : ℝ)) ^ d * q ^ (-(∑ i : Fin r, ρ i * (dominantWeight c i : ℝ)))

/-- Pure exponential Cartan shell volume `q^{∑_i 2 ρ_H(i) λ_i(c)}` satisfies
`IsCartanShellVolume`. -/
theorem isCartanShellVolume_pureRpow {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (ρ_H : Fin r → ℝ) :
    IsCartanShellVolume q 1 ρ_H
      (fun c ↦ q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ))) :=
  fun _ ↦ ⟨Real.rpow_nonneg hq _, (one_mul _).symm.le⟩

/-- Canonical Harish-Chandra envelope `(1 + |λ(c)|)^d q^{-∑_i ρ(i) λ_i(c)}` satisfies
`HasTemperedShellDecay`. -/
theorem hasTemperedShellDecay_pureRpow {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (d : ℕ) (ρ : Fin r → ℝ) :
    HasTemperedShellDecay q 1 d ρ (fun c ↦ (((1 + (dominantWeightLen c : ℝ)) ^ d *
      q ^ (-(∑ i : Fin r, ρ i * (dominantWeight c i : ℝ))) : ℝ) : ℂ)) :=
  fun _ ↦ by rw [Complex.norm_of_nonneg (by positivity), one_mul]

/-- The non-Archimedean local Bessel Cartan-shell series `∑'_{c ∈ ℕ^r} V(c) * Φ₁(c) * Φ₂(c)`. -/
noncomputable def localBesselSeries {r : ℕ} (V : (Fin r → ℕ) → ℝ)
    (Φ₁ Φ₂ : (Fin r → ℕ) → ℂ) : ℂ :=
  ∑' c : Fin r → ℕ, (V c : ℂ) * Φ₁ c * Φ₂ c

/-- Explicit closed-form constant bounding the rank-`r` non-Archimedean Bessel Cartan series. -/
noncomputable def nonArchBesselConst (r d : ℕ) (q ε : ℝ) : ℝ :=
  (((r + 1 : ℝ) ^ d * (Nat.factorial d : ℝ)) / (1 - q ^ (-ε)) ^ (d + 1)) ^ r

private lemma rpow_neg_mul_sum_eq_prod {q ε : ℝ} (hq0 : 0 < q) :
    ∀ {r : ℕ} (c : Fin r → ℕ),
      q ^ (-ε * ∑ j : Fin r, (c j : ℝ)) = ∏ j : Fin r, (q ^ (-ε)) ^ (c j)
  | 0, _ => by simp
  | r + 1, c => by
    rw [Fin.sum_univ_succ, mul_add, Real.rpow_add hq0, Fin.prod_univ_succ,
      Real.rpow_mul hq0.le, Real.rpow_natCast,
      rpow_neg_mul_sum_eq_prod hq0 (fun j : Fin r ↦ c j.succ)]

private noncomputable def nonArchDomFactor (r d : ℕ) (q ε : ℝ) (_ : Fin r) (n : ℕ) : ℝ :=
  (r + 1 : ℝ) ^ d * ((1 + (n : ℝ)) ^ d * (q ^ (-ε)) ^ n)

private lemma summable_nonArchDom {r d : ℕ} {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    Summable (fun c : Fin r → ℕ ↦ ∏ j : Fin r, nonArchDomFactor r d q ε j (c j)) := by
  have hθ₀ : 0 ≤ q ^ (-ε) := Real.rpow_nonneg (lt_trans zero_lt_one hq).le (-ε)
  have hθ₁ : q ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hε)
  refine summable_fin_pi_prod_of_nonneg (nonArchDomFactor r d q ε) (fun _ _ ↦ ?_) fun _ ↦
    (summable_one_add_pow_mul_geometric hθ₀ hθ₁ d).mul_left _
  unfold nonArchDomFactor
  positivity

section NonArchConvergence

variable {r d₁ d₂ : ℕ} {q ε C_V C₁ C₂ : ℝ} {ρ_H ρ₁ ρ₂ : Fin r → ℝ}
  {V : (Fin r → ℕ) → ℝ} {Φ₁ Φ₂ : (Fin r → ℕ) → ℂ}

/-- Pointwise coordinate-factored majorant for each Cartan shell summand `‖V(c) Φ₁(c) Φ₂(c)‖`. -/
theorem nonArchShellTerm_norm_le
    (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i) (hV : IsCartanShellVolume q C_V ρ_H V)
    (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁) (hΦ₂ : HasTemperedShellDecay q C₂ d₂ ρ₂ Φ₂)
    (c : Fin r → ℕ) :
    ‖(V c : ℂ) * Φ₁ c * Φ₂ c‖ ≤ C_V * C₁ * C₂ * ∏ j : Fin r,
      ((r + 1 : ℝ) ^ (d₁ + d₂) * (1 + (c j : ℝ)) ^ (d₁ + d₂) * (q ^ (-ε)) ^ (c j)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hV c).1, mul_assoc]
  have hmul12 := mul_le_mul (hΦ₁ c) (hΦ₂ c) (norm_nonneg _) (by positivity)
  have hmul123 :=
    mul_le_mul (hV c).2 hmul12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hexp_le : (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ)) +
      (-(∑ i : Fin r, ρ₁ i * (dominantWeight c i : ℝ))) +
      (-(∑ i : Fin r, ρ₂ i * (dominantWeight c i : ℝ))) ≤ -ε * ∑ j : Fin r, (c j : ℝ) := by
    have hcomb : (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ)) +
        (-(∑ i : Fin r, ρ₁ i * (dominantWeight c i : ℝ))) +
        (-(∑ i : Fin r, ρ₂ i * (dominantWeight c i : ℝ))) =
          -(∑ i : Fin r, (ρ₁ i + ρ₂ i - 2 * ρ_H i) * (dominantWeight c i : ℝ)) := by
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hlow : ε * (dominantWeightLen c : ℝ) ≤
        ∑ i : Fin r, (ρ₁ i + ρ₂ i - 2 * ρ_H i) * (dominantWeight c i : ℝ) := by
      unfold dominantWeightLen
      rw [Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmargin i) (Nat.cast_nonneg _)
    have hcor : ∑ j : Fin r, (c j : ℝ) ≤ (dominantWeightLen c : ℝ) := by
      exact_mod_cast sum_coroot_le_dominantWeightLen c
    linarith [mul_le_mul_of_nonneg_left hcor hε.le]
  have hqpow : q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ)) *
      q ^ (-(∑ i : Fin r, ρ₁ i * (dominantWeight c i : ℝ))) *
      q ^ (-(∑ i : Fin r, ρ₂ i * (dominantWeight c i : ℝ))) ≤ ∏ j : Fin r, (q ^ (-ε)) ^ (c j) := by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0, ← rpow_neg_mul_sum_eq_prod hq0 c]
    exact Real.rpow_le_rpow_of_exponent_le hq.le hexp_le
  have hpoly : (1 + (dominantWeightLen c : ℝ)) ^ (d₁ + d₂) ≤
      ∏ j : Fin r, ((r + 1 : ℝ) ^ (d₁ + d₂) * (1 + (c j : ℝ)) ^ (d₁ + d₂)) := by
    have hcast : (dominantWeightLen c : ℝ) ≤ (r : ℝ) * ∑ j : Fin r, (c j : ℝ) := by
      exact_mod_cast dominantWeightLen_le_mul_sum_coroot c
    rw [Finset.mul_sum] at hcast
    have hlen_le : 1 + (dominantWeightLen c : ℝ) ≤ ∏ j : Fin r, ((r + 1 : ℝ) * (1 + (c j : ℝ))) :=
      le_trans (by linarith) (le_trans (one_add_sum_le_prod_one_add _ fun _ ↦ by positivity)
        (fin_prod_le_prod_of_nonneg (fun _ ↦ by positivity) fun j ↦ by
          nlinarith [Nat.cast_nonneg (α := ℝ) (c j), Nat.cast_nonneg (α := ℝ) r]))
    refine le_trans (pow_le_pow_left₀ (by positivity) hlen_le (d₁ + d₂)) ?_
    rw [← Finset.prod_pow]
    exact le_of_eq (Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _)
  have hring : (C_V * q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ))) *
      ((C₁ * (1 + (dominantWeightLen c : ℝ)) ^ d₁ *
        q ^ (-(∑ i : Fin r, ρ₁ i * (dominantWeight c i : ℝ)))) *
      (C₂ * (1 + (dominantWeightLen c : ℝ)) ^ d₂ *
        q ^ (-(∑ i : Fin r, ρ₂ i * (dominantWeight c i : ℝ))))) =
      C_V * C₁ * C₂ * ((1 + (dominantWeightLen c : ℝ)) ^ (d₁ + d₂) *
        (q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ)) *
          q ^ (-(∑ i : Fin r, ρ₁ i * (dominantWeight c i : ℝ))) *
          q ^ (-(∑ i : Fin r, ρ₂ i * (dominantWeight c i : ℝ))))) := by
    rw [pow_add]
    ring
  refine le_trans (le_of_le_of_eq hmul123 hring) ?_
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hpoly hqpow (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity))
    (by positivity)

/-- **Liu (2016, Prop. 2.1) & Harris (2014, §2.3), Non-Archimedean Absolute Convergence**. -/
theorem summable_norm_localBesselSeries (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hV : IsCartanShellVolume q C_V ρ_H V) (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ ρ₂ Φ₂) :
    Summable (fun c : Fin r → ℕ ↦ ‖(V c : ℂ) * Φ₁ c * Φ₂ c‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun c ↦ by simpa only [nonArchDomFactor, mul_assoc] using
      nonArchShellTerm_norm_le hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂ c)
    ((summable_nonArchDom (r := r) (d := d₁ + d₂) hq hε).mul_left (C_V * C₁ * C₂))

/-- Complex summability of the non-Archimedean local Bessel Cartan-shell series. -/
theorem summable_localBesselSeries (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hV : IsCartanShellVolume q C_V ρ_H V) (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ ρ₂ Φ₂) :
    Summable (fun c : Fin r → ℕ ↦ (V c : ℂ) * Φ₁ c * Φ₂ c) :=
  (summable_norm_localBesselSeries hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂).of_norm

/-- Quantitative `tsum` bound on the absolute local Bessel Cartan-shell series. -/
theorem tsum_norm_localBesselSeries_le (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hV : IsCartanShellVolume q C_V ρ_H V) (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ ρ₂ Φ₂) :
    (∑' c : Fin r → ℕ, ‖(V c : ℂ) * Φ₁ c * Φ₂ c‖) ≤
      C_V * C₁ * C₂ * nonArchBesselConst r (d₁ + d₂) q ε := by
  have hθ₀ : 0 ≤ q ^ (-ε) := Real.rpow_nonneg (lt_trans zero_lt_one hq).le (-ε)
  have hθ₁ : q ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hε)
  have hs := summable_norm_localBesselSeries hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂
  have hb_nn : ∀ j n, 0 ≤ nonArchDomFactor r (d₁ + d₂) q ε j n := fun _ _ ↦ by
    unfold nonArchDomFactor
    positivity
  have hb_sum : ∀ j, Summable (nonArchDomFactor r (d₁ + d₂) q ε j) := fun _ ↦
    (summable_one_add_pow_mul_geometric hθ₀ hθ₁ (d₁ + d₂)).mul_left _
  refine le_trans (hs.tsum_le_tsum
    (fun c ↦ by simpa only [nonArchDomFactor, mul_assoc] using
      nonArchShellTerm_norm_le hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂ c)
    ((summable_nonArchDom (r := r) (d := d₁ + d₂) hq hε).mul_left (C_V * C₁ * C₂))) ?_
  rw [tsum_mul_left, tsum_fin_pi_prod_eq_prod _ hb_nn hb_sum]
  unfold nonArchBesselConst
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Finset.prod_const, Finset.card_fin] using fin_prod_le_prod_of_nonneg (r := r)
    (g := fun _ ↦ ((r + 1 : ℝ) ^ (d₁ + d₂) * (Nat.factorial (d₁ + d₂) : ℝ)) /
      (1 - q ^ (-ε)) ^ (d₁ + d₂ + 1)) (fun j ↦ tsum_nonneg fun n ↦ hb_nn j n) fun _ ↦ by
      unfold nonArchDomFactor
      rw [tsum_mul_left, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (tsum_one_add_pow_mul_geometric_le hθ₀ hθ₁ (d₁ + d₂)) (by positivity)

/-- Quantitative norm bound on `localBesselSeries V Φ₁ Φ₂`. -/
theorem norm_localBesselSeries_le (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hV : IsCartanShellVolume q C_V ρ_H V) (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ ρ₂ Φ₂) :
    ‖localBesselSeries V Φ₁ Φ₂‖ ≤ C_V * C₁ * C₂ * nonArchBesselConst r (d₁ + d₂) q ε :=
  le_trans (norm_tsum_le_tsum_norm
    (summable_norm_localBesselSeries hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂))
    (tsum_norm_localBesselSeries_le hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hΦ₂)

end NonArchConvergence

/-- Harish-Chandra exponent `ρ_H(i) - θ₁` of a `θ₁`-tempered representation on `H = U_m`. -/
noncomputable def ggpTemperedExponent₁ {r : ℕ} (ρ_H : Fin r → ℝ) (θ₁ : ℝ) (i : Fin r) : ℝ :=
  ρ_H i - θ₁

/-- Harish-Chandra exponent `ρ_H(i) + 1/2 - θ₂` of a `θ₂`-tempered representation on `G`. -/
noncomputable def ggpTemperedExponent₂ {r : ℕ} (ρ_H : Fin r → ℝ) (θ₂ : ℝ) (i : Fin r) : ℝ :=
  ρ_H i + 1 / 2 - θ₂

/-- Exact GGP exponent margin identity `ρ₁(i) + ρ₂(i) - 2 ρ_H(i) = 1/2 - (θ₁ + θ₂)`. -/
theorem ggpExponentMargin_eq {r : ℕ} (ρ_H : Fin r → ℝ) (θ₁ θ₂ : ℝ) (i : Fin r) :
    ggpTemperedExponent₁ ρ_H θ₁ i + ggpTemperedExponent₂ ρ_H θ₂ i - 2 * ρ_H i =
      1 / 2 - (θ₁ + θ₂) := by
  unfold ggpTemperedExponent₁ ggpTemperedExponent₂
  ring

/-- **GGP `(θ₁, θ₂)`-Tempered Convergence (`θ₁ + θ₂ < 1 / 2`)** on `U_m × U_{m+1}`. -/
theorem summable_localBesselSeries_of_theta_sum_lt_half {r d₁ d₂ : ℕ} {q θ₁ θ₂ C_V C₁ C₂ : ℝ}
    {ρ_H : Fin r → ℝ} {V : (Fin r → ℕ) → ℝ} {Φ₁ Φ₂ : (Fin r → ℕ) → ℂ}
    (hq : 1 < q) (hθ : θ₁ + θ₂ < 1 / 2) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hV : IsCartanShellVolume q C_V ρ_H V)
    (hΦ₁ : HasTemperedShellDecay q C₁ d₁ (ggpTemperedExponent₁ ρ_H θ₁) Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ (ggpTemperedExponent₂ ρ_H θ₂) Φ₂) :
    Summable (fun c : Fin r → ℕ ↦ (V c : ℂ) * Φ₁ c * Φ₂ c) :=
  summable_localBesselSeries (ε := 1 / 2 - (θ₁ + θ₂)) hq (by linarith) hCV hC₁ hC₂
    (fun i ↦ (ggpExponentMargin_eq ρ_H θ₁ θ₂ i).ge) hV hΦ₁ hΦ₂

/-- Quantitative norm bound under the GGP condition `θ₁ + θ₂ < 1 / 2`. -/
theorem norm_localBesselSeries_le_of_theta_sum_lt_half {r d₁ d₂ : ℕ} {q θ₁ θ₂ C_V C₁ C₂ : ℝ}
    {ρ_H : Fin r → ℝ} {V : (Fin r → ℕ) → ℝ} {Φ₁ Φ₂ : (Fin r → ℕ) → ℂ}
    (hq : 1 < q) (hθ : θ₁ + θ₂ < 1 / 2) (hCV : 0 ≤ C_V) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hV : IsCartanShellVolume q C_V ρ_H V)
    (hΦ₁ : HasTemperedShellDecay q C₁ d₁ (ggpTemperedExponent₁ ρ_H θ₁) Φ₁)
    (hΦ₂ : HasTemperedShellDecay q C₂ d₂ (ggpTemperedExponent₂ ρ_H θ₂) Φ₂) :
    ‖localBesselSeries V Φ₁ Φ₂‖ ≤
      C_V * C₁ * C₂ * nonArchBesselConst r (d₁ + d₂) q (1 / 2 - (θ₁ + θ₂)) :=
  norm_localBesselSeries_le (ε := 1 / 2 - (θ₁ + θ₂)) hq (by linarith) hCV hC₁ hC₂
    (fun i ↦ (ggpExponentMargin_eq ρ_H θ₁ θ₂ i).ge) hV hΦ₁ hΦ₂

/-! ## Section 2: Archimedean Measure-Theoretic Local Bessel Integral -/

/-- Constant `(2 / ε) * (1 + 2 * (d + 1) / ε) ^ d` bounding `∫_{t ≥ 0} (1 + t)^d e^{-ε t}`. -/
noncomputable def archPolyExpConst (d : ℕ) (ε : ℝ) : ℝ :=
  (2 / ε) * (1 + 2 * ((d : ℝ) + 1) / ε) ^ d

/-- Rescaled exponential majorant `(1 + t)^d e^{-ε t} ≤ (1 + 2(d+1)/ε)^d e^{-(ε/2) t}`
on `t ≥ 0`. -/
theorem one_add_pow_mul_exp_neg_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (d : ℕ) :
    (1 + t) ^ d * Real.exp (-ε * t) ≤
      (1 + 2 * ((d : ℝ) + 1) / ε) ^ d * Real.exp (-(ε / 2) * t) := by
  let η : ℝ := ε / (2 * ((d : ℝ) + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have h1_div_η : 1 / η = 2 * ((d : ℝ) + 1) / ε := by
    dsimp [η]
    field_simp
  have hlin : 1 + t ≤ (1 + 1 / η) * (1 + η * t) := by
    have hprod : (1 + 1 / η) * (1 + η * t) = 1 + t + 1 / η + η * t := by
      field_simp [hη.ne']
      ring
    linarith [one_div_pos.mpr hη, mul_nonneg hη.le ht]
  have hbase : 1 + t ≤ (1 + 2 * ((d : ℝ) + 1) / ε) * Real.exp (η * t) := by
    rw [← h1_div_η]
    exact le_trans hlin (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (η * t)]) (by positivity))
  have hpow : (1 + t) ^ d ≤ (1 + 2 * ((d : ℝ) + 1) / ε) ^ d * Real.exp ((d : ℝ) * (η * t)) := by
    rw [Real.exp_nat_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hbase d
  have hdη : (d : ℝ) * (η * t) + (-ε * t) ≤ -(ε / 2) * t := by
    have hfrac : (d : ℝ) * η ≤ ε / 2 := by
      dsimp [η]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hfrac ht]
  refine le_trans (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)) ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdη) (by positivity)

/-- Lebesgue integrability of `t ↦ exp (-c * t)` on `Set.Ici (0 : ℝ)` for `c > 0`. -/
theorem integrableOn_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ici 0) :=
  (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0)

/-- Exact evaluation `∫_{t ∈ [0, ∞)} exp (-c * t) dt = 1 / c` for `c > 0`. -/
theorem integral_exp_neg_mul_Ici {c : ℝ} (hc : 0 < c) :
    (∫ t : ℝ in Set.Ici 0, Real.exp (-c * t)) = 1 / c := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- Lebesgue integrability of `t ↦ (1 + t)^d * exp (-ε * t)` on `Set.Ici (0 : ℝ)` for `ε > 0`. -/
theorem integrableOn_one_add_pow_mul_exp_Ici {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (1 + t) ^ d * Real.exp (-ε * t)) (Set.Ici 0) := by
  have hdom := (integrableOn_exp_neg_mul_Ici (half_pos hε)).const_mul
    ((1 + 2 * ((d : ℝ) + 1) / ε) ^ d)
  have hcont : Continuous (fun t : ℝ ↦ (1 + t) ^ d * Real.exp (-ε * t)) := by fun_prop
  refine hdom.mono' hcont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ici).mpr
    (Eventually.of_forall fun t ht ↦ ?_))
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (by linarith [Set.mem_Ici.mp ht]) d) (Real.exp_nonneg _))]
  exact one_add_pow_mul_exp_neg_le hε (Set.mem_Ici.mp ht) d

/-- Quantitative bound `∫_{t ≥ 0} (1 + t)^d e^{-ε t} dt ≤ archPolyExpConst d ε`. -/
theorem integral_one_add_pow_mul_exp_Ici_le {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    (∫ t : ℝ in Set.Ici 0, (1 + t) ^ d * Real.exp (-ε * t)) ≤ archPolyExpConst d ε := by
  have hint1 := integrableOn_one_add_pow_mul_exp_Ici hε d
  have hint2 := (integrableOn_exp_neg_mul_Ici (half_pos hε)).const_mul
    ((1 + 2 * ((d : ℝ) + 1) / ε) ^ d)
  refine le_trans (setIntegral_mono_on hint1 hint2 measurableSet_Ici fun t ht ↦
    one_add_pow_mul_exp_neg_le hε (Set.mem_Ici.mp ht) d) ?_
  rw [integral_const_mul, integral_exp_neg_mul_Ici (half_pos hε)]
  unfold archPolyExpConst
  field_simp [hε.ne']
  exact le_rfl

/-- Rank-1 Archimedean Cartan Jacobian bound `‖J_H(t)‖ ≤ C_J * exp(2 ρ_H t)` on `[0, ∞)`. -/
def IsArchJacobianBound (C_J ρ_H : ℝ) (J_H : ℝ → ℝ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), ‖J_H t‖ ≤ C_J * Real.exp (2 * ρ_H * t)

/-- Rank-1 Archimedean Harish-Chandra decay `‖φ(t)‖ ≤ C * (1 + t)^d * exp(-ρ t)` on `[0, ∞)`. -/
def HasArchTemperedDecay (C : ℝ) (d : ℕ) (ρ : ℝ) (φ : ℝ → ℂ) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), ‖φ t‖ ≤ C * (1 + t) ^ d * Real.exp (-ρ * t)

/-- Pure exponential Weyl density `exp(2 ρ_H t)` satisfies `IsArchJacobianBound`. -/
theorem isArchJacobianBound_exp (ρ_H : ℝ) :
    IsArchJacobianBound 1 ρ_H (fun t ↦ Real.exp (2 * ρ_H * t)) :=
  fun _ _ ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]

/-- Canonical Archimedean envelope `(1 + t)^d exp(-ρ t)` satisfies `HasArchTemperedDecay`. -/
theorem hasArchTemperedDecay_exp (d : ℕ) (ρ : ℝ) :
    HasArchTemperedDecay 1 d ρ (fun t ↦ (((1 + t) ^ d * Real.exp (-ρ * t) : ℝ) : ℂ)) :=
  fun t ht ↦ by
    rw [Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith [Set.mem_Ici.mp ht]) d)
      (Real.exp_nonneg _)), one_mul]

/-- Rank-1 Archimedean local Bessel Cartan integral `∫_{t ∈ [0, ∞)} J_H(t) φ₁(t) φ₂(t) dt`. -/
noncomputable def archBesselIntegral (J_H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ in Set.Ici 0, (J_H t : ℂ) * φ₁ t * φ₂ t

/-- The multi-rank Archimedean positive Weyl chamber `{t : Fin r → ℝ | ∀ i, 0 ≤ t i}`. -/
def archChamber (r : ℕ) : Set (Fin r → ℝ) := {t | ∀ i : Fin r, 0 ≤ t i}

/-- `archChamber r` is `Set.univ.pi (fun _ ↦ Set.Ici 0)`. -/
theorem archChamber_eq_univ_pi (r : ℕ) :
    archChamber r = Set.univ.pi (fun _ : Fin r ↦ Set.Ici (0 : ℝ)) := by
  ext t
  simp only [archChamber, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ici]

/-- Measurability of `archChamber r`. -/
theorem measurableSet_archChamber (r : ℕ) : MeasurableSet (archChamber r) := by
  rw [archChamber_eq_univ_pi]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

/-- Multi-rank Archimedean Jacobian bound `‖J_H(t)‖ ≤ C_J * exp(∑_i 2 ρ_H(i) t_i)`
on `archChamber r`. -/
def IsMultiRankArchJacobian {r : ℕ} (C_J : ℝ) (ρ_H : Fin r → ℝ) (J_H : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ t ∈ archChamber r, ‖J_H t‖ ≤ C_J * Real.exp (∑ i : Fin r, 2 * ρ_H i * t i)

/-- Multi-rank Archimedean Harish-Chandra decay on `archChamber r`. -/
def HasMultiRankArchDecay {r : ℕ} (C : ℝ) (d : ℕ) (ρ : Fin r → ℝ) (φ : (Fin r → ℝ) → ℂ) : Prop :=
  ∀ t ∈ archChamber r,
    ‖φ t‖ ≤ C * (1 + ∑ i : Fin r, t i) ^ d * Real.exp (-(∑ i : Fin r, ρ i * t i))

/-- Pure multi-rank exponential Weyl density satisfies `IsMultiRankArchJacobian`. -/
theorem isMultiRankArchJacobian_exp {r : ℕ} (ρ_H : Fin r → ℝ) :
    IsMultiRankArchJacobian 1 ρ_H (fun t ↦ Real.exp (∑ i : Fin r, 2 * ρ_H i * t i)) :=
  fun _ _ ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _), one_mul]
/-- Multi-rank hyperbolic Weyl density `∏ i, (sinh t_i)^{k_i}` satisfies
`IsMultiRankArchJacobian`. -/
theorem isMultiRankArchJacobian_sinh_prod {r : ℕ} (k : Fin r → ℕ) :
    IsMultiRankArchJacobian 1 (fun i ↦ (k i : ℝ) / 2)
      (fun t ↦ ∏ i : Fin r, (Real.sinh (t i)) ^ (k i)) := fun t ht ↦ by
  have hsinh_nn : ∀ i : Fin r, 0 ≤ Real.sinh (t i) := fun i ↦ by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_exp.mpr (by linarith [ht i] : -t i ≤ t i)]
  have hnn : ∀ i : Fin r, 0 ≤ (Real.sinh (t i)) ^ (k i) := fun i ↦ pow_nonneg (hsinh_nn i) _
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ hnn i), one_mul, Real.exp_sum]
  refine fin_prod_le_prod_of_nonneg hnn fun i ↦ ?_
  have hle : Real.sinh (t i) ≤ Real.exp (t i) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-t i), Real.exp_pos (t i)]
  have hpow := pow_le_pow_left₀ (hsinh_nn i) hle (k i)
  rwa [← Real.exp_nat_mul, show (k i : ℝ) * t i = 2 * ((k i : ℝ) / 2) * t i by ring] at hpow
/-- Canonical multi-rank Harish-Chandra envelope satisfies `HasMultiRankArchDecay`. -/
theorem hasMultiRankArchDecay_exp {r : ℕ} (d : ℕ) (ρ : Fin r → ℝ) :
    HasMultiRankArchDecay 1 d ρ (fun t ↦
      (((1 + ∑ i : Fin r, t i) ^ d * Real.exp (-(∑ i : Fin r, ρ i * t i)) : ℝ) : ℂ)) :=
  fun t ht ↦ by
    have hsum : 0 ≤ ∑ i : Fin r, t i := Finset.sum_nonneg fun i _ ↦ ht i
    rw [Complex.norm_of_nonneg (mul_nonneg (pow_nonneg (by linarith) d) (Real.exp_nonneg _)),
      one_mul]
/-- Tensor-product linear-exponential Harish-Chandra envelope satisfies `HasMultiRankArchDecay`. -/
theorem hasMultiRankArchDecay_prod {r : ℕ} (ρ : Fin r → ℝ) :
    HasMultiRankArchDecay 1 r ρ (fun t ↦
      ∏ i : Fin r, (((1 + t i) * Real.exp (-ρ i * t i) : ℝ) : ℂ)) := fun t ht ↦ by
  have hneg : -(∑ i : Fin r, ρ i * t i) = ∑ i : Fin r, -ρ i * t i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpow : (1 + ∑ i : Fin r, t i) ^ r = ∏ _i : Fin r, (1 + ∑ j : Fin r, t j) := by
    simp [Finset.prod_const]
  rw [norm_prod, one_mul, hneg, Real.exp_sum, hpow, ← Finset.prod_mul_distrib]
  refine fin_prod_le_prod_of_nonneg (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hti : t i ≤ ∑ j : Fin r, t j := Finset.single_le_sum (fun j _ ↦ ht j) (Finset.mem_univ i)
  rw [Complex.norm_of_nonneg (mul_nonneg (by linarith [ht i]) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

/-- Multi-rank Archimedean local Bessel Cartan integral over `archChamber r`. -/
noncomputable def multiRankArchBesselIntegral {r : ℕ}
    (J_H : (Fin r → ℝ) → ℝ) (φ₁ φ₂ : (Fin r → ℝ) → ℂ) : ℂ :=
  ∫ t in archChamber r, (J_H t : ℂ) * φ₁ t * φ₂ t

section ArchRankOne

variable {d₁ d₂ : ℕ} {ρ_H ρ₁ ρ₂ C_J C₁ C₂ : ℝ} {J_H : ℝ → ℝ}

private lemma archShellTerm_norm_le {t : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (ht : 0 ≤ t) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁)
    (hJ : ‖J_H t‖ ≤ C_J * Real.exp (2 * ρ_H * t))
    (hφ₁ : ‖φ₁ t‖ ≤ C₁ * (1 + t) ^ d₁ * Real.exp (-ρ₁ * t))
    (hφ₂ : ‖φ₂ t‖ ≤ C₂ * (1 + t) ^ d₂ * Real.exp (-ρ₂ * t)) :
    ‖(J_H t : ℂ) * φ₁ t * φ₂ t‖ ≤
      C_J * C₁ * C₂ * ((1 + t) ^ (d₁ + d₂) * Real.exp (-(ρ₁ + ρ₂ - 2 * ρ_H) * t)) := by
  have ht1 : 0 ≤ 1 + t := by linarith
  rw [norm_mul, norm_mul, Complex.norm_real, mul_assoc]
  have h12 := mul_le_mul hφ₁ hφ₂ (norm_nonneg _) (by positivity)
  have h123 := mul_le_mul hJ h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  refine le_trans h123 ?_
  have hexp : Real.exp (2 * ρ_H * t) * Real.exp (-ρ₁ * t) * Real.exp (-ρ₂ * t) =
      Real.exp (-(ρ₁ + ρ₂ - 2 * ρ_H) * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [pow_add, ← hexp]
  ring_nf
  exact le_rfl

/-- **Liu (2016, Prop. 2.1), Archimedean Lebesgue Integrability** on `Set.Ici (0 : ℝ)`. -/
theorem integrableOn_archBesselIntegral {φ₁ φ₂ : ℝ → ℂ}
    (hmargin : 0 < ρ₁ + ρ₂ - 2 * ρ_H) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hmJ : AEStronglyMeasurable J_H (volume.restrict (Set.Ici 0)))
    (hm₁ : AEStronglyMeasurable φ₁ (volume.restrict (Set.Ici 0)))
    (hm₂ : AEStronglyMeasurable φ₂ (volume.restrict (Set.Ici 0)))
    (hJ : IsArchJacobianBound C_J ρ_H J_H)
    (hφ₁ : HasArchTemperedDecay C₁ d₁ ρ₁ φ₁) (hφ₂ : HasArchTemperedDecay C₂ d₂ ρ₂ φ₂) :
    IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * φ₂ t) (Set.Ici 0) := by
  have hdom := (integrableOn_one_add_pow_mul_exp_Ici hmargin (d₁ + d₂)).const_mul (C_J * C₁ * C₂)
  have hmJ_c := Complex.continuous_ofReal.comp_aestronglyMeasurable hmJ
  refine hdom.mono' ((hmJ_c.mul hm₁).mul hm₂) ((ae_restrict_iff' measurableSet_Ici).mpr
    (Eventually.of_forall fun t ht ↦
      archShellTerm_norm_le (Set.mem_Ici.mp ht) hCJ hC₁ (hJ t ht) (hφ₁ t ht) (hφ₂ t ht)))

/-- Specialization of `integrableOn_archBesselIntegral` to continuous functions on `[0, ∞)`. -/
theorem integrableOn_archBesselIntegral_of_continuousOn {φ₁ φ₂ : ℝ → ℂ}
    (hmargin : 0 < ρ₁ + ρ₂ - 2 * ρ_H) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcJ : ContinuousOn J_H (Set.Ici 0))
    (hc₁ : ContinuousOn φ₁ (Set.Ici 0)) (hc₂ : ContinuousOn φ₂ (Set.Ici 0))
    (hJ : IsArchJacobianBound C_J ρ_H J_H)
    (hφ₁ : HasArchTemperedDecay C₁ d₁ ρ₁ φ₁) (hφ₂ : HasArchTemperedDecay C₂ d₂ ρ₂ φ₂) :
    IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * φ₂ t) (Set.Ici 0) :=
  integrableOn_archBesselIntegral hmargin hCJ hC₁ hC₂
    (hcJ.aestronglyMeasurable measurableSet_Ici) (hc₁.aestronglyMeasurable measurableSet_Ici)
    (hc₂.aestronglyMeasurable measurableSet_Ici) hJ hφ₁ hφ₂

/-- Quantitative norm bound for the rank-1 Archimedean Bessel integral. -/
theorem norm_archBesselIntegral_le {φ₁ φ₂ : ℝ → ℂ}
    (hmargin : 0 < ρ₁ + ρ₂ - 2 * ρ_H) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hJ : IsArchJacobianBound C_J ρ_H J_H)
    (hφ₁ : HasArchTemperedDecay C₁ d₁ ρ₁ φ₁) (hφ₂ : HasArchTemperedDecay C₂ d₂ ρ₂ φ₂) :
    ‖archBesselIntegral J_H φ₁ φ₂‖ ≤
      C_J * C₁ * C₂ * archPolyExpConst (d₁ + d₂) (ρ₁ + ρ₂ - 2 * ρ_H) := by
  unfold archBesselIntegral
  have hdom := (integrableOn_one_add_pow_mul_exp_Ici hmargin (d₁ + d₂)).const_mul (C_J * C₁ * C₂)
  refine le_trans (norm_integral_le_of_norm_le hdom
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦
      archShellTerm_norm_le (Set.mem_Ici.mp ht) hCJ hC₁ (hJ t ht) (hφ₁ t ht) (hφ₂ t ht)))) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_one_add_pow_mul_exp_Ici_le hmargin (d₁ + d₂)) (by positivity)

/-- Complex linearity of `archBesselIntegral` in `φ₁`. -/
theorem archBesselIntegral_linear_left {φ₁ ψ₁ φ₂ : ℝ → ℂ} (a b : ℂ)
    (h₁ : IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * φ₂ t) (Set.Ici 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * ψ₁ t * φ₂ t) (Set.Ici 0)) :
    archBesselIntegral J_H (a • φ₁ + b • ψ₁) φ₂ =
      a * archBesselIntegral J_H φ₁ φ₂ + b * archBesselIntegral J_H ψ₁ φ₂ := by
  unfold archBesselIntegral
  have heq : (fun t : ℝ ↦ (J_H t : ℂ) * (a * φ₁ t + b * ψ₁ t) * φ₂ t) =
      fun t ↦ a * ((J_H t : ℂ) * φ₁ t * φ₂ t) + b * ((J_H t : ℂ) * ψ₁ t * φ₂ t) :=
    funext fun _ ↦ by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq,
    integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul]

/-- Complex linearity of `archBesselIntegral` in `φ₂`. -/
theorem archBesselIntegral_linear_right {φ₁ φ₂ ψ₂ : ℝ → ℂ} (a b : ℂ)
    (h₁ : IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * φ₂ t) (Set.Ici 0))
    (h₂ : IntegrableOn (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * ψ₂ t) (Set.Ici 0)) :
    archBesselIntegral J_H φ₁ (a • φ₂ + b • ψ₂) =
      a * archBesselIntegral J_H φ₁ φ₂ + b * archBesselIntegral J_H φ₁ ψ₂ := by
  unfold archBesselIntegral
  have heq : (fun t : ℝ ↦ (J_H t : ℂ) * φ₁ t * (a * φ₂ t + b * ψ₂ t)) =
      fun t ↦ a * ((J_H t : ℂ) * φ₁ t * φ₂ t) + b * ((J_H t : ℂ) * φ₁ t * ψ₂ t) :=
    funext fun _ ↦ by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heq,
    integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul]

/-- Complex conjugation identity for `archBesselIntegral` when `J_H` is real-valued. -/
theorem conj_archBesselIntegral (J_H : ℝ → ℝ) (φ₁ φ₂ : ℝ → ℂ) :
    starRingEnd ℂ (archBesselIntegral J_H φ₁ φ₂) =
      archBesselIntegral J_H (fun t ↦ starRingEnd ℂ (φ₁ t)) (fun t ↦ starRingEnd ℂ (φ₂ t)) := by
  unfold archBesselIntegral
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  rw [map_mul, map_mul, Complex.conj_ofReal]

/-- **Dominated Convergence for `archBesselIntegral`** under uniform Harish-Chandra majorants. -/
theorem tendsto_archBesselIntegral_of_dominated {φ₁ : ℕ → ℝ → ℂ} {φ₁_lim φ₂ : ℝ → ℂ}
    (hmargin : 0 < ρ₁ + ρ₂ - 2 * ρ_H) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hmJ : AEStronglyMeasurable J_H (volume.restrict (Set.Ici 0)))
    (hm₁ : ∀ n, AEStronglyMeasurable (φ₁ n) (volume.restrict (Set.Ici 0)))
    (hm₂ : AEStronglyMeasurable φ₂ (volume.restrict (Set.Ici 0)))
    (hJ : IsArchJacobianBound C_J ρ_H J_H)
    (hφ₁ : ∀ n, HasArchTemperedDecay C₁ d₁ ρ₁ (φ₁ n)) (hφ₂ : HasArchTemperedDecay C₂ d₂ ρ₂ φ₂)
    (htend : ∀ t ∈ Set.Ici (0 : ℝ), Tendsto (fun n ↦ φ₁ n t) atTop (𝓝 (φ₁_lim t))) :
    Tendsto (fun n ↦ archBesselIntegral J_H (φ₁ n) φ₂) atTop
      (𝓝 (archBesselIntegral J_H φ₁_lim φ₂)) := by
  unfold archBesselIntegral
  have hmJ_c := Complex.continuous_ofReal.comp_aestronglyMeasurable hmJ
  have hdom := (integrableOn_one_add_pow_mul_exp_Ici hmargin (d₁ + d₂)).const_mul (C_J * C₁ * C₂)
  exact tendsto_integral_of_dominated_convergence _ (fun n ↦ (hmJ_c.mul (hm₁ n)).mul hm₂) hdom
    (fun n ↦ (ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦
      archShellTerm_norm_le (Set.mem_Ici.mp ht) hCJ hC₁ (hJ t ht) (hφ₁ n t ht) (hφ₂ t ht)))
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦
      (tendsto_const_nhds.mul (htend t ht)).mul tendsto_const_nhds))

end ArchRankOne

section ArchMultiRank

variable {r d₁ d₂ : ℕ} {ε C_J C₁ C₂ : ℝ} {ρ_H ρ₁ ρ₂ : Fin r → ℝ}
  {J_H : (Fin r → ℝ) → ℝ} {φ₁ φ₂ : (Fin r → ℝ) → ℂ}

private lemma multiRankArchDom_integrableOn (d : ℕ) (hε : 0 < ε) :
    IntegrableOn (fun t : Fin r → ℝ ↦ ∏ i : Fin r, ((1 + t i) ^ d * Real.exp (-ε * t i)))
      (archChamber r) := by
  unfold IntegrableOn
  rw [archChamber_eq_univ_pi, MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi]
  exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrableOn_one_add_pow_mul_exp_Ici hε d

private lemma multiRankArchShell_norm_le {t : Fin r → ℝ} (ht : t ∈ archChamber r)
    (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hJ : ‖J_H t‖ ≤ C_J * Real.exp (∑ i : Fin r, 2 * ρ_H i * t i))
    (hφ₁ : ‖φ₁ t‖ ≤ C₁ * (1 + ∑ i : Fin r, t i) ^ d₁ * Real.exp (-(∑ i : Fin r, ρ₁ i * t i)))
    (hφ₂ : ‖φ₂ t‖ ≤ C₂ * (1 + ∑ i : Fin r, t i) ^ d₂ * Real.exp (-(∑ i : Fin r, ρ₂ i * t i))) :
    ‖(J_H t : ℂ) * φ₁ t * φ₂ t‖ ≤
      C_J * C₁ * C₂ * ∏ i : Fin r, ((1 + t i) ^ (d₁ + d₂) * Real.exp (-ε * t i)) := by
  have hsum_nn : 0 ≤ ∑ i : Fin r, t i := Finset.sum_nonneg fun i _ ↦ ht i
  have hsum1_nn : 0 ≤ 1 + ∑ i : Fin r, t i := by linarith
  rw [norm_mul, norm_mul, Complex.norm_real, mul_assoc]
  have h12 := mul_le_mul hφ₁ hφ₂ (norm_nonneg _) (by positivity)
  have h123 := mul_le_mul hJ h12 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  have hpoly : (1 + ∑ i : Fin r, t i) ^ (d₁ + d₂) ≤ ∏ i : Fin r, (1 + t i) ^ (d₁ + d₂) := by
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ hsum1_nn (one_add_sum_le_prod_one_add t ht) (d₁ + d₂)
  have hexp : Real.exp (∑ i : Fin r, 2 * ρ_H i * t i) *
      Real.exp (-(∑ i : Fin r, ρ₁ i * t i)) * Real.exp (-(∑ i : Fin r, ρ₂ i * t i)) ≤
        ∏ i : Fin r, Real.exp (-ε * t i) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [mul_le_mul_of_nonneg_right (hmargin i) (ht i)]
  have hring : (C_J * Real.exp (∑ i : Fin r, 2 * ρ_H i * t i)) *
      ((C₁ * (1 + ∑ i : Fin r, t i) ^ d₁ * Real.exp (-(∑ i : Fin r, ρ₁ i * t i))) *
      (C₂ * (1 + ∑ i : Fin r, t i) ^ d₂ * Real.exp (-(∑ i : Fin r, ρ₂ i * t i)))) =
      C_J * C₁ * C₂ * ((1 + ∑ i : Fin r, t i) ^ (d₁ + d₂) *
        (Real.exp (∑ i : Fin r, 2 * ρ_H i * t i) *
          Real.exp (-(∑ i : Fin r, ρ₁ i * t i)) * Real.exp (-(∑ i : Fin r, ρ₂ i * t i)))) := by
    rw [pow_add]
    ring
  refine le_trans (le_of_le_of_eq h123 hring) ?_
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hpoly hexp (by positivity)
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (by linarith [ht i]) _)) (by positivity)

/-- **Multi-Rank Archimedean Bessel Integrability** on `archChamber r`. -/
theorem integrableOn_multiRankArchBesselIntegral
    (hε : 0 < ε) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hmJ : AEStronglyMeasurable J_H (volume.restrict (archChamber r)))
    (hm₁ : AEStronglyMeasurable φ₁ (volume.restrict (archChamber r)))
    (hm₂ : AEStronglyMeasurable φ₂ (volume.restrict (archChamber r)))
    (hJ : IsMultiRankArchJacobian C_J ρ_H J_H)
    (hφ₁ : HasMultiRankArchDecay C₁ d₁ ρ₁ φ₁) (hφ₂ : HasMultiRankArchDecay C₂ d₂ ρ₂ φ₂) :
    IntegrableOn (fun t : Fin r → ℝ ↦ (J_H t : ℂ) * φ₁ t * φ₂ t) (archChamber r) := by
  have hdom := (multiRankArchDom_integrableOn (r := r) (d₁ + d₂) hε).const_mul (C_J * C₁ * C₂)
  have hmJ_c := Complex.continuous_ofReal.comp_aestronglyMeasurable hmJ
  refine hdom.mono' ((hmJ_c.mul hm₁).mul hm₂) ((ae_restrict_iff' (measurableSet_archChamber r)).mpr
    (Eventually.of_forall fun t ht ↦
      multiRankArchShell_norm_le ht hCJ hC₁ hC₂ hmargin (hJ t ht) (hφ₁ t ht) (hφ₂ t ht)))

/-- Quantitative norm bound for `multiRankArchBesselIntegral` over `archChamber r`. -/
theorem norm_multiRankArchBesselIntegral_le
    (hε : 0 < ε) (hCJ : 0 ≤ C_J) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hJ : IsMultiRankArchJacobian C_J ρ_H J_H)
    (hφ₁ : HasMultiRankArchDecay C₁ d₁ ρ₁ φ₁) (hφ₂ : HasMultiRankArchDecay C₂ d₂ ρ₂ φ₂) :
    ‖multiRankArchBesselIntegral J_H φ₁ φ₂‖ ≤
      C_J * C₁ * C₂ * (archPolyExpConst (d₁ + d₂) ε) ^ r := by
  unfold multiRankArchBesselIntegral
  have hdom := (multiRankArchDom_integrableOn (r := r) (d₁ + d₂) hε).const_mul (C_J * C₁ * C₂)
  refine le_trans (norm_integral_le_of_norm_le hdom
    ((ae_restrict_iff' (measurableSet_archChamber r)).mpr (Eventually.of_forall fun t ht ↦
      multiRankArchShell_norm_le ht hCJ hC₁ hC₂ hmargin (hJ t ht) (hφ₁ t ht) (hφ₂ t ht)))) ?_
  rw [integral_const_mul, archChamber_eq_univ_pi, MeasureTheory.volume_pi,
    MeasureTheory.Measure.restrict_pi_pi]
  have hpow := MeasureTheory.integral_fintype_prod_eq_pow
    (ι := Fin r) (μ := volume.restrict (Set.Ici (0 : ℝ)))
    (fun s : ℝ ↦ (1 + s) ^ (d₁ + d₂) * Real.exp (-ε * s))
  rw [Fintype.card_fin] at hpow
  rw [hpow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hint_nn : 0 ≤ ∫ s : ℝ in Set.Ici 0, (1 + s) ^ (d₁ + d₂) * Real.exp (-ε * s) :=
    setIntegral_nonneg measurableSet_Ici fun s hs ↦
      mul_nonneg (pow_nonneg (by linarith [Set.mem_Ici.mp hs]) _) (Real.exp_nonneg _)
  exact pow_le_pow_left₀ hint_nn (integral_one_add_pow_mul_exp_Ici_le hε (d₁ + d₂)) r

end ArchMultiRank

/-! ## Section 3: Stabilized Unipotent Exhaustion in Higher Co-Rank (Liu 2016, Lemma 2.3) -/

/-- **Smooth Character-Orthogonality Shell Vanishing**: if `S ⊆ U` and `u ↦ F h u` are
right-`z`-invariant under a right-invariant measure `μ_N` and `ψ_N(u * z) = ψ_N(u) ψ_N(z)` with
`ψ_N(z) ≠ 0, 1`, then the twisted orbital integral over `S` vanishes. -/
theorem setIntegral_eq_zero_of_right_mul_char {H U : Type*} [Group U] [MeasurableSpace U]
    [MeasurableMul U] (μ_N : Measure U) [μ_N.IsMulRightInvariant]
    (ψ_N : U → ℂ) (F : H → U → ℂ) (h : H) {S : Set U} (hS : MeasurableSet S)
    {z : U} (hSz : ∀ u : U, u * z ∈ S ↔ u ∈ S) (hψ : ∀ u ∈ S, ψ_N (u * z) = ψ_N u * ψ_N z)
    (hz0 : ψ_N z ≠ 0) (hz1 : ψ_N z ≠ 1) (hF : ∀ u ∈ S, F h (u * z) = F h u) :
    (∫ u in S, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0 := by
  let g : U → ℂ := fun u ↦ (ψ_N u)⁻¹ * F h u
  have hind_shift : ∀ u : U, S.indicator g (u * z) = (ψ_N z)⁻¹ * S.indicator g u := fun u ↦ by
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem ((hSz u).mpr hu), Set.indicator_of_mem hu]
      dsimp [g]
      rw [hψ u hu, hF u hu, mul_inv]
      ring
    · rw [Set.indicator_of_notMem (fun hc ↦ hu ((hSz u).mp hc)),
        Set.indicator_of_notMem hu, mul_zero]
  have heq : (∫ u, S.indicator g u ∂μ_N) = (ψ_N z)⁻¹ * ∫ u, S.indicator g u ∂μ_N :=
    (integral_mul_right_eq_self (S.indicator g) z).symm.trans
      ((integral_congr_ae (Eventually.of_forall hind_shift)).trans (integral_const_mul _ _))
  have hsub : (1 - (ψ_N z)⁻¹) * ∫ u, S.indicator g u ∂μ_N = 0 := by linear_combination heq
  have hne : 1 - (ψ_N z)⁻¹ ≠ 0 := fun hzero ↦ by
    have h1 : ψ_N z * (ψ_N z)⁻¹ = 1 := mul_inv_cancel₀ hz0
    rw [(sub_eq_zero.mp hzero).symm, mul_one] at h1
    exact hz1 h1
  rw [← integral_indicator hS]
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Finite-shell character-orthogonality vanishing on a pairwise disjoint union `⋃ a ∈ A, S a`. -/
theorem setIntegral_biUnion_finset_eq_zero_of_char {ι H U : Type*}
    [Group U] [MeasurableSpace U] [MeasurableMul U] (μ_N : Measure U) [μ_N.IsMulRightInvariant]
    (ψ_N : U → ℂ) (F : H → U → ℂ) (h : H) (A : Finset ι) (S : ι → Set U) (z : ι → U)
    (hmeas : ∀ a ∈ A, MeasurableSet (S a)) (hdisj : (A : Set ι).PairwiseDisjoint S)
    (hint : ∀ a ∈ A, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (S a) μ_N)
    (hSz : ∀ a ∈ A, ∀ u : U, u * z a ∈ S a ↔ u ∈ S a)
    (hψ : ∀ a ∈ A, ∀ u ∈ S a, ψ_N (u * z a) = ψ_N u * ψ_N (z a))
    (hz0 : ∀ a ∈ A, ψ_N (z a) ≠ 0) (hz1 : ∀ a ∈ A, ψ_N (z a) ≠ 1)
    (hF : ∀ a ∈ A, ∀ u ∈ S a, F h (u * z a) = F h u) :
    (∫ u in ⋃ a ∈ A, S a, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0 := by
  rw [integral_biUnion_finset A hmeas hdisj hint]
  exact Finset.sum_eq_zero fun a ha ↦ setIntegral_eq_zero_of_right_mul_char μ_N ψ_N F h
    (hmeas a ha) (hSz a ha) (hψ a ha) (hz0 a ha) (hz1 a ha) (hF a ha)

/-- Level-`n` truncated inner unipotent orbital integral `∫_{u ∈ N_n} ψ_N(u)⁻¹ F(h, u) dμ_N(u)`. -/
noncomputable def truncatedUnipotentIntegral {H U : Type*} [MeasurableSpace U]
    (μ_N : Measure U) (N_seq : ℕ → Set U) (ψ_N : U → ℂ) (F : H → U → ℂ) (n : ℕ) (h : H) : ℂ :=
  ∫ u in N_seq n, (ψ_N u)⁻¹ * F h u ∂μ_N

/-- The stabilized inner unipotent orbital integral (Liu 2016, Lemma 2.3), defined as the
`Filter.atTop` limit of `truncatedUnipotentIntegral` along `N_seq`. -/
noncomputable def stabilizedUnipotentSection {H U : Type*} [MeasurableSpace U]
    (μ_N : Measure U) (N_seq : ℕ → Set U) (ψ_N : U → ℂ) (F : H → U → ℂ) (h : H) : ℂ :=
  limUnder Filter.atTop (fun n ↦ truncatedUnipotentIntegral μ_N N_seq ψ_N F n h)

/-- Mutual cofinality of two exhausting filtrations `N_seq` and `M_seq` of `U`. -/
def CofinalExhaustions {U : Type*} (N_seq M_seq : ℕ → Set U) : Prop :=
  (∀ k, ∃ m, N_seq k ⊆ M_seq m) ∧ (∀ m, ∃ k, M_seq m ⊆ N_seq k)
/-- Concrete symmetric vs doubled-radius integer interval exhaustions are mutually cofinal. -/
theorem cofinalExhaustions_Icc_int :
    CofinalExhaustions (fun k : ℕ ↦ Set.Icc (-(k : ℤ)) (k : ℤ))
      (fun m : ℕ ↦ Set.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))) :=
  ⟨fun k ↦ ⟨k, fun _ ⟨hx1, hx2⟩ ↦ ⟨by omega, by omega⟩⟩, fun m ↦ ⟨2 * m, fun _ ⟨hx1, hx2⟩ ↦ ⟨by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hx1, by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact hx2⟩⟩⟩
/-- Concrete shifted non-negative ray exhaustions `[0, k]` and `[0, m + 1]` of `ℝ` are cofinal. -/
theorem cofinalExhaustions_Icc_real :
    CofinalExhaustions (fun k : ℕ ↦ Set.Icc (0 : ℝ) (k : ℝ))
      (fun m : ℕ ↦ Set.Icc (0 : ℝ) ((m : ℝ) + 1)) :=
  ⟨fun k ↦ ⟨k, fun _ hx ↦ ⟨hx.1, by linarith [hx.2]⟩⟩, fun m ↦ ⟨m + 1, fun _ hx ↦ ⟨hx.1, by
    rw [Nat.cast_add, Nat.cast_one]
    exact hx.2⟩⟩⟩

/-- Outer Cartan-shell Bessel series assembled from `V`, `Φ₁`, and `stabilizedUnipotentSection`. -/
noncomputable def stabilizedBesselOuterSeries {r : ℕ} {H U : Type*} [MeasurableSpace U]
    (V : (Fin r → ℕ) → ℝ) (Φ₁ : (Fin r → ℕ) → ℂ) (a_sec : (Fin r → ℕ) → H)
    (μ_N : Measure U) (N_seq : ℕ → Set U) (ψ_N : U → ℂ) (F : H → U → ℂ) : ℂ :=
  localBesselSeries V Φ₁ (fun c ↦ stabilizedUnipotentSection μ_N N_seq ψ_N F (a_sec c))

section UnipotentExhaustion

variable {H U : Type*} [MeasurableSpace U] (μ_N : Measure U) (N_seq : ℕ → Set U)
  (ψ_N : U → ℂ) (F : H → U → ℂ)

/-- Stationarity of `truncatedUnipotentIntegral` for all `n ≥ K` under shell vanishing. -/
theorem truncatedUnipotentIntegral_eq_of_ge (h : H)
    (hmono : Monotone N_seq) (hmeas : ∀ n, MeasurableSet (N_seq n))
    (hint : ∀ n, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (N_seq n) μ_N)
    {K : ℕ} (hvanish : ∀ n, K ≤ n → (∫ u in N_seq n \ N_seq K, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0)
    {n : ℕ} (hn : K ≤ n) :
    truncatedUnipotentIntegral μ_N N_seq ψ_N F n h =
      truncatedUnipotentIntegral μ_N N_seq ψ_N F K h := by
  unfold truncatedUnipotentIntegral
  rw [← subset_union_sdiff (hmono hn), setIntegral_union disjoint_sdiff_self_right
    ((hmeas n).diff (hmeas K)) (hint K) ((hint n).mono_set Set.sdiff_subset), hvanish n hn,
    add_zero]

/-- Convergence of `truncatedUnipotentIntegral` to its level-`K` value under stabilization. -/
theorem tendsto_truncatedUnipotentIntegral_of_stabilizes (h : H)
    (hmono : Monotone N_seq) (hmeas : ∀ n, MeasurableSet (N_seq n))
    (hint : ∀ n, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (N_seq n) μ_N)
    {K : ℕ} (hvanish : ∀ n, K ≤ n → (∫ u in N_seq n \ N_seq K, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0) :
    Tendsto (fun n ↦ truncatedUnipotentIntegral μ_N N_seq ψ_N F n h) atTop
      (𝓝 (truncatedUnipotentIntegral μ_N N_seq ψ_N F K h)) :=
  tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun _ hn ↦
    (truncatedUnipotentIntegral_eq_of_ge μ_N N_seq ψ_N F h hmono hmeas hint hvanish hn).symm⟩)

/-- Exact stationarity: for every `n ≥ K`, `truncatedUnipotentIntegral` equals
`stabilizedUnipotentSection`. -/
theorem stabilizedUnipotentSection_eq_of_ge (h : H)
    (hmono : Monotone N_seq) (hmeas : ∀ n, MeasurableSet (N_seq n))
    (hint : ∀ n, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (N_seq n) μ_N)
    {K : ℕ} (hvanish : ∀ n, K ≤ n → (∫ u in N_seq n \ N_seq K, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0)
    {n : ℕ} (hn : K ≤ n) :
    stabilizedUnipotentSection μ_N N_seq ψ_N F h =
      truncatedUnipotentIntegral μ_N N_seq ψ_N F n h := by
  have ht :=
    tendsto_truncatedUnipotentIntegral_of_stabilizes μ_N N_seq ψ_N F h hmono hmeas hint hvanish
  rw [stabilizedUnipotentSection, ht.limUnder_eq,
    truncatedUnipotentIntegral_eq_of_ge μ_N N_seq ψ_N F h hmono hmeas hint hvanish hn]

/-- **Filtration Independence of `stabilizedUnipotentSection` (Liu 2016, Prop. 2.1)**:
Any two cofinal monotone measurable exhaustions `N_seq` and `M_seq` agree after stabilization. -/
theorem stabilizedUnipotentSection_congr_filtration (M_seq : ℕ → Set U) (h : H)
    (hcof : CofinalExhaustions N_seq M_seq)
    (hmonoN : Monotone N_seq) (hmeasN : ∀ n, MeasurableSet (N_seq n))
    (hintN : ∀ n, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (N_seq n) μ_N)
    (hmonoM : Monotone M_seq) (hmeasM : ∀ m, MeasurableSet (M_seq m)) {K : ℕ}
    (hshell : ∀ S : Set U, MeasurableSet S → (∃ n, S ⊆ N_seq n) → Disjoint S (N_seq K) →
      (∫ u in S, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0) :
    stabilizedUnipotentSection μ_N M_seq ψ_N F h =
      stabilizedUnipotentSection μ_N N_seq ψ_N F h := by
  have hvanN : ∀ n, K ≤ n → (∫ u in N_seq n \ N_seq K, (ψ_N u)⁻¹ * F h u ∂μ_N) = 0 :=
    fun n _ ↦ hshell (N_seq n \ N_seq K) ((hmeasN n).diff (hmeasN K))
      ⟨n, Set.sdiff_subset⟩ disjoint_sdiff_self_left
  have hintM : ∀ m, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F h u) (M_seq m) μ_N := fun m ↦ by
    rcases hcof.2 m with ⟨k, hsub⟩
    exact (hintN k).mono_set hsub
  rcases hcof.1 K with ⟨m₀, hm₀⟩
  have hM_eq_NK : ∀ m, m₀ ≤ m → truncatedUnipotentIntegral μ_N M_seq ψ_N F m h =
      truncatedUnipotentIntegral μ_N N_seq ψ_N F K h := fun m hm ↦ by
    unfold truncatedUnipotentIntegral
    rcases hcof.2 m with ⟨k, hk⟩
    have hzero := hshell (M_seq m \ N_seq K) ((hmeasM m).diff (hmeasN K))
      ⟨k, Set.Subset.trans Set.sdiff_subset hk⟩ disjoint_sdiff_self_left
    rw [← subset_union_sdiff (Set.Subset.trans hm₀ (hmonoM hm)),
      setIntegral_union disjoint_sdiff_self_right ((hmeasM m).diff (hmeasN K))
      (hintN K) ((hintM m).mono_set Set.sdiff_subset), hzero, add_zero]
  have htM : Tendsto (fun m ↦ truncatedUnipotentIntegral μ_N M_seq ψ_N F m h) atTop
      (𝓝 (truncatedUnipotentIntegral μ_N N_seq ψ_N F K h)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨m₀, fun m hm ↦ (hM_eq_NK m hm).symm⟩)
  rw [stabilizedUnipotentSection, htM.limUnder_eq,
    stabilizedUnipotentSection_eq_of_ge μ_N N_seq ψ_N F h hmonoN hmeasN hintN hvanN le_rfl]

/-- **Outer `H`-Series Absolute Convergence of the Stabilized Bessel Integral (Liu Prop. 2.1)**. -/
theorem summable_stabilizedBesselOuterSeries {r d₁ d₂ : ℕ} {q ε C_V C₁ C₂ : ℝ}
    {ρ_H ρ₁ ρ₂ : Fin r → ℝ} {V : (Fin r → ℕ) → ℝ} {Φ₁ : (Fin r → ℕ) → ℂ}
    {a_sec : (Fin r → ℕ) → H} (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i)
    (hV : IsCartanShellVolume q C_V ρ_H V) (hΦ₁ : HasTemperedShellDecay q C₁ d₁ ρ₁ Φ₁)
    (hstab : HasTemperedShellDecay q C₂ d₂ ρ₂
      (fun c ↦ stabilizedUnipotentSection μ_N N_seq ψ_N F (a_sec c))) :
    Summable (fun c : Fin r → ℕ ↦
      ‖(V c : ℂ) * Φ₁ c * stabilizedUnipotentSection μ_N N_seq ψ_N F (a_sec c)‖) :=
  summable_norm_localBesselSeries hq hε hCV hC₁ hC₂ hmargin hV hΦ₁ hstab

/-- **Cofinal Filtration Independence of `stabilizedBesselOuterSeries`**. -/
theorem stabilizedBesselOuterSeries_congr_filtration {r : ℕ}
    (V : (Fin r → ℕ) → ℝ) (Φ₁ : (Fin r → ℕ) → ℂ) (a_sec : (Fin r → ℕ) → H)
    (M_seq : ℕ → Set U) (hcof : CofinalExhaustions N_seq M_seq)
    (hmonoN : Monotone N_seq) (hmeasN : ∀ n, MeasurableSet (N_seq n))
    (hintN : ∀ c n, IntegrableOn (fun u ↦ (ψ_N u)⁻¹ * F (a_sec c) u) (N_seq n) μ_N)
    (hmonoM : Monotone M_seq) (hmeasM : ∀ m, MeasurableSet (M_seq m)) (K : (Fin r → ℕ) → ℕ)
    (hshell : ∀ c (S : Set U), MeasurableSet S → (∃ n, S ⊆ N_seq n) → Disjoint S (N_seq (K c)) →
      (∫ u in S, (ψ_N u)⁻¹ * F (a_sec c) u ∂μ_N) = 0) :
    stabilizedBesselOuterSeries V Φ₁ a_sec μ_N M_seq ψ_N F =
      stabilizedBesselOuterSeries V Φ₁ a_sec μ_N N_seq ψ_N F := by
  unfold stabilizedBesselOuterSeries localBesselSeries
  refine tsum_congr fun c ↦ ?_
  dsimp only
  rw [stabilizedUnipotentSection_congr_filtration μ_N N_seq ψ_N F M_seq (a_sec c) hcof
    hmonoN hmeasN (hintN c) hmonoM hmeasM (hshell c)]

end UnipotentExhaustion

/-! ## Section 4: Sesquilinear Continuity, Hilbert-Space Operators, and Hermitian Symmetry -/

/-- Four-variable sesquilinear local Bessel pairing `α_v(v₁, w₁, v₂, w₂)`. -/
noncomputable def localBesselPairing {r : ℕ} {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂] (V : (Fin r → ℕ) → ℝ)
    (Φ₁ : E₁ →ₗ[ℂ] E₁ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ))
    (Φ₂ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ))
    (v₁ w₁ : E₁) (v₂ w₂ : E₂) : ℂ :=
  localBesselSeries V (Φ₁ v₁ w₁) (Φ₂ v₂ w₂)

/-- Canonical sesquilinear shell matrix-coefficient map `(v, w, c) ↦ ⟪w, T c v⟫_ℂ`. -/
noncomputable def hilbertShellMatrixCoeff {r : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] (T : (Fin r → ℕ) → (H₀ →L[ℂ] H₀)) :
    H₀ →ₗ[ℂ] H₀ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ) where
  toFun v :=
    { toFun := fun w c ↦ ⟪w, T c v⟫_ℂ
      map_add' := fun w₁ w₂ ↦ funext fun c ↦ inner_add_left w₁ w₂ (T c v)
      map_smul' := fun a w ↦ funext fun c ↦ inner_smul_left w (T c v) a }
  map_add' v₁ v₂ := by
    ext w c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      map_add, inner_add_right]
  map_smul' a v := by
    ext w c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul, map_smul, inner_smul_right]

section SesquilinearPairing

variable {r : ℕ} {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁] [AddCommGroup E₂] [Module ℂ E₂]
  (V : (Fin r → ℕ) → ℝ) (Φ₁ : E₁ →ₗ[ℂ] E₁ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ))
  (Φ₂ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ))

/-- Complex linearity of `localBesselPairing` in `v₁`. -/
theorem localBesselPairing_linear_v₁ (a b : ℂ) {v₁ v₁' w₁ : E₁} {v₂ w₂ : E₂}
    (hs₁ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂ c))
    (hs₂ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁' w₁ c * Φ₂ v₂ w₂ c)) :
    localBesselPairing V Φ₁ Φ₂ (a • v₁ + b • v₁') w₁ v₂ w₂ =
      a * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂ +
        b * localBesselPairing V Φ₁ Φ₂ v₁' w₁ v₂ w₂ := by
  unfold localBesselPairing localBesselSeries
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs₁.mul_left a).tsum_add (hs₂.mul_left b)]
  exact tsum_congr fun _ ↦ by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Complex linearity of `localBesselPairing` in `v₂`. -/
theorem localBesselPairing_linear_v₂ (a b : ℂ) {v₁ w₁ : E₁} {v₂ v₂' w₂ : E₂}
    (hs₁ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂ c))
    (hs₂ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂' w₂ c)) :
    localBesselPairing V Φ₁ Φ₂ v₁ w₁ (a • v₂ + b • v₂') w₂ =
      a * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂ +
        b * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂' w₂ := by
  unfold localBesselPairing localBesselSeries
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs₁.mul_left a).tsum_add (hs₂.mul_left b)]
  exact tsum_congr fun _ ↦ by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring

/-- Conjugate-linearity of `localBesselPairing` in `w₁`. -/
theorem localBesselPairing_conjLinear_w₁ (a b : ℂ) {v₁ w₁ w₁' : E₁} {v₂ w₂ : E₂}
    (hs₁ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂ c))
    (hs₂ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁' c * Φ₂ v₂ w₂ c)) :
    localBesselPairing V Φ₁ Φ₂ v₁ (a • w₁ + b • w₁') v₂ w₂ =
      starRingEnd ℂ a * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂ +
        starRingEnd ℂ b * localBesselPairing V Φ₁ Φ₂ v₁ w₁' v₂ w₂ := by
  unfold localBesselPairing localBesselSeries
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs₁.mul_left _).tsum_add (hs₂.mul_left _)]
  exact tsum_congr fun _ ↦ by
    simp only [map_add, map_smulₛₗ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Conjugate-linearity of `localBesselPairing` in `w₂`. -/
theorem localBesselPairing_conjLinear_w₂ (a b : ℂ) {v₁ w₁ : E₁} {v₂ w₂ w₂' : E₂}
    (hs₁ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂ c))
    (hs₂ : Summable (fun c ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂' c)) :
    localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ (a • w₂ + b • w₂') =
      starRingEnd ℂ a * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂ +
        starRingEnd ℂ b * localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂' := by
  unfold localBesselPairing localBesselSeries
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hs₁.mul_left _).tsum_add (hs₂.mul_left _)]
  exact tsum_congr fun _ ↦ by
    simp only [map_add, map_smulₛₗ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Hermitian Symmetry of `localBesselPairing`**: when `V` is real and `Φ_j` are Hermitian,
conjugation swaps `(v₁, v₂)` with `(w₁, w₂)`. -/
theorem conj_localBesselPairing (v₁ w₁ : E₁) (v₂ w₂ : E₂)
    (hH₁ : ∀ c, starRingEnd ℂ (Φ₁ v₁ w₁ c) = Φ₁ w₁ v₁ c)
    (hH₂ : ∀ c, starRingEnd ℂ (Φ₂ v₂ w₂ c) = Φ₂ w₂ v₂ c) :
    starRingEnd ℂ (localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂) =
      localBesselPairing V Φ₁ Φ₂ w₁ v₁ w₂ v₂ := by
  unfold localBesselPairing localBesselSeries
  rw [Complex.conj_tsum]
  exact tsum_congr fun c ↦ by rw [map_mul, map_mul, Complex.conj_ofReal, hH₁ c, hH₂ c]

/-- Diagonal self-conjugacy `conj(α_v(v₁, v₁, v₂, v₂)) = α_v(v₁, v₁, v₂, v₂)`. -/
theorem conj_localBesselPairing_diag (v₁ : E₁) (v₂ : E₂)
    (hH₁ : ∀ c, starRingEnd ℂ (Φ₁ v₁ v₁ c) = Φ₁ v₁ v₁ c)
    (hH₂ : ∀ c, starRingEnd ℂ (Φ₂ v₂ v₂ c) = Φ₂ v₂ v₂ c) :
    starRingEnd ℂ (localBesselPairing V Φ₁ Φ₂ v₁ v₁ v₂ v₂) =
      localBesselPairing V Φ₁ Φ₂ v₁ v₁ v₂ v₂ :=
  conj_localBesselPairing V Φ₁ Φ₂ v₁ v₁ v₂ v₂ hH₁ hH₂

/-- Vanishing imaginary part of the diagonal local Bessel period `α_v(v₁, v₁, v₂, v₂)`. -/
theorem im_localBesselPairing_diag_eq_zero (v₁ : E₁) (v₂ : E₂)
    (hH₁ : ∀ c, starRingEnd ℂ (Φ₁ v₁ v₁ c) = Φ₁ v₁ v₁ c)
    (hH₂ : ∀ c, starRingEnd ℂ (Φ₂ v₂ v₂ c) = Φ₂ v₂ v₂ c) :
    (localBesselPairing V Φ₁ Φ₂ v₁ v₁ v₂ v₂).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_localBesselPairing_diag V Φ₁ Φ₂ v₁ v₂ hH₁ hH₂)

end SesquilinearPairing

section SeminormBounds

variable {r d₁ d₂ : ℕ} {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
  [AddCommGroup E₂] [Module ℂ E₂] {q ε C_V : ℝ} {ρ_H ρ₁ ρ₂ : Fin r → ℝ} {V : (Fin r → ℕ) → ℝ}
  {Φ₁ : E₁ →ₗ[ℂ] E₁ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ)}
  {Φ₂ : E₂ →ₗ[ℂ] E₂ →ₛₗ[starRingEnd ℂ] ((Fin r → ℕ) → ℂ)}

/-- Seminorm-controlled Harish-Chandra bounds yield summability of `localBesselPairing`. -/
theorem summable_localBesselPairing (p₁ : Seminorm ℂ E₁) (p₂ : Seminorm ℂ E₂)
    (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i) (hV : IsCartanShellVolume q C_V ρ_H V)
    (hΦ₁ : ∀ v w, HasTemperedShellDecay q (p₁ v * p₁ w) d₁ ρ₁ (Φ₁ v w))
    (hΦ₂ : ∀ v w, HasTemperedShellDecay q (p₂ v * p₂ w) d₂ ρ₂ (Φ₂ v w)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    Summable (fun c : Fin r → ℕ ↦ (V c : ℂ) * Φ₁ v₁ w₁ c * Φ₂ v₂ w₂ c) :=
  summable_localBesselSeries hq hε hCV (mul_nonneg (apply_nonneg p₁ v₁) (apply_nonneg p₁ w₁))
    (mul_nonneg (apply_nonneg p₂ v₂) (apply_nonneg p₂ w₂)) hmargin hV (hΦ₁ v₁ w₁) (hΦ₂ v₂ w₂)

/-- **Four-Seminorm Continuity Bound for `localBesselPairing` (Liu 2016, Prop. 2.1)**. -/
theorem norm_localBesselPairing_le (p₁ : Seminorm ℂ E₁) (p₂ : Seminorm ℂ E₂)
    (hq : 1 < q) (hε : 0 < ε) (hCV : 0 ≤ C_V)
    (hmargin : ∀ i : Fin r, ε ≤ ρ₁ i + ρ₂ i - 2 * ρ_H i) (hV : IsCartanShellVolume q C_V ρ_H V)
    (hΦ₁ : ∀ v w, HasTemperedShellDecay q (p₁ v * p₁ w) d₁ ρ₁ (Φ₁ v w))
    (hΦ₂ : ∀ v w, HasTemperedShellDecay q (p₂ v * p₂ w) d₂ ρ₂ (Φ₂ v w)) (v₁ w₁ : E₁) (v₂ w₂ : E₂) :
    ‖localBesselPairing V Φ₁ Φ₂ v₁ w₁ v₂ w₂‖ ≤
      (C_V * nonArchBesselConst r (d₁ + d₂) q ε) * p₁ v₁ * p₁ w₁ * p₂ v₂ * p₂ w₂ :=
  le_of_le_of_eq (norm_localBesselSeries_le hq hε hCV
    (mul_nonneg (apply_nonneg p₁ v₁) (apply_nonneg p₁ w₁))
    (mul_nonneg (apply_nonneg p₂ v₂) (apply_nonneg p₂ w₂)) hmargin hV (hΦ₁ v₁ w₁) (hΦ₂ v₂ w₂))
    (by ring)

end SeminormBounds

@[simp]
theorem hilbertShellMatrixCoeff_apply {r : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (T : (Fin r → ℕ) → (H₀ →L[ℂ] H₀)) (v w : H₀) (c : Fin r → ℕ) :
    hilbertShellMatrixCoeff T v w c = ⟪w, T c v⟫_ℂ := rfl

/-- Cauchy-Schwarz operator-norm bound `‖hilbertShellMatrixCoeff T v w c‖ ≤ ‖T c‖ * ‖v‖ * ‖w‖`. -/
theorem norm_hilbertShellMatrixCoeff_le {r : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (T : (Fin r → ℕ) → (H₀ →L[ℂ] H₀)) (v w : H₀) (c : Fin r → ℕ) :
    ‖hilbertShellMatrixCoeff T v w c‖ ≤ ‖T c‖ * ‖v‖ * ‖w‖ := by
  rw [hilbertShellMatrixCoeff_apply]
  refine le_trans (norm_inner_le_norm w (T c v))
    (le_of_le_of_eq (mul_le_mul_of_nonneg_left ((T c).le_opNorm v) (norm_nonneg w)) (by ring))

/-- Self-adjointness of shell operators implies Hermitian symmetry of `hilbertShellMatrixCoeff`. -/
theorem conj_hilbertShellMatrixCoeff_of_selfAdjoint {r : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    (T : (Fin r → ℕ) → (H₀ →L[ℂ] H₀)) (hsa : ∀ c (x y : H₀), ⟪T c x, y⟫_ℂ = ⟪x, T c y⟫_ℂ)
    (v w : H₀) (c : Fin r → ℕ) :
    starRingEnd ℂ (hilbertShellMatrixCoeff T v w c) = hilbertShellMatrixCoeff T w v c := by
  rw [hilbertShellMatrixCoeff_apply, hilbertShellMatrixCoeff_apply, inner_conj_symm, hsa c v w]

/-! ## Section 5: Closed Rational Evaluations (`q = 2, 3`) and Non-Tempered Divergence -/

private lemma rpow_triple_cancel_nat {q : ℝ} (hq0 : 0 < q) (n : ℕ) :
    q ^ (n : ℝ) * q ^ (-(n : ℝ)) * q ^ (-(n : ℝ)) = q⁻¹ ^ n := by
  rw [← Real.rpow_add hq0, ← Real.rpow_add hq0,
    show (n : ℝ) + -(n : ℝ) + -(n : ℝ) = (-1 : ℝ) * (n : ℝ) by ring,
    Real.rpow_mul hq0.le, Real.rpow_neg_one, Real.rpow_natCast]

/-- Rank-1 Cartan shell volume `V_q(c) = q^{c₀}` (`2 ρ_H = 1`). -/
noncomputable def rankOneGeomVol (q : ℝ) (c : Fin 1 → ℕ) : ℝ := q ^ (c 0 : ℝ)

/-- Rank-1 pure-exponential tempered shell average `Φ_q(c) = q^{-c₀}`. -/
noncomputable def rankOneGeomCoeff (q : ℝ) (c : Fin 1 → ℕ) : ℂ := ((q ^ (-(c 0 : ℝ)) : ℝ) : ℂ)

/-- Exact closed rational formula `localBesselSeries = q / (q - 1)` for `q > 1`. -/
theorem localBesselSeries_rankOne_geom {q : ℝ} (hq : 1 < q) :
    localBesselSeries (rankOneGeomVol q) (rankOneGeomCoeff q) (rankOneGeomCoeff q) =
      ((q / (q - 1) : ℝ) : ℂ) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  unfold localBesselSeries rankOneGeomVol rankOneGeomCoeff
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  rw [← e.symm.tsum_eq]
  have hterm : ∀ n : ℕ, ((q ^ ((e.symm n 0 : ℕ) : ℝ) : ℝ) : ℂ) *
      ((q ^ (-((e.symm n 0 : ℕ) : ℝ)) : ℝ) : ℂ) * ((q ^ (-((e.symm n 0 : ℕ) : ℝ)) : ℝ) : ℂ) =
        (((q⁻¹ ^ n : ℝ)) : ℂ) := fun n ↦ by
    change ((q ^ (n : ℝ) : ℝ) : ℂ) * ((q ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ((q ^ (-(n : ℝ)) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, rpow_triple_cancel_nat hq0 n]
  simp_rw [hterm, ← Complex.ofReal_tsum,
    tsum_geometric_of_lt_one (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq)]
  congr 1
  field_simp [hq0.ne', sub_ne_zero.mpr hq.ne']

/-- Closed rational evaluation at `q = 2`: `localBesselSeries = 2`. -/
theorem localBesselSeries_rankOne_geom_two :
    localBesselSeries (rankOneGeomVol 2) (rankOneGeomCoeff 2) (rankOneGeomCoeff 2) = 2 := by
  rw [localBesselSeries_rankOne_geom (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Closed rational evaluation at `q = 3`: `localBesselSeries = 3 / 2`. -/
theorem localBesselSeries_rankOne_geom_three :
    localBesselSeries (rankOneGeomVol 3) (rankOneGeomCoeff 3) (rankOneGeomCoeff 3) = 3 / 2 := by
  rw [localBesselSeries_rankOne_geom (by norm_num : (1 : ℝ) < 3)]
  norm_num

/-- Rank-1 Harish-Chandra linear-polynomial shell average `Φ_q^{lin}(c) = (1 + c₀) q^{-c₀}`. -/
noncomputable def rankOneLinearCoeff (q : ℝ) (c : Fin 1 → ℕ) : ℂ :=
  (((1 + (c 0 : ℝ)) * q ^ (-(c 0 : ℝ)) : ℝ) : ℂ)

/-- Exact closed rational formula `localBesselSeries = (q / (q - 1)) ^ 2` (`q > 1`). -/
theorem localBesselSeries_rankOne_linear {q : ℝ} (hq : 1 < q) :
    localBesselSeries (rankOneGeomVol q) (rankOneLinearCoeff q) (rankOneGeomCoeff q) =
      (((q / (q - 1)) ^ 2 : ℝ) : ℂ) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  unfold localBesselSeries rankOneGeomVol rankOneLinearCoeff rankOneGeomCoeff
  let e : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  rw [← e.symm.tsum_eq]
  have hterm : ∀ n : ℕ, ((q ^ ((e.symm n 0 : ℕ) : ℝ) : ℝ) : ℂ) *
      (((1 + ((e.symm n 0 : ℕ) : ℝ)) * q ^ (-((e.symm n 0 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((q ^ (-((e.symm n 0 : ℕ) : ℝ)) : ℝ) : ℂ) =
        (((Nat.choose (n + 1) 1 : ℝ) * (q⁻¹) ^ n : ℝ) : ℂ) := fun n ↦ by
    change ((q ^ (n : ℝ) : ℝ) : ℂ) * (((1 + (n : ℝ)) * q ^ (-(n : ℝ)) : ℝ) : ℂ) *
      ((q ^ (-(n : ℝ)) : ℝ) : ℂ) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Nat.choose_one_right]
    congr 1
    rw [show q ^ (n : ℝ) * ((1 + (n : ℝ)) * q ^ (-(n : ℝ))) * q ^ (-(n : ℝ)) =
      (1 + (n : ℝ)) * (q ^ (n : ℝ) * q ^ (-(n : ℝ)) * q ^ (-(n : ℝ))) by ring,
      rpow_triple_cancel_nat hq0 n]
    push_cast
    ring
  simp_rw [hterm, ← Complex.ofReal_tsum,
    tsum_choose_mul_geometric (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq) 1]
  have hinv : (1 - q⁻¹)⁻¹ = q / (q - 1) := by field_simp [hq0.ne', sub_ne_zero.mpr hq.ne']
  rw [hinv]

/-- Closed rational evaluation of the linear-polynomial Bessel family at `q = 2`: `4`. -/
theorem localBesselSeries_rankOne_linear_two :
    localBesselSeries (rankOneGeomVol 2) (rankOneLinearCoeff 2) (rankOneGeomCoeff 2) = 4 := by
  rw [localBesselSeries_rankOne_linear (by norm_num : (1 : ℝ) < 2)]
  norm_num

/-- Closed rational evaluation of the linear-polynomial Bessel family at `q = 3`: `9 / 4`. -/
theorem localBesselSeries_rankOne_linear_three :
    localBesselSeries (rankOneGeomVol 3) (rankOneLinearCoeff 3) (rankOneGeomCoeff 3) = 9 / 4 := by
  rw [localBesselSeries_rankOne_linear (by norm_num : (1 : ℝ) < 3)]
  norm_num

/-- Rank-1 Cartan shell volume `V_{q, ρ_H}(n) = q^{2 ρ_H n}` for sharpness counterexamples. -/
noncomputable def cartanShellVolRankOne (q ρ_H : ℝ) (n : ℕ) : ℝ := q ^ (2 * ρ_H * (n : ℝ))

/-- **Sharpness Counterexample 1 (Trivial Representation Divergence in Rank 1)**:
For `Φ₁ ≡ 1`, `Φ₂ ≡ 1`, `q > 1`, and `ρ_H ≥ 0`, `n ↦ V_q(n) * 1 * 1` fails to be summable. -/
theorem not_summable_trivial_rankOne {q ρ_H : ℝ} (hq : 1 < q) (hρ : 0 ≤ ρ_H) :
    ¬ Summable (fun n : ℕ ↦ cartanShellVolRankOne q ρ_H n * 1 * 1) := by
  intro hs
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ cartanShellVolRankOne q ρ_H n * 1 * 1 := fun n ↦ by
    unfold cartanShellVolRankOne
    rw [mul_one, mul_one]
    exact Real.one_le_rpow hq.le (by positivity)
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero hge]

/-- **Sharpness Counterexample 2 (Higher-Rank Trivial Representation Divergence)**:
For `r ≥ 1` (`0 < r`), `q > 1`, `c₀ > 0`, and `ρ_H ≥ 0`, `c ↦ (V c : ℂ) * 1 * 1` diverges. -/
theorem not_summable_trivial_higherRank {r : ℕ} (hr : 0 < r) {q c₀ : ℝ} {ρ_H : Fin r → ℝ}
    {V : (Fin r → ℕ) → ℝ} (hq : 1 < q) (hc₀ : 0 < c₀) (hρ : ∀ i, 0 ≤ ρ_H i)
    (hV_low : ∀ c : Fin r → ℕ,
      c₀ * q ^ (∑ i : Fin r, 2 * ρ_H i * (dominantWeight c i : ℝ)) ≤ V c) :
    ¬ Summable (fun c : Fin r → ℕ ↦ (V c : ℂ) * 1 * 1) := by
  intro hs
  let ray : ℕ → (Fin r → ℕ) := fun n _ ↦ n
  have hinj : Function.Injective ray := fun _ _ heq ↦ congr_fun heq ⟨0, hr⟩
  have hs_ray : Summable (fun n : ℕ ↦ ‖(V (ray n) : ℂ) * 1 * 1‖) := (hs.comp_injective hinj).norm
  have hge : ∀ n : ℕ, c₀ ≤ ‖(V (ray n) : ℂ) * 1 * 1‖ := fun n ↦ by
    have hexp_nn : 0 ≤ ∑ i : Fin r, 2 * ρ_H i * (dominantWeight (ray n) i : ℝ) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg zero_le_two (hρ i)) (Nat.cast_nonneg _)
    have hVc : c₀ ≤ V (ray n) := le_trans
      (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hq.le hexp_nn) hc₀.le)
      (hV_low (ray n))
    rw [mul_one, mul_one, Complex.norm_of_nonneg (le_trans hc₀.le hVc)]
    exact hVc
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hs_ray.tendsto_atTop_zero hge]

/-- **Sharpness Counterexample 3 (Borderline & Untempered Failure for `θ₁ + θ₂ ≥ 1 / 2`)**. -/
theorem not_summable_of_half_le_theta_sum {q ρ_H θ₁ θ₂ : ℝ} (hq : 1 < q)
    (hθ : 1 / 2 ≤ θ₁ + θ₂) :
    ¬ Summable (fun n : ℕ ↦ q ^ (2 * ρ_H * (n : ℝ)) * q ^ (-(ρ_H - θ₁) * (n : ℝ)) *
      q ^ (-(ρ_H + 1 / 2 - θ₂) * (n : ℝ))) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  intro hs
  have hge : ∀ n : ℕ, (1 : ℝ) ≤ q ^ (2 * ρ_H * (n : ℝ)) * q ^ (-(ρ_H - θ₁) * (n : ℝ)) *
      q ^ (-(ρ_H + 1 / 2 - θ₂) * (n : ℝ)) := fun n ↦ by
    rw [← Real.rpow_add hq0, ← Real.rpow_add hq0,
      show 2 * ρ_H * (n : ℝ) + -(ρ_H - θ₁) * (n : ℝ) + -(ρ_H + 1 / 2 - θ₂) * (n : ℝ) =
        (θ₁ + θ₂ - 1 / 2) * (n : ℝ) by ring]
    exact Real.one_le_rpow hq.le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hs.tendsto_atTop_zero hge]

/-- **Sharpness Counterexample 4 (Archimedean Divergence for `c ≥ 0`)**:
For every `c ≥ 0`, `t ↦ exp (c * t)` is not Lebesgue-integrable on `Set.Ici (0 : ℝ)`. -/
theorem not_integrableOn_exp_mul_Ici_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (c * t)) (Set.Ici 0) := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici (0 : ℝ)) := by
    refine hint.mono' continuous_const.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun t ht ↦ ?_))
    rw [Real.norm_of_nonneg zero_le_one]
    exact Real.one_le_exp (mul_nonneg hc (Set.mem_Ici.mp ht))
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h10 | hvol
  · norm_num at h10
  · rw [Real.volume_Ici] at hvol
    exact lt_irrefl ⊤ hvol

/-- **Archimedean Trivial/Untempered Divergence (`¬ IntegrableOn exp (Ici 0)`)**. -/
theorem not_integrableOn_exp_Ici : ¬ IntegrableOn (fun t : ℝ ↦ Real.exp t) (Set.Ici 0) := by
  simpa only [one_mul] using not_integrableOn_exp_mul_Ici_of_nonneg zero_le_one

end ClassicalGroups.TemperedBesselConvergence.StabilizedBesselIntegral
