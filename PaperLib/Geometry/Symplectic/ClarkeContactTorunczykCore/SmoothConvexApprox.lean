module

public import PaperLib.Geometry.Symplectic.ClarkeContactTorunczykCore.SmoothConvexGauge
public import PaperLib.Geometry.SymplecticFloer.SymplecticCapacity

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Smooth Strictly Convex Approximation and the EHZ–Hofer–Zehnder Lower Bound

Constructs inner and outer smooth strictly convex approximations (`SmoothConvexGauge`) of bounded
open convex sets $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ containing $0$, establishes
translation invariance of `TauCeti.hoferZehnderCapacity`, and proves the capacity inequality
$c_{\mathrm{EHZ}}(U) \le c_{\mathrm{HZ}}(U)$ under standard Lean axioms.

## Main results

- `exists_smoothConvexGauge_between`: inner and outer smooth strictly convex approximation
  between scaled convex bodies.
- `hoferZehnderCapacity_image_add_right`: translation invariance of Hofer–Zehnder capacity.
- `ehzCapacity_le_hoferZehnderCapacity_of_convex`: unconditional lower bound
  $c_{\mathrm{EHZ}}(U) \le c_{\mathrm{HZ}}(U)$ for every nonempty bounded open convex set $U$.

## References

- I. Ekeland and H. Hofer, *Symplectic topology and Hamiltonian dynamics*, Math. Z. 200 (1989),
  355–378.
- H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, 1994.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal InnerProductSpace NNReal Pointwise

namespace PaperLib.SymplecticFloer.ClarkeContactTorunczykCore

section ApproxHelpers

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Phase (n : ℕ) := E n × E n

private abbrev PhaseEuc (n : ℕ) := EuclideanSpace ℝ (Fin (n + n))

private noncomputable def phaseEquiv (n : ℕ) : PhaseEuc n ≃L[ℝ] Phase n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ (WithLp.toLp 2 (fun i : Fin n ↦ w (Fin.castAdd n i)),
        WithLp.toLp 2 (fun i : Fin n ↦ w (Fin.natAdd n i)))
      invFun := fun z ↦ WithLp.toLp 2 fun k : Fin (n + n) ↦
        if h : k.1 < n then z.1 ⟨k.1, h⟩ else z.2 ⟨k.1 - n, by omega⟩
      map_add' := fun _ _ ↦ by ext i <;> rfl
      map_smul' := fun _ _ ↦ by ext i <;> rfl
      left_inv := fun w ↦ by
        ext k; dsimp only [WithLp.ofLp_toLp]; split_ifs with h
        · exact congrArg (fun j ↦ w j) (Fin.ext rfl)
        · exact congrArg (fun j ↦ w j) (Fin.ext (by dsimp; omega))
      right_inv := fun z ↦ by ext i <;> simp }

private lemma inner_phaseEquiv_symm {n : ℕ} (u v : Phase n) :
    ⟪(phaseEquiv n).symm u, (phaseEquiv n).symm v⟫_ℝ = TauCeti.symplecticInner u v := by
  simp only [TauCeti.symplecticInner_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    star_trivial, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · simp [phaseEquiv, i.isLt]
  · simp [phaseEquiv]

private lemma norm_sq_phaseEquiv_symm {n : ℕ} (u : Phase n) :
    ‖(phaseEquiv n).symm u‖ ^ 2 = TauCeti.symplecticInner u u := by
  rw [← real_inner_self_eq_norm_sq, inner_phaseEquiv_symm]

private lemma norm_phaseEquiv_symm_le {n : ℕ} (u : Phase n) :
    ‖(phaseEquiv n).symm u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : ‖(phaseEquiv n).symm u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [norm_sq_phaseEquiv_symm, TauCeti.symplecticInner_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sq_le_sq' (by linarith [norm_nonneg u.1, norm_nonneg u]) (norm_fst_le u),
      sq_le_sq' (by linarith [norm_nonneg u.2, norm_nonneg u]) (norm_snd_le u)]
  nlinarith [norm_nonneg ((phaseEquiv n).symm u), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)]

private lemma gauge_preimage_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (S : Set W) (x : V) :
    gauge (e ⁻¹' S) x = gauge S (e x) := by
  simp only [gauge_def']; congr 1; ext t; simp [map_smul]

private lemma mem_closed_convex_iff_gauge_le_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (z : V) : z ∈ K ↔ gauge K z ≤ 1 := by
  have habs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)
  refine ⟨gauge_le_one_of_mem, fun hz ↦ ?_⟩
  have hseq : ∀ k : ℕ, (1 - ((k : ℝ) + 2)⁻¹) • z ∈ K := fun k ↦ by
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_iff₀.mpr (Or.inr (by linarith))
    refine setOfPred_gauge_lt_one_subset_self hconv (interior_subset h0) habs ?_
    change gauge K ((1 - ((k : ℝ) + 2)⁻¹) • z) < 1
    rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul]
    nlinarith [gauge_nonneg (s := K) z, inv_pos.mpr hk]
  have ht1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact hclosed.mem_of_tendsto
    (by simpa [sub_zero, one_smul] using ht1.smul (tendsto_const_nhds (x := z)))
    (Eventually.of_forall hseq)

private lemma gauge_le_inv_mul_norm_of_closedBall_sub {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {r : ℝ} (hr : 0 < r) (hsub : closedBall (0 : V) r ⊆ S) (z : V) :
    gauge S z ≤ r⁻¹ * ‖z‖ := by
  have h := gauge_mono (absorbent_nhds_zero (closedBall_mem_nhds (0 : V) hr)) hsub z
  rwa [gauge_closedBall hr.le, div_eq_inv_mul] at h

private lemma inv_mul_norm_le_gauge_of_sub_closedBall {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set V} {R : ℝ} (hR : 0 < R) (habs : Absorbent ℝ S)
    (hsub : ∀ x ∈ S, ‖x‖ ≤ R) (z : V) : R⁻¹ * ‖z‖ ≤ gauge S z := by
  have h := gauge_mono habs (fun x hx ↦ mem_closedBall_zero_iff.mpr (hsub x hx)) z
  rwa [gauge_closedBall hR.le, div_eq_inv_mul] at h

end ApproxHelpers

/-! ### 1. Smooth strictly convex approximation of bounded open convex sets -/

section SmoothApproximation

private lemma norm_sq_weighted_diff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x₁ x₂ : V} {r₁ r₂ M : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hx₁ : ‖x₁‖ ≤ M) (hx₂ : ‖x₂‖ ≤ M) :
    ‖r₁ • x₁ - r₂ • x₂‖ ^ 2 ≤ 2 * M ^ 2 * (r₁ - r₂) ^ 2 + 2 * (r₁ * r₂) * ‖x₁ - x₂‖ ^ 2 := by
  have hcase : ∀ {a b : ℝ} {u v : V}, 0 ≤ a → 0 ≤ b → b ≤ a → ‖u‖ ≤ M →
      ‖a • u - b • v‖ ^ 2 ≤ 2 * M ^ 2 * (a - b) ^ 2 + 2 * (a * b) * ‖u - v‖ ^ 2 := by
    intro a b u v _ha hb hba hu
    have htri : ‖a • u - b • v‖ ≤ M * |a - b| + b * ‖u - v‖ := by
      rw [show a • u - b • v = (a - b) • u + b • (u - v) by module]
      refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_smul, Real.norm_of_nonneg hb]))
      rw [norm_smul, Real.norm_eq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hab : (M * |a - b| + b * ‖u - v‖) ^ 2 ≤ 2 * (M * |a - b|) ^ 2 + 2 * (b * ‖u - v‖) ^ 2 :=
      by nlinarith [sq_nonneg (M * |a - b| - b * ‖u - v‖)]
    rw [mul_pow, sq_abs, mul_pow] at hab
    nlinarith [sq_nonneg ‖u - v‖, show b ^ 2 ≤ a * b by nlinarith]
  rcases le_total r₂ r₁ with h | h
  · exact hcase hr₁ hr₂ h hx₁
  · rw [← norm_neg (r₁ • x₁ - r₂ • x₂), neg_sub]
    have hres := hcase (v := x₁) hr₂ hr₁ h hx₂
    rwa [norm_sub_rev x₂ x₁, mul_comm r₂ r₁, show (r₂ - r₁) ^ 2 = (r₁ - r₂) ^ 2 by ring] at hres

private lemma exists_mollified_strongly_convex_euc {n : ℕ} {U : Set (PhaseEuc n)}
    (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (h0U : (0 : PhaseEuc n) ∈ U) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ (g : PhaseEuc n → ℝ) (θ η R Lg : ℝ),
      0 < θ ∧ 0 < η ∧ 0 < R ∧ 0 < Lg ∧ ContDiff ℝ ∞ g ∧ 0 ≤ g 0 ∧ g 0 < θ ∧
      (∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 →
        g (t • w₁ + (1 - t) • w₂) ≤ t * g w₁ + (1 - t) * g w₂ - η * t * (1 - t) * ‖w₁ - w₂‖ ^ 2) ∧
      (∀ w₁ w₂, ‖w₁‖ ≤ R → ‖w₂‖ ≤ R → |g w₁ - g w₂| ≤ Lg * ‖w₁ - w₂‖) ∧
      lam • closure U ⊆ {w | g w ≤ θ} ∧ {w | g w ≤ θ} ⊆ U ∧ (∀ w ∈ U, ‖w‖ ≤ R) := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds h0U)
  obtain ⟨R, hR, hR_sub⟩ := hUbdd.exists_pos_norm_le
  let r : ℝ := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hUabs : Absorbent ℝ U := absorbent_nhds_zero (hUopen.mem_nhds h0U)
  have hj_le : ∀ w : PhaseEuc n, gauge U w ≤ r⁻¹ * ‖w‖ := gauge_le_inv_mul_norm_of_closedBall_sub hr
    ((closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub)
  have hj_lip : ∀ w₁ w₂ : PhaseEuc n, |gauge U w₁ - gauge U w₂| ≤ r⁻¹ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rw [abs_sub_le_iff]
    have h1 := gauge_add_le hUconv hUabs w₂ (w₁ - w₂); rw [add_sub_cancel] at h1
    have h2 := gauge_add_le hUconv hUabs w₁ (w₂ - w₁); rw [add_sub_cancel] at h2
    exact ⟨by linarith [hj_le (w₁ - w₂)], by rw [norm_sub_rev]; linarith [hj_le (w₂ - w₁)]⟩
  have hj_cont : Continuous (gauge U) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal r⁻¹) fun w₁ w₂ ↦ by
      rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), dist_eq_norm]
      exact hj_lip w₁ w₂).continuous
  let θ : ℝ := (1 + lam) / 2; let ε : ℝ := (1 - lam) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hθ : 0 < θ := by dsimp [θ]; linarith
  let δ : ℝ := ε * r / 2; have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := ε / (R ^ 2 + 1); have hη : 0 < η := by dsimp [η]; positivity
  let ρ : ContDiffBump (0 : PhaseEuc n) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let φ : PhaseEuc n → ℝ := ρ.normed volume
  let f : PhaseEuc n → ℝ := φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gauge U
  have hf_eq : ∀ w, f w = ∫ y, φ y * gauge U (w - y) := fun w ↦ by
    simp only [f, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hint : ∀ w, Integrable (fun y ↦ φ y * gauge U (w - y)) volume := fun w ↦
    (ρ.continuous_normed.mul (hj_cont.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed.mul_right
  have hint_bd : ∀ {h : PhaseEuc n → ℝ} {B : ℝ}, Integrable (fun y ↦ φ y * h y) volume →
      (∀ y, φ y * |h y| ≤ φ y * B) → |∫ y, φ y * h y| ≤ B := fun {h} {B} hh hpt ↦ by
    calc |∫ y, φ y * h y| = ‖∫ y, φ y * h y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖φ y * h y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, φ y * B := integral_mono hh.norm (ρ.integrable_normed.mul_const B) fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed y)]; exact hpt y
      _ = B := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  have hf_approx : ∀ w, |f w - gauge U w| ≤ ε := fun w ↦ by
    have hconst : ∫ y, φ y * gauge U w = gauge U w := by
      rw [integral_mul_const, ρ.integral_normed, one_mul]
    rw [hf_eq w, ← hconst, ← integral_sub (hint w) (ρ.integrable_normed.mul_const (gauge U w)),
      show (fun y ↦ φ y * gauge U (w - y) - φ y * gauge U w) =
        fun y ↦ φ y * (gauge U (w - y) - gauge U w) from funext fun _ ↦ by ring]
    refine hint_bd (((hint w).sub (ρ.integrable_normed.mul_const _)).congr
      (Eventually.of_forall fun y ↦ by dsimp [φ]; ring)) fun y ↦ ?_
    by_cases hy : y ∈ ball (0 : PhaseEuc n) δ
    · rw [mem_ball_zero_iff] at hy
      have h1 := hj_lip (w - y) w; rw [sub_sub_cancel_left, norm_neg] at h1
      have h3 : r⁻¹ * δ = ε / 2 := by dsimp [δ]; field_simp [hr.ne']
      exact mul_le_mul_of_nonneg_left (h1.trans (by
        linarith [mul_le_mul_of_nonneg_left hy.le (inv_nonneg.mpr hr.le)])) (ρ.nonneg_normed y)
    · have hφ0 : φ y = 0 := by by_contra hne; exact hy (ρ.support_normed_eq (μ := volume) ▸ hne)
      rw [hφ0, zero_mul, zero_mul]
  have hf_conv : ∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 →
      f (t • w₁ + (1 - t) • w₂) ≤ t * f w₁ + (1 - t) * f w₂ := fun w₁ w₂ t ht0 ht1 ↦ by
    rw [hf_eq, hf_eq, hf_eq, ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint w₁).const_mul t) ((hint w₂).const_mul (1 - t))]
    refine integral_mono (hint _) (((hint w₁).const_mul t).add ((hint w₂).const_mul (1 - t)))
      fun y ↦ ?_
    rw [show (t • w₁ + (1 - t) • w₂) - y = t • (w₁ - y) + (1 - t) • (w₂ - y) by module]
    have hc : gauge U (t • (w₁ - y) + (1 - t) • (w₂ - y)) ≤
        t * gauge U (w₁ - y) + (1 - t) * gauge U (w₂ - y) :=
      (gauge_add_le hUconv hUabs _ _).trans_eq
        (by rw [gauge_smul_of_nonneg ht0, gauge_smul_of_nonneg (by linarith)]; rfl)
    have hnn : 0 ≤ φ y := ρ.nonneg_normed y; nlinarith
  have hf_lip : ∀ w₁ w₂, |f w₁ - f w₂| ≤ r⁻¹ * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    rw [hf_eq, hf_eq, ← integral_sub (hint w₁) (hint w₂),
      show (fun y ↦ φ y * gauge U (w₁ - y) - φ y * gauge U (w₂ - y)) =
        fun y ↦ φ y * (gauge U (w₁ - y) - gauge U (w₂ - y)) from funext fun _ ↦ by ring]
    refine hint_bd (((hint w₁).sub (hint w₂)).congr
      (Eventually.of_forall fun y ↦ by dsimp [φ]; ring)) fun y ↦ ?_
    have h1 := hj_lip (w₁ - y) (w₂ - y); rw [sub_sub_sub_cancel_right] at h1
    exact mul_le_mul_of_nonneg_left h1 (ρ.nonneg_normed y)
  let g : PhaseEuc n → ℝ := fun w ↦ f w + η * ‖w‖ ^ 2
  refine ⟨g, θ, η, R, r⁻¹ + 2 * η * R, hθ, hη, hR, by positivity,
    (ρ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ρ.contDiff_normed hj_cont.locallyIntegrable).add
      (contDiff_const.mul (contDiff_id.norm_sq ℝ)),
    ?_, ?_, ?_, ?_, ?_, ?_, hR_sub⟩
  · dsimp [g]; rw [hf_eq]
    have hf0_nn : 0 ≤ ∫ y : PhaseEuc n, φ y * gauge U (0 - y) :=
      integral_nonneg fun y ↦ mul_nonneg (ρ.nonneg_normed (μ := volume) y) (gauge_nonneg (0 - y))
    linarith [hf0_nn, mul_nonneg hη.le (sq_nonneg ‖(0 : PhaseEuc n)‖)]
  · have h1 := (abs_le.mp (hf_approx 0)).2; rw [gauge_zero] at h1
    have hg0 : g 0 = f 0 := by simp [g]
    dsimp [θ, ε] at *; linarith
  · intro w₁ w₂ t ht0 ht1; dsimp [g]
    have hsq : t * ‖w₁‖ ^ 2 + (1 - t) * ‖w₂‖ ^ 2 - ‖t • w₁ + (1 - t) • w₂‖ ^ 2 =
        t * (1 - t) * ‖w₁ - w₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht0,
        Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t), real_inner_smul_left,
        real_inner_smul_right]; ring
    nlinarith [hf_conv w₁ w₂ t ht0 ht1, hsq, hη]
  · intro w₁ w₂ hw1 hw2; dsimp [g]
    have htri : |f w₁ + η * ‖w₁‖ ^ 2 - (f w₂ + η * ‖w₂‖ ^ 2)| ≤
        |f w₁ - f w₂| + η * |‖w₁‖ ^ 2 - ‖w₂‖ ^ 2| := by
      rw [show f w₁ + η * ‖w₁‖ ^ 2 - (f w₂ + η * ‖w₂‖ ^ 2) =
          (f w₁ - f w₂) + η * (‖w₁‖ ^ 2 - ‖w₂‖ ^ 2) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hη])
    have hsq : |‖w₁‖ ^ 2 - ‖w₂‖ ^ 2| ≤ 2 * R * ‖w₁ - w₂‖ := by
      rw [show ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 = (‖w₁‖ + ‖w₂‖) * (‖w₁‖ - ‖w₂‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg w₁) (norm_nonneg w₂))]
      calc (‖w₁‖ + ‖w₂‖) * |‖w₁‖ - ‖w₂‖|
          ≤ (R + R) * ‖w₁ - w₂‖ := mul_le_mul (add_le_add hw1 hw2) (abs_norm_sub_norm_le w₁ w₂)
              (abs_nonneg _) (by linarith)
        _ = 2 * R * ‖w₁ - w₂‖ := by ring
    nlinarith [htri, hf_lip w₁ w₂, hsq, hη]
  · rintro _ ⟨x, hx, rfl⟩; change g (lam • x) ≤ θ
    have hx1 : gauge U x ≤ 1 := closure_minimal (fun _ hy ↦ gauge_le_one_of_mem hy)
      (isClosed_le hj_cont continuous_const) hx
    have hxR : ‖x‖ ≤ R := closure_minimal (fun _ hy ↦ hR_sub _ hy)
      (isClosed_le continuous_norm continuous_const) hx
    have hjx : gauge U (lam • x) ≤ lam := by
      rw [gauge_smul_of_nonneg hlam0.le, smul_eq_mul]; nlinarith
    have hnx : ‖lam • x‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg hlam0.le]; nlinarith [norm_nonneg x]
    have hquad : η * ‖lam • x‖ ^ 2 ≤ ε := by
      have hsq : ‖lam • x‖ ^ 2 ≤ R ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (lam • x)]) hnx
      dsimp [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have h1 := (abs_le.mp (hf_approx (lam • x))).2
    dsimp [g, θ, ε] at *; linarith
  · intro w hw; change g w ≤ θ at hw
    have h1 := (abs_le.mp (hf_approx w)).1; dsimp [g] at hw
    exact setOfPred_gauge_lt_one_subset_self hUconv h0U hUabs (by
      dsimp [θ, ε] at *; nlinarith [mul_nonneg hη.le (sq_nonneg ‖w‖)])

private lemma level_eq_iff_eq_gauge_euc {n : ℕ} {g : PhaseEuc n → ℝ} {θ R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg0 : g 0 < θ)
    (hg_conv : ∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 → g (t • w₁ + (1 - t) • w₂) ≤ t * g w₁ + (1 - t) * g w₂)
    (hK_bdd : ∀ x, g x ≤ θ → ‖x‖ ≤ R) :
    let K : Set (PhaseEuc n) := {w | g w ≤ θ}
    (∀ w, w ∈ K ↔ gauge K w ≤ 1) ∧ (∀ {w}, w ≠ 0 → 0 < gauge K w) ∧
    (∀ {w} {t : ℝ}, w ≠ 0 → 0 < t → (g (t⁻¹ • w) = θ ↔ t = gauge K w)) := by
  intro K
  have hK_conv : Convex ℝ K := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change g (a • w₁ + b • w₂) ≤ θ; rw [show b = 1 - a by linarith]
    exact (hg_conv w₁ w₂ a ha (by linarith)).trans (by
      change g w₁ ≤ θ at hw₁; change g w₂ ≤ θ at hw₂; nlinarith)
  have h0_intK : (0 : PhaseEuc n) ∈ interior K :=
    mem_interior.mpr ⟨{w | g w < θ}, fun _ (hw : g _ < θ) ↦ (le_of_lt hw : g _ ≤ θ),
      isOpen_lt hg_cont continuous_const, hg0⟩
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0_intK)
  have hmem_iff := mem_closed_convex_iff_gauge_le_one
    (isClosed_le hg_cont continuous_const) hK_conv h0_intK
  have hgp : ∀ {w : PhaseEuc n}, w ≠ 0 → 0 < gauge K w := fun {w} hw ↦
    (mul_pos (inv_pos.mpr hR) (norm_pos_iff.mpr hw)).trans_le
      (inv_mul_norm_le_gauge_of_sub_closedBall hR hK_abs (fun x hx ↦ hK_bdd x hx) w)
  refine ⟨hmem_iff, hgp, fun {w} {t} hw ht ↦ ⟨fun hgt ↦ ?_, ?_⟩⟩
  · have hle : gauge K w ≤ t := by
      have h1 : gauge K (t⁻¹ • w) ≤ 1 := gauge_le_one_of_mem hgt.le
      rwa [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul, inv_mul_le_iff₀ ht,
        mul_one] at h1
    refine le_antisymm ?_ hle; by_contra hlt; push Not at hlt
    have hg_lt : gauge K (t⁻¹ • w) < 1 := by
      rwa [gauge_smul_of_nonneg (inv_nonneg.mpr ht.le), smul_eq_mul, inv_mul_lt_iff₀ ht, mul_one]
    obtain ⟨s, hs0, hs1, y, hyK, hy_eq⟩ := exists_lt_of_gauge_lt hK_abs hg_lt; dsimp only at hy_eq
    have hc := hg_conv y 0 s hs0.le hs1.le; rw [smul_zero, add_zero, hy_eq] at hc
    change g y ≤ θ at hyK; nlinarith [hg0]
  · rintro rfl; let t₀ := gauge K w; have ht₀ : 0 < t₀ := hgp hw
    have hx_le : g (t₀⁻¹ • w) ≤ θ := (hmem_iff _).mpr (by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr ht₀.le), smul_eq_mul, inv_mul_cancel₀ ht₀.ne'])
    refine le_antisymm hx_le ?_; by_contra hlt; push Not at hlt
    have hev : ∀ᶠ s in 𝓝 (1 : ℝ), g (s • (t₀⁻¹ • w)) < θ :=
      (hg_cont.comp (continuous_id.smul continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hlt))
    obtain ⟨α, hα, hα_sub⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : (1 + α / 2) • (t₀⁻¹ • w) ∈ K := le_of_lt <| hα_sub (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hα)]; exact half_lt_self hα)
    have hj1 := gauge_le_one_of_mem hmem
    rw [gauge_smul_of_nonneg (by linarith), smul_eq_mul,
      gauge_smul_of_nonneg (inv_nonneg.mpr ht₀.le), smul_eq_mul, inv_mul_cancel₀ ht₀.ne',
      mul_one] at hj1; linarith

private lemma contDiffOn_gauge_of_sublevel_euc {n : ℕ} {g : PhaseEuc n → ℝ} {θ : ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg0 : g 0 < θ)
    (hg_conv : ∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 → g (t • w₁ + (1 - t) • w₂) ≤ t * g w₁ + (1 - t) * g w₂)
    (hgp : ∀ {w : PhaseEuc n}, w ≠ 0 → 0 < gauge {x | g x ≤ θ} w)
    (hlevel : ∀ {w : PhaseEuc n} {t : ℝ}, w ≠ 0 → 0 < t →
      (g (t⁻¹ • w) = θ ↔ t = gauge {x | g x ≤ θ} w)) :
    ContDiffOn ℝ ∞ (gauge {x | g x ≤ θ}) {w | w ≠ 0} := by
  intro w₀ hw₀; let K : Set (PhaseEuc n) := {x | g x ≤ θ}
  let t₀ := gauge K w₀; have ht₀ : 0 < t₀ := hgp hw₀
  let x₀ : PhaseEuc n := t₀⁻¹ • w₀; have hgx₀ : g x₀ = θ := (hlevel hw₀ ht₀).mpr rfl
  let Φ : PhaseEuc n × ℝ → ℝ := fun p ↦ g (p.2⁻¹ • p.1) - θ
  have hΦ_cd : ContDiffAt ℝ ∞ Φ (w₀, t₀) :=
    (hg_cd.contDiffAt.comp (w₀, t₀)
      ((contDiffAt_snd.inv ht₀.ne').smul contDiffAt_fst)).sub contDiffAt_const
  have hgrad_pos : θ - g 0 ≤ fderiv ℝ g x₀ x₀ := by
    let α : ℝ → ℝ := fun s ↦ g ((1 - s) • x₀)
    have hα_d : HasDerivAt α (fderiv ℝ g x₀ (-x₀)) (0 : ℝ) :=
      (by simpa using (hg_cd.differentiable (by simp) x₀).hasFDerivAt :
          HasFDerivAt g (fderiv ℝ g x₀) ((1 - (0 : ℝ)) • x₀)).comp_hasDerivAt (0 : ℝ)
        (by simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
          (hasDerivAt_id (0 : ℝ))).smul_const x₀)
    have hslope : Tendsto (fun s : ℝ ↦ (α s - α 0) / s) (𝓝[>] 0) (𝓝 (fderiv ℝ g x₀ (-x₀))) :=
      ((hasDerivAt_iff_tendsto_slope.mp hα_d).mono_left
        (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)).congr fun s ↦ by
          rw [slope_def_field, sub_zero]
    have hlim : fderiv ℝ g x₀ (-x₀) ≤ g 0 - θ := le_of_tendsto hslope <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s ⟨hs0, hs1⟩
      have hc := hg_conv 0 x₀ s hs0.le hs1.le; rw [smul_zero, zero_add, hgx₀] at hc
      have hα0 : α 0 = θ := by simp [α, hgx₀]
      rw [hα0, div_le_iff₀ hs0]; dsimp [α]; linarith
    rw [map_neg] at hlim; linarith
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ Φ (w₀, t₀) ∘L ContinuousLinearMap.inr ℝ (PhaseEuc n) ℝ
  have hL1 : L 1 = -(t₀⁻¹) * fderiv ℝ g x₀ x₀ := by
    have hψ1 : HasDerivAt (fun t : ℝ ↦ Φ (w₀, t)) (L 1) t₀ :=
      (hΦ_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_const t₀ w₀).prodMk (hasDerivAt_id t₀))
    have hψ2 : HasDerivAt (fun t : ℝ ↦ Φ (w₀, t)) (-(t₀⁻¹) * fderiv ℝ g x₀ x₀) t₀ := by
      refine ((((hg_cd.differentiable (by simp) x₀).hasFDerivAt).comp_hasDerivAt t₀
        ((hasDerivAt_inv ht₀.ne').smul_const w₀)).sub_const θ).congr_deriv ?_
      rw [show w₀ = t₀ • x₀ by dsimp [x₀]; rw [smul_inv_smul₀ ht₀.ne'], smul_smul, map_smul,
        smul_eq_mul]; congr 1; field_simp [ht₀.ne']
    exact hψ1.unique hψ2
  have hL1_ne : L 1 ≠ 0 := by
    rw [hL1]; linarith [mul_pos (inv_pos.mpr ht₀) (by linarith [hg0] : 0 < fderiv ℝ g x₀ x₀)]
  have hL_inv : L.IsInvertible :=
    ⟨Units.mk0 (L 1) hL1_ne • ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext fun s ↦ by
      have hs : L s = s * L 1 := by simpa [smul_eq_mul] using map_smul L s (1 : ℝ)
      simp [hs, mul_comm]⟩
  let ψ := hΦ_cd.implicitFunction (by simp) hL_inv
  have hψ_cd : ContDiffAt ℝ ∞ ψ w₀ := hΦ_cd.contDiffAt_implicitFunction (by simp) hL_inv
  have hψ_at : ψ w₀ = t₀ := hΦ_cd.implicitFunction_apply_self (by simp) hL_inv
  have hψ_pos : ∀ᶠ w in 𝓝 w₀, 0 < ψ w :=
    hψ_cd.continuousAt.eventually (Ioi_mem_nhds (by rw [hψ_at]; exact ht₀))
  have hgauge_ev : gauge K =ᶠ[𝓝 w₀] ψ := by
    filter_upwards [isOpen_ne.mem_nhds hw₀, hψ_pos,
      hΦ_cd.eventually_apply_implicitFunction (by simp) hL_inv] with w hw hpos hΦw
    rw [show Φ (w₀, t₀) = 0 by dsimp [Φ]; rw [hgx₀, sub_self]] at hΦw
    exact ((hlevel hw hpos).mp (sub_eq_zero.mp hΦw)).symm
  exact (hψ_cd.congr_of_eventuallyEq hgauge_ev).contDiffWithinAt

private lemma strongConvex_hamiltonian_of_sublevel_euc {n : ℕ} {g : PhaseEuc n → ℝ} {θ η R Lg : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hR : 0 < R) (hLg : 0 < Lg) (hg0_nn : 0 ≤ g 0)
    (hg_strong : ∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 →
      g (t • w₁ + (1 - t) • w₂) ≤ t * g w₁ + (1 - t) * g w₂ - η * t * (1 - t) * ‖w₁ - w₂‖ ^ 2)
    (hg_lip : ∀ w₁ w₂, ‖w₁‖ ≤ R → ‖w₂‖ ≤ R → |g w₁ - g w₂| ≤ Lg * ‖w₁ - w₂‖)
    (hK_bdd : ∀ x, g x ≤ θ → ‖x‖ ≤ R)
    (hmem_iff : ∀ w, w ∈ {x | g x ≤ θ} ↔ gauge {x | g x ≤ θ} w ≤ 1)
    (hgp : ∀ {w : PhaseEuc n}, w ≠ 0 → 0 < gauge {x | g x ≤ θ} w)
    (hlevel : ∀ {w : PhaseEuc n} {t : ℝ}, w ≠ 0 → 0 < t →
      (g (t⁻¹ • w) = θ ↔ t = gauge {x | g x ≤ θ} w)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w₁ w₂ : PhaseEuc n,
      (1 / 2 : ℝ) * (gauge {x | g x ≤ θ} w₁) ^ 2 + (1 / 2 : ℝ) * (gauge {x | g x ≤ θ} w₂) ^ 2 -
        2 * ((1 / 2 : ℝ) * (gauge {x | g x ≤ θ} ((1 / 2 : ℝ) • (w₁ + w₂))) ^ 2) ≥
        (c₀ / 4) * ‖w₁ - w₂‖ ^ 2 := by
  let K : Set (PhaseEuc n) := {x | g x ≤ θ}
  let C_g : ℝ := max (Lg * R) θ; have hCg : 0 < C_g := lt_of_lt_of_le hθ (le_max_right _ _)
  have hgap : ∀ {w : PhaseEuc n}, w ∈ K → θ - g w ≤ C_g * (1 - gauge K w) := fun {w} hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [gauge_zero, sub_zero, mul_one]; linarith [le_max_right (Lg * R) θ]
    · let s := gauge K w; have hs : 0 < s := hgp hw0
      have hx_eq : g (s⁻¹ • w) = θ := (hlevel hw0 hs).mpr rfl
      have hlip := (abs_le.mp (hg_lip (s⁻¹ • w) w (hK_bdd _ hx_eq.le) (hK_bdd _ hw))).2
      rw [hx_eq] at hlip
      have hdn : ‖s⁻¹ • w - w‖ ≤ (1 - s) * R := by
        rw [show s⁻¹ • w - w = (1 - s) • (s⁻¹ • w) by
            rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith [(hmem_iff w).mp hw])]
        exact mul_le_mul_of_nonneg_left (hK_bdd _ hx_eq.le) (by linarith [(hmem_iff w).mp hw])
      exact (by nlinarith : θ - g w ≤ Lg * R * (1 - s)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [(hmem_iff w).mp hw]))
  let α : ℝ := η / C_g; let c₀ : ℝ := min (1 / (2 * R ^ 2)) (α / 2)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (half_pos (div_pos hη hCg))
  have hc₀R : c₀ * R ^ 2 ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * R ^ 2)) (α / 2)) (sq_nonneg R)
    rwa [show 1 / (2 * R ^ 2) * R ^ 2 = 1 / 2 by field_simp [hR.ne']] at hmul
  have hw_le : ∀ w : PhaseEuc n, ‖w‖ ≤ R * gauge K w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw]
    · have hs := hgp hw; have hb := hK_bdd _ ((hlevel hw hs).mpr rfl).le
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_le_iff₀ hs] at hb; linarith
  have hzero : ∀ w : PhaseEuc n,
      (1 / 2 : ℝ) * (gauge K w) ^ 2 - 2 * ((1 / 2 : ℝ) * (gauge K ((1 / 2 : ℝ) • w)) ^ 2) ≥
        (c₀ / 4) * ‖w‖ ^ 2 := fun w ↦ by
    rw [gauge_smul_of_nonneg (by norm_num), smul_eq_mul]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hw_le w) 2; rw [mul_pow] at hsq
    nlinarith [hc₀R, hc₀, sq_nonneg (gauge K w)]
  refine ⟨c₀, hc₀, fun w₁ w₂ ↦ ?_⟩
  by_cases h1 : w₁ = 0
  · subst h1; simpa [gauge_zero, zero_sub, norm_neg] using hzero w₂
  · by_cases h2 : w₂ = 0
    · subst h2; simpa [gauge_zero, sub_zero] using hzero w₁
    · let r₁ := gauge K w₁; let r₂ := gauge K w₂
      have hr₁ : 0 < r₁ := hgp h1; have hr₂ : 0 < r₂ := hgp h2
      let x₁ : PhaseEuc n := r₁⁻¹ • w₁; let x₂ : PhaseEuc n := r₂⁻¹ • w₂
      have hgx₁ : g x₁ = θ := (hlevel h1 hr₁).mpr rfl
      have hgx₂ : g x₂ = θ := (hlevel h2 hr₂).mpr rfl
      let t : ℝ := r₁ / (r₁ + r₂)
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by linarith)]; linarith
      have h1mt : 1 - t = r₂ / (r₁ + r₂) := by
        dsimp [t]; field_simp [(add_pos hr₁ hr₂).ne']; ring
      let y : PhaseEuc n := t • x₁ + (1 - t) • x₂
      have hst := hg_strong x₁ x₂ t ht0 ht1; rw [hgx₁, hgx₂] at hst
      have hyK : y ∈ K := by
        change g y ≤ θ
        linarith [mul_nonneg (mul_nonneg (mul_nonneg hη.le ht0) (by linarith : 0 ≤ 1 - t))
          (sq_nonneg ‖x₁ - x₂‖)]
      have hj_mid : gauge K ((1 / 2 : ℝ) • (w₁ + w₂)) = ((r₁ + r₂) / 2) * gauge K y := by
        have hsc : (1 / 2 : ℝ) • (w₁ + w₂) = ((r₁ + r₂) / 2) • y := by
          dsimp [y, x₁, x₂]
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1mt]
          have hs : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
          rw [show (r₁ + r₂) / 2 * (r₁ / (r₁ + r₂)) * r₁⁻¹ = 1 / 2 by field_simp [hs, hr₁.ne'],
            show (r₁ + r₂) / 2 * (r₂ / (r₁ + r₂)) * r₂⁻¹ = 1 / 2 by field_simp [hs, hr₂.ne']]
        rw [hsc, gauge_smul_of_nonneg (by linarith), smul_eq_mul]
      have h1mjy : α * t * (1 - t) * ‖x₁ - x₂‖ ^ 2 ≤ 1 - (gauge K y) ^ 2 := by
        have hgap1 : α * t * (1 - t) * ‖x₁ - x₂‖ ^ 2 ≤ 1 - gauge K y := by
          dsimp [α]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
            div_le_iff₀ hCg]
          linarith [hgap hyK, hst]
        nlinarith [gauge_nonneg (s := K) y, (hmem_iff y).mp hyK]
      have hprod : ((r₁ + r₂) ^ 2 / 4) * (t * (1 - t)) = (1 / 4 : ℝ) * (r₁ * r₂) := by
        rw [h1mt]; dsimp [t]; field_simp [(add_pos hr₁ hr₂).ne']
      have hstep : (1 / 2 : ℝ) * r₁ ^ 2 + (1 / 2 : ℝ) * r₂ ^ 2 -
          2 * ((1 / 2 : ℝ) * (((r₁ + r₂) / 2) * gauge K y) ^ 2) ≥
          (1 / 4 : ℝ) * (r₁ - r₂) ^ 2 + (α / 4) * (r₁ * r₂) * ‖x₁ - x₂‖ ^ 2 := by
        rw [show (1 / 2 : ℝ) * r₁ ^ 2 + (1 / 2 : ℝ) * r₂ ^ 2 -
            2 * ((1 / 2 : ℝ) * (((r₁ + r₂) / 2) * gauge K y) ^ 2) =
            (1 / 4 : ℝ) * (r₁ - r₂) ^ 2 + ((r₁ + r₂) ^ 2 / 4) * (1 - (gauge K y) ^ 2) by ring]
        have hmul := mul_le_mul_of_nonneg_left h1mjy (by positivity : 0 ≤ (r₁ + r₂) ^ 2 / 4)
        have hsimp : ((r₁ + r₂) ^ 2 / 4) * (α * t * (1 - t) * ‖x₁ - x₂‖ ^ 2) =
            (α / 4) * (r₁ * r₂) * ‖x₁ - x₂‖ ^ 2 := by linear_combination α * ‖x₁ - x₂‖ ^ 2 * hprod
        linarith
      have hw_diff : ‖w₁ - w₂‖ ^ 2 ≤ 2 * R ^ 2 * (r₁ - r₂) ^ 2 + 2 * (r₁ * r₂) * ‖x₁ - x₂‖ ^ 2 := by
        rw [show w₁ = r₁ • x₁ by dsimp [x₁]; rw [smul_inv_smul₀ hr₁.ne'],
          show w₂ = r₂ • x₂ by dsimp [x₂]; rw [smul_inv_smul₀ hr₂.ne']]
        exact norm_sq_weighted_diff_le hr₁.le hr₂.le (hK_bdd _ hgx₁.le) (hK_bdd _ hgx₂.le)
      rw [hj_mid]
      nlinarith [hstep, hw_diff, hc₀R, min_le_right (1 / (2 * R ^ 2)) (α / 2), hc₀,
        sq_nonneg (r₁ - r₂), mul_nonneg (mul_nonneg hr₁.le hr₂.le) (sq_nonneg ‖x₁ - x₂‖)]

/-- For any bounded open convex $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ containing $0$
and any $0 < \lambda < 1$, there exists a `SmoothConvexGauge` $G$ with
$\lambda \cdot \overline{U} \subseteq G.K \subseteq U$. -/
theorem exists_smoothConvexGauge_between {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (h0U : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ U)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∃ G : SmoothConvexGauge n, lam • closure U ⊆ G.K ∧ G.K ⊆ U := by
  let e := phaseEquiv n; let U' : Set (PhaseEuc n) := e ⁻¹' U
  have hU'bdd : Bornology.IsBounded U' := by
    obtain ⟨R, _, hR⟩ := hUbdd.exists_pos_norm_le
    refine (isBounded_closedBall (x := (0 : PhaseEuc n)) (r := Real.sqrt 2 * R)).subset
      fun w hw ↦ mem_closedBall_zero_iff.mpr ?_
    simpa [e] using (norm_phaseEquiv_symm_le (e w)).trans
      (mul_le_mul_of_nonneg_left (hR (e w) hw) (Real.sqrt_nonneg 2))
  obtain ⟨g, θ, η, R, Lg, hθ, hη, hR, hLg, hg_cd, hg0_nn, hg0_lt, hg_strong, hg_lip,
    hlam', hK', hR'⟩ := exists_mollified_strongly_convex_euc hU'bdd
    (hUopen.preimage e.continuous) (hUconv.linear_preimage e.toLinearMap) (by simpa [U'] using h0U)
    hlam0 hlam1
  have hg_conv : ∀ w₁ w₂ t, 0 ≤ t → t ≤ 1 →
      g (t • w₁ + (1 - t) • w₂) ≤ t * g w₁ + (1 - t) * g w₂ := fun w₁ w₂ t ht0 ht1 ↦ by
    linarith [hg_strong w₁ w₂ t ht0 ht1,
      mul_nonneg (mul_nonneg (mul_nonneg hη.le ht0) (by linarith : 0 ≤
        1 - t)) (sq_nonneg ‖w₁ - w₂‖)]
  have hK_bdd : ∀ x, g x ≤ θ → ‖x‖ ≤ R := fun x hx ↦ hR' x (hK' hx)
  obtain ⟨hmem_iff, hgp, hlevel⟩ :=
    level_eq_iff_eq_gauge_euc hR hg_cd.continuous hg0_lt hg_conv hK_bdd
  have hK'_smooth := contDiffOn_gauge_of_sublevel_euc hg_cd hg0_lt hg_conv hgp hlevel
  obtain ⟨c₀, hc₀, hsc⟩ := strongConvex_hamiltonian_of_sublevel_euc hθ hη hR hLg hg0_nn hg_strong
    hg_lip hK_bdd hmem_iff hgp hlevel
  let K' : Set (PhaseEuc n) := {w | g w ≤ θ}
  have hK'_conv : Convex ℝ K' := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change g (a • w₁ + b • w₂) ≤ θ; rw [show b = 1 - a by linarith]
    exact (hg_conv w₁ w₂ a ha (by linarith)).trans (by
      change g w₁ ≤ θ at hw₁; change g w₂ ≤ θ at hw₂; nlinarith)
  refine ⟨⟨e.symm ⁻¹' K',
    e.symm.toHomeomorph.isCompact_preimage.mpr (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hg_cd.continuous continuous_const) (hU'bdd.subset hK')),
    hK'_conv.linear_preimage e.symm.toLinearMap,
    mem_interior.mpr ⟨e.symm ⁻¹' {w | g w < θ}, fun z (hz : g (e.symm z) < θ) ↦ le_of_lt hz,
      (isOpen_lt hg_cd.continuous continuous_const).preimage e.symm.continuous,
      by simpa using hg0_lt⟩,
    fun z hz ↦ by
      rw [show gauge (e.symm ⁻¹' K') =
        gauge K' ∘ e.symm from funext (gauge_preimage_equiv e.symm K')]
      exact (hK'_smooth.comp (s := {z : Phase n | z ≠ 0}) e.symm.contDiff.contDiffOn
        fun x hx h0 ↦ hx (e.symm.injective (by simpa using h0))) z hz,
    c₀, hc₀, fun z₁ z₂ ↦ by
      simp only [gauge_preimage_equiv, ← norm_sq_phaseEquiv_symm, map_smul, map_add, map_sub]
      exact hsc (e.symm z₁) (e.symm z₂)⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : e.symm x ∈ closure U' := by
      have hcl : closure U' = e ⁻¹' closure U := (e.toHomeomorph.preimage_closure U).symm
      rw [hcl, mem_preimage, e.apply_symm_apply]; exact hx
    have hmem : g (lam • e.symm x) ≤ θ := hlam' ⟨e.symm x, hx', rfl⟩
    change g (e.symm (lam • x)) ≤ θ
    rwa [map_smul]
  · intro z hz; simpa [U', e] using hK' hz

/-- Outer smooth strictly convex approximation: for any $1 < \mu$, there exists a
`SmoothConvexGauge` $G$ with $\overline{U} \subseteq G.K \subseteq \mu \cdot U$. -/
theorem exists_smoothConvexGauge_between_outer {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (h0U : (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈ U)
    {mu : ℝ} (hmu : 1 < mu) :
    ∃ G : SmoothConvexGauge n, closure U ⊆ G.K ∧ G.K ⊆ mu • U := by
  have hmu_pos : 0 < mu := zero_lt_one.trans hmu
  obtain ⟨G, hsub1, hsub2⟩ := exists_smoothConvexGauge_between (U := mu • U)
    (hUbdd.smul₀ mu) (hUopen.smul₀ hmu_pos.ne') (hUconv.smul mu)
    ⟨0, h0U, smul_zero mu⟩ (inv_pos.mpr hmu_pos) (inv_lt_one_of_one_lt₀ hmu)
  have hcl : closure (mu • U) = mu • closure U :=
    ((Homeomorph.smulOfNeZero mu hmu_pos.ne').image_closure U).symm
  rw [hcl, inv_smul_smul₀ hmu_pos.ne'] at hsub1; exact ⟨G, hsub1, hsub2⟩

end SmoothApproximation

/-! ### 2. Translation invariance of $c_{\mathrm{HZ}}$ and $c_{\mathrm{EHZ}} \le c_{\mathrm{HZ}}$ -/

section CapacityLowerBound

private lemma isSymplecticEmbeddingOn_add_right {n : ℕ} {U : Set (Phase n)} (z₀ : Phase n) :
    (TauCeti.stdSymplecticForm (V := E n)).IsSymplecticEmbeddingOn
      U ((· + z₀) '' U) (· + z₀) := by
  rw [TauCeti.SymplecticForm.isSymplecticEmbeddingOn_iff]
  refine ⟨(contDiff_id.add contDiff_const).contDiffOn, fun x hx ↦ ⟨x, hx, rfl⟩,
    fun _ _ _ _ h ↦ add_right_cancel h, fun x _ u v ↦ ?_⟩
  have hfd : fderiv ℝ (fun y : Phase n ↦ y + z₀) x = ContinuousLinearMap.id ℝ (Phase n) :=
    ((hasFDerivAt_id x).add_const z₀).fderiv
  rw [hfd, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

/-- Translation invariance of `TauCeti.hoferZehnderCapacity` on open sets. -/
theorem hoferZehnderCapacity_image_add_right {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    TauCeti.hoferZehnderCapacity n ((· + z₀) '' U) = TauCeti.hoferZehnderCapacity n U := by
  have hU' : IsOpen ((· + z₀) '' U) := (Homeomorph.addRight z₀).isOpenMap U hU
  refine le_antisymm ?_ (TauCeti.hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn hU hU'
    (isSymplecticEmbeddingOn_add_right z₀))
  have himg : (· + (-z₀)) '' ((· + z₀) '' U) = U := by
    ext x; simp only [mem_image]
    exact ⟨fun ⟨_, ⟨y, hy, rfl⟩, h⟩ ↦ by rw [← h, add_neg_cancel_right]; exact hy,
      fun hx ↦ ⟨x + z₀, ⟨x, hx, rfl⟩, by abel⟩⟩
  simpa [himg] using TauCeti.hoferZehnderCapacity_le_of_isSymplecticEmbeddingOn hU' hU
    (himg ▸ isSymplecticEmbeddingOn_add_right (-z₀))

private lemma exists_strictly_decreasing_hz_profile {m c : ℝ} (hm : 0 < m) (hmc : m < c) :
    ∃ ε : ℝ, ∃ f : ℝ → ℝ,
      0 < ε ∧ ε < 1 / 2 ∧ ContDiff ℝ ∞ f ∧
      (∀ s ≤ ε, f s = m) ∧ (∀ s, 1 ≤ s → f s = 0) ∧
      (∀ s, 0 ≤ f s ∧ f s ≤ m) ∧
      (∀ s ∈ Ioo ε 1, -c < deriv f s ∧ deriv f s < 0) ∧
      (∀ s₀ ∈ Ioo ε 1, ∀ s, f s = f s₀ → s = s₀) := by
  have hc : 0 < c := hm.trans hmc
  have hmc0 : 0 < m / c := div_pos hm hc; have hmc1 : m / c < 1 := (div_lt_one hc).mpr hmc
  let ε : ℝ := (1 - m / c) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 / 2 := by dsimp [ε]; linarith
  let mid : ℝ := (1 + ε) / 2; let rOut : ℝ := (1 - ε) / 2; let rIn : ℝ := (m / c + (1 - ε)) / 4
  let ψ : ContDiffBump mid :=
    ⟨rIn, rOut, by dsimp [rIn, ε]; linarith, by dsimp [rIn, rOut, ε]; linarith⟩
  let I : ℝ := ∫ t in ε..1, ψ t
  have hI_ge : 2 * rIn ≤ I := by
    have h1 : ε ≤ mid - rIn := by dsimp [mid, rIn, ε]; linarith
    have h2 : mid - rIn ≤ mid + rIn := by dsimp [rIn, ε]; linarith
    have h3 : mid + rIn ≤ 1 := by dsimp [mid, rIn, ε]; linarith
    have hmid : ∫ t in (mid - rIn)..(mid + rIn), ψ t = 2 * rIn := by
      rw [intervalIntegral.integral_congr fun t ht ↦ ψ.one_of_mem_closedBall (by
        rw [Set.uIcc_of_le h2] at ht; rw [mem_closedBall, Real.dist_eq, abs_le]
        dsimp [ψ]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      (ψ.continuous.intervalIntegrable (μ := volume) ε (mid - rIn))
      (ψ.continuous.intervalIntegrable (μ := volume) (mid - rIn) (mid + rIn))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      (ψ.continuous.intervalIntegrable (μ := volume) ε (mid + rIn))
      (ψ.continuous.intervalIntegrable (μ := volume) (mid + rIn) 1)
    have hnn1 : 0 ≤ ∫ t in ε..(mid - rIn), ψ t :=
      intervalIntegral.integral_nonneg h1 fun _ _ ↦ ψ.nonneg
    have hnn3 : 0 ≤ ∫ t in (mid + rIn)..1, ψ t :=
      intervalIntegral.integral_nonneg h3 fun _ _ ↦ ψ.nonneg
    dsimp [I]; linarith
  have hI_gt : m / c < I := (by dsimp [rIn, ε]; linarith : m / c < 2 * rIn).trans_le hI_ge
  have hI_pos : 0 < I := hmc0.trans hI_gt
  let ρ : ℝ → ℝ := fun t ↦ (m / I) * ψ t
  have hρ_cd : ContDiff ℝ ∞ ρ := contDiff_const.mul ψ.contDiff
  have hρ_le_ε : ∀ t ≤ ε, ρ t = 0 := fun t ht ↦ by
    have hψ0 : ψ t = 0 := ψ.zero_of_le_dist (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by dsimp [mid]; linarith)]
      dsimp [ψ, mid, rOut]; linarith)
    simp [ρ, hψ0]
  have hρ_ge_1 : ∀ t, 1 ≤ t → ρ t = 0 := fun t ht ↦ by
    have hψ0 : ψ t = 0 := ψ.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonneg (by dsimp [mid]; linarith)]; dsimp [ψ, mid, rOut]; linarith)
    simp [ρ, hψ0]
  have hρ_pos : ∀ t ∈ Ioo ε 1, 0 < ρ t := fun t ⟨ht1, ht2⟩ ↦
    mul_pos (div_pos hm hI_pos) (ψ.pos_of_mem_ball (by
      rw [mem_ball, Real.dist_eq, abs_lt]; dsimp [ψ, mid, rOut]; exact ⟨by linarith, by linarith⟩))
  have hρ_lt_c : ∀ t, ρ t < c := fun t ↦ by
    have h1 : m / I < c := (div_lt_iff₀ hI_pos).mpr (by linarith [(div_lt_iff₀ hc).mp hI_gt])
    exact (mul_le_mul_of_nonneg_left ψ.le_one (div_nonneg hm.le hI_pos.le)).trans_lt
      (by simpa using h1)
  let f : ℝ → ℝ := fun s ↦ m - ∫ t in ε..s, ρ t
  have hf_hd : ∀ s, HasDerivAt f (-ρ s) s := fun s ↦
    ((hasDerivAt_const s m).fun_sub (intervalIntegral.integral_hasDerivAt_right
      (hρ_cd.continuous.intervalIntegrable ε s)
      (hρ_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 s))
      hρ_cd.continuous.continuousAt)).congr_deriv (by ring)
  have hf_deriv : deriv f = fun s ↦ -ρ s := funext fun s ↦ (hf_hd s).deriv
  have hf_cd : ContDiff ℝ ∞ f :=
    contDiff_infty_iff_deriv.mpr ⟨fun s ↦ (hf_hd s).differentiableAt, hf_deriv.symm ▸ hρ_cd.neg⟩
  have hf_le_ε : ∀ s ≤ ε, f s = m := fun s hs ↦ by
    have h0 : ∫ t in ε..s, ρ t = 0 := (intervalIntegral.integral_congr fun t ht ↦
      hρ_le_ε t ((Set.uIcc_of_ge hs ▸ ht).2)).trans intervalIntegral.integral_zero
    simp [f, h0]
  have hf_ge_1 : ∀ s, 1 ≤ s → f s = 0 := fun s hs ↦ by
    have h1 : ∫ t in ε..1, ρ t = m := by
      dsimp [ρ, I]; rw [intervalIntegral.integral_const_mul, div_mul_cancel₀ m hI_pos.ne']
    have h2 : ∫ t in (1 : ℝ)..s, ρ t = 0 := (intervalIntegral.integral_congr fun t ht ↦
      hρ_ge_1 t ((Set.uIcc_of_le hs ▸ ht).1)).trans intervalIntegral.integral_zero
    have ha := intervalIntegral.integral_add_adjacent_intervals
      (hρ_cd.continuous.intervalIntegrable (μ := volume) ε 1)
      (hρ_cd.continuous.intervalIntegrable (μ := volume) 1 s)
    dsimp [f]; linarith
  have hf_anti : Antitone f := antitone_of_deriv_nonpos (hf_cd.differentiable (by simp)) fun s ↦ by
    rw [hf_deriv]; exact neg_nonpos.mpr (mul_nonneg (div_nonneg hm.le hI_pos.le) ψ.nonneg)
  have hf_strict : StrictAntiOn f (Icc ε 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc ε 1) hf_cd.continuous.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; rw [hf_deriv]; exact neg_neg_of_pos (hρ_pos s hs)
  refine ⟨ε, f, hε, hε1, hf_cd, hf_le_ε, hf_ge_1,
    fun s ↦ ⟨by by_cases h : s ≤ 1
                · exact hf_ge_1 1 le_rfl ▸ hf_anti h
                · rw [hf_ge_1 s (le_of_not_ge h)],
             by by_cases h : ε ≤ s
                · exact hf_le_ε ε le_rfl ▸ hf_anti h
                · rw [hf_le_ε s (le_of_not_ge h)]⟩,
    fun s hs ↦ ⟨by rw [hf_deriv]; linarith [hρ_lt_c s],
      by rw [hf_deriv]; exact neg_neg_of_pos (hρ_pos s hs)⟩,
    fun s₀ hs₀ s hfs ↦ ?_⟩
  have hlt_m : f s₀ < m :=
    hf_le_ε ε le_rfl ▸ hf_strict ⟨le_rfl, by linarith⟩ ⟨hs₀.1.le, hs₀.2.le⟩ hs₀.1
  have hgt_0 : 0 < f s₀ :=
    hf_ge_1 1 le_rfl ▸ hf_strict ⟨hs₀.1.le, hs₀.2.le⟩ ⟨by linarith, le_rfl⟩ hs₀.2
  exact hf_strict.injOn
    ⟨by by_contra h; push Not at h; linarith [hf_le_ε s h.le],
     by by_contra h; push Not at h; linarith [hf_ge_1 s h.le]⟩ ⟨hs₀.1.le, hs₀.2.le⟩ hfs

/-- **Ekeland–Hofer–Zehnder vs. Hofer–Zehnder lower bound**: for every nonempty bounded open
convex set $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ ($n \ge 1$),
$c_{\mathrm{EHZ}}(U) \le c_{\mathrm{HZ}}(U)$. -/
theorem ehzCapacity_le_hoferZehnderCapacity_of_convex {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hUne : U.Nonempty) (hUbdd : Bornology.IsBounded U) (hUopen : IsOpen U) (hUconv : Convex ℝ U) :
    TauCeti.ehzCapacity U ≤ TauCeti.hoferZehnderCapacity n U := by
  obtain ⟨z₀, hz₀⟩ := hUne
  let V : Set (Phase n) := (· + (-z₀)) '' U
  have h0V : (0 : Phase n) ∈ V := ⟨z₀, hz₀, by abel_nf⟩
  have hVne : V.Nonempty := ⟨0, h0V⟩
  have hVopen : IsOpen V := (Homeomorph.addRight (-z₀)).isOpenMap U hUopen
  have hVconv : Convex ℝ V := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, hUconv hx hy ha hb hab, by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]⟩
  have hVbdd : Bornology.IsBounded V := by
    obtain ⟨R, _, hR⟩ := hUbdd.exists_pos_norm_le
    refine (Metric.isBounded_closedBall (x := (0 : Phase n)) (r := R + ‖z₀‖)).subset ?_
    rintro _ ⟨x, hx, rfl⟩; exact mem_closedBall_zero_iff.mpr
      ((norm_add_le x (-z₀)).trans (by rw [norm_neg]; exact add_le_add (hR x hx) le_rfl))
  rw [← TauCeti.ehzCapacity_image_add_right ⟨z₀, hz₀⟩ hUbdd (-z₀),
    ← hoferZehnderCapacity_image_add_right hUopen (-z₀)]
  refine le_of_forall_lt fun q hq ↦ ?_
  have hq_top : q ≠ ⊤ := ne_top_of_lt hq
  have hq_lt : ENNReal.ofReal q.toReal < TauCeti.ehzCapacity V := by
    rwa [ENNReal.ofReal_toReal hq_top]
  obtain ⟨c_hi, hq_chi, hchi_lt⟩ :
      ∃ c_hi : ℝ, q.toReal < c_hi ∧ ENNReal.ofReal c_hi < TauCeti.ehzCapacity V := by
    by_cases htop : TauCeti.ehzCapacity V = ⊤
    · exact ⟨q.toReal + 1, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · let val : ℝ := (TauCeti.ehzCapacity V).toReal
      have hpos : 0 < val := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le hq_lt)) htop
      have hval_eq : ENNReal.ofReal val = TauCeti.ehzCapacity V := ENNReal.ofReal_toReal htop
      have hlt : q.toReal < val := (ENNReal.ofReal_lt_ofReal_iff hpos).mp (hval_eq.symm ▸ hq_lt)
      refine ⟨(q.toReal + val) / 2, by linarith, ?_⟩
      rw [← hval_eq, ENNReal.ofReal_lt_ofReal_iff hpos]; linarith
  let m : ℝ := (q.toReal + c_hi) / 2
  have hm : 0 < m := by dsimp [m]; linarith [ENNReal.toReal_nonneg (a := q)]
  let c : ℝ := (m + c_hi) / 2
  have hm_c : m < c := by dsimp [m, c]; linarith
  have hc : 0 < c := hm.trans hm_c; have hc_lt_hi : c < c_hi := by dsimp [m, c]; linarith
  let lam : ℝ := Real.sqrt (c / c_hi)
  have hlam0 : 0 < lam := Real.sqrt_pos.mpr (div_pos hc (hc.trans hc_lt_hi))
  have hlam1 : lam < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow, div_lt_one (hc.trans hc_lt_hi)]; exact hc_lt_hi
  obtain ⟨G, hlam_sub, hK_sub⟩ :=
    exists_smoothConvexGauge_between hVbdd hVopen hVconv h0V hlam0 hlam1
  have hc_lt_ehzK : ENNReal.ofReal c < TauCeti.ehzCapacity G.K := by
    have h1 : ENNReal.ofReal c = ENNReal.ofReal (lam ^ 2) * ENNReal.ofReal c_hi := by
      rw [← ENNReal.ofReal_mul (sq_nonneg lam),
        Real.sq_sqrt (div_nonneg hc.le (hc.trans hc_lt_hi).le),
        div_mul_cancel₀ _ (hc.trans hc_lt_hi).ne']
    have h2 := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hlam0)).ne'
      ENNReal.ofReal_ne_top hchi_lt
    exact h1.symm ▸ (h2.trans_eq (TauCeti.ehzCapacity_smul hlam0 hVne hVbdd).symm).trans_le
      (TauCeti.ehzCapacity_mono ((Set.smul_set_mono subset_closure).trans hlam_sub)
        hVne.smul_set G.isBounded_K)
  obtain ⟨ε, f, hε, _, hf_cd, hf_le_ε, hf_ge_1, hf_bds, hf_deriv_Ioo, hf_inj⟩ :=
    exists_strictly_decreasing_hz_profile hm hm_c
  let F : Phase n → ℝ := fun z ↦ f ((G.j z) ^ 2)
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.mpr fun z ↦ by
    by_cases hz : z = 0
    · subst hz; refine (contDiffAt_const (c := m)).congr_of_eventuallyEq ?_
      filter_upwards [(G.continuous_j.pow 2).continuousAt.eventually
        (Iio_mem_nhds (by simpa using hε))] with x hx using hf_le_ε _ (le_of_lt hx)
    · exact hf_cd.contDiffAt.comp z ((G.contDiffAt_j hz).pow 2)
  have hsupp_K : tsupport F ⊆ G.K := closure_minimal (fun z hz ↦ (G.mem_K_iff z).mpr (by
    by_contra hgt; push Not at hgt
    exact hz (hf_ge_1 _ (by nlinarith [G.j_nonneg z])))) G.isClosed_K
  let σ₀ := TauCeti.stdSymplecticForm (V := E n)
  have hF_adm : TauCeti.IsHZAdmissible n V F m :=
    { contDiff := hF_smooth
      hasCompactSupport := .of_isClosed_subset G.isCompact_K (isClosed_tsupport F) hsupp_K
      tsupport_subset := by rw [hVopen.interior_eq]; exact hsupp_K.trans hK_sub
      nonneg := fun _ ↦ (hf_bds _).1
      le_max := fun _ ↦ (hf_bds _).2
      exists_open_eq_max :=
        ⟨{z | (G.j z) ^ 2 < ε} ∩ V,
          (isOpen_lt (G.continuous_j.pow 2) continuous_const).inter hVopen,
          ⟨0, by simp [hε], h0V⟩, inter_subset_right, fun _ ⟨hz, _⟩ ↦ hf_le_ε _ (le_of_lt hz)⟩
      no_fast_periodic_orbit := fun γ T hT0 hT1 hγ hper ↦ by
        have hF_const : ∀ t, F (γ t) = F (γ 0) := fun t ↦
          σ₀.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField isPreconnected_univ
            (fun s _ ↦ (hγ s).hasDerivWithinAt)
            (fun s _ ↦ hF_smooth.differentiable (by simp) (γ s)) (mem_univ 0) (mem_univ t)
        let s₀ : ℝ := (G.j (γ 0)) ^ 2
        by_cases hs₀ : s₀ ∈ Ioo ε 1
        · exfalso
          have hlevel : ∀ t, (G.j (γ t)) ^ 2 = s₀ := fun t ↦ hf_inj s₀ hs₀ _ (hF_const t)
          let μ : ℝ := -deriv f s₀
          have hμ_pos : 0 < μ := neg_pos.mpr (hf_deriv_Ioo s₀ hs₀).2
          have hμ_lt_c : μ < c := by dsimp [μ]; linarith [(hf_deriv_Ioo s₀ hs₀).1]
          have hs₀_pos : 0 < s₀ := hε.trans hs₀.1
          have hrot : ∀ t, ((deriv γ t).2, -(deriv γ t).1) = (2 * μ) • G.gradH (γ t) := fun t ↦ by
            have hfdF : HasFDerivAt F
                ((deriv f s₀ * 2) • symplecticInnerCLM (G.gradH (γ t))) (γ t) := by
              have h1 := ((hf_cd.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt (γ t)
                ((G.hasFDerivAt_H (γ t)).const_mul 2)
              rw [show (f ∘ fun y ↦ 2 * G.H y) = F from funext fun z ↦ by
                simp [F, SmoothConvexGauge.H_apply],
                show 2 * G.H (γ t) = s₀ by rw [SmoothConvexGauge.H_apply, ← hlevel t]; ring,
                smul_smul] at h1; exact h1
            refine symplecticInnerCLM_injective (ContinuousLinearMap.ext fun v ↦ ?_)
            have hsymp : σ₀ (deriv γ t) v = fderiv ℝ F (γ t) v := by
              rw [(hγ t).deriv]; exact σ₀.apply_hamiltonianVectorField F (γ t) v
            have hlhs : σ₀ (deriv γ t) v =
                -TauCeti.symplecticInner ((deriv γ t).2, -(deriv γ t).1) v := by
              rw [TauCeti.stdSymplecticForm_apply, TauCeti.symplecticInner_apply, inner_neg_left]
              ring
            rw [hfdF.fderiv, smul_apply, symplecticInnerCLM_apply, smul_eq_mul] at hsymp
            rw [symplecticInnerCLM_apply, symplecticInnerCLM_apply,
              TauCeti.symplecticInner_smul_left]; dsimp [μ]; linarith
          have hγ_c1 : ContDiff ℝ 1 γ := contDiff_one_iff_deriv.mpr
            ⟨fun t ↦ (hγ t).differentiableAt, by
              rw [show deriv γ = fun t ↦ σ₀.hamiltonianVectorField F (γ t) from
                funext fun t ↦ (hγ t).deriv]
              exact (σ₀.contDiff_hamiltonianVectorField (n := 1)
                (hF_smooth.of_le (by simp))).continuous.comp
                (continuous_iff_continuousAt.mpr fun t ↦ (hγ t).continuousAt)⟩
          let a : ℝ := (Real.sqrt (T * μ * s₀))⁻¹
          have hTμs : 0 < T * μ * s₀ := mul_pos (mul_pos hT0 hμ_pos) hs₀_pos
          have _ha_pos : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hTμs)
          have ha_sq : a ^ 2 = (T * μ * s₀)⁻¹ := by dsimp [a]; rw [inv_pow, Real.sq_sqrt hTμs.le]
          let η : ℝ → Phase n := fun t ↦ a • γ (T * t)
          have hη_deriv : ∀ t, HasDerivAt η ((a * T) • deriv γ (T * t)) t := fun t ↦
            ((HasDerivAt.scomp t ((hγ (T * t)).deriv ▸ hγ (T * t))
              (by simpa using (hasDerivAt_id t).const_mul T)).const_smul
              a).congr_deriv (smul_smul a T _)
          have hrot_scale : ∀ t, (((a * T) • deriv γ (T * t)).2, -((a * T) • deriv γ (T * t)).1) =
              (a * T) • ((deriv γ (T * t)).2, -(deriv γ (T * t)).1) := fun t ↦
            Prod.ext rfl (by change -((a * T) • (deriv γ (T * t)).1) =
              (a * T) • -(deriv γ (T * t)).1; rw [smul_neg])
          have hη_clarke : TauCeti.IsClarkeLoop η :=
            ⟨(hγ_c1.comp (contDiff_const.mul contDiff_id)).const_smul a,
              fun t ↦ by dsimp [η]; rw [mul_add, mul_one, hper (T * t)], by
              rw [TauCeti.symplecticLoopAction_def]
              have hint_eq : ∀ t : ℝ, TauCeti.stdSymplecticForm (η t) (deriv η t) = 2 := fun t ↦ by
                rw [(hη_deriv t).deriv]
                change TauCeti.stdSymplecticForm (a • γ (T * t)) ((a * T) • deriv γ (T * t)) = 2
                rw [TauCeti.stdSymplecticForm_eq_symplecticInner, TauCeti.symplecticInner_smul_left,
                  hrot_scale t, TauCeti.symplecticInner_smul_right, hrot (T * t),
                  TauCeti.symplecticInner_smul_right, TauCeti.symplecticInner_comm,
                  G.symplecticInner_gradH_self, hlevel (T * t),
                  show a * (a * T * (2 * μ * s₀)) = 2 * (a ^ 2 * (T * μ * s₀)) by ring,
                  ha_sq, inv_mul_cancel₀ hTμs.ne', mul_one]
              simp_rw [hint_eq]; rw [intervalIntegral.integral_const, sub_zero, one_smul]; norm_num⟩
          have hsup_eq : ∀ t : ℝ, TauCeti.symplecticSupportFun G.K ((deriv η t).2, -(deriv η t).1) =
              2 * a * T * μ * Real.sqrt s₀ := fun t ↦ by
            rw [(hη_deriv t).deriv,
              show (((a * T) • deriv γ (T * t)).2, -((a * T) • deriv γ (T * t)).1) =
                (a * T * (2 * μ)) • G.gradH (γ (T * t)) by
                  rw [hrot_scale t, hrot (T * t), smul_smul],
              TauCeti.symplecticSupportFun_smul_right G.nonempty_K G.isBounded_K (by positivity),
              G.symplecticSupportFun_gradH, ← Real.sqrt_sq (G.j_nonneg _), hlevel (T * t)]; ring
          have hehz_le : TauCeti.ehzCapacity G.K ≤ ENNReal.ofReal (T * μ) := by
            rw [TauCeti.ehzCapacity_eq_iInf G.nonempty_K G.isBounded_K]
            refine iInf₂_le_of_le η hη_clarke ?_
            simp_rw [hsup_eq]; rw [intervalIntegral.integral_const, sub_zero, one_smul]
            rw [show (1 / 4 : ℝ) * (2 * a * T * μ * Real.sqrt s₀) ^ 2 =
                (a ^ 2 * (T * μ * s₀)) * (T * μ) by
                  linear_combination a ^ 2 * T ^ 2 * μ ^ 2 * Real.sq_sqrt hs₀_pos.le,
              ha_sq, inv_mul_cancel₀ hTμs.ne', one_mul]
          exact not_lt_of_ge hehz_le
            (((ENNReal.ofReal_lt_ofReal_iff hc).mpr (by nlinarith)).trans hc_lt_ehzK)
        · refine is_const_of_deriv_eq_zero (fun t ↦ (hγ t).differentiableAt) fun t ↦ ?_
          rw [(hγ t).deriv]; refine (σ₀.hamiltonianVectorField_eq_zero_iff F (γ t)).mpr ?_
          rcases le_or_gt s₀ ε with hle | hgt
          · have hmax : IsLocalMax F (γ t) := Eventually.of_forall fun y ↦ by
              rw [hF_const t]; change F y ≤ f s₀; rw [hf_le_ε s₀ hle]; exact (hf_bds _).2
            exact hmax.fderiv_eq_zero
          · have hge1 : 1 ≤ s₀ := by by_contra hlt; exact hs₀ ⟨hgt, lt_of_not_ge hlt⟩
            have hmin : IsLocalMin F (γ t) := Eventually.of_forall fun y ↦ by
              rw [hF_const t]; change f s₀ ≤ F y; rw [hf_ge_1 s₀ hge1]; exact (hf_bds _).1
            exact hmin.fderiv_eq_zero }
  have hqm : q < ENNReal.ofReal m := by
    rw [← ENNReal.ofReal_toReal hq_top, ENNReal.ofReal_lt_ofReal_iff hm]; dsimp [m]; linarith
  exact hqm.trans_le (by rw [TauCeti.hoferZehnderCapacity_def]
                         exact le_iSup₂_of_le F m (le_iSup_of_le hF_adm le_rfl))

end CapacityLowerBound

end PaperLib.SymplecticFloer.ClarkeContactTorunczykCore
