module

public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Analysis.FixedPoint.Decomposition
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pollock--Rebholz One-Step Residual Bound for Anderson Acceleration

One-step residual upper bound for undamped ($\beta = 1$) depth-$m$ Anderson acceleration on
$C^{1,1}$ fixed-point operators $G : H \to H$ in a real Hilbert space $H$, without requiring $G$ to
be globally contractive (Pollock and Rebholz, *IMA J. Numer. Anal.* 41(4):2841--2872, 2021).

## Main declarations

- `IsAndersonDiffMinimizer.formNorm_sq_add_sub_sq`,
  `IsAndersonDiffMinimizer.norm_sum_diff_eq_sqrt_one_sub_gain_sq`: Pythagorean decomposition of the
  optimal residual combination and the consecutive-difference combination
  $\|\sum_i \gamma_i \Delta w_i\| = \sqrt{1 - \theta^2} \|w_{\mathrm{last}}\|$.
- `HasDirectionSineBound`, `hasDirectionSineBound_iff`,
  `sum_abs_mul_norm_le_of_hasDirectionSineBound`: geometric stability bound
  $\sum_i |\gamma_i| \|v_i\| \le ((1 + c_s^{-1})^p - 1) \|\sum_i \gamma_i v_i\|$ under a uniform
  column-wise direction-sine lower bound $c_s > 0$.
- `pollockRebholz_residual_bound`, `pollockRebholz_residual_bound_depth_zero`: one-step residual
  bound for depth-$m$ Anderson acceleration under $C^{1,1}$ smoothness of $G$, lower-bounded
  residual-to-iterate difference ratio $\sigma > 0$, and direction-sine regularity $c_s > 0$.
-/

public section

section DifferenceMinimizerPythagoras

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Pythagorean identity for a consecutive-difference Anderson minimizer $\theta \in \mathbb{R}^m$
under an inner-product bilinear form $B$:
$\|w_m - \sum_j \theta_j (w_{j+1} - w_j)\|_B^2 + \|\sum_j \theta_j (w_{j+1} - w_j)\|_B^2 =
\|w_m\|_B^2$. -/
theorem IsAndersonDiffMinimizer.formNorm_sq_add_sub_sq {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hB : IsInnerProductForm B) {m : ℕ} {w : Fin (m + 1) → E} {θ : Fin m → ℝ}
    (hθ : IsAndersonDiffMinimizer B w θ) :
    formNorm B (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ^ 2 +
      formNorm B (∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) ^ 2 =
        formNorm B (w (Fin.last m)) ^ 2 := by
  have horth := (isAndersonDiffMinimizer_iff_forall_apply_sub_eq_zero hB).mp hθ
  set r := w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)
  set s := ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)
  have hrs : B r s = 0 := by
    dsimp only [s]
    rw [map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, smul_eq_mul, horth j, mul_zero]
  have hsum : r + s = w (Fin.last m) := sub_add_cancel _ _
  rw [← hsum]
  exact (formNorm_add_sq_of_apply_eq_zero hB hrs).symm

end DifferenceMinimizerPythagoras

section HilbertDifferenceNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner product space $H$, the norm of the consecutive-difference combination
$\|\sum_{j=0}^{m-1} \theta_j (w_{j+1} - w_j)\|$ for an Anderson minimizer $\theta$ equals
$\sqrt{1 - \theta_{\mathrm{gain}}^2} \|w_m\|$, where $\theta_{\mathrm{gain}} \in [0, 1]$ is the
optimization gain factor relative to $w_m$. -/
theorem IsAndersonDiffMinimizer.norm_sum_diff_eq_sqrt_one_sub_gain_sq {m : ℕ}
    {w : Fin (m + 1) → H} {θ : Fin m → ℝ}
    (hθ : IsAndersonDiffMinimizer (innerₗ H) w θ) :
    ‖∑ j : Fin m, θ j • (w j.succ - w j.castSucc)‖ =
      Real.sqrt (1 - (formNorm (innerₗ H)
        (w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)) / ‖w (Fin.last m)‖) ^ 2) *
        ‖w (Fin.last m)‖ := by
  set r := w (Fin.last m) - ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)
  set s := ∑ j : Fin m, θ j • (w j.succ - w j.castSucc)
  have hpyth : ‖r‖ ^ 2 + ‖s‖ ^ 2 = ‖w (Fin.last m)‖ ^ 2 := by
    have h := hθ.formNorm_sq_add_sub_sq (isInnerProductForm_innerₗ H)
    simpa only [formNorm_innerₗ] using h
  rcases eq_or_lt_of_le (norm_nonneg (w (Fin.last m))) with hw0 | hw_pos
  · have hwm : w (Fin.last m) = 0 := norm_eq_zero.mp hw0.symm
    have hs0 : s = 0 := by
      have : ‖r‖ ^ 2 + ‖s‖ ^ 2 = 0 := by rw [hpyth, ← hw0]; ring
      exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖r‖, sq_nonneg ‖s‖])
    simp [hs0, ← hw0]
  · have hgain_eq : formNorm (innerₗ H) r / ‖w (Fin.last m)‖ = ‖r‖ / ‖w (Fin.last m)‖ := by
      simp [formNorm_innerₗ]
    rw [hgain_eq]
    have hsq : ‖s‖ ^ 2 = (1 - (‖r‖ / ‖w (Fin.last m)‖) ^ 2) * ‖w (Fin.last m)‖ ^ 2 := by
      rw [div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hw_pos.ne')]
      linarith
    have hnonneg : 0 ≤ 1 - (‖r‖ / ‖w (Fin.last m)‖) ^ 2 := by
      have hle : ‖r‖ ≤ ‖w (Fin.last m)‖ := by
        simpa [formNorm_innerₗ] using hθ.formNorm_le_last
      have hdiv_le : ‖r‖ / ‖w (Fin.last m)‖ ≤ 1 := (div_le_one hw_pos).mpr hle
      nlinarith [div_nonneg (norm_nonneg r) hw_pos.le]
    calc
      ‖s‖ = Real.sqrt (‖s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg s)).symm
      _ = Real.sqrt ((1 - (‖r‖ / ‖w (Fin.last m)‖) ^ 2) * ‖w (Fin.last m)‖ ^ 2) := by rw [hsq]
      _ = Real.sqrt (1 - (‖r‖ / ‖w (Fin.last m)‖) ^ 2) * Real.sqrt (‖w (Fin.last m)‖ ^ 2) :=
        Real.sqrt_mul hnonneg _
      _ = Real.sqrt (1 - (‖r‖ / ‖w (Fin.last m)‖) ^ 2) * ‖w (Fin.last m)‖ := by
        rw [Real.sqrt_sq hw_pos.le]

end HilbertDifferenceNorm

section DirectionSineStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Direction-sine lower bound $c_s$ for an ordered tuple of vectors $v : \mathrm{Fin}\,p \to H$:
for each column $i \in \mathrm{Fin}\,p$, the distance from $v_i$ to the linear span of the
preceding columns $\{v_l : l < i\}$ is at least $c_s \|v_i\|$. -/
def HasDirectionSineBound {p : ℕ} (v : Fin p → H) (c_s : ℝ) : Prop :=
  ∀ (i : Fin p) (u : H),
    u ∈ Submodule.span ℝ (Set.range fun l : Fin i.1 ↦ v ⟨l.1, lt_trans l.2 i.2⟩) →
      c_s * ‖v i‖ ≤ ‖v i - u‖

/-- Defining equivalence unfolding `HasDirectionSineBound`. -/
@[simp, grind =]
lemma hasDirectionSineBound_iff {p : ℕ} {v : Fin p → H} {c_s : ℝ} :
    HasDirectionSineBound v c_s ↔
      ∀ (i : Fin p) (u : H),
        u ∈ Submodule.span ℝ (Set.range fun l : Fin i.1 ↦ v ⟨l.1, lt_trans l.2 i.2⟩) →
          c_s * ‖v i‖ ≤ ‖v i - u‖ :=
  Iff.rfl

private lemma abs_coeff_mul_norm_le_of_prefix_sum {p : ℕ} {v : Fin p → H} {c_s : ℝ}
    (hc : 0 < c_s) (hsin : HasDirectionSineBound v c_s) (γ : Fin p → ℝ) (i : Fin p) :
    |γ i| * ‖v i‖ ≤ c_s⁻¹ * ‖∑ l ∈ Finset.Iic i, γ l • v l‖ := by
  by_cases hγ : γ i = 0
  · simp only [hγ, abs_zero, zero_mul]; positivity
  · have hsplit : ∑ l ∈ Finset.Iic i, γ l • v l =
        (∑ l ∈ Finset.Iio i, γ l • v l) + γ i • v i := by
      rw [← Finset.sum_Iio_add_eq_sum_Iic]
    set u_prev := ∑ l ∈ Finset.Iio i, γ l • v l
    have hu_mem : -(γ i)⁻¹ • u_prev ∈
        Submodule.span ℝ (Set.range fun l : Fin i.1 ↦ v ⟨l.1, lt_trans l.2 i.2⟩) := by
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl ↦ ?_)
      have hlt : l.1 < i.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hl)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨l.1, hlt⟩, rfl⟩
    have hdist := hsin i (-(γ i)⁻¹ • u_prev) hu_mem
    have hident : γ i • (v i - -(γ i)⁻¹ • u_prev) = u_prev + γ i • v i := by
      rw [smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hγ, neg_one_smul, sub_neg_eq_add, add_comm]
    have hnorm_eq : ‖u_prev + γ i • v i‖ = |γ i| * ‖v i - -(γ i)⁻¹ • u_prev‖ := by
      rw [← hident, norm_smul, Real.norm_eq_abs]
    have hmul : c_s * (|γ i| * ‖v i‖) ≤ ‖u_prev + γ i • v i‖ := by
      calc
        c_s * (|γ i| * ‖v i‖) = |γ i| * (c_s * ‖v i‖) := by ring
        _ ≤ |γ i| * ‖v i - -(γ i)⁻¹ • u_prev‖ :=
          mul_le_mul_of_nonneg_left hdist (abs_nonneg _)
        _ = ‖u_prev + γ i • v i‖ := hnorm_eq.symm
    rw [hsplit]
    exact (le_inv_mul_iff₀ hc).mpr hmul

private lemma tail_abs_mul_norm_le {p : ℕ} {v : Fin p → H} {c_s : ℝ}
    (hc : 0 < c_s) (hsin : HasDirectionSineBound v c_s) (γ : Fin p → ℝ) :
    ∀ (r : ℕ) (hr : r < p),
      |γ ⟨p - 1 - r, by omega⟩| * ‖v ⟨p - 1 - r, by omega⟩‖ ≤
        c_s⁻¹ * (1 + c_s⁻¹) ^ r * ‖∑ l : Fin p, γ l • v l‖ := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    let i : Fin p := ⟨p - 1 - r, by omega⟩
    have hstep := abs_coeff_mul_norm_le_of_prefix_sum hc hsin γ i
    have hdecomp : ∑ l : Fin p, γ l • v l =
        (∑ l ∈ Finset.Iic i, γ l • v l) + ∑ l ∈ Finset.Ioi i, γ l • v l := by
      have hdisj : Disjoint (Finset.Iic i) (Finset.Ioi i) :=
        Finset.disjoint_left.mpr fun l hl₁ hl₂ ↦
          not_lt_of_ge (Finset.mem_Iic.mp hl₁) (Finset.mem_Ioi.mp hl₂)
      rw [← Finset.sum_union hdisj]
      congr 1
      ext l
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioi, true_iff]
      exact le_or_gt l i
    have hIic_norm : ‖∑ l ∈ Finset.Iic i, γ l • v l‖ ≤
        ‖∑ l : Fin p, γ l • v l‖ + ∑ l ∈ Finset.Ioi i, |γ l| * ‖v l‖ := by
      have heq : ∑ l ∈ Finset.Iic i, γ l • v l =
          (∑ l : Fin p, γ l • v l) - ∑ l ∈ Finset.Ioi i, γ l • v l := by
        rw [hdecomp]; abel
      rw [heq]
      refine (norm_sub_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
      exact Finset.sum_le_sum fun l _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    have hIoi_bound : ∑ l ∈ Finset.Ioi i, |γ l| * ‖v l‖ ≤
        ((1 + c_s⁻¹) ^ r - 1) * ‖∑ l : Fin p, γ l • v l‖ := by
      let f : ℕ → Fin p := fun s ↦ ⟨p - 1 - s, by omega⟩
      have hbij : Finset.Ioi i = (Finset.range r).image f := by
        ext l
        simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_range, Fin.lt_def, i, f]
        refine ⟨fun hlt ↦ ⟨p - 1 - l.1, by have := l.2; omega,
          Fin.ext (by dsimp only; have := l.2; omega)⟩, ?_⟩
        rintro ⟨s, hs, hfs⟩
        subst hfs
        dsimp only [f, i]
        omega
      have hinj : Set.InjOn f (Finset.range r) := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.coe_range, Set.mem_Iio] at hs₁ hs₂
        have hval := congrArg Fin.val heq
        dsimp only [f] at hval
        omega
      rw [hbij, Finset.sum_image hinj]
      have hterm : ∀ s ∈ Finset.range r,
          |γ (f s)| * ‖v (f s)‖ ≤ c_s⁻¹ * (1 + c_s⁻¹) ^ s * ‖∑ l : Fin p, γ l • v l‖ := by
        intro s hs
        have hs_lt : s < r := Finset.mem_range.mp hs
        exact ih s hs_lt (by omega)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hgeom : ∀ k : ℕ,
          ∑ s ∈ Finset.range k, c_s⁻¹ * (1 + c_s⁻¹) ^ s = (1 + c_s⁻¹) ^ k - 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk, pow_succ]
          ring
      exact mul_le_mul_of_nonneg_right (hgeom r).le (norm_nonneg _)
    have hcomb : ‖∑ l ∈ Finset.Iic i, γ l • v l‖ ≤
        (1 + c_s⁻¹) ^ r * ‖∑ l : Fin p, γ l • v l‖ := by
      linarith [hIic_norm, hIoi_bound]
    calc
      |γ i| * ‖v i‖ ≤ c_s⁻¹ * ‖∑ l ∈ Finset.Iic i, γ l • v l‖ := hstep
      _ ≤ c_s⁻¹ * ((1 + c_s⁻¹) ^ r * ‖∑ l : Fin p, γ l • v l‖) :=
        mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hc.le)
      _ = c_s⁻¹ * (1 + c_s⁻¹) ^ r * ‖∑ l : Fin p, γ l • v l‖ := by ring

/-- Geometric coefficient stability bound under `HasDirectionSineBound`: if each column of
$v : \mathrm{Fin}\,p \to H$ has direction sine at least $c_s > 0$ relative to the preceding columns,
then $\sum_{i=0}^{p-1} |\gamma_i| \|v_i\| \le
((1 + c_s^{-1})^p - 1) \|\sum_{i=0}^{p-1} \gamma_i v_i\|$
for every $\gamma : \mathrm{Fin}\,p \to \mathbb{R}$. -/
theorem sum_abs_mul_norm_le_of_hasDirectionSineBound {p : ℕ} {v : Fin p → H} {c_s : ℝ}
    (hc : 0 < c_s) (hsin : HasDirectionSineBound v c_s) (γ : Fin p → ℝ) :
    ∑ i : Fin p, |γ i| * ‖v i‖ ≤ ((1 + c_s⁻¹) ^ p - 1) * ‖∑ i : Fin p, γ i • v i‖ := by
  let f : Fin p → Fin p := fun r ↦ ⟨p - 1 - r.1, by have := r.2; omega⟩
  have hbij : (Finset.univ : Finset (Fin p)) = Finset.univ.image f := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_image, true_iff, f]
    exact ⟨⟨p - 1 - l.1, by have := l.2; omega⟩, trivial,
      Fin.ext (by dsimp only; have := l.2; omega)⟩
  have hinj : Set.InjOn f ↑(Finset.univ : Finset (Fin p)) := by
    intro r₁ _ r₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    have := r₁.2; have := r₂.2
    ext; omega
  rw [hbij, Finset.sum_image hinj]
  refine (Finset.sum_le_sum fun r _ ↦ tail_abs_mul_norm_le hc hsin γ r.1 r.2).trans ?_
  rw [← Finset.sum_mul, ← hbij]
  have hsum_range : ∑ r : Fin p, c_s⁻¹ * (1 + c_s⁻¹) ^ r.1 =
      ∑ r ∈ Finset.range p, c_s⁻¹ * (1 + c_s⁻¹) ^ r :=
    Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ c_s⁻¹ * (1 + c_s⁻¹) ^ r) p
  rw [hsum_range]
  have hgeom : ∀ k : ℕ,
      ∑ r ∈ Finset.range k, c_s⁻¹ * (1 + c_s⁻¹) ^ r = (1 + c_s⁻¹) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Finset.sum_range_succ, ihk, pow_succ]
      ring
  exact mul_le_mul_of_nonneg_right (hgeom p).le (norm_nonneg _)

end DirectionSineStability

section PollockRebholzHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def forwardDiffWindow {p : ℕ} (z : ℕ → H) (j : ℕ) (l : Fin p) : H :=
  z (j - p + l.1 + 1) - z (j - p + l.1)

private lemma step_diff_bound_of_minimizer {G : H → H} {m j : ℕ} {x : ℕ → H}
    (γ : Fin (min j m) → ℝ)
    (hmin : IsAndersonDiffMinimizer (innerₗ H)
      (fun l : Fin (min j m + 1) ↦ andersonResidual G (x (j - min j m + l.1))) γ)
    {θ_j : ℝ}
    (hθ_eq : ‖andersonResidual G (x j) -
        ∑ l : Fin (min j m), γ l • forwardDiffWindow (fun n ↦ andersonResidual G (x n)) j l‖ =
      θ_j * ‖andersonResidual G (x j)‖)
    (hstep : x (j + 1) =
      (x j - ∑ l : Fin (min j m), γ l • forwardDiffWindow x j l) +
        (andersonResidual G (x j) -
          ∑ l : Fin (min j m), γ l • forwardDiffWindow (fun n ↦ andersonResidual G (x n)) j l))
    {σ c_s : ℝ} (hσ : 0 < σ) (hc_s : 0 < c_s)
    (hsin : HasDirectionSineBound (p := min j m)
      (forwardDiffWindow (p := min j m) (fun n ↦ andersonResidual G (x n)) j) c_s)
    (hassump2 : ∀ l : Fin (min j m),
      σ * ‖forwardDiffWindow x j l‖ ≤ ‖forwardDiffWindow (fun n ↦ andersonResidual G (x n)) j l‖) :
    ‖x (j + 1) - x j‖ ≤
      (θ_j + (1 + c_s⁻¹) ^ m / σ * Real.sqrt (1 - θ_j ^ 2)) *
        ‖andersonResidual G (x j)‖ := by
  let p := min j m
  let w : ℕ → H := fun n ↦ andersonResidual G (x n)
  let W : Fin (p + 1) → H := fun l ↦ w (j - p + l.1)
  have hW_last : W (Fin.last p) = w j := by
    dsimp only [W, p]; congr 1; simp only [Fin.val_last]; omega
  have hW_diff : ∀ l : Fin p, W l.succ - W l.castSucc = forwardDiffWindow w j l := fun l ↦ by
    dsimp only [W, forwardDiffWindow, Fin.val_succ, Fin.val_castSucc]
    rw [Nat.add_assoc]
  have hdiff_eq : x (j + 1) - x j =
      (w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l) -
        ∑ l : Fin p, γ l • forwardDiffWindow x j l := by
    rw [hstep]; dsimp only [w, p]; abel
  have hsum_w : ‖∑ l : Fin p, γ l • forwardDiffWindow w j l‖ =
      Real.sqrt (1 - θ_j ^ 2) * ‖w j‖ := by
    have hpyth := hmin.norm_sum_diff_eq_sqrt_one_sub_gain_sq
    change ‖∑ l : Fin p, γ l • (W l.succ - W l.castSucc)‖ =
      Real.sqrt (1 - (formNorm (innerₗ H) (W (Fin.last p) -
        ∑ l : Fin p, γ l • (W l.succ - W l.castSucc)) / ‖W (Fin.last p)‖) ^ 2) *
      ‖W (Fin.last p)‖ at hpyth
    rw [hW_last] at hpyth
    simp only [hW_diff, formNorm_innerₗ] at hpyth
    rcases eq_or_lt_of_le (norm_nonneg (w j)) with hw0 | hw_pos
    · rw [hpyth, ← hw0, mul_zero, mul_zero]
    · have hdiv : ‖w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l‖ / ‖w j‖ = θ_j := by
        have hθ' : ‖w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l‖ = θ_j * ‖w j‖ := hθ_eq
        rw [hθ', mul_div_cancel_right₀ _ hw_pos.ne']
      rwa [hdiv] at hpyth
  have hsum_x : ‖∑ l : Fin p, γ l • forwardDiffWindow x j l‖ ≤
      (1 + c_s⁻¹) ^ m / σ * Real.sqrt (1 - θ_j ^ 2) * ‖w j‖ := by
    have h1 : ‖∑ l : Fin p, γ l • forwardDiffWindow x j l‖ ≤
        ∑ l : Fin p, |γ l| * ‖forwardDiffWindow x j l‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have h2 : ∑ l : Fin p, |γ l| * ‖forwardDiffWindow x j l‖ ≤
        σ⁻¹ * ∑ l : Fin p, |γ l| * ‖forwardDiffWindow w j l‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hl : ‖forwardDiffWindow x j l‖ ≤ σ⁻¹ * ‖forwardDiffWindow w j l‖ :=
        (le_inv_mul_iff₀ hσ).mpr (hassump2 l)
      calc
        |γ l| * ‖forwardDiffWindow x j l‖ ≤ |γ l| * (σ⁻¹ * ‖forwardDiffWindow w j l‖) :=
          mul_le_mul_of_nonneg_left hl (abs_nonneg _)
        _ = σ⁻¹ * (|γ l| * ‖forwardDiffWindow w j l‖) := by ring
    have h3 : ∑ l : Fin p, |γ l| * ‖forwardDiffWindow w j l‖ ≤
        (1 + c_s⁻¹) ^ m * ‖∑ l : Fin p, γ l • forwardDiffWindow w j l‖ := by
      have hp_le : p ≤ m := min_le_right j m
      have hbase : 1 ≤ 1 + c_s⁻¹ := by linarith [inv_nonneg.mpr hc_s.le]
      have hpow : (1 + c_s⁻¹) ^ p - 1 ≤ (1 + c_s⁻¹) ^ m :=
        (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ hbase hp_le)
      exact (sum_abs_mul_norm_le_of_hasDirectionSineBound hc_s hsin γ).trans
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    calc
      ‖∑ l : Fin p, γ l • forwardDiffWindow x j l‖ ≤
          σ⁻¹ * ((1 + c_s⁻¹) ^ m * (Real.sqrt (1 - θ_j ^ 2) * ‖w j‖)) := by
        rw [← hsum_w]
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hσ.le)))
      _ = (1 + c_s⁻¹) ^ m / σ * Real.sqrt (1 - θ_j ^ 2) * ‖w j‖ := by
        rw [div_eq_mul_inv]; ring
  rw [hdiff_eq]
  have hθ' : ‖w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l‖ ≤ θ_j * ‖w j‖ := hθ_eq.le
  calc
    ‖(w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l) -
        ∑ l : Fin p, γ l • forwardDiffWindow x j l‖ ≤
        ‖w j - ∑ l : Fin p, γ l • forwardDiffWindow w j l‖ +
          ‖∑ l : Fin p, γ l • forwardDiffWindow x j l‖ := norm_sub_le _ _
    _ ≤ θ_j * ‖w j‖ + (1 + c_s⁻¹) ^ m / σ * Real.sqrt (1 - θ_j ^ 2) * ‖w j‖ :=
      add_le_add hθ' hsum_x
    _ = (θ_j + (1 + c_s⁻¹) ^ m / σ * Real.sqrt (1 - θ_j ^ 2)) * ‖w j‖ := by ring

private lemma taylor_diff_sum_cancel {G : H → H} {p : ℕ} (x_k : H) (dx : Fin p → H)
    (y_start : Fin p → H) (y_end : Fin p → H) (γ : Fin p → ℝ) :
    (G (x_k - ∑ i : Fin p, γ i • dx i) - G x_k) +
      ∑ i : Fin p, γ i • (G (y_end i) - G (y_start i)) =
      (G (x_k - ∑ i : Fin p, γ i • dx i) - G x_k -
        fderiv ℝ G x_k ((x_k - ∑ i : Fin p, γ i • dx i) - x_k)) +
      ∑ i : Fin p, γ i • ((G (y_end i) - G (y_start i) - fderiv ℝ G (y_start i) (dx i)) +
        (fderiv ℝ G (y_start i) - fderiv ℝ G x_k) (dx i)) := by
  have hlin : fderiv ℝ G x_k ((x_k - ∑ i : Fin p, γ i • dx i) - x_k) +
      ∑ i : Fin p, γ i • fderiv ℝ G x_k (dx i) = 0 := by
    rw [sub_sub_cancel_left, map_neg, map_sum, neg_add_eq_sub, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have hterm : ∀ i : Fin p,
      γ i • (G (y_end i) - G (y_start i)) =
        γ i • ((G (y_end i) - G (y_start i) - fderiv ℝ G (y_start i) (dx i)) +
          (fderiv ℝ G (y_start i) - fderiv ℝ G x_k) (dx i)) +
        γ i • fderiv ℝ G x_k (dx i) := fun i ↦ by
    have hsub : (G (y_end i) - G (y_start i) - fderiv ℝ G (y_start i) (dx i)) +
        (fderiv ℝ G (y_start i) - fderiv ℝ G x_k) (dx i) + fderiv ℝ G x_k (dx i) =
        G (y_end i) - G (y_start i) := by
      rw [sub_apply]; abel
    rw [← smul_add, hsub]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib]
  calc
    (G (x_k - ∑ i : Fin p, γ i • dx i) - G x_k) +
        (∑ i : Fin p, γ i • ((G (y_end i) - G (y_start i) - fderiv ℝ G (y_start i) (dx i)) +
          (fderiv ℝ G (y_start i) - fderiv ℝ G x_k) (dx i)) +
        ∑ i : Fin p, γ i • fderiv ℝ G x_k (dx i)) =
      (G (x_k - ∑ i : Fin p, γ i • dx i) - G x_k) +
        ∑ i : Fin p, γ i • ((G (y_end i) - G (y_start i) - fderiv ℝ G (y_start i) (dx i)) +
          (fderiv ℝ G (y_start i) - fderiv ℝ G x_k) (dx i)) +
        (fderiv ℝ G x_k ((x_k - ∑ i : Fin p, γ i • dx i) - x_k) +
          ∑ i : Fin p, γ i • fderiv ℝ G x_k (dx i)) -
        fderiv ℝ G x_k ((x_k - ∑ i : Fin p, γ i • dx i) - x_k) := by abel
    _ = _ := by rw [hlin, add_zero]; abel

omit [InnerProductSpace ℝ H] in
private lemma norm_sub_le_sum_diffs (z : ℕ → H) {a b : ℕ} (hab : a ≤ b) :
    ‖z b - z a‖ ≤ ∑ r ∈ Finset.Ico a b, ‖z (r + 1) - z r‖ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak]
    have htri : ‖z (k + 1) - z a‖ ≤ ‖z k - z a‖ + ‖z (k + 1) - z k‖ := by
      rw [show z (k + 1) - z a = (z k - z a) + (z (k + 1) - z k) by abel]
      exact norm_add_le _ _
    exact htri.trans (add_le_add ih le_rfl)

private lemma double_sum_window_diffs_bound {m k : ℕ} (hk : m < k) (d : ℕ → ℝ)
    (hd : ∀ r, 0 ≤ d r) :
    ∑ l : Fin m, (3 * d (k - m + l.1) + 2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, d r) ≤
      2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((m * (k - n) : ℕ) : ℝ) * (3 * d n) +
        (m : ℝ) * (3 * d (k - m)) := by
  have h1 : ∀ l : Fin m,
      3 * d (k - m + l.1) + 2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, d r ≤
        (3 * d (k - m)) + 2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
          (if k - m + l.1 ≤ n then 3 * d n else 0) := by
    intro l
    have hm1 : 1 ≤ m := by have := l.pos; omega
    by_cases hl0 : l.1 = 0
    · simp only [hl0, add_zero]
      have hsub : Finset.Ico (k - m + 1) k = Finset.Icc (k - m + 1) (k - 1) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hsub]
      have hterm : ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
          (if k - m ≤ n then 3 * d n else 0) =
          ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), 3 * d n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        split_ifs with hif
        · rfl
        · omega
      rw [hterm]
      have hsum_le : ∑ r ∈ Finset.Icc (k - m + 1) (k - 1), d r ≤
          ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), 3 * d n :=
        Finset.sum_le_sum fun n _ ↦ by linarith [hd n]
      linarith [hd (k - m)]
    · have hl_ge : 1 ≤ l.1 := by omega
      have h_in : k - m + l.1 ∈ Finset.Icc (k - m + 1) (k - 1) := by
        simp only [Finset.mem_Icc]; have := l.2; omega
      have h_sub_Icc : Finset.Ico (k - m + l.1 + 1) k ⊆ Finset.Icc (k - m + 1) (k - 1) := by
        intro r hr
        simp only [Finset.mem_Ico, Finset.mem_Icc] at hr ⊢
        omega
      have h_split : ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
          (if k - m + l.1 ≤ n then 3 * d n else 0) =
          3 * d (k - m + l.1) + ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, 3 * d r := by
        have hpart : Finset.Icc (k - m + 1) (k - 1) =
            insert (k - m + l.1) ((Finset.Icc (k - m + 1) (k - 1)).erase (k - m + l.1)) :=
          (Finset.insert_erase h_in).symm
        rw [hpart, Finset.sum_insert (Finset.notMem_erase _ _), Finset.erase_eq]
        congr 1
        · split_ifs with hif
          · rfl
          · omega
        · have hfilter : ∑ n ∈ Finset.Icc (k - m + 1) (k - 1) \ {k - m + l.1},
              (if k - m + l.1 ≤ n then 3 * d n else 0) =
              ∑ n ∈ (Finset.Icc (k - m + 1) (k - 1) \ {k - m + l.1}).filter
                (fun n ↦ k - m + l.1 ≤ n), 3 * d n := by
            rw [Finset.sum_filter]
          rw [hfilter]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton,
            Finset.mem_Ico]
          omega
      rw [h_split]
      have h_tail : 2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, d r ≤
          2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, 3 * d r := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ ?_) zero_le_two
        linarith [hd r]
      linarith [hd (k - m), hd (k - m + l.1)]
  calc
    ∑ l : Fin m, (3 * d (k - m + l.1) + 2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, d r) ≤
        ∑ l : Fin m, ((3 * d (k - m)) +
          2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
            (if k - m + l.1 ≤ n then 3 * d n else 0)) := Finset.sum_le_sum fun l _ ↦ h1 l
    _ = (m : ℝ) * (3 * d (k - m)) +
          2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
            (∑ l : Fin m, (if k - m + l.1 ≤ n then (1 : ℝ) else 0)) * (3 * d n) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_comm]
        congr 2
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
    _ ≤ 2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((m * (k - n) : ℕ) : ℝ) * (3 * d n) +
          (m : ℝ) * (3 * d (k - m)) := by
        rw [add_comm]
        refine add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn ↦ ?_)
          zero_le_two) _
        have hn_bounds := Finset.mem_Icc.mp hn
        have hcard : (∑ l : Fin m, (if k - m + l.1 ≤ n then (1 : ℝ) else 0)) ≤
            ((m * (k - n) : ℕ) : ℝ) := by
          simp only [Finset.sum_boole]
          have hsub_fin :
              (Finset.univ.filter fun l : Fin m ↦ k - m + l.1 ≤ n).card ≤ m * (k - n) :=
            calc
              (Finset.univ.filter fun l : Fin m ↦ k - m + l.1 ≤ n).card ≤
                  (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
              _ = m := Finset.card_fin m
              _ = m * 1 := (Nat.mul_one m).symm
              _ ≤ m * (k - n) := Nat.mul_le_mul_left m (by omega)
          exact_mod_cast hsub_fin
        exact mul_le_mul_of_nonneg_right hcard (by linarith [hd n])

end PollockRebholzHelpers

section PollockRebholzOneStepBound

/-- Pollock--Rebholz one-step residual bound for undamped ($\beta = 1$) depth-$m$ Anderson
acceleration in a real Hilbert space $H$: if $G : H \to H$ is differentiable on a convex set
$U \subseteq H$ with $\|D G(x) y\| \le C_0 \|y\|$ and $\|D G(x) y - D G(\tilde{x}) y\| \le
C_1 \|x - \tilde{x}\| \|y\|$ on $U$, the residual differences satisfy
$\|r_{j+1} - r_j\| \ge \sigma \|x_j - x_{j-1}\|$ ($\sigma > 0$), and the consecutive residual
differences in each window $j \in \{k - m_k, \dots, k\}$ ($m_k = \min(k, m)$) satisfy the
direction-sine lower bound $c_s > 0$, then there exists $C > 0$ depending only on $c_s$, $\sigma$,
and $m$ such that
$$\|r_{k+1}\| \le \|r_k\| \left(\theta_k C_0 + \frac{C C_1 \sqrt{1 - \theta_k^2}}{2}
\left(\|r_k\| h(\theta_k) + 2 \sum_{n = k - m_k + 1}^{k - 1} (k - n) \|r_n\| h(\theta_n) +
m_k \|r_{k - m_k}\| h(\theta_{k - m_k})\right)\right),$$
where $r_{j+1} := G(x_j) - x_j$ and $h(\theta_j) := \theta_j + C \sqrt{1 - \theta_j^2}$. -/
theorem pollockRebholz_residual_bound {m : ℕ} {σ c_s : ℝ} (hσ : 0 < σ) (hc_s : 0 < c_s) :
    ∃ C > 0,
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        {G : H → H} {U : Set H},
        Convex ℝ U →
        (∀ z ∈ U, DifferentiableAt ℝ G z) →
        ∀ {C₀ C₁ : ℝ}, 0 ≤ C₁ →
        (∀ x ∈ U, ∀ y : H, ‖fderiv ℝ G x y‖ ≤ C₀ * ‖y‖) →
        (∀ x ∈ U, ∀ x' ∈ U, ∀ y : H,
          ‖(fderiv ℝ G x - fderiv ℝ G x') y‖ ≤ C₁ * ‖x - x'‖ * ‖y‖) →
        ∀ {k : ℕ}, m < k → ∀ {x : ℕ → H}
          (γ : ∀ j : ℕ, Fin (min j m) → ℝ) (θ : ℕ → ℝ),
          (∀ j ∈ Finset.Icc (k - m) k, 0 ≤ θ j) →
          (∀ j ∈ Finset.Icc (k - m) k,
            IsAndersonDiffMinimizer (innerₗ H)
              (fun l : Fin (min j m + 1) ↦
                andersonResidual G (x (j - min j m + l.1))) (γ j)) →
          (∀ j ∈ Finset.Icc (k - m) k,
            ‖andersonResidual G (x j) -
                ∑ l : Fin (min j m),
                  γ j l • (andersonResidual G (x (j - min j m + l.1 + 1)) -
                    andersonResidual G (x (j - min j m + l.1)))‖ =
              θ j * ‖andersonResidual G (x j)‖) →
          (∀ j ∈ Finset.Icc (k - m) k,
            x (j + 1) =
              (x j - ∑ l : Fin (min j m),
                γ j l • (x (j - min j m + l.1 + 1) - x (j - min j m + l.1))) +
                (andersonResidual G (x j) -
                  ∑ l : Fin (min j m),
                    γ j l • (andersonResidual G (x (j - min j m + l.1 + 1)) -
                      andersonResidual G (x (j - min j m + l.1))))) →
          (∀ i ∈ Finset.Icc (k - 2 * m) (k + 1), x i ∈ U) →
          (x k - ∑ l : Fin (min k m),
            γ k l • (x (k - min k m + l.1 + 1) - x (k - min k m + l.1)) ∈ U) →
          (∀ i ∈ Finset.Ico (k - 2 * m) k,
            σ * ‖x (i + 1) - x i‖ ≤
              ‖andersonResidual G (x (i + 1)) - andersonResidual G (x i)‖) →
          (∀ j ∈ Finset.Icc (k - m) k,
            HasDirectionSineBound
              (fun l : Fin (min j m) ↦
                andersonResidual G (x (j - min j m + l.1 + 1)) -
                  andersonResidual G (x (j - min j m + l.1))) c_s) →
          ∀ (h : ℝ → ℝ),
            (∀ j ∈ Finset.Icc (k - m) k, h (θ j) = θ j + C * Real.sqrt (1 - θ j ^ 2)) →
            ‖andersonResidual G (x (k + 1))‖ ≤
              ‖andersonResidual G (x k)‖ *
                (θ k * C₀ +
                  C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 *
                    (‖andersonResidual G (x k)‖ * h (θ k) +
                      2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
                        ((k - n : ℕ) : ℝ) * ‖andersonResidual G (x n)‖ * h (θ n) +
                      (m : ℝ) * ‖andersonResidual G (x (k - m))‖ * h (θ (k - m)))) := by
  let C_sin : ℝ := (1 + c_s⁻¹) ^ m
  have hC_sin_pos : 0 < C_sin := by
    have hbase : 0 < 1 + c_s⁻¹ := by linarith [inv_pos.mpr hc_s]
    exact pow_pos hbase m
  let A : ℝ := C_sin / σ
  have hA_pos : 0 < A := div_pos hC_sin_pos hσ
  let B : ℝ := 3 * max 1 A
  have hB_ge_three : 3 ≤ B := by dsimp only [B]; linarith [le_max_left (1 : ℝ) A]
  have hB_ge_threeA : 3 * A ≤ B := by dsimp only [B]; linarith [le_max_right (1 : ℝ) A]
  let M_m : ℝ := max 1 (m : ℝ)
  have hMm_ge_one : 1 ≤ M_m := le_max_left (1 : ℝ) (m : ℝ)
  have hm_le_Mm : (m : ℝ) ≤ M_m := le_max_right (1 : ℝ) (m : ℝ)
  let C : ℝ := A * (B * M_m)
  have hC_pos : 0 < C := mul_pos hA_pos (mul_pos (by linarith) (by linarith))
  have hA_le_C : A ≤ C := by
    have hBM : 1 ≤ B * M_m := by nlinarith
    dsimp only [C]; nlinarith
  refine ⟨C, hC_pos, fun {H} _ _ {G} {U} hU hDiff {C₀ C₁} hC₁ hBoundDG hLipDG {k} hk {x}
    γ θ hθ_nonneg hmin hθ_eq hstep hxU hxBarU hassump2 hsin h hh ↦ ?_⟩
  let w : ℕ → H := fun n ↦ andersonResidual G (x n)
  have hmk : min k m = m := min_eq_right hk.le
  set xBar := x k - ∑ l : Fin (min k m), γ k l • forwardDiffWindow x k l
  set wBar := w k - ∑ l : Fin (min k m), γ k l • forwardDiffWindow w k l
  have hk_mem : k ∈ Finset.Icc (k - m) k := Finset.mem_Icc.mpr ⟨Nat.sub_le k m, le_rfl⟩
  have hx_next : x (k + 1) = xBar + wBar := hstep k hk_mem
  have hwBar_norm : ‖wBar‖ = θ k * ‖w k‖ := hθ_eq k hk_mem
  have hw_next_decomp : w (k + 1) = (G (x (k + 1)) - G xBar) + (G xBar - xBar - wBar) := by
    dsimp only [w]; rw [andersonResidual_apply, hx_next]; abel
  have hLipG : ∀ a ∈ U, ∀ b ∈ U, ‖G a - G b‖ ≤ C₀ * ‖a - b‖ := fun a ha b hb ↦ by
    let v : H := a - b
    let γ_seg : ℝ → H := fun t ↦ b + t • v
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_seg t ∈ U := fun t ht ↦ by
      have hconv : γ_seg t = (1 - t) • b + t • a := by
        simp only [γ_seg, v, smul_sub, sub_smul, one_smul]; abel
      rw [hconv]
      exact hU hb ha (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_seg v t := fun t ↦ by
      simpa [γ_seg] using ((hasDerivAt_id t).smul_const v).const_add b
    let φ : ℝ → H := fun t ↦ G (γ_seg t) - G b
    let φ' : ℝ → H := fun t ↦ fderiv ℝ G (γ_seg t) v
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
      ((hDiff (γ_seg t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const (G b)
    let Bnd : ℝ → ℝ := fun t ↦ C₀ * ‖v‖ * t
    let Bnd' : ℝ → ℝ := fun _ ↦ C₀ * ‖v‖
    have hBnd : ∀ t : ℝ, HasDerivAt Bnd (Bnd' t) t := fun t ↦ by
      simpa [Bnd, Bnd'] using (hasDerivAt_id t).const_mul (C₀ * ‖v‖)
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [φ, γ_seg, Bnd]) hBnd
      (fun t ht ↦ hBoundDG (γ_seg t) (hγ_mem t (Set.Ico_subset_Icc_self ht)) v)
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa [φ, γ_seg, v, Bnd] using h1
  have hterm1 : ‖G (x (k + 1)) - G xBar‖ ≤ θ k * C₀ * ‖w k‖ := by
    have hxkp1U : x (k + 1) ∈ U := hxU (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    calc
      ‖G (x (k + 1)) - G xBar‖ ≤ C₀ * ‖x (k + 1) - xBar‖ := hLipG _ hxkp1U _ hxBarU
      _ = C₀ * ‖wBar‖ := by rw [hx_next, add_sub_cancel_left]
      _ = θ k * C₀ * ‖w k‖ := by rw [hwBar_norm]; ring
  have hLipDG_op : ∀ a ∈ U, ∀ b ∈ U, ‖fderiv ℝ G a - fderiv ℝ G b‖ ≤ C₁ * ‖a - b‖ := fun a ha b hb ↦
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₁ (norm_nonneg _)) fun y ↦
      hLipDG a ha b hb y
  have hG_diff_eq : G xBar - xBar - wBar =
      (G xBar - G (x k)) +
        ∑ l : Fin (min k m),
          γ k l • (G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1))) := by
    dsimp only [xBar, wBar, w, forwardDiffWindow]
    simp only [andersonResidual_apply, smul_sub, Finset.sum_sub_distrib]
    abel
  have hterm2_eq : G xBar - xBar - wBar =
      (G xBar - G (x k) - fderiv ℝ G (x k) (xBar - x k)) +
      ∑ l : Fin (min k m),
        γ k l •
          ((G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1)) -
              fderiv ℝ G (x (k - min k m + l.1)) (forwardDiffWindow x k l)) +
            (fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k)) (forwardDiffWindow x k l)) := by
    rw [hG_diff_eq]
    exact taylor_diff_sum_cancel (G := G) (x k) (forwardDiffWindow x k)
      (fun l : Fin (min k m) ↦ x (k - min k m + l.1))
      (fun l : Fin (min k m) ↦ x (k - min k m + l.1 + 1)) (γ k)
  have hsum_x_k : ∑ l : Fin (min k m), |γ k l| * ‖forwardDiffWindow x k l‖ ≤
      A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ := by
    let Wk : Fin (min k m + 1) → H := fun l ↦ w (k - min k m + l.1)
    have hpyth := (hmin k hk_mem).norm_sum_diff_eq_sqrt_one_sub_gain_sq
    change ‖∑ l : Fin (min k m), γ k l • (Wk l.succ - Wk l.castSucc)‖ =
      Real.sqrt (1 - (formNorm (innerₗ H) (Wk (Fin.last (min k m)) -
        ∑ l : Fin (min k m), γ k l • (Wk l.succ - Wk l.castSucc)) /
        ‖Wk (Fin.last (min k m))‖) ^ 2) *
      ‖Wk (Fin.last (min k m))‖ at hpyth
    have hWk_last : Wk (Fin.last (min k m)) = w k := by
      dsimp only [Wk]; congr 1; simp only [Fin.val_last]; omega
    have hWk_diff : ∀ l : Fin (min k m), Wk l.succ - Wk l.castSucc = forwardDiffWindow w k l :=
      fun l ↦ by
        dsimp only [Wk, forwardDiffWindow, Fin.val_succ, Fin.val_castSucc]
        rw [Nat.add_assoc]
    rw [hWk_last] at hpyth
    simp only [hWk_diff, formNorm_innerₗ] at hpyth
    have hsum_w_k : ‖∑ l : Fin (min k m), γ k l • forwardDiffWindow w k l‖ =
        Real.sqrt (1 - θ k ^ 2) * ‖w k‖ := by
      rcases eq_or_lt_of_le (norm_nonneg (w k)) with hw0 | hw_pos
      · rw [hpyth, ← hw0, mul_zero, mul_zero]
      · have hdiv : ‖w k - ∑ l : Fin (min k m), γ k l • forwardDiffWindow w k l‖ / ‖w k‖ = θ k := by
          rw [hwBar_norm, mul_div_cancel_right₀ _ hw_pos.ne']
        rwa [hdiv] at hpyth
    have h1 : ∑ l : Fin (min k m), |γ k l| * ‖forwardDiffWindow x k l‖ ≤
        σ⁻¹ * ∑ l : Fin (min k m), |γ k l| * ‖forwardDiffWindow w k l‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hl_assump2 : σ * ‖forwardDiffWindow x k l‖ ≤ ‖forwardDiffWindow w k l‖ := by
        refine hassump2 (k - min k m + l.1) (Finset.mem_Ico.mpr ⟨?_, ?_⟩)
        · have : min k m ≤ m := min_le_right k m; omega
        · have : l.1 < min k m := l.2; omega
      have hl : ‖forwardDiffWindow x k l‖ ≤ σ⁻¹ * ‖forwardDiffWindow w k l‖ :=
        (le_inv_mul_iff₀ hσ).mpr hl_assump2
      calc
        |γ k l| * ‖forwardDiffWindow x k l‖ ≤ |γ k l| * (σ⁻¹ * ‖forwardDiffWindow w k l‖) :=
          mul_le_mul_of_nonneg_left hl (abs_nonneg _)
        _ = σ⁻¹ * (|γ k l| * ‖forwardDiffWindow w k l‖) := by ring
    have h2 : ∑ l : Fin (min k m), |γ k l| * ‖forwardDiffWindow w k l‖ ≤
        C_sin * ‖∑ l : Fin (min k m), γ k l • forwardDiffWindow w k l‖ := by
      have hp_le : min k m ≤ m := min_le_right k m
      have hbase : 1 ≤ 1 + c_s⁻¹ := by linarith [inv_nonneg.mpr hc_s.le]
      have hpow : (1 + c_s⁻¹) ^ min k m - 1 ≤ C_sin :=
        (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ hbase hp_le)
      exact (sum_abs_mul_norm_le_of_hasDirectionSineBound hc_s (hsin k hk_mem) (γ k)).trans
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
    calc
      ∑ l : Fin (min k m), |γ k l| * ‖forwardDiffWindow x k l‖ ≤
          σ⁻¹ * (C_sin * (Real.sqrt (1 - θ k ^ 2) * ‖w k‖)) := by
        rw [← hsum_w_k]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hσ.le))
      _ = A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ := by
        dsimp only [A]; rw [div_eq_mul_inv]; ring
  have hxkU : x k ∈ U := hxU k (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hh_nn : ∀ j ∈ Finset.Icc (k - m) k, 0 ≤ h (θ j) := fun j hj ↦ by
    rw [hh j hj]
    exact add_nonneg (hθ_nonneg j hj) (mul_nonneg hC_pos.le (Real.sqrt_nonneg _))
  have hE0 : ‖G xBar - G (x k) - fderiv ℝ G (x k) (xBar - x k)‖ ≤
      C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ * (‖w k‖ * h (θ k)) := by
    have htaylor := norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff hC₁ hLipDG_op hxkU hxBarU
    have hxBar_dist : ‖xBar - x k‖ ≤ A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ := by
      have hsub : xBar - x k = -∑ l : Fin (min k m), γ k l • forwardDiffWindow x k l := by
        dsimp only [xBar]; abel
      rw [hsub, norm_neg]
      exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
        rw [norm_smul, Real.norm_eq_abs])).trans hsum_x_k
    have hhk_ge : A * Real.sqrt (1 - θ k ^ 2) ≤ h (θ k) := by
      rw [hh k hk_mem]
      nlinarith [hθ_nonneg k hk_mem, Real.sqrt_nonneg (1 - θ k ^ 2), hA_le_C]
    have hsq_bound : ‖xBar - x k‖ ^ 2 ≤
        (A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) * (h (θ k) * ‖w k‖) := by
      rw [sq]
      exact mul_le_mul hxBar_dist
        (hxBar_dist.trans (mul_le_mul_of_nonneg_right hhk_ge (norm_nonneg _)))
        (norm_nonneg _) (by positivity)
    calc
      ‖G xBar - G (x k) - fderiv ℝ G (x k) (xBar - x k)‖ ≤ C₁ / 2 * ‖xBar - x k‖ ^ 2 := htaylor
      _ ≤ C₁ / 2 * ((A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) * (h (θ k) * ‖w k‖)) :=
        mul_le_mul_of_nonneg_left hsq_bound (by positivity)
      _ ≤ C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ * (‖w k‖ * h (θ k)) := by
        have hhk_nonneg := hh_nn k hk_mem
        have hAC : A * (C₁ * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ * (‖w k‖ * h (θ k))) ≤
            C * (C₁ * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ * (‖w k‖ * h (θ k))) :=
          mul_le_mul_of_nonneg_right hA_le_C (by positivity)
        linarith
  have hstep_j : ∀ j ∈ Finset.Icc (k - m) k,
      3 * ‖x (j + 1) - x j‖ ≤ B * h (θ j) * ‖w j‖ := by
    intro j hj
    have hj_bounds := Finset.mem_Icc.mp hj
    have hsb := step_diff_bound_of_minimizer (γ j) (hmin j hj) (hθ_eq j hj) (hstep j hj)
      hσ hc_s (hsin j hj) fun l ↦ by
        refine hassump2 (j - min j m + l.1) (Finset.mem_Ico.mpr ⟨?_, ?_⟩)
        · have : min j m ≤ m := min_le_right j m; omega
        · have : l.1 < min j m := l.2; omega
    have hhj_ge : 3 * (θ j + A * Real.sqrt (1 - θ j ^ 2)) ≤ B * h (θ j) := by
      rw [hh j hj]
      have hθ0 : 0 ≤ θ j := hθ_nonneg j hj
      have hsq_nn : 0 ≤ Real.sqrt (1 - θ j ^ 2) := Real.sqrt_nonneg _
      have hB_pos : 0 < B := by linarith
      have h3AC : 3 * A ≤ B * C := by
        dsimp only [C]
        nlinarith [hB_ge_three, hA_pos]
      nlinarith
    calc
      3 * ‖x (j + 1) - x j‖ ≤ 3 * ((θ j + A * Real.sqrt (1 - θ j ^ 2)) * ‖w j‖) :=
        mul_le_mul_of_nonneg_left hsb zero_le_three
      _ = (3 * (θ j + A * Real.sqrt (1 - θ j ^ 2))) * ‖w j‖ := by ring
      _ ≤ (B * h (θ j)) * ‖w j‖ := mul_le_mul_of_nonneg_right hhj_ge (norm_nonneg _)
  have hsum_Ei : ‖∑ l : Fin (min k m),
      γ k l •
        ((G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1)) -
            fderiv ℝ G (x (k - min k m + l.1)) (forwardDiffWindow x k l)) +
          (fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k)) (forwardDiffWindow x k l))‖ ≤
      C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ *
        (2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
          (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
    have hEi : ∀ l : Fin (min k m),
        ‖(G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1)) -
            fderiv ℝ G (x (k - min k m + l.1)) (forwardDiffWindow x k l)) +
          (fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k)) (forwardDiffWindow x k l)‖ ≤
        C₁ / 2 * ‖forwardDiffWindow x k l‖ *
          (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
            2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖) := by
      intro l
      have hl_lt : l.1 < min k m := l.2
      have hsU : x (k - min k m + l.1) ∈ U :=
        hxU _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have heU : x (k - min k m + l.1 + 1) ∈ U :=
        hxU _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ht1 := norm_sub_fderiv_le_of_norm_fderiv_sub_le hU hDiff hC₁ hLipDG_op hsU heU
      have ht2 : ‖(fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k))
            (forwardDiffWindow x k l)‖ ≤
          C₁ * ‖x (k - min k m + l.1) - x k‖ * ‖forwardDiffWindow x k l‖ :=
        hLipDG _ hsU _ hxkU _
      have hdist_xk : ‖x (k - min k m + l.1) - x k‖ ≤
          ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
            ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖ := by
        rw [norm_sub_rev]
        have hsum_all := norm_sub_le_sum_diffs x (a := k - min k m + l.1) (b := k) (by omega)
        have hsplit_ico : ∑ r ∈ Finset.Ico (k - min k m + l.1) k, ‖x (r + 1) - x r‖ =
            ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
              ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖ := by
          rw [← Finset.sum_Ico_consecutive (fun r ↦ ‖x (r + 1) - x r‖)
            (by omega : k - min k m + l.1 ≤ k - min k m + l.1 + 1) (by omega),
            Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add]
        rwa [hsplit_ico] at hsum_all
      calc
        ‖(G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1)) -
            fderiv ℝ G (x (k - min k m + l.1)) (forwardDiffWindow x k l)) +
          (fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k)) (forwardDiffWindow x k l)‖ ≤
          C₁ / 2 * ‖forwardDiffWindow x k l‖ ^ 2 +
            C₁ * ‖x (k - min k m + l.1) - x k‖ * ‖forwardDiffWindow x k l‖ :=
          (norm_add_le _ _).trans (add_le_add ht1 ht2)
        _ ≤ C₁ / 2 * ‖forwardDiffWindow x k l‖ ^ 2 +
            C₁ * (‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
              ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖) *
              ‖forwardDiffWindow x k l‖ := by
          gcongr
        _ = C₁ / 2 * ‖forwardDiffWindow x k l‖ *
              (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
                2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖) := by
          dsimp only [forwardDiffWindow]; ring
    have h1 : ‖∑ l : Fin (min k m),
        γ k l •
          ((G (x (k - min k m + l.1 + 1)) - G (x (k - min k m + l.1)) -
              fderiv ℝ G (x (k - min k m + l.1)) (forwardDiffWindow x k l)) +
            (fderiv ℝ G (x (k - min k m + l.1)) - fderiv ℝ G (x k)) (forwardDiffWindow x k l))‖ ≤
        ∑ l : Fin (min k m),
          (|γ k l| * ‖forwardDiffWindow x k l‖) *
            (C₁ / 2 * (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
              2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |γ k l| * ‖_‖ ≤ |γ k l| * (C₁ / 2 * ‖forwardDiffWindow x k l‖ * _) :=
          mul_le_mul_of_nonneg_left (hEi l) (abs_nonneg _)
        _ = (|γ k l| * ‖forwardDiffWindow x k l‖) * (C₁ / 2 * _) := by ring
    have h2 : ∑ l : Fin (min k m),
        (|γ k l| * ‖forwardDiffWindow x k l‖) *
          (C₁ / 2 * (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
            2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖)) ≤
        (A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) *
          (C₁ / 2 * ∑ l : Fin (min k m),
            (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
              2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖)) := by
      have hfactor_le : ∀ l : Fin (min k m),
          |γ k l| * ‖forwardDiffWindow x k l‖ ≤ A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖ := fun l ↦
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg (γ k j))
          (norm_nonneg (forwardDiffWindow x k j))) (Finset.mem_univ l)).trans hsum_x_k
      calc
        ∑ l : Fin (min k m), (|γ k l| * ‖forwardDiffWindow x k l‖) * (C₁ / 2 * _) ≤
            ∑ l : Fin (min k m), (A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) * (C₁ / 2 * _) :=
          Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (hfactor_le l) (by positivity)
        _ = (A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) *
              (C₁ / 2 * ∑ l : Fin (min k m), _) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h3 : ∑ l : Fin (min k m),
        (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
          2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖) ≤
        (B * M_m) *
          (2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
            (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
      have hd_cast : ∑ l : Fin (min k m),
          (3 * ‖x (k - min k m + l.1 + 1) - x (k - min k m + l.1)‖ +
            2 * ∑ r ∈ Finset.Ico (k - min k m + l.1 + 1) k, ‖x (r + 1) - x r‖) =
          ∑ l : Fin m,
            (3 * ‖x (k - m + l.1 + 1) - x (k - m + l.1)‖ +
              2 * ∑ r ∈ Finset.Ico (k - m + l.1 + 1) k, ‖x (r + 1) - x r‖) := by
        refine Finset.sum_equiv (finCongr hmk) (fun _ ↦ by simp) fun l _ ↦ ?_
        simp only [finCongr_apply, Fin.val_cast, hmk]
      rw [hd_cast]
      refine (double_sum_window_diffs_bound hk (fun r ↦ ‖x (r + 1) - x r‖)
        (fun _ ↦ norm_nonneg _)).trans ?_
      have hB_nn : 0 ≤ B := by linarith
      have hterm_n : ∀ n ∈ Finset.Icc (k - m + 1) (k - 1),
          ((m * (k - n) : ℕ) : ℝ) * (3 * ‖x (n + 1) - x n‖) ≤
            (B * M_m) * (((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n)) := fun n hn ↦ by
        have hn_mem : n ∈ Finset.Icc (k - m) k := by
          have := Finset.mem_Icc.mp hn
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hhn_nn := hh_nn n hn_mem
        calc
          ((m * (k - n) : ℕ) : ℝ) * (3 * ‖x (n + 1) - x n‖) =
              (m : ℝ) * (((k - n : ℕ) : ℝ) * (3 * ‖x (n + 1) - x n‖)) := by
            push_cast; ring
          _ ≤ M_m * (((k - n : ℕ) : ℝ) * (B * h (θ n) * ‖w n‖)) :=
            mul_le_mul hm_le_Mm
              (mul_le_mul_of_nonneg_left (hstep_j n hn_mem) (Nat.cast_nonneg _))
              (by positivity) (by linarith)
          _ = (B * M_m) * (((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n)) := by ring
      have hterm_km : (m : ℝ) * (3 * ‖x (k - m + 1) - x (k - m)‖) ≤
          (B * M_m) * ((m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
        have hkm_mem : k - m ∈ Finset.Icc (k - m) k :=
          Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le k m⟩
        have hhkm_nn := hh_nn (k - m) hkm_mem
        calc
          (m : ℝ) * (3 * ‖x (k - m + 1) - x (k - m)‖) ≤
              (m : ℝ) * (B * h (θ (k - m)) * ‖w (k - m)‖) :=
            mul_le_mul_of_nonneg_left (hstep_j (k - m) hkm_mem) (Nat.cast_nonneg _)
          _ ≤ (m : ℝ) * ((B * M_m) * h (θ (k - m)) * ‖w (k - m)‖) := by
            have hB_le : B ≤ B * M_m := le_mul_of_one_le_right hB_nn hMm_ge_one
            gcongr
          _ = (B * M_m) * ((m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by ring
      calc
        2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
              ((m * (k - n) : ℕ) : ℝ) * (3 * ‖x (n + 1) - x n‖) +
            (m : ℝ) * (3 * ‖x (k - m + 1) - x (k - m)‖) ≤
          2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
              (B * M_m) * (((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n)) +
            (B * M_m) * ((m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) :=
          add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_n) zero_le_two) hterm_km
        _ = (B * M_m) *
              (2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
                (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
          rw [← Finset.mul_sum]; ring
    have hB_nn : 0 ≤ B := by linarith
    have hMm_nn : 0 ≤ M_m := by linarith
    calc
      ‖∑ l : Fin (min k m), γ k l • _‖ ≤
          (A * Real.sqrt (1 - θ k ^ 2) * ‖w k‖) *
            (C₁ / 2 * ((B * M_m) * (2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1),
              ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
              (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))))) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)))
      _ = C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ *
            (2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
              (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
        dsimp only [C]; ring
  have hterm2 : ‖G xBar - xBar - wBar‖ ≤
      C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ *
        (‖w k‖ * h (θ k) +
          2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
          (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := by
    rw [hterm2_eq]
    exact (norm_add_le _ _).trans ((add_le_add hE0 hsum_Ei).trans_eq (by ring))
  calc
    ‖w (k + 1)‖ ≤ ‖G (x (k + 1)) - G xBar‖ + ‖G xBar - xBar - wBar‖ := by
      rw [hw_next_decomp]; exact norm_add_le _ _
    _ ≤ θ k * C₀ * ‖w k‖ +
          C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 * ‖w k‖ *
            (‖w k‖ * h (θ k) +
              2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
              (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m))) := add_le_add hterm1 hterm2
    _ = ‖w k‖ *
          (θ k * C₀ +
            C * C₁ * Real.sqrt (1 - θ k ^ 2) / 2 *
              (‖w k‖ * h (θ k) +
                2 * ∑ n ∈ Finset.Icc (k - m + 1) (k - 1), ((k - n : ℕ) : ℝ) * ‖w n‖ * h (θ n) +
                (m : ℝ) * ‖w (k - m)‖ * h (θ (k - m)))) := by ring

end PollockRebholzOneStepBound

section PollockRebholzDepthZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Depth-$0$ (pure Picard iteration, $m = 0$, $\theta_k = 1$) specialization of the
Pollock--Rebholz residual bound: when $x_{k+1} = G(x_k)$ with $x_k, x_{k+1} \in U$ on a convex
set $U \subseteq H$ where $\|D G(x) y\| \le C_0 \|y\|$, $\|r_{k+1}\| \le C_0 \|r_k\|$. -/
theorem pollockRebholz_residual_bound_depth_zero {G : H → H} {U : Set H} (hU : Convex ℝ U)
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ G z) {C₀ : ℝ}
    (hBoundDG : ∀ x ∈ U, ∀ y : H, ‖fderiv ℝ G x y‖ ≤ C₀ * ‖y‖)
    {x : ℕ → H} {k : ℕ} (hstep : x (k + 1) = G (x k))
    (hxk : x k ∈ U) (hxkp1 : x (k + 1) ∈ U) :
    ‖andersonResidual G (x (k + 1))‖ ≤ C₀ * ‖andersonResidual G (x k)‖ := by
  have hLipG : ∀ a ∈ U, ∀ b ∈ U, ‖G a - G b‖ ≤ C₀ * ‖a - b‖ := fun a ha b hb ↦ by
    let v : H := a - b
    let γ_seg : ℝ → H := fun t ↦ b + t • v
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ_seg t ∈ U := fun t ht ↦ by
      have hconv : γ_seg t = (1 - t) • b + t • a := by
        simp only [γ_seg, v, smul_sub, sub_smul, one_smul]; abel
      rw [hconv]
      exact hU hb ha (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ_seg v t := fun t ↦ by
      simpa [γ_seg] using ((hasDerivAt_id t).smul_const v).const_add b
    let φ : ℝ → H := fun t ↦ G (γ_seg t) - G b
    let φ' : ℝ → H := fun t ↦ fderiv ℝ G (γ_seg t) v
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
      ((hDiff (γ_seg t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).sub_const (G b)
    let Bnd : ℝ → ℝ := fun t ↦ C₀ * ‖v‖ * t
    let Bnd' : ℝ → ℝ := fun _ ↦ C₀ * ‖v‖
    have hBnd : ∀ t : ℝ, HasDerivAt Bnd (Bnd' t) t := fun t ↦ by
      simpa [Bnd, Bnd'] using (hasDerivAt_id t).const_mul (C₀ * ‖v‖)
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [φ, γ_seg, Bnd]) hBnd
      (fun t ht ↦ hBoundDG (γ_seg t) (hγ_mem t (Set.Ico_subset_Icc_self ht)) v)
      (Set.right_mem_Icc.mpr zero_le_one)
    simpa [φ, γ_seg, v, Bnd] using h1
  simp only [andersonResidual_apply]
  rw [hstep]
  exact hLipG (G (x k)) (hstep ▸ hxkp1) (x k) hxk

end PollockRebholzDepthZero
