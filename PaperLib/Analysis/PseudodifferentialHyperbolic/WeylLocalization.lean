module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylBumps

/-!
# Scale-`ρ₀` Weyl Sandwich Localization Estimates

This module proves
`PaperLib.Analysis.PseudodifferentialHyperbolic.exists_weylSandwich_sub_mul_sq_bounds`:
for a symbol `a ∈ C^{max (N + 2) d}` satisfying scale-`ρ₀` derivative bounds
`‖D^j a(z₀)‖ ≤ M_a ρ₀^(d - j)` for `j < d` and global bounds `‖D^j a‖ ≤ M_a` for
`d ≤ j ≤ max (N + 2) d` (with `0 < ρ_min ≤ ρ₀`), and a scale-`ρ₀` bump
`ψ(z) = φ(ρ₀⁻¹ (z - z₀))` supported in `B(z₀, c ρ₀)`, the Weyl sandwich remainder
`R(z) = (ψ #_W a #_W ψ)(z) - ψ(z)² a(z)` is `C^N` with:
- on-support bounds `‖D^k R(z)‖ ≤ C_on M_a B_φ² ρ₀^(max (d - 4) (-2))` for `‖z - z₀‖ ≤ 2c ρ₀`,
- off-support decay `‖D^k R(z)‖ ≤ C_off M_a B_φ² (1 + ‖z - z₀‖)^(-q)` for `‖z - z₀‖ ≥ 2c ρ₀`,
under standard Lean axioms.

## References

* L. Hörmander, *The Weyl calculus of pseudo-differential operators*, Comm. Pure Appl. Math. 32
  (1979), no. 3, 359–443, DOI:10.1002/cpa.3160320304.
* C. Fefferman and D. H. Phong, *On positivity of pseudo-differential operators*, Proc. Natl. Acad.
  Sci. U.S.A. 75 (1978), no. 10, 4673–4674, DOI:10.1073/pnas.75.10.4673.
-/

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace PaperLib.Analysis.PseudodifferentialHyperbolic

open TauCeti TauCeti.Symbol

section WeylSandwichBounds

/-- For a jointly `C^N` function `G : E₁ × E₂ → F`, the map `(x, y) ↦ ‖D_y^r G(x, y)‖` is
continuous for all `r ≤ N`. Stated over abstract normed spaces to avoid unfolding `CoordinateSpace`
instances during `iteratedFDeriv_comp_right`. -/
private lemma continuous_norm_iteratedFDeriv_snd
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N r : ℕ} {G : E₁ × E₂ → F} (hG : ContDiff ℝ N G) (hr : r ≤ N) :
    Continuous fun p : E₁ × E₂ ↦ ‖iteratedFDeriv ℝ r (fun y ↦ G (p.1, y)) p.2‖ := by
  let inr := ContinuousLinearMap.inr ℝ E₁ E₂
  have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ r (fun y ↦ G (p.1, y)) p.2) =
      fun p ↦ (iteratedFDeriv ℝ r G p).compContinuousLinearMap (fun _ ↦ inr) := by
    funext ⟨x, y⟩; dsimp only
    let T : E₁ × E₂ → E₁ × E₂ := fun u ↦ u + (x, (0 : E₂))
    have hT : ContDiff ℝ N (G ∘ T) := hG.comp (contDiff_id.add contDiff_const)
    rw [show (fun y' ↦ G (x, y')) = (G ∘ T) ∘ inr from funext fun _ ↦ by simp [T, inr],
      inr.iteratedFDeriv_comp_right hT y (by exact_mod_cast hr)]
    rw [show G ∘ T = fun u ↦ G (u + (x, (0 : E₂))) from rfl, iteratedFDeriv_comp_add_right]
    simp [inr]
  rw [show (fun p : E₁ × E₂ ↦ ‖iteratedFDeriv ℝ r (fun y ↦ G (p.1, y)) p.2‖) =
      fun p ↦ ‖(iteratedFDeriv ℝ r G p).compContinuousLinearMap (fun _ ↦ inr)‖ from
    congrArg (fun f p ↦ ‖f p‖) heq]
  exact ((ContinuousMultilinearMap.compContinuousLinearMapL
    (fun _ : Fin r ↦ inr)).continuous.comp
      (hG.continuous_iteratedFDeriv (by exact_mod_cast hr))).norm

/-- Fixing the first variable of a jointly `C^m` function yields a `C^m` function of the second
variable. Stated polymorphically to avoid unfolding `CoordinateSpace` during elaboration. -/
private lemma contDiff_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ m (fun p : E₁ × E₂ ↦ f p.1 p.2)) (x : E₁) :
    ContDiff ℝ m (f x) :=
  hf.comp (contDiff_prodMk_right x)

/-- Scale-`ρ₀` growth of derivatives `D^m a` (`m < d`) given bounds at `z₀` and global `D^d a`. -/
private lemma norm_iteratedFDeriv_le_of_base_and_top_of_order {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a : E → F} {z₀ : E} {ρ₀ M_a : ℝ} {d N : ℕ}
    (hρ : 0 ≤ ρ₀) (hM : 0 ≤ M_a)
    (ha : ContDiff ℝ ((max (N + 2) d : ℕ) : ℕ∞) a)
    (hbase : ∀ j < d, ‖iteratedFDeriv ℝ j a z₀‖ ≤ M_a * ρ₀ ^ (d - j))
    (htop : ∀ j, d ≤ j → j ≤ max (N + 2) d → ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M_a)
    {m : ℕ} (hm : m < d) (y : E) :
    ‖iteratedFDeriv ℝ m a y‖ ≤ ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
  let k : ℕ := d - m - 1
  have hkm : k + 1 = d - m := by omega
  have hcd_m : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ m a) := by
    refine ha.iteratedFDeriv_right ?_; norm_cast; omega
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv (n := k) (x := z₀) (y := y - z₀)
    (fun _ _ ↦ hcd_m.contDiffAt)
  rw [add_sub_cancel] at htay; rw [htay]
  have hsum_le : ‖∑ r ∈ Finset.range (k + 1),
      (Nat.factorial r : ℝ)⁻¹ • iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖ ≤
      (d : ℝ) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
    have hcard : ((Finset.range (k + 1)).card : ℝ) ≤ (d : ℝ) := by
      rw [Finset.card_range]; exact_mod_cast (by omega : k + 1 ≤ d)
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.range (k + 1),
            ‖(Nat.factorial r : ℝ)⁻¹ •
              iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖
        ≤ ∑ _r ∈ Finset.range (k + 1), M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_; rw [Finset.mem_range] at hr
          have hfac : (Nat.factorial r : ℝ)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos r)
          have hop := (iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀).le_opNorm (fun _ ↦ y - z₀)
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            norm_iteratedFDeriv_iteratedFDeriv] at hop
          have hρ_le : ρ₀ ≤ ρ₀ + ‖y - z₀‖ := le_add_of_nonneg_right (norm_nonneg _)
          have hy_le : ‖y - z₀‖ ≤ ρ₀ + ‖y - z₀‖ := le_add_of_nonneg_left hρ
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          calc (Nat.factorial r : ℝ)⁻¹ *
                  ‖iteratedFDeriv ℝ r (iteratedFDeriv ℝ m a) z₀ (fun _ ↦ y - z₀)‖
              ≤ 1 * (‖iteratedFDeriv ℝ (r + m) a z₀‖ * ‖y - z₀‖ ^ r) :=
                mul_le_mul hfac hop (norm_nonneg _) zero_le_one
            _ ≤ M_a * ρ₀ ^ (d - (r + m)) * ‖y - z₀‖ ^ r := by
                rw [one_mul]; gcongr; exact hbase (r + m) (by omega)
            _ ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (d - (r + m)) * (ρ₀ + ‖y - z₀‖) ^ r := by gcongr
            _ = M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
                rw [mul_assoc, ← pow_add, show d - (r + m) + r = d - m by omega]
      _ = ((Finset.range (k + 1)).card : ℝ) * (M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hrem_le : ‖(Nat.factorial k : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1, (1 - t) ^ k •
      iteratedFDeriv ℝ (k + 1) (iteratedFDeriv ℝ m a) (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ ≤
      M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hfac1 : (Nat.factorial k : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)
    have hpow : ‖y - z₀‖ ^ (k + 1) = ‖y - z₀‖ ^ (d - m) := congrArg (‖y - z₀‖ ^ ·) hkm
    have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ k • iteratedFDeriv ℝ (k + 1)
        (iteratedFDeriv ℝ m a) (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖ ≤
        M_a * ‖y - z₀‖ ^ (d - m) := by
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
        ((intervalIntegral.integral_mono_on (g := fun _ ↦ M_a * ‖y - z₀‖ ^ (d - m)) zero_le_one ?_
          intervalIntegrable_const fun t ht ↦ ?_).trans_eq (by simp))
      · have hc : Continuous fun t : ℝ ↦ iteratedFDeriv ℝ (k + 1) (iteratedFDeriv ℝ m a)
            (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀) :=
          continuous_eval.comp (((hcd_m.continuous_iteratedFDeriv le_rfl).comp
            (by fun_prop)).prodMk continuous_const)
        exact (((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).smul hc).norm)
          |>.intervalIntegrable 0 1
      · rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
        have h1t : (1 - t) ^ k ≤ 1 := pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
        have hop := (iteratedFDeriv ℝ (k + 1) (iteratedFDeriv ℝ m a)
          (z₀ + t • (y - z₀))).le_opNorm (fun _ ↦ y - z₀)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          norm_iteratedFDeriv_iteratedFDeriv, hpow] at hop
        rw [show k + 1 + m = d by omega] at hop
        exact (mul_le_mul h1t (hop.trans (mul_le_mul_of_nonneg_right
          (htop d le_rfl (le_max_right _ _) _) (by positivity)))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc (Nat.factorial k : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ k • iteratedFDeriv ℝ (k + 1)
            (iteratedFDeriv ℝ m a) (z₀ + t • (y - z₀)) (fun _ ↦ y - z₀)‖
        ≤ 1 * (M_a * ‖y - z₀‖ ^ (d - m)) := mul_le_mul hfac1 hint_le (norm_nonneg _) zero_le_one
      _ ≤ M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by rw [one_mul]; gcongr; linarith
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ (d : ℝ) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) + M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) :=
        add_le_add hsum_le hrem_le
    _ = ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) := by ring

/-- General-order binomial-sum domination used for local ball domination and integrability of the
on-support Weyl sandwich remainder. -/
private theorem sum_choose_taylor_bracket_le_of_order {d k N : ℕ} (hk : k ≤ N) {x y A : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (d₀ d₁ d₂ : ℕ → ℝ)
    (hd₀ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₀ i ∧ d₀ i ≤ A * ((1 + x) ^ d * (1 + y) ^ d))
    (hd₁ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₁ i ∧ d₁ i ≤ A * ((1 + x) ^ d * (1 + y) ^ d))
    (hd₂ : ∀ i ∈ Finset.range (k + 1), 0 ≤ d₂ i ∧ d₂ i ≤ A * ((1 + x) ^ d * (1 + y) ^ d)) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
        ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i) ≤
      (2 : ℝ) ^ N * (2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
        ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2)) := by
  have hS : x + y ≤ (1 + x) * (1 + y) := by nlinarith
  have hP : x * y ≤ (1 + x) * (1 + y) := by nlinarith
  have hπxy : π * x * y ≤ π * ((1 + x) * (1 + y)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP Real.pi_pos.le
  have h1xy : (1 : ℝ) ≤ (1 + x) * (1 + y) := by nlinarith
  have hd2 : ((1 + x) * (1 + y)) ^ 2 * ((1 + x) ^ d * (1 + y) ^ d) =
      (1 + x) ^ (d + 2) * (1 + y) ^ (d + 2) := by
    rw [mul_pow, show d + 2 = 2 + d by omega, pow_add, pow_add]; ring
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
        ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i) ≤
      (k.choose i : ℝ) * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
        ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2))) := fun i hi ↦ by
    rw [Finset.mem_range] at hi; have hiN : i ≤ N := by omega
    have h2pi : (2 * π * (x + y)) ^ i ≤ (2 * π + 1) ^ N * ((1 + x) ^ N * (1 + y) ^ N) := by
      rw [mul_pow (2 * π), ← mul_pow (1 + x)]
      exact mul_le_mul
        ((pow_le_pow_left₀ (by positivity) (by linarith) i).trans
          (pow_le_pow_right₀ (by linarith [Real.pi_pos]) hiN))
        ((pow_le_pow_left₀ (by positivity) hS i).trans (pow_le_pow_right₀ h1xy hiN))
        (by positivity) (by positivity)
    have h0nn := (hd₀ i (Finset.mem_range.2 hi)).1
    have h0le := (hd₀ i (Finset.mem_range.2 hi)).2
    have h1nn := (hd₁ i (Finset.mem_range.2 hi)).1
    have h1le := (hd₁ i (Finset.mem_range.2 hi)).2
    have h2nn := (hd₂ i (Finset.mem_range.2 hi)).1
    have h2le := (hd₂ i (Finset.mem_range.2 hi)).2
    have h0 : (π * x * y) ^ 2 * d₀ i ≤ π ^ 2 * A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by
      calc (π * x * y) ^ 2 * d₀ i
          ≤ (π * ((1 + x) * (1 + y))) ^ 2 * (A * ((1 + x) ^ d * (1 + y) ^ d)) := by gcongr
        _ = π ^ 2 * A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by
            rw [← hd2, mul_pow]; ring
    have h1 : 2 * (π * x * y) * (x + y) * d₁ i ≤
        2 * π * A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by
      calc 2 * (π * x * y) * (x + y) * d₁ i
          ≤ 2 * (π * ((1 + x) * (1 + y))) * ((1 + x) * (1 + y)) *
              (A * ((1 + x) ^ d * (1 + y) ^ d)) := by gcongr
        _ = 2 * π * A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by rw [← hd2]; ring
    have h2 : (x + y) ^ 2 * d₂ i ≤ A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by
      calc (x + y) ^ 2 * d₂ i
          ≤ ((1 + x) * (1 + y)) ^ 2 * (A * ((1 + x) ^ d * (1 + y) ^ d)) := by gcongr
        _ = A * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by rw [← hd2]; ring
    have hbr : (π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i ≤
        A * (π ^ 2 + 2 * π + 1) * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2)) := by linarith
    have hbr_nn : 0 ≤ (π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i +
        (x + y) ^ 2 * d₂ i := by positivity
    calc (k.choose i : ℝ) * (2 * π * (x + y)) ^ i *
            ((π * x * y) ^ 2 * d₀ i + 2 * (π * x * y) * (x + y) * d₁ i + (x + y) ^ 2 * d₂ i)
        ≤ (k.choose i : ℝ) * ((2 * π + 1) ^ N * ((1 + x) ^ N * (1 + y) ^ N)) *
            (A * (π ^ 2 + 2 * π + 1) * ((1 + x) ^ (d + 2) * (1 + y) ^ (d + 2))) := by gcongr
      _ = (k.choose i : ℝ) * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
            ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2))) := by
          rw [show N + d + 2 = N + (d + 2) by omega, pow_add, pow_add]; ring
  calc ∑ i ∈ Finset.range (k + 1), _
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ((2 * π + 1) ^ N * A *
          (π ^ 2 + 2 * π + 1) * ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2))) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ k * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
          ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2))) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
    _ ≤ (2 : ℝ) ^ N * ((2 * π + 1) ^ N * A * (π ^ 2 + 2 * π + 1) *
          ((1 + x) ^ (N + d + 2) * (1 + y) ^ (N + d + 2))) := by gcongr; exact one_le_two
    _ = _ := by ring

/-- Joint `C^N` map `E₁ × E₂ → F` vanishing for `R < ‖x‖` yields `C^N` regularity and
differentiation under the integral sign on `ball y₀ 1`. -/
private lemma contDiffOn_integral_ball_of_joint_compact_supp {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [ProperSpace E₁]
    [MeasureSpace E₁] [OpensMeasurableSpace E₁] [IsFiniteMeasureOnCompacts (volume : Measure E₁)]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [ProperSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : ℕ} {R : ℝ} {G : E₁ → E₂ → F}
    (hG : ContDiff ℝ N (fun q : E₁ × E₂ ↦ G q.1 q.2))
    (hsupp : ∀ x, R < ‖x‖ → ∀ y, G x y = 0) (y₀ : E₂) :
    ContDiffOn ℝ N (fun y ↦ ∫ x, G x y) (ball y₀ 1) ∧
    ∀ k ≤ N, ∀ y ∈ ball y₀ 1,
      iteratedFDeriv ℝ k (fun w ↦ ∫ x, G x w) y = ∫ x, iteratedFDeriv ℝ k (G x) y := by
  have hbd : ∀ r ≤ N, ∃ B_r : ℝ, 0 ≤ B_r ∧
      ∀ x ∈ closedBall (0 : E₁) R, ∀ y ∈ closedBall y₀ 1,
        ‖iteratedFDeriv ℝ r (G x) y‖ ≤ B_r := fun r hr ↦ by
    obtain ⟨B_r, hB_r⟩ := ((isCompact_closedBall (0 : E₁) R).prod
      (isCompact_closedBall y₀ 1)).exists_bound_of_continuousOn
      (continuous_norm_iteratedFDeriv_snd hG hr).continuousOn
    refine ⟨max B_r 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
    have hxy := hB_r (x, y) ⟨hx, hy⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hxy; exact hxy.trans (le_max_left _ _)
  choose B hB0 hB using hbd
  let bnd : ℕ → E₁ → ℝ := fun r x ↦
    (closedBall (0 : E₁) R).indicator (fun _ ↦ if h : r ≤ N then B r h else 0) x
  have hdom : ∀ r ≤ N, ∀ᵐ x ∂volume, ∀ y ∈ ball y₀ 1,
      ‖iteratedFDeriv ℝ r (G x) y‖ ≤ bnd r x := fun r hr ↦ .of_forall fun x y hy ↦ by
    by_cases hx : x ∈ closedBall (0 : E₁) R
    · rw [show bnd r x = B r hr by simp [bnd, Set.indicator_of_mem hx, hr]]
      exact hB r hr x hx y (ball_subset_closedBall hy)
    · have h0 : G x = 0 := funext fun w ↦ hsupp x (by simpa [mem_closedBall_zero_iff] using hx) w
      rw [show bnd r x = 0 by simp [bnd, Set.indicator_of_notMem hx], h0]; simp
  have hint : ∀ r ≤ N, Integrable (bnd r) volume := fun _ _ ↦
    (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
      measurableSet_closedBall
  have hmeas : ∀ r ≤ N, ∀ y ∈ ball y₀ 1,
      AEStronglyMeasurable (fun x ↦ iteratedFDeriv ℝ r (G x) y) volume := fun r hr y _ ↦
    (continuous_iteratedFDeriv_param hG hr y).aestronglyMeasurable
  exact ⟨contDiffOn_integral_ball (bound := bnd) (.of_forall (contDiff_snd_of_joint hG))
      hmeas hint hdom,
    fun k hk y hy ↦ iteratedFDeriv_integral_ball (bound := bnd)
      (.of_forall (contDiff_snd_of_joint hG)) hmeas hint hdom hk hy⟩

/-- Joint `C^N` regularity of the oscillatory kernel `(P, w) ↦ 𝓕(H P)(2 ρ₀ J (ρ₀ P - (w - z₀)))`
appearing in the position-space representation of the rescaled Weyl sandwich. -/
private theorem contDiff_offSupportKernel {n : ℕ} {c : ℝ} (_hc : 0 < c) (N : ℕ)
    (z₀ : CoordinateSpace (n + n)) (ρ₀ : ℝ)
    {φ : 𝓢(CoordinateSpace (n + n), ℂ)}
    (hH_supp : ∀ P Q : CoordinateSpace (n + n),
      (c < ‖P‖ ∨ 2 * c < ‖Q‖) →
        φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q) = 0) :
    ContDiff ℝ N (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ∫ Q : CoordinateSpace (n + n),
        (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • q.1 - (q.2 - z₀))⟫) : ℂ) *
          (φ (q.1 + (1 / 2 : ℝ) • Q) * φ (q.1 - (1 / 2 : ℝ) • Q))) := by
  rw [contDiff_iff_contDiffAt]
  intro q₀
  let g : CoordinateSpace (n + n) →
      (CoordinateSpace (n + n) × CoordinateSpace (n + n)) → ℂ := fun Q q ↦
    (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • q.1 - (q.2 - z₀))⟫) : ℂ) *
      (φ (q.1 + (1 / 2 : ℝ) • Q) * φ (q.1 - (1 / 2 : ℝ) • Q))
  have hg_joint : ContDiff ℝ ∞
      (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
        g p.1 p.2) := by
    have hph : ContDiff ℝ ∞
        (fun p : CoordinateSpace (n + n) × (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
          (𝐞 (-⟪p.1, (2 * ρ₀) • sympJ n (ρ₀ • p.2.1 - (p.2.2 - z₀))⟫) : ℂ)) := by
      rw [show (fun p : CoordinateSpace (n + n) ×
            (CoordinateSpace (n + n) × CoordinateSpace (n + n)) ↦
            (𝐞 (-⟪p.1, (2 * ρ₀) • sympJ n (ρ₀ • p.2.1 - (p.2.2 - z₀))⟫) : ℂ)) =
          fun p ↦ Complex.exp (((2 * π : ℂ) * Complex.I) *
            ((-⟪p.1, (2 * ρ₀) • sympJ n (ρ₀ • p.2.1 - (p.2.2 - z₀))⟫ : ℝ) : ℂ)) from
        funext fun p ↦ by rw [Real.fourierChar_apply]; congr 1; push_cast; ring]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_fst.inner ℝ (((sympJ n).toContinuousLinearMap.contDiff.comp
          ((contDiff_snd.fst.const_smul ρ₀).sub
            (contDiff_snd.snd.sub contDiff_const))).const_smul (2 * ρ₀))).neg))).cexp
    exact hph.mul
      ((φ.smooth'.comp (contDiff_snd.fst.add (contDiff_fst.const_smul (1 / 2 : ℝ)))).mul
        (φ.smooth'.comp (contDiff_snd.fst.sub (contDiff_fst.const_smul (1 / 2 : ℝ)))))
  exact (contDiffOn_integral_ball_of_joint_compact_supp (R := 2 * c)
    (hg_joint.of_le (mod_cast le_top))
    (fun Q hQ q ↦ by dsimp only [g]; rw [hH_supp q.1 Q (Or.inr hQ), mul_zero]) q₀).1.contDiffAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))

/-- Pointwise off-support derivative bound for `V P w = a(2z₀ + 2ρ₀ P - w) * K_pos P w`
used in `weylSandwich_off_support_deriv_bound`. -/
private theorem weylSandwich_off_support_pt_bound {n : ℕ} {c : ℝ} (hc : 0 < c) (d N M_off : ℕ)
    (hMoff_lo : 4 * n + N ≤ M_off)
    {K_off : ℕ} {C_off_max : ℝ} (hCoff0 : 0 ≤ C_off_max)
    (hCoff : ∀ j ≤ N, ∀ (g : 𝓢(CoordinateSpace (n + n), ℂ)) (Bg : ℝ),
      0 ≤ Bg → (∀ q, 2 * c < ‖q‖ → g q = 0) →
      (∀ r ≤ K_off, ∀ q, ‖iteratedFDeriv ℝ r g q‖ ≤ Bg) →
      ∀ ξ : CoordinateSpace (n + n),
        (1 + ‖ξ‖) ^ M_off *
          ‖iteratedFDeriv ℝ j (𝓕 g : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ ≤ C_off_max * Bg)
    {a : CoordinateSpace (n + n) → ℂ} {z₀ : CoordinateSpace (n + n)}
    {ρ_min ρ₀ M_a B_φ : ℝ} (hρ_min : 0 < ρ_min) (hρ : ρ_min ≤ ρ₀)
    (hM : 0 ≤ M_a) (_hB : 0 ≤ B_φ)
    (ha : ContDiff ℝ ((max (N + 2) d : ℕ) : ℕ∞) a)
    (ha_m : ∀ m ≤ N, ∀ y,
      ‖iteratedFDeriv ℝ m a y‖ ≤
        if m < d then ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) else M_a)
    {P : CoordinateSpace (n + n)} (hP_le : ‖P‖ ≤ c)
    (HP : 𝓢(CoordinateSpace (n + n), ℂ))
    (hHP_supp : ∀ Q, 2 * c < ‖Q‖ → HP Q = 0)
    (hHP_deriv : ∀ r ≤ K_off, ∀ Q, ‖iteratedFDeriv ℝ r HP Q‖ ≤ (2 : ℝ) ^ K_off * B_φ ^ 2)
    {k : ℕ} (hk : k ≤ N) {z : CoordinateSpace (n + n)} (hz : 2 * c * ρ₀ ≤ ‖z - z₀‖) :
    ‖iteratedFDeriv ℝ k (fun w ↦ a ((2 : ℝ) • z₀ + (2 * ρ₀) • P - w) *
      (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) ((2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀)))) z‖ ≤
      ((2 : ℝ) ^ N * (2 : ℝ) ^ N *
        (((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N +
          (2 * c * ρ_min)⁻¹ ^ d) *
        (2 : ℝ) ^ K_off * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n)) *
      M_a * B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) * ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) := by
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ
  have hz_lb : 2 * c * ρ_min ≤ ‖z - z₀‖ :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans hz
  have hz_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le (by positivity) hz_lb
  have hz_inv_le : ‖z - z₀‖⁻¹ ≤ (2 * c * ρ_min)⁻¹ := inv_anti₀ (by positivity) hz_lb
  have hρ_le_z : ρ₀ ≤ (2 * c)⁻¹ * ‖z - z₀‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 2 * c)]; linarith
  have h1_le_z_scaled : (1 : ℝ) ≤ (2 * c * ρ_min)⁻¹ * ‖z - z₀‖ := by
    rw [inv_mul_eq_div, one_le_div (by positivity)]; exact hz_lb
  let fA : CoordinateSpace (n + n) → ℂ := fun w ↦ a ((2 : ℝ) • z₀ + (2 * ρ₀) • P - w)
  let fK : CoordinateSpace (n + n) → ℂ := fun w ↦
    (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) ((2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀)))
  have hfA_cd : ContDiff ℝ N fA :=
    (ha.of_le (by norm_cast; omega)).comp (contDiff_const.sub contDiff_id)
  have hfK_cd : ContDiff ℝ N fK :=
    ((𝓕 HP).smooth'.comp (((sympJ n).toContinuousLinearMap.contDiff.comp
      (contDiff_const.sub (contDiff_id.sub contDiff_const))).const_smul (2 * ρ₀))).of_le
      (mod_cast le_top)
  let C_A : ℝ := ((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N +
    (2 * c * ρ_min)⁻¹ ^ d
  have hA_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i fA z‖ ≤ C_A * M_a * ‖z - z₀‖ ^ d := fun i hi ↦ by
    let gA : CoordinateSpace (n + n) → ℂ := fun y ↦ a (((2 : ℝ) • z₀ + (2 * ρ₀) • P) + y)
    have hgA_cd : ContDiff ℝ i gA :=
      (ha.of_le (by norm_cast; omega)).comp (contDiff_const.add contDiff_id)
    rw [show fA = fun w ↦ gA ((-1 : ℝ) • w) from funext fun w ↦ by simp [fA, gA, sub_eq_add_neg],
      iteratedFDeriv_comp_const_smul (f := gA) (-1 : ℝ) hgA_cd, norm_smul, Real.norm_eq_abs,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, iteratedFDeriv_comp_add_left]
    set y := (2 : ℝ) • z₀ + (2 * ρ₀) • P + (-1 : ℝ) • z
    have hy_norm : ‖y - z₀‖ ≤ 2 * ‖z - z₀‖ := by
      rw [show y - z₀ = (2 * ρ₀) • P - (z - z₀) by dsimp only [y]; module]
      calc ‖(2 * ρ₀) • P - (z - z₀)‖ ≤ ‖(2 * ρ₀) • P‖ + ‖z - z₀‖ := norm_sub_le _ _
        _ = 2 * ρ₀ * ‖P‖ + ‖z - z₀‖ := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ 2 * ρ₀ * c + ‖z - z₀‖ := by gcongr
        _ ≤ 2 * ‖z - z₀‖ := by linarith
    have h := ha_m i (by omega) y
    split_ifs at h with hi_d
    · have hsum : ρ₀ + ‖y - z₀‖ ≤ ((2 * c)⁻¹ + 2) * ‖z - z₀‖ := by linarith
      have hcoeff_le : ((2 * c)⁻¹ + 2) ^ (d - i) ≤ ((2 * c)⁻¹ + 2) ^ d :=
        pow_le_pow_right₀ (by linarith [inv_pos.2 (by positivity : 0 < 2 * c)]) (by omega)
      have hz_pow : ‖z - z₀‖ ^ (d - i) = ‖z - z₀‖ ^ d * ‖z - z₀‖⁻¹ ^ i := by
        calc ‖z - z₀‖ ^ (d - i)
            = ‖z - z₀‖ ^ (d - i) * (‖z - z₀‖ * ‖z - z₀‖⁻¹) ^ i := by
              rw [mul_inv_cancel₀ hz_pos.ne', one_pow, mul_one]
          _ = (‖z - z₀‖ ^ (d - i) * ‖z - z₀‖ ^ i) * ‖z - z₀‖⁻¹ ^ i := by rw [mul_pow]; ring
          _ = ‖z - z₀‖ ^ d * ‖z - z₀‖⁻¹ ^ i := by rw [← pow_add, Nat.sub_add_cancel hi_d.le]
      have hz_inv_i : ‖z - z₀‖⁻¹ ^ i ≤ (max 1 (2 * c * ρ_min)⁻¹) ^ N :=
        (pow_le_pow_left₀ (by positivity) (hz_inv_le.trans (le_max_right _ _)) i).trans
          (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      calc ‖iteratedFDeriv ℝ i a y‖
          ≤ ((d : ℝ) + 1) * M_a * (((2 * c)⁻¹ + 2) * ‖z - z₀‖) ^ (d - i) :=
            h.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hsum (d - i)) (by positivity))
        _ = ((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ (d - i) * M_a * ‖z - z₀‖ ^ (d - i) := by
            rw [mul_pow]; ring
        _ ≤ ((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * M_a *
              (‖z - z₀‖ ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N) := by rw [hz_pow]; gcongr
        _ ≤ C_A * M_a * ‖z - z₀‖ ^ d := by
            have : 0 ≤ (2 * c * ρ_min)⁻¹ ^ d * M_a * ‖z - z₀‖ ^ d := by positivity
            dsimp only [C_A]; linarith
    · have h1d : (1 : ℝ) ≤ (2 * c * ρ_min)⁻¹ ^ d * ‖z - z₀‖ ^ d := by
        rw [← mul_pow]; exact one_le_pow₀ h1_le_z_scaled
      calc ‖iteratedFDeriv ℝ i a y‖ ≤ M_a := h
        _ ≤ (2 * c * ρ_min)⁻¹ ^ d * M_a * ‖z - z₀‖ ^ d := by nlinarith
        _ ≤ C_A * M_a * ‖z - z₀‖ ^ d := by
            have : 0 ≤ ((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d *
                (max 1 (2 * c * ρ_min)⁻¹) ^ N * M_a * ‖z - z₀‖ ^ d := by positivity
            dsimp only [C_A]; linarith
  have hK_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j fK z‖ ≤
      (2 : ℝ) ^ N * (2 : ℝ) ^ K_off * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) *
        B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) * ‖z - z₀‖ ^ (-(M_off : ℤ)) := fun j hj ↦ by
    let L : CoordinateSpace (n + n) →L[ℝ] CoordinateSpace (n + n) :=
      (-(2 * ρ₀)) • (sympJ n).toContinuousLinearMap
    let ξ₀ : CoordinateSpace (n + n) := (2 * ρ₀) • sympJ n (ρ₀ • P + z₀)
    have hfK_eq : fK = (fun y ↦ (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) (ξ₀ + y)) ∘ L := by
      funext w; dsimp only [fK, L, ξ₀, Function.comp_apply]; congr 1
      change (2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀)) =
        (2 * ρ₀) • sympJ n (ρ₀ • P + z₀) + (-(2 * ρ₀)) • sympJ n w
      rw [show ρ₀ • P - (w - z₀) = (ρ₀ • P + z₀) - w by module,
        map_sub, smul_sub, neg_smul, sub_eq_add_neg]
    have hL_norm : ‖L‖ ≤ 2 * ρ₀ := by
      refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_
      change ‖(-(2 * ρ₀)) • sympJ n v‖ ≤ 2 * ρ₀ * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : 0 < 2 * ρ₀),
        LinearIsometryEquiv.norm_map]
    rw [hfK_eq, L.iteratedFDeriv_comp_right
      ((𝓕 HP).smooth'.comp (contDiff_const.add contDiff_id)) z (mod_cast le_top)]
    have hcomp_norm :
        ‖(iteratedFDeriv ℝ j (fun y ↦ (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) (ξ₀ + y))
            (L z)).compContinuousLinearMap (fun _ ↦ L)‖ ≤
        ‖iteratedFDeriv ℝ j (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) (ξ₀ + L z)‖ * (2 * ρ₀) ^ j := by
      refine ((iteratedFDeriv ℝ j (fun y ↦ (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) (ξ₀ + y))
        (L z)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
      rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    set ξ := ξ₀ + L z
    have hξ_eq : ξ = (2 * ρ₀) • sympJ n (ρ₀ • P - (z - z₀)) := by
      change (2 * ρ₀) • sympJ n (ρ₀ • P + z₀) + (-(2 * ρ₀)) • sympJ n z = _
      rw [show ρ₀ • P - (z - z₀) = (ρ₀ • P + z₀) - z by module,
        map_sub, smul_sub, neg_smul, sub_eq_add_neg]
    have hξ_lb : ρ₀ * ‖z - z₀‖ ≤ ‖ξ‖ := by
      rw [hξ_eq, norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
      have htri : ‖z - z₀‖ ≤ ‖ρ₀ • P - (z - z₀)‖ + ‖ρ₀ • P‖ := by
        calc ‖z - z₀‖ = ‖ρ₀ • P - (ρ₀ • P - (z - z₀))‖ :=
              congrArg norm (by module : z - z₀ = ρ₀ • P - (ρ₀ • P - (z - z₀)))
          _ ≤ ‖ρ₀ • P‖ + ‖ρ₀ • P - (z - z₀)‖ := norm_sub_le _ _
          _ = ‖ρ₀ • P - (z - z₀)‖ + ‖ρ₀ • P‖ := add_comm _ _
      have hρP : ‖ρ₀ • P‖ ≤ c * ρ₀ := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith
      nlinarith
    have hdec2 : ‖iteratedFDeriv ℝ j (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ ≤
        C_off_max * ((2 : ℝ) ^ K_off * B_φ ^ 2) * (ρ₀ * ‖z - z₀‖) ^ (-(M_off : ℤ)) := by
      have hpos_p : 0 < (ρ₀ * ‖z - z₀‖) ^ M_off := by positivity
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos_p, mul_comm]
      calc (ρ₀ * ‖z - z₀‖) ^ M_off *
            ‖iteratedFDeriv ℝ j (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖
          ≤ (1 + ‖ξ‖) ^ M_off *
            ‖iteratedFDeriv ℝ j (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ := by gcongr; linarith
        _ ≤ C_off_max * ((2 : ℝ) ^ K_off * B_φ ^ 2) :=
            hCoff j (by omega) HP ((2 : ℝ) ^ K_off * B_φ ^ 2) (by positivity)
              hHP_supp hHP_deriv ξ
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ one_le_two (by omega)
    have hρ_exp : ρ₀ ^ j * ρ₀ ^ (-(M_off : ℤ)) ≤
        (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) * ρ₀ ^ (-(4 * n : ℤ)) := by
      have h_id : ρ₀ ^ j * ρ₀ ^ (-(M_off : ℤ)) =
          ρ₀⁻¹ ^ (M_off - 4 * n - j) * ρ₀ ^ (-(4 * n : ℤ)) := by
        rw [← zpow_natCast ρ₀ j, ← zpow_add₀ hρ_pos.ne', inv_pow, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ hρ_pos.ne']
        congr 1; omega
      have hρ_inv_le : ρ₀⁻¹ ^ (M_off - 4 * n - j) ≤ (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) :=
        (pow_le_pow_left₀ (by positivity) ((inv_anti₀ hρ_min hρ).trans (le_max_right _ _)) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (by omega))
      rw [h_id]; exact mul_le_mul_of_nonneg_right hρ_inv_le (zpow_nonneg hρ_pos.le _)
    calc ‖(iteratedFDeriv ℝ j (fun y ↦ (𝓕 HP : 𝓢(CoordinateSpace (n + n), ℂ)) (ξ₀ + y))
            (L z)).compContinuousLinearMap (fun _ ↦ L)‖
        ≤ (C_off_max * ((2 : ℝ) ^ K_off * B_φ ^ 2) *
            (ρ₀ * ‖z - z₀‖) ^ (-(M_off : ℤ))) * (2 * ρ₀) ^ j :=
          hcomp_norm.trans (mul_le_mul_of_nonneg_right hdec2 (by positivity))
      _ = (2 : ℝ) ^ j * (2 : ℝ) ^ K_off * C_off_max * B_φ ^ 2 *
            (ρ₀ ^ j * ρ₀ ^ (-(M_off : ℤ))) * ‖z - z₀‖ ^ (-(M_off : ℤ)) := by
          rw [mul_zpow, mul_pow]; ring
      _ ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ K_off * C_off_max * B_φ ^ 2 *
            ((max 1 ρ_min⁻¹) ^ (M_off - 4 * n) * ρ₀ ^ (-(4 * n : ℤ))) *
            ‖z - z₀‖ ^ (-(M_off : ℤ)) := by gcongr
      _ = _ := by ring
  refine (norm_iteratedFDeriv_mul_le hfA_cd hfK_cd z (by exact_mod_cast hk)).trans ?_
  have hz_comb : ‖z - z₀‖ ^ d * ‖z - z₀‖ ^ (-(M_off : ℤ)) =
      ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) := by
    rw [← zpow_natCast ‖z - z₀‖ d, ← zpow_add₀ hz_pos.ne']; congr 1
  calc ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i fA z‖ * ‖iteratedFDeriv ℝ (k - i) fK z‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C_A * M_a * ‖z - z₀‖ ^ d) *
          ((2 : ℝ) ^ N * (2 : ℝ) ^ K_off * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) *
            B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) * ‖z - z₀‖ ^ (-(M_off : ℤ))) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_range] at hi; gcongr
        · exact hA_bd i (by omega)
        · exact hK_bd (k - i) (by omega)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) *
          ((2 : ℝ) ^ N * C_A * (2 : ℝ) ^ K_off * C_off_max *
            (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) * M_a * B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) *
            (‖z - z₀‖ ^ d * ‖z - z₀‖ ^ (-(M_off : ℤ)))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (2 : ℝ) ^ k * ((2 : ℝ) ^ N * C_A * (2 : ℝ) ^ K_off * C_off_max *
          (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) * M_a * B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) *
          ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ))) := by
        rw [← Nat.cast_sum, Nat.sum_range_choose, hz_comb]; norm_cast
    _ ≤ (2 : ℝ) ^ N * ((2 : ℝ) ^ N * C_A * (2 : ℝ) ^ K_off * C_off_max *
          (max 1 ρ_min⁻¹) ^ (M_off - 4 * n) * M_a * B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) *
          ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ))) := by gcongr; exact one_le_two
    _ = _ := by dsimp only [C_A]; ring

/-- Off-support `C^N` decay estimate for `weylSandwich ψ a ψ` when `2c ρ₀ ≤ ‖z - z₀‖`. -/
private theorem weylSandwich_off_support_deriv_bound {n : ℕ} {c : ℝ} (hc : 0 < c)
    (d N M_off : ℕ) (q : ℝ) (hMoff_lo : 4 * n + N ≤ M_off) (hMoff_hi : d + Nat.ceil q ≤ M_off)
    {K_off : ℕ} {C_off_max : ℝ} (hCoff0 : 0 ≤ C_off_max)
    (hCoff : ∀ j ≤ N, ∀ (g : 𝓢(CoordinateSpace (n + n), ℂ)) (Bg : ℝ),
      0 ≤ Bg → (∀ q, 2 * c < ‖q‖ → g q = 0) →
      (∀ r ≤ K_off, ∀ q, ‖iteratedFDeriv ℝ r g q‖ ≤ Bg) →
      ∀ ξ : CoordinateSpace (n + n),
        (1 + ‖ξ‖) ^ M_off *
          ‖iteratedFDeriv ℝ j (𝓕 g : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ ≤ C_off_max * Bg)
    {a : CoordinateSpace (n + n) → ℂ} {z₀ : CoordinateSpace (n + n)}
    {ρ_min ρ₀ M_a B_φ : ℝ} (hρ_min : 0 < ρ_min) (hρ : ρ_min ≤ ρ₀)
    (hM : 0 ≤ M_a) (hB : 0 ≤ B_φ)
    (ha : ContDiff ℝ ((max (N + 2) d : ℕ) : ℕ∞) a)
    (ha_m : ∀ m ≤ N, ∀ y,
      ‖iteratedFDeriv ℝ m a y‖ ≤
        if m < d then ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) else M_a)
    {Ca : ℝ} {Ma : ℕ} (ha_poly : ∀ y, ‖a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma)
    {φ : 𝓢(CoordinateSpace (n + n), ℂ)}
    (hsupp : ∀ z, c < ‖z‖ → φ z = 0)
    (hderiv : ∀ r ≤ K_off, ∀ z, ‖iteratedFDeriv ℝ r φ z‖ ≤ B_φ)
    {k : ℕ} (hk : k ≤ N) {z : CoordinateSpace (n + n)} (hz : 2 * c * ρ₀ ≤ ‖z - z₀‖) :
    let q_nat : ℕ := Nat.ceil q
    let r_nat : ℕ := M_off - d - q_nat
    ‖iteratedFDeriv ℝ k
        (weylSandwich (schwartzRescaleBump z₀ (lt_of_lt_of_le hρ_min hρ) φ) a
          (schwartzRescaleBump z₀ (lt_of_lt_of_le hρ_min hρ) φ)) z‖ ≤
      ((2 : ℝ) ^ (2 * n) * (volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal *
        ((2 : ℝ) ^ N * (2 : ℝ) ^ N *
          (((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N +
            (2 * c * ρ_min)⁻¹ ^ d) *
          (2 : ℝ) ^ K_off * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n)) *
        ((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ r_nat)) *
      M_a * B_φ ^ 2 * (1 + ‖z - z₀‖) ^ (-q) := by
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ
  let ψ := schwartzRescaleBump z₀ hρ_pos φ
  have hH_supp : ∀ P Q : CoordinateSpace (n + n),
      (c < ‖P‖ ∨ 2 * c < ‖Q‖) →
        φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q) = 0 := fun P Q hPQ ↦ by
    by_cases h1 : c < ‖P + (1 / 2 : ℝ) • Q‖
    · rw [hsupp _ h1, zero_mul]
    · push Not at h1
      rcases hPQ with hP | hQ
      · have htri : ‖(2 : ℝ) • P‖ ≤ ‖P + (1 / 2 : ℝ) • Q‖ + ‖P - (1 / 2 : ℝ) • Q‖ := by
          rw [show (2 : ℝ) • P = (P + (1 / 2 : ℝ) • Q) + (P - (1 / 2 : ℝ) • Q) by module]
          exact norm_add_le _ _
        rw [norm_smul, Real.norm_of_nonneg two_pos.le] at htri
        rw [hsupp (P - (1 / 2 : ℝ) • Q) (by linarith), mul_zero]
      · have htri : ‖Q‖ ≤ ‖P + (1 / 2 : ℝ) • Q‖ + ‖P - (1 / 2 : ℝ) • Q‖ :=
          (congrArg norm (by module : Q = (P + (1 / 2 : ℝ) • Q) - (P - (1 / 2 : ℝ) • Q))).trans_le
            (norm_sub_le _ _)
        rw [hsupp (P - (1 / 2 : ℝ) • Q) (by linarith), mul_zero]
  let H : CoordinateSpace (n + n) → 𝓢(CoordinateSpace (n + n), ℂ) := fun P ↦
    compactSupportToSchwartz
      (fun Q ↦ φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q))
      ((φ.smooth'.comp (contDiff_const.add (contDiff_const_smul _))).mul
        (φ.smooth'.comp (contDiff_const.sub (contDiff_const_smul _))))
      (HasCompactSupport.intro (isCompact_closedBall (0 : CoordinateSpace (n + n)) (2 * c))
        fun Q hQ ↦ hH_supp P Q (Or.inr (by simpa [mem_closedBall_zero_iff] using hQ)))
  have hH_deriv : ∀ P : CoordinateSpace (n + n), ∀ r ≤ K_off, ∀ Q : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ r (H P : _ → ℂ) Q‖ ≤ (2 : ℝ) ^ K_off * B_φ ^ 2 := fun P r hr Q ↦ by
    let f₁ : CoordinateSpace (n + n) → ℂ := fun y ↦ φ (P + (1 / 2 : ℝ) • y)
    let f₂ : CoordinateSpace (n + n) → ℂ := fun y ↦ φ (P - (1 / 2 : ℝ) • y)
    have hf1_cd : ContDiff ℝ ∞ f₁ := φ.smooth'.comp (contDiff_const.add (contDiff_const_smul _))
    have hf2_cd : ContDiff ℝ ∞ f₂ := φ.smooth'.comp (contDiff_const.sub (contDiff_const_smul _))
    let gP : CoordinateSpace (n + n) → ℂ := fun y ↦ φ (P + y)
    have hf_bd : ∀ s_sign : ℝ, |s_sign| = 1 / 2 → ∀ i ≤ K_off,
        ‖iteratedFDeriv ℝ i (fun y ↦ gP (s_sign • y)) Q‖ ≤ B_φ := fun s_sign hs i hi ↦ by
      have hg_cd : ContDiff ℝ i gP := (φ.smooth i).comp (contDiff_const.add contDiff_id)
      rw [iteratedFDeriv_comp_const_smul (f := gP) s_sign hg_cd, norm_smul, Real.norm_eq_abs,
        abs_pow, hs, iteratedFDeriv_comp_add_left]
      exact (mul_le_mul (pow_le_one₀ (by positivity) (by norm_num)) (hderiv i hi _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul B_φ)
    have hf1_bd := hf_bd (1 / 2) (abs_of_pos (by positivity))
    have hf2_bd : ∀ i ≤ K_off, ‖iteratedFDeriv ℝ i f₂ Q‖ ≤ B_φ := by
      simpa [show f₂ = fun y ↦ gP ((-(1 / 2 : ℝ)) • y) from
        funext fun y ↦ by simp [f₂, gP, neg_smul, sub_eq_add_neg]] using
        hf_bd (-(1 / 2)) (by norm_num)
    rw [show (H P : CoordinateSpace (n + n) → ℂ) = fun y ↦ f₁ y * f₂ y from
      funext fun y ↦ by simp [H, f₁, f₂]]
    refine (norm_iteratedFDeriv_mul_le hf1_cd hf2_cd Q (mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (r + 1),
            (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i f₁ Q‖ * ‖iteratedFDeriv ℝ (r - i) f₂ Q‖
        ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * B_φ * B_φ := by
          refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi; gcongr
          · exact hf1_bd i (by omega)
          · exact hf2_bd (r - i) (by omega)
      _ = (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ)) * B_φ ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (2 : ℝ) ^ r * B_φ ^ 2 := by rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
      _ ≤ (2 : ℝ) ^ K_off * B_φ ^ 2 := by gcongr; exact one_le_two
  let K_pos : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℂ := fun P w ↦
    𝓕 (H P) ((2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀)))
  let V : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℂ := fun P w ↦
    a ((2 : ℝ) • z₀ + (2 * ρ₀) • P - w) * K_pos P w
  have hK_pos_int : ∀ P w, K_pos P w =
      ∫ Q : CoordinateSpace (n + n),
        (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀))⟫) : ℂ) *
          (φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q)) := fun P w ↦ by
    dsimp only [K_pos]; rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun Q ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, H, compactSupportToSchwartz_apply]
  have hW_eq : weylSandwich ψ a ψ =
      fun w ↦ (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) * ∫ P, V P w := funext fun w ↦ by
    rw [weylSandwich_schwartzRescaleBump_eq_pos ha.continuous.aestronglyMeasurable
      ha_poly z₀ hρ_pos φ w]
    congr 1; refine integral_congr_ae (.of_forall fun P ↦ ?_)
    dsimp only [V]; congr 1; exact (hK_pos_int P w).symm
  have hK_joint_cd : ContDiff ℝ N
      (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ K_pos q.1 q.2) := by
    rw [show (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ K_pos q.1 q.2) =
        fun q ↦ ∫ Q : CoordinateSpace (n + n),
          (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • q.1 - (q.2 - z₀))⟫) : ℂ) *
            (φ (q.1 + (1 / 2 : ℝ) • Q) * φ (q.1 - (1 / 2 : ℝ) • Q)) from
      funext fun ⟨P, w⟩ ↦ hK_pos_int P w]
    exact contDiff_offSupportKernel hc N z₀ ρ₀ hH_supp
  have hV_joint : ContDiff ℝ N
      (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ V q.1 q.2) :=
    ((ha.of_le (by norm_cast; omega)).comp
      ((contDiff_const.add (contDiff_fst.const_smul (2 * ρ₀))).sub contDiff_snd)).mul hK_joint_cd
  have hV_zero : ∀ P, c < ‖P‖ → ∀ w, V P w = 0 := fun P hP w ↦ by
    dsimp only [V]; rw [hK_pos_int P w]
    have h0 : ∀ Q, (𝐞 (-⟪Q, (2 * ρ₀) • sympJ n (ρ₀ • P - (w - z₀))⟫) : ℂ) *
        (φ (P + (1 / 2 : ℝ) • Q) * φ (P - (1 / 2 : ℝ) • Q)) = 0 := fun Q ↦ by
      rw [hH_supp P Q (Or.inl hP), mul_zero]
    simp_rw [h0, integral_zero, mul_zero]
  obtain ⟨hV_cd_on, hV_fd⟩ :=
    contDiffOn_integral_ball_of_joint_compact_supp (R := c) hV_joint hV_zero z
  have hfd_W : iteratedFDeriv ℝ k (weylSandwich ψ a ψ) z =
      (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) •
        ∫ P : CoordinateSpace (n + n), iteratedFDeriv ℝ k (V P) z := by
    rw [hW_eq, show (fun w ↦ (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) * ∫ P, V P w) =
        fun w ↦ (((2 * ρ₀ ^ 2) ^ (2 * n) : ℝ) : ℂ) • ∫ P, V P w from rfl,
      iteratedFDeriv_const_smul_apply'
        ((hV_cd_on.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).of_le
          (by exact_mod_cast hk)),
      hV_fd k hk z (mem_ball_self zero_lt_one)]
  have hz_lb : 2 * c * ρ_min ≤ ‖z - z₀‖ :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans hz
  have hz_pos : 0 < ‖z - z₀‖ := lt_of_lt_of_le (by positivity) hz_lb
  have hz_inv_le : ‖z - z₀‖⁻¹ ≤ (2 * c * ρ_min)⁻¹ := inv_anti₀ (by positivity) hz_lb
  let C_pt_base : ℝ := (2 : ℝ) ^ N * (2 : ℝ) ^ N *
    (((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N +
      (2 * c * ρ_min)⁻¹ ^ d) *
    (2 : ℝ) ^ K_off * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n)
  set B_pt := C_pt_base * M_a * B_φ ^ 2 * ρ₀ ^ (-(4 * n : ℤ)) *
    ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ))
  have hV_pt : ∀ P ∈ closedBall (0 : CoordinateSpace (n + n)) c,
      ‖iteratedFDeriv ℝ k (V P) z‖ ≤ B_pt := fun P hP ↦
    weylSandwich_off_support_pt_bound hc d N M_off hMoff_lo hCoff0 hCoff hρ_min hρ hM hB ha ha_m
      (mem_closedBall_zero_iff.1 hP) (H P)
      (fun Q hQ ↦ (compactSupportToSchwartz_apply _ _ _ Q).trans (hH_supp P Q (Or.inr hQ)))
      (hH_deriv P) hk hz
  rw [hfd_W, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ P : CoordinateSpace (n + n), iteratedFDeriv ℝ k (V P) z‖ ≤
      (volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal * B_pt := by
    have hdom_int : Integrable ((closedBall (0 : CoordinateSpace (n + n)) c).indicator
        (fun _ ↦ B_pt)) volume :=
      (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    calc ‖∫ P : CoordinateSpace (n + n), iteratedFDeriv ℝ k (V P) z‖
        ≤ ∫ P : CoordinateSpace (n + n), ‖iteratedFDeriv ℝ k (V P) z‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ P : CoordinateSpace (n + n),
            (closedBall (0 : CoordinateSpace (n + n)) c).indicator (fun _ ↦ B_pt) P := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_int
            (.of_forall fun P ↦ ?_)
          by_cases hP : P ∈ closedBall (0 : CoordinateSpace (n + n)) c
          · rw [Set.indicator_of_mem hP]; exact hV_pt P hP
          · have h0 : V P = 0 := funext fun y ↦ hV_zero P (by simpa using hP) y
            rw [Set.indicator_of_notMem hP]; dsimp only; rw [h0]; simp
      _ = (volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal * B_pt := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
            Measure.real]
  have hρ_cancel : (2 * ρ₀ ^ 2) ^ (2 * n) * ρ₀ ^ (-(4 * n : ℤ)) = (2 : ℝ) ^ (2 * n) := by
    rw [mul_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by omega, ← zpow_natCast ρ₀ (4 * n),
      mul_assoc, ← zpow_add₀ hρ_pos.ne']
    simp
  let q_nat : ℕ := Nat.ceil q
  let r_nat : ℕ := M_off - d - q_nat
  have hz_decay : ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) ≤
      ((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ r_nat) *
        (1 + ‖z - z₀‖) ^ (-q) := by
    have hsplit_z : ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) =
        ‖z - z₀‖⁻¹ ^ q_nat * ‖z - z₀‖⁻¹ ^ r_nat := by
      rw [← pow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
      congr 1; dsimp only [q_nat, r_nat]; omega
    have h1_z : ‖z - z₀‖⁻¹ ≤ (1 + (2 * c * ρ_min)⁻¹) * (1 + ‖z - z₀‖)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < 1 + ‖z - z₀‖)]
      calc ‖z - z₀‖⁻¹ * (1 + ‖z - z₀‖) = ‖z - z₀‖⁻¹ + 1 := by field_simp [hz_pos.ne']
        _ ≤ 1 + (2 * c * ρ_min)⁻¹ := by linarith
    calc ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ))
        = ‖z - z₀‖⁻¹ ^ q_nat * ‖z - z₀‖⁻¹ ^ r_nat := hsplit_z
      _ ≤ ((1 + (2 * c * ρ_min)⁻¹) * (1 + ‖z - z₀‖)⁻¹) ^ q_nat *
            (2 * c * ρ_min)⁻¹ ^ r_nat := by gcongr
      _ = ((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ r_nat) *
            (1 + ‖z - z₀‖) ^ (-(q_nat : ℝ)) := by
          rw [mul_pow, inv_pow, ← Real.rpow_natCast (1 + ‖z - z₀‖), ← Real.rpow_neg (by positivity)]
          ring
      _ ≤ ((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ r_nat) *
            (1 + ‖z - z₀‖) ^ (-q) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (z - z₀)])
              (by linarith [Nat.le_ceil q])) (by positivity)
  calc (2 * ρ₀ ^ 2) ^ (2 * n) * ‖∫ P, iteratedFDeriv ℝ k (V P) z‖
      ≤ (2 * ρ₀ ^ 2) ^ (2 * n) *
          ((volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal * B_pt) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = ((2 * ρ₀ ^ 2) ^ (2 * n) * ρ₀ ^ (-(4 * n : ℤ))) *
          ((volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal *
            C_pt_base * M_a * B_φ ^ 2) * ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) := by
        dsimp only [B_pt]; ring
    _ = (2 : ℝ) ^ (2 * n) * ((volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal *
          C_pt_base * M_a * B_φ ^ 2) * ‖z - z₀‖ ^ ((d : ℤ) - (M_off : ℤ)) := by rw [hρ_cancel]
    _ ≤ (2 : ℝ) ^ (2 * n) * ((volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal *
          C_pt_base * M_a * B_φ ^ 2) *
          (((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ r_nat) *
            (1 + ‖z - z₀‖) ^ (-q)) := by gcongr
    _ = _ := by dsimp only [C_pt_base, q_nat, r_nat]; ring

/-- Pointwise integrand in the second-order Weyl sandwich remainder representation. -/
private def weylRemKernel {n : ℕ} (a : CoordinateSpace (n + n) → ℂ)
    (ψ : 𝓢(CoordinateSpace (n + n), ℂ))
    (p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ)
    (z : CoordinateSpace (n + n)) : ℂ :=
  let α : ℂ := -(π : ℂ) * Complex.I * (⟪sympJ n p.1.1, p.1.2⟫ : ℂ)
  let v : CoordinateSpace (n + n) := (1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)
  ((1 - p.2 : ℝ) : ℂ) *
    ((𝐞 (⟪z, p.1.1 + p.1.2⟫ - (p.2 / 2 : ℝ) * ⟪sympJ n p.1.1, p.1.2⟫) : ℂ) *
      𝓕 ψ p.1.1 * 𝓕 ψ p.1.2 *
      (α ^ 2 * a (z + p.2 • v) +
        2 * α * fderiv ℝ a (z + p.2 • v) v +
        iteratedFDeriv ℝ 2 a (z + p.2 • v) ![v, v]))

private lemma norm_half_sympJ_sub_le {n : ℕ} (w₁ w₂ : CoordinateSpace (n + n)) :
    ‖(1 / 2 : ℝ) • sympJ n (w₂ - w₁)‖ ≤ ‖w₁‖ + ‖w₂‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
  have := norm_sub_le w₂ w₁; linarith [norm_nonneg w₁, norm_nonneg w₂]

/-- Pointwise `k`-th derivative bound for `weylRemKernel a ψ p`. -/
private lemma weylRemKernel_deriv_pt {n : ℕ} (N : ℕ) {a : CoordinateSpace (n + n) → ℂ}
    (haN2 : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) a) (ψ : 𝓢(CoordinateSpace (n + n), ℂ))
    (p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) (ht : p.2 ∈ Set.Icc (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) (z : CoordinateSpace (n + n)) :
    ‖iteratedFDeriv ℝ k (weylRemKernel a ψ p) z‖ ≤
      ‖𝓕 ψ p.1.1‖ * ‖𝓕 ψ p.1.2‖ *
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (2 * π * (‖p.1.1‖ + ‖p.1.2‖)) ^ i *
          ((π * ‖p.1.1‖ * ‖p.1.2‖) ^ 2 *
              ‖iteratedFDeriv ℝ (k - i) a
                (z + p.2 • ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)))‖ +
            2 * (π * ‖p.1.1‖ * ‖p.1.2‖) * (‖p.1.1‖ + ‖p.1.2‖) *
              ‖iteratedFDeriv ℝ (k - i + 1) a
                (z + p.2 • ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)))‖ +
            (‖p.1.1‖ + ‖p.1.2‖) ^ 2 *
              ‖iteratedFDeriv ℝ (k - i + 2) a
                (z + p.2 • ((1 / 2 : ℝ) • sympJ n (p.1.2 - p.1.1)))‖) := by
  rcases p with ⟨⟨w₁, w₂⟩, t⟩
  set α : ℂ := -(π : ℂ) * Complex.I * (⟪sympJ n w₁, w₂⟫ : ℂ)
  set v : CoordinateSpace (n + n) := (1 / 2 : ℝ) • sympJ n (w₂ - w₁)
  set c_p : ℂ := ((1 - t : ℝ) : ℂ) *
    (𝐞 (-(t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) * 𝓕 ψ w₁ * 𝓕 ψ w₂
  let ph : CoordinateSpace (n + n) → ℂ := fun y ↦ (𝐞 (⟪y, w₁ + w₂⟫) : ℂ)
  let f₀ : CoordinateSpace (n + n) → ℂ := fun y ↦ α ^ 2 * a (y + t • v)
  let f₁ : CoordinateSpace (n + n) → ℂ := fun y ↦ 2 * α * fderiv ℝ a (y + t • v) v
  let f₂ : CoordinateSpace (n + n) → ℂ := fun y ↦ iteratedFDeriv ℝ 2 a (y + t • v) ![v, v]
  have hU_eq : weylRemKernel a ψ ((w₁, w₂), t) = fun y ↦ c_p • (ph y * (f₀ y + f₁ y + f₂ y)) := by
    funext y; dsimp only [weylRemKernel, c_p, ph, f₀, f₁, f₂, α, v]
    have h1 : (𝐞 (⟪y, w₁ + w₂⟫ - (t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) =
        (𝐞 (⟪y, w₁ + w₂⟫) : ℂ) * (𝐞 (-(t / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) := by
      rw [sub_eq_add_neg, ← neg_mul, AddChar.map_add_eq_mul, Circle.coe_mul]
    rw [smul_eq_mul, h1]; ring
  have hc_p : ‖c_p‖ ≤ ‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ := by
    dsimp only [c_p]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht.2]), Circle.norm_coe, mul_one]
    have h1t : 1 - t ≤ 1 := by linarith [ht.1]
    have hnn : 0 ≤ ‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ := by positivity
    nlinarith
  have hph_cd : ContDiff ℝ N ph := by
    rw [show ph = fun y ↦ Complex.exp (((2 * π : ℂ) * Complex.I) * (⟪y, w₁ + w₂⟫ : ℂ)) from
      funext fun y ↦ by dsimp only [ph]; rw [Real.fourierChar_apply]; congr 1; push_cast; ring]
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_id.inner ℝ contDiff_const))).cexp.of_le (mod_cast le_top)
  have haN : ContDiff ℝ N a := haN2.of_le (by norm_cast; omega)
  have hdaN : ContDiff ℝ N (fderiv ℝ a) := haN2.fderiv_right (m := N) (by norm_cast; omega)
  have hf0_cd : ContDiff ℝ N f₀ := contDiff_const.mul (haN.comp (contDiff_id.add contDiff_const))
  have hf1_cd : ContDiff ℝ N f₁ :=
    contDiff_const.mul (((ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp hdaN).comp
      (contDiff_id.add contDiff_const))
  have ha2_cd : ContDiff ℝ N (iteratedFDeriv ℝ 2 a) :=
    (haN2.of_le (by norm_cast)).iteratedFDeriv_right (m := (N : ℕ)) (i := 2)
      (by exact_mod_cast le_rfl)
  have hf2_cd : ContDiff ℝ N f₂ :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ CoordinateSpace (n + n)) ℂ
        ![v, v]).contDiff.comp ha2_cd).comp (contDiff_id.add contDiff_const)
  rw [hU_eq, iteratedFDeriv_const_smul_apply'
    ((hph_cd.mul ((hf0_cd.add hf1_cd).add hf2_cd)).contDiffAt.of_le (by exact_mod_cast hk)),
    norm_smul]
  refine mul_le_mul hc_p ?_ (norm_nonneg _) (by positivity)
  refine (norm_iteratedFDeriv_mul_le hph_cd ((hf0_cd.add hf1_cd).add hf2_cd) z
    (by exact_mod_cast hk)).trans ?_
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hph_i : ‖iteratedFDeriv ℝ i ph z‖ ≤ (2 * π * (‖w₁‖ + ‖w₂‖)) ^ i :=
    (norm_iteratedFDeriv_fourierChar_inner_le (w₁ + w₂) i z).trans
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (norm_add_le w₁ w₂)
        (by positivity)) i)
  have hα_bd : ‖α‖ ≤ π * ‖w₁‖ * ‖w₂‖ := by
    dsimp only [α]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    calc π * |⟪sympJ n w₁, w₂⟫| ≤ π * (‖sympJ n w₁‖ * ‖w₂‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ = π * ‖w₁‖ * ‖w₂‖ := by rw [LinearIsometryEquiv.norm_map]; ring
  have hv_bd : ‖v‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_half_sympJ_sub_le w₁ w₂
  set j := k - i
  have hjN : j ≤ N := by omega
  have hsum_j : ‖iteratedFDeriv ℝ j (fun y ↦ f₀ y + f₁ y + f₂ y) z‖ ≤
      ‖iteratedFDeriv ℝ j f₀ z‖ + ‖iteratedFDeriv ℝ j f₁ z‖ + ‖iteratedFDeriv ℝ j f₂ z‖ := by
    have hadd1 := iteratedFDeriv_add_apply (f := f₀ + f₁) (g := f₂) (x := z)
      ((hf0_cd.add hf1_cd).contDiffAt.of_le (by exact_mod_cast hjN))
      (hf2_cd.contDiffAt.of_le (by exact_mod_cast hjN))
    have hadd2 := iteratedFDeriv_add_apply (f := f₀) (g := f₁) (x := z)
      (hf0_cd.contDiffAt.of_le (by exact_mod_cast hjN))
      (hf1_cd.contDiffAt.of_le (by exact_mod_cast hjN))
    change ‖iteratedFDeriv ℝ j ((f₀ + f₁) + f₂) z‖ ≤ _
    rw [hadd1, hadd2]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hf0_j : ‖iteratedFDeriv ℝ j f₀ z‖ ≤
      (π * ‖w₁‖ * ‖w₂‖) ^ 2 * ‖iteratedFDeriv ℝ j a (z + t • v)‖ := by
    have hg0_cd : ContDiff ℝ N (fun y ↦ a (y + t • v)) := haN.comp (contDiff_id.add contDiff_const)
    rw [show f₀ = fun y ↦ (α ^ 2) • a (y + t • v) from rfl,
      iteratedFDeriv_const_smul_apply' (hg0_cd.contDiffAt.of_le (by exact_mod_cast hjN)),
      norm_smul, norm_pow, iteratedFDeriv_comp_add_right (f := a)]
    gcongr
  have hf1_j : ‖iteratedFDeriv ℝ j f₁ z‖ ≤
      2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) * ‖iteratedFDeriv ℝ (j + 1) a (z + t • v)‖ := by
    let L := ContinuousLinearMap.apply ℝ ℂ v
    let g1 : CoordinateSpace (n + n) → ℂ := fun y ↦ fderiv ℝ a (y + t • v) v
    have hg1_cd : ContDiff ℝ N g1 := (L.contDiff.comp hdaN).comp (contDiff_id.add contDiff_const)
    rw [show f₁ = fun y ↦ (2 * α) • g1 y from rfl,
      iteratedFDeriv_const_smul_apply' (hg1_cd.contDiffAt.of_le (by exact_mod_cast hjN)),
      norm_smul, norm_mul, Complex.norm_ofNat]
    have hbd1 : ‖iteratedFDeriv ℝ j g1 z‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) a (z + t • v)‖ := by
      rw [show g1 = L ∘ (fun y ↦ fderiv ℝ a (y + t • v)) from rfl]
      refine (L.norm_iteratedFDeriv_comp_left
        ((hdaN.comp (contDiff_id.add contDiff_const)).contDiffAt.of_le
          (by exact_mod_cast hjN)) le_rfl).trans ?_
      change ‖L‖ * ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ a (y + t • v)) z‖ ≤ _
      rw [iteratedFDeriv_comp_add_right (f := fderiv ℝ a), norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun f ↦
          (f.le_opNorm v).trans_eq (mul_comm _ _)) (norm_nonneg _)
    calc 2 * ‖α‖ * ‖iteratedFDeriv ℝ j g1 z‖
        ≤ 2 * (π * ‖w₁‖ * ‖w₂‖) * ((‖w₁‖ + ‖w₂‖) * ‖iteratedFDeriv ℝ (j + 1) a (z + t • v)‖) := by
          gcongr; exact hbd1.trans (mul_le_mul_of_nonneg_right hv_bd (norm_nonneg _))
      _ = _ := by ring
  have hf2_j : ‖iteratedFDeriv ℝ j f₂ z‖ ≤
      (‖w₁‖ + ‖w₂‖) ^ 2 * ‖iteratedFDeriv ℝ (j + 2) a (z + t • v)‖ := by
    have hbd2 := norm_iteratedFDeriv_apply_const_le_normed (m := 2) (j := j)
      (haN2.of_le (by norm_cast; omega)) v (t • v) z
    rw [show f₂ = fun y ↦ iteratedFDeriv ℝ 2 a (y + t • v) (fun _ ↦ v) from
      funext fun y ↦ congrArg (iteratedFDeriv ℝ 2 a (y + t • v))
        (funext fun idx ↦ by fin_cases idx <;> rfl)]
    exact hbd2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hv_bd 2)
      (norm_nonneg _))
  gcongr
  exact hsum_j.trans (add_le_add (add_le_add hf0_j hf1_j) hf2_j)

/-- Global `C^N` regularity and differentiation under the integral sign for
`R z = weylSandwich ψ a ψ z - ψ z * ψ z * a z`. -/
private lemma weylSandwich_rem_contDiff_and_fd {n : ℕ} (d N : ℕ)
    {a : CoordinateSpace (n + n) → ℂ} {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (haN2 : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) a)
    (ha_poly : ∀ m ≤ N + 2, ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ A₀ * (1 + ‖y‖) ^ d)
    (ψ : 𝓢(CoordinateSpace (n + n), ℂ)) :
    let μ_p : Measure ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) :=
      (volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
    let R := fun z ↦ weylSandwich ψ a ψ z - ψ z * ψ z * a z
    ContDiff ℝ N R ∧
    ∀ k ≤ N, ∀ z,
      iteratedFDeriv ℝ k R z = ∫ p, iteratedFDeriv ℝ k (weylRemKernel a ψ p) z ∂μ_p := by
  let μ_p : Measure ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) :=
    (volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  let R := fun z ↦ weylSandwich ψ a ψ z - ψ z * ψ z * a z
  have hIcc_ae : ∀ᵐ p ∂μ_p, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
    exact .of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hR_eq : R = fun z ↦ ∫ p, weylRemKernel a ψ p z ∂μ_p := funext fun z ↦ by
    simpa [R, weylRemKernel, μ_p, smul_smul, div_eq_mul_inv] using
      weylSandwich_sub_mul_sq_eq_integral
        (haN2.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast (by omega : 2 ≤ N + 2))))
        (fun y ↦ by simpa [norm_iteratedFDeriv_zero] using ha_poly 0 (by omega) y)
        (fun y ↦ by simpa [norm_iteratedFDeriv_one] using ha_poly 1 (by omega) y)
        (ha_poly 2 (by omega)) ψ z
  have hU_joint : ContDiff ℝ N
      (fun q : ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) ×
        CoordinateSpace (n + n) ↦ weylRemKernel a ψ q.1 q.2) := by
    dsimp only [weylRemKernel]
    let Q := ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) × CoordinateSpace (n + n)
    have hph : ContDiff ℝ N (fun q : Q ↦
        (𝐞 (⟪q.2, q.1.1.1 + q.1.1.2⟫ - (q.1.2 / 2 : ℝ) * ⟪sympJ n q.1.1.1, q.1.1.2⟫) : ℂ)) := by
      rw [show (fun q : Q ↦ (𝐞 (⟪q.2, q.1.1.1 + q.1.1.2⟫ -
            (q.1.2 / 2 : ℝ) * ⟪sympJ n q.1.1.1, q.1.1.2⟫) : ℂ)) =
          fun q ↦ Complex.exp (((2 * π : ℂ) * Complex.I) * ((⟪q.2, q.1.1.1 + q.1.1.2⟫ -
            (q.1.2 / 2 : ℝ) * ⟪sympJ n q.1.1.1, q.1.1.2⟫ : ℝ) : ℂ)) from
        funext fun q ↦ by rw [Real.fourierChar_apply]; congr 1; push_cast; ring]
      exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_snd.inner ℝ (contDiff_fst.fst.fst.add contDiff_fst.fst.snd)).sub
          ((contDiff_fst.snd.div_const 2).mul
            (((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst.fst).inner ℝ
              contDiff_fst.fst.snd))))).cexp.of_le (mod_cast le_top)
    have hv_inf : ContDiff ℝ ∞
        (fun q : Q ↦ (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)) :=
      ((sympJ n).toContinuousLinearMap.contDiff.comp
        (contDiff_fst.fst.snd.sub contDiff_fst.fst.fst)).const_smul (1 / 2 : ℝ)
    have harg_a : ContDiff ℝ ∞
        (fun q : Q ↦ q.2 + q.1.2 • ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))) :=
      contDiff_snd.add (contDiff_fst.snd.smul hv_inf)
    have hda := ((haN2.fderiv_right (m := N) (by norm_cast; omega)).comp
      (harg_a.of_le (mod_cast le_top))).clm_apply (hv_inf.of_le (mod_cast le_top))
    have hd2a : ContDiff ℝ N (fun q : Q ↦
        iteratedFDeriv ℝ 2 a (q.2 + q.1.2 • ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)))
          ![(1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1),
            (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)]) := by
      have hf2 : ContDiff ℝ N (fderiv ℝ (fderiv ℝ a)) :=
        (haN2.fderiv_right (m := ((N + 1 : ℕ) : ℕ∞)) (by norm_cast)).fderiv_right
          (m := N) (by norm_cast)
      rw [show (fun q : Q ↦
            iteratedFDeriv ℝ 2 a (q.2 + q.1.2 • ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)))
              ![(1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1),
                (1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)]) =
          fun q ↦ fderiv ℝ (fderiv ℝ a)
            (q.2 + q.1.2 • ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)))
            ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1))
            ((1 / 2 : ℝ) • sympJ n (q.1.1.2 - q.1.1.1)) from
        funext fun q ↦ by rw [iteratedFDeriv_two_apply]; rfl]
      exact ((hf2.comp (harg_a.of_le (mod_cast le_top))).clm_apply
        (hv_inf.of_le (mod_cast le_top))).clm_apply (hv_inf.of_le (mod_cast le_top))
    have hα_cd : ContDiff ℝ ∞
        (fun q : Q ↦ -(π : ℂ) * Complex.I * (⟪sympJ n q.1.1.1, q.1.1.2⟫ : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (((sympJ n).toContinuousLinearMap.contDiff.comp contDiff_fst.fst.fst).inner ℝ
          contDiff_fst.fst.snd))
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst.snd)).of_le
      (mod_cast le_top)).mul
      (((hph.mul (((𝓕 ψ).smooth'.comp contDiff_fst.fst.fst).of_le (mod_cast le_top))).mul
        (((𝓕 ψ).smooth'.comp contDiff_fst.fst.snd).of_le (mod_cast le_top))).mul
        (((((hα_cd.pow 2).of_le (mod_cast le_top)).mul
          ((haN2.of_le (by norm_cast; omega)).comp (harg_a.of_le (mod_cast le_top)))).add
          (((contDiff_const.mul hα_cd).of_le (mod_cast le_top)).mul hda)).add hd2a))
  have hU_cd : ∀ p, ContDiff ℝ N (weylRemKernel a ψ p) := fun p ↦ contDiff_snd_of_joint hU_joint p
  have hU_local : ∀ z_c : CoordinateSpace (n + n),
      ContDiffOn ℝ N R (ball z_c 1) ∧
      ∀ k ≤ N, ∀ z ∈ ball z_c 1,
        iteratedFDeriv ℝ k R z = ∫ p, iteratedFDeriv ℝ k (weylRemKernel a ψ p) z ∂μ_p := by
    intro z_c
    let D₁ : CoordinateSpace (n + n) → ℝ := fun w ↦ (1 + ‖w‖) ^ (N + d + 2) * ‖𝓕 ψ w‖
    have hD₁ : Integrable D₁ volume := integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) (N + d + 2)
    let A_loc : ℝ := A₀ * (1 + (‖z_c‖ + 1)) ^ d
    let C_loc : ℝ := (2 : ℝ) ^ N * (2 * π + 1) ^ N * A_loc * (π ^ 2 + 2 * π + 1)
    let bnd : ℕ → ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) → ℝ :=
      fun _ p ↦ C_loc * (D₁ p.1.1 * D₁ p.1.2 * (1 : ℝ))
    have hbnd_int : ∀ k ≤ N, Integrable (bnd k) μ_p := fun _ _ ↦
      ((hD₁.mul_prod hD₁).mul_prod (integrable_const (1 : ℝ))).const_mul C_loc
    have hmeas : ∀ k ≤ N, ∀ x ∈ ball z_c 1,
        AEStronglyMeasurable (fun p ↦ iteratedFDeriv ℝ k (weylRemKernel a ψ p) x) μ_p :=
      fun k hk x _ ↦ (continuous_iteratedFDeriv_param hU_joint hk x).aestronglyMeasurable
    have hub : ∀ k ≤ N, ∀ᵐ p ∂μ_p, ∀ z ∈ ball z_c 1,
        ‖iteratedFDeriv ℝ k (weylRemKernel a ψ p) z‖ ≤ bnd k p := by
      intro k hk
      filter_upwards [hIcc_ae] with ⟨⟨w₁, w₂⟩, t⟩ ht z hz
      have hz_norm : ‖z‖ ≤ ‖z_c‖ + 1 := by
        have hdist : ‖z - z_c‖ < 1 := by simpa [dist_eq_norm] using mem_ball.1 hz
        have htri : ‖z‖ ≤ ‖z - z_c‖ + ‖z_c‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - z_c) z_c
        linarith
      have htv_le : ‖t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁))‖ ≤ ‖w₁‖ + ‖w₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul ht.2 (norm_half_sympJ_sub_le w₁ w₂) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul _)
      have hpeet : (1 + ‖z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁))‖) ^ d ≤
          (1 + (‖z_c‖ + 1)) ^ d * ((1 + ‖w₁‖) ^ d * (1 + ‖w₂‖) ^ d) := by
        refine (one_add_norm_add_pow_le z _ d).trans ?_
        have h1 : (1 + ‖z‖) ^ d ≤ (1 + (‖z_c‖ + 1)) ^ d := by gcongr
        have h2 : (1 + ‖t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁))‖) ^ d ≤
            (1 + ‖w₁‖) ^ d * (1 + ‖w₂‖) ^ d := by
          rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ d
          nlinarith [norm_nonneg w₁, norm_nonneg w₂]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have ha_loc : ∀ m ≤ N + 2,
          ‖iteratedFDeriv ℝ m a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖ ≤
          A_loc * ((1 + ‖w₁‖) ^ d * (1 + ‖w₂‖) ^ d) := fun m hm ↦
        ((ha_poly m hm _).trans (mul_le_mul_of_nonneg_left hpeet hA₀)).trans_eq
          (by dsimp only [A_loc]; ring)
      refine (weylRemKernel_deriv_pt N haN2 ψ ((w₁, w₂), t) ht hk z).trans ?_
      have hsum := sum_choose_taylor_bracket_le_of_order hk (norm_nonneg w₁) (norm_nonneg w₂)
        (show 0 ≤ A_loc by dsimp only [A_loc]; positivity)
        (fun i ↦ ‖iteratedFDeriv ℝ (k - i) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖)
        (fun i ↦ ‖iteratedFDeriv ℝ (k - i + 1) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖)
        (fun i ↦ ‖iteratedFDeriv ℝ (k - i + 2) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖)
        (fun i hi ↦ ⟨norm_nonneg _, ha_loc (k - i) (by rw [Finset.mem_range] at hi; omega)⟩)
        (fun i hi ↦ ⟨norm_nonneg _, ha_loc (k - i + 1) (by rw [Finset.mem_range] at hi; omega)⟩)
        (fun i hi ↦ ⟨norm_nonneg _, ha_loc (k - i + 2) (by rw [Finset.mem_range] at hi; omega)⟩)
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (by dsimp only [bnd, C_loc, D₁]; ring)
    rw [hR_eq]
    exact ⟨contDiffOn_integral_ball (bound := bnd) (.of_forall hU_cd) hmeas hbnd_int hub,
      fun k hk z hz ↦
        iteratedFDeriv_integral_ball (bound := bnd) (.of_forall hU_cd) hmeas hbnd_int hub hk hz⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun z ↦
      (hU_local z).1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)),
    fun k hk z ↦ (hU_local z).2 k hk z (mem_ball_self zero_lt_one)⟩

/-- Rescaled Fourier moment bound for each monomial piece of the on-support Weyl remainder. -/
private lemma weylSandwich_rem_piece_bound {n : ℕ} (d N : ℕ)
    {z₀ : CoordinateSpace (n + n)} {ρ_min ρ₀ C_F B_φ : ℝ} (hρ_min : 0 < ρ_min) (hρ : ρ_min ≤ ρ₀)
    (hCF0 : 0 ≤ C_F) (hB : 0 ≤ B_φ) {φ : 𝓢(CoordinateSpace (n + n), ℂ)}
    (hCF_φ : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ (N + d + 2) * ‖𝓕 φ ξ‖ ≤ C_F * B_φ)
    {r a_e b_e s : ℕ}
    (hs_lo : (s : ℤ) - (r + a_e + b_e : ℤ) ≤ max ((d : ℤ) - 4) (-2))
    (hra : r + s + a_e ≤ N + d + 2) (hrb : r + s + b_e ≤ N + d + 2)
    (hrab : r + s + a_e + b_e ≤ N + d + 4) :
    let ψ := schwartzRescaleBump z₀ (lt_of_lt_of_le hρ_min hρ) φ
    let e_top : ℤ := max ((d : ℤ) - 4) (-2)
    let K_ρ : ℝ := (max 1 ρ_min⁻¹) ^ (N + d + 4 + Int.toNat e_top)
    Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e *
        (ρ₀ ^ s + (‖q.1‖ + ‖q.2‖) ^ s)) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) (volume.prod volume) ∧
    (∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
      ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a_e * ‖w₂‖ ^ b_e *
        (ρ₀ ^ s + (‖w₁‖ + ‖w₂‖) ^ s)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) ≤
      (2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2 := by
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ
  let ψ := schwartzRescaleBump z₀ hρ_pos φ
  let e_top : ℤ := max ((d : ℤ) - 4) (-2)
  let K_ρ : ℝ := (max 1 ρ_min⁻¹) ^ (N + d + 4 + Int.toNat e_top)
  have hint_s : ∀ (r' a' b' : ℕ),
      Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        ((‖q.1‖ + ‖q.2‖) ^ r' * ‖q.1‖ ^ a' * ‖q.2‖ ^ b') *
          (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) (volume.prod volume) := fun r' a' b' ↦ by
    have hcont_s : Continuous (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        ((‖q.1‖ + ‖q.2‖) ^ r' * ‖q.1‖ ^ a' * ‖q.2‖ ^ b') * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) := by fun_prop
    refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) (r' + a' + b')).mul_prod
      (integrable_one_add_norm_pow_mul_schwartz (𝓕 ψ) (r' + a' + b'))).mono'
      hcont_s.aestronglyMeasurable (.of_forall fun ⟨w₁, w₂⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hS : ‖w₁‖ + ‖w₂‖ ≤ (1 + ‖w₁‖) * (1 + ‖w₂‖) := by nlinarith [norm_nonneg w₁, norm_nonneg w₂]
    have h1 : (‖w₁‖ + ‖w₂‖) ^ r' * ‖w₁‖ ^ a' * ‖w₂‖ ^ b' ≤
        (1 + ‖w₁‖) ^ (r' + a' + b') * (1 + ‖w₂‖) ^ (r' + a' + b') :=
      calc (‖w₁‖ + ‖w₂‖) ^ r' * ‖w₁‖ ^ a' * ‖w₂‖ ^ b'
          ≤ ((1 + ‖w₁‖) * (1 + ‖w₂‖)) ^ r' * (1 + ‖w₁‖) ^ a' * (1 + ‖w₂‖) ^ b' := by
            gcongr <;> linarith [norm_nonneg w₁, norm_nonneg w₂]
        _ = (1 + ‖w₁‖) ^ (r' + a') * (1 + ‖w₂‖) ^ (r' + b') := by
            rw [mul_pow, pow_add, pow_add]; ring
        _ ≤ (1 + ‖w₁‖) ^ (r' + a' + b') * (1 + ‖w₂‖) ^ (r' + a' + b') :=
            mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg w₁]) (by omega))
              (pow_le_pow_right₀ (by linarith [norm_nonneg w₂]) (by omega))
              (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
  have h1_base := hint_s r a_e b_e
  have h1_int := h1_base.const_mul (ρ₀ ^ s)
  have h2_int := hint_s (r + s) a_e b_e
  have hsplit_eq : (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e *
        (ρ₀ ^ s + (‖q.1‖ + ‖q.2‖) ^ s)) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) =
      fun q ↦ ρ₀ ^ s * (((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e) *
          (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) +
        ((‖q.1‖ + ‖q.2‖) ^ (r + s) * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e) *
          (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖) := by funext ⟨w₁, w₂⟩; simp only [pow_add]; ring
  have htot_int : Integrable (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e *
        (ρ₀ ^ s + (‖q.1‖ + ‖q.2‖) ^ s)) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)) (volume.prod volume) := by
    rw [hsplit_eq]; exact h1_int.add h2_int
  refine ⟨htot_int, ?_⟩
  have hI1 := integral_sum_pow_monom_fourier_rescale_le z₀ hρ_pos hCF0 hB φ hCF_φ
    (r := r) (a := a_e) (b := b_e) (by omega) (by omega)
  have hI2 := integral_sum_pow_monom_fourier_rescale_le z₀ hρ_pos hCF0 hB φ hCF_φ
    (r := r + s) (a := a_e) (b := b_e) (by omega) (by omega)
  have hρ_exp : ∀ e : ℤ, -(N + d + 4 : ℤ) ≤ e → e ≤ e_top → ρ₀ ^ e ≤ K_ρ * ρ₀ ^ e_top :=
    fun e he_lo he_hi ↦ by
    let k_e : ℕ := Int.toNat (e_top - e)
    have hk_eq : (k_e : ℤ) = e_top - e := Int.toNat_of_nonneg (by omega)
    have he_top_le : e_top ≤ (Int.toNat e_top : ℤ) := Int.self_le_toNat e_top
    have he_id : ρ₀ ^ e = ρ₀⁻¹ ^ k_e * ρ₀ ^ e_top := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hρ_pos.ne']; congr 1; omega
    have hk_bd : ρ₀⁻¹ ^ k_e ≤ K_ρ :=
      (pow_le_pow_left₀ (by positivity) ((inv_anti₀ hρ_min hρ).trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ (le_max_left _ _) (by omega))
    rw [he_id]; exact mul_le_mul_of_nonneg_right hk_bd (zpow_nonneg hρ_pos.le _)
  have hρ_t1 : ρ₀ ^ s * ρ₀⁻¹ ^ (r + a_e + b_e) ≤ K_ρ * ρ₀ ^ e_top := by
    rw [inv_pow, ← zpow_natCast ρ₀ s, ← zpow_natCast ρ₀ (r + a_e + b_e), ← zpow_neg,
      ← zpow_add₀ hρ_pos.ne', ← sub_eq_add_neg]; exact hρ_exp _ (by omega) hs_lo
  have hρ_t2 : ρ₀⁻¹ ^ (r + s + a_e + b_e) ≤ K_ρ * ρ₀ ^ e_top := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]
    exact hρ_exp _ (by omega) (by dsimp only [e_top]; omega)
  have h2_le1 : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (N + d + 3) := pow_le_pow_right₀ one_le_two (by omega)
  have h2_le2 : (2 : ℝ) ^ (r + s + 1) ≤ (2 : ℝ) ^ (N + d + 3) :=
    pow_le_pow_right₀ one_le_two (by omega)
  change ∫ w₁, ∫ w₂, ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a_e * ‖w₂‖ ^ b_e *
      (ρ₀ ^ s + (‖w₁‖ + ‖w₂‖) ^ s)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖) ≤ _
  calc ∫ w₁, ∫ w₂, ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a_e * ‖w₂‖ ^ b_e *
          (ρ₀ ^ s + (‖w₁‖ + ‖w₂‖) ^ s)) * (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)
      = ρ₀ ^ s * (∫ w₁, ∫ w₂, ((‖w₁‖ + ‖w₂‖) ^ r * ‖w₁‖ ^ a_e * ‖w₂‖ ^ b_e) *
            (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) +
        (∫ w₁, ∫ w₂, ((‖w₁‖ + ‖w₂‖) ^ (r + s) * ‖w₁‖ ^ a_e * ‖w₂‖ ^ b_e) *
          (‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖)) := by
        rw [← integral_prod _ htot_int, hsplit_eq, integral_add h1_int h2_int, integral_const_mul,
          integral_prod _ h1_base, integral_prod _ h2_int]
    _ ≤ ρ₀ ^ s * ((2 : ℝ) ^ (r + 1) * ρ₀⁻¹ ^ (r + a_e + b_e) * (C_F * B_φ) ^ 2) +
          (2 : ℝ) ^ (r + s + 1) * ρ₀⁻¹ ^ (r + s + a_e + b_e) * (C_F * B_φ) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (r + 1) * (ρ₀ ^ s * ρ₀⁻¹ ^ (r + a_e + b_e)) * (C_F * B_φ) ^ 2 +
          (2 : ℝ) ^ (r + s + 1) * ρ₀⁻¹ ^ (r + s + a_e + b_e) * (C_F * B_φ) ^ 2 := by ring
    _ ≤ (2 : ℝ) ^ (N + d + 3) * (K_ρ * ρ₀ ^ e_top) * (C_F * B_φ) ^ 2 +
          (2 : ℝ) ^ (N + d + 3) * (K_ρ * ρ₀ ^ e_top) * (C_F * B_φ) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2 := by
        rw [show N + d + 4 = (N + d + 3) + 1 by omega, pow_succ]; ring

/-- Global `C^N` regularity and on-support (`‖z - z₀‖ ≤ 2c ρ₀`) uniform `C^N` bound for the
Weyl sandwich remainder `R z = weylSandwich ψ a ψ z - ψ z * ψ z * a z`. -/
private theorem weylSandwich_on_support_deriv_bound {n : ℕ} {c : ℝ} (hc : 0 < c) (d N : ℕ)
    {C_F : ℝ} (hCF0 : 0 ≤ C_F) {a : CoordinateSpace (n + n) → ℂ} {z₀ : CoordinateSpace (n + n)}
    {ρ_min ρ₀ M_a B_φ : ℝ} (hρ_min : 0 < ρ_min) (hρ : ρ_min ≤ ρ₀) (hM : 0 ≤ M_a) (hB : 0 ≤ B_φ)
    (ha : ContDiff ℝ ((max (N + 2) d : ℕ) : ℕ∞) a)
    (ha_m : ∀ m ≤ N + 2, ∀ y,
      ‖iteratedFDeriv ℝ m a y‖ ≤
        if m < d then ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) else M_a)
    {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (ha_poly : ∀ m ≤ N + 2, ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ A₀ * (1 + ‖y‖) ^ d)
    {φ : 𝓢(CoordinateSpace (n + n), ℂ)}
    (hCF_φ : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ (N + d + 2) * ‖𝓕 φ ξ‖ ≤ C_F * B_φ) :
    let ψ := schwartzRescaleBump z₀ (lt_of_lt_of_le hρ_min hρ) φ
    let R := fun z ↦ weylSandwich ψ a ψ z - ψ z * ψ z * a z
    let e_top : ℤ := max ((d : ℤ) - 4) (-2)
    let K_ρ : ℝ := (max 1 ρ_min⁻¹) ^ (N + d + 4 + Int.toNat e_top)
    ContDiff ℝ N R ∧
    (∀ k ≤ N, ∀ z, ‖z - z₀‖ ≤ 2 * c * ρ₀ →
      ‖iteratedFDeriv ℝ k R z‖ ≤
        ((2 : ℝ) ^ N * (2 * π + 1) ^ N *
          (((d : ℝ) + 1) * (2 * (2 * c + 1)) ^ d * (π ^ 2 + 2 * π + 1) *
            (2 : ℝ) ^ (N + d + 4) * K_ρ) * C_F ^ 2) *
          M_a * B_φ ^ 2 * ρ₀ ^ e_top) := by
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ
  let ψ := schwartzRescaleBump z₀ hρ_pos φ
  let e_top : ℤ := max ((d : ℤ) - 4) (-2)
  let K_ρ : ℝ := (max 1 ρ_min⁻¹) ^ (N + d + 4 + Int.toNat e_top)
  let C_a_on : ℝ := ((d : ℝ) + 1) * (2 * (2 * c + 1)) ^ d
  let μ_p : Measure ((CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ) :=
    (volume.prod volume).prod (volume.restrict (Set.Icc (0 : ℝ) 1))
  have hIcc_ae : ∀ᵐ p ∂μ_p, p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)]
    exact .of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have haN2 : ContDiff ℝ ((N + 2 : ℕ) : ℕ∞) a := ha.of_le (by norm_cast; omega)
  obtain ⟨hR_cd, hR_fd⟩ := weylSandwich_rem_contDiff_and_fd d N hA₀ haN2 ha_poly ψ
  refine ⟨hR_cd, fun k hk z hz ↦ ?_⟩
  rw [hR_fd k hk z]
  let s_exp : ℕ → ℕ := fun m ↦ if m < d then d - m else 0
  have ha_on : ∀ m ≤ N + 2, ∀ (w₁ w₂ : CoordinateSpace (n + n)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 →
      ‖iteratedFDeriv ℝ m a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖ ≤
        C_a_on * M_a * (ρ₀ ^ s_exp m + (‖w₁‖ + ‖w₂‖) ^ s_exp m) := by
    intro m hm w₁ w₂ t ht
    have htv_le : ‖t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁))‖ ≤ ‖w₁‖ + ‖w₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul ht.2 (norm_half_sympJ_sub_le w₁ w₂) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    have h := ha_m m hm (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))
    dsimp only [s_exp]
    split_ifs at h ⊢ with hm_d
    · have hdist : ρ₀ + ‖z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)) - z₀‖ ≤
          (2 * c + 1) * ρ₀ + (‖w₁‖ + ‖w₂‖) := by
        have htri : ‖z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)) - z₀‖ ≤
            ‖z - z₀‖ + ‖t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁))‖ := by
          rw [show z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)) - z₀ =
            (z - z₀) + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)) by module]
          exact norm_add_le _ _
        linarith
      have hpow1 := add_pow_le_two_pow_mul (show 0 ≤ (2 * c + 1) * ρ₀ by positivity)
        (show 0 ≤ ‖w₁‖ + ‖w₂‖ by positivity) (d - m)
      have h2c_ge1 : (1 : ℝ) ≤ 2 * c + 1 := by linarith
      calc ‖iteratedFDeriv ℝ m a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖
          ≤ ((d : ℝ) + 1) * M_a * ((2 * c + 1) * ρ₀ + (‖w₁‖ + ‖w₂‖)) ^ (d - m) :=
            h.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hdist (d - m)) (by positivity))
        _ ≤ ((d : ℝ) + 1) * M_a * ((2 : ℝ) ^ (d - m) * (((2 * c + 1) * ρ₀) ^ (d - m) +
              (‖w₁‖ + ‖w₂‖) ^ (d - m))) := by gcongr
        _ ≤ ((d : ℝ) + 1) * M_a * ((2 : ℝ) ^ (d - m) * ((2 * c + 1) ^ (d - m) *
              (ρ₀ ^ (d - m) + (‖w₁‖ + ‖w₂‖) ^ (d - m)))) := by
            gcongr; rw [mul_pow, mul_add]; gcongr
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ h2c_ge1)
        _ = ((d : ℝ) + 1) * (2 * (2 * c + 1)) ^ (d - m) * M_a *
              (ρ₀ ^ (d - m) + (‖w₁‖ + ‖w₂‖) ^ (d - m)) := by rw [mul_pow]; ring
        _ ≤ C_a_on * M_a * (ρ₀ ^ (d - m) + (‖w₁‖ + ‖w₂‖) ^ (d - m)) := by
            have hbase1 : (1 : ℝ) ≤ 2 * (2 * c + 1) := by linarith
            dsimp only [C_a_on]; gcongr; omega
    · rw [pow_zero, pow_zero]
      have hCa1 : 1 ≤ C_a_on := by
        have hpow_ge1 : (1 : ℝ) ≤ (2 * (2 * c + 1)) ^ d := one_le_pow₀ (by linarith)
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        dsimp only [C_a_on]; nlinarith
      nlinarith
  let P_piece : ℕ → ℕ → ℕ → ℕ → CoordinateSpace (n + n) × CoordinateSpace (n + n) → ℝ :=
    fun r a_e b_e s q ↦ ((‖q.1‖ + ‖q.2‖) ^ r * ‖q.1‖ ^ a_e * ‖q.2‖ ^ b_e *
      (ρ₀ ^ s + (‖q.1‖ + ‖q.2‖) ^ s)) * (‖𝓕 ψ q.1‖ * ‖𝓕 ψ q.2‖)
  let G_on : CoordinateSpace (n + n) → CoordinateSpace (n + n) → ℝ := fun w₁ w₂ ↦
    ‖𝓕 ψ w₁‖ * ‖𝓕 ψ w₂‖ *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * π * (‖w₁‖ + ‖w₂‖)) ^ i *
        (C_a_on * M_a *
          ((π * ‖w₁‖ * ‖w₂‖) ^ 2 * (ρ₀ ^ s_exp (k - i) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i)) +
            2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) *
              (ρ₀ ^ s_exp (k - i + 1) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i + 1)) +
            (‖w₁‖ + ‖w₂‖) ^ 2 *
              (ρ₀ ^ s_exp (k - i + 2) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i + 2))))
  let T : ℕ → CoordinateSpace (n + n) × CoordinateSpace (n + n) → ℝ := fun i q ↦
    (k.choose i : ℝ) * (2 * π) ^ i * C_a_on * M_a *
      (π ^ 2 * P_piece i 2 2 (s_exp (k - i)) q +
        2 * π * P_piece (i + 1) 1 1 (s_exp (k - i + 1)) q +
        P_piece (i + 2) 0 0 (s_exp (k - i + 2)) q)
  have hG_sum : Function.uncurry G_on = fun q ↦ ∑ i ∈ Finset.range (k + 1), T i q := by
    funext ⟨w₁, w₂⟩; simp only [Function.uncurry, G_on, T, P_piece, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, pow_succ, pow_add, pow_two, pow_one, pow_zero]; ring
  have hT_int_and_le : ∀ i ∈ Finset.range (k + 1),
      Integrable (T i) (volume.prod volume) ∧
      ∫ q, T i q ∂(volume.prod volume) ≤
        (k.choose i : ℝ) * ((2 * π + 1) ^ N * C_a_on * M_a *
          (π ^ 2 + 2 * π + 1) * ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top *
            (C_F * B_φ) ^ 2)) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    obtain ⟨hi0, hl0⟩ := weylSandwich_rem_piece_bound d N hρ_min hρ hCF0 hB hCF_φ
      (r := i) (a_e := 2) (b_e := 2) (s := s_exp (k - i))
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
    obtain ⟨hi1, hl1⟩ := weylSandwich_rem_piece_bound d N hρ_min hρ hCF0 hB hCF_φ
      (r := i + 1) (a_e := 1) (b_e := 1) (s := s_exp (k - i + 1))
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
    obtain ⟨hi2, hl2⟩ := weylSandwich_rem_piece_bound d N hρ_min hρ hCF0 hB hCF_φ
      (r := i + 2) (a_e := 0) (b_e := 0) (s := s_exp (k - i + 2))
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
      (by dsimp only [s_exp]; split_ifs <;> omega) (by dsimp only [s_exp]; split_ifs <;> omega)
    refine ⟨(((hi0.const_mul (π ^ 2)).add (hi1.const_mul (2 * π))).add hi2).const_mul _, ?_⟩
    have h2pi_i : (2 * π) ^ i ≤ (2 * π + 1) ^ N :=
      (pow_le_pow_left₀ (by positivity) (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith [Real.pi_pos]) (by omega))
    have hρ_etop : 0 ≤ ρ₀ ^ e_top := zpow_nonneg hρ_pos.le _
    calc ∫ q, T i q ∂(volume.prod volume)
        = (k.choose i : ℝ) * (2 * π) ^ i * C_a_on * M_a *
            (π ^ 2 * (∫ w₁, ∫ w₂, P_piece i 2 2 (s_exp (k - i)) (w₁, w₂)) +
              2 * π * (∫ w₁, ∫ w₂, P_piece (i + 1) 1 1 (s_exp (k - i + 1)) (w₁, w₂)) +
              ∫ w₁, ∫ w₂, P_piece (i + 2) 0 0 (s_exp (k - i + 2)) (w₁, w₂)) := by
          dsimp only [T]; rw [integral_const_mul]; congr 1
          rw [integral_add
              (f := fun q ↦ π ^ 2 * P_piece i 2 2 (s_exp (k - i)) q +
                2 * π * P_piece (i + 1) 1 1 (s_exp (k - i + 1)) q)
              (g := P_piece (i + 2) 0 0 (s_exp (k - i + 2)))
              ((hi0.const_mul _).add (hi1.const_mul _)) hi2,
            integral_add
              (f := fun q ↦ π ^ 2 * P_piece i 2 2 (s_exp (k - i)) q)
              (g := fun q ↦ 2 * π * P_piece (i + 1) 1 1 (s_exp (k - i + 1)) q)
              (hi0.const_mul _) (hi1.const_mul _),
            integral_const_mul, integral_const_mul,
            integral_prod (P_piece i 2 2 (s_exp (k - i))) hi0,
            integral_prod (P_piece (i + 1) 1 1 (s_exp (k - i + 1))) hi1,
            integral_prod (P_piece (i + 2) 0 0 (s_exp (k - i + 2))) hi2]
      _ ≤ (k.choose i : ℝ) * (2 * π + 1) ^ N * C_a_on * M_a *
            (π ^ 2 * ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2) +
              2 * π * ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2) +
              ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2)) := by gcongr
      _ = _ := by ring
  have hG_int : Integrable (Function.uncurry G_on) (volume.prod volume) := by
    rw [hG_sum]; exact integrable_finsetSum _ fun i hi ↦ (hT_int_and_le i hi).1
  have hdom_p : Integrable
      (fun p : (CoordinateSpace (n + n) × CoordinateSpace (n + n)) × ℝ ↦
        Function.uncurry G_on p.1 * (1 : ℝ)) μ_p := hG_int.mul_prod (integrable_const 1)
  calc ‖∫ p, iteratedFDeriv ℝ k (weylRemKernel a ψ p) z ∂μ_p‖
      ≤ ∫ p, ‖iteratedFDeriv ℝ k (weylRemKernel a ψ p) z‖ ∂μ_p := norm_integral_le_integral_norm _
    _ ≤ ∫ p, Function.uncurry G_on p.1 * (1 : ℝ) ∂μ_p := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_p ?_
        filter_upwards [hIcc_ae] with ⟨⟨w₁, w₂⟩, t⟩ ht; rw [mul_one]
        refine (weylRemKernel_deriv_pt N haN2 ψ ((w₁, w₂), t) ht hk z).trans ?_
        dsimp only [Function.uncurry, G_on]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ ?_) (by positivity)
        rw [Finset.mem_range] at hi
        have h0 := ha_on (k - i) (by omega) w₁ w₂ t ht
        have h1 := ha_on (k - i + 1) (by omega) w₁ w₂ t ht
        have h2 := ha_on (k - i + 2) (by omega) w₁ w₂ t ht
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_bd : (π * ‖w₁‖ * ‖w₂‖) ^ 2 *
              ‖iteratedFDeriv ℝ (k - i) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖ +
            2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) *
              ‖iteratedFDeriv ℝ (k - i + 1) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖ +
            (‖w₁‖ + ‖w₂‖) ^ 2 *
              ‖iteratedFDeriv ℝ (k - i + 2) a (z + t • ((1 / 2 : ℝ) • sympJ n (w₂ - w₁)))‖ ≤
            (π * ‖w₁‖ * ‖w₂‖) ^ 2 *
              (C_a_on * M_a * (ρ₀ ^ s_exp (k - i) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i))) +
            2 * (π * ‖w₁‖ * ‖w₂‖) * (‖w₁‖ + ‖w₂‖) *
              (C_a_on * M_a * (ρ₀ ^ s_exp (k - i + 1) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i + 1))) +
            (‖w₁‖ + ‖w₂‖) ^ 2 *
              (C_a_on * M_a * (ρ₀ ^ s_exp (k - i + 2) + (‖w₁‖ + ‖w₂‖) ^ s_exp (k - i + 2))) := by
          gcongr
        exact hsum_bd.trans_eq (by ring)
    _ = ∑ i ∈ Finset.range (k + 1), ∫ q, T i q ∂(volume.prod volume) := by
        dsimp only [μ_p]
        rw [integral_prod_mul (f := Function.uncurry G_on) (g := fun _ : ℝ ↦ (1 : ℝ)),
          integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one, mul_one, hG_sum]
        exact integral_finsetSum _ fun i hi ↦ (hT_int_and_le i hi).1
    _ ≤ (2 : ℝ) ^ k * ((2 * π + 1) ^ N * C_a_on * M_a * (π ^ 2 + 2 * π + 1) *
          ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2)) := by
        refine (Finset.sum_le_sum fun i hi ↦ (hT_int_and_le i hi).2).trans_eq ?_
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; norm_cast
    _ ≤ (2 : ℝ) ^ N * ((2 * π + 1) ^ N * C_a_on * M_a * (π ^ 2 + 2 * π + 1) *
          ((2 : ℝ) ^ (N + d + 4) * K_ρ * ρ₀ ^ e_top * (C_F * B_φ) ^ 2)) := by
        gcongr; exact one_le_two
    _ = _ := by dsimp only [C_a_on, K_ρ, e_top]; rw [mul_pow]; ring

end WeylSandwichBounds

public section

/-- **Scale-`ρ₀` Weyl sandwich localization error bound for general symbol order and decay.**
For a symbol `a ∈ C^{max (N + 2) d}` satisfying scale-`ρ₀` derivative bounds
`‖D^j a(z₀)‖ ≤ M_a ρ₀^(d - j)` for `j < d` and global bounds `‖D^j a‖ ≤ M_a` for
`d ≤ j ≤ max (N + 2) d` (with `0 < ρ_min ≤ ρ₀`), and a scale-`ρ₀` bump
`ψ(z) = φ(ρ₀⁻¹ (z - z₀))` supported in `B(z₀, c ρ₀)`, the remainder
`R = (ψ #_W a #_W ψ) - ψ² a` is `C^N` with:
- On-support (`‖z - z₀‖ ≤ 2c ρ₀`): `‖D^k R z‖ ≤ C_on M_a B_φ² ρ₀^(max (d - 4) (-2))`.
- Off-support (`2c ρ₀ ≤ ‖z - z₀‖`): `‖D^k R z‖ ≤ C_off M_a B_φ² (1 + ‖z - z₀‖)^(-q)`. -/
theorem exists_weylSandwich_sub_mul_sq_bounds (n : ℕ) {c : ℝ} (hc : 0 < c)
    (d N : ℕ) {ρ_min : ℝ} (hρ_min : 0 < ρ_min) (q : ℝ) :
    ∃ (K : ℕ) (C_on C_off : ℝ), 0 ≤ C_on ∧ 0 ≤ C_off ∧
      ∀ (a : CoordinateSpace (n + n) → ℂ) (z₀ : CoordinateSpace (n + n))
        (ρ₀ M_a B_φ : ℝ) (hρ : ρ_min ≤ ρ₀) (φ : 𝓢(CoordinateSpace (n + n), ℂ)),
        0 ≤ M_a → 0 ≤ B_φ →
        ContDiff ℝ ((max (N + 2) d : ℕ) : ℕ∞) a →
        (∀ j < d, ‖iteratedFDeriv ℝ j a z₀‖ ≤ M_a * ρ₀ ^ (d - j)) →
        (∀ j, d ≤ j → j ≤ max (N + 2) d → ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M_a) →
        (∀ z, c < ‖z‖ → φ z = 0) →
        (∀ k ≤ K, ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ B_φ) →
        let ψ := schwartzRescaleBump z₀ (lt_of_lt_of_le hρ_min hρ) φ
        let R := fun z ↦ weylSandwich ψ a ψ z - ψ z * ψ z * a z
        ContDiff ℝ N R ∧
        (∀ k ≤ N, ∀ z, ‖z - z₀‖ ≤ 2 * c * ρ₀ →
          ‖iteratedFDeriv ℝ k R z‖ ≤
            C_on * M_a * B_φ ^ 2 * ρ₀ ^ (max ((d : ℤ) - 4) (-2))) ∧
        (∀ k ≤ N, ∀ z, 2 * c * ρ₀ ≤ ‖z - z₀‖ →
          ‖iteratedFDeriv ℝ k R z‖ ≤
            C_off * M_a * B_φ ^ 2 * (1 + ‖z - z₀‖) ^ (-q)) := by
  obtain ⟨K_on, C_F, hCF0, hCF⟩ :=
    exists_integral_fourier_moment_of_support_subset n hc (N + d + 2)
  let M_off : ℕ := max (4 * n + N) (d + Nat.ceil q)
  have hMoff_lo : 4 * n + N ≤ M_off := le_max_left _ _
  have hMoff_hi : d + Nat.ceil q ≤ M_off := le_max_right _ _
  have hKoff_ex : ∀ j ≤ N, ∃ K_j C_j, 0 ≤ C_j ∧
      ∀ (g : 𝓢(CoordinateSpace (n + n), ℂ)) (Bg : ℝ),
        0 ≤ Bg → (∀ q, 2 * c < ‖q‖ → g q = 0) →
        (∀ r ≤ K_j, ∀ q, ‖iteratedFDeriv ℝ r g q‖ ≤ Bg) →
        ∀ ξ : CoordinateSpace (n + n),
          (1 + ‖ξ‖) ^ M_off *
            ‖iteratedFDeriv ℝ j (𝓕 g : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ ≤ C_j * Bg :=
    fun j _ ↦ exists_fourier_deriv_decay_of_support_subset (E := CoordinateSpace (n + n))
      (by linarith : 0 < 2 * c) M_off j
  choose K_off C_off_j hC_off_j0 hC_off_j using hKoff_ex
  let K_off_max : ℕ := (Finset.range (N + 1)).sup (fun j ↦ if h : j ≤ N then K_off j h else 0)
  let C_off_max : ℝ := ∑ j ∈ Finset.range (N + 1), if h : j ≤ N then C_off_j j h else 0
  have hC_off_max0 : 0 ≤ C_off_max := Finset.sum_nonneg fun j _ ↦ by
    split_ifs with h <;> [exact hC_off_j0 j h; exact le_rfl]
  let K_ρ : ℝ := (max 1 ρ_min⁻¹) ^ (N + d + 4 + Int.toNat (max ((d : ℤ) - 4) (-2)))
  let C_on : ℝ := (2 : ℝ) ^ N * (2 * π + 1) ^ N * (((d : ℝ) + 1) * (2 * (2 * c + 1)) ^ d *
    (π ^ 2 + 2 * π + 1) * (2 : ℝ) ^ (N + d + 4) * K_ρ) * C_F ^ 2
  let volC : ℝ := (volume (closedBall (0 : CoordinateSpace (n + n)) c)).toReal
  let q_nat : ℕ := Nat.ceil q
  let C_off : ℝ := (2 : ℝ) ^ (2 * n) * volC * ((2 : ℝ) ^ N * (2 : ℝ) ^ N *
    (((d : ℝ) + 1) * ((2 * c)⁻¹ + 2) ^ d * (max 1 (2 * c * ρ_min)⁻¹) ^ N +
      (2 * c * ρ_min)⁻¹ ^ d) *
    (2 : ℝ) ^ K_off_max * C_off_max * (max 1 ρ_min⁻¹) ^ (M_off - 4 * n)) *
    ((1 + (2 * c * ρ_min)⁻¹) ^ q_nat * (2 * c * ρ_min)⁻¹ ^ (M_off - d - q_nat))
  have hvolC0 : 0 ≤ volC := ENNReal.toReal_nonneg
  refine ⟨max K_on K_off_max, C_on, C_off, by positivity, by positivity,
    fun a z₀ ρ₀ M_a B_φ hρ φ hM hB ha hbase htop hsupp hderiv ↦ ?_⟩
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le hρ_min hρ
  let ψ := schwartzRescaleBump z₀ hρ_pos φ
  let R := fun z ↦ weylSandwich ψ a ψ z - ψ z * ψ z * a z
  have ha_m_bd : ∀ m ≤ N + 2, ∀ y,
      ‖iteratedFDeriv ℝ m a y‖ ≤
        if m < d then ((d : ℝ) + 1) * M_a * (ρ₀ + ‖y - z₀‖) ^ (d - m) else M_a := fun m hm y ↦ by
    split_ifs with hm_d
    · exact norm_iteratedFDeriv_le_of_base_and_top_of_order hρ_pos.le hM ha hbase htop hm_d y
    · exact htop m (by omega) (le_trans hm (le_max_left _ _)) y
  let A₀ : ℝ := ((d : ℝ) + 1) * M_a * (1 + ρ₀ + ‖z₀‖) ^ d
  have ha_poly_all : ∀ m ≤ N + 2, ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ A₀ * (1 + ‖y‖) ^ d :=
    fun m hm y ↦ by
    have h1y : (1 : ℝ) ≤ (1 + ‖y‖) ^ d := one_le_pow₀ (by linarith [norm_nonneg y])
    have h1ρ : (1 : ℝ) ≤ (1 + ρ₀ + ‖z₀‖) ^ d := one_le_pow₀ (by linarith [hρ_pos, norm_nonneg z₀])
    have h := ha_m_bd m hm y
    split_ifs at h with hm_d
    · have htri : ρ₀ + ‖y - z₀‖ ≤ (1 + ρ₀ + ‖z₀‖) * (1 + ‖y‖) := by
        have := norm_sub_le y z₀; nlinarith [hρ_pos, norm_nonneg y, norm_nonneg z₀]
      have h1prod : (1 : ℝ) ≤ (1 + ρ₀ + ‖z₀‖) * (1 + ‖y‖) := by
        nlinarith [hρ_pos, norm_nonneg y, norm_nonneg z₀]
      calc ‖iteratedFDeriv ℝ m a y‖
          ≤ ((d : ℝ) + 1) * M_a * ((1 + ρ₀ + ‖z₀‖) * (1 + ‖y‖)) ^ (d - m) :=
            h.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) htri (d - m)) (by positivity))
        _ ≤ ((d : ℝ) + 1) * M_a * ((1 + ρ₀ + ‖z₀‖) * (1 + ‖y‖)) ^ d := by gcongr; omega
        _ = A₀ * (1 + ‖y‖) ^ d := by dsimp only [A₀]; rw [mul_pow]; ring
    · have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      calc ‖iteratedFDeriv ℝ m a y‖ ≤ M_a := h
        _ ≤ ((d : ℝ) + 1) * M_a * 1 * 1 := by nlinarith
        _ ≤ A₀ * (1 + ‖y‖) ^ d := by dsimp only [A₀]; gcongr
  have ha_poly0 : ∀ y, ‖a y‖ ≤ A₀ * (1 + ‖y‖) ^ d := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero] using ha_poly_all 0 (by omega) y
  have hCF_φ : ∫ ξ : CoordinateSpace (n + n), (1 + ‖ξ‖) ^ (N + d + 2) * ‖𝓕 φ ξ‖ ≤ C_F * B_φ :=
    hCF φ B_φ hB hsupp (fun r hr ↦ hderiv r (hr.trans (le_max_left _ _)))
  obtain ⟨hR_cd, hR_on⟩ := weylSandwich_on_support_deriv_bound hc d N hCF0 hρ_min hρ hM hB ha
    ha_m_bd (by dsimp only [A₀]; positivity) ha_poly_all hCF_φ
  refine ⟨hR_cd, hR_on, fun k hk z hz ↦ ?_⟩
  have hψ_zero_nhds : R =ᶠ[𝓝 z] weylSandwich ψ a ψ := by
    refine Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).mem_nhds
        (by nlinarith : c * ρ₀ < ‖z - z₀‖)) fun w hw ↦ ?_
    have hψw : ψ w = 0 := by
      rw [show ψ w = φ (ρ₀⁻¹ • (w - z₀)) from schwartzRescaleBump_apply z₀ hρ_pos φ w]
      refine hsupp _ ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, lt_div_iff₀ hρ_pos]
      exact hw
    simp [R, hψw]
  rw [(hψ_zero_nhds.iteratedFDeriv ℝ k).eq_of_nhds]
  have hCoff_unif : ∀ j ≤ N, ∀ (g : 𝓢(CoordinateSpace (n + n), ℂ)) (Bg : ℝ),
      0 ≤ Bg → (∀ q, 2 * c < ‖q‖ → g q = 0) →
      (∀ r ≤ K_off_max, ∀ q, ‖iteratedFDeriv ℝ r g q‖ ≤ Bg) →
      ∀ ξ : CoordinateSpace (n + n),
        (1 + ‖ξ‖) ^ M_off *
          ‖iteratedFDeriv ℝ j (𝓕 g : 𝓢(CoordinateSpace (n + n), ℂ)) ξ‖ ≤ C_off_max * Bg := by
    intro j hj g Bg hBg hsg hdg ξ
    have hmem : j ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have hKj_le : K_off j hj ≤ K_off_max := by
      simpa [hj] using Finset.le_sup (f := fun i ↦ if h : i ≤ N then K_off i h else 0) hmem
    have hCj_le : C_off_j j hj ≤ C_off_max := by
      simpa [hj] using Finset.single_le_sum (f := fun i ↦ if h : i ≤ N then C_off_j i h else 0)
        (fun i _ ↦ by split_ifs with h <;> [exact hC_off_j0 i h; exact le_rfl]) hmem
    exact (hC_off_j j hj g Bg hBg hsg (fun r hr ↦ hdg r (hr.trans hKj_le)) ξ).trans
      (mul_le_mul_of_nonneg_right hCj_le hBg)
  exact weylSandwich_off_support_deriv_bound hc d N M_off q hMoff_lo hMoff_hi hC_off_max0
    hCoff_unif hρ_min hρ hM hB ha (fun m hm y ↦ ha_m_bd m (by omega) y) ha_poly0 hsupp
    (fun r hr ↦ hderiv r (hr.trans (le_max_right _ _))) hk hz

end

end PaperLib.Analysis.PseudodifferentialHyperbolic
