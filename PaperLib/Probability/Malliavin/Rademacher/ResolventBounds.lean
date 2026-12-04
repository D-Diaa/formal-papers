module

public import PaperLib.Probability.Malliavin.Rademacher.WalshBasis
public import PaperLib.Probability.Malliavin.Rademacher.MehlerCoupling

/-!
# Discrete Rademacher Malliavin Calculus: Resolvent Identification and Stein-Weight Bounds

Identification of the pseudo-inverse Ornstein–Uhlenbeck gradient operators `-D_k L⁻¹` and
`D_l(-D_k L⁻¹)` with the Mehler resolvents `rademacherResolvent1` (`R₁`) and
`rademacherResolvent2` (`R₂`), resulting `L⁴` contraction bounds, discrete gradient sum, product,
and absolute-value Lipschitz rules, and the finite-truncation Stein-weight gradient `L²` bound.

All theorems rely only on standard Lean axioms.

## Main results

* `PaperLib.ProbabilityTheory.neg_rademacherGrad_pseudoInvOU_ae_eq_resolvent1`,
  `PaperLib.ProbabilityTheory.rademacherGrad2_neg_pseudoInvOU_ae_eq_resolvent2`: almost-everywhere
  identifications `-D_k L⁻¹ F = R₁(D_k F)` and `D_l(-D_k L⁻¹ F) = R₂(D_l D_k F)`.
* `PaperLib.ProbabilityTheory.memLp_neg_rademacherGrad_pseudoInvOU_four`,
  `PaperLib.ProbabilityTheory.integral_neg_rademacherGrad_pseudoInvOU_pow_four_le`,
  `PaperLib.ProbabilityTheory.memLp_rademacherGrad2_neg_pseudoInvOU_four`,
  `PaperLib.ProbabilityTheory.integral_rademacherGrad2_neg_pseudoInvOU_pow_four_le`: `L⁴`
  membership and fourth-moment contraction bounds for `-D_k L⁻¹ F` and `D_l(-D_k L⁻¹ F)`.
* `PaperLib.ProbabilityTheory.rademacherGrad_sum`,
  `PaperLib.ProbabilityTheory.rademacherGrad_mul_of_eq_one_or_neg_one`,
  `PaperLib.ProbabilityTheory.abs_rademacherGrad_abs_le`: finite-sum linearity, Rademacher product
  rule with diagonal correction, and absolute-value Lipschitz bound for `rademacherGrad`.
* `PaperLib.ProbabilityTheory.integral_rademacherGrad_sum_steinWeight_sq_le`: finite-truncation
  `L²` bound for `D_l (∑ k ∈ s, D_k F * (-D_k L⁻¹ F))`.

## References

* P. Eichelsbacher, B. Rednoß, C. Thäle, and G. Zheng, *A simplified second-order Gaussian
  Poincaré inequality in discrete setting with applications*, Ann. Inst. H. Poincaré Probab. Stat.
  59(1), 271–302 (2023).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Resolvent Identification via Walsh–Rademacher Chaos Expansion -/

/-- Almost-everywhere identification of `-D_k L⁻¹ F` with the first Mehler resolvent
`rademacherResolvent1 p (D_k F)` for mean-zero `F ∈ L²(rademacherSeqLaw p)`. -/
theorem neg_rademacherGrad_pseudoInvOU_ae_eq_resolvent1 {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k : ℕ) :
    (fun x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x) =ᵐ[rademacherSeqLaw p]
      rademacherResolvent1 p (rademacherGrad p k F) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hL_mem : MemLp (rademacherPseudoInvOU p F) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp (inRademacherSobolev_rademacherPseudoInvOU hp hF)).1
  have h1 : MemLp (fun x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x) 2
      (rademacherSeqLaw p) :=
    (memLp_rademacherGrad hp k hL_mem).neg
  have hDkF : MemLp (rademacherGrad p k F) 2 (rademacherSeqLaw p) :=
    memLp_rademacherGrad hp k hF
  have h2 : MemLp (rademacherResolvent1 p (rademacherGrad p k F)) 2 (rademacherSeqLaw p) :=
    memLp_rademacherResolvent1_two hpIcc hDkF
  refine ae_eq_of_forall_integral_rademacherWalsh_mul_eq hp h1 h2 fun S ↦ ?_
  rw [integral_rademacherWalsh_mul_neg_rademacherGrad_pseudoInvOU hp hF hmean k S]
  simp_rw [rademacherWalsh_apply]
  exact (integral_mul_rademacherResolvent1_prod_stdCoord hp S hDkF).symm

/-- Almost-everywhere identification of `D_l(-D_k L⁻¹ F)` with the second Mehler resolvent
`rademacherResolvent2 p (D_l D_k F)` for mean-zero `F ∈ L²(rademacherSeqLaw p)`. -/
theorem rademacherGrad2_neg_pseudoInvOU_ae_eq_resolvent2 {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (l k : ℕ) :
    rademacherGrad p l (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y) =ᵐ[
        rademacherSeqLaw p]
      rademacherResolvent2 p (rademacherGrad2 p l k F) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hL_mem : MemLp (rademacherPseudoInvOU p F) 2 (rademacherSeqLaw p) :=
    ((inRademacherSobolev_iff p _).mp (inRademacherSobolev_rademacherPseudoInvOU hp hF)).1
  have h1 : MemLp
      (rademacherGrad p l (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y)) 2
      (rademacherSeqLaw p) :=
    memLp_rademacherGrad hp l (memLp_rademacherGrad hp k hL_mem).neg
  have hD2F : MemLp (rademacherGrad2 p l k F) 2 (rademacherSeqLaw p) := by
    rw [rademacherGrad2_def]
    exact memLp_rademacherGrad hp l (memLp_rademacherGrad hp k hF)
  have h2 : MemLp (rademacherResolvent2 p (rademacherGrad2 p l k F)) 2 (rademacherSeqLaw p) :=
    memLp_rademacherResolvent2_two hpIcc hD2F
  refine ae_eq_of_forall_integral_rademacherWalsh_mul_eq hp h1 h2 fun S ↦ ?_
  rw [integral_rademacherWalsh_mul_rademacherGrad2_neg_pseudoInvOU hp hF hmean l k S]
  simp_rw [rademacherWalsh_apply]
  exact (integral_mul_rademacherResolvent2_prod_stdCoord hp S hD2F).symm

/-! ### 2. Fourth-Moment Resolvent Contractions -/

/-- Fourth-moment membership of `-D_k L⁻¹ F` whenever `D_k F ∈ L⁴(rademacherSeqLaw p)`. -/
theorem memLp_neg_rademacherGrad_pseudoInvOU_four {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k : ℕ)
    (hD : MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p)) :
    MemLp (fun x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x) 4 (rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  exact (memLp_rademacherResolvent1_four hpIcc hD).ae_eq
    (neg_rademacherGrad_pseudoInvOU_ae_eq_resolvent1 hp hF hmean k).symm

/-- `L⁴` contraction bound `∫ (-D_k L⁻¹ F)⁴ ≤ ∫ (D_k F)⁴` for mean-zero `F ∈ L²`. -/
theorem integral_neg_rademacherGrad_pseudoInvOU_pow_four_le {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0) (k : ℕ)
    (hD : MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p)) :
    ∫ x, (-rademacherGrad p k (rademacherPseudoInvOU p F) x) ^ 4 ∂(rademacherSeqLaw p) ≤
      ∫ x, (rademacherGrad p k F x) ^ 4 ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hae := neg_rademacherGrad_pseudoInvOU_ae_eq_resolvent1 hp hF hmean k
  rw [integral_congr_ae (hae.mono fun _ hx ↦ congrArg (· ^ 4) hx)]
  exact integral_rademacherResolvent1_pow_four_le hpIcc hD

/-- Fourth-moment membership of `D_l(-D_k L⁻¹ F)` whenever `D_l D_k F ∈ L⁴(rademacherSeqLaw p)`. -/
theorem memLp_rademacherGrad2_neg_pseudoInvOU_four {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (l k : ℕ) (hD : MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p)) :
    MemLp (rademacherGrad p l (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y)) 4
      (rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  exact (memLp_rademacherResolvent2_four hpIcc hD).ae_eq
    (rademacherGrad2_neg_pseudoInvOU_ae_eq_resolvent2 hp hF hmean l k).symm

/-- Sharp fourth-moment contraction bound `∫ (D_l(-D_k L⁻¹ F))⁴ ≤ (1 / 16) ∫ (D_l D_k F)⁴`. -/
theorem integral_rademacherGrad2_neg_pseudoInvOU_pow_four_le {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (l k : ℕ) (hD : MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p)) :
    ∫ x, (rademacherGrad p l (fun y ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) y) x) ^ 4
        ∂(rademacherSeqLaw p) ≤
      (1 / 16 : ℝ) * ∫ x, (rademacherGrad2 p l k F x) ^ 4 ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  have hae := rademacherGrad2_neg_pseudoInvOU_ae_eq_resolvent2 hp hF hmean l k
  rw [integral_congr_ae (hae.mono fun _ hx ↦ congrArg (· ^ 4) hx)]
  exact integral_rademacherResolvent2_pow_four_le hpIcc hD

/-! ### 3. Discrete Gradient Sum, Product, and Lipschitz Rules -/

/-- Linearity of the discrete gradient `rademacherGrad p l` over finite sums. -/
theorem rademacherGrad_sum {ι : Type*} (p : ℕ → ℝ) (l : ℕ) (s : Finset ι)
    (f : ι → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    rademacherGrad p l (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, rademacherGrad p l (f k) x := by
  rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]

/-- Rademacher discrete gradient product rule on configurations with `x l ∈ {1, -1}`:
`D_l(A B)(x) = A(x) D_l B(x) + B(x) D_l A(x) - x_l (p_l(1 - p_l))⁻¹/² D_l A(x) D_l B(x)`. -/
theorem rademacherGrad_mul_of_eq_one_or_neg_one {p : ℕ → ℝ} {l : ℕ}
    (hpl : p l ∈ Set.Ioo 0 1) (A B : (ℕ → ℝ) → ℝ) {x : ℕ → ℝ} (hx : x l = 1 ∨ x l = -1) :
    rademacherGrad p l (fun y ↦ A y * B y) x =
      A x * rademacherGrad p l B x + B x * rademacherGrad p l A x -
        x l * (Real.sqrt (p l * (1 - p l)))⁻¹ * rademacherGrad p l A x * rademacherGrad p l B x :=
  by
  have hne : Real.sqrt (p l * (1 - p l)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hpl.1 (sub_pos.mpr hpl.2))).ne'
  simp only [rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply]
  rcases hx with hx1 | hxm1
  · have hu : Function.update x l 1 = x := by rw [← hx1, Function.update_eq_self]
    rw [hu, hx1]
    field_simp [hne]
    ring
  · have hu : Function.update x l (-1) = x := by rw [← hxm1, Function.update_eq_self]
    rw [hu, hxm1]
    field_simp [hne]
    ring

/-- Pointwise Lipschitz contraction of `rademacherGrad` under taking absolute values:
`|D_l(|B|)(x)| ≤ |D_l B(x)|`. -/
theorem abs_rademacherGrad_abs_le (p : ℕ → ℝ) (l : ℕ) (B : (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    |rademacherGrad p l (fun y ↦ |B y|) x| ≤ |rademacherGrad p l B x| := by
  rw [rademacherGrad_apply, rademacherGrad_apply, rademacherFlipPos_apply, rademacherFlipNeg_apply,
    rademacherFlipPos_apply, rademacherFlipNeg_apply, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) (abs_nonneg _)

/-! ### 4. Finite-Truncation Stein-Weight Gradient `L²` Bound -/

private lemma memLp_four_iff_integrable_pow_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 4 μ ↔ Integrable (fun x ↦ f x ^ 4) μ := by
  rw [← integrable_norm_rpow_iff hf (by norm_num) (by norm_num)]
  have heq : (fun x ↦ ‖f x‖ ^ (4 : ℝ≥0∞).toReal) = fun x ↦ f x ^ 4 := by
    ext x
    rw [show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [heq]

private lemma memLp_mul_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun x ↦ f x * g x) 2 μ := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have hf4 := (memLp_four_iff_integrable_pow_four hf.aestronglyMeasurable).mp hf
  have hg4 := (memLp_four_iff_integrable_pow_four hg.aestronglyMeasurable).mp hg
  refine ((hf4.add hg4).div_const 2).mono'
    ((hf.aestronglyMeasurable.mul hg.aestronglyMeasurable).pow 2)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  dsimp only [Pi.add_apply, Pi.mul_apply]
  nlinarith [sq_nonneg (f x ^ 2 - g x ^ 2)]

/-- Finite-truncation `L²` bound for the discrete Malliavin gradient `D_l` of the truncated
Rademacher Stein weight `∑ k ∈ s, D_k F * (-D_k L⁻¹ F)`. -/
theorem integral_rademacherGrad_sum_steinWeight_sq_le {p : ℕ → ℝ}
    (hp : ∀ i, p i ∈ Set.Ioo 0 1) {F : (ℕ → ℝ) → ℝ}
    (hF : MemLp F 2 (rademacherSeqLaw p)) (hmean : ∫ x, F x ∂(rademacherSeqLaw p) = 0)
    (l : ℕ) (s : Finset ℕ)
    (hD1 : ∀ k ∈ s, MemLp (rademacherGrad p k F) 4 (rademacherSeqLaw p))
    (hD2 : ∀ k ∈ s, MemLp (rademacherGrad2 p l k F) 4 (rademacherSeqLaw p)) :
    ∫ x, (rademacherGrad p l (fun y ↦ ∑ k ∈ s, rademacherGrad p k F y *
        (-rademacherGrad p k (rademacherPseudoInvOU p F) y)) x) ^ 2 ∂(rademacherSeqLaw p) ≤
      (15 / 4 : ℝ) * ∑ j ∈ s, ∑ k ∈ s,
          Real.sqrt (∫ x, rademacherGrad p j F x ^ 2 * rademacherGrad p k F x ^ 2
            ∂(rademacherSeqLaw p)) *
            Real.sqrt (∫ x, rademacherGrad2 p l j F x ^ 2 * rademacherGrad2 p l k F x ^ 2
              ∂(rademacherSeqLaw p)) +
        (3 / 4 : ℝ) * (p l * (1 - p l))⁻¹ * ∑ j ∈ s, ∑ k ∈ s,
          ∫ x, rademacherGrad2 p l j F x ^ 2 * rademacherGrad2 p l k F x ^ 2
            ∂(rademacherSeqLaw p) := by
  have hpIcc : ∀ i, p i ∈ Set.Icc 0 1 := fun i ↦ ⟨(hp i).1.le, (hp i).2.le⟩
  let μ := rademacherSeqLaw p
  let A : ℕ → (ℕ → ℝ) → ℝ := fun k ↦ rademacherGrad p k F
  let D2A : ℕ → (ℕ → ℝ) → ℝ := fun k ↦ rademacherGrad2 p l k F
  let B : ℕ → (ℕ → ℝ) → ℝ := fun k x ↦ -rademacherGrad p k (rademacherPseudoInvOU p F) x
  let c : ℝ := Real.sqrt (p l * (1 - p l))
  have hpos : 0 < p l * (1 - p l) := mul_pos (hp l).1 (sub_pos.mpr (hp l).2)
  have hcsq : c⁻¹ ^ 2 = (p l * (1 - p l))⁻¹ := by rw [inv_pow, Real.sq_sqrt hpos.le]
  let T₁ : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ s, A k x * rademacherResolvent2 p (D2A k) x
  let T₂ : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ s, D2A k x * rademacherResolvent1 p (A k) x
  let T₃ : (ℕ → ℝ) → ℝ := fun x ↦ ∑ k ∈ s, D2A k x * rademacherResolvent2 p (D2A k) x
  have hT₁ : MemLp T₁ 2 μ := memLp_finsetSum s fun k hk ↦
    memLp_mul_two_of_memLp_four (hD1 k hk) (memLp_rademacherResolvent2_four hpIcc (hD2 k hk))
  have hT₂ : MemLp T₂ 2 μ := memLp_finsetSum s fun k hk ↦
    memLp_mul_two_of_memLp_four (hD2 k hk) (memLp_rademacherResolvent1_four hpIcc (hD1 k hk))
  have hT₃ : MemLp T₃ 2 μ := memLp_finsetSum s fun k hk ↦
    memLp_mul_two_of_memLp_four (hD2 k hk) (memLp_rademacherResolvent2_four hpIcc (hD2 k hk))
  have hxl : ∀ᵐ x ∂μ, x l = 1 ∨ x l = -1 :=
    ae_coord_eq_one_or_neg_one_rademacherSeqMeasure hpIcc l
  have hB_ae : ∀ᵐ x ∂μ, ∀ k ∈ s, B k x = rademacherResolvent1 p (A k) x :=
    (ae_ball_iff s.countable_toSet).mpr fun k _ ↦
      neg_rademacherGrad_pseudoInvOU_ae_eq_resolvent1 hp hF hmean k
  have hDB_ae : ∀ᵐ x ∂μ, ∀ k ∈ s,
      rademacherGrad p l (B k) x = rademacherResolvent2 p (D2A k) x :=
    (ae_ball_iff s.countable_toSet).mpr fun k _ ↦
      rademacherGrad2_neg_pseudoInvOU_ae_eq_resolvent2 hp hF hmean l k
  have hcomb_ae : (fun x ↦ rademacherGrad p l (fun y ↦ ∑ k ∈ s, A k y * B k y) x) =ᵐ[μ]
      fun x ↦ T₁ x + T₂ x - x l * c⁻¹ * T₃ x := by
    filter_upwards [hxl, hB_ae, hDB_ae] with x hx hBx hDBx
    rw [rademacherGrad_sum]
    have hterm : ∀ k ∈ s, rademacherGrad p l (fun y ↦ A k y * B k y) x =
        A k x * rademacherResolvent2 p (D2A k) x +
          D2A k x * rademacherResolvent1 p (A k) x -
          x l * c⁻¹ * (D2A k x * rademacherResolvent2 p (D2A k) x) := fun k hk ↦ by
      rw [rademacherGrad_mul_of_eq_one_or_neg_one (hp l) (A k) (B k) hx, hBx k hk, hDBx k hk]
      have hgrad2 : rademacherGrad p l (A k) x = D2A k x := (rademacherGrad2_apply p l k F x).symm
      rw [hgrad2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hT₃_wt : MemLp (fun x ↦ x l * c⁻¹ * T₃ x) 2 μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ x l * c⁻¹ * T₃ x) μ :=
      (((measurable_pi_apply l).aestronglyMeasurable.mul_const c⁻¹).mul hT₃.aestronglyMeasurable)
    refine (hT₃.const_mul c⁻¹).mono hmeas ?_
    filter_upwards [hxl] with x hx
    have habs : |x l| = 1 := by rcases hx with h | h <;> simp [h]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, habs, one_mul, abs_mul]
  have hcomb_m : MemLp (fun x ↦ T₁ x + T₂ x - x l * c⁻¹ * T₃ x) 2 μ :=
    (hT₁.add hT₂).sub hT₃_wt
  have hstep1 : ∫ x, (rademacherGrad p l (fun y ↦ ∑ k ∈ s, A k y * B k y) x) ^ 2 ∂μ ≤
      3 * ∫ x, T₁ x ^ 2 ∂μ + 3 * ∫ x, T₂ x ^ 2 ∂μ +
        3 * (p l * (1 - p l))⁻¹ * ∫ x, T₃ x ^ 2 ∂μ := by
    have hcongr : ∫ x, (rademacherGrad p l (fun y ↦ ∑ k ∈ s, A k y * B k y) x) ^ 2 ∂μ =
        ∫ x, (T₁ x + T₂ x - x l * c⁻¹ * T₃ x) ^ 2 ∂μ :=
      integral_congr_ae (hcomb_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)
    have hi1 : Integrable (fun x ↦ 3 * T₁ x ^ 2) μ := hT₁.integrable_sq.const_mul 3
    have hi2 : Integrable (fun x ↦ 3 * T₂ x ^ 2) μ := hT₂.integrable_sq.const_mul 3
    have hi12 : Integrable (fun x ↦ 3 * T₁ x ^ 2 + 3 * T₂ x ^ 2) μ := hi1.add hi2
    have hi3 : Integrable (fun x ↦ 3 * (p l * (1 - p l))⁻¹ * T₃ x ^ 2) μ :=
      hT₃.integrable_sq.const_mul (3 * (p l * (1 - p l))⁻¹)
    have hmono : ∫ x, (T₁ x + T₂ x - x l * c⁻¹ * T₃ x) ^ 2 ∂μ ≤
        ∫ x, (3 * T₁ x ^ 2 + 3 * T₂ x ^ 2 + 3 * (p l * (1 - p l))⁻¹ * T₃ x ^ 2) ∂μ := by
      refine integral_mono_ae hcomb_m.integrable_sq (hi12.add hi3) ?_
      filter_upwards [hxl] with x hx
      have hxsq : x l ^ 2 = 1 := by rcases hx with h | h <;> simp [h]
      have h3 : (T₁ x + T₂ x - x l * c⁻¹ * T₃ x) ^ 2 ≤
          3 * (T₁ x ^ 2 + T₂ x ^ 2 + (x l * c⁻¹ * T₃ x) ^ 2) := by
        nlinarith [sq_nonneg (T₁ x - T₂ x), sq_nonneg (T₂ x + x l * c⁻¹ * T₃ x),
          sq_nonneg (T₁ x + x l * c⁻¹ * T₃ x)]
      have hterm3 : (x l * c⁻¹ * T₃ x) ^ 2 = (p l * (1 - p l))⁻¹ * T₃ x ^ 2 := by
        rw [mul_pow, mul_pow, hxsq, one_mul, hcsq]
      linarith
    rw [hcongr]
    refine hmono.trans_eq ?_
    rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  let M : ℝ := ∑ j ∈ s, ∑ k ∈ s,
    Real.sqrt (∫ x, A j x ^ 2 * A k x ^ 2 ∂μ) * Real.sqrt (∫ x, D2A j x ^ 2 * D2A k x ^ 2 ∂μ)
  let N : ℝ := ∑ j ∈ s, ∑ k ∈ s, ∫ x, D2A j x ^ 2 * D2A k x ^ 2 ∂μ
  have hbd₁ : ∫ x, T₁ x ^ 2 ∂μ ≤ (1 / 4 : ℝ) * M :=
    integral_sq_sum_mul_rademacherResolvent2_le hpIcc s hD1 hD2
  have hbd₂ : ∫ x, T₂ x ^ 2 ∂μ ≤ M := by
    have hraw := integral_sq_sum_mul_rademacherResolvent1_le hpIcc s hD2 hD1
    refine hraw.trans_eq ?_
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hbd₃ : ∫ x, T₃ x ^ 2 ∂μ ≤ (1 / 4 : ℝ) * N := by
    have hraw := integral_sq_sum_mul_rademacherResolvent2_le hpIcc s hD2 hD2
    refine hraw.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact Real.mul_self_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hinv_nonneg : 0 ≤ (p l * (1 - p l))⁻¹ := inv_nonneg.mpr hpos.le
  calc ∫ x, (rademacherGrad p l (fun y ↦ ∑ k ∈ s, A k y * B k y) x) ^ 2 ∂μ
      ≤ 3 * ∫ x, T₁ x ^ 2 ∂μ + 3 * ∫ x, T₂ x ^ 2 ∂μ +
          3 * (p l * (1 - p l))⁻¹ * ∫ x, T₃ x ^ 2 ∂μ := hstep1
    _ ≤ 3 * ((1 / 4 : ℝ) * M) + 3 * M + 3 * (p l * (1 - p l))⁻¹ * ((1 / 4 : ℝ) * N) := by
        have h3 := mul_le_mul_of_nonneg_left hbd₃
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hinv_nonneg)
        linarith
    _ = (15 / 4 : ℝ) * M + (3 / 4 : ℝ) * (p l * (1 - p l))⁻¹ * N := by ring

end PaperLib.ProbabilityTheory
