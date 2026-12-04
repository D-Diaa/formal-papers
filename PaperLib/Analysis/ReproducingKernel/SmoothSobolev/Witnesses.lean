module

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.ProductDuality
public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.HolderEmbedding
public import PaperLib.Analysis.ReproducingKernel.SmoothSobolev.CoveringNumbers
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gaussian RBF Kernel Instantiations and Sharpness Witnesses

This module instantiates the smooth RKHS theory on the Gaussian radial basis function (RBF)
kernel $K(x, y) = \exp(-\|x - y\|^2)$ on `EuclideanSpace ℝ (Fin d)` and supplies active
non-vacuity and sharpness witnesses:

1. **Gaussian RBF kernel (`RKHS.gaussRBFKernel`)**:
   - `RKHS.posSemidef_gaussRBFKernel`: positive semidefiniteness in every dimension `d : ℕ` via
     expansion of $\exp(2 \langle x, y \rangle)$ into rank-one multilinear squares.
   - `RKHS.contDiff_gaussRBFKernel`: $C^\omega$ (and $C^n$ for every $n : \mathbb{N}^\omega$)
     smoothness on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`.
2. **Active non-vacuity instantiations**:
   - `RKHS.nontrivial_gaussianKolmogorovSpace`: nontriviality of the associated Kolmogorov RKHS.
   - `RKHS.gaussianKolmogorov_inHolderClass`: explicit Hölder embedding on `unitCube d`.
   - `RKHS.gaussianKolmogorov_coveringNumber_bound` and
     `RKHS.gaussianKolmogorov_product_coveringNumber_bound`: polynomial $L_\infty$ log covering
     number bounds for scalar and `ProductRKHS` unit balls.
   - `RKHS.gaussianKolmogorov_representer_witness`: finite-sample representer projection.
3. **Sharpness and boundary witnesses**:
   - `RKHS.not_posSemidef_negGaussianKernel`: negated Gaussian kernel fails positive
     semidefiniteness.
   - `RKHS.not_mem_unitBall_double_kerFun`: doubled kernel feature lies strictly outside the unit
     ball.
   - `RKHS.exists_not_in_sampleSubspace_gaussian`: explicit shifted Gaussian feature vector lying
     outside a one-point sample span, witnessing strict norm reduction in the representer theorem.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace NNReal ENNReal ContDiff

namespace RKHS

section Witnesses

/-- Gaussian radial basis function kernel `K(x, y) = exp (-‖x - y‖ ^ 2)` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussRBFKernel (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2)

@[simp, grind =]
lemma gaussRBFKernel_apply (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    gaussRBFKernel d x y = Real.exp (-‖x - y‖ ^ 2) := rfl

/-- The Gaussian RBF kernel `gaussRBFKernel d` is positive semidefinite for every `d : ℕ`. -/
theorem posSemidef_gaussRBFKernel (d : ℕ) :
    Matrix.PosSemidef (gaussRBFKernel d) := by
  refine ⟨?_, fun c ↦ ?_⟩
  · ext x y
    change star (gaussRBFKernel d y x) = gaussRBFKernel d x y
    simp [gaussRBFKernel, norm_sub_rev]
  · let S : Finset (EuclideanSpace ℝ (Fin d)) := c.support
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c x * Real.exp (-‖x‖ ^ 2)
    have hsplit : ∀ x y : EuclideanSpace ℝ (Fin d),
        c x * gaussRBFKernel d x y * c y = w x * Real.exp (2 * ⟪x, y⟫_ℝ) * w y := by
      intro x y
      dsimp [gaussRBFKernel, w]
      rw [norm_sub_sq_real x y]
      have hexp : Real.exp (-(‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2)) =
          Real.exp (-‖x‖ ^ 2) * Real.exp (2 * ⟪x, y⟫_ℝ) * Real.exp (-‖y‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [hexp]
      ring
    have hsum_eq :
        (c.sum fun x cx ↦ c.sum fun y cy ↦ star cx * gaussRBFKernel d x y * cy) =
          ∑ x ∈ S, ∑ y ∈ S, w x * Real.exp (2 * ⟪x, y⟫_ℝ) * w y := by
      simp only [Finsupp.sum, star_trivial, S]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hsplit x y
    rw [hsum_eq]
    have hterm_sum : ∀ x y : EuclideanSpace ℝ (Fin d),
        HasSum (fun m : ℕ ↦ w x * ((2 * ⟪x, y⟫_ℝ) ^ m / (m.factorial : ℝ)) * w y)
          (w x * Real.exp (2 * ⟪x, y⟫_ℝ) * w y) := by
      intro x y
      have hexp_has : HasSum (fun m : ℕ ↦ (2 * ⟪x, y⟫_ℝ) ^ m / (m.factorial : ℝ))
          (Real.exp (2 * ⟪x, y⟫_ℝ)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (2 * ⟪x, y⟫_ℝ)
      have h1 := hexp_has.mul_left (w x)
      have h2 := h1.mul_right (w y)
      refine h2.congr_fun fun m ↦ ?_
      ring
    have hpair_sum : HasSum
        (fun m : ℕ ↦ ∑ x ∈ S, ∑ y ∈ S, w x * ((2 * ⟪x, y⟫_ℝ) ^ m / (m.factorial : ℝ)) * w y)
        (∑ x ∈ S, ∑ y ∈ S, w x * Real.exp (2 * ⟪x, y⟫_ℝ) * w y) := by
      refine hasSum_sum fun x _ ↦ hasSum_sum fun y _ ↦ hterm_sum x y
    rw [← hpair_sum.tsum_eq]
    refine tsum_nonneg fun m ↦ ?_
    have hinner : ∀ x y : EuclideanSpace ℝ (Fin d),
        (2 * ⟪x, y⟫_ℝ) ^ m =
          2 ^ m * ∑ f : Fin m → Fin d, (∏ k : Fin m, x (f k)) * (∏ k : Fin m, y (f k)) := by
      intro x y
      rw [mul_pow, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, mul_comm (y _)]
      rw [Fintype.sum_pow]
      congr 1
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
    have hm_eq :
        (∑ x ∈ S, ∑ y ∈ S, w x * ((2 * ⟪x, y⟫_ℝ) ^ m / (m.factorial : ℝ)) * w y) =
          (2 ^ m / (m.factorial : ℝ)) *
            ∑ f : Fin m → Fin d, (∑ x ∈ S, w x * ∏ k : Fin m, x (f k)) ^ 2 := by
      have hterm : ∀ x y : EuclideanSpace ℝ (Fin d),
          w x * ((2 * ⟪x, y⟫_ℝ) ^ m / (m.factorial : ℝ)) * w y =
            (2 ^ m / (m.factorial : ℝ)) *
              ∑ f : Fin m → Fin d,
                (w x * ∏ k : Fin m, x (f k)) * (w y * ∏ k : Fin m, y (f k)) := by
        intro x y
        rw [hinner, mul_div_assoc', div_eq_mul_inv, mul_assoc]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      calc (∑ x ∈ S, ∑ y ∈ S, ∑ f : Fin m → Fin d,
              (w x * ∏ k : Fin m, x (f k)) * (w y * ∏ k : Fin m, y (f k)))
          = ∑ x ∈ S, ∑ f : Fin m → Fin d, ∑ y ∈ S,
              (w x * ∏ k : Fin m, x (f k)) * (w y * ∏ k : Fin m, y (f k)) :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
        _ = ∑ f : Fin m → Fin d, ∑ x ∈ S, ∑ y ∈ S,
              (w x * ∏ k : Fin m, x (f k)) * (w y * ∏ k : Fin m, y (f k)) :=
            Finset.sum_comm
        _ = ∑ f : Fin m → Fin d, (∑ x ∈ S, w x * ∏ k : Fin m, x (f k)) ^ 2 := by
            refine Finset.sum_congr rfl fun f _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hm_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun f _ ↦ sq_nonneg _)

/-- The Gaussian RBF kernel `gaussRBFKernel d` is `ContDiff ℝ n` for every `n : ℕ∞ω` (including
`n = ∞` and `n = ω`). -/
theorem contDiff_gaussRBFKernel (d : ℕ) (n : ℕ∞ω) :
    ContDiff ℝ n (Function.uncurry (gaussRBFKernel d)) := by
  have heq : Function.uncurry (gaussRBFKernel d) =
      fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.exp (-⟪p.1 - p.2, p.1 - p.2⟫_ℝ) := by
    ext p
    dsimp [Function.uncurry, gaussRBFKernel]
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact ContDiff.exp (ContDiff.neg
    (ContDiff.inner ℝ (contDiff_fst.sub contDiff_snd) (contDiff_fst.sub contDiff_snd)))

/-- Active non-vacuity witness: the Kolmogorov RKHS of `gaussRBFKernel d` is nontrivial for every
`d : ℕ`. -/
theorem nontrivial_gaussianKolmogorovSpace (d : ℕ) :
    Nontrivial (posSemidef_gaussRBFKernel d).KolmogorovSpace := by
  let hK := posSemidef_gaussRBFKernel d
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  let H := hK.KolmogorovSpace
  let k0 : H := RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1
  have hk0_ne : k0 ≠ 0 := by
    intro h0
    have hnorm : ‖k0‖ ^ 2 = 0 := by simp [h0]
    have hker : ‖k0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hk := (RKHS.kernel_inner H (0 : EuclideanSpace ℝ (Fin d)) 0 (1 : ℝ) (1 : ℝ)).symm
      have hk_eq : ⟪k0, k0⟫_ℝ = RKHS.kernel H (0 : EuclideanSpace ℝ (Fin d)) 0 1 := by
        simpa only [RCLike.inner_apply, conj_trivial, one_mul] using hk
      have h2 : RKHS.kernel H (0 : EuclideanSpace ℝ (Fin d)) 0 1 = 1 := by
        rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
        simp [gaussRBFKernel]
      rw [hk_eq, h2]
    linarith
  exact ⟨⟨k0, 0, hk0_ne⟩⟩

private lemma isCompact_unitCube_aux (d : ℕ) : IsCompact (NeuralNetwork.unitCube d) := by
  have heq : NeuralNetwork.unitCube d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)) ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [NeuralNetwork.mem_unitCube_iff, Set.mem_preimage, Set.mem_univ_pi,
      Set.mem_Icc]
    rfl
  rw [heq]
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Active non-vacuity witness: every element of `(posSemidef_gaussRBFKernel d).KolmogorovSpace`
belongs to `NeuralNetwork.InHolderClass d lam (C * ‖f‖)` for any `d ≥ 1` and `lam > 0`. -/
theorem gaussianKolmogorov_inHolderClass {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ f : (posSemidef_gaussRBFKernel d).KolmogorovSpace,
      NeuralNetwork.InHolderClass d lam (C * ‖f‖) (fun x ↦ f x) :=
  inHolderClass_kolmogorovSpace hd hlam isOpen_univ (Set.subset_univ _)
    (posSemidef_gaussRBFKernel d) (contDiff_gaussRBFKernel d _).contDiffOn

/-- Active non-vacuity witness: polynomial $L_\infty$ covering number bound on `unitCube d` for the
unit ball of `(posSemidef_gaussRBFKernel d).KolmogorovSpace` (`d ≥ 1`). -/
theorem gaussianKolmogorov_coveringNumber_bound {d : ℕ} (hd : 1 ≤ d) :
    let H := (posSemidef_gaussRBFKernel d).KolmogorovSpace
    let b : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
    0 < b ∧ b < 1 ∧ ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ : Set (BoundedContinuousFunction (NeuralNetwork.unitCube d) ℝ) :=
        {g : BoundedContinuousFunction (NeuralNetwork.unitCube d) ℝ |
          ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ z : NeuralNetwork.unitCube d, g z = f z}
      Metric.coveringNumber ε ℱ ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ).toNat : ℝ) ≤ k_N * (ε : ℝ) ^ (-b) := by
  let hK := posSemidef_gaussRBFKernel d
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  refine log_coveringNumber_unitBall_of_contDiffOn_kernel_le hd isOpen_univ (Set.subset_univ _)
    (fun x y ↦ ?_) (contDiff_gaussRBFKernel d _).contDiffOn (isCompact_unitCube_aux d) le_rfl
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
  simp

/-- Active non-vacuity witness: polynomial $L_\infty$ covering number bound on `unitCube d` for the
unit ball of `ProductRKHS` of `m` copies of `(posSemidef_gaussRBFKernel d).KolmogorovSpace`. -/
theorem gaussianKolmogorov_product_coveringNumber_bound {d m : ℕ} (hd : 1 ≤ d) :
    let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussRBFKernel d)⟩
    let H := (posSemidef_gaussRBFKernel d).KolmogorovSpace
    let F : Fin m → Type := fun _ ↦ H
    let b : ℝ := (2 * (d : ℝ)) / (2 * (d : ℝ) + 1)
    0 < b ∧ b < 1 ∧ ∃ k_N > 0, ∀ {ε : ℝ≥0}, 0 < ε → (ε : ℝ) ≤ 1 →
      let ℱ_prod : Set (BoundedContinuousFunction (NeuralNetwork.unitCube d)
          (EuclideanSpace ℝ (Fin m))) :=
        {g | ∃ f : ProductRKHS F, ‖f‖ ≤ 1 ∧ ∀ z : NeuralNetwork.unitCube d, g z = f z}
      Metric.coveringNumber ε ℱ_prod ≠ ⊤ ∧
        Real.log ((Metric.coveringNumber ε ℱ_prod).toNat : ℝ) ≤ k_N * (ε : ℝ) ^ (-b) := by
  let hK := posSemidef_gaussRBFKernel d
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  refine log_coveringNumber_productRKHS_le (ι := Fin m) hd isOpen_univ (Set.subset_univ _)
    (fun _ x y ↦ ?_) (fun _ ↦ (contDiff_gaussRBFKernel d _).contDiffOn)
    (isCompact_unitCube_aux d) le_rfl
  rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
  simp

/-- Active non-vacuity witness: finite-sample representer projection in
`(posSemidef_gaussRBFKernel d).KolmogorovSpace`. -/
theorem gaussianKolmogorov_representer_witness {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (L : (Fin n → ℝ) → ℝ) {Ω : ℝ → ℝ} (hΩ : Monotone Ω)
    (f : (posSemidef_gaussRBFKernel d).KolmogorovSpace) :
    sampleProj _ x f ∈ sampleSubspace _ x ∧
      (∀ i : Fin n, sampleProj _ x f (x i) = f (x i)) ∧
      L (fun i ↦ sampleProj _ x f (x i)) + Ω ‖sampleProj _ x f‖ ≤ L (fun i ↦ f (x i)) + Ω ‖f‖ :=
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussRBFKernel d)⟩
  ⟨sampleProj_mem x f, sampleProj_apply_sample x f,
    by simpa only [regObjective_apply] using
      regObjective_sampleProj_le (L := L) (hΩ.monotoneOn _) x f⟩

/-- Sharpness witness: negating the Gaussian RBF kernel destroys positive semidefiniteness. -/
theorem not_posSemidef_negGaussianKernel (d : ℕ) :
    ¬ Matrix.PosSemidef (fun x y : EuclideanSpace ℝ (Fin d) ↦ -gaussRBFKernel d x y) := by
  rintro ⟨_, hpsd⟩
  have h0 := hpsd (Finsupp.single (0 : EuclideanSpace ℝ (Fin d)) (1 : ℝ))
  simp [gaussRBFKernel] at h0
  linarith

/-- Sharpness witness: doubling the unit Gaussian kernel feature produces an element of norm `2`
lying strictly outside the RKHS unit ball. -/
theorem not_mem_unitBall_double_kerFun (d : ℕ) :
    let H := (posSemidef_gaussRBFKernel d).KolmogorovSpace
    let f : H := (2 : ℝ) • RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1
    ¬ (‖f‖ ≤ 1) := by
  let hK := posSemidef_gaussRBFKernel d
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  intro H f hle
  have hk0 : ‖RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1‖ = 1 := by
    have hsq : ‖RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hk := (RKHS.kernel_inner H (0 : EuclideanSpace ℝ (Fin d)) 0 (1 : ℝ) (1 : ℝ)).symm
      have hk_eq : ⟪RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1,
          RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1⟫_ℝ =
          RKHS.kernel H (0 : EuclideanSpace ℝ (Fin d)) 0 1 := by
        simpa only [RCLike.inner_apply, conj_trivial, one_mul] using hk
      have h2 : RKHS.kernel H (0 : EuclideanSpace ℝ (Fin d)) 0 1 = 1 := by
        rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
        simp [gaussRBFKernel]
      rw [hk_eq, h2]
    nlinarith [norm_nonneg (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1)]
  have hf_norm : ‖f‖ = 2 := by
    dsimp [f]
    rw [norm_smul, hk0, Real.norm_of_nonneg (by norm_num), mul_one]
  linarith

/-- Sharpness witness for `norm_sampleProj_lt_of_notMem`: for `d ≥ 1` and the 1-point sample
`![0]`, the shifted Gaussian kernel feature at `e₁ = EuclideanSpace.single 0 1` lies outside
`sampleSubspace _ ![0]`, so its projection has strictly smaller RKHS norm
(`‖sampleProj H x f‖ < ‖f‖`). -/
theorem exists_not_in_sampleSubspace_gaussian {d : ℕ} (hd : 1 ≤ d) :
    let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
      ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator (posSemidef_gaussRBFKernel d)⟩
    ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin d))
      (f : (posSemidef_gaussRBFKernel d).KolmogorovSpace),
      f ∉ sampleSubspace _ x ∧ ‖sampleProj _ x f‖ < ‖f‖ := by
  let hK := posSemidef_gaussRBFKernel d
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator (gaussRBFKernel d)).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  let H := hK.KolmogorovSpace
  let x : Fin 1 → EuclideanSpace ℝ (Fin d) := ![0]
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  let f : H := RKHS.kerFun H e₁ 1
  have hker_val : ∀ u v : EuclideanSpace ℝ (Fin d),
      RKHS.kernel H u v 1 = Real.exp (-‖u - v‖ ^ 2) := by
    intro u v
    rw [RKHS.OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply]
    simp [gaussRBFKernel]
  have hf_not_mem : f ∉ sampleSubspace H x := by
    intro hmem
    rw [sampleSubspace_def, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hrepr : f = c 0 • RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      have hsum : (c.sum fun i a ↦ a • RKHS.kerFun H (x i) 1) =
          ∑ i : Fin 1, c i • RKHS.kerFun H (x i) 1 :=
        Finsupp.sum_fintype c (fun i a ↦ a • RKHS.kerFun H (x i) 1) (fun _ ↦ zero_smul ℝ _)
      rw [hsum, Fin.sum_univ_one] at hc
      simpa [x] using hc.symm
    have hev0 : f 0 = c 0 * (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1) 0 := by
      rw [hrepr]
      simp
    have hev1 : f e₁ = c 0 * (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1) e₁ := by
      rw [hrepr]
      simp
    have hK_eval : ∀ u v : EuclideanSpace ℝ (Fin d),
        (RKHS.kerFun H u 1) v = Real.exp (-‖u - v‖ ^ 2) := by
      intro u v
      rw [RKHS.kerFun_apply, hker_val v u, norm_sub_rev]
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp [e₁]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
    have hf0 : f 0 = Real.exp (-1) := by
      dsimp [f]
      rw [hK_eval e₁ 0, sub_zero, he₁_norm, one_pow]
    have hk00 : (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1) 0 = 1 := by
      rw [hK_eval 0 0, sub_zero, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
    have hfe1 : f e₁ = 1 := by
      dsimp [f]
      rw [hK_eval e₁ e₁, sub_self, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
    have hk0e1 : (RKHS.kerFun H (0 : EuclideanSpace ℝ (Fin d)) 1) e₁ = Real.exp (-1) := by
      rw [hK_eval 0 e₁, zero_sub, norm_neg, he₁_norm, one_pow]
    have hc0 : c 0 = Real.exp (-1) := by
      rw [hf0, hk00, mul_one] at hev0
      exact hev0.symm
    rw [hfe1, hc0, hk0e1, ← Real.exp_add] at hev1
    have hlt : Real.exp (-1 + -1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
    rw [Real.exp_zero] at hlt
    linarith
  exact ⟨x, f, hf_not_mem, norm_sampleProj_lt_of_notMem hf_not_mem⟩

end Witnesses

end RKHS
