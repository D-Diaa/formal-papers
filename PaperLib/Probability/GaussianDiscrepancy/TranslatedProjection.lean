module

public import PaperLib.Probability.GaussianDiscrepancy.CubeProjection
public import PaperLib.Probability.GaussianDiscrepancy.LinearPullback

/-!
# Unconditional Nearest-Cube Existence and Translated Convex-Body Projections

Building on `PaperLib.Probability.GaussianDiscrepancy.CubeProjection` and
`PaperLib.Probability.GaussianDiscrepancy.LinearPullback`, this module establishes:

1. **Unconditional subspace and full-space nearest-cube existence for all $n \in \mathbb{N}$
   (`ProbabilityTheory.exists_subspace_mem_inter_stdCube_tightCubeCoords_ge`,
   `ProbabilityTheory.exists_mem_inter_stdCube_tightCubeCoords_ge`)**: combines the high-probability
   Gaussian projection bounds in high dimension with iterated binary block doubling
   $(n, H, K) \mapsto (n + n, H \times H, K \times K)$ to eliminate all large-$n$ side conditions.
2. **Translated subspace and full-space cube-face projections
   (`ProbabilityTheory.exists_vadd_mem_inter_stdCube_tightCubeCoords_ge`,
   `ProbabilityTheory.exists_vadd_mem_inter_stdCube_tightCubeCoords_ge_of_finrank`,
   `ProbabilityTheory.exists_vadd_full_mem_inter_stdCube_tightCubeCoords_ge`)**: stretches
   coordinates by $(1 - |c_i|)^{-1} \ge 1$ around any interior cube center $c \in (-1, 1)^n$ and
   mirrors signs to find $y \in (c + K) \cap [-1, 1]^n$ with at least $(\varepsilon / 2) n$
   coordinates in $\{-1, 1\}$.

## Main declarations

- `ProbabilityTheory.exists_subspace_mem_inter_stdCube_tightCubeCoords_ge`: unconditional existence
  of $y \in K \cap [-1, 1]^n$ with $|I^*(y)| \ge \varepsilon n$ for $K \subseteq H$.
- `ProbabilityTheory.exists_mem_inter_stdCube_tightCubeCoords_ge`: unconditional full-space
  existence of $y \in K \cap [-1, 1]^n$ with $|I^*(y)| \ge \varepsilon n$.
- `ProbabilityTheory.exists_vadd_mem_inter_stdCube_tightCubeCoords_ge`,
  `ProbabilityTheory.exists_vadd_mem_inter_stdCube_tightCubeCoords_ge_of_finrank`: translated
  subspace projection.
- `ProbabilityTheory.exists_vadd_full_mem_inter_stdCube_tightCubeCoords_ge`: translated full-space
  projection.
-/

public section

open MeasureTheory Real Set Pointwise
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Binary Block Doubling for Unconditional Small-$n$ Existence -/

section BlockDoubling

private noncomputable def fstHalf (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (Fin.castAdd n i))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

private noncomputable def sndHalf (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun j : Fin n ↦ z.ofLp (Fin.natAdd n j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }

private def joinHalf (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 fun k : Fin (n + n) ↦
    if hk : (k : ℕ) < n then x.ofLp ⟨k, hk⟩ else y.ofLp ⟨(k : ℕ) - n, by omega⟩

private lemma fstHalf_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (i : Fin n) :
    (fstHalf n z).ofLp i = z.ofLp (Fin.castAdd n i) := rfl

private lemma sndHalf_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) (j : Fin n) :
    (sndHalf n z).ofLp j = z.ofLp (Fin.natAdd n j) := rfl

private lemma fstHalf_joinHalf {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    fstHalf n (joinHalf n x y) = x := by
  ext i
  simp [fstHalf_apply, joinHalf, i.2]

private lemma sndHalf_joinHalf {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sndHalf n (joinHalf n x y) = y := by
  ext j
  simp [sndHalf_apply, joinHalf]

private lemma joinHalf_fst_snd {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + n))) :
    joinHalf n (fstHalf n z) (sndHalf n z) = z := by
  ext k
  simp only [joinHalf, PiLp.toLp_apply]
  split_ifs with hk
  · simp [fstHalf_apply]
  · simp only [sndHalf_apply, Fin.natAdd]
    exact congrArg z.ofLp (Fin.ext (by dsimp; omega))

private lemma joinHalf_add {n : ℕ} (x₁ y₁ x₂ y₂ : EuclideanSpace ℝ (Fin n)) :
    joinHalf n (x₁ + x₂) (y₁ + y₂) = joinHalf n x₁ y₁ + joinHalf n x₂ y₂ := by
  ext k
  simp only [joinHalf, PiLp.add_apply, PiLp.toLp_apply]
  split_ifs <;> rfl

private lemma joinHalf_smul {n : ℕ} (c : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    joinHalf n (c • x) (c • y) = c • joinHalf n x y := by
  ext k
  simp only [joinHalf, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
  split_ifs <;> rfl

private lemma inner_eq_fstHalf_add_sndHalf {n : ℕ}
    (z w : EuclideanSpace ℝ (Fin (n + n))) :
    ⟪z, w⟫ = ⟪fstHalf n z, fstHalf n w⟫ + ⟪sndHalf n z, sndHalf n w⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Fin.sum_univ_add, fstHalf_apply, sndHalf_apply]

private lemma norm_sq_eq_fstHalf_add_sndHalf {n : ℕ}
    (z : EuclideanSpace ℝ (Fin (n + n))) :
    ‖z‖ ^ 2 = ‖fstHalf n z‖ ^ 2 + ‖sndHalf n z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_eq_fstHalf_add_sndHalf]

private lemma doubleSubspace_step {n : ℕ} {δ : ℝ}
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * δ * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-δ * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K)) :
    ∃ (H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + n))))
      (K₂ : Set (EuclideanSpace ℝ (Fin (n + n)))),
      (H = ⊤ → H₂ = ⊤) ∧
      ((Module.finrank ℝ H₂ᗮ : ℕ) : ℝ) ≤ 2 * δ * ((n + n : ℕ) : ℝ) ∧
      K₂ ⊆ H₂ ∧ IsClosed K₂ ∧ Convex ℝ K₂ ∧ (∀ z ∈ K₂, -z ∈ K₂) ∧
      Real.exp (-δ * ((n + n : ℕ) : ℝ)) ≤
        (stdGaussian H₂).real ((Subtype.val : H₂ → _) ⁻¹' K₂) ∧
      ((∃ z ∈ K₂ ∩ stdCube (n + n), (tightCubeCoords z).Nonempty) →
        ∃ y ∈ K ∩ stdCube n, (tightCubeCoords y).Nonempty) := by
  let H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin (n + n))) :=
    H.comap (fstHalf n).toLinearMap ⊓ H.comap (sndHalf n).toLinearMap
  let K₂ : Set (EuclideanSpace ℝ (Fin (n + n))) :=
    (fstHalf n ⁻¹' K) ∩ (sndHalf n ⁻¹' K)
  have hK₂_sub : K₂ ⊆ H₂ := fun z hz ↦ ⟨hK_sub hz.1, hK_sub hz.2⟩
  have hK₂_closed : IsClosed K₂ :=
    (hK_closed.preimage (fstHalf n).continuous).inter (hK_closed.preimage (sndHalf n).continuous)
  have hK₂_conv : Convex ℝ K₂ :=
    (hK_conv.linear_preimage (fstHalf n).toLinearMap).inter
      (hK_conv.linear_preimage (sndHalf n).toLinearMap)
  have hK₂_sym : ∀ z ∈ K₂, -z ∈ K₂ := fun z hz ↦
    ⟨by simpa [map_neg] using hK_sym _ hz.1, by simpa [map_neg] using hK_sym _ hz.2⟩
  have horth_iff : ∀ z : EuclideanSpace ℝ (Fin (n + n)),
      z ∈ H₂ᗮ ↔ fstHalf n z ∈ Hᗮ ∧ sndHalf n z ∈ Hᗮ := fun z ↦ by
    rw [Submodule.mem_orthogonal', Submodule.mem_orthogonal', Submodule.mem_orthogonal']
    constructor
    · intro hz
      refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
      · have hw : joinHalf n u 0 ∈ H₂ := by
          simp [H₂, fstHalf_joinHalf, sndHalf_joinHalf, hu, H.zero_mem]
        have h0 := hz (joinHalf n u 0) hw
        rw [inner_eq_fstHalf_add_sndHalf, fstHalf_joinHalf, sndHalf_joinHalf,
          inner_zero_right, add_zero] at h0
        exact h0
      · have hw : joinHalf n 0 v ∈ H₂ := by
          simp [H₂, fstHalf_joinHalf, sndHalf_joinHalf, hv, H.zero_mem]
        have h0 := hz (joinHalf n 0 v) hw
        rw [inner_eq_fstHalf_add_sndHalf, fstHalf_joinHalf, sndHalf_joinHalf,
          inner_zero_right, zero_add] at h0
        exact h0
    · rintro ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩
      have hw1' : fstHalf n w ∈ H := hw1
      have hw2' : sndHalf n w ∈ H := hw2
      rw [inner_eq_fstHalf_add_sndHalf, hz1 (fstHalf n w) hw1', hz2 (sndHalf n w) hw2', add_zero]
  let eOrth : (H₂ᗮ : Type _) ≃ₗ[ℝ] (Hᗮ : Type _) × (Hᗮ : Type _) :=
    { toFun := fun z ↦ (⟨fstHalf n z.1, ((horth_iff z.1).mp z.2).1⟩,
                        ⟨sndHalf n z.1, ((horth_iff z.1).mp z.2).2⟩)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      invFun := fun pq ↦ ⟨joinHalf n pq.1.1 pq.2.1,
        (horth_iff _).mpr ⟨by simp [fstHalf_joinHalf], by simp [sndHalf_joinHalf]⟩⟩
      left_inv := fun z ↦ Subtype.ext (joinHalf_fst_snd z.1)
      right_inv := fun _ ↦ Prod.ext (Subtype.ext (fstHalf_joinHalf _ _))
        (Subtype.ext (sndHalf_joinHalf _ _)) }
  have hcodim₂ : ((Module.finrank ℝ H₂ᗮ : ℕ) : ℝ) ≤ 2 * δ * ((n + n : ℕ) : ℝ) := by
    rw [eOrth.finrank_eq, Module.finrank_prod]; push_cast; linarith
  let ψ : H × H → H₂ := fun p ↦
    ⟨joinHalf n p.1.1 p.2.1,
      by simp [fstHalf_joinHalf],
      by simp [sndHalf_joinHalf]⟩
  have hψ_cont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have hjoin_eq : (fun p : H × H ↦ joinHalf n p.1.1 p.2.1) = fun p ↦
        joinHalf n p.1.1 0 + joinHalf n 0 p.2.1 := by
      funext p; rw [← joinHalf_add, add_zero, zero_add]
    rw [hjoin_eq]
    let hL1 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
      { toFun := fun x ↦ joinHalf n x 0
        map_add' := fun x y ↦ by rw [← joinHalf_add, add_zero]
        map_smul' := fun c x ↦ by dsimp only [RingHom.id_apply]; rw [← joinHalf_smul, smul_zero] }
    let hL2 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
      { toFun := fun y ↦ joinHalf n 0 y
        map_add' := fun x y ↦ by rw [← joinHalf_add, zero_add]
        map_smul' := fun c y ↦ by dsimp only [RingHom.id_apply]; rw [← joinHalf_smul, smul_zero] }
    exact (hL1.continuous_of_finiteDimensional.comp
      (continuous_subtype_val.comp continuous_fst)).add
      (hL2.continuous_of_finiteDimensional.comp (continuous_subtype_val.comp continuous_snd))
  have hψ_gauss : ((stdGaussian H).prod (stdGaussian H)).map ψ = stdGaussian H₂ := by
    apply Measure.ext_of_charFun
    funext t
    let t1 : H := ⟨fstHalf n t.1, t.2.1⟩
    let t2 : H := ⟨sndHalf n t.1, t.2.2⟩
    have hinner : ∀ p : H × H, ⟪ψ p, t⟫ = ⟪p.1, t1⟫ + ⟪p.2, t2⟫ := fun p ↦ by
      change ⟪joinHalf n p.1.1 p.2.1, t.1⟫ = _
      rw [inner_eq_fstHalf_add_sndHalf, fstHalf_joinHalf, sndHalf_joinHalf]
      rfl
    have hnorm : ‖t‖ ^ 2 = ‖t1‖ ^ 2 + ‖t2‖ ^ 2 := norm_sq_eq_fstHalf_add_sndHalf t.1
    calc charFun (((stdGaussian H).prod (stdGaussian H)).map ψ) t
        = ∫ p : H × H, Complex.exp (↑⟪ψ p, t⟫ * Complex.I)
            ∂((stdGaussian H).prod (stdGaussian H)) := by
            rw [charFun_apply, integral_map hψ_cont.aemeasurable (by fun_prop)]
      _ = ∫ p : H × H, Complex.exp (↑⟪p.1, t1⟫ * Complex.I) *
            Complex.exp (↑⟪p.2, t2⟫ * Complex.I)
            ∂((stdGaussian H).prod (stdGaussian H)) := by
            refine integral_congr_ae (.of_forall fun p ↦ ?_)
            dsimp only; rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add]
      _ = charFun (stdGaussian H) t1 * charFun (stdGaussian H) t2 := by
            rw [integral_prod_mul (f := fun x : H ↦ Complex.exp (↑⟪x, t1⟫ * Complex.I))
              (g := fun y : H ↦ Complex.exp (↑⟪y, t2⟫ * Complex.I)),
              ← charFun_apply, ← charFun_apply]
      _ = charFun (stdGaussian H₂) t := by
            rw [charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
            congr 1
            have hnormC : (‖t‖ : ℂ) ^ 2 = (‖t1‖ : ℂ) ^ 2 + (‖t2‖ : ℂ) ^ 2 := by
              exact_mod_cast hnorm
            rw [hnormC]; ring
  have hK₂_gauss : Real.exp (-δ * ((n + n : ℕ) : ℝ)) ≤
      (stdGaussian H₂).real ((Subtype.val : H₂ → _) ⁻¹' K₂) := by
    let KH : Set H := (Subtype.val : H → _) ⁻¹' K
    have hKH₂_meas : MeasurableSet ((Subtype.val : H₂ → _) ⁻¹' K₂) :=
      hK₂_closed.measurableSet.preimage continuous_subtype_val.measurable
    have hpre_eq : ψ ⁻¹' ((Subtype.val : H₂ → _) ⁻¹' K₂) = KH ×ˢ KH := by
      ext p; simp [ψ, K₂, KH, fstHalf_joinHalf, sndHalf_joinHalf]
    rw [← hψ_gauss, measureReal_def, Measure.map_apply hψ_cont.measurable hKH₂_meas,
      hpre_eq, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
      Nat.cast_add, mul_add, Real.exp_add]
    exact mul_le_mul hK_gauss hK_gauss (Real.exp_pos _).le measureReal_nonneg
  refine ⟨H₂, K₂, fun htop ↦ by ext z; simp [H₂, htop],
    hcodim₂, hK₂_sub, hK₂_closed, hK₂_conv, hK₂_sym, hK₂_gauss, ?_⟩
  rintro ⟨z, ⟨hzK₂, hzC⟩, k, hk⟩
  have hxC : fstHalf n z ∈ stdCube n :=
    mem_stdCube_iff.mpr fun i ↦ mem_stdCube_iff.mp hzC (Fin.castAdd n i)
  have hyC : sndHalf n z ∈ stdCube n :=
    mem_stdCube_iff.mpr fun j ↦ mem_stdCube_iff.mp hzC (Fin.natAdd n j)
  rcases lt_or_ge (k : ℕ) n with hlt | hge
  · refine ⟨fstHalf n z, ⟨hzK₂.1, hxC⟩, ⟨k, hlt⟩, ?_⟩
    rw [← abs_eq_one_iff_mem_tightCubeCoords] at hk ⊢; simpa [fstHalf_apply, Fin.castAdd] using hk
  · refine ⟨sndHalf n z, ⟨hzK₂.2, hyC⟩, ⟨(k : ℕ) - n, by omega⟩, ?_⟩
    rw [← abs_eq_one_iff_mem_tightCubeCoords] at hk ⊢
    have hk_eq : Fin.natAdd n ⟨(k : ℕ) - n, by omega⟩ = k := by ext; dsimp [Fin.natAdd]; omega
    rwa [sndHalf_apply, hk_eq]

end BlockDoubling

/-! ### Section 2: Unconditional Nearest-Cube Existence for All $n \in \mathbb{N}$ -/

section UnconditionalProjection

private lemma pos_prob_of_ge_800_and_two {n : ℕ} {δ : ℝ}
    (hn : 800 ≤ n) (hδn : 2 ≤ δ * (n : ℝ)) :
    (1 / 10 : ℝ) ≤ 1 - Real.exp (-(n : ℝ) / 800) - 2 * Real.exp (-δ * (n : ℝ)) := by
  have hnR : (800 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp1 : Real.exp (-(n : ℝ) / 800) ≤ 1 / 2 := by
    have hle : Real.exp (-(n : ℝ) / 800) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 : ℝ)]
  have hexp2 : Real.exp (-δ * (n : ℝ)) ≤ 1 / 5 := by
    have hle : Real.exp (-δ * (n : ℝ)) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have he2 : (5 : ℝ) ≤ Real.exp 2 := by norm_num at hsum; exact hsum
    have hmul : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-2 : ℝ)]
  linarith

private lemma two_mul_lt_rothvossDelta {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000) :
    2 * ε < rothvossDelta ε := by
  have hlog3 : (3 : ℝ) ≤ Real.logb 2 (1 / ε) := by
    have h8 : (2 : ℝ) ^ (3 : ℝ) ≤ 1 / ε := by
      calc (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
        _ ≤ 1 / ε := by rw [le_div_iff₀ hε0]; linarith
    calc (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℝ)) :=
          (Real.logb_rpow (by norm_num) (by norm_num)).symm
      _ ≤ Real.logb 2 (1 / ε) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h8
  rw [rothvossDelta_def]
  nlinarith

private lemma exists_subspace_nonempty_tight_iter {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000) :
    ∀ (j : ℕ) {n : ℕ} (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
      {K : Set (EuclideanSpace ℝ (Fin n))},
      0 < n →
      800 ≤ 2 ^ j * n →
      2 ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) →
      ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ) →
      K ⊆ H → IsClosed K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
        (stdGaussian H).real ((Subtype.val : H → _) ⁻¹' K) →
      ∃ y ∈ K ∩ stdCube n, (tightCubeCoords y).Nonempty
  | 0, n, H, K, hn_pos, hn800, hδn, hcodim, hK_sub, hK_closed, hK_conv, hK_sym, hK_gauss => by
      simp only [pow_zero, one_mul] at hn800 hδn
      have hprob := stdGaussian_subspace_tightCubeCoords_ge hε0 hε H hcodim hK_sub
        hK_closed hK_conv hK_sym hK_gauss
      have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
            ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} :=
        (by norm_num : (0 : ℝ) < 1 / 10).trans_le
          ((pos_prob_of_ge_800_and_two hn800 hδn).trans hprob)
      have hne : {x : EuclideanSpace ℝ (Fin n) |
          nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
            ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨x₀, _, hx₀⟩ := hne
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
        have hKH_ne : ((Subtype.val : H → _) ⁻¹' K).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
          linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
        obtain ⟨z₀, hz₀⟩ := hKH_ne
        simpa using hK_conv hz₀ (hK_sym z₀.1 hz₀) (a := 1 / 2) (b := 1 / 2)
          (by positivity) (by positivity) (by ring)
      have hy_mem := (nearestCubePoint_spec ⟨0, h0_mem, zero_mem_stdCube n⟩ hK_closed hK_conv x₀).1
      have hcard_pos : (0 : ℝ) < ((tightCubeCoords (nearestCubePoint K x₀)).card : ℝ) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        exact (mul_pos hε0 hnR).trans_le hx₀
      exact ⟨nearestCubePoint K x₀, hy_mem,
        Finset.card_pos.mp (by exact_mod_cast hcard_pos)⟩
  | j + 1, n, H, K, hn_pos, hn800, hδn, hcodim, hK_sub, hK_closed, hK_conv, hK_sym, hK_gauss => by
      obtain ⟨H₂, K₂, _, hcodim₂, hK₂_sub, hK₂_closed, hK₂_conv, hK₂_sym, hK₂_gauss, hback⟩ :=
        doubleSubspace_step H hcodim hK_sub hK_closed hK_conv hK_sym hK_gauss
      have hmul_eq : 2 ^ j * (n + n) = 2 ^ (j + 1) * n := by ring
      refine hback (exists_subspace_nonempty_tight_iter hε0 hε j H₂
        (Nat.add_pos_left hn_pos n) (by omega) (by rwa [hmul_eq])
        hcodim₂ hK₂_sub hK₂_closed hK₂_conv hK₂_sym hK₂_gauss)

/-- **Unconditional Subspace Nearest-Cube Existence Theorem**:
for every $n \in \mathbb{N}$, $0 < \varepsilon \le 1 / 60000$,
$\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$, linear subspace
$H \subseteq \mathbb{R}^n$ of codimension $\le 2\delta n$, and closed convex origin-symmetric
body $K \subseteq H$ with $\gamma_H(K) \ge e^{-\delta n}$, there exists
$y \in K \cap [-1, 1]^n$ with $|I^*(y)| \ge \varepsilon n$. -/
theorem exists_subspace_mem_inter_stdCube_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K)) :
    ∃ y ∈ K ∩ stdCube n, ε * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hKH_ne : ((Subtype.val : H → _) ⁻¹' K).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
      linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
    obtain ⟨z₀, hz₀⟩ := hKH_ne
    simpa using hK_conv hz₀ (hK_sym z₀.1 hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, ⟨h0_mem, zero_mem_stdCube 0⟩, by simp⟩
  · by_cases hlarge : 800 ≤ n ∧ 2 ≤ rothvossDelta ε * (n : ℝ)
    · have hprob := stdGaussian_subspace_tightCubeCoords_ge hε0 hε H hcodim hK_sub
        hK_closed hK_conv hK_sym hK_gauss
      have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
            ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} :=
        (by norm_num : (0 : ℝ) < 1 / 10).trans_le
          ((pos_prob_of_ge_800_and_two hlarge.1 hlarge.2).trans hprob)
      have hne : {x : EuclideanSpace ℝ (Fin n) |
          nearestCubePoint K x ∈ (H : Set (EuclideanSpace ℝ (Fin n))) ∧
            ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨x₀, _, hx₀⟩ := hne
      exact ⟨nearestCubePoint K x₀,
        (nearestCubePoint_spec ⟨0, h0_mem, zero_mem_stdCube n⟩ hK_closed hK_conv x₀).1, hx₀⟩
    · have hεn_lt1 : ε * (n : ℝ) < 1 := by
        have h2δ := two_mul_lt_rothvossDelta hε0 (hε.trans (by norm_num))
        by_cases hn800 : 800 ≤ n
        · have hlt2 : rothvossDelta ε * (n : ℝ) < 2 :=
            lt_of_not_ge fun hge ↦ hlarge ⟨hn800, hge⟩
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
          nlinarith
        · have hn_lt : (n : ℝ) < 800 := by exact_mod_cast not_le.mp hn800
          nlinarith
      obtain ⟨hδ_pos, _, _, _⟩ := rothvossDelta_bounds_60000 hε0 hε
      let j : ℕ := max 800 (Nat.ceil (2 / rothvossDelta ε) + 1)
      have hj_pow : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
      have hn1 : 1 ≤ n := hn_pos
      have hm_ge_j : j ≤ 2 ^ j * n := hj_pow.trans (Nat.le_mul_of_pos_right _ hn_pos)
      have hm800 : 800 ≤ 2 ^ j * n := ( le_max_left 800 _ ).trans hm_ge_j
      have hm_δ : 2 ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) := by
        have hj_ceil : (2 / rothvossDelta ε : ℝ) ≤ (j : ℝ) := by
          have hc : Nat.ceil (2 / rothvossDelta ε) ≤ j :=
            (Nat.le_succ _).trans (le_max_right 800 _)
          exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
        have hmR : (j : ℝ) ≤ ((2 ^ j * n : ℕ) : ℝ) := by exact_mod_cast hm_ge_j
        calc (2 : ℝ) = rothvossDelta ε * (2 / rothvossDelta ε) := by field_simp [hδ_pos.ne']
          _ ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (hj_ceil.trans hmR) hδ_pos.le
      obtain ⟨y, hy_mem, hy_ne⟩ := exists_subspace_nonempty_tight_iter hε0 hε j H hn_pos
        hm800 hm_δ hcodim hK_sub hK_closed hK_conv hK_sym hK_gauss
      have hcard_ge1 : (1 : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hy_ne
      exact ⟨y, hy_mem, hεn_lt1.le.trans hcard_ge1⟩

private lemma exists_full_nonempty_tight_iter {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000) :
    ∀ (j : ℕ) {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))},
      0 < n →
      800 ≤ 2 ^ j * n →
      2 ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) →
      IsClosed K → Convex ℝ K → (∀ x ∈ K, -x ∈ K) →
      Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real K →
      ∃ y ∈ K ∩ stdCube n, (tightCubeCoords y).Nonempty
  | 0, n, K, hn_pos, hn800, hδn, hK_closed, hK_conv, hK_sym, hK_gauss => by
      simp only [pow_zero, one_mul] at hn800 hδn
      have hprob := stdGaussian_tightCubeCoords_ge hε0 hε hK_closed hK_conv hK_sym hK_gauss
      have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
        have hp := pos_prob_of_ge_800_and_two hn800 hδn
        have hexp_nn : 0 ≤ Real.exp (-rothvossDelta ε * (n : ℝ)) := (Real.exp_pos _).le
        linarith
      have hne : {x : EuclideanSpace ℝ (Fin n) |
          ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨x₀, hx₀⟩ := hne
      have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
        have hK_ne : K.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
          linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
        obtain ⟨z₀, hz₀⟩ := hK_ne
        simpa using hK_conv hz₀ (hK_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
          (by positivity) (by positivity) (by ring)
      have hy_mem := (nearestCubePoint_spec ⟨0, h0_mem, zero_mem_stdCube n⟩ hK_closed hK_conv x₀).1
      have hcard_pos : (0 : ℝ) < ((tightCubeCoords (nearestCubePoint K x₀)).card : ℝ) := by
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        exact (mul_pos hε0 hnR).trans_le hx₀
      exact ⟨nearestCubePoint K x₀, hy_mem,
        Finset.card_pos.mp (by exact_mod_cast hcard_pos)⟩
  | j + 1, n, K, hn_pos, hn800, hδn, hK_closed, hK_conv, hK_sym, hK_gauss => by
      let eTop : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≃ₗᵢ[ℝ]
          EuclideanSpace ℝ (Fin n) :=
        LinearIsometryEquiv.ofBounds
          { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            invFun := fun x ↦ ⟨x, trivial⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      have htop_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
          (stdGaussian (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))).real
            ((Subtype.val : (⊤ : Submodule ℝ _) → _) ⁻¹' K) := by
        have heq : (stdGaussian (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))).real
            ((Subtype.val : (⊤ : Submodule ℝ _) → _) ⁻¹' K) =
            (stdGaussian (EuclideanSpace ℝ (Fin n))).real K := by
          rw [← map_linearIsometryEquiv_stdGaussian eTop, measureReal_def, measureReal_def,
            Measure.map_apply eTop.continuous.measurable hK_closed.measurableSet]
          rfl
        rwa [heq]
      obtain ⟨hδ_pos, _, _, _⟩ := rothvossDelta_bounds_9000 hε0 hε
      have htop_codim : ((Module.finrank ℝ
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))ᗮ : ℕ) : ℝ) ≤
          2 * rothvossDelta ε * (n : ℝ) := by
        rw [Submodule.top_orthogonal_eq_bot, finrank_bot, Nat.cast_zero]; positivity
      obtain ⟨H₂, K₂, hH₂_top_imp, _, _, hK₂_closed, hK₂_conv, hK₂_sym, hK₂_gauss, hback⟩ :=
        doubleSubspace_step ⊤ htop_codim (subset_univ K) hK_closed hK_conv hK_sym htop_gauss
      have hH₂_top : H₂ = ⊤ := hH₂_top_imp rfl
      let eTop₂ : H₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + n)) :=
        LinearIsometryEquiv.ofBounds
          { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
            invFun := fun z ↦ ⟨z, by rw [hH₂_top]; trivial⟩,
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      have hK₂_full : Real.exp (-rothvossDelta ε * ((n + n : ℕ) : ℝ)) ≤
          (stdGaussian (EuclideanSpace ℝ (Fin (n + n)))).real K₂ := by
        have heq : (stdGaussian H₂).real ((Subtype.val : H₂ → _) ⁻¹' K₂) =
            (stdGaussian (EuclideanSpace ℝ (Fin (n + n)))).real K₂ := by
          rw [← map_linearIsometryEquiv_stdGaussian eTop₂, measureReal_def, measureReal_def,
            Measure.map_apply eTop₂.continuous.measurable hK₂_closed.measurableSet]
          rfl
        rwa [← heq]
      have hmul_eq : 2 ^ j * (n + n) = 2 ^ (j + 1) * n := by ring
      exact hback (exists_full_nonempty_tight_iter hε0 hε j
        (Nat.add_pos_left hn_pos n) (by omega) (by rwa [hmul_eq])
        hK₂_closed hK₂_conv hK₂_sym hK₂_full)

/-- **Unconditional Full-Space Nearest-Cube Existence Theorem**:
for every $n \in \mathbb{N}$, $0 < \varepsilon \le 1 / 9000$,
$\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$, and closed convex origin-symmetric
body $K \subseteq \mathbb{R}^n$ with $\gamma_n(K) \ge e^{-\delta n}$, there exists
$y \in K \cap [-1, 1]^n$ with $|I^*(y)| \ge \varepsilon n$. -/
theorem exists_mem_inter_stdCube_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K) :
    ∃ y ∈ K ∩ stdCube n, ε * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hK_ne : K.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hK_gauss
      linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
    obtain ⟨z₀, hz₀⟩ := hK_ne
    simpa using hK_conv hz₀ (hK_sym z₀ hz₀) (a := 1 / 2) (b := 1 / 2)
      (by positivity) (by positivity) (by ring)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨0, ⟨h0_mem, zero_mem_stdCube 0⟩, by simp⟩
  · by_cases hlarge : 800 ≤ n ∧ 2 ≤ rothvossDelta ε * (n : ℝ)
    · have hprob := stdGaussian_tightCubeCoords_ge hε0 hε hK_closed hK_conv hK_sym hK_gauss
      have hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {x | ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)} := by
        have hp := pos_prob_of_ge_800_and_two hlarge.1 hlarge.2
        linarith [Real.exp_pos (-rothvossDelta ε * (n : ℝ))]
      have hne : {x : EuclideanSpace ℝ (Fin n) |
          ε * (n : ℝ) ≤ ((tightCubeCoords (nearestCubePoint K x)).card : ℝ)}.Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty.mp hemp, measureReal_empty] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨nearestCubePoint K x₀,
        (nearestCubePoint_spec ⟨0, h0_mem, zero_mem_stdCube n⟩ hK_closed hK_conv x₀).1, hx₀⟩
    · have hεn_lt1 : ε * (n : ℝ) < 1 := by
        have h2δ := two_mul_lt_rothvossDelta hε0 hε
        by_cases hn800 : 800 ≤ n
        · have hlt2 : rothvossDelta ε * (n : ℝ) < 2 :=
            lt_of_not_ge fun hge ↦ hlarge ⟨hn800, hge⟩
          have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
          nlinarith
        · have hn_lt : (n : ℝ) < 800 := by exact_mod_cast not_le.mp hn800
          nlinarith
      obtain ⟨hδ_pos, _, _, _⟩ := rothvossDelta_bounds_9000 hε0 hε
      let j : ℕ := max 800 (Nat.ceil (2 / rothvossDelta ε) + 1)
      have hj_pow : j ≤ 2 ^ j := Nat.lt_two_pow_self.le
      have hm_ge_j : j ≤ 2 ^ j * n := hj_pow.trans (Nat.le_mul_of_pos_right _ hn_pos)
      have hm800 : 800 ≤ 2 ^ j * n := (le_max_left 800 _).trans hm_ge_j
      have hm_δ : 2 ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) := by
        have hj_ceil : (2 / rothvossDelta ε : ℝ) ≤ (j : ℝ) := by
          have hc : Nat.ceil (2 / rothvossDelta ε) ≤ j :=
            (Nat.le_succ _).trans (le_max_right 800 _)
          exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
        have hmR : (j : ℝ) ≤ ((2 ^ j * n : ℕ) : ℝ) := by exact_mod_cast hm_ge_j
        calc (2 : ℝ) = rothvossDelta ε * (2 / rothvossDelta ε) := by field_simp [hδ_pos.ne']
          _ ≤ rothvossDelta ε * ((2 ^ j * n : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (hj_ceil.trans hmR) hδ_pos.le
      obtain ⟨y, hy_mem, hy_ne⟩ := exists_full_nonempty_tight_iter hε0 hε j hn_pos
        hm800 hm_δ hK_closed hK_conv hK_sym hK_gauss
      have hcard_ge1 : (1 : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hy_ne
      exact ⟨y, hy_mem, hεn_lt1.le.trans hcard_ge1⟩

end UnconditionalProjection

/-! ### Section 3: Translated Convex-Body Cube Projections -/

section TranslatedProjection

private lemma exists_sign_mirror_plus_one {n : ℕ} {m : ℝ}
    {K' : Set (EuclideanSpace ℝ (Fin n))} (hK'_sym : ∀ x ∈ K', -x ∈ K')
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ K' ∩ stdCube n)
    (hcard : m ≤ ((tightCubeCoords y₀).card : ℝ)) :
    ∃ y₁ ∈ K' ∩ stdCube n,
      m / 2 ≤ ((Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1).card : ℝ) := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y₀.ofLp i = 1
  let N : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ y₀.ofLp i = -1
  have hsub : tightCubeCoords y₀ ⊆ P ∪ N := fun i hi ↦ by
    rcases mem_tightCubeCoords_iff.mp hi with h1 | hm1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm1⟩)
  have hsum : ((tightCubeCoords y₀).card : ℝ) ≤ (P.card : ℝ) + (N.card : ℝ) := by
    have hc : (tightCubeCoords y₀).card ≤ P.card + N.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le P N)
    exact_mod_cast hc
  rcases le_total (N.card : ℝ) (P.card : ℝ) with hNP | hPN
  · exact ⟨y₀, hy₀, by linarith⟩
  · have hneg_mem : -y₀ ∈ K' ∩ stdCube n :=
      ⟨hK'_sym y₀ hy₀.1, mem_stdCube_iff.mpr fun i ↦ by simpa using mem_stdCube_iff.mp hy₀.2 i⟩
    have hneg_eq : (Finset.univ.filter fun i : Fin n ↦ (-y₀).ofLp i = 1) = N := by
      ext i
      dsimp only [N]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change -(y₀.ofLp i) = 1 ↔ y₀.ofLp i = -1
      constructor <;> intro h <;> linarith
    exact ⟨-y₀, hneg_mem, by rw [hneg_eq]; linarith⟩

private lemma vadd_shrunk_point_spec {n : ℕ}
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1)
    {y₁ : EuclideanSpace ℝ (Fin n)} (hy₁_cube : y₁ ∈ stdCube n) :
    let s : Fin n → ℝ := fun i ↦ if 0 ≤ c.ofLp i then 1 else -1
    let y : EuclideanSpace ℝ (Fin n) := c + diagScale (fun i ↦ s i * (1 - |c.ofLp i|)) y₁
    y ∈ stdCube n ∧
      (Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1) ⊆ tightCubeCoords y := by
  intro s y
  refine ⟨mem_stdCube_iff.mpr fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hyi : -1 ≤ y₁.ofLp i ∧ y₁.ofLp i ≤ 1 := abs_le.mp (mem_stdCube_iff.mp hy₁_cube i)
    have hci : -1 < c.ofLp i ∧ c.ofLp i < 1 := abs_lt.mp (hc i)
    dsimp only [y, s]
    rw [PiLp.add_apply, diagScale_apply]
    split_ifs with h0
    · rw [abs_of_nonneg h0, abs_le]
      constructor <;> nlinarith
    · rw [abs_of_neg (not_le.mp h0), abs_le]
      constructor <;> nlinarith
  · have hy1 : y₁.ofLp i = 1 := (Finset.mem_filter.mp hi).2
    rw [mem_tightCubeCoords_iff]
    dsimp only [y, s]
    rw [PiLp.add_apply, diagScale_apply]
    rw [hy1, mul_one]
    split_ifs with h0
    · left; rw [abs_of_nonneg h0]; ring
    · right; rw [abs_of_neg (not_le.mp h0)]; ring

/-- **Translated Subspace Cube Projection Lemma**:
given $0 < \varepsilon \le 1 / 60000$, $\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$,
a subspace $H \subseteq \mathbb{R}^n$ of codimension $\le 2\delta n$, a closed convex
origin-symmetric set $K \subseteq H$ with $\gamma_H(K) \ge e^{-\delta n}$, and an interior center
$c \in (-1, 1)^n$, there exists $y \in (c + K) \cap [-1, 1]^n$ with
$|I^*(y)| \ge \frac{\varepsilon}{2} n$. -/
theorem exists_vadd_mem_inter_stdCube_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K))
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1) :
    ∃ y ∈ (c +ᵥ K) ∩ stdCube n,
      (ε / 2) * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
  let s : Fin n → ℝ := fun i ↦ if 0 ≤ c.ofLp i then 1 else -1
  let w : Fin n → ℝ := fun i ↦ s i / (1 - |c.ofLp i|)
  let winv : Fin n → ℝ := fun i ↦ s i * (1 - |c.ofLp i|)
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i ↦ by
    dsimp [s]; split_ifs <;> norm_num
  have hpos_one_sub : ∀ i : Fin n, 0 < 1 - |c.ofLp i| := fun i ↦ sub_pos.mpr (hc i)
  have hw_mul : ∀ i : Fin n, w i * winv i = 1 := fun i ↦ by
    dsimp [w, winv]
    have hne := (hpos_one_sub i).ne'
    calc (s i / (1 - |c.ofLp i|)) * (s i * (1 - |c.ofLp i|))
        = (s i * s i) * ((1 - |c.ofLp i|) / (1 - |c.ofLp i|)) := by ring
      _ = 1 := by rw [hs_sq i, div_self hne, one_mul]
  let F := diagScale w
  let Finv := diagScale winv
  have hF_inv : ∀ x, Finv (F x) = x := fun x ↦ by
    ext i; simp only [Finv, F, diagScale_apply, ← mul_assoc, mul_comm (winv i) (w i), hw_mul i,
      one_mul]
  have hFinv_F : ∀ x, F (Finv x) = x := fun x ↦ by
    ext i; simp only [Finv, F, diagScale_apply, ← mul_assoc, hw_mul i, one_mul]
  let eF : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := F, map_add' := map_add F, map_smul' := map_smul F,
      invFun := Finv, left_inv := hF_inv, right_inv := hFinv_F }
  have hF_expand : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ ‖F v‖ := fun v ↦ by
    have hsq : ‖v‖ ^ 2 ≤ ‖F v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, F, diagScale_apply, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw_ge1 : 1 ≤ (w i) ^ 2 := by
        dsimp [w]
        rw [div_pow, show (s i) ^ 2 = s i * s i by ring, hs_sq i,
          one_le_div (sq_pos_of_pos (hpos_one_sub i))]
        have hle1 : 1 - |c.ofLp i| ≤ 1 := sub_le_self 1 (abs_nonneg _)
        nlinarith [hpos_one_sub i]
      rw [mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) hw_ge1
    nlinarith [norm_nonneg v, norm_nonneg (F v)]
  let H' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.map F.toLinearMap H
  let K' : Set (EuclideanSpace ℝ (Fin n)) := Finv ⁻¹' K
  have hK'_eq_img : K' = F '' (K ∩ H) := by
    ext z
    simp only [K', mem_preimage, mem_image]
    constructor
    · intro hz
      exact ⟨Finv z, ⟨hz, hK_sub hz⟩, hFinv_F z⟩
    · rintro ⟨x, ⟨hxK, _⟩, rfl⟩
      rwa [hF_inv]
  have hK'_sub : K' ⊆ H' := by
    rw [hK'_eq_img]
    rintro _ ⟨x, ⟨_, hxH⟩, rfl⟩
    exact ⟨x, hxH, rfl⟩
  have hK'_closed : IsClosed K' := hK_closed.preimage Finv.continuous
  have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage Finv.toLinearMap
  have hK'_sym : ∀ z ∈ K', -z ∈ K' := fun z hz ↦ by
    change Finv (-z) ∈ K; rw [map_neg]; exact hK_sym _ hz
  have hcodim' : ((Module.finrank ℝ H'ᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ) := by
    have hsum1 := H.finrank_add_finrank_orthogonal
    have hsum2 := H'.finrank_add_finrank_orthogonal
    have hdim_eq : Module.finrank ℝ H' = Module.finrank ℝ H :=
      LinearEquiv.finrank_map_eq eF H
    have horth_eq : Module.finrank ℝ H'ᗮ = Module.finrank ℝ Hᗮ := by omega
    rwa [horth_eq]
  have hK'_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H').real ((Subtype.val : H' → _) ⁻¹' K') := by
    rw [hK'_eq_img]
    exact hK_gauss.trans (stdGaussian_subspace_linearImage_ge H F.toLinearMap
      (fun v _ ↦ hF_expand v) hK_closed.measurableSet hK_conv hK_sym)
  obtain ⟨y₀, hy₀_mem, hy₀_card⟩ := exists_subspace_mem_inter_stdCube_tightCubeCoords_ge
    hε0 hε H' hcodim' hK'_sub hK'_closed hK'_conv hK'_sym hK'_gauss
  obtain ⟨y₁, hy₁_mem, hy₁_plus⟩ := exists_sign_mirror_plus_one hK'_sym hy₀_mem hy₀_card
  have hspec := vadd_shrunk_point_spec hc hy₁_mem.2
  dsimp only at hspec
  let y : EuclideanSpace ℝ (Fin n) := c + Finv y₁
  have hy_vadd : y ∈ c +ᵥ K := ⟨Finv y₁, hy₁_mem.1, rfl⟩
  have hy_card : (ε / 2) * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
    have hle_nat : (Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1).card ≤
        (tightCubeCoords y).card := Finset.card_le_card hspec.2
    have hle_R : ((Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1).card : ℝ) ≤
        ((tightCubeCoords y).card : ℝ) := by exact_mod_cast hle_nat
    linarith
  exact ⟨y, ⟨hy_vadd, hspec.1⟩, hy_card⟩

/-- Translated subspace cube projection under the dimension bound $\dim(H) \ge (1 - \delta) n$. -/
theorem exists_vadd_mem_inter_stdCube_tightCubeCoords_ge_of_finrank {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 60000)
    (H : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hdim : (1 - rothvossDelta ε) * (n : ℝ) ≤ (Module.finrank ℝ H : ℝ))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_sub : K ⊆ H)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian H).real ((Subtype.val : H → EuclideanSpace ℝ (Fin n)) ⁻¹' K))
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1) :
    ∃ y ∈ (c +ᵥ K) ∩ stdCube n,
      (ε / 2) * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
  obtain ⟨hδ_pos, _, _, _⟩ := rothvossDelta_bounds_60000 hε0 hε
  have hsum : (Module.finrank ℝ H : ℝ) + (Module.finrank ℝ Hᗮ : ℝ) = (n : ℝ) := by
    have hn := H.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hn
    exact_mod_cast hn
  have hcodim : ((Module.finrank ℝ Hᗮ : ℕ) : ℝ) ≤ 2 * rothvossDelta ε * (n : ℝ) := by
    have hnR : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact exists_vadd_mem_inter_stdCube_tightCubeCoords_ge hε0 hε H hcodim hK_sub
    hK_closed hK_conv hK_sym hK_gauss hc

/-- **Translated Full-Space Cube Projection Corollary**:
given $0 < \varepsilon \le 1 / 9000$, $\delta = \frac{3}{2}\varepsilon \log_2(1 / \varepsilon)$,
a closed convex origin-symmetric body $K \subseteq \mathbb{R}^n$ with
$\gamma_n(K) \ge e^{-\delta n}$, and $c \in (-1, 1)^n$, there exists
$y \in (c + K) \cap [-1, 1]^n$ with $|I^*(y)| \ge \frac{\varepsilon}{2} n$. -/
theorem exists_vadd_full_mem_inter_stdCube_tightCubeCoords_ge {n : ℕ}
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 9000)
    {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_sym : ∀ x ∈ K, -x ∈ K)
    (hK_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K)
    {c : EuclideanSpace ℝ (Fin n)} (hc : ∀ i : Fin n, |c.ofLp i| < 1) :
    ∃ y ∈ (c +ᵥ K) ∩ stdCube n,
      (ε / 2) * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
  let s : Fin n → ℝ := fun i ↦ if 0 ≤ c.ofLp i then 1 else -1
  let winv : Fin n → ℝ := fun i ↦ s i * (1 - |c.ofLp i|)
  let Finv := diagScale winv
  let K' : Set (EuclideanSpace ℝ (Fin n)) := Finv ⁻¹' K
  have hK'_closed : IsClosed K' := hK_closed.preimage Finv.continuous
  have hK'_conv : Convex ℝ K' := hK_conv.linear_preimage Finv.toLinearMap
  have hK'_sym : ∀ z ∈ K', -z ∈ K' := fun z hz ↦ by
    change Finv (-z) ∈ K; rw [map_neg]; exact hK_sym _ hz
  have hprod_one : (∏ i : Fin n, max 1 |winv i|) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ max_eq_left ?_
    have hs_abs : |s i| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hpos : 0 ≤ 1 - |c.ofLp i| := (sub_pos.mpr (hc i)).le
    rw [abs_mul, hs_abs, one_mul, abs_of_nonneg hpos]
    exact sub_le_self 1 (abs_nonneg _)
  have hK'_gauss : Real.exp (-rothvossDelta ε * (n : ℝ)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real K' := by
    have hsc := stdGaussian_diagScale_preimage_ge hK_closed.measurableSet hK_conv hK_sym winv
    rw [hprod_one, inv_one, one_mul] at hsc
    exact hK_gauss.trans hsc
  obtain ⟨y₀, hy₀_mem, hy₀_card⟩ := exists_mem_inter_stdCube_tightCubeCoords_ge
    hε0 hε hK'_closed hK'_conv hK'_sym hK'_gauss
  obtain ⟨y₁, hy₁_mem, hy₁_plus⟩ := exists_sign_mirror_plus_one hK'_sym hy₀_mem hy₀_card
  have hspec := vadd_shrunk_point_spec hc hy₁_mem.2
  dsimp only at hspec
  let y : EuclideanSpace ℝ (Fin n) := c + Finv y₁
  have hy_vadd : y ∈ c +ᵥ K := ⟨Finv y₁, hy₁_mem.1, rfl⟩
  have hy_card : (ε / 2) * (n : ℝ) ≤ ((tightCubeCoords y).card : ℝ) := by
    have hle_nat : (Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1).card ≤
        (tightCubeCoords y).card := Finset.card_le_card hspec.2
    have hle_R : ((Finset.univ.filter fun i : Fin n ↦ y₁.ofLp i = 1).card : ℝ) ≤
        ((tightCubeCoords y).card : ℝ) := by exact_mod_cast hle_nat
    linarith
  exact ⟨y, ⟨hy_vadd, hspec.1⟩, hy_card⟩

end TranslatedProjection

end ProbabilityTheory

end
