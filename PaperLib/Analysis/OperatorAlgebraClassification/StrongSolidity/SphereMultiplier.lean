module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeHaagerup

/-!
# Tree-Ray Sphere Multipliers and Truncated Haagerup Multipliers on $L(\mathbb{F}_2)$

This module constructs the tree-ray sphere projection multipliers $\chi_n$ and truncated radial
Haagerup multipliers $m_{r, N} = \sum_{n=0}^N r^n \chi_n$ on $L(\mathbb{F}_2)$, together with
their Ozawa–Popa bilinear tensor bounds for an injective subalgebra $Q \le L(\mathbb{F}_2)$:

- `rayIso`, `raySandwich`, and `sphereMul`: tree-ray isometric dilations and exact sphere
  multipliers $\chi_n(\lambda_g) = \mathbf{1}_{|g| = n} \lambda_g$;
- `injective_sphereMul_bilinear_bound`: linear $(2n + 1)$ bilinear tensor norm bound for $\chi_n$;
- `haagTrunc`, `injective_haagMap_sub_haagTrunc_bilinear_bound`,
  `injective_haagTrunc_bilinear_bound`, and `exists_haagTruncTail_lt`: truncated radial
  multipliers with explicit vanishing tail control as $N \to \infty$.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal

namespace VonNeumannAlgebra

open FreeTree

section SphereMultipliers

lemma memℓp_rayIso_inner (k : ℕ) (ξ : lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    Memℓp (fun g : FreeGroup Bool ↦ ξ g • groupDelta (rayIter k g⁻¹)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hξ
  refine hξ.congr fun g ↦ ?_
  have hgn : ‖groupDelta (rayIter k g⁻¹)‖ = 1 := by
    rw [groupDelta_eq_single, lp.norm_single, norm_one]
    norm_num
  rw [norm_smul, hgn, mul_one]

/-- Tree-ray isometry $W_k : \ell^2(\mathbb{F}_2) \to \ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$
sending $\delta_g \mapsto \delta_g \otimes \delta_{p_k(g^{-1})}$. -/
noncomputable def rayIso (k : ℕ) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2 :=
  (lpProdEquivRight (FreeGroup Bool) (FreeGroup Bool)).toLinearIsometry.toContinuousLinearMap.comp
    (LinearMap.mkContinuous
      ({ toFun := fun ξ ↦
          ⟨fun g ↦ ξ g • groupDelta (rayIter k g⁻¹), memℓp_rayIso_inner k ξ⟩
         map_add' := fun ξ η ↦ Subtype.ext (funext fun g ↦ by
           change (ξ g + η g) • groupDelta (rayIter k g⁻¹) =
             ξ g • groupDelta (rayIter k g⁻¹) + η g • groupDelta (rayIter k g⁻¹)
           rw [add_smul])
         map_smul' := fun c ξ ↦ Subtype.ext (funext fun g ↦ by
           change (c * ξ g) • groupDelta (rayIter k g⁻¹) =
             c • (ξ g • groupDelta (rayIter k g⁻¹))
           rw [mul_smul]) } :
        lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →ₗ[ℂ]
          lp (fun _ : FreeGroup Bool ↦ lp (fun _ : FreeGroup Bool ↦ ℂ) 2) 2)
      1 fun ξ ↦ by
        rw [one_mul]
        have hsq :
            ‖(⟨fun g ↦ ξ g • groupDelta (rayIter k g⁻¹), memℓp_rayIso_inner k ξ⟩ :
            lp (fun _ : FreeGroup Bool ↦ lp (fun _ : FreeGroup Bool ↦ ℂ) 2) 2)‖ ^ 2 =
            ‖ξ‖ ^ 2 := by
          rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
          refine tsum_congr fun g ↦ ?_
          change ‖ξ g • groupDelta (rayIter k g⁻¹)‖ ^ 2 = ‖ξ g‖ ^ 2
          have hgn : ‖groupDelta (rayIter k g⁻¹)‖ = 1 := by
            rw [groupDelta_eq_single, lp.norm_single, norm_one]
            norm_num
          rw [norm_smul, hgn, mul_one]
        exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)

theorem rayIso_groupDelta (k : ℕ) (g : FreeGroup Bool) :
    rayIso k (groupDelta g) = lpTensorVec (groupDelta g) (groupDelta (rayIter k g⁻¹)) := by
  ext ⟨a, b⟩
  change (groupDelta g a • groupDelta (rayIter k a⁻¹)) b =
    groupDelta g a * groupDelta (rayIter k g⁻¹) b
  rw [groupDelta_eq_single]
  by_cases ha : a = g
  · subst ha; simp
  · simp [lp.single_apply, ha]

@[simp]
theorem rayIso_adjoint_comp_self (k : ℕ) : (rayIso k).adjoint.comp (rayIso k) = 1 := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    rayIso_groupDelta, rayIso_groupDelta, inner_lpTensorVec, one_apply_eq_self]
  by_cases h : a = b
  · subst h
    have hv : ⟪groupDelta (rayIter k a⁻¹), groupDelta (rayIter k a⁻¹)⟫_ℂ = 1 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]; simp
    rw [hv, mul_one]
  · have h0 : ⟪groupDelta a, groupDelta b⟫_ℂ = 0 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]
      simp [lp.single_apply, h]
    rw [h0, zero_mul]

/-- Tree-ray Schur multiplier term $W_k^* (T \otimes 1) W_l$. -/
noncomputable def raySandwich (k l : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
  (rayIso k).adjoint.comp ((tensorLeftOp (FreeGroup Bool) T).comp (rayIso l))

private lemma raySandwich_inner_delta (k l : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (a b : FreeGroup Bool) :
    ⟪groupDelta a, raySandwich k l T (groupDelta b)⟫_ℂ =
      (if rayIter k a⁻¹ = rayIter l b⁻¹ then (1 : ℂ) else 0) *
        ⟪groupDelta a, T (groupDelta b)⟫_ℂ := by
  rw [raySandwich, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, rayIso_groupDelta, rayIso_groupDelta,
    tensorLeftOp_lpTensorVec, inner_lpTensorVec, mul_comm]
  congr 1
  rw [inner_groupDelta_left, groupDelta_eq_single]
  by_cases h : rayIter k a⁻¹ = rayIter l b⁻¹
  · simp [h]
  · simp [lp.single_apply, h]

/-- Sphere projection multiplier $\chi_n$ on $\mathcal{B}(\ell^2(\mathbb{F}_2))$ built from the
exact tree-ray identity. -/
noncomputable def sphereMul (n : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
  (∑ k ∈ Finset.range (n + 1), raySandwich k (n - k) T) -
    (∑ k ∈ Finset.Ico 1 n, raySandwich (k - 1) (n - k - 1) T)

theorem sphereMul_inner_delta (n : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (a b : FreeGroup Bool) :
    ⟪groupDelta a, sphereMul n T (groupDelta b)⟫_ℂ =
      (if wordLen (a * b⁻¹) = n then (1 : ℂ) else 0) *
        ⟪groupDelta a, T (groupDelta b)⟫_ℂ := by
  rw [sphereMul, sub_apply, inner_sub_right]
  simp only [sum_apply, inner_sum, raySandwich_inner_delta, ← Finset.sum_mul, ← sub_mul]
  congr 1
  have h := sphere_indicator_eq_rayIter_sum n a⁻¹ b⁻¹
  rw [inv_inv] at h
  exact h.symm

theorem sphereMul_leftRegularCLM (n : ℕ) (g : FreeGroup Bool) :
    sphereMul n (leftRegularCLM (FreeGroup Bool) g) =
      (if wordLen g = n then (1 : ℂ) else 0) • leftRegularCLM (FreeGroup Bool) g := by
  refine clm_eq_of_inner_groupDelta fun a b ↦ ?_
  rw [sphereMul_inner_delta, smul_apply, inner_smul_right, leftRegularCLM_groupDelta]
  by_cases h : a = g * b
  · subst h
    have hmul : g * b * b⁻¹ = g := by group
    rw [hmul]
  · have h0 : ⟪groupDelta a, groupDelta (g * b)⟫_ℂ = 0 := by
      rw [inner_groupDelta_left, groupDelta_eq_single]
      simp [lp.single_apply, h]
    rw [h0, mul_zero, mul_zero]

theorem sphereMul_mem_groupVonNeumannAlgebra (n : ℕ)
    {T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2}
    (hT : T ∈ groupVonNeumannAlgebra (FreeGroup Bool)) :
    sphereMul n T ∈ groupVonNeumannAlgebra (FreeGroup Bool) := by
  let s : Finset (Bool × ℕ) :=
    (Finset.range (n + 1)).image (fun k ↦ (false, k)) ∪
    (Finset.Ico 1 n).image (fun k ↦ (true, k))
  let c : Bool × ℕ → ℂ := fun p ↦ if p.1 then -1 else 1
  let A : Bool × ℕ → (lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2) :=
    fun p ↦ if p.1 then rayIso (p.2 - 1) else rayIso p.2
  let B : Bool × ℕ → (lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ]
      lp (fun _ : FreeGroup Bool × FreeGroup Bool ↦ ℂ) 2) :=
    fun p ↦ if p.1 then rayIso (n - p.2 - 1) else rayIso (n - p.2)
  have hsum_eq : ∀ X,
      (∑ p ∈ s, c p • (A p).adjoint.comp ((tensorLeftOp (FreeGroup Bool) X).comp (B p))) =
        sphereMul n X := fun X ↦ by
    have hdisj : Disjoint ((Finset.range (n + 1)).image (fun k ↦ (false, k)))
        ((Finset.Ico 1 n).image (fun k ↦ (true, k))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp hp2
      exact Bool.noConfusion (congrArg Prod.fst hEq)
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h)]
    simp only [c, A, B, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul,
      Finset.sum_neg_distrib]
    rfl
  rw [← hsum_eq T]
  refine finite_sandwich_mem_groupVonNeumannAlgebra s c A B (fun g ↦ ?_) hT
  rw [hsum_eq, sphereMul_leftRegularCLM]
  exact SMulMemClass.smul_mem _ (leftRegularCLM_mem_groupVonNeumannAlgebra g)

theorem sphereMul_apply_delta_coeff (n : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (g : FreeGroup Bool) :
    (sphereMul n T (groupDelta (1 : FreeGroup Bool))) g =
      (if wordLen g = n then (1 : ℂ) else 0) * (T (groupDelta (1 : FreeGroup Bool))) g := by
  rw [← inner_groupDelta_left, ← inner_groupDelta_left, sphereMul_inner_delta, inv_one, mul_one]

/-- **Ozawa–Popa linear sphere multiplier bilinear bound:** for any injective subalgebra
$Q \le L(\mathbb{F}_2)$ and any $n \in \mathbb{N}$,
$$
  \left\|\sum_{i \in s} \tau(\chi_n(x_i) b_i)\right\|
  \le (2n + 1) \left\|\sum_{i \in s} x_i \otimes R_{b_i}\right\|.
$$ -/
theorem injective_sphereMul_bilinear_bound
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool)) (hQinj : Q.IsInjective)
    (n : ℕ) {ι : Type*} (s : Finset ι)
    (x : ι → groupVonNeumannAlgebra (FreeGroup Bool)) (b : ι → Q) :
    ‖∑ i ∈ s, groupTrace (FreeGroup Bool)
        ⟨sphereMul n (x i).1 * (b i).1,
          mul_mem (sphereMul_mem_groupVonNeumannAlgebra n (x i).2) (hQM (b i).2)⟩‖ ≤
      (2 * (n : ℝ) + 1) *
        ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
            tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ := by
  obtain ⟨Φ, hΦ_pos, hΦ_one, hΦ_Q, hΦ_tr⟩ := exists_centralState_of_isInjective hQM hQinj
  let Znorm : ℝ :=
    ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
        tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖
  have hterm : ∀ k l : ℕ,
      ‖∑ i ∈ s, Φ (raySandwich k l (x i).1 * (b i).1)‖ ≤ Znorm := fun k l ↦ by
    have hb := centralState_bilinear_tensor_bound hQM hΦ_pos hΦ_one hΦ_Q s
      (rayIso k) (rayIso l) (fun i ↦ (x i).1) b
    have heq : ∀ i, (rayIso k).adjoint.comp ((tensorLeftOp (FreeGroup Bool) (x i).1).comp
        ((rayIso l).comp (b i).1)) = raySandwich k l (x i).1 * (b i).1 := fun i ↦ by
      ext1 ξ; rfl
    simp_rw [heq, rayIso_adjoint_comp_self, hΦ_one, Complex.one_re, Real.sqrt_one, mul_one] at hb
    exact hb
  let S₁ : ℂ := ∑ k ∈ Finset.range (n + 1), ∑ i ∈ s,
    Φ (raySandwich k (n - k) (x i).1 * (b i).1)
  let S₂ : ℂ := ∑ k ∈ Finset.Ico 1 n, ∑ i ∈ s,
    Φ (raySandwich (k - 1) (n - k - 1) (x i).1 * (b i).1)
  have hsum_eq :
      (∑ i ∈ s, groupTrace (FreeGroup Bool)
          ⟨sphereMul n (x i).1 * (b i).1,
            mul_mem (sphereMul_mem_groupVonNeumannAlgebra n (x i).2) (hQM (b i).2)⟩) =
        S₁ - S₂ := by
    have h1 : ∀ i ∈ s,
        groupTrace (FreeGroup Bool)
          ⟨sphereMul n (x i).1 * (b i).1,
            mul_mem (sphereMul_mem_groupVonNeumannAlgebra n (x i).2) (hQM (b i).2)⟩ =
          (∑ k ∈ Finset.range (n + 1), Φ (raySandwich k (n - k) (x i).1 * (b i).1)) -
          (∑ k ∈ Finset.Ico 1 n, Φ (raySandwich (k - 1) (n - k - 1) (x i).1 * (b i).1)) := by
      intro i _
      rw [← hΦ_tr ⟨sphereMul n (x i).1 * (b i).1,
        mul_mem (sphereMul_mem_groupVonNeumannAlgebra n (x i).2) (hQM (b i).2)⟩]
      change Φ (sphereMul n (x i).1 * (b i).1) = _
      rw [sphereMul, sub_mul, map_sub, Finset.sum_mul, Finset.sum_mul, map_sum, map_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_comm
  rw [hsum_eq]
  have hcard : ((Finset.range (n + 1)).card : ℝ) + ((Finset.Ico 1 n).card : ℝ) ≤
      2 * (n : ℝ) + 1 := by
    rw [Finset.card_range, Nat.card_Ico]
    have hle : (n + 1) + (n - 1) ≤ 2 * n + 1 := by omega
    exact_mod_cast hle
  calc ‖S₁ - S₂‖
      ≤ ‖S₁‖ + ‖S₂‖ := norm_sub_le S₁ S₂
    _ ≤ (∑ k ∈ Finset.range (n + 1),
          ‖∑ i ∈ s, Φ (raySandwich k (n - k) (x i).1 * (b i).1)‖) +
        (∑ k ∈ Finset.Ico 1 n,
          ‖∑ i ∈ s, Φ (raySandwich (k - 1) (n - k - 1) (x i).1 * (b i).1)‖) :=
        add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _k ∈ Finset.range (n + 1), Znorm) + (∑ _k ∈ Finset.Ico 1 n, Znorm) :=
        add_le_add (Finset.sum_le_sum fun k _ ↦ hterm k (n - k))
          (Finset.sum_le_sum fun k _ ↦ hterm (k - 1) (n - k - 1))
    _ = (((Finset.range (n + 1)).card : ℝ) + ((Finset.Ico 1 n).card : ℝ)) * Znorm := by
        simp [add_mul]
    _ ≤ (2 * (n : ℝ) + 1) * Znorm := mul_le_mul_of_nonneg_right hcard (norm_nonneg _)

/-- Truncated radial Haagerup multiplier $m_{r, N} = \sum_{n=0}^N r^n \chi_n$. -/
noncomputable def haagTrunc (r : ℝ) (N : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2 :=
  ∑ n ∈ Finset.range (N + 1), ((r ^ n : ℝ) : ℂ) • sphereMul n T

theorem haagTrunc_mem_groupVonNeumannAlgebra (r : ℝ) (N : ℕ)
    {T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2}
    (hT : T ∈ groupVonNeumannAlgebra (FreeGroup Bool)) :
    haagTrunc r N T ∈ groupVonNeumannAlgebra (FreeGroup Bool) :=
  sum_mem fun n _ ↦ SMulMemClass.smul_mem _ (sphereMul_mem_groupVonNeumannAlgebra n hT)

theorem haagTrunc_leftRegularCLM (r : ℝ) (N : ℕ) (g : FreeGroup Bool) :
    haagTrunc r N (leftRegularCLM (FreeGroup Bool) g) =
      (if wordLen g ≤ N then ((r ^ wordLen g : ℝ) : ℂ) else 0) •
        leftRegularCLM (FreeGroup Bool) g := by
  dsimp [haagTrunc]
  trans (∑ n ∈ Finset.range (N + 1),
      (((r ^ n : ℝ) : ℂ) * (if wordLen g = n then (1 : ℂ) else 0)) •
        leftRegularCLM (FreeGroup Bool) g)
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [sphereMul_leftRegularCLM, ← Complex.coe_smul, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  by_cases hle : wordLen g ≤ N
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (wordLen g)]
    · simp
    · intro n _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · simp only [hle, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro n hn
    have hlt := Finset.mem_range.mp hn
    have hne : wordLen g ≠ n := by omega
    simp [hne]

theorem haagTrunc_apply_delta_coeff (r : ℝ) (N : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2)
    (g : FreeGroup Bool) :
    (haagTrunc r N T (groupDelta (1 : FreeGroup Bool))) g =
      (if wordLen g ≤ N then ((r ^ wordLen g : ℝ) : ℂ) else 0) *
        (T (groupDelta (1 : FreeGroup Bool))) g := by
  rw [← inner_groupDelta_left, ← inner_groupDelta_left, haagTrunc, sum_apply, inner_sum]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      ⟪groupDelta g,
          (((r ^ n : ℝ) : ℂ) • sphereMul n T) (groupDelta (1 : FreeGroup Bool))⟫_ℂ =
        (((r ^ n : ℝ) : ℂ) * (if wordLen g = n then (1 : ℂ) else 0)) *
          ⟪groupDelta g, T (groupDelta (1 : FreeGroup Bool))⟫_ℂ := fun n _ ↦ by
    rw [smul_apply, inner_smul_right, sphereMul_inner_delta, inv_one, mul_one, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  by_cases hle : wordLen g ≤ N
  · simp only [hle, ↓reduceIte]
    rw [Finset.sum_eq_single (wordLen g)]
    · simp
    · intro n _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
  · simp only [hle, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro n hn
    have hlt := Finset.mem_range.mp hn
    have hne : wordLen g ≠ n := by omega
    simp [hne]

theorem norm_haagMap_sub_haagTrunc_delta_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (M : ℕ)
    (T : lp (fun _ : FreeGroup Bool ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup Bool ↦ ℂ) 2) :
    ‖(haagMap r T - haagTrunc r M T) (groupDelta (1 : FreeGroup Bool))‖ ≤
      r ^ (M + 1) * ‖T (groupDelta (1 : FreeGroup Bool))‖ := by
  let v := (haagMap r T - haagTrunc r M T) (groupDelta (1 : FreeGroup Bool))
  let w := T (groupDelta (1 : FreeGroup Bool))
  have hv_le : ∀ g : FreeGroup Bool,
      ‖v g‖ ^ 2 ≤ (r ^ (M + 1)) ^ 2 * ‖w g‖ ^ 2 := fun g ↦ by
    have hcoeff : v g =
        (if M < wordLen g then ((r ^ wordLen g : ℝ) : ℂ) else 0) * w g := by
      change haagMap r T (groupDelta (1 : FreeGroup Bool)) g -
        haagTrunc r M T (groupDelta (1 : FreeGroup Bool)) g = _
      rw [haagMap_apply_delta_coeff hr0 hr1, haagTrunc_apply_delta_coeff]
      by_cases hle : wordLen g ≤ M
      · have hnot : ¬ M < wordLen g := by omega
        simp [hle, hnot]
      · have hlt : M < wordLen g := by omega
        dsimp [w]; simp [hle, hlt]
    rw [hcoeff, norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    split_ifs with hlt
    · rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _)]
      exact pow_le_pow_left₀ (pow_nonneg hr0 _)
        (pow_le_pow_of_le_one hr0 hr1 (Nat.succ_le_of_lt hlt)) 2
    · rw [norm_zero, zero_pow two_ne_zero]; positivity
  have hsq : ‖v‖ ^ 2 ≤ (r ^ (M + 1) * ‖w‖) ^ 2 := by
    rw [lp_norm_sq_eq_tsum, mul_pow, lp_norm_sq_eq_tsum, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hv_le (lp_summable_norm_sq v)
      ((lp_summable_norm_sq w).mul_left _)
  nlinarith [norm_nonneg v, mul_nonneg (pow_nonneg hr0 (M + 1)) (norm_nonneg w)]

private lemma geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ k ∈ Finset.range K, r ^ k = 1 - r ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hle : (1 - r) * ∑ k ∈ Finset.range K, r ^ k ≤ 1 := by
    rw [hmul]; linarith [pow_nonneg hr0 K]
  calc ∑ k ∈ Finset.range K, r ^ k
      = (1 - r)⁻¹ * ((1 - r) * ∑ k ∈ Finset.range K, r ^ k) := by field_simp [h1r.ne']
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r.le)
    _ = (1 - r)⁻¹ := mul_one _

private lemma weighted_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k ≤ ((1 - r) ^ 2)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k =
      (∑ k ∈ Finset.range K, r ^ k) - (K : ℝ) * r ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]
      push_cast; ring
  have hle : (1 - r) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k ≤ (1 - r)⁻¹ := by
    rw [hmul]
    have hpos : 0 ≤ (K : ℝ) * r ^ K := mul_nonneg (Nat.cast_nonneg K) (pow_nonneg hr0 K)
    linarith [geom_sum_le_inv hr0 hr1 K]
  calc ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k
      = (1 - r)⁻¹ * ((1 - r) * ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k) := by
          field_simp [h1r.ne']
    _ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1r.le)
    _ = ((1 - r) ^ 2)⁻¹ := by rw [← mul_inv, sq]

/-- Explicit tail bound constant for the truncated Haagerup multiplier $m_{r, N}$. -/
noncomputable def haagTruncTail (r : ℝ) (N : ℕ) : ℝ :=
  r ^ (N + 1) * ((2 * (N : ℝ) + 1) / (1 - r) + 2 / (1 - r) ^ 2)

theorem haagTruncTail_def (r : ℝ) (N : ℕ) :
    haagTruncTail r N = r ^ (N + 1) * ((2 * (N : ℝ) + 1) / (1 - r) + 2 / (1 - r) ^ 2) := rfl

theorem haagTruncTail_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    0 ≤ haagTruncTail r N := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  dsimp [haagTruncTail]
  positivity

/-- **Tail difference bilinear tensor bound:** for every $0 \le r < 1$, $N \in \mathbb{N}$,
and injective $Q \le L(\mathbb{F}_2)$,
$$
  \left\|\sum_{i \in s} \tau\bigl((\varphi_r(x_i) - m_{r, N}(x_i)) b_i\bigr)\right\|
  \le \mathrm{tail}(r, N) \left\|\sum_{i \in s} x_i \otimes R_{b_i}\right\|.
$$ -/
theorem injective_haagMap_sub_haagTrunc_bilinear_bound
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool)) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {ι : Type*} (s : Finset ι)
    (x : ι → groupVonNeumannAlgebra (FreeGroup Bool)) (b : ι → Q) :
    ‖(∑ i ∈ s, groupTrace (FreeGroup Bool)
        ⟨haagMap r (x i).1 * (b i).1,
          mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (x i).2) (hQM (b i).2)⟩) -
      (∑ i ∈ s, groupTrace (FreeGroup Bool)
        ⟨haagTrunc r N (x i).1 * (b i).1,
          mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩)‖ ≤
      haagTruncTail r N *
        ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
            tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ := by
  let Znorm : ℝ :=
    ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
        tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖
  let L : ℂ := ∑ i ∈ s, groupTrace (FreeGroup Bool)
    ⟨haagTrunc r N (x i).1 * (b i).1,
      mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩
  let H : ℂ := ∑ i ∈ s, groupTrace (FreeGroup Bool)
    ⟨haagMap r (x i).1 * (b i).1,
      mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (x i).2) (hQM (b i).2)⟩
  let C : ℝ := ∑ i ∈ s, ‖star (b i).1 (groupDelta (1 : FreeGroup Bool))‖ *
      ‖(x i).1 (groupDelta (1 : FreeGroup Bool))‖
  have hstep : ∀ K : ℕ,
      ‖H - L‖ ≤ haagTruncTail r N * Znorm + r ^ (N + K + 1) * C := fun K ↦ by
    let M : ℕ := N + K
    let HM : ℂ := ∑ i ∈ s, groupTrace (FreeGroup Bool)
      ⟨haagTrunc r M (x i).1 * (b i).1,
        mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r M (x i).2) (hQM (b i).2)⟩
    have hsplit : H - L = (H - HM) + (HM - L) := by ring
    have hH_HM : ‖H - HM‖ ≤ r ^ (M + 1) * C := by
      have hsub : H - HM = ∑ i ∈ s,
          ⟪star (b i).1 (groupDelta (1 : FreeGroup Bool)),
            (haagMap r (x i).1 - haagTrunc r M (x i).1)
              (groupDelta (1 : FreeGroup Bool))⟫_ℂ := by
        dsimp [H, HM]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [groupTrace_apply, groupTrace_apply, ← inner_sub_right]
        have h1 : (haagMap r (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) -
            (haagTrunc r M (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) =
            ((haagMap r (x i).1 - haagTrunc r M (x i).1) * (b i).1)
              (groupDelta (1 : FreeGroup Bool)) := by
          rw [sub_mul, sub_apply]
        change ⟪groupDelta (1 : FreeGroup Bool),
          (haagMap r (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) -
          (haagTrunc r M (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool))⟫_ℂ = _
        rw [h1]
        have htr_comm := (isTracialState_groupTrace (FreeGroup Bool)).map_mul_comm
          ⟨haagMap r (x i).1 - haagTrunc r M (x i).1,
            sub_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (x i).2)
              (haagTrunc_mem_groupVonNeumannAlgebra r M (x i).2)⟩
          ⟨(b i).1, hQM (b i).2⟩
        rw [groupTrace_apply, groupTrace_apply] at htr_comm
        change ⟪groupDelta (1 : FreeGroup Bool),
          ((haagMap r (x i).1 - haagTrunc r M (x i).1) * (b i).1)
            (groupDelta (1 : FreeGroup Bool))⟫_ℂ =
          ⟪groupDelta (1 : FreeGroup Bool),
            ((b i).1 * (haagMap r (x i).1 - haagTrunc r M (x i).1))
              (groupDelta (1 : FreeGroup Bool))⟫_ℂ at htr_comm
        change ⟪groupDelta (1 : FreeGroup Bool),
          ((haagMap r (x i).1 - haagTrunc r M (x i).1) * (b i).1)
            (groupDelta (1 : FreeGroup Bool))⟫_ℂ = _
        rw [htr_comm]
        change ⟪groupDelta (1 : FreeGroup Bool),
          (b i).1 ((haagMap r (x i).1 - haagTrunc r M (x i).1)
            (groupDelta (1 : FreeGroup Bool)))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      rw [hsub]
      calc ‖∑ i ∈ s, ⟪star (b i).1 (groupDelta (1 : FreeGroup Bool)),
              (haagMap r (x i).1 - haagTrunc r M (x i).1)
                (groupDelta (1 : FreeGroup Bool))⟫_ℂ‖
          ≤ ∑ i ∈ s, ‖⟪star (b i).1 (groupDelta (1 : FreeGroup Bool)),
              (haagMap r (x i).1 - haagTrunc r M (x i).1)
                (groupDelta (1 : FreeGroup Bool))⟫_ℂ‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ s, ‖star (b i).1 (groupDelta (1 : FreeGroup Bool))‖ *
              (r ^ (M + 1) * ‖(x i).1 (groupDelta (1 : FreeGroup Bool))‖) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left
                (norm_haagMap_sub_haagTrunc_delta_one_le hr0 hr1.le M (x i).1)
                (norm_nonneg _))
        _ = r ^ (M + 1) * C := by
            dsimp [C]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hHM_L : ‖HM - L‖ ≤ haagTruncTail r N * Znorm := by
      have hsub : HM - L = ∑ k ∈ Finset.range K,
          ((r ^ (N + 1 + k) : ℝ) : ℂ) *
            ∑ i ∈ s, groupTrace (FreeGroup Bool)
              ⟨sphereMul (N + 1 + k) (x i).1 * (b i).1,
                mul_mem (sphereMul_mem_groupVonNeumannAlgebra (N + 1 + k) (x i).2)
                  (hQM (b i).2)⟩ := by
        have hdiff_op : ∀ T,
            haagTrunc r M T - haagTrunc r N T =
              ∑ k ∈ Finset.range K,
                ((r ^ (N + 1 + k) : ℝ) : ℂ) • sphereMul (N + 1 + k) T := fun T ↦ by
          dsimp [haagTrunc]
          have hM_eq : M + 1 = (N + 1) + K := by omega
          rw [hM_eq, Finset.sum_range_add, add_sub_cancel_left]
        dsimp [HM, L]
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ i ∈ s,
            groupTrace (FreeGroup Bool)
              ⟨haagTrunc r M (x i).1 * (b i).1,
                mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r M (x i).2) (hQM (b i).2)⟩ -
            groupTrace (FreeGroup Bool)
              ⟨haagTrunc r N (x i).1 * (b i).1,
                mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩ =
            ∑ k ∈ Finset.range K,
              ((r ^ (N + 1 + k) : ℝ) : ℂ) *
                groupTrace (FreeGroup Bool)
                  ⟨sphereMul (N + 1 + k) (x i).1 * (b i).1,
                    mul_mem (sphereMul_mem_groupVonNeumannAlgebra (N + 1 + k) (x i).2)
                      (hQM (b i).2)⟩ := fun i _ ↦ by
          rw [groupTrace_apply, groupTrace_apply, ← inner_sub_right]
          have h1 : (haagTrunc r M (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) -
              (haagTrunc r N (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) =
              ((haagTrunc r M (x i).1 - haagTrunc r N (x i).1) * (b i).1)
                (groupDelta (1 : FreeGroup Bool)) := by
            rw [sub_mul, sub_apply]
          change ⟪groupDelta (1 : FreeGroup Bool),
            (haagTrunc r M (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool)) -
            (haagTrunc r N (x i).1 * (b i).1) (groupDelta (1 : FreeGroup Bool))⟫_ℂ = _
          rw [h1, hdiff_op, Finset.sum_mul, sum_apply, inner_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_mul_assoc, smul_apply, inner_smul_right, groupTrace_apply]
        rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hsub]
      have hsum_coeff :
          ∑ k ∈ Finset.range K, r ^ (N + 1 + k) * (2 * ((N + 1 + k : ℕ) : ℝ) + 1) ≤
            haagTruncTail r N := by
        have hrew : ∀ k : ℕ,
            r ^ (N + 1 + k) * (2 * ((N + 1 + k : ℕ) : ℝ) + 1) =
              r ^ (N + 1) *
                ((2 * (N : ℝ) + 1) * r ^ k + 2 * (((k : ℝ) + 1) * r ^ k)) := fun k ↦ by
          rw [pow_add]
          push_cast; ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp [haagTruncTail]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 K) (by positivity))
          (mul_le_mul_of_nonneg_left (weighted_geom_sum_le hr0 hr1 K) zero_le_two)
      calc ‖∑ k ∈ Finset.range K, ((r ^ (N + 1 + k) : ℝ) : ℂ) *
              ∑ i ∈ s, groupTrace (FreeGroup Bool)
                ⟨sphereMul (N + 1 + k) (x i).1 * (b i).1,
                  mul_mem (sphereMul_mem_groupVonNeumannAlgebra (N + 1 + k) (x i).2)
                    (hQM (b i).2)⟩‖
          ≤ ∑ k ∈ Finset.range K,
              ‖((r ^ (N + 1 + k) : ℝ) : ℂ) *
                ∑ i ∈ s, groupTrace (FreeGroup Bool)
                  ⟨sphereMul (N + 1 + k) (x i).1 * (b i).1,
                    mul_mem (sphereMul_mem_groupVonNeumannAlgebra (N + 1 + k) (x i).2)
                      (hQM (b i).2)⟩‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K,
              r ^ (N + 1 + k) * (2 * ((N + 1 + k : ℕ) : ℝ) + 1) * Znorm := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0 _), mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr0 _)
            exact injective_sphereMul_bilinear_bound hQM hQinj (N + 1 + k) s x b
        _ = (∑ k ∈ Finset.range K,
              r ^ (N + 1 + k) * (2 * ((N + 1 + k : ℕ) : ℝ) + 1)) * Znorm :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ haagTruncTail r N * Znorm :=
            mul_le_mul_of_nonneg_right hsum_coeff (norm_nonneg _)
    calc ‖H - L‖ = ‖(H - HM) + (HM - L)‖ := by rw [hsplit]
      _ ≤ ‖H - HM‖ + ‖HM - L‖ := norm_add_le _ _
      _ ≤ r ^ (M + 1) * C + haagTruncTail r N * Znorm := add_le_add hH_HM hHM_L
      _ = haagTruncTail r N * Znorm + r ^ (N + K + 1) * C := by ring
  have htend :
      Filter.Tendsto (fun K : ℕ ↦ haagTruncTail r N * Znorm + r ^ (N + K + 1) * C)
        Filter.atTop (nhds (haagTruncTail r N * Znorm + 0 * C)) := by
    refine tendsto_const_nhds.add (Filter.Tendsto.mul_const C ?_)
    have hpow : Filter.Tendsto (fun K : ℕ ↦ r ^ (N + 1) * r ^ K) Filter.atTop
        (nhds (r ^ (N + 1) * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    rw [mul_zero] at hpow
    refine hpow.congr fun K ↦ ?_
    rw [← pow_add, show N + 1 + K = N + K + 1 by omega]
  rw [zero_mul, add_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- **Truncated Haagerup bilinear tensor bound for injective $Q \le L(\mathbb{F}_2)$.** -/
theorem injective_haagTrunc_bilinear_bound
    {Q : VonNeumannAlgebra (lp (fun _ : FreeGroup Bool ↦ ℂ) 2)}
    (hQM : Q ≤ groupVonNeumannAlgebra (FreeGroup Bool)) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {ι : Type*} (s : Finset ι)
    (x : ι → groupVonNeumannAlgebra (FreeGroup Bool)) (b : ι → Q) :
    ‖∑ i ∈ s, groupTrace (FreeGroup Bool)
        ⟨haagTrunc r N (x i).1 * (b i).1,
          mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩‖ ≤
      (1 + haagTruncTail r N) *
        ‖∑ i ∈ s, tensorLeftOp (FreeGroup Bool) (x i).1 *
            tensorRightOp (FreeGroup Bool) (rightMulOp ⟨(b i).1, hQM (b i).2⟩)‖ := by
  let L : ℂ := ∑ i ∈ s, groupTrace (FreeGroup Bool)
    ⟨haagTrunc r N (x i).1 * (b i).1,
      mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩
  let H : ℂ := ∑ i ∈ s, groupTrace (FreeGroup Bool)
    ⟨haagMap r (x i).1 * (b i).1,
      mul_mem (haagMap_mem_groupVonNeumannAlgebra hr0 hr1.le (x i).2) (hQM (b i).2)⟩
  have h1 := injective_haagMap_bilinear_bound hQM hQinj hr0 hr1.le s x b
  have h2 := injective_haagMap_sub_haagTrunc_bilinear_bound hQM hQinj hr0 hr1 N s x b
  have htri : ‖L‖ ≤ ‖H‖ + ‖H - L‖ := by
    have := norm_sub_le H (H - L)
    simpa using this
  linarith

/-- For every $0 \le r < 1$ and $\delta > 0$, the truncation tail $\mathrm{tail}(r, N)$ is
eventually strictly smaller than $\delta$. -/
theorem exists_haagTruncTail_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, haagTruncTail r N < δ := by
  by_cases hr_zero : r = 0
  · refine ⟨0, ?_⟩
    subst hr_zero; simpa [haagTruncTail] using hδ
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    let s : ℝ := r⁻¹ - 1
    have hs_pos : 0 < s := sub_pos.mpr ((one_lt_inv₀ hr_pos).mpr hr1)
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * s ≤ (1 + s) ^ m := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have hnonneg : 0 ≤ (m : ℝ) * s * s := by positivity
        push_cast; nlinarith
    have hpow_le : ∀ m : ℕ, 0 < m →
        r ^ (2 * m) ≤ ((m : ℝ) ^ 2 * s ^ 2)⁻¹ := fun m hm ↦ by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h1 : (m : ℝ) * s ≤ (1 + s) ^ m := by linarith [hbern m]
      have h2 : ((m : ℝ) * s) ^ 2 ≤ ((1 + s) ^ m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have h3 : ((1 + s) ^ m) ^ 2 = (r ^ (2 * m))⁻¹ := by
        have h1s : 1 + s = r⁻¹ := by dsimp [s]; ring
        rw [h1s, ← pow_mul, mul_comm m 2, inv_pow]
      rw [h3, mul_pow] at h2
      have hden : 0 < (m : ℝ) ^ 2 * s ^ 2 := by positivity
      have hr2m : 0 < r ^ (2 * m) := pow_pos hr_pos _
      calc r ^ (2 * m) = ((r ^ (2 * m))⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ ((m : ℝ) ^ 2 * s ^ 2)⁻¹ := inv_anti₀ hden h2
    let A : ℝ := (5 / (1 - r) + 2 / (1 - r) ^ 2) / s ^ 2
    obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (A / δ))
    have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    have hAd : A / δ < m := (le_max_right _ _).trans_lt hm
    refine ⟨2 * m, ?_⟩
    have hN1 : r ^ (2 * m + 1) ≤ r ^ (2 * m) := by
      rw [pow_succ]; nlinarith [pow_nonneg hr0 (2 * m)]
    have hterm : (2 * ((2 * m : ℕ) : ℝ) + 1) / (1 - r) + 2 / (1 - r) ^ 2 ≤
        (m : ℝ) * (5 / (1 - r) + 2 / (1 - r) ^ 2) := by
      have h1 : 2 * ((2 * m : ℕ) : ℝ) + 1 ≤ 5 * (m : ℝ) := by push_cast; linarith
      have h2 : (2 : ℝ) / (1 - r) ^ 2 ≤ (m : ℝ) * (2 / (1 - r) ^ 2) := by
        nlinarith [show (0 : ℝ) < 2 / (1 - r) ^ 2 by positivity]
      have h3 : (2 * ((2 * m : ℕ) : ℝ) + 1) / (1 - r) ≤ (m : ℝ) * (5 / (1 - r)) := by
        rw [show (m : ℝ) * (5 / (1 - r)) = (5 * (m : ℝ)) / (1 - r) by ring]
        exact div_le_div_of_nonneg_right h1 h1r.le
      linarith
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    calc haagTruncTail r (2 * m)
        ≤ r ^ (2 * m) * ((m : ℝ) * (5 / (1 - r) + 2 / (1 - r) ^ 2)) :=
          mul_le_mul hN1 hterm (by positivity) (pow_nonneg hr0 _)
      _ ≤ ((m : ℝ) ^ 2 * s ^ 2)⁻¹ * ((m : ℝ) * (5 / (1 - r) + 2 / (1 - r) ^ 2)) :=
          mul_le_mul_of_nonneg_right (hpow_le m hm_pos) (by positivity)
      _ = A / (m : ℝ) := by
          dsimp [A]; field_simp [hm_rpos.ne', hs_pos.ne']
      _ < δ := by
          rw [div_lt_iff₀ hm_rpos]
          have := (div_lt_iff₀ hδ).mp hAd
          linarith

end SphereMultipliers

end VonNeumannAlgebra
