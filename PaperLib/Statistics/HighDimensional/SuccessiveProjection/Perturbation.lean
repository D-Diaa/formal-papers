module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.HighDimensional.SuccessiveProjection.Basic

import PaperLib.Statistics.HighDimensional.BasisPursuit

/-!
# Successive Projection Algorithm (SPA): Perturbation Stability and Membership Recovery

Gillis–Vavasis perturbation stability and end-to-end simplex membership-matrix recovery for the
Successive Projection Algorithm (`U = Θ * W + N`), built on
`PaperLib.Statistics.HighDimensional.SuccessiveProjection.Basic`:

1. **Gillis–Vavasis perturbation stability**: explicit-constant vertex identifiability
   (`Matrix.spa_perturbed_recovery`) under bounded rowwise noise
   `160 * κ(W)^2 * √r * N.maxRowEuclideanNorm ≤ W.singularValue (r - 1)`.
2. **Membership matrix recovery**: inverse-perturbed vertex-to-membership error bound
   (`Matrix.spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le_of_vertices`) and full
   end-to-end bound (`Matrix.spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le`).
3. **Non-vacuity witness**: concrete `Fin 3 × Fin 2` perturbed recovery witness
   (`Matrix.spa_perturbed_witness_fin3`).

## Main declarations

- `Matrix.spa_perturbed_recovery`,
  `Matrix.spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le_of_vertices`,
  `Matrix.spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le`,
  `Matrix.spa_perturbed_witness_fin3`.
-/

public section

namespace Matrix

open PaperLib.Matrix

private lemma permMatrix_mul_eq_submatrix {n p R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (σ : Equiv.Perm n) (A : Matrix n p R) :
    Equiv.Perm.permMatrix R σ * A = A.submatrix σ id := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, id_eq]
  exact congrFun (permMatrix_mulVec (R := R) (σ := σ) (v := fun k ↦ A k j)) i

private lemma mul_permMatrix_symm_eq_submatrix {m n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix m n R) (σ : Equiv.Perm n) :
    A * Equiv.Perm.permMatrix R σ.symm = A.submatrix id σ := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, id_eq]
  change (A i ᵥ* Equiv.Perm.permMatrix R σ.symm) j = A i (σ j)
  rw [vecMul_permMatrix]; simp

private lemma piSingle_vecMul_matrix {r : ℕ} (l : Fin r) (W : Matrix (Fin r) (Fin r) ℝ) :
    (Pi.single l (1 : ℝ)) ᵥ* W = W l := by ext j; simp [vecMul, dotProduct, Pi.single_apply]

private lemma piSingle_dotProduct_piSingle {r : ℕ} (a b : Fin r) :
    Pi.single a (1 : ℝ) ⬝ᵥ Pi.single b (1 : ℝ) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h; simp [dotProduct, Pi.single_apply]
  · rw [dotProduct]; exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases ha : i = a
      · subst ha; simp [h]
      · simp [Pi.single_apply, ha]

private lemma finset_sum_vecMul {ι n p : Type*} [Fintype n] (s : Finset ι)
    (f : ι → n → ℝ) (A : Matrix n p ℝ) : (∑ k ∈ s, f k) ᵥ* A = ∑ k ∈ s, f k ᵥ* A := by
  ext j; simp only [vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

private lemma injective_snoc {s r : ℕ} {f : Fin s → Fin r} (hf : Function.Injective f)
    {l₀ : Fin r} (hl₀ : ∀ t : Fin s, l₀ ≠ f t) : Function.Injective (Fin.snoc f l₀) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last => induction b using Fin.lastCases with
    | last => rfl
    | cast b' => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab (hl₀ b')
  | cast a' => induction b using Fin.lastCases with
    | last => simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hl₀ a')
    | cast b' => simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hf hab)

/-! ### 1. Gillis–Vavasis Perturbation Stability -/

section PerturbedRecovery

private lemma vecMul_eq_mulVec_transpose {m n : Type*} [Fintype m]
    (z : m → ℝ) (W : Matrix m n ℝ) : z ᵥ* W = Wᵀ *ᵥ z := by
  ext j; simp [vecMul, mulVec, dotProduct, mul_comm]

private lemma vecMul_vecL2Norm_le_spectralNorm {r : ℕ}
    (W : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) :
    vecL2Norm (z ᵥ* W) ≤ W.spectralNorm * vecL2Norm z := by
  let e : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z
  have h1 : vecL2Norm (z ᵥ* W) = ‖Wᵀ.toEuclideanLin e‖ := by
    rw [vecMul_eq_mulVec_transpose, vecL2Norm_eq_norm_toLp]; rfl
  rw [h1, vecL2Norm_eq_norm_toLp z]
  exact (norm_toEuclideanLin_le_spectralNorm Wᵀ e).trans_eq (by rw [spectralNorm_transpose])

private lemma singularValue_min_mul_vecL2Norm_le_vecMul {r : ℕ} (hr : 1 ≤ r)
    (W : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ) :
    W.singularValue (r - 1) * vecL2Norm z ≤ vecL2Norm (z ᵥ* W) := by
  let e : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z
  have h1 : vecL2Norm (z ᵥ* W) = ‖Wᵀ.toEuclideanLin e‖ := by
    rw [vecMul_eq_mulVec_transpose, vecL2Norm_eq_norm_toLp]; rfl
  rw [h1, vecL2Norm_eq_norm_toLp z, ← singularValue_transpose W (r - 1)]
  exact singularValue_min_mul_norm_le_norm_apply hr Wᵀ e

private lemma vecL2Norm_sum_le {ι n : Type*} [Fintype n] (s : Finset ι) (v : ι → n → ℝ) :
    vecL2Norm (∑ t ∈ s, v t) ≤ ∑ t ∈ s, vecL2Norm (v t) := by
  rw [vecL2Norm_eq_norm_toLp]
  have h : (WithLp.toLp 2 (∑ t ∈ s, v t) : EuclideanSpace ℝ n) =
      ∑ t ∈ s, WithLp.toLp 2 (v t) := by ext j; simp [Finset.sum_apply]
  rw [h]
  exact (norm_sum_le s fun t ↦ (WithLp.toLp 2 (v t) : EuclideanSpace ℝ n)).trans_eq
    (Finset.sum_congr rfl fun t _ ↦ (vecL2Norm_eq_norm_toLp _).symm)

private lemma simplex_close_pure_vecL2Norm_le {r : ℕ} {π : Fin r → ℝ}
    (hnn : ∀ l : Fin r, 0 ≤ π l) (hsum : ∑ l : Fin r, π l = 1)
    (l₀ : Fin r) {α : ℝ} (hα : 1 - π l₀ ≤ α) :
    vecL2Norm (π - Pi.single l₀ 1) ≤ Real.sqrt 2 * α := by
  have hl₀_le : π l₀ ≤ 1 :=
    (Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ l₀)).trans_eq hsum
  have hα_nn : 0 ≤ α := by linarith
  have herase : ∑ l ∈ Finset.univ.erase l₀, π l = 1 - π l₀ := by
    have hs := Finset.add_sum_erase Finset.univ π (Finset.mem_univ l₀); linarith
  have hsq_sum : ∑ l ∈ Finset.univ.erase l₀, π l ^ 2 ≤
      (∑ l ∈ Finset.univ.erase l₀, π l) ^ 2 := by
    calc ∑ l ∈ Finset.univ.erase l₀, π l ^ 2
        = ∑ l ∈ Finset.univ.erase l₀, π l * π l := Finset.sum_congr rfl fun l _ ↦ sq (π l)
      _ ≤ ∑ l ∈ Finset.univ.erase l₀, π l * ∑ k ∈ Finset.univ.erase l₀, π k :=
            Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (fun k _ ↦ hnn k) hl) (hnn l)
      _ = (∑ l ∈ Finset.univ.erase l₀, π l) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hnorm_sq : vecL2NormSq (π - Pi.single l₀ (1 : ℝ)) ≤ 2 * α ^ 2 := by
    simp only [vecL2NormSq_eq_dotProduct, dotProduct, Pi.sub_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀), Pi.single_eq_same]
    have hrest : ∑ l ∈ Finset.univ.erase l₀,
        (π l - (Pi.single l₀ (1 : ℝ) : Fin r → ℝ) l) *
          (π l - (Pi.single l₀ (1 : ℝ) : Fin r → ℝ) l) =
        ∑ l ∈ Finset.univ.erase l₀, π l ^ 2 :=
      Finset.sum_congr rfl fun l hl ↦ by
        rw [Pi.single_eq_of_ne (Finset.mem_erase.mp hl).1, sub_zero, sq]
    rw [hrest]
    have hdiff : (1 - π l₀) ^ 2 ≤ α ^ 2 := (sq_le_sq₀ (by linarith) hα_nn).mpr hα
    nlinarith [show (π l₀ - 1) * (π l₀ - 1) = (1 - π l₀) ^ 2 by ring]
  refine (sq_le_sq₀ (vecL2Norm_nonneg _) (by positivity)).mp ?_
  rw [sq_vecL2Norm, mul_pow, Real.sq_sqrt (by norm_num)]; exact hnorm_sq

private lemma row_close_pure_vecL2Norm_le {r : ℕ} {W : Matrix (Fin r) (Fin r) ℝ}
    (hW_pos : 0 < W.singularValue (r - 1)) {π : Fin r → ℝ}
    (hnn : ∀ l : Fin r, 0 ≤ π l) (hsum : ∑ l : Fin r, π l = 1)
    {n_row : Fin r → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hN : vecL2Norm n_row ≤ ε) (l₀ : Fin r)
    (hα : 1 - π l₀ ≤ 20 * (W.spectralNorm / W.singularValue (r - 1)) *
      ε / W.singularValue (r - 1)) :
    vecL2Norm ((π ᵥ* W + n_row) - W l₀) ≤
      30 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε := by
  have hσK : W.singularValue (r - 1) ≤ W.spectralNorm := by
    rw [← singularValue_zero_eq_spectralNorm]; exact W.singularValue_antitone (Nat.zero_le _)
  have hκ_ge : 1 ≤ W.spectralNorm / W.singularValue (r - 1) := (one_le_div hW_pos).mpr hσK
  have heq : (π ᵥ* W + n_row) - W l₀ = (π - Pi.single l₀ 1) ᵥ* W + n_row := by
    rw [← piSingle_vecMul_matrix l₀ W, sub_vecMul]; abel
  have hsqrt2 : Real.sqrt 2 ≤ 71 / 50 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi := simplex_close_pure_vecL2Norm_le hnn hsum l₀ hα
  calc vecL2Norm ((π ᵥ* W + n_row) - W l₀)
      = vecL2Norm ((π - Pi.single l₀ 1) ᵥ* W + n_row) := by rw [heq]
    _ ≤ vecL2Norm ((π - Pi.single l₀ 1) ᵥ* W) + vecL2Norm n_row := vecL2Norm_add_le _ _
    _ ≤ W.spectralNorm * vecL2Norm (π - Pi.single l₀ 1) + ε :=
          add_le_add (vecMul_vecL2Norm_le_spectralNorm W _) hN
    _ ≤ W.spectralNorm * (Real.sqrt 2 * (20 * (W.spectralNorm / W.singularValue (r - 1)) *
          ε / W.singularValue (r - 1))) + ε :=
          add_le_add (mul_le_mul_of_nonneg_left hpi W.spectralNorm_nonneg) le_rfl
    _ = 20 * Real.sqrt 2 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε + ε := by
          field_simp [hW_pos.ne']
    _ ≤ 20 * (71 / 50) * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε +
          (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε := by
          refine add_le_add ?_ (le_mul_of_one_le_left hε (by nlinarith))
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt2 (by norm_num)) (sq_nonneg _)) hε
    _ ≤ 30 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε := by
          have hsq_nn : 0 ≤ (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * ε := by positivity
          linarith

private lemma spaProjMatrix_span_conversion {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (U : Matrix m (Fin r) ℝ) (W : Matrix (Fin r) (Fin r) ℝ) :
    ∀ (k : ℕ) (f : Fin k → Fin r) (c : Fin k → ℝ),
      ∃ d : Fin k → ℝ,
        ∑ t : Fin k, c t • U (U.spaIndex t.1) =
          ∑ t : Fin k, d t • (W (f t) + (U (U.spaIndex t.1) - W (f t)) ᵥ* spaProjMatrix U t.1)
  | 0, _, _ => ⟨0, by simp⟩
  | k + 1, f, c => by
      let g : Fin (k + 1) → Fin r → ℝ :=
        fun t ↦ W (f t) + (U (U.spaIndex t.1) - W (f t)) ᵥ* spaProjMatrix U t.1
      obtain ⟨a, ha⟩ := vecMul_spaProjMatrix_eq_sub_sum U k (U (U.spaIndex k))
      obtain ⟨b, hb⟩ := vecMul_spaProjMatrix_eq_sub_sum U k (W (f (Fin.last k)))
      have hU_last : U (U.spaIndex k) =
          g (Fin.last k) + ∑ t : Fin k, (a t - b t) • U (U.spaIndex t.1) := by
        have hsub : g (Fin.last k) = W (f (Fin.last k)) +
            (U (U.spaIndex k) ᵥ* spaProjMatrix U k - W (f (Fin.last k)) ᵥ* spaProjMatrix U k) := by
          simp only [g, Fin.val_last, sub_vecMul]
        rw [hsub, ha, hb]; simp_rw [sub_smul, Finset.sum_sub_distrib]; abel
      obtain ⟨d₀, hd₀⟩ := spaProjMatrix_span_conversion U W k (fun t ↦ f t.castSucc)
        (fun t ↦ c t.castSucc + c (Fin.last k) * (a t - b t))
      refine ⟨Fin.snoc d₀ (c (Fin.last k)), ?_⟩
      have hsplit : ∑ t : Fin k, (c t.castSucc + c (Fin.last k) * (a t - b t)) •
          U (U.spaIndex t.1) = ∑ t : Fin k, c t.castSucc • U (U.spaIndex t.1) +
            c (Fin.last k) • ∑ t : Fin k, (a t - b t) • U (U.spaIndex t.1) := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [add_smul, smul_smul]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      calc ∑ x : Fin k, c x.castSucc • U (U.spaIndex x.1) + c (Fin.last k) • U (U.spaIndex k)
          = (∑ x : Fin k, c x.castSucc • U (U.spaIndex x.1) +
              c (Fin.last k) • ∑ t : Fin k, (a t - b t) • U (U.spaIndex t.1)) +
              c (Fin.last k) • g (Fin.last k) := by rw [hU_last, smul_add]; abel
        _ = ∑ x : Fin k, d₀ x • (W (f x.castSucc) +
              (U (U.spaIndex x.1) - W (f x.castSucc)) ᵥ* spaProjMatrix U x.1) +
              c (Fin.last k) • g (Fin.last k) := by rw [← hsplit, hd₀]

private lemma spaProjMatrix_lower_bound {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r s : ℕ} (hr : 1 ≤ r) (hs : s ≤ r) (U : Matrix m (Fin r) ℝ)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW_pos : 0 < W.singularValue (r - 1))
    (f : Fin s → Fin r) (hf_inj : Function.Injective f) {η : ℝ} (hη_nn : 0 ≤ η)
    (hf_res : ∀ t : Fin s,
      vecL2Norm ((U (U.spaIndex t.1) - W (f t)) ᵥ* spaProjMatrix U t.1) ≤ η)
    (hη_bound : (W.spectralNorm / W.singularValue (r - 1)) * Real.sqrt r * η ≤
      (1 / 10 : ℝ) * W.singularValue (r - 1))
    (z : Fin r → ℝ) (hz : ∀ t : Fin s, z (f t) = 0) :
    (8 / 9 : ℝ) * W.singularValue (r - 1) * vecL2Norm z ≤
      vecL2Norm ((z ᵥ* W) ᵥ* spaProjMatrix U s) := by
  let Q := spaProjMatrix U s
  let f_res : Fin s → Fin r → ℝ :=
    fun t ↦ (U (U.spaIndex t.1) - W (f t)) ᵥ* spaProjMatrix U t.1
  obtain ⟨c, hc⟩ := vecMul_spaProjMatrix_eq_sub_sum U s (z ᵥ* W)
  obtain ⟨d, hd⟩ := spaProjMatrix_span_conversion U W s f c
  let d_P : Fin r → ℝ := ∑ t : Fin s, d t • Pi.single (f t) (1 : ℝ)
  have hdPW : d_P ᵥ* W = ∑ t : Fin s, d t • W (f t) := by
    rw [finset_sum_vecMul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_vecMul, piSingle_vecMul_matrix]
  have hdecomp : (z ᵥ* W) - (z ᵥ* W) ᵥ* Q = d_P ᵥ* W + ∑ t : Fin s, d t • f_res t := by
    have h1 : (z ᵥ* W) - (z ᵥ* W) ᵥ* Q = ∑ t : Fin s, d t • (W (f t) + f_res t) := by
      rw [hc, ← hd]; abel
    rw [h1, hdPW, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [smul_add]
  have hdP_norm : vecL2Norm d_P = vecL2Norm d := by
    refine (sq_eq_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)).mp ?_
    rw [sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct]
    simp only [d_P, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      piSingle_dotProduct_piSingle]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne
      rw [ite_eq_right (fun heq ↦ absurd (hf_inj heq) hne), mul_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hzdP : z ⬝ᵥ d_P = 0 := by
    simp only [d_P, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    exact Finset.sum_eq_zero fun t _ ↦ by
      have hz1 : z ⬝ᵥ Pi.single (f t) (1 : ℝ) = z (f t) := by simp [dotProduct, Pi.single_apply]
      rw [hz1, hz t, mul_zero]
  have hz_le : vecL2Norm z ≤ vecL2Norm (z - d_P) := by
    refine (sq_le_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)).mp ?_
    rw [sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_sub, hzdP]; linarith [vecL2NormSq_nonneg d_P]
  have hf_sum_norm : vecL2Norm (∑ t : Fin s, d t • f_res t) ≤ Real.sqrt r * η * vecL2Norm d := by
    have hL1 := vecL1Norm_le_sqrt_card_mul_vecL2Norm d; rw [Fintype.card_fin] at hL1
    calc vecL2Norm (∑ t : Fin s, d t • f_res t)
        ≤ ∑ t : Fin s, vecL2Norm (d t • f_res t) := vecL2Norm_sum_le _ _
      _ = ∑ t : Fin s, |d t| * vecL2Norm (f_res t) :=
            Finset.sum_congr rfl fun t _ ↦ vecL2Norm_smul _ _
      _ ≤ ∑ t : Fin s, |d t| * η :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hf_res t) (abs_nonneg _)
      _ = vecL1Norm d * η := by rw [← Finset.sum_mul]; rfl
      _ ≤ (Real.sqrt s * vecL2Norm d) * η := mul_le_mul_of_nonneg_right hL1 hη_nn
      _ ≤ Real.sqrt r * η * vecL2Norm d :=
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt (Nat.cast_le.mpr hs)) (vecL2Norm_nonneg d)) hη_nn).trans_eq
              (by ring)
  have hσK : W.singularValue (r - 1) ≤ W.spectralNorm := by
    rw [← singularValue_zero_eq_spectralNorm]; exact W.singularValue_antitone (Nat.zero_le _)
  have hκ_ge : 1 ≤ W.spectralNorm / W.singularValue (r - 1) := (one_le_div hW_pos).mpr hσK
  have hη_sqrt : Real.sqrt r * η ≤ (1 / 10 : ℝ) * W.singularValue (r - 1) := by
    have : Real.sqrt r * η ≤ (W.spectralNorm / W.singularValue (r - 1)) * Real.sqrt r * η := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg r) hη_nn]
    exact this.trans hη_bound
  have hd_le : vecL2Norm d ≤ (10 / 9 : ℝ) * (W.spectralNorm / W.singularValue (r - 1)) *
      vecL2Norm z := by
    have hlow : W.singularValue (r - 1) * vecL2Norm d ≤ vecL2Norm (d_P ᵥ* W) := by
      rw [← hdP_norm]; exact singularValue_min_mul_vecL2Norm_le_vecMul hr W d_P
    have hupp : vecL2Norm (d_P ᵥ* W) ≤
        W.spectralNorm * vecL2Norm z + Real.sqrt r * η * vecL2Norm d := by
      rw [show d_P ᵥ* W = ((z ᵥ* W) - (z ᵥ* W) ᵥ* Q) - ∑ t : Fin s, d t • f_res t by
        rw [hdecomp]; abel]
      exact (vecL2Norm_sub_le _ _).trans (add_le_add
        ((sub_vecMul_spaProjMatrix_vecL2Norm_le U s _).trans (vecMul_vecL2Norm_le_spectralNorm W z))
        hf_sum_norm)
    have hstep : (9 / 10 : ℝ) * W.singularValue (r - 1) * vecL2Norm d ≤
        W.spectralNorm * vecL2Norm z := by
      nlinarith [mul_le_mul_of_nonneg_right hη_sqrt (vecL2Norm_nonneg d)]
    rw [← le_div_iff₀' (show 0 < (9 / 10 : ℝ) * W.singularValue (r - 1) by positivity)] at hstep
    exact hstep.trans_eq (by field_simp [hW_pos.ne'])
  have h1 : W.singularValue (r - 1) * vecL2Norm z ≤ vecL2Norm ((z - d_P) ᵥ* W) :=
    (mul_le_mul_of_nonneg_left hz_le hW_pos.le).trans
      (singularValue_min_mul_vecL2Norm_le_vecMul hr W (z - d_P))
  have h2 : vecL2Norm ((z - d_P) ᵥ* W) ≤
      vecL2Norm ((z ᵥ* W) ᵥ* Q) + Real.sqrt r * η * vecL2Norm d := by
    rw [show (z - d_P) ᵥ* W = (z ᵥ* W) ᵥ* Q + ∑ t : Fin s, d t • f_res t by
      rw [sub_vecMul, eq_sub_of_add_eq hdecomp.symm]; abel]
    exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl hf_sum_norm)
  have h3 : Real.sqrt r * η * vecL2Norm d ≤ (1 / 9 : ℝ) * W.singularValue (r - 1) * vecL2Norm z :=
    calc Real.sqrt r * η * vecL2Norm d
        ≤ Real.sqrt r * η *
            ((10 / 9 : ℝ) * (W.spectralNorm / W.singularValue (r - 1)) * vecL2Norm z) :=
              mul_le_mul_of_nonneg_left hd_le (mul_nonneg (Real.sqrt_nonneg _) hη_nn)
      _ = (10 / 9 : ℝ) * ((W.spectralNorm / W.singularValue (r - 1)) * Real.sqrt r * η) *
            vecL2Norm z := by ring
      _ ≤ (10 / 9 : ℝ) * ((1 / 10 : ℝ) * W.singularValue (r - 1)) * vecL2Norm z :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hη_bound (by norm_num)) (vecL2Norm_nonneg z)
      _ = (1 / 9 : ℝ) * W.singularValue (r - 1) * vecL2Norm z := by ring
  linarith

private lemma simplex_balance_eq_pert {ι n : Type*} [Fintype ι] [Fintype n]
    {π : ι → ℝ} (hsum : ∑ l : ι, π l = 1) (w : ι → n → ℝ) (M : ℝ) :
    (∑ l : ι, π l * (M ^ 2 - vecL2NormSq (w l))) +
      (1 / 2 : ℝ) * ∑ l : ι, ∑ l' : ι, π l * π l' * vecL2NormSq (w l - w l') =
      M ^ 2 - vecL2NormSq (fun k : n ↦ ∑ l : ι, π l * w l k) := by
  have hvar := simplex_convex_comb_vecL2NormSq_eq π hsum w
  have hMsq : ∑ l : ι, π l * M ^ 2 = M ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hMsq]; linarith

private lemma perturbed_simplex_weights {r : ℕ} {π : Fin r → ℝ}
    (hnn : ∀ l : Fin r, 0 ≤ π l) (hsum : ∑ l : Fin r, π l = 1)
    (S : Finset (Fin r)) (hSc : (Finset.univ \ S).Nonempty)
    (w : Fin r → Fin r → ℝ) {σ_min K ε M_w : ℝ} (hσ : 0 < σ_min) (hσK : σ_min ≤ K)
    (hε : 0 ≤ ε) (hnoise : 160 * (K / σ_min) ^ 2 * ε ≤ σ_min)
    (hMw_le : ∀ l : Fin r, vecL2Norm (w l) ≤ M_w) (hMw_le_K : M_w ≤ K)
    (hw_S : ∀ l ∈ S, vecL2Norm (w l) ≤ (3 / 16 : ℝ) * σ_min)
    (hw_Sc : ∀ l ∉ S, (8 / 9 : ℝ) * σ_min ≤ vecL2Norm (w l))
    (hw_sep : ∀ l ∉ S, ∀ l' ∉ S, l ≠ l' → σ_min ^ 2 ≤ vecL2NormSq (w l - w l'))
    (hcomb_ge : M_w - 2 * ε ≤ vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, π l * w l k)) :
    ∃ l₀ ∈ Finset.univ \ S, 0 < M_w ∧
      (∑ l ∈ S, π l) ≤ (64 / 15 : ℝ) * (ε / M_w) ∧
      (∑ l ∈ (Finset.univ \ S).erase l₀, π l) ≤ (160 / 19 : ℝ) * (K / σ_min) * (ε / σ_min) ∧
      1 - π l₀ ≤ 20 * (K / σ_min) * ε / σ_min ∧
      ∑ l ∈ (Finset.univ \ S).erase l₀, π l * vecL2NormSq (w l - w l₀) ≤ (64 / 7 : ℝ) * K * ε := by
  have hK_pos : 0 < K := by linarith
  have hκ_ge : 1 ≤ K / σ_min := (one_le_div hσ).mpr hσK
  have hδ_nn : 0 ≤ ε / σ_min := div_nonneg hε hσ.le
  have hκδ : (K / σ_min) * (ε / σ_min) ≤ 1 / 160 := by
    have h1 : 160 * (K / σ_min) ^ 2 * (ε / σ_min) ≤ 1 := by
      rw [show 160 * (K / σ_min) ^ 2 * (ε / σ_min) = (160 * (K / σ_min) ^ 2 * ε) / σ_min by ring]
      exact (div_le_one hσ).mpr hnoise
    nlinarith [mul_nonneg (show 0 ≤ K / σ_min by linarith) hδ_nn]
  have hδ_small : ε / σ_min ≤ 1 / 160 := by nlinarith
  have ⟨l₁, hl₁⟩ := hSc
  have hMw_low : (3 / 4 : ℝ) * σ_min ≤ M_w := by
    have := (hw_Sc l₁ (Finset.mem_sdiff.mp hl₁).2).trans (hMw_le l₁); linarith
  have hMw_pos : 0 < M_w := by linarith
  have hMw_2ε : 0 ≤ M_w - 2 * ε := by
    have hε_le : ε ≤ (1 / 160 : ℝ) * σ_min := (div_le_iff₀ hσ).mp hδ_small; linarith
  have hcomb_sq : (M_w - 2 * ε) ^ 2 ≤ vecL2NormSq (fun k : Fin r ↦ ∑ l : Fin r, π l * w l k) := by
    rw [← sq_vecL2Norm]; exact (sq_le_sq₀ hMw_2ε (vecL2Norm_nonneg _)).mpr hcomb_ge
  set T₁ : ℝ := ∑ l : Fin r, π l * (M_w ^ 2 - vecL2NormSq (w l))
  set T₂ : ℝ := ∑ l : Fin r, ∑ l' : Fin r, π l * π l' * vecL2NormSq (w l - w l')
  have hbal : T₁ + (1 / 2 : ℝ) * T₂ ≤ 4 * M_w * ε := by
    have heq := simplex_balance_eq_pert hsum w M_w
    change T₁ + (1 / 2 : ℝ) * T₂ = M_w ^ 2 - vecL2NormSq (fun k ↦ ∑ l, π l * w l k) at heq
    nlinarith [sq_nonneg ε]
  have hT₁_term_nn (l : Fin r) : 0 ≤ π l * (M_w ^ 2 - vecL2NormSq (w l)) := mul_nonneg (hnn l) <| by
    rw [← sq_vecL2Norm]; have := hMw_le l; nlinarith [vecL2Norm_nonneg (w l)]
  have hT₂_term_nn (l l' : Fin r) : 0 ≤ π l * π l' * vecL2NormSq (w l - w l') :=
    mul_nonneg (mul_nonneg (hnn l) (hnn l')) (vecL2NormSq_nonneg _)
  have hT₁_nn : 0 ≤ T₁ := Finset.sum_nonneg fun l _ ↦ hT₁_term_nn l
  have hT₂_nn : 0 ≤ T₂ := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun l' _ ↦ hT₂_term_nn l l'
  set Sc : Finset (Fin r) := Finset.univ \ S
  set αS : ℝ := ∑ l ∈ S, π l
  set p : ℝ := ∑ l ∈ Sc, π l
  have hαp : αS + p = 1 := by
    change ∑ l ∈ S, π l + ∑ l ∈ Finset.univ \ S, π l = 1
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S), hsum]
  have hαS_le_Mw : αS ≤ (64 / 15 : ℝ) * (ε / M_w) := by
    have hterm : (15 / 16 : ℝ) * M_w ^ 2 * αS ≤
        ∑ l ∈ S, π l * (M_w ^ 2 - vecL2NormSq (w l)) := by
      rw [show (15 / 16 : ℝ) * M_w ^ 2 * αS = ∑ l ∈ S, π l * ((15 / 16 : ℝ) * M_w ^ 2) by
        rw [← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (hnn l)
      have hwl : vecL2Norm (w l) ≤ (1 / 4 : ℝ) * M_w := (hw_S l hl).trans (by linarith)
      rw [← sq_vecL2Norm]; nlinarith [vecL2Norm_nonneg (w l)]
    have h1 : (15 / 16 : ℝ) * M_w ^ 2 * αS ≤ 4 * M_w * ε := by
      linarith [hterm.trans (Finset.sum_le_univ_sum_of_nonneg hT₁_term_nn)]
    rw [← le_div_iff₀' (show 0 < (15 / 16 : ℝ) * M_w ^ 2 by positivity)] at h1
    exact h1.trans_eq (by field_simp [hMw_pos.ne']; ring)
  have hαS_le_δ : αS ≤ (256 / 45 : ℝ) * (ε / σ_min) :=
    hαS_le_Mw.trans <| (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hε (by positivity) hMw_low) (by norm_num)).trans_eq (by ring)
  have hp_ge : (19 / 20 : ℝ) ≤ p := by linarith
  obtain ⟨l₀, hl₀_mem, hl₀_max⟩ := Finset.exists_max_image Sc π hSc
  have hT₂_low : σ_min ^ 2 * p * (p - π l₀) ≤ T₂ := by
    have hsub1 : ∑ l ∈ Sc, ∑ l' ∈ Sc, π l * π l' * vecL2NormSq (w l - w l') ≤ T₂ :=
      (Finset.sum_le_univ_sum_of_nonneg fun l ↦ Finset.sum_nonneg fun l' _ ↦
        hT₂_term_nn l l').trans (Finset.sum_le_sum fun l _ ↦
          Finset.sum_le_univ_sum_of_nonneg fun l' ↦ hT₂_term_nn l l')
    have hsub2 : ∑ l ∈ Sc, ∑ l' ∈ Sc.erase l, π l * π l' * σ_min ^ 2 ≤
        ∑ l ∈ Sc, ∑ l' ∈ Sc, π l * π l' * vecL2NormSq (w l - w l') :=
      Finset.sum_le_sum fun l hl ↦ (Finset.sum_le_sum fun l' hl' ↦ mul_le_mul_of_nonneg_left
        (hw_sep l (Finset.mem_sdiff.mp hl).2 l'
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hl')).2
          (Finset.ne_of_mem_erase hl').symm) (mul_nonneg (hnn l) (hnn l'))).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset l Sc)
          fun l' _ _ ↦ hT₂_term_nn l l')
    have hsub3 : σ_min ^ 2 * p * (p - π l₀) ≤
        ∑ l ∈ Sc, ∑ l' ∈ Sc.erase l, π l * π l' * σ_min ^ 2 := by
      rw [show σ_min ^ 2 * p * (p - π l₀) = ∑ l ∈ Sc, π l * (p - π l₀) * σ_min ^ 2 by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hsum_er : ∑ l' ∈ Sc.erase l, π l' = p - π l := by
        have := Finset.add_sum_erase Sc π hl; change π l + _ = p at this; linarith
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_er]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [hl₀_max l hl]) (hnn l)) (sq_nonneg _)
    exact hsub3.trans (hsub2.trans hsub1)
  have hpβ_le : p - π l₀ ≤ (160 / 19 : ℝ) * (K / σ_min) * (ε / σ_min) := by
    have hK_mul : 4 * M_w * ε ≤ 4 * K * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMw_le_K (by norm_num)) hε
    have hden_pos : 0 < (1 / 2 : ℝ) * σ_min ^ 2 * p :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hσ)) (by linarith)
    have h1 : p - π l₀ ≤ 4 * K * ε / ((1 / 2 : ℝ) * σ_min ^ 2 * p) :=
      (le_div_iff₀' hden_pos).mpr (by linarith)
    have h2 : 4 * K * ε / ((1 / 2 : ℝ) * σ_min ^ 2 * p) ≤
        4 * K * ε / ((1 / 2 : ℝ) * σ_min ^ 2 * (19 / 20)) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hσ)) (by norm_num))
        (mul_le_mul_of_nonneg_left hp_ge (by positivity))
    exact h1.trans (h2.trans_eq (by field_simp [hσ.ne']; ring))
  have h1β_le : 1 - π l₀ ≤ 20 * (K / σ_min) * ε / σ_min := by
    have h1 : (256 / 45 : ℝ) * (ε / σ_min) ≤ (256 / 45 : ℝ) * ((K / σ_min) * (ε / σ_min)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ_nn hκ_ge) (by norm_num)
    calc 1 - π l₀ = αS + (p - π l₀) := by linarith
      _ ≤ (256 / 45 : ℝ) * ((K / σ_min) * (ε / σ_min)) +
            (160 / 19 : ℝ) * (K / σ_min) * (ε / σ_min) := add_le_add (hαS_le_δ.trans h1) hpβ_le
      _ ≤ 20 * (K / σ_min) * ε / σ_min := by
            have : 0 ≤ (K / σ_min) * (ε / σ_min) := mul_nonneg (by linarith) hδ_nn
            rw [show 20 * (K / σ_min) * ε / σ_min = 20 * ((K / σ_min) * (ε / σ_min)) by ring]
            linarith
  have hβ_ge : (7 / 8 : ℝ) ≤ π l₀ := by
    have : 20 * (K / σ_min) * ε / σ_min = 20 * ((K / σ_min) * (ε / σ_min)) := by ring
    linarith
  have hSc_sq : ∑ l ∈ Sc.erase l₀, π l * vecL2NormSq (w l - w l₀) ≤ (64 / 7 : ℝ) * K * ε := by
    have hsub_sq (l : Fin r) : vecL2NormSq (w l - w l₀) = vecL2NormSq (w l₀ - w l) := by
      rw [← sq_vecL2Norm, ← sq_vecL2Norm, vecL2Norm_sub_comm]
    have hsum_er : π l₀ * ∑ l ∈ Sc.erase l₀, π l * vecL2NormSq (w l - w l₀) ≤ T₂ := by
      rw [Finset.mul_sum]
      calc ∑ l ∈ Sc.erase l₀, π l₀ * (π l * vecL2NormSq (w l - w l₀))
          = ∑ l ∈ Sc.erase l₀, π l₀ * π l * vecL2NormSq (w l₀ - w l) :=
              Finset.sum_congr rfl fun l _ ↦ by rw [hsub_sq l]; ring
        _ ≤ ∑ l : Fin r, π l₀ * π l * vecL2NormSq (w l₀ - w l) :=
              Finset.sum_le_univ_sum_of_nonneg fun l ↦ hT₂_term_nn l₀ l
        _ ≤ T₂ := Finset.single_le_sum
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hT₂_term_nn a b) (Finset.mem_univ l₀)
    have h8 : π l₀ * ∑ l ∈ Sc.erase l₀, π l * vecL2NormSq (w l - w l₀) ≤ 8 * K * ε := by
      have hK_mul : 8 * M_w * ε ≤ 8 * K * ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMw_le_K (by norm_num)) hε
      linarith
    rw [← le_div_iff₀' (show 0 < π l₀ by linarith)] at h8
    exact h8.trans ((div_le_div_of_nonneg_left (by positivity) (by norm_num) hβ_ge).trans_eq
      (by ring))
  have her_eq : ∑ l ∈ Sc.erase l₀, π l = p - π l₀ := by
    have := Finset.add_sum_erase Sc π hl₀_mem; change π l₀ + _ = p at this; linarith
  exact ⟨l₀, hl₀_mem, hMw_pos, hαS_le_Mw, her_eq.symm ▸ hpβ_le, h1β_le, hSc_sq⟩

private lemma perturbed_simplex_er_norm {r : ℕ} {π : Fin r → ℝ} (hnn : ∀ l : Fin r, 0 ≤ π l)
    (T : Finset (Fin r)) (w : Fin r → Fin r → ℝ) (l₀ : Fin r) {σ_min K ε : ℝ}
    (hσ : 0 < σ_min) (hε : 0 ≤ ε) (hσK : σ_min ≤ K)
    (hsum_er : ∑ l ∈ T, π l ≤ (160 / 19 : ℝ) * (K / σ_min) * (ε / σ_min))
    (hsq_er : ∑ l ∈ T, π l * vecL2NormSq (w l - w l₀) ≤ (64 / 7 : ℝ) * K * ε) :
    vecL2Norm (∑ l ∈ T, π l • (w l - w l₀)) ≤ 9 * (K / σ_min) * ε := by
  have hK_pos : 0 < K := lt_of_lt_of_le hσ hσK
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun l ↦ Real.sqrt (π l)) (fun l ↦ Real.sqrt (π l) * vecL2Norm (w l - w l₀))
  have hL : ∑ l ∈ T, Real.sqrt (π l) * (Real.sqrt (π l) * vecL2Norm (w l - w l₀)) =
      ∑ l ∈ T, π l * vecL2Norm (w l - w l₀) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hnn l)]
  have hR1 : ∑ l ∈ T, Real.sqrt (π l) ^ 2 = ∑ l ∈ T, π l :=
    Finset.sum_congr rfl fun l _ ↦ Real.sq_sqrt (hnn l)
  have hR2 : ∑ l ∈ T, (Real.sqrt (π l) * vecL2Norm (w l - w l₀)) ^ 2 =
      ∑ l ∈ T, π l * vecL2NormSq (w l - w l₀) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn l), sq_vecL2Norm]
  rw [hL, hR1, hR2] at hcs
  have hprod_le : (∑ l ∈ T, π l) * ∑ l ∈ T, π l * vecL2NormSq (w l - w l₀) ≤
      (9 * (K / σ_min) * ε) ^ 2 := by
    have h1 := mul_le_mul hsum_er hsq_er
      (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hnn l) (vecL2NormSq_nonneg _)) (by positivity)
    have heq1 : ((160 / 19 : ℝ) * (K / σ_min) * (ε / σ_min)) * ((64 / 7 : ℝ) * K * ε) =
        (10240 / 133 : ℝ) * ((K / σ_min) ^ 2 * ε ^ 2) := by field_simp [hσ.ne']; ring
    have heq2 : (9 * (K / σ_min) * ε) ^ 2 = 81 * ((K / σ_min) ^ 2 * ε ^ 2) := by ring
    rw [heq1] at h1; rw [heq2]
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have hsum_le : ∑ l ∈ T, π l * vecL2Norm (w l - w l₀) ≤ 9 * (K / σ_min) * ε :=
    (sq_le_sq₀ (Finset.sum_nonneg fun l _ ↦ mul_nonneg (hnn l) (vecL2Norm_nonneg _))
      (by positivity)).mp (hcs.trans hprod_le)
  calc vecL2Norm (∑ l ∈ T, π l • (w l - w l₀))
      ≤ ∑ l ∈ T, vecL2Norm (π l • (w l - w l₀)) := vecL2Norm_sum_le T _
    _ = ∑ l ∈ T, π l * vecL2Norm (w l - w l₀) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [vecL2Norm_smul, abs_of_nonneg (hnn l)]
    _ ≤ 9 * (K / σ_min) * ε := hsum_le

private lemma perturbed_simplex_S_norm {r : ℕ} {π : Fin r → ℝ} (hnn : ∀ l : Fin r, 0 ≤ π l)
    (S : Finset (Fin r)) (hSc : (Finset.univ \ S).Nonempty) (w : Fin r → Fin r → ℝ) (l₀ : Fin r)
    {σ_min K ε M_w : ℝ} (hσ : 0 < σ_min) (hσK : σ_min ≤ K) (hε : 0 ≤ ε)
    (hMw_pos : 0 < M_w) (hMw_le : ∀ l : Fin r, vecL2Norm (w l) ≤ M_w)
    (hw_S : ∀ l ∈ S, vecL2Norm (w l) ≤ (3 / 16 : ℝ) * σ_min)
    (hw_Sc : ∀ l ∉ S, (8 / 9 : ℝ) * σ_min ≤ vecL2Norm (w l))
    (hαS_le_Mw : ∑ l ∈ S, π l ≤ (64 / 15 : ℝ) * (ε / M_w)) :
    vecL2Norm (∑ l ∈ S, π l • (w l - w l₀)) ≤ (16 / 3 : ℝ) * (K / σ_min) * ε := by
  have hκ_ge : 1 ≤ K / σ_min := (one_le_div hσ).mpr hσK
  have hMw_low : (12 / 16 : ℝ) * σ_min ≤ M_w := by
    have ⟨l₁, hl₁⟩ := hSc
    have := (hw_Sc l₁ (Finset.mem_sdiff.mp hl₁).2).trans (hMw_le l₁)
    linarith
  calc vecL2Norm (∑ l ∈ S, π l • (w l - w l₀))
      ≤ ∑ l ∈ S, vecL2Norm (π l • (w l - w l₀)) := vecL2Norm_sum_le S _
    _ = ∑ l ∈ S, π l * vecL2Norm (w l - w l₀) :=
          Finset.sum_congr rfl fun l _ ↦ by rw [vecL2Norm_smul, abs_of_nonneg (hnn l)]
    _ ≤ ∑ l ∈ S, π l * ((5 / 4 : ℝ) * M_w) := by
          refine Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left ?_ (hnn l)
          have h1 : vecL2Norm (w l) ≤ (1 / 4 : ℝ) * M_w := (hw_S l hl).trans (by linarith)
          exact (vecL2Norm_sub_le _ _).trans (by linarith [hMw_le l₀])
    _ = (∑ l ∈ S, π l) * ((5 / 4 : ℝ) * M_w) := (Finset.sum_mul _ _ _).symm
    _ ≤ ((64 / 15 : ℝ) * (ε / M_w)) * ((5 / 4 : ℝ) * M_w) :=
          mul_le_mul_of_nonneg_right hαS_le_Mw (by positivity)
    _ = (16 / 3 : ℝ) * ε := by field_simp [hMw_pos.ne']; ring
    _ ≤ (16 / 3 : ℝ) * (K / σ_min) * ε := by nlinarith

private lemma perturbed_simplex_step {r : ℕ} {π : Fin r → ℝ}
    (hnn : ∀ l : Fin r, 0 ≤ π l) (hsum : ∑ l : Fin r, π l = 1)
    (S : Finset (Fin r)) (hSc : (Finset.univ \ S).Nonempty)
    (w : Fin r → Fin r → ℝ) {σ_min K ε M_w : ℝ} (hσ : 0 < σ_min) (hσK : σ_min ≤ K)
    (hε : 0 ≤ ε) (hnoise : 160 * (K / σ_min) ^ 2 * ε ≤ σ_min)
    (hMw_le : ∀ l : Fin r, vecL2Norm (w l) ≤ M_w) (hMw_le_K : M_w ≤ K)
    (hw_S : ∀ l ∈ S, vecL2Norm (w l) ≤ (3 / 16 : ℝ) * σ_min)
    (hw_Sc : ∀ l ∉ S, (8 / 9 : ℝ) * σ_min ≤ vecL2Norm (w l))
    (hw_sep : ∀ l ∉ S, ∀ l' ∉ S, l ≠ l' → σ_min ^ 2 ≤ vecL2NormSq (w l - w l'))
    (hcomb_ge : M_w - 2 * ε ≤ vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, π l * w l k))
    {err : Fin r → ℝ} (herr : vecL2Norm err ≤ ε) :
    ∃ l₀ ∉ S, 1 - π l₀ ≤ 20 * (K / σ_min) * ε / σ_min ∧
      vecL2Norm ((fun k : Fin r ↦ ∑ l : Fin r, π l * (w l k - w l₀ k)) + err) ≤
        16 * (K / σ_min) * ε := by
  obtain ⟨l₀, hl₀_mem, hMw_pos, hαS_le_Mw, her_le, h1β_le, hSc_sq⟩ :=
    perturbed_simplex_weights hnn hsum S hSc w hσ hσK hε hnoise hMw_le hMw_le_K
      hw_S hw_Sc hw_sep hcomb_ge
  have hκ_ge : 1 ≤ K / σ_min := (one_le_div hσ).mpr hσK
  have hsum_vec : (fun k : Fin r ↦ ∑ l : Fin r, π l * (w l k - w l₀ k)) =
      ∑ l ∈ S, π l • (w l - w l₀) +
        ∑ l ∈ (Finset.univ \ S).erase l₀, π l • (w l - w l₀) := by
    ext k
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [← Finset.sum_sdiff (Finset.subset_univ S), add_comm,
      ← Finset.add_sum_erase (Finset.univ \ S) _ hl₀_mem, sub_self, mul_zero, zero_add]
  have hS_norm := perturbed_simplex_S_norm hnn S hSc w l₀ hσ hσK hε hMw_pos hMw_le
    hw_S hw_Sc hαS_le_Mw
  have hSc_norm := perturbed_simplex_er_norm hnn ((Finset.univ \ S).erase l₀) w l₀ hσ hε hσK
    her_le hSc_sq
  refine ⟨l₀, (Finset.mem_sdiff.mp hl₀_mem).2, h1β_le, ?_⟩
  rw [hsum_vec]
  have h1 : vecL2Norm ((∑ l ∈ S, π l • (w l - w l₀) +
      ∑ l ∈ (Finset.univ \ S).erase l₀, π l • (w l - w l₀)) + err) ≤
      vecL2Norm (∑ l ∈ S, π l • (w l - w l₀)) +
        vecL2Norm (∑ l ∈ (Finset.univ \ S).erase l₀, π l • (w l - w l₀)) + vecL2Norm err :=
    (vecL2Norm_add_le _ _).trans (add_le_add (vecL2Norm_add_le _ _) le_rfl)
  have hke_nn : 0 ≤ (K / σ_min) * ε := mul_nonneg (zero_le_one.trans hκ_ge) hε
  have herr_le : vecL2Norm err ≤ (K / σ_min) * ε := herr.trans (le_mul_of_one_le_left hε hκ_ge)
  linarith only [h1, hS_norm, hSc_norm, herr_le, hke_nn]

private lemma perturbed_step_close_and_fresh {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (hr : 1 ≤ r) {Θ : Matrix m (Fin r) ℝ} (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW_pos : 0 < W.singularValue (r - 1))
    (N : Matrix m (Fin r) ℝ)
    (hnoise : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      Real.sqrt r * N.maxRowEuclideanNorm ≤ W.singularValue (r - 1))
    (s : ℕ) (hs : s < r) (f : Fin s → Fin r) (hf_inj : Function.Injective f)
    (hf_pure : ∀ t : Fin s, 1 - Θ ((Θ * W + N).spaIndex t.1) (f t) ≤
      20 * (W.spectralNorm / W.singularValue (r - 1)) *
        N.maxRowEuclideanNorm / W.singularValue (r - 1))
    (hf_res : ∀ t : Fin s,
      vecL2Norm (((Θ * W + N) ((Θ * W + N).spaIndex t.1) - W (f t)) ᵥ*
        spaProjMatrix (Θ * W + N) t.1) ≤
      16 * (W.spectralNorm / W.singularValue (r - 1)) * N.maxRowEuclideanNorm) :
    let U := Θ * W + N
    ∃ l₀ : Fin r, (∀ t : Fin s, l₀ ≠ f t) ∧
      1 - Θ (U.spaIndex s) l₀ ≤
        20 * (W.spectralNorm / W.singularValue (r - 1)) *
          N.maxRowEuclideanNorm / W.singularValue (r - 1) ∧
      vecL2Norm ((U (U.spaIndex s) - W l₀) ᵥ* spaProjMatrix U s) ≤
        16 * (W.spectralNorm / W.singularValue (r - 1)) * N.maxRowEuclideanNorm := by
  intro U
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  let Q := spaProjMatrix U s
  let w : Fin r → Fin r → ℝ := fun l ↦ W l ᵥ* Q
  let S : Finset (Fin r) := Finset.univ.image f
  let M_w := Finset.univ.sup' Finset.univ_nonempty (fun l : Fin r ↦ vecL2Norm (w l))
  have hε : 0 ≤ N.maxRowEuclideanNorm := N.maxRowEuclideanNorm_nonneg
  have hσK : W.singularValue (r - 1) ≤ W.spectralNorm := by
    rw [← singularValue_zero_eq_spectralNorm]; exact W.singularValue_antitone (Nat.zero_le _)
  have hκ_ge : 1 ≤ W.spectralNorm / W.singularValue (r - 1) := (one_le_div hW_pos).mpr hσK
  have hsqrt_r_ge : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hr)
  have hSc : (Finset.univ \ S).Nonempty := by
    by_contra hnone
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnone
    have hcard := Finset.card_le_card hnone
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_image_of_injective _ hf_inj,
      Finset.card_fin] at hcard; omega
  have hnoise_no_r : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      N.maxRowEuclideanNorm ≤ W.singularValue (r - 1) := by
    have : 0 ≤ 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * N.maxRowEuclideanNorm := by
      positivity
    exact (by nlinarith : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      N.maxRowEuclideanNorm ≤ _).trans hnoise
  have hη_bound : (W.spectralNorm / W.singularValue (r - 1)) * Real.sqrt r *
      (16 * (W.spectralNorm / W.singularValue (r - 1)) * N.maxRowEuclideanNorm) ≤
      (1 / 10 : ℝ) * W.singularValue (r - 1) := by linarith
  have hlow := spaProjMatrix_lower_bound hr hs.le U hW_pos f hf_inj (by positivity) hf_res hη_bound
  have hw_Sc : ∀ l ∉ S, (8 / 9 : ℝ) * W.singularValue (r - 1) ≤ vecL2Norm (w l) := fun l hl ↦ by
    let z : Fin r → ℝ := Pi.single l (1 : ℝ)
    have hz (t : Fin s) : z (f t) = 0 := by
      simp [z, show f t ≠ l from fun h ↦ hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)]
    have hz_norm : vecL2Norm z = 1 := (sq_eq_sq₀ (vecL2Norm_nonneg _) zero_le_one).mp <| by
      rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct]; simp [z]
    have hbd := hlow z hz
    have hzw : (z ᵥ* W) ᵥ* spaProjMatrix U s = w l := by
      simp only [z, piSingle_vecMul_matrix]; rfl
    rwa [hz_norm, mul_one, hzw] at hbd
  have hw_sep : ∀ l ∉ S, ∀ l' ∉ S, l ≠ l' →
      W.singularValue (r - 1) ^ 2 ≤ vecL2NormSq (w l - w l') := fun l hl l' hl' hne ↦ by
    let z : Fin r → ℝ := Pi.single l (1 : ℝ) - Pi.single l' (1 : ℝ)
    have hz (t : Fin s) : z (f t) = 0 := by
      have h1 : f t ≠ l := fun h ↦ hl (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
      have h2 : f t ≠ l' := fun h ↦ hl' (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, h⟩)
      simp [z, h1, h2]
    have hz_sq : vecL2Norm z ^ 2 = 2 := by
      rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct]
      simp only [z, sub_dotProduct, dotProduct_sub, piSingle_dotProduct_piSingle, ↓reduceIte]
      rw [ite_eq_right hne, ite_eq_right hne.symm]
      norm_num
    have hbd := hlow z hz
    have hzw : (z ᵥ* W) ᵥ* spaProjMatrix U s = w l - w l' := by
      simp only [z, sub_vecMul, piSingle_vecMul_matrix]; rfl
    rw [hzw] at hbd
    have hsq := (sq_le_sq₀ (mul_nonneg (mul_nonneg (by norm_num) hW_pos.le)
      (vecL2Norm_nonneg z)) (vecL2Norm_nonneg _)).mpr hbd
    rw [mul_pow, mul_pow, hz_sq, sq_vecL2Norm] at hsq
    nlinarith [sq_nonneg (W.singularValue (r - 1))]
  have hw_S : ∀ l ∈ S, vecL2Norm (w l) ≤ (3 / 16 : ℝ) * W.singularValue (r - 1) := fun l hl ↦ by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hl
    have hw_eq : w (f t) = (W (f t) - U (U.spaIndex t.1)) ᵥ* Q := by
      rw [sub_vecMul, spaIndex_vecMul_spaProjMatrix_eq_zero U t.isLt, sub_zero]
    have hN_row : vecL2Norm (N (U.spaIndex t.1)) ≤ N.maxRowEuclideanNorm := by
      rw [vecL2Norm_eq_norm_toLp, ← rowL2Norm_eq_norm_toLp]
      exact N.rowL2Norm_le_maxRowEuclideanNorm _
    have hclose := row_close_pure_vecL2Norm_le hW_pos (hΘ_nonneg _) (hΘ_sum _) hε hN_row (f t)
      (hf_pure t)
    calc vecL2Norm (w (f t)) ≤ vecL2Norm (W (f t) - U (U.spaIndex t.1)) := by
            rw [hw_eq]; exact vecMul_spaProjMatrix_vecL2Norm_le U s _
      _ = vecL2Norm (U (U.spaIndex t.1) - W (f t)) := vecL2Norm_sub_comm _ _
      _ ≤ 30 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 * N.maxRowEuclideanNorm := hclose
      _ ≤ (3 / 16 : ℝ) * W.singularValue (r - 1) := by linarith
  have hMw_le_K : M_w ≤ W.spectralNorm := Finset.sup'_le _ _ fun l _ ↦ by
    have h1 : vecL2Norm (Pi.single l (1 : ℝ)) = 1 :=
      (sq_eq_sq₀ (vecL2Norm_nonneg _) zero_le_one).mp <| by
        rw [sq_vecL2Norm, vecL2NormSq_eq_dotProduct]; simp
    calc vecL2Norm (w l) ≤ vecL2Norm (W l) := vecMul_spaProjMatrix_vecL2Norm_le U s _
      _ = vecL2Norm (Pi.single l (1 : ℝ) ᵥ* W) := by rw [piSingle_vecMul_matrix]
      _ ≤ W.spectralNorm * vecL2Norm (Pi.single l (1 : ℝ)) := vecMul_vecL2Norm_le_spectralNorm W _
      _ = W.spectralNorm := by rw [h1, mul_one]
  have hres_row (j : m) : U.spaResidual s j =
      (fun k : Fin r ↦ ∑ l : Fin r, Θ j l * w l k) + N j ᵥ* Q := by
    rw [spaResidual_eq_mul_spaProjMatrix]
    change (Θ j ᵥ* W + N j) ᵥ* Q = _
    rw [add_vecMul]; congr 1
    have hΘj : Θ j = ∑ l : Fin r, Θ j l • Pi.single l (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hΘj]; rw [finset_sum_vecMul, finset_sum_vecMul]; ext k
    simp only [Finset.sum_apply, smul_vecMul, piSingle_vecMul_matrix, Pi.smul_apply, smul_eq_mul]
    rfl
  have hN_proj (j : m) : vecL2Norm (N j ᵥ* Q) ≤ N.maxRowEuclideanNorm :=
    (vecMul_spaProjMatrix_vecL2Norm_le U s _).trans <| by
      rw [vecL2Norm_eq_norm_toLp, ← rowL2Norm_eq_norm_toLp]
      exact N.rowL2Norm_le_maxRowEuclideanNorm j
  have hcomb_ge : M_w - 2 * N.maxRowEuclideanNorm ≤
      vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, Θ (U.spaIndex s) l * w l k) := by
    obtain ⟨lmax, _, hlmax⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin r ↦ vecL2Norm (w l))
    obtain ⟨j₀, hj₀⟩ := hΘ_pure lmax
    have hres_j₀ : U.spaResidual s j₀ = w lmax + N j₀ ᵥ* Q := by
      rw [hres_row j₀, hj₀]; ext k; simp [Pi.single_apply]
    have hnorm_j₀ :
        vecL2Norm (w lmax) ≤ (U.spaResidual s).rowL2Norm j₀ + N.maxRowEuclideanNorm := by
      rw [show w lmax = U.spaResidual s j₀ - N j₀ ᵥ* Q by rw [hres_j₀]; abel,
        rowL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp]
      exact (vecL2Norm_sub_le _ _).trans (add_le_add le_rfl (hN_proj j₀))
    have hnorm_i : (U.spaResidual s).rowL2Norm (U.spaIndex s) ≤
        vecL2Norm (fun k : Fin r ↦ ∑ l : Fin r, Θ (U.spaIndex s) l * w l k) +
          N.maxRowEuclideanNorm := by
      rw [rowL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp, hres_row (U.spaIndex s)]
      exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl (hN_proj _))
    have harg : (U.spaResidual s).rowL2Norm j₀ ≤ (U.spaResidual s).rowL2Norm (U.spaIndex s) := by
      rw [spaIndex_def]; exact rowL2Norm_le_spaArgmaxRow (U.spaResidual s) j₀
    linarith
  obtain ⟨l₀, hl₀_notS, h1_le, hres_le⟩ := perturbed_simplex_step (hΘ_nonneg (U.spaIndex s))
    (hΘ_sum (U.spaIndex s)) S hSc w hW_pos hσK hε hnoise_no_r
    (fun l ↦ Finset.le_sup' (fun k : Fin r ↦ vecL2Norm (w k)) (Finset.mem_univ l))
    hMw_le_K hw_S hw_Sc hw_sep hcomb_ge (hN_proj (U.spaIndex s))
  have hres_eq : (U (U.spaIndex s) - W l₀) ᵥ* Q =
      (fun k : Fin r ↦ ∑ l : Fin r, Θ (U.spaIndex s) l * (w l k - w l₀ k)) +
        N (U.spaIndex s) ᵥ* Q := by
    have hΘi : Θ (U.spaIndex s) = ∑ l : Fin r, Θ (U.spaIndex s) l • Pi.single l (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    have hWl₀ : W l₀ = ∑ l : Fin r, Θ (U.spaIndex s) l • W l₀ := by
      rw [← Finset.sum_smul, hΘ_sum (U.spaIndex s), one_smul]
    have hU_sub : U (U.spaIndex s) - W l₀ =
        (∑ l : Fin r, Θ (U.spaIndex s) l • (W l - W l₀)) + N (U.spaIndex s) := by
      change Θ (U.spaIndex s) ᵥ* W + N (U.spaIndex s) - W l₀ = _
      nth_rw 1 [hΘi, hWl₀]; rw [finset_sum_vecMul, add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [smul_vecMul, piSingle_vecMul_matrix, smul_sub]
    rw [hU_sub, add_vecMul, finset_sum_vecMul]; congr 1; ext k
    simp [smul_vecMul, sub_vecMul, Finset.sum_apply, smul_eq_mul, w]
  refine ⟨l₀, fun t heq ↦ hl₀_notS (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, heq.symm⟩),
    h1_le, ?_⟩
  change vecL2Norm ((U (U.spaIndex s) - W l₀) ᵥ* Q) ≤ _; rwa [hres_eq]

private lemma perturbed_prefix_close {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (hr : 1 ≤ r) {Θ : Matrix m (Fin r) ℝ} (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    {W : Matrix (Fin r) (Fin r) ℝ} (hW_pos : 0 < W.singularValue (r - 1))
    (N : Matrix m (Fin r) ℝ)
    (hnoise : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      Real.sqrt r * N.maxRowEuclideanNorm ≤ W.singularValue (r - 1)) :
    let U := Θ * W + N
    ∀ s : ℕ, s ≤ r → ∃ f : Fin s → Fin r, Function.Injective f ∧
      (∀ t : Fin s, 1 - Θ (U.spaIndex t.1) (f t) ≤
        20 * (W.spectralNorm / W.singularValue (r - 1)) *
          N.maxRowEuclideanNorm / W.singularValue (r - 1)) ∧
      (∀ t : Fin s, vecL2Norm ((U (U.spaIndex t.1) - W (f t)) ᵥ* spaProjMatrix U t.1) ≤
        16 * (W.spectralNorm / W.singularValue (r - 1)) * N.maxRowEuclideanNorm) := by
  intro U s; induction s with
  | zero => intro _; exact ⟨Fin.elim0, fun a _ _ ↦ a.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
  | succ s ih =>
      intro hs; obtain ⟨f, hf_inj, hf_pure, hf_res⟩ := ih (by omega)
      obtain ⟨l₀, hl₀_fresh, hl₀_pure, hl₀_res⟩ := perturbed_step_close_and_fresh hr hΘ_nonneg
        hΘ_sum hΘ_pure hW_pos N hnoise s hs f hf_inj hf_pure hf_res
      refine ⟨Fin.snoc f l₀, injective_snoc hf_inj hl₀_fresh, ?_, ?_⟩
      · intro t; induction t using Fin.lastCases with
        | last => simpa using hl₀_pure
        | cast t => simpa using hf_pure t
      · intro t; induction t using Fin.lastCases with
        | last => simpa using hl₀_res
        | cast t => simpa using hf_res t

/-- **Gillis–Vavasis perturbation stability of SPA**: if `Θ` has simplex rows with at least one
pure node per community, `W` has smallest singular value `σ_min := W.singularValue (r - 1) > 0`,
and `160 * κ(W)^2 * √r * N.maxRowEuclideanNorm ≤ σ_min` (with `κ(W) := W.spectralNorm / σ_min`),
then SPA recovers every community vertex up to a permutation `σ : Equiv.Perm (Fin r)` within
rowwise Euclidean error `30 * κ(W)^2 * N.maxRowEuclideanNorm`, and every selected row has
pure-node weight at least `1 - 20 * κ(W) * N.maxRowEuclideanNorm / σ_min`. -/
theorem spa_perturbed_recovery {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m]
    {r : ℕ} (hr : 1 ≤ r) (Θ : Matrix m (Fin r) ℝ)
    (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l) (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1)
    (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    (W : Matrix (Fin r) (Fin r) ℝ) (hW_pos : 0 < W.singularValue (r - 1))
    (N : Matrix m (Fin r) ℝ)
    (hnoise : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      Real.sqrt r * N.maxRowEuclideanNorm ≤ W.singularValue (r - 1)) :
    let U := Θ * W + N
    let κW := W.spectralNorm / W.singularValue (r - 1)
    ∃ σ : Equiv.Perm (Fin r),
      (∀ s : Fin r, 1 - Θ (U.spaIndex s.1) (σ s) ≤
        20 * κW * N.maxRowEuclideanNorm / W.singularValue (r - 1)) ∧
      (∀ s : Fin r, vecL2Norm (U.spaVertices s - W (σ s)) ≤
        30 * κW ^ 2 * N.maxRowEuclideanNorm) ∧
      (U.spaVertices - Equiv.Perm.permMatrix ℝ σ * W).maxRowEuclideanNorm ≤
        30 * κW ^ 2 * N.maxRowEuclideanNorm := by
  intro U κW
  obtain ⟨f, hf_inj, hf_pure, _⟩ :=
    perturbed_prefix_close hr hΘ_nonneg hΘ_sum hΘ_pure hW_pos N hnoise r le_rfl
  let σ : Equiv.Perm (Fin r) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hσ_pure (s : Fin r) : 1 - Θ (U.spaIndex s.1) (σ s) ≤
      20 * κW * N.maxRowEuclideanNorm / W.singularValue (r - 1) := hf_pure s
  have hvert (s : Fin r) : vecL2Norm (U.spaVertices s - W (σ s)) ≤
      30 * κW ^ 2 * N.maxRowEuclideanNorm := by
    have hN : vecL2Norm (N (U.spaIndex s.1)) ≤ N.maxRowEuclideanNorm := by
      rw [vecL2Norm_eq_norm_toLp, ← rowL2Norm_eq_norm_toLp]
      exact N.rowL2Norm_le_maxRowEuclideanNorm _
    rw [spaVertices_row]
    change vecL2Norm ((Θ (U.spaIndex s.1) ᵥ* W + N (U.spaIndex s.1)) - W (σ s)) ≤ _
    exact row_close_pure_vecL2Norm_le hW_pos (hΘ_nonneg _) (hΘ_sum _)
      N.maxRowEuclideanNorm_nonneg hN (σ s) (hσ_pure s)
  have hκ_nn : 0 ≤ 30 * κW ^ 2 * N.maxRowEuclideanNorm :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) N.maxRowEuclideanNorm_nonneg
  refine ⟨σ, hσ_pure, hvert, ?_⟩
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ hκ_nn]
  intro s
  have hrow : (U.spaVertices - Equiv.Perm.permMatrix ℝ σ * W) s = U.spaVertices s - W (σ s) := by
    ext j; simp [permMatrix_mul_eq_submatrix]
  rw [rowL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp, hrow]; exact hvert s

end PerturbedRecovery

/-! ### 2. Membership Matrix Error Bounds and Non-Vacuity Witness -/

section MembershipRecovery

private lemma maxRowEuclideanNorm_add_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    (A + B).maxRowEuclideanNorm ≤ A.maxRowEuclideanNorm + B.maxRowEuclideanNorm := by
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _
    (add_nonneg A.maxRowEuclideanNorm_nonneg B.maxRowEuclideanNorm_nonneg)]
  exact fun i ↦ (rowL2Norm_add_le A B i).trans
    (add_le_add (A.rowL2Norm_le_maxRowEuclideanNorm i) (B.rowL2Norm_le_maxRowEuclideanNorm i))

private lemma maxRowEuclideanNorm_neg_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : (-A).maxRowEuclideanNorm = A.maxRowEuclideanNorm := by
  have hneg (X : Matrix m n ℝ) : (-X).maxRowEuclideanNorm ≤ X.maxRowEuclideanNorm := by
    rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ X.maxRowEuclideanNorm_nonneg]
    exact fun i ↦ (rowL2Norm_neg X i).le.trans (X.rowL2Norm_le_maxRowEuclideanNorm i)
  exact le_antisymm (hneg A) (by simpa using hneg (-A))

private lemma permMatrix_isOrthonormalCols {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) : (Equiv.Perm.permMatrix ℝ σ).IsOrthonormalCols := by
  rw [isOrthonormalCols_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    mul_inv_cancel, permMatrix_one]

open scoped Matrix.Norms.Frobenius in
private lemma spectralNorm_le_sqrt_card_mul_maxRowEuclideanNorm {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℝ) :
    A.spectralNorm ≤ Real.sqrt r * A.maxRowEuclideanNorm := by
  refine (spectralNorm_le_frobenius_norm A).trans ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) A.maxRowEuclideanNorm_nonneg)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg r)]
  calc ∑ i : Fin r, ∑ j : Fin r, A i j * A i j
      = ∑ i : Fin r, A.rowL2Norm i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          rw [rowL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp, sq_vecL2Norm,
            vecL2NormSq_eq_dotProduct, dotProduct]
    _ ≤ ∑ _i : Fin r, A.maxRowEuclideanNorm ^ 2 := Finset.sum_le_sum fun i _ ↦
          (sq_le_sq₀ (A.rowL2Norm_nonneg i) A.maxRowEuclideanNorm_nonneg).mpr
            (A.rowL2Norm_le_maxRowEuclideanNorm i)
    _ = (r : ℝ) * A.maxRowEuclideanNorm ^ 2 := by simp

private lemma isUnit_and_spectralNorm_inv_le_of_singularValue_pos {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin r) (Fin r) ℝ} (hpos : 0 < A.singularValue (r - 1)) :
    IsUnit A ∧ A⁻¹.spectralNorm ≤ (A.singularValue (r - 1))⁻¹ := by
  have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
    let e : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (x - y)
    have he0 : A.toEuclideanLin e = 0 := by
      ext i; change (A *ᵥ (x - y)) i = 0; rw [Matrix.mulVec_sub, hxy, sub_self]; rfl
    have hbd := singularValue_min_mul_norm_le_norm_apply hr A e
    rw [he0, norm_zero] at hbd
    have he_norm : ‖e‖ = 0 := by nlinarith [norm_nonneg e]
    exact sub_eq_zero.mp (funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v i)
      (norm_eq_zero.mp he_norm))
  have hunit : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hunit, (spectralNorm_le_iff (inv_nonneg.mpr hpos.le)).mpr fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin r) := A⁻¹.toEuclideanLin x
  have hAy : A.toEuclideanLin y = x := by
    ext i
    have h1 : (A * A⁻¹) *ᵥ x.ofLp = x.ofLp := by
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hunit), Matrix.one_mulVec]
    simpa [y, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] using congrFun h1 i
  have hbd := singularValue_min_mul_norm_le_norm_apply hr A y
  rw [hAy] at hbd; exact (le_inv_mul_iff₀ hpos).mpr hbd

private lemma maxRowEuclideanNorm_simplex_mul_le {m : Type*} [Fintype m] {r : ℕ} (hr : 1 ≤ r)
    {A : Matrix m (Fin r) ℝ} (hA_nn : ∀ i l, 0 ≤ A i l) (hA_sum : ∀ i, ∑ l : Fin r, A i l = 1)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    (A * B).maxRowEuclideanNorm ≤ B.maxRowEuclideanNorm := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ B.maxRowEuclideanNorm_nonneg]
  intro i
  have hrow : (A * B) i = fun k ↦ ∑ l : Fin r, A i l * B l k := by
    ext k; simp [Matrix.mul_apply]
  rw [rowL2Norm_eq_norm_toLp, ← vecL2Norm_eq_norm_toLp, hrow]
  refine (simplex_convex_comb_vecL2Norm_le_max (hA_nn i) (hA_sum i) (fun l ↦ B l)).trans ?_
  refine Finset.sup'_le _ _ fun l _ ↦ ?_
  rw [vecL2Norm_eq_norm_toLp, ← rowL2Norm_eq_norm_toLp]
  exact B.rowL2Norm_le_maxRowEuclideanNorm l

/-- **Vertex-to-membership error bound for SPA**: if `U = Θ * W + N` where `Θ` has simplex rows,
`W` has positive smallest singular value `σ_min := W.singularValue (r - 1)`, and the SPA vertices
satisfy `‖U.spaVertices - P * W‖_{2,∞} ≤ δV` with `√r * δV ≤ (3 / 16) * σ_min`, then
`U.spaVertices` is invertible and
`(U.spaMembershipEstimate - Θ * P⁻¹).maxRowEuclideanNorm` is at most
`(16 / 13) * (N.maxRowEuclideanNorm + δV) / σ_min`. -/
theorem spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le_of_vertices
    {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m] {r : ℕ} (hr : 1 ≤ r)
    (Θ : Matrix m (Fin r) ℝ) (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1)
    (W : Matrix (Fin r) (Fin r) ℝ) (hW_pos : 0 < W.singularValue (r - 1))
    (N : Matrix m (Fin r) ℝ) (σ : Equiv.Perm (Fin r)) {δV : ℝ}
    (hvert : ((Θ * W + N).spaVertices - Equiv.Perm.permMatrix ℝ σ * W).maxRowEuclideanNorm ≤ δV)
    (hsmall : Real.sqrt r * δV ≤ (3 / 16 : ℝ) * W.singularValue (r - 1)) :
    let U := Θ * W + N
    IsUnit U.spaVertices ∧
      (U.spaMembershipEstimate - Θ * Equiv.Perm.permMatrix ℝ σ.symm).maxRowEuclideanNorm ≤
        (16 / 13 : ℝ) * (N.maxRowEuclideanNorm + δV) / W.singularValue (r - 1) := by
  intro U
  set Vhat := U.spaVertices
  set P := Equiv.Perm.permMatrix ℝ σ
  set P_inv := Equiv.Perm.permMatrix ℝ σ.symm
  set V := P * W
  have hV_sv : V.singularValue (r - 1) = W.singularValue (r - 1) :=
    (permMatrix_isOrthonormalCols σ).singularValue_mul_left W (r - 1)
  have hspec_diff : (V - Vhat).spectralNorm ≤ (3 / 16 : ℝ) * W.singularValue (r - 1) := by
    rw [← spectralNorm_neg, neg_sub]
    exact (spectralNorm_le_sqrt_card_mul_maxRowEuclideanNorm (Vhat - V)).trans
      ((mul_le_mul_of_nonneg_left hvert (Real.sqrt_nonneg r)).trans hsmall)
  have hweyl := abs_sub_le_iff.mp (abs_singularValue_sub_le V Vhat (r - 1))
  have hVhat_sv : (13 / 16 : ℝ) * W.singularValue (r - 1) ≤ Vhat.singularValue (r - 1) := by
    linarith [hweyl.1]
  obtain ⟨hVhat_unit, hVhat_inv⟩ :=
    isUnit_and_spectralNorm_inv_le_of_singularValue_pos hr
      (by linarith : 0 < Vhat.singularValue (r - 1))
  have hVhat_inv_bd : Vhat⁻¹.spectralNorm ≤ (16 / 13 : ℝ) / W.singularValue (r - 1) :=
    hVhat_inv.trans <| (inv_anti₀ (by positivity) hVhat_sv).trans_eq (by ring)
  have hPP : P_inv * P = 1 := by
    rw [show P_inv = Equiv.Perm.permMatrix ℝ σ⁻¹ from rfl, ← Matrix.permMatrix_mul,
      mul_inv_cancel, permMatrix_one]
  have hVhat_mul_inv : Vhat * Vhat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Vhat).mp hVhat_unit)
  have herr_id : U.spaMembershipEstimate - Θ * P_inv =
      (Θ * P_inv * (V - Vhat) + N) * Vhat⁻¹ := by
    rw [spaMembershipEstimate_def]
    have h1 : Θ * P_inv = Θ * P_inv * (Vhat * Vhat⁻¹) := by rw [hVhat_mul_inv, Matrix.mul_one]
    nth_rw 1 [h1]; rw [← Matrix.mul_assoc, ← Matrix.sub_mul]; congr 1
    have h2 : Θ * W = Θ * P_inv * V := by
      rw [show V = P * W from rfl, ← Matrix.mul_assoc, Matrix.mul_assoc Θ P_inv P, hPP,
        Matrix.mul_one]
    change Θ * W + N - Θ * P_inv * Vhat = _; rw [h2, Matrix.mul_sub]; abel
  have hΘP_nn : ∀ i l, 0 ≤ (Θ * P_inv) i l := fun i l ↦ by
    dsimp only [P_inv]
    rw [mul_permMatrix_symm_eq_submatrix, submatrix_apply, id_eq]
    exact hΘ_nonneg i (σ l)
  have hΘP_sum : ∀ i, ∑ l : Fin r, (Θ * P_inv) i l = 1 := fun i ↦ by
    dsimp only [P_inv]
    simp_rw [mul_permMatrix_symm_eq_submatrix, submatrix_apply, id_eq]
    exact (Equiv.sum_comp σ fun l ↦ Θ i l).trans (hΘ_sum i)
  have hVVhat : (V - Vhat).maxRowEuclideanNorm ≤ δV := by
    rw [← neg_sub, maxRowEuclideanNorm_neg_eq]; exact hvert
  have hnum_bd : (Θ * P_inv * (V - Vhat) + N).maxRowEuclideanNorm ≤ N.maxRowEuclideanNorm + δV :=
    (maxRowEuclideanNorm_add_le _ _).trans <| by
      linarith [maxRowEuclideanNorm_simplex_mul_le hr hΘP_nn hΘP_sum (V - Vhat)]
  refine ⟨hVhat_unit, ?_⟩
  rw [herr_id]
  have hmul : ((Θ * P_inv * (V - Vhat) + N) * Vhat⁻¹).maxRowEuclideanNorm ≤
      (Θ * P_inv * (V - Vhat) + N).maxRowEuclideanNorm * Vhat⁻¹.spectralNorm := by
    open scoped Matrix.Norms.L2Operator in rw [spectralNorm_eq_l2OpNorm]
    exact maxRowEuclideanNorm_mul_le _ _
  refine hmul.trans ?_
  calc (Θ * P_inv * (V - Vhat) + N).maxRowEuclideanNorm * Vhat⁻¹.spectralNorm
      ≤ (N.maxRowEuclideanNorm + δV) * ((16 / 13 : ℝ) / W.singularValue (r - 1)) :=
          mul_le_mul hnum_bd hVhat_inv_bd (spectralNorm_nonneg _)
            (add_nonneg N.maxRowEuclideanNorm_nonneg (hVVhat.trans' (maxRowEuclideanNorm_nonneg _)))
    _ = (16 / 13 : ℝ) * (N.maxRowEuclideanNorm + δV) / W.singularValue (r - 1) := by ring

/-- **End-to-end Gillis–Vavasis membership matrix recovery**: under
`160 * κ(W)^2 * √r * N.maxRowEuclideanNorm ≤ σ_min(W)`, SPA returns an invertible vertex matrix
and recovers `Θ` up to column permutation within rowwise Euclidean error
`40 * κ(W)^2 * N.maxRowEuclideanNorm / σ_min(W)`. -/
theorem spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le
    {m : Type*} [Fintype m] [LinearOrder m] [Nonempty m] {r : ℕ} (hr : 1 ≤ r)
    (Θ : Matrix m (Fin r) ℝ) (hΘ_nonneg : ∀ i l, 0 ≤ Θ i l)
    (hΘ_sum : ∀ i, ∑ l : Fin r, Θ i l = 1) (hΘ_pure : ∀ l : Fin r, ∃ i : m, Θ i = Pi.single l 1)
    (W : Matrix (Fin r) (Fin r) ℝ) (hW_pos : 0 < W.singularValue (r - 1))
    (N : Matrix m (Fin r) ℝ)
    (hnoise : 160 * (W.spectralNorm / W.singularValue (r - 1)) ^ 2 *
      Real.sqrt r * N.maxRowEuclideanNorm ≤ W.singularValue (r - 1)) :
    let U := Θ * W + N
    let κW := W.spectralNorm / W.singularValue (r - 1)
    ∃ σ : Equiv.Perm (Fin r),
      IsUnit U.spaVertices ∧
      (U.spaVertices - Equiv.Perm.permMatrix ℝ σ * W).maxRowEuclideanNorm ≤
        30 * κW ^ 2 * N.maxRowEuclideanNorm ∧
      (U.spaMembershipEstimate - Θ * Equiv.Perm.permMatrix ℝ σ.symm).maxRowEuclideanNorm ≤
        40 * κW ^ 2 * N.maxRowEuclideanNorm / W.singularValue (r - 1) := by
  intro U κW
  obtain ⟨σ, _, _, hvert⟩ := spa_perturbed_recovery hr Θ hΘ_nonneg hΘ_sum hΘ_pure W hW_pos N hnoise
  have hsmall : Real.sqrt r * (30 * κW ^ 2 * N.maxRowEuclideanNorm) ≤
      (3 / 16 : ℝ) * W.singularValue (r - 1) := by linarith
  obtain ⟨hunit, hmem⟩ := spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le_of_vertices
    hr Θ hΘ_nonneg hΘ_sum W hW_pos N σ hvert hsmall
  have hσK : W.singularValue (r - 1) ≤ W.spectralNorm := by
    rw [← singularValue_zero_eq_spectralNorm]; exact W.singularValue_antitone (Nat.zero_le _)
  have hκ_ge : 1 ≤ κW := (one_le_div hW_pos).mpr hσK
  have hN_le : N.maxRowEuclideanNorm ≤ κW ^ 2 * N.maxRowEuclideanNorm :=
    le_mul_of_one_le_left N.maxRowEuclideanNorm_nonneg (by nlinarith)
  refine ⟨σ, hunit, hvert, hmem.trans (div_le_div_of_nonneg_right ?_ hW_pos.le)⟩
  have : 0 ≤ κW ^ 2 * N.maxRowEuclideanNorm := mul_nonneg (sq_nonneg _) N.maxRowEuclideanNorm_nonneg
  linarith

private theorem singularValue_diagonal_fin_two (d : Fin 2 → ℝ) (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).singularValue 0 = max (d 0) (d 1) ∧
    (diagonal d).singularValue 1 = min (d 0) (d 1) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsv (σ : Fin 2 ≃ Fin 2) (hanti : Antitone fun k : Fin 2 ↦ d (σ k)) (k : Fin 2) :
      (diagonal d).singularValue k = d (σ k) := by
    simpa only [singularValue_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Real.norm_eq_abs, abs_of_nonneg (hd _)] using
      Matrix.singularValues_toLin_diagonal e d σ
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hd _)] using hanti) k
  rcases le_total (d 1) (d 0) with hle | hle
  · have hanti : Antitone fun k : Fin 2 ↦ d (Equiv.refl (Fin 2) k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
    exact ⟨(hsv (Equiv.refl _) hanti 0).trans (max_eq_left hle).symm,
      (hsv (Equiv.refl _) hanti 1).trans (min_eq_right hle).symm⟩
  · let sw : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    have hanti : Antitone fun k : Fin 2 ↦ d (sw k) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [sw]
    exact ⟨(hsv sw hanti 0).trans (by simp [sw, max_eq_right hle]),
      (hsv sw hanti 1).trans (by simp [sw, min_eq_left hle])⟩

/-- **Non-vacuity witness (perturbed SPA)**: on the mixed-membership matrix with rows `(1, 0)`,
`(1/2, 1/2)`, `(0, 1)`, diagonal basis `W = diag(2, 1)`, and perturbation
`diag_rows(1/1000, 0, -1/1000)`, the Gillis–Vavasis noise condition holds, SPA selects indices `0`
and `2`, and `spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le` delivers both vertex and
membership recovery bounds. -/
theorem spa_perturbed_witness_fin3 :
    let Θ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else 0)
      else if i = 1 then 1 / 2
      else (if j = 0 then 0 else 1)
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun i ↦ if i = 0 then (2 : ℝ) else 1
    let N : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 / 1000 else 0)
      else if i = 1 then 0
      else (if j = 0 then 0 else -1 / 1000)
    let U := Θ * W + N
    0 < W.singularValue (2 - 1) ∧
    160 * (W.spectralNorm / W.singularValue (2 - 1)) ^ 2 * Real.sqrt 2 *
      N.maxRowEuclideanNorm ≤ W.singularValue (2 - 1) ∧
    U.spaIndex 0 = 0 ∧ U.spaIndex 1 = 2 ∧
    (U.spaVertices - W).maxRowEuclideanNorm ≤ 1 / 1000 ∧
    ∃ σ : Equiv.Perm (Fin 2), IsUnit U.spaVertices ∧
      (U.spaMembershipEstimate - Θ * Equiv.Perm.permMatrix ℝ σ.symm).maxRowEuclideanNorm ≤
        40 * (W.spectralNorm / W.singularValue (2 - 1)) ^ 2 *
          N.maxRowEuclideanNorm / W.singularValue (2 - 1) := by
  intro Θ W N U
  have hW_sv := singularValue_diagonal_fin_two (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 1)
    (fun i ↦ by fin_cases i <;> norm_num)
  have hW_spec : W.spectralNorm = 2 := by
    rw [← singularValue_zero_eq_spectralNorm]; change (diagonal _).singularValue 0 = 2
    rw [hW_sv.1]; norm_num
  have hW_min : W.singularValue (2 - 1) = 1 := by
    change (diagonal _).singularValue 1 = 1
    rw [hW_sv.2]; norm_num
  have hN_bd : N.maxRowEuclideanNorm ≤ 1 / 1000 := by
    rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ (by norm_num)]
    intro i; rw [rowL2Norm_def, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    fin_cases i <;> simp [N]; norm_num
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnoise : 160 * (W.spectralNorm / W.singularValue (2 - 1)) ^ 2 * Real.sqrt 2 *
      N.maxRowEuclideanNorm ≤ W.singularValue (2 - 1) := by
    rw [hW_spec, hW_min]
    have hnn : 0 ≤ N.maxRowEuclideanNorm := N.maxRowEuclideanNorm_nonneg
    nlinarith
  let U_exp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2001 / 1000 else 0)
    else if i = 1 then (if j = 0 then 1 else 1 / 2)
    else (if j = 0 then 0 else 999 / 1000)
  have hU : U = U_exp := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, U_exp, Θ, W, N, Matrix.mul_apply, Matrix.diagonal_apply] <;>
      norm_num
  have hidx0 : U.spaIndex 0 = 0 := by
    rw [spaIndex_def, spaResidual_zero]
    refine le_antisymm (spaArgmaxRow_le_of_forall_le U fun k ↦ ?_) (Fin.zero_le _)
    fin_cases k <;> simp [hU, U_exp, Fin.sum_univ_two] <;> norm_num
  let R1_exp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then 0
    else if i = 1 then (if j = 0 then 0 else 1 / 2)
    else (if j = 0 then 0 else 999 / 1000)
  have hR1 : U.spaResidual 1 = R1_exp := by
    ext i j; rw [spaResidual_succ, spaResidual_zero, hidx0, spaProjectStep_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hU, U_exp, R1_exp, dotProduct]
  have hidx1 : U.spaIndex 1 = 2 := by
    rw [spaIndex_def]
    have hmax := sum_sq_le_spaArgmaxRow (U.spaResidual 1) 2
    have h0 : (U.spaResidual 1).spaArgmaxRow ≠ 0 := fun h ↦ by
      rw [h, hR1] at hmax; simp [R1_exp, Fin.sum_univ_two] at hmax
    have h1 : (U.spaResidual 1).spaArgmaxRow ≠ 1 := fun h ↦ by
      rw [h, hR1] at hmax; simp [R1_exp, Fin.sum_univ_two] at hmax; norm_num at hmax
    omega
  have hVert_err : (U.spaVertices - W).maxRowEuclideanNorm ≤ 1 / 1000 := by
    rw [maxRowEuclideanNorm_le_iff_rowL2Norm _ (by norm_num)]
    intro i; rw [rowL2Norm_def, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    rw [Fin.sum_univ_two, Matrix.sub_apply, Matrix.sub_apply, spaVertices_apply, spaVertices_apply]
    fin_cases i
    · change (U (U.spaIndex 0) 0 - W 0 0) ^ 2 + (U (U.spaIndex 0) 1 - W 0 1) ^ 2 ≤ (1 / 1000) ^ 2
      rw [hidx0, hU]; simp [U_exp, W]; norm_num
    · change (U (U.spaIndex 1) 0 - W 1 0) ^ 2 + (U (U.spaIndex 1) 1 - W 1 1) ^ 2 ≤ (1 / 1000) ^ 2
      rw [hidx1, hU]; simp [U_exp, W]; norm_num
  obtain ⟨hΘ_nn, hΘ_sum, hΘ_pure, _⟩ := spa_noiseless_witness_fin3
  obtain ⟨σ, hunit, _, hmem⟩ := spaMembershipEstimate_sub_perm_maxRowEuclideanNorm_le
    (by decide) Θ hΘ_nn hΘ_sum hΘ_pure W (by linarith) N hnoise
  exact ⟨by linarith, hnoise, hidx0, hidx1, hVert_err, σ, hunit, hmem⟩

end MembershipRecovery

end Matrix
