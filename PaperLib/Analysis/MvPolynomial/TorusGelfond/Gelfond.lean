module

public import PaperLib.Analysis.MvPolynomial.TorusGelfond.MahlerMeasure

import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multivariate Mahler–Mignotte Bounds, Gelfond's Inequality, and Separating Witness

Multivariate Mahler–Mignotte coefficient and $\ell^1$ bounds, Gelfond's multiplicative factor
inequalities for products of multivariate complex polynomials, and the explicit two-variable
separating witness $(X_0 + 1)^2 (X_1 + 1)^2 \in \mathbb{C}[X_0, X_1]$ distinguishing the Mahler
measure ($1$), supremum norm ($4$), and $\ell^1$ length ($16$).

## Main declarations

* `MvPolynomial.norm_coeff_le_prod_choose_mul_mahlerMeasure`,
  `MvPolynomial.norm_coeff_le_prod_centralBinom_mul_mahlerMeasure`,
  `MvPolynomial.l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure`,
  `MvPolynomial.l1Norm_le_prod_two_pow_mul_mahlerMeasure`,
  `MvPolynomial.supNorm_le_prod_two_pow_degreeOf_mul_mahlerMeasure`:
  multivariate Mahler–Mignotte coefficient, $\ell^1$, and supremum norm bounds.
* `MvPolynomial.prod_l1Norm_le_prod_two_pow_mul_mahlerMeasure`,
  `MvPolynomial.inv_prod_two_pow_mul_prod_l1Norm_le_mahlerMeasure`,
  `MvPolynomial.prod_supNorm_le_prod_two_pow_mul_mahlerMeasure`,
  `MvPolynomial.prod_supNorm_le_prod_two_pow_mul_l2Norm`,
  `MvPolynomial.prod_supNorm_le_prod_two_pow_mul_sqrt_mul_supNorm`:
  Gelfond's multiplicative inequalities for finite products of multivariate polynomials.
* `MvPolynomial.mahlerMeasure_X_add_one`,
  `MvPolynomial.mahlerMeasure_X_zero_add_one_sq_mul_X_one_add_one_sq`,
  `MvPolynomial.supNorm_X_zero_add_one_sq_mul_X_one_add_one_sq`,
  `MvPolynomial.l1Norm_X_zero_add_one_sq_mul_X_one_add_one_sq`:
  explicit separating witness computations in $\mathbb{C}[X_0, X_1]$.
-/

@[expose] public section
noncomputable section

open MeasureTheory AddCircle Real UnitAddTorus

namespace MvPolynomial

/-! ### Multivariate Mahler–Mignotte bounds and Gelfond's multiplicative inequalities -/

section MahlerMignotteGelfond

private lemma mahlerMeasure_coeff_finSuccEquiv_le (n : ℕ)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (k : ℕ) :
    ((finSuccEquiv ℂ n P).coeff k).mahlerMeasure ≤
      ((P.degreeOf 0).choose k : ℝ) * P.mahlerMeasure := by
  set A := (finSuccEquiv ℂ n P).coeff k with hAdef
  by_cases hA : A = 0
  · simp only [hA, mahlerMeasure_zero]
    exact mul_nonneg (Nat.cast_nonneg _) P.mahlerMeasure_nonneg
  have hP : P ≠ 0 := by rintro rfl; exact hA (by simp [hAdef])
  set Q := finSuccEquiv ℂ n P with hQdef
  have hk_le : k ≤ P.degreeOf 0 := by
    rw [← natDegree_finSuccEquiv]; exact Polynomial.le_natDegree_of_ne_zero hA
  have hchoose_pos : (0 : ℝ) < ((P.degreeOf 0).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hk_le
  have hae_le : ∀ᵐ (θ' : UnitAddTorus (Fin n)) ∂volume,
      log ‖toUnitAddTorus (Fin n) A θ'‖ ≤
        log ((P.degreeOf 0).choose k : ℝ) +
          (Polynomial.map (eval fun j ↦ fourier 1 (θ' j)) Q).logMahlerMeasure := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_setOfPred_toUnitAddTorus_eq_zero hA)] with θ' hθ'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hθ'
    let q : Polynomial ℂ := Polynomial.map (eval fun j ↦ fourier 1 (θ' j)) Q
    have hqk : q.coeff k = toUnitAddTorus (Fin n) A θ' := by
      rw [toUnitAddTorus_apply, hAdef, Polynomial.coeff_map]
    have hq_ne : q ≠ 0 := fun hq0 ↦ hθ' (by rw [← hqk, hq0, Polynomial.coeff_zero])
    have hdeg_le : q.natDegree ≤ P.degreeOf 0 := by
      rw [← natDegree_finSuccEquiv, ← hQdef]; exact Polynomial.natDegree_map_le
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      ← Real.log_mul hchoose_pos.ne' (Polynomial.mahlerMeasure_pos_of_ne_zero hq_ne).ne']
    exact Real.log_le_log (norm_pos_iff.mpr hθ')
      ((hqk ▸ q.norm_coeff_le_choose_mul_mahlerMeasure k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k hdeg_le)
          q.mahlerMeasure_nonneg))
  have hg_int := integrable_logMahlerMeasure_map_finSuccEquiv hP
  have hc_int : Integrable (fun _ : UnitAddTorus (Fin n) ↦ log ((P.degreeOf 0).choose k : ℝ))
      volume := integrable_const _
  have hint_le : A.logMahlerMeasure ≤ log ((P.degreeOf 0).choose k : ℝ) + P.logMahlerMeasure := by
    rw [logMahlerMeasure_def, logMahlerMeasure_eq_integral_finSuccEquiv hP]
    refine (integral_mono_ae (integrable_log_norm_toUnitAddTorus hA) (hc_int.add hg_int)
      hae_le).trans_eq ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hc_int hg_int, integral_const, probReal_univ, one_smul]
  have hexp := Real.exp_le_exp.mpr hint_le
  rwa [Real.exp_add, Real.exp_log hchoose_pos, ← mahlerMeasure_eq_exp_logMahlerMeasure hA,
    ← mahlerMeasure_eq_exp_logMahlerMeasure hP] at hexp

private lemma norm_coeff_le_prod_choose_mul_mahlerMeasure_fin :
    ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ) (α : Fin n →₀ ℕ),
      ‖P.coeff α‖ ≤ (∏ i : Fin n, ((P.degreeOf i).choose (α i) : ℝ)) * P.mahlerMeasure := by
  intro n; induction n with
  | zero =>
    intro P α; obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    rw [Subsingleton.elim α 0]; simp
  | succ n ih =>
    intro P α
    set A := (finSuccEquiv ℂ n P).coeff (α 0)
    have hcoeff : P.coeff α = A.coeff α.tail := by
      have h := finSuccEquiv_coeff_coeff α.tail P (α 0); rw [Finsupp.cons_tail] at h; exact h.symm
    rw [hcoeff, Fin.prod_univ_succ]
    refine (ih A α.tail).trans (((mul_le_mul_of_nonneg_right ?_ A.mahlerMeasure_nonneg).trans
      (mul_le_mul_of_nonneg_left (mahlerMeasure_coeff_finSuccEquiv_le n P (α 0))
        (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))).trans_eq (by ring))
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ ?_
    rw [Finsupp.tail_apply]
    exact_mod_cast Nat.choose_le_choose (α j.succ) (degreeOf_coeff_finSuccEquiv P j (α 0))

/-- **Multivariate Mahler–Mignotte coefficient inequality**: for every multi-index `α`,
$\lvert c_\alpha(P) \rvert \le \bigl(\prod_{i \in \sigma} \binom{\deg_{X_i}(P)}{\alpha_i}\bigr)
M(P)$. -/
theorem norm_coeff_le_prod_choose_mul_mahlerMeasure {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) (α : σ →₀ ℕ) :
    ‖P.coeff α‖ ≤ (∏ i : σ, ((P.degreeOf i).choose (α i) : ℝ)) * P.mahlerMeasure := by
  let e := Fintype.equivFin σ
  let α' : Fin (Fintype.card σ) →₀ ℕ := α.mapDomain e
  rw [← coeff_rename_mapDomain e e.injective P α, ← mahlerMeasure_renameEquiv e P,
    show (∏ i : σ, ((P.degreeOf i).choose (α i) : ℝ)) =
      ∏ j : Fin (Fintype.card σ), (((rename e P).degreeOf j).choose (α' j) : ℝ) by
      rw [← e.prod_comp]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [degreeOf_rename_of_injective e.injective i,
          Finsupp.mapDomain_apply_of_injective e.injective α i]]
  exact norm_coeff_le_prod_choose_mul_mahlerMeasure_fin (Fintype.card σ) (rename e P) α'

/-- Uniform central-binomial Mahler–Mignotte coefficient bound under $\deg_{X_i}(P) \le L_i$:
$\lvert c_\alpha(P) \rvert \le \bigl(\prod_{i \in \sigma} \binom{L_i}{\lfloor L_i / 2 \rfloor}\bigr)
M(P)$. -/
theorem norm_coeff_le_prod_centralBinom_mul_mahlerMeasure {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} {L : σ → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) (α : σ →₀ ℕ) :
    ‖P.coeff α‖ ≤ (∏ i : σ, ((L i).choose (L i / 2) : ℝ)) * P.mahlerMeasure :=
  (P.norm_coeff_le_prod_choose_mul_mahlerMeasure α).trans
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ by
      exact_mod_cast (Nat.choose_le_choose (α i) (hL i)).trans (Nat.choose_le_middle (α i) (L i)))
      P.mahlerMeasure_nonneg)

/-- **Multivariate Mahler–Mignotte $\ell^1$ length bound**:
$\ell_1(P) \le \bigl(\prod_{i \in \sigma} 2^{\deg_{X_i}(P)}\bigr) M(P)$. -/
theorem l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) :
    P.l1Norm ≤ (∏ i : σ, (2 : ℝ) ^ P.degreeOf i) * P.mahlerMeasure := by
  classical
  let box : Finset (σ →₀ ℕ) :=
    (Fintype.piFinset fun i ↦ Finset.range (P.degreeOf i + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding
  have hsub : P.support ⊆ box := fun α hα ↦ by
    simp only [box, Finset.mem_map_equiv, Fintype.mem_piFinset, Finset.mem_range]
    exact fun i ↦ Nat.lt_succ_of_le (le_degreeOf_of_mem_support i hα)
  have hsum_box : (∑ α ∈ box, ∏ i : σ, ((P.degreeOf i).choose (α i) : ℝ)) =
      ∏ i : σ, (2 : ℝ) ^ P.degreeOf i := by
    rw [Finset.sum_map, Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun i _ ↦
      (rfl : ((P.degreeOf i).choose _ : ℝ) = ((P.degreeOf i).choose (f i) : ℝ)),
      ← Finset.prod_univ_sum (fun i : σ ↦ Finset.range (P.degreeOf i + 1))
        (fun i k ↦ ((P.degreeOf i).choose k : ℝ))]
    exact Finset.prod_congr rfl fun i _ ↦ by exact_mod_cast Nat.sum_range_choose (P.degreeOf i)
  rw [l1Norm_def]
  refine ((Finset.sum_le_sum fun α _ ↦ P.norm_coeff_le_prod_choose_mul_mahlerMeasure α).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) P.mahlerMeasure_nonneg)).trans_eq
    ?_
  rw [← Finset.sum_mul, hsum_box]

/-- Partial-degree upper-bound variant of `l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure`:
when $\deg_{X_i}(P) \le L_i$ for every $i$, $\ell_1(P) \le (\prod_i 2^{L_i}) M(P)$. -/
theorem l1Norm_le_prod_two_pow_mul_mahlerMeasure {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ ℂ} {L : σ → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) :
    P.l1Norm ≤ (∏ i : σ, (2 : ℝ) ^ L i) * P.mahlerMeasure :=
  P.l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure.trans
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun i _ ↦ pow_le_pow_right₀ (by norm_num) (hL i)) P.mahlerMeasure_nonneg)

/-- Coefficient supremum norm bound by $M(P)$:
$\lVert P \rVert_\infty \le \bigl(\prod_{i \in \sigma} 2^{\deg_{X_i}(P)}\bigr) M(P)$. -/
theorem supNorm_le_prod_two_pow_degreeOf_mul_mahlerMeasure {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℂ) :
    P.supNorm ≤ (∏ i : σ, (2 : ℝ) ^ P.degreeOf i) * P.mahlerMeasure :=
  P.supNorm_le_l1Norm.trans P.l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure

/-- **Gelfond's multiplicative $\ell^1$ inequality**: if $\sum_{k \in s} \deg_{X_i}(P_k) \le L_i$,
then $\prod_{k \in s} \ell_1(P_k) \le (\prod_i 2^{L_i}) M(\prod_{k \in s} P_k)$. -/
theorem prod_l1Norm_le_prod_two_pow_mul_mahlerMeasure {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℂ) {L : σ → ℕ}
    (hL : ∀ i, ∑ k ∈ s, (P k).degreeOf i ≤ L i) :
    ∏ k ∈ s, (P k).l1Norm ≤ (∏ i : σ, (2 : ℝ) ^ L i) * (∏ k ∈ s, P k).mahlerMeasure := by
  calc ∏ k ∈ s, (P k).l1Norm
    _ ≤ ∏ k ∈ s, ((∏ i : σ, (2 : ℝ) ^ (P k).degreeOf i) * (P k).mahlerMeasure) :=
        Finset.prod_le_prod₀ (fun k _ ↦ (P k).l1Norm_nonneg)
          fun k _ ↦ (P k).l1Norm_le_prod_two_pow_degreeOf_mul_mahlerMeasure
    _ = (∏ i : σ, (2 : ℝ) ^ (∑ k ∈ s, (P k).degreeOf i)) * (∏ k ∈ s, P k).mahlerMeasure := by
        rw [Finset.prod_mul_distrib, Finset.prod_comm, mahlerMeasure_prod]
        exact congrArg (· * _) (Finset.prod_congr rfl fun i _ ↦
          Finset.prod_pow_eq_pow_sum s (fun k ↦ (P k).degreeOf i) (2 : ℝ))
    _ ≤ (∏ i : σ, (2 : ℝ) ^ L i) * (∏ k ∈ s, P k).mahlerMeasure :=
        mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i _ ↦ pow_le_pow_right₀ (by norm_num) (hL i)) (∏ k ∈ s, P k).mahlerMeasure_nonneg

/-- **Gelfond's lower bound on Mahler measure**: if $\sum_{k \in s} \deg_{X_i}(P_k) \le L_i$, then
$(\prod_i 2^{L_i})^{-1} \prod_{k \in s} \ell_1(P_k) \le M(\prod_{k \in s} P_k)$. -/
theorem inv_prod_two_pow_mul_prod_l1Norm_le_mahlerMeasure {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℂ) {L : σ → ℕ}
    (hL : ∀ i, ∑ k ∈ s, (P k).degreeOf i ≤ L i) :
    (∏ i : σ, (2 : ℝ) ^ L i)⁻¹ * ∏ k ∈ s, (P k).l1Norm ≤ (∏ k ∈ s, P k).mahlerMeasure :=
  (inv_mul_le_iff₀ (Finset.prod_pos fun _ _ ↦ by positivity)).mpr
    (prod_l1Norm_le_prod_two_pow_mul_mahlerMeasure s P hL)

/-- **Gelfond's multiplicative height bound via Mahler measure**:
$\prod_{k \in s} \lVert P_k \rVert_\infty \le \bigl(\prod_{i \in \sigma} 2^{L_i}\bigr)
M\bigl(\prod_{k \in s} P_k\bigr)$. -/
theorem prod_supNorm_le_prod_two_pow_mul_mahlerMeasure {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℂ) {L : σ → ℕ}
    (hL : ∀ i, ∑ k ∈ s, (P k).degreeOf i ≤ L i) :
    ∏ k ∈ s, (P k).supNorm ≤ (∏ i : σ, (2 : ℝ) ^ L i) * (∏ k ∈ s, P k).mahlerMeasure :=
  (Finset.prod_le_prod₀ (fun k _ ↦ (P k).supNorm_nonneg) fun k _ ↦ (P k).supNorm_le_l1Norm).trans
    (prod_l1Norm_le_prod_two_pow_mul_mahlerMeasure s P hL)

/-- **Gelfond's multiplicative height bound via $\ell^2$ norm**:
$\prod_{k \in s} \lVert P_k \rVert_\infty \le \bigl(\prod_{i \in \sigma} 2^{L_i}\bigr)
\ell_2\bigl(\prod_{k \in s} P_k\bigr)$. -/
theorem prod_supNorm_le_prod_two_pow_mul_l2Norm {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℂ) {L : σ → ℕ}
    (hL : ∀ i, ∑ k ∈ s, (P k).degreeOf i ≤ L i) :
    ∏ k ∈ s, (P k).supNorm ≤ (∏ i : σ, (2 : ℝ) ^ L i) * (∏ k ∈ s, P k).l2Norm :=
  (prod_supNorm_le_prod_two_pow_mul_mahlerMeasure s P hL).trans
    (mul_le_mul_of_nonneg_left (∏ k ∈ s, P k).mahlerMeasure_le_l2Norm
      (Finset.prod_nonneg fun _ _ ↦ by positivity))

/-- **Gelfond's multiplicative inequality for coefficient supremum norms**:
$\prod_{k \in s} \lVert P_k \rVert_\infty \le \bigl(\prod_{i \in \sigma} 2^{L_i}
\sqrt{L_i + 1}\bigr) \lVert \prod_{k \in s} P_k \rVert_\infty$. -/
theorem prod_supNorm_le_prod_two_pow_mul_sqrt_mul_supNorm {σ ι : Type*} [Fintype σ]
    (s : Finset ι) (P : ι → MvPolynomial σ ℂ) {L : σ → ℕ}
    (hL : ∀ i, ∑ k ∈ s, (P k).degreeOf i ≤ L i) :
    ∏ k ∈ s, (P k).supNorm ≤
      (∏ i : σ, (2 : ℝ) ^ L i * √((L i : ℝ) + 1)) * (∏ k ∈ s, P k).supNorm := by
  have hsqrt_prod : √(∏ i : σ, ((L i : ℝ) + 1)) = ∏ i : σ, √((L i : ℝ) + 1) := by
    classical
    induction (Finset.univ : Finset σ) using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons,
        Real.sqrt_mul (by positivity : 0 ≤ (L a : ℝ) + 1), ih]
  refine (prod_supNorm_le_prod_two_pow_mul_l2Norm s P hL).trans
    ((mul_le_mul_of_nonneg_left (l2Norm_le_sqrt_prod_mul_supNorm
      fun i ↦ (degreeOf_prod_le i s P).trans (hL i))
      (Finset.prod_nonneg fun _ _ ↦ by positivity)).trans_eq ?_)
  rw [hsqrt_prod, ← mul_assoc, Finset.prod_mul_distrib]

end MahlerMignotteGelfond

/-! ### Separating two-variable witness $(X_0 + 1)^2 (X_1 + 1)^2$ -/

section GelfondWitness

private lemma coeff_X_zero_add_one_sq_mul_X_one_add_one_sq (γ : Fin 2 →₀ ℕ) :
    (((X 0 + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 * (X 1 + 1) ^ 2)).coeff γ =
      ((Polynomial.X + 1 : Polynomial ℂ) ^ 2).coeff (γ 0) *
      ((Polynomial.X + 1 : Polynomial ℂ) ^ 2).coeff (γ 1) := by
  set p : Polynomial ℂ := (Polynomial.X + 1) ^ 2 with hpdef
  have hp_deg : p.natDegree ≤ 2 := by rw [hpdef]; compute_degree!
  have hp_eq (i : Fin 2) : (X i + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 =
      ∑ k ∈ Finset.range 3, monomial (Finsupp.single i k) (p.coeff k) := by
    rw [show (X i + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 = p.toMvPolynomial i by
      simp [hpdef, Polynomial.toMvPolynomial]]
    conv_lhs => rw [Polynomial.as_sum_range' p 3 (Nat.lt_succ_of_le hp_deg)]
    simp [Polynomial.toMvPolynomial, map_sum, Polynomial.aeval_monomial, X_pow_eq_monomial,
      C_mul_monomial, mul_one]
  rw [hp_eq 0, hp_eq 1, Finset.sum_mul]
  simp_rw [Finset.mul_sum, monomial_mul_monomial, coeff_sum, coeff_monomial,
    show ∀ a b, (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = γ) ↔ a = γ 0 ∧ b = γ 1 from
      fun a b ↦ ⟨fun h ↦ ⟨by simpa using congr_arg (· 0) h, by simpa using congr_arg (· 1) h⟩,
        fun ⟨ha, hb⟩ ↦ by ext k; fin_cases k <;> simp [ha, hb]⟩]
  by_cases hγ0 : γ 0 < 3
  · by_cases hγ1 : γ 1 < 3
    · rw [Finset.sum_eq_single (γ 0) (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
        (fun h ↦ absurd (Finset.mem_range.mpr hγ0) h),
        Finset.sum_eq_single (γ 1) (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.mpr hγ1) h)]; simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < γ 1), mul_zero]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b hb ↦ by
        simp [show b ≠ γ 1 by have := Finset.mem_range.mp hb; omega]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < γ 0), zero_mul]
    exact Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      simp [show a ≠ γ 0 by have := Finset.mem_range.mp ha; omega]

/-- On $\mathbb{C}[X_i : i \in \sigma]$, each linear factor $X_i + 1$ has Mahler measure $1$. -/
@[simp, grind =] theorem mahlerMeasure_X_add_one {σ : Type*} [Fintype σ] (i : σ) :
    (X i + 1 : MvPolynomial σ ℂ).mahlerMeasure = 1 := by
  rw [show (X i + 1 : MvPolynomial σ ℂ) =
    Polynomial.aeval (X i : MvPolynomial σ ℂ) (Polynomial.X + Polynomial.C (1 : ℂ)) by simp,
    mahlerMeasure_aeval_X, Polynomial.mahlerMeasure_X_add_C, norm_one, max_self]

/-- Separating witness Mahler measure: $M\bigl((X_0 + 1)^2 (X_1 + 1)^2\bigr) = 1$ in
$\mathbb{C}[X_0, X_1]$. -/
theorem mahlerMeasure_X_zero_add_one_sq_mul_X_one_add_one_sq :
    (((X 0 + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 * (X 1 + 1) ^ 2)).mahlerMeasure = 1 := by
  rw [mahlerMeasure_mul, mahlerMeasure_pow, mahlerMeasure_pow, mahlerMeasure_X_add_one,
    mahlerMeasure_X_add_one]; norm_num

/-- Separating witness coefficient supremum norm:
$\lVert (X_0 + 1)^2 (X_1 + 1)^2 \rVert_\infty = 4$ in $\mathbb{C}[X_0, X_1]$. -/
theorem supNorm_X_zero_add_one_sq_mul_X_one_add_one_sq :
    (((X 0 + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 * (X 1 + 1) ^ 2)).supNorm = 4 := by
  set p : Polynomial ℂ := (Polynomial.X + 1) ^ 2 with hpdef
  have hp_coeff (k : ℕ) :
      p.coeff k = if k = 2 then 1 else if k = 1 then 2 else if k = 0 then 1 else 0 := by
    rw [hpdef, sq, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one, ← sq]
    rcases k with _ | _ | _ | k <;>
      simp [Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]; norm_num
  have hp_le (k : ℕ) : ‖p.coeff k‖ ≤ 2 := by rw [hp_coeff k]; split_ifs <;> norm_num
  apply le_antisymm
  · rw [supNorm_le_iff (by positivity)]; intro γ
    rw [coeff_X_zero_add_one_sq_mul_X_one_add_one_sq, ← hpdef, norm_mul]
    nlinarith [hp_le (γ 0), hp_le (γ 1), norm_nonneg (p.coeff (γ 0))]
  · let γ₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    have hle := (((X 0 + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 * (X 1 + 1) ^ 2)).le_supNorm γ₀
    rw [coeff_X_zero_add_one_sq_mul_X_one_add_one_sq, ← hpdef,
      show γ₀ 0 = 1 by simp [γ₀], show γ₀ 1 = 1 by simp [γ₀], hp_coeff 1] at hle
    norm_num at hle; exact hle

/-- Separating witness $\ell^1$ length $\ell_1((X_0 + 1)^2 (X_1 + 1)^2) = 16$ in
$\mathbb{C}[X_0, X_1]$. -/
theorem l1Norm_X_zero_add_one_sq_mul_X_one_add_one_sq :
    (((X 0 + 1 : MvPolynomial (Fin 2) ℂ) ^ 2 * (X 1 + 1) ^ 2)).l1Norm = 16 := by
  let P₀ : MvPolynomial (Fin 2) ℂ := X 0 + 1
  let P₁ : MvPolynomial (Fin 2) ℂ := X 1 + 1
  apply le_antisymm
  · have h0 : P₀.l1Norm ≤ 2 :=
      (l1Norm_add_le (X 0) 1).trans_eq (by norm_num [l1Norm_X, l1Norm_one])
    have h1 : P₁.l1Norm ≤ 2 :=
      (l1Norm_add_le (X 1) 1).trans_eq (by norm_num [l1Norm_X, l1Norm_one])
    have hP0_sq : (P₀ ^ 2).l1Norm ≤ 4 := by
      rw [sq]; exact (l1Norm_mul_le P₀ P₀).trans (by nlinarith [P₀.l1Norm_nonneg])
    have hP1_sq : (P₁ ^ 2).l1Norm ≤ 4 := by
      rw [sq]; exact (l1Norm_mul_le P₁ P₁).trans (by nlinarith [P₁.l1Norm_nonneg])
    exact (l1Norm_mul_le (P₀ ^ 2) (P₁ ^ 2)).trans (by nlinarith [(P₀ ^ 2).l1Norm_nonneg])
  · have hle := norm_toUnitAddTorus_apply_le_l1Norm (P₀ ^ 2 * P₁ ^ 2) 0
    rw [toUnitAddTorus_apply, show eval (fun i : Fin 2 ↦ fourier 1 ((0 : UnitAddTorus (Fin 2)) i))
      (P₀ ^ 2 * P₁ ^ 2) = 16 by simp [P₀, P₁]; norm_num] at hle
    norm_num at hle; exact hle

end GelfondWitness
end MvPolynomial
end
