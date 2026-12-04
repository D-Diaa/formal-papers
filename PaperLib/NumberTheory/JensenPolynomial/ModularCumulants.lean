module

public import PaperLib.NumberTheory.JensenPolynomial.ModularShift

/-!
# Modular-Form Cumulant Asymptotics, Hermite Limits, and Eventual Hyperbolicity

This module derives the all-orders logarithmic shift expansion for the Fourier coefficients of
weakly holomorphic modular forms on $\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and
real Fourier coefficients, establishes universal Hermite polynomial convergence under the
canonical two-term renormalization, and proves eventual hyperbolicity of their associated Jensen
polynomials for every degree $d \ge 1$.

## Main declarations

* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.eventually_isHyperbolic_jensenPoly`.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.tendsto_coeff_renormalizedJensenPoly`.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.tendstoUniformlyOn_renormalizedJensenPoly`.
* `UpperHalfPlane.IsWeaklyHolomorphicSL2Z.eventually_fourier_coeff_ne_zero`.
* `ModularForm.eventually_isHyperbolic_jensenPoly_yauZaslowNat`.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Manifold MatrixGroups Modular ModularForm ModularGroup Polynomial Real UpperHalfPlane

namespace UpperHalfPlane

private lemma isBigO_of_tendsto_div_one {g h : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, h n ≠ 0) (hrat : Tendsto (fun n ↦ g n / h n) atTop (𝓝 1)) :
    g =O[atTop] h := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  have habs : Tendsto (fun n ↦ |g n / h n|) atTop (𝓝 1) := by simpa using hrat.abs
  filter_upwards [hh, (tendsto_order.mp habs).2 2 one_lt_two] with n hne hlt
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show |g n| = |g n / h n| * |h n| by rw [← abs_mul, div_mul_cancel₀ _ hne]]
  exact mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)

private lemma isLittleO_finset_sum (s : Finset ℕ) {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i ∈ s, f i =o[atTop] g) :
    (fun n ↦ ∑ i ∈ s, f i n) =o[atTop] g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

/-! ### 4. Full Cumulant Expansion and Proof of Modular Jensen Hyperbolicity -/

private noncomputable def hankelLogPoly (k m : ℝ) (M L : ℕ) : ℝ[X] :=
  let P₁ : ℝ[X] := ∑ w ∈ Finset.Icc 1 M,
    Polynomial.monomial w (modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ)))
  ∑ l ∈ Finset.Icc 1 L, Polynomial.C ((-1 : ℝ) ^ (l - 1) / (l : ℝ)) * P₁ ^ l

private lemma hankelLogPoly_coeff_zero (k m : ℝ) (M L : ℕ) :
    (hankelLogPoly k m M L).coeff 0 = 0 := by
  dsimp [hankelLogPoly]
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl1
  rw [Nat.add_comm 1 l', pow_succ, Polynomial.mul_coeff_zero]
  have hc0 : (∑ w ∈ Finset.Icc 1 M,
      Polynomial.monomial w
        (modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ)))).coeff 0 = 0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun w hw ↦ by
      rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]
      intro hw0; have := (Finset.mem_Icc.mp hw).1; omega
  rw [hc0, mul_zero, mul_zero]

private lemma hankelLogPoly_eval_eq_sum_Icc (k m : ℝ) (M L : ℕ) (z : ℝ) :
    (hankelLogPoly k m M L).eval z =
      ∑ r ∈ Finset.Icc 1 (M * L), (hankelLogPoly k m M L).coeff r * z ^ r := by
  have hdeg : (hankelLogPoly k m M L).natDegree ≤ M * L := by
    dsimp [hankelLogPoly]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl ↦ ?_
    refine Polynomial.natDegree_C_mul_le _ _ |>.trans ?_
    refine (Polynomial.natDegree_pow_le).trans ?_
    have hP1 : (∑ w ∈ Finset.Icc 1 M,
        Polynomial.monomial w
          (modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ)))).natDegree ≤ M :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun w hw ↦
        (Polynomial.natDegree_monomial_le _).trans (Finset.mem_Icc.mp hw).2
    exact Nat.mul_le_mul (Finset.mem_Icc.mp hl).2 hP1 |>.trans_eq (Nat.mul_comm L M)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hset : Finset.range (M * L + 1) = {0} ∪ Finset.Icc 1 (M * L) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_union (by simp), Finset.sum_singleton, hankelLogPoly_coeff_zero,
    zero_mul, zero_add]

private lemma isLittleO_rpow_modularDelta {k m : ℝ} (hm : 0 < m) {p : ℝ} {i : ℕ}
    (hp : p < -(3 * (i : ℝ) / 4)) :
    (fun n : ℕ ↦ ((n : ℝ) - m) ^ p) =o[atTop] fun n : ℕ ↦ (modularDelta k m n) ^ i := by
  have ho_lead : (fun n : ℕ ↦ ((n : ℝ) - m) ^ p) =o[atTop]
      fun n : ℕ ↦ (modularDeltaLead m n) ^ i := by
    rw [Asymptotics.isLittleO_iff_tendsto']
    · have hrat_u : Tendsto (fun n : ℕ ↦ ((n : ℝ) - m) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ m / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hs := tendsto_const_nhds (x := (1 : ℝ)).sub h0
        rw [sub_zero] at hs
        refine hs.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hn0]
      have h1 : Tendsto (fun n : ℕ ↦ (((n : ℝ) - m) / (n : ℝ)) ^ p) atTop (𝓝 1) := by
        have hc := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hrat_u
        rw [Real.one_rpow] at hc
        exact hc.congr fun _ ↦ rfl
      have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + 3 * (i : ℝ) / 4)) atTop (𝓝 0) := by
        have hneg : p + 3 * (i : ℝ) / 4 = -( -(p + 3 * (i : ℝ) / 4)) := by ring
        rw [hneg]
        exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      let C_m : ℝ := Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ)
      have h3 := (h1.mul h2).const_mul (C_m ^ i)⁻¹
      rw [one_mul, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.ceil m + 1)] with n hn
      have hm_lt : m < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
      have hu : 0 < (n : ℝ) - m := sub_pos.mpr hm_lt
      have hn0 : 0 < (n : ℝ) := by linarith
      have hpow_n : ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ i = ((n : ℝ) ^ (3 * (i : ℝ) / 4))⁻¹ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le,
          show -(3 / 4 : ℝ) * (i : ℝ) = -(3 * (i : ℝ) / 4) by ring, Real.rpow_neg hn0.le]
      have hdiv_p : (((n : ℝ) - m) / (n : ℝ)) ^ p * (n : ℝ) ^ (p + 3 * (i : ℝ) / 4) =
          ((n : ℝ) - m) ^ p * (n : ℝ) ^ (3 * (i : ℝ) / 4) := by
        rw [Real.div_rpow hu.le hn0.le, div_eq_mul_inv, ← Real.rpow_neg hn0.le, mul_assoc,
          ← Real.rpow_add hn0, show -p + (p + 3 * (i : ℝ) / 4) = 3 * (i : ℝ) / 4 by ring]
      change (C_m ^ i)⁻¹ * ((((n : ℝ) - m) / (n : ℝ)) ^ p * (n : ℝ) ^ (p + 3 * (i : ℝ) / 4)) = _
      rw [modularDeltaLead_def, mul_pow (Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ)),
        show Real.sqrt (Real.pi / 2) * m ^ (1 / 4 : ℝ) = C_m from rfl, hpow_n, hdiv_p]
      have hCm_ne : C_m ^ i ≠ 0 := pow_ne_zero i (by dsimp [C_m]; positivity)
      have hn_ne : (n : ℝ) ^ (3 * (i : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      field_simp [hCm_ne, hn_ne]
    · filter_upwards [eventually_ge_atTop 1] with n hn h0
      exact False.elim (pow_ne_zero i (modularDeltaLead_pos hm hn).ne' h0)
  have hrat_pow : Tendsto (fun n : ℕ ↦ (modularDeltaLead m n) ^ i / (modularDelta k m n) ^ i)
      atTop (𝓝 1) := by
    have hinv := (tendsto_modularDelta_div_modularDeltaLead k hm).inv₀ one_ne_zero
    rw [inv_one] at hinv
    have hp_lim := hinv.pow i
    rw [one_pow] at hp_lim
    exact hp_lim.congr fun n ↦ by rw [inv_div, div_pow]
  exact ho_lead.trans_isBigO (isBigO_of_tendsto_div_one
    ((eventually_modularDelta_pos k hm).mono fun _ h ↦ pow_ne_zero i h.ne') hrat_pow)

private noncomputable def modularShiftACorr (k m : ℝ) (d n : ℕ) : ℝ :=
  let Q : ℝ[X] := hankelLogPoly k m (2 * d + 2) (2 * d + 2)
  ∑ r ∈ Finset.Icc 1 ((2 * d + 2) * (2 * d + 2)),
    Q.coeff r * realBinom (-(r : ℝ) / 2) 1 * ((n : ℝ) - m) ^ (-(r : ℝ) / 2 - 1)

private noncomputable def modularDeltaCorr (k m : ℝ) (d n : ℕ) : ℝ :=
  let Q : ℝ[X] := hankelLogPoly k m (2 * d + 2) (2 * d + 2)
  ∑ r ∈ Finset.Icc 1 ((2 * d + 2) * (2 * d + 2)),
    Q.coeff r * realBinom (-(r : ℝ) / 2) 2 * ((n : ℝ) - m) ^ (-(r : ℝ) / 2 - 2)

private noncomputable def modularShiftAFull (k m : ℝ) (d n : ℕ) : ℝ :=
  modularShiftA k m n + modularShiftACorr k m d n

private noncomputable def modularDeltaFull (k m : ℝ) (d n : ℕ) : ℝ :=
  Real.sqrt ((modularDelta k m n) ^ 2 - modularDeltaCorr k m d n)

private noncomputable def modularCumulantG (k m : ℝ) (d i n : ℕ) : ℝ :=
  let Q : ℝ[X] := hankelLogPoly k m (2 * d + 2) (2 * d + 2)
  4 * Real.pi * Real.sqrt m * realBinom (1 / 2) i * ((n : ℝ) - m) ^ ((1 / 2 : ℝ) - (i : ℝ)) +
    ((2 * k - 3) / 4) * ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * ((n : ℝ) - m) ^ (-(i : ℝ)) +
    ∑ r ∈ Finset.Icc 1 ((2 * d + 2) * (2 * d + 2)),
      Q.coeff r * realBinom (-(r : ℝ) / 2) i * ((n : ℝ) - m) ^ (-(r : ℝ) / 2 - (i : ℝ))

private noncomputable def modularProfilePhi (k m : ℝ) (d : ℕ) (u : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) +
    ((2 * k - 3) / 4) * Real.log u +
    (hankelLogPoly k m (2 * d + 2) (2 * d + 2)).eval (u ^ (-(1 / 2 : ℝ)))

private lemma isBigO_log_hankelSeries_sub_hankelLogPoly (k m : ℝ) (d : ℕ) :
    let M : ℕ := 2 * d + 2
    let L : ℕ := 2 * d + 2
    let Q : ℝ[X] := hankelLogPoly k m M L
    let y_hk : ℝ → ℝ := fun u ↦ ∑ w ∈ Finset.Icc 1 M,
      modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ)) * u ^ (-(w : ℝ) / 2)
    ((fun n : ℕ ↦ y_hk ((n : ℝ) - m)) =O[atTop] fun n : ℕ ↦ ((n : ℝ) - m) ^ (-(1 / 2 : ℝ))) ∧
    ((fun n : ℕ ↦ Real.log (1 + y_hk ((n : ℝ) - m)) - Q.eval (((n : ℝ) - m) ^ (-(1 / 2 : ℝ))))
      =O[atTop] fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2))) := by
  intro M L Q y_hk
  let S_hk : ℝ → ℝ := fun u ↦ 1 + y_hk u
  have hy_hk_O : (fun n : ℕ ↦ y_hk ((n : ℝ) - m)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) - m) ^ (-(1 / 2 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨∑ w ∈ Finset.Icc 1 M,
      |modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ))|, ?_⟩
    filter_upwards [eventually_gt_atTop (Nat.ceil (m + 1) + 1)] with n hn
    have h1 : m + 1 < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (m + 1)) (by exact_mod_cast (by omega : Nat.ceil (m + 1) < n))
    have hu1 : 1 ≤ (n : ℝ) - m := by linarith
    have hu0 : 0 < (n : ℝ) - m := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    dsimp [y_hk]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hw).1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)) (abs_nonneg _)
  have hlog_S_Q : (fun n : ℕ ↦
      Real.log (S_hk ((n : ℝ) - m)) - Q.eval (((n : ℝ) - m) ^ (-(1 / 2 : ℝ)))) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
    have hy_lim : Tendsto (fun n : ℕ ↦ y_hk ((n : ℝ) - m)) atTop (𝓝 0) :=
      hy_hk_O.trans_tendsto <|
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_sub_atTop m)
    have hy_abs : Tendsto (fun n : ℕ ↦ |y_hk ((n : ℝ) - m)|) atTop (𝓝 0) := by
      simpa using hy_lim.abs
    have hy_half : ∀ᶠ n : ℕ in atTop, |y_hk ((n : ℝ) - m)| ≤ 1 / 2 :=
      (tendsto_order.mp hy_abs).2 (1 / 2) (by norm_num) |>.mono fun _ h ↦ h.le
    obtain ⟨C_y, hCy0, hCy⟩ := hy_hk_O.exists_nonneg
    rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C_y ^ (L + 1), ?_⟩
    filter_upwards [hy_half, hCy.bound, eventually_gt_atTop (Nat.ceil (m + 1) + 1)]
      with n hyn hCyn hn
    have h1 : m + 1 < (n : ℝ) :=
      lt_of_le_of_lt (Nat.le_ceil (m + 1)) (by exact_mod_cast (by omega : Nat.ceil (m + 1) < n))
    have hu1 : 1 ≤ (n : ℝ) - m := by linarith
    have hu0 : 0 < (n : ℝ) - m := by linarith
    have hQ_eq : Q.eval (((n : ℝ) - m) ^ (-(1 / 2 : ℝ))) =
        ∑ l ∈ Finset.Icc 1 L, ((-1 : ℝ) ^ (l - 1) / (l : ℝ)) * (y_hk ((n : ℝ) - m)) ^ l := by
      dsimp [Q, hankelLogPoly, y_hk]
      rw [Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_finsetSum]
      congr 2
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Polynomial.eval_monomial, ← Real.rpow_natCast (((n : ℝ) - m) ^ _),
        ← Real.rpow_mul hu0.le]
      congr 2; ring
    dsimp only [S_hk]
    rw [hQ_eq, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
    have hbd_log := abs_log_one_add_sub_sum_le L hyn
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)] at hCyn
    have hpow_y : |y_hk ((n : ℝ) - m)| ^ (L + 1) ≤
        C_y ^ (L + 1) * ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
      calc
        |y_hk ((n : ℝ) - m)| ^ (L + 1)
          ≤ (C_y * ((n : ℝ) - m) ^ (-(1 / 2 : ℝ))) ^ (L + 1) :=
            pow_le_pow_left₀ (abs_nonneg _) hCyn (L + 1)
        _ = C_y ^ (L + 1) * ((n : ℝ) - m) ^ (-(((L : ℝ) + 1) / 2)) := by
            rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) - m) ^ _), ← Real.rpow_mul hu0.le]
            congr 2; push_cast; ring
        _ ≤ C_y ^ (L + 1) * ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 ?_)
              (pow_nonneg hCy0 _)
            dsimp [L]; push_cast; linarith
    exact hbd_log.trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow_y zero_le_two)
  exact ⟨hy_hk_O, hlog_S_Q⟩

private lemma eventually_modularSignedCoeff_pos {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    let σ : ℝ := if 0 < hf.sMultiplierSign * c 0 then 1 else -1
    ∀ᶠ n in atTop, 0 < σ * c n := by
  intro σ
  let α : ℕ → ℝ := fun n ↦ σ * c n
  have hm := hf.pole_pos
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_pos_prod : 0 < σ * (hf.sMultiplierSign * c 0) := by
    have hne := mul_ne_zero hf.sMultiplierSign_ne_zero hf.lead_ne_zero
    dsimp [σ]; split_ifs with hpos; · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
  have hlim := hf.tendsto_div_modularSaddlePrefactor
  have hgt := (tendsto_order.mp hlim).1 (1 / 2) (by norm_num)
  filter_upwards [hgt, eventually_gt_atTop (Nat.ceil m + 1)] with n hn hnm_ceil
  have hnm : m < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
  have hpref_pos : 0 < σ * modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n := by
    rw [modularSaddlePrefactor_def]
    have h1 : 0 < m ^ ((1 - 2 * k) / 4) / Real.sqrt 2 :=
      div_pos (Real.rpow_pos_of_pos hm _) (Real.sqrt_pos.mpr two_pos)
    have h2 : 0 < ((n : ℝ) - m) ^ ((2 * k - 3) / 4) :=
      Real.rpow_pos_of_pos (sub_pos.mpr hnm) _
    have heq : σ * (hf.sMultiplierSign * c 0 * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
        ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
        Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m)))) =
        (σ * (hf.sMultiplierSign * c 0)) * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
        ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
        Real.exp (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) := by ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos hσ_pos_prod h1) h2) (Real.exp_pos _)
  have hquot : c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n =
      α n / (σ * modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n) := by
    dsimp [α]; field_simp [hσ_ne]
  rw [hquot, lt_div_iff₀ hpref_pos] at hn
  linarith

private lemma exists_modular_hankel_log_rem {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) (d : ℕ) :
    let σ : ℝ := if 0 < hf.sMultiplierSign * c 0 then 1 else -1
    let α : ℕ → ℝ := fun n ↦ σ * c n
    ∃ E_rem : ℕ → ℝ,
      E_rem =O[atTop] (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2))) ∧
      ∀ᶠ n : ℕ in atTop,
        Real.log (α n) =
          Real.log (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2)) +
            modularProfilePhi k m d ((n : ℝ) - m) + E_rem n := by
  intro σ α
  have hm := hf.pole_pos
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hσ_pos_prod : 0 < σ * (hf.sMultiplierSign * c 0) := by
    have hne := mul_ne_zero hf.sMultiplierSign_ne_zero hf.lead_ne_zero
    dsimp [σ]; split_ifs with hpos; · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hpos) hne]
  let M : ℕ := 2 * d + 2
  let L : ℕ := 2 * d + 2
  let Q : ℝ[X] := hankelLogPoly k m M L
  let y_hk : ℝ → ℝ := fun u ↦ ∑ w ∈ Finset.Icc 1 M,
    modularHankelCoeff k w * (4 * Real.pi * Real.sqrt m) ^ (-(w : ℝ)) * u ^ (-(w : ℝ) / 2)
  let S_hk : ℝ → ℝ := fun u ↦ 1 + y_hk u
  have hα_pos : ∀ᶠ n in atTop, 0 < α n := eventually_modularSignedCoeff_pos hf
  obtain ⟨hy_hk_O, hlog_S_Q⟩ := isBigO_log_hankelSeries_sub_hankelLogPoly k m d
  have hhk := hf.isBigO_fourier_coeff_hankel_asymp M
  let R_hk : ℕ → ℝ := fun n ↦
    (c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n -
      S_hk ((n : ℝ) - m)) / S_hk ((n : ℝ) - m)
  have hsum_split : ∀ {n : ℕ}, m < (n : ℝ) →
      (∑ w ∈ Finset.range (M + 1),
        modularHankelCoeff k w *
          (4 * Real.pi * Real.sqrt (m * ((n : ℝ) - m))) ^ (-(w : ℝ))) =
      S_hk ((n : ℝ) - m) := by
    intro n hnm
    have hu0 : 0 < (n : ℝ) - m := sub_pos.mpr hnm
    have hset : Finset.range (M + 1) = {0} ∪ Finset.Icc 1 M := by
      ext w
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_union (by simp), Finset.sum_singleton, modularHankelCoeff_zero,
      Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    dsimp [S_hk, y_hk]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Real.sqrt_mul hm.le, show 4 * Real.pi * (Real.sqrt m * Real.sqrt ((n : ℝ) - m)) =
      (4 * Real.pi * Real.sqrt m) * Real.sqrt ((n : ℝ) - m) by ring,
      Real.mul_rpow (by positivity) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow ((n : ℝ) - m),
      ← Real.rpow_mul hu0.le, show (1 / 2 : ℝ) * -(w : ℝ) = -(w : ℝ) / 2 by ring, ← mul_assoc]
  have hS_lim : Tendsto (fun n : ℕ ↦ S_hk ((n : ℝ) - m)) atTop (𝓝 1) := by
    have hy0 : Tendsto (fun n : ℕ ↦ y_hk ((n : ℝ) - m)) atTop (𝓝 0) :=
      hy_hk_O.trans_tendsto <|
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp (tendsto_sub_atTop m)
    simpa [S_hk] using hy0.const_add 1
  have hR_O : R_hk =O[atTop] fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
    have hnum_O : (fun n : ℕ ↦
        c n / modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n -
          S_hk ((n : ℝ) - m)) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
      have heq : (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-(((M : ℝ) + 1) / 2))) =
          fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
        ext n; congr 1; dsimp [M]; push_cast; ring
      rw [heq] at hhk
      refine hhk.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop (Nat.ceil m + 1)] with n hn
      have hnm : m < (n : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
      rw [hsum_split hnm]
    have hinv_S : Tendsto (fun n : ℕ ↦ (S_hk ((n : ℝ) - m))⁻¹) atTop (𝓝 1) := by
      simpa using hS_lim.inv₀ one_ne_zero
    have hinv_O : (fun n : ℕ ↦ (S_hk ((n : ℝ) - m))⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) :=
      isBigO_of_tendsto_div_one (Eventually.of_forall fun _ ↦ one_ne_zero)
        (by simpa [div_one] using hinv_S)
    simpa [R_hk, div_eq_mul_inv] using hnum_O.mul hinv_O
  have hR_lim : Tendsto R_hk atTop (𝓝 0) :=
    hR_O.trans_tendsto <|
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (d : ℝ) + 3 / 2)).comp
        (tendsto_sub_atTop m)
  have hR_abs : Tendsto (fun n : ℕ ↦ |R_hk n|) atTop (𝓝 0) := by simpa using hR_lim.abs
  have hlogR_O : (fun n : ℕ ↦ Real.log (1 + R_hk n)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
    have h1 : (fun n : ℕ ↦ Real.log (1 + R_hk n)) =O[atTop] R_hk := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2, ?_⟩
      filter_upwards [(tendsto_order.mp hR_abs).2 (1 / 2 : ℝ) (by norm_num)] with n hn
      simpa [Real.norm_eq_abs] using abs_log_one_add_sub_sum_le 0 hn.le
    exact h1.trans hR_O
  let E_rem : ℕ → ℝ := fun n ↦
    (Real.log (S_hk ((n : ℝ) - m)) - Q.eval (((n : ℝ) - m) ^ (-(1 / 2 : ℝ)))) +
      Real.log (1 + R_hk n)
  refine ⟨E_rem, hlog_S_Q.add hlogR_O, ?_⟩
  filter_upwards [hα_pos, (tendsto_order.mp hS_lim).1 (1 / 2 : ℝ) (by norm_num),
    (tendsto_order.mp hR_abs).2 (1 / 2 : ℝ) (by norm_num),
    eventually_gt_atTop (Nat.ceil m + 1)] with n hαn hSn hRn hn
  have hnm : m < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
  have hu0 : 0 < (n : ℝ) - m := sub_pos.mpr hnm
  have hS_pos : 0 < S_hk ((n : ℝ) - m) := by linarith
  have h1R_pos : 0 < 1 + R_hk n := by linarith [(abs_lt.mp hRn).1]
  have hPplus_eq : σ * modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n =
      (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2)) *
        ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
        Real.exp (4 * Real.pi * Real.sqrt m * ((n : ℝ) - m) ^ (1 / 2 : ℝ)) := by
    rw [modularSaddlePrefactor_def, Real.sqrt_mul hm.le, Real.sqrt_eq_rpow ((n : ℝ) - m)]
    have hsc : σ * (hf.sMultiplierSign * c 0) = |c 0| := by
      have habs : |σ * (hf.sMultiplierSign * c 0)| = |c 0| := by
        rw [abs_mul, abs_mul, hf.abs_sMultiplierSign, one_mul]
        dsimp [σ]; split_ifs <;> simp
      rwa [abs_of_pos hσ_pos_prod] at habs
    have hexp_arg :
        4 * Real.pi * (Real.sqrt m * ((n : ℝ) - m) ^ (1 / 2 : ℝ)) =
          4 * Real.pi * Real.sqrt m * ((n : ℝ) - m) ^ (1 / 2 : ℝ) := by ring
    rw [hexp_arg]
    calc
      σ * (hf.sMultiplierSign * c 0 * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
          ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
          Real.exp (4 * Real.pi * Real.sqrt m * ((n : ℝ) - m) ^ (1 / 2 : ℝ)))
        = (σ * (hf.sMultiplierSign * c 0)) * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) *
            ((n : ℝ) - m) ^ ((2 * k - 3) / 4) *
            Real.exp (4 * Real.pi * Real.sqrt m * ((n : ℝ) - m) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hsc]
  have hP_ne : modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n ≠ 0 :=
    modularSaddlePrefactor_ne_zero hm hf.sMultiplierSign_ne_zero hf.lead_ne_zero hnm
  have hα_prod : α n = (σ * modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n) *
      S_hk ((n : ℝ) - m) * (1 + R_hk n) := by
    dsimp [α, R_hk]
    field_simp [hP_ne, hS_pos.ne']
    ring
  have hC0_pos : 0 < |c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2) :=
    mul_pos (abs_pos.mpr hf.lead_ne_zero)
      (div_pos (Real.rpow_pos_of_pos hm _) (Real.sqrt_pos.mpr two_pos))
  have hPplus_pos : 0 < σ * modularSaddlePrefactor k m hf.sMultiplierSign (c 0) n := by
    rw [hPplus_eq]
    exact mul_pos (mul_pos hC0_pos (Real.rpow_pos_of_pos hu0 _)) (Real.exp_pos _)
  rw [hα_prod, Real.log_mul (mul_pos hPplus_pos hS_pos).ne' h1R_pos.ne',
    Real.log_mul hPplus_pos.ne' hS_pos.ne', hPplus_eq,
    Real.log_mul (mul_pos hC0_pos (Real.rpow_pos_of_pos hu0 _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hC0_pos.ne' (Real.rpow_pos_of_pos hu0 _).ne',
    Real.log_rpow hu0, Real.log_exp]
  dsimp [modularProfilePhi, E_rem]
  ring

private lemma modularProfilePhi_poly_sum_eq (k m : ℝ) (d n j : ℕ)
    (hu0 : 0 < (n : ℝ) - m)
    (hδ_sq : (modularDeltaFull k m d n) ^ 2 =
      (modularDelta k m n) ^ 2 - modularDeltaCorr k m d n)
    (hmod_sq : (modularDelta k m n) ^ 2 =
      Real.pi * Real.sqrt m / (2 * ((n : ℝ) - m) ^ (3 / 2 : ℝ)) +
        (2 * k - 3) / (8 * ((n : ℝ) - m) ^ 2)) :
    let D : ℕ := max d 2; let M : ℕ := 2 * d + 2; let L : ℕ := 2 * d + 2
    let Q : ℝ[X] := hankelLogPoly k m M L; let D_hk : ℕ := M * L
    let u : ℝ := (n : ℝ) - m; let t : ℝ := (j : ℝ) / u
    modularShiftAFull k m d n * (j : ℝ) - (modularDeltaFull k m d n) ^ 2 * (j : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 3 d, modularCumulantG k m d i n * (j : ℝ) ^ i =
      4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
          (∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i) +
        ((2 * k - 3) / 4) *
          (∑ i ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i) +
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          (∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i) := by
  intro D M L Q D_hk u t
  have hterm_eq : ∀ i : ℕ, 1 ≤ i →
      (if i = 1 then modularShiftAFull k m d n * (j : ℝ)
        else if i = 2 then -((modularDeltaFull k m d n) ^ 2) * (j : ℝ) ^ 2
        else modularCumulantG k m d i n * (j : ℝ) ^ i) =
      4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) * (realBinom (1 / 2) i * t ^ i) +
        ((2 * k - 3) / 4) * (((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i) +
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          (realBinom (-(r : ℝ) / 2) i * t ^ i) := by
    intro i _
    have ht_pow : t ^ i = (j : ℝ) ^ i * u ^ (-(i : ℝ)) := by
      dsimp [t]
      rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast u, ← Real.rpow_neg hu0.le]
    rcases eq_or_ne i 1 with rfl | hi_ne1
    · simp only [↓reduceIte, realBinom_half_one, Nat.sub_self, pow_zero, Nat.cast_one,
        div_one, pow_one]
      dsimp [modularShiftAFull, modularShiftACorr, t]
      rw [modularShiftA_def, show (n : ℝ) - m = u from rfl]
      have hu_sq : u ^ (1 / 2 : ℝ) / u = 1 / Real.sqrt u := by
        rw [Real.sqrt_eq_rpow,
          show u ^ (1 / 2 : ℝ) / u = u ^ (1 / 2 : ℝ) * (u ^ (1 : ℝ))⁻¹ by
            rw [Real.rpow_one, div_eq_mul_inv],
          ← Real.rpow_neg hu0.le, ← Real.rpow_add hu0,
          show (1 / 2 : ℝ) + -1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hu0.le, ← one_div]
      have hsum_r : (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * realBinom (-(r : ℝ) / 2) 1 *
          u ^ (-(r : ℝ) / 2 - 1)) * (j : ℝ) =
          ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
            (realBinom (-(r : ℝ) / 2) 1 * ((j : ℝ) / u)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show -(r : ℝ) / 2 - 1 = -(r : ℝ) / 2 + -1 by ring, Real.rpow_add hu0,
          Real.rpow_neg_one]
        ring
      rw [add_mul, hsum_r]
      congr 1
      have : 4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) * (1 / 2 * ((j : ℝ) / u)) =
          2 * Real.pi * Real.sqrt m * (u ^ (1 / 2 : ℝ) / u) * (j : ℝ) := by ring
      rw [this, hu_sq]
      have hs_u : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr hu0).ne'
      field_simp [hu0.ne', hs_u]
    · rcases eq_or_ne i 2 with rfl | hi_ne2
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, realBinom_half_two,
          show 2 - 1 = 1 by decide, pow_one, Nat.cast_ofNat]
        rw [hδ_sq, hmod_sq]
        dsimp [modularDeltaCorr, Q, D_hk, M, L, t, u]
        have hu32 : u ^ (1 / 2 : ℝ) / u ^ 2 = 1 / u ^ (3 / 2 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast u, ← Real.rpow_neg hu0.le,
            ← Real.rpow_add hu0, show (1 / 2 : ℝ) + -(2 : ℕ) = -(3 / 2 : ℝ) by norm_num,
            Real.rpow_neg hu0.le, ← one_div]
        have hsum_r2 : (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * realBinom (-(r : ℝ) / 2) 2 *
            u ^ (-(r : ℝ) / 2 - 2)) * (j : ℝ) ^ 2 =
            ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
              (realBinom (-(r : ℝ) / 2) 2 * ((j : ℝ) / u) ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [div_pow, show -(r : ℝ) / 2 - 2 = -(r : ℝ) / 2 + -(2 : ℝ) by ring,
            Real.rpow_add hu0, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg hu0.le, Real.rpow_natCast]
          ring
        have hexp1 : 4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
            (-(1 / 8) * ((j : ℝ) / u) ^ 2) =
            -(Real.pi * Real.sqrt m / 2) * (u ^ (1 / 2 : ℝ) / u ^ 2) * (j : ℝ) ^ 2 := by
          rw [div_pow]; ring
        rw [hexp1, hu32]
        have hdiv2 : -((2 * k - 3) / (8 * u ^ 2) * (j : ℝ) ^ 2) =
            ((2 * k - 3) / 4) * ((-1 : ℝ) / 2 * ((j : ℝ) / u) ^ 2) := by
          rw [div_pow]; ring
        linear_combination hsum_r2 + hdiv2
      · simp only [hi_ne1, hi_ne2, ↓reduceIte, ht_pow]
        have hg1 : 4 * Real.pi * Real.sqrt m * realBinom (1 / 2) i *
            u ^ ((1 / 2 : ℝ) - (i : ℝ)) * (j : ℝ) ^ i =
            4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
              (realBinom (1 / 2) i * ((j : ℝ) ^ i * u ^ (-(i : ℝ)))) := by
          rw [show (1 / 2 : ℝ) - (i : ℝ) = (1 / 2 : ℝ) + -(i : ℝ) by ring,
            Real.rpow_add hu0]; ring
        have hg3 : (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * realBinom (-(r : ℝ) / 2) i *
            u ^ (-(r : ℝ) / 2 - (i : ℝ))) * (j : ℝ) ^ i =
            ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
              (realBinom (-(r : ℝ) / 2) i * ((j : ℝ) ^ i * u ^ (-(i : ℝ)))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show -(r : ℝ) / 2 - (i : ℝ) = -(r : ℝ) / 2 + -(i : ℝ) by ring,
            Real.rpow_add hu0]; ring
        dsimp [modularCumulantG, Q, D_hk, M, L, u]
        change (4 * Real.pi * Real.sqrt m * realBinom (1 / 2) i *
              u ^ ((1 / 2 : ℝ) - (i : ℝ)) +
            (2 * k - 3) / 4 * ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * u ^ (-(i : ℝ)) +
            ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * realBinom (-(r : ℝ) / 2) i *
              u ^ (-(r : ℝ) / 2 - (i : ℝ))) * (j : ℝ) ^ i = _
        linear_combination hg1 + hg3
  have hsplitD : Finset.Icc 1 D = {1} ∪ ({2} ∪ Finset.Icc 3 d) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, D]
    omega
  have hLHS_sum :
      modularShiftAFull k m d n * (j : ℝ) - (modularDeltaFull k m d n) ^ 2 * (j : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 3 d, modularCumulantG k m d i n * (j : ℝ) ^ i =
      ∑ i ∈ Finset.Icc 1 D,
        (if i = 1 then modularShiftAFull k m d n * (j : ℝ)
          else if i = 2 then -((modularDeltaFull k m d n) ^ 2) * (j : ℝ) ^ 2
          else modularCumulantG k m d i n * (j : ℝ) ^ i) := by
    rw [hsplitD, Finset.sum_union (by simp), Finset.sum_union (by simp),
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [↓reduceIte, show (2 : ℕ) ≠ 1 by decide]
    have h3 : (∑ x ∈ Finset.Icc 3 d,
        if x = 1 then modularShiftAFull k m d n * (j : ℝ)
        else if x = 2 then -modularDeltaFull k m d n ^ 2 * (j : ℝ) ^ 2 else
            modularCumulantG k m d x n * (j : ℝ) ^ x) =
        ∑ i ∈ Finset.Icc 3 d, modularCumulantG k m d i n * (j : ℝ) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi3 := (Finset.mem_Icc.mp hi).1
      rw [ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega]
    rw [h3]; ring
  rw [hLHS_sum]
  have hsum_congr : (∑ i ∈ Finset.Icc 1 D,
      (if i = 1 then modularShiftAFull k m d n * (j : ℝ)
        else if i = 2 then -((modularDeltaFull k m d n) ^ 2) * (j : ℝ) ^ 2
        else modularCumulantG k m d i n * (j : ℝ) ^ i)) =
      ∑ i ∈ Finset.Icc 1 D,
        (4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) * (realBinom (1 / 2) i * t ^ i) +
          ((2 * k - 3) / 4) * (((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i) +
          ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
            (realBinom (-(r : ℝ) / 2) i * t ^ i)) :=
    Finset.sum_congr rfl fun i hi ↦ hterm_eq i (Finset.mem_Icc.mp hi).1
  rw [hsum_congr, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
-- Express `Φ(u + j) - Φ(u)` in terms of `1 + t = (u + j) / u`.

private lemma modularProfilePhi_rem_sum_le (k : ℝ) {m : ℝ} (hm : 0 < m) (d j : ℕ) {u : ℝ}
    (hu1 : 1 ≤ u) (hj_le_D : (j : ℝ) ≤ ((max d 2 : ℕ) : ℝ))
    (ht_half : (j : ℝ) / u ≤ 1 / 2)
    {C_half : ℝ} (hCh0 : 0 ≤ C_half)
    (hCh : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 + t) ^ (1 / 2 : ℝ) - 1 - ∑ i ∈ Finset.Icc 1 (max d 2), realBinom (1 / 2) i * t ^ i| ≤
        C_half * |t| ^ (max d 2 + 1))
    {C_r : ℕ → ℝ} (hCr0 : ∀ (r : ℕ), 0 ≤ C_r r)
    (hCr : ∀ (r : ℕ), ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 + t) ^ (-(r : ℝ) / 2) - 1 -
        ∑ i ∈ Finset.Icc 1 (max d 2), realBinom (-(r : ℝ) / 2) i * t ^ i| ≤
        C_r r * |t| ^ (max d 2 + 1)) :
    let D : ℕ := max d 2
    let M : ℕ := 2 * d + 2
    let L : ℕ := 2 * d + 2
    let Q : ℝ[X] := hankelLogPoly k m M L
    let D_hk : ℕ := M * L
    let t : ℝ := (j : ℝ) / u
    let C_tot : ℝ := (4 * Real.pi * Real.sqrt m * C_half + |2 * k - 3| / 2 +
      ∑ r ∈ Finset.Icc 1 D_hk, |Q.coeff r| * C_r r) * ((D : ℝ) + 1) ^ (D + 1)
    |(4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
        ((1 + t) ^ (1 / 2 : ℝ) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i)) +
      ((2 * k - 3) / 4 *
        (Real.log (1 + t) - ∑ i ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i)) +
      (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
        ((1 + t) ^ (-(r : ℝ) / 2) - 1 -
          ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i))| ≤
      C_tot * u ^ (-((d : ℝ) + 1 / 2)) := by
  intro D M L Q D_hk t C_tot
  have hu0 : 0 < u := by linarith
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) hu0.le
  have ht_mem : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, ht_half⟩
  let rem₁ : ℝ := 4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
    ((1 + t) ^ (1 / 2 : ℝ) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i)
  let rem₂ : ℝ := ((2 * k - 3) / 4) *
    (Real.log (1 + t) - ∑ i ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i)
  let rem₃ : ℝ := ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
    ((1 + t) ^ (-(r : ℝ) / 2) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i)
  have ht_pow_le : |t| ^ (D + 1) ≤ ((D : ℝ) + 1) ^ (D + 1) * u ^ (-((D : ℝ) + 1)) := by
    rw [abs_of_nonneg ht0]
    dsimp [t]
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast u, ← Real.rpow_neg hu0.le,
      Nat.cast_add, Nat.cast_one]
    refine mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg j) (by linarith) (D + 1))
      (Real.rpow_nonneg hu0.le _)
  have hrem1_le : |rem₁| ≤
      4 * Real.pi * Real.sqrt m * C_half * ((D : ℝ) + 1) ^ (D + 1) *
        u ^ (-((d : ℝ) + 1 / 2)) := by
    dsimp [rem₁]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc
      4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
          |(1 + t) ^ (1 / 2 : ℝ) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i|
        ≤ 4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
            (C_half * (((D : ℝ) + 1) ^ (D + 1) * u ^ (-((D : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            ((hCh t ht_mem).trans (mul_le_mul_of_nonneg_left ht_pow_le hCh0))
            (by positivity)
      _ = 4 * Real.pi * Real.sqrt m * C_half * ((D : ℝ) + 1) ^ (D + 1) *
            u ^ (-((D : ℝ) + 1 / 2)) := by
          have hu_comb : u ^ (1 / 2 : ℝ) * u ^ (-((D : ℝ) + 1)) = u ^ (-((D : ℝ) + 1 / 2)) := by
            rw [← Real.rpow_add hu0]; congr 1; ring
          linear_combination 4 * Real.pi * Real.sqrt m * C_half * ((D : ℝ) + 1) ^ (D + 1) *
            hu_comb
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 ?_)
            (by positivity)
          have : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_max_left d 2)
          linarith
  have hrem2_le : |rem₂| ≤
      (|2 * k - 3| / 2) * ((D : ℝ) + 1) ^ (D + 1) * u ^ (-((d : ℝ) + 1 / 2)) := by
    dsimp [rem₂]
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hlg := abs_log_one_add_sub_sum_le D (by rw [abs_of_nonneg ht0]; exact ht_half)
    calc
      |2 * k - 3| / 4 *
          |Real.log (1 + t) - ∑ i ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (i - 1) / (i : ℝ) * t ^ i|
        ≤ |2 * k - 3| / 4 * (2 * (((D : ℝ) + 1) ^ (D + 1) * u ^ (-((D : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            (hlg.trans (mul_le_mul_of_nonneg_left ht_pow_le zero_le_two)) (by positivity)
      _ = (|2 * k - 3| / 2) * ((D : ℝ) + 1) ^ (D + 1) * u ^ (-((D : ℝ) + 1)) := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 ?_)
            (by positivity)
          have : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_max_left d 2)
          linarith
  have hrem3_le : |rem₃| ≤
      (∑ r ∈ Finset.Icc 1 D_hk, |Q.coeff r| * C_r r) * ((D : ℝ) + 1) ^ (D + 1) *
        u ^ (-((d : ℝ) + 1 / 2)) := by
    dsimp [rem₃]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _)]
    calc
      |Q.coeff r| * u ^ (-(r : ℝ) / 2) *
          |(1 + t) ^ (-(r : ℝ) / 2) - 1 -
            ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i|
        ≤ |Q.coeff r| * u ^ (-(r : ℝ) / 2) *
            (C_r r * (((D : ℝ) + 1) ^ (D + 1) * u ^ (-((D : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left
            ((hCr r t ht_mem).trans (mul_le_mul_of_nonneg_left ht_pow_le (hCr0 r)))
            (by positivity)
      _ = |Q.coeff r| * C_r r * ((D : ℝ) + 1) ^ (D + 1) *
            u ^ (-(r : ℝ) / 2 + -((D : ℝ) + 1)) := by
          have hu_comb : u ^ (-(r : ℝ) / 2) * u ^ (-((D : ℝ) + 1)) =
              u ^ (-(r : ℝ) / 2 + -((D : ℝ) + 1)) :=
            (Real.rpow_add hu0 _ _).symm
          linear_combination |Q.coeff r| * C_r r * ((D : ℝ) + 1) ^ (D + 1) * hu_comb
      _ ≤ |Q.coeff r| * C_r r * ((D : ℝ) + 1) ^ (D + 1) * u ^ (-((d : ℝ) + 1 / 2)) := by
          have hCr_nn := hCr0 r
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hu1 ?_)
            (by positivity)
          have : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_max_left d 2)
          linarith
  calc
    |rem₁ + rem₂ + rem₃| ≤ |rem₁| + |rem₂| + |rem₃| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by dsimp [C_tot]; linarith
-- Combine `hΦ_O` and `hEj_O` to conclude `=o(δ_full ^ d)`.

private lemma isBigO_modularProfilePhi_diff_sub (k : ℝ) {m : ℝ} (hm : 0 < m) {d j : ℕ}
    (hjd : j ≤ d)
    (hD_corr_o : modularDeltaCorr k m d =o[atTop] fun n ↦ (modularDelta k m n) ^ 2) :
    (fun n : ℕ ↦
      (modularProfilePhi k m d (((n : ℝ) - m) + (j : ℝ)) -
        modularProfilePhi k m d ((n : ℝ) - m)) -
      (modularShiftAFull k m d n * (j : ℝ) - (modularDeltaFull k m d n) ^ 2 * (j : ℝ) ^ 2 +
        ∑ i ∈ Finset.Icc 3 d, modularCumulantG k m d i n * (j : ℝ) ^ i)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 1 / 2)) := by
  let M : ℕ := 2 * d + 2
  let L : ℕ := 2 * d + 2
  let Q : ℝ[X] := hankelLogPoly k m M L
  let D_hk : ℕ := M * L
  let D : ℕ := max d 2
  obtain ⟨C_half, hCh0, hCh⟩ := exists_abs_one_add_rpow_sub_sum_le (1 / 2) D
  have hCr_all : ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |(1 + t) ^ (-(r : ℝ) / 2) - 1 -
          ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i| ≤
        C * |t| ^ (D + 1) :=
    fun r ↦ exists_abs_one_add_rpow_sub_sum_le (-(r : ℝ) / 2) D
  choose C_r hCr0 hCr using hCr_all
  let C_tot : ℝ :=
    (4 * Real.pi * Real.sqrt m * C_half + |2 * k - 3| / 2 +
      ∑ r ∈ Finset.Icc 1 D_hk, |Q.coeff r| * C_r r) * ((D : ℝ) + 1) ^ (D + 1)
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  obtain ⟨N_δ, hN_δ⟩ := eventually_atTop.mp <|
    (eventually_modularDelta_pos k hm).and
      (((tendsto_order.mp hD_corr_o.tendsto_div_nhds_zero).1 (-1 / 2) (by norm_num)).and
        ((tendsto_order.mp hD_corr_o.tendsto_div_nhds_zero).2 (1 / 2) (by norm_num)))
  filter_upwards [eventually_ge_atTop
    (max N_δ (Nat.ceil (m + max 1 (2 * (D : ℝ) + 1)) + 1))] with n hn
  have hn_δ : N_δ ≤ n := (le_max_left _ _).trans hn
  have hn_c1 : Nat.ceil (m + max 1 (2 * (D : ℝ) + 1)) + 1 ≤ n :=
    (le_max_right N_δ _).trans hn
  have hn_c : Nat.ceil (m + max 1 (2 * (D : ℝ) + 1)) < n := by omega
  have hn_m : m + max 1 (2 * (D : ℝ) + 1) < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hn_c)
  set u : ℝ := (n : ℝ) - m
  have hu1 : 1 ≤ u := by have := le_max_left 1 (2 * (D : ℝ) + 1); dsimp [u]; linarith
  have hu2d : 2 * (D : ℝ) + 1 ≤ u := by
    have := le_max_right 1 (2 * (D : ℝ) + 1); dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  let t : ℝ := (j : ℝ) / u
  have hj_le_D : (j : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast (hjd.trans (le_max_left d 2))
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg j) hu0.le
  have ht_half : t ≤ 1 / 2 := by
    dsimp [t]; rw [div_le_iff₀ hu0]; linarith
  have ht_mem : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := ⟨by linarith, ht_half⟩
  have hδ_sq : (modularDeltaFull k m d n) ^ 2 =
      (modularDelta k m n) ^ 2 - modularDeltaCorr k m d n := by
    dsimp [modularDeltaFull]
    have hpos_d := (hN_δ n hn_δ).1
    have hlt_d := (hN_δ n hn_δ).2.2
    have h1 : modularDeltaCorr k m d n < (1 / 2) * (modularDelta k m n) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hpos_d)).mp hlt_d
    exact Real.sq_sqrt (by nlinarith)
  have hmod_sq : (modularDelta k m n) ^ 2 =
      Real.pi * Real.sqrt m / (2 * u ^ (3 / 2 : ℝ)) + (2 * k - 3) / (8 * u ^ 2) := by
    rw [modularDelta_def]
    have hpos_d := (hN_δ n hn_δ).1
    rw [modularDelta_def] at hpos_d
    exact Real.sq_sqrt (by nlinarith [Real.sqrt_pos.mp hpos_d])
  have hpoly_sum := modularProfilePhi_poly_sum_eq k m d n j hu0 hδ_sq hmod_sq
  have huj_eq : u + (j : ℝ) = u * (1 + t) := by dsimp [t]; field_simp [hu0.ne']
  have h1t_pos : 0 < 1 + t := by linarith
  have hΦ_diff : modularProfilePhi k m d (u + (j : ℝ)) - modularProfilePhi k m d u =
      4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) * ((1 + t) ^ (1 / 2 : ℝ) - 1) +
        ((2 * k - 3) / 4) * Real.log (1 + t) +
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          ((1 + t) ^ (-(r : ℝ) / 2) - 1) := by
    dsimp [modularProfilePhi]
    rw [hankelLogPoly_eval_eq_sum_Icc, hankelLogPoly_eval_eq_sum_Icc, huj_eq,
      Real.mul_rpow hu0.le h1t_pos.le, Real.log_mul hu0.ne' h1t_pos.ne',
      Real.mul_rpow hu0.le h1t_pos.le]
    have hQ_sub : (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r *
          (u ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ))) ^ r) -
        (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * (u ^ (-(1 / 2 : ℝ))) ^ r) =
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          ((1 + t) ^ (-(r : ℝ) / 2) - 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast (u ^ _), ← Real.rpow_mul hu0.le,
        ← Real.rpow_natCast ((1 + t) ^ _), ← Real.rpow_mul h1t_pos.le,
        show -(1 / 2 : ℝ) * (r : ℝ) = -(r : ℝ) / 2 by ring]
      ring
    linear_combination hQ_sub
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), hΦ_diff, hpoly_sum]
  let rem₁ : ℝ := 4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
    ((1 + t) ^ (1 / 2 : ℝ) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i)
  let rem₂ : ℝ := ((2 * k - 3) / 4) *
    (Real.log (1 + t) - ∑ i ∈ Finset.Icc 1 D, ((-1 : ℝ) ^ (i - 1) / (i : ℝ)) * t ^ i)
  let rem₃ : ℝ := ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
    ((1 + t) ^ (-(r : ℝ) / 2) - 1 - ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i)
  have hcomb : (4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) * ((1 + t) ^ (1 / 2 : ℝ) - 1) +
        (2 * k - 3) / 4 * Real.log (1 + t) +
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          ((1 + t) ^ (-(r : ℝ) / 2) - 1)) -
      (4 * Real.pi * Real.sqrt m * u ^ (1 / 2 : ℝ) *
          (∑ i ∈ Finset.Icc 1 D, realBinom (1 / 2) i * t ^ i) +
        (2 * k - 3) / 4 * (∑ i ∈ Finset.Icc 1 D, (-1 : ℝ) ^ (i - 1) / (i : ℝ) * t ^ i) +
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          (∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i)) =
      rem₁ + rem₂ + rem₃ := by
    dsimp [rem₁, rem₂, rem₃]
    have hs3 : (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          ((1 + t) ^ (-(r : ℝ) / 2) - 1)) -
        (∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          (∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i)) =
        ∑ r ∈ Finset.Icc 1 D_hk, Q.coeff r * u ^ (-(r : ℝ) / 2) *
          ((1 + t) ^ (-(r : ℝ) / 2) - 1 -
            ∑ i ∈ Finset.Icc 1 D, realBinom (-(r : ℝ) / 2) i * t ^ i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linear_combination hs3
  rw [hcomb]
  exact modularProfilePhi_rem_sum_le k hm d j hu1 hj_le_D ht_half hCh0 hCh hCr0 hCr

private lemma exists_modular_full_log_shift {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) (d : ℕ) :
    let σ : ℝ := if 0 < hf.sMultiplierSign * c 0 then 1 else -1
    let α : ℕ → ℝ := fun n ↦ σ * c n
    ∃ (A_full δ_full : ℕ → ℝ) (g : ℕ → ℕ → ℝ),
      (∀ᶠ n in atTop, 0 < α n) ∧
      (∀ᶠ n in atTop, 0 < δ_full n) ∧
      Tendsto δ_full atTop (𝓝 0) ∧
      Tendsto (fun n ↦ δ_full n / modularDelta k m n) atTop (𝓝 1) ∧
      ((fun n ↦ A_full n - modularShiftA k m n) =o[atTop] modularDelta k m) ∧
      (∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ_full n) ^ i) ∧
      (∀ j ≤ d,
        (fun n ↦ Real.log (α (n + j) / α n) -
          (A_full n * (j : ℝ) - (δ_full n) ^ 2 * (j : ℝ) ^ 2 +
            ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i))
          =o[atTop] fun n ↦ (δ_full n) ^ d) := by
  intro σ α
  have hm := hf.pole_pos
  let M : ℕ := 2 * d + 2
  let L : ℕ := 2 * d + 2
  let Q : ℝ[X] := hankelLogPoly k m M L
  let D_hk : ℕ := M * L
  let A_corr : ℕ → ℝ := modularShiftACorr k m d
  let D_corr : ℕ → ℝ := modularDeltaCorr k m d
  let A_full : ℕ → ℝ := modularShiftAFull k m d
  let δ_full : ℕ → ℝ := modularDeltaFull k m d
  let g : ℕ → ℕ → ℝ := modularCumulantG k m d
  have hA_corr_o : A_corr =o[atTop] modularDelta k m := by
    dsimp [A_corr, modularShiftACorr, D_corr, modularDeltaCorr]
    refine isLittleO_finset_sum _ fun r hr ↦ ?_
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    simpa [pow_one] using (isLittleO_rpow_modularDelta (k := k) hm (i := 1)
      (p := -(r : ℝ) / 2 - 1) (by push_cast; linarith)).const_mul_left _
  have hD_corr_o : D_corr =o[atTop] fun n ↦ (modularDelta k m n) ^ 2 := by
    dsimp [A_corr, modularShiftACorr, D_corr, modularDeltaCorr]
    refine isLittleO_finset_sum _ fun r hr ↦ ?_
    have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
    exact (isLittleO_rpow_modularDelta (k := k) hm (i := 2)
      (p := -(r : ℝ) / 2 - 2) (by push_cast; linarith)).const_mul_left _
  have hδ_rat : Tendsto (fun n ↦ δ_full n / modularDelta k m n) atTop (𝓝 1) := by
    have hq0 := hD_corr_o.tendsto_div_nhds_zero
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hq0
    rw [sub_zero] at h1
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp h1
    rw [Real.sqrt_one] at hsq
    refine hsq.congr' ?_
    filter_upwards [eventually_modularDelta_pos k hm,
      (tendsto_order.mp h1).1 (1 / 2) (by norm_num)] with n hδp hpos
    dsimp [δ_full]
    have hrew : (modularDelta k m n) ^ 2 - D_corr n =
        (modularDelta k m n) ^ 2 * (1 - D_corr n / (modularDelta k m n) ^ 2) := by
      field_simp [hδp.ne']
    dsimp [δ_full, modularDeltaFull]; rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδp.le,
      mul_div_cancel_left₀ _ hδp.ne']
  have hδ_full_pos : ∀ᶠ n in atTop, 0 < δ_full n := by
    filter_upwards [eventually_modularDelta_pos k hm,
      (tendsto_order.mp hδ_rat).1 (1 / 2) (by norm_num)] with n hδp hrat
    have := (lt_div_iff₀ hδp).mp hrat
    linarith
  have hδ_full_lim : Tendsto δ_full atTop (𝓝 0) := by
    have hm1 := hδ_rat.mul (tendsto_modularDelta_zero k hm)
    rw [one_mul] at hm1
    refine hm1.congr' ?_
    filter_upwards [eventually_modularDelta_pos k hm] with n hδp
    exact div_mul_cancel₀ _ hδp.ne'
  have hg_o : ∀ i ∈ Finset.Icc 3 d, g i =o[atTop] fun n ↦ (δ_full n) ^ i := by
    intro i hi
    have hi3 : 3 ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have ho_mod : g i =o[atTop] fun n ↦ (modularDelta k m n) ^ i := by
      dsimp [g, modularCumulantG]; refine (Asymptotics.IsLittleO.add ?_ ?_).add ?_
      · exact (isLittleO_rpow_modularDelta (k := k) hm (i := i)
          (p := (1 / 2 : ℝ) - (i : ℝ)) (by linarith)).const_mul_left _
      · exact (isLittleO_rpow_modularDelta (k := k) hm (i := i)
          (p := -(i : ℝ)) (by linarith)).const_mul_left _
      · refine isLittleO_finset_sum _ fun r hr ↦ ?_
        have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        exact (isLittleO_rpow_modularDelta (k := k) hm (i := i)
          (p := -(r : ℝ) / 2 - (i : ℝ)) (by linarith)).const_mul_left _
    have hrat_i : Tendsto (fun n ↦ (modularDelta k m n) ^ i / (δ_full n) ^ i) atTop (𝓝 1) := by
      have hinv := hδ_rat.inv₀ one_ne_zero
      rw [inv_one] at hinv
      simpa [inv_div, div_pow] using hinv.pow i
    exact ho_mod.trans_isBigO (isBigO_of_tendsto_div_one
      (hδ_full_pos.mono fun _ h ↦ pow_ne_zero i h.ne') hrat_i)
  have hα_pos : ∀ᶠ n in atTop, 0 < α n := eventually_modularSignedCoeff_pos hf
  refine ⟨A_full, δ_full, g, hα_pos, hδ_full_pos, hδ_full_lim, hδ_rat, ?_, hg_o, ?_⟩
  · simpa [A_full, modularShiftAFull] using hA_corr_o
  · intro j hjd
    let Φ : ℝ → ℝ := modularProfilePhi k m d
    obtain ⟨E_rem, hE_O, hE_ev⟩ := exists_modular_hankel_log_rem hf d
    -- Bound `(E_rem (n + j) - E_rem n)` and `Φ(u + j) - Φ(u) - poly(j)`.
    have hEj_O : (fun n : ℕ ↦ E_rem (n + j) - E_rem n) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
      have hshift_O : (fun n : ℕ ↦ E_rem (n + j)) =O[atTop]
          fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) := by
        have hcomp : (fun n : ℕ ↦ E_rem (n + j)) =O[atTop]
            fun n : ℕ ↦ (((n + j : ℕ) : ℝ) - m) ^ (-((d : ℝ) + 3 / 2)) :=
          hE_O.comp_tendsto (tendsto_add_atTop_nat j)
        refine hcomp.trans (Asymptotics.IsBigO.of_bound 1 ?_)
        filter_upwards [eventually_gt_atTop (Nat.ceil m + 1)] with n hn
        have hnm : m < (n : ℝ) :=
          lt_of_le_of_lt (Nat.le_ceil m) (by exact_mod_cast (by omega : Nat.ceil m < n))
        have hu0 : 0 < (n : ℝ) - m := sub_pos.mpr hnm
        have huj : (n : ℝ) - m ≤ ((n + j : ℕ) : ℝ) - m := by push_cast; linarith
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
          Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
        exact Real.rpow_le_rpow_of_nonpos hu0 huj
          (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
      exact hshift_O.sub hE_O
    -- Taylor bound for `Φ(u + j) - Φ(u)` up to order `D = max d 2`, error `O((n - m)^{-d - 1/2})`.
    have hΦ_O := isBigO_modularProfilePhi_diff_sub k hm hjd hD_corr_o
    have htot_O : (fun n : ℕ ↦
        Real.log (α (n + j) / α n) -
          (A_full n * (j : ℝ) - (δ_full n) ^ 2 * (j : ℝ) ^ 2 +
            ∑ i ∈ Finset.Icc 3 d, g i n * (j : ℝ) ^ i)) =O[atTop]
        fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 1 / 2)) := by
      have hEj_weak : (fun n : ℕ ↦ E_rem (n + j) - E_rem n) =O[atTop]
          fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 1 / 2)) := by
        refine hEj_O.trans (Asymptotics.IsBigO.of_bound 1 ?_)
        filter_upwards [eventually_gt_atTop (Nat.ceil (m + 1) + 1)] with n hn
        have h1 : m + 1 < (n : ℝ) :=
          lt_of_le_of_lt (Nat.le_ceil (m + 1))
            (by exact_mod_cast (by omega : Nat.ceil (m + 1) < n))
        have hu1 : 1 ≤ (n : ℝ) - m := by linarith
        have hu0 : 0 < (n : ℝ) - m := by linarith
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
          Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _)]
        exact Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
      refine (hΦ_O.add hEj_weak).congr' ?_ EventuallyEq.rfl
      have hE_shift : ∀ᶠ n : ℕ in atTop,
          Real.log (α (n + j)) =
            Real.log (|c 0| * (m ^ ((1 - 2 * k) / 4) / Real.sqrt 2)) +
              Φ (((n + j : ℕ) : ℝ) - m) + E_rem (n + j) :=
        (tendsto_add_atTop_nat j).eventually hE_ev
      filter_upwards [hα_pos, (tendsto_add_atTop_nat j).eventually hα_pos, hE_ev, hE_shift]
        with n hαn hαnj hEn hEnj
      have hu_add : ((n + j : ℕ) : ℝ) - m = (n : ℝ) - m + (j : ℝ) := by push_cast; ring
      rw [Real.log_div hαnj.ne' hαn.ne', hEnj, hEn, hu_add]
      ring
    have ho_mod : (fun n : ℕ ↦ ((n : ℝ) - m) ^ (-((d : ℝ) + 1 / 2))) =o[atTop]
        fun n : ℕ ↦ (modularDelta k m n) ^ d :=
      isLittleO_rpow_modularDelta (k := k) hm (i := d) (p := -((d : ℝ) + 1 / 2))
        (by have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith)
    have hrat_d : Tendsto (fun n : ℕ ↦ (modularDelta k m n) ^ d / (δ_full n) ^ d) atTop (𝓝 1) := by
      have hinv := hδ_rat.inv₀ one_ne_zero
      rw [inv_one] at hinv
      simpa [inv_div, div_pow] using hinv.pow d
    exact (htot_O.trans_isLittleO ho_mod).trans_isBigO
      (isBigO_of_tendsto_div_one (hδ_full_pos.mono fun _ h ↦ pow_ne_zero d h.ne') hrat_d)

/-! ### 5. Eventual Hyperbolicity and Hermite Polynomial Convergence for Modular Forms -/

/-- **Eventual Hyperbolicity of Modular-Form Jensen Polynomials**:
for any weakly holomorphic modular form `hf : IsWeaklyHolomorphicSL2Z f k m c` on
$\mathrm{SL}_2(\mathbb{Z})$ with unitary multiplier system and real Fourier coefficients $c(n)$,
and every degree $d \ge 1$, the Jensen polynomials $J_c^{d, n}(X)$ are hyperbolic for all
sufficiently large $n$. -/
theorem IsWeaklyHolomorphicSL2Z.eventually_isHyperbolic_jensenPoly
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (Polynomial.jensenPoly c d n).IsHyperbolic := by
  let σ : ℝ := if 0 < hf.sMultiplierSign * c 0 then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  obtain ⟨A_full, δ_full, g, hα_pos, hδ_pos, hδ_lim, _, _, hg_o, hlog⟩ :=
    exists_modular_full_log_shift hf d
  have hev := Polynomial.eventually_isHyperbolic_jensenPoly_of_log_shift hd hα_pos hδ_pos hδ_lim
    hg_o hlog
  exact hev.mono fun n hn ↦ (Polynomial.isHyperbolic_jensenPoly_smul_iff hσ_ne d n).mp hn

/-- Coefficientwise convergence $\widehat{J}_c^{d, n}(X) \to H_d(X)$ under the canonical two-term
renormalization `(exp ∘ modularShiftA k m, modularDelta k m)` for every $d \ge 1$. -/
theorem IsWeaklyHolomorphicSL2Z.tendsto_coeff_renormalizedJensenPoly
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    Tendsto
      (fun n : ℕ ↦
        (Polynomial.renormalizedJensenPoly c
          (fun r ↦ Real.exp (modularShiftA k m r)) (modularDelta k m) d n).coeff j)
      atTop (𝓝 ((Polynomial.jensenHermite d).coeff j)) := by
  have hm := hf.pole_pos
  let σ : ℝ := if 0 < hf.sMultiplierSign * c 0 then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  obtain ⟨A_full, δ_full, g, hα_pos, hδ_pos, hδ_lim, hδ_rat, hA_diff, hg_o, hlog⟩ :=
    exists_modular_full_log_shift hf d
  have hcoeff_full := Polynomial.tendsto_coeff_renormalizedJensenPoly_jensenHermite_of_log_shift
    hd hα_pos hδ_pos hδ_lim hg_o hlog
  have hpert := Polynomial.tendsto_coeff_renormalizedJensenPoly_of_perturbation
    (Q := Polynomial.jensenHermite d) (Polynomial.natDegree_jensenHermite d).le
    (hα_pos.mono fun _ h ↦ h.ne')
    ((eventually_modularDelta_pos k hm).mono fun _ h ↦ h.ne')
    (hδ_pos.mono fun _ h ↦ h.ne')
    (tendsto_modularDelta_zero k hm) hδ_rat hA_diff hcoeff_full j
  exact hpert.congr fun n ↦ by rw [Polynomial.renormalizedJensenPoly_smul hσ_ne]

/-- Locally uniform convergence $\widehat{J}_c^{d, n}(X) \to H_d(X)$ on compact subsets of
$\mathbb{R}$ under the two-term renormalization `(exp ∘ modularShiftA k m, modularDelta k m)`. -/
theorem IsWeaklyHolomorphicSL2Z.tendstoUniformlyOn_renormalizedJensenPoly
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ}
    (hf : IsWeaklyHolomorphicSL2Z f k m c) {d : ℕ} (hd : 1 ≤ d) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (x : ℝ) ↦
        (Polynomial.renormalizedJensenPoly c
          (fun r ↦ Real.exp (modularShiftA k m r)) (modularDelta k m) d n).eval x)
      (fun x : ℝ ↦ (Polynomial.jensenHermite d).eval x) atTop K :=
  Polynomial.tendstoUniformlyOn_eval_of_tendsto_coeff_real
    (fun n ↦ Polynomial.natDegree_renormalizedJensenPoly_le _ _ _ d n)
    (Polynomial.natDegree_jensenHermite d).le
    (fun j _ ↦ hf.tendsto_coeff_renormalizedJensenPoly hd j) hK

/-- For any `hf : IsWeaklyHolomorphicSL2Z f k m c`, the Fourier coefficients `c n` are eventually
nonzero as `n → ∞`. -/
theorem IsWeaklyHolomorphicSL2Z.eventually_fourier_coeff_ne_zero
    {f : ℍ → ℂ} {k m : ℝ} {c : ℕ → ℝ} (hf : IsWeaklyHolomorphicSL2Z f k m c) :
    ∀ᶠ n : ℕ in atTop, c n ≠ 0 := by
  obtain ⟨_, _, _, hα_pos, _, _, _, _, _, _⟩ := exists_modular_full_log_shift hf 1
  exact hα_pos.mono fun n hn hc0 ↦ by simp [hc0] at hn

end UpperHalfPlane

namespace ModularForm

/-- Concrete intended-domain non-vacuity witness: for every degree $d \ge 1$, the Jensen
polynomials attached to the K3 Yau--Zaslow Fourier coefficients `yauZaslowNat` of
$\Delta(\tau)^{-1}$ are eventually hyperbolic. -/
theorem eventually_isHyperbolic_jensenPoly_yauZaslowNat {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop, (Polynomial.jensenPoly (fun r ↦ (yauZaslowNat r : ℝ)) d n).IsHyperbolic :=
  isWeaklyHolomorphicSL2Z_inv_discriminant.eventually_isHyperbolic_jensenPoly hd

end ModularForm

end
