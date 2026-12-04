module

public import PaperLib.NumberTheory.Analytic.WeylSum.SingularSeries

import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Dimension-Free Two-Sided Bounds for Waring and Generalized Waring Singular Series

This module establishes uniform, dimension-free two-sided bounds
$a^d \le \mathrm{Re}(\mathfrak{S}(N)) \le A$ for the standard Waring singular series
$\mathfrak{S}_{d,k}(N)$ ($d \ge 2^k + 1$) and for generalized diagonal Waring singular series
$\mathfrak{S}_c(N)$ admitting primitive local solutions:

- `CircleMethod.waringLocalFactor_ge_pow`: Chevalley–Warning / Cauchy–Davenport local solvability
  and sharp Hensel lifting yield $\mathrm{Re}(\chi_N(p)) \ge p^{-\gamma(d - 1)}$ for all primes $p$
  and $d \ge 2^k + 1$.
- `CircleMethod.exists_waringSingularSeries_bounds`: uniform constants $a_k, A_k > 0$ depending
  only on $k \ge 2$ such that $a_k^d \le \mathrm{Re}(\mathfrak{S}_{d,k}(N)) \le A_k$ for all
  $d \ge 2^k + 1$ and $N \in \mathbb{N}$.
- `CircleMethod.exists_genWaringSingularSeries_bounds`: uniform constants $a_{k,c_{\max}},
  A_{k,c_{\max}} > 0$ depending only on $k \ge 2$ and $c_{\max} \ge 1$ such that
  $a_{k,c_{\max}}^d \le \mathrm{Re}(\mathfrak{S}_c(N)) \le A_{k,c_{\max}}$ whenever
  $1 \le c_i \le c_{\max}$ and every prime $p$ admits a primitive modular solution modulo
  $p^{2 v_p(k c_{i_0}) + 1}$.

## Main declarations

- `CircleMethod.waringLocalFactor_ge_pow`
- `CircleMethod.exists_waringSingularSeries_bounds`
- `CircleMethod.exists_genWaringSingularSeries_bounds`
-/

public section

namespace CircleMethod

private lemma euler_product_re_ge_of_local_ge {d k cMax : ℕ} {c : Fin d → ℕ}
    (hk : 2 ≤ k) (hd : 2 ^ k + 1 ≤ d)
    (hc : ∀ i, 1 ≤ c i ∧ c i ≤ cMax) (N p₀ : ℕ)
    (hp₀_tail : ∀ P, p₀ ≤ P → (1 / 2 : ℝ) ≤
      ∏ p ∈ ((Finset.range P).filter Nat.Prime).filter (p₀ ≤ ·),
        (genWaringLocalFactor c k p N).re)
    (b : ℕ → ℝ) (hb_pos : ∀ p, p.Prime → p < p₀ → 0 < b p)
    (hloc : ∀ p, p.Prime → p < p₀ → b p ≤ (genWaringLocalFactor c k p N).re) :
    (1 / 2 : ℝ) * (∏ p ∈ (Finset.range p₀).filter Nat.Prime, b p) ≤
      (genWaringSingularSeries c k N).re := by
  have htend := tendsto_prod_genWaringLocalFactor hk hd (fun i ↦ (hc i).1) N
  refine ge_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop p₀] with P hP
  have hsplit : (Finset.range P).filter Nat.Prime =
      ((Finset.range P).filter Nat.Prime).filter (· < p₀) ∪
        ((Finset.range P).filter Nat.Prime).filter (p₀ ≤ ·) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    have : p < p₀ ∨ p₀ ≤ p := lt_or_ge p p₀
    tauto
  have hdisj : Disjoint (((Finset.range P).filter Nat.Prime).filter (· < p₀))
      (((Finset.range P).filter Nat.Prime).filter (p₀ ≤ ·)) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hlow_eq : ((Finset.range P).filter Nat.Prime).filter (· < p₀) =
      (Finset.range p₀).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hp⟩, hlt⟩; exact ⟨hlt, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨lt_of_lt_of_le hlt hP, hp⟩, hlt⟩
  rw [hsplit, Finset.prod_union hdisj, hlow_eq, mul_comm (1 / 2 : ℝ)]
  have h1 : ∏ p ∈ (Finset.range p₀).filter Nat.Prime, b p ≤
      ∏ p ∈ (Finset.range p₀).filter Nat.Prime, (genWaringLocalFactor c k p N).re :=
    Finset.prod_le_prod₀ (fun p hp ↦ (hb_pos p (Finset.mem_filter.mp hp).2
      (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)).le)
      fun p hp ↦ hloc p (Finset.mem_filter.mp hp).2
        (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  exact mul_le_mul h1 (hp₀_tail P hP) (by positivity)
    (Finset.prod_nonneg fun p hp ↦
      genWaringLocalFactor_nonneg (Finset.mem_filter.mp hp).2 hk hd (fun i ↦ (hc i).1) N)

private lemma exists_zmod_sum_pow_eq {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (c : Fin k → ZMod p) (hc : ∀ i, c i ≠ 0) (t : ZMod p) :
    ∃ y : Fin k → ZMod p, ∑ i, c i * y i ^ k = t := by
  classical
  open Pointwise in
  have : Fact p.Prime := ⟨hp⟩
  have hk0 : k ≠ 0 := by omega
  let A : Fin k → Finset (ZMod p) := fun i ↦ Finset.univ.image (fun y : ZMod p ↦ c i * y ^ k)
  have hA_card : ∀ i, k * ((A i).card - 1) ≥ p - 1 := fun i ↦ by
    let S : Finset (ZMod p) := Finset.univ.erase 0
    let f : ZMod p → ZMod p := fun y ↦ c i * y ^ k
    have h0_mem : (0 : ZMod p) ∈ A i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [hk0]⟩
    have hsub : S.image f ⊆ (A i).erase 0 := fun z hz ↦ by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact Finset.mem_erase.mpr ⟨mul_ne_zero (hc i) (pow_ne_zero k (Finset.mem_erase.mp hy).1),
        Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
    have hfib : ∀ b ∈ S.image f, (S.filter (fun y ↦ f y = b)).card ≤ k := fun b _ ↦ by
      let P : Polynomial (ZMod p) := Polynomial.C (c i) * Polynomial.X ^ k - Polynomial.C b
      have hP_ne : P ≠ 0 := fun h0 ↦ by
        have hlead := congrArg (fun Q : Polynomial (ZMod p) ↦ Q.coeff k) h0
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ↓reduceIte, mul_one, Polynomial.coeff_C, hk0, sub_zero, Polynomial.coeff_zero] at hlead
        exact hc i hlead
      have hdeg : P.natDegree ≤ k := (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
      have hsub_roots : (S.filter (fun y ↦ f y = b)).val ≤ P.roots :=
        Finset.val_le_iff_val_subset.2 fun y hy ↦ by
          have hfy := (Finset.mem_filter.mp hy).2
          rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp only [P, f, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero] at hfy ⊢
          exact hfy
      exact (Multiset.card_le_card hsub_roots).trans ((Polynomial.card_roots' P).trans hdeg)
    have hS_le : S.card ≤ k * (S.image f).card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_image_of_mem f (by assumption))]
      calc ∑ b ∈ S.image f, (S.filter (fun y ↦ f y = b)).card
          ≤ ∑ _b ∈ S.image f, k := Finset.sum_le_sum hfib
        _ = k * (S.image f).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hS_card : S.card = p - 1 := by simp [S, ZMod.card]
    have himg_le : (S.image f).card ≤ (A i).card - 1 := by
      have := Finset.card_le_card hsub; rwa [Finset.card_erase_of_mem h0_mem] at this
    exact hS_card ▸ hS_le.trans (Nat.mul_le_mul_left k himg_le)
  have hsumset : ∀ m : ℕ, m ≤ k → ∃ T : Finset (ZMod p),
      (∀ z ∈ T, ∃ y : Fin k → ZMod p, (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
        c i * y i ^ k) = z) ∧
      min p (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), ((A i).card - 1)) ≤
        T.card := by
    intro m hm
    induction m with
    | zero =>
      have hempty : (Finset.univ.filter (fun i : Fin k ↦ i.val < 0)) = ∅ := by ext; simp
      refine ⟨{0}, fun z hz ↦ ⟨0, by rw [Finset.mem_singleton.mp hz, hempty]; simp⟩, ?_⟩
      rw [hempty]; simp
    | succ m ih =>
      obtain ⟨T, hT_rep, hT_card⟩ := ih (by omega)
      let idx : Fin k := ⟨m, hm⟩
      have hmin_pos : 0 < min p (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
          ((A i).card - 1)) := lt_min hp.pos (by omega)
      have hT_ne : T.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hmin_pos hT_card)
      have hA_ne : (A idx).Nonempty :=
        ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [hk0]⟩⟩
      have hfilt : (Finset.univ.filter (fun i : Fin k ↦ i.val < m + 1)) =
          insert idx (Finset.univ.filter (fun i : Fin k ↦ i.val < m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, idx]; omega
      have hnot_mem : idx ∉ Finset.univ.filter (fun i : Fin k ↦ i.val < m) := by simp [idx]
      refine ⟨T + A idx, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
        obtain ⟨y, rfl⟩ := hT_rep u hu
        rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
        refine ⟨Function.update y idx w, ?_⟩
        rw [hfilt, Finset.sum_insert hnot_mem, Function.update_self, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ idx := by rintro rfl; exact hnot_mem hi
        rw [Function.update_of_ne hne]
      · have hcd := ZMod.cauchy_davenport hp hT_ne hA_ne
        rw [hfilt, Finset.sum_insert hnot_mem]
        have hA_pos : 1 ≤ (A idx).card := Finset.card_pos.mpr hA_ne
        refine le_trans ?_ hcd
        rcases min_cases p (1 + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
          ((A i).card - 1)) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  obtain ⟨T, hT_rep, hT_card⟩ := hsumset k le_rfl
  have hfull : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ := by ext; simp
  rw [hfull] at hT_rep hT_card
  have hcard_eq : ∀ i j : Fin k, (A i).card = (A j).card := fun i j ↦
    Finset.card_nbij (fun z ↦ c j * ((c i)⁻¹ * z))
      (fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
        exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _,
          by dsimp; rw [inv_mul_cancel_left₀ (hc i)]⟩)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero (hc i)) (mul_left_cancel₀ (hc j) h))
      (fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨y, _, rfl⟩
        exact ⟨c i * y ^ k, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩,
          by dsimp; rw [inv_mul_cancel_left₀ (hc i)]⟩)
  let i₀ : Fin k := ⟨0, hk⟩
  have hsum_ge : p - 1 ≤ ∑ i : Fin k, ((A i).card - 1) := by
    rw [Finset.sum_congr rfl (fun i _ ↦ by rw [hcard_eq i i₀]), Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
    exact hA_card i₀
  have hT_le : T.card ≤ p := by simpa [ZMod.card] using T.card_le_univ
  have hT_eq_univ : T = Finset.univ :=
    Finset.eq_univ_of_card T (by rw [ZMod.card]; omega)
  exact hT_rep t (hT_eq_univ ▸ Finset.mem_univ t)

/-- Standard Waring local factor lower bound: for every prime $p$, $k \ge 2$, $d \ge 2^k + 1$,
and $N \in \mathbb{N}$, letting $\gamma = v_p(k) + 2$ if $p = 2$ and $v_p(k) + 1$ otherwise,
$\mathrm{Re}(\chi_N(p)) \ge p^{-\gamma(d - 1)}$. -/
theorem waringLocalFactor_ge_pow {d k p : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hd : 2 ^ k + 1 ≤ d) (N : ℕ) :
    let γ := if p = 2 then k.factorization p + 2 else k.factorization p + 1
    (p : ℝ) ^ (-((γ : ℝ) * ((d - 1 : ℕ) : ℝ))) ≤ (waringLocalFactor d k p N).re := by
  intro γ
  have hd_pos : 0 < d := by have := Nat.le_add_left 1 (2 ^ k); omega
  have hk0 : k ≠ 0 := by omega
  let i₀ : Fin d := ⟨0, hd_pos⟩
  set c : Fin d → ℕ := fun _ ↦ 1
  have hc : ∀ i, 1 ≤ c i := fun _ ↦ le_rfl
  have hc0_fac : (c i₀).factorization p = 0 := by simp [c]
  suffices hsol_ex : ∃ x : Fin d → ℕ, ¬ p ∣ x i₀ ∧ (∑ i, c i * x i ^ k) ≡ N [MOD p ^ γ] by
    obtain ⟨x, hx₀, hsol⟩ := hsol_ex
    have hsharp := le_genWaringLocalFactor_re_of_sharp_hensel_sol hp hk hd hc N i₀ x hx₀
      (by simpa [hc0_fac, γ] using hsol)
    simpa [waringLocalFactor_def, hc0_fac, γ] using hsharp
  have hones_sol : ∀ q : ℕ, 1 ≤ q → q ≤ d →
      ∃ x : Fin d → ℕ, x i₀ = 1 ∧ (∑ i, c i * x i ^ k) ≡ N [MOD q] := fun q hq1 hqd ↦ by
    set r := N % q
    set m := if r = 0 then q else r
    have hm_pos : 0 < m := by dsimp [m]; split_ifs <;> omega
    have hm_le_d : m ≤ d := by
      have : m ≤ q := by
        dsimp [m]; split_ifs
        · exact le_rfl
        · exact (Nat.mod_lt N (by omega)).le
      omega
    refine ⟨fun i ↦ if i.val < m then 1 else 0, by simp [i₀, hm_pos], ?_⟩
    have hsum_m : (∑ i : Fin d, c i * (if i.val < m then 1 else 0) ^ k) = m := by
      have h1 : ∀ i : Fin d, c i * (if i.val < m then 1 else 0) ^ k =
          if i.val < m then 1 else 0 := fun i ↦ by split_ifs <;> simp [c, zero_pow hk0]
      simp_rw [h1, Finset.sum_boole, Nat.cast_id]
      rw [Finset.card_nbij (fun i : Fin d ↦ i.val)
        (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun n hn ↦ ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hm_le_d⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩),
        Finset.card_range]
    rw [hsum_m, Nat.ModEq]
    dsimp [m, r]; split_ifs with hr0
    · rw [Nat.mod_self, hr0]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt N (by omega))
  by_cases hpdiv : p ∣ k
  · rcases eq_or_ne k 2 with rfl | hk_ne2
    · have hp2 : p = 2 := by have := Nat.le_of_dvd (by omega) hpdiv; have := hp.two_le; omega
      subst hp2
      have hγ3 : γ = 3 := by dsimp [γ]; rw [Nat.Prime.factorization_self Nat.prime_two]
      have hd5 : 5 ≤ d := by norm_num at hd; omega
      let w : ℕ → ℕ → ℕ := fun r j ↦ match r, j with
        | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 1 | 0, 3 => 1 | 0, 4 => 1
        | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 0
        | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 0 | 2, 4 => 0
        | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 0
        | 4, 0 => 1 | 4, 1 => 1 | 4, 2 => 1 | 4, 3 => 1 | 4, 4 => 0
        | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 0 | 5, 3 => 0 | 5, 4 => 0
        | 6, 0 => 1 | 6, 1 => 2 | 6, 2 => 1 | 6, 3 => 0 | 6, 4 => 0
        | _, 0 => 1 | _, 1 => 2 | _, 2 => 1 | _, 3 => 1 | _, 4 => 0
        | _, _ => 0
      refine ⟨fun i ↦ w (N % 8) i.1, ?_, ?_⟩
      · have hr_lt : N % 8 < 8 := Nat.mod_lt N (by omega)
        have hw0 : w (N % 8) 0 = 1 := by interval_cases N % 8 <;> rfl
        dsimp [i₀]; rw [hw0]; exact Nat.prime_two.not_dvd_one
      · let f : Fin 5 → Fin d := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hd5⟩
        have hf_inj : Function.Injective f :=
          fun j₁ j₂ h ↦ Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
        have hsplit5 : (∑ i : Fin d, c i * (w (N % 8) i.1) ^ 2) =
            ∑ j : Fin 5, (w (N % 8) j.1) ^ 2 := by
          dsimp [c]; simp only [one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦ by
            have hge5 : 5 ≤ i.1 := by
              by_contra! hlt5
              exact hi (Finset.mem_image.mpr ⟨⟨i.1, hlt5⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            have hw0 : w (N % 8) i.1 = 0 := by
              have hr_lt : N % 8 < 8 := Nat.mod_lt N (by omega)
              rcases i with ⟨_ | _ | _ | _ | _ | m, _⟩ <;> simp at hge5
              interval_cases N % 8 <;> rfl
            simp [hw0], Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
        rw [hγ3, show 2 ^ 3 = 8 by norm_num, hsplit5, Nat.ModEq]
        have hr_lt : N % 8 < 8 := Nat.mod_lt N (by omega)
        interval_cases N % 8 <;> decide
    · have hpg_le : p ^ γ ≤ d := by
        by_cases hp2 : p = 2
        · subst hp2
          have hγ : γ = k.factorization 2 + 2 := by simp [γ]
          have h2_le_k : 2 ^ k.factorization 2 ≤ k := Nat.ordProj_le 2 hk0
          have hk4 : 4 ≤ k := by rcases hpdiv with ⟨q, hq⟩; omega
          have h4k : ∀ n : ℕ, 4 ≤ n → 4 * n ≤ 2 ^ n + 1 := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have : 16 ≤ 2 ^ m := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by omega) hm
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
              omega
          have := h4k k hk4; rw [hγ, pow_add]; nlinarith
        · have hγ : γ = k.factorization p + 1 := by simp [γ, hp2]
          have hp_le_k : p ≤ k := Nat.le_of_dvd (by omega) hpdiv
          have hp_pow_le_k : p ^ k.factorization p ≤ k := Nat.ordProj_le p hk0
          have hk3 : 3 ≤ k := by omega
          have hk2 : ∀ n : ℕ, 3 ≤ n → n * n ≤ 2 ^ n + 1 := fun n hn ↦ by
            induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ m hm ih =>
              have h2m : 2 * m + 1 ≤ 2 ^ m := by
                clear ih
                induction m, hm using Nat.le_induction with
                | base => norm_num
                | succ r hr ihr =>
                  have : 8 ≤ 2 ^ r :=
                    (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by omega) hr
                  have : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
                  omega
              have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
              nlinarith
          have := hk2 k hk3; rw [hγ, pow_succ']; nlinarith
      obtain ⟨x, hx1, hsol⟩ := hones_sol (p ^ γ) (Nat.one_le_pow γ p hp.pos) hpg_le
      exact ⟨x, hx1 ▸ hp.not_dvd_one, hsol⟩
  · by_cases hp2 : p = 2
    · subst hp2
      have hk3 : 3 ≤ k := by omega
      have hγ2 : γ = 2 := by simp [γ, Nat.factorization_eq_zero_of_not_dvd hpdiv]
      have h4_le_d : 2 ^ γ ≤ d := by
        have : 8 ≤ 2 ^ k := (by norm_num : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right (by omega) hk3
        rw [hγ2]; omega
      obtain ⟨x, hx1, hsol⟩ := hones_sol (2 ^ γ) (Nat.one_le_pow γ 2 (by omega)) h4_le_d
      exact ⟨x, hx1 ▸ Nat.prime_two.not_dvd_one, hsol⟩
    · have hγ1 : γ = 1 := by simp [γ, hp2, Nat.factorization_eq_zero_of_not_dvd hpdiv]
      have hk1_le_d : k + 1 ≤ d := by have := (Nat.lt_two_pow_self (n := k)).le; omega
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨y, hy⟩ := exists_zmod_sum_pow_eq hp (by omega : 1 ≤ k) (fun _ ↦ 1)
        (fun _ ↦ one_ne_zero) ((N : ZMod p) - 1)
      let x : Fin d → ℕ := fun i ↦
        if i.val = 0 then 1
        else if h : i.val - 1 < k then (y ⟨i.val - 1, h⟩).val else 0
      refine ⟨x, by simp [x, i₀, hp.not_dvd_one], ?_⟩
      rw [hγ1, pow_one, ← ZMod.natCast_eq_natCast_iff]
      have hsub : (((∑ i : Fin d, c i * x i ^ k : ℕ) : ZMod p)) =
          (1 : ZMod p) + ∑ j : Fin k, (1 : ZMod p) * y j ^ k := by
        push_cast
        have hfilt_sum : (∑ i : Fin d, (c i : ZMod p) * (x i : ZMod p) ^ k) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.val < k + 1),
              (c i : ZMod p) * (x i : ZMod p) ^ k := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
          have hik : k + 1 ≤ i.val := by simp at hi; omega
          simp [c, x, show i.val ≠ 0 by omega, show ¬ i.val - 1 < k by omega, zero_pow hk0]
        rw [hfilt_sum]
        have hins : Finset.univ.filter (fun i : Fin d ↦ i.val < k + 1) =
            insert i₀ ((Finset.univ : Finset (Fin k)).image
              fun j : Fin k ↦ (⟨j.val + 1, by omega⟩ : Fin d)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Fin.ext_iff, i₀]
          constructor
          · intro hi
            rcases eq_or_ne i.val 0 with h0 | h0
            · exact Or.inl h0
            · exact Or.inr ⟨⟨i.val - 1, by omega⟩, by dsimp; omega⟩
          · rintro (h0 | ⟨j, hj⟩) <;> omega
        rw [hins, Finset.sum_insert (by simp [Fin.ext_iff, i₀]),
          Finset.sum_image (fun j₁ _ j₂ _ h ↦ by simp [Fin.ext_iff] at h ⊢; omega)]
        congr 1
        · simp [c, x, i₀]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [c, x]
      rw [hsub, hy, add_sub_cancel]

/-- Uniform dimension-free two-sided bounds for the standard Waring singular series: for every
$k \ge 2$, there exist constants $a_k, A_k > 0$ depending only on $k$ such that for all
$d \ge 2^k + 1$ and $N \in \mathbb{N}$,
$a_k^d \le \mathrm{Re}(\mathfrak{S}_{d,k}(N)) \le A_k$. -/
theorem exists_waringSingularSeries_bounds {k : ℕ} (hk : 2 ≤ k) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ (d N : ℕ), 2 ^ k + 1 ≤ d →
      a ^ d ≤ (waringSingularSeries d k N).re ∧ (waringSingularSeries d k N).re ≤ A := by
  obtain ⟨A, hA_pos, hA⟩ := waringSingularSeries_re_le hk
  obtain ⟨p₀, _, hp₀⟩ := exists_prime_threshold_prod_localFactor_ge_half hk le_rfl
  let P₀ : Finset ℕ := (Finset.range p₀).filter Nat.Prime
  let γ : ℕ → ℕ := fun p ↦ if p = 2 then k.factorization p + 2 else k.factorization p + 1
  set a : ℝ := (1 / 2 : ℝ) * ∏ p ∈ P₀, (p : ℝ) ^ (-(γ p : ℝ))
  have ha_pos : 0 < a := mul_pos (by positivity)
    (Finset.prod_pos fun p hp ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Finset.mem_filter.mp hp).2.pos) _)
  refine ⟨a, A, ha_pos, hA_pos, fun d N hd ↦ ⟨?_, hA d N hd⟩⟩
  have hd_pos : 1 ≤ d := le_trans (Nat.le_add_left 1 (2 ^ k)) hd
  have hge := euler_product_re_ge_of_local_ge hk hd
    (c := fun _ : Fin d ↦ 1) (fun _ ↦ ⟨le_rfl, le_rfl⟩) N p₀
    (fun P hP ↦ hp₀ (fun _ : Fin d ↦ 1) N P hd (fun _ ↦ ⟨le_rfl, le_rfl⟩) hP)
    (fun p ↦ (p : ℝ) ^ (-((γ p : ℝ) * ((d - 1 : ℕ) : ℝ))))
    (fun p hp _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (fun p hp _ ↦ by simpa [waringLocalFactor_def, γ] using waringLocalFactor_ge_pow hp hk hd N)
  rw [← waringSingularSeries_def] at hge
  refine le_trans ?_ hge
  have h12 : ((1 / 2 : ℝ) ^ d) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hd_pos).trans_eq (pow_one _)
  have hprod_le : (∏ p ∈ P₀, ((p : ℝ) ^ (-(γ p : ℝ)))) ^ d ≤
      ∏ p ∈ P₀, (p : ℝ) ^ (-((γ p : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun p hp ↦ by
      have := (Finset.mem_filter.mp hp).2.pos; positivity) fun p hp ↦ ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_le) ?_
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hγ_nn : (0 : ℝ) ≤ γ p := Nat.cast_nonneg _
    nlinarith
  have ha_pow : a ^ d = (1 / 2 : ℝ) ^ d * (∏ p ∈ P₀, (p : ℝ) ^ (-(γ p : ℝ))) ^ d := by
    dsimp [a]; rw [mul_pow]
  rw [ha_pow]
  exact mul_le_mul h12 hprod_le (by positivity) (by positivity)

/-- Uniform dimension-free two-sided bounds for generalized Waring singular series admitting
primitive local modular solutions: for every $k \ge 2$ and $c_{\max} \ge 1$, there exist
constants $a_{k, c_{\max}}, A_{k, c_{\max}} > 0$ depending only on $k$ and $c_{\max}$ such that
for all $d \ge 2^k + 1$, all $c : \mathrm{Fin}\, d \to \mathbb{N}$ with $1 \le c_i \le c_{\max}$,
and all $N \in \mathbb{N}$ admitting at every prime $p$ a coordinate $i_0$ and vector
$x \in \mathbb{N}^d$ with $p \nmid x_{i_0}$ and
$\sum_{i=1}^d c_i x_i^k \equiv N \pmod{p^{2 v_p(k c_{i_0}) + 1}}$, one has
$a_{k, c_{\max}}^d \le \mathrm{Re}(\mathfrak{S}_c(N)) \le A_{k, c_{\max}}$. -/
theorem exists_genWaringSingularSeries_bounds {k cMax : ℕ} (hk : 2 ≤ k) (hcMax : 1 ≤ cMax) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ {d : ℕ} (c : Fin d → ℕ) (N : ℕ), 2 ^ k + 1 ≤ d →
      (∀ i, 1 ≤ c i ∧ c i ≤ cMax) →
      (∀ p : ℕ, p.Prime → ∃ (i₀ : Fin d) (x : Fin d → ℕ), ¬ p ∣ x i₀ ∧
        (∑ i, c i * x i ^ k) ≡ N [MOD p ^ (2 * (k * c i₀).factorization p + 1)]) →
      a ^ d ≤ (genWaringSingularSeries c k N).re ∧ (genWaringSingularSeries c k N).re ≤ A := by
  obtain ⟨A, hA_pos, hA⟩ := exists_genWaringSingularSeries_upper_bound hk hcMax
  obtain ⟨p₀, _, hp₀⟩ := exists_prime_threshold_prod_localFactor_ge_half hk hcMax
  let P₀ : Finset ℕ := (Finset.range p₀).filter Nat.Prime
  let mMax : ℕ → ℕ := fun p ↦ 2 * (k.factorization p + cMax) + 1
  set a : ℝ := (1 / 2 : ℝ) * ∏ p ∈ P₀, (p : ℝ) ^ (-(mMax p : ℝ))
  have ha_pos : 0 < a := mul_pos (by positivity)
    (Finset.prod_pos fun p hp ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Finset.mem_filter.mp hp).2.pos) _)
  refine ⟨a, A, ha_pos, hA_pos, fun {d} c N hd hc hprim ↦
    ⟨?_, (Complex.re_le_norm _).trans (hA c N hd hc)⟩⟩
  have hd_pos : 1 ≤ d := le_trans (Nat.le_add_left 1 (2 ^ k)) hd
  have hk0 : k ≠ 0 := by omega
  have hge := euler_product_re_ge_of_local_ge hk hd hc N p₀
    (fun P hP ↦ hp₀ c N P hd hc hP)
    (fun p ↦ (p : ℝ) ^ (-((mMax p : ℝ) * ((d - 1 : ℕ) : ℝ))))
    (fun p hp _ ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _)
    (fun p hp _ ↦ by
      obtain ⟨i₀, x, hx₀, hsol⟩ := hprim p hp
      have hci_pos : 0 < c i₀ := (hc i₀).1
      have hci_ne : c i₀ ≠ 0 := by omega
      have hxi_ne : x i₀ ≠ 0 := fun h0 ↦ hx₀ (h0 ▸ dvd_zero p)
      have hfac_x : (x i₀ ^ (k - 1)).factorization p = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hx₀,
          smul_zero]
      have hfac_eq : (k * c i₀ * x i₀ ^ (k - 1)).factorization p = (k * c i₀).factorization p := by
        rw [Nat.factorization_mul (mul_ne_zero hk0 hci_ne) (pow_ne_zero _ hxi_ne),
          Finsupp.add_apply, hfac_x, add_zero]
      have hhensel := le_genWaringLocalFactor_re_of_hensel_sol hp hk hd (fun i ↦ (hc i).1) N i₀ x
        hxi_ne (hfac_eq ▸ hsol)
      dsimp only at hhensel; rw [hfac_eq] at hhensel
      refine le_trans ?_ hhensel
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
      have hfac_le : (k * c i₀).factorization p ≤ k.factorization p + cMax := by
        rw [Nat.factorization_mul hk0 hci_ne, Finsupp.add_apply]
        have hle2 : p ^ (c i₀).factorization p ≤ c i₀ := Nat.ordProj_le p hci_ne
        have hge_id : (c i₀).factorization p ≤ p ^ (c i₀).factorization p :=
          le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_left hp.two_le _)
        have hci_max : c i₀ ≤ cMax := (hc i₀).2
        omega
      have hm_le : ((2 * (k * c i₀).factorization p + 1 : ℕ) : ℝ) ≤ (mMax p : ℝ) := by
        exact_mod_cast (by dsimp [mMax]; omega : 2 * (k * c i₀).factorization p + 1 ≤ mMax p)
      have hd_nn : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith)
  refine le_trans ?_ hge
  have h12 : ((1 / 2 : ℝ) ^ d) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) hd_pos).trans_eq (pow_one _)
  have hprod_le : (∏ p ∈ P₀, ((p : ℝ) ^ (-(mMax p : ℝ)))) ^ d ≤
      ∏ p ∈ P₀, (p : ℝ) ^ (-((mMax p : ℝ) * ((d - 1 : ℕ) : ℝ))) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun p hp ↦ by
      have := (Finset.mem_filter.mp hp).2.pos; positivity) fun p hp ↦ ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul hp_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp_prime.one_le) ?_
    have hd_sub : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hm_nn : (0 : ℝ) ≤ mMax p := Nat.cast_nonneg _
    nlinarith
  have ha_pow : a ^ d = (1 / 2 : ℝ) ^ d * (∏ p ∈ P₀, (p : ℝ) ^ (-(mMax p : ℝ))) ^ d := by
    dsimp [a]; rw [mul_pow]
  rw [ha_pow]
  exact mul_le_mul h12 hprod_le (by positivity) (by positivity)

end CircleMethod
