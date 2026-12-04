module

public import PaperLib.NumberTheory.Multiplicative.Pretentious.TopFreqT2

/-!
# Cardinality Bound on the Top-Frequency Large-Values Set `𝒯₃`

This file proves the super-polynomial savings bound on the cardinality of the 1-well-spaced
large-values set `𝒯₃ ⊆ [-X, X]` where at least one geometric prime Dirichlet polynomial
`P_v(t) = ∑_{p ∈ topPset X v} f(p) p^{-1-it}` exceeds `(log X)^{-10}`:
for every `c₀ > 0` and sufficiently large `X`,
`𝒯₃.card ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ))`.

The proof applies the Gallagher Sobolev inequality and mean-value theorem to the `r`-th power
`P_v(t)^r` with `r = ⌈log X / log (topR X v)⌉₊ ≤ (log X)^{1/40} + 1`, using the prime-tuple
multiplicity bound `#{g : Fin r → S_p | ∏ g_i = n} ≤ r!`.
-/

open Filter Topology BigOperators

public section

namespace PaperLib.Pretentious

/-- If a prime `p` divides a finite product of naturals, then `p` divides one of the factors. -/
private lemma prime_dvd_finset_prod' {ι : Type*} {p : ℕ} (hp : p.Prime) {s : Finset ι}
    {g : ι → ℕ} (hdvd : p ∣ ∏ i ∈ s, g i) : ∃ i ∈ s, p ∣ g i := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.prod_empty] at hdvd
      exact absurd (Nat.dvd_one.mp hdvd) hp.ne_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h | h
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · rcases ih h with ⟨i, hi, hidvd⟩
        exact ⟨i, Finset.mem_insert_of_mem hi, hidvd⟩

/-- **Prime-tuple multiplicity bound**: given a finite set `S` of primes and any `n : ℕ`, at most
`r!` tuples `g : Fin r → S` satisfy `∏ i : Fin r, g i = n`. -/
private lemma card_piFinset_prod_eq_le_factorial {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (r : ℕ) :
    ∀ n : ℕ,
      ((Fintype.piFinset (fun _ : Fin r ↦ S)).filter (fun g ↦ ∏ i : Fin r, g i = n)).card ≤
        r.factorial := by
  classical
  induction r with
  | zero =>
      intro n
      have hsub : (Fintype.piFinset (fun _ : Fin 0 ↦ S)).filter (fun g ↦ ∏ i : Fin 0, g i = n) ⊆
          Fintype.piFinset (fun _ : Fin 0 ↦ S) := Finset.filter_subset _ _
      calc _ ≤ (Fintype.piFinset (fun _ : Fin 0 ↦ S)).card := Finset.card_le_card hsub
        _ = 1 := by simp
  | succ r ih =>
      intro n
      set A := (Fintype.piFinset (fun _ : Fin (r + 1) ↦ S)).filter
        (fun g ↦ ∏ i : Fin (r + 1), g i = n)
      by_cases hA : A.Nonempty
      · obtain ⟨g₀, hg₀⟩ := hA
        rcases Finset.mem_filter.mp hg₀ with ⟨hg₀Pi, hg₀prod⟩
        set p₀ := g₀ 0
        have hp₀S : p₀ ∈ S := Fintype.mem_piFinset.mp hg₀Pi 0
        have hp₀_pr : p₀.Prime := hS p₀ hp₀S
        have hp₀_dvd : p₀ ∣ n := by
          rw [← hg₀prod]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ (0 : Fin (r + 1)))
        set B := (Fintype.piFinset (fun _ : Fin r ↦ S)).filter
          (fun h ↦ ∏ i : Fin r, h i = n / p₀)
        have hex : ∀ g ∈ A, ∃ j : Fin (r + 1), g j = p₀ ∧ j.removeNth g ∈ B := by
          intro g hg
          rcases Finset.mem_filter.mp hg with ⟨hgPi, hgprod⟩
          have hp₀_dvd_prod : p₀ ∣ ∏ i : Fin (r + 1), g i := by rwa [hgprod]
          rcases prime_dvd_finset_prod' hp₀_pr hp₀_dvd_prod with ⟨j, _, hp₀_dvd_gj⟩
          have hgj_pr : (g j).Prime := hS (g j) (Fintype.mem_piFinset.mp hgPi j)
          have hgj_eq : g j = p₀ := ((Nat.prime_dvd_prime_iff_eq hp₀_pr hgj_pr).mp hp₀_dvd_gj).symm
          have hhPi : j.removeNth g ∈ Fintype.piFinset (fun _ : Fin r ↦ S) := by
            rw [Fintype.mem_piFinset]
            intro i
            exact Fintype.mem_piFinset.mp hgPi (j.succAbove i)
          have hprod_split : g j * ∏ i : Fin r, j.removeNth g i = ∏ i : Fin (r + 1), g i :=
            (Fin.prod_univ_succAbove g j).symm
          have hhprod : ∏ i : Fin r, j.removeNth g i = n / p₀ := by
            have hmul : p₀ * ∏ i : Fin r, j.removeNth g i = n := by
              rw [← hgj_eq, hprod_split, hgprod]
            rw [← hmul, Nat.mul_div_cancel_left _ hp₀_pr.pos]
          exact ⟨j, hgj_eq, Finset.mem_filter.mpr ⟨hhPi, hhprod⟩⟩
        let φ : (Fin (r + 1) → ℕ) → Fin (r + 1) × (Fin r → ℕ) := fun g ↦
          if hg : g ∈ A then
            let j := Classical.choose (hex g hg)
            (j, j.removeNth g)
          else (0, fun _ ↦ 0)
        have hmaps : Set.MapsTo φ (A : Set (Fin (r + 1) → ℕ))
            (((Finset.univ : Finset (Fin (r + 1))) ×ˢ B : Finset _) : Set _) := by
          intro g hg
          have hg' : g ∈ A := hg
          simp only [φ, hg', ↓reduceDIte, Finset.coe_product, Set.mem_prod, Finset.coe_univ,
            Set.mem_univ, true_and, Finset.mem_coe]
          exact (Classical.choose_spec (hex g hg')).2
        have hinj : Set.InjOn φ (A : Set (Fin (r + 1) → ℕ)) := by
          intro g₁ hg₁ g₂ hg₂ heq
          have hg₁' : g₁ ∈ A := hg₁
          have hg₂' : g₂ ∈ A := hg₂
          simp only [φ, hg₁', hg₂', ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hj_eq, hrem_eq⟩
          set j₁ := Classical.choose (hex g₁ hg₁')
          set j₂ := Classical.choose (hex g₂ hg₂')
          have hj₁_val : g₁ j₁ = p₀ := (Classical.choose_spec (hex g₁ hg₁')).1
          have hj₂_val : g₂ j₂ = p₀ := (Classical.choose_spec (hex g₂ hg₂')).1
          calc g₁ = j₁.insertNth (g₁ j₁) (j₁.removeNth g₁) :=
                (Fin.insertNth_self_removeNth j₁ g₁).symm
            _ = j₁.insertNth p₀ (j₁.removeNth g₁) := by rw [hj₁_val]
            _ = j₂.insertNth p₀ (j₂.removeNth g₂) := by rw [hrem_eq, hj_eq]
            _ = j₂.insertNth (g₂ j₂) (j₂.removeNth g₂) := by rw [hj₂_val]
            _ = g₂ := Fin.insertNth_self_removeNth j₂ g₂
        calc A.card ≤ (Finset.univ ×ˢ B).card := Finset.card_le_card_of_injOn φ hmaps hinj
          _ = (r + 1) * B.card := by
                rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
          _ ≤ (r + 1) * r.factorial := Nat.mul_le_mul_left (r + 1) (ih (n / p₀))
          _ = (r + 1).factorial := rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.card_empty]
        exact Nat.zero_le _

/-- Multinomial expansion of `(∑ p ∈ S, h p) ^ r` over `Fintype.piFinset`. -/
private lemma sum_pow_eq_sum_piFinset {α : Type*} (S : Finset α)
    (h : α → ℂ) (r : ℕ) :
    (∑ p ∈ S, h p) ^ r =
      ∑ g ∈ Fintype.piFinset (fun _ : Fin r ↦ S), ∏ i : Fin r, h (g i) := by
  have h1 : (∑ p ∈ S, h p) ^ r = ∏ _i : Fin r, ∑ p : S, h p.1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.sum_coe_sort S h]
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_bij (fun g _ i ↦ (g i).1) ?_ ?_ ?_ ?_
  · intro g _; rw [Fintype.mem_piFinset]; exact fun i ↦ (g i).2
  · intro g₁ _ g₂ _ heq; funext i; exact Subtype.ext (congrFun heq i)
  · intro g hg
    exact ⟨fun i ↦ ⟨g i, Fintype.mem_piFinset.mp hg i⟩, Finset.mem_univ _, rfl⟩
  · intro g _; rfl

/-- Per-shell cardinality bound on `𝒯₃_v = {t ∈ 𝒯₃ | (log X)^{-10} < ‖P_v(t)‖}` via Gallagher's
Sobolev inequality applied to the `r`-th power `P_v(t)^r`, with `r = ⌈log X / log R_v⌉₊`. -/
private lemma top_T3_card_v_le {X : ℝ} (hX1000 : 1000 ≤ X) (hP4 : 4 ≤ topP X)
    (hlog10 : 10 ≤ Real.log X)
    (hrat_log2 : ((Real.log X) ^ (1 / 40 : ℝ) + 1) / Real.log X ≤ Real.log 2)
    {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {𝒯₃ : Finset ℝ}
    (h𝒯_bd : ∀ t ∈ 𝒯₃, |t| ≤ X)
    (h𝒯_sep : ∀ t₁ ∈ 𝒯₃, ∀ t₂ ∈ 𝒯₃, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|)
    (v : ℕ) :
    ((𝒯₃.filter (fun t ↦
      (Real.log X) ^ (-10 : ℝ) <
        ‖Pretentious.primeDirichletPoly (topPset X v) f t‖)).card : ℝ) ≤
      300 * Real.exp (((Real.log X) ^ (1 / 40 : ℝ) + 1) *
        (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
          20 * Real.log (Real.log X))) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hlog_pos : 0 < Real.log X := by linarith
  have hδ_pos : 0 < topDelta X := by rw [topDelta_def]; positivity
  set 𝒯₃_v := 𝒯₃.filter (fun t ↦
    (Real.log X) ^ (-10 : ℝ) < ‖Pretentious.primeDirichletPoly (topPset X v) f t‖)
  set R := topR X v
  set S_p := topPset X v
  have hP_pos : 0 < topP X := by rw [topP_def]; exact Real.exp_pos _
  have hP_le_R : topP X ≤ R := by
    dsimp only [R]; rw [topR_def]
    exact le_mul_of_one_le_right hP_pos.le (one_le_pow₀ (by linarith))
  have hR_ge4 : 4 ≤ R := hP4.trans hP_le_R
  have hlogR_ge : (Real.log X) ^ (39 / 40 : ℝ) ≤ Real.log R := by
    calc (Real.log X) ^ (39 / 40 : ℝ) = Real.log (topP X) := by rw [topP_def, Real.log_exp]
      _ ≤ Real.log R := Real.log_le_log hP_pos hP_le_R
  have hlogR_pos : 0 < Real.log R := by
    have : 0 < (Real.log X) ^ (39 / 40 : ℝ) := Real.rpow_pos_of_pos hlog_pos _
    linarith
  set r : ℕ := ⌈Real.log X / Real.log R⌉₊
  have hr_pos : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (div_pos hlog_pos hlogR_pos)).ne'
  have hr_le : (r : ℝ) ≤ (Real.log X) ^ (1 / 40 : ℝ) + 1 := by
    have h1 : Real.log X / Real.log R ≤ (Real.log X) ^ (1 / 40 : ℝ) := by
      calc Real.log X / Real.log R
          ≤ Real.log X / (Real.log X) ^ (39 / 40 : ℝ) :=
            div_le_div_of_nonneg_left hlog_pos.le (Real.rpow_pos_of_pos hlog_pos _) hlogR_ge
        _ = (Real.log X) ^ (1 / 40 : ℝ) := by
            rw [show (1 / 40 : ℝ) = 1 - (39 / 40 : ℝ) by norm_num, Real.rpow_sub hlog_pos,
              Real.rpow_one]
    have hceil := Nat.ceil_lt_add_one (div_nonneg hlog_pos.le hlogR_pos.le)
    linarith
  have hX_le_Rr : X ≤ R ^ r := by
    have h1 : Real.log X / Real.log R ≤ (r : ℝ) := Nat.le_ceil _
    have h2 : Real.log X ≤ (r : ℝ) * Real.log R := (div_le_iff₀ hlogR_pos).mp h1
    rw [← Real.log_pow] at h2
    have hexp := Real.exp_le_exp.mpr h2
    rwa [Real.exp_log hX_pos, Real.exp_log (pow_pos (by linarith) _)] at hexp
  have h1d_r_le2 : (1 + topDelta X) ^ r ≤ 2 := by
    have hlog1d : Real.log (1 + topDelta X) ≤ topDelta X := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + topDelta X by linarith)]
    have hlog_pow : Real.log ((1 + topDelta X) ^ r) ≤ Real.log 2 := by
      rw [Real.log_pow]
      calc (r : ℝ) * Real.log (1 + topDelta X) ≤ (r : ℝ) * topDelta X :=
            mul_le_mul_of_nonneg_left hlog1d (Nat.cast_nonneg r)
        _ = (r : ℝ) / Real.log X := by rw [topDelta_def]; ring
        _ ≤ ((Real.log X) ^ (1 / 40 : ℝ) + 1) / Real.log X :=
            div_le_div_of_nonneg_right hr_le hlog_pos.le
        _ ≤ Real.log 2 := hrat_log2
    have hexp := Real.exp_le_exp.mpr hlog_pow
    rwa [Real.exp_log (pow_pos (by linarith) _), Real.exp_log two_pos] at hexp
  set N_r : ℕ := ⌊2 * R ^ r⌋₊
  set Pi_r : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r ↦ S_p)
  set a_r : ℕ → ℂ := fun n ↦
    (∑ g ∈ Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n), ∏ i : Fin r, f (g i)) / (n : ℂ)
  have hS_p_mem : ∀ {p : ℕ}, p ∈ S_p → p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1 + topDelta X) * R := by
    intro p hp
    have hp' := Pretentious.mem_primesInRange.mp
      (by rwa [← topPset_def] : p ∈ Pretentious.primesInRange
        (topR X v) (min ((1 + topDelta X) * topR X v) (topQ X)))
    exact ⟨hp'.1, hp'.2.1, hp'.2.2.trans (min_le_left _ _)⟩
  have hprod_bounds : ∀ g ∈ Pi_r,
      R ^ r < ((∏ i : Fin r, g i : ℕ) : ℝ) ∧ ((∏ i : Fin r, g i : ℕ) : ℝ) ≤ 2 * R ^ r := by
    intro g hg
    have hg_mem : ∀ i : Fin r, R < (g i : ℝ) ∧ (g i : ℝ) ≤ (1 + topDelta X) * R := fun i ↦ by
      have hm := hS_p_mem (Fintype.mem_piFinset.mp hg i)
      exact ⟨hm.2.1, hm.2.2⟩
    rw [Nat.cast_prod]
    constructor
    · set i₀ : Fin r := ⟨0, hr_pos⟩
      have hsplit_R : R ^ r = R * ∏ _i ∈ Finset.univ.erase i₀, R := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, ← pow_succ']
        congr 1; omega
      have hsplit_g : ∏ i : Fin r, (g i : ℝ) = (g i₀ : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g i : ℝ) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ (g i : ℝ)) (Finset.mem_univ i₀)).symm
      rw [hsplit_R, hsplit_g]
      have hrest : ∏ _i ∈ Finset.univ.erase i₀, R ≤ ∏ i ∈ Finset.univ.erase i₀, (g i : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i _ ↦ (hg_mem i).1.le)
      have hrest_pos : 0 < ∏ _i ∈ Finset.univ.erase i₀, R :=
        Finset.prod_pos fun _ _ ↦ by linarith
      calc R * ∏ _i ∈ Finset.univ.erase i₀, R
          < (g i₀ : ℝ) * ∏ _i ∈ Finset.univ.erase i₀, R :=
            mul_lt_mul_of_pos_right (hg_mem i₀).1 hrest_pos
        _ ≤ (g i₀ : ℝ) * ∏ i ∈ Finset.univ.erase i₀, (g i : ℝ) :=
            mul_le_mul_of_nonneg_left hrest (by linarith [(hg_mem i₀).1])
    · calc ∏ i : Fin r, (g i : ℝ) ≤ ∏ _i : Fin r, ((1 + topDelta X) * R) :=
            Finset.prod_le_prod₀ (fun i _ ↦ by linarith [(hg_mem i).1]) (fun i _ ↦ (hg_mem i).2)
        _ = ((1 + topDelta X) * R) ^ r := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (1 + topDelta X) ^ r * R ^ r := mul_pow _ _ _
        _ ≤ 2 * R ^ r := mul_le_mul_of_nonneg_right h1d_r_le2 (by positivity)
  have hpow_eq : ∀ t : ℝ,
      Pretentious.primeDirichletPoly S_p f t ^ r =
        LargeSieve.dirichletPoly (Finset.Icc 1 N_r) a_r t := by
    intro t
    rw [Pretentious.primeDirichletPoly_def,
      LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
    have h1 : (∑ p ∈ S_p, f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) ^ r =
        ∑ g ∈ Pi_r, ∏ i : Fin r, (f (g i) * (g i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) :=
      sum_pow_eq_sum_piFinset S_p (fun p ↦ f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) r
    rw [h1]
    have h2 : ∑ g ∈ Pi_r, ∏ i : Fin r, (f (g i) * (g i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        ∑ g ∈ Pi_r, (∏ i : Fin r, f (g i)) *
          (((∏ i : Fin r, g i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) /
            ((∏ i : Fin r, g i : ℕ) : ℂ)) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      have hterm : ∀ i : Fin r,
          (g i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
            (g i : ℂ) ^ (-Complex.I * (t : ℂ)) / (g i : ℂ) := fun i ↦ by
        have hpos : (g i : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (hS_p_mem (Fintype.mem_piFinset.mp hg i)).1.ne_zero
        rw [sub_eq_add_neg, Complex.cpow_add _ _ hpos, Complex.cpow_neg_one, neg_mul,
          div_eq_mul_inv, mul_comm]
      rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_div_distrib, Nat.cast_prod]
      congr 1
      have hcpow_prod : ∀ (s : Finset (Fin r)),
          ∏ i ∈ s, ((g i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) =
            ((∏ i ∈ s, (g i : ℝ) : ℝ) : ℂ) ^ (-Complex.I * (t : ℂ)) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih,
              ← Complex.ofReal_natCast (g a),
              ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _)
                (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _),
              Complex.ofReal_mul]
      rw [hcpow_prod Finset.univ, Complex.ofReal_prod]
      congr 1
    rw [h2]
    have hmap : ∀ g ∈ Pi_r, (∏ i : Fin r, g i) ∈ Finset.Icc 1 N_r := fun g hg ↦ by
      have hbd := hprod_bounds g hg
      have hpos : 1 ≤ ∏ i : Fin r, g i := by
        have hgt : (0 : ℝ) < ((∏ i : Fin r, g i : ℕ) : ℝ) := (pow_pos (by linarith) r).trans hbd.1
        have : 0 < ∏ i : Fin r, g i := by exact_mod_cast hgt
        omega
      exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_floor_iff (by positivity)).mpr hbd.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [a_r]
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [(Finset.mem_filter.mp hg).2]; ring
  have ha_l2 : ∑ n ∈ Finset.Icc 1 N_r, ‖a_r n‖ ^ 2 ≤ ((r.factorial : ℝ) * 2 ^ r) / R ^ r := by
    have hS_pr : ∀ p ∈ S_p, p.Prime := fun p hp ↦ (hS_p_mem hp).1
    have ha_norm : ∀ n ∈ Finset.Icc 1 N_r,
        ‖a_r n‖ ≤ (r.factorial : ℝ) / R ^ r ∧
        ‖a_r n‖ ≤ ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) / R ^ r := by
      intro n _
      by_cases hemp : Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n) = ∅
      · dsimp only [a_r]; rw [hemp, Finset.sum_empty, zero_div, norm_zero]
        exact ⟨by positivity, by positivity⟩
      · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        rcases Finset.mem_filter.mp hg₀ with ⟨hg₀Pi, hg₀prod⟩
        have hn_gt : R ^ r < (n : ℝ) := by rw [← hg₀prod]; exact (hprod_bounds g₀ hg₀Pi).1
        have hsum_le : ‖∑ g ∈ Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n), ∏ i : Fin r, f (g i)‖ ≤
            ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          calc ∑ g ∈ Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n), ‖∏ i : Fin r, f (g i)‖
              ≤ ∑ _g ∈ Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n), (1 : ℝ) :=
                Finset.sum_le_sum fun g _ ↦ by
                  rw [norm_prod]
                  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hf (g i))
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_le : ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) ≤
            (r.factorial : ℝ) := by
          exact_mod_cast card_piFinset_prod_eq_le_factorial hS_pr r n
        have hdiv1 : ‖(∑ g ∈ Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n), ∏ i : Fin r, f (g i)) /
            (n : ℂ)‖ ≤ ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) / R ^ r := by
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div₀ (Nat.cast_nonneg _) hsum_le (pow_pos (by linarith) _) hn_gt.le
        exact ⟨hdiv1.trans (div_le_div_of_nonneg_right hcard_le (pow_nonneg (by linarith) _)),
          hdiv1⟩
    have hcard_Sp : (S_p.card : ℝ) ≤ 2 * R := by
      have hsub : S_p ⊆ Finset.Ioc ⌊R⌋₊ ⌊(1 + topDelta X) * R⌋₊ := fun p hp ↦ by
        rcases hS_p_mem hp with ⟨_, hgt, hle⟩
        exact Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hgt,
          (Nat.le_floor_iff (by positivity)).mpr hle⟩
      have h1 : (S_p.card : ℝ) ≤ ((⌊(1 + topDelta X) * R⌋₊ - ⌊R⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
      have hfl_hi : (⌊(1 + topDelta X) * R⌋₊ : ℝ) ≤ (1 + topDelta X) * R :=
        Nat.floor_le (by positivity)
      have hfl_lo : R - 1 ≤ (⌊R⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one R]
      have hδ_le1 : topDelta X ≤ 1 / 10 := by
        rw [topDelta_def, div_le_div_iff₀ hlog_pos (by norm_num)]; linarith
      refine h1.trans ?_
      by_cases hle : ⌊R⌋₊ ≤ ⌊(1 + topDelta X) * R⌋₊
      · rw [Nat.cast_sub hle]; nlinarith
      · have : ⌊(1 + topDelta X) * R⌋₊ - ⌊R⌋₊ = 0 := by omega
        rw [this, Nat.cast_zero]; positivity
    have hcard_Pi : (Pi_r.card : ℝ) ≤ (2 * R) ^ r := by
      dsimp only [Pi_r]; rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_Sp r
    have hsum_fib : ∑ n ∈ Finset.Icc 1 N_r,
        ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) = (Pi_r.card : ℝ) := by
      have hmap : ∀ g ∈ Pi_r, (∏ i : Fin r, g i) ∈ Finset.Icc 1 N_r := fun g hg ↦ by
        have hbd := hprod_bounds g hg
        have hpos : 1 ≤ ∏ i : Fin r, g i := by
          have hgt : (0 : ℝ) < ((∏ i : Fin r, g i : ℕ) : ℝ) := (pow_pos (by linarith) r).trans hbd.1
          have : 0 < ∏ i : Fin r, g i := by exact_mod_cast hgt
          omega
        exact Finset.mem_Icc.mpr ⟨hpos, (Nat.le_floor_iff (by positivity)).mpr hbd.2⟩
      have hnat : ∑ n ∈ Finset.Icc 1 N_r,
          (Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card = Pi_r.card := by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.sum_fiberwise_of_maps_to hmap (fun _ ↦ (1 : ℕ))
      exact_mod_cast hnat
    calc ∑ n ∈ Finset.Icc 1 N_r, ‖a_r n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N_r,
            ((r.factorial : ℝ) / R ^ r) *
              (((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) / R ^ r) :=
          Finset.sum_le_sum fun n hn ↦ by
            rw [sq]
            exact mul_le_mul (ha_norm n hn).1 (ha_norm n hn).2 (norm_nonneg _) (by positivity)
      _ = ((r.factorial : ℝ) / (R ^ r * R ^ r)) *
            ∑ n ∈ Finset.Icc 1 N_r, ((Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n)).card : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
      _ = ((r.factorial : ℝ) / (R ^ r * R ^ r)) * (Pi_r.card : ℝ) := by rw [hsum_fib]
      _ ≤ ((r.factorial : ℝ) / (R ^ r * R ^ r)) * (2 * R) ^ r := by gcongr
      _ = ((r.factorial : ℝ) * 2 ^ r) / R ^ r := by
          rw [mul_pow]; field_simp [(pow_pos (by linarith : 0 < R) r).ne']
  have hwin_l2 : ∑ n ∈ Finset.Icc 1 N_r,
      ‖LargeSieve.gallagherWindowCoeff (Real.log (R ^ r)) a_r n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N_r, ‖a_r n‖ ^ 2 := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [LargeSieve.norm_gallagherWindowCoeff_sq (Real.log (R ^ r)) a_r (Finset.mem_Icc.mp hn).1]
    by_cases hemp : Pi_r.filter (fun g ↦ ∏ i : Fin r, g i = n) = ∅
    · dsimp only [a_r]; rw [hemp, Finset.sum_empty, zero_div, norm_zero]; simp
    · obtain ⟨g₀, hg₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rcases Finset.mem_filter.mp hg₀ with ⟨hg₀Pi, hg₀prod⟩
      have hbd := hprod_bounds g₀ hg₀Pi
      rw [hg₀prod] at hbd
      have hRr_pos : 0 < R ^ r := pow_pos (by linarith) r
      have hn_posR : (0 : ℝ) < (n : ℝ) := hRr_pos.trans hbd.1
      have hlog_ge : 0 ≤ Real.log (n : ℝ) - Real.log (R ^ r) :=
        sub_nonneg.mpr (Real.log_le_log hRr_pos hbd.1.le)
      have hlog_le : Real.log (n : ℝ) - Real.log (R ^ r) ≤ 1 := by
        rw [← Real.log_div hn_posR.ne' hRr_pos.ne']
        have h2 : (n : ℝ) / R ^ r ≤ 2 := (div_le_iff₀ hRr_pos).mpr hbd.2
        exact (Real.log_le_log (div_pos hn_posR hRr_pos) h2).trans
          (by linarith [Real.log_two_lt_d9])
      have hsq : (Real.log (n : ℝ) - Real.log (R ^ r)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖a_r n‖]
  have hsob := LargeSieve.sum_dirichletPoly_norm_sq_sobolev_le 𝒯₃_v id (δ := 1)
    (A := -X - 1) (B := X + 1) (lam := 1) one_pos (by linarith) one_pos
    (fun t ht ↦ by
      have hbd := abs_le.mp (h𝒯_bd t (Finset.mem_filter.mp ht).1)
      simp only [id_eq]; exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩)
    (fun t₁ ht₁ t₂ ht₂ hne ↦ h𝒯_sep t₁ (Finset.mem_filter.mp ht₁).1 t₂
      (Finset.mem_filter.mp ht₂).1 hne) (Finset.Icc 1 N_r) a_r (Real.log (R ^ r))
  have hmv1 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N_r a_r
    (A := -X - 1) (B := X + 1) (by linarith)
  have hmv2 := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N_r
    (LargeSieve.gallagherWindowCoeff (Real.log (R ^ r)) a_r)
    (A := -X - 1) (B := X + 1) (by linarith)
  have hlen : ((X + 1) - (-X - 1)) + (N_r : ℝ) ≤ 6 * R ^ r := by
    have hN : (N_r : ℝ) ≤ 2 * R ^ r := Nat.floor_le (by positivity)
    linarith
  have hsum_upper : ∑ t ∈ 𝒯₃_v, ‖Pretentious.primeDirichletPoly S_p f t ^ r‖ ^ 2 ≤
      300 * (r.factorial : ℝ) * 2 ^ r := by
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [hpow_eq t]]
    simp only [id_eq] at hsob
    norm_num at hsob
    have h1 : (∫ t in (-X - 1)..(X + 1),
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 N_r) a_r t‖ ^ 2) ≤
        96 * (r.factorial : ℝ) * 2 ^ r := by
      refine hmv1.trans ?_
      calc 16 * ((X + 1 - (-X - 1)) + (N_r : ℝ)) * ∑ n ∈ Finset.Icc 1 N_r, ‖a_r n‖ ^ 2
          ≤ 16 * (6 * R ^ r) * (((r.factorial : ℝ) * 2 ^ r) / R ^ r) := by gcongr
        _ = 96 * (r.factorial : ℝ) * 2 ^ r := by
            field_simp [(pow_pos (by linarith : 0 < R) r).ne']; ring
    have h2 : (∫ t in (-X - 1)..(X + 1),
        ‖LargeSieve.dirichletPoly (Finset.Icc 1 N_r)
          (LargeSieve.gallagherWindowCoeff (Real.log (R ^ r)) a_r) t‖ ^ 2) ≤
        96 * (r.factorial : ℝ) * 2 ^ r := by
      refine hmv2.trans ?_
      calc 16 * ((X + 1 - (-X - 1)) + (N_r : ℝ)) *
            ∑ n ∈ Finset.Icc 1 N_r,
              ‖LargeSieve.gallagherWindowCoeff (Real.log (R ^ r)) a_r n‖ ^ 2
          ≤ 16 * (6 * R ^ r) * (((r.factorial : ℝ) * 2 ^ r) / R ^ r) := by
            gcongr; exact hwin_l2.trans ha_l2
        _ = 96 * (r.factorial : ℝ) * 2 ^ r := by
            field_simp [(pow_pos (by linarith : 0 < R) r).ne']; ring
    rw [Real.log_pow] at h2
    have hnn : 0 ≤ (r.factorial : ℝ) * 2 ^ r := by positivity
    linarith
  have hsum_lower : (𝒯₃_v.card : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ (2 * r) ≤
      ∑ t ∈ 𝒯₃_v, ‖Pretentious.primeDirichletPoly S_p f t ^ r‖ ^ 2 := by
    have hpt : ∀ t ∈ 𝒯₃_v, ((Real.log X) ^ (-10 : ℝ)) ^ (2 * r) ≤
        ‖Pretentious.primeDirichletPoly S_p f t ^ r‖ ^ 2 := fun t ht ↦ by
      rw [norm_pow, ← pow_mul, mul_comm r 2]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hlog_pos.le _) (Finset.mem_filter.mp ht).2.le _
    exact (by rw [Finset.sum_const, nsmul_eq_mul] :
      (𝒯₃_v.card : ℝ) * ((Real.log X) ^ (-10 : ℝ)) ^ (2 * r) =
        ∑ _t ∈ 𝒯₃_v, ((Real.log X) ^ (-10 : ℝ)) ^ (2 * r)).trans_le (Finset.sum_le_sum hpt)
  have hinv_pow : (((Real.log X) ^ (-10 : ℝ)) ^ (2 * r))⁻¹ = (Real.log X) ^ (20 * r) := by
    rw [← Real.rpow_natCast ((Real.log X) ^ (-10 : ℝ)) (2 * r), ← Real.rpow_mul hlog_pos.le,
      ← Real.rpow_neg hlog_pos.le, ← Real.rpow_natCast (Real.log X) (20 * r)]
    congr 1; push_cast; ring
  have hcard_v : (𝒯₃_v.card : ℝ) ≤
      300 * (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r) := by
    have hpos_den : 0 < ((Real.log X) ^ (-10 : ℝ)) ^ (2 * r) :=
      pow_pos (Real.rpow_pos_of_pos hlog_pos _) _
    have hdiv := (le_div_iff₀ hpos_den).mpr (hsum_lower.trans hsum_upper)
    rwa [div_eq_mul_inv, hinv_pow] at hdiv
  have hfac_le : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hlog_prod : Real.log ((r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r)) ≤
      ((Real.log X) ^ (1 / 40 : ℝ) + 1) *
        (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
          20 * Real.log (Real.log X)) := by
    have h1 : (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r) ≤
        (2 * ((Real.log X) ^ (1 / 40 : ℝ) + 1) * (Real.log X) ^ 20) ^ r := by
      rw [mul_pow, mul_pow, ← pow_mul]
      calc (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r)
          ≤ (r : ℝ) ^ r * 2 ^ r * (Real.log X) ^ (20 * r) := by gcongr
        _ = 2 ^ r * (r : ℝ) ^ r * (Real.log X) ^ (20 * r) := by ring
        _ ≤ 2 ^ r * ((Real.log X) ^ (1 / 40 : ℝ) + 1) ^ r * (Real.log X) ^ (20 * r) := by gcongr
    have hpos_lhs : 0 < (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r) := by
      have : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
      positivity
    have hlog_base : Real.log (2 * ((Real.log X) ^ (1 / 40 : ℝ) + 1) * (Real.log X) ^ 20) =
        Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) + 20 * Real.log (Real.log X) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul two_ne_zero (by positivity), Real.log_pow]
      push_cast; ring
    have hlog_nn : 0 ≤ Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
        20 * Real.log (Real.log X) := by
      have h1' : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      have h2' : 0 ≤ Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Real.rpow_nonneg hlog_pos.le (1 / 40 : ℝ)])
      have h3' : 0 ≤ Real.log (Real.log X) := Real.log_nonneg (by linarith)
      linarith
    calc Real.log ((r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r))
        ≤ Real.log ((2 * ((Real.log X) ^ (1 / 40 : ℝ) + 1) * (Real.log X) ^ 20) ^ r) :=
          Real.log_le_log hpos_lhs h1
      _ = (r : ℝ) * Real.log (2 * ((Real.log X) ^ (1 / 40 : ℝ) + 1) * (Real.log X) ^ 20) :=
          Real.log_pow _ _
      _ = (r : ℝ) * (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
            20 * Real.log (Real.log X)) := by rw [hlog_base]
      _ ≤ ((Real.log X) ^ (1 / 40 : ℝ) + 1) *
            (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
              20 * Real.log (Real.log X)) :=
          mul_le_mul_of_nonneg_right hr_le hlog_nn
  refine hcard_v.trans ?_
  have hpos_prod : 0 < (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r) := by
    have : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
    positivity
  calc 300 * (r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r)
      = 300 * ((r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r)) := by ring
    _ = 300 * Real.exp (Real.log ((r.factorial : ℝ) * 2 ^ r * (Real.log X) ^ (20 * r))) := by
        rw [Real.exp_log hpos_prod]
    _ ≤ 300 * Real.exp (((Real.log X) ^ (1 / 40 : ℝ) + 1) *
          (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
            20 * Real.log (Real.log X))) := by gcongr

/-- **Cardinality bound on the large-values set `𝒯₃`**: for every `c₀ > 0`, there exists `X₀ ≥ 10`
such that for all `X ≥ X₀`, every 1-bounded `f : ℕ → ℂ`, and every 1-well-spaced `𝒯₃ ⊆ [-X, X]`
on which each `t ∈ 𝒯₃` has some `v < topV X` with `‖P_v(t)‖ > (log X)^{-10}`, we have
`𝒯₃.card ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ))`. -/
theorem exists_card_top_T3_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ X₀ : ℝ, 10 ≤ X₀ ∧
      ∀ {X : ℝ}, X₀ ≤ X →
        ∀ {f : ℕ → ℂ}, (∀ n, ‖f n‖ ≤ 1) →
          ∀ {𝒯₃ : Finset ℝ},
            (∀ t ∈ 𝒯₃, |t| ≤ X) →
            (∀ t₁ ∈ 𝒯₃, ∀ t₂ ∈ 𝒯₃, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
            (∀ t ∈ 𝒯₃, ∃ v < topV X,
              (Real.log X) ^ (-10 : ℝ) < ‖Pretentious.primeDirichletPoly (topPset X v) f t‖) →
            (𝒯₃.card : ℝ) ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) := by
  have hev : ∀ᶠ X : ℝ in atTop,
      1000 ≤ X ∧ 4 ≤ topP X ∧ topP X < topQ X ∧
      (topV X : ℝ) ≤ 2 * (Real.log X) ^ 2 ∧
      10 ≤ Real.log X ∧
      ((Real.log X) ^ (1 / 40 : ℝ) + 1) / Real.log X ≤ Real.log 2 ∧
      Real.log (2 * (Real.log X) ^ 2) + Real.log 300 +
        ((Real.log X) ^ (1 / 40 : ℝ) + 1) *
          (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) +
            20 * Real.log (Real.log X)) ≤
        (c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ) := by
    have hlog_top : Tendsto (fun X : ℝ ↦ Real.log X) atTop atTop := Real.tendsto_log_atTop
    have h1 : Tendsto (fun u : ℝ ↦ (u ^ (1 / 40 : ℝ) + 1) / u) atTop (nhds 0) := by
      have ha : Tendsto (fun u : ℝ ↦ u ^ (-(39 / 40 : ℝ))) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop (by norm_num)
      have hb : Tendsto (fun u : ℝ ↦ 1 / u) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hab : Tendsto (fun u : ℝ ↦ u ^ (-(39 / 40 : ℝ)) + 1 / u) atTop (nhds 0) := by
        simpa only [add_zero] using ha.add hb
      refine hab.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [add_div, show -(39 / 40 : ℝ) = (1 / 40 : ℝ) - 1 by norm_num, Real.rpow_sub hu,
        Real.rpow_one]
    have h2 : Tendsto (fun u : ℝ ↦ Real.log u / u ^ (1 / 40 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 40 by norm_num)).tendsto_div_nhds_zero
    have h3 : Tendsto (fun u : ℝ ↦ u ^ (1 / 40 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    filter_upwards [topP_le_topQ_eventually, eventually_ge_atTop (1000 : ℝ),
      hlog_top.eventually_ge_atTop (10 : ℝ),
      (h1.comp hlog_top).eventually (Iio_mem_nhds (Real.log_pos one_lt_two)),
      (h2.comp hlog_top).eventually (Iio_mem_nhds (show (0 : ℝ) < c₀ / 200 by positivity)),
      (h3.comp hlog_top).eventually_ge_atTop (max 2 (200 / c₀))] with
        X htop hX1000 hlog10 hrat hlog_o hu40
    rcases htop with ⟨_, hP4, hPQ, hV, _⟩
    set u := Real.log X
    have hu_pos : 0 < u := by linarith
    have hu40_ge2 : 2 ≤ u ^ (1 / 40 : ℝ) := (le_max_left _ _).trans hu40
    have hu40_pos : 0 < u ^ (1 / 40 : ℝ) := by linarith
    have hlog_u_le : Real.log u ≤ (c₀ / 200) * u ^ (1 / 40 : ℝ) := by
      dsimp only [Function.comp_apply] at hlog_o
      exact (div_le_iff₀ hu40_pos).mp hlog_o.le
    have hlog_u_ge1 : 1 ≤ Real.log u := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log u := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have htermA : Real.log (2 * u ^ 2) + Real.log 300 ≤ 10 * Real.log u := by
      have h1' : Real.log (2 * u ^ 2) = Real.log 2 + 2 * Real.log u := by
        rw [Real.log_mul two_ne_zero (pow_ne_zero 2 hu_pos.ne'), Real.log_pow]; push_cast; ring
      have h300 : Real.log 300 ≤ 6 := by
        calc Real.log 300 ≤ Real.log (Real.exp 6) := by
              refine Real.log_le_log (by norm_num) ?_
              calc (300 : ℝ) ≤ (2.7 : ℝ) ^ 6 := by norm_num
                _ ≤ (Real.exp 1) ^ 6 :=
                    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
                _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
          _ = 6 := Real.log_exp 6
      linarith [Real.log_two_lt_d9]
    have htermB : Real.log 2 + Real.log (u ^ (1 / 40 : ℝ) + 1) + 20 * Real.log u ≤
        23 * Real.log u := by
      have h1' : u ^ (1 / 40 : ℝ) + 1 ≤ u := by
        have hpow : u ^ (1 / 40 : ℝ) ≤ u ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have hsqrt : u ^ (1 / 2 : ℝ) ≤ u / 2 := by
          have : (u ^ (1 / 2 : ℝ)) ^ 2 ≤ (u / 2) ^ 2 := by
            rw [← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]
            norm_num; nlinarith
          nlinarith [Real.rpow_nonneg hu_pos.le (1 / 2 : ℝ)]
        linarith
      have h2' : Real.log (u ^ (1 / 40 : ℝ) + 1) ≤ Real.log u :=
        Real.log_le_log (by positivity) h1'
      linarith [Real.log_two_lt_d9]
    have htermC : (u ^ (1 / 40 : ℝ) + 1) ≤ 2 * u ^ (1 / 40 : ℝ) := by linarith
    have hrat' : (u ^ (1 / 40 : ℝ) + 1) / u ≤ Real.log 2 := by
      dsimp only [Function.comp_apply] at hrat; exact hrat.le
    refine ⟨hX1000, hP4, hPQ, hV, hlog10, hrat', ?_⟩
    have hB_nn : 0 ≤ Real.log 2 + Real.log (u ^ (1 / 40 : ℝ) + 1) + 20 * Real.log u := by
      have hb1 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
      have hb2 : 0 ≤ Real.log (u ^ (1 / 40 : ℝ) + 1) :=
        Real.log_nonneg (by linarith [Real.rpow_nonneg hu_pos.le (1 / 40 : ℝ)])
      linarith
    calc Real.log (2 * u ^ 2) + Real.log 300 +
          (u ^ (1 / 40 : ℝ) + 1) * (Real.log 2 + Real.log (u ^ (1 / 40 : ℝ) + 1) + 20 * Real.log u)
        ≤ 10 * Real.log u + (2 * u ^ (1 / 40 : ℝ)) * (23 * Real.log u) := by
          exact add_le_add htermA (mul_le_mul htermC htermB hB_nn (by positivity))
      _ ≤ 10 * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) +
            46 * u ^ (1 / 40 : ℝ) * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) := by
          have h10 : 10 * Real.log u ≤ 10 * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) := by gcongr
          have h46 : 2 * u ^ (1 / 40 : ℝ) * (23 * Real.log u) ≤
              46 * u ^ (1 / 40 : ℝ) * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hlog_u_le
              (show 0 ≤ 46 * u ^ (1 / 40 : ℝ) by positivity)
            linarith
          linarith
      _ ≤ (c₀ / 4) * (u ^ (1 / 40 : ℝ) * u ^ (1 / 40 : ℝ)) +
            (c₀ / 4) * (u ^ (1 / 40 : ℝ) * u ^ (1 / 40 : ℝ)) := by
          have ha : 10 * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) ≤
              (c₀ / 4) * (u ^ (1 / 40 : ℝ) * u ^ (1 / 40 : ℝ)) := by nlinarith
          have hb : 46 * u ^ (1 / 40 : ℝ) * ((c₀ / 200) * u ^ (1 / 40 : ℝ)) ≤
              (c₀ / 4) * (u ^ (1 / 40 : ℝ) * u ^ (1 / 40 : ℝ)) := by
            have : 0 ≤ u ^ (1 / 40 : ℝ) * u ^ (1 / 40 : ℝ) := by positivity
            nlinarith
          linarith
      _ = (c₀ / 2) * u ^ (1 / 20 : ℝ) := by
          rw [← Real.rpow_add hu_pos]; norm_num; ring
  rcases eventually_atTop.mp hev with ⟨X₀', hX₀'⟩
  refine ⟨max X₀' 10, le_max_right _ _,
    fun {X} hX {f} hf {𝒯₃} h𝒯_bd h𝒯_sep hlarge ↦ ?_⟩
  rcases hX₀' X ((le_max_left X₀' 10).trans hX) with
    ⟨hX1000, hP4, hPQ, hV_le, hlog10, hrat_log2, hexp_bd⟩
  classical
  have hlog_pos : 0 < Real.log X := by linarith
  set 𝒯₃_v : ℕ → Finset ℝ := fun v ↦
    𝒯₃.filter (fun t ↦
      (Real.log X) ^ (-10 : ℝ) < ‖Pretentious.primeDirichletPoly (topPset X v) f t‖)
  have hcover : 𝒯₃ ⊆ (Finset.range (topV X)).biUnion 𝒯₃_v := fun t ht ↦ by
    obtain ⟨v, hv, hgt⟩ := hlarge t ht
    exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr hv, Finset.mem_filter.mpr ⟨ht, hgt⟩⟩
  have hcard_union : (𝒯₃.card : ℝ) ≤ ∑ v ∈ Finset.range (topV X), ((𝒯₃_v v).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  set E_exp : ℝ := ((Real.log X) ^ (1 / 40 : ℝ) + 1) *
    (Real.log 2 + Real.log ((Real.log X) ^ (1 / 40 : ℝ) + 1) + 20 * Real.log (Real.log X))
  calc (𝒯₃.card : ℝ)
      ≤ ∑ v ∈ Finset.range (topV X), ((𝒯₃_v v).card : ℝ) := hcard_union
    _ ≤ ∑ _v ∈ Finset.range (topV X), (300 * Real.exp E_exp) :=
        Finset.sum_le_sum fun v _ ↦ top_T3_card_v_le hX1000 hP4 hlog10 hrat_log2 hf h𝒯_bd h𝒯_sep v
    _ = (topV X : ℝ) * (300 * Real.exp E_exp) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * (Real.log X) ^ 2) * (300 * Real.exp E_exp) := by gcongr
    _ = Real.exp (Real.log (2 * (Real.log X) ^ 2) + Real.log 300 + E_exp) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
        ring
    _ ≤ Real.exp ((c₀ / 2) * (Real.log X) ^ (1 / 20 : ℝ)) := Real.exp_le_exp.mpr hexp_bd

end PaperLib.Pretentious
