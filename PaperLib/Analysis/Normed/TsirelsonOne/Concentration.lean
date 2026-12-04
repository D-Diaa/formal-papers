module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Elementary McDiarmid Concentration on Finite Product Spaces

This module proves Hoeffding's lemma on finite uniform spaces (`Fin m`) and McDiarmid's bounded-
differences concentration inequality (`mcdiarmid_fin_pi`) on finite product spaces `A → Fin m`,
used in the random-partition proof of the Bourgain–Casazza–Lindenstrauss–Tzafriri (1985)
lattice-maximum estimate on Tsirelson space `T`.
-/

public section

noncomputable section

open scoped BigOperators

namespace PaperLib.TsirelsonOne

/-- **Hoeffding's Lemma** for a centered real function on `Fin m` with values in `[a, b]`:
for all `t ≥ 0`,
`(m : ℝ)⁻¹ * ∑ r : Fin m, exp (t * X r) ≤ exp (t ^ 2 * (b - a) ^ 2 / 8)`. -/
private lemma hoeffding_fin_exp_le {m : ℕ} (hm : 1 ≤ m) (X : Fin m → ℝ)
    (hmean : ∑ r : Fin m, X r = 0) {a b : ℝ} (hbd : ∀ r, a ≤ X r ∧ X r ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * X r) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have ha0 : a ≤ 0 := by
    by_contra h; push Not at h
    have hpos : 0 < ∑ r : Fin m, X r := Finset.sum_pos (fun r _ ↦ lt_of_lt_of_le h (hbd r).1)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  have hb0 : 0 ≤ b := by
    by_contra h; push Not at h
    have hneg : ∑ r : Fin m, X r < 0 := Finset.sum_neg (fun r _ ↦ lt_of_le_of_lt (hbd r).2 h)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    linarith
  by_cases hab : b = a
  · have hX0 : ∀ r, X r = 0 := fun r ↦ by linarith [(hbd r).1, (hbd r).2]
    simp [hX0, hab, inv_mul_cancel₀ hmpos.ne']
  · have hba : 0 < b - a := lt_of_le_of_ne (by linarith) (sub_ne_zero.2 hab).symm
    have hconv (r : Fin m) : Real.exp (t * X r) ≤
        ((b - X r) / (b - a)) * Real.exp (t * a) +
        ((X r - a) / (b - a)) * Real.exp (t * b) := by
      have h1 : 0 ≤ (b - X r) / (b - a) := div_nonneg (sub_nonneg.2 (hbd r).2) hba.le
      have h2 : 0 ≤ (X r - a) / (b - a) := div_nonneg (sub_nonneg.2 (hbd r).1) hba.le
      have hsum : (b - X r) / (b - a) + (X r - a) / (b - a) = 1 := by
        field_simp [hba.ne']; ring
      have hcomb : ((b - X r) / (b - a)) * (t * a) +
          ((X r - a) / (b - a)) * (t * b) = t * X r := by
        field_simp [hba.ne']; ring
      have hce := convexOn_exp.2 (Set.mem_univ (t * a)) (Set.mem_univ (t * b)) h1 h2 hsum
      simpa only [smul_eq_mul, hcomb] using hce
    set p : ℝ := -a / (b - a)
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hba.le
    have hp1 : p ≤ 1 := (div_le_one hba).2 (by linarith)
    set u : ℝ := t * (b - a)
    have hu0 : 0 ≤ u := mul_nonneg ht hba.le
    have havg : ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * X r) ≤
        Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
      have hsum_le : ∑ r : Fin m, Real.exp (t * X r) ≤
          (m : ℝ) * ((b / (b - a)) * Real.exp (t * a) +
            (-a / (b - a)) * Real.exp (t * b)) := by
        calc ∑ r : Fin m, Real.exp (t * X r)
            ≤ ∑ r : Fin m, (((b - X r) / (b - a)) * Real.exp (t * a) +
                ((X r - a) / (b - a)) * Real.exp (t * b)) :=
              Finset.sum_le_sum fun r _ ↦ hconv r
          _ = ((∑ r : Fin m, (b - X r)) / (b - a)) * Real.exp (t * a) +
              ((∑ r : Fin m, (X r - a)) / (b - a)) * Real.exp (t * b) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
              simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          _ = (m : ℝ) * ((b / (b - a)) * Real.exp (t * a) +
                (-a / (b - a)) * Real.exp (t * b)) := by
              have h1 : ∑ r : Fin m, (b - X r) = (m : ℝ) * b := by
                rw [Finset.sum_sub_distrib, hmean]; simp
              have h2 : ∑ r : Fin m, (X r - a) = (m : ℝ) * (-a) := by
                rw [Finset.sum_sub_distrib, hmean]; simp
              rw [h1, h2]; ring
      have hfactor : (b / (b - a)) * Real.exp (t * a) + (-a / (b - a)) * Real.exp (t * b) =
          Real.exp (-p * u) * ((1 - p) + p * Real.exp u) := by
        have h1mp : 1 - p = b / (b - a) := by dsimp only [p]; field_simp [hba.ne']; ring
        have hpu : -p * u = t * a := by dsimp only [p, u]; field_simp [hba.ne']
        have htb : t * b = t * a + u := by dsimp only [u]; ring
        rw [h1mp, hpu, htb, Real.exp_add]
        have hp_eq : -a / (b - a) = p := rfl
        rw [hp_eq]; ring
      rw [← hfactor, inv_mul_le_iff₀ hmpos]; exact hsum_le
    let φ (s : ℝ) : ℝ := -p * s + Real.log ((1 - p) + p * Real.exp s)
    let g (s : ℝ) : ℝ := (1 - p) + p * Real.exp s
    have hg_pos (s : ℝ) : 0 < g s := by
      dsimp only [g]
      by_cases hp : p = 0
      · simp [hp]
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
        have : 0 < p * Real.exp s := mul_pos hp_pos (Real.exp_pos s)
        linarith
    have hφ_deriv (s : ℝ) : HasDerivAt φ (-p + p * Real.exp s / g s) s := by
      have h1 : HasDerivAt (fun s ↦ -p * s) (-p) s := by
        simpa using (hasDerivAt_id s).const_mul (-p)
      have h2 : HasDerivAt g (p * Real.exp s) s :=
        ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
      exact h1.add (h2.log (hg_pos s).ne')
    let ψ (s : ℝ) : ℝ := -p + p * Real.exp s / g s
    have hψ_deriv (s : ℝ) :
        HasDerivAt ψ (p * (1 - p) * Real.exp s / (g s) ^ 2) s := by
      have h1 : HasDerivAt (fun s ↦ p * Real.exp s) (p * Real.exp s) s :=
        (Real.hasDerivAt_exp s).const_mul p
      have h2 : HasDerivAt g (p * Real.exp s) s :=
        ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
      have hq := (h1.div h2 (hg_pos s).ne').const_add (-p)
      convert hq using 1
      dsimp only [g]; ring
    have hψ_le (s : ℝ) (hs : 0 ≤ s) : ψ s ≤ s / 4 := by
      have hdiff_deriv (x : ℝ) :
          HasDerivAt (fun x ↦ ψ x - x / 4)
            (p * (1 - p) * Real.exp x / (g x) ^ 2 - 1 / 4) x :=
        (hψ_deriv x).sub ((hasDerivAt_id x).div_const 4)
      have hanti : Antitone (fun x ↦ ψ x - x / 4) := by
        refine antitone_of_deriv_nonpos (fun x ↦ (hdiff_deriv x).differentiableAt) fun x ↦ ?_
        rw [(hdiff_deriv x).deriv, sub_nonpos,
          div_le_div_iff₀ (sq_pos_of_pos (hg_pos x)) (by norm_num)]
        have h4 : 4 * (1 - p) * (p * Real.exp x) ≤ ((1 - p) + p * Real.exp x) ^ 2 := by
          nlinarith [sq_nonneg ((1 - p) - p * Real.exp x)]
        dsimp only [g]; linarith
      have h0 : ψ 0 - 0 / 4 = 0 := by simp [ψ, g]
      linarith [hanti hs]
    have hφ_le : φ u ≤ u ^ 2 / 8 := by
      have hdiff_deriv (x : ℝ) :
          HasDerivAt (fun x ↦ φ x - x ^ 2 / 8) (ψ x - x / 4) x := by
        have hsq : HasDerivAt (fun x ↦ x ^ 2 / 8) (x / 4) x := by
          convert ((hasDerivAt_pow 2 x).div_const 8) using 1; ring
        exact (hφ_deriv x).sub hsq
      have hanti : AntitoneOn (fun x ↦ φ x - x ^ 2 / 8) (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ ↦ (hdiff_deriv x).continuousAt.continuousWithinAt)
          (fun x _ ↦ (hdiff_deriv x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
        rw [interior_Ici] at hx
        rw [(hdiff_deriv x).deriv]; linarith [hψ_le x hx.le]
      have h0 : φ 0 - 0 ^ 2 / 8 = 0 := by simp [φ]
      linarith [hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu0 hu0]
    have hexp_φ : Real.exp (φ u) = Real.exp (-p * u) * g u := by
      dsimp only [φ, g]; rw [Real.exp_add, Real.exp_log (hg_pos u)]
    have hu_sq : u ^ 2 / 8 = t ^ 2 * (b - a) ^ 2 / 8 := by dsimp only [u]; ring
    exact havg.trans (hexp_φ ▸ hu_sq ▸ Real.exp_le_exp.2 hφ_le)

/-- **Elementary McDiarmid's Inequality** on the finite product space `A → Fin m`:
if changing coordinate `i ∈ A` changes `f ω` by at most `c i` (`0 ≤ c i`), then for `τ > 0`
and `V = ∑ i : A, (c i) ^ 2 > 0`, the fraction of `ω : A → Fin m` with
`f ω - avg f > τ` is at most `exp (- 2 * τ ^ 2 / V)`. -/
theorem mcdiarmid_fin_pi {ι : Type*} [DecidableEq ι] (A : Finset ι) {m : ℕ} (hm : 1 ≤ m)
    (f : (A → Fin m) → ℝ) (c : A → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (ω : A → Fin m) (i : A) (r : Fin m),
      |f (Function.update ω i r) - f ω| ≤ c i)
    {τ : ℝ} (hτ : 0 < τ) (hV : 0 < ∑ i : A, (c i) ^ 2) :
    let avg : ℝ := (∑ ω : A → Fin m, f ω) / (Fintype.card (A → Fin m) : ℝ)
    ((Finset.univ.filter fun ω : A → Fin m ↦ τ < f ω - avg).card : ℝ) /
        (Fintype.card (A → Fin m) : ℝ) ≤
      Real.exp (-2 * τ ^ 2 / ∑ i : A, (c i) ^ 2) := by
  classical
  intro avg
  have hmgf_fin : ∀ (k : ℕ) (g : (Fin k → Fin m) → ℝ) (d : Fin k → ℝ),
      (∀ i, 0 ≤ d i) →
      (∀ (ω : Fin k → Fin m) (i : Fin k) (r : Fin m),
        |g (Function.update ω i r) - g ω| ≤ d i) →
      ∀ (t : ℝ), 0 ≤ t →
      let μ : ℝ := (∑ ω : Fin k → Fin m, g ω) / (Fintype.card (Fin k → Fin m) : ℝ)
      (∑ ω : Fin k → Fin m, Real.exp (t * (g ω - μ))) /
          (Fintype.card (Fin k → Fin m) : ℝ) ≤
        Real.exp (t ^ 2 * (∑ i : Fin k, (d i) ^ 2) / 8) := by
    intro k
    induction k with
    | zero =>
      intro g d _ _ t _
      have hcard : Fintype.card (Fin 0 → Fin m) = 1 := by simp
      have hμ : (∑ ω : Fin 0 → Fin m, g ω) /
          (Fintype.card (Fin 0 → Fin m) : ℝ) = g Fin.elim0 := by
        rw [hcard, Nat.cast_one, div_one, Finset.sum_eq_single Fin.elim0]
        · intro ω _ hne; exact absurd (Subsingleton.elim ω Fin.elim0) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      dsimp only
      rw [hμ, hcard, Nat.cast_one, div_one, Finset.sum_eq_single Fin.elim0]
      · simp
      · intro ω _ hne; exact absurd (Subsingleton.elim ω Fin.elim0) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro g d hd hgd t ht
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      let eqv : (Fin (k + 1) → Fin m) ≃ Fin m × (Fin k → Fin m) :=
        { toFun := fun ω ↦ (ω 0, Fin.tail ω)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun ω ↦ Fin.cons_self_tail ω
          right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
      let g_tail (r : Fin m) (η : Fin k → Fin m) : ℝ := g (Fin.cons r η)
      let μ_r (r : Fin m) : ℝ :=
        (∑ η : Fin k → Fin m, g_tail r η) / (Fintype.card (Fin k → Fin m) : ℝ)
      let μ : ℝ := (∑ ω : Fin (k + 1) → Fin m, g ω) /
        (Fintype.card (Fin (k + 1) → Fin m) : ℝ)
      have hcard_eq : (Fintype.card (Fin (k + 1) → Fin m) : ℝ) =
          (m : ℝ) * (Fintype.card (Fin k → Fin m) : ℝ) := by
        rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      have hcard_k : (0 : ℝ) < (Fintype.card (Fin k → Fin m) : ℝ) := by
        have hpos : 0 < Fintype.card (Fin k → Fin m) := by
          rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
        exact_mod_cast hpos
      have hμ_eq : μ = ((m : ℝ)⁻¹) * ∑ r : Fin m, μ_r r := by
        dsimp only [μ, μ_r]
        rw [← Equiv.sum_comp eqv.symm g, Fintype.sum_prod_type, hcard_eq, mul_comm (m : ℝ),
          div_mul_eq_div_div, div_eq_inv_mul]
        congr 1; simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
        rfl
      have hmean_r : ∑ r : Fin m, (μ_r r - μ) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hμ_eq, ← mul_assoc, mul_inv_cancel₀ hmpos.ne', one_mul, sub_self]
      have hdiff_r (r₁ r₂ : Fin m) : |μ_r r₁ - μ_r r₂| ≤ d 0 := by
        dsimp only [μ_r]
        rw [← sub_div, abs_div, abs_of_pos hcard_k, div_le_iff₀ hcard_k,
          ← Finset.sum_sub_distrib]
        calc |∑ η : Fin k → Fin m, (g_tail r₁ η - g_tail r₂ η)|
            ≤ ∑ η : Fin k → Fin m, |g_tail r₁ η - g_tail r₂ η| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _η : Fin k → Fin m, d 0 := Finset.sum_le_sum fun η _ ↦ by
              have hupd : (Fin.cons r₁ η : Fin (k + 1) → Fin m) =
                  Function.update (Fin.cons r₂ η : Fin (k + 1) → Fin m) 0 r₁ := by
                ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
              simpa only [g_tail, hupd] using hgd (Fin.cons r₂ η) 0 r₁
          _ = d 0 * (Fintype.card (Fin k → Fin m) : ℝ) := by simp [mul_comm]
      obtain ⟨r_min, _, hr_min⟩ :=
        Finset.exists_min_image Finset.univ (fun r : Fin m ↦ μ_r r - μ)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      obtain ⟨r_max, _, hr_max⟩ :=
        Finset.exists_max_image Finset.univ (fun r : Fin m ↦ μ_r r - μ)
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      set a₀ : ℝ := μ_r r_min - μ
      set b₀ : ℝ := μ_r r_max - μ
      have hba_le : b₀ - a₀ ≤ d 0 := by
        have hEq : b₀ - a₀ = μ_r r_max - μ_r r_min := by dsimp only [a₀, b₀]; ring
        rw [hEq]; exact (le_abs_self _).trans (hdiff_r r_max r_min)
      have hba_nn : 0 ≤ b₀ - a₀ := sub_nonneg.2 (hr_min r_max (Finset.mem_univ _))
      have hhoeff : ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * (μ_r r - μ)) ≤
          Real.exp (t ^ 2 * (d 0) ^ 2 / 8) := by
        refine (hoeffding_fin_exp_le hm (fun r ↦ μ_r r - μ) hmean_r
          (fun r ↦ ⟨hr_min r (Finset.mem_univ _), hr_max r (Finset.mem_univ _)⟩) ht).trans ?_
        exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hba_nn hba_le 2) (sq_nonneg t))
          (by norm_num))
      have hih_r (r : Fin m) :
          (∑ η : Fin k → Fin m, Real.exp (t * (g_tail r η - μ_r r))) /
              (Fintype.card (Fin k → Fin m) : ℝ) ≤
            Real.exp (t ^ 2 * (∑ i : Fin k, (d i.succ) ^ 2) / 8) := by
        refine ih (g_tail r) (fun i ↦ d i.succ) (fun i ↦ hd i.succ) (fun η i r' ↦ ?_) t ht
        have hupd : (Fin.cons r (Function.update η i r') : Fin (k + 1) → Fin m) =
            Function.update (Fin.cons r η : Fin (k + 1) → Fin m) i.succ r' := by
          ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [Function.update, (Fin.succ_ne_zero i).symm]
          · by_cases hj : j' = i <;> simp [hj]
        simpa only [g_tail, hupd] using hgd (Fin.cons r η) i.succ r'
      have hsplit_sum :
          (∑ ω : Fin (k + 1) → Fin m, Real.exp (t * (g ω - μ))) /
              (Fintype.card (Fin (k + 1) → Fin m) : ℝ) =
          ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * (μ_r r - μ)) *
            ((∑ η : Fin k → Fin m, Real.exp (t * (g_tail r η - μ_r r))) /
              (Fintype.card (Fin k → Fin m) : ℝ)) := by
        rw [← Equiv.sum_comp eqv.symm (fun ω ↦ Real.exp (t * (g ω - μ))),
          Fintype.sum_prod_type, hcard_eq, mul_comm (m : ℝ), div_mul_eq_div_div, div_eq_inv_mul]
        congr 1; simp_rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [← mul_assoc, ← Real.exp_add]; congr 2
        change t * (g (Fin.cons r η) - μ) = t * (μ_r r - μ) + t * (g (Fin.cons r η) - μ_r r)
        ring
      dsimp only
      change (∑ ω : Fin (k + 1) → Fin m, Real.exp (t * (g ω - μ))) /
          (Fintype.card (Fin (k + 1) → Fin m) : ℝ) ≤ _
      rw [hsplit_sum]
      calc ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * (μ_r r - μ)) *
              ((∑ η : Fin k → Fin m, Real.exp (t * (g_tail r η - μ_r r))) /
                (Fintype.card (Fin k → Fin m) : ℝ))
          ≤ ((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * (μ_r r - μ)) *
              Real.exp (t ^ 2 * (∑ i : Fin k, (d i.succ) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (hih_r r) (Real.exp_nonneg _)) (inv_nonneg.2 hmpos.le)
        _ = (((m : ℝ)⁻¹) * ∑ r : Fin m, Real.exp (t * (μ_r r - μ))) *
              Real.exp (t ^ 2 * (∑ i : Fin k, (d i.succ) ^ 2) / 8) := by
            rw [← Finset.sum_mul, mul_assoc]
        _ ≤ Real.exp (t ^ 2 * (d 0) ^ 2 / 8) *
              Real.exp (t ^ 2 * (∑ i : Fin k, (d i.succ) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_right hhoeff (Real.exp_nonneg _)
        _ = Real.exp (t ^ 2 * (∑ i : Fin (k + 1), (d i) ^ 2) / 8) := by
            rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring
  let eqvA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eqvFn : (Fin A.card → Fin m) ≃ (A → Fin m) := Equiv.arrowCongr eqvA (Equiv.refl (Fin m))
  let g : (Fin A.card → Fin m) → ℝ := fun ω ↦ f (eqvFn ω)
  let d : Fin A.card → ℝ := fun i ↦ c (eqvA i)
  have hV_eq : ∑ i : Fin A.card, (d i) ^ 2 = ∑ i : A, (c i) ^ 2 :=
    Equiv.sum_comp eqvA (fun i : A ↦ (c i) ^ 2)
  set V : ℝ := ∑ i : A, (c i) ^ 2
  set t : ℝ := 4 * τ / V
  have ht : 0 ≤ t := div_nonneg (by positivity) hV.le
  have hcard_pos : (0 : ℝ) < (Fintype.card (A → Fin m) : ℝ) := by
    have hpos : 0 < Fintype.card (A → Fin m) := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_pos (by omega)
    exact_mod_cast hpos
  have hmgf_A : (∑ ω : A → Fin m, Real.exp (t * (f ω - avg))) /
        (Fintype.card (A → Fin m) : ℝ) ≤ Real.exp (t ^ 2 * V / 8) := by
    have h1 := hmgf_fin A.card g d (fun i ↦ hc (eqvA i)) (fun ω i r ↦ ?_) t ht
    · dsimp only at h1
      have hcard_eq : Fintype.card (Fin A.card → Fin m) = Fintype.card (A → Fin m) :=
        Fintype.card_congr eqvFn
      have hμ_eq : (∑ ω : Fin A.card → Fin m, g ω) /
          (Fintype.card (Fin A.card → Fin m) : ℝ) = avg := by
        rw [hcard_eq, Equiv.sum_comp eqvFn f]
      rw [hμ_eq, hcard_eq, hV_eq] at h1
      have hsum_eq : ∑ ω : Fin A.card → Fin m, Real.exp (t * (g ω - avg)) =
          ∑ ω : A → Fin m, Real.exp (t * (f ω - avg)) :=
        Equiv.sum_comp eqvFn (fun ω ↦ Real.exp (t * (f ω - avg)))
      rwa [hsum_eq] at h1
    · have hupd : eqvFn (Function.update ω i r) = Function.update (eqvFn ω) (eqvA i) r := by
        ext j
        by_cases hj : j = eqvA i
        · subst hj; simp [eqvFn]
        · have hj' : eqvA.symm j ≠ i := fun h ↦ hj (by simpa using congrArg eqvA h)
          simp [eqvFn, hj, hj']
      simpa only [g, d, hupd] using hdiff (eqvFn ω) (eqvA i) r
  let bad := Finset.univ.filter fun ω : A → Fin m ↦ τ < f ω - avg
  have hmarkov : (bad.card : ℝ) * Real.exp (t * τ) ≤
      ∑ ω : A → Fin m, Real.exp (t * (f ω - avg)) := by
    calc (bad.card : ℝ) * Real.exp (t * τ)
        = ∑ _ω ∈ bad, Real.exp (t * τ) := by simp [mul_comm]
      _ ≤ ∑ ω ∈ bad, Real.exp (t * (f ω - avg)) :=
          Finset.sum_le_sum fun ω hω ↦ Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hω).2.le ht)
      _ ≤ ∑ ω : A → Fin m, Real.exp (t * (f ω - avg)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.exp_nonneg _
  have hdiv : (bad.card : ℝ) / (Fintype.card (A → Fin m) : ℝ) ≤
      Real.exp (t ^ 2 * V / 8 - t * τ) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      div_le_iff₀ hcard_pos]
    have h2 := (div_le_iff₀ hcard_pos).1 hmgf_A
    exact hmarkov.trans h2
  have hexp_eq : t ^ 2 * V / 8 - t * τ = -2 * τ ^ 2 / V := by
    dsimp only [t]; field_simp [hV.ne']; ring
  rwa [hexp_eq] at hdiv

end PaperLib.TsirelsonOne
