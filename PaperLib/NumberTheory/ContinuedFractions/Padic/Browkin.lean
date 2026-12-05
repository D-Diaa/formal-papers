module

public import PaperLib.NumberTheory.ContinuedFractions.Padic.BalancedDigits
public import PaperLib.NumberTheory.ContinuedFractions.Padic.Convergents
public import PaperLib.NumberTheory.ContinuedFractions.Padic.QuadraticIrrational

/-!
# Browkin I, Browkin II, and Browkin II* $p$-adic Continued Fraction Algorithms

Develops Browkin's $p$-adic continued fraction algorithms on $\mathbb{Q}_p$:
- **Browkin I**: $b_n = s(\alpha_n)$, $\alpha_{n+1} = (\alpha_n - b_n)^{-1}$ ($0^{-1} = 0$
  termination sentinel).
- **Browkin II**: alternates $s$ at even indices with $t$ / $\tilde{t}$ at odd indices, keeping
  $\|\alpha_{2k+1}\|_p > 1$ and $\|\alpha_{2k+2}\|_p = 1$.
- **Browkin II***: swaps the parity of Browkin II, giving one-step shift duality with Browkin II.
- **Periodicity and Vieta norm bridge**: canonical periodicity and minimal preperiod/period
  predicates, evenness of periods, limit-uniqueness complete-quotient periodicity, shift duality,
  odd-prime negation symmetry, quadratic irrationality, and Vieta norm product formulas.

## Main declarations

- Browkin I: `PaperLib.Padic.browkinOneStep`, `PaperLib.Padic.browkinOneCQ`,
  `PaperLib.Padic.browkinOnePQ`, `PaperLib.Padic.browkinOne_terminates_rat`,
  `PaperLib.Padic.browkinOne_nonterminating_convergence`.
- Browkin II / II*: `PaperLib.Padic.browkinTwoOddFloor`, `PaperLib.Padic.browkinTwoCQ`,
  `PaperLib.Padic.browkinTwoPQ`, `PaperLib.Padic.browkinTwoStarCQ`,
  `PaperLib.Padic.browkinTwoStarPQ`, shift duality, convergent formulas, and convergence.
- Periodicity, termination & Vieta: `PaperLib.Padic.IsPurelyPeriodicBrowkinTwo`,
  `PaperLib.Padic.IsPeriodicBrowkinTwo`, `PaperLib.Padic.HasMinPreperiodBrowkinTwo`,
  `PaperLib.Padic.HasMinPeriodBrowkinTwo` (and `*Star` counterparts),
  `PaperLib.Padic.browkinTwo_terminates_of_ratCast`,
  `PaperLib.Padic.browkinTwoStar_terminates_of_ratCast`,
  `PaperLib.Padic.exists_quad_eq_zero_of_purelyPeriodic_cf`,
  `PaperLib.Padic.norm_mul_quadConj_of_purelyPeriodic_*`.
- Witnesses: `PaperLib.Padic.not_isPeriodicBrowkinTwo_zero`,
  `PaperLib.Padic.exists_purelyPeriodicBrowkinTwo_five`.
-/

public section

namespace PaperLib.Padic

open PaperLib.GenContFract (seqNum seqDen)

/-! ### Shared private helpers -/

section Helpers

private lemma one_lt_mul_of_one_le_of_one_lt {a b : ℝ} (ha : 1 ≤ a) (hb : 1 < b) : 1 < a * b :=
  lt_of_lt_of_le hb (le_mul_of_one_le_left (by linarith) ha)

variable {p : ℕ} [hp : Fact p.Prime]

private lemma cf_terminates_rat_aux {x : ℚ_[p]} {α : ℕ → ℚ_[p]} {b : ℕ → ℚ}
    (h0 : α 0 = x) (hstep : ∀ n, α (n + 1) = (α n - (b n : ℚ_[p]))⁻¹)
    (hterm : ∃ n, α (n + 1) = 0) : ∃ q : ℚ, x = (q : ℚ_[p]) := by
  classical
  let N := Nat.find hterm
  have hval := (GenContFract.cf_eq_seqNum_div_seqDen_of_eq (b := fun i ↦ (b i : ℚ_[p]))
    (fun i _ ↦ by rw [hstep i, inv_inv, add_sub_cancel]) (fun i hi ↦ Nat.find_min hterm hi)
    (sub_eq_zero.mp (inv_eq_zero.mp (by rw [← hstep N]; exact Nat.find_spec hterm)))).2
  refine ⟨seqNum b N / seqDen b N, ?_⟩
  rw [← h0, hval, Rat.cast_div]
  simpa using congrArg₂ (· / ·) (GenContFract.map_seqNum (Rat.castHom ℚ_[p]) b N).symm
    (GenContFract.map_seqDen (Rat.castHom ℚ_[p]) b N).symm

private lemma cf_cq_periodic_aux {α : ℕ → ℚ_[p]} {b : ℕ → ℚ} {h k n : ℕ}
    (hrec : ∀ i, α i = (b i : ℚ_[p]) + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0)
    (hnorm : ∀ i ≥ 1, ‖α i‖ = ‖(b i : ℚ_[p])‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖(b i : ℚ_[p])‖ ∧ 1 < ‖(b i : ℚ_[p])‖ * ‖(b (i + 1) : ℚ_[p])‖)
    (hpq : ∀ m ≥ h, b (m + k) = b m) (hn : h ≤ n) : α (n + k) = α n := by
  have ht (m : ℕ) := Padic.tendsto_seqNum_div_seqDen (α := fun i ↦ α (m + i))
    (b := fun i ↦ (b (m + i) : ℚ_[p])) (fun i ↦ hrec _) (fun i ↦ hne _)
    (fun i hi ↦ hnorm _ (by omega))
    (fun i hi ↦ by simpa [Nat.add_assoc] using hb (m + i) (by omega))
  have ht1 := ht (n + k)
  simp_rw [show ∀ i, b (n + k + i) = b (n + i) from fun i ↦ by
    rw [show n + k + i = (n + i) + k by omega]; exact hpq (n + i) (by omega)] at ht1
  exact tendsto_nhds_unique ht1 (ht n)

end Helpers

/-! ### Browkin I Algorithm -/

section BrowkinOne

/-- One step of Browkin I: $\alpha \mapsto (\alpha - s(\alpha))^{-1}$ ($0^{-1} = 0$ sentinel). -/
noncomputable def browkinOneStep (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ_[p] :=
  (x - (browkinS p x : ℚ_[p]))⁻¹

/-- Complete quotients $\alpha_n$ of Browkin I on $x \in \mathbb{Q}_p$ ($0$ upon termination). -/
noncomputable def browkinOneCQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℕ → ℚ_[p]
  | 0 => x
  | n + 1 => browkinOneStep p (browkinOneCQ p x n)

/-- Partial quotients $b_n = s(\alpha_n)$ of Browkin I on $x \in \mathbb{Q}_p$. -/
noncomputable def browkinOnePQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (n : ℕ) : ℚ :=
  browkinS p (browkinOneCQ p x n)

variable {p : ℕ} [hp : Fact p.Prime]

lemma browkinOneStep_def (x : ℚ_[p]) :
    browkinOneStep p x = (x - (browkinS p x : ℚ_[p]))⁻¹ := by rfl

@[simp] lemma browkinOneCQ_zero (x : ℚ_[p]) : browkinOneCQ p x 0 = x := by rfl

@[simp] lemma browkinOneCQ_succ (x : ℚ_[p]) (n : ℕ) :
    browkinOneCQ p x (n + 1) = browkinOneStep p (browkinOneCQ p x n) := by rfl

lemma browkinOnePQ_def (x : ℚ_[p]) (n : ℕ) :
    browkinOnePQ p x n = browkinS p (browkinOneCQ p x n) := by rfl

lemma browkinOneCQ_eq_add_inv (x : ℚ_[p]) (n : ℕ) :
    browkinOneCQ p x n = (browkinOnePQ p x n : ℚ_[p]) + (browkinOneCQ p x (n + 1))⁻¹ := by
  rw [browkinOneCQ_succ, browkinOneStep_def, browkinOnePQ_def, inv_inv, add_sub_cancel]

private lemma one_lt_norm_browkinOneStep {x : ℚ_[p]} (hx : browkinOneStep p x ≠ 0) :
    1 < ‖browkinOneStep p x‖ := by
  rw [browkinOneStep_def, norm_inv]
  exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr fun h0 ↦
    hx (by rw [browkinOneStep_def, h0, inv_zero]), norm_sub_browkinS_lt_one x⟩

/-- The Browkin I step vanishes (signals termination) iff $x = s(x)$. -/
theorem browkinOneStep_eq_zero_iff {x : ℚ_[p]} :
    browkinOneStep p x = 0 ↔ x = (browkinS p x : ℚ_[p]) := by
  rw [browkinOneStep_def, inv_eq_zero, sub_eq_zero]

/-- Every nonzero successor Browkin I complete quotient satisfies $\|\alpha_{n+1}\|_p > 1$. -/
theorem one_lt_norm_browkinOneCQ_succ {x : ℚ_[p]} {n : ℕ}
    (hne : browkinOneCQ p x (n + 1) ≠ 0) : 1 < ‖browkinOneCQ p x (n + 1)‖ :=
  one_lt_norm_browkinOneStep hne

/-- Every nonzero successor Browkin I partial quotient satisfies $\|b_{n+1}\|_p > 1$. -/
theorem one_lt_norm_browkinOnePQ_succ {x : ℚ_[p]} {n : ℕ} (hne : browkinOneCQ p x (n + 1) ≠ 0) :
    1 < ‖(browkinOnePQ p x (n + 1) : ℚ_[p])‖ := by
  have h := one_lt_norm_browkinOneCQ_succ hne
  rwa [browkinOnePQ_def, norm_browkinS_eq_of_one_le h.le]

/-- Odd-prime negation symmetry for Browkin I complete quotients. -/
theorem browkinOneCQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) :
    ∀ n : ℕ, browkinOneCQ p (-x) n = -browkinOneCQ p x n
  | 0 => rfl
  | n + 1 => by
    rw [browkinOneCQ_succ, browkinOneStep_def, browkinOneCQ_neg hp2 x n, browkinS_neg hp2,
      Rat.cast_neg, browkinOneCQ_succ, browkinOneStep_def, ← inv_neg]; congr 1; ring

lemma browkinOnePQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) (n : ℕ) :
    browkinOnePQ p (-x) n = -browkinOnePQ p x n := by
  rw [browkinOnePQ_def, browkinOnePQ_def, browkinOneCQ_neg hp2, browkinS_neg hp2]

/-- A nonterminating Browkin I expansion satisfies the ultrametric convergent condition. -/
theorem browkinOne_convergent_cond {x : ℚ_[p]} (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0) :
    ∀ i ≥ 1, 1 ≤ ‖(browkinOnePQ p x i : ℚ_[p])‖ ∧
      1 < ‖(browkinOnePQ p x i : ℚ_[p])‖ * ‖(browkinOnePQ p x (i + 1) : ℚ_[p])‖ := by
  intro i hi; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 := one_lt_norm_browkinOnePQ_succ (hnt m)
  exact ⟨h1.le, one_lt_mul_of_one_le_of_one_lt h1.le (one_lt_norm_browkinOnePQ_succ (hnt (m + 1)))⟩

lemma browkinOne_norm_seqDen_eq_prod {x : ℚ_[p]} (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0)
    (n : ℕ) : ‖seqDen (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.Ico 1 (n + 1), ‖(browkinOnePQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqDen_eq_prod (browkinOne_convergent_cond hnt) n

lemma browkinOne_valuation_seqDen_eq_sum {x : ℚ_[p]} (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0)
    (n : ℕ) : (seqDen (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.Ico 1 (n + 1), ((browkinOnePQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqDen_eq_sum (browkinOne_convergent_cond hnt) n

lemma browkinOne_norm_seqNum_eq_prod {x : ℚ_[p]} (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0)
    (hx : 1 ≤ ‖x‖) (n : ℕ) : ‖seqNum (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.range (n + 1), ‖(browkinOnePQ p x i : ℚ_[p])‖ := by
  have hb0 : 1 ≤ ‖(browkinOnePQ p x 0 : ℚ_[p])‖ := by
    rw [browkinOnePQ_def, browkinOneCQ_zero, norm_browkinS_eq_of_one_le hx]; exact hx
  exact Padic.norm_seqNum_eq_prod hb0
    (one_lt_mul_of_one_le_of_one_lt hb0 (one_lt_norm_browkinOnePQ_succ (hnt 0)))
    (browkinOne_convergent_cond hnt) n

lemma browkinOne_valuation_seqNum_eq_sum {x : ℚ_[p]} (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0)
    (hx : 1 ≤ ‖x‖) (n : ℕ) : (seqNum (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.range (n + 1), ((browkinOnePQ p x i : ℚ_[p])).valuation := by
  have hb0 : 1 ≤ ‖(browkinOnePQ p x 0 : ℚ_[p])‖ := by
    rw [browkinOnePQ_def, browkinOneCQ_zero, norm_browkinS_eq_of_one_le hx]; exact hx
  exact Padic.valuation_seqNum_eq_sum hb0
    (one_lt_mul_of_one_le_of_one_lt hb0 (one_lt_norm_browkinOnePQ_succ (hnt 0)))
    (browkinOne_convergent_cond hnt) n

lemma browkinOne_norm_seqNum_eq_prod_of_lt_one {x : ℚ_[p]}
    (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0) (hx : ‖x‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖seqNum (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.Ico 2 (n + 1), ‖(browkinOnePQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqNum_eq_prod_of_zero
    (by simp [browkinOnePQ_def, browkinS_eq_zero_of_norm_lt_one hx])
    (browkinOne_convergent_cond hnt) hn

lemma browkinOne_valuation_seqNum_eq_sum_of_lt_one {x : ℚ_[p]}
    (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0) (hx : ‖x‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (seqNum (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.Ico 2 (n + 1), ((browkinOnePQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqNum_eq_sum_of_zero
    (by simp [browkinOnePQ_def, browkinS_eq_zero_of_norm_lt_one hx])
    (browkinOne_convergent_cond hnt) hn

/-- If Browkin I terminates on $x \in \mathbb{Q}_p$, then $x \in \mathbb{Q}$. -/
theorem browkinOne_terminates_rat {x : ℚ_[p]} (hterm : ∃ n, browkinOneCQ p x (n + 1) = 0) :
    ∃ q : ℚ, x = (q : ℚ_[p]) := cf_terminates_rat_aux rfl (fun _ ↦ rfl) hterm

/-- Convergence of Browkin I convergents to $x$ for any nonterminating expansion. -/
theorem browkinOne_nonterminating_convergence {x : ℚ_[p]}
    (hnt : ∀ n, browkinOneCQ p x (n + 1) ≠ 0) :
    Filter.Tendsto (fun n ↦ seqNum (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n /
        seqDen (fun i ↦ (browkinOnePQ p x i : ℚ_[p])) n) Filter.atTop (nhds x) :=
  Padic.tendsto_seqNum_div_seqDen (α := browkinOneCQ p x) (browkinOneCQ_eq_add_inv x) hnt
    (fun i hi ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (norm_browkinS_eq_of_one_le (one_lt_norm_browkinOneCQ_succ (hnt m)).le).symm)
    (browkinOne_convergent_cond hnt)

end BrowkinOne

/-! ### Browkin II Odd-Step Floor Function -/

section BrowkinTwoOddFloor

/-- Odd-step floor of Browkin II (and even-step floor of Browkin II*): returns
$\tilde{t}(x) = t(x) - \mathrm{sign}(t(x))$ when $0 < \|x - t(x)\|_p < 1$, and $t(x)$ otherwise. -/
noncomputable def browkinTwoOddFloor (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℚ := by
  classical
  exact if x ≠ (browkinT p x : ℚ_[p]) ∧ ‖x - (browkinT p x : ℚ_[p])‖ < 1 then
    browkinTMod p x else browkinT p x

variable {p : ℕ} [hp : Fact p.Prime]

@[simp] lemma browkinTwoOddFloor_zero : browkinTwoOddFloor p (0 : ℚ_[p]) = 0 := by
  classical simp [browkinTwoOddFloor]

lemma browkinTwoOddFloor_eq_zero_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) :
    browkinTwoOddFloor p x = 0 := by
  classical simp only [browkinTwoOddFloor]
  split_ifs <;> [exact browkinTMod_eq_zero_of_norm_le_one hx;
    exact browkinT_eq_zero_of_norm_le_one hx]

lemma browkinTwoOddFloor_eq_browkinT_of_norm_sub_eq_one {x : ℚ_[p]}
    (h : ‖x - (browkinT p x : ℚ_[p])‖ = 1) : browkinTwoOddFloor p x = browkinT p x := by
  classical simp [browkinTwoOddFloor, h]

lemma browkinTwoOddFloor_eq_browkinT_of_eq {x : ℚ_[p]}
    (h : x = (browkinT p x : ℚ_[p])) : browkinTwoOddFloor p x = browkinT p x := by
  classical rw [browkinTwoOddFloor]; exact ite_eq_right_iff.mpr fun h' ↦ (h'.1 h).elim

lemma browkinTwoOddFloor_eq_browkinTMod {x : ℚ_[p]}
    (hne : x ≠ (browkinT p x : ℚ_[p])) (hlt : ‖x - (browkinT p x : ℚ_[p])‖ < 1) :
    browkinTwoOddFloor p x = browkinTMod p x := by classical simp [browkinTwoOddFloor, hne, hlt]

/-- If $x \ne t(x)$ and $v_p(x - t(x)) = 0$, then `browkinTwoOddFloor p x = t(x)`. -/
theorem browkinTwoOddFloor_eq_browkinT_of_valuation_eq_zero {x : ℚ_[p]}
    (hne : x ≠ (browkinT p x : ℚ_[p])) (hv : (x - (browkinT p x : ℚ_[p])).valuation = 0) :
    browkinTwoOddFloor p x = browkinT p x :=
  browkinTwoOddFloor_eq_browkinT_of_norm_sub_eq_one <| by
    rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hne), hv, neg_zero, zpow_zero]

/-- If $x \ne t(x)$ and $v_p(x - t(x)) \ne 0$, then `browkinTwoOddFloor p x = browkinTMod p x`. -/
theorem browkinTwoOddFloor_eq_browkinTMod_of_valuation_ne_zero {x : ℚ_[p]}
    (hne : x ≠ (browkinT p x : ℚ_[p])) (hv : (x - (browkinT p x : ℚ_[p])).valuation ≠ 0) :
    browkinTwoOddFloor p x = browkinTMod p x := by
  refine browkinTwoOddFloor_eq_browkinTMod hne (lt_of_le_of_ne (norm_sub_browkinT_le_one x) ?_)
  intro h1; rw [Padic.norm_eq_zpow_neg_valuation (sub_ne_zero.mpr hne), ← zpow_zero (p : ℝ)] at h1
  have h0 := (zpow_right_strictMono₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).injective h1
  exact hv (by omega)

/-- If $\|x\|_p > 1$ and $x \ne t(x)$, then $\|x - \mathrm{browkinTwoOddFloor}(x)\|_p = 1$. -/
theorem norm_sub_browkinTwoOddFloor_eq_one {x : ℚ_[p]} (hx : 1 < ‖x‖)
    (hne : x ≠ (browkinT p x : ℚ_[p])) : ‖x - (browkinTwoOddFloor p x : ℚ_[p])‖ = 1 := by
  classical simp only [browkinTwoOddFloor]; split_ifs with h
  · have hs : ‖((SignType.sign (browkinT p x) : ℚ) : ℚ_[p])‖ = 1 := by
      rcases lt_or_gt_of_ne (browkinT_ne_zero_iff.mpr hx) with h0 | h0 <;>
        [rw [sign_neg h0]; rw [sign_pos h0]] <;> simp
    rw [show x - (browkinTMod p x : ℚ_[p]) = (x - (browkinT p x : ℚ_[p])) +
      ((SignType.sign (browkinT p x) : ℚ) : ℚ_[p]) by rw [browkinTMod_def, Rat.cast_sub]; ring,
      Padic.add_eq_max_of_ne (h.2.trans_eq hs.symm).ne, hs, max_eq_right h.2.le]
  · exact le_antisymm (norm_sub_browkinT_le_one x) (not_lt.mp fun hlt ↦ h ⟨hne, hlt⟩)

/-- Termination criterion: $x = \mathrm{browkinTwoOddFloor}(x)$ iff $x = t(x)$. -/
theorem eq_browkinTwoOddFloor_iff {x : ℚ_[p]} :
    x = (browkinTwoOddFloor p x : ℚ_[p]) ↔ x = (browkinT p x : ℚ_[p]) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rwa [browkinTwoOddFloor_eq_browkinT_of_eq h]⟩
  by_contra hne; rcases le_or_gt ‖x‖ 1 with hle | hgt
  · rw [browkinTwoOddFloor_eq_zero_of_norm_le_one hle] at h
    rw [browkinT_eq_zero_of_norm_le_one hle] at hne; exact hne h
  · have h1 := norm_sub_browkinTwoOddFloor_eq_one hgt hne
    rw [sub_eq_zero.mpr h, norm_zero] at h1; norm_num at h1

/-- If $\|x\|_p > 1$, then $\|\mathrm{browkinTwoOddFloor}(x)\|_p = \|x\|_p$. -/
theorem norm_browkinTwoOddFloor_eq_of_one_lt {x : ℚ_[p]} (hx : 1 < ‖x‖) :
    ‖(browkinTwoOddFloor p x : ℚ_[p])‖ = ‖x‖ := by
  classical simp only [browkinTwoOddFloor]
  split_ifs <;> [exact norm_browkinTMod_eq_of_one_lt hx; exact norm_browkinT_eq_of_one_lt hx]

/-- For an odd prime $p$, $|\mathrm{browkinTwoOddFloor}(x)| < 1$. -/
theorem abs_browkinTwoOddFloor_lt_one (hp2 : p ≠ 2) (x : ℚ_[p]) :
    |browkinTwoOddFloor p x| < 1 := by
  classical simp only [browkinTwoOddFloor]
  split_ifs <;> [exact abs_browkinTMod_lt_one hp2 x;
    exact (abs_browkinT_lt_half hp2 x).trans (by norm_num)]

/-- For an odd prime $p$, `browkinTwoOddFloor` is odd. -/
theorem browkinTwoOddFloor_neg (hp2 : p ≠ 2) (x : ℚ_[p]) :
    browkinTwoOddFloor p (-x) = -browkinTwoOddFloor p x := by
  classical
  have hcond : (-x ≠ (browkinT p (-x) : ℚ_[p]) ∧ ‖-x - (browkinT p (-x) : ℚ_[p])‖ < 1) ↔
      (x ≠ (browkinT p x : ℚ_[p]) ∧ ‖x - (browkinT p x : ℚ_[p])‖ < 1) := by
    rw [browkinT_neg hp2, Rat.cast_neg, show -x - -(browkinT p x : ℚ_[p]) =
      -(x - (browkinT p x : ℚ_[p])) by ring, norm_neg, ne_eq, neg_inj, ← ne_eq]
  simp only [browkinTwoOddFloor, hcond]
  split_ifs <;> [exact browkinTMod_neg hp2 x; exact browkinT_neg hp2 x]

end BrowkinTwoOddFloor

/-! ### Browkin II and Browkin II* Algorithms -/

section BrowkinTwo

private noncomputable def browkinTwoFloor (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℚ_[p]) : ℚ :=
  if Even n then browkinS p x else browkinTwoOddFloor p x

private noncomputable def browkinTwoStep (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℚ_[p]) : ℚ_[p] :=
  (x - (browkinTwoFloor p n x : ℚ_[p]))⁻¹

/-- Complete quotients $\alpha_n$ of Browkin II on $x \in \mathbb{Q}_p$. -/
noncomputable def browkinTwoCQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℕ → ℚ_[p]
  | 0 => x
  | n + 1 => browkinTwoStep p n (browkinTwoCQ p x n)

/-- Partial quotients $b_n$ of Browkin II on $x \in \mathbb{Q}_p$. -/
noncomputable def browkinTwoPQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (n : ℕ) : ℚ :=
  browkinTwoFloor p n (browkinTwoCQ p x n)

/-- Complete quotients $\alpha_n^*$ of Browkin II* on $x \in \mathbb{Q}_p$. -/
noncomputable def browkinTwoStarCQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) : ℕ → ℚ_[p]
  | 0 => x
  | n + 1 => browkinTwoStep p (n + 1) (browkinTwoStarCQ p x n)

/-- Partial quotients $b_n^*$ of Browkin II* on $x \in \mathbb{Q}_p$. -/
noncomputable def browkinTwoStarPQ (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (n : ℕ) : ℚ :=
  browkinTwoFloor p (n + 1) (browkinTwoStarCQ p x n)

variable {p : ℕ} [hp : Fact p.Prime]

@[simp] lemma browkinTwoCQ_zero (x : ℚ_[p]) : browkinTwoCQ p x 0 = x := by rfl

@[simp] lemma browkinTwoStarCQ_zero (x : ℚ_[p]) : browkinTwoStarCQ p x 0 = x := by rfl

lemma browkinTwoCQ_succ (x : ℚ_[p]) (n : ℕ) :
    browkinTwoCQ p x (n + 1) = (browkinTwoCQ p x n - (browkinTwoPQ p x n : ℚ_[p]))⁻¹ := by rfl

lemma browkinTwoStarCQ_succ (x : ℚ_[p]) (n : ℕ) :
    browkinTwoStarCQ p x (n + 1) =
      (browkinTwoStarCQ p x n - (browkinTwoStarPQ p x n : ℚ_[p]))⁻¹ := by rfl

private lemma browkinTwoStep_zero (n : ℕ) : browkinTwoStep p n (0 : ℚ_[p]) = 0 := by
  unfold browkinTwoStep browkinTwoFloor; split_ifs <;> simp

private lemma browkinTwoFloor_add_even {k : ℕ} (hk : Even k) (n : ℕ) (x : ℚ_[p]) :
    browkinTwoFloor p (n + k) x = browkinTwoFloor p n x := by
  simp [browkinTwoFloor, Nat.even_add, hk]

private lemma browkinTwoStep_add_even {k : ℕ} (hk : Even k) (n : ℕ) (x : ℚ_[p]) :
    browkinTwoStep p (n + k) x = browkinTwoStep p n x := by
  simp [browkinTwoStep, browkinTwoFloor_add_even hk]

private lemma browkinTwoFloor_neg (hp2 : p ≠ 2) (n : ℕ) (x : ℚ_[p]) :
    browkinTwoFloor p n (-x) = -browkinTwoFloor p n x := by
  unfold browkinTwoFloor
  split_ifs <;> [exact browkinS_neg hp2 x; exact browkinTwoOddFloor_neg hp2 x]

private lemma browkinTwoStep_neg (hp2 : p ≠ 2) (n : ℕ) (x : ℚ_[p]) :
    browkinTwoStep p n (-x) = -browkinTwoStep p n x := by
  unfold browkinTwoStep; rw [browkinTwoFloor_neg hp2, Rat.cast_neg, ← inv_neg]; congr 1; ring

@[simp] lemma browkinTwoCQ_zero_arg : ∀ n : ℕ, browkinTwoCQ p (0 : ℚ_[p]) n = 0
  | 0 => rfl
  | n + 1 => by change browkinTwoStep p n _ = 0; rw [browkinTwoCQ_zero_arg n, browkinTwoStep_zero]

@[simp] lemma browkinTwoStarCQ_zero_arg : ∀ n : ℕ, browkinTwoStarCQ p (0 : ℚ_[p]) n = 0
  | 0 => rfl
  | n + 1 => by
      change browkinTwoStep p (n + 1) _ = 0; rw [browkinTwoStarCQ_zero_arg n, browkinTwoStep_zero]

lemma browkinTwoPQ_of_even (x : ℚ_[p]) {n : ℕ} (hn : Even n) :
    browkinTwoPQ p x n = browkinS p (browkinTwoCQ p x n) := by
  simp [browkinTwoPQ, browkinTwoFloor, hn]

lemma browkinTwoPQ_of_odd (x : ℚ_[p]) {n : ℕ} (hn : Odd n) :
    browkinTwoPQ p x n = browkinTwoOddFloor p (browkinTwoCQ p x n) := by
  simp [browkinTwoPQ, browkinTwoFloor, Nat.not_even_iff_odd.mpr hn]

lemma browkinTwoStarPQ_of_even (x : ℚ_[p]) {n : ℕ} (hn : Even n) :
    browkinTwoStarPQ p x n = browkinTwoOddFloor p (browkinTwoStarCQ p x n) := by
  simp [browkinTwoStarPQ, browkinTwoFloor, Nat.not_even_iff_odd.mpr hn.add_one]

lemma browkinTwoStarPQ_of_odd (x : ℚ_[p]) {n : ℕ} (hn : Odd n) :
    browkinTwoStarPQ p x n = browkinS p (browkinTwoStarCQ p x n) := by
  simp [browkinTwoStarPQ, browkinTwoFloor, hn.add_one]

lemma browkinTwoCQ_eq_add_inv (x : ℚ_[p]) (n : ℕ) :
    browkinTwoCQ p x n = (browkinTwoPQ p x n : ℚ_[p]) + (browkinTwoCQ p x (n + 1))⁻¹ := by
  rw [browkinTwoCQ_succ, inv_inv, add_sub_cancel]

lemma browkinTwoStarCQ_eq_add_inv (x : ℚ_[p]) (n : ℕ) :
    browkinTwoStarCQ p x n =
      (browkinTwoStarPQ p x n : ℚ_[p]) + (browkinTwoStarCQ p x (n + 1))⁻¹ := by
  rw [browkinTwoStarCQ_succ, inv_inv, add_sub_cancel]

/-- **Shift duality (II → II*)** for complete quotients. -/
theorem browkinTwoCQ_succ_eq_browkinTwoStarCQ (x : ℚ_[p]) :
    ∀ n : ℕ, browkinTwoCQ p x (n + 1) = browkinTwoStarCQ p (browkinTwoCQ p x 1) n
  | 0 => rfl
  | n + 1 => congrArg (browkinTwoStep p (n + 1)) (browkinTwoCQ_succ_eq_browkinTwoStarCQ x n)

lemma browkinTwoPQ_succ_eq_browkinTwoStarPQ (x : ℚ_[p]) (n : ℕ) :
    browkinTwoPQ p x (n + 1) = browkinTwoStarPQ p (browkinTwoCQ p x 1) n := by
  unfold browkinTwoPQ browkinTwoStarPQ; rw [browkinTwoCQ_succ_eq_browkinTwoStarCQ]

/-- **Shift duality (II* → II)** for complete quotients. -/
theorem browkinTwoStarCQ_succ_eq_browkinTwoCQ (x : ℚ_[p]) :
    ∀ n : ℕ, browkinTwoStarCQ p x (n + 1) = browkinTwoCQ p (browkinTwoStarCQ p x 1) n
  | 0 => rfl
  | n + 1 => by
    change browkinTwoStep p (n + 2) _ = browkinTwoStep p n _
    rw [browkinTwoStep_add_even even_two, browkinTwoStarCQ_succ_eq_browkinTwoCQ x n]

lemma browkinTwoStarPQ_succ_eq_browkinTwoPQ (x : ℚ_[p]) (n : ℕ) :
    browkinTwoStarPQ p x (n + 1) = browkinTwoPQ p (browkinTwoStarCQ p x 1) n := by
  unfold browkinTwoStarPQ browkinTwoPQ
  rw [show n + 1 + 1 = n + 2 by omega, browkinTwoFloor_add_even even_two,
    browkinTwoStarCQ_succ_eq_browkinTwoCQ]

/-- Even-shift invariance of Browkin II complete quotients. -/
theorem browkinTwoCQ_add_two_mul (x : ℚ_[p]) (k : ℕ) :
    ∀ n : ℕ, browkinTwoCQ p x (n + 2 * k) = browkinTwoCQ p (browkinTwoCQ p x (2 * k)) n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_add]; change browkinTwoStep p (n + 2 * k) _ = browkinTwoStep p n _
    rw [browkinTwoCQ_add_two_mul x k n, browkinTwoStep_add_even (even_two_mul k)]

lemma browkinTwoPQ_add_two_mul (x : ℚ_[p]) (k n : ℕ) :
    browkinTwoPQ p x (n + 2 * k) = browkinTwoPQ p (browkinTwoCQ p x (2 * k)) n := by
  unfold browkinTwoPQ; rw [browkinTwoFloor_add_even (even_two_mul k), browkinTwoCQ_add_two_mul]

/-- Even-shift invariance of Browkin II* complete quotients. -/
theorem browkinTwoStarCQ_add_two_mul (x : ℚ_[p]) (k : ℕ) :
    ∀ n : ℕ, browkinTwoStarCQ p x (n + 2 * k) =
      browkinTwoStarCQ p (browkinTwoStarCQ p x (2 * k)) n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_add]; change browkinTwoStep p (n + 2 * k + 1) _ = browkinTwoStep p (n + 1) _
    rw [browkinTwoStarCQ_add_two_mul x k n, show n + 2 * k + 1 = (n + 1) + 2 * k by omega,
      browkinTwoStep_add_even (even_two_mul k)]

lemma browkinTwoStarPQ_add_two_mul (x : ℚ_[p]) (k n : ℕ) :
    browkinTwoStarPQ p x (n + 2 * k) = browkinTwoStarPQ p (browkinTwoStarCQ p x (2 * k)) n := by
  unfold browkinTwoStarPQ
  rw [show n + 2 * k + 1 = (n + 1) + 2 * k by omega, browkinTwoFloor_add_even (even_two_mul k),
    browkinTwoStarCQ_add_two_mul]

/-- Odd-prime negation symmetry for Browkin II complete quotients. -/
theorem browkinTwoCQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) :
    ∀ n : ℕ, browkinTwoCQ p (-x) n = -browkinTwoCQ p x n
  | 0 => rfl
  | n + 1 => by
    change browkinTwoStep p n _ = -browkinTwoStep p n _
    rw [browkinTwoCQ_neg hp2 x n, browkinTwoStep_neg hp2]

lemma browkinTwoPQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) (n : ℕ) :
    browkinTwoPQ p (-x) n = -browkinTwoPQ p x n := by
  unfold browkinTwoPQ; rw [browkinTwoCQ_neg hp2, browkinTwoFloor_neg hp2]

/-- Odd-prime negation symmetry for Browkin II* complete quotients. -/
theorem browkinTwoStarCQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) :
    ∀ n : ℕ, browkinTwoStarCQ p (-x) n = -browkinTwoStarCQ p x n
  | 0 => rfl
  | n + 1 => by
    change browkinTwoStep p (n + 1) _ = -browkinTwoStep p (n + 1) _
    rw [browkinTwoStarCQ_neg hp2 x n, browkinTwoStep_neg hp2]

lemma browkinTwoStarPQ_neg (hp2 : p ≠ 2) (x : ℚ_[p]) (n : ℕ) :
    browkinTwoStarPQ p (-x) n = -browkinTwoStarPQ p x n := by
  unfold browkinTwoStarPQ; rw [browkinTwoStarCQ_neg hp2, browkinTwoFloor_neg hp2]

/-- Even-step uniqueness for Browkin II. -/
theorem browkinTwoCQ_even_step (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ} {q : ℚ}
    (hq : q ∈ browkinSetJ p) (h : ‖browkinTwoCQ p x (2 * k) - (q : ℚ_[p])‖ < 1) :
    browkinTwoPQ p x (2 * k) = q ∧
      browkinTwoCQ p x (2 * k + 1) = (browkinTwoCQ p x (2 * k) - (q : ℚ_[p]))⁻¹ := by
  have hpq : browkinTwoPQ p x (2 * k) = q := by
    rw [browkinTwoPQ_of_even x (even_two_mul k)]; exact browkinS_eq_of_mem_browkinSetJ hp2 hq h
  exact ⟨hpq, by rw [browkinTwoCQ_succ, hpq]⟩

/-- Odd-step uniqueness ($t$-branch) for Browkin II. -/
theorem browkinTwoCQ_odd_step_T (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ} {q : ℚ}
    (hq : q ∈ browkinSetK p) (h : ‖browkinTwoCQ p x (2 * k + 1) - (q : ℚ_[p])‖ = 1) :
    browkinTwoPQ p x (2 * k + 1) = q ∧
      browkinTwoCQ p x (2 * k + 2) = (browkinTwoCQ p x (2 * k + 1) - (q : ℚ_[p]))⁻¹ := by
  have ht := browkinT_eq_of_mem_browkinSetK hp2 hq h.le
  have hpq : browkinTwoPQ p x (2 * k + 1) = q := by
    rw [browkinTwoPQ_of_odd x (odd_two_mul_add_one k),
      browkinTwoOddFloor_eq_browkinT_of_norm_sub_eq_one (by rwa [ht]), ht]
  exact ⟨hpq, by rw [browkinTwoCQ_succ, hpq]⟩

/-- Odd-step uniqueness ($\tilde{t}$-branch) for Browkin II. -/
theorem browkinTwoCQ_odd_step_TMod (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ} {q : ℚ}
    (hq : q ∈ browkinSetK p) (hne : browkinTwoCQ p x (2 * k + 1) ≠ (q : ℚ_[p]))
    (h : ‖browkinTwoCQ p x (2 * k + 1) - (q : ℚ_[p])‖ < 1) :
    browkinTwoPQ p x (2 * k + 1) = q - (SignType.sign q : ℚ) ∧
      browkinTwoCQ p x (2 * k + 2) =
        (browkinTwoCQ p x (2 * k + 1) - ((q - (SignType.sign q : ℚ) : ℚ) : ℚ_[p]))⁻¹ := by
  have ht := browkinT_eq_of_mem_browkinSetK hp2 hq h.le
  have hpq : browkinTwoPQ p x (2 * k + 1) = q - (SignType.sign q : ℚ) := by
    rw [browkinTwoPQ_of_odd x (odd_two_mul_add_one k),
      browkinTwoOddFloor_eq_browkinTMod (by rwa [ht]) (by rwa [ht]), browkinTMod_def, ht]
  exact ⟨hpq, by rw [browkinTwoCQ_succ, hpq]⟩

/-! ### Alternating Norms, Convergents, Convergence, and Termination -/

lemma one_lt_norm_browkinTwoCQ_odd {x : ℚ_[p]} {k : ℕ}
    (hne : browkinTwoCQ p x (2 * k + 1) ≠ 0) : 1 < ‖browkinTwoCQ p x (2 * k + 1)‖ := by
  rw [browkinTwoCQ_succ, browkinTwoPQ_of_even x (even_two_mul k)] at hne ⊢
  exact one_lt_norm_browkinOneStep hne

lemma norm_browkinTwoPQ_odd_eq {x : ℚ_[p]} {k : ℕ} (hne : browkinTwoCQ p x (2 * k + 1) ≠ 0) :
    ‖(browkinTwoPQ p x (2 * k + 1) : ℚ_[p])‖ = ‖browkinTwoCQ p x (2 * k + 1)‖ := by
  rw [browkinTwoPQ_of_odd x (odd_two_mul_add_one k)]
  exact norm_browkinTwoOddFloor_eq_of_one_lt (one_lt_norm_browkinTwoCQ_odd hne)

lemma one_lt_norm_browkinTwoPQ_odd {x : ℚ_[p]} {k : ℕ} (hne : browkinTwoCQ p x (2 * k + 1) ≠ 0) :
    1 < ‖(browkinTwoPQ p x (2 * k + 1) : ℚ_[p])‖ := by
  rw [norm_browkinTwoPQ_odd_eq hne]; exact one_lt_norm_browkinTwoCQ_odd hne

lemma abs_browkinTwoPQ_odd_lt_one (hp2 : p ≠ 2) (x : ℚ_[p]) (k : ℕ) :
    |browkinTwoPQ p x (2 * k + 1)| < 1 := by
  rw [browkinTwoPQ_of_odd x (odd_two_mul_add_one k)]; exact abs_browkinTwoOddFloor_lt_one hp2 _

/-- At every nonzero positive even index of Browkin II, $\|\alpha_{2(k+1)}\|_p = 1$. -/
theorem norm_browkinTwoCQ_two_mul_succ {x : ℚ_[p]} {k : ℕ}
    (hne : browkinTwoCQ p x (2 * (k + 1)) ≠ 0) : ‖browkinTwoCQ p x (2 * (k + 1))‖ = 1 := by
  have h1 := one_lt_norm_browkinTwoCQ_odd (x := x) (k := k) fun h0 ↦ hne (by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    change browkinTwoStep p (2 * k + 1) _ = 0; rw [h0, browkinTwoStep_zero])
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, browkinTwoCQ_succ,
    browkinTwoPQ_of_odd x (odd_two_mul_add_one k)] at hne ⊢
  rw [norm_inv, norm_sub_browkinTwoOddFloor_eq_one h1 fun heq ↦ hne (by
    rw [browkinTwoOddFloor_eq_browkinT_of_eq heq, ← heq, sub_self, inv_zero]), inv_one]

lemma norm_browkinTwoPQ_two_mul_succ {x : ℚ_[p]} {k : ℕ}
    (hne : browkinTwoCQ p x (2 * (k + 1)) ≠ 0) :
    ‖(browkinTwoPQ p x (2 * (k + 1)) : ℚ_[p])‖ = 1 := by
  have h1 := norm_browkinTwoCQ_two_mul_succ hne
  rw [browkinTwoPQ_of_even x (even_two_mul (k + 1)), norm_browkinS_eq_of_one_le h1.ge, h1]

/-- Positive even nonterminating Browkin II partial quotients lie in `balancedDigitSet p`. -/
theorem browkinTwoPQ_two_mul_succ_mem_balancedDigitSet (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ}
    (hne : browkinTwoCQ p x (2 * (k + 1)) ≠ 0) :
    ∃ c ∈ balancedDigitSet p, browkinTwoPQ p x (2 * (k + 1)) = (c : ℚ) := by
  rw [browkinTwoPQ_of_even x (even_two_mul (k + 1))]
  obtain ⟨c, hc, hEq⟩ :=
    browkinS_sub_browkinT_mem_balancedDigitSet hp2 (browkinTwoCQ p x (2 * (k + 1)))
  rw [browkinT_eq_zero_of_norm_le_one (norm_browkinTwoCQ_two_mul_succ hne).le, zero_add] at hEq
  exact ⟨c, hc, hEq⟩

/-- For a nonterminating Browkin II expansion, $\|\alpha_i\|_p = \|b_i\|_p$ for $i \ge 1$. -/
theorem norm_browkinTwoCQ_eq_norm_pq {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) : ‖browkinTwoCQ p x i‖ = ‖(browkinTwoPQ p x i : ℚ_[p])‖ := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [← two_mul, norm_browkinTwoCQ_two_mul_succ (hnt (2 * m + 1)),
      norm_browkinTwoPQ_two_mul_succ (hnt (2 * m + 1))]
  · exact (norm_browkinTwoPQ_odd_eq (hnt (2 * k))).symm

/-- A nonterminating Browkin II expansion satisfies the unified ultrametric convergent condition. -/
theorem browkinTwo_convergent_cond {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) :
    ∀ i ≥ 1, 1 ≤ ‖(browkinTwoPQ p x i : ℚ_[p])‖ ∧
      1 < ‖(browkinTwoPQ p x i : ℚ_[p])‖ * ‖(browkinTwoPQ p x (i + 1) : ℚ_[p])‖ := by
  intro i hi; rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have he := norm_browkinTwoPQ_two_mul_succ (hnt (2 * m + 1)); rw [← two_mul]
    exact ⟨he.ge, by rw [he, one_mul]; exact one_lt_norm_browkinTwoPQ_odd (hnt (2 * (m + 1)))⟩
  · have ho := one_lt_norm_browkinTwoPQ_odd (hnt (2 * k))
    have he := norm_browkinTwoPQ_two_mul_succ (hnt (2 * k + 1))
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]; exact ⟨ho.le, by rw [he, mul_one]; exact ho⟩

private lemma browkinTwo_head_cond {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    (hx : 1 ≤ ‖x‖) : 1 ≤ ‖(browkinTwoPQ p x 0 : ℚ_[p])‖ ∧
      1 < ‖(browkinTwoPQ p x 0 : ℚ_[p])‖ * ‖(browkinTwoPQ p x 1 : ℚ_[p])‖ := by
  have hb0 : 1 ≤ ‖(browkinTwoPQ p x 0 : ℚ_[p])‖ := by
    rw [browkinTwoPQ_of_even x Even.zero, browkinTwoCQ_zero, norm_browkinS_eq_of_one_le hx]
    exact hx
  exact ⟨hb0, one_lt_mul_of_one_le_of_one_lt hb0 (one_lt_norm_browkinTwoPQ_odd (k := 0) (hnt 0))⟩

private lemma browkinTwoPQ_zero_of_lt_one {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    (browkinTwoPQ p x 0 : ℚ_[p]) = 0 := by
  rw [browkinTwoPQ_of_even x Even.zero, browkinTwoCQ_zero, browkinS_eq_zero_of_norm_lt_one hx,
    Rat.cast_zero]

lemma browkinTwo_norm_seqDen_eq_prod {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    (n : ℕ) : ‖seqDen (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.Ico 1 (n + 1), ‖(browkinTwoPQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqDen_eq_prod (browkinTwo_convergent_cond hnt) n

lemma browkinTwo_valuation_seqDen_eq_sum {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    (n : ℕ) : (seqDen (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.Ico 1 (n + 1), ((browkinTwoPQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqDen_eq_sum (browkinTwo_convergent_cond hnt) n

lemma browkinTwo_norm_seqNum_eq_prod {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    (hx : 1 ≤ ‖x‖) (n : ℕ) : ‖seqNum (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.range (n + 1), ‖(browkinTwoPQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqNum_eq_prod (browkinTwo_head_cond hnt hx).1 (browkinTwo_head_cond hnt hx).2
    (browkinTwo_convergent_cond hnt) n

lemma browkinTwo_valuation_seqNum_eq_sum {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0)
    (hx : 1 ≤ ‖x‖) (n : ℕ) : (seqNum (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.range (n + 1), ((browkinTwoPQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqNum_eq_sum (browkinTwo_head_cond hnt hx).1 (browkinTwo_head_cond hnt hx).2
    (browkinTwo_convergent_cond hnt) n

lemma browkinTwo_norm_seqNum_eq_prod_of_lt_one {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) (hx : ‖x‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖seqNum (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.Ico 2 (n + 1), ‖(browkinTwoPQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqNum_eq_prod_of_zero (browkinTwoPQ_zero_of_lt_one hx)
    (browkinTwo_convergent_cond hnt) hn

lemma browkinTwo_valuation_seqNum_eq_sum_of_lt_one {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) (hx : ‖x‖ < 1) {n : ℕ} (hn : 1 ≤ n) :
    (seqNum (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.Ico 2 (n + 1), ((browkinTwoPQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqNum_eq_sum_of_zero (browkinTwoPQ_zero_of_lt_one hx)
    (browkinTwo_convergent_cond hnt) hn

/-- Convergence of Browkin II convergents to $x$ for any nonterminating expansion. -/
theorem browkinTwo_tendsto {x : ℚ_[p]} (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) :
    Filter.Tendsto (fun n ↦ seqNum (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n /
        seqDen (fun i ↦ (browkinTwoPQ p x i : ℚ_[p])) n) Filter.atTop (nhds x) :=
  Padic.tendsto_seqNum_div_seqDen (α := browkinTwoCQ p x) (browkinTwoCQ_eq_add_inv x) hnt
    (fun _ hi ↦ norm_browkinTwoCQ_eq_norm_pq hnt hi) (browkinTwo_convergent_cond hnt)

/-- If Browkin II terminates on $x \in \mathbb{Q}_p$, then $x \in \mathbb{Q}$. -/
theorem browkinTwo_terminates_rat {x : ℚ_[p]} (hterm : ∃ n, browkinTwoCQ p x (n + 1) = 0) :
    ∃ q : ℚ, x = (q : ℚ_[p]) := cf_terminates_rat_aux rfl (fun _ ↦ rfl) hterm

/-- Every Browkin II complete quotient of a $p$-adic quadratic irrational is nonzero. -/
theorem browkinTwoCQ_ne_zero_of_isQuadraticIrrational {x : ℚ_[p]}
    (hx : IsQuadraticIrrational p x) (n : ℕ) : browkinTwoCQ p x n ≠ 0 := by
  suffices IsQuadraticIrrational p (browkinTwoCQ p x n) from this.ne_zero
  induction n with | zero => exact hx | succ k ih => exact ih.cfStep (browkinTwoPQ p x k)

private lemma norm_browkinTwoStarCQ_one {x : ℚ_[p]} (hx : 1 < ‖x‖)
    (hne : browkinTwoStarCQ p x 1 ≠ 0) : ‖browkinTwoStarCQ p x 1‖ = 1 := by
  rw [browkinTwoStarCQ_succ, browkinTwoStarPQ_of_even x Even.zero, browkinTwoStarCQ_zero] at hne ⊢
  rw [norm_inv, norm_sub_browkinTwoOddFloor_eq_one hx fun heq ↦ hne (by
    rw [browkinTwoOddFloor_eq_browkinT_of_eq heq, ← heq, sub_self, inv_zero]), inv_one]

private lemma one_le_norm_browkinTwoStarCQ_one {x : ℚ_[p]} (hne : browkinTwoStarCQ p x 1 ≠ 0) :
    1 ≤ ‖browkinTwoStarCQ p x 1‖ := by
  rcases le_or_gt ‖x‖ 1 with hle | hgt
  · rw [browkinTwoStarCQ_succ, browkinTwoStarPQ_of_even x Even.zero, browkinTwoStarCQ_zero,
      browkinTwoOddFloor_eq_zero_of_norm_le_one hle, Rat.cast_zero, sub_zero] at hne ⊢
    rw [norm_inv]
    exact one_le_inv_iff₀.mpr ⟨norm_pos_iff.mpr fun h0 ↦ hne (by rw [h0, inv_zero]), hle⟩
  · exact (norm_browkinTwoStarCQ_one hgt hne).ge

/-- At every nonzero positive even index of Browkin II*, $\|\alpha_{2(k+1)}^*\|_p > 1$. -/
theorem one_lt_norm_browkinTwoStarCQ_two_mul_succ {x : ℚ_[p]} {k : ℕ}
    (hne : browkinTwoStarCQ p x (2 * (k + 1)) ≠ 0) : 1 < ‖browkinTwoStarCQ p x (2 * (k + 1))‖ := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, browkinTwoStarCQ_succ_eq_browkinTwoCQ] at hne ⊢
  exact one_lt_norm_browkinTwoCQ_odd hne

/-- At every nonzero odd index of Browkin II* when $\|x\|_p > 1$, $\|\alpha_{2k+1}^*\|_p = 1$. -/
theorem norm_browkinTwoStarCQ_odd {x : ℚ_[p]} (hx : 1 < ‖x‖) {k : ℕ}
    (hne : browkinTwoStarCQ p x (2 * k + 1) ≠ 0) : ‖browkinTwoStarCQ p x (2 * k + 1)‖ = 1 := by
  cases k with
  | zero => exact norm_browkinTwoStarCQ_one hx hne
  | succ m =>
    rw [browkinTwoStarCQ_succ_eq_browkinTwoCQ] at hne ⊢; exact norm_browkinTwoCQ_two_mul_succ hne

/-- For a nonterminating Browkin II* expansion, $\|\alpha_i^*\|_p = \|b_i^*\|_p$ for $i \ge 1$. -/
theorem norm_browkinTwoStarCQ_eq_norm_pq {x : ℚ_[p]} (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0)
    {i : ℕ} (hi : 1 ≤ i) : ‖browkinTwoStarCQ p x i‖ = ‖(browkinTwoStarPQ p x i : ℚ_[p])‖ := by
  rcases i with _ | _ | k
  · omega
  · change ‖browkinTwoStarCQ p x 1‖ = ‖(browkinTwoStarPQ p x 1 : ℚ_[p])‖
    rw [browkinTwoStarPQ_of_odd x odd_one,
      norm_browkinS_eq_of_one_le (one_le_norm_browkinTwoStarCQ_one (hnt 0))]
  · rw [browkinTwoStarCQ_succ_eq_browkinTwoCQ, browkinTwoStarPQ_succ_eq_browkinTwoPQ]
    exact norm_browkinTwoCQ_eq_norm_pq (fun n ↦ by
      rw [← browkinTwoStarCQ_succ_eq_browkinTwoCQ]; exact hnt (n + 1)) (Nat.succ_le_succ k.zero_le)

/-- A nonterminating Browkin II* expansion satisfies the ultrametric convergent condition. -/
theorem browkinTwoStar_convergent_cond {x : ℚ_[p]} (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) :
    ∀ i ≥ 1, 1 ≤ ‖(browkinTwoStarPQ p x i : ℚ_[p])‖ ∧
      1 < ‖(browkinTwoStarPQ p x i : ℚ_[p])‖ * ‖(browkinTwoStarPQ p x (i + 1) : ℚ_[p])‖ := by
  intro i hi; rcases i with _ | _ | k
  · omega
  · have h1 : 1 ≤ ‖(browkinTwoStarPQ p x 1 : ℚ_[p])‖ := by
      rw [← norm_browkinTwoStarCQ_eq_norm_pq hnt le_rfl]
      exact one_le_norm_browkinTwoStarCQ_one (hnt 0)
    have h2 : 1 < ‖(browkinTwoStarPQ p x 2 : ℚ_[p])‖ := by
      rw [← norm_browkinTwoStarCQ_eq_norm_pq hnt (by decide)]
      exact one_lt_norm_browkinTwoStarCQ_two_mul_succ (k := 0) (hnt 1)
    exact ⟨h1, one_lt_mul_of_one_le_of_one_lt h1 h2⟩
  · simpa only [browkinTwoStarPQ_succ_eq_browkinTwoPQ] using browkinTwo_convergent_cond
      (fun n ↦ by rw [← browkinTwoStarCQ_succ_eq_browkinTwoCQ]; exact hnt (n + 1))
      (k + 1) (Nat.succ_le_succ k.zero_le)

private lemma browkinTwoStar_head_cond {x : ℚ_[p]} (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0)
    (hx : 1 < ‖x‖) : 1 ≤ ‖(browkinTwoStarPQ p x 0 : ℚ_[p])‖ ∧
      1 < ‖(browkinTwoStarPQ p x 0 : ℚ_[p])‖ * ‖(browkinTwoStarPQ p x 1 : ℚ_[p])‖ := by
  have hb0 : 1 < ‖(browkinTwoStarPQ p x 0 : ℚ_[p])‖ := by
    rw [browkinTwoStarPQ_of_even x Even.zero, browkinTwoStarCQ_zero,
      norm_browkinTwoOddFloor_eq_of_one_lt hx]; exact hx
  refine ⟨hb0.le, ?_⟩; rw [mul_comm]
  exact one_lt_mul_of_one_le_of_one_lt (browkinTwoStar_convergent_cond hnt 1 le_rfl).1 hb0

lemma browkinTwoStar_norm_seqDen_eq_prod {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (n : ℕ) :
    ‖seqDen (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.Ico 1 (n + 1), ‖(browkinTwoStarPQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqDen_eq_prod (browkinTwoStar_convergent_cond hnt) n

lemma browkinTwoStar_valuation_seqDen_eq_sum {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (n : ℕ) :
    (seqDen (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.Ico 1 (n + 1), ((browkinTwoStarPQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqDen_eq_sum (browkinTwoStar_convergent_cond hnt) n

lemma browkinTwoStar_norm_seqNum_eq_prod {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (hx : 1 < ‖x‖) (n : ℕ) :
    ‖seqNum (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n‖ =
      ∏ i ∈ Finset.range (n + 1), ‖(browkinTwoStarPQ p x i : ℚ_[p])‖ :=
  Padic.norm_seqNum_eq_prod (browkinTwoStar_head_cond hnt hx).1 (browkinTwoStar_head_cond hnt hx).2
    (browkinTwoStar_convergent_cond hnt) n

lemma browkinTwoStar_valuation_seqNum_eq_sum {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (hx : 1 < ‖x‖) (n : ℕ) :
    (seqNum (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n).valuation =
      ∑ i ∈ Finset.range (n + 1), ((browkinTwoStarPQ p x i : ℚ_[p])).valuation :=
  Padic.valuation_seqNum_eq_sum (browkinTwoStar_head_cond hnt hx).1
    (browkinTwoStar_head_cond hnt hx).2 (browkinTwoStar_convergent_cond hnt) n

/-- Convergence of Browkin II* convergents to $x$ for any nonterminating expansion. -/
theorem browkinTwoStar_tendsto {x : ℚ_[p]} (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) :
    Filter.Tendsto (fun n ↦ seqNum (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n /
        seqDen (fun i ↦ (browkinTwoStarPQ p x i : ℚ_[p])) n) Filter.atTop (nhds x) :=
  Padic.tendsto_seqNum_div_seqDen (α := browkinTwoStarCQ p x) (browkinTwoStarCQ_eq_add_inv x) hnt
    (fun _ hi ↦ norm_browkinTwoStarCQ_eq_norm_pq hnt hi) (browkinTwoStar_convergent_cond hnt)

/-- If Browkin II* terminates on $x \in \mathbb{Q}_p$, then $x \in \mathbb{Q}$. -/
theorem browkinTwoStar_terminates_rat {x : ℚ_[p]}
    (hterm : ∃ n, browkinTwoStarCQ p x (n + 1) = 0) : ∃ q : ℚ, x = (q : ℚ_[p]) :=
  cf_terminates_rat_aux rfl (fun _ ↦ rfl) hterm

/-- Every Browkin II* complete quotient of a $p$-adic quadratic irrational is nonzero. -/
theorem browkinTwoStarCQ_ne_zero_of_isQuadraticIrrational {x : ℚ_[p]}
    (hx : IsQuadraticIrrational p x) (n : ℕ) : browkinTwoStarCQ p x n ≠ 0 := by
  suffices IsQuadraticIrrational p (browkinTwoStarCQ p x n) from this.ne_zero
  induction n with | zero => exact hx | succ k ih => exact ih.cfStep (browkinTwoStarPQ p x k)

end BrowkinTwo

/-! ### Canonical Periodicity Predicates and Limit-Uniqueness Bridge -/

section Periodicity

/-- Pure periodicity of Browkin II with period $k > 0$. -/
def IsPurelyPeriodicBrowkinTwo (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (k : ℕ) : Prop :=
  0 < k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧ ∀ n, browkinTwoPQ p x (n + k) = browkinTwoPQ p x n

/-- Eventual periodicity of Browkin II with preperiod $h$ and period $k > 0$. -/
def IsPeriodicBrowkinTwo (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (h k : ℕ) : Prop :=
  0 < k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧
    ∀ n ≥ h, browkinTwoPQ p x (n + k) = browkinTwoPQ p x n

/-- Minimal preperiod length $h$ of a periodic Browkin II expansion. -/
def HasMinPreperiodBrowkinTwo (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (h : ℕ) : Prop :=
  (∃ k, IsPeriodicBrowkinTwo p x h k) ∧ ∀ h' < h, ¬ ∃ k, IsPeriodicBrowkinTwo p x h' k

/-- Minimal period length $k$ of a periodic Browkin II expansion. -/
def HasMinPeriodBrowkinTwo (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (k : ℕ) : Prop :=
  (∃ h, IsPeriodicBrowkinTwo p x h k) ∧ ∀ k' < k, ¬ ∃ h, IsPeriodicBrowkinTwo p x h k'

/-- Pure periodicity of Browkin II* with period $k > 0$. -/
def IsPurelyPeriodicBrowkinTwoStar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (k : ℕ) : Prop :=
  0 < k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧
    ∀ n, browkinTwoStarPQ p x (n + k) = browkinTwoStarPQ p x n

/-- Eventual periodicity of Browkin II* with preperiod $h$ and period $k > 0$. -/
def IsPeriodicBrowkinTwoStar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (h k : ℕ) : Prop :=
  0 < k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧
    ∀ n ≥ h, browkinTwoStarPQ p x (n + k) = browkinTwoStarPQ p x n

/-- Minimal preperiod length $h$ of a periodic Browkin II* expansion. -/
def HasMinPreperiodBrowkinTwoStar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (h : ℕ) : Prop :=
  (∃ k, IsPeriodicBrowkinTwoStar p x h k) ∧ ∀ h' < h, ¬ ∃ k, IsPeriodicBrowkinTwoStar p x h' k

/-- Minimal period length $k$ of a periodic Browkin II* expansion. -/
def HasMinPeriodBrowkinTwoStar (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) (k : ℕ) : Prop :=
  (∃ h, IsPeriodicBrowkinTwoStar p x h k) ∧ ∀ k' < k, ¬ ∃ h, IsPeriodicBrowkinTwoStar p x h k'

variable {p : ℕ} [hp : Fact p.Prime]

lemma isPurelyPeriodicBrowkinTwo_def {x : ℚ_[p]} {k : ℕ} : IsPurelyPeriodicBrowkinTwo p x k ↔
    0 < k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧
      ∀ n, browkinTwoPQ p x (n + k) = browkinTwoPQ p x n := by rfl

lemma isPeriodicBrowkinTwo_def {x : ℚ_[p]} {h k : ℕ} : IsPeriodicBrowkinTwo p x h k ↔
    0 < k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧
      ∀ n ≥ h, browkinTwoPQ p x (n + k) = browkinTwoPQ p x n := by rfl

lemma hasMinPreperiodBrowkinTwo_def {x : ℚ_[p]} {h : ℕ} : HasMinPreperiodBrowkinTwo p x h ↔
    (∃ k, IsPeriodicBrowkinTwo p x h k) ∧ ∀ h' < h, ¬ ∃ k, IsPeriodicBrowkinTwo p x h' k := by rfl

lemma hasMinPeriodBrowkinTwo_def {x : ℚ_[p]} {k : ℕ} : HasMinPeriodBrowkinTwo p x k ↔
    (∃ h, IsPeriodicBrowkinTwo p x h k) ∧ ∀ k' < k, ¬ ∃ h, IsPeriodicBrowkinTwo p x h k' := by rfl

lemma isPurelyPeriodicBrowkinTwoStar_def {x : ℚ_[p]} {k : ℕ} :
    IsPurelyPeriodicBrowkinTwoStar p x k ↔ 0 < k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧
      ∀ n, browkinTwoStarPQ p x (n + k) = browkinTwoStarPQ p x n := by rfl

lemma isPeriodicBrowkinTwoStar_def {x : ℚ_[p]} {h k : ℕ} : IsPeriodicBrowkinTwoStar p x h k ↔
    0 < k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧
      ∀ n ≥ h, browkinTwoStarPQ p x (n + k) = browkinTwoStarPQ p x n := by rfl

lemma hasMinPreperiodBrowkinTwoStar_def {x : ℚ_[p]} {h : ℕ} : HasMinPreperiodBrowkinTwoStar p x h ↔
    (∃ k, IsPeriodicBrowkinTwoStar p x h k) ∧ ∀ h' < h, ¬ ∃ k, IsPeriodicBrowkinTwoStar p x h' k :=
  by rfl

lemma hasMinPeriodBrowkinTwoStar_def {x : ℚ_[p]} {k : ℕ} : HasMinPeriodBrowkinTwoStar p x k ↔
    (∃ h, IsPeriodicBrowkinTwoStar p x h k) ∧ ∀ k' < k, ¬ ∃ h, IsPeriodicBrowkinTwoStar p x h k' :=
  by rfl

@[simp] lemma isPeriodicBrowkinTwo_zero_iff {x : ℚ_[p]} {k : ℕ} :
    IsPeriodicBrowkinTwo p x 0 k ↔ IsPurelyPeriodicBrowkinTwo p x k := by
  simp [isPeriodicBrowkinTwo_def, isPurelyPeriodicBrowkinTwo_def]

@[simp] lemma isPeriodicBrowkinTwoStar_zero_iff {x : ℚ_[p]} {k : ℕ} :
    IsPeriodicBrowkinTwoStar p x 0 k ↔ IsPurelyPeriodicBrowkinTwoStar p x k := by
  simp [isPeriodicBrowkinTwoStar_def, isPurelyPeriodicBrowkinTwoStar_def]

/-- Limit-uniqueness bridge for Browkin II. -/
theorem browkinTwoCQ_eq_of_pq_eq {x y : ℚ_[p]}
    (hx : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) (hy : ∀ n, browkinTwoCQ p y (n + 1) ≠ 0)
    (heq : ∀ n, browkinTwoPQ p x n = browkinTwoPQ p y n) : x = y := by
  have h1 := browkinTwo_tendsto hx; simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 (browkinTwo_tendsto hy)

/-- Limit-uniqueness bridge for Browkin II*. -/
theorem browkinTwoStarCQ_eq_of_pq_eq {x y : ℚ_[p]}
    (hx : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (hy : ∀ n, browkinTwoStarCQ p y (n + 1) ≠ 0)
    (heq : ∀ n, browkinTwoStarPQ p x n = browkinTwoStarPQ p y n) : x = y := by
  have h1 := browkinTwoStar_tendsto hx; simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 (browkinTwoStar_tendsto hy)

private lemma cf_periodic_succ_iff {α α' : ℕ → ℚ_[p]} {b b' : ℕ → ℚ} {h k : ℕ}
    (hα : ∀ n, α (n + 1) = α' n) (hb : ∀ n, b (n + 1) = b' n) :
    (0 < k ∧ (∀ n, α (n + 1) ≠ 0) ∧ ∀ n ≥ h + 1, b (n + k) = b n) ↔
      α 1 ≠ 0 ∧ 0 < k ∧ (∀ n, α' (n + 1) ≠ 0) ∧ ∀ n ≥ h, b' (n + k) = b' n :=
  ⟨fun ⟨hk, hnt, hpq⟩ ↦ ⟨hnt 0, hk, fun n ↦ hα (n + 1) ▸ hnt (n + 1), fun n hn ↦ by
      rw [← hb, ← hb, show n + k + 1 = (n + 1) + k by omega]; exact hpq (n + 1) (by omega)⟩,
   fun ⟨h1, hk, hnt, hpq⟩ ↦ ⟨hk, fun n ↦ by cases n with | zero => exact h1 | succ m =>
      rw [hα]; exact hnt m, fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
      rw [show m + 1 + k = (m + k) + 1 by omega, hb, hb]; exact hpq m (by omega)⟩⟩

/-- Shift duality for periodicity (II → II*). -/
theorem isPeriodicBrowkinTwo_succ_iff_browkinTwoStar {x : ℚ_[p]} {h k : ℕ} :
    IsPeriodicBrowkinTwo p x (h + 1) k ↔
      browkinTwoCQ p x 1 ≠ 0 ∧ IsPeriodicBrowkinTwoStar p (browkinTwoCQ p x 1) h k :=
  cf_periodic_succ_iff (browkinTwoCQ_succ_eq_browkinTwoStarCQ x)
    (browkinTwoPQ_succ_eq_browkinTwoStarPQ x)

/-- Shift duality for periodicity (II* → II). -/
theorem isPeriodicBrowkinTwoStar_succ_iff_browkinTwo {x : ℚ_[p]} {h k : ℕ} :
    IsPeriodicBrowkinTwoStar p x (h + 1) k ↔
      browkinTwoStarCQ p x 1 ≠ 0 ∧ IsPeriodicBrowkinTwo p (browkinTwoStarCQ p x 1) h k :=
  cf_periodic_succ_iff (browkinTwoStarCQ_succ_eq_browkinTwoCQ x)
    (browkinTwoStarPQ_succ_eq_browkinTwoPQ x)

/-- Minimal preperiod `h + 1` in Browkin II implies minimal preperiod `h` in Browkin II* for
$\alpha_1$. -/
theorem HasMinPreperiodBrowkinTwo.browkinTwoStar {x : ℚ_[p]} {h : ℕ}
    (hmin : HasMinPreperiodBrowkinTwo p x (h + 1)) :
    HasMinPreperiodBrowkinTwoStar p (browkinTwoCQ p x 1) h := by
  obtain ⟨⟨k, hper⟩, hlt⟩ := hmin
  obtain ⟨h1, hstar⟩ := isPeriodicBrowkinTwo_succ_iff_browkinTwoStar.mp hper
  exact ⟨⟨k, hstar⟩, fun h' hh' ⟨k', hper'⟩ ↦ hlt (h' + 1) (Nat.succ_lt_succ hh')
    ⟨k', isPeriodicBrowkinTwo_succ_iff_browkinTwoStar.mpr ⟨h1, hper'⟩⟩⟩

/-- Minimal preperiod `h + 1` in Browkin II* implies minimal preperiod `h` in Browkin II for
$\alpha_1^*$. -/
theorem HasMinPreperiodBrowkinTwoStar.browkinTwo {x : ℚ_[p]} {h : ℕ}
    (hmin : HasMinPreperiodBrowkinTwoStar p x (h + 1)) :
    HasMinPreperiodBrowkinTwo p (browkinTwoStarCQ p x 1) h := by
  obtain ⟨⟨k, hper⟩, hlt⟩ := hmin
  obtain ⟨h1, htwo⟩ := isPeriodicBrowkinTwoStar_succ_iff_browkinTwo.mp hper
  exact ⟨⟨k, htwo⟩, fun h' hh' ⟨k', hper'⟩ ↦ hlt (h' + 1) (Nat.succ_lt_succ hh')
    ⟨k', isPeriodicBrowkinTwoStar_succ_iff_browkinTwo.mpr ⟨h1, hper'⟩⟩⟩

private lemma IsPeriodicBrowkinTwoStar.shift_browkinTwo {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwoStar p x h k) :
    IsPeriodicBrowkinTwo p (browkinTwoStarCQ p x 1) h k :=
  (isPeriodicBrowkinTwoStar_succ_iff_browkinTwo.mp ⟨hper.1, hper.2.1,
    fun n hn ↦ hper.2.2 n (by omega)⟩).2

/-- Every period of a periodic Browkin II expansion is even. -/
theorem IsPeriodicBrowkinTwo.even_period {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwo p x h k) : Even k := by
  by_contra hnot; obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.mp hnot
  have hL : 1 < ‖(browkinTwoPQ p x (2 * (h + 1) + (2 * m + 1)) : ℚ_[p])‖ := by
    rw [show 2 * (h + 1) + (2 * m + 1) = 2 * (h + m + 1) + 1 by omega]
    exact one_lt_norm_browkinTwoPQ_odd (hper.2.1 (2 * (h + m + 1)))
  rw [hper.2.2 (2 * (h + 1)) (by omega), norm_browkinTwoPQ_two_mul_succ (hper.2.1 (2 * h + 1))]
    at hL
  exact lt_irrefl 1 hL

/-- Every period of a periodic Browkin II* expansion is even. -/
theorem IsPeriodicBrowkinTwoStar.even_period {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwoStar p x h k) : Even k := hper.shift_browkinTwo.even_period

/-- Complete-quotient periodicity for Browkin II from partial-quotient periodicity. -/
theorem IsPeriodicBrowkinTwo.cq_periodic {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwo p x h k) {n : ℕ} (hn : h ≤ n) :
    browkinTwoCQ p x (n + k) = browkinTwoCQ p x n :=
  cf_cq_periodic_aux (browkinTwoCQ_eq_add_inv x) hper.2.1
    (fun _ hi ↦ norm_browkinTwoCQ_eq_norm_pq hper.2.1 hi)
    (browkinTwo_convergent_cond hper.2.1) hper.2.2 hn

/-- Complete-quotient periodicity for Browkin II* from partial-quotient periodicity. -/
theorem IsPeriodicBrowkinTwoStar.cq_periodic {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwoStar p x h k) {n : ℕ} (hn : h ≤ n) :
    browkinTwoStarCQ p x (n + k) = browkinTwoStarCQ p x n :=
  cf_cq_periodic_aux (browkinTwoStarCQ_eq_add_inv x) hper.2.1
    (fun _ hi ↦ norm_browkinTwoStarCQ_eq_norm_pq hper.2.1 hi)
    (browkinTwoStar_convergent_cond hper.2.1) hper.2.2 hn

private lemma cf_periodic_of_return_even {α : ℕ → ℚ_[p]} {s h k : ℕ} (heven : Even k)
    (hstep : ∀ n, α (n + 1) = browkinTwoStep p (n + s) (α n)) (hret : α (h + k) = α h) :
    ∀ n ≥ h, browkinTwoFloor p (n + s) (α (n + k)) = browkinTwoFloor p (n + s) (α n) := by
  have hcq : ∀ m, α (h + m + k) = α (h + m) := fun m ↦ by
    induction m with
    | zero => simpa using hret
    | succ m ih =>
      rw [show h + (m + 1) + k = (h + m + k) + 1 by omega, hstep,
        show h + (m + 1) = (h + m) + 1 by omega, hstep, ih,
        show h + m + k + s = (h + m + s) + k by omega, browkinTwoStep_add_even heven]
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hcq m]

/-- Characterization of Browkin II periodicity via even-period complete-quotient return. -/
theorem isPeriodicBrowkinTwo_iff_cq {x : ℚ_[p]} {h k : ℕ} : IsPeriodicBrowkinTwo p x h k ↔
    0 < k ∧ Even k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧
      browkinTwoCQ p x (h + k) = browkinTwoCQ p x h :=
  ⟨fun hper ↦ ⟨hper.1, hper.even_period, hper.2.1, hper.cq_periodic le_rfl⟩,
    fun ⟨hk, hev, hnt, hret⟩ ↦ ⟨hk, hnt, fun n hn ↦ by
      unfold browkinTwoPQ; rw [browkinTwoFloor_add_even hev]
      simpa using cf_periodic_of_return_even (s := 0) hev (fun _ ↦ rfl) hret n hn⟩⟩

/-- Characterization of pure Browkin II periodicity via even-period complete-quotient return. -/
theorem isPurelyPeriodicBrowkinTwo_iff_cq {x : ℚ_[p]} {k : ℕ} : IsPurelyPeriodicBrowkinTwo p x k ↔
    0 < k ∧ Even k ∧ (∀ n, browkinTwoCQ p x (n + 1) ≠ 0) ∧ browkinTwoCQ p x k = x := by
  simpa using (isPeriodicBrowkinTwo_iff_cq (p := p) (x := x) (h := 0) (k := k))

/-- Characterization of Browkin II* periodicity via even-period complete-quotient return. -/
theorem isPeriodicBrowkinTwoStar_iff_cq {x : ℚ_[p]} {h k : ℕ} : IsPeriodicBrowkinTwoStar p x h k ↔
    0 < k ∧ Even k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧
      browkinTwoStarCQ p x (h + k) = browkinTwoStarCQ p x h :=
  ⟨fun hper ↦ ⟨hper.1, hper.even_period, hper.2.1, hper.cq_periodic le_rfl⟩,
    fun ⟨hk, hev, hnt, hret⟩ ↦ ⟨hk, hnt, fun n hn ↦ by
      unfold browkinTwoStarPQ
      rw [show n + k + 1 = (n + 1) + k by omega, browkinTwoFloor_add_even hev]
      exact cf_periodic_of_return_even (s := 1) hev (fun _ ↦ rfl) hret n hn⟩⟩

/-- Characterization of pure Browkin II* periodicity via even-period complete-quotient return. -/
theorem isPurelyPeriodicBrowkinTwoStar_iff_cq {x : ℚ_[p]} {k : ℕ} :
    IsPurelyPeriodicBrowkinTwoStar p x k ↔
      0 < k ∧ Even k ∧ (∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) ∧ browkinTwoStarCQ p x k = x := by
  simpa using (isPeriodicBrowkinTwoStar_iff_cq (p := p) (x := x) (h := 0) (k := k))

lemma isPeriodicBrowkinTwo_neg_iff (hp2 : p ≠ 2) {x : ℚ_[p]} {h k : ℕ} :
    IsPeriodicBrowkinTwo p (-x) h k ↔ IsPeriodicBrowkinTwo p x h k := by
  simp only [isPeriodicBrowkinTwo_def, browkinTwoCQ_neg hp2, browkinTwoPQ_neg hp2, neg_ne_zero,
    neg_inj]

lemma hasMinPreperiodBrowkinTwo_neg_iff (hp2 : p ≠ 2) {x : ℚ_[p]} {h : ℕ} :
    HasMinPreperiodBrowkinTwo p (-x) h ↔ HasMinPreperiodBrowkinTwo p x h := by
  simp only [hasMinPreperiodBrowkinTwo_def, isPeriodicBrowkinTwo_neg_iff hp2]

lemma hasMinPeriodBrowkinTwo_neg_iff (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ} :
    HasMinPeriodBrowkinTwo p (-x) k ↔ HasMinPeriodBrowkinTwo p x k := by
  simp only [hasMinPeriodBrowkinTwo_def, isPeriodicBrowkinTwo_neg_iff hp2]

lemma isPeriodicBrowkinTwoStar_neg_iff (hp2 : p ≠ 2) {x : ℚ_[p]} {h k : ℕ} :
    IsPeriodicBrowkinTwoStar p (-x) h k ↔ IsPeriodicBrowkinTwoStar p x h k := by
  simp only [isPeriodicBrowkinTwoStar_def, browkinTwoStarCQ_neg hp2, browkinTwoStarPQ_neg hp2,
    neg_ne_zero, neg_inj]

/-! ### Periodic Continued Fractions, Quadratic Equations, and Vieta Norm Bridge -/

/-- Unconditional quadratic equation for a purely periodic continued fraction of period $k \ge 2$
with rational partial quotients $b : \mathbb{N} \to \mathbb{Q}$. -/
theorem exists_quad_eq_zero_of_purelyPeriodic_cf {α : ℕ → ℚ_[p]} {b : ℕ → ℚ} {k : ℕ}
    (hk : 2 ≤ k) (hrec : ∀ i ≤ k - 1, α i = (b i : ℚ_[p]) + (α (i + 1))⁻¹)
    (hne : ∀ i ≤ k - 1, α (i + 1) ≠ 0) (hper : α k = α 0) :
    ((seqDen b (k - 1) : ℚ) : ℚ_[p]) * (α 0) ^ 2 +
      ((seqDen b (k - 2) - seqNum b (k - 1) : ℚ) : ℚ_[p]) * α 0 -
      ((seqNum b (k - 2) : ℚ) : ℚ_[p]) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hq := GenContFract.cf_periodic_quadratic (b := fun i ↦ (b i : ℚ_[p])) (m := m)
    (fun i hi ↦ hrec i (by omega)) (fun i hi ↦ hne i (by omega)) hper
  simpa [Nat.add_sub_cancel, Rat.cast_sub,
    show ∀ n, ((seqNum b n : ℚ) : ℚ_[p]) = seqNum (fun i ↦ (b i : ℚ_[p])) n from fun n ↦ by
      simpa using GenContFract.map_seqNum (Rat.castHom ℚ_[p]) b n,
    show ∀ n, ((seqDen b n : ℚ) : ℚ_[p]) = seqDen (fun i ↦ (b i : ℚ_[p])) n from fun n ↦ by
      simpa using GenContFract.map_seqDen (Rat.castHom ℚ_[p]) b n] using hq

private lemma cf_quad_eq_zero_aux {α : ℕ → ℚ_[p]} {b : ℕ → ℚ} {k : ℕ}
    (hk : 2 ≤ k) (hrec : ∀ i, α i = (b i : ℚ_[p]) + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0)
    (hper : α k = α 0) (hden_p : seqDen (fun i ↦ (b i : ℚ_[p])) (k - 1) ≠ 0) :
    seqDen b (k - 1) ≠ 0 ∧ ((seqDen b (k - 1) : ℚ) : ℚ_[p]) * (α 0) ^ 2 +
      ((seqDen b (k - 2) - seqNum b (k - 1) : ℚ) : ℚ_[p]) * α 0 -
      ((seqNum b (k - 2) : ℚ) : ℚ_[p]) = 0 :=
  ⟨fun h0 ↦ hden_p (by
    simpa [h0] using (GenContFract.map_seqDen (Rat.castHom ℚ_[p]) b (k - 1)).symm),
   exists_quad_eq_zero_of_purelyPeriodic_cf hk (fun i _ ↦ hrec i) (fun i _ ↦ hne i) hper⟩

/-- Purely periodic Browkin II quadratic equation over $\mathbb{Q}$ with $B_{k-1} \ne 0$. -/
theorem IsPurelyPeriodicBrowkinTwo.quad_eq_zero {x : ℚ_[p]} {k : ℕ}
    (hper : IsPurelyPeriodicBrowkinTwo p x k) :
    seqDen (browkinTwoPQ p x) (k - 1) ≠ 0 ∧
      ((seqDen (browkinTwoPQ p x) (k - 1) : ℚ) : ℚ_[p]) * x ^ 2 +
        ((seqDen (browkinTwoPQ p x) (k - 2) - seqNum (browkinTwoPQ p x) (k - 1) : ℚ) : ℚ_[p]) * x -
        ((seqNum (browkinTwoPQ p x) (k - 2) : ℚ) : ℚ_[p]) = 0 := by
  obtain ⟨hk, ⟨m, hm⟩, hnt, hret⟩ := isPurelyPeriodicBrowkinTwo_iff_cq.mp hper
  exact cf_quad_eq_zero_aux (by omega) (browkinTwoCQ_eq_add_inv x) hnt hret
    (Padic.seqDen_ne_zero (browkinTwo_convergent_cond hnt) (k - 1))

/-- Purely periodic Browkin II* quadratic equation over $\mathbb{Q}$ with $B_{k-1}^* \ne 0$. -/
theorem IsPurelyPeriodicBrowkinTwoStar.quad_eq_zero {x : ℚ_[p]} {k : ℕ}
    (hper : IsPurelyPeriodicBrowkinTwoStar p x k) :
    seqDen (browkinTwoStarPQ p x) (k - 1) ≠ 0 ∧
      ((seqDen (browkinTwoStarPQ p x) (k - 1) : ℚ) : ℚ_[p]) * x ^ 2 +
        ((seqDen (browkinTwoStarPQ p x) (k - 2) -
          seqNum (browkinTwoStarPQ p x) (k - 1) : ℚ) : ℚ_[p]) * x -
        ((seqNum (browkinTwoStarPQ p x) (k - 2) : ℚ) : ℚ_[p]) = 0 := by
  obtain ⟨hk, ⟨m, hm⟩, hnt, hret⟩ := isPurelyPeriodicBrowkinTwoStar_iff_cq.mp hper
  exact cf_quad_eq_zero_aux (by omega) (browkinTwoStarCQ_eq_add_inv x) hnt hret
    (Padic.seqDen_ne_zero (browkinTwoStar_convergent_cond hnt) (k - 1))

/-! ### Rational Termination of Browkin II and Browkin II* for Odd Primes -/

private lemma browkinTwoCQ_rat_even_step (hp2 : p ≠ 2) {a b : ℤ}
    (ha_ndvd : ¬ (p : ℤ) ∣ a) (hb_ndvd : ¬ (p : ℤ) ∣ b)
    (hne1 : browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) 1 ≠ 0) :
    ∃ (e : ℕ) (a' : ℤ), 1 ≤ e ∧ ¬ (p : ℤ) ∣ a' ∧
      browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) 1 =
        (b : ℚ_[p]) / ((p : ℚ_[p]) ^ e * (a' : ℚ_[p])) ∧
      |a'| < max |a| |b| := by
  have hp3 : (3 : ℤ) ≤ (p : ℤ) := by have := hp.out.two_le; omega
  have ha0 : a ≠ 0 := fun h ↦ ha_ndvd (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hb_ndvd (by simp [h])
  have hna : ‖(a : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one a)
    (not_lt.mp (by rw [Padic.norm_intCast_lt_one_iff]; exact ha_ndvd))
  have hnb : ‖(b : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one b)
    (not_lt.mp (by rw [Padic.norm_intCast_lt_one_iff]; exact hb_ndvd))
  set x : ℚ_[p] := (a : ℚ_[p]) / (b : ℚ_[p])
  have hnx : ‖x‖ = 1 := by simp [x, hna, hnb]
  obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ balancedDigitSet p, browkinTwoPQ p x 0 = (c : ℚ) := by
    rw [browkinTwoPQ_of_even x Even.zero, browkinTwoCQ_zero]
    obtain ⟨c, hc, hEq⟩ := browkinS_sub_browkinT_mem_balancedDigitSet hp2 x
    rw [browkinT_eq_zero_of_norm_le_one hnx.le, zero_add] at hEq
    exact ⟨c, hc, hEq⟩
  have hc_bound : 2 * |c| < (p : ℤ) := mem_balancedDigitSet_iff_two_mul_abs_lt.mp hc_mem
  have hbp : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hb0
  have hsub_eq : x - (c : ℚ_[p]) = ((a - c * b : ℤ) : ℚ_[p]) / (b : ℚ_[p]) := by
    dsimp only [x]; push_cast; field_simp [hbp]
  have hnum0_ne : a - c * b ≠ 0 := fun h0 ↦ hne1 <| by
    rw [browkinTwoCQ_succ, browkinTwoCQ_zero, hc_eq, Rat.cast_intCast, hsub_eq, h0, Int.cast_zero,
      zero_div, inv_zero]
  have hnum0_lt : ‖((a - c * b : ℤ) : ℚ_[p])‖ < 1 := by
    have hdiff0_lt : ‖x - (c : ℚ_[p])‖ < 1 := by
      have := norm_sub_browkinS_lt_one x
      rw [browkinTwoPQ_of_even x Even.zero, browkinTwoCQ_zero] at hc_eq
      simpa [hc_eq] using this
    rwa [hsub_eq, norm_div, hnb, div_one] at hdiff0_lt
  set e : ℕ := ((a - c * b : ℤ) : ℚ_[p]).valuation.toNat
  have hv0_pos : 0 < ((a - c * b : ℤ) : ℚ_[p]).valuation := by
    rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hnum0_ne),
      ← zpow_zero (p : ℝ)] at hnum0_lt
    have := (zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hnum0_lt
    omega
  have he_pos : 1 ≤ e := by omega
  have he_cast : (e : ℤ) = ((a - c * b : ℤ) : ℚ_[p]).valuation := Int.toNat_of_nonneg hv0_pos.le
  obtain ⟨a', ha'_eq⟩ : ((p : ℤ) ^ e) ∣ (a - c * b) := by
    have hnorm_eq : ‖((a - c * b : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (-(e : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hnum0_ne), ← he_cast]
    simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (a - c * b) e).mp hnorm_eq.le
  have ha'_ndvd : ¬ (p : ℤ) ∣ a' := by
    rintro ⟨r, rfl⟩
    have hle : ‖((a - c * b : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) := by
      simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (a - c * b) (e + 1)).mpr
        ⟨r, by rw [ha'_eq, pow_succ]; ring⟩
    rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hnum0_ne), ← he_cast] at hle
    have := (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hle
    omega
  have hx1_eq : browkinTwoCQ p x 1 = (b : ℚ_[p]) / ((p : ℚ_[p]) ^ e * (a' : ℚ_[p])) := by
    rw [browkinTwoCQ_succ, browkinTwoCQ_zero, hc_eq, Rat.cast_intCast, hsub_eq]
    have hnum_cast : ((a - c * b : ℤ) : ℚ_[p]) = (p : ℚ_[p]) ^ e * (a' : ℚ_[p]) := by
      exact_mod_cast ha'_eq
    rw [hnum_cast, inv_div]
  refine ⟨e, a', he_pos, ha'_ndvd, hx1_eq, ?_⟩
  set M : ℤ := max |a| |b|
  have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr ha0) (le_max_left _ _)
  have ha_le : |a| ≤ M := le_max_left _ _
  have hb_le : |b| ≤ M := le_max_right _ _
  have hpe_ge_p : (p : ℤ) ≤ (p : ℤ) ^ e := by
    simpa using pow_le_pow_right₀ (show (1 : ℤ) ≤ p by omega) he_pos
  have hpe_pos : (0 : ℤ) < (p : ℤ) ^ e := pow_pos (by omega) e
  have h1 : 2 * ((p : ℤ) ^ e * |a'|) ≤ (p + 1) * M := by
    have htri : |a - c * b| ≤ |a| + |c| * |b| := by simpa [abs_mul] using abs_sub a (c * b)
    have habs_eq : (p : ℤ) ^ e * |a'| = |a - c * b| := by
      rw [ha'_eq, abs_mul, abs_of_pos hpe_pos]
    rw [habs_eq]; nlinarith [abs_nonneg c, abs_nonneg b]
  have h2 : (p + 1 : ℤ) < 2 * (p : ℤ) ^ e := by nlinarith
  nlinarith [h2]

private lemma browkinTwoCQ_rat_odd_step (hp2 : p ≠ 2) {x : ℚ_[p]} {e : ℕ} {a' b : ℤ}
    (he_pos : 1 ≤ e) (hb_ndvd : ¬ (p : ℤ) ∣ b) (ha'_ndvd : ¬ (p : ℤ) ∣ a')
    (hx1_eq : browkinTwoCQ p x 1 = (b : ℚ_[p]) / ((p : ℚ_[p]) ^ e * (a' : ℚ_[p])))
    (hne1 : browkinTwoCQ p x 1 ≠ 0) (hne2 : browkinTwoCQ p x 2 ≠ 0)
    {M : ℤ} (hb_le : |b| ≤ M) (ha'_lt : |a'| < M) :
    ∃ b' : ℤ, ¬ (p : ℤ) ∣ b' ∧
      browkinTwoCQ p x 2 = (a' : ℚ_[p]) / (b' : ℚ_[p]) ∧ |b'| < M := by
  have ha'0 : a' ≠ 0 := fun h ↦ ha'_ndvd (by simp [h])
  have hnb : ‖(b : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one b)
    (not_lt.mp (by rw [Padic.norm_intCast_lt_one_iff]; exact hb_ndvd))
  have hna' : ‖(a' : ℚ_[p])‖ = 1 := le_antisymm (Padic.norm_int_le_one a')
    (not_lt.mp (by rw [Padic.norm_intCast_lt_one_iff]; exact ha'_ndvd))
  have hnx1 : ‖browkinTwoCQ p x 1‖ = (p : ℝ) ^ (e : ℤ) := by
    rw [hx1_eq, norm_div, norm_mul, hnb, hna', mul_one, Padic.norm_p_pow,
      one_div, zpow_neg, inv_inv]
  have hpole1 : poleOrder p (browkinTwoCQ p x 1) = e := by
    have hv1 : (browkinTwoCQ p x 1).valuation = -(e : ℤ) := by
      have h1 := hnx1
      rw [Padic.norm_eq_zpow_neg_valuation hne1] at h1
      have := (zpow_right_strictMono₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).injective h1
      omega
    rw [poleOrder_def, hv1, neg_neg, Int.toNat_natCast]
  obtain ⟨m, hm_abs, hm_eq⟩ : ∃ m : ℤ, |m| < (p : ℤ) ^ e ∧
      browkinTwoPQ p x 1 = (m : ℚ) / (p : ℚ) ^ e := by
    have hlt_one : |browkinTwoPQ p x 1| < 1 := abs_browkinTwoPQ_odd_lt_one hp2 x 0
    have hm_ex : ∃ m : ℤ, browkinTwoPQ p x 1 = (m : ℚ) / (p : ℚ) ^ e := by
      rw [browkinTwoPQ_of_odd x odd_one]; classical unfold browkinTwoOddFloor
      split_ifs
      · rw [browkinTMod_def]
        set sgn : ℤ := (SignType.sign (browkinT p (browkinTwoCQ p x 1)) : ℤ)
        refine ⟨PadicInt.balancedAppr p (shiftedInt p (browkinTwoCQ p x 1)) e -
          sgn * (p : ℤ) ^ e, ?_⟩
        have hsgn : ((SignType.sign (browkinT p (browkinTwoCQ p x 1)) : ℚ)) = (sgn : ℚ) := by
          dsimp only [sgn]; cases SignType.sign (browkinT p (browkinTwoCQ p x 1)) <;> simp
        have hpe_ne : ((p : ℚ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        rw [hsgn, browkinT_def, hpole1]; push_cast; field_simp [hpe_ne]
      · exact ⟨PadicInt.balancedAppr p (shiftedInt p (browkinTwoCQ p x 1)) e, by
          rw [browkinT_def, hpole1]⟩
    obtain ⟨m, hm_eq⟩ := hm_ex
    have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := pow_pos (Nat.cast_pos.mpr hp.out.pos) e
    rw [hm_eq, abs_div, abs_of_pos hpow_pos, div_lt_one hpow_pos] at hlt_one
    exact ⟨m, by exact_mod_cast hlt_one, hm_eq⟩
  have hnorm_sub1 : ‖browkinTwoCQ p x 1 - (browkinTwoPQ p x 1 : ℚ_[p])‖ = 1 := by
    have h2 : ‖browkinTwoCQ p x 2‖ = 1 := norm_browkinTwoCQ_two_mul_succ (k := 0) hne2
    rwa [show 2 = 1 + 1 by rfl, browkinTwoCQ_succ, norm_inv, inv_eq_one] at h2
  have hpe_ne : (p : ℚ_[p]) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hsub1_eq : browkinTwoCQ p x 1 - (browkinTwoPQ p x 1 : ℚ_[p]) =
      ((b - m * a' : ℤ) : ℚ_[p]) / ((p : ℚ_[p]) ^ e * (a' : ℚ_[p])) := by
    rw [hx1_eq, hm_eq]
    have ha'_ne : (a' : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr ha'0
    push_cast; field_simp [hpe_ne, ha'_ne]
  have hnorm_bm : ‖((b - m * a' : ℤ) : ℚ_[p])‖ = (p : ℝ) ^ (-(e : ℤ)) := by
    rwa [hsub1_eq, norm_div, norm_mul, Padic.norm_p_pow, hna', mul_one,
      div_eq_iff (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)), one_mul] at hnorm_sub1
  obtain ⟨b', hb'_eq⟩ : ((p : ℤ) ^ e) ∣ (b - m * a') := by
    simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (b - m * a') e).mp hnorm_bm.le
  have hb'_ndvd : ¬ (p : ℤ) ∣ b' := by
    rintro ⟨r, rfl⟩
    have hle : ‖((b - m * a' : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-((e + 1 : ℕ) : ℤ)) := by
      simpa [Nat.cast_pow] using (Padic.norm_int_le_pow_iff_dvd (b - m * a') (e + 1)).mpr
        ⟨r, by rw [hb'_eq, pow_succ]; ring⟩
    rw [hnorm_bm] at hle
    have := (zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hle
    omega
  have hx2_eq : browkinTwoCQ p x 2 = (a' : ℚ_[p]) / (b' : ℚ_[p]) := by
    rw [show 2 = 1 + 1 by rfl, browkinTwoCQ_succ, hsub1_eq]
    have hnum_cast : ((b - m * a' : ℤ) : ℚ_[p]) = (p : ℚ_[p]) ^ e * (b' : ℚ_[p]) := by
      exact_mod_cast hb'_eq
    rw [hnum_cast, mul_div_mul_left _ _ hpe_ne, inv_div]
  refine ⟨b', hb'_ndvd, hx2_eq, ?_⟩
  have hpe_ge_p : (p : ℤ) ≤ (p : ℤ) ^ e := by
    simpa using pow_le_pow_right₀ (show (1 : ℤ) ≤ p by have := hp.out.two_le; omega) he_pos
  have hpe_gt_one : (1 : ℤ) < (p : ℤ) ^ e := by have := hp.out.two_le; omega
  have hpe_pos : (0 : ℤ) < (p : ℤ) ^ e := by omega
  have h1 : (p : ℤ) ^ e * |b'| ≤ |b| + |m| * |a'| := by
    have habs_eq : (p : ℤ) ^ e * |b'| = |b - m * a'| := by
      rw [hb'_eq, abs_mul, abs_of_pos hpe_pos]
    rw [habs_eq]; simpa [abs_mul] using abs_sub b (m * a')
  have hm_le : |m| ≤ (p : ℤ) ^ e - 1 := by omega
  have ha'_le : |a'| ≤ M - 1 := by omega
  nlinarith [abs_nonneg m, abs_nonneg a', hm_le, ha'_le]

private lemma browkinTwoCQ_rat_step_pair (hp2 : p ≠ 2) {a b : ℤ}
    (ha_ndvd : ¬ (p : ℤ) ∣ a) (hb_ndvd : ¬ (p : ℤ) ∣ b)
    (hne1 : browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) 1 ≠ 0)
    (hne2 : browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) 2 ≠ 0) :
    ∃ a' b' : ℤ, ¬ (p : ℤ) ∣ a' ∧ ¬ (p : ℤ) ∣ b' ∧
      browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) 2 = (a' : ℚ_[p]) / (b' : ℚ_[p]) ∧
      max a'.natAbs b'.natAbs < max a.natAbs b.natAbs := by
  obtain ⟨e, a', he_pos, ha'_ndvd, hx1_eq, ha'_lt⟩ :=
    browkinTwoCQ_rat_even_step hp2 ha_ndvd hb_ndvd hne1
  obtain ⟨b', hb'_ndvd, hx2_eq, hb'_lt⟩ := browkinTwoCQ_rat_odd_step hp2 he_pos hb_ndvd ha'_ndvd
    hx1_eq hne1 hne2 (le_max_right |a| |b|) ha'_lt
  refine ⟨a', b', ha'_ndvd, hb'_ndvd, hx2_eq, ?_⟩
  have hnat : ∀ z : ℤ, (z.natAbs : ℤ) = |z| := fun z ↦ Int.natCast_natAbs z
  rw [← Int.ofNat_lt, Nat.cast_max, Nat.cast_max, hnat, hnat, hnat, hnat]
  exact max_lt ha'_lt hb'_lt

/-- **Rational termination of Browkin II (odd prime)**: for an odd prime $p$, no rational number
has a nonterminating Browkin II expansion. -/
theorem browkinTwo_terminates_of_ratCast (hp2 : p ≠ 2) (q : ℚ) :
    ∃ n, browkinTwoCQ p (q : ℚ_[p]) (n + 1) = 0 := by
  by_contra hnt_raw
  push Not at hnt_raw
  have hrat_cq : ∀ n, ∃ r : ℚ, browkinTwoCQ p (q : ℚ_[p]) n = (r : ℚ_[p]) := by
    intro n; induction n with
    | zero => exact ⟨q, rfl⟩
    | succ k ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨(r - browkinTwoPQ p (q : ℚ_[p]) k)⁻¹, by
        rw [browkinTwoCQ_succ, hr]; push_cast; rfl⟩
  have hdecomp : ∀ r : ℚ, ‖(r : ℚ_[p])‖ = 1 →
      ∃ a b : ℤ, ¬ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ b ∧ (r : ℚ_[p]) = (a : ℚ_[p]) / (b : ℚ_[p]) := by
    intro r hr
    set a : ℤ := r.num
    set b : ℤ := (r.den : ℤ)
    have hcop : Nat.Coprime a.natAbs r.den := r.reduced
    have hr_eq : (r : ℚ_[p]) = (a : ℚ_[p]) / (b : ℚ_[p]) := by
      have : r = (a : ℚ) / (b : ℚ) := by simp [a, b, Rat.num_div_den]
      rw [this]; push_cast; rfl
    have hna_eq_nb : ‖(a : ℚ_[p])‖ = ‖(b : ℚ_[p])‖ := by
      rw [hr_eq, norm_div] at hr
      have hb_ne : b ≠ 0 := by dsimp only [b]; exact_mod_cast r.den_nz
      have hb_pos : 0 < ‖(b : ℚ_[p])‖ := norm_pos_iff.mpr (Int.cast_ne_zero.mpr hb_ne)
      linarith [(div_eq_one_iff_eq hb_pos.ne').mp hr]
    have ha_ndvd : ¬ (p : ℤ) ∣ a := by
      intro hpa
      have hna_lt : ‖(a : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr hpa
      have hpb : (p : ℤ) ∣ b := Padic.norm_intCast_lt_one_iff.mp (hna_eq_nb ▸ hna_lt)
      have hpa_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hpa
      have hpb_nat : p ∣ r.den := Int.natCast_dvd_natCast.mp hpb
      have hp1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa_nat hpb_nat
      have := Nat.le_of_dvd one_pos hp1
      have := hp.out.one_lt; omega
    have hb_ndvd : ¬ (p : ℤ) ∣ b := by
      intro hpb
      have hnb_lt : ‖(b : ℚ_[p])‖ < 1 := Padic.norm_intCast_lt_one_iff.mpr hpb
      exact ha_ndvd (Padic.norm_intCast_lt_one_iff.mp (hna_eq_nb.symm ▸ hnb_lt))
    exact ⟨a, b, ha_ndvd, hb_ndvd, hr_eq⟩
  obtain ⟨r2, hr2⟩ := hrat_cq 2
  have hnorm2 : ‖(r2 : ℚ_[p])‖ = 1 := by
    rw [← hr2]; exact norm_browkinTwoCQ_two_mul_succ (k := 0) (hnt_raw 1)
  obtain ⟨a₀, b₀, ha₀, hb₀, hq2⟩ := hdecomp r2 hnorm2
  have hno_inf : ∀ M : ℕ, ∀ a b : ℤ, max a.natAbs b.natAbs ≤ M →
      ¬ (p : ℤ) ∣ a → ¬ (p : ℤ) ∣ b →
      (∀ n, browkinTwoCQ p ((a : ℚ_[p]) / (b : ℚ_[p])) (n + 1) ≠ 0) → False := by
    intro M; induction M with
    | zero =>
      intro a b hle ha_ndvd _ _
      have ha0 : a = 0 := Int.natAbs_eq_zero.mp (by omega)
      exact ha_ndvd (by simp [ha0])
    | succ M ih =>
      intro a b hle ha_ndvd hb_ndvd hnt_ab
      obtain ⟨a', b', ha', hb', hstep2, hlt⟩ :=
        browkinTwoCQ_rat_step_pair hp2 ha_ndvd hb_ndvd (hnt_ab 0) (hnt_ab 1)
      refine ih a' b' (by omega) ha' hb' fun n ↦ ?_
      have hshift := browkinTwoCQ_add_two_mul ((a : ℚ_[p]) / (b : ℚ_[p])) 1 (n + 1)
      rw [show 2 * 1 = 2 by rfl, hstep2] at hshift
      rw [← hshift, show n + 1 + 2 = (n + 2) + 1 by omega]
      exact hnt_ab (n + 2)
  refine hno_inf (max a₀.natAbs b₀.natAbs) a₀ b₀ le_rfl ha₀ hb₀ fun n ↦ ?_
  have hshift := browkinTwoCQ_add_two_mul (q : ℚ_[p]) 1 (n + 1)
  rw [show 2 * 1 = 2 by rfl, hr2, hq2] at hshift
  rw [← hshift, show n + 1 + 2 = (n + 2) + 1 by omega]
  exact hnt_raw (n + 2)

/-- For an odd prime $p$, every nonterminating Browkin II expansion represents an irrational
$p$-adic number. -/
theorem ne_ratCast_of_browkinTwo_nonterminating (hp2 : p ≠ 2) {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoCQ p x (n + 1) ≠ 0) (q : ℚ) : x ≠ (q : ℚ_[p]) := by
  rintro rfl
  obtain ⟨n, hn⟩ := browkinTwo_terminates_of_ratCast hp2 q
  exact hnt n hn

/-- **Rational termination of Browkin II* (odd prime)**: for an odd prime $p$, no rational number
has a nonterminating Browkin II* expansion. -/
theorem browkinTwoStar_terminates_of_ratCast (hp2 : p ≠ 2) (q : ℚ) :
    ∃ n, browkinTwoStarCQ p (q : ℚ_[p]) (n + 1) = 0 := by
  by_contra hnt_raw
  push Not at hnt_raw
  have h1_rat : ∃ r : ℚ, browkinTwoStarCQ p (q : ℚ_[p]) 1 = (r : ℚ_[p]) :=
    ⟨(q - browkinTwoStarPQ p (q : ℚ_[p]) 0)⁻¹, by
      rw [browkinTwoStarCQ_succ, browkinTwoStarCQ_zero]; push_cast; rfl⟩
  obtain ⟨r, hr⟩ := h1_rat
  obtain ⟨n, hn⟩ := browkinTwo_terminates_of_ratCast hp2 r
  have hshift := browkinTwoStarCQ_succ_eq_browkinTwoCQ (q : ℚ_[p]) (n + 1)
  rw [hr, hn] at hshift
  exact hnt_raw (n + 1) hshift

/-- For an odd prime $p$, every nonterminating Browkin II* expansion represents an irrational
$p$-adic number. -/
theorem ne_ratCast_of_browkinTwoStar_nonterminating (hp2 : p ≠ 2) {x : ℚ_[p]}
    (hnt : ∀ n, browkinTwoStarCQ p x (n + 1) ≠ 0) (q : ℚ) : x ≠ (q : ℚ_[p]) := by
  rintro rfl
  obtain ⟨n, hn⟩ := browkinTwoStar_terminates_of_ratCast hp2 q
  exact hnt n hn

/-- For an odd prime $p$, any $p$-adic number with a periodic Browkin II expansion is quadratic
irrational. -/
theorem IsPeriodicBrowkinTwo.isQuadraticIrrational (hp2 : p ≠ 2) {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwo p x h k) :
    IsQuadraticIrrational p x := by
  have hirr : ∀ q : ℚ, x ≠ (q : ℚ_[p]) :=
    ne_ratCast_of_browkinTwo_nonterminating hp2 hper.2.1
  have hirr_all : ∀ n, ∀ q : ℚ, browkinTwoCQ p x n ≠ (q : ℚ_[p]) := by
    intro n; induction n with
    | zero => exact hirr
    | succ n ih =>
      intro q hq
      exact ih (browkinTwoPQ p x n + q⁻¹) (by rw [browkinTwoCQ_eq_add_inv x n, hq]; push_cast; rfl)
  obtain ⟨hk, ⟨m, hm⟩, hnt, hret⟩ := isPeriodicBrowkinTwo_iff_cq.mp hper
  let b' := fun i ↦ browkinTwoPQ p x (h + i)
  obtain ⟨hden_q, hquad_h⟩ := cf_quad_eq_zero_aux (α := fun i ↦ browkinTwoCQ p x (h + i)) (b := b')
    (by omega) (fun i ↦ browkinTwoCQ_eq_add_inv x (h + i)) (fun i ↦ hnt (h + i)) hret
    (Padic.seqDen_ne_zero (fun i hi ↦ by
      simpa [b', Nat.add_assoc] using browkinTwo_convergent_cond hnt (h + i) (by omega)) (k - 1))
  have hqi_h : IsQuadraticIrrational p (browkinTwoCQ p x h) := isQuadraticIrrational_def.mpr
    ⟨hirr_all h, seqDen b' (k - 1), seqDen b' (k - 2) - seqNum b' (k - 1), -seqNum b' (k - 2),
      hden_q, by rw [Rat.cast_neg, ← sub_eq_add_neg]; simpa using hquad_h⟩
  have hback : ∀ m ≤ h, IsQuadraticIrrational p (browkinTwoCQ p x (h - m)) := by
    intro m; induction m with
    | zero => intro _; simpa using hqi_h
    | succ m ih =>
      intro hm; rw [browkinTwoCQ_eq_add_inv x (h - (m + 1)),
        show h - (m + 1) + 1 = h - m by omega, add_comm]
      exact (ih (by omega)).inv.add_ratCast (browkinTwoPQ p x (h - (m + 1)))
  simpa using hback h le_rfl

/-- For an odd prime $p$, any $p$-adic number with a periodic Browkin II* expansion is quadratic
irrational. -/
theorem IsPeriodicBrowkinTwoStar.isQuadraticIrrational (hp2 : p ≠ 2) {x : ℚ_[p]} {h k : ℕ}
    (hper : IsPeriodicBrowkinTwoStar p x h k) :
    IsQuadraticIrrational p x := by
  have h0 : x = (browkinTwoStarPQ p x 0 : ℚ_[p]) + (browkinTwoStarCQ p x 1)⁻¹ :=
    browkinTwoStarCQ_eq_add_inv x 0
  rw [h0, add_comm]
  exact (hper.shift_browkinTwo.isQuadraticIrrational hp2).inv.add_ratCast (browkinTwoStarPQ p x 0)

/-- **Vieta norm bridge (II)**: for an odd prime $p$, $\|x\|_p \|\overline{x}\|_p = \|A_{k-2}\|_p /
\|B_{k-1}\|_p$. -/
theorem norm_mul_quadConj_of_purelyPeriodic_browkinTwo (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ}
    (hper : IsPurelyPeriodicBrowkinTwo p x k) :
    ‖x‖ * ‖quadConj p x‖ = ‖((seqNum (browkinTwoPQ p x) (k - 2) : ℚ) : ℚ_[p])‖ /
      ‖((seqDen (browkinTwoPQ p x) (k - 1) : ℚ) : ℚ_[p])‖ :=
  norm_mul_quadConj_of_mobius
    ((isPeriodicBrowkinTwo_zero_iff.mpr hper).isQuadraticIrrational hp2)
    hper.quad_eq_zero.1 hper.quad_eq_zero.2

/-- **Vieta bridge (II*)**: for an odd prime $p$, $\|x\|_p \|\overline{x}\|_p = \|A_{k-2}^*\|_p /
\|B_{k-1}^*\|_p$. -/
theorem norm_mul_quadConj_of_purelyPeriodic_browkinTwoStar (hp2 : p ≠ 2) {x : ℚ_[p]} {k : ℕ}
    (hper : IsPurelyPeriodicBrowkinTwoStar p x k) :
    ‖x‖ * ‖quadConj p x‖ = ‖((seqNum (browkinTwoStarPQ p x) (k - 2) : ℚ) : ℚ_[p])‖ /
      ‖((seqDen (browkinTwoStarPQ p x) (k - 1) : ℚ) : ℚ_[p])‖ :=
  norm_mul_quadConj_of_mobius
    ((isPeriodicBrowkinTwoStar_zero_iff.mpr hper).isQuadraticIrrational hp2)
    hper.quad_eq_zero.1 hper.quad_eq_zero.2

end Periodicity

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Negative witness: $0 \in \mathbb{Q}_p$ terminates at step $1$, so it is never periodic. -/
theorem not_isPeriodicBrowkinTwo_zero (p : ℕ) [Fact p.Prime] (h k : ℕ) :
    ¬ IsPeriodicBrowkinTwo p (0 : ℚ_[p]) h k := fun hper ↦ hper.2.1 0 (browkinTwoCQ_zero_arg 1)

/-- Positive witness on $\mathbb{Q}_5$: $\alpha = (1 + \sqrt{21})/2 \in \mathbb{Q}_5$ ($\alpha^2 -
\alpha - 5 = 0$, $\alpha \equiv 1 \pmod 5$) has purely periodic Browkin II expansion
$[\overline{1, 1/5}]$. -/
theorem exists_purelyPeriodicBrowkinTwo_five :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ α : ℚ_[5], IsQuadraticIrrational 5 α ∧ IsPurelyPeriodicBrowkinTwo 5 α 2 ∧
      browkinTwoPQ 5 α 0 = 1 ∧ browkinTwoPQ 5 α 1 = 1 / 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp2 : (5 : ℕ) ≠ 2 := by decide
  obtain ⟨δ, ⟨hδ_sq, hδ_lt⟩, -⟩ :=
    existsUnique_sq_eq_intCast_of_dvd (p := 5) hp2 (c := 1) (d := 21) (by decide) (by decide)
  have h21 : ¬ IsSquare (21 : ℚ) := by
    rw [show (21 : ℚ) = ((21 : ℤ) : ℚ) by norm_num, Rat.isSquare_intCast_iff]
    rintro ⟨m, hm⟩
    have hm1 : m ≤ 4 := by nlinarith
    have hm2 : -4 ≤ m := by nlinarith
    interval_cases m <;> norm_num at hm
  let α : ℚ_[5] := ((1 / 2 : ℚ) : ℚ_[5]) + ((1 / 2 : ℚ) : ℚ_[5]) * δ
  have hqi : IsQuadraticIrrational 5 α :=
    isQuadraticIrrational_add_mul_sqrt h21 (by simpa using hδ_sq) (1 / 2) (by norm_num)
  have hα_quad : α * (α - 1) = 5 := by
    have hδ2 : δ ^ 2 = 21 := by simpa using hδ_sq
    dsimp only [α]; push_cast; linear_combination (1 / 4 : ℚ_[5]) * hδ2
  have hα_sub_one : ‖α - 1‖ < 1 := by
    have h2n : ‖((2 : ℤ) : ℚ_[5])‖ = 1 := le_antisymm (Padic.norm_int_le_one 2)
      (not_lt.mp (by rw [Padic.norm_intCast_lt_one_iff]; decide))
    rw [show α - 1 = (δ - 1) / ((2 : ℤ) : ℚ_[5]) by dsimp only [α]; push_cast; ring,
      norm_div, h2n, div_one]; simpa using hδ_lt
  have hα_norm : ‖α‖ = 1 := by
    have hne : ‖α - 1‖ ≠ ‖(1 : ℚ_[5])‖ := by rw [norm_one]; exact hα_sub_one.ne
    rw [show α = (α - 1) + 1 by ring, Padic.add_eq_max_of_ne hne, norm_one,
      max_eq_right hα_sub_one.le]
  have hstep0 := browkinTwoCQ_even_step hp2 (x := α) (k := 0) (q := 1)
    (intCast_mem_browkinSetJ_iff.mpr (mem_balancedDigitSet_iff_two_mul_abs_lt.mpr (by norm_num)))
    (by simpa using hα_sub_one)
  have hα1_sub : browkinTwoCQ 5 α 1 - ((1 / 5 : ℚ) : ℚ_[5]) = α⁻¹ := by
    rw [hstep0.2, show 2 * 0 = 0 by rfl, browkinTwoCQ_zero]; have hne0 := hqi.ne_zero
    have hne1 : α - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hqi.ne_ratCast 1)
    have h5 : (5 : ℚ_[5]) ≠ 0 := by norm_num
    push_cast; field_simp [hne0, hne1, h5]; linear_combination -hα_quad
  have hstep1 := browkinTwoCQ_odd_step_T hp2 (x := α) (k := 0) (q := 1 / 5)
    (mem_browkinSetK_iff.mpr ⟨⟨1, 1, by norm_num⟩, by norm_num, by norm_num⟩)
    (by rw [hα1_sub, norm_inv, hα_norm, inv_one])
  exact ⟨α, hqi, isPurelyPeriodicBrowkinTwo_iff_cq.mpr ⟨by decide, even_two,
    fun n ↦ browkinTwoCQ_ne_zero_of_isQuadraticIrrational hqi (n + 1),
    by rw [hstep1.2, hα1_sub, inv_inv]⟩, hstep0.1, hstep1.1⟩

end Witnesses

end PaperLib.Padic
