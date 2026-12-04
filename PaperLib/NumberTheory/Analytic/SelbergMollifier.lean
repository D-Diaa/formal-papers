module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Powerset

/-!
# Selberg Mollifier Diagonalization, Divisor Sums, and Euler–Mascheroni Upper Bounds

This module develops general reusable algebraic and analytic tools for Selberg mollifiers over
downward-closed families of squarefree finite sets, together with an elementary refined upper bound
on the Euler–Mascheroni constant:

- Cauchy–Schwarz nonvanishing ratio inequalities for finite weighted sums;
- exact Selberg diagonalization of shifted quadratic forms and Möbius inversion over downward-closed
  families of finite sets;
- first-moment divisor-sum identities over powersets with specialization to Euler-factor ratios;
- the sharpened Euler–Mascheroni upper bound $\gamma < H_n - \log(n + 1/2)$ for every $n \ge 1$.

## Main declarations

- **Cauchy–Schwarz nonvanishing ratio**:
  `AnalyticNumberTheory.norm_sum_mul_sq_le_card_support_mul_sum_norm_sq`,
  `AnalyticNumberTheory.mollified_ratio_le_nonvanishing_proportion`.
- **Selberg diagonalization & Möbius inversion**:
  `AnalyticNumberTheory.selbergShift`, `AnalyticNumberTheory.selbergCoeff`,
  `AnalyticNumberTheory.sum_selbergShift_sq_eq_double_sum`,
  `AnalyticNumberTheory.selbergShift_selbergCoeff`,
  `AnalyticNumberTheory.selbergShift_selbergCoeff_self`.
- **First-moment divisor sums**:
  `AnalyticNumberTheory.sum_powerset_neg_one_pow_prod`,
  `AnalyticNumberTheory.sum_powerset_neg_one_pow_prod_mul_sum`,
  `AnalyticNumberTheory.sum_powerset_euler_ratio`,
  `AnalyticNumberTheory.sum_powerset_euler_ratio_mul_sum`.
- **Euler–Mascheroni upper bound**:
  `AnalyticNumberTheory.eulerMascheroniConstant_lt_harmonic_sub_log_add_half`.
-/

@[expose] public section

namespace AnalyticNumberTheory

open Finset

/-! ### Cauchy–Schwarz Nonvanishing Ratio -/

section CauchySchwarzNonvanishing

/-- Cauchy–Schwarz nonvanishing bound for a finite weighted sum over a finite index type:
$\bigl\|\sum_i w_i f_i\bigr\|^2 \le |\{i : f_i \ne 0\}| \sum_i \|w_i f_i\|^2$. -/
theorem norm_sum_mul_sq_le_card_support_mul_sum_norm_sq {ι : Type*} [Fintype ι]
    (f w : ι → ℂ) [DecidablePred fun i : ι ↦ f i ≠ 0] :
    ‖∑ i : ι, w i * f i‖ ^ 2 ≤
      ((Finset.univ.filter fun i : ι ↦ f i ≠ 0).card : ℝ) * ∑ i : ι, ‖w i * f i‖ ^ 2 := by
  set S : Finset ι := Finset.univ.filter fun i : ι ↦ f i ≠ 0
  have hsum_eq : ∑ i : ι, w i * f i = ∑ i ∈ S, w i * f i := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, mul_zero]
  have hsq_eq : ∑ i ∈ S, ‖w i * f i‖ ^ 2 = ∑ i : ι, ‖w i * f i‖ ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    rw [hi, mul_zero, norm_zero, zero_pow two_ne_zero]
  have htri : ‖∑ i ∈ S, w i * f i‖ ≤ ∑ i ∈ S, ‖w i * f i‖ := norm_sum_le S (fun i ↦ w i * f i)
  have hcs : (∑ i ∈ S, ‖w i * f i‖) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, ‖w i * f i‖ ^ 2 := by
    simpa [one_mul, Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖w i * f i‖))
  calc
    ‖∑ i : ι, w i * f i‖ ^ 2 = ‖∑ i ∈ S, w i * f i‖ ^ 2 := by rw [hsum_eq]
    _ ≤ (∑ i ∈ S, ‖w i * f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (S.card : ℝ) * ∑ i ∈ S, ‖w i * f i‖ ^ 2 := hcs
    _ = (S.card : ℝ) * ∑ i : ι, ‖w i * f i‖ ^ 2 := by rw [hsq_eq]

/-- Normalized proportion form of the Cauchy–Schwarz nonvanishing bound: when the second moment
$\sum_i \|w_i f_i\|^2$ is strictly positive, the mollified moment ratio is bounded above by the
nonvanishing proportion $|\{i : f_i \ne 0\}| / |\iota|$. -/
theorem mollified_ratio_le_nonvanishing_proportion {ι : Type*} [Fintype ι]
    (f w : ι → ℂ) [DecidablePred fun i : ι ↦ f i ≠ 0]
    (hpos : 0 < ∑ i : ι, ‖w i * f i‖ ^ 2) :
    (‖((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ i : ι, w i * f i‖ ^ 2) /
        ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w i * f i‖ ^ 2) ≤
      ((Finset.univ.filter fun i : ι ↦ f i ≠ 0).card : ℝ) / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    by_contra hle
    push Not at hle
    have hzero : Fintype.card ι = 0 := by
      have : (Fintype.card ι : ℝ) ≤ 0 := hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    simp at hpos
  have hcs := norm_sum_mul_sq_le_card_support_mul_sum_norm_sq f w
  have hnorm_smul :
      ‖((Fintype.card ι : ℝ)⁻¹ : ℂ) * ∑ i : ι, w i * f i‖ =
        (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, w i * f i‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_natCast]
  have hdenom_pos : 0 < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w i * f i‖ ^ 2 :=
    mul_pos (inv_pos.mpr hcard_pos) hpos
  rw [hnorm_smul, mul_pow, div_le_div_iff₀ hdenom_pos hcard_pos]
  calc
    ((Fintype.card ι : ℝ)⁻¹ ^ 2 * ‖∑ i : ι, w i * f i‖ ^ 2) * (Fintype.card ι : ℝ)
        = (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, w i * f i‖ ^ 2 := by
            field_simp [hcard_pos.ne']
    _ ≤ (Fintype.card ι : ℝ)⁻¹ *
          (((Finset.univ.filter fun i : ι ↦ f i ≠ 0).card : ℝ) * ∑ i : ι, ‖w i * f i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hcard_pos.le)
    _ = ((Finset.univ.filter fun i : ι ↦ f i ≠ 0).card : ℝ) *
          ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖w i * f i‖ ^ 2) := by ring

end CauchySchwarzNonvanishing

/-! ### Exact Algebraic Selberg Diagonalization over Squarefree Finsets -/

section SelbergDiagonalization

variable {P R : Type*} [DecidableEq P] [CommRing R]

/-- Selberg-shifted coefficient
$\widetilde{a}_b(A) = \sum_{\substack{F \in Q \\ A \cap F = \emptyset,\, A \cup F \in Q}}
a(A \cup F) \prod_{p \in F} b(p)$ over a finite family $Q$ of squarefree index sets. -/
def selbergShift (Q : Finset (Finset P)) (a : Finset P → R) (b_val : P → R) (A : Finset P) : R :=
  ∑ F ∈ Q.filter (fun F ↦ Disjoint A F ∧ A ∪ F ∈ Q), a (A ∪ F) * ∏ p ∈ F, b_val p

/-- Definitional equation for `AnalyticNumberTheory.selbergShift`. -/
lemma selbergShift_def (Q : Finset (Finset P)) (a : Finset P → R) (b_val : P → R) (A : Finset P) :
    selbergShift Q a b_val A =
      ∑ F ∈ Q.filter (fun F ↦ Disjoint A F ∧ A ∪ F ∈ Q), a (A ∪ F) * ∏ p ∈ F, b_val p := rfl

@[simp, grind =]
lemma selbergShift_empty (a : Finset P → R) (b_val : P → R) (A : Finset P) :
    selbergShift (∅ : Finset (Finset P)) a b_val A = 0 := by
  simp [selbergShift_def]

@[simp, grind =]
lemma selbergShift_zero (Q : Finset (Finset P)) (b_val : P → R) (A : Finset P) :
    selbergShift Q (0 : Finset P → R) b_val A = 0 := by
  simp [selbergShift_def]

/-- Selberg-inverted mollifier coefficient
$\lambda_c(\xi_0; q) = \sum_{\substack{F \in Q \\ q \cap F = \emptyset,\, q \cup F \in Q}}
(-1)^{|F|} \bigl(\prod_{p \in F} c(p)\bigr) \xi_0(q \cup F)$. -/
def selbergCoeff (Q : Finset (Finset P)) (ξ₀ : Finset P → R) (c_val : P → R) (q : Finset P) : R :=
  ∑ F ∈ Q.filter (fun F ↦ Disjoint q F ∧ q ∪ F ∈ Q),
    (-1 : R) ^ F.card * (∏ p ∈ F, c_val p) * ξ₀ (q ∪ F)

/-- Definitional equation for `AnalyticNumberTheory.selbergCoeff`. -/
lemma selbergCoeff_def (Q : Finset (Finset P)) (ξ₀ : Finset P → R) (c_val : P → R)
    (q : Finset P) :
    selbergCoeff Q ξ₀ c_val q =
      ∑ F ∈ Q.filter (fun F ↦ Disjoint q F ∧ q ∪ F ∈ Q),
        (-1 : R) ^ F.card * (∏ p ∈ F, c_val p) * ξ₀ (q ∪ F) := rfl

@[simp, grind =]
lemma selbergCoeff_empty (ξ₀ : Finset P → R) (c_val : P → R) (q : Finset P) :
    selbergCoeff (∅ : Finset (Finset P)) ξ₀ c_val q = 0 := by
  simp [selbergCoeff_def]

@[simp, grind =]
lemma selbergCoeff_zero (Q : Finset (Finset P)) (c_val : P → R) (q : Finset P) :
    selbergCoeff Q (0 : Finset P → R) c_val q = 0 := by
  simp [selbergCoeff_def]

private lemma selbergShift_eq_sum_superset {Q : Finset (Finset P)}
    (hQ : ∀ ⦃A B : Finset P⦄, A ⊆ B → B ∈ Q → A ∈ Q)
    (a : Finset P → R) (b_val : P → R) (A : Finset P) :
    selbergShift Q a b_val A =
      ∑ q ∈ Q.filter (fun q ↦ A ⊆ q), a q * ∏ p ∈ q \ A, b_val p := by
  rw [selbergShift_def]
  refine Finset.sum_bij (fun F _ ↦ A ∪ F) ?_ ?_ ?_ ?_
  · intro F hF
    simp only [Finset.mem_filter] at hF ⊢
    exact ⟨hF.2.2, Finset.subset_union_left⟩
  · intro F₁ hF₁ F₂ hF₂ hEq
    simp only [Finset.mem_filter] at hF₁ hF₂
    have h1 := congrArg (fun S ↦ S \ A) hEq
    simpa only [Finset.union_sdiff_cancel_left hF₁.2.1,
      Finset.union_sdiff_cancel_left hF₂.2.1] using h1
  · intro q hq
    simp only [Finset.mem_filter] at hq
    refine ⟨q \ A, ?_, Finset.union_sdiff_of_subset hq.2⟩
    simp only [Finset.mem_filter]
    exact ⟨hQ Finset.sdiff_subset hq.1, Finset.disjoint_sdiff,
      by rw [Finset.union_sdiff_of_subset hq.2]; exact hq.1⟩
  · intro F hF
    simp only [Finset.mem_filter] at hF
    rw [Finset.union_sdiff_cancel_left hF.2.1]

private lemma prod_sdiff_mul_prod_sdiff {q₁ q₂ A : Finset P} (h1 : A ⊆ q₁) (h2 : A ⊆ q₂)
    (b_val : P → R) :
    (∏ p ∈ q₁ \ A, b_val p) * (∏ p ∈ q₂ \ A, b_val p) =
      (∏ p ∈ symmDiff q₁ q₂, b_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2) := by
  have hsplit1 : q₁ \ A = (q₁ \ q₂) ∪ ((q₁ ∩ q₂) \ A) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ⟨hp1, hpA⟩
      by_cases hp2 : p ∈ q₂
      · exact Or.inr ⟨⟨hp1, hp2⟩, hpA⟩
      · exact Or.inl ⟨hp1, hp2⟩
    · rintro (⟨hp1, hp2⟩ | ⟨⟨hp1, _⟩, hpA⟩)
      · exact ⟨hp1, fun hpA ↦ hp2 (h2 hpA)⟩
      · exact ⟨hp1, hpA⟩
  have hdisj1 : Disjoint (q₁ \ q₂) ((q₁ ∩ q₂) \ A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hp1 hp2
    exact hp1.2 hp2.1.2
  have hsplit2 : q₂ \ A = (q₂ \ q₁) ∪ ((q₁ ∩ q₂) \ A) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · intro ⟨hp2, hpA⟩
      by_cases hp1 : p ∈ q₁
      · exact Or.inr ⟨⟨hp1, hp2⟩, hpA⟩
      · exact Or.inl ⟨hp2, hp1⟩
    · rintro (⟨hp2, hp1⟩ | ⟨⟨_, hp2⟩, hpA⟩)
      · exact ⟨hp2, fun hpA ↦ hp1 (h1 hpA)⟩
      · exact ⟨hp2, hpA⟩
  have hdisj2 : Disjoint (q₂ \ q₁) ((q₁ ∩ q₂) \ A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hp1 hp2
    exact hp1.2 hp2.1.1
  have hsymm : symmDiff q₁ q₂ = (q₁ \ q₂) ∪ (q₂ \ q₁) := rfl
  have hdisjSymm : Disjoint (q₁ \ q₂) (q₂ \ q₁) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_sdiff] at hp1 hp2
    exact hp1.2 hp2.1
  rw [hsplit1, hsplit2, Finset.prod_union hdisj1, Finset.prod_union hdisj2, hsymm,
    Finset.prod_union hdisjSymm]
  have hsq : (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p) =
      ∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ (sq (b_val p)).symm
  calc
    (∏ p ∈ q₁ \ q₂, b_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p) *
        ((∏ p ∈ q₂ \ q₁, b_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p))
        = ((∏ p ∈ q₁ \ q₂, b_val p) * (∏ p ∈ q₂ \ q₁, b_val p)) *
          ((∏ p ∈ (q₁ ∩ q₂) \ A, b_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p)) := by ring
    _ = ((∏ p ∈ q₁ \ q₂, b_val p) * (∏ p ∈ q₂ \ q₁, b_val p)) *
          (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2) := by rw [hsq]

private lemma sum_powerset_prod_mul_prod_sdiff (S : Finset P) (f g : P → R) :
    ∑ A ∈ S.powerset, (∏ p ∈ A, f p) * (∏ p ∈ S \ A, g p) = ∏ p ∈ S, (f p + g p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.prod_insert hx, add_mul, ← ih]
        have h1 : ∑ A ∈ s.powerset, (∏ p ∈ A, f p) * ∏ p ∈ insert x s \ A, g p =
            g x * ∑ A ∈ s.powerset, (∏ p ∈ A, f p) * ∏ p ∈ s \ A, g p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
          have hsdiff : insert x s \ A = insert x (s \ A) := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hys, hyA⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hys, hyA⟩
            · rintro (rfl | ⟨hys, hyA⟩)
              · exact ⟨Or.inl rfl, hxA⟩
              · exact ⟨Or.inr hys, hyA⟩
          rw [hsdiff, Finset.prod_insert (by simp [hx])]
          ring
        have h2 : ∑ A ∈ s.powerset.image (insert x),
              (∏ p ∈ A, f p) * ∏ p ∈ insert x s \ A, g p =
            f x * ∑ A ∈ s.powerset, (∏ p ∈ A, f p) * ∏ p ∈ s \ A, g p := by
          rw [Finset.sum_image, Finset.mul_sum]
          · refine Finset.sum_congr rfl fun A hA ↦ ?_
            have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
            have hsdiff : insert x s \ insert x A = s \ A := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
              constructor
              · rintro ⟨rfl | hys, hyx, hyA⟩
                · exact (hyx rfl).elim
                · exact ⟨hys, hyA⟩
              · rintro ⟨hys, hyA⟩
                exact ⟨Or.inr hys, fun h ↦ hx (h ▸ hys), hyA⟩
            rw [Finset.prod_insert hxA, hsdiff]
            ring
          · intro A hA B hB hEq
            have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
            have hxB : x ∉ B := fun h ↦ hx (Finset.mem_powerset.mp hB h)
            have := congrArg (fun T ↦ T.erase x) hEq
            simpa only [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
        rw [h1, h2, add_comm]
      · rw [Finset.disjoint_left]
        intro A hA1 hA2
        rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

/-- Shifted Selberg diagonalization identity over any downward-closed family $Q$ of finite sets:
$\sum_{A \in Q} \bigl(\prod_{p \in A} h(p)\bigr)\,\widetilde{a}_b(A)^2 =
\sum_{q_1, q_2 \in Q} a(q_1) a(q_2) \bigl(\prod_{p \in q_1 \triangle q_2} b(p)\bigr)
\bigl(\prod_{p \in q_1 \cap q_2} (b(p)^2 + h(p))\bigr)$. -/
theorem sum_selbergShift_sq_eq_double_sum {Q : Finset (Finset P)}
    (hQ : ∀ ⦃A B : Finset P⦄, A ⊆ B → B ∈ Q → A ∈ Q)
    (a : Finset P → R) (b_val h_val : P → R) :
    ∑ A ∈ Q, (∏ p ∈ A, h_val p) * (selbergShift Q a b_val A) ^ 2 =
      ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
        a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
          (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p)) := by
  have hexpand : ∀ A ∈ Q,
      (∏ p ∈ A, h_val p) * (selbergShift Q a b_val A) ^ 2 =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          if A ⊆ q₁ ∩ q₂ then
            a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
              ((∏ p ∈ A, h_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2))
          else 0 := by
    intro A _
    rw [selbergShift_eq_sum_superset hQ, sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    by_cases h1 : A ⊆ q₁
    · rw [ite_eq_left h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
      by_cases h2 : A ⊆ q₂
      · rw [ite_eq_left h2, ite_eq_left (Finset.subset_inter h1 h2)]
        have hp := prod_sdiff_mul_prod_sdiff h1 h2 b_val
        calc
          (∏ p ∈ A, h_val p) * ((a q₁ * ∏ p ∈ q₁ \ A, b_val p) * (a q₂ * ∏ p ∈ q₂ \ A, b_val p))
              = a q₁ * a q₂ * ((∏ p ∈ A, h_val p) *
                  ((∏ p ∈ q₁ \ A, b_val p) * (∏ p ∈ q₂ \ A, b_val p))) := by ring
          _ = a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
                ((∏ p ∈ A, h_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2)) := by
                  rw [hp]; ring
      · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (h.trans Finset.inter_subset_right))]
    · rw [ite_eq_right h1]
      symm
      refine Finset.sum_eq_zero fun q₂ _ ↦ ?_
      rw [ite_eq_right (fun h ↦ h1 (h.trans Finset.inter_subset_left))]
  calc
    ∑ A ∈ Q, (∏ p ∈ A, h_val p) * (selbergShift Q a b_val A) ^ 2
        = ∑ A ∈ Q, ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
            if A ⊆ q₁ ∩ q₂ then
              a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
                ((∏ p ∈ A, h_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2))
            else 0 := Finset.sum_congr rfl hexpand
    _ = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ∑ A ∈ Q,
          if A ⊆ q₁ ∩ q₂ then
            a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
              ((∏ p ∈ A, h_val p) * (∏ p ∈ (q₁ ∩ q₂) \ A, b_val p ^ 2))
          else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_comm
    _ = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q,
          a q₁ * a q₂ * (∏ p ∈ symmDiff q₁ q₂, b_val p) *
            (∏ p ∈ q₁ ∩ q₂, (b_val p ^ 2 + h_val p)) := by
            refine Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hfilt : Q.filter (fun A ↦ A ⊆ q₁ ∩ q₂) = (q₁ ∩ q₂).powerset := by
              ext A
              simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨hQ (h.trans Finset.inter_subset_left) hq₁, h⟩⟩
            rw [hfilt, sum_powerset_prod_mul_prod_sdiff]
            congr 1
            refine Finset.prod_congr rfl fun p _ ↦ add_comm _ _

/-- Möbius shift-inversion formula over any downward-closed family $Q$:
$\widetilde{\lambda_c(\xi_0)}_b(A) = \sum_{L \in Q,\, A \cap L = \emptyset,\, A \cup L \in Q}
\xi_0(A \cup L) \prod_{p \in L} (b(p) - c(p))$. -/
theorem selbergShift_selbergCoeff {Q : Finset (Finset P)}
    (hQ : ∀ ⦃A B : Finset P⦄, A ⊆ B → B ∈ Q → A ∈ Q)
    (ξ₀ : Finset P → R) (b_val c_val : P → R) (A : Finset P) :
    selbergShift Q (selbergCoeff Q ξ₀ c_val) b_val A =
      ∑ L ∈ Q.filter (fun L ↦ Disjoint A L ∧ A ∪ L ∈ Q),
        ξ₀ (A ∪ L) * ∏ p ∈ L, (b_val p - c_val p) := by
  have hcoeff_eq : ∀ q : Finset P,
      selbergCoeff Q ξ₀ c_val q =
        ∑ S ∈ Q.filter (fun S ↦ q ⊆ S),
          ξ₀ S * ∏ p ∈ S \ q, (-c_val p) := by
    intro q
    rw [selbergCoeff_def]
    refine Finset.sum_bij (fun F _ ↦ q ∪ F) ?_ ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter] at hF ⊢
      exact ⟨hF.2.2, Finset.subset_union_left⟩
    · intro F₁ hF₁ F₂ hF₂ hEq
      simp only [Finset.mem_filter] at hF₁ hF₂
      have h1 := congrArg (fun T ↦ T \ q) hEq
      simpa only [Finset.union_sdiff_cancel_left hF₁.2.1,
        Finset.union_sdiff_cancel_left hF₂.2.1] using h1
    · intro S hS
      simp only [Finset.mem_filter] at hS
      refine ⟨S \ q, ?_, Finset.union_sdiff_of_subset hS.2⟩
      simp only [Finset.mem_filter]
      exact ⟨hQ Finset.sdiff_subset hS.1, Finset.disjoint_sdiff,
        by rw [Finset.union_sdiff_of_subset hS.2]; exact hS.1⟩
    · intro F hF
      simp only [Finset.mem_filter] at hF
      rw [Finset.union_sdiff_cancel_left hF.2.1, Finset.prod_neg]
      ring
  have hrhs_eq :
      ∑ L ∈ Q.filter (fun L ↦ Disjoint A L ∧ A ∪ L ∈ Q),
          ξ₀ (A ∪ L) * ∏ p ∈ L, (b_val p - c_val p) =
        ∑ S ∈ Q.filter (fun S ↦ A ⊆ S), ξ₀ S * ∏ p ∈ S \ A, (b_val p - c_val p) :=
    selbergShift_eq_sum_superset hQ ξ₀ (fun p ↦ b_val p - c_val p) A
  rw [selbergShift_eq_sum_superset hQ, hrhs_eq]
  simp_rw [hcoeff_eq, Finset.sum_mul, Finset.sum_filter]
  have hpush :
      ∑ q ∈ Q, (if A ⊆ q then
          ∑ S ∈ Q, (if q ⊆ S then (ξ₀ S * ∏ p ∈ S \ q, -c_val p) * ∏ p ∈ q \ A, b_val p else 0)
        else 0) =
        ∑ q ∈ Q, ∑ S ∈ Q,
          if A ⊆ q then
            if q ⊆ S then (ξ₀ S * ∏ p ∈ S \ q, -c_val p) * ∏ p ∈ q \ A, b_val p else 0
          else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  rw [hpush, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  by_cases hAS : A ⊆ S
  · rw [ite_eq_left hAS]
    have hinner : ∑ q ∈ Q,
        (if A ⊆ q then
          if q ⊆ S then (ξ₀ S * ∏ p ∈ S \ q, (-c_val p)) * ∏ p ∈ q \ A, b_val p else 0
        else 0) =
        ξ₀ S * ∑ T ∈ (S \ A).powerset,
          (∏ p ∈ T, b_val p) * ∏ p ∈ (S \ A) \ T, (-c_val p) := by
      rw [Finset.mul_sum]
      have hcond : ∀ q ∈ Q,
          (if A ⊆ q then
            if q ⊆ S then (ξ₀ S * ∏ p ∈ S \ q, (-c_val p)) * ∏ p ∈ q \ A, b_val p else 0
          else 0) =
          if A ⊆ q ∧ q ⊆ S then
            ξ₀ S * ((∏ p ∈ q \ A, b_val p) * ∏ p ∈ S \ q, (-c_val p))
          else 0 := by
        intro q _
        by_cases h1 : A ⊆ q <;> by_cases h2 : q ⊆ S <;>
          simp [h1, h2, mul_comm, mul_left_comm]
      rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter]
      refine Finset.sum_bij (fun q _ ↦ q \ A) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hq ⊢
        exact Finset.sdiff_subset_sdiff hq.2.2 le_rfl
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [Finset.mem_filter] at hq₁ hq₂
        have := congrArg (fun T ↦ A ∪ T) hEq
        simpa only [Finset.union_sdiff_of_subset hq₁.2.1,
          Finset.union_sdiff_of_subset hq₂.2.1] using this
      · intro T hT
        simp only [Finset.mem_powerset] at hT
        have hAT : A ∪ T ⊆ S := Finset.union_subset hAS (hT.trans Finset.sdiff_subset)
        have hdisj : Disjoint A T :=
          Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff
        refine ⟨A ∪ T, ?_, Finset.union_sdiff_cancel_left hdisj⟩
        simp only [Finset.mem_filter]
        exact ⟨hQ hAT hS, Finset.subset_union_left, hAT⟩
      · intro q hq
        simp only [Finset.mem_filter] at hq
        have hsdiff : (S \ A) \ (q \ A) = S \ q := by
          ext p
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hpS, hpA⟩, hnot⟩
            exact ⟨hpS, fun hpq ↦ hnot ⟨hpq, hpA⟩⟩
          · rintro ⟨hpS, hpq⟩
            exact ⟨⟨hpS, fun hpA ↦ hpq (hq.2.1 hpA)⟩, fun h ↦ hpq h.1⟩
        rw [hsdiff]
    rw [hinner, sum_powerset_prod_mul_prod_sdiff]
    congr 1
    refine Finset.prod_congr rfl fun p _ ↦ (sub_eq_add_neg _ _).symm
  · rw [ite_eq_right hAS]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases h1 : A ⊆ q
    · rw [ite_eq_left h1, ite_eq_right (fun h2 ↦ hAS (h1.trans h2))]
    · rw [ite_eq_right h1]

/-- Exact Möbius normalization: when $b = c$, `selbergShift` is a left inverse to
`selbergCoeff` on every $A \in Q$. -/
theorem selbergShift_selbergCoeff_self {Q : Finset (Finset P)}
    (hQ : ∀ ⦃A B : Finset P⦄, A ⊆ B → B ∈ Q → A ∈ Q)
    (ξ₀ : Finset P → R) (c_val : P → R) {A : Finset P} (hA : A ∈ Q) :
    selbergShift Q (selbergCoeff Q ξ₀ c_val) c_val A = ξ₀ A := by
  rw [selbergShift_selbergCoeff hQ ξ₀ c_val c_val A]
  have hempty : (∅ : Finset P) ∈ Q.filter (fun L ↦ Disjoint A L ∧ A ∪ L ∈ Q) := by
    simp only [Finset.mem_filter, Finset.disjoint_empty_right, Finset.union_empty, true_and]
    exact ⟨hQ (Finset.empty_subset A) hA, hA⟩
  rw [Finset.sum_eq_single (∅ : Finset P)]
  · simp
  · intro L _ hLne
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hLne
    have hprod : ∏ q ∈ L, (c_val q - c_val q) = 0 :=
      Finset.prod_eq_zero hp (sub_self (c_val p))
    rw [hprod, mul_zero]
  · intro hnot
    exact (hnot hempty).elim

end SelbergDiagonalization

/-! ### First-Moment Divisor Sum Identities -/

section DivisorSums

variable {P : Type*}

/-- Alternating powerset product identity:
$\sum_{F \subseteq A} (-1)^{|F|} \prod_{p \in F} (2\alpha_0(p)) =
\prod_{p \in A} (1 - 2\alpha_0(p))$. -/
theorem sum_powerset_neg_one_pow_prod (A : Finset P) (α₀ : P → ℝ) :
    ∑ F ∈ A.powerset, (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * α₀ p)) =
      ∏ p ∈ A, (1 - 2 * α₀ p) := by
  classical
  have h := sum_powerset_prod_mul_prod_sdiff A (fun p ↦ -(2 * α₀ p)) (fun _ ↦ (1 : ℝ))
  calc
    ∑ F ∈ A.powerset, (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * α₀ p))
        = ∑ F ∈ A.powerset, (∏ p ∈ F, -(2 * α₀ p)) * (∏ p ∈ A \ F, (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun F _ ↦ ?_
            rw [Finset.prod_neg, Finset.prod_const_one, mul_one]
    _ = ∏ p ∈ A, (-(2 * α₀ p) + 1) := h
    _ = ∏ p ∈ A, (1 - 2 * α₀ p) := Finset.prod_congr rfl fun p _ ↦ by ring

/-- Weighted alternating powerset divisor-sum identity: when $1 - 2\alpha_0(p) \ne 0$ for all
$p \in A$, the sum $\sum_{F \subseteq A} (-1)^{|F|} (\prod_{p \in F} 2\alpha_0(p))
\sum_{p \in F} L(p)$ equals $(\prod_{p \in A} (1 - 2\alpha_0(p)))
\sum_{p \in A} \frac{-2\alpha_0(p)}{1 - 2\alpha_0(p)} L(p)$. -/
theorem sum_powerset_neg_one_pow_prod_mul_sum (A : Finset P) (α₀ L : P → ℝ)
    (hα : ∀ p ∈ A, 1 - 2 * α₀ p ≠ 0) :
    ∑ F ∈ A.powerset, (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * α₀ p)) * (∑ p ∈ F, L p) =
      (∏ p ∈ A, (1 - 2 * α₀ p)) * ∑ p ∈ A, ((-2 * α₀ p) / (1 - 2 * α₀ p)) * L p := by
  classical
  have hswap :
      ∑ F ∈ A.powerset, (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * α₀ p)) * (∑ p ∈ F, L p) =
        ∑ p ∈ A, L p * ∑ F ∈ A.powerset.filter (fun F ↦ p ∈ F),
          (-1 : ℝ) ^ F.card * (∏ r ∈ F, (2 * α₀ r)) := by
    have h1 : ∀ F ∈ A.powerset,
        (-1 : ℝ) ^ F.card * (∏ r ∈ F, (2 * α₀ r)) * (∑ p ∈ F, L p) =
          ∑ p ∈ A,
            if p ∈ F then L p * ((-1 : ℝ) ^ F.card * (∏ r ∈ F, (2 * α₀ r))) else 0 := by
      intro F hF
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hF), Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hinner : ∑ F ∈ A.powerset.filter (fun F ↦ p ∈ F),
        (-1 : ℝ) ^ F.card * (∏ r ∈ F, (2 * α₀ r)) =
      (-2 * α₀ p) * ∏ r ∈ A.erase p, (1 - 2 * α₀ r) := by
    rw [← sum_powerset_neg_one_pow_prod (A.erase p) α₀, Finset.mul_sum]
    refine Finset.sum_bij (fun F _ ↦ F.erase p) ?_ ?_ ?_ ?_
    · intro F hF
      simp only [Finset.mem_filter, Finset.mem_powerset] at hF ⊢
      exact Finset.erase_subset_erase p hF.1
    · intro F₁ hF₁ F₂ hF₂ hEq
      simp only [Finset.mem_filter] at hF₁ hF₂
      have := congrArg (insert p) hEq
      simpa only [Finset.insert_erase hF₁.2, Finset.insert_erase hF₂.2] using this
    · intro G hG
      simp only [Finset.mem_powerset] at hG
      have hpG : p ∉ G := fun h ↦ (Finset.mem_erase.mp (hG h)).1 rfl
      refine ⟨insert p G, ?_, Finset.erase_insert hpG⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hp (hG.trans (Finset.erase_subset p A)),
        Finset.mem_insert_self p G⟩
    · intro F hF
      simp only [Finset.mem_filter] at hF
      have hpF : p ∈ F := hF.2
      have hcard : F.card = (F.erase p).card + 1 := (Finset.card_erase_add_one hpF).symm
      rw [hcard, pow_succ, ← Finset.mul_prod_erase F (fun r ↦ 2 * α₀ r) hpF]
      ring
  rw [hinner, ← Finset.mul_prod_erase A (fun r ↦ 1 - 2 * α₀ r) hp]
  have hne : 1 - 2 * α₀ p ≠ 0 := hα p hp
  field_simp [hne]

/-- Specialization of `sum_powerset_neg_one_pow_prod` to $\alpha_0(p) = q(p) / (q(p) + 1)$. -/
theorem sum_powerset_euler_ratio (A : Finset P) (q : P → ℝ) (hq : ∀ p ∈ A, q p + 1 ≠ 0) :
    ∑ F ∈ A.powerset, (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * (q p / (q p + 1)))) =
      ∏ p ∈ A, -((q p - 1) / (q p + 1)) := by
  rw [sum_powerset_neg_one_pow_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hne := hq p hp
  field_simp [hne]
  ring

/-- Specialization of `sum_powerset_neg_one_pow_prod_mul_sum` to $\alpha_0(p) = q(p) / (q(p) + 1)$,
recovering the exact Euler-factor divisor-sum coefficient $2 + 2 / (q(p) - 1)$. -/
theorem sum_powerset_euler_ratio_mul_sum (A : Finset P) (q L : P → ℝ)
    (hq1 : ∀ p ∈ A, q p - 1 ≠ 0) (hq2 : ∀ p ∈ A, q p + 1 ≠ 0) :
    ∑ F ∈ A.powerset,
        (-1 : ℝ) ^ F.card * (∏ p ∈ F, (2 * (q p / (q p + 1)))) * (∑ p ∈ F, L p) =
      (∏ p ∈ A, -((q p - 1) / (q p + 1))) * ∑ p ∈ A, (2 + 2 / (q p - 1)) * L p := by
  have hα : ∀ p ∈ A, 1 - 2 * (q p / (q p + 1)) ≠ 0 := by
    intro p hp
    have h1 := hq1 p hp
    have h2 := hq2 p hp
    have heq : 1 - 2 * (q p / (q p + 1)) = -((q p - 1) / (q p + 1)) := by
      field_simp [h2]; ring
    rw [heq]
    exact neg_ne_zero.mpr (div_ne_zero h1 h2)
  rw [sum_powerset_neg_one_pow_prod_mul_sum A (fun p ↦ q p / (q p + 1)) L hα]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have h2 := hq2 p hp
    field_simp [h2]
    ring
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h1 := hq1 p hp
    have h2 := hq2 p hp
    have hone : 1 - 2 * (q p / (q p + 1)) = (1 - q p) / (q p + 1) := by
      field_simp [h2]; ring
    have hneg1 : 1 - q p ≠ 0 := fun h ↦ h1 (by linarith)
    have hcoeff : (-2 * (q p / (q p + 1))) / (1 - 2 * (q p / (q p + 1))) = 2 + 2 / (q p - 1) := by
      rw [hone]
      field_simp [h1, h2, hneg1]
      ring
    rw [hcoeff]

end DivisorSums

/-! ### Refined Euler–Mascheroni Upper Bound -/

section EulerMascheroniBounds

private lemma log_add_half_sub_log_gt_inv (k : ℕ) (hk : 1 ≤ k) :
    1 / ((k : ℝ) + 1) < Real.log ((k : ℝ) + 1 + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) := by
  have hpos1 : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hpos2 : (0 : ℝ) < (k : ℝ) + 1 + 1 / 2 := by positivity
  have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set t : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have ht_pos : 0 < t := by positivity
  have ht_lt1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h1t : 1 + t = (2 * (k : ℝ) + 3) / (2 * ((k : ℝ) + 1)) := by
    dsimp [t]; field_simp [hposk.ne']; ring
  have h2t : 1 - t = (2 * (k : ℝ) + 1) / (2 * ((k : ℝ) + 1)) := by
    dsimp [t]; field_simp [hposk.ne']; ring
  have hratio : ((k : ℝ) + 1 + 1 / 2) / ((k : ℝ) + 1 / 2) = (1 + t) / (1 - t) := by
    rw [h1t, h2t]
    have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos1.ne', hne1, hne2]
    ring
  have hsum : ∑ i ∈ Finset.range 2, t ^ (2 * i + 1) / (2 * i + 1) ≤
      1 / 2 * Real.log ((1 + t) / (1 - t)) :=
    Real.sum_range_le_log_div ht_pos.le ht_lt1 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have ht3 : 0 < t ^ (2 * 1 + 1) / (2 * (1 : ℝ) + 1) := by positivity
  have hstrict : t < 1 / 2 * Real.log ((1 + t) / (1 - t)) := by
    have hsum' : t + t ^ (2 * 1 + 1) / (2 * (1 : ℝ) + 1) ≤
        1 / 2 * Real.log ((1 + t) / (1 - t)) := by
      simpa using hsum
    linarith
  have hdouble : 1 / ((k : ℝ) + 1) = 2 * t := by
    dsimp [t]
    field_simp [hposk.ne']
  rw [← Real.log_div hpos2.ne' hpos1.ne', hratio, hdouble]
  linarith

private lemma antitone_harmonic_sub_log_add_half :
    ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
      (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) ≤
        (harmonic m : ℝ) - Real.log ((m : ℝ) + 1 / 2) := by
  intro m n hm hmn
  induction hmn with
  | refl => exact le_rfl
  | @step k hk ih =>
      have hk1 : 1 ≤ k := le_trans hm hk
      have hstep := log_add_half_sub_log_gt_inv k hk1
      have hharm : (harmonic (k + 1) : ℝ) = (harmonic k : ℝ) + 1 / ((k : ℝ) + 1) := by
        rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Nat.cast_add, Nat.cast_one,
          Rat.cast_add, Rat.cast_natCast, Rat.cast_one, one_div]
      change (harmonic (k + 1) : ℝ) - Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) ≤
        (harmonic m : ℝ) - Real.log ((m : ℝ) + 1 / 2)
      rw [hharm, Nat.cast_add, Nat.cast_one]
      linarith

/-- Refined upper bound $\gamma < H_n - \log(n + \tfrac{1}{2})$ for every integer $n \ge 1$,
obtained from strict concavity of $\log$ via the monotonicity of $H_n - \log(n + \tfrac{1}{2})$. -/
theorem eulerMascheroniConstant_lt_harmonic_sub_log_add_half {n : ℕ} (hn : 1 ≤ n) :
    Real.eulerMascheroniConstant < (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
  have hsucc : (harmonic (n + 1) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2) <
      (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2) := by
    have hstep := log_add_half_sub_log_gt_inv n hn
    have hharm : (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Nat.cast_add, Nat.cast_one,
        Rat.cast_add, Rat.cast_natCast, Rat.cast_one, one_div]
    rw [hharm, Nat.cast_add, Nat.cast_one]
    linarith
  have htend_diff :
      Filter.Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1 / 2) - Real.log (k : ℝ))
        Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_log_comp_add_sub_log (1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h1
  have htend :
      Filter.Tendsto (fun k : ℕ ↦ (harmonic k : ℝ) - Real.log ((k : ℝ) + 1 / 2))
        Filter.atTop (nhds Real.eulerMascheroniConstant) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦
        ((harmonic k : ℝ) - Real.log (k : ℝ)) -
          (Real.log ((k : ℝ) + 1 / 2) - Real.log (k : ℝ)))
        Filter.atTop (nhds (Real.eulerMascheroniConstant - 0)) :=
      Real.tendsto_harmonic_sub_log.sub htend_diff
    rw [sub_zero] at h0
    refine h0.congr (fun k ↦ ?_)
    ring
  have hle : Real.eulerMascheroniConstant ≤
      (harmonic (n + 1) : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
    exact antitone_harmonic_sub_log_add_half (by omega) hk
  exact lt_of_le_of_lt hle hsucc

end EulerMascheroniBounds

end AnalyticNumberTheory
