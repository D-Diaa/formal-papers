module

public import PaperLib.Algebra.Tropical.ValuedSubspace

import PaperLib.Algebra.Tropical.Valuation
import Mathlib.Data.Finsupp.Lex

/-!
# Valued Polynomial Weights, Cramer Basis Lifting, and Circuit Tropical Bases

Building on `PaperLib.Algebra.Tropical.ValuedSubspace`, this module constructs the valuation-
weighted Gauss valuation `AddValuation.polyValuedWeight` on multivariate polynomial rings, proves
its multiplicativity via lexicographic initial monomials, establishes minimum-weight Cramer basis
lifting modulo any linear subspace $R \le K^\iota$, and proves the valued circuit tropical basis
theorem for homogeneous linear ideals:

1. **Weighted Polynomial Valuations and Multiplicativity** (`AddValuation.polyValuedWeight`):
   combining an additive field valuation $v : K \to \mathbb{R} \cup \{\infty\}$ on coefficients
   with real variable weights $w : \iota \to \mathbb{R}$, satisfying non-Archimedean ultrametric
   subadditivity and exact multiplicativity `AddValuation.polyValuedWeight_mul` over finite
   variable sets.
2. **Minimum-Weight Cramer Basis Lifting** (`AddValuation.exists_valued_cramer_lift`):
   for any weight $w$ in the intersection of `AddValuation.valuedLinearBendingLocus v r` over
   nonzero $r \in R$, selecting a basis of $K^\iota / R$ minimizing $v(\det A_B) - \sum_a w_{B(a)}$
   and expanding via Cramer's rule constructs linear forms $b_j$ annihilating $I(R)$ whose
   $w$-weighted polynomial valuation equals $w_j$ for all $j \in \iota$.
3. **Circuit Tropical Basis Theorem for Homogeneous Linear Ideals**:
   `AddValuation.valuedIdealTropLocus_linearIdeal_eq_iInter` and
   `AddValuation.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits`, together with concrete
   positive and negative witnesses over $\mathbb{Q}^2$ and $\mathbb{Q}^3$.

## Main declarations

* `AddValuation.polyValuedWeight`, `AddValuation.polyValuedWeight_eq_top_iff`,
  `AddValuation.polyValuedWeight_add_ge_min`, `AddValuation.polyValuedWeight_C`,
  `AddValuation.polyValuedWeight_mul`, `AddValuation.polyValuedWeight_prod`,
  `AddValuation.polyValuedWeight_pow`: valuation-weighted polynomial Gauss valuation and its
  ultrametric and multiplicative laws.
* `AddValuation.exists_valued_cramer_lift`: minimum-weight Cramer basis lift annihilating the
  homogeneous linear forms of $R$ with prescribed variable weights.
* `AddValuation.valuedIdealTropLocus_linearIdeal_eq_iInter`,
  `AddValuation.valuedIdealTropLocus_linearIdeal_eq_iInter_circuits`: equality of the valued ideal
  tropicalization $\mathcal{T}_v(I(R))$ with the intersection of linear bending loci over nonzero
  elements of $R$ and over subspace circuits of $R$.
* `AddValuation.trivRatAddValuation`, `Submodule.diagSumRelVec3`,
  `AddValuation.exists_cramer_lift_diagSumRelVec3`,
  `AddValuation.staircase_notMem_valuedIdealTropLocus_diagSumRelVec3`: concrete witnesses over
  $\mathbb{Q}$.
-/

@[expose] public section

namespace AddValuation

section ValuedCramerBasisLift

variable {K : Type*} [Field K] {ι : Type*}

/-- Valuation on $K[X_i \mid i \in \iota]$ combining an additive field valuation
$v : K \to \mathbb{R} \cup \{\infty\}$ on coefficients with real variable weights
$w : \iota \to \mathbb{R}$. -/
noncomputable def polyValuedWeight (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p : MvPolynomial ι K) : WithTop ℝ :=
  if hp : p.support.Nonempty then
    p.support.inf' hp (polyMonomialVal v p w)
  else ⊤

/-- Defining formula for `AddValuation.polyValuedWeight`. -/
lemma polyValuedWeight_def (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ) (p : MvPolynomial ι K) :
    polyValuedWeight v w p =
      if hp : p.support.Nonempty then
        p.support.inf' hp (polyMonomialVal v p w)
      else ⊤ := rfl

/-- On a polynomial with nonempty support, `polyValuedWeight` is the finite infimum of
`polyMonomialVal` over `p.support`. -/
lemma polyValuedWeight_of_nonempty (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    {p : MvPolynomial ι K} (hp : p.support.Nonempty) :
    polyValuedWeight v w p = p.support.inf' hp (polyMonomialVal v p w) := by
  simp [polyValuedWeight, hp]

/-- On a polynomial with empty support, `polyValuedWeight` equals `⊤`. -/
lemma polyValuedWeight_of_not_nonempty (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    {p : MvPolynomial ι K} (hp : ¬ p.support.Nonempty) :
    polyValuedWeight v w p = ⊤ := by
  simp [polyValuedWeight, hp]

/-- The weighted polynomial valuation of `0` is `⊤`. -/
@[simp, grind =]
lemma polyValuedWeight_zero (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ) :
    polyValuedWeight v w 0 = ⊤ := by
  simp [polyValuedWeight]

/-- A multivariate polynomial $p \in K[X_i \mid i \in \iota]$ has infinite weighted valuation
$\mathrm{polyValuedWeight}(v, w, p) = \top$ if and only if $p = 0$. -/
lemma polyValuedWeight_eq_top_iff (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p : MvPolynomial ι K) :
    polyValuedWeight v w p = ⊤ ↔ p = 0 := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
    rw [polyValuedWeight_of_nonempty v w hne]
    simp only [hp, iff_false]
    rcases hne with ⟨α, hα⟩
    intro htop
    have hle := Finset.inf'_le (polyMonomialVal v p w) hα
    rw [htop, top_le_iff, polyMonomialVal_apply, WithTop.add_eq_top] at hle
    rcases hle with h1 | h2
    · exact MvPolynomial.mem_support_iff.mp hα (v.top_iff.mp h1)
    · exact WithTop.coe_ne_top h2

/-- Every monomial weighted valuation `polyMonomialVal v p w α` dominates
`polyValuedWeight v w p`. -/
lemma polyValuedWeight_le_polyMonomialVal (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p : MvPolynomial ι K) (α : ι →₀ ℕ) :
    polyValuedWeight v w p ≤ polyMonomialVal v p w α := by
  by_cases hα : α ∈ p.support
  · rw [polyValuedWeight_of_nonempty v w ⟨α, hα⟩]
    exact Finset.inf'_le _ hα
  · rw [polyMonomialVal_apply, MvPolynomial.notMem_support_iff.mp hα, v.map_zero,
      WithTop.top_add]
    exact le_top

/-- Ultrametric subadditivity of `AddValuation.polyValuedWeight` on $K[X_i \mid i \in \iota]$:
$\min(\mathrm{polyValuedWeight}(v, w, p), \mathrm{polyValuedWeight}(v, w, q)) \le
\mathrm{polyValuedWeight}(v, w, p + q)$. -/
lemma polyValuedWeight_add_ge_min (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p q : MvPolynomial ι K) :
    min (polyValuedWeight v w p) (polyValuedWeight v w q) ≤ polyValuedWeight v w (p + q) := by
  by_cases hpq : (p + q).support.Nonempty
  · rw [polyValuedWeight_of_nonempty v w hpq]
    refine Finset.le_inf' hpq _ fun α _ ↦ ?_
    rw [polyMonomialVal_apply]
    have hcoeff_add : (p + q).coeff α = p.coeff α + q.coeff α := rfl
    rw [hcoeff_add]
    have hmin : min (v (p.coeff α)) (v (q.coeff α)) ≤ v (p.coeff α + q.coeff α) :=
      v.map_add _ _
    have h1 := polyValuedWeight_le_polyMonomialVal v w p α
    have h2 := polyValuedWeight_le_polyMonomialVal v w q α
    rcases le_total (v (p.coeff α)) (v (q.coeff α)) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact le_trans (min_le_left _ _)
        (le_trans h1 (by rw [polyMonomialVal_apply]; exact add_le_add_left hmin _))
    · rw [min_eq_right hle] at hmin
      exact le_trans (min_le_right _ _)
        (le_trans h2 (by rw [polyMonomialVal_apply]; exact add_le_add_left hmin _))
  · rw [polyValuedWeight_of_not_nonempty v w hpq]
    exact le_top

/-- Finite-sum ultrametric lower bound for `AddValuation.polyValuedWeight`. -/
lemma polyValuedWeight_sum_ge (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K) {r : WithTop ℝ} :
    (∀ i ∈ s, r ≤ polyValuedWeight v w (f i)) → r ≤ polyValuedWeight v w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp
  | @insert a s ha ih =>
    intro h
    rw [Finset.sum_insert ha]
    exact le_trans (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
      (polyValuedWeight_add_ge_min v w (f a) (∑ i ∈ s, f i))

/-- On a constant polynomial $C(a) \in K[X_i \mid i \in \iota]$, `AddValuation.polyValuedWeight`
agrees with $v(a)$. -/
@[simp, grind =]
lemma polyValuedWeight_C (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ) (a : K) :
    polyValuedWeight v w (MvPolynomial.C a) = v a := by
  by_cases ha : a = 0
  · subst ha
    simp
  · classical
    have hsupp : (MvPolynomial.C a : MvPolynomial ι K).support = {0} := by
      ext α
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, Finset.mem_singleton]
      by_cases h0 : α = 0 <;> simp [h0, ha, eq_comm]
    have hne : (MvPolynomial.C a : MvPolynomial ι K).support.Nonempty := by simp [hsupp]
    rw [polyValuedWeight_of_nonempty v w hne]
    simp [hsupp, polyMonomialVal_apply]

section FiniteVariables

variable [Finite ι]

private lemma add_polyValuedWeight_le_mul (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p q : MvPolynomial ι K) :
    polyValuedWeight v w p + polyValuedWeight v w q ≤ polyValuedWeight v w (p * q) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hpq_ne : (p * q).support.Nonempty
  · rw [polyValuedWeight_of_nonempty v w hpq_ne]
    refine Finset.le_inf' hpq_ne _ fun γ _ ↦ ?_
    rw [polyMonomialVal_eq_fintype_sum, MvPolynomial.coeff_mul]
    have hterm : ∀ x ∈ Finset.antidiagonal γ,
        polyValuedWeight v w p + polyValuedWeight v w q ≤
          v (p.coeff x.1 * q.coeff x.2) + ((∑ i : ι, (γ i : ℝ) * w i : ℝ) : WithTop ℝ) := by
      rintro ⟨α, β⟩ hαβ
      have hsum_γ : (∑ i : ι, (γ i : ℝ) * w i) =
          (∑ i : ι, (α i : ℝ) * w i) + (∑ i : ι, (β i : ℝ) * w i) := by
        rw [← Finset.mem_antidiagonal.mp hαβ, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Nat.cast_add, add_mul]
      have h12 := add_le_add (polyValuedWeight_le_polyMonomialVal v w p α)
        (polyValuedWeight_le_polyMonomialVal v w q β)
      rw [polyMonomialVal_eq_fintype_sum, polyMonomialVal_eq_fintype_sum] at h12
      rw [v.map_mul, hsum_γ, WithTop.coe_add]
      calc polyValuedWeight v w p + polyValuedWeight v w q
        _ ≤ (v (p.coeff α) + ↑(∑ i, ↑(α i) * w i)) +
              (v (q.coeff β) + ↑(∑ i, ↑(β i) * w i)) := h12
        _ = v (p.coeff α) + v (q.coeff β) +
              (↑(∑ i, ↑(α i) * w i) + ↑(∑ i, ↑(β i) * w i)) := add_add_add_comm _ _ _ _
    have hsum_v : ∀ s : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)),
        (∀ x ∈ s, polyValuedWeight v w p + polyValuedWeight v w q ≤
          v (p.coeff x.1 * q.coeff x.2) + ((∑ i : ι, (γ i : ℝ) * w i : ℝ) : WithTop ℝ)) →
        polyValuedWeight v w p + polyValuedWeight v w q ≤
          v (∑ x ∈ s, p.coeff x.1 * q.coeff x.2) +
            ((∑ i : ι, (γ i : ℝ) * w i : ℝ) : WithTop ℝ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx]
        have hmin := v.map_add (p.coeff x.1 * q.coeff x.2)
          (∑ y ∈ s, p.coeff y.1 * q.coeff y.2)
        rcases le_total (v (p.coeff x.1 * q.coeff x.2))
          (v (∑ y ∈ s, p.coeff y.1 * q.coeff y.2)) with hle | hle
        · rw [min_eq_left hle] at hmin
          exact le_trans (hs x (Finset.mem_insert_self x s)) (add_le_add_left hmin _)
        · rw [min_eq_right hle] at hmin
          exact le_trans (ih fun y hy ↦ hs y (Finset.mem_insert_of_mem hy))
            (add_le_add_left hmin _)
    exact hsum_v _ hterm
  · rw [polyValuedWeight_of_not_nonempty v w hpq_ne]
    exact le_top

/-- Multiplicativity of `polyValuedWeight` on $K[X_i \mid i \in \iota]$ via lexicographic initial
monomials on `Fin (Fintype.card ι)`. -/
lemma polyValuedWeight_mul (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p q : MvPolynomial ι K) :
    polyValuedWeight v w (p * q) = polyValuedWeight v w p + polyValuedWeight v w q := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hp : p = 0
  · subst hp
    simp
  by_cases hq : q = 0
  · subst hq
    simp
  have hp_ne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  have hq_ne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
  have hp_top : polyValuedWeight v w p ≠ ⊤ := (polyValuedWeight_eq_top_iff v w p).not.mpr hp
  have hq_top : polyValuedWeight v w q ≠ ⊤ := (polyValuedWeight_eq_top_iff v w q).not.mpr hq
  have hge : polyValuedWeight v w p + polyValuedWeight v w q ≤ polyValuedWeight v w (p * q) :=
    add_polyValuedWeight_le_mul v w p q
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eExp : (ι →₀ ℕ) ≃+ (Fin (Fintype.card ι) →₀ ℕ) := Finsupp.domCongr eι
  let S_p := p.support.filter (fun α ↦ polyMonomialVal v p w α = polyValuedWeight v w p)
  let S_q := q.support.filter (fun β ↦ polyMonomialVal v q w β = polyValuedWeight v w q)
  have hSp_ne : S_p.Nonempty := by
    rcases Finset.exists_mem_eq_inf' hp_ne (polyMonomialVal v p w) with ⟨α, hα, heq⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, by rw [polyValuedWeight_of_nonempty v w hp_ne, heq]⟩⟩
  have hSq_ne : S_q.Nonempty := by
    rcases Finset.exists_mem_eq_inf' hq_ne (polyMonomialVal v q w) with ⟨β, hβ, heq⟩
    exact ⟨β, Finset.mem_filter.mpr ⟨hβ, by rw [polyValuedWeight_of_nonempty v w hq_ne, heq]⟩⟩
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    Finset.exists_min_image S_p (fun α ↦ toLex (eExp α)) hSp_ne
  obtain ⟨β₀, hβ₀_mem, hβ₀_min⟩ :=
    Finset.exists_min_image S_q (fun β ↦ toLex (eExp β)) hSq_ne
  rcases Finset.mem_filter.mp hα₀_mem with ⟨hα₀_supp, hα₀_val⟩
  rcases Finset.mem_filter.mp hβ₀_mem with ⟨hβ₀_supp, hβ₀_val⟩
  let γ₀ := α₀ + β₀
  have hstrict : ∀ x ∈ Finset.antidiagonal γ₀, x ≠ (α₀, β₀) →
      polyValuedWeight v w p + polyValuedWeight v w q <
        v (p.coeff x.1 * q.coeff x.2) + ((∑ i : ι, (γ₀ i : ℝ) * w i : ℝ) : WithTop ℝ) := by
    rintro ⟨α, β⟩ hαβ hne_pair
    have hsum_γ : (∑ i : ι, (γ₀ i : ℝ) * w i) =
        (∑ i : ι, (α i : ℝ) * w i) + (∑ i : ι, (β i : ℝ) * w i) := by
      rw [← Finset.mem_antidiagonal.mp hαβ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Nat.cast_add, add_mul]
    have h1 := polyValuedWeight_le_polyMonomialVal v w p α
    have h2 := polyValuedWeight_le_polyMonomialVal v w q β
    have hnot_both : ¬ (polyMonomialVal v p w α = polyValuedWeight v w p ∧
        polyMonomialVal v q w β = polyValuedWeight v w q) := by
      rintro ⟨heq1, heq2⟩
      have hα_supp : α ∈ p.support := by
        by_contra hns
        rw [polyMonomialVal_apply, MvPolynomial.notMem_support_iff.mp hns, v.map_zero,
          WithTop.top_add] at heq1
        exact hp_top heq1.symm
      have hβ_supp : β ∈ q.support := by
        by_contra hns
        rw [polyMonomialVal_apply, MvPolynomial.notMem_support_iff.mp hns, v.map_zero,
          WithTop.top_add] at heq2
        exact hq_top heq2.symm
      have hα_le := hα₀_min α (Finset.mem_filter.mpr ⟨hα_supp, heq1⟩)
      have hβ_le := hβ₀_min β (Finset.mem_filter.mpr ⟨hβ_supp, heq2⟩)
      have hsum_lex : toLex (eExp α₀) + toLex (eExp β₀) = toLex (eExp α) + toLex (eExp β) := by
        have h_add : α₀ + β₀ = α + β := (Finset.mem_antidiagonal.mp hαβ).symm
        change toLex (eExp α₀ + eExp β₀) = toLex (eExp α + eExp β)
        rw [← eExp.map_add, ← eExp.map_add, h_add]
      have hα_eq_lex : toLex (eExp α₀) = toLex (eExp α) := by
        by_contra hne_a
        have hlt_a : toLex (eExp α₀) < toLex (eExp α) := lt_of_le_of_ne hα_le hne_a
        exact (ne_of_lt (add_lt_add_of_lt_of_le hlt_a hβ_le)) hsum_lex
      have hα_eq : α₀ = α := eExp.injective (ofLex_inj.mp hα_eq_lex)
      subst hα_eq
      have hβ_eq : β₀ = β := add_left_cancel (Finset.mem_antidiagonal.mp hαβ).symm
      subst hβ_eq
      exact hne_pair rfl
    cases hvp : polyValuedWeight v w p with
    | top => exact (hp_top hvp).elim
    | coe vp =>
      cases hvq : polyValuedWeight v w q with
      | top => exact (hq_top hvq).elim
      | coe vq =>
        rw [hvp] at h1 hnot_both
        rw [hvq] at h2 hnot_both
        have hlt_sum : (vp : WithTop ℝ) + (vq : WithTop ℝ) <
            polyMonomialVal v p w α + polyMonomialVal v q w β := by
          cases hm1 : polyMonomialVal v p w α with
          | top => simp
          | coe m1 =>
            cases hm2 : polyMonomialVal v q w β with
            | top => simp
            | coe m2 =>
              rw [hm1] at h1 hnot_both
              rw [hm2] at h2 hnot_both
              rw [WithTop.coe_le_coe] at h1 h2
              rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe]
              have hne_both : ¬ (m1 = vp ∧ m2 = vq) := fun ⟨e1, e2⟩ ↦
                hnot_both ⟨congr_arg WithTop.some e1, congr_arg WithTop.some e2⟩
              by_contra hge_m
              exact hne_both ⟨by linarith, by linarith⟩
        rw [polyMonomialVal_eq_fintype_sum, polyMonomialVal_eq_fintype_sum] at hlt_sum
        rw [v.map_mul, hsum_γ, WithTop.coe_add]
        calc (vp : WithTop ℝ) + (vq : WithTop ℝ)
          _ < (v (p.coeff α) + ↑(∑ i, ↑(α i) * w i)) +
                (v (q.coeff β) + ↑(∑ i, ↑(β i) * w i)) := hlt_sum
          _ = v (p.coeff α) + v (q.coeff β) +
                (↑(∑ i, ↑(α i) * w i) + ↑(∑ i, ↑(β i) * w i)) := add_add_add_comm _ _ _ _
  have hmem_anti : (α₀, β₀) ∈ Finset.antidiagonal γ₀ := Finset.mem_antidiagonal.mpr rfl
  have hval_0 : v (p.coeff α₀ * q.coeff β₀) + ((∑ i : ι, (γ₀ i : ℝ) * w i : ℝ) : WithTop ℝ) =
      polyValuedWeight v w p + polyValuedWeight v w q := by
    have hsum_γ : (∑ i : ι, (γ₀ i : ℝ) * w i) =
        (∑ i : ι, (α₀ i : ℝ) * w i) + (∑ i : ι, (β₀ i : ℝ) * w i) := by
      simp [γ₀, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [v.map_mul, hsum_γ, WithTop.coe_add, ← hα₀_val, ← hβ₀_val, polyMonomialVal_eq_fintype_sum,
      polyMonomialVal_eq_fintype_sum]
    exact add_add_add_comm _ _ _ _
  have hsum_eq := v.map_sum_eq_of_lt (f := fun x : (ι →₀ ℕ) × (ι →₀ ℕ) ↦
    p.coeff x.1 * q.coeff x.2) hmem_anti fun x hx hne ↦ by
    have hst := hstrict x hx hne
    rw [← hval_0] at hst
    cases hv0 : v (p.coeff α₀ * q.coeff β₀) with
    | top =>
      exfalso
      have h0 : p.coeff α₀ * q.coeff β₀ ≠ 0 :=
        mul_ne_zero (MvPolynomial.mem_support_iff.mp hα₀_supp)
          (MvPolynomial.mem_support_iff.mp hβ₀_supp)
      exact v.ne_top_iff.mpr h0 hv0
    | coe c0 =>
      cases hvx : v (p.coeff x.1 * q.coeff x.2) with
      | top => exact WithTop.coe_lt_top c0
      | coe cx =>
        rw [hv0, hvx, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_lt_coe] at hst
        rw [WithTop.coe_lt_coe]
        linarith
  have hcoeff_γ₀ : v ((p * q).coeff γ₀) + ((∑ i : ι, (γ₀ i : ℝ) * w i : ℝ) : WithTop ℝ) =
      polyValuedWeight v w p + polyValuedWeight v w q := by
    rw [MvPolynomial.coeff_mul, hsum_eq, hval_0]
  have hle : polyValuedWeight v w (p * q) ≤ polyValuedWeight v w p + polyValuedWeight v w q := by
    rw [← hcoeff_γ₀, ← polyMonomialVal_eq_fintype_sum]
    exact polyValuedWeight_le_polyMonomialVal v w (p * q) γ₀
  exact le_antisymm hle hge

/-- Over a finite variable index type $\iota$, the weighted polynomial valuation of $1$ is $0$. -/
@[simp, grind =]
lemma polyValuedWeight_one (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ) :
    polyValuedWeight v w 1 = 0 := by
  have h1 : (1 : MvPolynomial ι K) ≠ 0 := one_ne_zero
  have hmul := polyValuedWeight_mul v w 1 1
  rw [one_mul] at hmul
  cases h : polyValuedWeight v w 1 with
  | top => exact (h1 ((polyValuedWeight_eq_top_iff v w 1).mp h)).elim
  | coe c =>
    rw [h, ← WithTop.coe_add, WithTop.coe_eq_coe] at hmul
    exact congr_arg WithTop.some (by linarith)

/-- Over a finite variable index type $\iota$, `AddValuation.polyValuedWeight` converts finite
products in $K[X_i \mid i \in \iota]$ into sums. -/
lemma polyValuedWeight_prod (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    {α : Type*} (s : Finset α) (f : α → MvPolynomial ι K) :
    polyValuedWeight v w (∏ i ∈ s, f i) = ∑ i ∈ s, polyValuedWeight v w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, polyValuedWeight_mul, ih]

/-- Over a finite variable index type $\iota$, `AddValuation.polyValuedWeight` satisfies
$\mathrm{polyValuedWeight}(v, w, p^n) = n \cdot \mathrm{polyValuedWeight}(v, w, p)$ for every
$n \in \mathbb{N}$. -/
lemma polyValuedWeight_pow (v : AddValuation K (WithTop ℝ)) (w : ι → ℝ)
    (p : MvPolynomial ι K) (n : ℕ) :
    polyValuedWeight v w (p ^ n) = n • polyValuedWeight v w p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', polyValuedWeight_mul, ih, succ_nsmul']

private lemma exists_finset_basis_of_span_cols {k : ℕ} (A : Matrix (Fin k) ι K)
    (hcol : Submodule.span K (Set.range A.col) = ⊤) :
    ∃ f₀ : Fin k → ι, (A.submatrix id f₀).det ≠ 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have haux : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      ∃ B : Finset ι, B ⊆ S ∧ LinearIndepOn K A.col (B : Set ι) ∧
        Submodule.span K (A.col '' (S : Set ι)) ≤ Submodule.span K (A.col '' (B : Set ι)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hcard
      by_cases hS : S.Nonempty
      · obtain ⟨j₀, hj₀S⟩ := hS
        have hlt : (S.erase j₀).card < n := hcard ▸ Finset.card_erase_lt_of_mem hj₀S
        obtain ⟨B', hB'S, hli', hsp'⟩ := ih (S.erase j₀).card hlt (S.erase j₀) rfl
        have hB'_sub : B' ⊆ S := hB'S.trans (Finset.erase_subset j₀ S)
        by_cases hmem : A.col j₀ ∈ Submodule.span K (A.col '' (B' : Set ι))
        · refine ⟨B', hB'_sub, hli', ?_⟩
          rw [Submodule.span_le]
          rintro _ ⟨j, hjS, rfl⟩
          by_cases hjj₀ : j = j₀
          · exact hjj₀ ▸ hmem
          · exact hsp' (Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨hjj₀, hjS⟩, rfl⟩)
        · refine ⟨insert j₀ B', Finset.insert_subset hj₀S hB'_sub, ?_, ?_⟩
          · rw [Finset.coe_insert]
            exact hli'.insert hmem
          · rw [Submodule.span_le]
            rintro _ ⟨j, hjS, rfl⟩
            by_cases hjj₀ : j = j₀
            · subst hjj₀
              exact Submodule.subset_span ⟨j, Finset.mem_insert_self j B', rfl⟩
            · have h1 := hsp' (Submodule.subset_span ⟨j, Finset.mem_erase.mpr ⟨hjj₀, hjS⟩, rfl⟩)
              exact Submodule.span_mono (Set.image_mono (Finset.subset_insert j₀ B')) h1
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨∅, Finset.Subset.rfl, by simp, le_rfl⟩
  obtain ⟨B₀, _, hli₀, hsp₀⟩ := haux (Finset.univ : Finset ι).card Finset.univ rfl
  have hspan_B₀ : Submodule.span K (Set.range fun x : B₀ ↦ A.col x) = ⊤ := by
    rw [eq_top_iff, ← hcol]
    have huniv : A.col '' ((Finset.univ : Finset ι) : Set ι) = Set.range A.col := by simp
    have hBset : A.col '' (B₀ : Set ι) = Set.range (fun x : B₀ ↦ A.col x) := by ext y; simp
    rwa [← huniv, ← hBset]
  let bas_B₀ : Module.Basis B₀ K (Fin k → K) := Module.Basis.mk hli₀.linearIndependent hspan_B₀.ge
  have hcard_B₀ : Fintype.card B₀ = k := by
    simpa using (Module.finrank_eq_card_basis bas_B₀).symm
  let e_B₀ : Fin k ≃ B₀ := (Fintype.equivFinOfCardEq hcard_B₀).symm
  let f₀ : Fin k → ι := Subtype.val ∘ e_B₀
  refine ⟨f₀, ?_⟩
  have hli_cols : LinearIndependent K (A.submatrix id f₀).col := by
    have hcol_eq : (A.submatrix id f₀).col = (fun x : B₀ ↦ A.col x) ∘ e_B₀ := by ext c r; rfl
    rw [hcol_eq]
    exact hli₀.linearIndependent.comp e_B₀ e_B₀.injective
  have hisUnit : IsUnit (A.submatrix id f₀) :=
    (Matrix.linearIndependent_col_iff_isUnit (A := A.submatrix id f₀)).mp hli_cols
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit).ne_zero

private lemma exists_min_cramer_basis_of_span_cols (v : AddValuation K (WithTop ℝ))
    (w : ι → ℝ) {k : ℕ} (A : Matrix (Fin k) ι K)
    (hcol_span : Submodule.span K (Set.range A.col) = ⊤) :
    ∃ B : Fin k → ι,
      (A.submatrix id B).det ≠ 0 ∧
      Function.Injective B ∧
      ∀ (j : ι) (a : Fin k),
        (w j : WithTop ℝ) ≤
          v (((A.submatrix id B).det⁻¹ • (A.submatrix id B).cramer) (A.col j) a) +
            (w (B a) : WithTop ℝ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨f₀, hdet_f₀⟩ := exists_finset_basis_of_span_cols A hcol_span
  let valFn : (Fin k → ι) → WithTop ℝ :=
    fun f ↦ v (A.submatrix id f).det + ((∑ a : Fin k, -w (f a) : ℝ) : WithTop ℝ)
  let validF : Finset (Fin k → ι) :=
    Finset.univ.filter (fun f : Fin k → ι ↦ (A.submatrix id f).det ≠ 0)
  obtain ⟨B, hB_mem, hB_min⟩ := Finset.exists_min_image validF valFn
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet_f₀⟩⟩
  have hdet_B : (A.submatrix id B).det ≠ 0 := (Finset.mem_filter.mp hB_mem).2
  have hB_inj : Function.Injective B := by
    have hliB := Matrix.linearIndependent_cols_of_det_ne_zero hdet_B
    exact fun a₁ a₂ heq ↦ hliB.injective (by ext r; simp [heq])
  refine ⟨B, hdet_B, hB_inj, fun j a ↦ ?_⟩
  let M_B : Matrix (Fin k) (Fin k) K := A.submatrix id B
  let coeffB : (Fin k → K) →ₗ[K] (Fin k → K) := (M_B.det)⁻¹ • M_B.cramer
  change (w j : WithTop ℝ) ≤ v (coeffB (A.col j) a) + (w (B a) : WithTop ℝ)
  by_cases hca : coeffB (A.col j) a = 0
  · simp [hca]
  · have hcramer : coeffB (A.col j) a = (M_B.det)⁻¹ * (M_B.updateCol a (A.col j)).det := by
      simp [coeffB, Matrix.cramer_apply]
    let B' : Fin k → ι := Function.update B a j
    have hupd : M_B.updateCol a (A.col j) = A.submatrix id B' := by
      ext r c
      by_cases hca' : c = a
      · subst hca'
        simp [M_B, B', Matrix.col_apply]
      · simp [M_B, B', hca']
    rw [hupd] at hcramer
    have hdet_B' : (A.submatrix id B').det ≠ 0 := fun h0 ↦ hca (by rw [hcramer, h0, mul_zero])
    have hmin_le : valFn B ≤ valFn B' :=
      hB_min B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdet_B'⟩)
    rw [hcramer, v.map_mul, v.map_inv]
    dsimp [valFn] at hmin_le
    cases hvB : v M_B.det with
    | top => exact (v.ne_top_iff.mpr hdet_B hvB).elim
    | coe cB =>
      cases hvB' : v (A.submatrix id B').det with
      | top => exact (v.ne_top_iff.mpr hdet_B' hvB').elim
      | coe cB' =>
        have hM_eq : (A.submatrix id B).det = M_B.det := rfl
        rw [hM_eq, hvB, hvB', ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hmin_le
        simp only [Finset.sum_neg_distrib] at hmin_le
        have hsum_B' : (∑ c : Fin k, w (B' c)) - (∑ c : Fin k, w (B c)) = w j - w (B a) := by
          have h1 := Finset.sum_erase_add Finset.univ (fun c ↦ w (B' c)) (Finset.mem_univ a)
          have h2 := Finset.sum_erase_add Finset.univ (fun c ↦ w (B c)) (Finset.mem_univ a)
          have heq_er : ∑ c ∈ Finset.univ.erase a, w (B' c) =
              ∑ c ∈ Finset.univ.erase a, w (B c) :=
            Finset.sum_congr rfl fun c hc ↦ by simp [B', Finset.ne_of_mem_erase hc]
          have hBa' : w (B' a) = w j := congr_arg w (Function.update_self a j B)
          linarith
        have hineq : w j ≤ -cB + cB' + w (B a) := by linarith
        calc (w j : WithTop ℝ)
          _ ≤ ((-cB + cB' + w (B a) : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hineq
          _ = -(cB : WithTop ℝ) + (cB' : WithTop ℝ) + (w (B a) : WithTop ℝ) := by simp

end FiniteVariables

section CramerLift

variable [Fintype ι]

private lemma polyValuedWeight_linearForm_eq_of_single_sub_mem [DecidableEq ι]
    (v : AddValuation K (WithTop ℝ))
    {R : Submodule K (ι → K)} {w : ι → ℝ}
    (hw : ∀ r ∈ R, r ≠ 0 → w ∈ valuedLinearBendingLocus v r)
    {j : ι} {d : ι → K} (hd_zero : d j = 0)
    (hd_ge : ∀ l : ι, (w j : WithTop ℝ) ≤ v (d l) + (w l : WithTop ℝ))
    (hrel_mem : Pi.single j 1 - d ∈ R) :
    polyValuedWeight v w (Submodule.linearForm d) = (w j : WithTop ℝ) := by
  let rel := Pi.single j (1 : K) - d
  have hrel_j : rel j = 1 := by simp [rel, hd_zero]
  have hrel_ne : rel ≠ 0 := fun h0 ↦ one_ne_zero (hrel_j ▸ congr_fun h0 j)
  have hw_rel := hw rel hrel_mem hrel_ne
  rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hw_rel
  rcases hw_rel with ⟨i₁, i₂, hi12, _, hi_eq, hi_min⟩
  have hrel_val_j : v (rel j) + (w j : WithTop ℝ) = (w j : WithTop ℝ) := by
    rw [hrel_j, v.map_one, zero_add]
  have hrel_val_other : ∀ l : ι, l ≠ j →
      v (rel l) + (w l : WithTop ℝ) = v (d l) + (w l : WithTop ℝ) := fun l hl ↦ by
    have hrl : rel l = -d l := by simp [rel, Pi.single_eq_of_ne hl]
    rw [hrl, v.map_neg]
  have hval_i₁_eq : v (rel i₁) + (w i₁ : WithTop ℝ) = (w j : WithTop ℝ) := by
    refine le_antisymm (by simpa only [hrel_val_j] using hi_min j) ?_
    by_cases hi₁j : i₁ = j
    · subst hi₁j; rw [hrel_val_j]
    · rw [hrel_val_other i₁ hi₁j]; exact hd_ge i₁
  obtain ⟨l₀, _, hl₀_eq⟩ :
      ∃ l₀ : ι, l₀ ≠ j ∧ v (d l₀) + (w l₀ : WithTop ℝ) = (w j : WithTop ℝ) := by
    by_cases hi₁j : i₁ = j
    · refine ⟨i₂, hi12.symm.trans_eq hi₁j, ?_⟩
      rw [← hrel_val_other i₂ (hi12.symm.trans_eq hi₁j), ← hi_eq, hval_i₁_eq]
    · exact ⟨i₁, hi₁j, by rw [← hrel_val_other i₁ hi₁j, hval_i₁_eq]⟩
  have hdl₀ : d l₀ ≠ 0 := fun h0 ↦
    WithTop.coe_ne_top (by rw [h0, v.map_zero, WithTop.top_add] at hl₀_eq; exact hl₀_eq.symm)
  have hd_ne : d ≠ 0 := fun h0 ↦ hdl₀ (congr_fun h0 l₀)
  have hsupp_ne : (Submodule.linearForm d).support.Nonempty :=
    MvPolynomial.support_nonempty.mpr (linearForm_eq_zero_iff.not.mpr hd_ne)
  rw [polyValuedWeight_of_nonempty v w hsupp_ne]
  have hmem_l₀ : Finsupp.single l₀ 1 ∈ (Submodule.linearForm d).support :=
    (mem_support_linearForm_iff d _).mpr ⟨l₀, hdl₀, rfl⟩
  refine le_antisymm ?_ (Finset.le_inf' hsupp_ne _ fun α hα ↦ ?_)
  · exact le_trans (Finset.inf'_le _ hmem_l₀)
      (by rw [polyMonomialVal_linearForm_single, hl₀_eq])
  · rcases (mem_support_linearForm_iff d α).mp hα with ⟨l, _, rfl⟩
    rw [polyMonomialVal_linearForm_single]
    exact hd_ge l

/-- Valued Cramer basis lift: if $w : \iota \to \mathbb{R}$ lies in $V(\mathrm{trop}_v(r))$ for
every nonzero $r \in R$, there exists $b : \iota \to K[X_i \mid i \in \iota]$ annihilating
`Submodule.linearForm r` for all $r \in R$ with $\mathrm{polyValuedWeight}(v, w, b_j) = w_j$ for
every $j \in \iota$. -/
theorem exists_valued_cramer_lift (v : AddValuation K (WithTop ℝ))
    {R : Submodule K (ι → K)} {w : ι → ℝ}
    (hw : ∀ r ∈ R, r ≠ 0 → w ∈ valuedLinearBendingLocus v r) :
    ∃ b : ι → MvPolynomial ι K,
      (∀ r ∈ R, MvPolynomial.aeval b (Submodule.linearForm r) = 0) ∧
      ∀ j : ι, polyValuedWeight v w (b j) = (w j : WithTop ℝ) := by
  classical
  let Q := (ι → K) ⧸ R
  let k := Module.finrank K Q
  let eQ : Q ≃ₗ[K] (Fin k → K) := LinearEquiv.ofFinrankEq Q (Fin k → K) (by simp [k])
  let q : ι → Q := fun j ↦ Submodule.Quotient.mk (Pi.single j 1)
  let A : Matrix (Fin k) ι K := Matrix.of fun a j ↦ eQ (q j) a
  have hcol_span : Submodule.span K (Set.range A.col) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨u, rfl⟩ := eQ.surjective y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R u
    have hx : x = ∑ j : ι, x j • Pi.single j 1 := by ext j; simp [Pi.single_apply]
    have hqx : eQ (Submodule.Quotient.mk x) = ∑ j : ι, x j • A.col j := by
      have hmk : (Submodule.Quotient.mk x : Q) = ∑ j : ι, x j • q j := by
        conv_lhs => rw [hx]
        exact _root_.map_sum (Submodule.mkQ R) (fun j ↦ x j • Pi.single j 1) Finset.univ
      rw [hmk, _root_.map_sum]
      ext a
      simp [A]
    rw [hqx]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨B, hdet_B, hB_inj, hcramer_col⟩ := exists_min_cramer_basis_of_span_cols v w A hcol_span
  let M_B : Matrix (Fin k) (Fin k) K := A.submatrix id B
  let coeffB : (Fin k → K) →ₗ[K] (Fin k → K) := (M_B.det)⁻¹ • M_B.cramer
  have hmul_coeffB : ∀ y : Fin k → K, M_B.mulVec (coeffB y) = y := fun y ↦ by
    dsimp [coeffB]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet_B, one_smul]
  let dVec : ι → ι → K :=
    fun j l ↦ ∑ a : Fin k, if B a = l then coeffB (eQ (q j)) a else 0
  have hdVec_B : ∀ (j : ι) (a : Fin k), dVec j (B a) = coeffB (eQ (q j)) a := fun j a ↦ by
    dsimp [dVec]
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hB_inj.ne hca]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hdVec_notMem : ∀ (j l : ι), (∀ a : Fin k, B a ≠ l) → dVec j l = 0 := fun j l hl ↦ by
    dsimp [dVec]
    exact Finset.sum_eq_zero fun a _ ↦ by simp [hl a]
  have hdVec_lf : ∀ j : ι,
      Submodule.linearForm (dVec j) =
        ∑ a : Fin k, MvPolynomial.C (coeffB (eQ (q j)) a) * MvPolynomial.X (B a) := fun j ↦ by
    rw [Submodule.linearForm_apply]
    have hsub : Finset.image B Finset.univ ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image fun a _ b _ hab ↦ hB_inj hab]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hdVec_B]
    · intro l _ hl
      have hnot : ∀ a : Fin k, B a ≠ l := fun a ha ↦
        hl (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
      rw [hdVec_notMem j l hnot, _root_.map_zero, zero_mul]
  let Ψ : Q →ₗ[K] MvPolynomial ι K :=
    { toFun := fun u ↦ ∑ a : Fin k, MvPolynomial.C (coeffB (eQ u) a) * MvPolynomial.X (B a)
      map_add' := fun u₁ u₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [MvPolynomial.smul_eq_C_mul, mul_assoc, Finset.mul_sum] }
  have hdVec_ge : ∀ (j l : ι), (w j : WithTop ℝ) ≤ v (dVec j l) + (w l : WithTop ℝ) :=
    fun j l ↦ by
      by_cases hex : ∃ a : Fin k, B a = l
      · rcases hex with ⟨a, rfl⟩
        rw [hdVec_B]
        have hAcol : eQ (q j) = A.col j := by ext r; rfl
        rw [hAcol]
        exact hcramer_col j a
      · push Not at hex
        rw [hdVec_notMem j l hex, v.map_zero, WithTop.top_add]
        exact le_top
  refine ⟨fun j ↦ Ψ (q j), fun r hr ↦ ?_, fun j ↦ ?_⟩
  · rw [Submodule.linearForm_apply, _root_.map_sum]
    have hsum : ∑ j : ι,
        MvPolynomial.aeval (R := K) (fun j ↦ Ψ (q j)) (MvPolynomial.C (r j) * MvPolynomial.X j) =
          Ψ (Submodule.Quotient.mk r) := by
      have hr_eq : r = ∑ j : ι, r j • Pi.single j 1 := by ext l; simp [Pi.single_apply]
      have hq_eq : (Submodule.Quotient.mk r : Q) = ∑ j : ι, r j • q j := by
        conv_lhs => rw [hr_eq]
        exact _root_.map_sum (Submodule.mkQ R) (fun j ↦ r j • Pi.single j 1) Finset.univ
      rw [hq_eq, _root_.map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.smul_def]
    rw [hsum, (Submodule.Quotient.mk_eq_zero R).mpr hr, Ψ.map_zero]
  · change polyValuedWeight v w (∑ a : Fin k,
        MvPolynomial.C (coeffB (eQ (q j)) a) * MvPolynomial.X (B a)) = (w j : WithTop ℝ)
    rw [← hdVec_lf]
    by_cases hjB : ∃ a : Fin k, B a = j
    · rcases hjB with ⟨a₀, rfl⟩
      have hself : coeffB (eQ (q (B a₀))) a₀ = 1 := by
        have hcol_eq : ∀ r, eQ (q (B a₀)) r = M_B r a₀ := fun _ ↦ rfl
        change M_B.det⁻¹ * M_B.cramer (eQ (q (B a₀))) a₀ = 1
        rw [Matrix.cramer_row_self M_B (eQ (q (B a₀))) a₀ hcol_eq, Pi.single_eq_same,
          inv_mul_cancel₀ hdet_B]
      have hd_ne : dVec (B a₀) ≠ 0 := fun h0 ↦
        one_ne_zero (by rw [← hself, ← hdVec_B]; exact congr_fun h0 (B a₀))
      have hsupp_ne : (Submodule.linearForm (dVec (B a₀))).support.Nonempty :=
        MvPolynomial.support_nonempty.mpr (linearForm_eq_zero_iff.not.mpr hd_ne)
      rw [polyValuedWeight_of_nonempty v w hsupp_ne]
      have hmem0 : Finsupp.single (B a₀) 1 ∈ (Submodule.linearForm (dVec (B a₀))).support :=
        (mem_support_linearForm_iff (dVec (B a₀)) _).mpr
          ⟨B a₀, by rw [Submodule.mem_vecSupport_iff, hdVec_B, hself]; exact one_ne_zero, rfl⟩
      refine le_antisymm ?_ (Finset.le_inf' hsupp_ne _ fun α hα ↦ ?_)
      · refine le_trans (Finset.inf'_le _ hmem0) ?_
        rw [polyMonomialVal_linearForm_single, hdVec_B, hself, v.map_one, zero_add]
      · rcases (mem_support_linearForm_iff (dVec (B a₀)) α).mp hα with ⟨l, _, rfl⟩
        rw [polyMonomialVal_linearForm_single]
        exact hdVec_ge (B a₀) l
    · push Not at hjB
      have rel_mem : Pi.single j 1 - dVec j ∈ R := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        apply eQ.injective
        have hd_eq : dVec j = ∑ a : Fin k, coeffB (eQ (q j)) a • Pi.single (B a) 1 := by
          ext l; simp [dVec, Pi.single_apply, eq_comm]
        have hmk_d : eQ (Submodule.Quotient.mk (dVec j)) =
            ∑ a : Fin k, coeffB (eQ (q j)) a • eQ (q (B a)) := by
          conv_lhs => rw [hd_eq]
          let sum_d := ∑ a : Fin k, coeffB (eQ (q j)) a • Pi.single (B a) (1 : K)
          have hsum_d : (Submodule.Quotient.mk sum_d : Q) =
              ∑ a : Fin k, coeffB (eQ (q j)) a • q (B a) :=
            _root_.map_sum (Submodule.mkQ R) _ Finset.univ
          rw [hsum_d, _root_.map_sum]
          exact Finset.sum_congr rfl fun a _ ↦ eQ.map_smul _ _
        rw [hmk_d]
        ext r
        have hmul := congr_fun (hmul_coeffB (eQ (q j))) r
        simpa [M_B, A, Matrix.mulVec, dotProduct, mul_comm] using hmul.symm
      exact polyValuedWeight_linearForm_eq_of_single_sub_mem v hw (hdVec_notMem j j hjB)
        (hdVec_ge j) rel_mem

/-- For any submodule $R \le K^\iota$ on a finite index type $\iota$, the valued ideal
tropicalization $\mathcal{T}_v(I(R))$ of the generated homogeneous linear ideal equals the
intersection of the valued linear bending loci over all nonzero $r \in R$. -/
theorem valuedIdealTropLocus_linearIdeal_eq_iInter (v : AddValuation K (WithTop ℝ))
    (R : Submodule K (ι → K)) :
    valuedIdealTropLocus v (Submodule.linearIdeal R) =
      ⋂ (r ∈ R) (_ : r ≠ 0), valuedLinearBendingLocus v r := by
  classical
  ext w
  rw [mem_valuedIdealTropLocus_iff]
  simp only [Set.mem_iInter]
  constructor
  · intro hw r hr hr0
    have hmem : Submodule.linearForm r ∈ Submodule.linearIdeal R :=
      Submodule.linearForm_mem_linearIdeal hr
    have hne : Submodule.linearForm r ≠ 0 := linearForm_eq_zero_iff.not.mpr hr0
    rw [← valuedPolyBendingLocus_linearForm]
    exact hw (Submodule.linearForm r) hmem hne
  · intro hw g hgI hg0
    obtain ⟨b, hb_zero, hb_wt⟩ := exists_valued_cramer_lift v hw
    have haeval_g : MvPolynomial.aeval b g = 0 := by
      have hle :
          Submodule.linearIdeal R ≤ RingHom.ker (MvPolynomial.aeval (R := K) b).toRingHom := by
        rw [Submodule.linearIdeal_le_iff]
        intro r hr
        simpa [RingHom.mem_ker] using hb_zero r hr
      simpa [RingHom.mem_ker] using hle hgI
    have hterm_eq : ∀ α : ι →₀ ℕ,
        polyValuedWeight v w (MvPolynomial.aeval b (MvPolynomial.monomial α (g.coeff α))) =
          polyMonomialVal v g w α := by
      intro α
      rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_mul',
        mul_one, polyValuedWeight_mul, polyValuedWeight_C, Finsupp.prod, polyValuedWeight_prod,
        polyMonomialVal_eq_fintype_sum]
      congr 1
      have hsum_cast : ((∑ i : ι, (α i : ℝ) * w i : ℝ) : WithTop ℝ) =
          ∑ i ∈ α.support, (α i) • (w i : WithTop ℝ) := by
        rw [← Finset.sum_subset α.support.subset_univ]
        · rw [WithTop.coe_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← WithTop.coe_nsmul, nsmul_eq_mul]
        · intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi]
      rw [hsum_cast]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [polyValuedWeight_pow, hb_wt i]
    have hne_supp : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg0
    obtain ⟨α₁, hα₁, hmin₁⟩ := Finset.exists_min_image g.support (polyMonomialVal v g w) hne_supp
    have hval₁_ne_top : polyMonomialVal v g w α₁ ≠ ⊤ := by
      rw [polyMonomialVal_apply]
      exact WithTop.add_ne_top.mpr
        ⟨v.ne_top_iff.mpr (MvPolynomial.mem_support_iff.mp hα₁), WithTop.coe_ne_top⟩
    rw [mem_valuedPolyBendingLocus_iff]
    by_contra hnot_twice
    have hstrict : ∀ α ∈ g.support.erase α₁,
        polyMonomialVal v g w α₁ < polyMonomialVal v g w α := fun α hα ↦ by
      rcases Finset.mem_erase.mp hα with ⟨hne, hmem⟩
      exact lt_of_le_of_ne (hmin₁ α hmem) fun heq ↦
        hnot_twice ⟨α₁, hα₁, α, hmem, hne.symm, heq, hmin₁⟩
    have hg_decomp : g = MvPolynomial.monomial α₁ (g.coeff α₁) +
        ∑ α ∈ g.support.erase α₁, MvPolynomial.monomial α (g.coeff α) := by
      conv_lhs => rw [MvPolynomial.as_sum g, ← Finset.insert_erase hα₁,
        Finset.sum_insert (Finset.notMem_erase α₁ g.support)]
    have haeval_decomp : MvPolynomial.aeval b (MvPolynomial.monomial α₁ (g.coeff α₁)) =
        -(∑ α ∈ g.support.erase α₁,
          MvPolynomial.aeval b (MvPolynomial.monomial α (g.coeff α))) := by
      have h0 : MvPolynomial.aeval b (MvPolynomial.monomial α₁ (g.coeff α₁)) +
          ∑ α ∈ g.support.erase α₁, MvPolynomial.aeval b (MvPolynomial.monomial α (g.coeff α)) =
            0 := by
        rw [← _root_.map_sum, ← _root_.map_add, ← hg_decomp, haeval_g]
      exact eq_neg_of_add_eq_zero_left h0
    have hneg_wt : ∀ p : MvPolynomial ι K,
        polyValuedWeight v w (-p) = polyValuedWeight v w p := fun p ↦ by
      have hsupp_neg : (-p).support = p.support := by
        ext β
        simp [MvPolynomial.mem_support_iff]
      by_cases hp : p.support.Nonempty
      · have hnp : (-p).support.Nonempty := hsupp_neg ▸ hp
        rw [polyValuedWeight_of_nonempty v w hnp, polyValuedWeight_of_nonempty v w hp]
        refine le_antisymm ?_ ?_
        · refine Finset.le_inf' hp _ fun β hβ ↦ ?_
          have hβ' : β ∈ (-p).support := hsupp_neg.symm ▸ hβ
          exact le_trans (Finset.inf'_le _ hβ') (by simp [polyMonomialVal_apply])
        · refine Finset.le_inf' hnp _ fun β hβ ↦ ?_
          have hβ' : β ∈ p.support := hsupp_neg ▸ hβ
          exact le_trans (Finset.inf'_le _ hβ') (by simp [polyMonomialVal_apply])
      · have hnp : ¬ (-p).support.Nonempty := hsupp_neg ▸ hp
        rw [polyValuedWeight_of_not_nonempty v w hnp, polyValuedWeight_of_not_nonempty v w hp]
    by_cases her_ne : (g.support.erase α₁).Nonempty
    · obtain ⟨α₂, hα₂, hmin₂⟩ :=
        Finset.exists_min_image (g.support.erase α₁) (polyMonomialVal v g w) her_ne
      have hlt₁₂ : polyMonomialVal v g w α₁ < polyMonomialVal v g w α₂ := hstrict α₂ hα₂
      have hsum_ge : polyMonomialVal v g w α₂ ≤
          polyValuedWeight v w
            (∑ α ∈ g.support.erase α₁,
              MvPolynomial.aeval b (MvPolynomial.monomial α (g.coeff α))) :=
        polyValuedWeight_sum_ge v w (g.support.erase α₁) _ fun α hα ↦ by
          rw [hterm_eq]
          exact hmin₂ α hα
      have heq_wt : polyMonomialVal v g w α₁ =
          polyValuedWeight v w
            (∑ α ∈ g.support.erase α₁,
              MvPolynomial.aeval b (MvPolynomial.monomial α (g.coeff α))) := by
        rw [← hterm_eq α₁, haeval_decomp, hneg_wt]
      exact not_lt_of_ge hsum_ge (heq_wt ▸ hlt₁₂)
    · rw [Finset.not_nonempty_iff_eq_empty] at her_ne
      rw [her_ne, Finset.sum_empty, neg_zero] at haeval_decomp
      have htop := (polyValuedWeight_eq_top_iff v w _).mpr haeval_decomp
      rw [hterm_eq] at htop
      exact hval₁_ne_top htop

/-- **Valued Cramer Circuit Tropical Basis Theorem**: for every submodule $R \le K^\iota$ on a
finite index type $\iota$, the valued ideal tropicalization $\mathcal{T}_v(I(R))$ coincides with
the intersection of the valued linear bending loci over all subspace circuits of $R$. -/
theorem valuedIdealTropLocus_linearIdeal_eq_iInter_circuits (v : AddValuation K (WithTop ℝ))
    (R : Submodule K (ι → K)) :
    valuedIdealTropLocus v (Submodule.linearIdeal R) =
      ⋂ (c : ι → K) (_ : R.IsSubspaceCircuit c), valuedLinearBendingLocus v c :=
  (valuedIdealTropLocus_linearIdeal_eq_iInter v R).trans
    (iInter_valuedLinearBendingLocus_eq_iInter_circuits v R)

end CramerLift

end ValuedCramerBasisLift

end AddValuation

section CramerLiftWitnesses

/-- The trivial additive valuation on $\mathbb{Q}$ taking value $0$ on $\mathbb{Q}^\times$ and
$\top$ at $0$. -/
noncomputable def AddValuation.trivRatAddValuation : AddValuation ℚ (WithTop ℝ) :=
  AddValuation.ofValuation (1 : Valuation ℚ (Multiplicative (WithTop ℝ)ᵒᵈ))

/-- The trivial additive valuation on $\mathbb{Q}$ vanishes on every nonzero rational number. -/
@[simp]
lemma AddValuation.trivRatAddValuation_apply_of_ne_zero {q : ℚ} (hq : q ≠ 0) :
    AddValuation.trivRatAddValuation q = 0 := by
  simp [trivRatAddValuation, Valuation.one_apply_of_ne_zero hq]

/-- The diagonal-sum relation vector $(1, 1, 1) \in \mathbb{Q}^3$ cutting out the plane
$X_0 + X_1 + X_2 = 0$. -/
def Submodule.diagSumRelVec3 : Fin 3 → ℚ := ![1, 1, 1]

/-- `Submodule.diagSumRelVec3` is a circuit of its spanned $1$-dimensional subspace in
$\mathbb{Q}^3$. -/
theorem Submodule.isSubspaceCircuit_diagSumRelVec3 :
    (Submodule.span ℚ {Submodule.diagSumRelVec3}).IsSubspaceCircuit Submodule.diagSumRelVec3 := by
  have hr0 : Submodule.diagSumRelVec3 ≠ 0 := fun h ↦ one_ne_zero (congr_fun h 0)
  refine ⟨Submodule.subset_span (Set.mem_singleton _), hr0, fun d hd hd0 _ ↦ ?_⟩
  rw [Submodule.mem_span_singleton] at hd
  rcases hd with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := fun hc ↦ hd0 (by simp [hc])
  exact Submodule.vecSupport_smul_of_ne_zero hc0 Submodule.diagSumRelVec3

namespace AddValuation

/-- Active non-vacuity witness for `AddValuation.exists_valued_cramer_lift`: on the plane ideal
generated by $X_0 + X_1 + X_2$ over $\mathbb{Q}$ at weight $0$, there exist linear forms
$b_0, b_1, b_2 \in \mathbb{Q}[X_0, X_1, X_2]$ annihilating $X_0 + X_1 + X_2$ with
`polyValuedWeight trivRatAddValuation 0 (b j) = 0`. -/
theorem exists_cramer_lift_diagSumRelVec3 :
    let R : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {Submodule.diagSumRelVec3}
    ∃ b : Fin 3 → MvPolynomial (Fin 3) ℚ,
      (∀ r ∈ R, MvPolynomial.aeval b (Submodule.linearForm r) = 0) ∧
      ∀ j : Fin 3, polyValuedWeight trivRatAddValuation 0 (b j) = 0 := by
  intro R
  have hmem : (0 : Fin 3 → ℝ) ∈
      valuedIdealTropLocus trivRatAddValuation (Submodule.linearIdeal R) :=
    zero_mem_valuedIdealTropLocus_diagPlane
  rw [valuedIdealTropLocus_linearIdeal_eq_iInter] at hmem
  have hw : ∀ r ∈ R, r ≠ 0 → (0 : Fin 3 → ℝ) ∈ valuedLinearBendingLocus trivRatAddValuation r := by
    intro r hr hr0
    exact Set.mem_iInter₂.mp (Set.mem_iInter.mp hmem r) hr hr0
  simpa using exists_valued_cramer_lift trivRatAddValuation hw

/-- Non-tautology witness for `valuedIdealTropLocus_linearIdeal_eq_iInter_circuits`: the strictly
increasing weight vector $(0, 1, 2) \in \mathbb{R}^3$ does not lie in the valued tropical locus of
$\langle X_0 + X_1 + X_2 \rangle$ because the minimum $0$ is attained uniquely at coordinate $0$. -/
theorem staircase_notMem_valuedIdealTropLocus_diagSumRelVec3 :
    let R : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {Submodule.diagSumRelVec3}
    (![0, 1, 2] : Fin 3 → ℝ) ∉
      valuedIdealTropLocus trivRatAddValuation (Submodule.linearIdeal R) := by
  intro R hmem
  rw [valuedIdealTropLocus_linearIdeal_eq_iInter_circuits] at hmem
  have hc := Set.mem_iInter₂.mp hmem Submodule.diagSumRelVec3
    Submodule.isSubspaceCircuit_diagSumRelVec3
  rw [mem_valuedLinearBendingLocus_iff, attainsMinTwice_iff] at hc
  rcases hc with ⟨i₁, i₂, hne, _, heq, hmin⟩
  have hval : ∀ i : Fin 3,
      trivRatAddValuation (Submodule.diagSumRelVec3 i) + ((![0, 1, 2] : Fin 3 → ℝ) i : WithTop ℝ) =
        ((![0, 1, 2] : Fin 3 → ℝ) i : WithTop ℝ) := by
    intro i
    have h1 : Submodule.diagSumRelVec3 i = 1 := by fin_cases i <;> rfl
    rw [h1, trivRatAddValuation_apply_of_ne_zero one_ne_zero, zero_add]
  have h0 := hmin 0
  rw [hval i₁, hval 0] at h0
  rw [hval i₁, hval i₂] at heq
  fin_cases i₁ <;> fin_cases i₂ <;> simp at hne heq h0

end AddValuation

end CramerLiftWitnesses
