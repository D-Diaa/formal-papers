module

public import PaperLib.NumberTheory.GaussSum.HigherDedekindSum
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Higher-Dimensional Todd Coefficients and Generalized Dedekind Sum Transitions

Arithmetic theory of $(d + 1)$-dimensional Todd coefficients
$t_{\mathbf{j}}(q; p_1, \dots, p_d) \in \mathbb{Q}$ (`Polynomial.bernoulli`) and their exact
mutual transition formulas with higher-dimensional generalized Dedekind sums
`GaussSum.higherDedekindSum` (`Rat.periodicBernoulli`).

## Main declarations

- `TauCeti.Toric.toddCoeff`, `toddCoeff_def`, `toddCoeff_zero_mod`, `toddCoeff_dim_one`,
  `toddCoeff_congr`, `toddCoeff_update_add_mul`: Todd coefficients and mod-$q$ invariance.
- `TauCeti.Toric.toddCoeff_eq_higherDedekindSum_of_forall_ne_one`: equality
  $t_{\mathbf{j}} = s_{\mathbf{j}}$ when no weight equals $1$.
- `TauCeti.Toric.toddCoeff_eq_zero_of_odd_of_forall_ne_one`, `toddCoeff_one_two_two_one`,
  `toddCoeff_one_two_two_one_ne_zero`, `exists_odd_toddCoeff_ne_zero`: sharp odd-weight vanishing
  under $\forall i, j_i \ne 1$ and the counterexample $t_{(1, 2)}(2; 1) = -1 / 12 \ne 0$.
- `TauCeti.Toric.unitCoordSet`, `reducedIndexOrderIso`, `reducedWeight`, `reducedFreeIdx`,
  `reducedSolvedIdx`, `reducedParam`, `mul_reducedParam_modEq`, `reducedParam_congr_of_mul_modEq`,
  `isCoprime_reducedParam`, `lowerDimToddCoeff`, `lowerDimHigherDedekindSum`:
  unit-weight coordinate set $J = \{i \mid j_i = 1\}$ and lower-dimensional parameter reduction.
- `TauCeti.Toric.higherDedekindSum_eq_toddCoeff_add_sum`,
  `toddCoeff_eq_higherDedekindSum_add_sum`, `toddCoeff_eq_higherDedekindSum_add_sum_mod_two`,
  `toddCoeff_eq_higherDedekindSum_add_sum_even`,
  `toddCoeff_eq_higherDedekindSum_of_card_unitCoordSet_le_one`, `toddCoeff_one_one_two_one`,
  `toddCoeff_one_one_two_one_ne_higherDedekindSum`: mutual transition formulas, parity filtering,
  the $|J| \le 1$ equality, and sharpness witness at $(1, 1)$ with $q = 2, p_1 = 1$.
-/

@[expose] public section

namespace TauCeti.Toric

open Finset

/-! ### 1. Private arithmetic and Bernoulli-kernel helpers -/

section PrivateHelpers

private lemma fract_natCast_div_eq_self {q k : ℕ} (hk : k < q) :
    Int.fract ((k : ℚ) / (q : ℚ)) = (k : ℚ) / (q : ℚ) :=
  Int.fract_eq_self.mpr ⟨by positivity,
    (div_lt_one (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk))).mpr (Nat.cast_lt.mpr hk)⟩

private lemma periodicBernoulli_eq_bernoulli_eval_fract_add (m : ℕ) (x : ℚ) :
    Rat.periodicBernoulli m x =
      (Polynomial.bernoulli m).eval (Int.fract x) +
        if m = 1 ∧ Int.fract x = 0 then (1 / 2 : ℚ) else 0 := by
  rw [Rat.periodicBernoulli_def]
  by_cases hm : m = 1 <;> by_cases hx : Int.fract x = 0 <;> simp [hm, hx, Polynomial.bernoulli_one]

private lemma gcdA_mul_self_sub_one_dvd {a : ℤ} {q : ℕ} (h : IsCoprime a (q : ℤ)) :
    (q : ℤ) ∣ a.gcdA (q : ℤ) * a - 1 := by
  have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
  rw [Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one] at hbez
  exact ⟨-a.gcdB (q : ℤ), by linarith⟩

private lemma dvd_add_iff_dvd_sub_neg_gcdA_mul {a x s : ℤ} {q : ℕ} (ha : IsCoprime a (q : ℤ)) :
    (q : ℤ) ∣ a * x + s ↔ (q : ℤ) ∣ x - (-a.gcdA (q : ℤ) * s) := by
  obtain ⟨c, hc⟩ := gcdA_mul_self_sub_one_dvd ha
  exact ⟨fun ⟨d, hd⟩ ↦ ⟨a.gcdA (q : ℤ) * d - c * x,
      by linear_combination a.gcdA (q : ℤ) * hd - x * hc⟩,
    fun ⟨d, hd⟩ ↦ ⟨a * d - c * s, by linear_combination a * hd - s * hc⟩⟩

private lemma natCast_eq_emod_iff_dvd_sub {q k : ℕ} (hk : k < q) (z : ℤ) :
    (k : ℤ) = z % (q : ℤ) ↔ (q : ℤ) ∣ z - (k : ℤ) := by
  have hk_mod : (k : ℤ) % (q : ℤ) = (k : ℤ) :=
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hk)
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hk_mod, eq_comm]

private def negFin {q : ℕ} (hq : 0 < q) (x : Fin q) : Fin q :=
  if hx : (x : ℕ) = 0 then ⟨0, hq⟩
  else ⟨q - (x : ℕ), Nat.sub_lt hq (Nat.pos_of_ne_zero hx)⟩

private lemma negFin_involutive {q : ℕ} (hq : 0 < q) : Function.Involutive (negFin hq) := by
  intro x; dsimp only [negFin]; split_ifs with h1 h2 h3
  · exact Fin.ext h1.symm
  · exact absurd rfl h2
  · exact absurd (Nat.sub_eq_zero_iff_le.mp h3) (not_le.mpr x.isLt)
  · exact Fin.ext (by dsimp; omega)

private lemma negFin_val_int {q : ℕ} (hq : 0 < q) (x : Fin q) :
    ∃ z : ℤ, ((negFin hq x : ℕ) : ℤ) = -((x : ℕ) : ℤ) + z * (q : ℤ) := by
  dsimp only [negFin]; split_ifs with hx
  · exact ⟨0, by simp [hx]⟩
  · exact ⟨1, by dsimp; have := x.isLt; omega⟩

end PrivateHelpers

/-! ### 2. Todd coefficients and basic properties -/

section ToddCoeff

/-- The $(d + 1)$-dimensional Todd coefficient
$t_{\mathbf{j}}(q; p_0, \dots, p_{d-1}) = \sum_{k \in (\mathrm{Fin}\,q)^d}
\bigl(\prod_{i=0}^{d-1} B_{j_i}(k_i / q)\bigr)\,
B_{j_d}\bigl(\langle \sum_{i=0}^{d-1} p_i k_i / q \rangle\bigr)$ in $\mathbb{Q}$. -/
noncomputable def toddCoeff {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ) : ℚ :=
  ∑ k : Fin d → Fin q,
    (∏ i : Fin d, (Polynomial.bernoulli (j i.castSucc)).eval (((k i : ℕ) : ℚ) / (q : ℚ))) *
      (Polynomial.bernoulli (j (Fin.last d))).eval
        (Int.fract (((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)))

/-- Definitional unfolding of `TauCeti.Toric.toddCoeff`. -/
theorem toddCoeff_def {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ) :
    toddCoeff j q p =
      ∑ k : Fin d → Fin q,
        (∏ i : Fin d, (Polynomial.bernoulli (j i.castSucc)).eval (((k i : ℕ) : ℚ) / (q : ℚ))) *
          (Polynomial.bernoulli (j (Fin.last d))).eval
            (Int.fract (((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ))) := rfl

/-- At modulus $q = 0$ in dimension $\ge 2$, `TauCeti.Toric.toddCoeff` vanishes. -/
@[simp, grind =]
theorem toddCoeff_zero_mod {d : ℕ} (j : Fin (d + 2) → ℕ) (p : Fin (d + 1) → ℤ) :
    toddCoeff j 0 p = 0 := by simp [toddCoeff_def]

/-- One-dimensional specialization ($d = 0$): $t_{j_0}(q; \emptyset) = B_{j_0}(0) = B_{j_0}$. -/
@[simp, grind =]
theorem toddCoeff_dim_one (j : Fin 1 → ℕ) (q : ℕ) (p : Fin 0 → ℤ) :
    toddCoeff j q p = bernoulli (j 0) := by simp [toddCoeff_def]

/-- Congruence invariance of `TauCeti.Toric.toddCoeff` modulo $q$: if $p_{1, i} \equiv p_{2, i}
\pmod q$ for all $i$, then $t_{\mathbf{j}}(q; p_1) = t_{\mathbf{j}}(q; p_2)$. -/
theorem toddCoeff_congr {d : ℕ} (j : Fin (d + 1) → ℕ) {q : ℕ} {p₁ p₂ : Fin d → ℤ}
    (hp : ∀ i, p₁ i ≡ p₂ i [ZMOD (q : ℤ)]) :
    toddCoeff j q p₁ = toddCoeff j q p₂ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [show p₁ = p₂ from funext fun i ↦ by simpa [Int.ModEq] using hp i]
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  rw [toddCoeff_def, toddCoeff_def]
  refine Fintype.sum_congr _ _ fun k ↦
    congrArg _ (congrArg (fun x ↦ (Polynomial.bernoulli (j (Fin.last d))).eval x) ?_)
  obtain ⟨r, hr⟩ := Finset.dvd_sum (s := univ) fun a _ ↦
    dvd_mul_of_dvd_left (hp a).symm.dvd ((k a : ℕ) : ℤ)
  have hZ : ∑ a : Fin d, p₁ a * ((k a : ℕ) : ℤ) =
      (∑ a : Fin d, p₂ a * ((k a : ℕ) : ℤ)) + (q : ℤ) * r := by
    simp only [sub_mul, sum_sub_distrib] at hr; linarith
  have hQ : ((∑ a : Fin d, p₁ a * ((k a : ℕ) : ℤ) : ℤ) : ℚ) =
      ((∑ a : Fin d, p₂ a * ((k a : ℕ) : ℤ) : ℤ) : ℚ) + (q : ℚ) * (r : ℚ) := by exact_mod_cast hZ
  rw [show (((∑ a : Fin d, p₁ a * ((k a : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
      ((∑ a : Fin d, p₂ a * ((k a : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ) + (r : ℚ) by
    rw [hQ]; field_simp, Int.fract_add_intCast]

/-- Coordinatewise periodicity modulo $q$: shifting $p_i$ by $r q$ leaves `TauCeti.Toric.toddCoeff`
unchanged. -/
theorem toddCoeff_update_add_mul {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (i : Fin d) (r : ℤ) :
    toddCoeff j q (Function.update p i (p i + r * (q : ℤ))) = toddCoeff j q p :=
  toddCoeff_congr j fun a ↦ by
    by_cases ha : a = i
    · subst ha; simp [Int.ModEq, Int.add_mul_emod_self_right]
    · rw [Function.update_of_ne ha]

/-- When no coordinate of $\mathbf{j}$ equals $1$, the Todd coefficient equals the higher
generalized Dedekind sum: $t_{\mathbf{j}}(q; p) = s_{\mathbf{j}}(q; p)$. -/
theorem toddCoeff_eq_higherDedekindSum_of_forall_ne_one {d : ℕ} {j : Fin (d + 1) → ℕ}
    (hj : ∀ i, j i ≠ 1) (q : ℕ) (p : Fin d → ℤ) :
    toddCoeff j q p = GaussSum.higherDedekindSum j q p := by
  rw [toddCoeff_def, GaussSum.higherDedekindSum_def]
  refine Fintype.sum_congr _ _ fun k ↦ congrArg₂ (· * ·) (prod_congr rfl fun i _ ↦ ?_) ?_
  · rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ hj i.castSucc h.2),
      fract_natCast_div_eq_self (k i).isLt]
  · rw [Rat.periodicBernoulli_eq_eval_fract (fun h ↦ hj (Fin.last d) h.2)]

end ToddCoeff

/-! ### 3. Odd-weight vanishing and sharpness counterexample -/

section OddWeightVanishing

/-- **Sharp odd-weight vanishing of Todd coefficients**: if the total weight $\sum_i j_i$ is odd
and $j_i \ne 1$ for every coordinate $i$, then $t_{\mathbf{j}}(q; p) = 0$ for all $q \in \mathbb{N}$
and $p : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
theorem toddCoeff_eq_zero_of_odd_of_forall_ne_one {d : ℕ} {j : Fin (d + 1) → ℕ}
    (hodd : Odd (∑ i : Fin (d + 1), j i)) (hj : ∀ i, j i ≠ 1) (q : ℕ) (p : Fin d → ℤ) :
    toddCoeff j q p = 0 := by
  rw [toddCoeff_eq_higherDedekindSum_of_forall_ne_one hj,
    GaussSum.higherDedekindSum_eq_zero_of_odd hodd]

private lemma bernoulli_two_eval (x : ℚ) :
    (Polynomial.bernoulli 2).eval x = x ^ 2 - x + 1 / 6 := by
  simp only [Polynomial.bernoulli, sum_range_succ, sum_range_zero, zero_add, Polynomial.eval_add,
    Polynomial.eval_monomial, bernoulli_zero, bernoulli_one, bernoulli_two]
  norm_num; ring

private lemma toddCoeff_dim_two_mod_two_one (a b : ℕ) :
    toddCoeff ![a, b] 2 ![1] =
      (Polynomial.bernoulli a).eval 0 * (Polynomial.bernoulli b).eval 0 +
        (Polynomial.bernoulli a).eval (1 / 2) * (Polynomial.bernoulli b).eval (1 / 2) := by
  rw [toddCoeff_def]
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  rw [Fintype.sum_equiv e _ (fun x : Fin 2 ↦
      (Polynomial.bernoulli a).eval (((x : ℕ) : ℚ) / 2) *
        (Polynomial.bernoulli b).eval (Int.fract (((x : ℕ) : ℚ) / 2)))
      (fun k ↦ by simp [e]), Fin.sum_univ_two]
  have h1 : Int.fract (1 / 2 : ℚ) = 1 / 2 := by
    simpa using fract_natCast_div_eq_self (q := 2) (k := 1) (by decide)
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_div, Int.fract_zero, h1]

/-- Concrete evaluation $t_{(1, 2)}(2; 1) = -1 / 12$, exhibiting a nonzero odd-weight Todd
coefficient when a coordinate has weight $1$. -/
theorem toddCoeff_one_two_two_one : toddCoeff ![1, 2] 2 ![1] = -1 / 12 := by
  rw [toddCoeff_dim_two_mod_two_one]
  simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    bernoulli_two_eval]; norm_num

/-- Nonvanishing of the odd-weight counterexample $t_{(1, 2)}(2; 1) \ne 0$, refuting the literal
statement without $j_i \ne 1$. -/
theorem toddCoeff_one_two_two_one_ne_zero : toddCoeff ![1, 2] 2 ![1] ≠ 0 := by
  rw [toddCoeff_one_two_two_one]; norm_num

/-- Non-vacuity and hypothesis-sharpness witness on $I_2$: there exist $q > 0$, coprime
$p : \mathrm{Fin}\,1 \to \mathbb{Z}$, and an odd-weight multi-index $\mathbf{j}$ (with a unit
coordinate) whose Todd coefficient is nonzero. -/
theorem exists_odd_toddCoeff_ne_zero :
    ∃ (q : ℕ) (p : Fin 1 → ℤ) (j : Fin 2 → ℕ),
      0 < q ∧ (∀ i, IsCoprime (p i) (q : ℤ)) ∧ Odd (∑ i : Fin 2, j i) ∧ toddCoeff j q p ≠ 0 :=
  ⟨2, ![1], ![1, 2], by decide, fun i ↦ by fin_cases i; exact isCoprime_one_left,
    ⟨1, by decide⟩, toddCoeff_one_two_two_one_ne_zero⟩

end OddWeightVanishing

/-! ### 4. Unit-coordinate set and lower-dimensional reduction -/

section LowerDimReduction

/-- The set $J = \{i \in \mathrm{Fin}\,(d + 1) \mid j_i = 1\}$ of unit-weight coordinates of
$\mathbf{j}$. -/
def unitCoordSet {d : ℕ} (j : Fin (d + 1) → ℕ) : Finset (Fin (d + 1)) :=
  univ.filter fun i ↦ j i = 1

/-- Definitional unfolding of `TauCeti.Toric.unitCoordSet`. -/
theorem unitCoordSet_def {d : ℕ} (j : Fin (d + 1) → ℕ) :
    unitCoordSet j = univ.filter fun i ↦ j i = 1 := rfl

@[simp, grind =]
theorem mem_unitCoordSet {d : ℕ} {j : Fin (d + 1) → ℕ} {i : Fin (d + 1)} :
    i ∈ unitCoordSet j ↔ j i = 1 := by simp [unitCoordSet_def]

/-- Order-preserving enumeration `Fin (d - T.card + 1) ≃o ↥(Tᶜ)` of the remaining coordinates
$r \notin T$ for any proper subset $T \ne \mathrm{Finset.univ}$. -/
noncomputable def reducedIndexOrderIso {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ) :
    Fin (d - T.card + 1) ≃o ↥(Tᶜ) :=
  Tᶜ.orderIsoOfFin <| by
    have hlt : T.card < d + 1 :=
      lt_of_le_of_ne (by simpa using card_le_univ T) fun heq ↦
        hT (eq_univ_of_card T (by simpa using heq))
    rw [card_compl, Fintype.card_fin]; omega

/-- The reduced weight tuple $\mathbf{j}(\hat{T}) : \mathrm{Fin}\,(d - |T| + 1) \to \mathbb{N}$
obtained by restricting $\mathbf{j}$ to $T^c$ in increasing index order. -/
noncomputable def reducedWeight {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (j : Fin (d + 1) → ℕ) : Fin (d - T.card + 1) → ℕ :=
  fun idx ↦ j (reducedIndexOrderIso hT idx).1

/-- Definitional unfolding of `TauCeti.Toric.reducedWeight`. -/
theorem reducedWeight_def {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (j : Fin (d + 1) → ℕ) :
    reducedWeight hT j = fun idx ↦ j (reducedIndexOrderIso hT idx).1 := rfl

@[simp, grind =]
theorem reducedWeight_apply {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (j : Fin (d + 1) → ℕ) (idx : Fin (d - T.card + 1)) :
    reducedWeight hT j idx = j (reducedIndexOrderIso hT idx).1 := rfl

private lemma prod_sdiff_eq_prod_reducedIndexOrderIso {α : Type*} [CommMonoid α] {d : ℕ}
    {T : Finset (Fin (d + 1))} (hT : T ≠ univ) (f : Fin (d + 1) → α) :
    (∏ r ∈ univ \ T, f r) = ∏ idx : Fin (d - T.card + 1), f (reducedIndexOrderIso hT idx).1 := by
  rw [show univ \ T = Tᶜ by ext r; simp, ← Finset.prod_coe_sort Tᶜ]
  exact (Fintype.prod_equiv (reducedIndexOrderIso hT).toEquiv _ _ fun _ ↦ rfl).symm

/-- The total weight of `reducedWeight hT j` equals $\sum_{r \notin T} j_r$. -/
theorem sum_reducedWeight {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (j : Fin (d + 1) → ℕ) :
    ∑ idx : Fin (d - T.card + 1), reducedWeight hT j idx = ∑ r ∈ univ \ T, j r := by
  rw [show univ \ T = Tᶜ by ext r; simp, ← Finset.sum_coe_sort Tᶜ]
  exact Fintype.sum_equiv (reducedIndexOrderIso hT).toEquiv _ _ fun _ ↦ rfl

/-- When $T \subseteq \mathrm{unitCoordSet}\,j$ is proper, the total weight of `reducedWeight hT j`
equals $(\sum_i j_i) - |T|$. -/
theorem sum_reducedWeight_of_subset_unitCoordSet {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    {j : Fin (d + 1) → ℕ} (hTu : T ⊆ unitCoordSet j) :
    ∑ idx : Fin (d - T.card + 1), reducedWeight hT j idx = (∑ i, j i) - T.card := by
  rw [sum_reducedWeight]
  have hTsum : ∑ r ∈ T, j r = T.card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun r hr ↦ mem_unitCoordSet.mp (hTu hr)
  have htot := sum_sdiff (subset_univ T) (f := j); omega

/-- When $T \subseteq \mathrm{unitCoordSet}\,j$ is proper, the multi-index factorial is preserved:
$\prod_\ell (j_{\hat{T}, \ell})! = \prod_i (j_i)!$. -/
theorem prod_factorial_reducedWeight_of_subset_unitCoordSet {d : ℕ} {T : Finset (Fin (d + 1))}
    (hT : T ≠ univ) {j : Fin (d + 1) → ℕ} (hTu : T ⊆ unitCoordSet j) :
    ∏ idx : Fin (d - T.card + 1), (reducedWeight hT j idx).factorial =
      ∏ i : Fin (d + 1), (j i).factorial := by
  simp_rw [reducedWeight_apply]
  rw [← prod_sdiff_eq_prod_reducedIndexOrderIso hT (fun r ↦ (j r).factorial)]
  have hT1 : ∏ r ∈ T, (j r).factorial = 1 :=
    prod_eq_one fun r hr ↦ by rw [mem_unitCoordSet.mp (hTu hr), Nat.factorial_one]
  calc (∏ r ∈ univ \ T, (j r).factorial)
    _ = (∏ r ∈ univ \ T, (j r).factorial) * ∏ r ∈ T, (j r).factorial := by rw [hT1, mul_one]
    _ = ∏ i : Fin (d + 1), (j i).factorial := prod_sdiff (subset_univ T)

/-- The $l$-th free coordinate index in $\mathrm{Fin}\,d$ for $l : \mathrm{Fin}\,(d - |T|)$, given
by the $l.\mathrm{castSucc}$-th element of $T^c$ in increasing order. -/
noncomputable def reducedFreeIdx {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (l : Fin (d - T.card)) : Fin d :=
  ⟨(reducedIndexOrderIso hT l.castSucc).1,
    lt_of_lt_of_le ((reducedIndexOrderIso hT).strictMono (Fin.castSucc_lt_last l)) (Fin.le_last _)⟩

@[simp, grind =]
theorem castSucc_reducedFreeIdx {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (l : Fin (d - T.card)) :
    (reducedFreeIdx hT l).castSucc = (reducedIndexOrderIso hT l.castSucc).1 := rfl

private lemma reducedFreeIdx_injective {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ) :
    Function.Injective (reducedFreeIdx hT) := fun _ _ h ↦
  Fin.castSucc_inj.mp ((reducedIndexOrderIso hT).injective (Subtype.ext (congrArg Fin.castSucc h)))

private lemma reducedIndexOrderIso_last_of_last_notMem {d : ℕ} {T : Finset (Fin (d + 1))}
    (hT : T ≠ univ) (hlast : Fin.last d ∉ T) :
    (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 = Fin.last d := by
  let x : ↥(Tᶜ) := ⟨Fin.last d, mem_compl.mpr hlast⟩
  have hle : x ≤ reducedIndexOrderIso hT (Fin.last (d - T.card)) := by
    simpa using (reducedIndexOrderIso hT).monotone (Fin.le_last ((reducedIndexOrderIso hT).symm x))
  exact le_antisymm (Fin.le_last _) hle

/-- When $\mathrm{Fin.last}\,d \in T$ and $T \ne \mathrm{Finset.univ}$, the largest element of
$T^c$ lies in $\mathrm{Fin}\,d$ and is the dependent coordinate solved modulo $q$. -/
noncomputable def reducedSolvedIdx {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (hlast : Fin.last d ∈ T) : Fin d :=
  ⟨(reducedIndexOrderIso hT (Fin.last (d - T.card))).1,
    show (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 < Fin.last d from
      lt_of_le_of_ne (Fin.le_last _) fun heq ↦
        (mem_compl.mp (reducedIndexOrderIso hT (Fin.last (d - T.card))).2) (heq.symm ▸ hlast)⟩

@[simp, grind =]
theorem castSucc_reducedSolvedIdx {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (hlast : Fin.last d ∈ T) :
    (reducedSolvedIdx hT hlast).castSucc = (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 :=
  rfl

private lemma reducedFreeIdx_ne_reducedSolvedIdx {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (hlast : Fin.last d ∈ T) (l : Fin (d - T.card)) :
    reducedFreeIdx hT l ≠ reducedSolvedIdx hT hlast := fun h ↦
  Fin.castSucc_ne_last l
    ((reducedIndexOrderIso hT).injective (Subtype.ext (congrArg Fin.castSucc h)))

private lemma mem_range_reducedFreeIdx_or_eq_last {d : ℕ} {T : Finset (Fin (d + 1))}
    (hT : T ≠ univ) {a : Fin d} (ha : a.castSucc ∉ T) :
    (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 = a.castSucc ∨
      ∃ l : Fin (d - T.card), reducedFreeIdx hT l = a := by
  set idx := (reducedIndexOrderIso hT).symm ⟨a.castSucc, mem_compl.mpr ha⟩
  have hidx : (reducedIndexOrderIso hT idx).1 = a.castSucc := by simp [idx]
  rcases eq_or_ne idx (Fin.last (d - T.card)) with heq | hne
  · exact Or.inl (heq ▸ hidx)
  · obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.mpr hne
    exact Or.inr ⟨l, Fin.castSucc_inj.mp (by rw [castSucc_reducedFreeIdx, hl, hidx])⟩

/-- The reduced integer parameter tuple $p^T : \mathrm{Fin}\,(d - |T|) \to \mathbb{Z}$ for a
proper subset $T \ne \mathrm{Finset.univ}$: when $\mathrm{Fin.last}\,d \notin T$, it restricts
$p$ to the free coordinates; when $\mathrm{Fin.last}\,d \in T$, it scales them by
$-\mathrm{gcdA}(p_{j_0}, q) \equiv -p_{j_0}^{-1} \pmod q$ for
$j_0 = \mathrm{reducedSolvedIdx}\,hT\,hlast$. -/
noncomputable def reducedParam {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (q : ℕ) (p : Fin d → ℤ) : Fin (d - T.card) → ℤ :=
  if hlast : Fin.last d ∈ T then
    fun l ↦ -(p (reducedSolvedIdx hT hlast)).gcdA (q : ℤ) * p (reducedFreeIdx hT l)
  else fun l ↦ p (reducedFreeIdx hT l)

/-- Definitional unfolding of `TauCeti.Toric.reducedParam`. -/
theorem reducedParam_def {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ) (q : ℕ)
    (p : Fin d → ℤ) :
    reducedParam hT q p =
      if hlast : Fin.last d ∈ T then
        fun l ↦ -(p (reducedSolvedIdx hT hlast)).gcdA (q : ℤ) * p (reducedFreeIdx hT l)
      else fun l ↦ p (reducedFreeIdx hT l) := rfl

@[simp]
theorem reducedParam_of_last_notMem {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (hlast : Fin.last d ∉ T) (q : ℕ) (p : Fin d → ℤ) (l : Fin (d - T.card)) :
    reducedParam hT q p l = p (reducedFreeIdx hT l) := by simp [reducedParam_def, hlast]

@[simp]
theorem reducedParam_of_last_mem {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    (hlast : Fin.last d ∈ T) (q : ℕ) (p : Fin d → ℤ) (l : Fin (d - T.card)) :
    reducedParam hT q p l =
      -(p (reducedSolvedIdx hT hlast)).gcdA (q : ℤ) * p (reducedFreeIdx hT l) := by
  simp [reducedParam_def, hlast]

/-- With the convention $p_d = -1$ (`Fin.snoc p (-1)`), `reducedParam hT q p` satisfies
$p_{j_r} p^T_{j_l} \equiv -p_{j_l} \pmod q$ whenever every $p_i$ is coprime to $q$. -/
theorem mul_reducedParam_modEq {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    {q : ℕ} {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (l : Fin (d - T.card)) :
    (Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 *
        reducedParam hT q p l ≡
      -(Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT l.castSucc).1
        [ZMOD (q : ℤ)] := by
  rw [← castSucc_reducedFreeIdx hT l, Fin.snoc_castSucc]
  by_cases hlast : Fin.last d ∈ T
  · rw [← castSucc_reducedSolvedIdx hT hlast, Fin.snoc_castSucc, reducedParam_of_last_mem hT hlast]
    obtain ⟨c, hc⟩ := gcdA_mul_self_sub_one_dvd (hp (reducedSolvedIdx hT hlast))
    exact Int.modEq_iff_dvd.mpr ⟨c * p (reducedFreeIdx hT l),
      by linear_combination p (reducedFreeIdx hT l) * hc⟩
  · rw [reducedIndexOrderIso_last_of_last_notMem hT hlast, Fin.snoc_last,
      reducedParam_of_last_notMem hT hlast]; simp

/-- Uniqueness modulo $q$ of `reducedParam hT q p` as the solution of
$p_{j_r} p'_l \equiv -p_{j_l} \pmod q$. -/
theorem reducedParam_congr_of_mul_modEq {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    {q : ℕ} {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) {p' : Fin (d - T.card) → ℤ}
    (hp' : ∀ l,
      (Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 *
          p' l ≡
        -(Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT l.castSucc).1
          [ZMOD (q : ℤ)])
    (l : Fin (d - T.card)) : p' l ≡ reducedParam hT q p l [ZMOD (q : ℤ)] := by
  have hdiff :
      (Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT (Fin.last (d - T.card))).1 *
        (p' l - reducedParam hT q p l) ≡ 0 [ZMOD (q : ℤ)] := by
    rw [mul_sub]; simpa using (hp' l).sub (mul_reducedParam_modEq hT hp l)
  have hcop : IsCoprime
      ((Fin.snoc p (-1 : ℤ) : Fin (d + 1) → ℤ) (reducedIndexOrderIso hT (Fin.last (d - T.card))).1)
      (q : ℤ) := by
    by_cases hlast : Fin.last d ∈ T
    · rw [← castSucc_reducedSolvedIdx hT hlast, Fin.snoc_castSucc]; exact hp _
    · rw [reducedIndexOrderIso_last_of_last_notMem hT hlast, Fin.snoc_last]
      exact ⟨-1, 0, by norm_num⟩
  exact (Int.modEq_iff_dvd.mpr
    (hcop.symm.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp hdiff))).symm

/-- If every $p_i$ is coprime to $q$, then every `reducedParam hT q p l` is coprime to $q$. -/
theorem isCoprime_reducedParam {d : ℕ} {T : Finset (Fin (d + 1))} (hT : T ≠ univ)
    {q : ℕ} {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) (l : Fin (d - T.card)) :
    IsCoprime (reducedParam hT q p l) (q : ℤ) := by
  by_cases hlast : Fin.last d ∈ T
  · rw [reducedParam_of_last_mem hT hlast]; set a := p (reducedSolvedIdx hT hlast)
    have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
    rw [Int.isCoprime_iff_gcd_eq_one.mp (hp (reducedSolvedIdx hT hlast)), Nat.cast_one] at hbez
    have hinv : IsCoprime (-a.gcdA (q : ℤ)) (q : ℤ) := ⟨-a, a.gcdB (q : ℤ), by linarith⟩
    exact hinv.mul_left (hp (reducedFreeIdx hT l))
  · rw [reducedParam_of_last_notMem hT hlast]; exact hp _

/-- Lower-dimensional Todd coefficient $t_{\mathbf{j}(\hat{T})}(q; p^T)$, taking value $1$ when
$T = \mathrm{Finset.univ}$. -/
noncomputable def lowerDimToddCoeff {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (T : Finset (Fin (d + 1))) : ℚ :=
  if hT : T = univ then 1 else toddCoeff (reducedWeight hT j) q (reducedParam hT q p)

/-- Definitional unfolding of `TauCeti.Toric.lowerDimToddCoeff`. -/
theorem lowerDimToddCoeff_def {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (T : Finset (Fin (d + 1))) :
    lowerDimToddCoeff j q p T =
      if hT : T = univ then 1 else toddCoeff (reducedWeight hT j) q (reducedParam hT q p) := rfl

@[simp, grind =]
theorem lowerDimToddCoeff_univ {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ) :
    lowerDimToddCoeff j q p univ = 1 := by simp [lowerDimToddCoeff_def]

theorem lowerDimToddCoeff_of_ne_univ {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    {T : Finset (Fin (d + 1))} (hT : T ≠ univ) :
    lowerDimToddCoeff j q p T = toddCoeff (reducedWeight hT j) q (reducedParam hT q p) := by
  simp [lowerDimToddCoeff_def, hT]

/-- Lower-dimensional generalized Dedekind sum $s_{\mathbf{j}(\hat{T})}(q; p^T)$, taking value
$1$ when $T = \mathrm{Finset.univ}$. -/
noncomputable def lowerDimHigherDedekindSum {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (T : Finset (Fin (d + 1))) : ℚ :=
  if hT : T = univ then 1
  else GaussSum.higherDedekindSum (reducedWeight hT j) q (reducedParam hT q p)

/-- Definitional unfolding of `TauCeti.Toric.lowerDimHigherDedekindSum`. -/
theorem lowerDimHigherDedekindSum_def {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (T : Finset (Fin (d + 1))) :
    lowerDimHigherDedekindSum j q p T =
      if hT : T = univ then 1
      else GaussSum.higherDedekindSum (reducedWeight hT j) q (reducedParam hT q p) := rfl

@[simp, grind =]
theorem lowerDimHigherDedekindSum_univ {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ) :
    lowerDimHigherDedekindSum j q p univ = 1 := by simp [lowerDimHigherDedekindSum_def]

theorem lowerDimHigherDedekindSum_of_ne_univ {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    {T : Finset (Fin (d + 1))} (hT : T ≠ univ) :
    lowerDimHigherDedekindSum j q p T =
      GaussSum.higherDedekindSum (reducedWeight hT j) q (reducedParam hT q p) := by
  simp [lowerDimHigherDedekindSum_def, hT]

/-- Odd-weight vanishing for `lowerDimHigherDedekindSum`: if $\sum_{r \notin T} j_r$ is odd, then
`lowerDimHigherDedekindSum j q p T = 0`. -/
theorem lowerDimHigherDedekindSum_eq_zero_of_odd {d : ℕ} {j : Fin (d + 1) → ℕ}
    {T : Finset (Fin (d + 1))} (hodd : Odd (∑ r ∈ univ \ T, j r)) (q : ℕ) (p : Fin d → ℤ) :
    lowerDimHigherDedekindSum j q p T = 0 := by
  by_cases hT : T = univ
  · subst hT; simp at hodd
  · rw [lowerDimHigherDedekindSum_of_ne_univ _ _ _ hT]
    exact GaussSum.higherDedekindSum_eq_zero_of_odd (by rwa [sum_reducedWeight]) q _

end LowerDimReduction

/-! ### 5. Private hyperplane-sublocus expansion and dimension reduction -/

section HyperplaneReduction

private noncomputable def dedekindArgVec {d : ℕ} (q : ℕ) (p : Fin d → ℤ) (k : Fin d → Fin q) :
    Fin (d + 1) → ℚ :=
  Fin.snoc (fun i : Fin d ↦ ((k i : ℕ) : ℚ) / (q : ℚ))
    (Int.fract (((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)))

private lemma fract_dedekindArgVec {d : ℕ} (q : ℕ) (p : Fin d → ℤ) (k : Fin d → Fin q)
    (r : Fin (d + 1)) : Int.fract (dedekindArgVec q p k r) = dedekindArgVec q p k r :=
  Fin.lastCases (by simp [dedekindArgVec])
    (fun i ↦ by simp [dedekindArgVec, fract_natCast_div_eq_self (k i).isLt]) r

private lemma toddCoeff_eq_sum_prod {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ) :
    toddCoeff j q p =
      ∑ k : Fin d → Fin q, ∏ r : Fin (d + 1),
        (Polynomial.bernoulli (j r)).eval (dedekindArgVec q p k r) :=
  Fintype.sum_congr _ _ fun _ ↦ by rw [Fin.prod_univ_castSucc]; simp [dedekindArgVec]

private lemma higherDedekindSum_eq_sum_prod {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ)
    (p : Fin d → ℤ) :
    GaussSum.higherDedekindSum j q p =
      ∑ k : Fin d → Fin q, ∏ r : Fin (d + 1),
        Rat.periodicBernoulli (j r) (dedekindArgVec q p k r) := by
  rw [GaussSum.higherDedekindSum_def]
  exact Fintype.sum_congr _ _ fun _ ↦ by
    rw [Fin.prod_univ_castSucc]; simp only [dedekindArgVec, Fin.snoc_castSucc, Fin.snoc_last,
      Rat.periodicBernoulli_def, Int.fract_fract]

private noncomputable def hyperplaneSublocus {d : ℕ} (q : ℕ) (p : Fin d → ℤ)
    (T : Finset (Fin (d + 1))) : Finset (Fin d → Fin q) :=
  univ.filter fun k ↦ ∀ r ∈ T, dedekindArgVec q p k r = 0

private noncomputable def restrictedSubsum {d : ℕ} (B : ℕ → ℚ → ℚ) (j : Fin (d + 1) → ℕ)
    (q : ℕ) (p : Fin d → ℤ) (T : Finset (Fin (d + 1))) : ℚ :=
  ∑ k ∈ hyperplaneSublocus q p T, ∏ r ∈ univ \ T, B (j r) (dedekindArgVec q p k r)

private lemma sum_prod_add_ite_unitCoord {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ) (p : Fin d → ℤ)
    (c : ℚ) (B : ℕ → ℚ → ℚ) :
    (∑ k : Fin d → Fin q, ∏ r : Fin (d + 1),
      ((if j r = 1 ∧ dedekindArgVec q p k r = 0 then c else 0) +
        B (j r) (dedekindArgVec q p k r))) =
      (∑ k : Fin d → Fin q, ∏ r : Fin (d + 1), B (j r) (dedekindArgVec q p k r)) +
        ∑ T ∈ (unitCoordSet j).powerset.filter Finset.Nonempty,
          c ^ T.card * restrictedSubsum B j q p T := by
  have hprod : ∀ (k : Fin d → Fin q) (S : Finset (Fin (d + 1))),
      (∏ r ∈ S, if j r = 1 ∧ dedekindArgVec q p k r = 0 then c else 0) =
        if S ⊆ unitCoordSet j ∧ k ∈ hyperplaneSublocus q p S then c ^ S.card else 0 := by
    intro k S; split_ifs with h
    · rw [hyperplaneSublocus, mem_filter] at h
      rw [prod_congr rfl fun r hr ↦ ite_eq_left ⟨mem_unitCoordSet.mp (h.1 hr), h.2.2 r hr⟩,
        prod_const]
    · push Not at h
      by_cases hS : S ⊆ unitCoordSet j
      · have hk := h hS
        simp only [hyperplaneSublocus, mem_filter, mem_univ, true_and] at hk; push Not at hk
        obtain ⟨r, hr, hne⟩ := hk; exact prod_eq_zero hr (ite_eq_right fun ha ↦ hne ha.2)
      · rw [subset_iff] at hS; push Not at hS; obtain ⟨r, hr, hnot⟩ := hS
        exact prod_eq_zero hr (ite_eq_right fun ha ↦ (mem_unitCoordSet.not.mp hnot) ha.1)
  have hall : (∑ k : Fin d → Fin q, ∏ r : Fin (d + 1),
      ((if j r = 1 ∧ dedekindArgVec q p k r = 0 then c else 0) +
        B (j r) (dedekindArgVec q p k r))) =
      ∑ T ∈ (unitCoordSet j).powerset, c ^ T.card * restrictedSubsum B j q p T := by
    simp_rw [Finset.prod_add, hprod]
    rw [Finset.sum_comm, ← Finset.sum_subset (powerset_mono.mpr (subset_univ (unitCoordSet j)))]
    · refine sum_congr rfl fun T hT ↦ ?_
      rw [restrictedSubsum, mul_sum, hyperplaneSublocus, sum_filter]
      exact sum_congr rfl fun k _ ↦ by simp [mem_powerset.mp hT]
    · intro T _ hT_not
      exact sum_eq_zero fun k _ ↦ by simp [show ¬ T ⊆ unitCoordSet j from fun h ↦
        hT_not (mem_powerset.mpr h)]
  rw [hall, ← add_sum_erase _ _ (empty_mem_powerset _)]
  simp only [card_empty, pow_zero, one_mul, restrictedSubsum, hyperplaneSublocus, notMem_empty,
    false_implies, implies_true, filter_true, sdiff_empty]
  congr 1; exact sum_congr (by ext T; simp [Finset.nonempty_iff_ne_empty, and_comm]) fun _ _ ↦ rfl

private lemma restrictedSubsum_periodicBernoulli_eq_zero_of_odd {d : ℕ} {j : Fin (d + 1) → ℕ}
    {T : Finset (Fin (d + 1))} (hodd : Odd (∑ r ∈ univ \ T, j r)) (q : ℕ) (p : Fin d → ℤ) :
    restrictedSubsum Rat.periodicBernoulli j q p T = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · cases d with
    | zero =>
      have hT : T = ∅ := by
        by_contra hne
        have hTu : T = univ := by
          ext x; fin_cases x
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨y, hy⟩; fin_cases y; simpa using hy
        subst hTu; simp at hodd
      subst hT; rw [sdiff_empty, Fin.sum_univ_one] at hodd
      simpa [restrictedSubsum, hyperplaneSublocus, dedekindArgVec, Fin.snoc] using
        Rat.periodicBernoulli_zero_of_odd hodd
    | succ d =>
      rw [restrictedSubsum, Finset.eq_empty_of_forall_notMem (s := hyperplaneSublocus 0 p T)
        fun k _ ↦ (k 0).elim0, sum_empty]
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hneg : ∀ (k : Fin d → Fin q) (r : Fin (d + 1)),
      dedekindArgVec q p (fun i ↦ negFin hq (k i)) r = Int.fract (-dedekindArgVec q p k r) := by
    intro k; refine Fin.lastCases ?_ fun i ↦ ?_
    · simp only [dedekindArgVec, Fin.snoc_last]
      rw [show ∀ x : ℚ, Int.fract (-Int.fract x) = Int.fract (-x) from fun x ↦ by
        rw [show -Int.fract x = -x + (⌊x⌋ : ℚ) by rw [Int.fract]; ring, Int.fract_add_intCast]]
      choose z hz using fun i : Fin d ↦ negFin_val_int hq (k i)
      have hsumZ : (∑ i : Fin d, p i * ((negFin hq (k i) : ℕ) : ℤ)) =
          -(∑ i : Fin d, p i * ((k i : ℕ) : ℤ)) + (∑ i : Fin d, p i * z i) * (q : ℤ) := by
        simp_rw [hz, mul_add, sum_add_distrib, mul_neg, sum_neg_distrib, ← mul_assoc, ← sum_mul]
      rw [show (((∑ i : Fin d, p i * ((negFin hq (k i) : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) =
          -(((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) / (q : ℚ)) +
            ((∑ i : Fin d, p i * z i : ℤ) : ℚ) by rw [hsumZ]; push_cast; field_simp,
        Int.fract_add_intCast]
    · rw [← fract_dedekindArgVec q p (fun a ↦ negFin hq (k a)) i.castSucc]
      simp only [dedekindArgVec, Fin.snoc_castSucc]
      obtain ⟨z, hz⟩ := negFin_val_int hq (k i)
      have hQ : ((negFin hq (k i) : ℕ) : ℚ) = -((k i : ℕ) : ℚ) + (z : ℚ) * (q : ℚ) := by
        exact_mod_cast hz
      rw [show ((negFin hq (k i) : ℕ) : ℚ) / (q : ℚ) = -(((k i : ℕ) : ℚ) / (q : ℚ)) + (z : ℚ) by
        rw [hQ]; field_simp, Int.fract_add_intCast]
  have hmem : ∀ k : Fin d → Fin q,
      (fun i ↦ negFin hq (k i)) ∈ hyperplaneSublocus q p T ↔ k ∈ hyperplaneSublocus q p T :=
    fun k ↦ by
      simp only [hyperplaneSublocus, mem_filter, mem_univ, true_and]
      exact forall₂_congr fun r _ ↦ by rw [hneg, Int.fract_neg_eq_zero, fract_dedekindArgVec]
  have hsymm : restrictedSubsum Rat.periodicBernoulli j q p T =
      (-1 : ℚ) ^ (∑ r ∈ univ \ T, j r) * restrictedSubsum Rat.periodicBernoulli j q p T := by
    rw [restrictedSubsum, mul_sum]; symm
    refine Finset.sum_bij (fun k _ i ↦ negFin hq (k i)) (fun k hk ↦ (hmem k).mpr hk)
      (fun _ _ _ _ h ↦ funext fun i ↦ (negFin_involutive hq).injective (congr_fun h i))
      (fun k hk ↦ ⟨fun i ↦ negFin hq (k i), (hmem k).mpr hk,
        funext fun i ↦ negFin_involutive hq (k i)⟩) (fun k _ ↦ ?_)
    have hfac : ∀ r, Rat.periodicBernoulli (j r) (dedekindArgVec q p (fun i ↦ negFin hq (k i)) r) =
        (-1 : ℚ) ^ j r * Rat.periodicBernoulli (j r) (dedekindArgVec q p k r) := fun r ↦ by
      rw [hneg, Rat.periodicBernoulli_def, Int.fract_fract, ← Rat.periodicBernoulli_def,
        Rat.periodicBernoulli_neg]
    simp_rw [hfac, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [hodd.neg_one_pow, neg_one_mul] at hsymm; linarith

private lemma restrictedSubsum_eq_lowerDim {d : ℕ} (B : ℕ → ℚ → ℚ) (j : Fin (d + 1) → ℕ)
    {q : ℕ} (hq : 0 < q) {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ))
    (T : Finset (Fin (d + 1))) :
    restrictedSubsum B j q p T =
      if hT : T = univ then 1
      else ∑ k' : Fin (d - T.card) → Fin q, ∏ idx : Fin (d - T.card + 1),
        B (reducedWeight hT j idx) (dedekindArgVec q (reducedParam hT q p) k' idx) := by
  classical
  have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hcast0 : ∀ (k : Fin d → Fin q) (i : Fin d),
      dedekindArgVec q p k i.castSucc = 0 ↔ (k i : ℕ) = 0 := fun _ _ ↦ by simp [dedekindArgVec, hqQ]
  have hlast0 : ∀ k : Fin d → Fin q,
      dedekindArgVec q p k (Fin.last d) = 0 ↔ (q : ℤ) ∣ ∑ i : Fin d, p i * ((k i : ℕ) : ℤ) := by
    intro k; simp only [dedekindArgVec, Fin.snoc_last, Int.fract_eq_zero_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, by exact_mod_cast
        (show ((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) = (q : ℚ) * (z : ℚ) by
          rw [hz, mul_div_cancel₀ _ hqQ])⟩,
      fun ⟨z, hz⟩ ↦ ⟨z, by rw [show ((∑ i : Fin d, p i * ((k i : ℕ) : ℤ) : ℤ) : ℚ) =
        (z : ℚ) * (q : ℚ) by rw [hz]; push_cast; ring, mul_div_cancel_right₀ _ hqQ]⟩⟩
  by_cases hT : T = univ
  · subst hT
    have huniv : hyperplaneSublocus q p univ = {fun _ ↦ ⟨0, hq⟩} := by
      ext k; simp only [hyperplaneSublocus, mem_filter, mem_univ, true_and, forall_true_left,
        mem_singleton]
      refine ⟨fun hk ↦ funext fun i ↦ Fin.ext ((hcast0 k i).mp (hk i.castSucc)), fun hk r ↦ ?_⟩
      subst hk; exact Fin.lastCases (by simp [dedekindArgVec]) (fun _ ↦ by simp [dedekindArgVec]) r
    rw [dite_eq_left rfl, restrictedSubsum, huniv, Finset.sdiff_self, sum_singleton, prod_empty]
  rw [dite_eq_right hT]
  let emb : Fin (d - T.card) ↪ Fin d := ⟨reducedFreeIdx hT, reducedFreeIdx_injective hT⟩
  let sol : (Fin (d - T.card) → Fin q) → ℤ := fun k' ↦
    ∑ l : Fin (d - T.card), reducedParam hT q p l * ((k' l : ℕ) : ℤ)
  let extend : (Fin (d - T.card) → Fin q) → (Fin d → Fin q) := fun k' a ↦
    if hex : ∃ l, reducedFreeIdx hT l = a then k' (Classical.choose hex)
    else if hlast : Fin.last d ∈ T then
      if a = reducedSolvedIdx hT hlast then
        ⟨(sol k' % (q : ℤ)).toNat, by
          have := Int.emod_lt_of_pos (sol k') hqZ; have := Int.emod_nonneg (sol k') hqZ.ne'; omega⟩
      else ⟨0, hq⟩
    else ⟨0, hq⟩
  have hext : ∀ k' l, extend k' (reducedFreeIdx hT l) = k' l := fun k' l ↦ by
    have hex : ∃ l', reducedFreeIdx hT l' = reducedFreeIdx hT l := ⟨l, rfl⟩
    dsimp [extend]
    simp only [hex, ↓reduceDIte, reducedFreeIdx_injective hT (Classical.choose_spec hex)]
  have hext0 : ∀ k' (a : Fin d), a.castSucc ∈ T → (extend k' a : ℕ) = 0 := fun k' a ha ↦ by
    have hnot : ¬ ∃ l, reducedFreeIdx hT l = a := fun ⟨l, hl⟩ ↦
      mem_compl.mp (reducedIndexOrderIso hT l.castSucc).2
        (castSucc_reducedFreeIdx hT l ▸ congrArg Fin.castSucc hl ▸ ha)
    dsimp [extend]; simp only [hnot, ↓reduceDIte]
    split_ifs with hlast heq
    · subst heq; exact absurd ha (mem_compl.mp (reducedIndexOrderIso hT (Fin.last _)).2)
    · rfl
    · rfl
  have hmem_solved : ∀ (hlast : Fin.last d ∈ T),
      let j₀ := reducedSolvedIdx hT hlast
      (∀ k', ((extend k' j₀ : ℕ) : ℤ) = sol k' % (q : ℤ)) ∧
      (∀ k : Fin d → Fin q, (∀ a : Fin d, a.castSucc ∈ T → (k a : ℕ) = 0) →
        (∑ a : Fin d, p a * ((k a : ℕ) : ℤ)) = p j₀ * ((k j₀ : ℕ) : ℤ) +
          ∑ l, p (reducedFreeIdx hT l) * ((k (reducedFreeIdx hT l) : ℕ) : ℤ)) ∧
      (∀ k', -(p j₀).gcdA (q : ℤ) * (∑ l, p (reducedFreeIdx hT l) * ((k' l : ℕ) : ℤ)) = sol k') ∧
      (∀ k ∈ hyperplaneSublocus q p T,
        ((k j₀ : ℕ) : ℤ) = sol (fun l ↦ k (reducedFreeIdx hT l)) % (q : ℤ)) := by
    intro hlast; dsimp only; set j₀ := reducedSolvedIdx hT hlast
    have h1 : ∀ k', ((extend k' j₀ : ℕ) : ℤ) = sol k' % (q : ℤ) := fun k' ↦ by
      have hnot : ¬ ∃ l, reducedFreeIdx hT l = j₀ := fun ⟨l, hl⟩ ↦
        reducedFreeIdx_ne_reducedSolvedIdx hT hlast l hl
      dsimp [extend]; simp only [hnot, hlast, ↓reduceDIte, j₀, ↓reduceIte]
      exact Int.toNat_of_nonneg (Int.emod_nonneg (sol k') hqZ.ne')
    have h2 : ∀ k : Fin d → Fin q, (∀ a : Fin d, a.castSucc ∈ T → (k a : ℕ) = 0) →
        (∑ a : Fin d, p a * ((k a : ℕ) : ℤ)) = p j₀ * ((k j₀ : ℕ) : ℤ) +
          ∑ l, p (reducedFreeIdx hT l) * ((k (reducedFreeIdx hT l) : ℕ) : ℤ) := by
      intro k hkT; let term : Fin d → ℤ := fun a ↦ p a * ((k a : ℕ) : ℤ)
      have hj0 : j₀ ∉ univ.map emb := fun hm ↦ by
        obtain ⟨l, _, hl⟩ := mem_map.mp hm; exact reducedFreeIdx_ne_reducedSolvedIdx hT hlast l hl
      change (∑ a : Fin d, term a) = term j₀ + ∑ l, term (emb l)
      rw [← Finset.sum_map univ emb term, ← Finset.sum_insert hj0]
      refine (Finset.sum_subset (subset_univ _) fun a _ ha ↦ ?_).symm
      simp only [mem_insert, mem_map, mem_univ, true_and, emb, Function.Embedding.coeFn_mk,
        not_or] at ha
      simp [term, hkT a (by
        by_contra hn
        exact (mem_range_reducedFreeIdx_or_eq_last hT hn).elim
          (fun heq ↦ ha.1 (Fin.castSucc_inj.mp heq.symm)) ha.2)]
    have h3 : ∀ k', -(p j₀).gcdA (q : ℤ) *
        (∑ l, p (reducedFreeIdx hT l) * ((k' l : ℕ) : ℤ)) = sol k' := fun k' ↦ by
      dsimp [sol]; rw [mul_sum]
      exact sum_congr rfl fun l _ ↦ by rw [reducedParam_of_last_mem hT hlast]; ring
    refine ⟨h1, h2, h3, fun k hk ↦ ?_⟩
    have hdvd := (hlast0 k).mp ((mem_filter.mp hk).2 _ hlast)
    rw [h2 k (fun a ha ↦ (hcast0 k a).mp ((mem_filter.mp hk).2 _ ha)),
      dvd_add_iff_dvd_sub_neg_gcdA_mul (hp j₀), h3] at hdvd
    exact (natCast_eq_emod_iff_dvd_sub (k j₀).isLt _).mpr (dvd_sub_comm.mp hdvd)
  refine Finset.sum_bij (fun (k : Fin d → Fin q) _ l ↦ k (reducedFreeIdx hT l))
    (fun _ _ ↦ mem_univ _) (fun k₁ hk₁ k₂ hk₂ h ↦ funext fun a ↦ ?_) (fun k' _ ↦ ?_)
    (fun k hk ↦ ?_)
  · by_cases ha : a.castSucc ∈ T
    · exact Fin.ext (((hcast0 k₁ a).mp ((mem_filter.mp hk₁).2 _ ha)).trans
        ((hcast0 k₂ a).mp ((mem_filter.mp hk₂).2 _ ha)).symm)
    · rcases mem_range_reducedFreeIdx_or_eq_last hT ha with heq | ⟨l, rfl⟩
      · by_cases hlast : Fin.last d ∈ T
        · have ha0 : a = reducedSolvedIdx hT hlast := Fin.castSucc_inj.mp heq.symm
          subst ha0; have h1 := (hmem_solved hlast).2.2.2 k₁ hk₁; rw [h] at h1
          exact Fin.ext (Int.ofNat.inj (h1.trans ((hmem_solved hlast).2.2.2 k₂ hk₂).symm))
        · exact absurd (heq.symm.trans (reducedIndexOrderIso_last_of_last_notMem hT hlast))
            (Fin.castSucc_ne_last a)
      · exact congr_fun h l
  · refine ⟨extend k', mem_filter.mpr ⟨mem_univ _, fun r ↦ ?_⟩, funext (hext k')⟩
    refine Fin.lastCases (fun hlast ↦ ?_) (fun a hr ↦ (hcast0 _ a).mpr (hext0 k' a hr)) r
    obtain ⟨h1, h2, h3, _⟩ := hmem_solved hlast
    rw [hlast0, h2 (extend k') (hext0 k'), dvd_add_iff_dvd_sub_neg_gcdA_mul (hp _)]
    simp only [hext k']; rw [h3 k', ← dvd_sub_comm]
    exact (natCast_eq_emod_iff_dvd_sub (extend k' _).isLt (sol k')).mp (h1 k')
  · rw [prod_sdiff_eq_prod_reducedIndexOrderIso hT]
    refine prod_congr rfl fun idx _ ↦ Fin.lastCases ?_ (fun l ↦ by
      simp only [reducedWeight_apply, dedekindArgVec, ← castSucc_reducedFreeIdx hT l,
        Fin.snoc_castSucc]) idx
    by_cases hlast : Fin.last d ∈ T
    · rw [reducedWeight_apply, ← castSucc_reducedSolvedIdx hT hlast,
        ← fract_dedekindArgVec q p k (reducedSolvedIdx hT hlast).castSucc]
      simp only [dedekindArgVec, Fin.snoc_castSucc, Fin.snoc_last]; congr 1
      set z := sol (fun l ↦ k (reducedFreeIdx hT l))
      have hdiv : ((z % (q : ℤ) : ℤ) : ℚ) / (q : ℚ) = (z : ℚ) / (q : ℚ) + (-(z / (q : ℤ)) : ℤ) := by
        rw [show z % (q : ℤ) = z - (q : ℤ) * (z / (q : ℤ)) by
          linarith [Int.emod_add_mul_ediv z (q : ℤ)]]
        push_cast; rw [sub_div, mul_div_cancel_left₀ _ hqQ]; ring
      rw [show ((k (reducedSolvedIdx hT hlast) : ℕ) : ℚ) =
            (((k (reducedSolvedIdx hT hlast) : ℕ) : ℤ) : ℚ) by push_cast; rfl,
        (hmem_solved hlast).2.2.2 k hk, hdiv, Int.fract_add_intCast]
    · rw [reducedWeight_apply, reducedIndexOrderIso_last_of_last_notMem hT hlast]
      simp only [dedekindArgVec, Fin.snoc_last]
      have hsumZ : sol (fun l ↦ k (reducedFreeIdx hT l)) = ∑ a : Fin d, p a * ((k a : ℕ) : ℤ) := by
        let term : Fin d → ℤ := fun a ↦ p a * ((k a : ℕ) : ℤ)
        dsimp [sol]
        simp_rw [show ∀ l, reducedParam hT q p l * ((k (reducedFreeIdx hT l) : ℕ) : ℤ) =
          term (emb l) from fun l ↦ by simp [term, emb, reducedParam_of_last_notMem hT hlast]]
        rw [← Finset.sum_map univ emb term]
        refine Finset.sum_subset (subset_univ _) fun a _ ha ↦ ?_
        have haT : a.castSucc ∈ T := by
          by_contra hn
          exact (mem_range_reducedFreeIdx_or_eq_last hT hn).elim
            (fun heq ↦ Fin.castSucc_ne_last a
              (heq.symm.trans (reducedIndexOrderIso_last_of_last_notMem hT hlast)))
            (fun ⟨l, hl⟩ ↦ ha (mem_map.mpr ⟨l, mem_univ l, hl⟩))
        simp [term, (hcast0 k a).mp ((mem_filter.mp hk).2 _ haT)]
      exact congrArg (fun z : ℤ ↦ B (j (Fin.last d)) (Int.fract ((z : ℚ) / (q : ℚ)))) hsumZ.symm

private lemma toddCoeff_eq_higherDedekindSum_add_restricted {d : ℕ} (j : Fin (d + 1) → ℕ) (q : ℕ)
    (p : Fin d → ℤ) :
    toddCoeff j q p =
      GaussSum.higherDedekindSum j q p +
        ∑ T ∈ (unitCoordSet j).powerset.filter Finset.Nonempty,
          (-1 / 2 : ℚ) ^ T.card * restrictedSubsum Rat.periodicBernoulli j q p T := by
  rw [toddCoeff_eq_sum_prod, higherDedekindSum_eq_sum_prod]
  have hfac : ∀ (k : Fin d → Fin q) (r : Fin (d + 1)),
      (Polynomial.bernoulli (j r)).eval (dedekindArgVec q p k r) =
        (if j r = 1 ∧ dedekindArgVec q p k r = 0 then (-1 / 2 : ℚ) else 0) +
          Rat.periodicBernoulli (j r) (dedekindArgVec q p k r) := fun k r ↦ by
    have h := periodicBernoulli_eq_bernoulli_eval_fract_add (j r) (dedekindArgVec q p k r)
    rw [fract_dedekindArgVec] at h; rw [h]; split_ifs <;> ring
  simp_rw [hfac]; exact sum_prod_add_ite_unitCoord j q p (-1 / 2 : ℚ) Rat.periodicBernoulli

private lemma even_sum_sdiff_iff_card_mod_two {d : ℕ} {j : Fin (d + 1) → ℕ}
    {T : Finset (Fin (d + 1))} (hTu : T ⊆ unitCoordSet j) :
    Even (∑ r ∈ univ \ T, j r) ↔ T.card % 2 = (∑ i, j i) % 2 := by
  have hTsum : ∑ r ∈ T, j r = T.card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun r hr ↦ mem_unitCoordSet.mp (hTu hr)
  have htot := sum_sdiff (subset_univ T) (f := j); rw [Nat.even_iff]; omega

end HyperplaneReduction

/-! ### 6. Mutual transition formulas and $|J| \le 1$ equality -/

section TransitionFormulas

/-- **Transition formula from Todd coefficients to generalized Dedekind sums**: for $q > 0$ and
coprime $p : \mathrm{Fin}\,d \to \mathbb{Z}$, $s_{\mathbf{j}}(q; p) = t_{\mathbf{j}}(q; p) +
\sum_{\emptyset \ne T \subseteq J} (1/2)^{|T|} t_{\mathbf{j}(\hat{T})}(q; p^T)$ with
$J = \mathrm{unitCoordSet}\,\mathbf{j}$. -/
theorem higherDedekindSum_eq_toddCoeff_add_sum {d : ℕ} (j : Fin (d + 1) → ℕ) {q : ℕ}
    (hq : 0 < q) {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    GaussSum.higherDedekindSum j q p =
      toddCoeff j q p +
        ∑ T ∈ (unitCoordSet j).powerset.filter Finset.Nonempty,
          (1 / 2 : ℚ) ^ T.card * lowerDimToddCoeff j q p T := by
  rw [higherDedekindSum_eq_sum_prod, toddCoeff_eq_sum_prod]
  have hfac : ∀ (k : Fin d → Fin q) (r : Fin (d + 1)),
      Rat.periodicBernoulli (j r) (dedekindArgVec q p k r) =
        (if j r = 1 ∧ dedekindArgVec q p k r = 0 then (1 / 2 : ℚ) else 0) +
          (Polynomial.bernoulli (j r)).eval (dedekindArgVec q p k r) := fun k r ↦ by
    rw [periodicBernoulli_eq_bernoulli_eval_fract_add, fract_dedekindArgVec, add_comm]
  simp_rw [hfac]
  rw [sum_prod_add_ite_unitCoord j q p (1 / 2 : ℚ) (fun m x ↦ (Polynomial.bernoulli m).eval x)]
  congr 1; refine sum_congr rfl fun T _ ↦ congrArg _ ?_
  rw [restrictedSubsum_eq_lowerDim _ j hq hp T, lowerDimToddCoeff_def]
  split_ifs with hT <;> [rfl; exact (toddCoeff_eq_sum_prod _ _ _).symm]

/-- **Transition formula from generalized Dedekind sums to Todd coefficients**: for $q > 0$ and
coprime $p : \mathrm{Fin}\,d \to \mathbb{Z}$, $t_{\mathbf{j}}(q; p) = s_{\mathbf{j}}(q; p) +
\sum_{\emptyset \ne T \subseteq J} (-1/2)^{|T|} s_{\mathbf{j}(\hat{T})}(q; p^T)$ with
$J = \mathrm{unitCoordSet}\,\mathbf{j}$. -/
theorem toddCoeff_eq_higherDedekindSum_add_sum {d : ℕ} (j : Fin (d + 1) → ℕ) {q : ℕ}
    (hq : 0 < q) {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    toddCoeff j q p =
      GaussSum.higherDedekindSum j q p +
        ∑ T ∈ (unitCoordSet j).powerset.filter Finset.Nonempty,
          (-1 / 2 : ℚ) ^ T.card * lowerDimHigherDedekindSum j q p T := by
  rw [toddCoeff_eq_higherDedekindSum_add_restricted]
  congr 1; refine sum_congr rfl fun T _ ↦ congrArg _ ?_
  rw [restrictedSubsum_eq_lowerDim _ j hq hp T, lowerDimHigherDedekindSum_def]
  split_ifs with hT <;> [rfl; exact (higherDedekindSum_eq_sum_prod _ _ _).symm]

/-- **Parity-filtered transition formula**: every $T \subseteq J$ with
$|T| \not\equiv \sum_i j_i \pmod 2$ drops out by odd-weight vanishing of
$s_{\mathbf{j}(\hat{T})}$. -/
theorem toddCoeff_eq_higherDedekindSum_add_sum_mod_two {d : ℕ} (j : Fin (d + 1) → ℕ) {q : ℕ}
    (hq : 0 < q) {p : Fin d → ℤ} (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    toddCoeff j q p =
      GaussSum.higherDedekindSum j q p +
        ∑ T ∈ (unitCoordSet j).powerset.filter
            (fun T ↦ T.Nonempty ∧ T.card % 2 = (∑ i, j i) % 2),
          (-1 / 2 : ℚ) ^ T.card * lowerDimHigherDedekindSum j q p T := by
  rw [toddCoeff_eq_higherDedekindSum_add_sum j hq hp]; congr 1; symm
  refine Finset.sum_subset (fun T hT ↦ ?_) (fun T hT hnot ↦ ?_)
  · simp only [mem_filter, mem_powerset] at hT ⊢; exact ⟨hT.1, hT.2.1⟩
  · simp only [mem_filter, mem_powerset] at hT hnot
    have hodd : Odd (∑ r ∈ univ \ T, j r) := by
      rw [← Nat.not_even_iff_odd, even_sum_sdiff_iff_card_mod_two hT.1]
      exact fun heq ↦ hnot ⟨hT.1, hT.2, heq⟩
    rw [lowerDimHigherDedekindSum_eq_zero_of_odd hodd, mul_zero]

/-- **Even-weight transition formula**: when $\sum_i j_i$ is even, $t_{\mathbf{j}}$ equals
$s_{\mathbf{j}}$ plus the sum over nonempty **even-cardinality** subsets
$T \subseteq \mathrm{unitCoordSet}\,\mathbf{j}$ of
$(-1/2)^{|T|} s_{\mathbf{j}(\hat{T})}(q; p^T)$. -/
theorem toddCoeff_eq_higherDedekindSum_add_sum_even {d : ℕ} {j : Fin (d + 1) → ℕ}
    (heven : Even (∑ i, j i)) {q : ℕ} (hq : 0 < q) {p : Fin d → ℤ}
    (hp : ∀ i, IsCoprime (p i) (q : ℤ)) :
    toddCoeff j q p =
      GaussSum.higherDedekindSum j q p +
        ∑ T ∈ (unitCoordSet j).powerset.filter (fun T ↦ T.Nonempty ∧ Even T.card),
          (-1 / 2 : ℚ) ^ T.card * lowerDimHigherDedekindSum j q p T := by
  rw [toddCoeff_eq_higherDedekindSum_add_sum_mod_two j hq hp]; congr 1
  exact sum_congr (by ext T; simp only [mem_filter, mem_powerset, Nat.even_iff.mp heven,
    Nat.even_iff]) fun _ _ ↦ rfl

/-- **Equality for at most one unit coordinate**: when $\sum_i j_i$ is even and
$|\mathrm{unitCoordSet}\,\mathbf{j}| \le 1$, $t_{\mathbf{j}}(q; p) = s_{\mathbf{j}}(q; p)$
unconditionally for all $q \in \mathbb{N}$ and $p : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
theorem toddCoeff_eq_higherDedekindSum_of_card_unitCoordSet_le_one {d : ℕ} {j : Fin (d + 1) → ℕ}
    (heven : Even (∑ i, j i)) (hcard : (unitCoordSet j).card ≤ 1) (q : ℕ) (p : Fin d → ℤ) :
    toddCoeff j q p = GaussSum.higherDedekindSum j q p := by
  rw [toddCoeff_eq_higherDedekindSum_add_restricted]
  suffices hzero : ∑ T ∈ (unitCoordSet j).powerset.filter Finset.Nonempty,
      (-1 / 2 : ℚ) ^ T.card * restrictedSubsum Rat.periodicBernoulli j q p T = 0 by
    rw [hzero, add_zero]
  refine sum_eq_zero fun T hT ↦ ?_
  simp only [mem_filter, mem_powerset] at hT
  have hTcard : T.card = 1 := le_antisymm ((card_le_card hT.1).trans hcard) (card_pos.mpr hT.2)
  have hodd : Odd (∑ r ∈ univ \ T, j r) := by
    rw [← Nat.not_even_iff_odd, even_sum_sdiff_iff_card_mod_two hT.1, hTcard, Nat.even_iff.mp heven]
    decide
  rw [restrictedSubsum_periodicBernoulli_eq_zero_of_odd hodd, mul_zero]

/-- Concrete even-weight evaluation $t_{(1, 1)}(2; 1) = 1 / 4$. -/
theorem toddCoeff_one_one_two_one : toddCoeff ![1, 1] 2 ![1] = 1 / 4 := by
  rw [toddCoeff_dim_two_mod_two_one]
  simp only [Polynomial.bernoulli_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  norm_num

/-- Sharpness witness for `toddCoeff_eq_higherDedekindSum_of_card_unitCoordSet_le_one`: when
$|\mathrm{unitCoordSet}\,\mathbf{j}| = 2$, $t_{(1, 1)}(2; 1) = 1 / 4 \ne 0 = s_{(1, 1)}(2; 1)$. -/
theorem toddCoeff_one_one_two_one_ne_higherDedekindSum :
    toddCoeff ![1, 1] 2 ![1] ≠ GaussSum.higherDedekindSum ![1, 1] 2 ![1] := by
  have hs : GaussSum.higherDedekindSum ![1, 1] 2 ![1] = 0 := by
    have h1 : (![1, 1] : Fin 2 → ℕ) = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
    rw [h1, GaussSum.higherDedekindSum_dim_two_ones]
    exact GaussSum.dedekindSum_one_two
  rw [toddCoeff_one_one_two_one, hs]; norm_num

end TransitionFormulas

end TauCeti.Toric
