module

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Probability.FiniteFreeProbability.Basic
public import PaperLib.Probability.FiniteFreeProbability.HermiteRoots
public import PaperLib.Probability.FiniteFreeProbability.RootDistribution
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partition-Lattice Moment--Cumulant Formulas and Fractional Finite Free Convolution

This module develops the partition-lattice combinatorics of finite free cumulants and fractional
finite free convolution powers over characteristic-zero fields and `ℝ`:

1. **Multiplicative extensions on `Finpartition`** (`Finpartition.prodCard`), bijection invariance,
   interval factorization (`Finpartition.prodCard_sum_mu_bot`), and Möbius inversion at `⊤`.
2. **Exponential and coefficient--cumulant formulas** (`Polynomial.factorial_mul_coeff_exp_subst`,
   `Polynomial.signedCoeff_eq_sum_finpartition_cumulant`,
   `Polynomial.ite_signedCoeff_eq_sum_finpartition_cumulant`).
3. **Fractional finite free convolution power** (`Polynomial.finiteFreeConvRealPow`), monicity,
   degree, cumulant linearity, semigroup law, natural-power agreement, and dilation equivariance.
4. **Moment--cumulant formulas and low-order identities**
   (`Polynomial.finiteFreeCumulant_eq_sum_finpartition_moment`,
   `Polynomial.rootMoment_eq_sum_finpartition_cumulant`,
   `Polynomial.exists_mvPolynomial_finiteFreeCumulant_eq_leading_add`, and orders `1, 2, 3`).
5. **Cumulants of Hermite polynomials and shifts** (`hermiteReal d`, `D_{1/√d} He_d`,
   `(X - C c) ^ d`, and `p.comp (X - C c)`).

## Main declarations

* `Finpartition.prodCard`, `Finpartition.prodCard_sum_mu_bot`,
  `Finpartition.neg_one_pow_mul_factorial_mul_eq_sum_mu_top`.
* `Polynomial.factorial_mul_coeff_exp_subst`, `Polynomial.signedCoeff_eq_sum_finpartition_cumulant`,
  `Polynomial.ite_signedCoeff_eq_sum_finpartition_cumulant`.
* `Polynomial.finiteFreeConvRealPow`, `Polynomial.finiteFreeCumulant_finiteFreeConvRealPow`,
  `Polynomial.finiteFreeConvRealPow_add`, `Polynomial.finiteFreeConvRealPow_natCast`,
  `Polynomial.signedCoeff_finiteFreeConvRealPow`, `Polynomial.dilate_finiteFreeConvRealPow`.
* `Polynomial.factorial_mul_esymm_roots_eq_sum_finpartition`,
  `Polynomial.finiteFreeCumulant_eq_sum_finpartition_moment`,
  `Polynomial.rootMoment_eq_sum_finpartition_cumulant`,
  `Polynomial.exists_mvPolynomial_finiteFreeCumulant_eq_leading_add`.
* `Polynomial.finiteFreeCumulant_hermiteReal_two`, `Polynomial.finiteFreeAddConv_X_sub_C_pow`,
  `Polynomial.finiteFreeConvRealPow_X_sub_C_pow`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Nat PowerSeries

/-! ### 1. Multiplicative extension of a sequence on `Finpartition` -/

namespace Finpartition

section ProdCard

variable {α R : Type*} [DecidableEq α] [CommMonoid R]

/-- Multiplicative extension of `f : ℕ → R` to `P : Finpartition s` via `∏ B ∈ P.parts, f (#B)`. -/
def prodCard {s : Finset α} (P : Finpartition s) (f : ℕ → R) : R := ∏ B ∈ P.parts, f (#B)

/-- Definitional unfolding of `Finpartition.prodCard`. -/
theorem prodCard_def {s : Finset α} (P : Finpartition s) (f : ℕ → R) :
    P.prodCard f = ∏ B ∈ P.parts, f (#B) := rfl

@[simp, grind =]
theorem prodCard_empty (P : Finpartition (∅ : Finset α)) (f : ℕ → R) : P.prodCard f = 1 := by
  rw [prodCard_def, parts_eq_empty_iff.mpr rfl, prod_empty]

/-- On the discrete partition `⊥`, `prodCard` evaluates to `f 1 ^ (#s)`. -/
theorem prodCard_bot {s : Finset α} (f : ℕ → R) : (⊥ : Finpartition s).prodCard f = f 1 ^ (#s) := by
  have h1 : ∀ B ∈ (⊥ : Finpartition s).parts, f (#B) = f 1 := fun B hB ↦ by
    obtain ⟨_, _, rfl⟩ := mem_bot_iff.mp hB; simp
  rw [prodCard_def, prod_congr rfl h1, prod_const, card_bot]

/-- On the single-block partition `⊤` of a nonempty finset `s`, `prodCard` evaluates to `f (#s)`. -/
theorem prodCard_top {s : Finset α} (hs : s.Nonempty) (f : ℕ → R) :
    (⊤ : Finpartition s).prodCard f = f (#s) := by
  rw [prodCard_def, parts_top hs.ne_empty, prod_singleton]

private lemma card_mapBlock {β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : s ≃ t) {B : Finset α} (hBs : B ⊆ s) : #(mapBlock e B) = #B :=
  (card_bij (fun x hx ↦ (e ⟨x, hBs hx⟩).1)
    (fun x hx ↦ (mem_mapBlock e).mpr ⟨(e ⟨x, hBs hx⟩).2, by simpa using hx⟩)
    (fun _ _ _ _ h ↦ Subtype.mk.inj (e.injective (Subtype.ext h)))
    (fun y hy ↦ let ⟨hyt, hm⟩ := (mem_mapBlock e).mp hy; ⟨(e.symm ⟨y, hyt⟩).1, hm, by simp⟩)).symm

/-- Transporting a partition along a bijection `e : s ≃ t` preserves `prodCard`. -/
theorem prodCard_orderIsoOfSetEquiv {β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : s ≃ t) (P : Finpartition s) (f : ℕ → R) :
    (orderIsoOfSetEquiv e P).prodCard f = P.prodCard f := by
  rw [prodCard_def, prodCard_def, orderIsoOfSetEquiv_apply, mapSetEquiv_def, prod_image]
  · exact prod_congr rfl fun B hB ↦ congrArg f (card_mapBlock e (P.le hB))
  · intro A hA B hB hAB
    rw [← mapBlock_symm_self e (P.le hA), ← mapBlock_symm_self e (P.le hB), hAB]

/-- Congruence for `Finpartition.prodCard` when `f` and `g` agree on all block sizes of `P`. -/
theorem prodCard_congr {s : Finset α} (P : Finpartition s) {f g : ℕ → R}
    (h : ∀ B ∈ P.parts, f (#B) = g (#B)) : P.prodCard f = P.prodCard g := prod_congr rfl h

private lemma prodCard_mul {s : Finset α} (P : Finpartition s) (f g : ℕ → R) :
    P.prodCard (fun k ↦ f k * g k) = P.prodCard f * P.prodCard g := prod_mul_distrib

private lemma prodCard_const {s : Finset α} (P : Finpartition s) (c : R) :
    P.prodCard (fun _ ↦ c) = c ^ (#P.parts) := prod_const c

private lemma prodCard_disjUnionCompl {s u : Finset α} (hu : u ⊆ s) (P : Finpartition u)
    (Q : Finpartition (s \ u)) (f : ℕ → R) :
    (disjUnionCompl hu P Q).prodCard f = P.prodCard f * Q.prodCard f :=
  prod_union (disjoint_parts_compl P Q)

end ProdCard

section IntervalFactorization

variable {R : Type*} [CommRing R]

private lemma sum_finpartition_fin_zero (g : Finpartition (univ : Finset (Fin 0)) → R) :
    ∑ π : Finpartition (univ : Finset (Fin 0)), g π = g ⊥ := by
  have hu : (univ : Finset (Finpartition (univ : Finset (Fin 0)))) = {⊥} := by
    ext π; exact ⟨fun _ ↦ mem_singleton.mpr (ext_of_part fun x _ ↦ x.elim0), fun _ ↦ mem_univ _⟩
  rw [hu, sum_singleton]

private lemma card_bot_fin_zero : #(⊥ : Finpartition (univ : Finset (Fin 0))).parts = 0 := by
  rw [card_bot]; simp

private lemma prodCard_bot_fin_zero (f : ℕ → R) :
    (⊥ : Finpartition (univ : Finset (Fin 0))).prodCard f = 1 := by rw [prodCard_bot]; simp

/-- Interval product factorization on `Finpartition`: for `y k = ∑ σ : Finpartition (Fin k),
μ(⊥, σ) * σ.prodCard x`, every `π : Finpartition (Fin n)` satisfies
`π.prodCard y = ∑ σ ∈ Iic π, μ(⊥, σ) * σ.prodCard x`. -/
theorem prodCard_sum_mu_bot {n : ℕ} (x : ℕ → R) (π : Finpartition (univ : Finset (Fin n))) :
    π.prodCard (fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
        IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x) =
      ∑ σ ∈ Iic π, IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x := by
  have hstep : π.prodCard (fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
        IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x) =
      ∏ B : π.parts, ∑ ρ : Finpartition B.1, IncidenceAlgebra.mu R ⊥ ρ * ρ.prodCard x := by
    rw [prodCard_def, ← prod_coe_sort π.parts]
    refine prod_congr rfl fun B _ ↦ ?_
    let e : (univ : Finset (Fin (#B.1))) ≃ B.1 := Fintype.equivOfCardEq (by simp)
    refine Fintype.sum_equiv (orderIsoOfSetEquiv e).toEquiv _ _ fun σ ↦ ?_
    have hmu := IncidenceAlgebra.mu_orderIsoOfSetEquiv (𝕜 := R) e ⊥ σ
    rw [OrderIso.map_bot] at hmu
    exact congrArg₂ (· * ·) hmu.symm (prodCard_orderIsoOfSetEquiv e σ x).symm
  rw [hstep, Fintype.prod_sum, ← sum_coe_sort (Iic π)]
  let eSub : ↥(Iic π) ≃ Set.Iic π := Equiv.subtypeEquivRight fun _ ↦ mem_Iic.trans Set.mem_Iic.symm
  refine (Fintype.sum_equiv (eSub.trans π.IicOrderIso.toEquiv) _ _ fun σ ↦ ?_).symm
  have hσπ : σ.1 ≤ π := mem_Iic.mp σ.2
  have hp : ∀ B : π.parts, (π.IicOrderIso (eSub σ) B).parts = σ.1.subparts B.1 := fun B ↦ by
    change (σ.1.restrict (π.le B.2)).parts = σ.1.subparts B.1
    rw [← restrictPart_eq_restrict σ.1 hσπ B.2, parts_restrictPart]
  have hbiU := biUnion_subparts_eq_parts hσπ
  have hdisj := pairwiseDisjoint_subparts σ.1 π
  have hmu_eq : IncidenceAlgebra.mu R ⊥ σ.1 =
      ∏ B : π.parts, IncidenceAlgebra.mu R ⊥ (π.IicOrderIso (eSub σ) B) := by
    rw [IncidenceAlgebra.mu_bot_finpartition]
    have hfac : ∏ C ∈ σ.1.parts, ((#C - 1)! : R) =
        ∏ B : π.parts, ∏ C ∈ (π.IicOrderIso (eSub σ) B).parts, ((#C - 1)! : R) := by
      rw [← hbiU, prod_biUnion hdisj, ← prod_coe_sort π.parts]
      exact prod_congr rfl fun B _ ↦ by rw [hp B]
    have hexp : #(univ : Finset (Fin n)) - #σ.1.parts =
        ∑ B : π.parts, (#B.1 - #(π.IicOrderIso (eSub σ) B).parts) := by
      have h1 : ∑ B : π.parts, #(π.IicOrderIso (eSub σ) B).parts = #σ.1.parts := by
        rw [← hbiU, card_biUnion hdisj, ← sum_coe_sort π.parts]
        exact sum_congr rfl fun B _ ↦ by rw [hp B]
      have h2 : ∑ B : π.parts, #B.1 = #(univ : Finset (Fin n)) := by
        rw [sum_coe_sort π.parts, π.sum_card_parts]
      have hadd : (∑ B : π.parts, (#B.1 - #(π.IicOrderIso (eSub σ) B).parts)) +
          ∑ B : π.parts, #(π.IicOrderIso (eSub σ) B).parts = ∑ B : π.parts, #B.1 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ ↦ Nat.sub_add_cancel (card_parts_le_card _)
      omega
    rw [hexp, hfac, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun _ _ ↦ (IncidenceAlgebra.mu_bot_finpartition _).symm
  have hprod_eq : σ.1.prodCard x = ∏ B : π.parts, (π.IicOrderIso (eSub σ) B).prodCard x := by
    rw [prodCard_def, ← hbiU, prod_biUnion hdisj, ← prod_coe_sort π.parts]
    exact prod_congr rfl fun B _ ↦ by rw [prodCard_def, hp B]
  rw [hmu_eq, hprod_eq, ← prod_mul_distrib]; rfl

/-- Möbius inversion at `⊤` for multiplicative partition sums (`n ≥ 1`): recovers
`(-1)^{n-1} (n-1)! x_n` from `y k = ∑ σ : Finpartition (Fin k), μ(⊥, σ) * σ.prodCard x`. -/
theorem neg_one_pow_mul_factorial_mul_eq_sum_mu_top {n : ℕ} (hn : 1 ≤ n) (x : ℕ → R) :
    (-1 : R) ^ (n - 1) * ((n - 1)! : R) * x n =
      ∑ π : Finpartition (univ : Finset (Fin n)),
        π.prodCard (fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
            IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x) * IncidenceAlgebra.mu R π ⊤ := by
  have hinv := (IncidenceAlgebra.moebius_inversion_bot_iff
    (α := Finpartition (univ : Finset (Fin n))) (M := R)
    (f := fun σ ↦ IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x)
    (g := fun π ↦ π.prodCard fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
      IncidenceAlgebra.mu R ⊥ σ * σ.prodCard x)).mp (prodCard_sum_mu_bot (n := n) x) ⊤
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  rw [IncidenceAlgebra.mu_bot_top_finpartition hne, prodCard_top hne, card_univ,
    Fintype.card_fin] at hinv
  rw [hinv, Iic_top]
  exact sum_congr rfl fun π _ ↦ by rw [zsmul_eq_mul, IncidenceAlgebra.intCast_mu, mul_comm]

end IntervalFactorization

end Finpartition

/-! ### 2. Exponential formula and coefficient--cumulant formula -/

namespace Polynomial

section PowerSeriesHelpers

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private lemma constantCoeff_smul_zero (t : R) {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) : PowerSeries.constantCoeff (t • g) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, smul_zero]

private lemma constantCoeff_exp_subst {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.constantCoeff ((PowerSeries.exp R).subst g) = 1 := by
  rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg,
    PowerSeries.constantCoeff_exp, map_one]

private lemma derivative_exp_subst {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.derivative ((PowerSeries.exp R).subst g) =
      (PowerSeries.exp R).subst g * PowerSeries.derivative g := by
  rw [PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hg),
    PowerSeries.derivative_exp]

private lemma exp_subst_zero : (PowerSeries.exp R).subst (0 : PowerSeries R) = 1 := by
  rw [PowerSeries.subst_zero_eq_C_constantCoeff, PowerSeries.constantCoeff_exp]
  ext k
  change MvPowerSeries.coeff (Finsupp.single () k) _ = PowerSeries.coeff k (1 : PowerSeries R)
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_C]
  simp only [PowerSeries.coeff_one, Finsupp.single_eq_zero]
  split_ifs <;> rfl

private lemma exp_subst_mul_neg {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.exp R).subst g * (PowerSeries.exp R).subst (-g) = 1 := by
  have hng : PowerSeries.constantCoeff (-g) = 0 := by simp [hg]
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  refine PowerSeries.derivative.ext ?_ ?_
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_exp_subst hg,
      derivative_exp_subst hng, map_neg, PowerSeries.derivative_one]; ring
  · rw [map_mul, constantCoeff_exp_subst hg, constantCoeff_exp_subst hng, mul_one, map_one]

private lemma exp_subst_add {g h : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0)
    (hh : PowerSeries.constantCoeff h = 0) :
    (PowerSeries.exp R).subst (g + h) =
      (PowerSeries.exp R).subst g * (PowerSeries.exp R).subst h := by
  have hgh : PowerSeries.constantCoeff (g + h) = 0 := by simp [hg, hh]
  have hng : PowerSeries.constantCoeff (-g) = 0 := by simp [hg]
  have hnh : PowerSeries.constantCoeff (-h) = 0 := by simp [hh]
  have : HasUniqueDiv R := HasUniqueDiv.of_module_rat R
  have hprod : (PowerSeries.exp R).subst (g + h) *
      ((PowerSeries.exp R).subst (-g) * (PowerSeries.exp R).subst (-h)) = 1 := by
    refine PowerSeries.derivative.ext ?_ ?_
    · rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, derivative_exp_subst hgh, derivative_exp_subst hng, derivative_exp_subst hnh,
        map_add, map_neg, map_neg, PowerSeries.derivative_one]; ring
    · rw [map_mul, map_mul, constantCoeff_exp_subst hgh, constantCoeff_exp_subst hng,
        constantCoeff_exp_subst hnh, mul_one, mul_one, map_one]
  have hinv : ((PowerSeries.exp R).subst (-g) * (PowerSeries.exp R).subst (-h)) *
      ((PowerSeries.exp R).subst g * (PowerSeries.exp R).subst h) = 1 := by
    linear_combination ((PowerSeries.exp R).subst h * (PowerSeries.exp R).subst (-h)) *
      exp_subst_mul_neg hg + exp_subst_mul_neg hh
  linear_combination ((PowerSeries.exp R).subst g * (PowerSeries.exp R).subst h) * hprod -
    (PowerSeries.exp R).subst (g + h) * hinv

private lemma exp_subst_logOf {f : PowerSeries R} (hf : PowerSeries.constantCoeff f = 1) :
    (PowerSeries.exp R).subst (PowerSeries.logOf f) = f := by
  have hsub : PowerSeries.HasSubst (f - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf])
  rw [PowerSeries.logOf_eq,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hsub (PowerSeries.exp R),
    PowerSeries.subst_exp_log R, PowerSeries.subst_add hsub, ← PowerSeries.coe_substAlgHom hsub,
    map_one, PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_X hsub, add_sub_cancel]

private lemma logOf_exp_subst {g : PowerSeries R} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.logOf ((PowerSeries.exp R).subst g) = g := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  have h1 : (1 : PowerSeries R).subst g = 1 := by rw [← PowerSeries.coe_substAlgHom hsub, map_one]
  rw [PowerSeries.logOf_eq, ← h1, ← PowerSeries.subst_sub hsub,
    ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hsub (PowerSeries.log R),
    PowerSeries.subst_log_exp_sub_one R, PowerSeries.subst_X hsub]

omit [CharZero R] in
private lemma coeff_subst_eq_of_coeff_eq (f : PowerSeries R) {a b : PowerSeries R}
    (ha : PowerSeries.HasSubst a) (hb : PowerSeries.HasSubst b) {d : ℕ}
    (hab : ∀ i ≤ d, PowerSeries.coeff i a = PowerSeries.coeff i b) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (f.subst a) = PowerSeries.coeff r (f.subst b) := by
  have hpow : ∀ (m i : ℕ), i ≤ d → PowerSeries.coeff i (a ^ m) = PowerSeries.coeff i (b ^ m) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
      intro i hi; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy ↦ ?_
      have hx : xy.1 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2).trans hi
      have hy : xy.2 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1).trans hi
      rw [ih xy.1 hx, hab xy.2 hy]
  rw [PowerSeries.coeff_subst' ha, PowerSeries.coeff_subst' hb]
  exact finsum_congr fun m ↦ by rw [hpow m r hr]

private lemma coeff_logOf_eq_of_coeff_eq {f g : PowerSeries R}
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1) {d : ℕ}
    (hfg : ∀ i ≤ d, PowerSeries.coeff i f = PowerSeries.coeff i g) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (PowerSeries.logOf f) = PowerSeries.coeff r (PowerSeries.logOf g) := by
  rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
  exact coeff_subst_eq_of_coeff_eq (PowerSeries.log R)
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hf]))
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hg]))
    (fun i hi ↦ by rw [map_sub, map_sub, hfg i hi]) hr

omit [CharZero R] in
private lemma eq_of_signedCoeff_eq {d : ℕ} {p q : R[X]} (hp : p.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (h : ∀ r ≤ d, signedCoeff d p r = signedCoeff d q r) : p = q := by
  conv_lhs => rw [eq_sum_signedCoeff hp]
  conv_rhs => rw [eq_sum_signedCoeff hq]
  exact Finset.sum_congr rfl fun r hr ↦ by rw [h r (Nat.lt_succ_iff.mp (mem_range.mp hr))]

end PowerSeriesHelpers

section ExpAndCoeffCumulant

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private lemma sum_finpartition_prodCard_of_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (hcard : #s = #t) (w : ℕ → R) :
    ∑ π : Finpartition s, π.prodCard w = ∑ π : Finpartition t, π.prodCard w := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simp [hcard])
  exact Fintype.sum_equiv (Finpartition.orderIsoOfSetEquiv e).toEquiv _ _ fun π ↦
    (Finpartition.prodCard_orderIsoOfSetEquiv e π w).symm

omit [CharZero R] in
private lemma sum_finpartition_succ_prodCard (n : ℕ) (w : ℕ → R) :
    ∑ π : Finpartition (univ : Finset (Fin (n + 1))), π.prodCard w =
      ∑ k ∈ range (n + 1), (n.choose k : R) * w (k + 1) *
        ∑ ρ : Finpartition (univ : Finset (Fin (n - k))), ρ.prodCard w := by
  let last : Fin (n + 1) := Fin.last n
  let lastBlocks : Finset (Finset (Fin (n + 1))) :=
    (univ : Finset (Fin (n + 1))).powerset.filter fun B ↦ last ∈ B
  have hdisj : ∀ (B : Finset (Fin (n + 1))) (π : Finpartition (univ : Finset (Fin (n + 1)))),
      π.part last = B →
      Finpartition.disjUnionCompl (subset_univ B) (⊤ : Finpartition B)
        (π.restrict (sdiff_subset : (univ : Finset (Fin (n + 1))) \ B ⊆ univ)) = π := by
    intro B π hpart
    have hBπ : B ∈ π.parts := hpart ▸ π.part_mem.mpr (mem_univ last)
    refine Finpartition.ext_of_part fun x hx ↦ ?_
    by_cases hxB : x ∈ B
    · rw [Finpartition.part_disjUnionCompl_of_mem (subset_univ B) _ _ hxB,
        Finpartition.part_top hxB, π.part_eq_of_mem hBπ hxB]
    · rw [Finpartition.part_disjUnionCompl_of_notMem (subset_univ B) _ _ hx hxB,
        Finpartition.part_restrict _ _ (mem_sdiff.mpr ⟨hx, hxB⟩)]
      exact inter_eq_left.mpr fun y hy ↦ mem_sdiff.mpr ⟨mem_univ y, fun hyB ↦
        hxB (π.eq_of_mem_parts (π.part_mem.mpr hx) hBπ hy hyB ▸ π.mem_part hx)⟩
  have hfiber : ∑ π : Finpartition (univ : Finset (Fin (n + 1))), π.prodCard w =
      ∑ B ∈ lastBlocks, ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin (n + 1))))).filter
        (fun π ↦ π.part last = B), π.prodCard w := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun π : Finpartition (univ : Finset (Fin (n + 1))) ↦ π.part last)]
    exact fun π _ ↦ mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), π.mem_part (mem_univ last)⟩
  have hblock : ∀ B ∈ lastBlocks,
      ∑ π ∈ (univ : Finset (Finpartition (univ : Finset (Fin (n + 1))))).filter
        (fun π ↦ π.part last = B), π.prodCard w =
        w (#B) * ∑ ρ : Finpartition ((univ : Finset (Fin (n + 1))) \ B), ρ.prodCard w := by
    intro B hB
    have hlastB : last ∈ B := (mem_filter.mp hB).2
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun π _ ↦ π.restrict (sdiff_subset : (univ : Finset (Fin (n + 1))) \ B ⊆ univ))
      (fun _ _ ↦ mem_univ _)
      (fun π₁ hπ₁ π₂ hπ₂ hr ↦ by
        rw [← hdisj B π₁ (mem_filter.mp hπ₁).2, ← hdisj B π₂ (mem_filter.mp hπ₂).2, hr])
      (fun ρ _ ↦ ⟨Finpartition.disjUnionCompl (subset_univ B) (⊤ : Finpartition B) ρ,
        mem_filter.mpr ⟨mem_univ _, by
          rw [Finpartition.part_disjUnionCompl_of_mem (subset_univ B) _ _ hlastB,
            Finpartition.part_top hlastB]⟩,
        Finpartition.ext_of_part fun x hx ↦ by
          rw [Finpartition.part_restrict _ _ hx,
            Finpartition.part_disjUnionCompl_of_notMem (subset_univ B) _ _
              (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2, inter_eq_left.mpr (ρ.part_subset x)]⟩)
      (fun π hπ ↦ by
        conv_lhs => rw [← hdisj B π (mem_filter.mp hπ).2]
        rw [Finpartition.prodCard_disjUnionCompl, Finpartition.prodCard_top ⟨last, hlastB⟩])
  rw [hfiber, Finset.sum_congr rfl hblock]
  have hbij : ∑ B ∈ lastBlocks,
        w (#B) * ∑ ρ : Finpartition ((univ : Finset (Fin (n + 1))) \ B), ρ.prodCard w =
      ∑ S ∈ ((univ : Finset (Fin (n + 1))).erase last).powerset,
        w (#S + 1) * ∑ ρ : Finpartition (univ : Finset (Fin (n - #S))), ρ.prodCard w := by
    refine Finset.sum_bij (fun B _ ↦ B.erase last)
      (fun B _ ↦ mem_powerset.mpr fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩)
      (fun B₁ hB₁ B₂ hB₂ heq ↦ by
        rw [← insert_erase (mem_filter.mp hB₁).2, ← insert_erase (mem_filter.mp hB₂).2, heq])
      (fun S hS ↦ ⟨insert last S,
        mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self last S⟩,
        erase_insert fun hm ↦ (mem_erase.mp (mem_powerset.mp hS hm)).1 rfl⟩)
      (fun B hB ↦ ?_)
    have hlastB : last ∈ B := (mem_filter.mp hB).2
    have hcardB : #(B.erase last) + 1 = #B := by
      rw [card_erase_of_mem hlastB]; have := Finset.card_pos.mpr ⟨last, hlastB⟩; omega
    have hcs : #((univ : Finset (Fin (n + 1))) \ B) =
        #(univ : Finset (Fin (n - #(B.erase last)))) := by
      rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, card_univ,
        Fintype.card_fin]; omega
    rw [hcardB, sum_finpartition_prodCard_of_card_eq hcs]
  rw [hbij, ← Finset.sum_fiberwise_of_maps_to (t := range (n + 1)) (g := Finset.card) (fun S hS ↦ by
    have := card_le_card (mem_powerset.mp hS)
    rw [card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin] at this
    exact mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← powersetCard_eq_filter,
    Finset.sum_congr rfl (fun S hS ↦ by rw [(mem_powersetCard.mp hS).2]),
    Finset.sum_const, card_powersetCard, card_erase_of_mem (mem_univ last), card_univ,
    Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_assoc]

/-- **Exponential formula on `Finpartition`**: if `g : PowerSeries R` has `constantCoeff g = 0`,
then `(n ! : R) * coeff n (exp(g)) = ∑ π : Finpartition (Fin n), π.prodCard (k ! * coeff k g)`. -/
theorem factorial_mul_coeff_exp_subst {g : PowerSeries R}
    (hg : PowerSeries.constantCoeff g = 0) (n : ℕ) :
    (n ! : R) * PowerSeries.coeff n ((PowerSeries.exp R).subst g) =
      ∑ π : Finpartition (univ : Finset (Fin n)),
        π.prodCard fun k ↦ (k ! : R) * PowerSeries.coeff k g := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [Nat.factorial_zero, Nat.cast_one, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_exp_subst hg, Finpartition.sum_finpartition_fin_zero,
        Finpartition.prodCard_bot_fin_zero]
    | succ m =>
      have hderiv := congrArg (PowerSeries.coeff m) (derivative_exp_subst hg)
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hderiv
      have hmul : ((m + 1)! : R) * PowerSeries.coeff (m + 1) ((PowerSeries.exp R).subst g) =
          (m ! : R) * ∑ j ∈ range (m + 1),
            PowerSeries.coeff j ((PowerSeries.exp R).subst g) *
              PowerSeries.coeff (m - j) (PowerSeries.derivative g) := by
        rw [← hderiv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [hmul, Finset.mul_sum, sum_finpartition_succ_prodCard, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega,
        PowerSeries.coeff_derivative, ← ih (m - k) (by omega)]
      have hchoose : (m.choose k : R) * (k ! : R) * ((m - k)! : R) = (m ! : R) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← hchoose]; ring

omit [CharZero R] in
private lemma prodCard_neg_mul_factorial_pred (d n : ℕ) (f : ℕ → R)
    (π : Finpartition (univ : Finset (Fin n))) :
    (π.prodCard fun k ↦ -(d : R) * ((k - 1)! : R) * f k) =
      (-1 : R) ^ n * ((d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π * π.prodCard f) := by
  have h1 : (π.prodCard fun k ↦ -(d : R) * ((k - 1)! : R) * f k) =
      (-1 : R) ^ (#π.parts) * (d : R) ^ (#π.parts) *
        (∏ B ∈ π.parts, ((#B - 1)! : R)) * π.prodCard f := by
    have heq : (fun k ↦ -(d : R) * ((k - 1)! : R) * f k) =
        fun k ↦ (-1 : R) * (d : R) * ((k - 1)! : R) * f k := by ext k; ring
    rw [heq, Finpartition.prodCard_def, Finpartition.prodCard_def, prod_mul_distrib,
      prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
  rw [h1, IncidenceAlgebra.mu_bot_finpartition]
  have hle : #π.parts ≤ n := by simpa using Finpartition.card_parts_le_card π
  have hu : #(univ : Finset (Fin n)) = n := by simp
  rw [hu]
  have hsign : (-1 : R) ^ n * (-1 : R) ^ (n - #π.parts) = (-1 : R) ^ (#π.parts) := by
    rw [← pow_add, show n + (n - #π.parts) = 2 * (n - #π.parts) + #π.parts by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [← hsign]; ring

/-- **Coefficient--cumulant formula (Arizmendi--Perales)**: for monic degree-`d` `p` and `n ≤ d`,
`a_n^p = ((d)_n / (d^n · n!)) · ∑_{π ∈ P(n)} d^{|π|} · μ(⊥, π) · κ_π(p)`. -/
theorem signedCoeff_eq_sum_finpartition_cumulant {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) {n : ℕ} (hn : n ≤ d) :
    signedCoeff d p n =
      ((d.descFactorial n : R) / ((d : R) ^ n * (n ! : R))) *
        ∑ π : Finpartition (univ : Finset (Fin n)),
          (d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π *
            π.prodCard (finiteFreeCumulant d p) := by
  cases n with
  | zero =>
    rw [signedCoeff_zero_of_monic hp hd, Nat.descFactorial_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one, div_one, one_mul, Finpartition.sum_finpartition_fin_zero,
      Finpartition.card_bot_fin_zero, pow_zero, IncidenceAlgebra.mu_self,
      Finpartition.prodCard_bot_fin_zero, mul_one, mul_one]
  | succ m =>
    have hd_ne : (d : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdesc_ne : (d.descFactorial (m + 1) : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
    have hfac_ne : ((m + 1)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hG1 := constantCoeff_finiteFreeGenSeries hp hd
    have hexp := factorial_mul_coeff_exp_subst (PowerSeries.constantCoeff_logOf hG1) (m + 1)
    rw [exp_subst_logOf hG1, coeff_finiteFreeGenSeries, ite_eq_left hn] at hexp
    have hterm : ∀ π : Finpartition (univ : Finset (Fin (m + 1))),
        (π.prodCard fun k ↦
            (k ! : R) * PowerSeries.coeff k (PowerSeries.logOf (finiteFreeGenSeries d p))) =
          (-1 : R) ^ (m + 1) * ((d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π *
            π.prodCard (finiteFreeCumulant d p)) := by
      intro π
      rw [← prodCard_neg_mul_factorial_pred]
      refine Finpartition.prodCard_congr π fun B hB ↦ ?_
      have hBpos : 1 ≤ #B := (π.nonempty_of_mem_parts hB).card_pos
      have hBk : (#B : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((#B)! : R) = (#B : R) * ((#B - 1)! : R) := by
        exact_mod_cast (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hBpos)).symm
      rw [finiteFreeCumulant_eq_coeff_logOf d p hBpos, hfac]
      field_simp [hd_ne, hBk]
    simp_rw [hterm, ← Finset.mul_sum] at hexp
    rw [neg_eq_neg_one_mul (d : R), mul_pow] at hexp
    have hcancel : ((m + 1)! : R) * ((d : R) ^ (m + 1) * signedCoeff d p (m + 1) /
          (d.descFactorial (m + 1) : R)) =
        ∑ π : Finpartition (univ : Finset (Fin (m + 1))),
          (d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π *
            π.prodCard (finiteFreeCumulant d p) := by
      apply mul_left_cancel₀ (pow_ne_zero (m + 1) (by norm_num : (-1 : R) ≠ 0))
      calc (-1 : R) ^ (m + 1) * (((m + 1)! : R) *
            ((d : R) ^ (m + 1) * signedCoeff d p (m + 1) / (d.descFactorial (m + 1) : R)))
          = ((m + 1)! : R) * ((-1 : R) ^ (m + 1) * (d : R) ^ (m + 1) * signedCoeff d p (m + 1) /
              (d.descFactorial (m + 1) : R)) := by ring
        _ = _ := hexp
    rw [← hcancel]; field_simp [hdesc_ne, pow_ne_zero (m + 1) hd_ne, hfac_ne]

/-- Unguarded-`n` coefficient--cumulant formula valid for all `n : ℕ`. -/
theorem ite_signedCoeff_eq_sum_finpartition_cumulant {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (n : ℕ) :
    (if n ≤ d then signedCoeff d p n else 0) =
      ((d.descFactorial n : R) / ((d : R) ^ n * (n ! : R))) *
        ∑ π : Finpartition (univ : Finset (Fin n)),
          (d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π *
            π.prodCard (finiteFreeCumulant d p) := by
  split_ifs with hn
  · exact signedCoeff_eq_sum_finpartition_cumulant hp hd hn
  · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hn), Nat.cast_zero, zero_div, zero_mul]

end ExpAndCoeffCumulant

/-! ### 3. Fractional finite free convolution power -/

section RealPow

variable {R : Type*} [Field R] [CharZero R]

/-- The fractional finite free convolution power `p^{⊞_d t}` of a degree-`d` polynomial `p` for
`t : R`, constructed so that `G_{p^{⊞_d t}}^d(s) ≡ exp(t · log G_p^d(s)) (mod s^{d+1})`. -/
def finiteFreeConvRealPow (d : ℕ) (p : R[X]) (t : R) : R[X] :=
  if d = 0 then 1
  else
    ∑ r ∈ range (d + 1),
      C ((-1 : R) ^ r *
        (((d.descFactorial r : R) / (-(d : R)) ^ r) *
          PowerSeries.coeff r
            ((PowerSeries.exp R).subst
              (t • PowerSeries.logOf (finiteFreeGenSeries d p))))) *
        X ^ (d - r)

/-- Definitional unfolding of `Polynomial.finiteFreeConvRealPow`. -/
theorem finiteFreeConvRealPow_def (d : ℕ) (p : R[X]) (t : R) :
    finiteFreeConvRealPow d p t =
      if d = 0 then 1
      else
        ∑ r ∈ range (d + 1),
          C ((-1 : R) ^ r *
            (((d.descFactorial r : R) / (-(d : R)) ^ r) *
              PowerSeries.coeff r
                ((PowerSeries.exp R).subst
                  (t • PowerSeries.logOf (finiteFreeGenSeries d p))))) *
            X ^ (d - r) := rfl

private lemma natDegree_finiteFreeConvRealPow_le (d : ℕ) (p : R[X]) (t : R) :
    (finiteFreeConvRealPow d p t).natDegree ≤ d := by
  rw [finiteFreeConvRealPow_def]
  split_ifs with hd0
  · subst hd0; simp
  · exact natDegree_sum_le_of_forall_le _ _ fun r _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le d r)

private lemma signedCoeff_finiteFreeConvRealPow_of_pos {d : ℕ} (hd0 : d ≠ 0) (p : R[X]) (t : R)
    {r : ℕ} (hr : r ≤ d) :
    signedCoeff d (finiteFreeConvRealPow d p t) r =
      ((d.descFactorial r : R) / (-(d : R)) ^ r) *
        PowerSeries.coeff r
          ((PowerSeries.exp R).subst (t • PowerSeries.logOf (finiteFreeGenSeries d p))) := by
  rw [signedCoeff_def, finiteFreeConvRealPow_def, ite_eq_right hd0, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left rfl, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro s hs hne; rw [mem_range] at hs; exact ite_eq_right (by omega)
  · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot

private lemma coeff_d_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (t : R) : (finiteFreeConvRealPow d p t).coeff d = 1 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [finiteFreeConvRealPow_def]
  · have h0 := signedCoeff_finiteFreeConvRealPow_of_pos hd0 p t (Nat.zero_le d)
    rw [signedCoeff_zero, Nat.descFactorial_zero, Nat.cast_one, pow_zero, div_one, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_exp_subst (constantCoeff_smul_zero t
        (PowerSeries.constantCoeff_logOf (constantCoeff_finiteFreeGenSeries hp hd)))] at h0
    exact h0

/-- The fractional convolution power `p^{⊞_d t}` of a monic degree-`d` polynomial is monic. -/
theorem finiteFreeConvRealPow_monic {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (t : R) : (finiteFreeConvRealPow d p t).Monic := by
  have hc := coeff_d_finiteFreeConvRealPow hp hd t
  have hdeg : (finiteFreeConvRealPow d p t).natDegree = d :=
    le_antisymm (natDegree_finiteFreeConvRealPow_le d p t)
      (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  rw [Monic, leadingCoeff, hdeg, hc]

/-- The fractional convolution power `p^{⊞_d t}` of a monic degree-`d` polynomial has degree `d`. -/
theorem natDegree_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (t : R) : (finiteFreeConvRealPow d p t).natDegree = d :=
  le_antisymm (natDegree_finiteFreeConvRealPow_le d p t)
    (le_natDegree_of_ne_zero (by rw [coeff_d_finiteFreeConvRealPow hp hd t]; exact one_ne_zero))

/-- For monic degree-`d` `p` and `r ≤ d`, `[s^r] G_{p^{⊞_d t}}^d = [s^r] exp(t · log G_p^d(s))`. -/
theorem coeff_finiteFreeGenSeries_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (t : R) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (finiteFreeGenSeries d (finiteFreeConvRealPow d p t)) =
      PowerSeries.coeff r
        ((PowerSeries.exp R).subst (t • PowerSeries.logOf (finiteFreeGenSeries d p))) := by
  by_cases hd0 : d = 0
  · subst hd0; rcases Nat.le_zero.mp hr with rfl
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_finiteFreeGenSeries (finiteFreeConvRealPow_monic hp hd t)
        (natDegree_finiteFreeConvRealPow hp hd t),
      constantCoeff_exp_subst (constantCoeff_smul_zero t
        (PowerSeries.constantCoeff_logOf (constantCoeff_finiteFreeGenSeries hp hd)))]
  · rw [coeff_finiteFreeGenSeries, ite_eq_left hr,
      signedCoeff_finiteFreeConvRealPow_of_pos hd0 p t hr]
    have hdesc : (d.descFactorial r : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hr).ne'
    have hpow : (-(d : R)) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd0))
    field_simp [hdesc, hpow]

private lemma poly_eq_of_coeff_genSeries_eq {d : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d)
    (h : ∀ i ≤ d,
      PowerSeries.coeff i (finiteFreeGenSeries d p) =
        PowerSeries.coeff i (finiteFreeGenSeries d q)) : p = q := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 := h 0 le_rfl
    simp only [coeff_finiteFreeGenSeries, le_refl, ↓reduceIte, pow_zero, one_mul,
      signedCoeff_zero, Nat.descFactorial_zero, Nat.cast_one, div_one] at h0
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hp),
      eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hq), h0]
  · refine eq_of_signedCoeff_eq hp hq fun i hid ↦ ?_
    have hci := h i hid
    simp only [coeff_finiteFreeGenSeries, hid, ↓reduceIte] at hci
    have hden : (d.descFactorial i : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hid).ne'
    have hpow : (-(d : R)) ^ i ≠ 0 := pow_ne_zero i (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne'))
    exact mul_left_cancel₀ hpow ((div_left_inj₀ hden).mp hci)

/-- **Cumulant linearity for fractional convolution powers**: for monic degree-`d` `p`, `t : R`,
and `1 ≤ k ≤ d`, `κ_k(p^{⊞_d t}) = t · κ_k(p)`. -/
theorem finiteFreeCumulant_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (t : R) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (finiteFreeConvRealPow d p t) k = t * finiteFreeCumulant d p k := by
  have hlog0 := constantCoeff_smul_zero t
    (PowerSeries.constantCoeff_logOf (constantCoeff_finiteFreeGenSeries hp hd))
  rw [finiteFreeCumulant_eq_coeff_logOf d _ hk1, finiteFreeCumulant_eq_coeff_logOf d p hk1,
    coeff_logOf_eq_of_coeff_eq
      (constantCoeff_finiteFreeGenSeries (finiteFreeConvRealPow_monic hp hd t)
        (natDegree_finiteFreeConvRealPow hp hd t))
      (constantCoeff_exp_subst hlog0)
      (fun i hi ↦ coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd t hi) hkd,
    logOf_exp_subst hlog0, map_smul, smul_eq_mul]; ring

/-- **Additive semigroup law**: `p^{⊞_d (s + t)} = p^{⊞_d s} ⊞_d p^{⊞_d t}`. -/
theorem finiteFreeConvRealPow_add {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (s t : R) :
    finiteFreeConvRealPow d p (s + t) =
      finiteFreeAddConv d (finiteFreeConvRealPow d p s) (finiteFreeConvRealPow d p t) := by
  refine poly_eq_of_coeff_genSeries_eq
    (natDegree_finiteFreeConvRealPow_le d p (s + t))
    (natDegree_finiteFreeAddConv_le d _ _) fun r hr ↦ ?_
  have hlog0 := PowerSeries.constantCoeff_logOf (constantCoeff_finiteFreeGenSeries hp hd)
  rw [coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd (s + t) hr,
    coeff_finiteFreeGenSeries_finiteFreeAddConv d _ _ hr, add_smul,
    exp_subst_add (constantCoeff_smul_zero s hlog0) (constantCoeff_smul_zero t hlog0),
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy ↦ ?_
  have hx : xy.1 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_right xy.1 xy.2).trans hr
  have hy : xy.2 ≤ d := (Finset.mem_antidiagonal.mp hxy ▸ Nat.le_add_left xy.2 xy.1).trans hr
  rw [coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd s hx,
    coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd t hy]

/-- Zeroth fractional convolution power: `p^{⊞_d 0} = X ^ d`. -/
theorem finiteFreeConvRealPow_zero {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d) :
    finiteFreeConvRealPow d p 0 = X ^ d := by
  refine poly_eq_of_coeff_genSeries_eq
    (natDegree_finiteFreeConvRealPow_le d p 0) (natDegree_X_pow_le d) fun r hr ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd 0 hr, zero_smul, exp_subst_zero,
    finiteFreeGenSeries_X_pow]

/-- First fractional convolution power: `p^{⊞_d 1} = p`. -/
theorem finiteFreeConvRealPow_one {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d) :
    finiteFreeConvRealPow d p 1 = p := by
  refine poly_eq_of_coeff_genSeries_eq
    (natDegree_finiteFreeConvRealPow_le d p 1) hd.le fun r hr ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeConvRealPow hp hd 1 hr, one_smul,
    exp_subst_logOf (constantCoeff_finiteFreeGenSeries hp hd)]

/-- On natural numbers, `finiteFreeConvRealPow d p (n : R)` agrees with `finiteFreeAddConvPow`. -/
theorem finiteFreeConvRealPow_natCast {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (n : ℕ) : finiteFreeConvRealPow d p (n : R) = finiteFreeAddConvPow d p n := by
  induction n with
  | zero => rw [Nat.cast_zero, finiteFreeConvRealPow_zero hp hd, finiteFreeAddConvPow_zero]
  | succ m ih =>
    rw [Nat.cast_succ, finiteFreeConvRealPow_add hp hd (m : R) 1, ih,
      finiteFreeConvRealPow_one hp hd, finiteFreeAddConvPow_succ]

/-- Explicit partition-sum formula for the signed reverse coefficients of `p^{⊞_d t}`. -/
theorem signedCoeff_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (t : R) {n : ℕ} (hn : n ≤ d) :
    signedCoeff d (finiteFreeConvRealPow d p t) n =
      ((d.descFactorial n : R) / ((d : R) ^ n * (n ! : R))) *
        ∑ π : Finpartition (univ : Finset (Fin n)),
          (d : R) ^ (#π.parts) * IncidenceAlgebra.mu R ⊥ π *
            t ^ (#π.parts) * π.prodCard (finiteFreeCumulant d p) := by
  rw [signedCoeff_eq_sum_finpartition_cumulant (finiteFreeConvRealPow_monic hp hd t)
    (natDegree_finiteFreeConvRealPow hp hd t) hn]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hcongr : π.prodCard (finiteFreeCumulant d (finiteFreeConvRealPow d p t)) =
      π.prodCard (fun k ↦ t * finiteFreeCumulant d p k) :=
    Finpartition.prodCard_congr π fun B hB ↦ finiteFreeCumulant_finiteFreeConvRealPow hp hd t
      (π.nonempty_of_mem_parts hB).card_pos
      ((by simpa using card_le_card (subset_univ B) : #B ≤ n).trans hn)
  rw [hcongr, Finpartition.prodCard_mul, Finpartition.prodCard_const]; ring

/-- Dilation commutes with fractional finite free convolution powers. -/
theorem dilate_finiteFreeConvRealPow {d : ℕ} {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d)
    (a t : R) :
    dilate d a (finiteFreeConvRealPow d p t) = finiteFreeConvRealPow d (dilate d a p) t := by
  refine eq_of_signedCoeff_eq (natDegree_dilate_le d a _)
    (natDegree_finiteFreeConvRealPow_le d _ t) fun n hnd ↦ ?_
  rw [signedCoeff_dilate d a _ hnd, signedCoeff_finiteFreeConvRealPow hp hd t hnd,
    signedCoeff_finiteFreeConvRealPow (dilate_monic hp hd a) (natDegree_dilate hp hd a) t hnd,
    mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hcongr : π.prodCard (finiteFreeCumulant d (dilate d a p)) =
      π.prodCard (fun k ↦ a ^ k * finiteFreeCumulant d p k) :=
    Finpartition.prodCard_congr π fun B _ ↦ finiteFreeCumulant_dilate hp hd a (#B)
  have ha_pow : π.prodCard (fun k ↦ a ^ k) = a ^ n := by
    rw [Finpartition.prodCard_def, Finset.prod_pow_eq_pow_sum, π.sum_card_parts, card_univ,
      Fintype.card_fin]
  rw [hcongr, Finpartition.prodCard_mul, ha_pow]; ring

end RealPow

/-! ### 4. Moment--cumulant formulas and low-order identities -/

section MomentCumulant

private lemma logOf_one_sub_C_mul_X (r : ℝ) :
    PowerSeries.logOf (1 - PowerSeries.C r * PowerSeries.X) =
      PowerSeries.mk fun k ↦ if k = 0 then 0 else -(r ^ k / (k : ℝ)) := by
  have hsub : (1 - PowerSeries.C r * PowerSeries.X) - 1 = (-r) • (PowerSeries.X : ℝ⟦X⟧) := by
    ext k; simp [PowerSeries.coeff_C_mul]
  rw [PowerSeries.logOf_eq, hsub, ← PowerSeries.rescale_eq_subst]
  ext k; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_log, PowerSeries.coeff_mk]
  split_ifs with hk
  · simp
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    rw [map_div₀, map_pow, map_neg, map_one, map_natCast, neg_eq_neg_one_mul r, mul_pow]
    field_simp [hk_ne]
    rw [show (-1 : ℝ) ^ k * r ^ k * (-1 : ℝ) ^ (k + 1) =
      ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) * r ^ k by ring, ← pow_add,
      show k + (k + 1) = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_one, neg_one_mul]

private lemma logOf_finset_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.logOf (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.logOf (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← exp_subst_zero (R := ℝ), logOf_exp_subst (by simp)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hfs : PowerSeries.constantCoeff (∏ i ∈ s, f i) = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun i hi ↦ hf i (mem_insert_of_mem hi)
    have h1 := PowerSeries.constantCoeff_logOf hfa
    have h2 := PowerSeries.constantCoeff_logOf hfs
    have heq : (PowerSeries.exp ℝ).subst
        (PowerSeries.logOf (f a) + PowerSeries.logOf (∏ i ∈ s, f i)) = f a * ∏ i ∈ s, f i := by
      rw [exp_subst_add h1 h2, exp_subst_logOf hfa, exp_subst_logOf hfs]
    rw [← heq, logOf_exp_subst (by simp [h1, h2]), ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma exists_fin_roots_eq {d : ℕ} {p : ℝ[X]} (hcard : p.roots.card = d) :
    ∃ r : Fin d → ℝ, (univ : Finset (Fin d)).val.map r = p.roots := by
  let l := p.roots.toList
  have hl : l.length = d := by simp [l, hcard]
  refine ⟨fun i ↦ l.get (i.cast hl.symm), ?_⟩
  change Multiset.map _ (List.finRange d : Multiset (Fin d)) = p.roots
  rw [Multiset.map_coe, show (List.finRange d).map (fun i ↦ l.get (i.cast hl.symm)) = l from
    List.ext_get (by simp [hl]) fun n _ _ ↦ by simp [List.getElem_finRange], Multiset.coe_toList]

private lemma coeff_prod_one_sub_C_mul_X {d : ℕ} (r : Fin d → ℝ) (n : ℕ) :
    PowerSeries.coeff n (∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X)) =
      (-1 : ℝ) ^ n * ((univ : Finset (Fin d)).val.map r).esymm n := by
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_one_add, map_sum, Finset.esymm_map_val, powersetCard_eq_filter]
  have hterm : ∀ t : Finset (Fin d),
      PowerSeries.coeff n (∏ i ∈ t, -(PowerSeries.C (r i) * PowerSeries.X)) =
        if #t = n then (-1 : ℝ) ^ n * ∏ i ∈ t, r i else 0 := fun t ↦ by
    have hp : (∏ i ∈ t, -(PowerSeries.C (r i) * PowerSeries.X)) =
        PowerSeries.C ((-1 : ℝ) ^ (#t) * ∏ i ∈ t, r i) * PowerSeries.X ^ (#t) := by
      simp_rw [show ∀ i, -(PowerSeries.C (r i) * PowerSeries.X) =
        PowerSeries.C ((-1 : ℝ) * r i) * PowerSeries.X by intro i; simp]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Finset.prod_mul_distrib,
        Finset.prod_const]
    rw [hp, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : #t = n
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.mul_sum]

/-- **Newton power-sum partition identity**: for real-rooted `p` (`p.natDegree = d`,
`p.roots.card = d`) and every `n : ℕ`,
`(n ! : ℝ) * p.roots.esymm n = ∑ σ : Finpartition (Fin n), d^{|σ|} * μ(⊥, σ) * m_σ(p)`. -/
theorem factorial_mul_esymm_roots_eq_sum_finpartition {d : ℕ} {p : ℝ[X]}
    (hd : p.natDegree = d) (hcard : p.roots.card = d) (n : ℕ) :
    (n ! : ℝ) * p.roots.esymm n =
      ∑ σ : Finpartition (univ : Finset (Fin n)),
        (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment := by
  obtain ⟨r, hr⟩ := exists_fin_roots_eq hcard
  cases n with
  | zero =>
    rw [Nat.factorial_zero, Nat.cast_one, one_mul, Multiset.esymm_zero,
      Finpartition.sum_finpartition_fin_zero, Finpartition.card_bot_fin_zero, pow_zero,
      IncidenceAlgebra.mu_self, Finpartition.prodCard_bot_fin_zero, mul_one, mul_one]
  | succ m =>
    let E : PowerSeries ℝ := ∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X)
    have hE1 : PowerSeries.constantCoeff E = 1 := by
      rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
    have hlogE : PowerSeries.logOf E =
        ∑ i : Fin d, PowerSeries.mk fun k ↦ if k = 0 then 0 else -((r i) ^ k / (k : ℝ)) := by
      rw [logOf_finset_prod univ _ (fun _ _ ↦ by simp)]
      exact Finset.sum_congr rfl fun i _ ↦ logOf_one_sub_C_mul_X (r i)
    have hexp := factorial_mul_coeff_exp_subst (PowerSeries.constantCoeff_logOf hE1) (m + 1)
    rw [exp_subst_logOf hE1, coeff_prod_one_sub_C_mul_X, hr] at hexp
    have hcoeff_logE : ∀ k, 1 ≤ k →
        PowerSeries.coeff k (PowerSeries.logOf E) = -((d : ℝ) / (k : ℝ)) * p.rootMoment k := by
      intro k hk; rw [hlogE, map_sum, rootMoment_eq_avg_sum hd hr k]
      simp_rw [PowerSeries.coeff_mk, ite_eq_right (by omega : k ≠ 0), ← neg_div,
        ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · field_simp [Nat.cast_ne_zero.mpr hd0, (Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0)]
    have hterm : ∀ σ : Finpartition (univ : Finset (Fin (m + 1))),
        (σ.prodCard fun k ↦ (k ! : ℝ) * PowerSeries.coeff k (PowerSeries.logOf E)) =
          (-1 : ℝ) ^ (m + 1) *
            ((d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment) := by
      intro σ; rw [← prodCard_neg_mul_factorial_pred]
      refine Finpartition.prodCard_congr σ fun B hB ↦ ?_
      have hB1 : 1 ≤ #B := (σ.nonempty_of_mem_parts hB).card_pos
      have hBk : (#B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : ((#B)! : ℝ) = (#B : ℝ) * ((#B - 1)! : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hB1)).symm
      rw [hcoeff_logE (#B) hB1, hfac]; field_simp [hBk]
    simp_rw [hterm, ← Finset.mul_sum] at hexp
    exact mul_left_cancel₀ (pow_ne_zero (m + 1) (by norm_num : (-1 : ℝ) ≠ 0))
      (by linear_combination hexp)

private lemma partition_inversion_double_sum {d n : ℕ} (hn1 : 1 ≤ n) (c : ℝ) (u v w : ℕ → ℝ)
    (K : Finpartition (univ : Finset (Fin n)) → ℝ)
    (hrel : ∀ k ≤ n, (∑ σ : Finpartition (univ : Finset (Fin k)),
          (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard u) =
        w k * ∑ σ : Finpartition (univ : Finset (Fin k)),
          (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard v)
    (hK : ∀ π, IncidenceAlgebra.mu ℝ π ⊤ * π.prodCard w = c * K π) :
    (-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) * ((d : ℝ) * u n) =
      c * ∑ σ : Finpartition (univ : Finset (Fin n)),
        (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard v * ∑ π ∈ Ici σ, K π := by
  have hinv := Finpartition.neg_one_pow_mul_factorial_mul_eq_sum_mu_top hn1 (fun k ↦ (d : ℝ) * u k)
  have hprod : ∀ π : Finpartition (univ : Finset (Fin n)),
      (π.prodCard fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
          IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard (fun j ↦ (d : ℝ) * u j)) *
        IncidenceAlgebra.mu ℝ π ⊤ =
        ∑ σ ∈ Iic π,
          c * ((d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard v * K π) := by
    intro π
    have hc : (π.prodCard fun k ↦ ∑ σ : Finpartition (univ : Finset (Fin k)),
          IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard (fun j ↦ (d : ℝ) * u j)) =
        π.prodCard fun k ↦ w k * ∑ σ : Finpartition (univ : Finset (Fin k)),
          IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard (fun j ↦ (d : ℝ) * v j) := by
      refine Finpartition.prodCard_congr π fun B _ ↦ ?_
      have hscale : ∀ g : ℕ → ℝ, (∑ σ : Finpartition (univ : Finset (Fin (#B))),
          IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard (fun j ↦ (d : ℝ) * g j)) =
          ∑ σ : Finpartition (univ : Finset (Fin (#B))),
            (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard g := fun g ↦
        Finset.sum_congr rfl fun σ _ ↦ by
          rw [Finpartition.prodCard_mul, Finpartition.prodCard_const]; ring
      rw [hscale u, hscale v, hrel (#B) (by simpa using card_le_card (subset_univ B))]
    rw [hc, Finpartition.prodCard_mul, Finpartition.prodCard_sum_mu_bot, mul_right_comm,
      mul_comm _ (IncidenceAlgebra.mu ℝ π ⊤), hK π, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [Finpartition.prodCard_mul, Finpartition.prodCard_const]; ring
  simp_rw [hprod] at hinv
  rw [hinv, Finset.sum_comm' (t' := univ) (s' := fun σ ↦ Ici σ)
    (fun _ _ ↦ by simp only [mem_univ, mem_Iic, mem_Ici, true_and, and_true]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]

/-- **Cumulant-in-terms-of-moments formula (Arizmendi--Perales)**: for real-rooted monic degree-`d`
`p` and `1 ≤ n ≤ d`, `κ_n(p) = ((-d)^{n-1} / (n-1)!) · ∑_{σ ∈ P(n)} d^{|σ|} μ(⊥, σ) m_σ(p) ·
  ∑_{π ≥ σ} μ(π, ⊤) / (d)_π`. -/
theorem finiteFreeCumulant_eq_sum_finpartition_moment {d : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) {n : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    finiteFreeCumulant d p n =
      ((-(d : ℝ)) ^ (n - 1) / ((n - 1)! : ℝ)) *
        ∑ σ : Finpartition (univ : Finset (Fin n)),
          (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment *
            ∑ π ∈ Ici σ,
              IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hinv := partition_inversion_double_sum (d := d) hn1 ((d : ℝ) ^ n)
    (finiteFreeCumulant d p) p.rootMoment (fun k ↦ (d : ℝ) ^ k / (d.descFactorial k : ℝ))
    (fun π ↦ IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ)))
    (fun k hk ↦ by
      have hkd : k ≤ d := hk.trans hnd
      have hc := signedCoeff_eq_sum_finpartition_cumulant hp hd hkd
      rw [signedCoeff_eq_esymm_roots hp hd hcard hkd] at hc
      rw [← factorial_mul_esymm_roots_eq_sum_finpartition hd hcard k, hc]
      field_simp [Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hkd).ne',
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), pow_ne_zero k hd_ne])
    (fun π ↦ by
      rw [Finpartition.prodCard_def, Finpartition.prodCard_def, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, π.sum_card_parts, card_univ, Fintype.card_fin]; ring)
  set S := ∑ σ : Finpartition (univ : Finset (Fin n)),
    (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard p.rootMoment *
      ∑ π ∈ Ici σ, IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))
  have hdpow : (d : ℝ) ^ n = (d : ℝ) * (d : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1]; rw [pow_succ, mul_comm]
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hdpow] at hinv
  rw [div_mul_eq_mul_div, eq_div_iff hfac_ne, neg_eq_neg_one_mul (d : ℝ), mul_pow]
  apply mul_left_cancel₀ hd_ne
  linear_combination (-1 : ℝ) ^ (n - 1) * hinv -
    (d : ℝ) * ((n - 1)! : ℝ) * finiteFreeCumulant d p n * hsign

/-- **Moment-in-terms-of-cumulants formula (Arizmendi--Perales)**: for real-rooted monic degree-`d`
`p` (`1 ≤ d`, `1 ≤ n`), `m_n(p) = ((-1)^n / (d^{n+1} (n-1)!)) · ∑_{σ ∈ P(n)} d^{|σ|} μ(⊥, σ) κ_σ(p)
  · ∑_{π ≥ σ} (-μ(π, ⊤)) (d)_π`. -/
theorem rootMoment_eq_sum_finpartition_cumulant {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) {n : ℕ} (hn1 : 1 ≤ n) :
    p.rootMoment n =
      ((-1 : ℝ) ^ n / ((d : ℝ) ^ (n + 1) * ((n - 1)! : ℝ))) *
        ∑ σ : Finpartition (univ : Finset (Fin n)),
          (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ *
            σ.prodCard (finiteFreeCumulant d p) *
            ∑ π ∈ Ici σ,
              -IncidenceAlgebra.mu ℝ π ⊤ * π.prodCard (fun k ↦ (d.descFactorial k : ℝ)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hinv := partition_inversion_double_sum (d := d) hn1 (-(1 / (d : ℝ) ^ n))
    p.rootMoment (finiteFreeCumulant d p) (fun k ↦ (d.descFactorial k : ℝ) / (d : ℝ) ^ k)
    (fun π ↦ -IncidenceAlgebra.mu ℝ π ⊤ * π.prodCard (fun k ↦ (d.descFactorial k : ℝ)))
    (fun k _ ↦ by
      rw [← factorial_mul_esymm_roots_eq_sum_finpartition hd hcard k]
      have hite := ite_signedCoeff_eq_sum_finpartition_cumulant hp hd k
      have hes : (if k ≤ d then signedCoeff d p k else 0) = p.roots.esymm k := by
        split_ifs with hkd
        · exact signedCoeff_eq_esymm_roots hp hd hcard hkd
        · exact (Multiset.esymm_of_card_lt (by rw [hcard]; omega)).symm
      rw [hes] at hite; rw [hite]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), pow_ne_zero k hd_ne])
    (fun π ↦ by
      rw [Finpartition.prodCard_def, Finpartition.prodCard_def, Finset.prod_div_distrib,
        Finset.prod_pow_eq_pow_sum, π.sum_card_parts, card_univ, Fintype.card_fin]; ring)
  set S := ∑ σ : Finpartition (univ : Finset (Fin n)),
    (d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ * σ.prodCard (finiteFreeCumulant d p) *
      ∑ π ∈ Ici σ, -IncidenceAlgebra.mu ℝ π ⊤ * π.prodCard (fun k ↦ (d.descFactorial k : ℝ))
  have hsign2 : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add, show n - 1 + n = 2 * (n - 1) + 1 by omega,
      pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [pow_succ (d : ℝ) n, mul_comm ((d : ℝ) ^ n) (d : ℝ), div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero (mul_ne_zero hd_ne (pow_ne_zero n hd_ne)) hfac_ne)]
  have hmul : (d : ℝ) ^ n * ((-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) * ((d : ℝ) * p.rootMoment n)) =
      -S := by rw [hinv]; field_simp [pow_ne_zero n hd_ne]
  linear_combination -(-1 : ℝ) ^ n * hmul +
    p.rootMoment n * (d : ℝ) * (d : ℝ) ^ n * ((n - 1)! : ℝ) * hsign2

/-- **Polynomial-in-moments with leading term**: for `1 ≤ n ≤ d`, there exists a multivariate
polynomial `Q` in `m_1, …, m_{n-1}` such that for every real-rooted monic degree-`d` `p`,
`κ_n(p) = (d^n / (d)_n) · m_n(p) + Q(m_1(p), …, m_{n-1}(p))`. -/
theorem exists_mvPolynomial_finiteFreeCumulant_eq_leading_add {d n : ℕ} (hn1 : 1 ≤ n)
    (hnd : n ≤ d) :
    ∃ Q : MvPolynomial (Fin (n - 1)) ℝ,
      ∀ p : ℝ[X], p.Monic → p.natDegree = d → p.roots.card = d →
        finiteFreeCumulant d p n =
          ((d : ℝ) ^ n / (d.descFactorial n : ℝ)) * p.rootMoment n +
            MvPolynomial.eval (fun i : Fin (n - 1) ↦ p.rootMoment (i.1 + 1)) Q := by
  let coeff_σ (σ : Finpartition (univ : Finset (Fin n))) : ℝ :=
    ((-(d : ℝ)) ^ (n - 1) / ((n - 1)! : ℝ)) *
      ((d : ℝ) ^ (#σ.parts) * IncidenceAlgebra.mu ℝ ⊥ σ *
        ∑ π ∈ Ici σ, IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ)))
  let Q : MvPolynomial (Fin (n - 1)) ℝ :=
    ∑ σ ∈ (univ : Finset (Finpartition (univ : Finset (Fin n)))).erase ⊤,
      MvPolynomial.C (coeff_σ σ) *
        ∏ B ∈ σ.parts, if hB : #B - 1 < n - 1 then MvPolynomial.X ⟨#B - 1, hB⟩ else 0
  refine ⟨Q, fun p hp hd hcard ↦ ?_⟩
  let T : Finpartition (univ : Finset (Fin n)) := ⊤
  rw [finiteFreeCumulant_eq_sum_finpartition_moment hp hd hcard hn1 hnd, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (mem_univ T)]
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, mem_univ _⟩
  have htop : ((-(d : ℝ)) ^ (n - 1) / ((n - 1)! : ℝ)) *
      ((d : ℝ) ^ (#T.parts) * IncidenceAlgebra.mu ℝ ⊥ T * T.prodCard p.rootMoment *
        ∑ π ∈ Ici T, IncidenceAlgebra.mu ℝ π ⊤ / π.prodCard (fun k ↦ (d.descFactorial k : ℝ))) =
      ((d : ℝ) ^ n / (d.descFactorial n : ℝ)) * p.rootMoment n := by
    dsimp only [T]
    rw [Finpartition.parts_top hne.ne_empty, card_singleton, pow_one,
      IncidenceAlgebra.mu_bot_top_finpartition hne, Finpartition.prodCard_top hne, Ici_top,
      Finset.sum_singleton, IncidenceAlgebra.mu_self, Finpartition.prodCard_top hne, card_univ,
      Fintype.card_fin, show (d : ℝ) ^ n = (d : ℝ) ^ (n - 1) * (d : ℝ) by
        conv_lhs => rw [← Nat.sub_add_cancel hn1]; rw [pow_succ],
      neg_eq_neg_one_mul (d : ℝ), mul_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)),
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hnd).ne']
    rw [← pow_mul, mul_comm (n - 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [htop]; congr 1
  simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hprod : (∏ B ∈ σ.parts,
      MvPolynomial.eval (fun i : Fin (n - 1) ↦ p.rootMoment (i.1 + 1))
        (if hB : #B - 1 < n - 1 then MvPolynomial.X ⟨#B - 1, hB⟩ else 0)) =
      σ.prodCard p.rootMoment :=
    Finset.prod_congr rfl fun B hB ↦ by
      have hB1 : 1 ≤ #B := (σ.nonempty_of_mem_parts hB).card_pos
      have hBlt : #B < n := lt_of_le_of_ne (by simpa using card_le_card (subset_univ B)) fun heq ↦
        (mem_erase.mp hσ).1 <| Finpartition.ext_of_part fun x hx ↦ by
          have hBu : B = univ := eq_univ_of_card B (by simp [heq])
          rw [Finpartition.part_top hx, σ.part_eq_of_mem hB (hBu ▸ hx), hBu]
      rw [dite_eq_left (by omega : #B - 1 < n - 1), MvPolynomial.eval_X, Nat.sub_add_cancel hB1]
  rw [hprod]; dsimp only [coeff_σ]; ring

private lemma newton_esymm_recurrence {d : ℕ} {p : ℝ[X]} (hd : p.natDegree = d)
    (hcard : p.roots.card = d) (j : ℕ) :
    ((j + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ (j + 1) * p.roots.esymm (j + 1) =
      -(d : ℝ) * ∑ i ∈ range (j + 1),
        (-1 : ℝ) ^ i * p.roots.esymm i * p.rootMoment (j - i + 1) := by
  obtain ⟨r, hr⟩ := exists_fin_roots_eq hcard
  let E : PowerSeries ℝ := ∏ i : Fin d, (1 - PowerSeries.C (r i) * PowerSeries.X)
  have hE1 : PowerSeries.constantCoeff E = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp
  have hder := congrArg (PowerSeries.coeff j)
    (exp_subst_logOf hE1 ▸ derivative_exp_subst (PowerSeries.constantCoeff_logOf hE1))
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_prod_one_sub_C_mul_X r (j + 1),
    hr] at hder
  have hrhs : ∑ i ∈ range (j + 1),
        PowerSeries.coeff i E *
          PowerSeries.coeff (j - i) (PowerSeries.derivative (PowerSeries.logOf E)) =
      -(d : ℝ) * ∑ i ∈ range (j + 1),
        (-1 : ℝ) ^ i * p.roots.esymm i * p.rootMoment (j - i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_prod_one_sub_C_mul_X r i, hr, PowerSeries.coeff_derivative,
      logOf_finset_prod univ _ (fun _ _ ↦ by simp), map_sum]
    have hm : ∑ m : Fin d, PowerSeries.coeff (j - i + 1)
          (PowerSeries.logOf (1 - PowerSeries.C (r m) * PowerSeries.X)) *
          (((j - i : ℕ) : ℝ) + 1) = -(d : ℝ) * p.rootMoment (j - i + 1) := by
      have hk_ne : ((j - i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simp_rw [logOf_one_sub_C_mul_X, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero _)]
      have h1 : ∀ m : Fin d,
          -((r m) ^ (j - i + 1) / ((j - i + 1 : ℕ) : ℝ)) * (((j - i : ℕ) : ℝ) + 1) =
            -((r m) ^ (j - i + 1)) := fun m ↦ by push_cast at hk_ne ⊢; field_simp [hk_ne]
      simp_rw [h1, Finset.sum_neg_distrib, rootMoment_eq_avg_sum hd hr (j - i + 1)]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · field_simp [Nat.cast_ne_zero.mpr hd0]
    rw [← Finset.sum_mul] at hm; rw [hm]; ring
  rw [hrhs] at hder; push_cast; linarith

private lemma esymm_one_two_three_moments {d : ℕ} {p : ℝ[X]} (hd : p.natDegree = d)
    (hcard : p.roots.card = d) :
    p.roots.esymm 1 = (d : ℝ) * p.rootMoment 1 ∧
      2 * p.roots.esymm 2 = (d : ℝ) ^ 2 * p.rootMoment 1 ^ 2 - (d : ℝ) * p.rootMoment 2 ∧
      6 * p.roots.esymm 3 =
        (d : ℝ) ^ 3 * p.rootMoment 1 ^ 3 - 3 * (d : ℝ) ^ 2 * p.rootMoment 1 * p.rootMoment 2 +
          2 * (d : ℝ) * p.rootMoment 3 := by
  have h0 := newton_esymm_recurrence hd hcard 0
  have h1 := newton_esymm_recurrence hd hcard 1
  have h2 := newton_esymm_recurrence hd hcard 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Multiset.esymm_zero] at h0 h1 h2
  norm_num at h0 h1 h2
  have he1 : p.roots.esymm 1 = (d : ℝ) * p.rootMoment 1 := by linarith
  have he2 : 2 * p.roots.esymm 2 = (d : ℝ) ^ 2 * p.rootMoment 1 ^ 2 - (d : ℝ) * p.rootMoment 2 := by
    rw [he1] at h1; linarith
  refine ⟨he1, he2, ?_⟩
  rw [he1, show p.roots.esymm 2 =
    ((d : ℝ) ^ 2 * p.rootMoment 1 ^ 2 - (d : ℝ) * p.rootMoment 2) / 2 by linarith] at h2
  linarith

private lemma cast_sub_nat_ne_zero {d k : ℕ} (hk : k < d) : (d : ℝ) - (k : ℝ) ≠ 0 := by
  have h : ((d - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [Nat.cast_sub hk.le] at h

/-- First finite free cumulant equals the first root moment for real-rooted monic `p` (`d ≥ 1`). -/
theorem finiteFreeCumulant_one_eq_rootMoment {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    finiteFreeCumulant d p 1 = p.rootMoment 1 := by
  rw [finiteFreeCumulant_one hd1 hp hd, signedCoeff_eq_esymm_roots hp hd hcard hd1,
    (esymm_one_two_three_moments hd hcard).1]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

/-- Second finite free cumulant in terms of `m_1, m_2` for real-rooted monic `p` (`d ≥ 2`). -/
theorem finiteFreeCumulant_two_eq_rootMoment {d : ℕ} (hd2 : 2 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    finiteFreeCumulant d p 2 =
      ((d : ℝ) / ((d : ℝ) - 1)) * (p.rootMoment 2 - p.rootMoment 1 ^ 2) := by
  obtain ⟨he1, he2, _⟩ := esymm_one_two_three_moments hd hcard
  rw [finiteFreeCumulant_two hd2 hp hd, signedCoeff_eq_esymm_roots hp hd hcard (by omega),
    signedCoeff_eq_esymm_roots hp hd hcard hd2, he1,
    show p.roots.esymm 2 = ((d : ℝ) ^ 2 * p.rootMoment 1 ^ 2 - (d : ℝ) * p.rootMoment 2) / 2
      by linarith]
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 1) hd2
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hd1_ne]; ring

/-- Third finite free cumulant in terms of `m_1, m_2, m_3` for real-rooted monic `p` (`d ≥ 3`). -/
theorem finiteFreeCumulant_three_eq_rootMoment {d : ℕ} (hd3 : 3 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    finiteFreeCumulant d p 3 =
      ((d : ℝ) ^ 2 / (((d : ℝ) - 1) * ((d : ℝ) - 2))) *
        (2 * p.rootMoment 1 ^ 3 - 3 * p.rootMoment 1 * p.rootMoment 2 + p.rootMoment 3) := by
  obtain ⟨he1, he2, he3⟩ := esymm_one_two_three_moments hd hcard
  rw [finiteFreeCumulant_three hd3 hp hd, signedCoeff_eq_esymm_roots hp hd hcard (by omega),
    signedCoeff_eq_esymm_roots hp hd hcard (by omega), signedCoeff_eq_esymm_roots hp hd hcard hd3,
    he1,
    show p.roots.esymm 2 = ((d : ℝ) ^ 2 * p.rootMoment 1 ^ 2 - (d : ℝ) * p.rootMoment 2) / 2
      by linarith,
    show p.roots.esymm 3 = ((d : ℝ) ^ 3 * p.rootMoment 1 ^ 3 -
      3 * (d : ℝ) ^ 2 * p.rootMoment 1 * p.rootMoment 2 + 2 * (d : ℝ) * p.rootMoment 3) / 6
      by linarith]
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 1) (by omega)
  have hd2_ne : (d : ℝ) - 2 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 2) hd3
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hd1_ne, hd2_ne]; ring

/-- First root moment equals the first finite free cumulant for real-rooted monic `p` (`d ≥ 1`). -/
theorem rootMoment_one_eq_finiteFreeCumulant {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    p.rootMoment 1 = finiteFreeCumulant d p 1 :=
  (finiteFreeCumulant_one_eq_rootMoment hd1 hp hd hcard).symm

/-- Second root moment in terms of `κ_1, κ_2` for real-rooted monic `p` (`d ≥ 1`). -/
theorem rootMoment_two_eq_finiteFreeCumulant {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    p.rootMoment 2 =
      (((d : ℝ) - 1) / (d : ℝ)) * finiteFreeCumulant d p 2 + finiteFreeCumulant d p 1 ^ 2 := by
  rcases Nat.eq_or_lt_of_le hd1 with rfl | hd2
  · obtain ⟨_, he2, _⟩ := esymm_one_two_three_moments hd hcard
    rw [Multiset.esymm_of_card_lt (by rw [hcard]; omega),
      ← finiteFreeCumulant_one_eq_rootMoment le_rfl hp hd hcard] at he2
    norm_num at he2 ⊢; linarith
  · have hd1_ne : (d : ℝ) - 1 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 1) hd2
    rw [finiteFreeCumulant_two_eq_rootMoment hd2 hp hd hcard,
      finiteFreeCumulant_one_eq_rootMoment hd1 hp hd hcard]
    field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hd1_ne]; ring

/-- Third root moment in terms of `κ_1, κ_2, κ_3` for real-rooted monic `p` (`d ≥ 1`). -/
theorem rootMoment_three_eq_finiteFreeCumulant {d : ℕ} (hd1 : 1 ≤ d) {p : ℝ[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (hcard : p.roots.card = d) :
    p.rootMoment 3 =
      (((d : ℝ) - 1) * ((d : ℝ) - 2) / (d : ℝ) ^ 2) * finiteFreeCumulant d p 3 +
        (3 * ((d : ℝ) - 1) / (d : ℝ)) * finiteFreeCumulant d p 2 * finiteFreeCumulant d p 1 +
        finiteFreeCumulant d p 1 ^ 3 := by
  rcases lt_or_ge d 3 with hdlt | hd3
  · obtain ⟨_, he2, he3⟩ := esymm_one_two_three_moments hd hcard
    interval_cases d
    · rw [Multiset.esymm_of_card_lt (by rw [hcard]; omega)] at he2 he3
      rw [← finiteFreeCumulant_one_eq_rootMoment le_rfl hp hd hcard] at he2 he3
      norm_num at he2 he3 ⊢
      have hm2 : p.rootMoment 2 = finiteFreeCumulant 1 p 1 ^ 2 := by linarith
      rw [hm2] at he3; ring_nf at he3 ⊢; linarith
    · rw [Multiset.esymm_of_card_lt (by rw [hcard]; omega)] at he3
      rw [finiteFreeCumulant_two_eq_rootMoment le_rfl hp hd hcard,
        finiteFreeCumulant_one_eq_rootMoment (by omega) hp hd hcard]
      norm_num at he3 ⊢; linarith
  · have hd1_ne : (d : ℝ) - 1 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 1) (by omega)
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := by simpa using cast_sub_nat_ne_zero (k := 2) hd3
    rw [finiteFreeCumulant_three_eq_rootMoment hd3 hp hd hcard,
      finiteFreeCumulant_two_eq_rootMoment (by omega) hp hd hcard,
      finiteFreeCumulant_one_eq_rootMoment hd1 hp hd hcard]
    field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0), hd1_ne, hd2_ne]; ring

end MomentCumulant

/-! ### 5. Cumulants of Hermite polynomials and shifts -/

section HermiteCumulants

private lemma signedCoeff_hermiteReal (d : ℕ) {r : ℕ} (hr : r ≤ d) :
    signedCoeff d (hermiteReal d) r =
      if Even r then
        (d ! : ℝ) * (-1 : ℝ) ^ (r / 2) / (((r / 2)! : ℝ) * ((d - r)! : ℝ) * (2 : ℝ) ^ (r / 2))
      else 0 := by
  rw [signedCoeff_def, hermiteReal_def, hermite_map_eq_sum_range_div, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  split_ifs with hev
  · obtain ⟨m, hm⟩ := hev
    rw [Finset.sum_eq_single m]
    · rw [ite_eq_left (by omega : d - r = d - 2 * m), show r / 2 = m by omega,
        show r = 2 * m by omega, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro i hi hne; rw [mem_range] at hi; exact ite_eq_right (by omega)
    · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
  · rw [Finset.sum_eq_zero, mul_zero]
    intro i hi; rw [mem_range] at hi; exact ite_eq_right fun heq ↦ hev ⟨i, by omega⟩

private lemma coeff_finiteFreeGenSeries_hermiteReal (d : ℕ) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (finiteFreeGenSeries d (hermiteReal d)) =
      PowerSeries.coeff r
        ((PowerSeries.exp ℝ).subst (PowerSeries.C (-(d : ℝ) ^ 2 / 2) * PowerSeries.X ^ 2)) := by
  let g : PowerSeries ℝ := PowerSeries.C (-(d : ℝ) ^ 2 / 2) * PowerSeries.X ^ 2
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [g])
  have hpow : ∀ j, PowerSeries.coeff r (g ^ j) =
      if r = 2 * j then (-(d : ℝ) ^ 2 / 2) ^ j else 0 := fun j ↦ by
    dsimp only [g]
    rw [mul_pow, ← map_pow, ← pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  have hsubst : PowerSeries.coeff r ((PowerSeries.exp ℝ).subst g) =
      if Even r then (-(d : ℝ) ^ 2 / 2) ^ (r / 2) / ((r / 2)! : ℝ) else 0 := by
    rw [PowerSeries.coeff_subst' hs]
    split_ifs with hev
    · obtain ⟨m, hm⟩ := hev
      rw [finsum_eq_single _ m]
      · rw [PowerSeries.coeff_exp, hpow m, ite_eq_left (by omega), show r / 2 = m by omega,
          smul_eq_mul]; simp [div_eq_mul_inv, mul_comm]
      · intro j hj; rw [hpow j, ite_eq_right (by omega), smul_zero]
    · exact finsum_eq_zero_of_forall_eq_zero fun j ↦ by
        rw [hpow j, ite_eq_right (fun h ↦ hev ⟨j, by omega⟩), smul_zero]
  rw [hsubst, coeff_finiteFreeGenSeries, ite_eq_left hr, signedCoeff_hermiteReal d hr]
  split_ifs with hev
  · obtain ⟨m, hm⟩ := hev
    have hrm : r = 2 * m := by omega
    have hdesc : (d.descFactorial r : ℝ) * ((d - r)! : ℝ) = (d ! : ℝ) := by
      have := Nat.factorial_mul_descFactorial hr
      exact_mod_cast (mul_comm _ _).trans this
    rw [show r / 2 = m by omega, ← hdesc, hrm,
      show (-(d : ℝ)) ^ (2 * m) = ((d : ℝ) ^ 2) ^ m by rw [pow_mul, neg_sq],
      show (-(d : ℝ) ^ 2 / 2) ^ m = (-1 : ℝ) ^ m * ((d : ℝ) ^ 2) ^ m / (2 : ℝ) ^ m by
        rw [div_pow, show -(d : ℝ) ^ 2 = (-1 : ℝ) * (d : ℝ) ^ 2 by ring, mul_pow]]
    field_simp [Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hrm ▸ hr)).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d - 2 * m)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)]
  · simp

private lemma finiteFreeCumulant_hermiteReal_eq (d : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (hermiteReal d) k = if k = 2 then (d : ℝ) else 0 := by
  let g : PowerSeries ℝ := PowerSeries.C (-(d : ℝ) ^ 2 / 2) * PowerSeries.X ^ 2
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  rw [finiteFreeCumulant_eq_coeff_logOf d _ hk1,
    coeff_logOf_eq_of_coeff_eq
      (constantCoeff_finiteFreeGenSeries (hermiteReal_monic d) (natDegree_hermiteReal d))
      (constantCoeff_exp_subst hg0)
      (fun i hi ↦ coeff_finiteFreeGenSeries_hermiteReal d hi) hkd, logOf_exp_subst hg0]
  dsimp only [g]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with hk2
  · subst hk2; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
  · simp

/-- The first finite free cumulant of `hermiteReal d` vanishes for `d ≥ 1`. -/
theorem finiteFreeCumulant_hermiteReal_one {d : ℕ} (hd1 : 1 ≤ d) :
    finiteFreeCumulant d (hermiteReal d) 1 = 0 := by
  rw [finiteFreeCumulant_hermiteReal_eq d le_rfl hd1]; simp

/-- The second finite free cumulant of `hermiteReal d` equals `d` for `d ≥ 2`. -/
theorem finiteFreeCumulant_hermiteReal_two {d : ℕ} (hd2 : 2 ≤ d) :
    finiteFreeCumulant d (hermiteReal d) 2 = (d : ℝ) := by
  rw [finiteFreeCumulant_hermiteReal_eq d (by omega) hd2]; simp

/-- All finite free cumulants of `hermiteReal d` of order `3 ≤ k ≤ d` vanish. -/
theorem finiteFreeCumulant_hermiteReal_of_three_le {d k : ℕ} (hk3 : 3 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (hermiteReal d) k = 0 := by
  rw [finiteFreeCumulant_hermiteReal_eq d (by omega) hkd, ite_eq_right (by omega)]

/-- The first finite free cumulant of `D_{1/√d}(He_d)` vanishes for `d ≥ 1`. -/
theorem finiteFreeCumulant_dilate_hermiteReal_one {d : ℕ} (hd1 : 1 ≤ d) :
    finiteFreeCumulant d (dilate d (1 / Real.sqrt (d : ℝ)) (hermiteReal d)) 1 = 0 := by
  rw [finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
    finiteFreeCumulant_hermiteReal_one hd1, mul_zero]

/-- The second finite free cumulant of `D_{1/√d}(He_d)` equals `1` for `d ≥ 2`. -/
theorem finiteFreeCumulant_dilate_hermiteReal_two {d : ℕ} (hd2 : 2 ≤ d) :
    finiteFreeCumulant d (dilate d (1 / Real.sqrt (d : ℝ)) (hermiteReal d)) 2 = 1 := by
  rw [finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
    finiteFreeCumulant_hermiteReal_two hd2, div_pow, one_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ d)]
  field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]

/-- All finite free cumulants of `D_{1/√d}(He_d)` of order `3 ≤ k ≤ d` vanish. -/
theorem finiteFreeCumulant_dilate_hermiteReal_of_three_le {d k : ℕ} (hk3 : 3 ≤ k) (hkd : k ≤ d) :
    finiteFreeCumulant d (dilate d (1 / Real.sqrt (d : ℝ)) (hermiteReal d)) k = 0 := by
  rw [finiteFreeCumulant_dilate (hermiteReal_monic d) (natDegree_hermiteReal d),
    finiteFreeCumulant_hermiteReal_of_three_le hk3 hkd, mul_zero]
end HermiteCumulants
section ShiftCumulants

variable {R : Type*} [Field R] [CharZero R]

omit [CharZero R] in
private lemma monic_X_sub_C_pow (d : ℕ) (c : R) : ((X - C c) ^ d).Monic := (monic_X_sub_C c).pow d

omit [CharZero R] in
private lemma natDegree_X_sub_C_pow (d : ℕ) (c : R) : ((X - C c) ^ d).natDegree = d := by
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

omit [CharZero R] in
private lemma signedCoeff_X_sub_C_pow (d : ℕ) (c : R) {r : ℕ} (hr : r ≤ d) :
    signedCoeff d ((X - C c) ^ d) r = (d.choose r : R) * c ^ r := by
  rw [signedCoeff_def, sub_eq_add_neg, ← C_neg, add_pow, finsetSum_coeff]
  have hterm : ∀ m ∈ range (d + 1),
      (X ^ m * C (-c) ^ (d - m) * (d.choose m : R[X])).coeff (d - r) =
        if d - r = m then (-c) ^ (d - m) * (d.choose m : R) else 0 := fun m _ ↦ by
    rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ m), coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (d - r)
    (fun _ _ hne ↦ ite_eq_right hne.symm) (fun hn ↦ absurd (mem_range.mpr (by omega)) hn),
    ite_eq_left rfl, Nat.sub_sub_self hr, Nat.choose_symm hr, neg_eq_neg_one_mul c, mul_pow,
    ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]

private lemma coeff_finiteFreeGenSeries_X_sub_C_pow (d : ℕ) (c : R) {r : ℕ} (hr : r ≤ d) :
    PowerSeries.coeff r (finiteFreeGenSeries d ((X - C c) ^ d)) =
      PowerSeries.coeff r
        ((PowerSeries.exp R).subst (PowerSeries.C (-(d : R) * c) * PowerSeries.X)) := by
  rw [← PowerSeries.smul_eq_C_mul, ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, coeff_finiteFreeGenSeries,
    ite_eq_left hr, signedCoeff_X_sub_C_pow d c hr]
  have hdesc : (d.descFactorial r : R) = (d.choose r : R) * (r ! : R) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose d r).trans (mul_comm _ _)
  rw [hdesc, mul_pow]
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hr).ne',
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]

private lemma finiteFreeCumulant_X_sub_C_pow_eq (d : ℕ) (c : R) {k : ℕ} (hk1 : 1 ≤ k)
    (hkd : k ≤ d) : finiteFreeCumulant d ((X - C c) ^ d) k = if k = 1 then c else 0 := by
  let g : PowerSeries R := PowerSeries.C (-(d : R) * c) * PowerSeries.X
  have hg0 : PowerSeries.constantCoeff g = 0 := by simp [g]
  rw [finiteFreeCumulant_eq_coeff_logOf d _ hk1,
    coeff_logOf_eq_of_coeff_eq
      (constantCoeff_finiteFreeGenSeries (monic_X_sub_C_pow d c) (natDegree_X_sub_C_pow d c))
      (constantCoeff_exp_subst hg0)
      (fun i hi ↦ coeff_finiteFreeGenSeries_X_sub_C_pow d c hi) hkd, logOf_exp_subst hg0]
  dsimp only [g]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs with hk
  · subst hk; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : d ≠ 0)]
  · simp

/-- The first finite free cumulant of `(X - C c) ^ d` equals `c` for `d ≥ 1`. -/
theorem finiteFreeCumulant_X_sub_C_pow_one {d : ℕ} (hd1 : 1 ≤ d) (c : R) :
    finiteFreeCumulant d ((X - C c) ^ d) 1 = c := by
  rw [finiteFreeCumulant_X_sub_C_pow_eq d c le_rfl hd1]; simp

/-- All finite free cumulants of `(X - C c) ^ d` of order `2 ≤ k ≤ d` vanish. -/
theorem finiteFreeCumulant_X_sub_C_pow_of_two_le {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d) (c : R) :
    finiteFreeCumulant d ((X - C c) ^ d) k = 0 := by
  rw [finiteFreeCumulant_X_sub_C_pow_eq d c (by omega) hkd, ite_eq_right (by omega)]

/-- Finite free additive convolution with `(X - C c) ^ d` translates `p` to `p.comp (X - C c)`. -/
theorem finiteFreeAddConv_X_sub_C_pow {d : ℕ} {p : R[X]} (hp : p.natDegree ≤ d) (c : R) :
    finiteFreeAddConv d p ((X - C c) ^ d) = p.comp (X - C c) := by
  have hdeg : (p.comp (X - C c)).natDegree ≤ d :=
    natDegree_comp_le.trans (by rw [natDegree_X_sub_C, mul_one]; exact hp)
  refine eq_of_signedCoeff_eq (natDegree_finiteFreeAddConv_le d p _) hdeg fun r hrd ↦ ?_
  rw [signedCoeff_finiteFreeAddConv d p _ hrd]
  have hcomp : signedCoeff d (p.comp (X - C c)) r =
      ∑ i ∈ range (r + 1), ((d - i).choose (r - i) : R) * signedCoeff d p i * c ^ (r - i) := by
    conv_lhs => rw [eq_sum_signedCoeff hp]
    rw [signedCoeff_def, sum_comp, finsetSum_coeff]
    have hterm : ∀ i ∈ range (d + 1),
        ((C ((-1 : R) ^ i * signedCoeff d p i) * X ^ (d - i)).comp (X - C c)).coeff (d - r) =
          if i ≤ r then
            (-1 : R) ^ r * (((d - i).choose (r - i) : R) * signedCoeff d p i * c ^ (r - i))
          else 0 := by
      intro i hi
      have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
      by_cases hir : i ≤ r
      · rw [ite_eq_left hir]
        have hsc := signedCoeff_X_sub_C_pow (d - i) c (show r - i ≤ d - i by omega)
        rw [signedCoeff_def, show d - i - (r - i) = d - r by omega] at hsc
        have hcoeff : ((X - C c : R[X]) ^ (d - i)).coeff (d - r) =
            (-1 : R) ^ (r - i) * (((d - i).choose (r - i) : R) * c ^ (r - i)) := by
          rw [← hsc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [hcoeff, show (-1 : R) ^ i * signedCoeff d p i *
          ((-1 : R) ^ (r - i) * (((d - i).choose (r - i) : R) * c ^ (r - i))) =
          ((-1 : R) ^ i * (-1 : R) ^ (r - i)) *
            (((d - i).choose (r - i) : R) * signedCoeff d p i * c ^ (r - i)) by ring,
          ← pow_add, Nat.add_sub_cancel' hir]
      · rw [ite_eq_right hir,
          coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_sub_C_pow]; omega), mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
      show (range (d + 1)).filter (fun i ↦ i ≤ r) = range (r + 1) by
        ext i; simp only [mem_filter, mem_range]; omega,
      ← Finset.mul_sum, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hcomp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hri : r - i ≤ d := by omega
  rw [signedCoeff_X_sub_C_pow d c hri]
  have hfac1 : (d.choose (r - i) : R) * (((r - i)! : R) * ((d - (r - i))! : R)) = (d ! : R) := by
    rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hri
  have hfac2 :
      ((d - i).choose (r - i) : R) * (((r - i)! : R) * ((d - r)! : R)) = ((d - i)! : R) := by
    rw [← mul_assoc]
    have h := Nat.choose_mul_factorial_mul_factorial (show r - i ≤ d - i by omega)
    rw [show d - i - (r - i) = d - r by omega] at h; exact_mod_cast h
  have hri_fac : ((r - i)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdr_fac : ((d - r)! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdj_fac : ((d - (r - i))! : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [(eq_div_iff (mul_ne_zero hri_fac hdj_fac)).mpr hfac1,
    (eq_div_iff (mul_ne_zero hri_fac hdr_fac)).mpr hfac2]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d), hdr_fac, hri_fac, hdj_fac]

/-- Shifting `p` by `c` adds `c` to the first finite free cumulant (`d ≥ 1`). -/
theorem finiteFreeCumulant_comp_X_sub_C_one {d : ℕ} (hd1 : 1 ≤ d) {p : R[X]} (hp : p.Monic)
    (hd : p.natDegree = d) (c : R) :
    finiteFreeCumulant d (p.comp (X - C c)) 1 = finiteFreeCumulant d p 1 + c := by
  rw [← finiteFreeAddConv_X_sub_C_pow hd.le c,
    finiteFreeCumulant_finiteFreeAddConv hp hd (monic_X_sub_C_pow d c)
      (natDegree_X_sub_C_pow d c) le_rfl hd1, finiteFreeCumulant_X_sub_C_pow_one hd1 c]

/-- Shifting `p` by `c` preserves all finite free cumulants of order `2 ≤ k ≤ d`. -/
theorem finiteFreeCumulant_comp_X_sub_C_of_two_le {d k : ℕ} (hk2 : 2 ≤ k) (hkd : k ≤ d)
    {p : R[X]} (hp : p.Monic) (hd : p.natDegree = d) (c : R) :
    finiteFreeCumulant d (p.comp (X - C c)) k = finiteFreeCumulant d p k := by
  rw [← finiteFreeAddConv_X_sub_C_pow hd.le c,
    finiteFreeCumulant_finiteFreeAddConv hp hd (monic_X_sub_C_pow d c)
      (natDegree_X_sub_C_pow d c) (by omega) hkd,
    finiteFreeCumulant_X_sub_C_pow_of_two_le hk2 hkd c, add_zero]

/-- Fractional convolution power of a shifted monomial: `((X - c)^d)^{⊞_d t} = (X - t c)^d`. -/
theorem finiteFreeConvRealPow_X_sub_C_pow (d : ℕ) (c t : R) :
    finiteFreeConvRealPow d ((X - C c) ^ d) t = (X - C (t * c)) ^ d := by
  refine poly_eq_of_coeff_genSeries_eq
    (natDegree_finiteFreeConvRealPow_le d _ t) (natDegree_X_sub_C_pow d _).le fun r hr ↦ ?_
  rw [coeff_finiteFreeGenSeries_finiteFreeConvRealPow (monic_X_sub_C_pow d c)
    (natDegree_X_sub_C_pow d c) t hr, coeff_finiteFreeGenSeries_X_sub_C_pow d (t * c) hr]
  let g1 : PowerSeries R := PowerSeries.C (-(d : R) * c) * PowerSeries.X
  let g2 : PowerSeries R := PowerSeries.C (-(d : R) * (t * c)) * PowerSeries.X
  have hg1 : PowerSeries.constantCoeff g1 = 0 := by simp [g1]
  have hlog0 := constantCoeff_smul_zero t (PowerSeries.constantCoeff_logOf
    (constantCoeff_finiteFreeGenSeries (monic_X_sub_C_pow d c) (natDegree_X_sub_C_pow d c)))
  refine coeff_subst_eq_of_coeff_eq (PowerSeries.exp R)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hlog0)
    (PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)) (fun i hi ↦ ?_) hr
  rw [map_smul, smul_eq_mul,
    coeff_logOf_eq_of_coeff_eq
      (constantCoeff_finiteFreeGenSeries (monic_X_sub_C_pow d c) (natDegree_X_sub_C_pow d c))
      (constantCoeff_exp_subst hg1)
      (fun m hm ↦ coeff_finiteFreeGenSeries_X_sub_C_pow d c hm) hi, logOf_exp_subst hg1]
  dsimp only [g1, g2]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  split_ifs <;> ring

end ShiftCumulants

end Polynomial

end
