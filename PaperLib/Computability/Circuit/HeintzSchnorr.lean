module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.RingTheory.GradedAlgebra.HilbertBezout
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Heintz–Schnorr Hitting Sets for Parameterized Polynomial Families

This module proves the Heintz–Schnorr (1980) hitting-set existence theorem over an arbitrary field
`F : Type u`, using the homogeneous Bézout inequality from
`PaperLib.RingTheory.GradedAlgebra.HilbertBezout` and the Schwartz–Zippel lemma over integral
domain quotients `S ⧸ 𝔭` (avoiding any need to pass to an algebraic closure or use the
Nullstellensatz).

Given `N` universal polynomials `U : Fin N → MvPolynomial (Fin n) (MvPolynomial (Fin m) F)` of
variable-degree at most `D` and parameter-degree at most `Δ ≥ 1`, and any finite grid `S ⊆ F` of
size `≥ max 1 (2 * D)`, there exists a hitting set `H ⊆ S ^ n` of cardinality at most
`(m + 1) * (Nat.clog 2 (N * Δ ^ m + 1) + 1)` that hits every nonzero specialization
`evalParams c (U τ)`.

## Main definitions

- `PaperLib.ArithmeticCircuit.evalParams`: specialize the parameter layer of a universal
  polynomial `MvPolynomial (Fin n) (MvPolynomial (Fin m) F)` at `c : Fin m → F`.

## Main results

- `PaperLib.ArithmeticCircuit.exists_hittingSet_universalFamily`: Heintz–Schnorr hitting-set
  existence theorem over arbitrary fields.

## References

- J. Heintz and C.-P. Schnorr, *Testing Polynomials Which Are Easy to Compute*, Proc. 12th ACM
  STOC (1980), 262–272, doi:10.1145/800141.804674.
- J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
  Theoret. Comput. Sci. 24(3) (1983), 239–277, doi:10.1016/0304-3975(83)90002-6.
-/

public section

namespace PaperLib.ArithmeticCircuit

open Finset MvPolynomial PaperLib.GradedAlgebra

universe u

/-! ### 1. Universal Polynomials and Coefficientwise Homogenization -/

section Homogenization

/-- Specialize the parameter layer of a universal polynomial
`U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)` at a parameter vector `c : Fin m → F`. -/
@[expose]
public noncomputable def evalParams {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    MvPolynomial (Fin n) F :=
  MvPolynomial.map (MvPolynomial.eval c) U

/-- Coefficient of `evalParams c U` at a monomial `s`. -/
@[simp]
public theorem coeff_evalParams {F : Type u} [CommSemiring F] {m n : ℕ}
    (c : Fin m → F) (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) (s : Fin n →₀ ℕ) :
    (evalParams c U).coeff s = MvPolynomial.eval c (U.coeff s) :=
  MvPolynomial.coeff_map _ _ s

/-- `evalParams` maps the zero universal polynomial to zero. -/
@[simp]
public theorem evalParams_zero {F : Type u} [CommSemiring F] {m n : ℕ} (c : Fin m → F) :
    evalParams c (0 : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) = 0 :=
  map_zero _

/-- Degree-`Δ` homogenization of a parameter polynomial `P : MvPolynomial (Fin m) F` into
`MvPolynomial (Fin (m + 1)) F`, using `X 0` as the homogenizing variable and `X i.succ` for
parameter `i`. -/
private noncomputable def homParam {F : Type u} [CommSemiring F] {m : ℕ} (Δ : ℕ)
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin (m + 1)) F :=
  ∑ s ∈ P.support,
    monomial (Finsupp.single (0 : Fin (m + 1)) (Δ - s.degree) + s.mapDomain Fin.succ) (P.coeff s)

private lemma homParam_zero {F : Type u} [CommSemiring F] {m : ℕ} (Δ : ℕ) :
    homParam Δ (0 : MvPolynomial (Fin m) F) = 0 := by
  simp [homParam]

private lemma isHomogeneous_homParam {F : Type u} [CommSemiring F] {m : ℕ} {Δ : ℕ}
    {P : MvPolynomial (Fin m) F} (hP : P.totalDegree ≤ Δ) :
    (homParam Δ P).IsHomogeneous Δ := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  refine isHomogeneous_monomial _ ?_
  have hsdeg : s.degree ≤ Δ := by
    rw [Finsupp.degree_apply]
    exact (MvPolynomial.le_totalDegree hs).trans hP
  have hmap : (s.mapDomain Fin.succ).degree = s.degree := by
    rw [Finsupp.degree_apply, Finsupp.degree_apply]
    change ((s.mapDomain Fin.succ).sum fun _ e ↦ e) = s.sum fun _ e ↦ e
    exact Finsupp.sum_mapDomain_index (by simp) (by simp)
  rw [map_add, Finsupp.degree_single, hmap]
  omega

private lemma eval_cons_one_homParam {F : Type u} [CommSemiring F] {m : ℕ} (Δ : ℕ)
    (c : Fin m → F) (P : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (Fin.cons (1 : F) c) (homParam Δ P) = MvPolynomial.eval c P := by
  simp only [homParam, map_sum, eval_monomial]
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [eval_monomial]
  congr 1
  let v : Fin (m + 1) → F := Fin.cons (1 : F) c
  change (Finsupp.single (0 : Fin (m + 1)) (Δ - s.degree) + s.mapDomain Fin.succ).prod
      (fun x k ↦ v x ^ k) = s.prod (fun i k ↦ c i ^ k)
  rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  have h1 : (Finsupp.single (0 : Fin (m + 1)) (Δ - s.degree)).prod (fun x k ↦ v x ^ k) = 1 := by
    rw [Finsupp.prod_single_index (h := fun x k ↦ v x ^ k) (pow_zero (v 0))]
    simp [v]
  have h2 : (s.mapDomain Fin.succ).prod (fun x k ↦ v x ^ k) = s.prod (fun i k ↦ c i ^ k) := by
    rw [Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    refine Finsupp.prod_congr fun i _ ↦ ?_
    simp [v]
  rw [h1, one_mul, h2]

/-- Coefficientwise degree-`Δ` homogenization of a universal polynomial `U`. -/
private noncomputable def homUniv {F : Type u} [CommSemiring F] {m n : ℕ} (Δ : ℕ)
    (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    MvPolynomial (Fin n) (MvPolynomial (Fin (m + 1)) F) :=
  ∑ α ∈ U.support, monomial α (homParam Δ (U.coeff α))

private lemma coeff_homUniv {F : Type u} [CommSemiring F] {m n : ℕ} (Δ : ℕ)
    (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) (α : Fin n →₀ ℕ) :
    (homUniv Δ U).coeff α = homParam Δ (U.coeff α) := by
  classical
  simp only [homUniv, coeff_sum, coeff_monomial]
  by_cases hα : α ∈ U.support
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβα; simp [hβα]
    · intro h; exact absurd hα h
  · have hzero : U.coeff α = 0 := notMem_support_iff.mp hα
    rw [hzero, homParam_zero]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hne : β ≠ α := fun h ↦ hα (h ▸ hβ)
    simp [hne]

private lemma totalDegree_homUniv_le {F : Type u} [CommSemiring F] {m n : ℕ} (Δ : ℕ)
    (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) :
    (homUniv Δ U).totalDegree ≤ U.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun α hα ↦ ?_
  have hmem : α ∈ U.support := by
    by_contra hnot
    have h0 : (homUniv Δ U).coeff α = 0 := by
      rw [coeff_homUniv, notMem_support_iff.mp hnot, homParam_zero]
    exact (mem_support_iff.mp hα) h0
  exact MvPolynomial.le_totalDegree hmem

private lemma isHomogeneous_eval_homUniv {F : Type u} [CommSemiring F] {m n : ℕ} {Δ : ℕ}
    {U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)}
    (hC : ∀ α, (U.coeff α).totalDegree ≤ Δ) (a : Fin n → F) :
    (MvPolynomial.eval (fun i : Fin n ↦ C (a i)) (homUniv Δ U)).IsHomogeneous Δ := by
  simp only [homUniv, map_sum, eval_monomial]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ ↦ ?_
  have hprod : (α.prod fun i k ↦ (C (a i) : MvPolynomial (Fin (m + 1)) F) ^ k) =
      C (α.prod fun i k ↦ a i ^ k) := by
    simp only [Finsupp.prod, map_prod, map_pow]
  rw [hprod, mul_comm]
  exact (isHomogeneous_homParam (hC α)).C_mul _

private lemma eval_cons_one_eval_homUniv {F : Type u} [CommSemiring F] {m n : ℕ} (Δ : ℕ)
    (U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)) (c : Fin m → F) (a : Fin n → F) :
    MvPolynomial.eval (Fin.cons (1 : F) c)
        (MvPolynomial.eval (fun i : Fin n ↦ C (a i)) (homUniv Δ U)) =
      MvPolynomial.eval a (evalParams c U) := by
  simp only [homUniv, evalParams, map_sum, eval_monomial]
  conv_rhs => rw [U.as_sum]
  simp only [map_sum, map_monomial, eval_monomial]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_mul, eval_cons_one_homParam]
  congr 1
  simp only [Finsupp.prod, map_prod, map_pow, eval_C]

end Homogenization

/-! ### 2. Domain-Quotient Schwartz–Zippel Bound and Probabilistic Dimension Drop -/

section HeintzSchnorrProof

/-- Given a prime ideal `𝔭` of `S = MvPolynomial (Fin (m + 1)) F` not containing all coefficients
of `homUniv Δ U`, at most half of the grid points `a ∈ S_grid ^ n` send `homUniv Δ U` into `𝔭`. -/
private lemma card_bad_grid_mul_two_le
    {F : Type u} [Field F] {m n D Δ : ℕ}
    {U : MvPolynomial (Fin n) (MvPolynomial (Fin m) F)}
    (hD : U.totalDegree ≤ D)
    {𝔭 : Ideal (MvPolynomial (Fin (m + 1)) F)} [𝔭.IsPrime]
    [DecidablePred fun a : Fin n → F ↦ MvPolynomial.eval (fun i ↦ C (a i)) (homUniv Δ U) ∈ 𝔭]
    (hactive : ∃ α : Fin n →₀ ℕ, (homUniv Δ U).coeff α ∉ 𝔭)
    (S_grid : Finset F) (hSpos : 1 ≤ S_grid.card) (hS : 2 * D ≤ S_grid.card) :
    let grid : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n ↦ S_grid
    let bad : Finset (Fin n → F) :=
      grid.filter fun a ↦ MvPolynomial.eval (fun i ↦ C (a i)) (homUniv Δ U) ∈ 𝔭
    bad.card * 2 ≤ grid.card := by
  classical
  intro grid bad
  let S := MvPolynomial (Fin (m + 1)) F
  let A := S ⧸ 𝔭
  have : IsDomain A := Ideal.Quotient.isDomain 𝔭
  let φ : F →+* A := algebraMap F A
  have hφ_inj : Function.Injective φ := φ.injective
  let S' : Finset A := S_grid.image φ
  have hS'_card : S'.card = S_grid.card := Finset.card_image_of_injective S_grid hφ_inj
  let Ubar : MvPolynomial (Fin n) A := MvPolynomial.map (Ideal.Quotient.mk 𝔭) (homUniv Δ U)
  have hUbar_ne : Ubar ≠ 0 := by
    rcases hactive with ⟨α, hα⟩
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin n) A ↦ p.coeff α) h0
    rw [coeff_map] at hc
    change Ideal.Quotient.mk 𝔭 ((homUniv Δ U).coeff α) = 0 at hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hc
    exact hα hc
  have hUbar_deg : Ubar.totalDegree ≤ D :=
    (MvPolynomial.totalDegree_map_le _ _).trans ((totalDegree_homUniv_le Δ U).trans hD)
  let grid' : Finset (Fin n → A) := Fintype.piFinset fun _ : Fin n ↦ S'
  let bad' : Finset (Fin n → A) := grid'.filter fun b ↦ MvPolynomial.eval b Ubar = 0
  have hcard_bad_le : bad.card ≤ bad'.card := by
    let emb : (Fin n → F) → (Fin n → A) := fun a i ↦ φ (a i)
    have hemb_inj : Function.Injective emb := fun a b hab ↦
      funext fun i ↦ hφ_inj (congrFun hab i)
    have hsub : bad.image emb ⊆ bad' := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hagrid, habad⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset] at hagrid ⊢
        intro i
        exact Finset.mem_image_of_mem φ (hagrid i)
      · have hev : MvPolynomial.eval (emb a) Ubar =
            Ideal.Quotient.mk 𝔭 (MvPolynomial.eval (fun i ↦ C (a i)) (homUniv Δ U)) := by
          rw [MvPolynomial.eval_map]
          change MvPolynomial.eval₂ (Ideal.Quotient.mk 𝔭) (emb a) (homUniv Δ U) =
            Ideal.Quotient.mk 𝔭 (MvPolynomial.eval₂ (RingHom.id S) (fun i ↦ C (a i)) (homUniv Δ U))
          rw [MvPolynomial.hom_eval₂]
          simp only [RingHom.comp_id]
          rfl
        rw [hev, Ideal.Quotient.eq_zero_iff_mem]
        exact habad
    rw [← Finset.card_image_of_injective bad hemb_inj]
    exact Finset.card_le_card hsub
  have hsz := MvPolynomial.schwartz_zippel_totalDegree (R := A) hUbar_ne S'
  have hS'_pos_nn : (0 : NNRat) < (S'.card : NNRat) := by
    rw [hS'_card]; exact Nat.cast_pos.mpr (by omega)
  have hS'_pow_pos : (0 : NNRat) < (S'.card : NNRat) ^ n := pow_pos hS'_pos_nn n
  have hmul_nn : (bad'.card : NNRat) * (S'.card : NNRat) ≤
      (Ubar.totalDegree : NNRat) * (S'.card : NNRat) ^ n := by
    have h1 := (div_le_div_iff₀ hS'_pow_pos hS'_pos_nn).mp hsz
    simpa [bad', grid'] using h1
  have hmul_nat : bad'.card * S'.card ≤ Ubar.totalDegree * S'.card ^ n := by
    exact_mod_cast hmul_nn
  rw [hS'_card] at hmul_nat
  have hstep1 : bad.card * S_grid.card ≤ D * S_grid.card ^ n :=
    (Nat.mul_le_mul_right S_grid.card hcard_bad_le).trans
      (hmul_nat.trans (Nat.mul_le_mul_right _ hUbar_deg))
  have hstep2 : (bad.card * 2) * S_grid.card ≤ S_grid.card ^ n * S_grid.card := by
    calc (bad.card * 2) * S_grid.card
        = (bad.card * S_grid.card) * 2 := by ring
      _ ≤ (D * S_grid.card ^ n) * 2 := Nat.mul_le_mul_right 2 hstep1
      _ = (2 * D) * S_grid.card ^ n := by ring
      _ ≤ S_grid.card * S_grid.card ^ n := Nat.mul_le_mul_right _ hS
      _ = S_grid.card ^ n * S_grid.card := by ring
  have hgrid_card : grid.card = S_grid.card ^ n := by
    simp [grid, Fintype.card_piFinset]
  rw [hgrid_card]
  exact Nat.le_of_mul_le_mul_right hstep2 (by omega)

/-- **Heintz–Schnorr Hitting-Set Theorem**: for any finite family of `N` universal polynomials
`U : Fin N → MvPolynomial (Fin n) (MvPolynomial (Fin m) F)` of `x`-degree at most `D` and
parameter-degree at most `Δ ≥ 1`, and any finite grid `S_grid : Finset F` with `1 ≤ S_grid.card`
and `2 * D ≤ S_grid.card`, there exists a hitting set `H ⊆ S_grid ^ n` of size at most
`(m + 1) * (Nat.clog 2 (N * Δ ^ m + 1) + 1)`. -/
public theorem exists_hittingSet_universalFamily
    {F : Type u} [Field F] {m n N D Δ : ℕ} (hΔ : 1 ≤ Δ)
    (U : Fin N → MvPolynomial (Fin n) (MvPolynomial (Fin m) F))
    (hD : ∀ τ, (U τ).totalDegree ≤ D)
    (hC : ∀ τ α, ((U τ).coeff α).totalDegree ≤ Δ)
    (S_grid : Finset F) (hSpos : 1 ≤ S_grid.card) (hS : 2 * D ≤ S_grid.card) :
    ∃ H : Finset (Fin n → F),
      H.card ≤ (m + 1) * (Nat.clog 2 (N * Δ ^ m + 1) + 1) ∧
        (∀ h ∈ H, ∀ i : Fin n, h i ∈ S_grid) ∧
        ∀ (τ : Fin N) (c : Fin m → F), evalParams c (U τ) ≠ 0 →
          ∃ a ∈ H, MvPolynomial.eval a (evalParams c (U τ)) ≠ 0 := by
  classical
  let S := MvPolynomial (Fin (m + 1)) F
  have : IsNoetherianRing S := MvPolynomial.isNoetherianRing_fin
  let r : ℕ := Nat.clog 2 (N * Δ ^ m + 1) + 1
  have hr_pow : N * Δ ^ m < 2 ^ r := by
    have h1 : N * Δ ^ m + 1 ≤ 2 ^ Nat.clog 2 (N * Δ ^ m + 1) :=
      Nat.le_pow_clog (by omega) _
    have h2 : 2 ^ Nat.clog 2 (N * Δ ^ m + 1) ≤ 2 ^ r :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    omega
  let grid : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n ↦ S_grid
  -- Stage invariant for `j ≤ m + 1`.
  have hstage : ∀ j : ℕ, j ≤ m + 1 →
      ∃ (H : Finset (Fin n → F)) (W : Fin N → Finset (Ideal S)),
        H.card ≤ j * r ∧
        (∀ h ∈ H, ∀ i : Fin n, h i ∈ S_grid) ∧
        (∀ τ, ∀ 𝔭 ∈ W τ, 𝔭.IsPrime ∧
          IsHomogeneousIdeal 𝔭 ∧
          (X 0 : S) ∉ 𝔭 ∧
          (Algebra.trdeg F (S ⧸ 𝔭)).toNat + j ≤ m + 1) ∧
        (∀ τ, ∑ 𝔭 ∈ W τ, hilbertDegQ 𝔭 ≤ (Δ : ℚ) ^ j) ∧
        (∀ (τ : Fin N) (c : Fin m → F), evalParams c (U τ) ≠ 0 →
          (∀ a ∈ H, MvPolynomial.eval a (evalParams c (U τ)) = 0) →
          ∃ 𝔭 ∈ W τ, ∀ g ∈ 𝔭, MvPolynomial.eval (Fin.cons (1 : F) c) g = 0) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, fun _ ↦ {⊥}, by simp, by simp, ?_, ?_, ?_⟩
      · intro τ 𝔭 h𝔭
        rw [Finset.mem_singleton] at h𝔭
        subst h𝔭
        refine ⟨Ideal.isPrime_bot, isHomogeneousIdeal_bot, ?_, ?_⟩
        · rw [Ideal.mem_bot]; exact X_ne_zero 0
        · have heq : Algebra.trdeg F (S ⧸ (⊥ : Ideal S)) = Algebra.trdeg F S :=
            AlgEquiv.trdeg_eq (AlgEquiv.quotientBot (R := F) (S := S))
          have htr : Algebra.trdeg F S = (m + 1 : Cardinal) := by
            simp [S, MvPolynomial.trdeg_of_isDomain]
          rw [heq, htr]
          simp
      · intro τ
        simp only [Finset.sum_singleton, pow_zero]
        change hilbertDegQ (⊥ : Ideal (MvPolynomial (Fin (m + 1)) F)) ≤ 1
        rw [hilbertDegQ_bot]
      · intro τ c _ _
        refine ⟨⊥, Finset.mem_singleton_self _, fun g hg ↦ ?_⟩
        rw [Ideal.mem_bot.mp hg, map_zero]
    | succ j ih =>
      intro hj
      obtain ⟨H, W, hHcard, hHgrid, hWprop, hWdeg, hWcov⟩ := ih (by omega)
      -- Active primes: those not containing all `x`-coefficients of `homUniv Δ (U τ)`.
      let active (τ : Fin N) : Finset (Ideal S) :=
        (W τ).filter fun 𝔭 ↦ ∃ α : Fin n →₀ ℕ, (homUniv Δ (U τ)).coeff α ∉ 𝔭
      let pairs : Finset (Fin N × Ideal S) :=
        Finset.univ.biUnion fun τ ↦ (active τ).image fun 𝔭 ↦ (τ, 𝔭)
      have hpairs_card : pairs.card < 2 ^ r := by
        have hle_sum : pairs.card ≤ ∑ τ : Fin N, (active τ).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun τ _ ↦ Finset.card_image_le)
        have hact_le_deg : ∀ τ : Fin N, ((active τ).card : ℚ) ≤ (Δ : ℚ) ^ j := by
          intro τ
          calc ((active τ).card : ℚ)
              = ∑ _𝔭 ∈ active τ, (1 : ℚ) := by simp
            _ ≤ ∑ 𝔭 ∈ active τ, hilbertDegQ 𝔭 := by
                refine Finset.sum_le_sum fun 𝔭 h𝔭 ↦ ?_
                have hWmem : 𝔭 ∈ W τ := (Finset.mem_filter.mp h𝔭).1
                obtain ⟨hpr, hhom, hX0, _⟩ := hWprop τ 𝔭 hWmem
                have : 𝔭.IsPrime := hpr
                exact (hilbertPoly_natDegree_and_deg_of_isPrime hhom hX0).2.2.2
            _ ≤ ∑ 𝔭 ∈ W τ, hilbertDegQ 𝔭 := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun 𝔭 h𝔭 _ ↦ ?_
                obtain ⟨hpr, hhom, hX0, _⟩ := hWprop τ 𝔭 h𝔭
                have : 𝔭.IsPrime := hpr
                exact le_trans zero_le_one (hilbertPoly_natDegree_and_deg_of_isPrime hhom hX0).2.2.2
            _ ≤ (Δ : ℚ) ^ j := hWdeg τ
        have hq_le : (pairs.card : ℚ) ≤ (N : ℚ) * (Δ : ℚ) ^ j := by
          calc (pairs.card : ℚ)
              ≤ ∑ τ : Fin N, ((active τ).card : ℚ) := by exact_mod_cast hle_sum
            _ ≤ ∑ _τ : Fin N, (Δ : ℚ) ^ j := Finset.sum_le_sum fun τ _ ↦ hact_le_deg τ
            _ = (N : ℚ) * (Δ : ℚ) ^ j := by simp
        have hnat_le : pairs.card ≤ N * Δ ^ j := by exact_mod_cast hq_le
        have hpow_le : Δ ^ j ≤ Δ ^ m := Nat.pow_le_pow_right hΔ (by omega)
        exact lt_of_le_of_lt (hnat_le.trans (Nat.mul_le_mul_left N hpow_le)) hr_pow
      -- Probabilistic union bound over `tuples = grid ^ r`.
      let tuples : Finset (Fin r → (Fin n → F)) := Fintype.piFinset fun _ : Fin r ↦ grid
      let badPts (p : Fin N × Ideal S) : Finset (Fin n → F) :=
        grid.filter fun a ↦ MvPolynomial.eval (fun i ↦ C (a i)) (homUniv Δ (U p.1)) ∈ p.2
      let badTuples (p : Fin N × Ideal S) : Finset (Fin r → (Fin n → F)) :=
        Fintype.piFinset fun _ : Fin r ↦ badPts p
      have hbad_le : ∀ p ∈ pairs, (badTuples p).card * 2 ^ r ≤ tuples.card := by
        intro p hp
        obtain ⟨τ, _, hpimg⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨𝔭, h𝔭act, rfl⟩ := Finset.mem_image.mp hpimg
        obtain ⟨h𝔭W, hact⟩ := Finset.mem_filter.mp h𝔭act
        have : 𝔭.IsPrime := (hWprop τ 𝔭 h𝔭W).1
        have h2 := card_bad_grid_mul_two_le (hD τ) hact S_grid hSpos hS
        have hcard_bt : (badTuples (τ, 𝔭)).card = (badPts (τ, 𝔭)).card ^ r := by
          simp [badTuples, Fintype.card_piFinset]
        have hcard_t : tuples.card = grid.card ^ r := by
          simp [tuples, Fintype.card_piFinset]
        rw [hcard_bt, hcard_t, ← mul_pow]
        exact Nat.pow_le_pow_left h2 r
      have htuples_pos : 0 < tuples.card := by
        have hgrid_pos : 0 < grid.card := by
          simp only [grid, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          exact pow_pos (by omega) n
        simp only [tuples, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        exact pow_pos hgrid_pos r
      have hunion_lt : (pairs.biUnion badTuples).card < tuples.card := by
        have hmul_lt : (pairs.biUnion badTuples).card * 2 ^ r < tuples.card * 2 ^ r := by
          calc (pairs.biUnion badTuples).card * 2 ^ r
              ≤ (∑ p ∈ pairs, (badTuples p).card) * 2 ^ r :=
                Nat.mul_le_mul_right _ Finset.card_biUnion_le
            _ = ∑ p ∈ pairs, (badTuples p).card * 2 ^ r := Finset.sum_mul _ _ _
            _ ≤ ∑ _p ∈ pairs, tuples.card := Finset.sum_le_sum hbad_le
            _ = pairs.card * tuples.card := by simp
            _ < 2 ^ r * tuples.card := Nat.mul_lt_mul_of_pos_right hpairs_card htuples_pos
            _ = tuples.card * 2 ^ r := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      have hdiff_nonempty : (tuples \ pairs.biUnion badTuples).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : tuples ⊆ pairs.biUnion badTuples := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact absurd (Finset.card_le_card hsub) (not_le_of_gt hunion_lt)
      obtain ⟨v, hv⟩ := hdiff_nonempty
      obtain ⟨hv_tup, hv_notbad⟩ := Finset.mem_sdiff.mp hv
      have hv_grid : ∀ l : Fin r, v l ∈ grid := fun l ↦ (Fintype.mem_piFinset.mp hv_tup) l
      -- For every active pair `(τ, 𝔭)`, pick `l : Fin r` avoiding `𝔭`.
      have hpick_ex : ∀ (τ : Fin N) (𝔭 : Ideal S), 𝔭 ∈ active τ →
          ∃ l : Fin r, MvPolynomial.eval (fun i ↦ C (v l i)) (homUniv Δ (U τ)) ∉ 𝔭 := by
        intro τ 𝔭 h𝔭
        by_contra hall
        push Not at hall
        apply hv_notbad
        refine Finset.mem_biUnion.mpr ⟨(τ, 𝔭), ?_, ?_⟩
        · exact Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ,
            Finset.mem_image.mpr ⟨𝔭, h𝔭, rfl⟩⟩
        · rw [Fintype.mem_piFinset]
          intro l
          exact Finset.mem_filter.mpr ⟨hv_grid l, hall l⟩
      choose lpick hlpick using hpick_ex
      let fpick (τ : Fin N) (𝔭 : Ideal S) (h𝔭 : 𝔭 ∈ active τ) : S :=
        MvPolynomial.eval (fun i ↦ C (v (lpick τ 𝔭 h𝔭) i)) (homUniv Δ (U τ))
      let minSet (τ : Fin N) (𝔭 : Ideal S) (h𝔭 : 𝔭 ∈ active τ) : Finset (Ideal S) :=
        ((Ideal.finite_minimalPrimes_of_isNoetherianRing S
          (𝔭 ⊔ Ideal.span {fpick τ 𝔭 h𝔭})).toFinset).filter fun 𝔮 ↦ (X 0 : S) ∉ 𝔮
      let H' : Finset (Fin n → F) := H ∪ Finset.univ.image v
      let W' (τ : Fin N) : Finset (Ideal S) :=
        (active τ).attach.biUnion fun x ↦ minSet τ x.1 x.2
      refine ⟨H', W', ?_, ?_, ?_, ?_, ?_⟩
      · calc H'.card ≤ H.card + (Finset.univ.image v).card := Finset.card_union_le _ _
          _ ≤ j * r + (Finset.univ : Finset (Fin r)).card :=
            Nat.add_le_add hHcard Finset.card_image_le
          _ = (j + 1) * r := by simp [Nat.add_mul]
      · intro h hh i
        rcases Finset.mem_union.mp hh with hhH | hhV
        · exact hHgrid h hhH i
        · obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hhV
          exact (Fintype.mem_piFinset.mp (hv_grid l)) i
      · intro τ 𝔮 h𝔮
        obtain ⟨x, _, h𝔮m⟩ := Finset.mem_biUnion.mp h𝔮
        obtain ⟨h𝔮min_fs, hX0⟩ := Finset.mem_filter.mp h𝔮m
        have h𝔮min : 𝔮 ∈ (x.1 ⊔ Ideal.span {fpick τ x.1 x.2}).minimalPrimes :=
          (Set.Finite.mem_toFinset _).mp h𝔮min_fs
        have hxW : x.1 ∈ W τ := (Finset.mem_filter.mp x.2).1
        obtain ⟨hxpr, hxhom, _, hxdim⟩ := hWprop τ x.1 hxW
        have : x.1.IsPrime := hxpr
        have hfhom : (fpick τ x.1 x.2).IsHomogeneous Δ :=
          isHomogeneous_eval_homUniv (hC τ) _
        have h𝔮hom := isHomogeneous_of_mem_minimalPrimes
          (isHomogeneousIdeal_sup_span_singleton hxhom hfhom) h𝔮min
        have hdrop : (Algebra.trdeg F (S ⧸ 𝔮)).toNat + 1 = (Algebra.trdeg F (S ⧸ x.1)).toNat :=
          trdeg_quotient_add_one_eq_of_mem_minimalPrimes_sup_span (hlpick τ x.1 x.2) h𝔮min
        exact ⟨h𝔮min.1.1, h𝔮hom, hX0, by omega⟩
      · intro τ
        have hnonneg : ∀ 𝔮 ∈ W' τ, (0 : ℚ) ≤ hilbertDegQ 𝔮 := by
          intro 𝔮 h𝔮
          obtain ⟨x, _, h𝔮m⟩ := Finset.mem_biUnion.mp h𝔮
          obtain ⟨h𝔮min_fs, hX0⟩ := Finset.mem_filter.mp h𝔮m
          have h𝔮min : 𝔮 ∈ (x.1 ⊔ Ideal.span {fpick τ x.1 x.2}).minimalPrimes :=
            (Set.Finite.mem_toFinset _).mp h𝔮min_fs
          have : 𝔮.IsPrime := h𝔮min.1.1
          have hxW : x.1 ∈ W τ := (Finset.mem_filter.mp x.2).1
          have h𝔮hom := isHomogeneous_of_mem_minimalPrimes
            (isHomogeneousIdeal_sup_span_singleton (hWprop τ x.1 hxW).2.1
              (isHomogeneous_eval_homUniv (hC τ) _)) h𝔮min
          exact le_trans zero_le_one (hilbertPoly_natDegree_and_deg_of_isPrime h𝔮hom hX0).2.2.2
        have hsum_biUnion : ∑ 𝔮 ∈ W' τ, hilbertDegQ 𝔮 ≤
            ∑ x ∈ (active τ).attach, ∑ 𝔮 ∈ minSet τ x.1 x.2, hilbertDegQ 𝔮 := by
          have haux : ∀ (s : Finset {𝔭 // 𝔭 ∈ active τ}),
              (∀ x ∈ s, ∀ 𝔮 ∈ minSet τ x.1 x.2, (0 : ℚ) ≤ hilbertDegQ 𝔮) →
              ∑ 𝔮 ∈ s.biUnion (fun x ↦ minSet τ x.1 x.2), hilbertDegQ 𝔮 ≤
                ∑ x ∈ s, ∑ 𝔮 ∈ minSet τ x.1 x.2, hilbertDegQ 𝔮 := by
            intro s
            induction s using Finset.induction with
            | empty => intro _; simp
            | @insert x s hx ih =>
              intro hnn
              rw [Finset.biUnion_insert, Finset.sum_insert hx]
              have hiu := Finset.sum_union_inter
                (s₁ := minSet τ x.1 x.2) (s₂ := s.biUnion fun y ↦ minSet τ y.1 y.2)
                (f := hilbertDegQ)
              have hinter_nn : 0 ≤ ∑ 𝔮 ∈ minSet τ x.1 x.2 ∩
                  s.biUnion (fun y ↦ minSet τ y.1 y.2), hilbertDegQ 𝔮 :=
                Finset.sum_nonneg fun 𝔮 h𝔮 ↦
                  hnn x (Finset.mem_insert_self _ _) 𝔮 (Finset.mem_inter.mp h𝔮).1
              have hih := ih fun y hy ↦ hnn y (Finset.mem_insert_of_mem hy)
              linarith
          exact haux (active τ).attach fun x hx 𝔮 h𝔮 ↦
            hnonneg 𝔮 (Finset.mem_biUnion.mpr ⟨x, hx, h𝔮⟩)
        have hbez : ∀ x : {𝔭 // 𝔭 ∈ active τ},
            ∑ 𝔮 ∈ minSet τ x.1 x.2, hilbertDegQ 𝔮 ≤ (Δ : ℚ) * hilbertDegQ x.1 := by
          intro x
          have hxW : x.1 ∈ W τ := (Finset.mem_filter.mp x.2).1
          obtain ⟨hxpr, hxhom, hxX0, _⟩ := hWprop τ x.1 hxW
          have : x.1.IsPrime := hxpr
          refine homogeneous_bezout_inequality hxhom hxX0 hΔ
            (isHomogeneous_eval_homUniv (hC τ) _) (hlpick τ x.1 x.2) (minSet τ x.1 x.2) ?_
          intro 𝔮 h𝔮
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h𝔮
          exact ⟨(Set.Finite.mem_toFinset _).mp h1, h2⟩
        calc ∑ 𝔮 ∈ W' τ, hilbertDegQ 𝔮
            ≤ ∑ x ∈ (active τ).attach, ∑ 𝔮 ∈ minSet τ x.1 x.2, hilbertDegQ 𝔮 := hsum_biUnion
          _ ≤ ∑ x ∈ (active τ).attach, (Δ : ℚ) * hilbertDegQ x.1 :=
              Finset.sum_le_sum fun x _ ↦ hbez x
          _ = (Δ : ℚ) * ∑ 𝔭 ∈ active τ, hilbertDegQ 𝔭 := by
              rw [← Finset.mul_sum, Finset.sum_attach (active τ) hilbertDegQ]
          _ ≤ (Δ : ℚ) * ∑ 𝔭 ∈ W τ, hilbertDegQ 𝔭 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun 𝔭 h𝔭 _ ↦ ?_
              obtain ⟨hpr, hhom, hX0, _⟩ := hWprop τ 𝔭 h𝔭
              have : 𝔭.IsPrime := hpr
              exact le_trans zero_le_one (hilbertPoly_natDegree_and_deg_of_isPrime hhom hX0).2.2.2
          _ ≤ (Δ : ℚ) * (Δ : ℚ) ^ j := mul_le_mul_of_nonneg_left (hWdeg τ) (by positivity)
          _ = (Δ : ℚ) ^ (j + 1) := by ring
      · intro τ c hne hzero
        obtain ⟨𝔭, h𝔭W, h𝔭c⟩ := hWcov τ c hne fun a ha ↦ hzero a (Finset.mem_union_left _ ha)
        -- `𝔭` must be active, otherwise every `x`-coefficient of `evalParams c (U τ)` vanishes.
        have h𝔭act : 𝔭 ∈ active τ := by
          refine Finset.mem_filter.mpr ⟨h𝔭W, ?_⟩
          by_contra hdead
          push Not at hdead
          apply hne
          ext α
          rw [evalParams, coeff_map, AddMonoidAlgebra.coeff_zero, ← eval_cons_one_homParam Δ c,
            ← coeff_homUniv Δ (U τ) α]
          exact h𝔭c _ (hdead α)
        let kerC : Ideal S := RingHom.ker (MvPolynomial.eval (Fin.cons (1 : F) c))
        have : kerC.IsPrime := RingHom.ker_isPrime _
        have h𝔭_le_ker : 𝔭 ≤ kerC := fun g hg ↦ h𝔭c g hg
        have hf_in_ker : fpick τ 𝔭 h𝔭act ∈ kerC := by
          rw [RingHom.mem_ker]
          simp only [fpick]
          rw [eval_cons_one_eval_homUniv]
          exact hzero (v (lpick τ 𝔭 h𝔭act))
            (Finset.mem_union_right _ (Finset.mem_image_of_mem v (Finset.mem_univ _)))
        have hsup_le : 𝔭 ⊔ Ideal.span {fpick τ 𝔭 h𝔭act} ≤ kerC :=
          sup_le h𝔭_le_ker ((Ideal.span_singleton_le_iff_mem kerC).mpr hf_in_ker)
        obtain ⟨𝔮, h𝔮min, h𝔮le⟩ := Ideal.exists_minimalPrimes_le hsup_le
        have hX0_not : (X 0 : S) ∉ 𝔮 := by
          intro hX0
          have h1 := h𝔮le hX0
          rw [RingHom.mem_ker, eval_X, Fin.cons_zero] at h1
          exact one_ne_zero h1
        refine ⟨𝔮, ?_, fun g hg ↦ h𝔮le hg⟩
        refine Finset.mem_biUnion.mpr ⟨⟨𝔭, h𝔭act⟩, Finset.mem_attach _ _, ?_⟩
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h𝔮min, hX0_not⟩
  -- Stage `j = m + 1`: `W τ` must be empty since `1 ≤ trdeg` contradicts `trdeg + (m + 1) ≤ m + 1`.
  obtain ⟨H, W, hHcard, hHgrid, hWprop, _, hWcov⟩ := hstage (m + 1) le_rfl
  refine ⟨H, hHcard, hHgrid, fun τ c hne ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  obtain ⟨𝔭, h𝔭W, _⟩ := hWcov τ c hne hnone
  obtain ⟨hpr, hhom, hX0, hdim⟩ := hWprop τ 𝔭 h𝔭W
  have : 𝔭.IsPrime := hpr
  have hd_pos : 1 ≤ (Algebra.trdeg F (S ⧸ 𝔭)).toNat :=
    (hilbertPoly_natDegree_and_deg_of_isPrime hhom hX0).1
  omega

end HeintzSchnorrProof

end PaperLib.ArithmeticCircuit
