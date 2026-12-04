module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.HermitianLocalAlgebra

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Primitive Hermitian Frame Counting and Hensel Lifting

This module develops local primitive representation counts and densities for Hermitian forms over
an unramified quadratic étale algebra $E/F$ (both split and inert) over a local discrete valuation
ring $\mathcal{O}_F$ with finite residue field of cardinality $q$, proves smooth Hensel lifting in
all residue characteristics (including $2$), and evaluates exact residue-field primitive
representation densities in the split case for both unimodular and general-rank diagonal matrices.

## Main Definitions and Results

* `UnitarySiegel.QuotOE.projLe`, `UnitarySiegel.IsPrimitiveMat`, `UnitarySiegel.primRepCount`,
  `UnitarySiegel.primRepDensity`: Primitive matrices over $\mathcal{O}_E/(\varpi^e)$ and their
  local representation counts and densities.
* `UnitarySiegel.primRepCount_lift_succ`, `UnitarySiegel.primRepDensity_lift_succ`,
  `UnitarySiegel.primRepDensity_eq_one`: Smooth Hensel lifting for primitive Hermitian
  representations in all residue characteristics (including $2$), showing stability of
  `primRepDensity` for all $e \ge 1$.
* `UnitarySiegel.exists_leftInv_iff_linearIndependent_cols`,
  `UnitarySiegel.card_leftInv_mat_field`, `UnitarySiegel.split_fullRank_fiber_count`: Exact
  residue-field primitive frame and fiber counts over finite fields.
* `UnitarySiegel.split_primRepDensity_unimodular`, `UnitarySiegel.split_primRepDensity_diag`:
  Exact residue-field primitive representation densities in the split case for unimodular
  Hermitian matrices and general-rank diagonal matrices ($0 \le r \le n \le k$).

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

open scoped Matrix BigOperators

/-! ### Section 1: Primitive Matrices and Hensel Lifting for Primitive Representations -/

section PrimLift

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

/-- Canonical projection `QuotOE U e₂ →+* QuotOE U e₁` for `e₁ ≤ e₂`. -/
def QuotOE.projLe (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    QuotOE U e₂ →+* QuotOE U e₁ :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (map_dvd (algebraMap O O_E) (pow_dvd_pow U.ϖ h)))

@[simp] theorem QuotOE.projLe_mk (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (a : O_E) : QuotOE.projLe U h (QuotOE.mk U e₂ a) = QuotOE.mk U e₁ a := by
  rfl

@[simp] theorem QuotOE.projLe_star (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂)
    (x : QuotOE U e₂) : QuotOE.projLe U h (star x) = star (QuotOE.projLe U h x) :=
  Quotient.inductionOn' x fun _ ↦ rfl

theorem QuotOE.projLe_comp (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ e₃ : ℕ}
    (h₁₂ : e₁ ≤ e₂) (h₂₃ : e₂ ≤ e₃) (x : QuotOE U e₃) :
    QuotOE.projLe U h₁₂ (QuotOE.projLe U h₂₃ x) = QuotOE.projLe U (h₁₂.trans h₂₃) x :=
  Quotient.inductionOn' x fun _ ↦ rfl

@[simp] theorem QuotOE.projLe_refl (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (x : QuotOE U e) :
    QuotOE.projLe U le_rfl x = x :=
  Quotient.inductionOn' x fun _ ↦ rfl

theorem QuotOE.projLe_surjective (U : UnramifiedQuadEtale O F O_E E) {e₁ e₂ : ℕ} (h : e₁ ≤ e₂) :
    Function.Surjective (QuotOE.projLe U h) := Ideal.Quotient.factor_surjective _

private theorem mul_varpi_pow_cancel_OE (U : UnramifiedQuadEtale O F O_E E) :
    ∀ (e : ℕ) {x y : O_E},
      algebraMap O O_E (U.ϖ ^ e) * x = algebraMap O O_E (U.ϖ ^ e) * y → x = y
  | 0, _, _, h => by simpa using h
  | e + 1, x, y, h => by
    apply mul_varpi_pow_cancel_OE U e
    apply U.mul_varpi_cancel_OE
    simpa [pow_succ', map_mul, mul_assoc] using h

private def embedPow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    QuotOE U 1 →+ QuotOE U (e + 1) where
  toFun y := Quotient.liftOn' y (fun a ↦ QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * a))
    fun a b hab ↦ by
      rcases Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab) with ⟨c, hc⟩
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨c, by
        rw [← mul_sub, hc, pow_one, pow_succ, map_mul]; ring⟩)
  map_zero' := by change QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * 0) = 0; simp
  map_add' x y := Quotient.inductionOn₂' x y fun a b ↦ by
    change QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * (a + b)) =
      QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * a) +
        QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * b)
    rw [mul_add, map_add]

private theorem embedPow_injective (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) :
    Function.Injective (embedPow U e) := fun x y h ↦
  Quotient.inductionOn₂' x y (fun a b hab ↦ by
    rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hab) with ⟨c, hc⟩
    rw [← mul_sub, pow_succ, map_mul, mul_assoc] at hc
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
      ⟨c, by rw [pow_one]; exact mul_varpi_pow_cancel_OE U e hc⟩)) h

private theorem embedPow_star (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (z : QuotOE U 1) :
    star (embedPow U e z) = embedPow U e (star z) :=
  Quotient.inductionOn' z fun a ↦ by
    change QuotOE.mk U (e + 1) (star (algebraMap O O_E (U.ϖ ^ e) * a)) =
      QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * star a)
    rw [star_mul, U.star_algebraMap_O_OE, mul_comm]

private theorem projLe_embedPow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ) (z : QuotOE U 1) :
    QuotOE.projLe U (Nat.le_succ e) (embedPow U e z) = 0 :=
  Quotient.inductionOn' z fun a ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a, rfl⟩)

private theorem projLe_eq_zero_iff_mem_range_embedPow (U : UnramifiedQuadEtale O F O_E E) (e : ℕ)
    (x : QuotOE U (e + 1)) :
    QuotOE.projLe U (Nat.le_succ e) x = 0 ↔ x ∈ Set.range (embedPow U e) := by
  refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ hz ▸ projLe_embedPow U e z⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h) with ⟨c, rfl⟩
  exact ⟨QuotOE.mk U 1 c, rfl⟩

private theorem mul_embedPow (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (x : QuotOE U (e + 1)) (z : QuotOE U 1) :
    x * embedPow U e z = embedPow U e (QuotOE.projLe U (Nat.le_trans he (Nat.le_succ e)) x * z) :=
  Quotient.inductionOn₂' x z fun a b ↦ by
    change QuotOE.mk U (e + 1) (a * (algebraMap O O_E (U.ϖ ^ e) * b)) =
      QuotOE.mk U (e + 1) (algebraMap O O_E (U.ϖ ^ e) * (a * b))
    rw [mul_left_comm]

private theorem embedPow_mul (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (z : QuotOE U 1) (x : QuotOE U (e + 1)) :
    embedPow U e z * x = embedPow U e (z * QuotOE.projLe U (Nat.le_trans he (Nat.le_succ e)) x) :=
  by rw [mul_comm, mul_embedPow U he, mul_comm]

private theorem embedPow_mul_embedPow (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (z₁ z₂ : QuotOE U 1) : embedPow U e z₁ * embedPow U e z₂ = 0 :=
  Quotient.inductionOn₂' z₁ z₂ fun a b ↦ by
    change QuotOE.mk U (e + 1)
      ((algebraMap O O_E (U.ϖ ^ e) * a) * (algebraMap O O_E (U.ϖ ^ e) * b)) = 0
    refine Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      ⟨algebraMap O O_E (U.ϖ ^ (e - 1)) * (a * b), ?_⟩)
    have hpow : U.ϖ ^ e * U.ϖ ^ e = U.ϖ ^ (e + 1) * U.ϖ ^ (e - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc (algebraMap O O_E (U.ϖ ^ e) * a) * (algebraMap O O_E (U.ϖ ^ e) * b)
        = algebraMap O O_E (U.ϖ ^ e * U.ϖ ^ e) * (a * b) := by rw [map_mul]; ring
      _ = algebraMap O O_E (U.ϖ ^ (e + 1)) * (algebraMap O O_E (U.ϖ ^ (e - 1)) * (a * b)) := by
          rw [hpow, map_mul, mul_assoc]

private def hermSubgroup (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :
    AddSubgroup (Matrix (Fin n) (Fin n) (QuotOE U e)) where
  carrier := { R | R.IsHermitian }
  zero_mem' := Matrix.isHermitian_zero
  add_mem' hA hB := hA.add hB
  neg_mem' hA := hA.neg

private theorem card_hermSubgroup (U : UnramifiedQuadEtale O F O_E E) (e n : ℕ) :
    Nat.card (hermSubgroup U e n) = U.resCard ^ (n ^ 2 * e) := by
  classical
  let Upper := { p : Fin n × Fin n // p.1 < p.2 }
  let equiv : hermSubgroup U e n ≃ (Fin n → QuotO U e) × (Upper → QuotOE U e) :=
    { toFun := fun R ↦
        (fun i ↦ ((QuotOE.star_eq_self_iff U e (R.1 i i)).mp (R.2.apply i i)).choose,
         fun p ↦ R.1 p.1.1 p.1.2)
      invFun := fun ⟨d, u⟩ ↦
        ⟨Matrix.of fun i j ↦ if h : i = j then QuotOE.ofQuotO U e (d i)
          else if hlt : i < j then u ⟨(i, j), hlt⟩
          else star (u ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩),
        Matrix.IsHermitian.ext fun i j ↦ by
          by_cases h : j = i
          · subst h; simp only [Matrix.of_apply, ↓reduceDIte]
            exact (QuotOE.star_eq_self_iff U e _).mpr ⟨d j, rfl⟩
          · by_cases hlt : j < i
            · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h, not_lt.mpr (le_of_lt hlt)]
            · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt, Ne.symm h,
                lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h), star_star]⟩
      left_inv := fun R ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        by_cases h : i = j
        · subst h; simp only [Matrix.of_apply, ↓reduceDIte]
          exact ((QuotOE.star_eq_self_iff U e (R.1 i i)).mp (R.2.apply i i)).choose_spec
        · by_cases hlt : i < j
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]
          · simp only [Matrix.of_apply, h, ↓reduceDIte, hlt]; exact R.2.apply i j)
      right_inv := fun ⟨d, u⟩ ↦ Prod.ext
        (funext fun i ↦ QuotOE.ofQuotO_injective U e (by
          simpa using ((QuotOE.star_eq_self_iff U e (QuotOE.ofQuotO U e (d i))).mp
            ((QuotOE.star_eq_self_iff U e _).mpr ⟨d i, rfl⟩)).choose_spec))
        (funext fun ⟨⟨i, j⟩, hlt⟩ ↦ by simp [ne_of_lt hlt, hlt]) }
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    QuotO.card, QuotOE.card, Nat.card_fin, ← pow_mul, ← pow_mul, ← pow_add]
  have hup : 2 * Nat.card Upper = n * (n - 1) := by
    rw [Nat.card_eq_fintype_card]
    have h2 : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } = n * n - n := by
      have hsplit : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } +
          Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = Fintype.card (Fin n × Fin n) := by
        simpa [Fintype.card_subtype_compl] using
          Nat.sub_add_cancel (Fintype.card_subtype_le (fun p : Fin n × Fin n ↦ p.1 = p.2))
      have hdiag : Fintype.card { p : Fin n × Fin n // p.1 = p.2 } = n := by
        rw [Fintype.card_congr (Equiv.mk (fun p ↦ p.1.1) (fun i ↦ ⟨(i, i), rfl⟩)
          (fun ⟨⟨_, _⟩, h⟩ ↦ by cases h; rfl) (fun _ ↦ rfl)), Fintype.card_fin]
      rw [hdiag, Fintype.card_prod, Fintype.card_fin] at hsplit; omega
    have hne : Fintype.card { p : Fin n × Fin n // p.1 ≠ p.2 } = 2 * Fintype.card Upper := by
      let e2 : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Upper ⊕ Upper :=
        ⟨fun ⟨⟨i, j⟩, h⟩ ↦ if hlt : i < j then Sum.inl ⟨(i, j), hlt⟩
            else Sum.inr ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩,
         fun s ↦ match s with
            | Sum.inl ⟨p, hp⟩ => ⟨p, ne_of_lt hp⟩
            | Sum.inr ⟨p, hp⟩ => ⟨(p.2, p.1), (ne_of_lt hp).symm⟩,
         fun ⟨⟨i, j⟩, h⟩ ↦ by by_cases hlt : i < j <;> simp [hlt],
         fun s ↦ by rcases s with ⟨⟨i, j⟩, hp⟩ | ⟨⟨i, j⟩, hp⟩
                    · simp [hp]
                    · simp [not_lt.mpr (le_of_lt hp)]⟩
      rw [Fintype.card_congr e2, Fintype.card_sum, two_mul]
    rw [← hne, h2, Nat.mul_sub_one]
  congr 1
  have h1 : e * n + 2 * e * Nat.card Upper = e * (n + 2 * Nat.card Upper) := by ring
  rw [h1, hup, mul_comm]; congr 1
  cases n with | zero => simp | succ m => simp [sq]; ring

/-- A matrix `Y` over `QuotOE U e` is primitive if (for `e ≥ 1`) its reduction modulo `ϖ` admits
a left inverse over `QuotOE U 1`. -/
def IsPrimitiveMat (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (Y : Matrix (Fin k) (Fin n) (QuotOE U e)) : Prop :=
  ∀ he : 1 ≤ e, ∃ L : Matrix (Fin n) (Fin k) (QuotOE U 1),
    L * Y.map (QuotOE.projLe U he) = 1

theorem isPrimitiveMat_iff (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ}
    (Y : Matrix (Fin k) (Fin n) (QuotOE U e)) :
    IsPrimitiveMat U Y ↔ ∀ he : 1 ≤ e, ∃ L : Matrix (Fin n) (Fin k) (QuotOE U 1),
      L * Y.map (QuotOE.projLe U he) = 1 := Iff.rfl

@[simp] theorem isPrimitiveMat_zero (U : UnramifiedQuadEtale O F O_E E) {k n : ℕ}
    (Y : Matrix (Fin k) (Fin n) (QuotOE U 0)) : IsPrimitiveMat U Y :=
  fun h ↦ absurd h (by omega)

theorem isPrimitiveMat_one_iff (U : UnramifiedQuadEtale O F O_E E) {k n : ℕ}
    (Y : Matrix (Fin k) (Fin n) (QuotOE U 1)) :
    IsPrimitiveMat U Y ↔ ∃ L : Matrix (Fin n) (Fin k) (QuotOE U 1), L * Y = 1 := by
  have hY : Y.map (QuotOE.projLe U le_rfl) = Y :=
    Matrix.ext fun i j ↦ QuotOE.projLe_refl U (Y i j)
  constructor
  · intro h; rcases h le_rfl with ⟨L, hL⟩; exact ⟨L, by rwa [hY] at hL⟩
  · rintro ⟨L, hL⟩ _; exact ⟨L, by rwa [hY]⟩

theorem isPrimitiveMat_succ_iff (U : UnramifiedQuadEtale O F O_E E) {e k n : ℕ} (he : 1 ≤ e)
    (Y : Matrix (Fin k) (Fin n) (QuotOE U (e + 1))) :
    IsPrimitiveMat U Y ↔ IsPrimitiveMat U (Y.map (QuotOE.projLe U (Nat.le_succ e))) := by
  have hcomp : (Y.map (QuotOE.projLe U (Nat.le_succ e))).map (QuotOE.projLe U he) =
      Y.map (QuotOE.projLe U (Nat.le_trans he (Nat.le_succ e))) := by
    ext i j; exact QuotOE.projLe_comp U he (Nat.le_succ e) (Y i j)
  constructor
  · intro h _; rcases h (Nat.le_trans he (Nat.le_succ e)) with ⟨L, hL⟩
    exact ⟨L, by rwa [hcomp]⟩
  · intro h _; rcases h he with ⟨L, hL⟩
    exact ⟨L, by rwa [← hcomp]⟩

/-- Number of primitive representations of `B` mod `ϖ^e` by the standard Hermitian form of
rank `k`. -/
noncomputable def primRepCount (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : ℕ :=
  Nat.card { Y : Matrix (Fin k) (Fin n) (QuotOE U e) //
    IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U e) }

/-- Normalized local primitive representation density of `B` mod `ϖ^e`. -/
noncomputable def primRepDensity (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) : ℂ :=
  ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
    (primRepCount U e k B : ℂ)

theorem primRepCount_def (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) :
    primRepCount U e k B =
      Nat.card { Y : Matrix (Fin k) (Fin n) (QuotOE U e) //
        IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U e) } := by
  rfl

theorem primRepDensity_def (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (B : Matrix (Fin n) (Fin n) O_E) :
    primRepDensity U e k B =
      ((U.resCard : ℂ) ^ (n ^ 2 * e) / (U.resCard : ℂ) ^ (2 * n * k * e)) *
        (primRepCount U e k B : ℂ) := by
  rfl

theorem primRepCount_congr_mod (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) O_E}
    (h : B₁.map (QuotOE.mk U e) = B₂.map (QuotOE.mk U e)) :
    primRepCount U e k B₁ = primRepCount U e k B₂ := by
  simp only [primRepCount, h]

theorem primRepDensity_congr_mod_varpi (U : UnramifiedQuadEtale O F O_E E) (k : ℕ) {n : ℕ}
    {B₁ B₂ : Matrix (Fin n) (Fin n) O_E}
    (h : B₁.map (QuotOE.mk U 1) = B₂.map (QuotOE.mk U 1)) :
    primRepDensity U 1 k B₁ = primRepDensity U 1 k B₂ := by
  simp only [primRepDensity, primRepCount_congr_mod U 1 k h]

theorem primRepCount_conj_gl (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (g : GL (Fin n) O_E) (B : Matrix (Fin n) (Fin n) O_E) :
    primRepCount U e k (g.valᴴ * B * g.val) = primRepCount U e k B := by
  let gQ := Matrix.GeneralLinearGroup.map (QuotOE.mk U e) g
  let g1 := Matrix.GeneralLinearGroup.map (QuotOE.mk U 1) g
  have hconj : ∀ Y : Matrix (Fin k) (Fin n) (QuotOE U e),
      (Y * gQ.val)ᴴ * (Y * gQ.val) = gQ.valᴴ * (Yᴴ * Y) * gQ.val := fun Y ↦ by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, ← Matrix.mul_assoc]
  have hB : (g.valᴴ * B * g.val).map (QuotOE.mk U e) =
      gQ.valᴴ * B.map (QuotOE.mk U e) * gQ.val := by
    rw [Matrix.map_mul, Matrix.map_mul]; rfl
  have hprim : ∀ Y : Matrix (Fin k) (Fin n) (QuotOE U e),
      IsPrimitiveMat U Y → IsPrimitiveMat U (Y * gQ.val) := fun Y hY he ↦ by
    rcases hY he with ⟨L, hL⟩
    refine ⟨g1.inv * L, ?_⟩
    have hgmap : gQ.val.map (QuotOE.projLe U he) = g1.val := by
      ext i j; exact QuotOE.projLe_mk U he (g.val i j)
    rw [Matrix.map_mul, hgmap, ← Matrix.mul_assoc, Matrix.mul_assoc g1.inv, hL,
      Matrix.mul_one, g1.inv_val]
  have hprim_inv : ∀ Y : Matrix (Fin k) (Fin n) (QuotOE U e),
      IsPrimitiveMat U Y → IsPrimitiveMat U (Y * gQ.inv) := fun Y hY he ↦ by
    rcases hY he with ⟨L, hL⟩
    refine ⟨g1.val * L, ?_⟩
    have hgmap : gQ.inv.map (QuotOE.projLe U he) = g1.inv := by
      ext i j; exact QuotOE.projLe_mk U he (g.inv i j)
    rw [Matrix.map_mul, hgmap, ← Matrix.mul_assoc, Matrix.mul_assoc g1.val, hL,
      Matrix.mul_one, g1.val_inv]
  refine Nat.card_congr
    { toFun := fun ⟨Y, hYp, hYe⟩ ↦ ⟨Y * gQ.inv, hprim_inv Y hYp, by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ, hYe, hB]
        have hgH : gQ.invᴴ * gQ.valᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, gQ.val_inv, Matrix.conjTranspose_one]
        calc gQ.invᴴ * (gQ.valᴴ * B.map (QuotOE.mk U e) * gQ.val * gQ.inv)
            = (gQ.invᴴ * gQ.valᴴ) * B.map (QuotOE.mk U e) * (gQ.val * gQ.inv) := by
              simp only [Matrix.mul_assoc]
          _ = B.map (QuotOE.mk U e) := by rw [hgH, gQ.val_inv, Matrix.one_mul, Matrix.mul_one]⟩
      invFun := fun ⟨Y, hYp, hYe⟩ ↦ ⟨Y * gQ.val, hprim Y hYp, by rw [hconj, hYe, hB]⟩
      left_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mul_assoc, gQ.inv_val, Matrix.mul_one])
      right_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mul_assoc, gQ.val_inv, Matrix.mul_one]) }

theorem primRepDensity_conj_gl (U : UnramifiedQuadEtale O F O_E E) (e k : ℕ) {n : ℕ}
    (g : GL (Fin n) O_E) (B : Matrix (Fin n) (Fin n) O_E) :
    primRepDensity U e k (g.valᴴ * B * g.val) = primRepDensity U e k B := by
  simp only [primRepDensity, primRepCount_conj_gl]

/-- **Smooth Hensel lifting for primitive Hermitian representations**: for every `e ≥ 1` and
integral Hermitian matrix `B` (in all residue characteristics, including `2`, both split and
inert), every primitive solution modulo `ϖ^e` lifts to `q^{2nk - n^2}` primitive solutions modulo
`ϖ^{e+1}`. -/
theorem primRepCount_lift_succ (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (k : ℕ) {n : ℕ} {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    primRepCount U (e + 1) k B * U.resCard ^ (n ^ 2) =
      primRepCount U e k B * U.resCard ^ (2 * n * k) := by
  classical
  let projS := QuotOE.projLe U (Nat.le_succ e)
  let S_e := { Y : Matrix (Fin k) (Fin n) (QuotOE U e) //
    IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U e) }
  let S_succ := { Y : Matrix (Fin k) (Fin n) (QuotOE U (e + 1)) //
    IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U (e + 1)) }
  let π : S_succ → S_e := fun ⟨Y, hYp, hYe⟩ ↦
    ⟨Y.map projS, (isPrimitiveMat_succ_iff U he Y).1 hYp, by
      have hH : (Y.map projS)ᴴ = Yᴴ.map projS := by
        ext i j; exact (QuotOE.projLe_star U (Nat.le_succ e) (Y j i)).symm
      rw [hH, ← Matrix.map_mul, hYe]
      ext i j; exact QuotOE.projLe_mk U (Nat.le_succ e) (B i j)⟩
  have hfiber : ∀ Y₀ : S_e,
      Nat.card { Y : S_succ // π Y = Y₀ } * U.resCard ^ (n ^ 2) = U.resCard ^ (2 * n * k) := by
    intro Y₀
    choose lift_entry hlift_entry using
      fun i j ↦ QuotOE.projLe_surjective U (Nat.le_succ e) (Y₀.1 i j)
    let Y₁ : Matrix (Fin k) (Fin n) (QuotOE U (e + 1)) := Matrix.of lift_entry
    have hY₁_proj : Y₁.map projS = Y₀.1 := Matrix.ext hlift_entry
    let Ybar : Matrix (Fin k) (Fin n) (QuotOE U 1) := Y₀.1.map (QuotOE.projLe U he)
    have hY₁_bar : ∀ i j,
        QuotOE.projLe U (Nat.le_trans he (Nat.le_succ e)) (Y₁ i j) = Ybar i j := fun i j ↦ by
      rw [← QuotOE.projLe_comp U he (Nat.le_succ e)]
      change QuotOE.projLe U he (projS (lift_entry i j)) = QuotOE.projLe U he (Y₀.1 i j)
      rw [hlift_entry i j]
    let R : Matrix (Fin n) (Fin n) (QuotOE U (e + 1)) := B.map (QuotOE.mk U (e + 1)) - Y₁ᴴ * Y₁
    have hR_proj : R.map projS = 0 := by
      have hH : (Y₁.map projS)ᴴ = Y₁ᴴ.map projS := by
        ext a b; exact (QuotOE.projLe_star U (Nat.le_succ e) (Y₁ b a)).symm
      have hmul : (Y₁ᴴ * Y₁).map projS = Y₀.1ᴴ * Y₀.1 := by
        rw [Matrix.map_mul, ← hH, hY₁_proj]
      have hBproj : (B.map (QuotOE.mk U (e + 1))).map projS = B.map (QuotOE.mk U e) :=
        Matrix.ext fun a b ↦ QuotOE.projLe_mk U (Nat.le_succ e) (B a b)
      rw [Matrix.map_sub _ (map_sub projS), hBproj, hmul, Y₀.2.2, sub_self]
    choose R₀ hR₀ using fun i j ↦
      (projLe_eq_zero_iff_mem_range_embedPow U e (R i j)).1
        (by simpa using congrFun (congrFun hR_proj i) j)
    have hR_herm : R.IsHermitian := by
      have hBh : (B.map (QuotOE.mk U (e + 1))).IsHermitian := Matrix.IsHermitian.ext fun i j ↦ by
        simp only [Matrix.map_apply, QuotOE.mk_star, hB.apply i j]
      exact hBh.sub (Matrix.isHermitian_conjTranspose_mul_self Y₁)
    have hR₀_herm : (Matrix.of R₀).IsHermitian := Matrix.IsHermitian.ext fun i j ↦
      embedPow_injective U e (by
        simp only [Matrix.of_apply]
        rw [← embedPow_star, hR₀ j i, hR₀ i j]; exact hR_herm.apply i j)
    let D : Matrix (Fin k) (Fin n) (QuotOE U 1) →+ hermSubgroup U 1 n :=
      { toFun := fun Z ↦ ⟨Ybarᴴ * Z + Zᴴ * Ybar, Matrix.IsHermitian.ext fun i j ↦ by
          simp only [Matrix.add_apply, star_add, Matrix.mul_apply, Matrix.conjTranspose_apply,
            star_sum, star_mul', star_star, add_comm, mul_comm]⟩
        map_zero' := Subtype.ext (by simp)
        map_add' := fun Z₁ Z₂ ↦ Subtype.ext (by
          change Ybarᴴ * (Z₁ + Z₂) + (Z₁ + Z₂)ᴴ * Ybar =
            (Ybarᴴ * Z₁ + Z₁ᴴ * Ybar) + (Ybarᴴ * Z₂ + Z₂ᴴ * Ybar)
          rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]; abel) }
    have hD_surj : Function.Surjective D := by
      rcases Y₀.2.1 he with ⟨L, hL⟩
      rcases U.exists_quadTraceInt_eq_one with ⟨τ, hτ⟩
      let t : QuotOE U 1 := QuotOE.mk U 1 τ
      have ht : t + star t = 1 := by
        change QuotOE.mk U 1 τ + QuotOE.mk U 1 (star τ) = QuotOE.mk U 1 1
        rw [← map_add, ← U.algebraMap_O_OE_quadTraceInt, hτ, map_one]
      have hYL : Ybarᴴ * Lᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hL, Matrix.conjTranspose_one]
      intro H
      have hHh : H.1.IsHermitian := H.2
      refine ⟨t • (Lᴴ * H.1), Subtype.ext ?_⟩
      change Ybarᴴ * (t • (Lᴴ * H.1)) + (t • (Lᴴ * H.1))ᴴ * Ybar = H.1
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hYL, Matrix.one_mul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hHh.eq, Matrix.smul_mul, Matrix.mul_assoc, hL, Matrix.mul_one, ← add_smul, ht, one_smul]
    have hZ_eq : ∀ Z : Matrix (Fin k) (Fin n) (QuotOE U 1),
        (Y₁ + Z.map (embedPow U e))ᴴ * (Y₁ + Z.map (embedPow U e)) =
          Y₁ᴴ * Y₁ + (D Z).1.map (embedPow U e) := fun Z ↦ by
      have hZ_H : (Z.map (embedPow U e))ᴴ = Zᴴ.map (embedPow U e) := by
        ext i j; exact embedPow_star U e (Z j i)
      have hZZ : (Z.map (embedPow U e))ᴴ * Z.map (embedPow U e) = 0 := by
        ext i j; simp only [hZ_H, Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun l _ ↦ embedPow_mul_embedPow U he _ _
      have hYZ : Y₁ᴴ * Z.map (embedPow U e) = (Ybarᴴ * Z).map (embedPow U e) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_embedPow U he, QuotOE.projLe_star, hY₁_bar l i]
      have hZY : (Z.map (embedPow U e))ᴴ * Y₁ = (Zᴴ * Ybar).map (embedPow U e) := by
        ext i j
        simp only [hZ_H, Matrix.mul_apply, Matrix.map_apply, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [embedPow_mul U he, hY₁_bar l j]
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hZZ, add_zero,
        hYZ, hZY, add_assoc]
      congr 1
      ext i j; exact (map_add (embedPow U e) _ _).symm
    let eFib : { Y : S_succ // π Y = Y₀ } ≃ { Z : Matrix (Fin k) (Fin n) (QuotOE U 1) //
        D Z = ⟨Matrix.of R₀, hR₀_herm⟩ } :=
      { toFun := fun ⟨⟨Y, _, hYe⟩, hπ⟩ ↦
          let hdiff : (Y - Y₁).map projS = 0 := by
            rw [Matrix.map_sub _ (map_sub projS), hY₁_proj,
              show Y.map projS = Y₀.1 from congrArg Subtype.val hπ, sub_self]
          let Z : Matrix (Fin k) (Fin n) (QuotOE U 1) := Matrix.of fun i j ↦
            ((projLe_eq_zero_iff_mem_range_embedPow U e ((Y - Y₁) i j)).1
              (by simpa using congrFun (congrFun hdiff i) j)).choose
          have hZ_spec : Y = Y₁ + Z.map (embedPow U e) := by
            ext i j
            have hspec := ((projLe_eq_zero_iff_mem_range_embedPow U e ((Y - Y₁) i j)).1
              (by simpa using congrFun (congrFun hdiff i) j)).choose_spec
            change Y i j = Y₁ i j + embedPow U e (Z i j)
            rw [show embedPow U e (Z i j) = (Y - Y₁) i j from hspec]; simp
          ⟨Z, Subtype.ext (Matrix.ext fun i j ↦ embedPow_injective U e (by
            have h1 := hZ_eq Z
            rw [← hZ_spec, hYe] at h1
            have h2 : (D Z).1.map (embedPow U e) = R := eq_sub_of_add_eq' h1.symm
            have hij := congrFun (congrFun h2 i) j
            simpa [Matrix.map_apply, Matrix.of_apply, hR₀ i j] using hij))⟩
        invFun := fun ⟨Z, hDZ⟩ ↦
          let Y := Y₁ + Z.map (embedPow U e)
          have hYproj : Y.map projS = Y₀.1 := by
            ext i j
            simp only [Y, projS, Matrix.map_apply, Matrix.add_apply, map_add, projLe_embedPow,
              add_zero]
            exact hlift_entry i j
          ⟨⟨Y, (isPrimitiveMat_succ_iff U he Y).2 (hYproj.symm ▸ Y₀.2.1), by
            rw [hZ_eq Z, hDZ]
            ext i j
            simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, hR₀ i j, R,
              Matrix.sub_apply]
            abel⟩, Subtype.ext hYproj⟩
        left_inv := fun ⟨⟨Y, _, _⟩, hπ⟩ ↦ Subtype.ext (Subtype.ext (by
          ext i j
          have hdiff : (Y - Y₁).map projS = 0 := by
            rw [Matrix.map_sub _ (map_sub projS), hY₁_proj,
              show Y.map projS = Y₀.1 from congrArg Subtype.val hπ, sub_self]
          have hspec := ((projLe_eq_zero_iff_mem_range_embedPow U e ((Y - Y₁) i j)).1
            (by simpa using congrFun (congrFun hdiff i) j)).choose_spec
          dsimp only; simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply]
          rw [hspec]; simp))
        right_inv := fun ⟨Z, _⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ embedPow_injective U e (by
          have hdiff : ((Y₁ + Z.map (embedPow U e)) - Y₁).map projS = 0 := by
            rw [add_sub_cancel_left]; ext a b; exact projLe_embedPow U e (Z a b)
          have hspec := ((projLe_eq_zero_iff_mem_range_embedPow U e
            (((Y₁ + Z.map (embedPow U e)) - Y₁) i j)).1
            (by simpa using congrFun (congrFun hdiff i) j)).choose_spec
          dsimp only; simp only [Matrix.of_apply]
          rw [hspec]; simp)) }
    rw [Nat.card_congr eFib]
    rcases hD_surj ⟨Matrix.of R₀, hR₀_herm⟩ with ⟨Z₀, hZ₀⟩
    let eKer : { Z : Matrix (Fin k) (Fin n) (QuotOE U 1) // D Z = ⟨Matrix.of R₀, hR₀_herm⟩ } ≃
        D.ker :=
      { toFun := fun ⟨Z, hZ⟩ ↦ ⟨Z - Z₀, by simp [AddMonoidHom.mem_ker, hZ, hZ₀]⟩
        invFun := fun ⟨K, hK⟩ ↦ ⟨K + Z₀, by simp [AddMonoidHom.mem_ker.mp hK, hZ₀]⟩
        left_inv := fun ⟨Z, _⟩ ↦ Subtype.ext (sub_add_cancel Z Z₀)
        right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (add_sub_cancel_right K Z₀) }
    rw [Nat.card_congr eKer]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective D hD_surj).toEquiv,
      card_hermSubgroup U 1 n, mul_one, mul_comm] at hlag
    rw [← hlag]
    change Nat.card (Fin k → Fin n → QuotOE U 1) = U.resCard ^ (2 * n * k)
    rw [Nat.card_fun, Nat.card_fun, QuotOE.card, mul_one, Nat.card_fin, Nat.card_fin,
      ← pow_mul, ← pow_mul]
    congr 1; ring
  let _ : Fintype S_e := Fintype.ofFinite S_e
  let _ : Fintype S_succ := Fintype.ofFinite S_succ
  have hsum : Nat.card S_succ * U.resCard ^ (n ^ 2) =
      Nat.card S_e * U.resCard ^ (2 * n * k) := by
    let eSig : S_succ ≃ Σ Y₀ : S_e, { Y : S_succ // π Y = Y₀ } :=
      { toFun := fun Y ↦ ⟨π Y, ⟨Y, rfl⟩⟩
        invFun := fun ⟨_, ⟨Y, _⟩⟩ ↦ Y
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by cases h; rfl }
    rw [Nat.card_congr eSig, Nat.card_eq_fintype_card, Fintype.card_sigma,
      Finset.sum_mul]
    have hterm : ∀ Y₀ : S_e,
        Fintype.card { Y : S_succ // π Y = Y₀ } * U.resCard ^ (n ^ 2) =
          U.resCard ^ (2 * n * k) := fun Y₀ ↦ by
      rw [← Nat.card_eq_fintype_card]; exact hfiber Y₀
    simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact hsum

/-- Local primitive representation density is invariant under lifting from `ϖ^e` to `ϖ^{e+1}` for
all `e ≥ 1`. -/
theorem primRepDensity_lift_succ (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (k : ℕ) {n : ℕ} {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    primRepDensity U (e + 1) k B = primRepDensity U e k B := by
  have hq : (U.resCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  have hlift : (primRepCount U (e + 1) k B : ℂ) * (U.resCard : ℂ) ^ (n ^ 2) =
      (primRepCount U e k B : ℂ) * (U.resCard : ℂ) ^ (2 * n * k) := by
    exact_mod_cast primRepCount_lift_succ U he k hB
  simp only [primRepDensity]
  have hp1 : n ^ 2 * (e + 1) = n ^ 2 * e + n ^ 2 := by ring
  have hp2 : 2 * n * k * (e + 1) = 2 * n * k * e + 2 * n * k := by ring
  rw [hp1, hp2, pow_add, pow_add]
  have h1 : (U.resCard : ℂ) ^ (2 * n * k * e) ≠ 0 := pow_ne_zero _ hq
  have h2 : (U.resCard : ℂ) ^ (2 * n * k) ≠ 0 := pow_ne_zero _ hq
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h1 h2) h1]
  linear_combination (U.resCard : ℂ) ^ (n ^ 2 * e) * (U.resCard : ℂ) ^ (2 * n * k * e) * hlift

/-- Local primitive representation density at every level `e ≥ 1` equals the residue-field density
at `e = 1`. -/
theorem primRepDensity_eq_one (U : UnramifiedQuadEtale O F O_E E) {e : ℕ} (he : 1 ≤ e)
    (k : ℕ) {n : ℕ} {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) :
    primRepDensity U e k B = primRepDensity U 1 k B := by
  induction e with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      rw [primRepDensity_lift_succ U (Nat.succ_le_succ (Nat.zero_le m')) k hB,
        ih (Nat.succ_le_succ (Nat.zero_le m'))]

end PrimLift

/-! ### Section 2: Exact Residue-Field Primitive Frame Counting (Split Case) -/

section SplitFrameCount

theorem exists_leftInv_iff_linearIndependent_cols {K : Type*} [Field K] {k n : ℕ}
    (Y : Matrix (Fin k) (Fin n) K) :
    (∃ L : Matrix (Fin n) (Fin k) K, L * Y = 1) ↔
      LinearIndependent K (fun j : Fin n ↦ fun i : Fin k ↦ Y i j) := by
  have hker : LinearIndependent K (fun j : Fin n ↦ fun i : Fin k ↦ Y i j) ↔
      Function.Injective Y.mulVecLin := by
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    constructor
    · intro h v hv; funext j; apply h v
      funext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
    · intro h v hv j
      have h0 : Y.mulVecLin v = 0 := by
        funext i; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hv i
      exact congrFun (h v h0) j
  rw [hker]
  constructor
  · rintro ⟨L, hL⟩ u v huv
    have := congrArg L.mulVecLin huv
    simpa [← Matrix.mulVecLin_mul, hL] using this
  · intro hinj
    rcases (Matrix.toLin' Y).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj) with
      ⟨g, hg⟩
    refine ⟨LinearMap.toMatrix' g, Matrix.toLin'.injective ?_⟩
    simpa [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix'] using hg

private theorem card_linearIndependent_fin (K : Type*) [Field K] [Finite K] {k m : ℕ}
    (hmk : m ≤ k) :
    Nat.card { f : Fin m → (Fin k → K) // LinearIndependent K f } =
      ∏ j ∈ Finset.range m, (Nat.card K ^ k - Nat.card K ^ j) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  induction m with
  | zero =>
    have : Unique { f : Fin 0 → (Fin k → K) // LinearIndependent K f } :=
      ⟨⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩,
       fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
    simp
  | succ m ih =>
    let T_m := { f : Fin m → (Fin k → K) // LinearIndependent K f }
    let T_succ := { f : Fin (m + 1) → (Fin k → K) // LinearIndependent K f }
    let eSplit : T_succ ≃ Σ f : T_m,
        { v : Fin k → K // v ∉ Submodule.span K (Set.range f.1) } :=
      { toFun := fun ⟨f, hf⟩ ↦
          ⟨⟨f ∘ Fin.castSucc, hf.comp Fin.castSucc (Fin.castSucc_injective m)⟩,
           ⟨f (Fin.last m), fun hmem ↦ by
              have hfin : f (Fin.last m) ∈ Submodule.span K (f '' {i | i ≠ Fin.last m}) := by
                refine Submodule.span_mono ?_ hmem
                rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, Fin.castSucc_ne_last j, rfl⟩
              exact hf.notMem_span_image (by simp) hfin⟩⟩
        invFun := fun ⟨⟨f, hf⟩, ⟨v, hv⟩⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ Fin k → K) f v, by
            rw [Fintype.linearIndependent_iff]
            intro g hsum i
            rw [Fin.sum_univ_castSucc] at hsum
            simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
            have hglast : g (Fin.last m) = 0 := by
              by_contra hg0
              have hvmem : v ∈ Submodule.span K (Set.range f) := by
                have h1 : g (Fin.last m) • v = -(∑ j : Fin m, g j.castSucc • f j) :=
                  eq_neg_of_add_eq_zero_right hsum
                have hv_eq : v = (g (Fin.last m))⁻¹ • -(∑ j : Fin m, g j.castSucc • f j) := by
                  rw [← h1, inv_smul_smul₀ hg0]
                rw [hv_eq]
                exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦
                  Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)))
              exact hv hvmem
            rw [hglast, zero_smul, add_zero] at hsum
            cases i using Fin.lastCases with
            | last => exact hglast
            | cast i' => exact Fintype.linearIndependent_iff.mp hf (fun j ↦ g j.castSucc) hsum i'⟩
        left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (by
          funext j; cases j using Fin.lastCases <;> simp)
        right_inv := fun ⟨⟨f, _⟩, ⟨v, _⟩⟩ ↦ Sigma.ext (Subtype.ext (by funext j; simp))
          (by
            have h1 : (Fin.snoc (α := fun _ ↦ Fin k → K) f v ∘ Fin.castSucc) = f := by
              funext j; simp
            exact (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [h1])).2 (by simp)) }
    let _ : Fintype T_m := Fintype.ofFinite T_m
    rw [Nat.card_congr eSplit, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ f : T_m,
        Fintype.card { v : Fin k → K // v ∉ Submodule.span K (Set.range f.1) } =
          Nat.card K ^ k - Nat.card K ^ m := fun f ↦ by
      let S := Submodule.span K (Set.range f.1)
      have hS : Fintype.card S = Nat.card K ^ m := by
        rw [← Nat.card_eq_fintype_card, Nat.card_congr (Module.Basis.span f.2).repr.toEquiv,
          Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_fin]
      have htot : Fintype.card (Fin k → K) = Nat.card K ^ k := by
        rw [← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin]
      have hcompl := Fintype.card_subtype_compl (fun v : Fin k → K ↦ v ∈ S)
      have hsub : Fintype.card { v : Fin k → K // v ∈ S } = Fintype.card S := rfl
      rw [hcompl, hsub, hS, htot]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card, Finset.prod_range_succ]
    rw [ih (Nat.le_of_succ_le hmk)]

/-- Over a finite field `K`, the number of `k × n` matrices (`n ≤ k`) admitting a left inverse
is `∏_{j=0}^{n-1} (|K|^k - |K|^j)`. -/
theorem card_leftInv_mat_field (K : Type*) [Field K] [Finite K] {k n : ℕ} (hnk : n ≤ k) :
    Nat.card { Y : Matrix (Fin k) (Fin n) K // ∃ L : Matrix (Fin n) (Fin k) K, L * Y = 1 } =
      ∏ j ∈ Finset.range n, (Nat.card K ^ k - Nat.card K ^ j) := by
  let eMat : { Y : Matrix (Fin k) (Fin n) K // ∃ L : Matrix (Fin n) (Fin k) K, L * Y = 1 } ≃
      { f : Fin n → (Fin k → K) // LinearIndependent K f } :=
    { toFun := fun ⟨Y, hY⟩ ↦ ⟨fun j i ↦ Y i j, (exists_leftInv_iff_linearIndependent_cols Y).1 hY⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨Matrix.of fun i j ↦ f j i,
        (exists_leftInv_iff_linearIndependent_cols (Matrix.of fun i j ↦ f j i)).2 hf⟩
      left_inv := fun ⟨Y, _⟩ ↦ Subtype.ext (Matrix.ext fun _ _ ↦ rfl)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl) }
  rw [Nat.card_congr eMat, card_linearIndependent_fin K hnk]

/-- Over a finite field `K`, for any left-invertible `Y₁ : Matrix (Fin k) (Fin n) K` (`n ≤ k`)
and any `H : Matrix (Fin n) (Fin n) K`, the fiber `{ Y₂ // Y₂ᵀ * Y₁ = H }` has cardinality
`|K| ^ (n * (k - n))`. -/
theorem split_fullRank_fiber_count (K : Type*) [Field K] [Finite K] {k n : ℕ} (hnk : n ≤ k)
    {Y₁ : Matrix (Fin k) (Fin n) K} (hY₁ : ∃ L : Matrix (Fin n) (Fin k) K, L * Y₁ = 1)
    (H : Matrix (Fin n) (Fin n) K) :
    Nat.card { Y₂ : Matrix (Fin k) (Fin n) K // Y₂ᵀ * Y₁ = H } =
      Nat.card K ^ (n * (k - n)) := by
  let φ : Matrix (Fin k) (Fin n) K →+ Matrix (Fin n) (Fin n) K :=
    { toFun := fun Y₂ ↦ Y₂ᵀ * Y₁
      map_zero' := by simp
      map_add' := fun A B ↦ by rw [Matrix.transpose_add, Matrix.add_mul] }
  rcases hY₁ with ⟨L, hL⟩
  have hsurj : Function.Surjective φ := fun M ↦
    ⟨Lᵀ * Mᵀ, by
      change (Lᵀ * Mᵀ)ᵀ * Y₁ = M
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.mul_assoc, hL, Matrix.mul_one]⟩
  rcases hsurj H with ⟨Y₀, hY₀⟩
  let eFib : { Y₂ : Matrix (Fin k) (Fin n) K // Y₂ᵀ * Y₁ = H } ≃ φ.ker :=
    { toFun := fun ⟨Y₂, hY₂⟩ ↦ ⟨Y₂ - Y₀, by
        rw [AddMonoidHom.mem_ker, map_sub]; change Y₂ᵀ * Y₁ - φ Y₀ = 0; rw [hY₂, hY₀, sub_self]⟩
      invFun := fun ⟨Z, hZ⟩ ↦ ⟨Z + Y₀, by
        change φ (Z + Y₀) = H; rw [map_add, AddMonoidHom.mem_ker.mp hZ, zero_add, hY₀]⟩
      left_inv := fun ⟨Y₂, _⟩ ↦ Subtype.ext (sub_add_cancel Y₂ Y₀)
      right_inv := fun ⟨Z, _⟩ ↦ Subtype.ext (add_sub_cancel_right Z Y₀) }
  rw [Nat.card_congr eFib]
  have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv] at hlag
  have hdom : Nat.card (Matrix (Fin k) (Fin n) K) = Nat.card K ^ (n * k) := by
    change Nat.card (Fin k → Fin n → K) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
  have hcod : Nat.card (Matrix (Fin n) (Fin n) K) = Nat.card K ^ (n * n) := by
    change Nat.card (Fin n → Fin n → K) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
  rw [hdom, hcod] at hlag
  have hexp : n * k = n * n + n * (k - n) := by
    rw [← mul_add, Nat.add_sub_of_le hnk]
  rw [hexp, pow_add] at hlag
  have hpos : 0 < Nat.card K ^ (n * n) := pow_pos Nat.card_pos _
  exact Nat.eq_of_mul_eq_mul_left hpos hlag.symm

private theorem split_fullRank_diag_fiber_count (K : Type*) [Field K] [Finite K]
    {r n k : ℕ} (hrn : r ≤ n) (hnk : n ≤ k)
    {Y₁ : Matrix (Fin k) (Fin n) K} (hY₁ : ∃ L : Matrix (Fin n) (Fin k) K, L * Y₁ = 1) :
    Nat.card { Y₂ : Matrix (Fin k) (Fin n) K //
      (∃ L₂ : Matrix (Fin n) (Fin k) K, L₂ * Y₂ = 1) ∧
        Y₂ᵀ * Y₁ = Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : K) else 0) } =
    if 2 * n - r ≤ k then
      Nat.card K ^ (r * (k - n)) *
        ∏ j ∈ Finset.range (n - r), (Nat.card K ^ (k - n) - Nat.card K ^ j)
    else 0 := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rcases hY₁ with ⟨L₁, hL₁⟩
  let B₁ : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : K) else 0)
  let W : Submodule K (Fin k → K) := LinearMap.ker Y₁ᵀ.mulVecLin
  have hW_finrank : Module.finrank K W = k - n := by
    have hrange : LinearMap.range Y₁ᵀ.mulVecLin = ⊤ :=
      LinearMap.range_eq_top.mpr fun v ↦ ⟨L₁ᵀ.mulVec v, by
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hL₁,
          Matrix.transpose_one, Matrix.one_mulVec]⟩
    have hnull := LinearMap.finrank_range_add_finrank_ker Y₁ᵀ.mulVecLin
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hnull
    change n + Module.finrank K W = k at hnull
    omega
  let p : Fin n → (Fin k → K) := fun j ↦ if (j : ℕ) < r then L₁ j else 0
  have hp_mul : ∀ j : Fin n, Y₁ᵀ.mulVecLin (p j) = B₁ j := fun j ↦ by
    funext l
    by_cases hj : (j : ℕ) < r
    · simp only [p, hj, ↓reduceIte, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, B₁, Matrix.diagonal_apply]
      have hrow := congrFun (congrFun hL₁ j) l
      simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hrow
    · simp only [p, hj, ↓reduceIte, map_zero, Pi.zero_apply, B₁, Matrix.diagonal_apply, ite_self]
  have hcol_mem : ∀ Y₂ : Matrix (Fin k) (Fin n) K,
      Y₂ᵀ * Y₁ = B₁ ↔ ∀ j : Fin n, (fun i ↦ Y₂ i j) - p j ∈ W := fun Y₂ ↦ by
    have hmul : ∀ j l, (Y₂ᵀ * Y₁) j l = Y₁ᵀ.mulVecLin (fun i ↦ Y₂ i j) l := fun j l ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, mul_comm]
    constructor
    · intro h j
      rw [LinearMap.mem_ker, map_sub, hp_mul j, sub_eq_zero]
      funext l; rw [← hmul j l, h]
    · intro h; ext j l
      have hj : Y₁ᵀ.mulVecLin (fun i ↦ Y₂ i j) = B₁ j := by
        have h0 := LinearMap.mem_ker.mp (h j)
        rwa [map_sub, hp_mul j, sub_eq_zero] at h0
      rw [hmul j l, hj]
  let ι₁ : Fin r → Fin n := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hrn⟩
  let ι₂ : Fin (n - r) → Fin n := fun j ↦ ⟨r + j.1, by omega⟩
  have hι₂_inj : Function.Injective ι₂ := fun a b hab ↦
    Fin.ext (by have := congrArg Fin.val hab; dsimp only [ι₂] at this; omega)
  let eFin : Fin n ≃ Fin r ⊕ Fin (n - r) :=
    { toFun := fun j ↦ if h : (j : ℕ) < r then Sum.inl ⟨j.1, h⟩
        else Sum.inr ⟨j.1 - r, by omega⟩
      invFun := fun s ↦ match s with | Sum.inl j => ι₁ j | Sum.inr j => ι₂ j
      left_inv := fun j ↦ by
        by_cases h : (j : ℕ) < r
        · simp [h, ι₁]
        · simp only [h, ↓reduceDIte, ι₂]; exact Fin.ext (by dsimp only; omega)
      right_inv := fun s ↦ by
        rcases s with j | j
        · simp [ι₁, j.2]
        · have hnot : ¬ r + j.1 < r := by omega
          simp only [ι₂, hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega) }
  have hLI_iff : ∀ w : Fin n → W,
      LinearIndependent K (fun j : Fin n ↦ p j + (w j : Fin k → K)) ↔
        LinearIndependent K (fun j : Fin (n - r) ↦ w (ι₂ j)) := fun w ↦ by
    constructor
    · intro h
      have hcomp := h.comp ι₂ hι₂_inj
      have heq : ((fun j : Fin n ↦ p j + (w j : Fin k → K)) ∘ ι₂) =
          W.subtype ∘ (fun j ↦ w (ι₂ j)) := funext fun j ↦ by
        have hnot : ¬ (ι₂ j : ℕ) < r := by dsimp only [ι₂]; omega
        simp [p, hnot]
      rw [heq] at hcomp
      exact hcomp.of_comp W.subtype
    · intro hw
      rw [Fintype.linearIndependent_iff]
      intro c hsum
      have hYsum : ∑ j : Fin n, c j • B₁ j = 0 := by
        have h0 := congrArg Y₁ᵀ.mulVecLin hsum
        rw [map_zero, map_sum] at h0
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
        rw [map_smul, map_add, hp_mul j, LinearMap.mem_ker.mp (w j).2, add_zero]
      have hc_lt : ∀ i : Fin n, (i : ℕ) < r → c i = 0 := fun i hi ↦ by
        have h0 := congrFun hYsum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          B₁, Matrix.diagonal_apply] at h0
        have hterm : ∀ j : Fin n,
            c j * (if j = i then if (j : ℕ) < r then (1 : K) else 0 else 0) =
              if j = i then c i else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp [hi]
          · simp [hji]
        simpa [hterm] using h0
      have hsum₂ : ∑ j : Fin (n - r), c (ι₂ j) • w (ι₂ j) = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, Submodule.coe_sum]
        simp only [SetLike.val_smul]
        have h1 : ∑ j : Fin (n - r), c (ι₂ j) • (w (ι₂ j) : Fin k → K) =
            ∑ j : Fin n, c j • (p j + (w j : Fin k → K)) := by
          rw [← Fintype.sum_equiv eFin.symm
            (fun s ↦ c (eFin.symm s) • (p (eFin.symm s) + (w (eFin.symm s) : Fin k → K)))
            (fun j ↦ c j • (p j + (w j : Fin k → K))) (fun _ ↦ rfl), Fintype.sum_sum_type]
          have hleft : ∑ j : Fin r, c (ι₁ j) • (p (ι₁ j) + (w (ι₁ j) : Fin k → K)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by rw [hc_lt (ι₁ j) j.2, zero_smul]
          change _ = (∑ j : Fin r, c (ι₁ j) • (p (ι₁ j) + (w (ι₁ j) : Fin k → K))) +
            ∑ j : Fin (n - r), c (ι₂ j) • (p (ι₂ j) + (w (ι₂ j) : Fin k → K))
          rw [hleft, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hnot : ¬ (ι₂ j : ℕ) < r := by dsimp only [ι₂]; omega
          simp [p, hnot]
        rw [h1, hsum]
      have hc₂ := Fintype.linearIndependent_iff.mp hw (fun j ↦ c (ι₂ j)) hsum₂
      intro i
      by_cases hi : (i : ℕ) < r
      · exact hc_lt i hi
      · have heq : ι₂ ⟨i.1 - r, by omega⟩ = i := Fin.ext (by dsimp only [ι₂]; omega)
        simpa [heq] using hc₂ ⟨i.1 - r, by omega⟩
  let eFib : { Y₂ : Matrix (Fin k) (Fin n) K //
      (∃ L₂ : Matrix (Fin n) (Fin k) K, L₂ * Y₂ = 1) ∧ Y₂ᵀ * Y₁ = B₁ } ≃
      (Fin r → W) × { g : Fin (n - r) → W // LinearIndependent K g } :=
    { toFun := fun ⟨Y₂, hL₂, hEq⟩ ↦
        let w : Fin n → W := fun j ↦ ⟨(fun i ↦ Y₂ i j) - p j, (hcol_mem Y₂).1 hEq j⟩
        have hpw : (fun j : Fin n ↦ p j + (w j : Fin k → K)) = fun j i ↦ Y₂ i j :=
          funext fun j ↦ add_sub_cancel _ _
        (fun j ↦ w (ι₁ j),
         ⟨fun j ↦ w (ι₂ j),
          (hLI_iff w).1 (hpw.symm ▸ (exists_leftInv_iff_linearIndependent_cols Y₂).1 hL₂)⟩)
      invFun := fun ⟨u, ⟨v, hv⟩⟩ ↦
        let w : Fin n → W := fun j ↦
          match eFin j with | Sum.inl a => u a | Sum.inr b => v b
        let Y₂ : Matrix (Fin k) (Fin n) K := Matrix.of fun i j ↦ (p j + (w j : Fin k → K)) i
        have hw₂ : (fun j : Fin (n - r) ↦ w (ι₂ j)) = v := funext fun j ↦ by
          change (match eFin (eFin.symm (Sum.inr j)) with
            | Sum.inl a => u a | Sum.inr b => v b) = v j
          rw [eFin.apply_symm_apply]
        have hL₂ : ∃ L₂ : Matrix (Fin n) (Fin k) K, L₂ * Y₂ = 1 :=
          (exists_leftInv_iff_linearIndependent_cols Y₂).2 ((hLI_iff w).2 (hw₂.symm ▸ hv))
        have hEq : Y₂ᵀ * Y₁ = B₁ := (hcol_mem Y₂).2 fun j ↦ by
          have : (fun i ↦ Y₂ i j) - p j = (w j : Fin k → K) := by funext i; simp [Y₂]
          rw [this]; exact (w j).2
        ⟨Y₂, hL₂, hEq⟩
      left_inv := fun ⟨Y₂, _, _⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ by
        dsimp only
        by_cases h : (j : ℕ) < r
        · have hj : ι₁ ⟨j.1, h⟩ = j := Fin.ext rfl
          simp [eFin, h, hj]
        · have hj : ι₂ ⟨j.1 - r, by omega⟩ = j := Fin.ext (by dsimp only [ι₂]; omega)
          simp [eFin, h, hj])
      right_inv := fun ⟨u, ⟨v, _⟩⟩ ↦ Prod.ext
        (funext fun j ↦ Subtype.ext (funext fun i ↦ by
          have h1 : eFin (ι₁ j) = Sum.inl j := by
            change eFin (eFin.symm (Sum.inl j)) = Sum.inl j; rw [eFin.apply_symm_apply]
          simp [h1]))
        (Subtype.ext (funext fun j ↦ Subtype.ext (funext fun i ↦ by
          have h2 : eFin (ι₂ j) = Sum.inr j := by
            change eFin (eFin.symm (Sum.inr j)) = Sum.inr j; rw [eFin.apply_symm_apply]
          simp [h2]))) }
  rw [Nat.card_congr eFib, Nat.card_prod]
  let eW : W ≃ₗ[K] (Fin (k - n) → K) := (Module.finBasisOfFinrankEq K W hW_finrank).equivFun
  have hcard_u : Nat.card (Fin r → W) = Nat.card K ^ (r * (k - n)) := by
    rw [Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin r)) eW.toEquiv),
      Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul, mul_comm]
  split_ifs with hkn
  · let eLI : { g : Fin (n - r) → W // LinearIndependent K g } ≃
        { g : Fin (n - r) → (Fin (k - n) → K) // LinearIndependent K g } :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨eW ∘ g, hg.map' eW.toLinearMap eW.ker⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨eW.symm ∘ g, hg.map' eW.symm.toLinearMap eW.symm.ker⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun j ↦ eW.symm_apply_apply (g j))
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun j ↦ eW.apply_symm_apply (g j)) }
    rw [hcard_u, Nat.card_congr eLI, card_linearIndependent_fin K (by omega : n - r ≤ k - n)]
  · have : IsEmpty { g : Fin (n - r) → W // LinearIndependent K g } :=
      ⟨fun ⟨g, hg⟩ ↦ by
        have hle := hg.fintype_card_le_finrank
        rw [Fintype.card_fin, hW_finrank] at hle
        omega⟩
    rw [Nat.card_eq_fintype_card (α := { g : Fin (n - r) → W // LinearIndependent K g }),
      Fintype.card_eq_zero, mul_zero]

section SplitDensity

variable {O F O_E E : Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field F] [Algebra O F] [IsFractionRing O F]
  [CommRing O_E] [StarRing O_E] [Algebra O O_E]
  [CommRing E] [StarRing E] [Algebra O E] [Algebra F E] [Algebra O_E E]
  [IsScalarTower O O_E E] [IsScalarTower O F E]

private theorem exists_split_quot_equiv (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) :
    ∃ eQ : QuotOE U 1 ≃+* (O ⧸ Ideal.span {U.ϖ}) × (O ⧸ Ideal.span {U.ϖ}),
      (∀ x : QuotOE U 1, (eQ (star x)).1 = (eQ x).2) ∧
      (∀ x : QuotOE U 1, (eQ (star x)).2 = (eQ x).1) := by
  let K := O ⧸ Ideal.span {U.ϖ}
  let qk : O →+* K := Ideal.Quotient.mk (Ideal.span {U.ϖ})
  rcases U.split_compat hsplit with ⟨eO, _, _⟩
  let f1 : O_E →+* K := qk.comp
    { toFun := fun x ↦ (eO x).fst, map_one' := by simp, map_mul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let f2 : O_E →+* K := qk.comp
    { toFun := fun x ↦ (eO x).snd, map_one' := by simp, map_mul' := fun _ _ ↦ by simp,
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
  let p1 : QuotOE U 1 →+* K :=
    Ideal.Quotient.lift (Ideal.span {algebraMap O O_E (U.ϖ ^ 1)}) f1 fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change qk (eO (algebraMap O O_E (U.ϖ ^ 1) * c)).fst = 0
      rw [map_mul, AlgEquivClass.commutes, pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨(eO c).fst, rfl⟩)
  let p2 : QuotOE U 1 →+* K :=
    Ideal.Quotient.lift (Ideal.span {algebraMap O O_E (U.ϖ ^ 1)}) f2 fun x hx ↦ by
      rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
      change qk (eO (algebraMap O O_E (U.ϖ ^ 1) * c)).snd = 0
      rw [map_mul, AlgEquivClass.commutes, pow_one]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨(eO c).snd, rfl⟩)
  have hp1_mk : ∀ x : O_E, p1 (QuotOE.mk U 1 x) = qk (eO x).fst := fun _ ↦ rfl
  have hp2_mk : ∀ x : O_E, p2 (QuotOE.mk U 1 x) = qk (eO x).snd := fun _ ↦ rfl
  let eQ : QuotOE U 1 ≃+* K × K :=
    RingEquiv.ofBijective (p1.prod p2) ⟨fun x y h ↦
      Quotient.inductionOn₂' x y (fun a b hab ↦ by
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.fst hab))
          with ⟨c₁, hc₁⟩
        rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrArg Prod.snd hab))
          with ⟨c₂, hc₂⟩
        refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨eO.symm ⟨c₁, c₂⟩,
          eO.toEquiv.injective ?_⟩)
        change eO (a - b) = eO (algebraMap O O_E (U.ϖ ^ 1) * eO.symm ⟨c₁, c₂⟩)
        rw [map_sub, map_mul, AlgEquivClass.commutes, eO.apply_symm_apply, pow_one]
        exact SwapProd.ext hc₁ hc₂) h,
      fun ⟨u, v⟩ ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
        refine ⟨QuotOE.mk U 1 (eO.symm ⟨a, b⟩), Prod.ext ?_ ?_⟩
        · change p1 (QuotOE.mk U 1 (eO.symm ⟨a, b⟩)) = qk a; rw [hp1_mk, eO.apply_symm_apply]
        · change p2 (QuotOE.mk U 1 (eO.symm ⟨a, b⟩)) = qk b; rw [hp2_mk, eO.apply_symm_apply]⟩
  refine ⟨eQ, fun x ↦ Quotient.inductionOn' x fun a ↦ ?_,
    fun x ↦ Quotient.inductionOn' x fun a ↦ ?_⟩
  · change p1 (QuotOE.mk U 1 (star a)) = p2 (QuotOE.mk U 1 a)
    rw [hp1_mk, hp2_mk, map_star]; rfl
  · change p2 (QuotOE.mk U 1 (star a)) = p1 (QuotOE.mk U 1 a)
    rw [hp1_mk, hp2_mk, map_star]; rfl

private theorem prod_sub_pow_eq (q : ℕ) (hq0 : 0 < q) {m a b : ℕ} (hma : m ≤ a) (hab : a ≤ b) :
    (∏ j ∈ Finset.range m, ((q ^ a - q ^ j : ℕ) : ℂ)) =
      (q : ℂ) ^ (a * m) *
        ∏ j ∈ Finset.range m, (1 - (q : ℂ) ^ (b - a + j) * ((q : ℂ)⁻¹) ^ b) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0.ne'
  have hterm : ∀ j ∈ Finset.range m,
      ((q ^ a - q ^ j : ℕ) : ℂ) =
        (q : ℂ) ^ a * (1 - (q : ℂ) ^ (b - a + j) * ((q : ℂ)⁻¹) ^ b) := fun j hj ↦ by
    have hja : j ≤ a := le_trans (le_of_lt (Finset.mem_range.mp hj)) hma
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq0 hja), Nat.cast_pow, Nat.cast_pow, mul_sub, mul_one]
    congr 1
    calc (q : ℂ) ^ j
        = (q : ℂ) ^ j * ((q : ℂ) * (q : ℂ)⁻¹) ^ a * ((q : ℂ) * (q : ℂ)⁻¹) ^ (b - a) := by
            rw [mul_inv_cancel₀ hq, one_pow, one_pow, mul_one, mul_one]
      _ = (q : ℂ) ^ a * ((q : ℂ) ^ (b - a + j) * ((q : ℂ)⁻¹) ^ (a + (b - a))) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = (q : ℂ) ^ a * ((q : ℂ) ^ (b - a + j) * ((q : ℂ)⁻¹) ^ b) := by
            rw [Nat.add_sub_of_le hab]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← pow_mul]

/-- In the split case (`U.quadSign = 1`), the residue-field primitive representation density of
any unimodular integral Hermitian matrix `B` (`n ≤ k`) is
`∏_{j=0}^{n-1} (1 - q^j q^{-k})`. -/
theorem split_primRepDensity_unimodular (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) {k n : ℕ} (hnk : n ≤ k)
    {B : Matrix (Fin n) (Fin n) O_E} (hB : B.IsHermitian) (hdet : IsUnit B.det) :
    primRepDensity U 1 k B =
      ∏ j ∈ Finset.range n, (1 - (U.resCard : ℂ) ^ j * ((U.resCard : ℂ)⁻¹) ^ k) := by
  classical
  have : (Ideal.span {U.ϖ}).IsMaximal := U.hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let K := O ⧸ Ideal.span {U.ϖ}
  let _ : Field K := Ideal.Quotient.field (Ideal.span {U.ϖ})
  have _ : Finite K := U.finiteRes
  let _ : Fintype K := Fintype.ofFinite K
  rcases exists_split_quot_equiv U hsplit with ⟨eQ, hp1_star', hp2_star'⟩
  let p1 : QuotOE U 1 →+* K := (RingHom.fst K K).comp eQ.toRingHom
  let p2 : QuotOE U 1 →+* K := (RingHom.snd K K).comp eQ.toRingHom
  have hp1_star : ∀ x : QuotOE U 1, p1 (star x) = p2 x := hp1_star'
  have hp2_star : ∀ x : QuotOE U 1, p2 (star x) = p1 x := hp2_star'
  let B₁ : Matrix (Fin n) (Fin n) K := (B.map (QuotOE.mk U 1)).map p1
  have hB₁_det : IsUnit B₁.det := by
    have h1 : B₁.det = p1 (QuotOE.mk U 1 B.det) :=
      (RingHom.map_det p1 (B.map (QuotOE.mk U 1))).symm.trans
        (congrArg p1 (RingHom.map_det (QuotOE.mk U 1) B).symm)
    rw [h1]; exact (hdet.map (QuotOE.mk U 1)).map p1
  let B₁_inv : Matrix (Fin n) (Fin n) K := B₁⁻¹
  have hB₁_inv_mul : B₁_inv * B₁ = 1 := Matrix.nonsing_inv_mul B₁ hB₁_det
  have hB₁_mul_inv : B₁ * B₁_inv = 1 := Matrix.mul_nonsing_inv B₁ hB₁_det
  have hB_sym : (B.map (QuotOE.mk U 1)).map p2 = B₁ᵀ := by
    ext i j
    simp only [B₁, Matrix.map_apply, Matrix.transpose_apply, ← hp1_star, QuotOE.mk_star]
    rw [hB.apply j i]
  let pairMat {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K) :
      Matrix (Fin a) (Fin b) (QuotOE U 1) := Matrix.of fun i j ↦ eQ.symm (M₁ i j, M₂ i j)
  have hp1_pair : ∀ {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K), (pairMat M₁ M₂).map p1 = M₁ :=
    fun M₁ M₂ ↦ Matrix.ext fun i j ↦ congrArg Prod.fst (eQ.apply_symm_apply (M₁ i j, M₂ i j))
  have hp2_pair : ∀ {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K), (pairMat M₁ M₂).map p2 = M₂ :=
    fun M₁ M₂ ↦ Matrix.ext fun i j ↦ congrArg Prod.snd (eQ.apply_symm_apply (M₁ i j, M₂ i j))
  let eSol : { Y : Matrix (Fin k) (Fin n) (QuotOE U 1) //
      IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U 1) } ≃
      Σ Y₁ : { M : Matrix (Fin k) (Fin n) K // ∃ L : Matrix (Fin n) (Fin k) K, L * M = 1 },
        { Y₂ : Matrix (Fin k) (Fin n) K // Y₂ᵀ * Y₁.1 = B₁ } :=
    { toFun := fun ⟨Y, hYp, hYe⟩ ↦
        ⟨⟨Y.map p1, by
            rcases (isPrimitiveMat_one_iff U Y).1 hYp with ⟨L, hL⟩
            exact ⟨L.map p1, by rw [← Matrix.map_mul, hL,
              Matrix.map_one p1 (map_zero p1) (map_one p1)]⟩⟩,
         ⟨Y.map p2, by
            have h1 : (Yᴴ * Y).map p1 = B₁ := by rw [hYe]
            have hH1 : Yᴴ.map p1 = (Y.map p2)ᵀ := by
              ext i j; simp only [Matrix.map_apply, Matrix.conjTranspose_apply,
                Matrix.transpose_apply, hp1_star]
            rwa [Matrix.map_mul, hH1] at h1⟩⟩
      invFun := fun ⟨⟨Y₁, _⟩, ⟨Y₂, hY₂⟩⟩ ↦
        have hY₂' : Y₂ᵀ * Y₁ = B₁ := hY₂
        let Y := pairMat Y₁ Y₂
        have hL1 : (B₁_inv * Y₂ᵀ) * Y₁ = 1 := by rw [Matrix.mul_assoc, hY₂', hB₁_inv_mul]
        have ht : Y₁ᵀ * Y₂ = B₁ᵀ := by
          rw [← hY₂', Matrix.transpose_mul, Matrix.transpose_transpose]
        have hL2 : (B₁_invᵀ * Y₁ᵀ) * Y₂ = 1 := by
          rw [Matrix.mul_assoc, ht, ← Matrix.transpose_mul, hB₁_mul_inv, Matrix.transpose_one]
        let L := pairMat (B₁_inv * Y₂ᵀ) (B₁_invᵀ * Y₁ᵀ)
        have hL_eq : L * Y = 1 := Matrix.ext fun i j ↦ eQ.injective (Prod.ext (by
          change (L * Y).map p1 i j = (1 : Matrix (Fin n) (Fin n) (QuotOE U 1)).map p1 i j
          rw [Matrix.map_mul, hp1_pair, hp1_pair, hL1,
            Matrix.map_one p1 (map_zero p1) (map_one p1)]) (by
          change (L * Y).map p2 i j = (1 : Matrix (Fin n) (Fin n) (QuotOE U 1)).map p2 i j
          rw [Matrix.map_mul, hp2_pair, hp2_pair, hL2,
            Matrix.map_one p2 (map_zero p2) (map_one p2)]))
        have hYY : Yᴴ * Y = B.map (QuotOE.mk U 1) := Matrix.ext fun i j ↦ eQ.injective (Prod.ext (by
          change (Yᴴ * Y).map p1 i j = B₁ i j
          have hH1 : Yᴴ.map p1 = Y₂ᵀ := by
            ext a b; rw [Matrix.map_apply, Matrix.conjTranspose_apply, hp1_star, ← hp2_pair Y₁ Y₂]
            rfl
          rw [Matrix.map_mul, hH1, hp1_pair, hY₂']) (by
          change (Yᴴ * Y).map p2 i j = (B.map (QuotOE.mk U 1)).map p2 i j
          have hH2 : Yᴴ.map p2 = Y₁ᵀ := by
            ext a b; rw [Matrix.map_apply, Matrix.conjTranspose_apply, hp2_star, ← hp1_pair Y₁ Y₂]
            rfl
          rw [Matrix.map_mul, hH2, hp2_pair, hB_sym, ht]))
        ⟨Y, (isPrimitiveMat_one_iff U Y).2 ⟨L, hL_eq⟩, hYY⟩
      left_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ eQ.symm_apply_apply (Y i j))
      right_inv := fun ⟨⟨Y₁, _⟩, ⟨Y₂, _⟩⟩ ↦
        Sigma.ext (Subtype.ext (hp1_pair Y₁ Y₂))
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hp1_pair])).2 (hp2_pair Y₁ Y₂)) }
  have hcardK : Nat.card K = U.resCard := rfl
  have hcount : primRepCount U 1 k B =
      (∏ j ∈ Finset.range n, (U.resCard ^ k - U.resCard ^ j)) * U.resCard ^ (n * (k - n)) := by
    let T1 := { M : Matrix (Fin k) (Fin n) K // ∃ L : Matrix (Fin n) (Fin k) K, L * M = 1 }
    let _ : Fintype T1 := Fintype.ofFinite T1
    rw [primRepCount, Nat.card_congr eSol, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib : ∀ Y₁ : T1,
        Fintype.card { Y₂ : Matrix (Fin k) (Fin n) K // Y₂ᵀ * Y₁.1 = B₁ } =
          U.resCard ^ (n * (k - n)) := fun Y₁ ↦ by
      rw [← Nat.card_eq_fintype_card, split_fullRank_fiber_count K hnk Y₁.2 B₁, hcardK]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [card_leftInv_mat_field K hnk, hcardK]
  let q : ℂ := U.resCard
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  rw [primRepDensity, hcount, mul_one, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
    prod_sub_pow_eq U.resCard U.resCard_pos hnk le_rfl]
  simp only [Nat.sub_self, zero_add]
  have hexp : n ^ 2 + k * n + n * (k - n) = 2 * n * k := by
    have h1 : n ^ 2 + n * (k - n) = n * k := by
      rw [sq, ← mul_add, Nat.add_sub_of_le hnk]
    calc n ^ 2 + k * n + n * (k - n) = (n ^ 2 + n * (k - n)) + k * n := by ring
      _ = 2 * n * k := by rw [h1]; ring
  have hden : q ^ (2 * n * k) ≠ 0 := pow_ne_zero _ hq
  calc (q ^ (n ^ 2) / q ^ (2 * n * k)) *
        (q ^ (k * n) * (∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k)) * q ^ (n * (k - n)))
      = ((q ^ (n ^ 2) * q ^ (k * n) * q ^ (n * (k - n))) / q ^ (2 * n * k)) *
        ∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k) := by ring
    _ = ∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k) := by
        rw [← pow_add, ← pow_add, hexp, div_self hden, one_mul]

/-- In the split case (`U.quadSign = 1`), the residue-field primitive representation density of
any matrix `B` reducing modulo `ϖ` to the rank-`r` diagonal matrix `diag(1, ..., 1, 0, ..., 0)`
(`0 ≤ r ≤ n ≤ k`) is `∏_{j=0}^{2n-r-1} (1 - q^j q^{-k})`. -/
theorem split_primRepDensity_diag (U : UnramifiedQuadEtale O F O_E E)
    (hsplit : U.quadSign = 1) {r n k : ℕ} (hrn : r ≤ n) (hnk : n ≤ k)
    {B : Matrix (Fin n) (Fin n) O_E}
    (hB : B.map (QuotOE.mk U 1) =
      Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : QuotOE U 1) else 0)) :
    primRepDensity U 1 k B =
      ∏ j ∈ Finset.range (2 * n - r),
        (1 - (U.resCard : ℂ) ^ j * ((U.resCard : ℂ)⁻¹) ^ k) := by
  classical
  have : (Ideal.span {U.ϖ}).IsMaximal := U.hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal O
  let K := O ⧸ Ideal.span {U.ϖ}
  let _ : Field K := Ideal.Quotient.field (Ideal.span {U.ϖ})
  have _ : Finite K := U.finiteRes
  let _ : Fintype K := Fintype.ofFinite K
  rcases exists_split_quot_equiv U hsplit with ⟨eQ, hp1_star', hp2_star'⟩
  let p1 : QuotOE U 1 →+* K := (RingHom.fst K K).comp eQ.toRingHom
  let p2 : QuotOE U 1 →+* K := (RingHom.snd K K).comp eQ.toRingHom
  have hp1_star : ∀ x : QuotOE U 1, p1 (star x) = p2 x := hp1_star'
  have hp2_star : ∀ x : QuotOE U 1, p2 (star x) = p1 x := hp2_star'
  let B₁ : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < r then (1 : K) else 0)
  have hBp1 : (B.map (QuotOE.mk U 1)).map p1 = B₁ := by
    rw [hB]; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < r <;> simp [B₁, hi]
    · simp [B₁, hij]
  have hBp2 : (B.map (QuotOE.mk U 1)).map p2 = B₁ᵀ := by
    rw [hB]; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < r <;> simp [B₁, hi]
    · simp [B₁, hij, Ne.symm hij]
  let pairMat {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K) :
      Matrix (Fin a) (Fin b) (QuotOE U 1) := Matrix.of fun i j ↦ eQ.symm (M₁ i j, M₂ i j)
  have hp1_pair : ∀ {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K), (pairMat M₁ M₂).map p1 = M₁ :=
    fun M₁ M₂ ↦ Matrix.ext fun i j ↦ congrArg Prod.fst (eQ.apply_symm_apply (M₁ i j, M₂ i j))
  have hp2_pair : ∀ {a b : ℕ} (M₁ M₂ : Matrix (Fin a) (Fin b) K), (pairMat M₁ M₂).map p2 = M₂ :=
    fun M₁ M₂ ↦ Matrix.ext fun i j ↦ congrArg Prod.snd (eQ.apply_symm_apply (M₁ i j, M₂ i j))
  let T1 := { M : Matrix (Fin k) (Fin n) K // ∃ L : Matrix (Fin n) (Fin k) K, L * M = 1 }
  let eSol : { Y : Matrix (Fin k) (Fin n) (QuotOE U 1) //
      IsPrimitiveMat U Y ∧ Yᴴ * Y = B.map (QuotOE.mk U 1) } ≃
      Σ Y₁ : T1, { Y₂ : Matrix (Fin k) (Fin n) K //
        (∃ L₂ : Matrix (Fin n) (Fin k) K, L₂ * Y₂ = 1) ∧ Y₂ᵀ * Y₁.1 = B₁ } :=
    { toFun := fun ⟨Y, hYp, hYe⟩ ↦
        ⟨⟨Y.map p1, by
            rcases (isPrimitiveMat_one_iff U Y).1 hYp with ⟨L, hL⟩
            exact ⟨L.map p1, by rw [← Matrix.map_mul, hL,
              Matrix.map_one p1 (map_zero p1) (map_one p1)]⟩⟩,
         ⟨Y.map p2,
          by
            rcases (isPrimitiveMat_one_iff U Y).1 hYp with ⟨L, hL⟩
            exact ⟨L.map p2, by rw [← Matrix.map_mul, hL,
              Matrix.map_one p2 (map_zero p2) (map_one p2)]⟩,
          by
            have h1 : (Yᴴ * Y).map p1 = B₁ := by rw [hYe, hBp1]
            have hH1 : Yᴴ.map p1 = (Y.map p2)ᵀ := by
              ext i j; simp only [Matrix.map_apply, Matrix.conjTranspose_apply,
                Matrix.transpose_apply, hp1_star]
            rwa [Matrix.map_mul, hH1] at h1⟩⟩
      invFun := fun ⟨⟨Y₁, hL₁⟩, ⟨Y₂, hL₂, hY₂⟩⟩ ↦
        let Y := pairMat Y₁ Y₂
        have hPrim : IsPrimitiveMat U Y := by
          rcases hL₁ with ⟨L₁, hL₁⟩; rcases hL₂ with ⟨L₂, hL₂⟩
          refine (isPrimitiveMat_one_iff U Y).2 ⟨pairMat L₁ L₂,
            Matrix.ext fun i j ↦ eQ.injective (Prod.ext ?_ ?_)⟩
          · change (pairMat L₁ L₂ * Y).map p1 i j =
              (1 : Matrix (Fin n) (Fin n) (QuotOE U 1)).map p1 i j
            rw [Matrix.map_mul, hp1_pair, hp1_pair, hL₁,
              Matrix.map_one p1 (map_zero p1) (map_one p1)]
          · change (pairMat L₁ L₂ * Y).map p2 i j =
              (1 : Matrix (Fin n) (Fin n) (QuotOE U 1)).map p2 i j
            rw [Matrix.map_mul, hp2_pair, hp2_pair, hL₂,
              Matrix.map_one p2 (map_zero p2) (map_one p2)]
        have hYY : Yᴴ * Y = B.map (QuotOE.mk U 1) := Matrix.ext fun i j ↦ eQ.injective (Prod.ext (by
          change (Yᴴ * Y).map p1 i j = (B.map (QuotOE.mk U 1)).map p1 i j
          have hH1 : Yᴴ.map p1 = Y₂ᵀ := by
            ext a b; rw [Matrix.map_apply, Matrix.conjTranspose_apply, hp1_star, ← hp2_pair Y₁ Y₂]
            rfl
          rw [Matrix.map_mul, hH1, hp1_pair, hY₂, hBp1]) (by
          change (Yᴴ * Y).map p2 i j = (B.map (QuotOE.mk U 1)).map p2 i j
          have hH2 : Yᴴ.map p2 = Y₁ᵀ := by
            ext a b; rw [Matrix.map_apply, Matrix.conjTranspose_apply, hp2_star, ← hp1_pair Y₁ Y₂]
            rfl
          have ht : Y₁ᵀ * Y₂ = B₁ᵀ := by
            rw [← hY₂, Matrix.transpose_mul, Matrix.transpose_transpose]
          rw [Matrix.map_mul, hH2, hp2_pair, hBp2, ht]))
        ⟨Y, hPrim, hYY⟩
      left_inv := fun ⟨Y, _, _⟩ ↦ Subtype.ext (Matrix.ext fun i j ↦ eQ.symm_apply_apply (Y i j))
      right_inv := fun ⟨⟨Y₁, _⟩, ⟨Y₂, _⟩⟩ ↦
        Sigma.ext (Subtype.ext (hp1_pair Y₁ Y₂))
          ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hp1_pair])).2 (hp2_pair Y₁ Y₂)) }
  have hcardK : Nat.card K = U.resCard := rfl
  let _ : Fintype T1 := Fintype.ofFinite T1
  let q : ℂ := U.resCard
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr U.resCard_pos.ne'
  by_cases hkn : 2 * n - r ≤ k
  · have hcount : primRepCount U 1 k B =
        (∏ j ∈ Finset.range n, (U.resCard ^ k - U.resCard ^ j)) *
          (U.resCard ^ (r * (k - n)) *
            ∏ j ∈ Finset.range (n - r), (U.resCard ^ (k - n) - U.resCard ^ j)) := by
      rw [primRepCount, Nat.card_congr eSol, Nat.card_eq_fintype_card, Fintype.card_sigma]
      have hfib : ∀ Y₁ : T1,
          Fintype.card { Y₂ : Matrix (Fin k) (Fin n) K //
            (∃ L₂ : Matrix (Fin n) (Fin k) K, L₂ * Y₂ = 1) ∧ Y₂ᵀ * Y₁.1 = B₁ } =
            U.resCard ^ (r * (k - n)) *
              ∏ j ∈ Finset.range (n - r), (U.resCard ^ (k - n) - U.resCard ^ j) := fun Y₁ ↦ by
        rw [← Nat.card_eq_fintype_card, split_fullRank_diag_fiber_count K hrn hnk Y₁.2, hcardK]
        simp only [hkn, ↓reduceIte]
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [card_leftInv_mat_field K hnk, hcardK]
    rw [primRepDensity, hcount, mul_one, mul_one, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_prod, Nat.cast_prod,
      prod_sub_pow_eq U.resCard U.resCard_pos hnk le_rfl,
      prod_sub_pow_eq U.resCard U.resCard_pos (by omega : n - r ≤ k - n) (Nat.sub_le k n),
      show 2 * n - r = n + (n - r) by omega, Finset.prod_range_add]
    simp only [Nat.sub_self, zero_add, Nat.sub_sub_self hnk]
    have hexp : n ^ 2 + k * n + r * (k - n) + (k - n) * (n - r) = 2 * n * k := by
      have h1 : r * (k - n) + (k - n) * (n - r) = n * (k - n) := by
        rw [mul_comm (k - n), ← add_mul, Nat.add_sub_of_le hrn]
      have h2 : n ^ 2 + n * (k - n) = n * k := by
        rw [sq, ← mul_add, Nat.add_sub_of_le hnk]
      calc n ^ 2 + k * n + r * (k - n) + (k - n) * (n - r)
          = (n ^ 2 + (r * (k - n) + (k - n) * (n - r))) + k * n := by ring
        _ = (n ^ 2 + n * (k - n)) + k * n := by rw [h1]
        _ = 2 * n * k := by rw [h2]; ring
    have hden : q ^ (2 * n * k) ≠ 0 := pow_ne_zero _ hq
    calc (q ^ (n ^ 2) / q ^ (2 * n * k)) *
          (q ^ (k * n) * (∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k)) *
            (q ^ (r * (k - n)) * (q ^ ((k - n) * (n - r)) *
              ∏ j ∈ Finset.range (n - r), (1 - q ^ (n + j) * q⁻¹ ^ k))))
        = ((q ^ (n ^ 2) * q ^ (k * n) * q ^ (r * (k - n)) * q ^ ((k - n) * (n - r))) /
            q ^ (2 * n * k)) * ((∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k)) *
              ∏ j ∈ Finset.range (n - r), (1 - q ^ (n + j) * q⁻¹ ^ k)) := by ring
      _ = (∏ j ∈ Finset.range n, (1 - q ^ j * q⁻¹ ^ k)) *
            ∏ j ∈ Finset.range (n - r), (1 - q ^ (n + j) * q⁻¹ ^ k) := by
          rw [← pow_add, ← pow_add, ← pow_add, hexp, div_self hden, one_mul]
  · have hcount : primRepCount U 1 k B = 0 := by
      rw [primRepCount, Nat.card_congr eSol, Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_eq_zero fun Y₁ _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, split_fullRank_diag_fiber_count K hrn hnk Y₁.2]
      simp only [hkn, ↓reduceIte]
    rw [primRepDensity, hcount, Nat.cast_zero, mul_zero]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : k < 2 * n - r)) ?_
    change 1 - q ^ k * q⁻¹ ^ k = 0
    rw [← mul_pow, mul_inv_cancel₀ hq, one_pow, sub_self]

end SplitDensity

end SplitFrameCount

end UnitarySiegel


