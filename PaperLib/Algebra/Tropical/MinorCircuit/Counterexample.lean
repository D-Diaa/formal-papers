module

public import PaperLib.Algebra.Tropical.MinorCircuit.Defs
public import PaperLib.Algebra.Tropical.ValuedSubspace
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.Valuation.ToAdditive

import PaperLib.Algebra.Tropical.CramerLift

/-!
# $X$-Adic Rational Function Valuation and Tabera's Finite-Residue Counterexample

This module constructs the rank-one $X$-adic additive valuation on `RatFunc F` and formalizes
Tabera's explicit $4 \times 6$ finite-residue counterexample showing that the infinite-residue-field
hypothesis in kernel tropicalization cannot be dropped:

1. **$X$-Adic Additive Valuation on `RatFunc F`** (`RatFunc.intToRealWithTopOrderHom`,
   `RatFunc.adicXAddValuation`):
   casting `WithTop ℤ →+o WithTop ℝ` to obtain the rank-one $X$-adic additive valuation
   $v_t : F(t) \to \mathbb{R} \cup \{\infty\}$, sending $X \mapsto 1$, nonzero constants
   $c \in F^\times$ to $0$, and $0 \mapsto \infty$, together with the nonvanishing criterion for
   evaluating $v_t$-units at $0$.
2. **Tabera's $4 \times 6$ Finite-Residue Counterexample**
   (`Matrix.taberaCounterexampleRow`, `Matrix.taberaCounterexampleMatrix`,
   `Matrix.taberaCounterexampleMatrixOver`, `Matrix.tabera_finite_residue_counterexample`):
   the full-row-rank $4 \times 6$ integer matrix cutting out
   $x_0 - x_3 + x_5 = x_1 - x_3 - x_5 = x_2 + x_3 = x_4 + x_5 = 0$, proving
   $0 \in \mathcal{T}_{v_t}(I(\mathrm{rowspan}(M_{\mathrm{ce}})))$ over any field $F$,
   $0 \notin \mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$ over $\mathbb{F}_3(t)$, and restoration of
   $0 \in \mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$ over $\mathbb{F}_9(t)$ (`GaloisField 3 2`),
   together with concrete maximal-minor witnesses for `Matrix.orderedMaxMinorDet`.

## Main declarations

* `RatFunc.intToRealWithTopOrderHom`, `RatFunc.adicXAddValuation`, `RatFunc.adicXAddValuation_X`,
  `RatFunc.adicXAddValuation_C_of_ne_zero`,
  `RatFunc.eval_zero_ne_zero_and_denom_ne_zero_of_adicXAddValuation_eq_zero`:
  the $X$-adic additive valuation on `RatFunc F`.
* `Matrix.taberaCounterexampleRow`, `Matrix.taberaCounterexampleMatrix`,
  `Matrix.taberaCounterexampleMatrixOver`, `Matrix.rank_taberaCounterexampleMatrix`,
  `Matrix.zero_mem_valuedIdealTropLocus_taberaCounterexample`,
  `Matrix.zero_mem_valuedIdealTropLocus_taberaCounterexample_zmod3`,
  `Matrix.zero_notMem_tropValImage_ker_taberaCounterexample_zmod3`,
  `Matrix.zero_mem_tropValImage_ker_taberaCounterexample_gf9`,
  `Matrix.tabera_finite_residue_counterexample`: Tabera's $4 \times 6$ finite-residue
  counterexample over $\mathbb{F}_3(t)$ and $\mathbb{F}_9(t)$.
* `Matrix.orderedMaxMinorDet_taberaCounterexample_first_four`,
  `Matrix.orderedMaxMinorDet_taberaCounterexample_zero`: positive and negative non-vacuity witnesses
  for `Matrix.orderedMaxMinorDet`.
-/

@[expose] public section

namespace RatFunc

section AdicXAddValuation

/-- Monotone additive homomorphism `WithTop ℤ →+o WithTop ℝ` casting finite integer valuations
into `WithTop ℝ` and preserving `⊤`. -/
def intToRealWithTopOrderHom : WithTop ℤ →+o WithTop ℝ where
  toFun x := match x with
    | ⊤ => ⊤
    | (a : ℤ) => ((a : ℝ) : WithTop ℝ)
  map_zero' := by simp
  map_add' x y := by
    cases x with
    | top => rfl
    | coe a =>
      cases y with
      | top => rfl
      | coe b =>
        change (((a + b : ℤ) : ℝ) : WithTop ℝ) = ((a : ℝ) : WithTop ℝ) + ((b : ℝ) : WithTop ℝ)
        rw [Int.cast_add, WithTop.coe_add]
  monotone' x y hxy := by
    cases x with
    | top =>
      rw [top_le_iff] at hxy
      subst hxy
      exact le_rfl
    | coe a =>
      cases y with
      | top => exact le_top
      | coe b =>
        exact WithTop.coe_le_coe.mpr (Int.cast_mono (WithTop.coe_le_coe.mp hxy))

/-- `intToRealWithTopOrderHom` preserves `⊤`. -/
@[simp, grind =]
lemma intToRealWithTopOrderHom_top : intToRealWithTopOrderHom ⊤ = ⊤ := rfl

/-- `intToRealWithTopOrderHom` casts each finite integer `n : WithTop ℤ` to
`(n : ℝ) : WithTop ℝ`. -/
@[simp, grind =]
lemma intToRealWithTopOrderHom_coe (n : ℤ) :
    intToRealWithTopOrderHom (n : WithTop ℤ) = ((n : ℝ) : WithTop ℝ) := rfl

/-- The rank-one $X$-adic additive valuation $v_t : F(t) \to \mathbb{R} \cup \{\infty\}$ on the
rational function field `RatFunc F` over a field $F$, sending $X \mapsto 1$, nonzero constants
$c \in F^\times$ to $0$, and $0 \mapsto \infty$. -/
noncomputable def adicXAddValuation (F : Type*) [Field F] :
    AddValuation (RatFunc F) (WithTop ℝ) :=
  ((Polynomial.idealX F).valuation (RatFunc F)).addVal.map
    intToRealWithTopOrderHom intToRealWithTopOrderHom_top

/-- Defining formula for `RatFunc.adicXAddValuation`. -/
lemma adicXAddValuation_def (F : Type*) [Field F] :
    adicXAddValuation F =
      ((Polynomial.idealX F).valuation (RatFunc F)).addVal.map
        intToRealWithTopOrderHom intToRealWithTopOrderHom_top := rfl

/-- Pointwise evaluation formula for `RatFunc.adicXAddValuation`. -/
lemma adicXAddValuation_apply {F : Type*} [Field F] (r : RatFunc F) :
    adicXAddValuation F r =
      intToRealWithTopOrderHom (((Polynomial.idealX F).valuation (RatFunc F)).addVal r) :=
  AddValuation.map_apply _ _ _ _

/-- The $X$-adic additive valuation of the indeterminate `RatFunc.X` is $1$. -/
@[simp, grind =]
theorem adicXAddValuation_X (F : Type*) [Field F] :
    adicXAddValuation F RatFunc.X = 1 := by
  have hvX : ((Polynomial.idealX F).valuation (RatFunc F)).addVal RatFunc.X = (1 : WithTop ℤ) :=
    Valuation.addVal_eq_coe.mpr (Polynomial.valuation_X_eq_neg_one F)
  rw [adicXAddValuation_apply, hvX, ← WithTop.coe_one, intToRealWithTopOrderHom_coe, Int.cast_one,
    WithTop.coe_one]

/-- A polynomial $p \in F[X]$ has $X$-adic valuation $0$ in `RatFunc F` iff $p(0) \neq 0$. -/
lemma adicXAddValuation_algebraMap_eq_zero_iff {F : Type*} [Field F] (p : Polynomial F) :
    adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) p) = 0 ↔ p.eval 0 ≠ 0 := by
  have hdvd_iff : (Polynomial.idealX F).intValuation p < 1 ↔ p.eval 0 = 0 := by
    rw [(Polynomial.idealX F).intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton,
      Polynomial.idealX_span, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
      Polynomial.coeff_zero_eq_eval_zero]
  constructor
  · intro hv0 hp0
    have hlt1 := hdvd_iff.mpr hp0
    have hval_lt : (Polynomial.idealX F).valuation (RatFunc F)
        (algebraMap (Polynomial F) (RatFunc F) p) < 1 := by
      rwa [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    rw [adicXAddValuation_apply] at hv0
    cases ha : ((Polynomial.idealX F).valuation (RatFunc F)).addVal
        (algebraMap (Polynomial F) (RatFunc F) p) with
    | top =>
      rw [ha, intToRealWithTopOrderHom_top] at hv0
      exact WithTop.top_ne_zero hv0
    | coe n =>
      rw [ha, intToRealWithTopOrderHom_coe] at hv0
      have hn0 : n = 0 := Int.cast_eq_zero.mp (WithTop.coe_inj.mp hv0)
      subst hn0
      have hv_one := Valuation.addVal_eq_coe.mp ha
      rw [neg_zero, WithZero.exp_zero] at hv_one
      exact hval_lt.ne hv_one
  · intro hp0
    have hge1 : ¬ (Polynomial.idealX F).intValuation p < 1 := hdvd_iff.not.mpr hp0
    have heq1 : (Polynomial.idealX F).intValuation p = 1 :=
      le_antisymm ((Polynomial.idealX F).intValuation_le_one p) (not_lt.mp hge1)
    have hv1 : (Polynomial.idealX F).valuation (RatFunc F)
        (algebraMap (Polynomial F) (RatFunc F) p) = WithZero.exp (-0 : ℤ) := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, heq1, neg_zero,
        WithZero.exp_zero]
    have ha0 : ((Polynomial.idealX F).valuation (RatFunc F)).addVal
        (algebraMap (Polynomial F) (RatFunc F) p) = (0 : WithTop ℤ) :=
      Valuation.addVal_eq_coe.mpr hv1
    rw [adicXAddValuation_apply, ha0, map_zero]

/-- Nonzero constants $c \in F^\times$ have $X$-adic additive valuation $0$. -/
@[simp]
theorem adicXAddValuation_C_of_ne_zero {F : Type*} [Field F] {c : F} (hc : c ≠ 0) :
    adicXAddValuation F (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C, adicXAddValuation_algebraMap_eq_zero_iff, Polynomial.eval_C]
  exact hc

/-- If $r \in F(t)$ has $X$-adic valuation $v_t(r) = 0$, then neither `r.num` nor `r.denom`
vanishes at $0$, so `RatFunc.eval (RingHom.id F) 0 r` is nonzero in $F$. -/
theorem eval_zero_ne_zero_and_denom_ne_zero_of_adicXAddValuation_eq_zero {F : Type*} [Field F]
    {r : RatFunc F} (hr : adicXAddValuation F r = 0) :
    r.denom.eval 0 ≠ 0 ∧ RatFunc.eval (RingHom.id F) 0 r ≠ 0 := by
  have hcop : IsCoprime r.num r.denom := RatFunc.isCoprime_num_denom r
  have hnot_both : ¬ (r.num.eval 0 = 0 ∧ r.denom.eval 0 = 0) := by
    rintro ⟨hn0, hd0⟩
    have hdn : Polynomial.X ∣ r.num :=
      Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero r.num ▸ hn0)
    have hdd : Polynomial.X ∣ r.denom :=
      Polynomial.X_dvd_iff.mpr (Polynomial.coeff_zero_eq_eval_zero r.denom ▸ hd0)
    exact Polynomial.not_isUnit_X (hcop.isUnit_of_dvd' hdn hdd)
  have hdiv := RatFunc.num_div_denom r
  have hval_eq : adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.num) =
      adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.denom) := by
    have hmul : algebraMap (Polynomial F) (RatFunc F) r.num =
        r * algebraMap (Polynomial F) (RatFunc F) r.denom := by
      have hd_ne : algebraMap (Polynomial F) (RatFunc F) r.denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
      exact (div_eq_iff hd_ne).mp hdiv
    calc adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.num)
      _ = adicXAddValuation F (r * algebraMap (Polynomial F) (RatFunc F) r.denom) := by
          rw [← hmul]
      _ = adicXAddValuation F r +
            adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.denom) :=
          (adicXAddValuation F).map_mul _ _
      _ = adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.denom) := by
          rw [hr, zero_add]
  have hdenom0 : r.denom.eval 0 ≠ 0 := by
    intro hd0
    have hnum_ne : r.num.eval 0 ≠ 0 := fun hn0 ↦ hnot_both ⟨hn0, hd0⟩
    have hv_num0 := (adicXAddValuation_algebraMap_eq_zero_iff r.num).mpr hnum_ne
    rw [hval_eq] at hv_num0
    exact (adicXAddValuation_algebraMap_eq_zero_iff r.denom).mp hv_num0 hd0
  have hv_denom0 := (adicXAddValuation_algebraMap_eq_zero_iff r.denom).mpr hdenom0
  have hv_num0 : adicXAddValuation F (algebraMap (Polynomial F) (RatFunc F) r.num) = 0 :=
    hval_eq.trans hv_denom0
  have hnum0 : r.num.eval 0 ≠ 0 := (adicXAddValuation_algebraMap_eq_zero_iff r.num).mp hv_num0
  refine ⟨hdenom0, ?_⟩
  rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id]
  exact div_ne_zero hnum0 hdenom0

end AdicXAddValuation

end RatFunc

namespace Matrix

section TaberaCounterexample

/-- Row vectors of Tabera's $4 \times 6$ finite-residue counterexample matrix. -/
def taberaCounterexampleRow : Fin 4 → Fin 6 → ℤ
  | 0 => ![1, 0, 0, -1, 0, 1]
  | 1 => ![0, 1, 0, -1, 0, -1]
  | 2 => ![0, 0, 1, 1, 0, 0]
  | 3 => ![0, 0, 0, 0, 1, 1]

/-- Tabera's $4 \times 6$ integer matrix cutting out the $2$-dimensional subspace
$x_0 - x_3 + x_5 = 0$, $x_1 - x_3 - x_5 = 0$, $x_2 + x_3 = 0$, $x_4 + x_5 = 0$. -/
def taberaCounterexampleMatrix : Matrix (Fin 4) (Fin 6) ℤ :=
  Matrix.of taberaCounterexampleRow

/-- Casting `Matrix.taberaCounterexampleMatrix` into any ring $R$. -/
def taberaCounterexampleMatrixOver (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 6) R :=
  taberaCounterexampleMatrix.map Int.cast

/-- Entrywise evaluation formula for `Matrix.taberaCounterexampleMatrixOver`. -/
@[simp, grind =]
lemma taberaCounterexampleMatrixOver_apply (R : Type*) [Ring R] (a : Fin 4) (i : Fin 6) :
    taberaCounterexampleMatrixOver R a i = (taberaCounterexampleMatrix a i : R) := rfl

/-- Over any field $K$, `Matrix.taberaCounterexampleMatrixOver K` has full row rank $4$ (witnessed
by the $4 \times 4$ identity submatrix on columns $\{0, 1, 2, 4\}$). -/
theorem rank_taberaCounterexampleMatrix (K : Type*) [Field K] :
    (taberaCounterexampleMatrixOver K).rank = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using (taberaCounterexampleMatrixOver K).rank_le_card_height
  · rw [Matrix.rank_eq_finrank_span_cols]
    let f : Fin 4 → Fin 6 := ![0, 1, 2, 4]
    have hsub_one : (taberaCounterexampleMatrixOver K).submatrix id f = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [taberaCounterexampleMatrixOver,
        taberaCounterexampleMatrix, taberaCounterexampleRow, f]
    have hdet_ne : ((taberaCounterexampleMatrixOver K).submatrix id f).det ≠ 0 := by
      rw [hsub_one, Matrix.det_one]
      exact one_ne_zero
    have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdet_ne
    have hcol_eq : ((taberaCounterexampleMatrixOver K).submatrix id f).col =
        (taberaCounterexampleMatrixOver K).col ∘ f := rfl
    rw [hcol_eq] at hli
    have hle_span : Submodule.span K (Set.range ((taberaCounterexampleMatrixOver K).col ∘ f)) ≤
        Submodule.span K (Set.range (taberaCounterexampleMatrixOver K).col) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have h1 : Module.finrank K
        (Submodule.span K (Set.range ((taberaCounterexampleMatrixOver K).col ∘ f))) = 4 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have h2 := Submodule.finrank_mono hle_span
    rw [h1] at h2
    exact h2

/-- Over any field $F$ equipped with `RatFunc.adicXAddValuation F`, the zero weight vector
$0 \in \mathbb{R}^6$ lies in $\mathcal{T}_{v_t}(I(\mathrm{rowspan}(M_{\mathrm{ce}})))$. -/
theorem zero_mem_valuedIdealTropLocus_taberaCounterexample (F : Type*) [Field F] :
    (0 : Fin 6 → ℝ) ∈ (RatFunc.adicXAddValuation F).valuedIdealTropLocus
      (Submodule.linearIdeal (taberaCounterexampleMatrixOver (RatFunc F)).rowspanSubmodule) := by
  classical
  rw [(RatFunc.adicXAddValuation F).valuedIdealTropLocus_linearIdeal_eq_iInter]
  simp only [Set.mem_iInter]
  intro r hr hr0
  rw [rowspanSubmodule_eq_range_vecMulLinear, LinearMap.mem_range] at hr
  rcases hr with ⟨y, hy⟩
  subst hy
  let M := taberaCounterexampleMatrixOver (RatFunc F)
  change M.vecMul y ≠ 0 at hr0
  have hr0_val : M.vecMul y 0 = y 0 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hr1_val : M.vecMul y 1 = y 1 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hr2_val : M.vecMul y 2 = y 2 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hr3_val : M.vecMul y 3 = -y 0 - y 1 + y 2 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring
  have hr4_val : M.vecMul y 4 = y 3 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have hr5_val : M.vecMul y 5 = y 0 - y 1 + y 3 := by
    simp [M, taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
    ring
  let vt := RatFunc.adicXAddValuation F
  let supp : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 ↦ M.vecMul y i ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hr0
    ext i
    by_contra hi
    have hmem : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty i hmem
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ :=
    Finset.exists_min_image supp (fun i ↦ vt (M.vecMul y i)) hsupp_ne
  have hri₁_ne : M.vecMul y i₁ ≠ 0 := (Finset.mem_filter.mp hi₁_mem).2
  have hv_ne_top : vt (M.vecMul y i₁) ≠ ⊤ := vt.ne_top_iff.mpr hri₁_ne
  change (0 : Fin 6 → ℝ) ∈ vt.valuedLinearBendingLocus (M.vecMul y)
  rw [AddValuation.mem_valuedLinearBendingLocus_iff, AddValuation.attainsMinTwice_iff]
  simp only [Pi.zero_apply, WithTop.coe_zero, add_zero]
  by_contra hnot_twice
  have hstrict : ∀ j : Fin 6, j ≠ i₁ → vt (M.vecMul y i₁) < vt (M.vecMul y j) := fun j hj ↦ by
    by_cases hmj : M.vecMul y j = 0
    · rw [hmj, vt.map_zero]
      exact lt_top_iff_ne_top.mpr hv_ne_top
    · have hj_supp : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩
      refine lt_of_le_of_ne (hi₁_min j hj_supp) fun heq ↦
        hnot_twice ⟨i₁, j, hj.symm, hv_ne_top, heq, ?_⟩
      intro i
      by_cases hmi : M.vecMul y i = 0
      · simp [hmi]
      · exact hi₁_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmi⟩)
  have hrel1 : M.vecMul y 0 + M.vecMul y 1 - M.vecMul y 2 + M.vecMul y 3 = 0 := by
    rw [hr0_val, hr1_val, hr2_val, hr3_val]
    ring
  have hrel2 : M.vecMul y 0 - M.vecMul y 1 + M.vecMul y 4 - M.vecMul y 5 = 0 := by
    rw [hr0_val, hr1_val, hr4_val, hr5_val]
    ring
  have h3_bound : ∀ a b c d : RatFunc F, a = b + c + d →
      min (min (vt b) (vt c)) (vt d) ≤ vt a := fun a b c d heq ↦ by
    rw [heq]
    exact le_trans (min_le_min_right _ (vt.map_add b c)) (vt.map_add (b + c) d)
  have hcontra : ∀ (j₁ j₂ j₃ : Fin 6) (b₁ b₂ b₃ : Bool),
      j₁ ≠ i₁ → j₂ ≠ i₁ → j₃ ≠ i₁ →
      M.vecMul y i₁ = (if b₁ then 1 else -1) * M.vecMul y j₁ +
        (if b₂ then 1 else -1) * M.vecMul y j₂ + (if b₃ then 1 else -1) * M.vecMul y j₃ →
      False := by
    intro j₁ j₂ j₃ b₁ b₂ b₃ hj₁ hj₂ hj₃ heq
    have hs0 : ∀ b : Bool, vt (if b then (1 : RatFunc F) else -1) = 0 := fun b ↦ by
      cases b <;> simp
    have h := h3_bound _ _ _ _ heq
    rw [vt.map_mul, vt.map_mul, vt.map_mul, hs0, hs0, hs0, zero_add, zero_add, zero_add] at h
    exact not_lt_of_ge h (lt_min (lt_min (hstrict j₁ hj₁) (hstrict j₂ hj₂)) (hstrict j₃ hj₃))
  fin_cases i₁
  · exact hcontra 1 2 3 false true false (by decide) (by decide) (by decide)
      (by simp; linear_combination hrel1)
  · exact hcontra 0 2 3 false true false (by decide) (by decide) (by decide)
      (by simp; linear_combination hrel1)
  · exact hcontra 0 1 3 true true true (by decide) (by decide) (by decide)
      (by simp; linear_combination -hrel1)
  · exact hcontra 0 1 2 false false true (by decide) (by decide) (by decide)
      (by simp; linear_combination hrel1)
  · exact hcontra 0 1 5 false true true (by decide) (by decide) (by decide)
      (by simp; linear_combination hrel2)
  · exact hcontra 0 1 4 true false true (by decide) (by decide) (by decide)
      (by simp; linear_combination -hrel2)

/-- Over $\mathbb{F}_3(t)$, $0 \in \mathcal{T}_{v_t}(I(\mathrm{rowspan}(M_{\mathrm{ce}})))$. -/
theorem zero_mem_valuedIdealTropLocus_taberaCounterexample_zmod3 :
    (0 : Fin 6 → ℝ) ∈ (RatFunc.adicXAddValuation (ZMod 3)).valuedIdealTropLocus
      (Submodule.linearIdeal
        (taberaCounterexampleMatrixOver (RatFunc (ZMod 3))).rowspanSubmodule) :=
  zero_mem_valuedIdealTropLocus_taberaCounterexample (ZMod 3)

private lemma no_unit_pair_zmod3 :
    ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a - b ≠ 0 → a + b ≠ 0 → False := by
  decide

/-- **Tabera's Finite-Residue Obstruction over $\mathbb{F}_3(t)$**: despite $0$ lying in every
circuit bending locus of $\mathrm{rowspan}(M_{\mathrm{ce}})$, $0 \notin
\mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$ over $\mathbb{F}_3(t)$. -/
theorem zero_notMem_tropValImage_ker_taberaCounterexample_zmod3 :
    (0 : Fin 6 → ℝ) ∉ (RatFunc.adicXAddValuation (ZMod 3)).tropValImage
      (LinearMap.ker (taberaCounterexampleMatrixOver (RatFunc (ZMod 3))).mulVecLin :
        Set (Fin 6 → RatFunc (ZMod 3))) := by
  rintro ⟨x, hx_ker, _, hvx⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hx_ker
  have hx0_eq : x 0 - x 3 + x 5 = 0 := by
    have h0 := congr_fun hx_ker 0
    simpa [taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      sub_eq_add_neg, add_assoc] using h0
  have hx1_eq : x 1 - x 3 - x 5 = 0 := by
    have h1 := congr_fun hx_ker 1
    simpa [taberaCounterexampleMatrixOver, taberaCounterexampleMatrix,
      taberaCounterexampleRow, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      sub_eq_add_neg, add_assoc] using h1
  have hv_zero : ∀ i : Fin 6, RatFunc.adicXAddValuation (ZMod 3) (x i) = 0 := fun i ↦ by
    simpa using hvx i
  have hden : ∀ i : Fin 6, Polynomial.eval₂ (RingHom.id (ZMod 3)) 0 (x i).denom ≠ 0 := fun i ↦ by
    rw [Polynomial.eval₂_id]
    exact (RatFunc.eval_zero_ne_zero_and_denom_ne_zero_of_adicXAddValuation_eq_zero (hv_zero i)).1
  have hev_ne : ∀ i : Fin 6, RatFunc.eval (RingHom.id (ZMod 3)) 0 (x i) ≠ 0 := fun i ↦
    (RatFunc.eval_zero_ne_zero_and_denom_ne_zero_of_adicXAddValuation_eq_zero (hv_zero i)).2
  have hab_sub :
      RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 3) -
        RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 5) ≠ 0 := by
    intro hsub0
    have heq_x3 : x 3 = x 0 + x 5 := by linear_combination -hx0_eq
    have hev3 : RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 3) =
        RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 0) +
          RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 5) := by
      rw [heq_x3, RatFunc.eval_add (RingHom.id (ZMod 3)) 0 (hden 0) (hden 5)]
    apply hev_ne 0
    linear_combination -hev3 + hsub0
  have hab_add :
      RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 3) +
        RatFunc.eval (RingHom.id (ZMod 3)) 0 (x 5) ≠ 0 := by
    have heq_x1 : x 1 = x 3 + x 5 := by linear_combination hx1_eq
    have hev1 := hev_ne 1
    rw [heq_x1, RatFunc.eval_add (RingHom.id (ZMod 3)) 0 (hden 3) (hden 5)] at hev1
    exact hev1
  exact no_unit_pair_zmod3 _ _ (hev_ne 3) (hev_ne 5) hab_sub hab_add

/-- **Restoration over the Quadratic Residue Extension $\mathbb{F}_9(t)$**: passing from
$\mathbb{F}_3(t)$ to $\mathbb{F}_9(t)$ (`RatFunc (GaloisField 3 2)`) restores
$0 \in \mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$. -/
theorem zero_mem_tropValImage_ker_taberaCounterexample_gf9 :
    (0 : Fin 6 → ℝ) ∈ (RatFunc.adicXAddValuation (GaloisField 3 2)).tropValImage
      (LinearMap.ker (taberaCounterexampleMatrixOver (RatFunc (GaloisField 3 2))).mulVecLin :
        Set (Fin 6 → RatFunc (GaloisField 3 2))) := by
  classical
  let F9 := GaloisField 3 2
  have hnat9 : Nat.card F9 = 9 := by
    rw [GaloisField.card 3 2 (by decide)]
    norm_num
  have hfin9 : Finite F9 := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype F9 := Fintype.ofFinite F9
  have hcard9 : Fintype.card F9 = 9 := by
    rw [Fintype.card_eq_nat_card, hnat9]
  let S3 : Finset F9 := {0, 1, -1}
  have hcard_le : S3.card ≤ 3 := by
    have h1 : S3.card ≤ ({1, -1} : Finset F9).card + 1 := Finset.card_insert_le 0 {1, -1}
    have h2 : ({1, -1} : Finset F9).card ≤ ({(-1 : F9)} : Finset F9).card + 1 :=
      Finset.card_insert_le 1 {-1}
    simp at h2
    omega
  have hex_α : ∃ α : F9, α ∉ S3 := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ S3 := fun x _ ↦ hall x
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ, hcard9] at hle
    omega
  rcases hex_α with ⟨α, hα⟩
  have hα0 : α ≠ 0 := fun h ↦ hα (by simp [S3, h])
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hα (by simp [S3, h])
  have hαm1 : α + 1 ≠ 0 := by
    intro h
    apply hα
    have heq : α = -1 := eq_neg_of_add_eq_zero_left h
    simp [S3, heq]
  let cVec : Fin 6 → F9 := ![α - 1, α + 1, -α, α, -1, 1]
  have hcVec_ne : ∀ i : Fin 6, cVec i ≠ 0 := by
    intro i
    fin_cases i
    · exact hα1
    · exact hαm1
    · exact neg_ne_zero.mpr hα0
    · exact hα0
    · exact neg_ne_zero.mpr one_ne_zero
    · exact one_ne_zero
  let x : Fin 6 → RatFunc F9 := fun i ↦ RatFunc.C (cVec i)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext a
    have hcast_map : ∀ z : ℤ,
        (z : RatFunc F9) = RatFunc.C (z : F9) :=
      fun z ↦ (map_intCast (RatFunc.C : F9 →+* RatFunc F9) z).symm
    fin_cases a <;>
    · simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        taberaCounterexampleMatrixOver_apply, taberaCounterexampleMatrix,
        taberaCounterexampleRow, Matrix.of_apply, Fin.isValue, Pi.zero_apply, x]
      simp only [hcast_map, ← map_mul, ← map_add]
      rw [← (RatFunc.C : F9 →+* RatFunc F9).map_zero]
      congr 1
      simp only [cVec, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  · intro i h0
    exact hcVec_ne i
      (RatFunc.C_injective (h0.trans (RatFunc.C : F9 →+* RatFunc F9).map_zero.symm))
  · intro i
    rw [Pi.zero_apply, WithTop.coe_zero]
    exact RatFunc.adicXAddValuation_C_of_ne_zero (hcVec_ne i)

/-- **Tabera's Finite-Residue Counterexample Summary**: `Matrix.taberaCounterexampleMatrix` has
full row rank $4$, satisfies $0 \in \mathcal{T}_{v_t}(I(\mathrm{rowspan}(M_{\mathrm{ce}})))$ and
$0 \notin \mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$ over $\mathbb{F}_3(t)$, and satisfies
$0 \in \mathrm{trop}_{v_t}(\ker M_{\mathrm{ce}})$ over $\mathbb{F}_9(t)$. -/
theorem tabera_finite_residue_counterexample :
    (taberaCounterexampleMatrixOver (RatFunc (ZMod 3))).rank = 4 ∧
    (0 : Fin 6 → ℝ) ∈ (RatFunc.adicXAddValuation (ZMod 3)).valuedIdealTropLocus
      (Submodule.linearIdeal
        (taberaCounterexampleMatrixOver (RatFunc (ZMod 3))).rowspanSubmodule) ∧
    (0 : Fin 6 → ℝ) ∉ (RatFunc.adicXAddValuation (ZMod 3)).tropValImage
      (LinearMap.ker (taberaCounterexampleMatrixOver (RatFunc (ZMod 3))).mulVecLin :
        Set (Fin 6 → RatFunc (ZMod 3))) ∧
    (0 : Fin 6 → ℝ) ∈ (RatFunc.adicXAddValuation (GaloisField 3 2)).tropValImage
      (LinearMap.ker (taberaCounterexampleMatrixOver (RatFunc (GaloisField 3 2))).mulVecLin :
        Set (Fin 6 → RatFunc (GaloisField 3 2))) :=
  ⟨rank_taberaCounterexampleMatrix _,
   zero_mem_valuedIdealTropLocus_taberaCounterexample_zmod3,
   zero_notMem_tropValImage_ker_taberaCounterexample_zmod3,
   zero_mem_tropValImage_ker_taberaCounterexample_gf9⟩

/-- Positive non-vacuity witness for `Matrix.orderedMaxMinorDet` on the $4 \times 4$ identity
submatrix on columns $\{0, 1, 2, 4\}$ over $\mathbb{Z}$. -/
theorem orderedMaxMinorDet_taberaCounterexample_first_four :
    let J : Finset (Fin 6) := {0, 1, 2, 4}
    ∃ hJ : J.card = 4, taberaCounterexampleMatrix.orderedMaxMinorDet J hJ = 1 := by
  intro J
  have hJ : J.card = 4 := by decide
  refine ⟨hJ, ?_⟩
  rw [orderedMaxMinorDet_def]
  have heq : (taberaCounterexampleMatrix.orderedColSubmatrix J).submatrix id (finCongr hJ.symm) =
      1 := by
    ext a b
    have h_emb : J.orderEmbOfFin hJ b = (![0, 1, 2, 4] : Fin 4 → Fin 6) b :=
      congr_fun (Finset.orderEmbOfFin_unique (f := (![0, 1, 2, 4] : Fin 4 → Fin 6)) hJ
        (fun x ↦ by fin_cases x <;> decide)
        (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢)).symm b
    rw [Matrix.submatrix_apply, id_eq, orderedColSubmatrix_apply_finCongr _ hJ, h_emb]
    fin_cases a <;> fin_cases b <;> decide
  rw [heq, Matrix.det_one]

/-- Negative non-tautology witness for `Matrix.orderedMaxMinorDet`: columns $\{0, 1, 2, 3\}$ of
`Matrix.taberaCounterexampleMatrix` have vanishing row $3$, hence determinant $0$. -/
theorem orderedMaxMinorDet_taberaCounterexample_zero :
    let J : Finset (Fin 6) := {0, 1, 2, 3}
    ∃ hJ : J.card = 4, taberaCounterexampleMatrix.orderedMaxMinorDet J hJ = 0 := by
  intro J
  have hJ : J.card = 4 := by decide
  refine ⟨hJ, ?_⟩
  rw [orderedMaxMinorDet_def]
  apply Matrix.det_eq_zero_of_row_eq_zero 3
  intro b
  have h_emb : J.orderEmbOfFin hJ b = (![0, 1, 2, 3] : Fin 4 → Fin 6) b :=
    congr_fun (Finset.orderEmbOfFin_unique (f := (![0, 1, 2, 3] : Fin 4 → Fin 6)) hJ
      (fun x ↦ by fin_cases x <;> decide)
      (fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp at hxy ⊢)).symm b
  rw [Matrix.submatrix_apply, id_eq, orderedColSubmatrix_apply_finCongr _ hJ, h_emb]
  fin_cases b <;> decide

end TaberaCounterexample

end Matrix
