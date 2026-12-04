module

public import PaperLib.RingTheory.AlgebraTower.GelfandKirillovBergmanGap.GelfandKirillovDimension
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.Field.ZMod

import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
import PaperLib.RingTheory.WeylAlgebra.Simplicity
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bergman's Gap Theorem, Polynomial Extensions, and Weyl Algebra GK Dimension

Establishes $\mathrm{GKdim}_k(A[X]) = \mathrm{GKdim}_k(A) + 1$ for nontrivial $k$-algebras over
canonical `Algebra.gkDim`, Bergman's combinatorial lemma for factor-closed languages, Bergman's
gap theorem ruling out $\mathrm{GKdim}_k(A) \in (0, 1) \cup (1, 2)$ for finitely generated algebras
over a field, and $\mathrm{GKdim}_k(W_m(k)) = 2m$ in arbitrary characteristic (plus separating
witnesses at dimensions $0, 1, 2$), using standard Lean axioms.

## Main declarations

- **Polynomial extension**: `gkDim_polynomial_le`, `gkDim_polynomial`.
- **Factor-closed languages & Bergman's combinatorial lemma**: `IsFactorClosed`,
  `isFactorClosed_def`, `isFactorClosed_iff`, `factorLayer`, `factorLayer_def`,
  `mem_factorLayer_iff`, `factorComplexity`, `factorComplexity_def`,
  `isFactorClosed_bounded_of_complexity_le`.
- **Bergman's gap theorem**: `gkDim_eq_zero_or_one_le_of_finiteType`,
  `gkDim_le_one_or_two_le_of_finiteType`, `bergmanGapTheorem_noGKDimStrictlyBetween_1_2`.
- **Weyl algebras & witnesses**: `gkDim_weylAlgebra_fin`, `gkDim_weylAlgebra_unit`,
  `weylAlgebraA1_gkDimensionTwo_witness`, `bergmanGap_witnesses`.
-/

public section

namespace RingTheory.GKRegevGoldie

open scoped Polynomial

/-! ### Private `EReal` `limsup` and finite-dimensional submodule helpers -/

section Helpers

private lemma limsup_log_div_nonneg (f : ℕ → ℕ) : 0 ≤ Filter.limsup
    (fun n : ℕ ↦ ((Real.log (f n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop :=
  Filter.le_limsup_of_frequently_le (Filter.Eventually.of_forall fun _ ↦ EReal.coe_nonneg.mpr
    (div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))).frequently
    (by isBoundedDefault)

private lemma natCast_le_rpow_of_log_div_le {u n : ℕ} {r : ℝ} (hn : 1 < n)
    (h : Real.log (u : ℝ) / Real.log (n : ℝ) ≤ r) : (u : ℝ) ≤ (n : ℝ) ^ r := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; have hn_pos := zero_lt_one.trans hn1
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [Nat.cast_zero]; exact (Real.rpow_pos_of_pos hn_pos _).le
  · have h1 := (div_le_iff₀ (Real.log_pos hn1)).mp h; rw [← Real.log_rpow hn_pos] at h1
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0))
      (Real.rpow_pos_of_pos hn_pos _)).mp h1

private lemma log_div_le_of_le_const_mul_rpow {u n : ℕ} {K r : ℝ} (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hn : 1 < n) (h : (u : ℝ) ≤ K * (n : ℝ) ^ r) :
    Real.log (u : ℝ) / Real.log (n : ℝ) ≤ r + Real.log K / Real.log (n : ℝ) := by
  have hn1 : (1 : ℝ) < n := Nat.one_lt_cast.mpr hn; have hlog := Real.log_pos hn1
  rcases eq_or_ne u 0 with rfl | hu0
  · simp [add_nonneg hr (div_nonneg (Real.log_nonneg hK) hlog.le)]
  · have hl := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)) h
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (zero_lt_one.trans hn1) r).ne',
      Real.log_rpow (zero_lt_one.trans hn1)] at hl
    rw [add_comm r, ← mul_div_cancel_right₀ r hlog.ne', ← add_div]
    exact div_le_div_of_nonneg_right hl hlog.le

private lemma limsup_log_div_le_of_rpow {a : ℕ → ℕ} {L : EReal} (hL0 : 0 ≤ L)
    (h : ∀ r : ℝ, 0 ≤ r → L < (r : EReal) →
      ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ K * (n : ℝ) ^ r) :
    Filter.limsup (fun n ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop ≤ L := by
  cases hL : L with
  | top => exact le_top
  | bot => exact absurd (hL ▸ hL0) (not_le_of_gt EReal.bot_lt_zero)
  | coe r₀ =>
    have hr₀ : 0 ≤ r₀ := EReal.coe_nonneg.mp (hL ▸ hL0); refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨s, hsr, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨K, hK1, hev⟩ := h (r₀ + (s - r₀) / 2)
      (by linarith [sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsr)])
      (hL ▸ EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hsr]))
    have hdivK := (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop) : Filter.Tendsto (fun n : ℕ ↦ Real.log K / Real.log (n : ℝ))
        Filter.atTop (nhds 0)).eventually
      (Iio_mem_nhds (half_pos (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsr))))
    refine not_le_of_gt hs_lt <| Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev, hdivK, Filter.eventually_ge_atTop 2] with n han hKn _
    exact EReal.coe_le_coe <| by
      linarith [log_div_le_of_le_const_mul_rpow hK1
        (by linarith [sub_pos.mpr (EReal.coe_lt_coe_iff.mp hsr)]) (by omega) han]

private lemma eventually_log_div_lt {b : ℕ → ℕ} {r : ℝ}
    (hlt : Filter.limsup (fun n ↦ ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
      Filter.atTop < (r : EReal)) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.log (b n : ℝ) / Real.log (n : ℝ) ≤ r :=
  (Filter.eventually_lt_of_limsup_lt hlt (by isBoundedDefault)).mono
    fun _ hn ↦ (EReal.coe_lt_coe_iff.mp hn).le

private lemma limsup_log_div_le_add_one {a b : ℕ → ℕ} {d : ℕ}
    (hle : ∀ n : ℕ, 1 ≤ n → a n ≤ (d * n + 1) * b n) :
    Filter.limsup (fun n ↦ ((Real.log (a n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal)) Filter.atTop ≤
      Filter.limsup (fun n ↦ ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop + 1 := by
  set LB := Filter.limsup (fun n ↦ ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
    Filter.atTop
  cases hLB : LB with
  | top => exact le_top
  | bot => exact absurd (hLB ▸ limsup_log_div_nonneg b) (not_le_of_gt EReal.bot_lt_zero)
  | coe r₀ =>
    have hr₀ : 0 ≤ r₀ := EReal.coe_nonneg.mp (hLB ▸ limsup_log_div_nonneg b)
    rw [show ((r₀ : ℝ) : EReal) + 1 = ((r₀ + 1 : ℝ) : EReal) by norm_cast]
    refine limsup_log_div_le_of_rpow (EReal.coe_nonneg.mpr (by linarith)) fun r _ hlt ↦
      ⟨(d : ℝ) + 1, by linarith, ?_⟩
    have hrb : LB < ((r - 1 : ℝ) : EReal) :=
      hLB ▸ EReal.coe_lt_coe_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hlt])
    filter_upwards [eventually_log_div_lt hrb, Filter.eventually_ge_atTop 2] with n hbn _
    have hnat : (a n : ℝ) ≤ ((d : ℝ) * n + 1) * b n := by exact_mod_cast hle n (by omega)
    have hdn : (d : ℝ) * n + 1 ≤ (d + 1 : ℝ) * n := by
      nlinarith [Nat.one_le_cast (α := ℝ).mpr (by omega : 1 ≤ n)]
    have hpow : (n : ℝ) * (n : ℝ) ^ (r - 1) = (n : ℝ) ^ r := by
      rw [mul_comm, ← Real.rpow_add_one (by positivity), sub_add_cancel]
    exact (hnat.trans (mul_le_mul_of_nonneg_right hdn (Nat.cast_nonneg _))).trans <|
      (mul_le_mul_of_nonneg_left (natCast_le_rpow_of_log_div_le (by omega) hbn)
        (by positivity)).trans_eq (by rw [mul_assoc, hpow])

private lemma limsup_log_div_add_one_le {a b : ℕ → ℕ} (ha : ∀ m : ℕ, 1 ≤ a m)
    (hle : ∀ m : ℕ, (m + 1) * a m ≤ b (2 * m)) :
    Filter.limsup (fun m ↦ ((Real.log (a m : ℝ) / Real.log (m : ℝ) : ℝ) : EReal))
        Filter.atTop + 1 ≤
      Filter.limsup (fun n ↦ ((Real.log (b n : ℝ) / Real.log (n : ℝ) : ℝ) : EReal))
        Filter.atTop := by
  set LA := Filter.limsup (fun m ↦ ((Real.log (a m : ℝ) / Real.log (m : ℝ) : ℝ) : EReal))
    Filter.atTop
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨s, hLB_lt, hs_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  obtain ⟨s', hs_lt_s', hs'_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hs_lt
  have hss' : 0 < s' - s := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs_lt_s')
  have ht_lt : ((s' - 1 : ℝ) : EReal) < LA := lt_of_not_ge fun hle' ↦ not_le_of_gt hs'_lt <|
    (add_le_add hle' le_rfl).trans_eq (by norm_cast; ring)
  obtain ⟨m, hfm, hm_b, hme, hm2⟩ := ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault)
    ht_lt).and_eventually (((Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ _ ↦ by omega⟩ :
      Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop).eventually
        (eventually_log_div_lt hLB_lt)).and (((Filter.Tendsto.const_mul_atTop hss'
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
            (Filter.eventually_ge_atTop (s * Real.log 2))).and
              (Filter.eventually_ge_atTop 2)))).exists
  have hlogm := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < m))
  have hlog2m := Real.log_pos (Nat.one_lt_cast.mpr (by omega : 1 < 2 * m))
  have ht_mul := (lt_div_iff₀ hlogm).mp (EReal.coe_lt_coe_iff.mp hfm)
  have hlogm_lt := Real.log_lt_log (by positivity) (by norm_cast; omega : (m : ℝ) < m + 1)
  have hlog_mul : Real.log ((m : ℝ) + 1) + Real.log (a m : ℝ) ≤ Real.log (b (2 * m) : ℝ) := by
    rw [← Real.log_mul (by positivity) (Nat.cast_pos.mpr (ha m)).ne']
    exact Real.log_le_log (mul_pos (by positivity) (Nat.cast_pos.mpr (ha m)))
      (by exact_mod_cast hle m)
  have hb_le := (div_le_iff₀ hlog2m).mp hm_b
  change s * Real.log 2 ≤ (s' - s) * Real.log (m : ℝ) at hme
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)] at hb_le
  linarith

private lemma pow_le_pow_of_one_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {V : Submodule k A} (h1 : (1 : A) ∈ V) {m n : ℕ} (hmn : m ≤ n) : V ^ m ≤ V ^ n :=
  pow_le_pow_right' (Submodule.one_le.mpr h1) hmn

end Helpers

/-! ### 1. Polynomial Extension Theorem -/

section PolynomialExtension

open Polynomial

private lemma poly_pow_coeff_mem {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {W : Submodule k A[X]} {V : Submodule k A} {d : ℕ}
    (hW_deg : ∀ p ∈ W, ∀ i : ℕ, d < i → p.coeff i = 0)
    (hW_coeff : ∀ p ∈ W, ∀ i : ℕ, p.coeff i ∈ V) : ∀ n : ℕ, ∀ q ∈ W ^ n,
      (∀ i : ℕ, d * n < i → q.coeff i = 0) ∧ (∀ i : ℕ, q.coeff i ∈ V ^ n)
  | 0, q, hq => by
    rw [pow_zero, Submodule.mem_one] at hq; obtain ⟨r, rfl⟩ := hq; rw [algebraMap_apply]
    refine ⟨fun _ hi ↦ coeff_C_of_ne_zero (by omega), fun i ↦ ?_⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [coeff_C_zero, pow_zero, Submodule.mem_one]; exact ⟨r, rfl⟩
    · rw [coeff_C_of_ne_zero hi0]; exact (V ^ 0).zero_mem
  | n + 1, q, hq => by
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun p hp g hg ↦ ?_) (fun _ _ hx hy ↦
      ⟨fun i hi ↦ by rw [coeff_add, hx.1 i hi, hy.1 i hi, add_zero],
       fun i ↦ by rw [coeff_add]; exact (V ^ (n + 1)).add_mem (hx.2 i) (hy.2 i)⟩)
    obtain ⟨hp_deg, hp_c⟩ := poly_pow_coeff_mem hW_deg hW_coeff n p hp
    refine ⟨fun i hi ↦ ?_, fun i ↦ ?_⟩
    · rw [coeff_mul]; refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have := Finset.mem_antidiagonal.mp hxy
      by_cases h1 : d * n < xy.1
      · rw [hp_deg xy.1 h1, zero_mul]
      · rw [hW_deg g hg xy.2 (by rw [Nat.mul_succ] at hi; omega), mul_zero]
    · rw [coeff_mul, pow_succ]
      exact Submodule.sum_mem _ fun xy _ ↦ Submodule.mul_mem_mul (hp_c _) (hW_coeff _ hg _)

/-- **Polynomial extension upper bound**: for any field $k$ and associative unital $k$-algebra
$A$, $\mathrm{GKdim}_k(A[X]) \le \mathrm{GKdim}_k(A) + 1$. -/
theorem gkDim_polynomial_le (k A : Type*) [Field k] [Ring A] [Algebra k A] :
    Algebra.gkDim k A[X] ≤ Algebra.gkDim k A + 1 := by
  classical
  refine Algebra.gkDim_le_iff.mpr fun W hW _ ↦ ?_
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hW; let d : ℕ := s.sup natDegree
  let coeffSet : Finset A := s.biUnion fun p ↦ (Finset.range (d + 1)).image p.coeff
  let V : Submodule k A := Submodule.span k (insert (1 : A) (coeffSet : Set A))
  have hV_fin : Module.Finite k V :=
    Module.Finite.span_of_finite k (Set.Finite.insert _ coeffSet.finite_toSet)
  have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hW_prop : ∀ p ∈ W, (∀ i : ℕ, d < i → p.coeff i = 0) ∧ (∀ i : ℕ, p.coeff i ∈ V) := by
    intro p hp; rw [← hs] at hp; induction hp using Submodule.span_induction with
    | mem g hg =>
      have hnat : g.natDegree ≤ d := Finset.le_sup (Finset.mem_coe.mp hg)
      refine ⟨fun i hi ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hnat hi), fun i ↦ ?_⟩
      by_cases hid : i < d + 1
      · exact Submodule.subset_span <| Set.mem_insert_of_mem _ <| Finset.mem_coe.mpr <|
          Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hid)⟩
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact V.zero_mem
    | zero => simp
    | add _ _ _ _ ihx ihy =>
      exact ⟨fun i hi ↦ by rw [coeff_add, ihx.1 i hi, ihy.1 i hi, add_zero],
        fun i ↦ by rw [coeff_add]; exact V.add_mem (ihx.2 i) (ihy.2 i)⟩
    | smul c _ _ ih =>
      exact ⟨fun i hi ↦ by rw [AddMonoidAlgebra.coeff_smul_apply, ih.1 i hi, smul_zero],
        fun i ↦ by rw [AddMonoidAlgebra.coeff_smul_apply]; exact V.smul_mem c (ih.2 i)⟩
  have hfin_le : ∀ n : ℕ, 1 ≤ n →
      Module.finrank k ↑(W ^ n) ≤ (d * n + 1) * Module.finrank k ↑(V ^ n) := fun n _ ↦ by
    have hVn_fin := Algebra.finite_pow hV_fin n
    let mem := poly_pow_coeff_mem (fun p hp ↦ (hW_prop p hp).1) (fun p hp ↦ (hW_prop p hp).2) n
    let φ : ↑(W ^ n) →ₗ[k] (Fin (d * n + 1) → ↑(V ^ n)) :=
      { toFun := fun q j ↦ ⟨q.1.coeff j.1, (mem q.1 q.2).2 j.1⟩
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
    have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| by
      ext i; change x.1.coeff i = y.1.coeff i
      by_cases hi : i < d * n + 1
      · exact congrArg Subtype.val (congrFun hxy ⟨i, hi⟩)
      · exact ((mem x.1 x.2).1 i (by omega)).trans ((mem y.1 y.2).1 i (by omega)).symm
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hle
  exact (show Algebra.subspacePowGrowth k W ≤ Algebra.subspacePowGrowth k V + 1 by
    rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]
    exact limsup_log_div_le_add_one hfin_le).trans
    (add_le_add (Algebra.subspacePowGrowth_le_gkDim hV_fin h1V) le_rfl)

/-- **Polynomial extension equality**: for any field $k$ and nontrivial associative unital
$k$-algebra $A$, $\mathrm{GKdim}_k(A[X]) = \mathrm{GKdim}_k(A) + 1$. -/
theorem gkDim_polynomial (k A : Type*) [Field k] [Ring A] [Algebra k A] [Nontrivial A] :
    Algebra.gkDim k A[X] = Algebra.gkDim k A + 1 := by
  refine le_antisymm (gkDim_polynomial_le k A) ?_
  have hsub : ∀ V : Submodule k A, Module.Finite k V → (1 : A) ∈ V →
      Algebra.subspacePowGrowth k V + 1 ≤ Algebra.gkDim k A[X] := fun V hV h1V ↦ by
    let W : Submodule k A[X] :=
      V.map (CAlgHom (R := k) (A := A)).toLinearMap ⊔ Submodule.span k {(X : A[X])}
    have hW_fin : Module.Finite k W := Module.Finite.of_fg (Submodule.FG.sup
      ((Module.Finite.iff_fg.mp hV).map _) (Submodule.fg_span (Set.finite_singleton _)))
    have h1W : (1 : A[X]) ∈ W := Submodule.mem_sup_left ⟨1, h1V, by simp [CAlgHom_apply]⟩
    have hmem_pow : ∀ m : ℕ, ∀ f : Fin (m + 1) → ↑(V ^ m),
        (∑ j : Fin (m + 1), C (f j).1 * X ^ j.1) ∈ W ^ (2 * m) := fun m f ↦
      Submodule.sum_mem _ fun j _ ↦ by
        rw [two_mul, pow_add]
        exact Submodule.mul_mem_mul (pow_le_pow_left' (le_sup_left : _ ≤ W) m
          (by rw [← Submodule.map_pow]; exact Submodule.mem_map_of_mem (f j).2))
          (pow_le_pow_of_one_mem h1W (Nat.lt_succ_iff.mp j.2)
            (Submodule.pow_mem_pow W (Submodule.mem_sup_right (Submodule.subset_span rfl)) j.1))
    have hfin_le : ∀ m : ℕ, (m + 1) * Module.finrank k ↑(V ^ m) ≤
        Module.finrank k ↑(W ^ (2 * m)) := fun m ↦ by
      have hVm_fin := Algebra.finite_pow hV m; have hW2m_fin := Algebra.finite_pow hW_fin (2 * m)
      let ψ : (Fin (m + 1) → ↑(V ^ m)) →ₗ[k] ↑(W ^ (2 * m)) :=
        { toFun := fun f ↦ ⟨∑ j : Fin (m + 1), C (f j).1 * X ^ j.1, hmem_pow m f⟩
          map_add' := fun _ _ ↦ Subtype.ext (by
            simp [Pi.add_apply, add_mul, Finset.sum_add_distrib])
          map_smul' := fun c _ ↦ Subtype.ext <| by
            simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← CAlgHom_apply (R := k) (A := A), map_smul, CAlgHom_apply, smul_mul_assoc] }
      have hψ_inj : Function.Injective ψ := fun f g hfg ↦ funext fun i ↦ by
        have hcoeff := congrArg (fun p : ↑(W ^ (2 * m)) ↦ p.1.coeff i.1) hfg
        change (∑ j : Fin (m + 1), C (f j).1 * X ^ j.1).coeff i.1 =
          (∑ j : Fin (m + 1), C (g j).1 * X ^ j.1).coeff i.1 at hcoeff
        simp only [← lcoeff_apply, map_sum] at hcoeff
        simp only [lcoeff_apply, coeff_C_mul_X_pow, Fin.val_inj,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoeff
        exact Subtype.ext hcoeff
      have hle := LinearMap.finrank_le_finrank_of_injective hψ_inj
      rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hle
    refine le_trans (by
      rw [Algebra.subspacePowGrowth_def, Algebra.subspacePowGrowth_def]
      exact limsup_log_div_add_one_le (Algebra.one_le_finrank_pow hV h1V) hfin_le)
      (Algebra.subspacePowGrowth_le_gkDim hW_fin h1W)
  cases hgk : Algebra.gkDim k A[X] with
  | top => exact le_top
  | bot => exact absurd (hgk ▸ Algebra.gkDim_nonneg k A[X]) (not_le_of_gt EReal.bot_lt_zero)
  | coe c =>
    have hle_c1 : Algebra.gkDim k A ≤ ((c - 1 : ℝ) : EReal) :=
      Algebra.gkDim_le_iff.mpr fun V hV h1V ↦ by
        have hV1 := hsub V hV h1V; rw [hgk] at hV1
        cases hsp : Algebra.subspacePowGrowth k V with
        | top =>
          rw [hsp, ← EReal.coe_one, EReal.top_add_of_ne_bot (EReal.coe_ne_bot 1)] at hV1
          exact absurd hV1 (not_le_of_gt (EReal.coe_lt_top c))
        | bot => exact bot_le
        | coe r =>
          rw [hsp, show (r : EReal) + 1 = ((r + 1 : ℝ) : EReal) by norm_cast] at hV1
          exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp hV1])
    exact (add_le_add hle_c1 le_rfl).trans_eq (by norm_cast; ring)

end PolynomialExtension

/-! ### 2. Factor-Closed Languages and Bergman's Combinatorial Lemma -/

section FactorClosedComplexity

/-- A set of finite words `L : Set (List α)` is *factor-closed* if every contiguous subword of
any word in `L` also belongs to `L`. -/
@[expose] def IsFactorClosed {α : Type*} (L : Set (List α)) : Prop :=
  ∀ u v w : List α, u ++ v ++ w ∈ L → v ∈ L

/-- Definitional unfolding of `IsFactorClosed`. -/
theorem isFactorClosed_def {α : Type*} (L : Set (List α)) :
    IsFactorClosed L = (∀ u v w : List α, u ++ v ++ w ∈ L → v ∈ L) := rfl

/-- Characterization of `IsFactorClosed L`. -/
@[simp, grind =] theorem isFactorClosed_iff {α : Type*} {L : Set (List α)} :
    IsFactorClosed L ↔ ∀ u v w : List α, u ++ v ++ w ∈ L → v ∈ L := Iff.rfl

/-- The layer `factorLayer L n` of words in `L` of exact length `n`. -/
@[expose] def factorLayer {α : Type*} (L : Set (List α)) (n : ℕ) : Set (List α) :=
  {w ∈ L | w.length = n}

/-- Definitional unfolding of `factorLayer`. -/
theorem factorLayer_def {α : Type*} (L : Set (List α)) (n : ℕ) :
    factorLayer L n = {w ∈ L | w.length = n} := rfl

/-- Membership characterization for `factorLayer L n`. -/
@[simp, grind =] theorem mem_factorLayer_iff {α : Type*} {L : Set (List α)} {n : ℕ}
    {w : List α} : w ∈ factorLayer L n ↔ w ∈ L ∧ w.length = n := Iff.rfl

/-- Subword layer complexity `factorComplexity L n = (factorLayer L n).ncard`. -/
@[expose] noncomputable def factorComplexity {α : Type*} (L : Set (List α)) (n : ℕ) : ℕ :=
  (factorLayer L n).ncard

/-- Definitional unfolding of `factorComplexity`. -/
theorem factorComplexity_def {α : Type*} (L : Set (List α)) (n : ℕ) :
    factorComplexity L n = (factorLayer L n).ncard := rfl

private lemma list_getElem_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) (i : ℕ)
    (hi₁ : i < l₁.length) (hi₂ : i < l₂.length) : l₁[i]'hi₁ = l₂[i]'hi₂ := by subst h; rfl

private lemma factorLayer_finite {α : Type*} [Finite α] (L : Set (List α)) (n : ℕ) :
    (factorLayer L n).Finite :=
  (Set.finite_range (List.ofFn : (Fin n → α) → List α)).subset fun u hu ↦
    ⟨fun i : Fin n ↦ u[i.1]'(by rw [(mem_factorLayer_iff.mp hu).2]; exact i.2),
      List.ext_getElem (by simp [(mem_factorLayer_iff.mp hu).2]) fun _ _ _ ↦ by simp⟩

private def deBruijnEdge {α : Type*} (S : Set (List α)) (m : ℕ) (u v : List α) : Prop :=
  u ∈ S ∧ v ∈ S ∧ u.drop 1 = v.take (m - 1)

private def isCycleAt {α : Type*} (S : Set (List α)) (m : ℕ) (u : List α) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∃ c : ℕ → List α, c 0 = u ∧ c q = u ∧
    ∀ j < q, deBruijnEdge S m (c j) (c (j + 1))

private def biSlice {α : Type*} (z : ℤ → α) (i : ℤ) (n : ℕ) : List α :=
  List.ofFn fun k : Fin n ↦ z (i + (k : ℤ))

private lemma biSlice_take {α : Type*} (z : ℤ → α) (i : ℤ) (k : ℕ) :
    (biSlice z i (k + 1)).take k = biSlice z i k :=
  List.ext_getElem (by simp [biSlice]) fun _ _ _ ↦ by
    simp only [biSlice, List.getElem_take, List.getElem_ofFn]

private lemma biSlice_drop_one {α : Type*} (z : ℤ → α) (i : ℤ) (k : ℕ) :
    (biSlice z i (k + 1)).drop 1 = biSlice z (i + 1) k :=
  List.ext_getElem (by simp [biSlice]) fun _ _ _ ↦ by
    simp only [biSlice, List.getElem_drop, List.getElem_ofFn, Nat.cast_add, Nat.cast_one]
    congr 1; ring

private lemma biInfinite_periodic_of_complexity_le {α : Type*} [Finite α] (z : ℤ → α) {m : ℕ}
    (hcomp : (Set.range fun i : ℤ ↦ biSlice z i m).ncard ≤ m) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ i : ℤ, z (i + (p : ℤ)) = z i := by
  classical
  let S (k : ℕ) : Set (List α) := Set.range fun i : ℤ ↦ biSlice z i k
  have hS_fin : ∀ k : ℕ, (S k).Finite := fun k ↦ (Set.finite_range
    (List.ofFn : (Fin k → α) → List α)).subset fun _ ⟨i, hi⟩ ↦ ⟨fun r ↦ z (i + (r : ℤ)), hi⟩
  let c (k : ℕ) : ℕ := (S k).ncard
  have hc0 : c 0 = 1 := by
    have h0 : S 0 = {[]} := Set.ext fun _ ↦ ⟨fun ⟨_, hi⟩ ↦ hi ▸ rfl, fun h ↦ ⟨0, h ▸ rfl⟩⟩
    rw [show c 0 = (S 0).ncard from rfl, h0, Set.ncard_singleton]
  have hmono : ∀ k : ℕ, c k ≤ c (k + 1) := fun k ↦ by
    have him : List.take k '' S (k + 1) = S k := Set.ext fun _ ↦
      ⟨fun ⟨_, ⟨i, rfl⟩, hu⟩ ↦ ⟨i, hu ▸ (biSlice_take z i k).symm⟩,
        fun ⟨i, hi⟩ ↦ ⟨biSlice z i (k + 1), ⟨i, rfl⟩, (biSlice_take z i k).trans hi⟩⟩
    rw [show c k = (S k).ncard from rfl, ← him]; exact Set.ncard_image_le (hS_fin (k + 1))
  obtain ⟨k, _, hck⟩ : ∃ k < m, c (k + 1) = c k := by
    by_contra hno; push Not at hno
    have hge : ∀ k ≤ m, k + 1 ≤ c k := fun k ↦ by
      induction k with
      | zero => intro _; omega
      | succ k ih => intro hk; have := hmono k; have := hno k hk; have := ih (by omega); omega
    have hcm : c m ≤ m := hcomp; have := hge m le_rfl; omega
  have : Finite (S k) := (hS_fin k).to_subtype
  have : Finite (S (k + 1)) := (hS_fin (k + 1)).to_subtype
  let _ := Fintype.ofFinite (S k); let _ := Fintype.ofFinite (S (k + 1))
  have hinj : ∀ f : S (k + 1) → S k, Function.Surjective f → Function.Injective f := fun f hs ↦
    ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs, by
      simp only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hck⟩).1
  let gTake : S (k + 1) → S k := fun ⟨u, hu⟩ ↦
    ⟨u.take k, let ⟨i, hi⟩ := hu; ⟨i, by rw [← hi, biSlice_take]⟩⟩
  have hgTake := hinj gTake fun ⟨_, i, rfl⟩ ↦
    ⟨⟨biSlice z i (k + 1), i, rfl⟩, Subtype.ext (by dsimp only [gTake]; rw [biSlice_take])⟩
  let gDrop : S (k + 1) → S k := fun ⟨u, hu⟩ ↦
    ⟨u.drop 1, let ⟨i, hi⟩ := hu; ⟨i + 1, by rw [← hi, biSlice_drop_one]⟩⟩
  have hgDrop := hinj gDrop fun ⟨_, i, rfl⟩ ↦ ⟨⟨biSlice z (i - 1) (k + 1), i - 1, rfl⟩,
    Subtype.ext (by dsimp only [gDrop]; rw [biSlice_drop_one, sub_add_cancel])⟩
  have hhead : ∀ {a b : ℤ}, biSlice z a (k + 1) = biSlice z b (k + 1) → z a = z b := fun h ↦ by
    simpa only [biSlice, List.getElem_ofFn, Nat.cast_zero, add_zero] using
      list_getElem_eq h 0 (by simp [biSlice]) (by simp [biSlice])
  have hfwd_step : ∀ a b : ℤ, biSlice z a k = biSlice z b k →
      z a = z b ∧ biSlice z (a + 1) k = biSlice z (b + 1) k := fun a b hab ↦ by
    have hsucc := congrArg Subtype.val (@hgTake ⟨biSlice z a (k + 1), a, rfl⟩
      ⟨biSlice z b (k + 1), b, rfl⟩
      (Subtype.ext (by dsimp only [gTake]; rw [biSlice_take, biSlice_take, hab])))
    have hdrop := congrArg (List.drop 1) hsucc; rw [biSlice_drop_one, biSlice_drop_one] at hdrop
    exact ⟨hhead hsucc, hdrop⟩
  have hbwd_step : ∀ a b : ℤ, biSlice z a k = biSlice z b k →
      z (a - 1) = z (b - 1) ∧ biSlice z (a - 1) k = biSlice z (b - 1) k := fun a b hab ↦ by
    have hpred := congrArg Subtype.val (@hgDrop ⟨biSlice z (a - 1) (k + 1), a - 1, rfl⟩
      ⟨biSlice z (b - 1) (k + 1), b - 1, rfl⟩ (Subtype.ext (by
        dsimp only [gDrop]
        rw [biSlice_drop_one, biSlice_drop_one, sub_add_cancel, sub_add_cancel, hab])))
    have htake := congrArg (List.take k) hpred; rw [biSlice_take, biSlice_take] at htake
    exact ⟨hhead hpred, htake⟩
  have hall : ∀ i j : ℤ, biSlice z i k = biSlice z j k → ∀ s : ℤ, z (i + s) = z (j + s) := by
    intro i j hij s
    have hfwd : ∀ n : ℕ, biSlice z (i + (n : ℤ)) k = biSlice z (j + (n : ℤ)) k := fun n ↦ by
      induction n with
      | zero => simpa using hij
      | succ n ih =>
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using (hfwd_step _ _ ih).2
    have hbwd : ∀ n : ℕ, biSlice z (i - (n : ℤ)) k = biSlice z (j - (n : ℤ)) k := fun n ↦ by
      induction n with
      | zero => simpa using hij
      | succ n ih =>
        simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub] using (hbwd_step _ _ ih).2
    rcases le_or_gt 0 s with hs | hs
    · rw [← Int.toNat_of_nonneg hs]; exact (hfwd_step _ _ (hfwd s.toNat)).1
    · have hpred := (hbwd_step _ _ (hbwd ((-s).toNat - 1))).1
      rwa [show i - (((-s).toNat - 1 : ℕ) : ℤ) - 1 = i + s by omega,
        show j - (((-s).toNat - 1 : ℕ) : ℤ) - 1 = j + s by omega] at hpred
  obtain ⟨t₁, t₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (c k + 1) ↦ (⟨biSlice z (t.1 : ℤ) k, t.1, rfl⟩ : S k))
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        change c k < c k + 1; omega)
  wlog hlt : t₁.1 < t₂.1 generalizing t₁ t₂ with H
  · exact H t₂ t₁ hne.symm hfeq.symm ((lt_or_gt_of_ne (Fin.val_ne_of_ne hne)).resolve_left hlt)
  refine ⟨t₂.1 - t₁.1, by omega, fun x ↦ ?_⟩
  have h1 := hall (t₁.1 : ℤ) (t₂.1 : ℤ) (congrArg Subtype.val hfeq) (x - (t₁.1 : ℤ))
  rwa [show (t₁.1 : ℤ) + (x - (t₁.1 : ℤ)) = x by ring,
    show (t₂.1 : ℤ) + (x - (t₁.1 : ℤ)) = x + ((t₂.1 - t₁.1 : ℕ) : ℤ) by omega, eq_comm] at h1

private lemma biSlice_eq_of_walk {α : Type*} {S : Set (List α)} {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ u ∈ S, u.length = m) (U : ℤ → List α) (hUS : ∀ i : ℤ, U i ∈ S)
    (hEdge : ∀ i : ℤ, deBruijnEdge S m (U i) (U (i + 1))) (i : ℤ) :
    biSlice (fun j ↦ (U j)[0]'(by rw [hS _ (hUS j)]; omega)) i m = U i := by
  have hget : ∀ (r : ℕ) (j : ℤ) (_ : r < m),
      (U (j + (r : ℤ)))[0]'(by rw [hS _ (hUS _)]; omega) =
        (U j)[r]'(by rw [hS _ (hUS _)]; omega) :=
    Nat.rec (fun _ _ ↦ by simp) fun r ih j hrm ↦ by
      have hdrop := list_getElem_eq (hEdge j).2.2 r
        (by rw [List.length_drop, hS _ (hUS j)]; omega)
        (by rw [List.length_take, hS _ (hUS _)]; omega)
      simp only [List.getElem_drop, List.getElem_take] at hdrop
      rw [show j + ((r + 1 : ℕ) : ℤ) = j + 1 + (r : ℤ) by push_cast; ring,
        ih (j + 1) (by omega)]
      simpa only [Nat.add_comm 1 r] using hdrop.symm
  refine List.ext_getElem (by simp [biSlice, hS _ (hUS i)]) fun r _ hr₂ ↦ ?_
  simp only [biSlice, List.getElem_ofFn]; exact hget r i (by rwa [← hS _ (hUS i)])

private lemma periodic_agree_all {α : Type*} {z z₁ : ℤ → α} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hz : ∀ i : ℤ, z (i + (p : ℤ)) = z i) (hz₁ : ∀ i : ℤ, z₁ (i + (q : ℤ)) = z₁ i)
    (a : ℤ) (hagree : ∀ i ≤ a, z i = z₁ i) : ∀ i : ℤ, z i = z₁ i := by
  have hz_sub : ∀ (f : ℤ → α) (per : ℕ), (∀ x : ℤ, f (x + (per : ℤ)) = f x) →
      ∀ (t : ℕ) (x : ℤ), f (x - (t : ℤ) * (per : ℤ)) = f x := fun f per hf ↦
    Nat.rec (fun _ ↦ by simp) fun t ih x ↦ by
      rw [← hf (x - ((t + 1 : ℕ) : ℤ) * (per : ℤ)), show x - ((t + 1 : ℕ) : ℤ) * (per : ℤ) +
        (per : ℤ) = x - (t : ℤ) * (per : ℤ) by push_cast; ring]; exact ih x
  intro i; rcases le_or_gt i a with hia | hai
  · exact hagree i hia
  · let t : ℕ := (i - a).toNat; have ht_eq : (t : ℤ) = i - a := Int.toNat_of_nonneg (by omega)
    have hmul : (t : ℤ) ≤ (t : ℤ) * ((p * q : ℕ) : ℤ) :=
      le_mul_of_one_le_right (by omega) (by exact_mod_cast Nat.mul_pos hp hq)
    have hz_eq := hz_sub z p hz (t * q) i; have hz₁_eq := hz_sub z₁ q hz₁ (t * p) i
    have h1 : ((t * q : ℕ) : ℤ) * (p : ℤ) = (t : ℤ) * ((p * q : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((t * p : ℕ) : ℤ) * (q : ℤ) = (t : ℤ) * ((p * q : ℕ) : ℤ) := by push_cast; ring
    rw [h1] at hz_eq; rw [h2] at hz₁_eq; rw [← hz_eq, ← hz₁_eq]; exact hagree _ (by omega)

private lemma periodic_cycle_walk {α : Type*} {S : Set (List α)} {m : ℕ}
    {u : List α} {q : ℕ} (hq : 1 ≤ q) {c : ℕ → List α} (hc0 : c 0 = u) (hcq : c q = u)
    (hEdge : ∀ j < q, deBruijnEdge S m (c j) (c (j + 1))) :
    let c_per : ℤ → List α := fun i ↦ c (i % (q : ℤ)).toNat
    c_per 0 = u ∧ (∀ i : ℤ, c_per (i + (q : ℤ)) = c_per i) ∧
      (∀ i : ℤ, c_per i ∈ S) ∧ ∀ i : ℤ, deBruijnEdge S m (c_per i) (c_per (i + 1)) := by
  intro c_per; have hq0 : (0 : ℤ) < (q : ℤ) := by omega
  have hmod_lt : ∀ i : ℤ, (i % (q : ℤ)).toNat < q := fun i ↦ by
    have := Int.emod_nonneg i hq0.ne'; have := Int.emod_lt_of_pos i hq0; omega
  refine ⟨by simp [c_per, hc0], fun i ↦ by simp [c_per, Int.add_emod_right],
    fun i ↦ (hEdge _ (hmod_lt i)).1, fun i ↦ ?_⟩
  set r : ℕ := (i % (q : ℤ)).toNat; have hr_lt : r < q := hmod_lt i
  have hr_eq : (r : ℤ) = i % (q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg i hq0.ne')
  have hstep_mod : (i + 1) % (q : ℤ) = ((r : ℤ) + 1) % (q : ℤ) := by
    rw [Int.add_emod, ← hr_eq]
    conv_rhs => rw [Int.add_emod, Int.emod_eq_of_lt (Nat.cast_nonneg r) (by omega)]
  change deBruijnEdge S m (c r) (c ((i + 1) % (q : ℤ)).toNat)
  by_cases hr1 : r + 1 < q
  · rw [show (i + 1) % (q : ℤ) = ((r + 1 : ℕ) : ℤ) by
      rw [hstep_mod, Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl,
      Int.toNat_natCast]; exact hEdge r hr_lt
  · rw [show (i + 1) % (q : ℤ) = 0 by
      rw [hstep_mod, show (r : ℤ) + 1 = (q : ℤ) by omega, Int.emod_self],
      Int.toNat_zero, hc0, ← hcq, ← show r + 1 = q by omega]; exact hEdge r hr_lt

private lemma walk_middle_forced_by_cycle {α : Type*} [Finite α]
    {S : Set (List α)} {m : ℕ} (hm : 1 ≤ m) (hS : ∀ u ∈ S, u.length = m) (hS_fin : S.Finite)
    (hS_card : S.ncard ≤ m) {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k)
    (u : ℕ → List α) (hu_mem : ∀ j ≤ k, u j ∈ S)
    (hu_edge : ∀ j < k, deBruijnEdge S m (u j) (u (j + 1)))
    {q₁ : ℕ} (hq₁ : 1 ≤ q₁) {c₁ : ℕ → List α} (hc₁0 : c₁ 0 = u a) (hc₁q : c₁ q₁ = u a)
    (hc₁_edge : ∀ j < q₁, deBruijnEdge S m (c₁ j) (c₁ (j + 1)))
    (hb_cyc : isCycleAt S m (u b)) :
    ∀ i : ℕ, a ≤ i → i ≤ b → u i = c₁ ((i - a) % q₁) := by
  classical
  obtain ⟨q₂, hq₂, c₂, hc₂0, hc₂q, hc₂_edge⟩ := hb_cyc
  let c₁_per : ℤ → List α := fun i ↦ c₁ ((i - (a : ℤ)) % (q₁ : ℤ)).toNat
  let c₂_per : ℤ → List α := fun i ↦ c₂ ((i - (b : ℤ)) % (q₂ : ℤ)).toNat
  obtain ⟨hc₁_0, _, hc₁_mem, hc₁_pedge⟩ := periodic_cycle_walk hq₁ hc₁0 hc₁q hc₁_edge
  obtain ⟨hc₂_0, _, hc₂_mem, hc₂_pedge⟩ := periodic_cycle_walk hq₂ hc₂0 hc₂q hc₂_edge
  let U : ℤ → List α := fun i ↦
    if i ≤ (a : ℤ) then c₁_per i else if i ≤ (b : ℤ) then u i.toNat else c₂_per i
  have hU_le : ∀ i ≤ (a : ℤ), U i = c₁_per i := fun i hi ↦ by simp [U, hi]
  have hU_mid : ∀ i : ℤ, (a : ℤ) ≤ i → i ≤ (b : ℤ) → U i = u i.toNat := fun i hia hib ↦ by
    rcases eq_or_lt_of_le hia with rfl | h
    · simp only [U, le_refl, ↓reduceIte, Int.toNat_natCast, c₁_per, sub_self]; exact hc₁_0
    · simp only [U, not_le.mpr h, ↓reduceIte, hib]
  have hU_ge : ∀ i : ℤ, (b : ℤ) ≤ i → U i = c₂_per i := fun i hbi ↦ by
    rcases eq_or_lt_of_le hbi with rfl | h
    · rw [hU_mid (b : ℤ) (by omega) le_rfl, Int.toNat_natCast]; exact hc₂_0.symm.trans (by
        simp [c₂_per])
    · simp only [U, not_le.mpr (by omega : (a : ℤ) < i), ↓reduceIte, not_le.mpr h]
  have hU_mem : ∀ i : ℤ, U i ∈ S := fun i ↦ by
    dsimp only [U]; split_ifs; exacts [hc₁_mem _, hu_mem i.toNat (by omega), hc₂_mem _]
  have hU_edge : ∀ i : ℤ, deBruijnEdge S m (U i) (U (i + 1)) := fun i ↦ by
    by_cases hia : i < (a : ℤ)
    · rw [hU_le i hia.le, hU_le (i + 1) (by omega)]; dsimp only [c₁_per]
      rw [show i + 1 - (a : ℤ) = (i - (a : ℤ)) + 1 by ring]; exact hc₁_pedge _
    · by_cases hib : i < (b : ℤ)
      · rw [hU_mid i (by omega) hib.le, hU_mid (i + 1) (by omega) (by omega),
          show (i + 1).toNat = i.toNat + 1 by omega]; exact hu_edge i.toNat (by omega)
      · rw [hU_ge i (by omega), hU_ge (i + 1) (by omega)]; dsimp only [c₂_per]
        rw [show i + 1 - (b : ℤ) = (i - (b : ℤ)) + 1 by ring]; exact hc₂_pedge _
  let z : ℤ → α := fun i ↦ (U i)[0]'(by rw [hS _ (hU_mem i)]; omega)
  let z₁ : ℤ → α := fun i ↦ (c₁_per i)[0]'(by rw [hS _ (hc₁_mem _)]; omega)
  have hz_slice : ∀ i : ℤ, biSlice z i m = U i := biSlice_eq_of_walk hm hS U hU_mem hU_edge
  have hz₁_slice : ∀ i : ℤ, biSlice z₁ i m = c₁_per i := biSlice_eq_of_walk hm hS c₁_per
    (fun _ ↦ hc₁_mem _) fun j ↦ by
      dsimp only [c₁_per]; rw [show j + 1 - (a : ℤ) = (j - (a : ℤ)) + 1 by ring]; exact hc₁_pedge _
  have hcomp_le : (Set.range fun i : ℤ ↦ biSlice z i m).ncard ≤ m := (Set.ncard_le_ncard
    (by rintro _ ⟨i, rfl⟩; dsimp; rw [hz_slice i]; exact hU_mem i) hS_fin).trans hS_card
  obtain ⟨p, hp_pos, hp⟩ := biInfinite_periodic_of_complexity_le z hcomp_le
  have hz_eq : z = z₁ := funext <| periodic_agree_all hp_pos hq₁ hp
    (fun i ↦ by simp only [z₁, c₁_per,
      show i + (q₁ : ℤ) - (a : ℤ) = (i - (a : ℤ)) + (q₁ : ℤ) by ring, Int.add_emod_right])
    (a : ℤ) fun i hi ↦ by simp only [z, z₁, hU_le i hi]
  intro i hai hib
  have hmid_i := hU_mid (i : ℤ) (by omega) (by omega); rw [Int.toNat_natCast] at hmid_i
  rw [← hmid_i, show U (i : ℤ) = c₁_per (i : ℤ) by
    rw [← hz_slice (i : ℤ), ← hz₁_slice (i : ℤ), hz_eq]]
  simp only [c₁_per, show (i : ℤ) - (a : ℤ) = ((i - a : ℕ) : ℤ) by omega, ← Int.natCast_emod,
    Int.toNat_natCast]

private lemma no_cycle_segment_len_le {α : Type*} {S : Set (List α)} [Finite S] {m : ℕ}
    (hS_card : S.ncard ≤ m) {d : ℕ} (v : ℕ → List α)
    (hv_mem : ∀ j < d, v j ∈ S) (hv_edge : ∀ j, j + 1 < d → deBruijnEdge S m (v j) (v (j + 1)))
    (hv_no_cyc : ∀ j < d, ¬ isCycleAt S m (v j)) : d ≤ m := by
  let _ := Fintype.ofFinite S
  have hlt_ne : ∀ i₁ i₂ : Fin d, i₁.1 < i₂.1 → v i₁.1 ≠ v i₂.1 := fun i₁ i₂ hlt h12 ↦
    hv_no_cyc i₁.1 i₁.2 ⟨i₂.1 - i₁.1, by omega, fun t ↦ v (i₁.1 + t), rfl,
      by dsimp; rw [show i₁.1 + (i₂.1 - i₁.1) = i₂.1 by omega]; exact h12.symm,
      fun t ht ↦ hv_edge (i₁.1 + t) (by omega)⟩
  have hle := Fintype.card_le_of_injective (fun i : Fin d ↦ (⟨v i.1, hv_mem i.1 i.2⟩ : S))
    fun i₁ i₂ h12 ↦ by
      by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact hlt_ne i₁ i₂ hlt (congrArg Subtype.val h12)
      · exact hlt_ne i₂ i₁ hlt (congrArg Subtype.val h12).symm
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hle; exact hle.trans hS_card

/-- **Bergman's combinatorial lemma**: if a factor-closed set `L : Set (List α)` over a finite
alphabet satisfies `factorComplexity L m ≤ m` for some `m ≥ 1`, then `factorComplexity L` is
uniformly bounded. -/
theorem isFactorClosed_bounded_of_complexity_le {α : Type*} [Finite α] {L : Set (List α)}
    (hL : IsFactorClosed L) {m : ℕ} (hm : 1 ≤ m) (hle : factorComplexity L m ≤ m) :
    ∃ B : ℕ, ∀ n : ℕ, factorComplexity L n ≤ B := by
  classical
  let S : Set (List α) := factorLayer L m; have hS_fin : S.Finite := factorLayer_finite L m
  have : Finite S := hS_fin.to_subtype; let _ := Fintype.ofFinite S
  have hS_len : ∀ u ∈ S, u.length = m := fun _ hu ↦ (mem_factorLayer_iff.mp hu).2
  let Pref := Fin (m + 1) × (Fin m → Option S)
  let Cod := Pref ⊕ (Pref × S × Pref); let B₁ : ℕ := Nat.card Cod
  have hbound_ge : ∀ n : ℕ, m ≤ n → factorComplexity L n ≤ B₁ := fun n hn ↦ by
    set k : ℕ := n - m; let win (w : List α) (j : ℕ) : List α := (w.drop j).take m
    have hwin_mem : ∀ w ∈ factorLayer L n, ∀ j ≤ k, win w j ∈ S := fun w hw j hj ↦ by
      obtain ⟨hwL, hwlen⟩ := mem_factorLayer_iff.mp hw
      refine mem_factorLayer_iff.mpr ⟨hL (w.take j) (win w j) (w.drop (j + m)) ?_, by
        simp only [win, List.length_take, List.length_drop, hwlen]; omega⟩
      dsimp only [win]; rwa [List.append_assoc, ← List.drop_drop, List.take_append_drop,
        List.take_append_drop]
    have hwin_edge : ∀ w ∈ factorLayer L n, ∀ j < k,
        deBruijnEdge S m (win w j) (win w (j + 1)) := fun w hw j hj ↦
      ⟨hwin_mem w hw j (by omega), hwin_mem w hw (j + 1) (by omega), by
        dsimp only [win]; rw [List.drop_take, List.drop_drop, List.take_take,
          Nat.min_eq_left (Nat.sub_le m 1), Nat.add_comm j 1]⟩
    have hrecov : ∀ w₁ ∈ factorLayer L n, ∀ w₂ ∈ factorLayer L n,
        (∀ j ≤ k, win w₁ j = win w₂ j) → w₁ = w₂ := fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hl₁ : w₁.length = k + m := by rw [(mem_factorLayer_iff.mp hw₁).2]; omega
      have hl₂ : w₂.length = k + m := by rw [(mem_factorLayer_iff.mp hw₂).2]; omega
      refine List.ext_getElem (hl₁.trans hl₂.symm) fun i _ _ ↦ ?_
      by_cases hik : i ≤ k
      · have h := list_getElem_eq (heq i hik) 0
          (by simp [win, hl₁]; omega) (by simp [win, hl₂]; omega)
        simpa only [win, List.getElem_take, List.getElem_drop, Nat.add_zero] using h
      · have h := list_getElem_eq (heq k le_rfl) (i - k)
          (by simp [win, hl₁]; omega) (by simp [win, hl₂]; omega)
        simp only [win, List.getElem_take, List.getElem_drop] at h
        simpa [show k + (i - k) = i by omega] using h
    let seg (w : List α) (s len : ℕ) : Pref :=
      (⟨min len m, Nat.lt_succ_of_le (min_le_right _ _)⟩, fun i : Fin m ↦
        if i.1 < len then
          if h : win w (s + i.1) ∈ S then some ⟨win w (s + i.1), h⟩ else none
        else none)
    have hseg : ∀ {w₁ w₂ s₁ l₁ s₂ l₂}, w₁ ∈ factorLayer L n → w₂ ∈ factorLayer L n →
        s₁ + l₁ ≤ k + 1 → l₁ ≤ m → s₂ + l₂ ≤ k + 1 → l₂ ≤ m →
        seg w₁ s₁ l₁ = seg w₂ s₂ l₂ →
        l₁ = l₂ ∧ ∀ i < l₁, win w₁ (s₁ + i) = win w₂ (s₂ + i) := by
      intro w₁ w₂ s₁ l₁ s₂ l₂ hw₁ hw₂ hs₁ hl₁ hs₂ hl₂ h
      have hmin : min l₁ m = min l₂ m := congrArg Fin.val (Prod.mk.inj h).1
      have hl : l₁ = l₂ := by omega
      refine ⟨hl, fun i hi ↦ ?_⟩
      have h2 := congrFun (Prod.mk.inj h).2 ⟨i, hi.trans_le hl₁⟩
      have hm₁ : win w₁ (s₁ + i) ∈ S := hwin_mem w₁ hw₁ _ (by omega)
      have hm₂ : win w₂ (s₂ + i) ∈ S := hwin_mem w₂ hw₂ _ (by omega)
      dsimp only [seg] at h2; simp only [hi, hl ▸ hi, hm₁, hm₂, ↓reduceDIte, ↓reduceIte] at h2
      exact congrArg Subtype.val (Option.some.inj h2)
    let cycSet (w : List α) := (Finset.range (k + 1)).filter fun i ↦ isCycleAt S m (win w i)
    have hcyc_mem : ∀ {w i}, i ∈ cycSet w → i ≤ k ∧ isCycleAt S m (win w i) := fun h ↦
      let h' := Finset.mem_filter.mp h; ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h'.1), h'.2⟩
    have ha_m : ∀ {w}, w ∈ factorLayer L n → ∀ hne : (cycSet w).Nonempty,
        (cycSet w).min' hne ≤ m := fun {w} hw hne ↦ by
      have ha_k := (hcyc_mem (Finset.min'_mem _ hne)).1
      exact no_cycle_segment_len_le hle (win w) (fun j hj ↦ hwin_mem w hw j (hj.le.trans ha_k))
        (fun j hj ↦ hwin_edge w hw j (lt_of_lt_of_le (Nat.lt_of_succ_lt hj) ha_k))
        fun j hj hc ↦ absurd (Finset.min'_le (cycSet w) j
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩)) (not_le_of_gt hj)
    have hkb_m : ∀ {w}, w ∈ factorLayer L n → ∀ hne : (cycSet w).Nonempty,
        k - (cycSet w).max' hne ≤ m := fun {w} hw hne ↦
      no_cycle_segment_len_le hle (fun j ↦ win w ((cycSet w).max' hne + 1 + j))
        (fun j _ ↦ hwin_mem w hw _ (by omega))
        (fun j _ ↦ by
          rw [show (cycSet w).max' hne + 1 + (j + 1) = (cycSet w).max' hne + 1 + j + 1 by omega]
          exact hwin_edge w hw _ (by omega))
        fun j hj hc ↦ absurd (Finset.le_max' (cycSet w) ((cycSet w).max' hne + 1 + j)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩))
          (not_le_of_gt (by omega))
    have hk1_m : ∀ {w}, w ∈ factorLayer L n → ¬(cycSet w).Nonempty → k + 1 ≤ m :=
      fun {w} hw hne ↦ no_cycle_segment_len_le hle (win w)
        (fun j _ ↦ hwin_mem w hw j (by omega)) (fun j _ ↦ hwin_edge w hw j (by omega))
        fun j _ hc ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩⟩
    let encode : factorLayer L n → Cod := fun ⟨w, hw⟩ ↦
      if hne : (cycSet w).Nonempty then
        let a := (cycSet w).min' hne; let b := (cycSet w).max' hne
        Sum.inr (seg w 0 a, ⟨win w a, hwin_mem w hw a (hcyc_mem (Finset.min'_mem _ hne)).1⟩,
          seg w (b + 1) (k - b))
      else Sum.inl (seg w 0 (k + 1))
    have henc_inj : Function.Injective encode := by
      rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq; dsimp only [encode] at heq
      by_cases hne₁ : (cycSet w₁).Nonempty <;> by_cases hne₂ : (cycSet w₂).Nonempty <;>
        simp only [hne₁, hne₂, ↓reduceDIte] at heq
      · obtain ⟨hpref, hrest⟩ := Prod.mk.inj (Sum.inr.inj heq)
        obtain ⟨hmid, hsuff⟩ := Prod.mk.inj hrest
        set a₁ := (cycSet w₁).min' hne₁; set b₁ := (cycSet w₁).max' hne₁
        set a₂ := (cycSet w₂).min' hne₂; set b₂ := (cycSet w₂).max' hne₂
        obtain ⟨ha₁_le, ha₁_cyc⟩ := hcyc_mem (Finset.min'_mem _ hne₁)
        obtain ⟨ha₂_le, _⟩ := hcyc_mem (Finset.min'_mem _ hne₂)
        obtain ⟨hb₁_le, hb₁_cyc⟩ := hcyc_mem (Finset.max'_mem _ hne₁)
        obtain ⟨hb₂_le, hb₂_cyc⟩ := hcyc_mem (Finset.max'_mem _ hne₂)
        obtain ⟨ha_eq, hpref_eq⟩ := hseg hw₁ hw₂ (by omega) (ha_m hw₁ hne₁) (by omega)
          (ha_m hw₂ hne₂) hpref
        obtain ⟨hkb_eq, hsuff_eq⟩ := hseg hw₁ hw₂ (by omega) (hkb_m hw₁ hne₁) (by omega)
          (hkb_m hw₂ hne₂) hsuff
        have ha_eq' : a₁ = a₂ := ha_eq; have hb_eq : b₁ = b₂ := by omega
        have hmid_val : win w₁ a₁ = win w₂ a₂ := congrArg Subtype.val hmid
        have ha_le_b : a₁ ≤ b₁ := Finset.min'_le _ b₁ (Finset.max'_mem _ hne₁)
        obtain ⟨q₁, hq₁, c₁, hc₁0, hc₁q, hc₁_edge⟩ := ha₁_cyc
        have hmid₁ := walk_middle_forced_by_cycle hm hS_len hS_fin hle ha_le_b hb₁_le (win w₁)
          (hwin_mem w₁ hw₁) (hwin_edge w₁ hw₁) hq₁ hc₁0 hc₁q hc₁_edge hb₁_cyc
        have hmid₂ := walk_middle_forced_by_cycle hm hS_len hS_fin hle (by omega) hb₂_le
          (win w₂) (hwin_mem w₂ hw₂) (hwin_edge w₂ hw₂) hq₁
          (hc₁0.trans hmid_val) (hc₁q.trans hmid_val) hc₁_edge hb₂_cyc
        refine Subtype.ext (hrecov w₁ hw₁ w₂ hw₂ fun j hj ↦ ?_)
        by_cases hja : j < a₁
        · simpa only [Nat.zero_add] using hpref_eq j hja
        · by_cases hjb : j ≤ b₁
          · rw [hmid₁ j (by omega) hjb, hmid₂ j (by omega) (by omega), ha_eq']
          · have h := hsuff_eq (j - (b₁ + 1)) (by omega)
            rwa [Nat.add_comm, Nat.sub_add_cancel (by omega : b₁ + 1 ≤ j), ← hb_eq,
              Nat.add_comm, Nat.sub_add_cancel (by omega : b₁ + 1 ≤ j)] at h
      · cases heq
      · cases heq
      · obtain ⟨_, heq_win⟩ := hseg hw₁ hw₂ (Nat.zero_add _).le (hk1_m hw₁ hne₁)
          (Nat.zero_add _).le (hk1_m hw₂ hne₂) (Sum.inl.inj heq)
        refine Subtype.ext (hrecov w₁ hw₁ w₂ hw₂ fun j hj ↦ ?_)
        have h := heq_win j (by omega); simp only [Nat.zero_add] at h; exact h
    have : Finite (factorLayer L n) := (factorLayer_finite L n).to_subtype
    let _ := Fintype.ofFinite (factorLayer L n); let _ := Fintype.ofFinite Cod
    rw [factorComplexity_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective encode henc_inj).trans_eq
      (Nat.card_eq_fintype_card (α := Cod)).symm
  refine ⟨max B₁ ((Finset.range m).sup (factorComplexity L)), fun n ↦ ?_⟩
  by_cases hn : m ≤ n
  · exact (hbound_ge n hn).trans (le_max_left _ _)
  · exact (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

end FactorClosedComplexity

/-! ### 3. Bergman's Gap Theorem and the `0`–`1` Gap -/

section BergmanGap

/-- **The `0`–`1` gap**: for any field $k$ and finitely generated associative unital $k$-algebra
$A$, either $\mathrm{GKdim}_k(A) = 0$ or $1 \le \mathrm{GKdim}_k(A)$. -/
theorem gkDim_eq_zero_or_one_le_of_finiteType (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Algebra.FiniteType k A] : Algebra.gkDim k A = 0 ∨ 1 ≤ Algebra.gkDim k A := by
  by_cases hfin : Module.Finite k A
  · exact Or.inl (Algebra.gkDim_eq_zero_of_finite k A)
  · right
    have hnt : Nontrivial A :=
      not_subsingleton_iff_nontrivial.mp fun _ ↦ hfin (inferInstance : Module.Finite k A)
    obtain ⟨V, hV, h1V, hgenV, _⟩ := exists_generatingSubspace_gkDim_eq k A
    have hlt : ∀ n : ℕ, V ^ n < V ^ (n + 1) := fun n ↦
      lt_of_le_of_ne (pow_le_pow_of_one_mem h1V (Nat.le_succ n)) fun heq ↦ hfin <| by
        have hconst : ∀ m : ℕ, V ^ (n + m) = V ^ n := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, ← heq]
        have htop : V ^ n = ⊤ := Submodule.eq_top_iff'.mpr fun a ↦ by
          have hex : ∃ j : ℕ, a ∈ V ^ j := by
            have ha : a ∈ Algebra.adjoin k (V : Set A) := hgenV ▸ Algebra.mem_top
            induction ha using Algebra.adjoin_induction with
            | mem _ hx => exact ⟨1, by simpa only [pow_one, SetLike.mem_coe] using hx⟩
            | algebraMap r => exact ⟨0, by rw [pow_zero, Submodule.mem_one]; exact ⟨r, rfl⟩⟩
            | add _ _ _ _ ihx ihy =>
              obtain ⟨j₁, hj₁⟩ := ihx; obtain ⟨j₂, hj₂⟩ := ihy
              exact ⟨max j₁ j₂, Submodule.add_mem _ (pow_le_pow_of_one_mem h1V
                (le_max_left _ _) hj₁) (pow_le_pow_of_one_mem h1V (le_max_right _ _) hj₂)⟩
            | mul _ _ _ _ ihx ihy =>
              obtain ⟨j₁, hj₁⟩ := ihx; obtain ⟨j₂, hj₂⟩ := ihy
              exact ⟨j₁ + j₂, by rw [pow_add]; exact Submodule.mul_mem_mul hj₁ hj₂⟩
          obtain ⟨j, hj⟩ := hex; rcases le_or_gt j n with hjn | hnj
          · exact pow_le_pow_of_one_mem h1V hjn hj
          · rw [show j = n + (j - n) by omega, hconst] at hj; exact hj
        have hVn_fin := Algebra.finite_pow hV n
        exact Module.Finite.equiv (LinearEquiv.ofTop (V ^ n) htop)
    have hgrow : ∀ n : ℕ, n + 1 ≤ Module.finrank k ↑(V ^ n) := fun n ↦ by
      induction n with
      | zero => simpa using Algebra.one_le_finrank_pow hV h1V 0
      | succ n ih =>
        have := Algebra.finite_pow hV (n + 1)
        have := Submodule.finrank_lt_finrank_of_lt (hlt n); omega
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) by norm_num]
    refine Algebra.le_gkDim_of_subspace V h1V ⟨1, zero_lt_one, fun n _ ↦ ?_⟩
    rw [Real.rpow_one, one_mul]
    exact_mod_cast (by have := hgrow n; omega : n ≤ Module.finrank k ↑(V ^ n))

private def wordCode (r : ℕ) : List (Fin r) → ℕ
  | [] => 0
  | x :: w => x.1 * r ^ w.length + wordCode r w

private lemma wordCode_lt_pow (r : ℕ) : ∀ w : List (Fin r), wordCode r w < r ^ w.length
  | [] => by simp [wordCode]
  | x :: w => by
    have := wordCode_lt_pow r w; simp only [wordCode, List.length_cons, pow_succ']
    nlinarith [x.2]

private lemma wordCode_append (r : ℕ) (u v : List (Fin r)) :
    wordCode r (u ++ v) = wordCode r u * r ^ v.length + wordCode r v := by
  induction u with
  | nil => simp [wordCode]
  | cons x u ih => simp only [List.cons_append, wordCode, List.length_append, ih, pow_add]; ring

private lemma wordCode_eq_imp_eq {r : ℕ} :
    ∀ {u v : List (Fin r)}, u.length = v.length → wordCode r u = wordCode r v → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, hv, _ | _ :: _, [], hv, _ => by simp at hv
  | x :: u, y :: v, hv, hc => by
    simp only [List.length_cons, Nat.succ.injEq, wordCode] at hv hc; rw [← hv] at hc
    have hxu := wordCode_lt_pow r u; have hyv := wordCode_lt_pow r v; rw [← hv] at hyv
    have hxy : x.1 = y.1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt <;> nlinarith
    rw [Fin.ext hxy, wordCode_eq_imp_eq hv (by rw [hxy] at hc; omega)]

private def degLexKey (r : ℕ) (w : List (Fin r)) : ℕ :=
  (∑ j ∈ Finset.range w.length, r ^ j) + wordCode r w

private lemma degLexKey_lt_of_length_lt {r : ℕ} {u v : List (Fin r)} (h : u.length < v.length) :
    degLexKey r u < degLexKey r v := by
  have hsum := Finset.sum_le_sum_of_subset (f := fun j ↦ r ^ j) (Finset.range_mono h)
  rw [Finset.sum_range_succ] at hsum; have := wordCode_lt_pow r u; unfold degLexKey; omega

private lemma degLexKey_inj {r : ℕ} {u v : List (Fin r)} (h : degLexKey r u = degLexKey r v) :
    u = v := by
  rcases lt_trichotomy u.length v.length with hl | hl | hl
  · exact absurd h (degLexKey_lt_of_length_lt hl).ne
  · unfold degLexKey at h; rw [hl] at h; exact wordCode_eq_imp_eq hl (by omega)
  · exact absurd h.symm (degLexKey_lt_of_length_lt hl).ne

private lemma degLexKey_append_both {r : ℕ} (hr : 1 ≤ r) (a b : List (Fin r))
    {u v : List (Fin r)} (huv : degLexKey r u < degLexKey r v) :
    degLexKey r (a ++ u ++ b) < degLexKey r (a ++ v ++ b) := by
  rcases lt_trichotomy u.length v.length with hl | hl | hl
  · exact degLexKey_lt_of_length_lt (by simp only [List.length_append]; omega)
  · have hc : wordCode r u < wordCode r v := by unfold degLexKey at huv; rw [hl] at huv; omega
    unfold degLexKey; simp only [List.length_append, hl, wordCode_append]
    have hpow : 1 ≤ r ^ b.length := Nat.one_le_pow _ _ hr; nlinarith
  · exact absurd (degLexKey_lt_of_length_lt hl) (not_lt_of_gt huv)

private def evalWord {A : Type*} [Ring A] {r : ℕ} (gen : Fin r → A) (w : List (Fin r)) : A :=
  (w.map gen).prod

private lemma evalWord_mem_pow {k A : Type*} [Field k] [Ring A] [Algebra k A] {r : ℕ}
    {gen : Fin r → A} {V : Submodule k A} (hgen : ∀ i, gen i ∈ V) :
    ∀ w : List (Fin r), evalWord gen w ∈ V ^ w.length
  | [] => by simp only [evalWord, List.map_nil, List.prod_nil, List.length_nil, pow_zero,
      Submodule.mem_one]; exact ⟨1, map_one _⟩
  | i :: w => by simp only [evalWord, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ']; exact Submodule.mul_mem_mul (hgen i) (evalWord_mem_pow hgen w)

private lemma span_evalWord_eq_pow {k A : Type*} [Field k] [Ring A] [Algebra k A] {r : ℕ}
    (gen : Fin r → A) :
    let V : Submodule k A := Submodule.span k (insert (1 : A) (Set.range gen))
    ∀ n : ℕ, V ^ n =
      Submodule.span k {evalWord gen w | (w : List (Fin r)) (_ : w.length ≤ n)} := by
  intro V n; have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
  have hgenV : ∀ i, gen i ∈ V :=
    fun i ↦ Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨w, hw, hwEq⟩ ↦
    hwEq ▸ pow_le_pow_of_one_mem h1V hw (evalWord_mem_pow hgenV w))
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.mpr (Submodule.subset_span ⟨[], le_rfl, rfl⟩)
  | succ n ih =>
    rw [pow_succ]; refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, y, hy, rfl⟩; dsimp only; rcases hy with rfl | ⟨i, rfl⟩
    · rw [mul_one]; exact Submodule.subset_span ⟨w, by omega, rfl⟩
    · exact Submodule.subset_span ⟨w ++ [i], by simp; omega, by simp [evalWord]⟩

/-- **Bergman's dichotomy (`≤ 1` or `≥ 2`)**: for any field $k$ and finitely generated
associative unital $k$-algebra $A$, either $\mathrm{GKdim}_k(A) \le 1$ or
$2 \le \mathrm{GKdim}_k(A)$. -/
theorem gkDim_le_one_or_two_le_of_finiteType (k A : Type*) [Field k] [Ring A] [Algebra k A]
    [Algebra.FiniteType k A] : Algebra.gkDim k A ≤ 1 ∨ 2 ≤ Algebra.gkDim k A := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k A›.out; by_cases hs0 : s = ∅
  · left; rw [hs0, Finset.coe_empty, Algebra.adjoin_empty] at hs
    have : Module.Finite k A := Module.Finite.of_surjective (Algebra.linearMap k A) fun a ↦
      Algebra.mem_bot.mp (hs ▸ Algebra.mem_top : a ∈ (⊥ : Subalgebra k A))
    rw [Algebra.gkDim_eq_zero_of_finite k A]; exact zero_le_one
  · have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
    set r : ℕ := s.card
    let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let gen : Fin r → A := fun i ↦ (e i).1
    have hgen_range : Set.range gen = (s : Set A) := Set.ext fun a ↦
      ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2,
        fun ha ↦ ⟨e.symm ⟨a, ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)⟩⟩
    let V : Submodule k A := Submodule.span k (insert (1 : A) (Set.range gen))
    have hV_fin : Module.Finite k V :=
      Module.Finite.span_of_finite k (Set.Finite.insert _ (Set.finite_range gen))
    have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
    have hgkV : Algebra.gkDim k A = Algebra.subspacePowGrowth k V :=
      gkDimension_independentOf_generatingSubspace hV_fin h1V (eq_top_iff.mpr (hs ▸
        Algebra.adjoin_mono fun _ ha ↦ Submodule.subset_span
          (Set.mem_insert_of_mem _ (hgen_range ▸ ha))))
    let B : Set (List (Fin r)) :=
      {w | evalWord gen w ∉ Submodule.span k
        {evalWord gen u | (u : List (Fin r)) (_ : degLexKey r u < degLexKey r w)}}
    have hB_fc : IsFactorClosed B := fun a v b hab hv ↦ hab <| by
      have hmul : ∀ x ∈ Submodule.span k
          {evalWord gen u | (u : List (Fin r)) (_ : degLexKey r u < degLexKey r v)},
          evalWord gen a * x * evalWord gen b ∈ Submodule.span k {evalWord gen w |
            (w : List (Fin r)) (_ : degLexKey r w < degLexKey r (a ++ v ++ b))} := fun x hx ↦ by
        induction hx using Submodule.span_induction with
        | mem _ hy =>
          obtain ⟨u, huv, rfl⟩ := hy
          exact Submodule.subset_span ⟨a ++ u ++ b, degLexKey_append_both hs_pos a b huv,
            by simp [evalWord, mul_assoc]⟩
        | zero => simp
        | add _ _ _ _ ihx ihy => rw [mul_add, add_mul]; exact add_mem ihx ihy
        | smul c _ _ ih => rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ c ih
      simpa [evalWord, mul_assoc] using hmul (evalWord gen v) hv
    have hspan_B : ∀ w : List (Fin r), evalWord gen w ∈ Submodule.span k
        {evalWord gen b | (b : List (Fin r)) (_ : b ∈ B) (_ : degLexKey r b ≤ degLexKey r w)} :=
      fun w ↦ by
        induction w using (InvImage.wf (degLexKey r) Nat.lt_wfRel.wf).induction with
        | h w ih =>
          by_cases hw : w ∈ B
          · exact Submodule.subset_span ⟨w, hw, le_rfl, rfl⟩
          · refine Submodule.span_induction ?_ (Submodule.zero_mem _)
              (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c)
              (not_not.mp hw : evalWord gen w ∈ _)
            rintro _ ⟨u, huw, rfl⟩; refine Submodule.span_mono ?_ (ih u huw)
            rintro _ ⟨b, hbB, hbu, rfl⟩; exact ⟨b, hbB, hbu.trans huw.le, rfl⟩
    have hlin_B : LinearIndependent k (fun b : B ↦ evalWord gen b.1) := by
      rw [linearIndependent_iff']; intro t c hc b₀ hb₀; by_contra hcb₀
      let S_supp := t.filter fun b ↦ c b ≠ 0
      obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S_supp
        (fun x : B ↦ degLexKey r x.1) ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, hcb₀⟩⟩
      have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
      have hsum_zero : c m • evalWord gen m.1 +
          ∑ x ∈ S_supp.erase m, c x • evalWord gen x.1 = 0 := by
        rw [Finset.add_sum_erase S_supp (fun x ↦ c x • evalWord gen x.1) hm_mem]
        exact (Finset.sum_subset (Finset.filter_subset _ t) fun x hx hnx ↦ by
          simp only [Finset.mem_filter, hx, true_and, not_not] at hnx; simp [hnx]).trans hc
      have heval_m : evalWord gen m.1 =
          ∑ x ∈ S_supp.erase m, (-(c m)⁻¹ * c x) • evalWord gen x.1 := by
        rw [← one_smul k (evalWord gen m.1), ← inv_mul_cancel₀ hcm_ne, mul_smul,
          eq_neg_of_add_eq_zero_left hsum_zero, smul_neg, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_smul, neg_mul, neg_smul]
      apply m.2; rw [heval_m]
      refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1,
        lt_of_le_of_ne (hm_max x (Finset.mem_of_mem_erase hx))
          (fun heq ↦ Finset.ne_of_mem_erase hx (Subtype.ext (degLexKey_inj heq))), rfl⟩)
    have hfinrank_eq : ∀ n : ℕ,
        Module.finrank k ↑(V ^ n) = ∑ j ∈ Finset.range (n + 1), factorComplexity B j :=
      fun n ↦ by
        let F : ℕ → Finset (List (Fin r)) := fun j ↦ (factorLayer_finite B j).toFinset
        let BnF : Finset (List (Fin r)) := (Finset.range (n + 1)).biUnion F
        have hBnF : ∀ {b}, b ∈ BnF ↔ b ∈ B ∧ b.length ≤ n := fun {b} ↦ by
          simp only [BnF, F, Finset.mem_biUnion, Finset.mem_range, Set.Finite.mem_toFinset,
            mem_factorLayer_iff]
          exact ⟨fun ⟨_, hj, hb, hjl⟩ ↦ ⟨hb, by omega⟩,
            fun ⟨hb, hbl⟩ ↦ ⟨b.length, Nat.lt_succ_of_le hbl, hb, rfl⟩⟩
        have hVn_eq : V ^ n = Submodule.span k (Set.range fun b : BnF ↦ evalWord gen b.1) := by
          rw [span_evalWord_eq_pow]; refine le_antisymm (Submodule.span_le.mpr ?_)
            (Submodule.span_le.mpr fun _ ⟨b, hEq⟩ ↦
              hEq ▸ Submodule.subset_span ⟨b.1, (hBnF.mp b.2).2, rfl⟩)
          rintro _ ⟨w, hw_len, rfl⟩; refine Submodule.span_mono ?_ (hspan_B w)
          rintro _ ⟨b, hbB, hbw, rfl⟩
          have hbl : b.length ≤ w.length := not_lt.mp fun hgt ↦
            absurd hbw (not_le_of_gt (degLexKey_lt_of_length_lt hgt))
          exact ⟨⟨b, hBnF.mpr ⟨hbB, hbl.trans hw_len⟩⟩, rfl⟩
        let v : BnF → ↑(V ^ n) := fun b ↦
          ⟨evalWord gen b.1, hVn_eq ▸ Submodule.subset_span ⟨b, rfl⟩⟩
        have hv_li : LinearIndependent k v := LinearIndependent.of_comp (V ^ n).subtype
          (hlin_B.comp (fun b : BnF ↦ (⟨b.1, (hBnF.mp b.2).1⟩ : B)) fun _ _ h ↦
            Subtype.ext (congrArg (fun x : B ↦ x.1) h))
        have hv_span : ⊤ ≤ Submodule.span k (Set.range v) := fun ⟨x, hx⟩ _ ↦ by
          rw [hVn_eq, Finsupp.mem_span_range_iff_exists_finsupp] at hx; obtain ⟨f, rfl⟩ := hx
          rw [show (⟨f.sum fun b c ↦ c • evalWord gen b.1, hx⟩ : ↑(V ^ n)) =
              ∑ b ∈ f.support, f b • v b from Subtype.ext (by simp [Finsupp.sum, v])]
          exact Submodule.sum_mem _ fun b _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
        have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint F := fun i _ j _ hij ↦
          Finset.disjoint_left.mpr fun x hxi hxj ↦ hij <| by
            simp only [F, Set.Finite.mem_toFinset, mem_factorLayer_iff] at hxi hxj
            exact hxi.2.symm.trans hxj.2
        rw [Module.finrank_eq_card_basis (Module.Basis.mk hv_li hv_span), Fintype.card_coe,
          Finset.card_biUnion hdisj]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [factorComplexity_def, Set.ncard_eq_toFinset_card _ (factorLayer_finite B j)]
    by_cases hcmp : ∃ m : ℕ, 1 ≤ m ∧ factorComplexity B m ≤ m
    · left; obtain ⟨m, hm, hle⟩ := hcmp
      obtain ⟨C, hC⟩ := isFactorClosed_bounded_of_complexity_le hB_fc hm hle
      rw [hgkV, Algebra.subspacePowGrowth_def, show (1 : EReal) = ((1 : ℝ) : EReal) by norm_num]
      refine limsup_log_div_le_of_rpow (by norm_num) fun r hr hr1 ↦
        ⟨max 1 (2 * (C : ℝ)), le_max_left 1 _, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsum : Module.finrank k ↑(V ^ n) ≤ (n + 1) * C := by
        rw [hfinrank_eq n]; exact (Finset.sum_le_sum fun j _ ↦ hC j).trans_eq (by simp)
      have hreal : (Module.finrank k ↑(V ^ n) : ℝ) ≤ (2 * (C : ℝ)) * (n : ℝ) := by
        have h1 := Nat.cast_le (α := ℝ).mpr hsum; push_cast at h1
        nlinarith [Nat.one_le_cast (α := ℝ).mpr hn]
      have hpow : (n : ℝ) ≤ (n : ℝ) ^ r := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (Nat.one_le_cast.mpr hn) (EReal.coe_lt_coe_iff.mp hr1).le
      exact hreal.trans (mul_le_mul (le_max_right 1 _) hpow (Nat.cast_nonneg n) (by positivity))
    · right; push Not at hcmp; rw [show (2 : EReal) = ((2 : ℝ) : EReal) by rfl]
      refine Algebra.le_gkDim_of_subspace V h1V ⟨(1 / 2 : ℝ), by norm_num, fun n _ ↦ ?_⟩
      have hsum : n * n ≤ 2 * Module.finrank k ↑(V ^ n) := by
        rw [hfinrank_eq n]
        have h1 := Finset.sum_le_sum (s := Finset.range (n + 1)) (f := fun j ↦ j) fun
          | 0, _ => Nat.zero_le _
          | j + 1, _ => (hcmp (j + 1) (by omega)).le
        rw [Finset.sum_range_id] at h1; simp only [Nat.add_sub_cancel] at h1
        have := Nat.div_add_mod ((n + 1) * n) 2; have := Nat.mod_lt ((n + 1) * n) two_pos
        have : n * n + 1 ≤ (n + 1) * n := by nlinarith
        omega
      have hreal := Nat.cast_le (α := ℝ).mpr hsum; push_cast at hreal
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]; linarith

/-- **Bergman's Gap Theorem**: no finitely generated associative unital algebra over a field
can have Gelfand–Kirillov dimension strictly between `1` and `2`. -/
theorem bergmanGapTheorem_noGKDimStrictlyBetween_1_2 (k A : Type*) [Field k] [Ring A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ¬ (1 < Algebra.gkDim k A ∧ Algebra.gkDim k A < 2) := fun ⟨h1, h2⟩ ↦
  (gkDim_le_one_or_two_le_of_finiteType k A).elim (not_le_of_gt h1) (not_le_of_gt h2)

end BergmanGap

/-! ### 4. Weyl Algebra GK Dimension and Separating Witnesses -/

section WeylGKDim

open WeylAlgebra

private noncomputable def symbolMulX (k σ : Type*) [CommSemiring k] (i : σ) :
    Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
  LinearMap.mulLeft k (MvPolynomial.C (MvPolynomial.X i))

private noncomputable def symbolDeriv (k σ : Type*) [CommSemiring k] (i : σ) :
    Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
  LinearMap.mulLeft k (MvPolynomial.X i) + MvPolynomial.weylSymbolMapPDeriv k i

private lemma isWeylPair_symbol (k σ : Type*) [CommSemiring k] :
    IsWeylPair (symbolMulX k σ) (symbolDeriv k σ) := by
  classical
  have hX_mul : ∀ (i j : σ) (c : MvPolynomial σ (MvPolynomial σ k)),
      MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.X j * c) =
        MvPolynomial.X j * MvPolynomial.weylSymbolMapPDeriv k i c := fun i j c ↦ by
    induction c using MvPolynomial.induction_on' with
    | monomial _ _ => simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.weylSymbolMapPDeriv_monomial]
    | add _ _ h₁ h₂ => simp [mul_add, h₁, h₂]
  have hcomm : ∀ (i j : σ) (c : MvPolynomial σ (MvPolynomial σ k)),
      MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.weylSymbolMapPDeriv k j c) =
        MvPolynomial.weylSymbolMapPDeriv k j (MvPolynomial.weylSymbolMapPDeriv k i c) := by
    intro i j c; induction c using MvPolynomial.induction_on' with
    | monomial _ p => simp [MvPolynomial.pderiv_comm i j p]
    | add _ _ h₁ h₂ => simp [h₁, h₂]
  have hCX_mul : ∀ (i j : σ) (c : MvPolynomial σ (MvPolynomial σ k)),
      MvPolynomial.weylSymbolMapPDeriv k i (MvPolynomial.C (MvPolynomial.X j) * c) =
        MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.weylSymbolMapPDeriv k i c +
          (if i = j then c else 0) := by
    intro i j c; induction c using MvPolynomial.induction_on' with
    | monomial _ _ =>
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.weylSymbolMapPDeriv_monomial,
        MvPolynomial.weylSymbolMapPDeriv_monomial, MvPolynomial.C_mul_monomial,
        MvPolynomial.pderiv_mul]
      split_ifs with hij
      · subst hij; rw [MvPolynomial.pderiv_X_self, one_mul, map_add, add_comm]
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hij), zero_mul, zero_add, add_zero]
    | add _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]; split_ifs <;> abel
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩ <;>
    apply LinearMap.ext <;> intro c
  · simp [symbolMulX, mul_left_comm]
  · simp only [mul_apply_eq_comp, symbolDeriv, LinearMap.add_apply, LinearMap.mulLeft_apply,
      map_add, hX_mul, hcomm i j, mul_left_comm (MvPolynomial.X i)]; abel
  · simp only [mul_apply_eq_comp, symbolMulX, symbolDeriv, LinearMap.add_apply,
      LinearMap.mulLeft_apply, hCX_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      add_zero, mul_add, mul_left_comm]
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, symbolMulX,
      symbolDeriv, LinearMap.mulLeft_apply, hCX_mul, ↓reduceIte, mul_add, mul_left_comm]; abel

private lemma pbwMonomials_linearIndependent (k σ : Type*) [Field k] :
    LinearIndependent k (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ XMonomial k p.1 * DMonomial k p.2) := by
  classical
  let φ : WeylAlgebra k σ →ₐ[k] Module.End k (MvPolynomial σ (MvPolynomial σ k)) :=
    lift k ⟨(symbolMulX k σ, symbolDeriv k σ), isWeylPair_symbol k σ⟩
  have hφ_ofX : ∀ p : MvPolynomial σ k,
      φ (ofMvPolynomialX k σ p) = LinearMap.mulLeft k (MvPolynomial.C p) := by
    intro p; induction p using MvPolynomial.induction_on with
    | C r => rw [ofMvPolynomialX_C, AlgHom.commutes]; ext c; simp [Algebra.smul_def]
    | add _ _ hp hq => rw [map_add, map_add, hp, hq]; ext c; simp [add_mul]
    | mul_X _ i hp =>
      rw [map_mul, ofMvPolynomialX_X, map_mul, hp]; ext c; simp [φ, symbolMulX]
  have hD_pow : ∀ (i : σ) (d : ℕ) (α : σ →₀ ℕ),
      (symbolDeriv k σ i ^ d) (MvPolynomial.monomial α 1) =
        MvPolynomial.monomial (α + Finsupp.single i d) 1 := fun i d α ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, symbolDeriv, LinearMap.add_apply,
        LinearMap.mulLeft_apply, MvPolynomial.weylSymbolMapPDeriv_monomial,
        Derivation.map_one_eq_zero, map_zero, add_zero, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, add_comm (Finsupp.single i 1), add_assoc,
        Finsupp.single_add]
  have hφ_D : ∀ β : σ →₀ ℕ, φ (DMonomial k β) 1 = MvPolynomial.monomial β 1 := by
    intro β; induction β using Finsupp.induction with
    | zero => have h1 : φ 1 = 1 := map_one φ; rw [DMonomial_zero, h1]; exact
        MvPolynomial.C_1.symm.trans (congrFun MvPolynomial.monomial_zero'.symm 1)
    | single_add i d β _ _ ih =>
      rw [DMonomial_add, map_mul, mul_apply_eq_comp, ih, DMonomial_single, map_pow, lift_D,
        hD_pow, add_comm β]
  have hφ_mon : ∀ α β : σ →₀ ℕ, φ (XMonomial k α * DMonomial k β) 1 =
      MvPolynomial.monomial β (MvPolynomial.monomial α 1) := fun α β ↦ by
    rw [show XMonomial k α = ofMvPolynomialX k σ (MvPolynomial.monomial α 1) by
        rw [ofMvPolynomialX_monomial, one_smul], map_mul, mul_apply_eq_comp, hφ_D, hφ_ofX,
      LinearMap.mulLeft_apply, MvPolynomial.C_mul_monomial, mul_one]
  rw [linearIndependent_iff']; intro s c hc p₀ hp₀; have heval := congrArg (fun w ↦ φ w 1) hc
  simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, hφ_mon] at heval
  have hcoeff := congrArg (fun q : MvPolynomial σ (MvPolynomial σ k) ↦
    (q.coeff p₀.2).coeff p₀.1) heval
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum,
    show ((0 : MvPolynomial σ (MvPolynomial σ k)).coeff p₀.2).coeff p₀.1 = 0 from rfl,
    Finset.sum_eq_single p₀] at hcoeff
  · simpa [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] using hcoeff
  · intro q _ hqp; simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    split_ifs with h2
    · rw [MvPolynomial.coeff_monomial]; split_ifs with h1 <;> simp_all [Prod.ext_iff]
    · simp
  · exact fun hnot ↦ absurd hp₀ hnot

private noncomputable def fdeg {σ : Type*} (α : σ →₀ ℕ) : ℕ := α.sum fun _ c ↦ c

private lemma fdeg_add {σ : Type*} (α β : σ →₀ ℕ) : fdeg (α + β) = fdeg α + fdeg β :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

private lemma fdeg_single {σ : Type*} (i : σ) (c : ℕ) : fdeg (Finsupp.single i c) = c :=
  Finsupp.sum_single_index (by simp)

private lemma DMonomial_mul_X_sub_mem {k σ : Type*} [CommRing k] (β : σ →₀ ℕ) (j : σ) :
    DMonomial k β * X k j - X k j * DMonomial k β ∈
      Submodule.span k {DMonomial k γ | (γ : σ →₀ ℕ) (_ : fdeg γ < fdeg β)} := by
  classical
  induction β using Finsupp.induction with
  | zero => simp [DMonomial_zero]
  | single_add i c β hi hc ih =>
    have hn : fdeg (Finsupp.single i c + β) = c + fdeg β := by rw [fdeg_add, fdeg_single]
    let S_low := Submodule.span k
      {DMonomial k γ | (γ : σ →₀ ℕ) (_ : fdeg γ < fdeg (Finsupp.single i c + β))}
    have h1 : D k i ^ c * (DMonomial k β * X k j - X k j * DMonomial k β) ∈ S_low :=
      Submodule.span_induction (fun _ ⟨γ, hγ, hγeq⟩ ↦ by
          subst hγeq; rw [← DMonomial_single, ← DMonomial_add]
          exact Submodule.subset_span ⟨Finsupp.single i c + γ,
            by rw [hn, fdeg_add, fdeg_single]; omega, rfl⟩)
        (by rw [mul_zero]; exact S_low.zero_mem) (fun _ _ _ _ hx hy ↦ by
          rw [mul_add]; exact S_low.add_mem hx hy)
        (fun r _ _ hx ↦ by rw [mul_smul_comm]; exact S_low.smul_mem r hx) ih
    have h2 : (D k i ^ c * X k j - X k j * D k i ^ c) * DMonomial k β ∈ S_low := by
      rcases eq_or_ne i j with rfl | hij
      · rw [D_pow_mul_X_self i c, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul k c,
          smul_mul_assoc, ← DMonomial_single, ← DMonomial_add]
        exact S_low.smul_mem _ (Submodule.subset_span ⟨Finsupp.single i (c - 1) + β,
          by have := Nat.pos_of_ne_zero hc; rw [hn, fdeg_add, fdeg_single]; omega, rfl⟩)
      · rw [(commute_D_X_of_ne hij).pow_left c, sub_self, zero_mul]; exact S_low.zero_mem
    rw [show DMonomial k (Finsupp.single i c + β) * X k j -
        X k j * DMonomial k (Finsupp.single i c + β) =
          D k i ^ c * (DMonomial k β * X k j - X k j * DMonomial k β) +
          (D k i ^ c * X k j - X k j * D k i ^ c) * DMonomial k β by
      rw [DMonomial_add, DMonomial_single]; simp only [mul_sub, sub_mul, mul_assoc]; abel]
    exact S_low.add_mem h1 h2

private noncomputable def mkFinFinsupp {m b : ℕ} (f : Fin m → Fin b) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).1)

private lemma mkFinFinsupp_injective (m b : ℕ) :
    Function.Injective (mkFinFinsupp (m := m) (b := b)) := fun _ _ h ↦
  funext fun i ↦ Fin.ext <| congrFun (Finsupp.equivFunOnFinite.symm.injective h) i

private lemma mkFinFinsupp_sum_le {m b : ℕ} (f : Fin m → Fin (b + 1)) :
    fdeg (mkFinFinsupp f) ≤ m * b := by
  rw [fdeg, mkFinFinsupp, Finsupp.equivFunOnFinite_symm_sum]
  exact (Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (f i).2).trans_eq (by simp)

private lemma finsupp_sum_fin_add_le {m d : ℕ} {α β : Fin m →₀ ℕ} (h : fdeg α + fdeg β ≤ d) :
    (∀ i : Fin m, α i < d + 1) ∧ (∀ i : Fin m, β i < d + 1) := by
  have hle : ∀ (γ : Fin m →₀ ℕ) (i : Fin m), γ i ≤ fdeg γ := fun γ i ↦ by
    by_cases hi : γ i = 0
    · simp [hi]
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)
  exact ⟨fun i ↦ by have := hle α i; omega, fun i ↦ by have := hle β i; omega⟩

private lemma weylMon_mem_pow {k A : Type*} [Field k] [Ring A] [Algebra k A] {m : ℕ}
    {V : Submodule k A} (g : Fin m → A) (hg : ∀ i, g i ∈ V) (M : (Fin m →₀ ℕ) → A)
    (h0 : M 0 = 1) (hadd : ∀ α β, M (α + β) = M α * M β)
    (hsing : ∀ i c, M (Finsupp.single i c) = g i ^ c) (α : Fin m →₀ ℕ) : M α ∈ V ^ fdeg α := by
  induction α using Finsupp.induction with
  | zero =>
    rw [h0, show fdeg (0 : Fin m →₀ ℕ) = 0 from Finsupp.sum_zero_index, pow_zero,
      Submodule.mem_one]; exact ⟨1, map_one _⟩
  | single_add i c α _ _ ih =>
    rw [hadd, fdeg_add, fdeg_single, hsing, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (hg i) c) ih

/-- **Weyl algebra GK dimension**: over any field $k$ (of any characteristic) and any
$m \in \mathbb{N}$, the $m$-th Weyl algebra $W_m(k)$ satisfies
$\mathrm{GKdim}_k(W_m(k)) = 2m$. -/
theorem gkDim_weylAlgebra_fin (k : Type*) [Field k] (m : ℕ) :
    Algebra.gkDim k (WeylAlgebra k (Fin m)) = ((2 * m : ℕ) : EReal) := by
  classical
  by_cases hm : m = 0
  · subst hm; rw [mul_zero, Nat.cast_zero, ← Algebra.gkDim_congr (isEmptyAlgEquiv k (Fin 0))]
    exact Algebra.gkDim_eq_zero_of_finite k k
  · let A := WeylAlgebra k (Fin m)
    let V : Submodule k A := Submodule.span k (insert (1 : A) (generators k (Fin m)))
    have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
    have hV_fin : Module.Finite k V := Module.Finite.span_of_finite k <| Set.Finite.insert _ <|
      by rw [generators_def]; exact (Set.finite_range _).union (Set.finite_range _)
    have hV_gen : Algebra.adjoin k (V : Set A) = ⊤ := eq_top_iff.mpr <| adjoin_generators_eq_top k
      (Fin m) ▸ Algebra.adjoin_mono fun _ h ↦ Submodule.subset_span (Set.mem_insert_of_mem _ h)
    have hgkV : Algebra.gkDim k A = Algebra.subspacePowGrowth k V :=
      gkDimension_independentOf_generatingSubspace hV_fin h1V hV_gen
    let PBWSpan (d : ℕ) : Submodule k A := Submodule.span k
      {XMonomial k α * DMonomial k β |
        (α : Fin m →₀ ℕ) (β : Fin m →₀ ℕ) (_ : fdeg α + fdeg β ≤ d)}
    have hV_pow_le : ∀ d : ℕ, V ^ d ≤ PBWSpan d := fun d ↦ by
      induction d with
      | zero =>
        rw [pow_zero]; exact Submodule.one_le.mpr (Submodule.subset_span
          ⟨0, 0, by simp [fdeg, Finsupp.sum_zero_index], by simp⟩)
      | succ d ih =>
        rw [pow_succ]; refine (mul_le_mul' ih le_rfl).trans ?_
        rw [Submodule.span_mul_span, Submodule.span_le]
        rintro _ ⟨_, ⟨α, β, hdeg, rfl⟩, x, hx, rfl⟩; dsimp only; rcases hx with rfl | hx_gen
        · rw [mul_one]; exact Submodule.subset_span ⟨α, β, by omega, rfl⟩
        · rcases mem_generators_iff.mp hx_gen with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [show XMonomial k α * DMonomial k β * X k j =
                XMonomial k α * X k j * DMonomial k β +
                XMonomial k α * (DMonomial k β * X k j - X k j * DMonomial k β) by
                simp only [mul_sub, mul_assoc]; abel]
            refine (PBWSpan (d + 1)).add_mem ?_ (Submodule.span_induction
              (fun _ ⟨γ, hγ, hγeq⟩ ↦ hγeq ▸ Submodule.subset_span ⟨α, γ, by omega, rfl⟩)
              (by rw [mul_zero]; exact (PBWSpan (d + 1)).zero_mem)
              (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact (PBWSpan (d + 1)).add_mem hx hy)
              (fun r _ _ hx ↦ by rw [mul_smul_comm]; exact (PBWSpan (d + 1)).smul_mem r hx)
              (DMonomial_mul_X_sub_mem (k := k) β j))
            rw [← XMonomial_single_one k j, ← XMonomial_add]; exact Submodule.subset_span
              ⟨α + Finsupp.single j 1, β, by rw [fdeg_add, fdeg_single]; omega, rfl⟩
          · rw [mul_assoc, ← DMonomial_single_one k j, ← DMonomial_add]; exact Submodule.subset_span
              ⟨α, β + Finsupp.single j 1, by rw [fdeg_add, fdeg_single]; omega, rfl⟩
    have hV_pow_card_le : ∀ d : ℕ, 1 ≤ d → (Module.finrank k ↑(V ^ d) : ℝ) ≤
        (2 : ℝ) ^ (2 * m) * (d : ℝ) ^ ((2 * m : ℕ) : ℝ) := fun d hd ↦ by
      let bas : ((Fin m → Fin (d + 1)) × (Fin m → Fin (d + 1))) → A := fun p ↦
        XMonomial k (mkFinFinsupp p.1) * DMonomial k (mkFinFinsupp p.2)
      have hspan : V ^ d ≤ Submodule.span k (Set.range bas) := (hV_pow_le d).trans <|
        Submodule.span_le.mpr fun _ ⟨α, β, hdeg, hEq⟩ ↦ Submodule.subset_span
          ⟨(fun i ↦ ⟨α i, (finsupp_sum_fin_add_le hdeg).1 i⟩,
            fun i ↦ ⟨β i, (finsupp_sum_fin_add_le hdeg).2 i⟩), by
            rw [← hEq]; dsimp [bas]; congr 2 <;> ext i <;> simp [mkFinFinsupp]⟩
      have := Module.Finite.span_of_finite k (Set.finite_range bas)
      have hfr := (Submodule.finrank_mono hspan).trans (finrank_range_le_card bas)
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, ← two_mul]
        at hfr
      have hpow := pow_le_pow_left₀ (by positivity)
        (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hd] : (d : ℝ) + 1 ≤ 2 * (d : ℝ)) (2 * m)
      rw [mul_pow, ← Real.rpow_natCast (d : ℝ) (2 * m)] at hpow
      exact (Nat.cast_le (α := ℝ).mpr hfr |>.trans_eq (by push_cast; rfl)).trans hpow
    have hupper : Algebra.subspacePowGrowth k V ≤ ((2 * m : ℕ) : EReal) := by
      rw [Algebra.subspacePowGrowth_def, ← EReal.coe_natCast]
      refine limsup_log_div_le_of_rpow (by positivity) fun r _ hr ↦
        ⟨(2 : ℝ) ^ (2 * m), one_le_pow₀ (by norm_num), ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      exact (hV_pow_card_le d hd).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr hd) (EReal.coe_lt_coe_iff.mp hr).le) (by positivity))
    have hX_mem : ∀ α : Fin m →₀ ℕ, XMonomial k α ∈ V ^ fdeg α := weylMon_mem_pow (X k)
      (fun i ↦ Submodule.subset_span (Set.mem_insert_of_mem _ (X_mem_generators i)))
      (XMonomial k) (XMonomial_zero k) (XMonomial_add k) (XMonomial_single k)
    have hD_mem : ∀ β : Fin m →₀ ℕ, DMonomial k β ∈ V ^ fdeg β := weylMon_mem_pow (D k)
      (fun i ↦ Submodule.subset_span (Set.mem_insert_of_mem _ (D_mem_generators i)))
      (DMonomial k) (DMonomial_zero k) (DMonomial_add k) (DMonomial_single k)
    have hV_pow_card_ge : ∀ d : ℕ, 1 ≤ d →
        ((1 / (2 * m : ℝ) ^ (2 * m)) * (d : ℝ) ^ ((2 * m : ℕ) : ℝ)) ≤
          (Module.finrank k ↑(V ^ d) : ℝ) := fun d hd ↦ by
      have hVd_fin := Algebra.finite_pow hV_fin d; set q : ℕ := d / (2 * m)
      let emb := Prod.map (@mkFinFinsupp m (q + 1)) (@mkFinFinsupp m (q + 1))
      have hemb_mem : ∀ p : (Fin m → Fin (q + 1)) × (Fin m → Fin (q + 1)),
          XMonomial k (emb p).1 * DMonomial k (emb p).2 ∈ V ^ d := fun p ↦
        pow_le_pow_of_one_mem h1V ((add_le_add (mkFinFinsupp_sum_le p.1)
          (mkFinFinsupp_sum_le p.2)).trans ((by ring : m * q + m * q = 2 * m * q) ▸
            Nat.mul_div_le d (2 * m)))
          (by rw [pow_add]; exact Submodule.mul_mem_mul (hX_mem _) (hD_mem _))
      have hcard_le := (LinearIndependent.of_comp (V ^ d).subtype
        ((pbwMonomials_linearIndependent k (Fin m)).comp emb
          ((mkFinFinsupp_injective m _).prodMap (mkFinFinsupp_injective m _))) :
        LinearIndependent k (fun p : (Fin m → Fin (q + 1)) × (Fin m → Fin (q + 1)) ↦
          (⟨XMonomial k (emb p).1 * DMonomial k (emb p).2, hemb_mem p⟩ :
            ↑(V ^ d)))).fintype_card_le_finrank
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, ← two_mul]
        at hcard_le
      have hq_real : (d : ℝ) / (2 * m : ℝ) ≤ (q + 1 : ℕ) := (div_le_iff₀ (by positivity)).mpr
        (by rw [mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ d (by omega : 0 < 2 * m)).le)
      have hpow := pow_le_pow_left₀ (by positivity) hq_real (2 * m)
      rw [div_pow, div_eq_mul_inv, mul_comm, ← one_div, ← Real.rpow_natCast (d : ℝ) (2 * m)]
        at hpow
      exact (hpow.trans (by norm_cast)).trans (by exact_mod_cast hcard_le)
    rw [hgkV]; exact le_antisymm hupper (by
      rw [← EReal.coe_natCast]; exact Algebra.le_subspacePowGrowth_of_finrank V
        ⟨1 / (2 * m : ℝ) ^ (2 * m), by positivity, hV_pow_card_ge⟩)

/-- **First Weyl algebra GK dimension**: over any field $k$ (of any characteristic),
$\mathrm{GKdim}_k(W_1(k)) = 2$. -/
theorem gkDim_weylAlgebra_unit (k : Type*) [Field k] :
    Algebra.gkDim k (WeylAlgebra k Unit) = 2 := by
  let hFin := isWeylPair_X_D k (Fin 1); let hUnit := isWeylPair_X_D k Unit
  let e : WeylAlgebra k Unit ≃ₐ[k] WeylAlgebra k (Fin 1) := AlgEquiv.ofAlgHom
    (lift k ⟨(fun _ ↦ X k 0, fun _ ↦ D k 0), ⟨fun _ _ ↦ hFin.x_mul_x 0 0,
      fun _ _ ↦ hFin.d_mul_d 0 0, fun _ _ h ↦ absurd rfl h, fun _ ↦ hFin.d_mul_x_self 0⟩⟩)
    (lift k ⟨(fun _ ↦ X k (), fun _ ↦ D k ()), ⟨fun _ _ ↦ hUnit.x_mul_x () (),
      fun _ _ ↦ hUnit.d_mul_d () (), fun i j h ↦ absurd (Subsingleton.elim i j) h,
      fun _ ↦ hUnit.d_mul_x_self ()⟩⟩)
    (algHom_ext (fun i ↦ by simp [lift_X, Fin.eq_zero i])
      (fun i ↦ by simp [lift_D, Fin.eq_zero i]))
    (algHom_ext (fun () ↦ by simp [lift_X]) (fun () ↦ by simp [lift_D]))
  rw [Algebra.gkDim_congr e, gkDim_weylAlgebra_fin k 1]; norm_num

/-- **Characteristic-zero and characteristic-two Weyl algebra witness**: both $W_1(\mathbb{Q})$
and $W_1(\mathbb{Z}/2\mathbb{Z})$ have Gelfand–Kirillov dimension $2$. -/
theorem weylAlgebraA1_gkDimensionTwo_witness :
    Algebra.gkDim ℚ (WeylAlgebra ℚ Unit) = 2 ∧
      Algebra.gkDim (ZMod 2) (WeylAlgebra (ZMod 2) Unit) = 2 :=
  ⟨gkDim_weylAlgebra_unit ℚ, gkDim_weylAlgebra_unit (ZMod 2)⟩

/-- **Bergman gap separating witnesses**: concrete $\mathbb{Q}$-algebras realizing
Gelfand–Kirillov dimensions $0$, $1$, and $2$ (both commutative and noncommutative). -/
theorem bergmanGap_witnesses :
    Algebra.gkDim ℚ ℚ = 0 ∧ Algebra.gkDim ℚ ℚ[X] = 1 ∧
      Algebra.gkDim ℚ (Polynomial (Polynomial ℚ)) = 2 ∧
      Algebra.gkDim ℚ (WeylAlgebra ℚ Unit) = 2 :=
  ⟨Algebra.gkDim_eq_zero_of_finite ℚ ℚ, Algebra.gkDim_polynomial ℚ,
    by rw [gkDim_polynomial ℚ ℚ[X], Algebra.gkDim_polynomial ℚ]; norm_num,
    gkDim_weylAlgebra_unit ℚ⟩

end WeylGKDim

end RingTheory.GKRegevGoldie

end
