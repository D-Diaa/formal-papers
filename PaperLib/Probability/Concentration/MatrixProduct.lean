module

public import PaperLib.Probability.Concentration.MatrixSchattenSmoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Analysis.Matrix.SchattenDuhamel
import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Martingale.Basic

/-!
# Concentration of Random Matrix Products (Moment Bounds and Doob `L^p` Maximal Inequality)

This module develops the Huang–Niles-Weed–Tropp–Ward (2022) expectation factorization,
Schatten-`p` and operator-norm `L^p` moment bounds, and Doob `L^p` maximal tail inequality for
left-multiplied products of independent real random matrices, building on
`PaperLib.Probability.Concentration.MatrixSchattenSmoothness` and proved in Lean with standard
axioms:

1. **Left-multiplied prefix matrix products (`Matrix.reverseProd`)**: recursive definition
   `reverseProd A 0 = 1`, `reverseProd A (n + 1) = A n * reverseProd A n`, equivalence with
   reversed list products, and operator-norm submultiplicativity.
2. **Doob `L^p` maximal tail inequality for real submartingales**:
   `MeasureTheory.Submartingale.mul_measureReal_exists_le_ge_le_integral_posPart_rpow`,
   depending only on terminal positive-part `L^p` integrability (`1 ≤ p`).
3. **Random matrix product expectation factorization and Schatten-`p` moment bounds**: exact
   expectation factorization `∫ Z_n = E_n` for mutually independent integrable random matrices,
   simultaneous uncentered and centered Schatten-`p` (`p ≥ 2`) `(2 / p)`-moment bounds, and
   relative-variance (`v_n = ∑ (σ_i / m_i)^2`) and additive-variance (`V_n = ∑ σ_i^2`,
   `1 ≤ m_i`) exponential `L^p` bounds.

## Main declarations

- `Matrix.reverseProd`, `Matrix.reverseProd_def`, `Matrix.reverseProd_zero`,
  `Matrix.reverseProd_succ`, `Matrix.reverseProd_one`, `Matrix.reverseProd_eq_listProd`,
  `Matrix.norm_reverseProd_le`.
- `MeasureTheory.Submartingale.mul_measureReal_exists_le_ge_le_integral_posPart_rpow`.
- `ProbabilityTheory.reverseProd_ae_eq`, `ProbabilityTheory.integral_reverseProd_eq`,
  `ProbabilityTheory.memLp_and_rpow_integral_schattenNorm_reverseProd_le`,
  `ProbabilityTheory.rpow_integral_schattenNorm_reverseProd_le`,
  `ProbabilityTheory.rpow_integral_schattenNorm_reverseProd_sub_le`,
  `ProbabilityTheory.rpow_one_div_integral_schattenNorm_reverseProd_sub_le_exp`,
  `ProbabilityTheory.rpow_one_div_integral_norm_reverseProd_sub_le_exp`,
  `ProbabilityTheory.rpow_one_div_integral_norm_reverseProd_sub_le_exp_of_one_le`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Left-Multiplied Prefix Matrix Products -/

section ReverseProd

/-- Left-multiplied (reverse-ordered) prefix product of square matrices `A : ℕ → Matrix d d R`:
`reverseProd A 0 = 1` and `reverseProd A (n + 1) = A n * reverseProd A n`, so
`reverseProd A n = A (n - 1) * ⋯ * A 1 * A 0`. -/
def reverseProd {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) : ℕ → Matrix d d R
  | 0 => 1
  | n + 1 => A n * reverseProd A n

/-- Definitional recursion for `Matrix.reverseProd`. -/
theorem reverseProd_def {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) (n : ℕ) :
    reverseProd A n = match n with | 0 => 1 | k + 1 => A k * reverseProd A k := by
  cases n <;> rfl

@[simp, grind =]
theorem reverseProd_zero {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) : reverseProd A 0 = 1 := rfl

@[simp, grind =]
theorem reverseProd_succ {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) (n : ℕ) :
    reverseProd A (n + 1) = A n * reverseProd A n := rfl

@[grind =]
theorem reverseProd_one {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) : reverseProd A 1 = A 0 := by simp [reverseProd]

/-- Representation of `Matrix.reverseProd A n` as the reversed list product
`((List.range n).reverse.map A).prod`. -/
theorem reverseProd_eq_listProd {d R : Type*} [Fintype d] [DecidableEq d] [Semiring R]
    (A : ℕ → Matrix d d R) (n : ℕ) :
    reverseProd A n = ((List.range n).reverse.map A).prod := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih]

/-- Submultiplicativity of the Euclidean operator norm along `Matrix.reverseProd`. -/
theorem norm_reverseProd_le {d : Type*} [Fintype d] [DecidableEq d]
    (A : ℕ → Matrix d d ℝ) (n : ℕ) :
    ‖reverseProd A n‖ ≤ ∏ i ∈ Finset.range n, ‖A i‖ := by
  induction n with
  | zero => simpa using l2_opNorm_one_le (n := d) (𝕜 := ℝ)
  | succ n ih =>
    rw [reverseProd_succ, Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range n, ‖A i‖)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

end ReverseProd

end Matrix

/-! ### 2. Doob `L^p` Maximal Tail Inequality for Real Submartingales -/

namespace MeasureTheory

/-- **Doob `L^p` maximal tail inequality** for a real-valued discrete-time submartingale `W` on a
finite measure space: if `max (W N ·) 0` belongs to `L^p(P)` (`1 ≤ p`), then for every `t > 0`,
`t ^ p * P.real {ω | ∃ k ≤ N, t ≤ W k ω} ≤ ∫ ω, max (W N ω) 0 ^ p ∂P`. -/
theorem Submartingale.mul_measureReal_exists_le_ge_le_integral_posPart_rpow
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m₀} {W : ℕ → Ω → ℝ} (hW : Submartingale W ℱ P)
    {N : ℕ} {p : ℝ} (hp : 1 ≤ p) (hWN : MemLp (fun ω ↦ max (W N ω) 0) (ENNReal.ofReal p) P)
    {t : ℝ} (ht : 0 < t) :
    t ^ p * P.real {ω | ∃ k ≤ N, t ≤ W k ω} ≤ ∫ ω, max (W N ω) 0 ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let Wp : ℕ → Ω → ℝ := fun k ω ↦ max (W k ω) 0
  have hWp : Submartingale Wp ℱ P := hW.posPart
  let U : ℕ → Ω → ℝ := fun k ↦ Wp (min k N)
  have hU : Submartingale U ℱ P := by
    refine ⟨fun k ↦ ?_, fun i j hij ↦ ?_, fun k ↦ hWp.integrable (min k N)⟩
    · rcases le_or_gt k N with hk | hk
      · simpa [U, min_eq_left hk] using hWp.stronglyMeasurable k
      · simpa [U, min_eq_right hk.le] using (hWp.stronglyMeasurable N).mono (ℱ.mono hk.le)
    · rcases le_or_gt j N with hj | hj
      · simpa [U, min_eq_left (hij.trans hj), min_eq_left hj] using hWp.ae_le_condExp hij
      · rcases le_or_gt i N with hi | hi
        · simpa [U, min_eq_left hi, min_eq_right hj.le] using hWp.ae_le_condExp hi
        · simp only [U, min_eq_right hi.le, min_eq_right hj.le]
          exact EventuallyEq.le (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le i)
            ((hWp.stronglyMeasurable N).mono (ℱ.mono hi.le)) (hWp.integrable N)).symm)
  have hU_nn : ∀ k, 0 ≤ᵐ[P] U k := fun _ ↦ ae_of_all P fun _ ↦ le_max_right _ 0
  have hU_Lp : ∀ k, MemLp (U k) (ENNReal.ofReal p) P :=
    fun k ↦ Submartingale.memLp_of_le hWp (min_le_right k N)
      (ae_of_all P fun _ ↦ le_max_right _ 0) hp_enn hWN
  have hUp : Submartingale (fun k ω ↦ U k ω ^ p) ℱ P := hU.rpow_of_memLp hU_nn hp hU_Lp
  let ε : ℝ≥0 := ⟨t ^ p, Real.rpow_nonneg ht.le p⟩
  have hmax := maximal_ineq hUp (fun _ _ ↦ Real.rpow_nonneg (le_max_right _ 0) p) (ε := ε) N
  have hset : {ω | ∃ k ≤ N, t ≤ W k ω} =
      {ω | (ε : ℝ) ≤ (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ U k ω ^ p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range]
    refine ⟨fun ⟨k, hk, htk⟩ ↦ ⟨k, Nat.lt_succ_of_le hk, ?_⟩,
      fun ⟨k, hk, htk⟩ ↦ ⟨k, Nat.le_of_lt_succ hk, ?_⟩⟩
    · simp only [U, Wp, min_eq_left hk]
      exact Real.rpow_le_rpow ht.le (htk.trans (le_max_left _ 0)) hp0.le
    · have hk_le : k ≤ N := Nat.le_of_lt_succ hk
      have htk' : t ^ p ≤ max (W k ω) 0 ^ p := by
        change (ε : ℝ) ≤ max (W (min k N) ω) 0 ^ p at htk
        rwa [min_eq_left hk_le] at htk
      have hmax_ge : t ≤ max (W k ω) 0 :=
        (Real.rpow_le_rpow_iff ht.le (le_max_right _ 0) hp0).mp htk'
      rcases le_total (W k ω) 0 with hle0 | hge0
      · rw [max_eq_right hle0] at hmax_ge; linarith
      · rwa [max_eq_left hge0] at hmax_ge
  have hint_UN : Integrable (fun ω ↦ max (W N ω) 0 ^ p) P := by
    simpa only [Real.norm_of_nonneg (le_max_right _ (0 : ℝ)), ENNReal.toReal_ofReal hp0.le] using
      hWN.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  have hUN_eq : U N = fun ω ↦ max (W N ω) 0 := by simp [U, Wp]
  have hset_int_le : ∫ ω in {ω | (ε : ℝ) ≤
      (Finset.range (N + 1)).sup' nonempty_range_add_one fun k ↦ U k ω ^ p}, U N ω ^ p ∂P ≤
      ∫ ω, max (W N ω) 0 ^ p ∂P := by
    simp_rw [hUN_eq]
    exact setIntegral_le_integral hint_UN
      (ae_of_all P fun _ ↦ Real.rpow_nonneg (le_max_right _ 0) p)
  have hreal : ENNReal.ofReal (t ^ p * P.real {ω | ∃ k ≤ N, t ≤ W k ω}) ≤
      ENNReal.ofReal (∫ ω, max (W N ω) 0 ^ p ∂P) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le p),
      show ENNReal.ofReal (t ^ p) = (ε : ℝ≥0∞) from (ENNReal.ofReal_eq_coe_nnreal _).trans rfl,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _), hset]
    exact hmax.trans (ENNReal.ofReal_le_ofReal hset_int_le)
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ 0) p)).mp hreal

end MeasureTheory

/-! ### 3. Random Matrix Product Moment Bounds -/

namespace ProbabilityTheory

section RandomMatrixProductMoments

private lemma integrable_rpow_of_memLp_real {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma integrable_schattenNorm_rpow {Ω m_idx n_idx : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype m_idx] [Fintype n_idx] [DecidableEq n_idx]
    {Y : Ω → Matrix m_idx n_idx ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hY : MemLp Y (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ Matrix.schattenNorm p (Y ω) ^ p) P := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hmeas : AEStronglyMeasurable (fun ω ↦ Matrix.schattenNorm p (Y ω) ^ p) P :=
    (((Matrix.continuous_schattenNorm hp).rpow_const
      fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable hY.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ (Fintype.card n_idx : ℝ) * ‖Y ω‖ ^ p) P :=
    ((integrable_rpow_of_memLp_real hp0 hY.norm).const_mul (Fintype.card n_idx : ℝ)).congr
      (ae_of_all P fun ω ↦ by simp [abs_of_nonneg (norm_nonneg (Y ω))])
  refine hdom.mono' hmeas (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)]
  calc Matrix.schattenNorm p (Y ω) ^ p
      ≤ ((Fintype.card n_idx : ℝ) ^ (1 / p) * ‖Y ω‖) ^ p :=
        Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
          (Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp0 (Y ω)) hp0.le
    _ = (Fintype.card n_idx : ℝ) * ‖Y ω‖ ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _)]
        rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card n_idx) : (0 : ℝ) ≤ _) with h0 | hpos
        · rw [← h0, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
        · rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]

private def matrixEntryCLM {m_idx n_idx : Type*} [Fintype m_idx] [Fintype n_idx]
    [DecidableEq n_idx] (i : m_idx) (j : n_idx) : Matrix m_idx n_idx ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      simpa only [one_mul] using Matrix.norm_apply_le_l2_opNorm M i j

private lemma indepFun_last_of_iIndepFun_fin {Ω α : Type*} {m₀ : MeasurableSpace Ω}
    [mα : MeasurableSpace α] {P : Measure Ω} {n : ℕ} {Y : Fin (n + 1) → Ω → α}
    (hY_ind : iIndepFun Y P) (hY_sm : ∀ i, Measurable (Y i)) :
    Indep (MeasurableSpace.comap (Y (Fin.last n)) mα)
      (⨆ i : Fin n, MeasurableSpace.comap (Y i.castSucc) mα) P := by
  have h1 : MeasurableSpace.comap (Y (Fin.last n)) mα =
      ⨆ k ∈ ({Fin.last n} : Set (Fin (n + 1))), MeasurableSpace.comap (Y k) mα := by
    simp
  have h2 : (⨆ i : Fin n, MeasurableSpace.comap (Y i.castSucc) mα) =
      ⨆ k ∈ (Set.range (Fin.castSucc : Fin n → Fin (n + 1))),
        MeasurableSpace.comap (Y k) mα :=
    (iSup_range (g := fun k : Fin (n + 1) ↦ MeasurableSpace.comap (Y k) mα)
      (f := (Fin.castSucc : Fin n → Fin (n + 1)))).symm
  rw [h1, h2]
  refine indep_iSup_of_disjoint (fun k ↦ (hY_sm k).comap_le) hY_ind ?_
  rw [Set.disjoint_singleton_left]
  rintro ⟨i, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma stronglyMeasurable_reverseProd_comap {Ω d : Type*} [Fintype d] [DecidableEq d] :
    ∀ (k n : ℕ) (_hkn : k ≤ n) (Y : Fin (n + 1) → Ω → Matrix d d ℝ),
      StronglyMeasurable[⨆ i : Fin n,
        MeasurableSpace.comap (Y i.castSucc) (inferInstance : MeasurableSpace (Matrix d d ℝ))]
        (fun ω ↦ Matrix.reverseProd (fun j ↦ if hj : j < n + 1 then Y ⟨j, hj⟩ ω else 1) k)
  | 0, _, _, _ => stronglyMeasurable_const
  | k + 1, n, hkn, Y => by
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    let ik : Fin n := ⟨k, hk_lt⟩
    let f_ms : Fin n → MeasurableSpace Ω := fun i ↦
      MeasurableSpace.comap (Y i.castSucc) (inferInstance : MeasurableSpace (Matrix d d ℝ))
    have hYk : StronglyMeasurable[⨆ i : Fin n, f_ms i] (Y ik.castSucc) :=
      ((comap_measurable (Y ik.castSucc)).stronglyMeasurable).mono (le_iSup f_ms ik)
    have hrec := stronglyMeasurable_reverseProd_comap k n hk_lt.le Y
    have hprod := continuous_mul.comp_stronglyMeasurable (hYk.prodMk hrec)
    have hfn : (fun ω ↦ Y ik.castSucc ω *
        Matrix.reverseProd (fun j ↦ if hj : j < n + 1 then Y ⟨j, hj⟩ ω else 1) k) =
        fun ω ↦ Matrix.reverseProd (fun j ↦ if hj : j < n + 1 then Y ⟨j, hj⟩ ω else 1) (k + 1) := by
      ext ω r c
      have hk_lt1 : k < n + 1 := Nat.lt_succ_of_lt hk_lt
      simp only [Matrix.reverseProd_succ, hk_lt1, ↓reduceDIte]
      rfl
    rwa [← hfn]

/-- Almost-sure congruence along `Matrix.reverseProd`. -/
theorem reverseProd_ae_eq {Ω d : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [Fintype d] [DecidableEq d] {k : ℕ} {Y₁ Y₂ : ℕ → Ω → Matrix d d ℝ}
    (h : ∀ i < k, Y₁ i =ᵐ[P] Y₂ i) :
    (fun ω ↦ Matrix.reverseProd (fun i ↦ Y₁ i ω) k) =ᵐ[P]
      (fun ω ↦ Matrix.reverseProd (fun i ↦ Y₂ i ω) k) := by
  induction k with
  | zero => exact EventuallyEq.rfl
  | succ k ih =>
    filter_upwards [h k (Nat.lt_succ_self k),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)] with ω h1 h2
    simp only [Matrix.reverseProd_succ, h1, h2]

variable {Ω d : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype d] [DecidableEq d]

/-- **Expectation factorization for independent random matrix products**: if
`Y 0, …, Y (n - 1) : Ω → Matrix d d ℝ` are mutually independent and integrable, then
`ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) n` is integrable and its Bochner expectation equals
`Matrix.reverseProd (fun i ↦ ∫ ω, Y i ω ∂P) n`. -/
theorem integral_reverseProd_eq {n : ℕ} {Y : ℕ → Ω → Matrix d d ℝ}
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P) :
    Integrable (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) n) P ∧
      (∫ ω, Matrix.reverseProd (fun i ↦ Y i ω) n ∂P) =
        Matrix.reverseProd (fun i ↦ ∫ ω, Y i ω ∂P) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpre_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P :=
      hY_ind.precomp (Fin.castSucc_injective n)
    obtain ⟨hZn_int, hZn_eq⟩ := ih hpre_ind (fun i hi ↦ hY_int i (Nat.lt_succ_of_lt hi))
    let Y' : Fin (n + 1) → Ω → Matrix d d ℝ := fun i ↦ (hY_int i i.isLt).1.mk (Y i)
    have hY'_sm : ∀ i, StronglyMeasurable (Y' i) :=
      fun i ↦ (hY_int i i.isLt).1.stronglyMeasurable_mk
    have hY'_ae : ∀ i : Fin (n + 1), Y i =ᵐ[P] Y' i := fun i ↦ (hY_int i i.isLt).1.ae_eq_mk
    have hY'_ind : iIndepFun (m := fun _ ↦ inferInstance) Y' P := hY_ind.congr fun i ↦ hY'_ae i
    have hg_le : (⨆ i : Fin n,
        MeasurableSpace.comap (Y' i.castSucc) (inferInstance : MeasurableSpace _)) ≤ m₀ :=
      iSup_le fun i ↦ (hY'_sm i.castSucc).measurable.comap_le
    have hind_last := indepFun_last_of_iIndepFun_fin hY'_ind fun i ↦ (hY'_sm i).measurable
    let Z' : Ω → Matrix d d ℝ :=
      fun ω ↦ Matrix.reverseProd (fun j ↦ if hj : j < n + 1 then Y' ⟨j, hj⟩ ω else 1) n
    have hZ'_sm : StronglyMeasurable[⨆ i : Fin n,
        MeasurableSpace.comap (Y' i.castSucc) (inferInstance : MeasurableSpace _)] Z' :=
      stronglyMeasurable_reverseProd_comap n n le_rfl Y'
    have hZ_ae : (fun ω ↦ Matrix.reverseProd (fun j ↦ Y j ω) n) =ᵐ[P] Z' :=
      reverseProd_ae_eq fun j hj ↦ by
        have hj' : j < n + 1 := Nat.lt_succ_of_lt hj
        filter_upwards [hY'_ae ⟨j, hj'⟩] with ω hω
        change Y j ω = if h : j < n + 1 then Y' ⟨j, h⟩ ω else 1
        simp only [hj', ↓reduceDIte, hω]
    have hZ'_int : Integrable Z' P := hZn_int.congr hZ_ae
    have hYn'_int : Integrable (Y' (Fin.last n)) P :=
      (hY_int n (Nat.lt_succ_self n)).congr (hY'_ae (Fin.last n))
    have hind_pair : IndepFun (Y' (Fin.last n)) Z' P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind_last le_rfl hZ'_sm.measurable.comap_le
    have hprod_int' : Integrable (fun ω ↦ Y' (Fin.last n) ω * Z' ω) P := by
      have hsm_p : StronglyMeasurable[m₀] (fun ω ↦ Y' (Fin.last n) ω * Z' ω) :=
        continuous_mul.comp_stronglyMeasurable ((hY'_sm (Fin.last n)).prodMk (hZ'_sm.mono hg_le))
      have hsm : AEStronglyMeasurable (fun ω ↦ Y' (Fin.last n) ω * Z' ω) P :=
        hsm_p.aestronglyMeasurable
      have hentry_int : ∀ r c : d, Integrable (fun ω ↦ (Y' (Fin.last n) ω * Z' ω) r c) P := by
        intro r c; simp_rw [Matrix.mul_apply]
        refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
        exact (hind_pair.comp (matrixEntryCLM r j).continuous.measurable
          (matrixEntryCLM j c).continuous.measurable).integrable_mul
          ((matrixEntryCLM r j).integrable_comp hYn'_int)
          ((matrixEntryCLM j c).integrable_comp hZ'_int)
      have hnorm_dom :
          Integrable (fun ω ↦ ∑ r : d, ∑ c : d, |(Y' (Fin.last n) ω * Z' ω) r c|) P :=
        integrable_finsetSum Finset.univ fun r _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ (hentry_int r c).norm
      refine hnorm_dom.mono' hsm (ae_of_all P fun ω ↦ ?_)
      set M := Y' (Fin.last n) ω * Z' ω
      have hM_le : ‖M‖ ≤ Matrix.schattenNorm 2 M :=
        Matrix.l2_opNorm_le_schattenNorm two_pos M
      have hsch_sq : Matrix.schattenNorm 2 M ^ 2 = ∑ r : d, ∑ c : d, |M r c| ^ 2 := by
        rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]
        simp only [RCLike.re_to_real, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, star_trivial, ← sq, sq_abs]
        rw [Finset.sum_comm]
      have hsum_sq : ∑ r : d, ∑ c : d, |M r c| ^ 2 ≤ (∑ r : d, ∑ c : d, |M r c|) ^ 2 := by
        have h1 : ∀ r : d, ∑ c : d, |M r c| ^ 2 ≤ (∑ c : d, |M r c|) ^ 2 := fun r ↦
          Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
        calc ∑ r : d, ∑ c : d, |M r c| ^ 2
            ≤ ∑ r : d, (∑ c : d, |M r c|) ^ 2 := Finset.sum_le_sum fun r _ ↦ h1 r
          _ ≤ (∑ r : d, ∑ c : d, |M r c|) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hS_nn : 0 ≤ ∑ r : d, ∑ c : d, |M r c| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hsch_le : Matrix.schattenNorm 2 M ≤ ∑ r : d, ∑ c : d, |M r c| := by
        rw [← Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 M), hsch_sq]
        exact (Real.sqrt_le_sqrt hsum_sq).trans_eq (Real.sqrt_sq hS_nn)
      exact hM_le.trans hsch_le
    have hprod_ae : (fun ω ↦ Y n ω * Matrix.reverseProd (fun j ↦ Y j ω) n) =ᵐ[P]
        fun ω ↦ Y' (Fin.last n) ω * Z' ω := by
      filter_upwards [hY'_ae (Fin.last n), hZ_ae] with ω h1 h2
      simpa only [Fin.val_last] using congrArg₂ (· * ·) h1 h2
    refine ⟨hprod_int'.congr hprod_ae.symm, ?_⟩
    have hrev_succ : (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) (n + 1)) =
        fun ω ↦ Y n ω * Matrix.reverseProd (fun j ↦ Y j ω) n := by
      ext ω r c; simp [Matrix.reverseProd_succ]
    have hYn_eq : ∫ ω, Y n ω ∂P = ∫ ω, Y' (Fin.last n) ω ∂P :=
      integral_congr_ae (hY'_ae (Fin.last n))
    have hZ_int_eq : ∫ ω, Matrix.reverseProd (fun i ↦ Y i ω) n ∂P = ∫ ω, Z' ω ∂P :=
      integral_congr_ae hZ_ae
    rw [hrev_succ, integral_congr_ae hprod_ae, Matrix.reverseProd_succ, ← hZn_eq, hYn_eq, hZ_int_eq]
    ext r c
    have eval_int : ∀ (F : Ω → Matrix d d ℝ), Integrable F P →
        (∫ ω, F ω ∂P) r c = ∫ ω, F ω r c ∂P :=
      fun F hF ↦ ((matrixEntryCLM r c).integral_comp_comm hF).symm
    have h_entry_prod_int : ∀ j : d, Integrable
        (fun ω ↦ (matrixEntryCLM r j ∘ Y' (Fin.last n)) ω * (matrixEntryCLM j c ∘ Z') ω) P :=
      fun j ↦ (hind_pair.comp (matrixEntryCLM r j).continuous.measurable
        (matrixEntryCLM j c).continuous.measurable).integrable_mul
        ((matrixEntryCLM r j).integrable_comp hYn'_int)
        ((matrixEntryCLM j c).integrable_comp hZ'_int)
    have h_sum_int :
        (∫ ω, (Y' (Fin.last n) ω * Z' ω) r c ∂P) =
          ∑ j : d, ∫ ω, Y' (Fin.last n) ω r j * Z' ω j c ∂P := by
      simp_rw [Matrix.mul_apply]
      exact integral_finsetSum Finset.univ fun j _ ↦ h_entry_prod_int j
    rw [eval_int _ hprod_int', h_sum_int, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul_eq :
        ∫ ω, (matrixEntryCLM r j ∘ Y' (Fin.last n)) ω * (matrixEntryCLM j c ∘ Z') ω ∂P =
          (∫ ω, (matrixEntryCLM r j ∘ Y' (Fin.last n)) ω ∂P) *
            ∫ ω, (matrixEntryCLM j c ∘ Z') ω ∂P :=
      (hind_pair.comp (matrixEntryCLM r j).continuous.measurable
        (matrixEntryCLM j c).continuous.measurable).integral_fun_mul_eq_mul_integral
        ((matrixEntryCLM r j).integrable_comp hYn'_int).aestronglyMeasurable
        ((matrixEntryCLM j c).integrable_comp hZ'_int).aestronglyMeasurable
    change ∫ ω, (matrixEntryCLM r j ∘ Y' (Fin.last n)) ω * (matrixEntryCLM j c ∘ Z') ω ∂P = _
    rw [hmul_eq]
    have hl1 : ∫ ω, (matrixEntryCLM r j ∘ Y' (Fin.last n)) ω ∂P =
        (∫ ω, Y' (Fin.last n) ω ∂P) r j :=
      ((matrixEntryCLM r j).integral_comp_comm hYn'_int)
    have hl2 : ∫ ω, (matrixEntryCLM j c ∘ Z') ω ∂P = (∫ ω, Z' ω ∂P) j c :=
      ((matrixEntryCLM j c).integral_comp_comm hZ'_int)
    rw [hl1, hl2]

/-- **Simultaneous uncentered and centered Schatten-`p` (`p ≥ 2`) `L^p` membership and
`(2 / p)`-moment bounds** for independent random matrix products. -/
theorem memLp_and_rpow_integral_schattenNorm_reverseProd_le {n : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_nn : ∀ i < n, 0 ≤ m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    let E_n := Matrix.reverseProd (fun i ↦ ∫ ω, Y i ω ∂P) n
    MemLp (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) n) (ENNReal.ofReal p) P ∧
    MemLp (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) n - E_n) (ENNReal.ofReal p) P ∧
    (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^ (2 / p) ≤
      (Fintype.card d : ℝ) ^ (2 / p) *
        ∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2) ∧
    (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n - E_n) ^ p ∂P) ^ (2 / p) ≤
      (Fintype.card d : ℝ) ^ (2 / p) *
        (∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2) -
          ∏ i ∈ Finset.range n, m i ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  induction n with
  | zero =>
    refine ⟨memLp_const 1, by simp, ?_, ?_⟩
    · simp only [Matrix.reverseProd_zero, Matrix.schattenNorm_one_eq_card_rpow hp0,
        Finset.range_zero, Finset.prod_empty, mul_one, integral_const, probReal_univ, one_smul]
      rcases eq_or_lt_of_le (Nat.cast_nonneg (Fintype.card d) : (0 : ℝ) ≤ _) with h0 | hpos
      · rw [← h0, Real.zero_rpow (one_div_pos.mpr hp0).ne', Real.zero_rpow hp0.ne']
      · rw [← Real.rpow_mul hpos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    · simp [Matrix.reverseProd_zero, Matrix.schattenNorm_zero hp0, Real.zero_rpow hp0.ne',
        Real.zero_rpow (div_pos two_pos hp0).ne']
  | succ n ih =>
    have hpre_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P :=
      hY_ind.precomp (Fin.castSucc_injective n)
    obtain ⟨_, _, hZn_bd, hWn_bd⟩ := ih hpre_ind
      (fun i hi ↦ hY_int i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hm_nn i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hσ_nn i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hmean_norm i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hdev_norm i (Nat.lt_succ_of_lt hi))
    let A : ℕ → Matrix d d ℝ := fun i ↦ ∫ ω, Y i ω ∂P
    let Y' : Fin (n + 1) → Ω → Matrix d d ℝ := fun i ↦
      let mk_i := (hY_int i i.isLt).1.mk (Y i)
      Set.piecewise {ω | ‖mk_i ω - A i‖ ≤ σ i} mk_i (fun _ ↦ A i)
    have hY'_sm : ∀ i, StronglyMeasurable (Y' i) := fun i ↦ by
      let mk_i := (hY_int i i.isLt).1.mk (Y i)
      have hsm_mk : StronglyMeasurable mk_i := (hY_int i i.isLt).1.stronglyMeasurable_mk
      have hmeas_set : MeasurableSet[m₀] {ω | ‖mk_i ω - A i‖ ≤ σ i} :=
        measurableSet_le (hsm_mk.sub stronglyMeasurable_const).norm.measurable measurable_const
      exact hsm_mk.piecewise hmeas_set stronglyMeasurable_const
    have hY'_ae : ∀ i : Fin (n + 1), Y i =ᵐ[P] Y' i := fun i ↦ by
      filter_upwards [(hY_int i i.isLt).1.ae_eq_mk, hdev_norm i i.isLt] with ω hmk hdev
      have hmem : ω ∈ {ω' | ‖(hY_int i i.isLt).1.mk (Y i) ω' - A i‖ ≤ σ i} := by
        simpa only [Set.mem_ofPred_eq, ← hmk] using hdev
      simp only [Y', Set.piecewise_eq_of_mem _ _ _ hmem, hmk]
    have hY'_dev : ∀ (i : Fin (n + 1)) (ω : Ω), ‖Y' i ω - A i‖ ≤ σ i := fun i ω ↦ by
      dsimp only [Y']
      by_cases hω : ω ∈ {ω' | ‖(hY_int i i.isLt).1.mk (Y i) ω' - A i‖ ≤ σ i}
      · rw [Set.piecewise_eq_of_mem _ _ _ hω]; exact hω
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω, sub_self, norm_zero]; exact hσ_nn i i.isLt
    have hY'_norm : ∀ (i : Fin (n + 1)) (ω : Ω), ‖Y' i ω‖ ≤ m i + σ i := fun i ω ↦ by
      have h1 := norm_add_le (Y' i ω - A i) (A i); rw [sub_add_cancel] at h1
      linarith [hY'_dev i ω, hmean_norm i i.isLt]
    have hY'_ind : iIndepFun (m := fun _ ↦ inferInstance) Y' P := hY_ind.congr fun i ↦ hY'_ae i
    let g_n : MeasurableSpace Ω :=
      ⨆ i : Fin n, MeasurableSpace.comap (Y' i.castSucc) (inferInstance : MeasurableSpace _)
    have hg_le : g_n ≤ m₀ := iSup_le fun i ↦ (hY'_sm i.castSucc).measurable.comap_le
    have hind_last := indepFun_last_of_iIndepFun_fin hY'_ind fun i ↦ (hY'_sm i).measurable
    let Z' : ℕ → Ω → Matrix d d ℝ := fun k ω ↦
      Matrix.reverseProd (fun j ↦ if hj : j < n + 1 then Y' ⟨j, hj⟩ ω else 1) k
    have hZ'_ae : ∀ k ≤ n + 1,
        (fun ω ↦ Matrix.reverseProd (fun j ↦ Y j ω) k) =ᵐ[P] Z' k := fun k hk ↦
      reverseProd_ae_eq fun j hj ↦ by
        have hj' : j < n + 1 := lt_of_lt_of_le hj hk
        filter_upwards [hY'_ae ⟨j, hj'⟩] with ω hω
        change Y j ω = if h : j < n + 1 then Y' ⟨j, h⟩ ω else 1
        simp only [hj', ↓reduceDIte, hω]
    have hZ'_sm_gn : StronglyMeasurable[g_n] (Z' n) :=
      stronglyMeasurable_reverseProd_comap n n le_rfl Y'
    have hZ'_bdd : ∀ k ≤ n + 1, ∀ ω, ‖Z' k ω‖ ≤ ∏ j ∈ Finset.range k, (m j + σ j) := by
      intro k hk ω
      refine (Matrix.norm_reverseProd_le _ k).trans
        (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_)
      have hj_lt : j < n + 1 := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      simp only [hj_lt, ↓reduceDIte]
      exact hY'_norm ⟨j, hj_lt⟩ ω
    have hZ'_Lp : ∀ k ≤ n + 1, MemLp (Z' k) (ENNReal.ofReal p) P := fun k hk ↦ by
      have hsm_k : StronglyMeasurable[m₀] (Z' k) := by
        clear ih
        induction k with
        | zero => exact stronglyMeasurable_const
        | succ j ihj =>
          have hj_lt : j < n + 1 := lt_of_lt_of_le (Nat.lt_succ_self j) hk
          have h1 : StronglyMeasurable[m₀]
              (fun ω ↦ if hj : j < n + 1 then Y' ⟨j, hj⟩ ω else 1) := by
            have hfn : (fun ω ↦ if hj : j < n + 1 then Y' ⟨j, hj⟩ ω else 1) =
                Y' ⟨j, hj_lt⟩ := by
              ext ω; simp [hj_lt]
            rw [hfn]; exact hY'_sm ⟨j, hj_lt⟩
          exact continuous_mul.comp_stronglyMeasurable (h1.prodMk (ihj hj_lt.le))
      exact MemLp.of_bound hsm_k.aestronglyMeasurable _ (ae_of_all P (hZ'_bdd k hk))
    let Δn : Ω → Matrix d d ℝ := fun ω ↦ Y' (Fin.last n) ω - A n
    have hΔn_sm : StronglyMeasurable[MeasurableSpace.comap (Y' (Fin.last n)) inferInstance] Δn :=
      ((comap_measurable (Y' (Fin.last n))).stronglyMeasurable).sub stronglyMeasurable_const
    have hΔn_int : Integrable Δn P :=
      MemLp.integrable (q := 1) le_rfl
        (MemLp.of_bound (hΔn_sm.mono (hY'_sm (Fin.last n)).measurable.comap_le).aestronglyMeasurable
          (σ n) (ae_of_all P (hY'_dev (Fin.last n))))
    have hΔn_mean : ∫ ω, Δn ω ∂P = 0 := by
      dsimp only [Δn]
      rw [integral_sub ((hY_int n (Nat.lt_succ_self n)).congr (hY'_ae (Fin.last n)))
        (integrable_const (A n)), integral_congr_ae (hY'_ae (Fin.last n)).symm]; simp [A]
    have hΔn_ce : P[Δn | g_n] =ᵐ[P] 0 := by
      have : SigmaFinite (P.trim hg_le) := by infer_instance
      filter_upwards [condExp_indep_eq (hY'_sm (Fin.last n)).measurable.comap_le hg_le
        hΔn_sm hind_last] with ω hω
      simp [hω, hΔn_mean]
    let Dn : Ω → Matrix d d ℝ := fun ω ↦ Δn ω * Z' n ω
    have hDn_Lp : MemLp Dn (ENNReal.ofReal p) P := by
      have hsm : StronglyMeasurable[m₀] Dn :=
        continuous_mul.comp_stronglyMeasurable
          ((hΔn_sm.mono (hY'_sm (Fin.last n)).measurable.comap_le).prodMk (hZ'_sm_gn.mono hg_le))
      refine MemLp.of_bound hsm.aestronglyMeasurable
        (σ n * ∏ j ∈ Finset.range n, (m j + σ j)) (ae_of_all P fun ω ↦ ?_)
      exact (norm_mul_le _ _).trans (mul_le_mul (hY'_dev (Fin.last n) ω)
        (hZ'_bdd n (Nat.le_succ n) ω) (norm_nonneg _) (hσ_nn n (Nat.lt_succ_self n)))
    have hDn_int : Integrable Dn P :=
      hDn_Lp.integrable (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1)
    have hDn_ce : P[Dn | g_n] =ᵐ[P] 0 := by
      let B := ContinuousLinearMap.mul ℝ (Matrix d d ℝ)
      filter_upwards [condExp_bilin_of_stronglyMeasurable_right B hZ'_sm_gn hDn_int hΔn_int,
        hΔn_ce] with ω h1 h2
      simp only [B, ContinuousLinearMap.mul_apply', Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, Matrix.zero_mul]
    have hmul_bd : ∀ {c_op : ℝ} (_hc : 0 ≤ c_op) (L U : Ω → Matrix d d ℝ),
        (∀ ω, ‖L ω‖ ≤ c_op) → MemLp (fun ω ↦ L ω * U ω) (ENNReal.ofReal p) P →
        MemLp U (ENNReal.ofReal p) P →
        (∫ ω, Matrix.schattenNorm p (L ω * U ω) ^ p ∂P) ^ (2 / p) ≤
          c_op ^ 2 * (∫ ω, Matrix.schattenNorm p (U ω) ^ p ∂P) ^ (2 / p) := by
      intro c_op hc L U hL hLU hU
      have hint_le : ∫ ω, Matrix.schattenNorm p (L ω * U ω) ^ p ∂P ≤
          c_op ^ p * ∫ ω, Matrix.schattenNorm p (U ω) ^ p ∂P := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_schattenNorm_rpow hp1 hLU)
          ((integrable_schattenNorm_rpow hp1 hU).const_mul (c_op ^ p)) fun ω ↦ ?_
        calc Matrix.schattenNorm p (L ω * U ω) ^ p
            ≤ (‖L ω‖ * Matrix.schattenNorm p (U ω)) ^ p :=
              Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
                (Matrix.schattenNorm_mul_le_l2_opNorm_mul hp0 _ _) hp0.le
          _ ≤ (c_op * Matrix.schattenNorm p (U ω)) ^ p :=
              Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) (Matrix.schattenNorm_nonneg p _))
                (mul_le_mul_of_nonneg_right (hL ω) (Matrix.schattenNorm_nonneg p _)) hp0.le
          _ = c_op ^ p * Matrix.schattenNorm p (U ω) ^ p :=
              Real.mul_rpow hc (Matrix.schattenNorm_nonneg p _)
      calc (∫ ω, Matrix.schattenNorm p (L ω * U ω) ^ p ∂P) ^ (2 / p)
          ≤ (c_op ^ p * ∫ ω, Matrix.schattenNorm p (U ω) ^ p ∂P) ^ (2 / p) :=
            Real.rpow_le_rpow
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)
              hint_le (by positivity)
        _ = c_op ^ 2 * (∫ ω, Matrix.schattenNorm p (U ω) ^ p ∂P) ^ (2 / p) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hc p)
              (integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p),
              ← Real.rpow_mul hc, show p * (2 / p) = (2 : ℕ) by field_simp [hp0.ne']; norm_cast,
              Real.rpow_natCast]
    have hDn_schatten := hmul_bd (hσ_nn n (Nat.lt_succ_self n)) Δn (Z' n)
      (hY'_dev (Fin.last n)) hDn_Lp (hZ'_Lp n (Nat.le_succ n))
    have hZn_int_eq : ∫ ω, Matrix.schattenNorm p (Z' n ω) ^ p ∂P =
        ∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P :=
      integral_congr_ae ((hZ'_ae n (Nat.le_succ n)).symm.mono fun _ hω ↦ by simp [hω])
    have hWn_int_eq : ∫ ω, Matrix.schattenNorm p
          (Z' n ω - Matrix.reverseProd A n) ^ p ∂P =
        ∫ ω, Matrix.schattenNorm p
          (Matrix.reverseProd (fun i ↦ Y i ω) n - Matrix.reverseProd A n) ^ p ∂P :=
      integral_congr_ae ((hZ'_ae n (Nat.le_succ n)).symm.mono fun _ hω ↦ by simp [hω])
    rw [hZn_int_eq] at hDn_schatten
    have hZsucc_decomp : ∀ ω, Z' (n + 1) ω = A n * Z' n ω + Dn ω := fun ω ↦ by
      simp only [Z', Matrix.reverseProd_succ, Nat.lt_succ_self, ↓reduceDIte, Dn, Δn,
        sub_mul, add_sub_cancel]; rfl
    have hWsucc_decomp : ∀ ω, Z' (n + 1) ω - Matrix.reverseProd A (n + 1) =
        A n * (Z' n ω - Matrix.reverseProd A n) + Dn ω := fun ω ↦ by
      rw [hZsucc_decomp ω, Matrix.reverseProd_succ, mul_sub]; abel
    have hZ_Lp_succ : MemLp (fun ω ↦ Matrix.reverseProd (fun i ↦ Y i ω) (n + 1))
        (ENNReal.ofReal p) P :=
      (hZ'_Lp (n + 1) le_rfl).ae_eq (hZ'_ae (n + 1) le_rfl).symm
    let mulA : Matrix d d ℝ →L[ℝ] Matrix d d ℝ := ContinuousLinearMap.mul ℝ (Matrix d d ℝ) (A n)
    refine ⟨hZ_Lp_succ, hZ_Lp_succ.sub (memLp_const _), ?_, ?_⟩
    · have hAZ_Lp : MemLp (fun ω ↦ A n * Z' n ω) (ENNReal.ofReal p) P :=
        mulA.comp_memLp' (hZ'_Lp n (Nat.le_succ n))
      have hAZ_sm : StronglyMeasurable[g_n] (fun ω ↦ A n * Z' n ω) :=
        (continuous_const_mul (A n)).comp_stronglyMeasurable hZ'_sm_gn
      have hsmooth := rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero
        hg_le hp hAZ_Lp hDn_Lp hAZ_sm hDn_ce
      have hZsucc_int_eq :
          ∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) (n + 1)) ^ p ∂P =
            ∫ ω, Matrix.schattenNorm p (A n * Z' n ω + Dn ω) ^ p ∂P :=
        integral_congr_ae ((hZ'_ae (n + 1) le_rfl).mono fun ω hω ↦ by
          dsimp only
          rw [show Matrix.reverseProd (fun i ↦ Y i ω) (n + 1) = Z' (n + 1) ω from hω,
            hZsucc_decomp ω])
      have hAZ_bd := hmul_bd (hm_nn n (Nat.lt_succ_self n)) (fun _ ↦ A n) (Z' n)
        (fun _ ↦ hmean_norm n (Nat.lt_succ_self n)) hAZ_Lp (hZ'_Lp n (Nat.le_succ n))
      rw [hZn_int_eq] at hAZ_bd
      rw [hZsucc_int_eq, Finset.prod_range_succ]
      calc (∫ ω, Matrix.schattenNorm p (A n * Z' n ω + Dn ω) ^ p ∂P) ^ (2 / p)
          ≤ (∫ ω, Matrix.schattenNorm p (A n * Z' n ω) ^ p ∂P) ^ (2 / p) +
              max (p - 1) 2 * (∫ ω, Matrix.schattenNorm p (Dn ω) ^ p ∂P) ^ (2 / p) := hsmooth
        _ ≤ m n ^ 2 *
                (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^
                  (2 / p) +
              max (p - 1) 2 * (σ n ^ 2 *
                (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^
                  (2 / p)) := by gcongr
        _ = (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^
                (2 / p) * (m n ^ 2 + max (p - 1) 2 * σ n ^ 2) := by ring
        _ ≤ ((Fintype.card d : ℝ) ^ (2 / p) *
                ∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2)) *
              (m n ^ 2 + max (p - 1) 2 * σ n ^ 2) :=
            mul_le_mul_of_nonneg_right hZn_bd
              (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)))
        _ = (Fintype.card d : ℝ) ^ (2 / p) *
              ((∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2)) *
                (m n ^ 2 + max (p - 1) 2 * σ n ^ 2)) := by ring
    · have hAW_Lp : MemLp (fun ω ↦ A n * (Z' n ω - Matrix.reverseProd A n))
          (ENNReal.ofReal p) P :=
        mulA.comp_memLp' ((hZ'_Lp n (Nat.le_succ n)).sub (memLp_const _))
      have hAW_sm : StronglyMeasurable[g_n]
          (fun ω ↦ A n * (Z' n ω - Matrix.reverseProd A n)) :=
        (continuous_const_mul (A n)).comp_stronglyMeasurable
          (hZ'_sm_gn.sub stronglyMeasurable_const)
      have hsmooth := rpow_integral_schattenNorm_add_rpow_le_of_condExp_zero
        hg_le hp hAW_Lp hDn_Lp hAW_sm hDn_ce
      have hWsucc_int_eq :
          ∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) (n + 1) -
            Matrix.reverseProd A (n + 1)) ^ p ∂P =
            ∫ ω, Matrix.schattenNorm p
              (A n * (Z' n ω - Matrix.reverseProd A n) + Dn ω) ^ p ∂P :=
        integral_congr_ae ((hZ'_ae (n + 1) le_rfl).mono fun ω hω ↦ by
          dsimp only
          rw [show Matrix.reverseProd (fun i ↦ Y i ω) (n + 1) = Z' (n + 1) ω from hω,
            hWsucc_decomp ω])
      have hAW_bd := hmul_bd (hm_nn n (Nat.lt_succ_self n)) (fun _ ↦ A n)
        (fun ω ↦ Z' n ω - Matrix.reverseProd A n) (fun _ ↦ hmean_norm n (Nat.lt_succ_self n))
        hAW_Lp ((hZ'_Lp n (Nat.le_succ n)).sub (memLp_const _))
      rw [hWn_int_eq] at hAW_bd
      rw [hWsucc_int_eq, Finset.prod_range_succ, Finset.prod_range_succ]
      set Pn := ∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2)
      set Qn := ∏ i ∈ Finset.range n, m i ^ 2
      have hm_sq : m n ^ 2 * (Pn - Qn) + max (p - 1) 2 * σ n ^ 2 * Pn =
          Pn * (m n ^ 2 + max (p - 1) 2 * σ n ^ 2) - Qn * m n ^ 2 := by ring
      calc (∫ ω, Matrix.schattenNorm p
              (A n * (Z' n ω - Matrix.reverseProd A n) + Dn ω) ^ p ∂P) ^ (2 / p)
          ≤ (∫ ω, Matrix.schattenNorm p (A n * (Z' n ω - Matrix.reverseProd A n)) ^ p ∂P) ^
                (2 / p) +
              max (p - 1) 2 * (∫ ω, Matrix.schattenNorm p (Dn ω) ^ p ∂P) ^ (2 / p) := hsmooth
        _ ≤ m n ^ 2 *
                (∫ ω, Matrix.schattenNorm p
                  (Matrix.reverseProd (fun i ↦ Y i ω) n - Matrix.reverseProd A n) ^ p ∂P) ^
                  (2 / p) +
              max (p - 1) 2 * (σ n ^ 2 *
                (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^
                  (2 / p)) := by gcongr
        _ ≤ m n ^ 2 * ((Fintype.card d : ℝ) ^ (2 / p) * (Pn - Qn)) +
              max (p - 1) 2 * (σ n ^ 2 * ((Fintype.card d : ℝ) ^ (2 / p) * Pn)) := by
            gcongr
        _ = (Fintype.card d : ℝ) ^ (2 / p) *
              (m n ^ 2 * (Pn - Qn) + max (p - 1) 2 * σ n ^ 2 * Pn) := by ring
        _ = (Fintype.card d : ℝ) ^ (2 / p) *
              (Pn * (m n ^ 2 + max (p - 1) 2 * σ n ^ 2) - Qn * m n ^ 2) := by rw [hm_sq]

/-- **Uncentered random matrix product Schatten-`p` (`p ≥ 2`) moment bound**. -/
theorem rpow_integral_schattenNorm_reverseProd_le {n : ℕ} {Y : ℕ → Ω → Matrix d d ℝ}
    {m σ : ℕ → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_nn : ∀ i < n, 0 ≤ m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n) ^ p ∂P) ^ (2 / p) ≤
      (Fintype.card d : ℝ) ^ (2 / p) *
        ∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2) :=
  (memLp_and_rpow_integral_schattenNorm_reverseProd_le
    hp hY_ind hY_int hm_nn hσ_nn hmean_norm hdev_norm).2.2.1

/-- **Centered random matrix product Schatten-`p` (`p ≥ 2`) moment bound**. -/
theorem rpow_integral_schattenNorm_reverseProd_sub_le {n : ℕ} {Y : ℕ → Ω → Matrix d d ℝ}
    {m σ : ℕ → ℝ} {p : ℝ} (hp : 2 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_nn : ∀ i < n, 0 ≤ m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n) ^ p ∂P) ^ (2 / p) ≤
      (Fintype.card d : ℝ) ^ (2 / p) *
        (∏ i ∈ Finset.range n, (m i ^ 2 + max (p - 1) 2 * σ i ^ 2) -
          ∏ i ∈ Finset.range n, m i ^ 2) :=
  (memLp_and_rpow_integral_schattenNorm_reverseProd_le
    hp hY_ind hY_int hm_nn hσ_nn hmean_norm hdev_norm).2.2.2

/-- Exponential-factor `L^p` Schatten-`p` moment bound (`p ≥ 3`) for centered independent matrix
products with positive mean bounds `m i > 0`. -/
theorem rpow_one_div_integral_schattenNorm_reverseProd_sub_le_exp {n : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ} (hp : 3 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_pos : ∀ i < n, 0 < m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    (∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n) ^ p ∂P) ^ (1 / p) ≤
      (Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range n, m i) *
        Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range n, (σ i / m i) ^ 2) - 1) := by
  have hp2 : 2 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  set E_n := Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n
  set I_p := ∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n - E_n) ^ p ∂P
  set M_n := ∏ i ∈ Finset.range n, m i
  set v_n := ∑ i ∈ Finset.range n, (σ i / m i) ^ 2
  have hI_nn : 0 ≤ I_p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p
  have hM_pos : 0 < M_n := Finset.prod_pos fun i hi ↦ hm_pos i (Finset.mem_range.mp hi)
  have hM_sq : ∏ i ∈ Finset.range n, m i ^ 2 = M_n ^ 2 :=
    (Finset.prod_pow (Finset.range n) 2 m)
  have hmom := rpow_integral_schattenNorm_reverseProd_sub_le hp2 hY_ind hY_int
    (fun i hi ↦ (hm_pos i hi).le) hσ_nn hmean_norm hdev_norm
  rw [max_eq_left (by linarith : 2 ≤ p - 1)] at hmom
  have hprod_eq : ∏ i ∈ Finset.range n, (m i ^ 2 + (p - 1) * σ i ^ 2) =
      M_n ^ 2 * ∏ i ∈ Finset.range n, (1 + (p - 1) * (σ i / m i) ^ 2) := by
    rw [← hM_sq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hm_ne : m i ≠ 0 := (hm_pos i (Finset.mem_range.mp hi)).ne'
    field_simp [hm_ne]
  have hprod_exp : ∏ i ∈ Finset.range n, (1 + (p - 1) * (σ i / m i) ^ 2) ≤
      Real.exp ((p - 1) * v_n) := by
    calc ∏ i ∈ Finset.range n, (1 + (p - 1) * (σ i / m i) ^ 2)
        ≤ ∏ i ∈ Finset.range n, Real.exp ((p - 1) * (σ i / m i) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ ?_) fun i _ ↦ ?_
          · exact add_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))
          · simpa only [add_comm] using Real.add_one_le_exp ((p - 1) * (σ i / m i) ^ 2)
      _ = Real.exp (∑ i ∈ Finset.range n, (p - 1) * (σ i / m i) ^ 2) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp ((p - 1) * v_n) := by rw [← Finset.mul_sum]
  have hIp2 : I_p ^ (2 / p) ≤
      (Fintype.card d : ℝ) ^ (2 / p) * (M_n ^ 2 * (Real.exp ((p - 1) * v_n) - 1)) := by
    refine hmom.trans ?_
    rw [hM_sq, hprod_eq, show M_n ^ 2 * ∏ i ∈ Finset.range n, (1 + (p - 1) * (σ i / m i) ^ 2) -
        M_n ^ 2 = M_n ^ 2 * (∏ i ∈ Finset.range n, (1 + (p - 1) * (σ i / m i) ^ 2) - 1) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hprod_exp 1) (sq_nonneg _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hexp_ge : 1 ≤ Real.exp ((p - 1) * v_n) :=
    Real.one_le_exp (mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  calc I_p ^ (1 / p) = (I_p ^ (2 / p)) ^ ((1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hI_nn]; congr 1; ring
    _ ≤ ((Fintype.card d : ℝ) ^ (2 / p) *
          (M_n ^ 2 * (Real.exp ((p - 1) * v_n) - 1))) ^ ((1 / 2 : ℝ)) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI_nn _) hIp2 (by positivity)
    _ = ((Fintype.card d : ℝ) ^ (2 / p)) ^ ((1 / 2 : ℝ)) *
          (M_n ^ 2 * (Real.exp ((p - 1) * v_n) - 1)) ^ ((1 / 2 : ℝ)) :=
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hexp_ge))
    _ = (Fintype.card d : ℝ) ^ (1 / p) *
          (M_n * Real.sqrt (Real.exp ((p - 1) * v_n) - 1)) := by
        congr 1
        · rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
        · rw [Real.mul_rpow (sq_nonneg _) (sub_nonneg.mpr hexp_ge),
            ← Real.rpow_natCast M_n 2, ← Real.rpow_mul hM_pos.le,
            show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.sqrt_eq_rpow]
    _ = _ := by ring

/-- Operator-norm `L^p` moment bound (`p ≥ 3`) for centered independent matrix products with
`m i > 0`. -/
theorem rpow_one_div_integral_norm_reverseProd_sub_le_exp {n : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ} (hp : 3 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_pos : ∀ i < n, 0 < m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    (∫ ω, ‖Matrix.reverseProd (fun i ↦ Y i ω) n -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n‖ ^ p ∂P) ^ (1 / p) ≤
      (Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range n, m i) *
        Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range n, (σ i / m i) ^ 2) - 1) := by
  have hp2 : 2 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hLp := (memLp_and_rpow_integral_schattenNorm_reverseProd_le hp2 hY_ind hY_int
    (fun i hi ↦ (hm_pos i hi).le) hσ_nn hmean_norm hdev_norm).2.1
  have hint_norm : Integrable (fun ω ↦ ‖Matrix.reverseProd (fun i ↦ Y i ω) n -
      Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n‖ ^ p) P := by
    simpa only [abs_of_nonneg (norm_nonneg _)] using integrable_rpow_of_memLp_real hp0 hLp.norm
  have hint_sch := integrable_schattenNorm_rpow (by linarith : 1 ≤ p) hLp
  have hint_le :
      ∫ ω, ‖Matrix.reverseProd (fun i ↦ Y i ω) n -
          Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n‖ ^ p ∂P ≤
        ∫ ω, Matrix.schattenNorm p (Matrix.reverseProd (fun i ↦ Y i ω) n -
          Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n) ^ p ∂P :=
    integral_mono hint_norm hint_sch fun ω ↦
      Real.rpow_le_rpow (norm_nonneg _) (Matrix.l2_opNorm_le_schattenNorm hp0 _) hp0.le
  refine (Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_le (by positivity)).trans ?_
  exact rpow_one_div_integral_schattenNorm_reverseProd_sub_le_exp hp hY_ind hY_int
    hm_pos hσ_nn hmean_norm hdev_norm

/-- Additive-variance specialization (`V_n = ∑ σ_i^2`, assuming `1 ≤ m_i`) of
`rpow_one_div_integral_norm_reverseProd_sub_le_exp`. -/
theorem rpow_one_div_integral_norm_reverseProd_sub_le_exp_of_one_le {n : ℕ}
    {Y : ℕ → Ω → Matrix d d ℝ} {m σ : ℕ → ℝ} {p : ℝ} (hp : 3 ≤ p)
    (hY_ind : iIndepFun (m := fun _ : Fin n ↦ inferInstance) (fun i : Fin n ↦ Y i) P)
    (hY_int : ∀ i < n, Integrable (Y i) P)
    (hm_one : ∀ i < n, 1 ≤ m i) (hσ_nn : ∀ i < n, 0 ≤ σ i)
    (hmean_norm : ∀ i < n, ‖∫ ω, Y i ω ∂P‖ ≤ m i)
    (hdev_norm : ∀ i < n, ∀ᵐ ω ∂P, ‖Y i ω - ∫ ω', Y i ω' ∂P‖ ≤ σ i) :
    (∫ ω, ‖Matrix.reverseProd (fun i ↦ Y i ω) n -
        Matrix.reverseProd (fun i ↦ ∫ ω', Y i ω' ∂P) n‖ ^ p ∂P) ^ (1 / p) ≤
      (Fintype.card d : ℝ) ^ (1 / p) * (∏ i ∈ Finset.range n, m i) *
        Real.sqrt (Real.exp ((p - 1) * ∑ i ∈ Finset.range n, σ i ^ 2) - 1) := by
  have hm_pos : ∀ i < n, 0 < m i := fun i hi ↦ zero_lt_one.trans_le (hm_one i hi)
  refine (rpow_one_div_integral_norm_reverseProd_sub_le_exp hp hY_ind hY_int
    hm_pos hσ_nn hmean_norm hdev_norm).trans ?_
  have hsum : ∑ i ∈ Finset.range n, (σ i / m i) ^ 2 ≤ ∑ i ∈ Finset.range n, σ i ^ 2 :=
    Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀
      (div_nonneg (hσ_nn i (Finset.mem_range.mp hi)) (hm_pos i (Finset.mem_range.mp hi)).le)
      (div_le_self (hσ_nn i (Finset.mem_range.mp hi)) (hm_one i (Finset.mem_range.mp hi))) 2
  have hp1 : 0 ≤ p - 1 := by linarith
  have hpre : 0 ≤ (Fintype.card d : ℝ) ^ (1 / p) * ∏ i ∈ Finset.range n, m i :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.prod_nonneg fun i hi ↦ (hm_pos i (Finset.mem_range.mp hi)).le)
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hsum hp1)) 1)) hpre

end RandomMatrixProductMoments

end ProbabilityTheory

end
