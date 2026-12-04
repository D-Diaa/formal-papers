module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.FoxH
public import PaperLib.Analysis.SpecialFunctions.MeijerG

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Meijer $G$--Fox $H$ Bridge, Weighted $L^2$ Membership, and Prudnikov 2.24.1.1 Convolution

This module bridges `Real.meijerG` and `Complex.meijerGKernel` with `Hypergeometric.foxHReal`
and `Hypergeometric.foxHKernel`, establishes weighted $L^2$ Mellin-measure membership on open
vertical strips, proves block-permutation invariance of `Complex.meijerGKernel` and
`Real.meijerG`, and derives the general Prudnikov 2.24.1.1 Meijer-$G$ product convolution
integral via dual-line Mellin--Parseval duality.

## Main declarations

* `Complex.meijerGKernel_eq_foxHKernel`: identification of `Complex.meijerGKernel` with
  unit-scaling `Hypergeometric.foxHKernel`.
* `Complex.meijerGKernel_perm`, `Real.meijerGSeparated_perm_iff`, `Real.meijerGAbscissa_perm`,
  `Real.meijerG_perm`: invariance under index bijections preserving `< m`, `≥ m`, `< n`, `≥ n`.
* `Real.isFoxHOpenStrip_unit_of_meijerG`, `Real.meijerG_eq_foxHReal_of_isFoxHOpenStrip`,
  `Real.hasMellin_meijerG_of_isFoxHOpenStrip`, `Real.mellin_meijerG_of_isFoxHOpenStrip`:
  Cauchy contour shifting from `meijerGAbscissa` into an open Fox-$H$ strip and Mellin transform
  formulas for `Real.meijerG`.
* `Hypergeometric.foxHReal_eq_of_isFoxHOpenStrip`, `Hypergeometric.memLp_mellinMeasure_foxHReal`,
  `Real.memLp_mellinMeasure_meijerG`: contour independence and `MemLp · 2 (mellinMeasure σ)`.
* `Real.prodParamTop`, `Real.prodParamTop_def`, `Real.prodParamTop_lt_left`,
  `Real.prodParamTop_lt_right`, `Real.prodParamTop_ge_left`, `Real.prodParamTop_ge_right`,
  `Real.prodParamBot`, `Real.prodParamBot_def`, `Real.prodParamBot_lt_left`,
  `Real.prodParamBot_lt_right`, `Real.prodParamBot_ge_left`, `Real.prodParamBot_ge_right`,
  `Real.isFoxHOpenStrip_prod`, `Real.integrableOn_rpow_mul_meijerG_mul_meijerG`,
  `Real.integral_Ioi_rpow_mul_meijerG_mul_meijerG`: Prudnikov 2.24.1.1 product convolution
  formula, block-evaluation API, and open-strip preservation.
* `Real.integral_Ioi_meijerG_exp_neg_mul_exp_neg`,
  `Real.integral_Ioi_meijerG_exp_neg_sq_witness`, `Real.meijerG_perm_exp_swap_witness`,
  `Real.not_memLp_mellinMeasure_zero_meijerG_exp_neg`,
  `Real.not_integrableOn_rpow_zero_meijerG_exp_neg_sq`: concrete evaluations and sharpness.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Complex

/-! ### 1. Kernel Bridge and Block-Permutation Invariance -/

/-- Exact identification of `Complex.meijerGKernel` with the unit-scaling specialization
`A_j = 1`, `B_k = 1` of `Hypergeometric.foxHKernel`. -/
public theorem meijerGKernel_eq_foxHKernel (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ)
    (u : ℂ) :
    meijerGKernel m n a b u =
      Hypergeometric.foxHKernel m n a (fun _ ↦ 1) b (fun _ ↦ 1) u := by
  rw [meijerGKernel_def, Hypergeometric.foxHKernel_def]
  have hq :
      (∏ j : Fin q, if j.val < m then Gamma (b j + u) else (Gamma (1 - b j - u))⁻¹) =
        (∏ j : Fin q with j.1 < m, Gamma (b j + ((1 : ℝ) : ℂ) * u)) /
          (∏ j : Fin q with m ≤ j.1, Gamma (1 - b j - ((1 : ℝ) : ℂ) * u)) := by
    rw [Finset.prod_ite, Finset.prod_inv_distrib, div_eq_mul_inv]
    simp only [Complex.ofReal_one, one_mul, not_lt]
  have hp :
      (∏ j : Fin p, if j.val < n then Gamma (1 - a j - u) else (Gamma (a j + u))⁻¹) =
        (∏ j : Fin p with j.1 < n, Gamma (1 - a j - ((1 : ℝ) : ℂ) * u)) /
          (∏ j : Fin p with n ≤ j.1, Gamma (a j + ((1 : ℝ) : ℂ) * u)) := by
    rw [Finset.prod_ite, Finset.prod_inv_distrib, div_eq_mul_inv]
    simp only [Complex.ofReal_one, one_mul, not_lt]
  rw [hq, hp, div_mul_div_comm]

/-- Block-permutation invariance of `Complex.meijerGKernel`: any index bijections preserving
`< n` on upper parameters and `< m` on lower parameters leave `Complex.meijerGKernel`
invariant. -/
public theorem meijerGKernel_perm {m n p q p' q' : ℕ}
    {a : Fin p → ℂ} {b : Fin q → ℂ} {a' : Fin p' → ℂ} {b' : Fin q' → ℂ}
    (σa : Fin p' ≃ Fin p) (σb : Fin q' ≃ Fin q)
    (hσa : ∀ j : Fin p', (σa j).val < n ↔ j.val < n)
    (hσb : ∀ k : Fin q', (σb k).val < m ↔ k.val < m)
    (ha : ∀ j : Fin p', a' j = a (σa j))
    (hb : ∀ k : Fin q', b' k = b (σb k)) (u : ℂ) :
    meijerGKernel m n a' b' u = meijerGKernel m n a b u := by
  rw [meijerGKernel_def, meijerGKernel_def]
  congr 1
  · exact Fintype.prod_equiv σb _ _ fun k ↦ by simp only [hσb k, hb k]
  · exact Fintype.prod_equiv σa _ _ fun j ↦ by simp only [hσa j, ha j]

end Complex

namespace Real

/-- Block-permutation invariance of `Real.MeijerGSeparated`. -/
public theorem meijerGSeparated_perm_iff {m n p q p' q' : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {a' : Fin p' → ℝ} {b' : Fin q' → ℝ}
    (σa : Fin p' ≃ Fin p) (σb : Fin q' ≃ Fin q)
    (hσa : ∀ j : Fin p', (σa j).val < n ↔ j.val < n)
    (hσb : ∀ k : Fin q', (σb k).val < m ↔ k.val < m)
    (ha : ∀ j : Fin p', a' j = a (σa j))
    (hb : ∀ k : Fin q', b' k = b (σb k)) :
    MeijerGSeparated m n a' b' ↔ MeijerGSeparated m n a b := by
  have hp : p' = p := by simpa using Fintype.card_congr σa
  have hq : q' = q := by simpa using Fintype.card_congr σb
  simp only [meijerGSeparated_iff, hp, hq]
  constructor <;> rintro ⟨hmq, hnp, hsep⟩ <;> refine ⟨hmq, hnp, fun j k hj hk ↦ ?_⟩
  · have h := hsep (σa.symm j) (σb.symm k) ((hσa _).mp (by simpa using hj))
      ((hσb _).mp (by simpa using hk))
    simpa [ha, hb] using h
  · rw [ha j, hb k]
    exact hsep (σa j) (σb k) ((hσa j).mpr hj) ((hσb k).mpr hk)

private lemma filter_lt_nonempty_iff {p p' n : ℕ} (σ : Fin p' ≃ Fin p)
    (hσ : ∀ j : Fin p', (σ j).val < n ↔ j.val < n) :
    (Finset.univ.filter fun j : Fin p' ↦ j.val < n).Nonempty ↔
      (Finset.univ.filter fun j : Fin p ↦ j.val < n).Nonempty :=
  ⟨fun ⟨j', hj'⟩ ↦ ⟨σ j', Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hσ j').mpr (Finset.mem_filter.mp hj').2⟩⟩,
   fun ⟨j, hj⟩ ↦ ⟨σ.symm j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (hσ _).mp (by simpa using (Finset.mem_filter.mp hj).2)⟩⟩⟩

private lemma filter_lt_sup'_eq {p p' n : ℕ} (σ : Fin p' ≃ Fin p)
    (hσ : ∀ j : Fin p', (σ j).val < n ↔ j.val < n)
    {f : Fin p → ℝ} {f' : Fin p' → ℝ} (hf : ∀ j, f' j = f (σ j))
    (hne' : (Finset.univ.filter fun j : Fin p' ↦ j.val < n).Nonempty)
    (hne : (Finset.univ.filter fun j : Fin p ↦ j.val < n).Nonempty) :
    (Finset.univ.filter fun j : Fin p' ↦ j.val < n).sup' hne' f' =
      (Finset.univ.filter fun j : Fin p ↦ j.val < n).sup' hne f := by
  refine le_antisymm (Finset.sup'_le hne' _ fun j' hj' ↦ ?_)
    (Finset.sup'_le hne _ fun j hj ↦ ?_)
  · rw [hf j']
    exact Finset.le_sup' f (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hσ j').mpr (Finset.mem_filter.mp hj').2⟩)
  · have hmem : σ.symm j ∈ Finset.univ.filter fun j' : Fin p' ↦ j'.val < n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hσ _).mp (by simpa using (Finset.mem_filter.mp hj).2)⟩
    have heq : f j = f' (σ.symm j) := by rw [hf, Equiv.apply_symm_apply]
    rw [heq]
    exact Finset.le_sup' f' hmem

/-- Block-permutation invariance of the canonical contour abscissa `Real.meijerGAbscissa`. -/
public theorem meijerGAbscissa_perm {m n p q p' q' : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {a' : Fin p' → ℝ} {b' : Fin q' → ℝ}
    (σa : Fin p' ≃ Fin p) (σb : Fin q' ≃ Fin q)
    (hσa : ∀ j : Fin p', (σa j).val < n ↔ j.val < n)
    (hσb : ∀ k : Fin q', (σb k).val < m ↔ k.val < m)
    (ha : ∀ j : Fin p', a' j = a (σa j))
    (hb : ∀ k : Fin q', b' k = b (σb k)) :
    meijerGAbscissa m n a' b' = meijerGAbscissa m n a b := by
  let sm' : Finset (Fin q') := Finset.univ.filter (fun k : Fin q' ↦ k.val < m)
  let sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  let sn' : Finset (Fin p') := Finset.univ.filter (fun j : Fin p' ↦ j.val < n)
  let sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
  have hsm_iff : sm'.Nonempty ↔ sm.Nonempty := filter_lt_nonempty_iff σb hσb
  have hsn_iff : sn'.Nonempty ↔ sn.Nonempty := filter_lt_nonempty_iff σa hσa
  have hsup : ∀ (hsm' : sm'.Nonempty) (hsm : sm.Nonempty),
      sm'.sup' hsm' (fun k ↦ -b' k) = sm.sup' hsm (fun k ↦ -b k) :=
    fun hsm' hsm ↦ filter_lt_sup'_eq σb hσb (fun k ↦ congrArg Neg.neg (hb k)) hsm' hsm
  have hinf : ∀ (hsn' : sn'.Nonempty) (hsn : sn.Nonempty),
      sn'.inf' hsn' (fun j ↦ 1 - a' j) = sn.inf' hsn (fun j ↦ 1 - a j) := fun hsn' hsn ↦ by
    refine le_antisymm (Finset.le_inf' hsn _ fun j hj ↦ ?_)
      (Finset.le_inf' hsn' _ fun j' hj' ↦ ?_)
    · have hmem : σa.symm j ∈ sn' := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hσa _).mp (by simpa using (Finset.mem_filter.mp hj).2)⟩
      have heq : 1 - a j = 1 - a' (σa.symm j) := by rw [ha, Equiv.apply_symm_apply]
      rw [heq]
      exact Finset.inf'_le (fun j' ↦ 1 - a' j') hmem
    · rw [ha j']
      exact Finset.inf'_le (fun j ↦ 1 - a j) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hσa j').mpr (Finset.mem_filter.mp hj').2⟩)
  rw [meijerGAbscissa_def, meijerGAbscissa_def]; dsimp only
  by_cases hsm' : sm'.Nonempty <;> by_cases hsn' : sn'.Nonempty
  · have hsm := hsm_iff.mp hsm'; have hsn := hsn_iff.mp hsn'
    simp only [sm', sn', sm, sn, hsm', hsn', hsm, hsn, ↓reduceDIte, hsup hsm' hsm, hinf hsn' hsn]
  · have hsm := hsm_iff.mp hsm'; have hsn : ¬ sn.Nonempty := fun h ↦ hsn' (hsn_iff.mpr h)
    simp only [sm', sn', sm, sn, hsm', hsn', hsm, hsn, ↓reduceDIte, hsup hsm' hsm]
  · have hsm : ¬ sm.Nonempty := fun h ↦ hsm' (hsm_iff.mpr h); have hsn := hsn_iff.mp hsn'
    simp only [sm', sn', sm, sn, hsm', hsn', hsm, hsn, ↓reduceDIte, hinf hsn' hsn]
  · have hsm : ¬ sm.Nonempty := fun h ↦ hsm' (hsm_iff.mpr h)
    have hsn : ¬ sn.Nonempty := fun h ↦ hsn' (hsn_iff.mpr h)
    simp only [sm', sn', sm, sn, hsm', hsn', hsm, hsn, ↓reduceDIte]

/-- Block-permutation invariance of `Real.meijerG`: reordering upper parameters within `< n` and
`≥ n`, and lower parameters within `< m` and `≥ m`, leaves `Real.meijerG m n a b z` unchanged. -/
public theorem meijerG_perm {m n p q p' q' : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {a' : Fin p' → ℝ} {b' : Fin q' → ℝ}
    (σa : Fin p' ≃ Fin p) (σb : Fin q' ≃ Fin q)
    (hσa : ∀ j : Fin p', (σa j).val < n ↔ j.val < n)
    (hσb : ∀ k : Fin q', (σb k).val < m ↔ k.val < m)
    (ha : ∀ j : Fin p', a' j = a (σa j))
    (hb : ∀ k : Fin q', b' k = b (σb k)) (z : ℝ) :
    meijerG m n a' b' z = meijerG m n a b z := by
  rw [meijerG_def, meijerG_def]
  simp only [meijerGSeparated_perm_iff σa σb hσa hσb ha hb]
  split_ifs with hz
  · have hker :
        Complex.meijerGKernel m n (fun j ↦ (a' j : ℂ)) (fun k ↦ (b' k : ℂ)) =
          Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) :=
      funext fun u ↦ Complex.meijerGKernel_perm σa σb hσa hσb
        (fun j ↦ congrArg ((↑) : ℝ → ℂ) (ha j))
        (fun k ↦ congrArg ((↑) : ℝ → ℂ) (hb k)) u
    rw [meijerGAbscissa_perm σa σb hσa hσb ha hb, hker]
  · rfl

/-! ### 2. Open-Strip Bridge and Mellin Transform of `Real.meijerG` -/

private lemma card_filter_lt_fin {p n : ℕ} (hn : n ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ j.val < n).card = n := by
  have hbij : (Finset.univ.filter fun j : Fin p ↦ j.val < n).card = (Finset.range n).card :=
    Finset.card_bij (fun j _ ↦ j.val)
      (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_range.mp hi).trans_le hn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma card_filter_not_lt_fin {p n : ℕ} (hn : n ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ ¬ j.val < n).card = p - n := by
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin p ↦ j.val < n)
      (Finset.univ.filter fun j : Fin p ↦ ¬ j.val < n) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : (Finset.univ.filter fun j : Fin p ↦ j.val < n) ∪
      (Finset.univ.filter fun j : Fin p ↦ ¬ j.val < n) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (j.val < n)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_filter_lt_fin hn] at hsum
  omega

private lemma card_filter_ge_fin {p n : ℕ} (hn : n ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ n ≤ j.val).card = p - n := by
  have heq : (Finset.univ.filter fun j : Fin p ↦ n ≤ j.val) =
      Finset.univ.filter fun j : Fin p ↦ ¬ j.val < n := by
    ext j; simp only [Finset.mem_filter, not_lt]
  rw [heq, card_filter_not_lt_fin hn]

private lemma foxHConvergenceCoeff_unit_eq {m n p q : ℕ} (hm : m ≤ q) (hn : n ≤ p) :
    Hypergeometric.foxHConvergenceCoeff m n
        (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin q ↦ (1 : ℝ)) =
      2 * ((m : ℝ) + n) - ((p : ℝ) + q) := by
  rw [Hypergeometric.foxHConvergenceCoeff_def]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt_fin hn,
    card_filter_ge_fin hn, card_filter_lt_fin hm, card_filter_ge_fin hm]
  rw [Nat.cast_sub hn, Nat.cast_sub hm]; ring

/-- Open vertical-strip criterion for `Real.meijerG` expressed via explicit order,
convergence-width (`p + q < 2 * (m + n)`), and pole-separation inequalities on `[c₁, c₂]`. -/
public theorem isFoxHOpenStrip_unit_of_meijerG {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (hm : m ≤ q) (hn : n ≤ p) (hpq : p + q < 2 * (m + n))
    (hb₁ : ∀ k : Fin q, k.val < m → 0 ≤ b k + c₁)
    (ha₂ : ∀ j : Fin p, j.val < n → 0 ≤ 1 - a j - c₂)
    (hb₂ : ∀ k : Fin q, m ≤ k.val → 0 ≤ 1 - b k - c₂)
    (ha₁ : ∀ j : Fin p, n ≤ j.val → 0 ≤ a j + c₁) :
    Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂ := by
  refine (Hypergeometric.isFoxHOpenStrip_iff m n _ _ _ _ c₁ c₂).mpr
    ⟨hc, hm, hn, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [foxHConvergenceCoeff_unit_eq hm hn]
    have hcast : ((p + q : ℕ) : ℝ) < ((2 * (m + n) : ℕ) : ℝ) := Nat.cast_lt.mpr hpq
    push_cast at hcast; linarith
  · intro k hk; simpa using hb₁ k hk
  · intro j hj; simpa using ha₂ j hj
  · intro k hk; simpa using hb₂ k hk
  · intro j hj; simpa using ha₁ j hj

private lemma meijerGSeparated_of_isFoxHOpenStrip {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ : ℝ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂) :
    MeijerGSeparated m n a b := by
  obtain ⟨hc, hm, hn, _, _, _, hb₁, ha₂, _, _⟩ := hstrip
  rw [meijerGSeparated_iff]
  refine ⟨hm, hn, fun j k hj hk ↦ ?_⟩
  have h1 : 0 ≤ b k + c₁ := by simpa using hb₁ k hk
  have h2 : 0 ≤ 1 - a j - c₂ := by simpa using ha₂ j hj
  linarith

private lemma meijerGValidAbscissa_of_isFoxHOpenStrip {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ c : ℝ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) :
    MeijerGValidAbscissa m n a b c := by
  obtain ⟨_, hm, hn, _, _, _, hb₁, ha₂, _, _⟩ := hstrip
  rw [meijerGValidAbscissa_iff]
  refine ⟨hm, hn, fun k hk ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 : 0 ≤ b k + c₁ := by simpa using hb₁ k hk
    linarith [hc.1]
  · have h2 : 0 ≤ 1 - a j - c₂ := by simpa using ha₂ j hj
    linarith [hc.2]

private lemma differentiableAt_finset_prod_aux {ι : Type*} (S : Finset ι)
    (f : ι → ℂ → ℂ) (s : ℂ) (hf : ∀ j ∈ S, DifferentiableAt ℂ (f j) s) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∏ j ∈ S, f j z) s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a S ha ih =>
    have heq : (fun z : ℂ ↦ ∏ j ∈ insert a S, f j z) = fun z ↦ f a z * ∏ j ∈ S, f j z := by
      ext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableOn_meijerGKernel_of_bounds {m n p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (a₀ b₀ : ℝ)
    (ha₀ : ∀ k : Fin q, k.val < m → -b k ≤ a₀)
    (hb₀ : ∀ j : Fin p, j.val < n → b₀ ≤ 1 - a j) :
    DifferentiableOn ℂ (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)))
      {u : ℂ | a₀ < u.re ∧ u.re < b₀} := by
  have heq : Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) =
      fun z : ℂ ↦
        (∏ k : Fin q, if k.val < m then Complex.Gamma ((b k : ℂ) + z)
          else (Complex.Gamma (1 - (b k : ℂ) - z))⁻¹) *
        (∏ j : Fin p, if j.val < n then Complex.Gamma (1 - (a j : ℂ) - z)
          else (Complex.Gamma ((a j : ℂ) + z))⁻¹) := by
    ext z; exact Complex.meijerGKernel_def m n _ _ z
  rw [heq]
  intro u hu
  have hq : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ k : Fin q,
      if k.val < m then Complex.Gamma ((b k : ℂ) + z)
      else (Complex.Gamma (1 - (b k : ℂ) - z))⁻¹) u := by
    refine differentiableAt_finset_prod_aux Finset.univ _ u fun k _ ↦ ?_
    by_cases hk : k.val < m
    · simp only [hk, ↓reduceIte]
      refine (Complex.differentiableAt_Gamma _ fun r hr ↦ ?_).comp u (by fun_prop)
      have hre := congrArg Complex.re hr
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
      have := ha₀ k hk
      linarith [hu.1, Nat.cast_nonneg (α := ℝ) r]
    · simp only [hk, ↓reduceIte]
      exact Complex.differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ fun z : ℂ ↦ 1 - (b k : ℂ) - z) u
  have hp : DifferentiableAt ℂ (fun z : ℂ ↦ ∏ j : Fin p,
      if j.val < n then Complex.Gamma (1 - (a j : ℂ) - z)
      else (Complex.Gamma ((a j : ℂ) + z))⁻¹) u := by
    refine differentiableAt_finset_prod_aux Finset.univ _ u fun j _ ↦ ?_
    by_cases hj : j.val < n
    · simp only [hj, ↓reduceIte]
      refine (Complex.differentiableAt_Gamma _ fun r hr ↦ ?_).comp u (by fun_prop)
      have hre := congrArg Complex.re hr
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.neg_re,
        Complex.natCast_re] at hre
      have := hb₀ j hj
      linarith [hu.2, Nat.cast_nonneg (α := ℝ) r]
    · simp only [hj, ↓reduceIte]
      exact Complex.differentiable_one_div_Gamma.comp
        (by fun_prop : Differentiable ℂ fun z : ℂ ↦ (a j : ℂ) + z) u
  exact (hq.mul hp).differentiableWithinAt

private lemma vert_gamma_add_bound (c α₀ β₀ : ℝ) :
    ∃ C μ : ℝ, 0 < C ∧ ∀ σ ∈ Icc α₀ β₀, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.Gamma ((c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        C * |t| ^ μ * Real.exp (-(Real.pi / 2) * |t|) := by
  obtain ⟨_, c₂, _, hc₂, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds (c + α₀) (c + β₀)
  refine ⟨c₂, c + β₀ - 1 / 2, hc₂, fun σ hσ t ht ↦ ?_⟩
  rw [show (c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
    ((c + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
  have hbd := (hG (c + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).2
  have hexp : |t| ^ (c + σ - 1 / 2) ≤ |t| ^ (c + β₀ - 1 / 2) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith [hσ.2])
  refine hbd.trans ?_
  rw [show -Real.pi * |t| / 2 = -(Real.pi / 2) * |t| by ring]
  gcongr

private lemma vert_inv_gamma_add_bound (c α₀ β₀ : ℝ) :
    ∃ C μ : ℝ, 0 < C ∧ ∀ σ ∈ Icc α₀ β₀, ∀ t : ℝ, 1 ≤ |t| →
      ‖(Complex.Gamma ((c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        C * |t| ^ μ * Real.exp ((Real.pi / 2) * |t|) := by
  obtain ⟨c₁, _, hc₁, _, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds (c + α₀) (c + β₀)
  refine ⟨c₁⁻¹, -(c + α₀ - 1 / 2), inv_pos.mpr hc₁, fun σ hσ t ht ↦ ?_⟩
  rw [norm_inv, show (c : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I) =
    ((c + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring]
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
  have hbd := (hG (c + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ t ht).1
  have hden_pos : 0 < c₁ * |t| ^ (c + σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2) := by positivity
  have hinv := inv_anti₀ hden_pos hbd
  rw [mul_inv, mul_inv, ← Real.rpow_neg ht_pos.le, ← Real.exp_neg] at hinv
  have hexp : |t| ^ (-(c + σ - 1 / 2)) ≤ |t| ^ (-(c + α₀ - 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le ht (by linarith [hσ.1])
  refine hinv.trans ?_
  rw [show -(-Real.pi * |t| / 2) = Real.pi / 2 * |t| by ring]
  gcongr

private lemma prod_vert_bound {ι : Type*} [Fintype ι] {α₀ β₀ : ℝ} {f : ι → ℝ → ℝ → ℂ}
    {C μ w : ι → ℝ} (hbd : ∀ i σ, σ ∈ Icc α₀ β₀ → ∀ t : ℝ, 1 ≤ |t| →
      ‖f i σ t‖ ≤ C i * |t| ^ μ i * Real.exp (w i * |t|))
    {σ : ℝ} (hσ : σ ∈ Icc α₀ β₀) {t : ℝ} (ht : 1 ≤ |t|) :
    (∏ i : ι, ‖f i σ t‖) ≤
      (∏ i : ι, C i) * |t| ^ (∑ i : ι, μ i) * Real.exp ((∑ i : ι, w i) * |t|) := by
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
  calc ∏ i : ι, ‖f i σ t‖
      ≤ ∏ i : ι, (C i * |t| ^ μ i * Real.exp (w i * |t|)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hbd i σ hσ t ht)
    _ = _ := by
        simp only [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos ht_pos, ← Real.exp_sum,
          Finset.sum_mul]

private lemma exists_meijerGKernel_vertical_strip_bound {m n p q : ℕ}
    (a : Fin p → ℝ) (b : Fin q → ℝ) (hm : m ≤ q) (hn : n ≤ p)
    {α₀ β₀ : ℝ} (_hαβ : α₀ ≤ β₀) :
    ∃ C μ : ℝ, 0 < C ∧ ∀ σ ∈ Icc α₀ β₀, ∀ t : ℝ, 1 ≤ |t| →
      ‖Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * |t| ^ μ *
          Real.exp (-Real.pi * ((2 * ((m : ℝ) + n) - ((p : ℝ) + q)) / 2) * |t|) := by
  have hq_fac : ∀ k : Fin q, ∃ Ck μk : ℝ, 0 < Ck ∧ ∀ σ ∈ Icc α₀ β₀, ∀ t : ℝ, 1 ≤ |t| →
      ‖if k.val < m then Complex.Gamma ((b k : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I))
        else (Complex.Gamma (1 - (b k : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        Ck * |t| ^ μk *
          Real.exp ((if k.val < m then -(Real.pi / 2) else Real.pi / 2) * |t|) := by
    intro k; by_cases hk : k.val < m
    · obtain ⟨C, μ, hC, hbd⟩ := vert_gamma_add_bound (b k) α₀ β₀
      exact ⟨C, μ, hC, fun σ hσ t ht ↦ by simp only [hk, ↓reduceIte]; exact hbd σ hσ t ht⟩
    · obtain ⟨C, μ, hC, hbd⟩ := vert_inv_gamma_add_bound (1 - b k) (-β₀) (-α₀)
      refine ⟨C, μ, hC, fun σ hσ t ht ↦ ?_⟩
      simp only [hk, ↓reduceIte]
      have harg : 1 - (b k : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((1 - b k - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
      rw [norm_inv, harg, Complex.norm_Gamma_sub_mul_I, ← norm_inv]
      have h2 := hbd (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t ht
      rwa [show ((1 - b k : ℝ) : ℂ) + (((-σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - b k - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring] at h2
  have hp_fac : ∀ j : Fin p, ∃ Dj νj : ℝ, 0 < Dj ∧ ∀ σ ∈ Icc α₀ β₀, ∀ t : ℝ, 1 ≤ |t| →
      ‖if j.val < n then Complex.Gamma (1 - (a j : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))
        else (Complex.Gamma ((a j : ℂ) + ((σ : ℂ) + (t : ℂ) * Complex.I)))⁻¹‖ ≤
        Dj * |t| ^ νj *
          Real.exp ((if j.val < n then -(Real.pi / 2) else Real.pi / 2) * |t|) := by
    intro j; by_cases hj : j.val < n
    · obtain ⟨C, μ, hC, hbd⟩ := vert_gamma_add_bound (1 - a j) (-β₀) (-α₀)
      refine ⟨C, μ, hC, fun σ hσ t ht ↦ ?_⟩
      simp only [hj, ↓reduceIte]
      have harg : 1 - (a j : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) =
          ((1 - a j - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_Gamma_sub_mul_I]
      have h2 := hbd (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t ht
      rwa [show ((1 - a j : ℝ) : ℂ) + (((-σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((1 - a j - σ : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring] at h2
    · obtain ⟨C, μ, hC, hbd⟩ := vert_inv_gamma_add_bound (a j) α₀ β₀
      exact ⟨C, μ, hC, fun σ hσ t ht ↦ by simp only [hj, ↓reduceIte]; exact hbd σ hσ t ht⟩
  choose Cq μq hCq hbdq using hq_fac
  choose Cp νp hCp hbdp using hp_fac
  refine ⟨(∏ k : Fin q, Cq k) * (∏ j : Fin p, Cp j), (∑ k : Fin q, μq k) + ∑ j : Fin p, νp j,
    mul_pos (Finset.prod_pos fun k _ ↦ hCq k) (Finset.prod_pos fun j _ ↦ hCp j),
    fun σ hσ t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht
  rw [Complex.meijerGKernel_def, norm_mul, norm_prod, norm_prod]
  have hprod_q := prod_vert_bound hbdq hσ ht
  have hprod_p := prod_vert_bound hbdp hσ ht
  have hsum_q : (∑ k : Fin q, if k.val < m then -(Real.pi / 2) else Real.pi / 2) =
      -Real.pi * ((2 * (m : ℝ) - q) / 2) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_lt_fin hm, card_filter_not_lt_fin hm, Nat.cast_sub hm]; ring
  have hsum_p : (∑ j : Fin p, if j.val < n then -(Real.pi / 2) else Real.pi / 2) =
      -Real.pi * ((2 * (n : ℝ) - p) / 2) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_lt_fin hn, card_filter_not_lt_fin hn, Nat.cast_sub hn]; ring
  have hnn_q : 0 ≤ (∏ k : Fin q, Cq k) * |t| ^ (∑ k : Fin q, μq k) *
      Real.exp ((∑ k : Fin q, if k.val < m then -(Real.pi / 2) else Real.pi / 2) * |t|) :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hCq k).le)
      (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le
  refine (mul_le_mul hprod_q hprod_p (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hnn_q).trans_eq
    ?_
  rw [hsum_q, hsum_p, Real.rpow_add ht_pos]
  calc _ = ((∏ k : Fin q, Cq k) * (∏ j : Fin p, Cp j)) *
        (|t| ^ (∑ k : Fin q, μq k) * |t| ^ (∑ j : Fin p, νp j)) *
        (Real.exp (-Real.pi * ((2 * (m : ℝ) - q) / 2) * |t|) *
          Real.exp (-Real.pi * ((2 * (n : ℝ) - p) / 2) * |t|)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

private lemma integrableOn_rpow_abs_mul_exp_neg_one_le {C μ δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|)) {t : ℝ | 1 ≤ |t|} := by
  have hlim : Tendsto (fun r : ℝ ↦ r ^ (μ + 2) * Real.exp (-δ * r)) atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (μ + 2) δ hδ
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
  let R : ℝ := max 1 R₀
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ (μ + 2) * Real.exp (-δ * r)) (Icc 1 R) := by
    refine ContinuousOn.mul (ContinuousOn.rpow continuousOn_id continuousOn_const fun r hr ↦
      Or.inl (zero_lt_one.trans_le hr.1).ne') (by fun_prop)
  obtain ⟨r₀, _, hr₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr (le_max_left 1 R₀)⟩ hcont
  let B : ℝ := max 1 (r₀ ^ (μ + 2) * Real.exp (-δ * r₀))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hmeas : Measurable fun t : ℝ ↦ C * |t| ^ μ * Real.exp (-δ * |t|) := by fun_prop
  refine ((integrable_inv_one_add_sq.const_mul (2 * |C| * B)).integrableOn).mono'
    hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ ?_
  have ht1 : 1 ≤ |t| := ht
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ht1
  have hbd_r : |t| ^ (μ + 2) * Real.exp (-δ * |t|) ≤ B := by
    rcases le_total |t| R with hleR | hgeR
    · exact (hr₀ ⟨ht1, hleR⟩).trans (le_max_right _ _)
    · have hb := Metric.mem_ball.mp (hR₀ |t| ((le_max_right 1 R₀).trans hgeR))
      rw [dist_zero_right,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)] at hb
      exact hb.le.trans (le_max_left _ _)
  have hinv : (|t| ^ 2)⁻¹ ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have ht_sq : 1 ≤ t ^ 2 := by rw [← sq_abs]; nlinarith
    rw [inv_le_comm₀ (sq_pos_of_pos ht_pos) (by positivity),
      show 2 * (1 + t ^ 2)⁻¹ = 2 / (1 + t ^ 2) by ring, inv_div, div_le_iff₀ (by positivity)]
    rw [sq_abs]; linarith
  have hrpow_eq : |t| ^ μ * Real.exp (-δ * |t|) =
      (|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹ := by
    rw [Real.rpow_add ht_pos, Real.rpow_two]; field_simp [(sq_pos_of_pos ht_pos).ne']
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
    abs_of_pos (Real.exp_pos _), mul_assoc |C|, hrpow_eq]
  calc |C| * ((|t| ^ (μ + 2) * Real.exp (-δ * |t|)) * (|t| ^ 2)⁻¹)
      ≤ |C| * (B * (2 * (1 + t ^ 2)⁻¹)) := by gcongr
    _ = 2 * |C| * B * (1 + t ^ 2)⁻¹ := by ring

private lemma mellinInv_meijerGKernel_eq_of_validAbscissa {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {σ₁ σ₂ x : ℝ}
    (hx : 0 < x) (hpq : p + q < 2 * (m + n))
    (h₁ : MeijerGValidAbscissa m n a b σ₁) (h₂ : MeijerGValidAbscissa m n a b σ₂) :
    mellinInv σ₁ (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) x =
      mellinInv σ₂ (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) x := by
  rw [meijerGValidAbscissa_iff] at h₁ h₂
  have hm : m ≤ q := h₁.1
  have hn : n ≤ p := h₁.2.1
  let sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  let sn : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < n)
  let a₀ : ℝ := if hsm : sm.Nonempty then sm.sup' hsm (fun k ↦ -b k) else min σ₁ σ₂ - 1
  let b₀ : ℝ := if hsn : sn.Nonempty then sn.inf' hsn (fun j ↦ 1 - a j) else max σ₁ σ₂ + 1
  have h_mem : ∀ σ : ℝ, (∀ k : Fin q, k.val < m → -b k < σ) →
      (∀ j : Fin p, j.val < n → σ < 1 - a j) → σ ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) →
      σ ∈ Ioo a₀ b₀ := fun σ hbk haj hσ_icc ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [a₀]; split_ifs with hsm
      · exact (Finset.sup'_lt_iff hsm).mpr fun k hk ↦ hbk k (Finset.mem_filter.mp hk).2
      · linarith [hσ_icc.1]
    · dsimp only [b₀]; split_ifs with hsn
      · exact (Finset.lt_inf'_iff hsn).mpr fun j hj ↦ haj j (Finset.mem_filter.mp hj).2
      · linarith [hσ_icc.2]
  have ha₀_lt₁ := h_mem σ₁ h₁.2.2.1 h₁.2.2.2 ⟨min_le_left _ _, le_max_left _ _⟩
  have ha₀_lt₂ := h_mem σ₂ h₂.2.2.1 h₂.2.2.2 ⟨min_le_right _ _, le_max_right _ _⟩
  have ha₀_le : ∀ k : Fin q, k.val < m → -b k ≤ a₀ := fun k hk ↦ by
    have hmem : k ∈ sm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    dsimp only [a₀]; split_ifs with hsm
    · exact Finset.le_sup' (fun k ↦ -b k) hmem
    · exact absurd ⟨k, hmem⟩ hsm
  have hb₀_le : ∀ j : Fin p, j.val < n → b₀ ≤ 1 - a j := fun j hj ↦ by
    have hmem : j ∈ sn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    dsimp only [b₀]; split_ifs with hsn
    · exact Finset.inf'_le (fun j ↦ 1 - a j) hmem
    · exact absurd ⟨j, hmem⟩ hsn
  have hdiff := differentiableOn_meijerGKernel_of_bounds a b a₀ b₀ ha₀_le hb₀_le
  have hopen : IsOpen {u : ℂ | a₀ < u.re ∧ u.re < b₀} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hδ : 0 < Real.pi * ((2 * ((m : ℝ) + n) - ((p : ℝ) + q)) / 2) := by
    have hcast : ((p + q : ℕ) : ℝ) < ((2 * (m + n) : ℕ) : ℝ) := Nat.cast_lt.mpr hpq
    push_cast at hcast
    have hpos : 0 < (2 * ((m : ℝ) + n) - ((p : ℝ) + q)) / 2 := by linarith
    positivity
  obtain ⟨C, μ, hC, hbound⟩ :=
    exists_meijerGKernel_vertical_strip_bound a b hm hn (min_le_max : min σ₁ σ₂ ≤ max σ₁ σ₂)
  have hvi : ∀ σ : ℝ, σ ∈ Ioo a₀ b₀ → σ ∈ Icc (min σ₁ σ₂) (max σ₁ σ₂) →
      Complex.VerticalIntegrable
        (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))) σ := by
    intro σ hσ_open hσ_closed
    have hcont : Continuous fun t : ℝ ↦
        Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I) := continuous_iff_continuousAt.mpr fun t ↦
      ((hdiff.differentiableAt (hopen.mem_nhds (by simpa using hσ_open))).continuousAt).comp
        (f := fun y : ℝ ↦ (σ : ℂ) + (y : ℂ) * Complex.I) (by fun_prop)
    have htail : IntegrableOn (fun t : ℝ ↦
        Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ))
          ((σ : ℂ) + (t : ℂ) * Complex.I)) {t : ℝ | 1 ≤ |t|} :=
      ((integrableOn_rpow_abs_mul_exp_neg_one_le (C := C) (μ := μ) hδ).mono'
        hcont.aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_le measurable_const measurable_norm)).mono fun t ht ↦ by
          simpa [neg_mul] using hbound σ hσ_closed t ht))
    have huniv : (univ : Set ℝ) = Icc (-1 : ℝ) 1 ∪ {t : ℝ | 1 ≤ |t|} := by
      ext t; simp only [mem_univ, mem_union, mem_Icc, mem_ofPred_eq, true_iff]
      exact if hle : |t| ≤ 1 then Or.inl (abs_le.mp hle) else Or.inr (le_of_not_ge hle)
    rw [Complex.VerticalIntegrable, ← integrableOn_univ, huniv]
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).union htail
  have hint₁ := hvi σ₁ ha₀_lt₁ ⟨min_le_left _ _, le_max_left _ _⟩
  have hint₂ := hvi σ₂ ha₀_lt₂ ⟨min_le_right _ _, le_max_right _ _⟩
  refine MeasureTheory.mellinInv_eq_of_differentiableOn_strip
    ha₀_lt₁ ha₀_lt₂ hx hdiff hint₁ hint₂ fun ε hε ↦ ?_
  let δ : ℝ := Real.pi * ((2 * ((m : ℝ) + n) - ((p : ℝ) + q)) / 2)
  have hlim : Tendsto (fun r : ℝ ↦ C * (r ^ μ * Real.exp (-δ * r))) atTop (𝓝 0) := by
    simpa [neg_mul] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero μ δ hδ).const_mul C
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨max 1 R, fun t ht σ hσ ↦ ?_⟩
  have hle_bd := hbound σ hσ t ((le_max_left 1 R).trans ht)
  have hdist := Metric.mem_ball.mp (hR |t| ((le_max_right 1 R).trans ht))
  have ht_pos : 0 < |t| := zero_lt_one.trans_le ((le_max_left 1 R).trans ht)
  rw [dist_zero_right,
    Real.norm_of_nonneg (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
      (Real.exp_pos _).le))] at hdist
  have hrew :
      C * |t| ^ μ * Real.exp (-Real.pi * ((2 * ((m : ℝ) + n) - ((p : ℝ) + q)) / 2) * |t|) =
        C * (|t| ^ μ * Real.exp (-δ * |t|)) := by dsimp only [δ]; ring_nf
  linarith

/-- Bridge between `Real.meijerG` and `Hypergeometric.foxHReal` on any open vertical strip
`IsFoxHOpenStrip`: for `x > 0` and `c ∈ (c₁, c₂)`, `(Real.meijerG m n a b x : ℂ)` equals
`Hypergeometric.foxHReal m n (ofReal ∘ a) 1 (ofReal ∘ b) 1 c x`. -/
public theorem meijerG_eq_foxHReal_of_isFoxHOpenStrip {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ c x : ℝ}
    (hx : 0 < x)
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) :
    (meijerG m n a b x : ℂ) =
      Hypergeometric.foxHReal m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
        (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c x := by
  have hsep := meijerGSeparated_of_isFoxHOpenStrip hstrip
  have hσ₀ := meijerGValidAbscissa_meijerGAbscissa hsep
  have hσc := meijerGValidAbscissa_of_isFoxHOpenStrip hstrip hc
  have hpq : p + q < 2 * (m + n) := by
    have hcoeff := hstrip.2.2.2.2.2.1
    rw [foxHConvergenceCoeff_unit_eq hstrip.2.1 hstrip.2.2.1] at hcoeff
    have hlt : ((p + q : ℕ) : ℝ) < ((2 * (m + n) : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hlt
  rw [ofReal_meijerG_eq_mellinInv hx hsep, Hypergeometric.foxHReal_eq_mellinInv]
  have hker : Hypergeometric.foxHKernel m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) :=
    funext fun u ↦ (Complex.meijerGKernel_eq_foxHKernel m n _ _ u).symm
  rw [hker]
  exact mellinInv_meijerGKernel_eq_of_validAbscissa hx hpq hσ₀ hσc

/-- `HasMellin` transform of `Real.meijerG` inside an open vertical strip `IsFoxHOpenStrip`:
for `c₁ < s.re < c₂`, `x ↦ (meijerG m n a b x : ℂ)` has Mellin transform
`Complex.meijerGKernel m n (ofReal ∘ a) (ofReal ∘ b) s`. -/
public theorem hasMellin_meijerG_of_isFoxHOpenStrip {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ : ℝ} {s : ℂ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂)
    (hs₀ : c₁ < s.re) (hs₁ : s.re < c₂) :
    HasMellin (fun x : ℝ ↦ (meijerG m n a b x : ℂ)) s
      (Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) s) := by
  let c : ℝ := (c₁ + c₂) / 2
  have hc : c ∈ Ioo c₁ c₂ :=
    ⟨by dsimp [c]; linarith [hstrip.1], by dsimp [c]; linarith [hstrip.1]⟩
  have hm := Hypergeometric.hasMellin_foxHReal hstrip hc hs₀ hs₁
  rw [← Complex.meijerGKernel_eq_foxHKernel] at hm
  refine ⟨hm.1.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi, ?_⟩
  · change (x : ℂ) ^ (s - 1) • Hypergeometric.foxHReal m n _ _ _ _ c x =
      (x : ℂ) ^ (s - 1) • (meijerG m n a b x : ℂ)
    rw [meijerG_eq_foxHReal_of_isFoxHOpenStrip hx hstrip hc]
  · rw [mellin, setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
    · exact hm.2
    · change (x : ℂ) ^ (s - 1) • (meijerG m n a b x : ℂ) =
        (x : ℂ) ^ (s - 1) • Hypergeometric.foxHReal m n _ _ _ _ c x
      rw [meijerG_eq_foxHReal_of_isFoxHOpenStrip hx hstrip hc]

/-- Value of the Mellin transform of `Real.meijerG` inside an open vertical strip
`IsFoxHOpenStrip`. -/
public theorem mellin_meijerG_of_isFoxHOpenStrip {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ : ℝ} {s : ℂ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂)
    (hs₀ : c₁ < s.re) (hs₁ : s.re < c₂) :
    mellin (fun x : ℝ ↦ (meijerG m n a b x : ℂ)) s =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) s :=
  (hasMellin_meijerG_of_isFoxHOpenStrip hstrip hs₀ hs₁).2

end Real

namespace Hypergeometric

/-! ### 3. Contour Independence and $L^2(\mu_\sigma)$ Membership -/

private lemma isFoxHStrip_of_isFoxHOpenStrip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ} {c₁ c₂ c : ℝ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂) (hc : c ∈ Ioo c₁ c₂) :
    IsFoxHStrip m n a A b B c := by
  obtain ⟨_, hm, hn, hA, hB, hconv, hb₁, ha₂, hb₂, ha₁⟩ := hstrip
  refine isFoxHStrip_of_foxHConvergenceCoeff_pos m n a A b B c hm hn hA hB hconv
    (fun j hj ↦ by nlinarith [hb₁ j hj, hB j, hc.1])
    (fun j hj ↦ by nlinarith [ha₂ j hj, hA j, hc.2])
    (fun j hj k _ ↦ by
      have hpos : 0 < 1 - (b j).re - B j * c := by nlinarith [hb₂ j hj, hB j, hc.2]
      linarith [Nat.cast_nonneg (α := ℝ) k])
    (fun j hj k _ ↦ by
      have hpos : 0 < (a j).re + A j * c := by nlinarith [ha₁ j hj, hA j, hc.1]
      linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Vertical contour independence of `Hypergeometric.foxHReal` on `(0, ∞)` across any open
valid strip `IsFoxHOpenStrip`. -/
public theorem foxHReal_eq_of_isFoxHOpenStrip {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {c₁ c₂ c c' x : ℝ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) (hc' : c' ∈ Ioo c₁ c₂) (hx : 0 < x) :
    foxHReal m n a A b B c x = foxHReal m n a A b B c' x := by
  have hvi_c := (isFoxHStrip_of_isFoxHOpenStrip hstrip hc).2.2.2.2.2.2
  have hvi_c' := (isFoxHStrip_of_isFoxHOpenStrip hstrip hc').2.2.2.2.2.2
  have hcont_c : ContinuousOn (foxHReal m n a A b B c) (Ioi 0) :=
    (MeasureTheory.continuousOn_mellinInv hvi_c).congr fun _ _ ↦
      foxHReal_eq_mellinInv _ _ _ _ _ _ _ _
  have hcont_c' : ContinuousOn (foxHReal m n a A b B c') (Ioi 0) :=
    (MeasureTheory.continuousOn_mellinInv hvi_c').congr fun _ _ ↦
      foxHReal_eq_mellinInv _ _ _ _ _ _ _ _
  have hm_c :=
    hasMellin_foxHReal (s := (c : ℂ)) hstrip hc (by simpa using hc.1) (by simpa using hc.2)
  have hm_c' :=
    hasMellin_foxHReal (s := (c : ℂ)) hstrip hc' (by simpa using hc.1) (by simpa using hc.2)
  refine MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hm_c.1 hm_c'.1 hcont_c hcont_c'
    (fun y ↦ ?_) hx
  have h1 := mellin_foxHReal hstrip hc (s := (c : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hc.1) (by simpa using hc.2)
  have h2 := mellin_foxHReal hstrip hc' (s := (c : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hc.1) (by simpa using hc.2)
  exact h1.trans h2.symm

/-- Weighted multiplicative $L^2$ membership of `Hypergeometric.foxHReal`: inside an open valid
vertical strip `IsFoxHOpenStrip m n a A b B c₁ c₂`, for any `c, σ ∈ (c₁, c₂)`,
`foxHReal m n a A b B c` belongs to `MemLp · 2 (MeasureTheory.mellinMeasure σ)`. -/
public theorem memLp_mellinMeasure_foxHReal {p q : ℕ} {m n : ℕ}
    {a : Fin p → ℂ} {A : Fin p → ℝ} {b : Fin q → ℂ} {B : Fin q → ℝ}
    {c₁ c₂ c σ : ℝ}
    (hstrip : IsFoxHOpenStrip m n a A b B c₁ c₂)
    (hc : c ∈ Ioo c₁ c₂) (hσ : σ ∈ Ioo c₁ c₂) :
    MemLp (foxHReal m n a A b B c) 2 (MeasureTheory.mellinMeasure σ) := by
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul]
  have hvi_c := (isFoxHStrip_of_isFoxHOpenStrip hstrip hc).2.2.2.2.2.2
  have hcont_c : ContinuousOn (foxHReal m n a A b B c) (Ioi 0) :=
    (MeasureTheory.continuousOn_mellinInv hvi_c).congr fun _ _ ↦
      foxHReal_eq_mellinInv _ _ _ _ _ _ _ _
  have hcont_prod : ContinuousOn (fun x : ℝ ↦ x ^ (σ - 1 / 2) • foxHReal m n a A b B c x)
      (Ioi 0) :=
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun x hx ↦
      Or.inl (ne_of_gt hx)).smul hcont_c
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (σ - 1 / 2) • foxHReal m n a A b B c x)
      (volume.restrict (Ioi 0)) := hcont_prod.aestronglyMeasurable measurableSet_Ioi
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas]
  let c₁' : ℝ := (c₁ + σ) / 2
  let c₂' : ℝ := (σ + c₂) / 2
  have hc₁' : c₁' ∈ Ioo c₁ c₂ :=
    ⟨by dsimp [c₁']; linarith [hσ.1], by dsimp [c₁']; linarith [hσ.1, hσ.2]⟩
  have hc₂' : c₂' ∈ Ioo c₁ c₂ :=
    ⟨by dsimp [c₂']; linarith [hσ.1, hσ.2], by dsimp [c₂']; linarith [hσ.2]⟩
  let M₁ : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖foxHKernel m n a A b B ((c₁' : ℂ) + t * Complex.I)‖
  let M₂ : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖foxHKernel m n a A b B ((c₂' : ℂ) + t * Complex.I)‖
  have hM₁ : 0 ≤ M₁ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hM₂ : 0 ≤ M₂ := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ norm_nonneg _)
  have hsq_bd : ∀ {x M d : ℝ}, 0 < x → 0 ≤ M → ‖foxHReal m n a A b B c x‖ ≤ M * x ^ (-d) →
      ‖x ^ (σ - 1 / 2) • foxHReal m n a A b B c x‖ ^ 2 ≤ M ^ 2 * x ^ (2 * (σ - d) - 1) := by
    intro x M d hx0 hM hbd
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have hle : x ^ (σ - 1 / 2) * ‖foxHReal m n a A b B c x‖ ≤ M * x ^ (σ - 1 / 2 - d) :=
      calc x ^ (σ - 1 / 2) * ‖foxHReal m n a A b B c x‖
          ≤ x ^ (σ - 1 / 2) * (M * x ^ (-d)) :=
            mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg hx0.le _)
        _ = M * (x ^ (σ - 1 / 2) * x ^ (-d)) := by ring
        _ = M * x ^ (σ - 1 / 2 - d) := by rw [← Real.rpow_add hx0]; congr 2
    have hpow := pow_le_pow_left₀
      (mul_nonneg (Real.rpow_nonneg hx0.le _) (norm_nonneg _)) hle 2
    refine hpow.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (x ^ (σ - 1 / 2 - d)) 2, ← Real.rpow_mul hx0.le]
    congr 2; ring
  have hIoc : IntegrableOn (fun x : ℝ ↦ ‖x ^ (σ - 1 / 2) • foxHReal m n a A b B c x‖ ^ 2)
      (Ioc 0 1) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ M₁ ^ 2 * x ^ (2 * (σ - c₁') - 1)) (Ioc 0 1) := by
      have h1 := intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1) (r := 2 * (σ - c₁') - 1) (by dsimp [c₁']; linarith [hσ.1])
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).const_mul (M₁ ^ 2)
    refine hpow.mono'
      ((hmeas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1
    have hbd := MeasureTheory.norm_mellinInv_le c₁' (foxHKernel m n a A b B) hx0
    rw [← foxHReal_eq_mellinInv, ← foxHReal_eq_of_isFoxHOpenStrip hstrip hc hc₁' hx0] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq_bd hx0 hM₁ (hbd.trans_eq (by dsimp [M₁]; ring))
  have hIoi : IntegrableOn (fun x : ℝ ↦ ‖x ^ (σ - 1 / 2) • foxHReal m n a A b B c x‖ ^ 2)
      (Ioi 1) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ M₂ ^ 2 * x ^ (2 * (σ - c₂') - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by dsimp [c₂']; linarith [hσ.2]) zero_lt_one).const_mul
        (M₂ ^ 2)
    refine hpow.mono'
      ((hmeas.mono_measure
        (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)).norm.pow 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hbd := MeasureTheory.norm_mellinInv_le c₂' (foxHKernel m n a A b B) hx0
    rw [← foxHReal_eq_mellinInv, ← foxHReal_eq_of_isFoxHOpenStrip hstrip hc hc₂' hx0] at hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq_bd hx0 hM₂ (hbd.trans_eq (by dsimp [M₂]; ring))
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ if hx1 : x ≤ 1 then Or.inl ⟨hx, hx1⟩ else Or.inr (lt_of_not_ge hx1),
      fun h ↦ h.elim And.left (zero_lt_one.trans)⟩
  change IntegrableOn (fun x : ℝ ↦ ‖x ^ (σ - 1 / 2) • foxHReal m n a A b B c x‖ ^ 2) (Ioi 0)
  rw [hunion]
  exact hIoc.union hIoi

end Hypergeometric

namespace Real

/-- Weighted multiplicative $L^2$ membership of `Real.meijerG`: inside an open valid vertical
strip `IsFoxHOpenStrip`, for every `σ ∈ (c₁, c₂)`, `x ↦ (meijerG m n a b x : ℂ)` belongs to
`MemLp · 2 (MeasureTheory.mellinMeasure σ)`. -/
public theorem memLp_mellinMeasure_meijerG {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ c₂ σ : ℝ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ c₂)
    (hσ : σ ∈ Ioo c₁ c₂) :
    MemLp (fun x : ℝ ↦ (meijerG m n a b x : ℂ)) 2 (MeasureTheory.mellinMeasure σ) := by
  refine (Hypergeometric.memLp_mellinMeasure_foxHReal hstrip hσ hσ).ae_eq ?_
  refine MeasureTheory.ae_mellinMeasure_iff.mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (meijerG_eq_foxHReal_of_isFoxHOpenStrip hx hstrip hσ).symm

/-! ### 4. Prudnikov 2.24.1.1 Meijer-$G$ Product Convolution Integral -/

/-- Upper parameter tuple `Fin (p₁ + q₂) → ℝ` in Prudnikov 2.24.1.1 for
`∫₀^∞ x^(w - 1) G₁(η x) G₂(ω x) dx`, concatenating `a₁[< n₁]`, `(1 - w - b₂)[< m₂]`,
`a₁[n₁..p₁]`, and `(1 - w - b₂)[m₂..q₂]` in canonical order. -/
public def prodParamTop (n₁ m₂ : ℕ) {p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ) (b₂ : Fin q₂ → ℝ)
    (j : Fin (p₁ + q₂)) : ℝ :=
  let n₁' := min n₁ p₁
  let m₂' := min m₂ q₂
  if h1 : j.val < n₁' then a₁ ⟨j.val, h1.trans_le (min_le_right _ _)⟩
  else if h2 : j.val < n₁' + m₂' then
    1 - w - b₂ ⟨j.val - n₁',
      (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2).trans_le (min_le_right _ _)⟩
  else if h3 : j.val < p₁ + m₂' then
    a₁ ⟨j.val - m₂',
      Nat.sub_lt_right_of_lt_add ((Nat.le_add_left m₂' n₁').trans (not_lt.mp h2)) h3⟩
  else
    1 - w - b₂ ⟨j.val - p₁, by omega⟩

/-- Unfolding lemma for `Real.prodParamTop`. -/
public theorem prodParamTop_def (n₁ m₂ : ℕ) {p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ)
    (b₂ : Fin q₂ → ℝ) (j : Fin (p₁ + q₂)) :
    prodParamTop n₁ m₂ w a₁ b₂ j =
      let n₁' := min n₁ p₁
      let m₂' := min m₂ q₂
      if h1 : j.val < n₁' then a₁ ⟨j.val, h1.trans_le (min_le_right _ _)⟩
      else if h2 : j.val < n₁' + m₂' then
        1 - w - b₂ ⟨j.val - n₁',
          (Nat.sub_lt_left_of_lt_add (not_lt.mp h1) h2).trans_le (min_le_right _ _)⟩
      else if h3 : j.val < p₁ + m₂' then
        a₁ ⟨j.val - m₂',
          Nat.sub_lt_right_of_lt_add ((Nat.le_add_left m₂' n₁').trans (not_lt.mp h2)) h3⟩
      else
        1 - w - b₂ ⟨j.val - p₁, by omega⟩ := by
  rfl

/-- Evaluation of `Real.prodParamTop` on the first `< n₁` block (`a₁[< n₁]`). -/
public theorem prodParamTop_lt_left {n₁ m₂ p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ)
    (b₂ : Fin q₂ → ℝ) (hn₁ : n₁ ≤ p₁) {i : Fin (p₁ + q₂)} (hi : i.val < n₁) :
    prodParamTop n₁ m₂ w a₁ b₂ i = a₁ ⟨i.val, hi.trans_le hn₁⟩ := by
  rw [prodParamTop_def]; dsimp only
  simp only [min_eq_left hn₁, hi, ↓reduceDIte]

/-- Evaluation of `Real.prodParamTop` on the second `[n₁ .. n₁ + m₂)` block
(`(1 - w - b₂)[< m₂]`). -/
public theorem prodParamTop_lt_right {n₁ m₂ p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ)
    (b₂ : Fin q₂ → ℝ) (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂) {i : Fin (p₁ + q₂)}
    (hi₁ : n₁ ≤ i.val) (hi₂ : i.val < n₁ + m₂) :
    prodParamTop n₁ m₂ w a₁ b₂ i = 1 - w - b₂ ⟨i.val - n₁, by omega⟩ := by
  rw [prodParamTop_def]; dsimp only
  simp only [min_eq_left hn₁, min_eq_left hm₂, not_lt.mpr hi₁, hi₂, ↓reduceDIte]

/-- Evaluation of `Real.prodParamTop` on the third `[n₁ + m₂ .. p₁ + m₂)` block
(`a₁[n₁ .. p₁)`). -/
public theorem prodParamTop_ge_left {n₁ m₂ p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ)
    (b₂ : Fin q₂ → ℝ) (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂) {i : Fin (p₁ + q₂)}
    (hi₁ : n₁ + m₂ ≤ i.val) (hi₂ : i.val < p₁ + m₂) :
    prodParamTop n₁ m₂ w a₁ b₂ i = a₁ ⟨i.val - m₂, by omega⟩ := by
  rw [prodParamTop_def]; dsimp only
  simp only [min_eq_left hn₁, min_eq_left hm₂]
  have h1 : ¬ i.val < n₁ := by omega
  have h2 : ¬ i.val < n₁ + m₂ := by omega
  simp only [h1, h2, hi₂, ↓reduceDIte]

/-- Evaluation of `Real.prodParamTop` on the fourth `[p₁ + m₂ .. p₁ + q₂)` block
(`(1 - w - b₂)[m₂ .. q₂)`). -/
public theorem prodParamTop_ge_right {n₁ m₂ p₁ q₂ : ℕ} (w : ℝ) (a₁ : Fin p₁ → ℝ)
    (b₂ : Fin q₂ → ℝ) (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂) {i : Fin (p₁ + q₂)}
    (hi : p₁ + m₂ ≤ i.val) :
    prodParamTop n₁ m₂ w a₁ b₂ i = 1 - w - b₂ ⟨i.val - p₁, by omega⟩ := by
  rw [prodParamTop_def]; dsimp only
  simp only [min_eq_left hn₁, min_eq_left hm₂]
  have h1 : ¬ i.val < n₁ := by omega
  have h2 : ¬ i.val < n₁ + m₂ := by omega
  have h3 : ¬ i.val < p₁ + m₂ := by omega
  simp only [h1, h2, h3, ↓reduceDIte]

/-- Lower parameter tuple `Fin (q₁ + p₂) → ℝ` in Prudnikov 2.24.1.1 for
`∫₀^∞ x^(w - 1) G₁(η x) G₂(ω x) dx`, concatenating `b₁[< m₁]`, `(1 - w - a₂)[< n₂]`,
`b₁[m₁..q₁]`, and `(1 - w - a₂)[n₂..p₂]` in canonical order. -/
public def prodParamBot (m₁ n₂ : ℕ) {q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ) (a₂ : Fin p₂ → ℝ)
    (k : Fin (q₁ + p₂)) : ℝ :=
  prodParamTop m₁ n₂ w b₁ a₂ k

/-- Unfolding lemma for `Real.prodParamBot`. -/
public theorem prodParamBot_def (m₁ n₂ : ℕ) {q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (k : Fin (q₁ + p₂)) :
    prodParamBot m₁ n₂ w b₁ a₂ k = prodParamTop m₁ n₂ w b₁ a₂ k := by
  rfl

/-- Evaluation of `Real.prodParamBot` on the first `< m₁` block (`b₁[< m₁]`). -/
public theorem prodParamBot_lt_left {m₁ n₂ q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (hm₁ : m₁ ≤ q₁) {i : Fin (q₁ + p₂)} (hi : i.val < m₁) :
    prodParamBot m₁ n₂ w b₁ a₂ i = b₁ ⟨i.val, hi.trans_le hm₁⟩ :=
  prodParamTop_lt_left w b₁ a₂ hm₁ hi

/-- Evaluation of `Real.prodParamBot` on the second `[m₁ .. m₁ + n₂)` block
(`(1 - w - a₂)[< n₂]`). -/
public theorem prodParamBot_lt_right {m₁ n₂ q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (hm₁ : m₁ ≤ q₁) (hn₂ : n₂ ≤ p₂) {i : Fin (q₁ + p₂)}
    (hi₁ : m₁ ≤ i.val) (hi₂ : i.val < m₁ + n₂) :
    prodParamBot m₁ n₂ w b₁ a₂ i = 1 - w - a₂ ⟨i.val - m₁, by omega⟩ :=
  prodParamTop_lt_right w b₁ a₂ hm₁ hn₂ hi₁ hi₂

/-- Evaluation of `Real.prodParamBot` on the third `[m₁ + n₂ .. q₁ + n₂)` block
(`b₁[m₁ .. q₁)`). -/
public theorem prodParamBot_ge_left {m₁ n₂ q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (hm₁ : m₁ ≤ q₁) (hn₂ : n₂ ≤ p₂) {i : Fin (q₁ + p₂)}
    (hi₁ : m₁ + n₂ ≤ i.val) (hi₂ : i.val < q₁ + n₂) :
    prodParamBot m₁ n₂ w b₁ a₂ i = b₁ ⟨i.val - n₂, by omega⟩ :=
  prodParamTop_ge_left w b₁ a₂ hm₁ hn₂ hi₁ hi₂

/-- Evaluation of `Real.prodParamBot` on the fourth `[q₁ + n₂ .. q₁ + p₂)` block
(`(1 - w - a₂)[n₂ .. p₂)`). -/
public theorem prodParamBot_ge_right {m₁ n₂ q₁ p₂ : ℕ} (w : ℝ) (b₁ : Fin q₁ → ℝ)
    (a₂ : Fin p₂ → ℝ) (hm₁ : m₁ ≤ q₁) (hn₂ : n₂ ≤ p₂) {i : Fin (q₁ + p₂)}
    (hi : q₁ + n₂ ≤ i.val) :
    prodParamBot m₁ n₂ w b₁ a₂ i = 1 - w - a₂ ⟨i.val - q₁, by omega⟩ :=
  prodParamTop_ge_right w b₁ a₂ hm₁ hn₂ hi

private def splitBlockEquiv (n₁ m₂ p₁ q₂ : ℕ) (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂) :
    Fin p₁ ⊕ Fin q₂ ≃ Fin (p₁ + q₂) where
  toFun
    | Sum.inl j => if j.val < n₁ then ⟨j.val, by omega⟩ else ⟨j.val + m₂, by omega⟩
    | Sum.inr k => if k.val < m₂ then ⟨n₁ + k.val, by omega⟩ else ⟨p₁ + k.val, by omega⟩
  invFun i :=
    if h1 : i.val < n₁ then Sum.inl ⟨i.val, h1.trans_le hn₁⟩
    else if h2 : i.val < n₁ + m₂ then Sum.inr ⟨i.val - n₁, by omega⟩
    else if h3 : i.val < p₁ + m₂ then Sum.inl ⟨i.val - m₂, by omega⟩
    else Sum.inr ⟨i.val - p₁, by have := i.isLt; omega⟩
  left_inv x := by
    rcases x with j | k
    · by_cases hj : j.val < n₁
      · simp only [hj, ↓reduceIte, ↓reduceDIte, Fin.eta]
      · simp only [hj, ↓reduceIte]
        have h1 : ¬ j.val + m₂ < n₁ := by omega
        have h2 : ¬ j.val + m₂ < n₁ + m₂ := by omega
        have h3 : j.val + m₂ < p₁ + m₂ := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    · by_cases hk : k.val < m₂
      · simp only [hk, ↓reduceIte]
        have h1 : ¬ n₁ + k.val < n₁ := by omega
        have h2 : n₁ + k.val < n₁ + m₂ := by omega
        simp only [h1, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      · simp only [hk, ↓reduceIte]
        have h1 : ¬ p₁ + k.val < n₁ := by omega
        have h2 : ¬ p₁ + k.val < n₁ + m₂ := by omega
        have h3 : ¬ p₁ + k.val < p₁ + m₂ := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
  right_inv i := by
    by_cases h1 : i.val < n₁
    · simp only [h1, ↓reduceDIte, ↓reduceIte, Fin.eta]
    · by_cases h2 : i.val < n₁ + m₂
      · simp only [h1, h2, ↓reduceDIte,
          show i.val - n₁ < m₂ by omega, ↓reduceIte]
        apply Fin.ext; dsimp; omega
      · by_cases h3 : i.val < p₁ + m₂
        · simp only [h1, h2, h3, ↓reduceDIte,
            show ¬ (i.val - m₂ < n₁) by omega, ↓reduceIte]
          apply Fin.ext; dsimp; omega
        · simp only [h1, h2, h3, ↓reduceDIte,
            show ¬ (i.val - p₁ < m₂) by omega, ↓reduceIte]
          apply Fin.ext; dsimp; omega

private lemma prodParamTop_splitBlockEquiv_inl {n₁ m₂ p₁ q₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂)
    (w : ℝ) (a₁ : Fin p₁ → ℝ) (b₂ : Fin q₂ → ℝ) (j : Fin p₁) :
    prodParamTop n₁ m₂ w a₁ b₂ (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂ (Sum.inl j)) = a₁ j := by
  simp only [splitBlockEquiv, Equiv.coe_fn_mk]
  by_cases hj : j.val < n₁
  · simp only [hj, ↓reduceIte]
    rw [prodParamTop_lt_left w a₁ b₂ hn₁ hj]
  · simp only [hj, ↓reduceIte]
    rw [prodParamTop_ge_left w a₁ b₂ hn₁ hm₂ (by dsimp; omega) (by dsimp; omega)]
    congr 1; apply Fin.ext; dsimp; omega

end Real

public section

namespace Real

private lemma prodParamTop_splitBlockEquiv_inr {n₁ m₂ p₁ q₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂)
    (w : ℝ) (a₁ : Fin p₁ → ℝ) (b₂ : Fin q₂ → ℝ) (k : Fin q₂) :
    prodParamTop n₁ m₂ w a₁ b₂ (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂ (Sum.inr k)) =
      1 - w - b₂ k := by
  simp only [splitBlockEquiv, Equiv.coe_fn_mk]
  by_cases hk : k.val < m₂
  · simp only [hk, ↓reduceIte]
    rw [prodParamTop_lt_right w a₁ b₂ hn₁ hm₂ (by dsimp; omega) (by dsimp; omega)]
    simp only [sub_right_inj]; congr 1; apply Fin.ext; dsimp; omega
  · simp only [hk, ↓reduceIte]
    rw [prodParamTop_ge_right w a₁ b₂ hn₁ hm₂ (by dsimp; omega)]
    simp only [sub_right_inj]; congr 1; apply Fin.ext; dsimp; omega

private lemma splitBlockEquiv_inl_lt_iff {n₁ m₂ p₁ q₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂)
    (j : Fin p₁) :
    (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂ (Sum.inl j)).val < n₁ + m₂ ↔ j.val < n₁ := by
  simp only [splitBlockEquiv, Equiv.coe_fn_mk]
  by_cases hj : j.val < n₁ <;> simp [hj]; omega

private lemma splitBlockEquiv_inr_lt_iff {n₁ m₂ p₁ q₂ : ℕ} (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂)
    (k : Fin q₂) :
    (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂ (Sum.inr k)).val < n₁ + m₂ ↔ k.val < m₂ := by
  simp only [splitBlockEquiv, Equiv.coe_fn_mk]
  by_cases hk : k.val < m₂ <;> simp [hk]; omega

/-- Open-strip preservation under Prudnikov 2.24.1.1 Meijer-$G$ convolution: if `G₁` is valid on
`(c₁, d₁)` and `G₂` on `(c₂, d₂)` with `c₁ + c₂ < w < d₁ + d₂`, then the product Meijer-$G$
function is valid on `(max c₁ (w - d₂), min d₁ (w - c₂))`. -/
theorem isFoxHOpenStrip_prod {m₁ n₁ p₁ q₁ m₂ n₂ p₂ q₂ : ℕ}
    {a₁ : Fin p₁ → ℝ} {b₁ : Fin q₁ → ℝ} {a₂ : Fin p₂ → ℝ} {b₂ : Fin q₂ → ℝ}
    {c₁ d₁ c₂ d₂ w : ℝ}
    (hstrip₁ : Hypergeometric.IsFoxHOpenStrip m₁ n₁ (fun j ↦ (a₁ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₁ k : ℂ)) (fun _ ↦ 1) c₁ d₁)
    (hstrip₂ : Hypergeometric.IsFoxHOpenStrip m₂ n₂ (fun j ↦ (a₂ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₂ k : ℂ)) (fun _ ↦ 1) c₂ d₂)
    (hw₁ : c₁ + c₂ < w) (hw₂ : w < d₁ + d₂) :
    Hypergeometric.IsFoxHOpenStrip (m₁ + n₂) (n₁ + m₂)
      (fun j ↦ (prodParamTop n₁ m₂ w a₁ b₂ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (prodParamBot m₁ n₂ w b₁ a₂ k : ℂ)) (fun _ ↦ 1)
      (max c₁ (w - d₂)) (min d₁ (w - c₂)) := by
  obtain ⟨hc₁, hm₁, hn₁, _, _, hcoeff₁, hb₁_lo, ha₁_hi, hb₁_hi, ha₁_lo⟩ := hstrip₁
  obtain ⟨hc₂, hm₂, hn₂, _, _, hcoeff₂, hb₂_lo, ha₂_hi, hb₂_hi, ha₂_lo⟩ := hstrip₂
  refine isFoxHOpenStrip_unit_of_meijerG ?_ (Nat.add_le_add hm₁ hn₂) (Nat.add_le_add hn₁ hm₂)
    ?_ ?_ ?_ ?_ ?_
  · exact max_lt (lt_min hc₁ (by linarith)) (lt_min (by linarith) (by linarith))
  · rw [foxHConvergenceCoeff_unit_eq hm₁ hn₁] at hcoeff₁
    rw [foxHConvergenceCoeff_unit_eq hm₂ hn₂] at hcoeff₂
    have hlt : ((p₁ + q₂ + (q₁ + p₂) : ℕ) : ℝ) <
        ((2 * (m₁ + n₂ + (n₁ + m₂)) : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hlt
  · intro k hk
    obtain ⟨x, hx⟩ := (splitBlockEquiv m₁ n₂ q₁ p₂ hm₁ hn₂).surjective k; subst hx
    rcases x with k₁ | j₂
    · rw [prodParamBot_def, prodParamTop_splitBlockEquiv_inl]
      have h0 : 0 ≤ b₁ k₁ + c₁ := by
        simpa using hb₁_lo k₁ ((splitBlockEquiv_inl_lt_iff hm₁ hn₂ k₁).mp hk)
      linarith [le_max_left c₁ (w - d₂)]
    · rw [prodParamBot_def, prodParamTop_splitBlockEquiv_inr]
      have h0 : 0 ≤ 1 - a₂ j₂ - d₂ := by
        simpa using ha₂_hi j₂ ((splitBlockEquiv_inr_lt_iff hm₁ hn₂ j₂).mp hk)
      linarith [le_max_right c₁ (w - d₂)]
  · intro j hj
    obtain ⟨x, hx⟩ := (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂).surjective j; subst hx
    rcases x with j₁ | k₂
    · rw [prodParamTop_splitBlockEquiv_inl]
      have h0 : 0 ≤ 1 - a₁ j₁ - d₁ := by
        simpa using ha₁_hi j₁ ((splitBlockEquiv_inl_lt_iff hn₁ hm₂ j₁).mp hj)
      linarith [min_le_left d₁ (w - c₂)]
    · rw [prodParamTop_splitBlockEquiv_inr]
      have h0 : 0 ≤ b₂ k₂ + c₂ := by
        simpa using hb₂_lo k₂ ((splitBlockEquiv_inr_lt_iff hn₁ hm₂ k₂).mp hj)
      linarith [min_le_right d₁ (w - c₂)]
  · intro k hk
    obtain ⟨x, hx⟩ := (splitBlockEquiv m₁ n₂ q₁ p₂ hm₁ hn₂).surjective k; subst hx
    rcases x with k₁ | j₂
    · rw [prodParamBot_def, prodParamTop_splitBlockEquiv_inl]
      have h0 : 0 ≤ 1 - b₁ k₁ - d₁ := by
        simpa using hb₁_hi k₁ (not_lt.mp fun hlt ↦
          not_lt.mpr hk ((splitBlockEquiv_inl_lt_iff hm₁ hn₂ k₁).mpr hlt))
      linarith [min_le_left d₁ (w - c₂)]
    · rw [prodParamBot_def, prodParamTop_splitBlockEquiv_inr]
      have h0 : 0 ≤ a₂ j₂ + c₂ := by
        simpa using ha₂_lo j₂ (not_lt.mp fun hlt ↦
          not_lt.mpr hk ((splitBlockEquiv_inr_lt_iff hm₁ hn₂ j₂).mpr hlt))
      linarith [min_le_right d₁ (w - c₂)]
  · intro j hj
    obtain ⟨x, hx⟩ := (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂).surjective j; subst hx
    rcases x with j₁ | k₂
    · rw [prodParamTop_splitBlockEquiv_inl]
      have h0 : 0 ≤ a₁ j₁ + c₁ := by
        simpa using ha₁_lo j₁ (not_lt.mp fun hlt ↦
          not_lt.mpr hj ((splitBlockEquiv_inl_lt_iff hn₁ hm₂ j₁).mpr hlt))
      linarith [le_max_left c₁ (w - d₂)]
    · rw [prodParamTop_splitBlockEquiv_inr]
      have h0 : 0 ≤ 1 - b₂ k₂ - d₂ := by
        simpa using hb₂_hi k₂ (not_lt.mp fun hlt ↦
          not_lt.mpr hj ((splitBlockEquiv_inr_lt_iff hn₁ hm₂ k₂).mpr hlt))
      linarith [le_max_right c₁ (w - d₂)]

private lemma meijerGKernel_prod_eq {m₁ n₁ p₁ q₁ m₂ n₂ p₂ q₂ : ℕ}
    (hm₁ : m₁ ≤ q₁) (hn₁ : n₁ ≤ p₁) (hm₂ : m₂ ≤ q₂) (hn₂ : n₂ ≤ p₂)
    (w : ℝ) (a₁ : Fin p₁ → ℝ) (b₁ : Fin q₁ → ℝ) (a₂ : Fin p₂ → ℝ) (b₂ : Fin q₂ → ℝ)
    (s : ℂ) :
    Complex.meijerGKernel (m₁ + n₂) (n₁ + m₂)
        (fun j ↦ (prodParamTop n₁ m₂ w a₁ b₂ j : ℂ))
        (fun k ↦ (prodParamBot m₁ n₂ w b₁ a₂ k : ℂ)) s =
      Complex.meijerGKernel m₁ n₁ (fun j ↦ (a₁ j : ℂ)) (fun k ↦ (b₁ k : ℂ)) s *
        Complex.meijerGKernel m₂ n₂ (fun j ↦ (a₂ j : ℂ)) (fun k ↦ (b₂ k : ℂ))
          ((w : ℂ) - s) := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def, Complex.meijerGKernel_def]
  have hbot :
      (∏ k : Fin (q₁ + p₂),
        if k.val < m₁ + n₂ then
          Complex.Gamma ((prodParamBot m₁ n₂ w b₁ a₂ k : ℂ) + s)
        else (Complex.Gamma (1 - (prodParamBot m₁ n₂ w b₁ a₂ k : ℂ) - s))⁻¹) =
      (∏ k : Fin q₁,
        if k.val < m₁ then Complex.Gamma ((b₁ k : ℂ) + s)
        else (Complex.Gamma (1 - (b₁ k : ℂ) - s))⁻¹) *
      (∏ j : Fin p₂,
        if j.val < n₂ then Complex.Gamma (1 - (a₂ j : ℂ) - ((w : ℂ) - s))
        else (Complex.Gamma ((a₂ j : ℂ) + ((w : ℂ) - s)))⁻¹) := by
    have hsum := Fintype.prod_sum_type (Sum.elim
      (fun k : Fin q₁ ↦ if k.val < m₁ then Complex.Gamma ((b₁ k : ℂ) + s)
        else (Complex.Gamma (1 - (b₁ k : ℂ) - s))⁻¹)
      (fun j : Fin p₂ ↦ if j.val < n₂ then Complex.Gamma (1 - (a₂ j : ℂ) - ((w : ℂ) - s))
        else (Complex.Gamma ((a₂ j : ℂ) + ((w : ℂ) - s)))⁻¹))
    simp only [Sum.elim_inl, Sum.elim_inr] at hsum
    rw [← hsum]
    refine (Fintype.prod_equiv (splitBlockEquiv m₁ n₂ q₁ p₂ hm₁ hn₂) _ _ fun x ↦ ?_).symm
    rcases x with k₁ | j₂
    · simp only [Sum.elim_inl, splitBlockEquiv_inl_lt_iff, prodParamBot_def,
        prodParamTop_splitBlockEquiv_inl]
    · simp only [Sum.elim_inr, splitBlockEquiv_inr_lt_iff, prodParamBot_def,
        prodParamTop_splitBlockEquiv_inr]
      by_cases hj : j₂.val < n₂ <;> simp only [hj, ↓reduceIte]
      · congr 2; push_cast; ring
      · congr 3; push_cast; ring
  have htop :
      (∏ j : Fin (p₁ + q₂),
        if j.val < n₁ + m₂ then
          Complex.Gamma (1 - (prodParamTop n₁ m₂ w a₁ b₂ j : ℂ) - s)
        else (Complex.Gamma ((prodParamTop n₁ m₂ w a₁ b₂ j : ℂ) + s))⁻¹) =
      (∏ j : Fin p₁,
        if j.val < n₁ then Complex.Gamma (1 - (a₁ j : ℂ) - s)
        else (Complex.Gamma ((a₁ j : ℂ) + s))⁻¹) *
      (∏ k : Fin q₂,
        if k.val < m₂ then Complex.Gamma ((b₂ k : ℂ) + ((w : ℂ) - s))
        else (Complex.Gamma (1 - (b₂ k : ℂ) - ((w : ℂ) - s)))⁻¹) := by
    have hsum := Fintype.prod_sum_type (Sum.elim
      (fun j : Fin p₁ ↦ if j.val < n₁ then Complex.Gamma (1 - (a₁ j : ℂ) - s)
        else (Complex.Gamma ((a₁ j : ℂ) + s))⁻¹)
      (fun k : Fin q₂ ↦ if k.val < m₂ then Complex.Gamma ((b₂ k : ℂ) + ((w : ℂ) - s))
        else (Complex.Gamma (1 - (b₂ k : ℂ) - ((w : ℂ) - s)))⁻¹))
    simp only [Sum.elim_inl, Sum.elim_inr] at hsum
    rw [← hsum]
    refine (Fintype.prod_equiv (splitBlockEquiv n₁ m₂ p₁ q₂ hn₁ hm₂) _ _ fun x ↦ ?_).symm
    rcases x with j₁ | k₂
    · simp only [Sum.elim_inl, splitBlockEquiv_inl_lt_iff, prodParamTop_splitBlockEquiv_inl]
    · simp only [Sum.elim_inr, splitBlockEquiv_inr_lt_iff, prodParamTop_splitBlockEquiv_inr]
      by_cases hk : k₂.val < m₂ <;> simp only [hk, ↓reduceIte]
      · congr 2; push_cast; ring
      · congr 3; push_cast; ring
  rw [hbot, htop]; ring

private lemma memLp_mellinMeasure_comp_mul_left_of_continuousOn {f : ℝ → ℂ} {σ η : ℝ}
    (hη : 0 < η) (hcont : ContinuousOn f (Ioi 0))
    (hf : MemLp f 2 (MeasureTheory.mellinMeasure σ)) :
    MemLp (fun x : ℝ ↦ f (η * x)) 2 (MeasureTheory.mellinMeasure σ) := by
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul] at hf ⊢
  have hcont_mul : ContinuousOn (fun x : ℝ ↦ x ^ (σ - 1 / 2) • f (η * x)) (Ioi 0) :=
    (ContinuousOn.rpow continuousOn_id continuousOn_const fun x hx ↦
      Or.inl (ne_of_gt hx)).smul
      (hcont.comp (continuous_const_mul η).continuousOn fun x (hx : 0 < x) ↦ mul_pos hη hx)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (σ - 1 / 2) • f (η * x))
      (volume.restrict (Ioi 0)) := hcont_mul.aestronglyMeasurable measurableSet_Ioi
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas]
  have hf_int := (MeasureTheory.memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hcomp : IntegrableOn (fun x : ℝ ↦ ‖(η * x) ^ (σ - 1 / 2) • f (η * x)‖ ^ 2) (Ioi 0) := by
    rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ ↦ ‖y ^ (σ - 1 / 2) • f y‖ ^ 2) 0 hη, mul_zero]
    exact hf_int
  refine IntegrableOn.congr_fun (hcomp.const_mul (η ^ (-(2 * σ - 1)))) ?_ measurableSet_Ioi
  intro x (hx : 0 < x); dsimp only
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (mul_pos hη hx).le _), mul_pow, mul_pow,
    Real.mul_rpow hη.le hx.le, mul_pow,
    ← Real.rpow_natCast (η ^ (σ - 1 / 2)) 2, ← Real.rpow_mul hη.le,
    show (σ - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * σ - 1 by push_cast; ring,
    ← mul_assoc (η ^ (-(2 * σ - 1))), ← mul_assoc (η ^ (-(2 * σ - 1))),
    ← Real.rpow_add hη, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma continuousOn_meijerG_Ioi {m n p q : ℕ}
    {a : Fin p → ℝ} {b : Fin q → ℝ} {c₁ d₁ : ℝ}
    (hstrip : Hypergeometric.IsFoxHOpenStrip m n (fun j ↦ (a j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b k : ℂ)) (fun _ ↦ 1) c₁ d₁) :
    ContinuousOn (fun x : ℝ ↦ (meijerG m n a b x : ℂ)) (Ioi 0) := by
  let c : ℝ := (c₁ + d₁) / 2
  have hc : c ∈ Ioo c₁ d₁ :=
    ⟨by dsimp [c]; linarith [hstrip.1], by dsimp [c]; linarith [hstrip.1]⟩
  have hvi := (Hypergeometric.isFoxHStrip_of_isFoxHOpenStrip hstrip hc).2.2.2.2.2.2
  refine (MeasureTheory.continuousOn_mellinInv hvi).congr fun x hx ↦ ?_
  rw [meijerG_eq_foxHReal_of_isFoxHOpenStrip hx hstrip hc, Hypergeometric.foxHReal_eq_mellinInv]

/-- Integrability of the Prudnikov 2.24.1.1 product integrand
`x ↦ x ^ (w - 1) * meijerG₁ (η * x) * meijerG₂ (ω * x)` on `(0, ∞)` whenever `η, ω > 0` and
`c₁ + c₂ < w < d₁ + d₂`. -/
theorem integrableOn_rpow_mul_meijerG_mul_meijerG {m₁ n₁ p₁ q₁ m₂ n₂ p₂ q₂ : ℕ}
    {a₁ : Fin p₁ → ℝ} {b₁ : Fin q₁ → ℝ} {a₂ : Fin p₂ → ℝ} {b₂ : Fin q₂ → ℝ}
    {c₁ d₁ c₂ d₂ w η ω : ℝ}
    (hstrip₁ : Hypergeometric.IsFoxHOpenStrip m₁ n₁ (fun j ↦ (a₁ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₁ k : ℂ)) (fun _ ↦ 1) c₁ d₁)
    (hstrip₂ : Hypergeometric.IsFoxHOpenStrip m₂ n₂ (fun j ↦ (a₂ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₂ k : ℂ)) (fun _ ↦ 1) c₂ d₂)
    (hw₁ : c₁ + c₂ < w) (hw₂ : w < d₁ + d₂) (hη : 0 < η) (hω : 0 < ω) :
    IntegrableOn (fun x : ℝ ↦
      x ^ (w - 1) * meijerG m₁ n₁ a₁ b₁ (η * x) * meijerG m₂ n₂ a₂ b₂ (ω * x)) (Ioi 0) := by
  have hlo_lt_hi : max c₁ (w - d₂) < min d₁ (w - c₂) :=
    max_lt (lt_min hstrip₁.1 (by linarith)) (lt_min (by linarith) (by linarith [hstrip₂.1]))
  let σ : ℝ := (max c₁ (w - d₂) + min d₁ (w - c₂)) / 2
  have hσ_mem : σ ∈ Ioo (max c₁ (w - d₂)) (min d₁ (w - c₂)) :=
    ⟨by dsimp [σ]; linarith [hlo_lt_hi], by dsimp [σ]; linarith [hlo_lt_hi]⟩
  have hσ₁ : σ ∈ Ioo c₁ d₁ := ⟨(le_max_left _ _).trans_lt hσ_mem.1,
    hσ_mem.2.trans_le (min_le_left _ _)⟩
  have hσ₂ : w - σ ∈ Ioo c₂ d₂ :=
    ⟨by linarith [hσ_mem.2.trans_le (min_le_right _ _)],
     by linarith [(le_max_right _ _).trans_lt hσ_mem.1]⟩
  have hf₁ : MemLp (fun x : ℝ ↦ (meijerG m₁ n₁ a₁ b₁ (η * x) : ℂ)) 2
      (MeasureTheory.mellinMeasure σ) :=
    memLp_mellinMeasure_comp_mul_left_of_continuousOn hη (continuousOn_meijerG_Ioi hstrip₁)
      (memLp_mellinMeasure_meijerG hstrip₁ hσ₁)
  have hf₂ : MemLp (fun x : ℝ ↦ (meijerG m₂ n₂ a₂ b₂ (ω * x) : ℂ)) 2
      (MeasureTheory.mellinMeasure ((w : ℂ).re - σ)) := by
    rw [Complex.ofReal_re]
    exact memLp_mellinMeasure_comp_mul_left_of_continuousOn hω (continuousOn_meijerG_Ioi hstrip₂)
      (memLp_mellinMeasure_meijerG hstrip₂ hσ₂)
  have hc_int := MeasureTheory.integrableOn_cpow_mul_of_memLp_mellinMeasure (w := (w : ℂ)) hf₁ hf₂
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hc_int) ?_ measurableSet_Ioi
  intro x (hx : 0 < x)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show ((w : ℂ) - 1) = ((w - 1 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hx.le,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Prudnikov 2.24.1.1 Meijer-$G$ product convolution integral**: for `η, ω > 0` and
`c₁ + c₂ < w < d₁ + d₂` inside the open valid strips `(c₁, d₁)` and `(c₂, d₂)`,
`∫ x in Ioi 0, x ^ (w - 1) * G₁(η x) * G₂(ω x) = ω ^ (-w) * G*(η / ω)` with merged order
`(m₁ + n₂, n₁ + m₂)` and parameter vectors `prodParamTop` and `prodParamBot`. -/
theorem integral_Ioi_rpow_mul_meijerG_mul_meijerG {m₁ n₁ p₁ q₁ m₂ n₂ p₂ q₂ : ℕ}
    {a₁ : Fin p₁ → ℝ} {b₁ : Fin q₁ → ℝ} {a₂ : Fin p₂ → ℝ} {b₂ : Fin q₂ → ℝ}
    {c₁ d₁ c₂ d₂ w η ω : ℝ}
    (hstrip₁ : Hypergeometric.IsFoxHOpenStrip m₁ n₁ (fun j ↦ (a₁ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₁ k : ℂ)) (fun _ ↦ 1) c₁ d₁)
    (hstrip₂ : Hypergeometric.IsFoxHOpenStrip m₂ n₂ (fun j ↦ (a₂ j : ℂ)) (fun _ ↦ 1)
      (fun k ↦ (b₂ k : ℂ)) (fun _ ↦ 1) c₂ d₂)
    (hw₁ : c₁ + c₂ < w) (hw₂ : w < d₁ + d₂) (hη : 0 < η) (hω : 0 < ω) :
    ∫ x in Ioi (0 : ℝ),
        x ^ (w - 1) * meijerG m₁ n₁ a₁ b₁ (η * x) * meijerG m₂ n₂ a₂ b₂ (ω * x) =
      ω ^ (-w) * meijerG (m₁ + n₂) (n₁ + m₂)
        (prodParamTop n₁ m₂ w a₁ b₂) (prodParamBot m₁ n₂ w b₁ a₂) (η / ω) := by
  have hm₁ := hstrip₁.2.1
  have hn₁ := hstrip₁.2.2.1
  have hm₂ := hstrip₂.2.1
  have hn₂ := hstrip₂.2.2.1
  have hlo_lt_hi : max c₁ (w - d₂) < min d₁ (w - c₂) :=
    max_lt (lt_min hstrip₁.1 (by linarith)) (lt_min (by linarith) (by linarith [hstrip₂.1]))
  let σ : ℝ := (max c₁ (w - d₂) + min d₁ (w - c₂)) / 2
  have hσ_mem : σ ∈ Ioo (max c₁ (w - d₂)) (min d₁ (w - c₂)) :=
    ⟨by dsimp [σ]; linarith [hlo_lt_hi], by dsimp [σ]; linarith [hlo_lt_hi]⟩
  have hσ₁ : σ ∈ Ioo c₁ d₁ := ⟨(le_max_left _ _).trans_lt hσ_mem.1,
    hσ_mem.2.trans_le (min_le_left _ _)⟩
  have hσ₂ : w - σ ∈ Ioo c₂ d₂ :=
    ⟨by linarith [hσ_mem.2.trans_le (min_le_right _ _)],
     by linarith [(le_max_right _ _).trans_lt hσ_mem.1]⟩
  let f₁ : ℝ → ℂ := fun x ↦ (meijerG m₁ n₁ a₁ b₁ (η * x) : ℂ)
  let f₂ : ℝ → ℂ := fun x ↦ (meijerG m₂ n₂ a₂ b₂ (ω * x) : ℂ)
  have hf₁_conv : MellinConvergent f₁ σ :=
    (MellinConvergent.comp_mul_left hη).mpr
      (hasMellin_meijerG_of_isFoxHOpenStrip hstrip₁ (by simpa using hσ₁.1)
        (by simpa using hσ₁.2)).1
  have hf₂_conv : MellinConvergent f₂ ((w : ℂ).re - σ) := by
    rw [Complex.ofReal_re]
    exact (MellinConvergent.comp_mul_left hω).mpr
      (hasMellin_meijerG_of_isFoxHOpenStrip hstrip₂ (by simpa using hσ₂.1)
        (by simpa using hσ₂.2)).1
  have hf₁_mem : MemLp f₁ 2 (MeasureTheory.mellinMeasure σ) :=
    memLp_mellinMeasure_comp_mul_left_of_continuousOn hη (continuousOn_meijerG_Ioi hstrip₁)
      (memLp_mellinMeasure_meijerG hstrip₁ hσ₁)
  have hf₂_mem : MemLp f₂ 2 (MeasureTheory.mellinMeasure ((w : ℂ).re - σ)) := by
    rw [Complex.ofReal_re]
    exact memLp_mellinMeasure_comp_mul_left_of_continuousOn hω (continuousOn_meijerG_Ioi hstrip₂)
      (memLp_mellinMeasure_meijerG hstrip₂ hσ₂)
  have hparseval := MeasureTheory.integral_cpow_mul_eq_mellin_parseval
    (w := (w : ℂ)) hf₁_conv hf₁_mem hf₂_conv hf₂_mem
  have hlhs : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((w : ℂ) - 1) * f₁ x * f₂ x) =
      ((∫ x in Ioi (0 : ℝ),
        x ^ (w - 1) * meijerG m₁ n₁ a₁ b₁ (η * x) * meijerG m₂ n₂ a₂ b₂ (ω * x) : ℝ) : ℂ) := by
    have hcongr : (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((w : ℂ) - 1) * f₁ x * f₂ x) =
        ∫ x in Ioi (0 : ℝ),
          ((x ^ (w - 1) * meijerG m₁ n₁ a₁ b₁ (η * x) * meijerG m₂ n₂ a₂ b₂ (ω * x) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        dsimp only [f₁, f₂]
        rw [show ((w : ℂ) - 1) = ((w - 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact hcongr.trans integral_complex_ofReal
  have hηω : ∀ s : ℂ, ((η / ω : ℝ) : ℂ) ^ (-s) = (η : ℂ) ^ (-s) * (ω : ℂ) ^ s := fun s ↦ by
    have hη_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
    have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    have hdiv_ne : ((η / ω : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hη hω).ne'
    rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero hη_ne,
      Complex.cpow_def_of_ne_zero hω_ne, ← Complex.exp_add,
      ← Complex.ofReal_log (div_pos hη hω).le, Real.log_div hη.ne' hω.ne',
      Complex.ofReal_sub, Complex.ofReal_log hη.le, Complex.ofReal_log hω.le]
    congr 1; ring
  have hω_ne : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hrhs_integrand : ∀ y : ℝ,
      mellin f₁ ((σ : ℂ) + (y : ℂ) * Complex.I) *
        mellin f₂ ((w : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      (ω : ℂ) ^ (-(w : ℂ)) *
        (((η / ω : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.meijerGKernel (m₁ + n₂) (n₁ + m₂)
            (fun j ↦ (prodParamTop n₁ m₂ w a₁ b₂ j : ℂ))
            (fun k ↦ (prodParamBot m₁ n₂ w b₁ a₂ k : ℂ))
            ((σ : ℂ) + (y : ℂ) * Complex.I)) := fun y ↦ by
    let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hm1 : mellin f₁ s = (η : ℂ) ^ (-s) *
        Complex.meijerGKernel m₁ n₁ (fun j ↦ (a₁ j : ℂ)) (fun k ↦ (b₁ k : ℂ)) s := by
      dsimp only [f₁]
      rw [mellin_comp_mul_left (fun t ↦ (meijerG m₁ n₁ a₁ b₁ t : ℂ)) s hη, smul_eq_mul,
        mellin_meijerG_of_isFoxHOpenStrip hstrip₁ (by simp [s, hσ₁.1]) (by simp [s, hσ₁.2])]
    have hm2 : mellin f₂ ((w : ℂ) - s) = (ω : ℂ) ^ (-((w : ℂ) - s)) *
        Complex.meijerGKernel m₂ n₂ (fun j ↦ (a₂ j : ℂ)) (fun k ↦ (b₂ k : ℂ)) ((w : ℂ) - s) := by
      dsimp only [f₂]
      rw [mellin_comp_mul_left (fun t ↦ (meijerG m₂ n₂ a₂ b₂ t : ℂ)) ((w : ℂ) - s) hω,
        smul_eq_mul,
        mellin_meijerG_of_isFoxHOpenStrip hstrip₂ (by simp [s, hσ₂.1]) (by simp [s, hσ₂.2])]
    rw [hm1, hm2, meijerGKernel_prod_eq hm₁ hn₁ hm₂ hn₂, hηω s]
    have hpow_ω : (ω : ℂ) ^ (-(w : ℂ)) * (ω : ℂ) ^ s = (ω : ℂ) ^ (-((w : ℂ) - s)) := by
      rw [← Complex.cpow_add _ _ hω_ne]; congr 1; ring
    rw [← hpow_ω]; ring
  have hrhs :
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y : ℝ, mellin f₁ ((σ : ℂ) + (y : ℂ) * Complex.I) *
          mellin f₂ ((w : ℂ) - ((σ : ℂ) + (y : ℂ) * Complex.I)) =
      ((ω ^ (-w) * meijerG (m₁ + n₂) (n₁ + m₂)
        (prodParamTop n₁ m₂ w a₁ b₂) (prodParamBot m₁ n₂ w b₁ a₂) (η / ω) : ℝ) : ℂ) := by
    simp_rw [hrhs_integrand]
    rw [integral_const_mul, mul_left_comm]
    have hstrip_prod := isFoxHOpenStrip_prod hstrip₁ hstrip₂ hw₁ hw₂
    have hmellinInv_eq :
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ y : ℝ, ((η / ω : ℝ) : ℂ) ^ (-((σ : ℂ) + (y : ℂ) * Complex.I)) *
            Complex.meijerGKernel (m₁ + n₂) (n₁ + m₂)
              (fun j ↦ (prodParamTop n₁ m₂ w a₁ b₂ j : ℂ))
              (fun k ↦ (prodParamBot m₁ n₂ w b₁ a₂ k : ℂ))
              ((σ : ℂ) + (y : ℂ) * Complex.I) =
          (meijerG (m₁ + n₂) (n₁ + m₂)
            (prodParamTop n₁ m₂ w a₁ b₂) (prodParamBot m₁ n₂ w b₁ a₂) (η / ω) : ℂ) := by
      rw [meijerG_eq_foxHReal_of_isFoxHOpenStrip (div_pos hη hω) hstrip_prod hσ_mem,
        Hypergeometric.foxHReal_eq_mellinInv, mellinInv, one_div, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [Complex.meijerGKernel_eq_foxHKernel, smul_eq_mul]
    rw [hmellinInv_eq, Complex.ofReal_mul, Complex.ofReal_cpow hω.le, Complex.ofReal_neg]
  exact Complex.ofReal_injective (hlhs.symm.trans (hparseval.trans hrhs))

/-! ### 5. Concrete Evaluations, Permutation, and Sharpness Witnesses -/

/-- Concrete convolution evaluation: for `η > 0` and `ω > 0`,
`∫ x in Ioi 0, meijerG 1 0 ![] ![0] (η * x) * meijerG 1 0 ![] ![0] (ω * x) = (η + ω)⁻¹`,
obtained via Prudnikov 2.24.1.1 and `meijerG_one_add_inv`. -/
theorem integral_Ioi_meijerG_exp_neg_mul_exp_neg {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    ∫ x in Ioi (0 : ℝ), meijerG 1 0 ![] ![0] (η * x) * meijerG 1 0 ![] ![0] (ω * x) =
      (η + ω)⁻¹ := by
  have hstrip : Hypergeometric.IsFoxHOpenStrip 1 0
      (fun j : Fin 0 ↦ ((![ ] j : ℝ) : ℂ)) (fun _ ↦ 1)
      (fun k : Fin 1 ↦ ((![0] k : ℝ) : ℂ)) (fun _ ↦ 1) 0 2 :=
    isFoxHOpenStrip_unit_of_meijerG (by norm_num) le_rfl le_rfl (by decide)
      (fun k _ ↦ by rw [Fin.eq_zero k]; simp) (fun _ hj ↦ absurd hj (Nat.not_lt_zero _))
      (fun k hk ↦ by rw [Fin.eq_zero k] at hk; exact absurd hk (Nat.not_succ_le_zero _))
      (fun j _ ↦ Fin.elim0 j)
  have hconv := integral_Ioi_rpow_mul_meijerG_mul_meijerG hstrip hstrip (w := 1)
    (by norm_num) (by norm_num) hη hω
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one, zero_add,
    Nat.add_zero] at hconv
  have htop : prodParamTop 0 1 1 ![] ![0] = ![0] := by
    ext j; rw [Fin.eq_zero j]; simp [prodParamTop_def]
  have hbot : prodParamBot 1 0 1 ![0] ![] = ![0] := by
    ext k; rw [Fin.eq_zero k]; simp [prodParamBot_def, prodParamTop_def]
  rw [htop, hbot, meijerG_one_add_inv (div_pos hη hω)] at hconv
  rw [hconv]
  field_simp [hω.ne']
  ring

/-- Concrete nonzero evaluation witness at `η = 1, ω = 1`:
`∫ x in Ioi 0, meijerG 1 0 ![] ![0] x * meijerG 1 0 ![] ![0] x = 1 / 2`. -/
theorem integral_Ioi_meijerG_exp_neg_sq_witness :
    ∫ x in Ioi (0 : ℝ), meijerG 1 0 ![] ![0] x * meijerG 1 0 ![] ![0] x = 1 / 2 := by
  simpa using (integral_Ioi_meijerG_exp_neg_mul_exp_neg zero_lt_one zero_lt_one).trans
    (by norm_num)

/-- Concrete block-permutation witness for `Real.meijerG_perm`: swapping the two numerator
Gamma parameters of `G^{2,0}_{0,2}(x | - ; 0, 1)` leaves the value unchanged. -/
theorem meijerG_perm_exp_swap_witness (x : ℝ) :
    meijerG 2 0 ![] ![1, 0] x = meijerG 2 0 ![] ![0, 1] x := by
  refine meijerG_perm (Equiv.refl _) (Equiv.swap (0 : Fin 2) 1)
    (fun _ ↦ Iff.rfl) (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
    (fun j ↦ Fin.elim0 j) (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩) x

private lemma not_integrableOn_exp_neg_two_mul_inv_Ioc :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-2) * x⁻¹) (Ioc 0 1) := by
  intro hinv
  have hinv' : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) :=
    IntegrableOn.congr_fun (hinv.const_mul (Real.exp (-2))⁻¹)
      (fun x _ ↦ by simp [(Real.exp_pos (-2)).ne']) measurableSet_Ioc
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    intervalIntegrable_inv_iff] at hinv'
  rcases hinv' with h01 | hnot
  · norm_num at h01
  · exact hnot (by simp)

/-- Strip-boundary sharpness witness for `Real.memLp_mellinMeasure_meijerG`: at the left
strip endpoint `σ = 0`, `x ↦ (meijerG 1 0 ![] ![0] x : ℂ)` fails `MemLp · 2 (mellinMeasure 0)`. -/
theorem not_memLp_mellinMeasure_zero_meijerG_exp_neg :
    ¬ MemLp (fun x : ℝ ↦ (meijerG 1 0 ![] ![0] x : ℂ)) 2 (MeasureTheory.mellinMeasure 0) := by
  intro h
  rw [MeasureTheory.memLp_two_mellinMeasure_iff_rpow_smul] at h
  have hsq : IntegrableOn (fun x : ℝ ↦ ‖x ^ ((0 : ℝ) - 1 / 2) • (meijerG 1 0 ![] ![0] x : ℂ)‖ ^ 2)
      (Ioi 0) := (MeasureTheory.memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hIoc := hsq.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  apply not_integrableOn_exp_neg_two_mul_inv_Ioc
  refine hIoc.mono' ((continuousOn_const.mul
    (continuousOn_inv₀.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1.ne')).aestronglyMeasurable
    measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hx0.le)),
    norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), meijerG_exp_neg hx0,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    ← Real.rpow_natCast (x ^ ((0 : ℝ) - 1 / 2)) 2, ← Real.rpow_mul hx0.le,
    show ((0 : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) = -1 by push_cast; ring, Real.rpow_neg_one,
    ← Real.exp_nat_mul]
  push_cast
  rw [mul_comm x⁻¹]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2]))
    (inv_nonneg.mpr hx0.le)

/-- Exponent-boundary sharpness witness for `Real.integrableOn_rpow_mul_meijerG_mul_meijerG`:
at `w = c₁ + c₂ = 0`, `x ↦ x ^ (0 - 1) * meijerG 1 0 ![] ![0] x * meijerG 1 0 ![] ![0] x` fails
to be integrable on `(0, ∞)`. -/
theorem not_integrableOn_rpow_zero_meijerG_exp_neg_sq :
    ¬ IntegrableOn (fun x : ℝ ↦
      x ^ ((0 : ℝ) - 1) * meijerG 1 0 ![] ![0] x * meijerG 1 0 ![] ![0] x) (Ioi 0) := by
  intro h
  have hIoc := h.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  apply not_integrableOn_exp_neg_two_mul_inv_Ioc
  refine hIoc.mono' ((continuousOn_const.mul
    (continuousOn_inv₀.mono fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1.ne')).aestronglyMeasurable
    measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hx0.le)),
    meijerG_exp_neg hx0, zero_sub, Real.rpow_neg_one,
    mul_assoc, mul_comm x⁻¹, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hx.2]))
    (inv_nonneg.mpr hx0.le)

end Real
