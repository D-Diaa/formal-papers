module

public import PaperLib.LinearAlgebra.TensorProduct.TensorRank.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tensor Bias, Analytic Rank, and Lovett's Sub-Additivity Theorem

Theory of tensor bias and analytic rank (Gowers--Wolf, Lovett) for finitely supported $d$-tensors
$T : (\mathrm{Fin}\ d \to \mathbb{N}) \to_0 F$ over a finite field $F$. We construct nontrivial
complex-valued additive characters on arbitrary finite fields, define the box character average
`PaperLib.TensorRank.biasBox` and mode-kernel probability `PaperLib.TensorRank.modeKernelProb`,
prove character invariance across all nontrivial characters and box-size invariance across all
bounding boxes, and establish all natural-rank axioms for `PaperLib.TensorRank.analyticRank` when
$d \ge 2$: vanishing on the zero tensor, nonnegativity, monotonicity under coordinate restrictions,
Lovett's sub-additivity theorem, the single-slice bound, and the restriction Lipschitz inequality,
together with the exact diagonal $2$-tensor formula and concrete benchmarks over
$\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `PaperLib.TensorRank.exists_ne_one_addChar_complex`, `PaperLib.TensorRank.norm_addChar_apply`
- `PaperLib.TensorRank.biasBox`, `PaperLib.TensorRank.biasBox_def`,
  `PaperLib.TensorRank.biasBox_zero`, `PaperLib.TensorRank.modeKernelProb`,
  `PaperLib.TensorRank.modeKernelProb_def`, `PaperLib.TensorRank.biasBox_eq_modeKernelProb`,
  `PaperLib.TensorRank.biasBox_eq_of_ne_one`, `PaperLib.TensorRank.biasBox_eq_of_le`,
  `PaperLib.TensorRank.biasBox_eq_of_support_lt`, `PaperLib.TensorRank.biasBox_re_nonneg`,
  `PaperLib.TensorRank.biasBox_re_le_one`, `PaperLib.TensorRank.biasBox_re_pos`
- `PaperLib.TensorRank.tensorBias`, `PaperLib.TensorRank.tensorBias_def`,
  `PaperLib.TensorRank.tensorBias_eq_biasBox_re`, `PaperLib.TensorRank.coe_tensorBias_eq_biasBox`,
  `PaperLib.TensorRank.tensorBias_eq_modeKernelProb`, `PaperLib.TensorRank.tensorBias_zero`,
  `PaperLib.TensorRank.tensorBias_nonneg`, `PaperLib.TensorRank.tensorBias_pos`,
  `PaperLib.TensorRank.tensorBias_le_one`
- `PaperLib.TensorRank.analyticRank`, `PaperLib.TensorRank.analyticRank_def`,
  `PaperLib.TensorRank.analyticRank_zero`, `PaperLib.TensorRank.analyticRank_nonneg`
- `PaperLib.TensorRank.tensorBias_le_restrict`, `PaperLib.TensorRank.analyticRank_restrict_le`,
  `PaperLib.TensorRank.tensorBias_mul_le_add`, `PaperLib.TensorRank.analyticRank_add_le`,
  `PaperLib.TensorRank.inv_card_le_tensorBias_slice`,
  `PaperLib.TensorRank.analyticRank_slice_le_one`,
  `PaperLib.TensorRank.analyticRank_restrict_lipschitz`
- `PaperLib.TensorRank.tensorBias_diagFinTensor_two`,
  `PaperLib.TensorRank.analyticRank_diagFinTensor_two`,
  `PaperLib.TensorRank.tensorBias_diagFinTensor_two_zmod2`,
  `PaperLib.TensorRank.analyticRank_diagFinTensor_two_zmod2`,
  `PaperLib.TensorRank.tensorBias_slice_diagFinTensor_two_zmod2`,
  `PaperLib.TensorRank.analyticRank_slice_diagFinTensor_two_zmod2`
-/

public section
noncomputable section

namespace PaperLib.TensorRank

/-! ### Finite-Field Additive Characters Into $\mathbb{C}$ -/

section AddCharacters

/-- Every finite field $F$ admits a nontrivial complex-valued additive character $\chi : F \to
\mathbb{C}$, constructed by composing the trace to $\mathbb{Z}/p\mathbb{Z}$ ($p = \mathrm{char}(F)$)
with the standard circle character. -/
theorem exists_ne_one_addChar_complex {F : Type*} [Field F] [Finite F] :
    ∃ χ : AddChar F ℂ, χ ≠ 1 := by
  let p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have hNe : NeZero p := ⟨hp.ne_zero⟩
  let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
  let χ : AddChar F ℂ :=
    (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom
  refine ⟨χ, ?_⟩
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [AddChar.ne_one_iff]
  refine ⟨1 * b, fun hEq ↦ hb ?_⟩
  have hMap : ZMod.stdAddChar (N := p) (Algebra.trace (ZMod p) F (1 * b)) =
      ZMod.stdAddChar (N := p) 0 := by
    simpa [χ] using hEq
  exact ZMod.injective_stdAddChar hMap

/-- Every complex-valued additive character of a finite field takes values of unit norm. -/
theorem norm_addChar_apply {F : Type*} [Field F] [Finite F] (χ : AddChar F ℂ) (a : F) :
    ‖χ a‖ = 1 := by
  have hp : 0 < ringChar F := (CharP.char_is_prime F (ringChar F)).pos
  have hRoot := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.val_mem_rootsOfUnity a hp)
  simp only [IsUnit.unit_spec] at hRoot
  exact hRoot

end AddCharacters

/-! ### Box Bias, Mode-Kernel Probability, and Invariance -/

section BiasBox

private def extBoxVec {d : ℕ} {R : Type*} [Zero R] (n : Fin d → ℕ)
    (x : ∀ i : Fin d, Fin (n i) → R) : Fin d → ℕ → R :=
  fun i k ↦ if h : k < n i then x i ⟨k, h⟩ else 0

private abbrev OtherModes (d : ℕ) (i₀ : Fin d) (n : Fin d → ℕ) (R : Type*) :=
  ∀ j : {j : Fin d // j ≠ i₀}, Fin (n j.1) → R

private def modeInsertVec {d : ℕ} {R : Type*} [Zero R] (i₀ : Fin d) (n : Fin d → ℕ)
    (a : Fin (n i₀) → R) (x' : OtherModes d i₀ n R) : Fin d → ℕ → R :=
  extBoxVec n ((Equiv.piSplitAt i₀ (fun j ↦ Fin (n j) → R)).symm (a, x'))

/-- Normalized character sum $\mathbb{E}_{x \in \prod_i F^{n_i}} \chi(T(x))$ of a finite-support
$d$-tensor $T$ over the finite box $\prod_{i : \mathrm{Fin}\ d} F^{n_i}$. -/
def biasBox {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (n : Fin d → ℕ) (T : FinTensor d F) : ℂ :=
  ((Fintype.card (∀ i : Fin d, Fin (n i) → F) : ℂ)⁻¹) *
    ∑ x : (∀ i : Fin d, Fin (n i) → F),
      χ (eval T (fun i k ↦ if h : k < n i then x i ⟨k, h⟩ else 0))

/-- Definitional unfolding of `PaperLib.TensorRank.biasBox`. -/
lemma biasBox_def {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (n : Fin d → ℕ) (T : FinTensor d F) :
    biasBox χ n T =
      ((Fintype.card (∀ i : Fin d, Fin (n i) → F) : ℂ)⁻¹) *
        ∑ x : (∀ i : Fin d, Fin (n i) → F),
          χ (eval T (fun i k ↦ if h : k < n i then x i ⟨k, h⟩ else 0)) := by rfl

private lemma biasBox_eq_extBoxVec {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (n : Fin d → ℕ) (T : FinTensor d F) :
    biasBox χ n T =
      ((Fintype.card (∀ i : Fin d, Fin (n i) → F) : ℂ)⁻¹) *
        ∑ x : (∀ i : Fin d, Fin (n i) → F), χ (eval T (extBoxVec n x)) := rfl

@[simp, grind =]
lemma biasBox_zero {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) (n : Fin d → ℕ) :
    biasBox χ n (0 : FinTensor d F) = 1 := by
  have hNe : (Fintype.card (∀ i : Fin d, Fin (n i) → F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [biasBox_def]
  simp only [eval_zero, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  exact inv_mul_cancel₀ hNe

private def modeKernelSet {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) : Finset (OtherModes d i₀ n F) :=
  by classical
    exact Finset.univ.filter fun x' : OtherModes d i₀ n F ↦
      ∀ a : Fin (n i₀) → F, eval T (modeInsertVec i₀ n a x') = 0

/-- Probability over $x' \in \prod_{j \neq i_0} F^{n_j}$ that the linear functional
$a \mapsto \mathrm{eval}_T(a, x')$ on $F^{n_{i_0}}$ vanishes identically. -/
def modeKernelProb {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) : ℝ :=
  by classical
    exact ((Fintype.card (∀ j : {j : Fin d // j ≠ i₀}, Fin (n j.1) → F) : ℝ)⁻¹) *
      ((Finset.univ.filter (fun x' : (∀ j : {j : Fin d // j ≠ i₀}, Fin (n j.1) → F) ↦
        ∀ a : Fin (n i₀) → F,
          eval T (fun i k ↦ if h : k < n i then
            ((Equiv.piSplitAt i₀ (fun j ↦ Fin (n j) → F)).symm (a, x')) i ⟨k, h⟩
          else 0) = 0)).card : ℝ)

/-- Definitional unfolding of `PaperLib.TensorRank.modeKernelProb`. -/
lemma modeKernelProb_def {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) :
    modeKernelProb i₀ n T =
      by classical
        exact ((Fintype.card (∀ j : {j : Fin d // j ≠ i₀}, Fin (n j.1) → F) : ℝ)⁻¹) *
          ((Finset.univ.filter (fun x' : (∀ j : {j : Fin d // j ≠ i₀}, Fin (n j.1) → F) ↦
            ∀ a : Fin (n i₀) → F,
              eval T (fun i k ↦ if h : k < n i then
                ((Equiv.piSplitAt i₀ (fun j ↦ Fin (n j) → F)).symm (a, x')) i ⟨k, h⟩
              else 0) = 0)).card : ℝ) := by rfl

private lemma modeKernelProb_eq_set {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) :
    modeKernelProb i₀ n T =
      ((Fintype.card (OtherModes d i₀ n F) : ℝ)⁻¹) * ((modeKernelSet i₀ n T).card : ℝ) := by
  classical
  rw [modeKernelProb_def, modeKernelSet]
  rfl

/-- Linear functional $a \mapsto \mathrm{eval}_T(a, x')$ in mode $i_0$ for fixed complementary
inputs $x'$. -/
private def modeEvalLinear {d : ℕ} {F : Type*} [Field F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) (x' : OtherModes d i₀ n F) :
    (Fin (n i₀) → F) →ₗ[F] F where
  toFun a := eval T (modeInsertVec i₀ n a x')
  map_add' a₁ a₂ := by
    rw [eval_def, eval_def, eval_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hRest₁ : ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n (a₁ + a₂) x' j (p j) =
        ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n a₁ x' j (p j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hne]
    have hRest₂ : ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n a₂ x' j (p j) =
        ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n a₁ x' j (p j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hne]
    have hHead : modeInsertVec i₀ n (a₁ + a₂) x' i₀ (p i₀) =
        modeInsertVec i₀ n a₁ x' i₀ (p i₀) + modeInsertVec i₀ n a₂ x' i₀ (p i₀) := by
      simp only [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, ↓reduceDIte, Pi.add_apply]
      split_ifs <;> simp
    rw [hRest₁, hRest₂, hHead]
    ring
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [eval_def, eval_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hRest : ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n (c • a) x' j (p j) =
        ∏ j ∈ Finset.univ.erase i₀, modeInsertVec i₀ n a x' j (p j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hne]
    have hHead : modeInsertVec i₀ n (c • a) x' i₀ (p i₀) =
        c * modeInsertVec i₀ n a x' i₀ (p i₀) := by
      simp only [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, ↓reduceDIte, Pi.smul_apply,
        smul_eq_mul]
      split_ifs <;> ring
    rw [hRest, hHead]
    ring

/-- Character average of an $F$-linear functional on a finite $F$-vector space vanishes unless the
functional is identically zero. -/
private lemma sum_addChar_comp_linearMap {F V : Type*} [Field F] [Fintype V] [AddCommGroup V]
    [Module F V] {χ : AddChar F ℂ} (hχ : χ ≠ 1) (L : V →ₗ[F] F) [Decidable (∀ v : V, L v = 0)] :
    ∑ v : V, χ (L v) = if ∀ v : V, L v = 0 then (Fintype.card V : ℂ) else 0 := by
  let ψ : AddChar V ℂ := χ.compAddMonoidHom L.toAddMonoidHom
  change ∑ v : V, ψ v = _
  split_ifs with hZero
  · have hψ1 : ψ = 1 := by ext v; simp [ψ, hZero v]
    exact AddChar.sum_eq_card_of_eq_one hψ1
  · push Not at hZero
    obtain ⟨v₀, hv₀⟩ := hZero
    obtain ⟨u, hu⟩ := AddChar.ne_one_iff.mp hχ
    have hψNe : ψ ≠ 1 := by
      rw [AddChar.ne_one_iff]
      refine ⟨(u * (L v₀)⁻¹) • v₀, ?_⟩
      have hLv : L ((u * (L v₀)⁻¹) • v₀) = u := by
        rw [L.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
      simpa [ψ, hLv] using hu
    exact AddChar.sum_eq_zero_of_ne_one hψNe

/-- **Kernel-Counting Identity**: for every mode $i_0 \in \mathrm{Fin}\ d$, every box $n$, and every
nontrivial additive character $\chi$, `biasBox χ n T` equals the real mode-kernel probability
`modeKernelProb i₀ n T` cast to $\mathbb{C}$. -/
theorem biasBox_eq_modeKernelProb {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    biasBox χ n T = (modeKernelProb i₀ n T : ℂ) := by
  classical
  let e := Equiv.piSplitAt i₀ (fun j : Fin d ↦ Fin (n j) → F)
  let A := Fin (n i₀) → F
  let B := OtherModes d i₀ n F
  have hCard : Fintype.card (∀ i : Fin d, Fin (n i) → F) = Fintype.card A * Fintype.card B := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hSumSplit : ∑ x : (∀ i : Fin d, Fin (n i) → F), χ (eval T (extBoxVec n x)) =
      ∑ x' : B, ∑ a : A, χ (modeEvalLinear i₀ n T x' a) := by
    calc ∑ x : (∀ i : Fin d, Fin (n i) → F), χ (eval T (extBoxVec n x))
        = ∑ p : A × B, χ (eval T (extBoxVec n (e.symm p))) :=
          Fintype.sum_equiv e _ (fun p ↦ χ (eval T (extBoxVec n (e.symm p)))) (fun x ↦ by simp)
      _ = ∑ a : A, ∑ x' : B, χ (modeEvalLinear i₀ n T x' a) := Fintype.sum_prod_type _
      _ = ∑ x' : B, ∑ a : A, χ (modeEvalLinear i₀ n T x' a) := Finset.sum_comm
  have hInner : ∀ x' : B, ∑ a : A, χ (modeEvalLinear i₀ n T x' a) =
      if ∀ a : A, eval T (modeInsertVec i₀ n a x') = 0 then (Fintype.card A : ℂ) else 0 :=
    fun x' ↦ sum_addChar_comp_linearMap hχ (modeEvalLinear i₀ n T x')
  have hANe : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hBNe : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [biasBox_eq_extBoxVec, hCard, hSumSplit, modeKernelProb_eq_set]
  simp_rw [hInner]
  have hFilter : (∑ x' : B, if ∀ a : A, eval T (modeInsertVec i₀ n a x') = 0 then
        (Fintype.card A : ℂ) else 0) =
      ((modeKernelSet i₀ n T).card : ℂ) * (Fintype.card A : ℂ) := by
    rw [modeKernelSet, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hFilter]
  dsimp only [B] at hBNe ⊢
  push_cast
  field_simp [hANe, hBNe]

/-- **Character Invariance**: for $d \ge 1$, `biasBox χ n T` is independent of the choice of
nontrivial character $\chi : F \to \mathbb{C}$. -/
theorem biasBox_eq_of_ne_one {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ₁ χ₂ : AddChar F ℂ} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    biasBox χ₁ n T = biasBox χ₂ n T := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [biasBox_eq_modeKernelProb i₀ hχ₁ n T, biasBox_eq_modeKernelProb i₀ hχ₂ n T]

/-- For $d \ge 1$ and nontrivial $\chi$, `biasBox χ n T` has zero imaginary part. -/
theorem biasBox_im_eq_zero {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    (biasBox χ n T).im = 0 := by
  rw [biasBox_eq_modeKernelProb ⟨0, hd⟩ hχ n T, Complex.ofReal_im]

/-- For $d \ge 1$ and nontrivial $\chi$, `biasBox χ n T` equals the complex cast of its real
part. -/
theorem coe_biasBox_re {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    ((biasBox χ n T).re : ℂ) = biasBox χ n T := by
  rw [biasBox_eq_modeKernelProb ⟨0, hd⟩ hχ n T, Complex.ofReal_re]

/-- Nonnegativity of `modeKernelProb`. -/
lemma modeKernelProb_nonneg {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) :
    0 ≤ modeKernelProb i₀ n T := by
  rw [modeKernelProb_eq_set]
  positivity

/-- Upper bound `modeKernelProb ≤ 1`. -/
lemma modeKernelProb_le_one {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) :
    modeKernelProb i₀ n T ≤ 1 := by
  let B := OtherModes d i₀ n F
  have hLeNat : (modeKernelSet i₀ n T).card ≤ Fintype.card B := by
    classical exact (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
  have hLe : ((modeKernelSet i₀ n T).card : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast hLeNat
  have hBPos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  rw [modeKernelProb_eq_set]
  calc (Fintype.card B : ℝ)⁻¹ * ((modeKernelSet i₀ n T).card : ℝ)
      ≤ (Fintype.card B : ℝ)⁻¹ * (Fintype.card B : ℝ) :=
        mul_le_mul_of_nonneg_left hLe (inv_nonneg.mpr hBPos.le)
    _ = 1 := inv_mul_cancel₀ hBPos.ne'

/-- Strict positivity of `modeKernelProb` when $d \ge 2$ (the zero tuple $x' = 0$ always lies in the
kernel since $\{j \neq i_0\}$ is nonempty). -/
lemma modeKernelProb_pos {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) (n : Fin d → ℕ) (T : FinTensor d F) :
    0 < modeKernelProb i₀ n T := by
  classical
  let B := OtherModes d i₀ n F
  let j₁ : Fin d := if i₀.1 = 0 then ⟨1, hd⟩ else ⟨0, by omega⟩
  have hj₁ : j₁ ≠ i₀ := by
    intro hEq
    have hVal : j₁.1 = i₀.1 := congrArg Fin.val hEq
    by_cases h0 : i₀.1 = 0
    · simp [j₁, h0] at hVal
    · simp [j₁, h0] at hVal; omega
  have hZeroMem : (0 : B) ∈ modeKernelSet i₀ n T := by
    simp only [modeKernelSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a
    rw [eval_def]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hProdZero : (∏ i : Fin d, modeInsertVec i₀ n a 0 i (p i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
      simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hj₁]
    rw [hProdZero, mul_zero]
  have hCardPos : 0 < ((modeKernelSet i₀ n T).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, hZeroMem⟩)
  have hBPos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  rw [modeKernelProb_eq_set]
  exact mul_pos (inv_pos.mpr hBPos) hCardPos

/-- For $d \ge 1$ and nontrivial $\chi$, `(biasBox χ n T).re` is nonnegative. -/
theorem biasBox_re_nonneg {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    0 ≤ (biasBox χ n T).re := by
  rw [biasBox_eq_modeKernelProb ⟨0, hd⟩ hχ n T, Complex.ofReal_re]
  exact modeKernelProb_nonneg ⟨0, hd⟩ n T

/-- For $d \ge 1$ and nontrivial $\chi$, `(biasBox χ n T).re ≤ 1`. -/
theorem biasBox_re_le_one {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    (biasBox χ n T).re ≤ 1 := by
  rw [biasBox_eq_modeKernelProb ⟨0, hd⟩ hχ n T, Complex.ofReal_re]
  exact modeKernelProb_le_one ⟨0, hd⟩ n T

/-- For $d \ge 2$ and nontrivial $\chi$, `(biasBox χ n T).re` is strictly positive. -/
theorem biasBox_re_pos {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) (n : Fin d → ℕ) (T : FinTensor d F) :
    0 < (biasBox χ n T).re := by
  rw [biasBox_eq_modeKernelProb ⟨0, by omega⟩ hχ n T, Complex.ofReal_re]
  exact modeKernelProb_pos hd ⟨0, by omega⟩ n T

/-- Splitting equivalence for enlarging a box $n_1 \le n_2$ coordinatewise. -/
private def boxSplitEquiv {d : ℕ} {R : Type*} {n₁ n₂ : Fin d → ℕ} (hn : ∀ i, n₁ i ≤ n₂ i) :
    (∀ i : Fin d, Fin (n₂ i) → R) ≃
      (∀ i : Fin d, Fin (n₁ i) → R) × (∀ i : Fin d, Fin (n₂ i - n₁ i) → R) where
  toFun y :=
    (fun i k ↦ y i ⟨k.1, Nat.lt_of_lt_of_le k.2 (hn i)⟩,
     fun i k ↦ y i ⟨n₁ i + k.1, by have _ := k.2; have _ := hn i; omega⟩)
  invFun xz i k :=
    if h : k.1 < n₁ i then xz.1 i ⟨k.1, h⟩
    else xz.2 i ⟨k.1 - n₁ i, by have _ := k.2; omega⟩
  left_inv y := by
    ext i k
    dsimp only
    split_ifs with h
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  right_inv := by
    rintro ⟨x, z⟩
    ext i k
    · dsimp only
      exact dite_eq_left_of_eq_true (eq_true k.2)
    · dsimp only
      have hNot : ¬ n₁ i + k.1 < n₁ i := by omega
      rw [dite_eq_right_of_eq_false (eq_false hNot)]
      congr 1
      ext
      dsimp only
      omega

/-- **Box-Size Monotone Invariance**: enlarging a box $n_1 \le n_2$ that already contains
`T.support` leaves `biasBox χ n T` unchanged. -/
theorem biasBox_eq_of_le {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) {n₁ n₂ : Fin d → ℕ} (hn : ∀ i, n₁ i ≤ n₂ i) (T : FinTensor d F)
    (hsupp : ∀ p ∈ T.support, ∀ i, p i < n₁ i) :
    biasBox χ n₁ T = biasBox χ n₂ T := by
  let e := boxSplitEquiv (R := F) hn
  let Box₁ := ∀ i : Fin d, Fin (n₁ i) → F
  let Box₂ := ∀ i : Fin d, Fin (n₂ i) → F
  let Rest := ∀ i : Fin d, Fin (n₂ i - n₁ i) → F
  have hEval : ∀ (x : Box₁) (z : Rest),
      eval T (extBoxVec n₂ (e.symm (x, z))) = eval T (extBoxVec n₁ x) := fun x z ↦ by
    rw [eval_def, eval_def]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp₁ : p i < n₁ i := hsupp p hp i
    have hp₂ : p i < n₂ i := Nat.lt_of_lt_of_le hp₁ (hn i)
    simp [extBoxVec, e, boxSplitEquiv, hp₁, hp₂]
  have hCard : Fintype.card Box₂ = Fintype.card Box₁ * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  have hSum : ∑ y : Box₂, χ (eval T (extBoxVec n₂ y)) =
      (Fintype.card Rest : ℂ) * ∑ x : Box₁, χ (eval T (extBoxVec n₁ x)) := by
    calc ∑ y : Box₂, χ (eval T (extBoxVec n₂ y))
        = ∑ xz : Box₁ × Rest, χ (eval T (extBoxVec n₂ (e.symm xz))) :=
          Fintype.sum_equiv e _ (fun xz ↦ χ (eval T (extBoxVec n₂ (e.symm xz)))) (fun y ↦ by simp)
      _ = ∑ x : Box₁, ∑ z : Rest, χ (eval T (extBoxVec n₂ (e.symm (x, z)))) :=
          Fintype.sum_prod_type _
      _ = ∑ x : Box₁, ∑ _z : Rest, χ (eval T (extBoxVec n₁ x)) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by rw [hEval x z]
      _ = ∑ x : Box₁, (Fintype.card Rest : ℂ) * χ (eval T (extBoxVec n₁ x)) :=
          Finset.sum_congr rfl fun x _ ↦ by simp
      _ = (Fintype.card Rest : ℂ) * ∑ x : Box₁, χ (eval T (extBoxVec n₁ x)) :=
          (Finset.mul_sum _ _ _).symm
  have hBox₁Ne : (Fintype.card Box₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hRestNe : (Fintype.card Rest : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [biasBox_eq_extBoxVec, biasBox_eq_extBoxVec, hCard, hSum]
  change (Fintype.card Box₁ : ℂ)⁻¹ * _ =
    ((Fintype.card Box₁ * Fintype.card Rest : ℕ) : ℂ)⁻¹ * _
  push_cast
  field_simp [hBox₁Ne, hRestNe]
  rfl

/-- **Box-Size Invariance**: any two boxes $n_1, n_2$ strictly bounding `T.support` yield identical
values of `biasBox χ n T`. -/
theorem biasBox_eq_of_support_lt {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (χ : AddChar F ℂ) {n₁ n₂ : Fin d → ℕ} (T : FinTensor d F)
    (hn₁ : ∀ p ∈ T.support, ∀ i, p i < n₁ i)
    (hn₂ : ∀ p ∈ T.support, ∀ i, p i < n₂ i) :
    biasBox χ n₁ T = biasBox χ n₂ T := by
  rw [biasBox_eq_of_le χ (fun i ↦ le_max_left (n₁ i) (n₂ i)) T hn₁,
    ← biasBox_eq_of_le χ (fun i ↦ le_max_right (n₁ i) (n₂ i)) T hn₂]

end BiasBox

/-! ### Canonical Tensor Bias and Analytic Rank -/

section AnalyticRankDefs

/-- Canonical real bias $\mathrm{bias}(T) \in \mathbb{R}$ of a finite-support $d$-tensor $T$ over a
finite field $F$, defined via `biasBox` on `boxBound T` and independent of the choice of nontrivial
additive character and bounding box for $d \ge 1$. -/
def tensorBias {d : ℕ} {F : Type*} [Field F] [Fintype F] (T : FinTensor d F) : ℝ :=
  (biasBox (Classical.choose exists_ne_one_addChar_complex) (boxBound T) T).re

/-- Definitional unfolding of `PaperLib.TensorRank.tensorBias`. -/
lemma tensorBias_def {d : ℕ} {F : Type*} [Field F] [Fintype F] (T : FinTensor d F) :
    tensorBias T =
      (biasBox (Classical.choose exists_ne_one_addChar_complex) (boxBound T) T).re := by rfl

/-- Analytic rank $\mathrm{arank}(T) = -\log_{|F|} \mathrm{bias}(T) \in \mathbb{R}$ of a
finite-support $d$-tensor $T$ over a finite field $F$. -/
def analyticRank {d : ℕ} {F : Type*} [Field F] [Fintype F] (T : FinTensor d F) : ℝ :=
  -Real.logb (Fintype.card F) (tensorBias T)

/-- Definitional unfolding of `PaperLib.TensorRank.analyticRank`. -/
lemma analyticRank_def {d : ℕ} {F : Type*} [Field F] [Fintype F] (T : FinTensor d F) :
    analyticRank T = -Real.logb (Fintype.card F) (tensorBias T) := by rfl

/-- For $d \ge 1$, `tensorBias T` agrees with `(biasBox χ n T).re` for every nontrivial additive
character $\chi$ and every box $n$ strictly bounding `T.support`. -/
theorem tensorBias_eq_biasBox_re {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {n : Fin d → ℕ} (T : FinTensor d F)
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) :
    tensorBias T = (biasBox χ n T).re := by
  let χ₀ := Classical.choose (exists_ne_one_addChar_complex (F := F))
  have hχ₀ : χ₀ ≠ 1 := Classical.choose_spec (exists_ne_one_addChar_complex (F := F))
  rw [tensorBias_def,
    biasBox_eq_of_support_lt χ₀ T (fun _ hp ↦ lt_boxBound_of_mem_support hp) hn,
    biasBox_eq_of_ne_one hd hχ₀ hχ n T]

/-- For $d \ge 1$, `(tensorBias T : ℂ) = biasBox χ n T` for every nontrivial additive character
$\chi$ and every box $n$ strictly bounding `T.support`. -/
theorem coe_tensorBias_eq_biasBox {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    {χ : AddChar F ℂ} (hχ : χ ≠ 1) {n : Fin d → ℕ} (T : FinTensor d F)
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) :
    (tensorBias T : ℂ) = biasBox χ n T := by
  rw [tensorBias_eq_biasBox_re hd hχ T hn, coe_biasBox_re hd hχ n T]

/-- For every mode $i_0 \in \mathrm{Fin}\ d$ and every box $n$ strictly bounding `T.support`,
`tensorBias T` equals the real mode-kernel probability `modeKernelProb i₀ n T`. -/
theorem tensorBias_eq_modeKernelProb {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (i₀ : Fin d) {n : Fin d → ℕ} (T : FinTensor d F)
    (hn : ∀ p ∈ T.support, ∀ i, p i < n i) :
    tensorBias T = modeKernelProb i₀ n T := by
  have hd : 1 ≤ d := Nat.one_le_of_lt i₀.2
  let χ₀ := Classical.choose (exists_ne_one_addChar_complex (F := F))
  have hχ₀ : χ₀ ≠ 1 := Classical.choose_spec (exists_ne_one_addChar_complex (F := F))
  rw [tensorBias_eq_biasBox_re hd hχ₀ T hn, biasBox_eq_modeKernelProb i₀ hχ₀ n T,
    Complex.ofReal_re]

@[simp, grind =]
lemma tensorBias_zero {d : ℕ} {F : Type*} [Field F] [Fintype F] :
    tensorBias (0 : FinTensor d F) = 1 := by
  simp [tensorBias_def]

@[simp, grind =]
lemma analyticRank_zero {d : ℕ} {F : Type*} [Field F] [Fintype F] :
    analyticRank (0 : FinTensor d F) = 0 := by
  simp [analyticRank_def]

/-- For $d \ge 1$, `tensorBias T` is nonnegative. -/
theorem tensorBias_nonneg {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) : 0 ≤ tensorBias T := by
  rw [tensorBias_eq_modeKernelProb ⟨0, hd⟩ T (fun _ hp ↦ lt_boxBound_of_mem_support hp)]
  exact modeKernelProb_nonneg ⟨0, hd⟩ (boxBound T) T

/-- For $d \ge 2$, `tensorBias T` is strictly positive. -/
theorem tensorBias_pos {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) : 0 < tensorBias T := by
  rw [tensorBias_eq_modeKernelProb ⟨0, by omega⟩ T (fun _ hp ↦ lt_boxBound_of_mem_support hp)]
  exact modeKernelProb_pos hd ⟨0, by omega⟩ (boxBound T) T

/-- For $d \ge 1$, `tensorBias T ≤ 1`. -/
theorem tensorBias_le_one {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) : tensorBias T ≤ 1 := by
  rw [tensorBias_eq_modeKernelProb ⟨0, hd⟩ T (fun _ hp ↦ lt_boxBound_of_mem_support hp)]
  exact modeKernelProb_le_one ⟨0, hd⟩ (boxBound T) T

/-- For $d \ge 2$, `analyticRank T` is nonnegative. -/
theorem analyticRank_nonneg {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) : 0 ≤ analyticRank T := by
  have hb : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hNonpos : Real.logb (Fintype.card F) (tensorBias T) ≤ 0 :=
    (Real.logb_nonpos_iff hb (tensorBias_pos hd T)).mpr (tensorBias_le_one (by omega) T)
  rw [analyticRank_def]
  linarith

end AnalyticRankDefs

/-! ### Monotonicity Under Coordinate Restrictions -/

section RestrictionMonotonicity

private lemma support_restrict_subset {d : ℕ} {R : Type*} [Zero R]
    (T : FinTensor d R) (I : Fin d → Set ℕ) :
    (restrict T I).support ⊆ T.support := by
  classical
  intro p hp
  rw [Finsupp.mem_support_iff] at hp ⊢
  intro hTp
  apply hp
  rw [restrict_apply]
  simp [hTp]

private lemma eval_restrict_eq {d : ℕ} {R : Type*} [CommSemiring R]
    (T : FinTensor d R) (I : Fin d → Set ℕ) (y : Fin d → ℕ → R) :
    eval (restrict T I) y =
      eval T (fun i k ↦ by classical exact if k ∈ I i then y i k else 0) := by
  classical
  rw [eval_eq_sum_of_support_subset (restrict T I) y T.support (support_restrict_subset T I),
    eval_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [restrict_apply]
  split_ifs with hAll
  · congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp [hAll i]
  · push Not at hAll
    obtain ⟨i₀, hi₀⟩ := hAll
    have hProd : (∏ i : Fin d, if p i ∈ I i then y i (p i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hProd, zero_mul, mul_zero]

/-- Restricting a single mode $i_0$ to $S \subseteq \mathbb{N}$ can only increase `tensorBias`. -/
private lemma tensorBias_le_restrict_single_mode {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (i₀ : Fin d) (S : Set ℕ) :
    tensorBias T ≤ tensorBias (restrict T (Function.update (fun _ ↦ Set.univ) i₀ S)) := by
  classical
  let I₀ : Fin d → Set ℕ := Function.update (fun _ ↦ Set.univ) i₀ S
  let n := boxBound T
  have hnT : ∀ p ∈ T.support, ∀ i, p i < n i := fun _ hp ↦ lt_boxBound_of_mem_support hp
  have hnR : ∀ p ∈ (restrict T I₀).support, ∀ i, p i < n i :=
    fun p hp ↦ hnT p (support_restrict_subset T I₀ hp)
  rw [tensorBias_eq_modeKernelProb i₀ T hnT,
    tensorBias_eq_modeKernelProb i₀ (restrict T I₀) hnR,
    modeKernelProb_eq_set, modeKernelProb_eq_set]
  have hSub : modeKernelSet i₀ n T ⊆ modeKernelSet i₀ n (restrict T I₀) := by
    intro x' hx'
    simp only [modeKernelSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    intro a
    rw [eval_restrict_eq]
    let aS : Fin (n i₀) → F := fun k ↦ if k.1 ∈ S then a k else 0
    have hVecEq :
        (fun i k ↦ if k ∈ I₀ i then modeInsertVec i₀ n a x' i k else 0) =
          modeInsertVec i₀ n aS x' := by
      ext i k
      by_cases hi : i = i₀
      · subst hi
        simp only [I₀, Function.update_self, modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply,
          ↓reduceDIte, aS]
        split_ifs <;> rfl
      · simp [I₀, modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hi]
    rw [hVecEq]
    exact hx' aS
  have hCardLe : ((modeKernelSet i₀ n T).card : ℝ) ≤
      ((modeKernelSet i₀ n (restrict T I₀)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  exact mul_le_mul_of_nonneg_left hCardLe (by positivity)

/-- **Monotonicity of Tensor Bias Under Coordinate Restrictions** (Lovett): for any $d \in
\mathbb{N}$ and any subsets $I_i \subseteq \mathbb{N}$, restricting $T$ to $\prod_i I_i$ does not
decrease `tensorBias`. -/
theorem tensorBias_le_restrict {d : ℕ} {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (I : Fin d → Set ℕ) :
    tensorBias T ≤ tensorBias (restrict T I) := by
  have hPref : ∀ m : ℕ, m ≤ d →
      tensorBias T ≤ tensorBias (restrict T (fun i ↦ if i.1 < m then I i else Set.univ)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      let i₀ : Fin d := ⟨k, hk⟩
      have hStep := tensorBias_le_restrict_single_mode
        (restrict T (fun i ↦ if i.1 < k then I i else Set.univ)) i₀ (I i₀)
      have hEqSet : (fun i ↦ (if i.1 < k then I i else Set.univ) ∩
          Function.update (fun _ ↦ Set.univ) i₀ (I i₀) i) =
          (fun i ↦ if i.1 < k + 1 then I i else Set.univ) := by
        ext i x
        by_cases hik : i.1 < k
        · have hne : i ≠ i₀ := fun heq ↦ by subst heq; simp [i₀] at hik
          have hik1 : i.1 < k + 1 := by omega
          simp [hik, hik1, hne]
        · by_cases hiEq : i = i₀
          · subst hiEq
            simp [i₀]
          · have hneVal : i.1 ≠ k := fun hv ↦ hiEq (Fin.ext hv)
            have hik1 : ¬ i.1 < k + 1 := by omega
            simp [hik, hik1, hiEq]
      rw [restrict_restrict, hEqSet] at hStep
      exact (ih (by omega)).trans hStep
  have hFinal := hPref d le_rfl
  have hAllLt : (fun i : Fin d ↦ if i.1 < d then I i else Set.univ) = I := by
    ext i x
    simp [i.2]
  rwa [hAllLt] at hFinal

/-- **Monotonicity of Analytic Rank Under Coordinate Restrictions** (Lovett): for $d \ge 2$ and any
subsets $I_i \subseteq \mathbb{N}$, `analyticRank (restrict T I) ≤ analyticRank T`. -/
theorem analyticRank_restrict_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (I : Fin d → Set ℕ) :
    analyticRank (restrict T I) ≤ analyticRank T := by
  have hb : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hLogLe : Real.logb (Fintype.card F) (tensorBias T) ≤
      Real.logb (Fintype.card F) (tensorBias (restrict T I)) :=
    Real.logb_le_logb_of_le hb (tensorBias_pos hd T) (tensorBias_le_restrict T I)
  rw [analyticRank_def, analyticRank_def]
  linarith

end RestrictionMonotonicity

/-! ### Lovett's Sub-Additivity Theorem -/

section Subadditivity

/-- Mode-$0$ contraction $X_a \in (F^\infty)^{\otimes d}$ of a $(d+1)$-tensor $X$ against a vector
$a : \mathrm{Fin}\ N_0 \to F$. -/
private def contractZero {d : ℕ} {F : Type*} [Semiring F]
    (N₀ : ℕ) (a : Fin N₀ → F) (X : FinTensor (d + 1) F) : FinTensor d F :=
  by classical
    exact Finsupp.onFinset (X.support.image Fin.tail)
      (fun q ↦ ∑ k : Fin N₀, a k * X (Fin.cons (α := fun _ ↦ ℕ) k.1 q))
      (fun q hq ↦ by
        by_contra hNot
        apply hq
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hZero : X (Fin.cons (α := fun _ ↦ ℕ) k.1 q) = 0 := by
          by_contra hNe
          exact hNot (Finset.mem_image.mpr ⟨Fin.cons (α := fun _ ↦ ℕ) k.1 q,
            Finsupp.mem_support_iff.mpr hNe, Fin.tail_cons (α := fun _ ↦ ℕ) k.1 q⟩)
        rw [hZero, mul_zero])

private lemma contractZero_apply {d : ℕ} {F : Type*} [Semiring F]
    (N₀ : ℕ) (a : Fin N₀ → F) (X : FinTensor (d + 1) F) (q : Fin d → ℕ) :
    contractZero N₀ a X q = ∑ k : Fin N₀, a k * X (Fin.cons (α := fun _ ↦ ℕ) k.1 q) := by
  classical
  simp [contractZero]

private lemma contractZero_support_lt {d : ℕ} {F : Type*} [Semiring F]
    {n : Fin (d + 1) → ℕ} (a : Fin (n 0) → F) (X : FinTensor (d + 1) F)
    (hX : ∀ p ∈ X.support, ∀ i, p i < n i) :
    ∀ q ∈ (contractZero (n 0) a X).support, ∀ j : Fin d, q j < n j.succ := by
  classical
  intro q hq j
  have hMem : q ∈ X.support.image Fin.tail := Finsupp.support_onFinset_subset hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hMem
  exact hX p hp j.succ

private lemma contractZero_add_tensor {d : ℕ} {F : Type*} [Semiring F]
    (N₀ : ℕ) (a : Fin N₀ → F) (X Y : FinTensor (d + 1) F) :
    contractZero N₀ a (X + Y) = contractZero N₀ a X + contractZero N₀ a Y := by
  ext q
  simp only [Finsupp.add_apply, contractZero_apply, mul_add, Finset.sum_add_distrib]

private lemma contractZero_add_vec {d : ℕ} {F : Type*} [Semiring F]
    (N₀ : ℕ) (a b : Fin N₀ → F) (X : FinTensor (d + 1) F) :
    contractZero N₀ (a + b) X = contractZero N₀ a X + contractZero N₀ b X := by
  ext q
  simp only [Finsupp.add_apply, Pi.add_apply, contractZero_apply, add_mul, Finset.sum_add_distrib]

private lemma contractZero_smul_vec {d : ℕ} {F : Type*} [CommSemiring F]
    (N₀ : ℕ) (c : F) (a : Fin N₀ → F) (X : FinTensor (d + 1) F) :
    contractZero N₀ (c • a) X = c • contractZero N₀ a X := by
  ext q
  simp only [Finsupp.smul_apply, Pi.smul_apply, smul_eq_mul, contractZero_apply, Finset.mul_sum,
    mul_assoc]

private lemma eval_smul_left {d : ℕ} {R : Type*} [CommSemiring R]
    (c : R) (X : FinTensor d R) (y : Fin d → ℕ → R) :
    eval (c • X) y = c * eval X y := by
  classical
  have hSub : (c • X).support ⊆ X.support := Finsupp.support_smul
  rw [eval_eq_sum_of_support_subset (c • X) y X.support hSub, eval_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- Multilinear evaluation of `contractZero (n 0) a X` at $x'$ equals evaluation of $X$ at
`Fin.cons a x'`. -/
private lemma eval_contractZero {d : ℕ} {F : Type*} [CommSemiring F]
    {n : Fin (d + 1) → ℕ} (a : Fin (n 0) → F) (X : FinTensor (d + 1) F)
    (hX : ∀ p ∈ X.support, ∀ i, p i < n i)
    (x' : ∀ j : Fin d, Fin (n j.succ) → F) :
    eval (contractZero (n 0) a X) (extBoxVec (fun j ↦ n j.succ) x') =
      eval X (extBoxVec n (Fin.cons a x')) := by
  classical
  let Q : Finset (Fin d → ℕ) := X.support.image Fin.tail
  have hSuppC : (contractZero (n 0) a X).support ⊆ Q := Finsupp.support_onFinset_subset
  let P : Finset (Fin (d + 1) → ℕ) :=
    ((Finset.univ : Finset (Fin (n 0))) ×ˢ Q).image
      (fun kq ↦ Fin.cons (α := fun _ ↦ ℕ) kq.1.1 kq.2)
  have hSuppX : X.support ⊆ P := fun p hp ↦ by
    refine Finset.mem_image.mpr ⟨(⟨p 0, hX p hp 0⟩, Fin.tail p), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
    · exact Fin.cons_self_tail p
  rw [eval_eq_sum_of_support_subset _ _ Q hSuppC, eval_eq_sum_of_support_subset X _ P hSuppX]
  have hInj : Set.InjOn (fun kq : Fin (n 0) × (Fin d → ℕ) ↦
      Fin.cons (α := fun _ ↦ ℕ) kq.1.1 kq.2)
      (((Finset.univ : Finset (Fin (n 0))) ×ˢ Q : Finset _) : Set _) := by
    rintro ⟨k₁, q₁⟩ _ ⟨k₂, q₂⟩ _ hEq
    have hk : k₁ = k₂ := Fin.ext (by simpa using congrFun hEq 0)
    have hq : q₁ = q₂ := by
      have ht := congrArg Fin.tail hEq
      simpa using ht
    exact Prod.ext hk hq
  symm
  rw [Finset.sum_image hInj, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [contractZero_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.prod_univ_succ]
  have hHead : extBoxVec n (Fin.cons a x') 0 (Fin.cons (α := fun _ ↦ ℕ) k.1 q 0) = a k := by
    simp [extBoxVec, k.2]
  have hTail :
      (∏ j : Fin d, extBoxVec n (Fin.cons a x') j.succ
        (Fin.cons (α := fun _ ↦ ℕ) k.1 q j.succ)) =
      ∏ j : Fin d, extBoxVec (fun j ↦ n j.succ) x' j (q j) :=
    Finset.prod_congr rfl fun j _ ↦ by simp [extBoxVec]
  rw [hHead, hTail]
  ring

/-- A nonzero $1$-tensor over a finite field has `tensorBias` equal to $0$. -/
private lemma tensorBias_one_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {T : FinTensor 1 F} (hT : T ≠ 0) : tensorBias T = 0 := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hT
  let n := boxBound T
  have hn : ∀ p ∈ T.support, ∀ i, p i < n i := fun _ hp ↦ lt_boxBound_of_mem_support hp
  rw [tensorBias_eq_modeKernelProb 0 T hn, modeKernelProb_eq_set]
  have hEmp : modeKernelSet 0 n T = ∅ := by
    rw [modeKernelSet, Finset.filter_eq_empty_iff]
    intro x' _ hAll
    let k₀ : Fin (n 0) := ⟨p₀ 0, hn p₀ hp₀ 0⟩
    let a₀ : Fin (n 0) → F := fun k ↦ if k = k₀ then 1 else 0
    have hVal := hAll a₀
    rw [eval_def] at hVal
    have hSingle : (∑ p ∈ T.support, T p * ∏ i : Fin 1, modeInsertVec 0 n a₀ x' i (p i)) =
        T p₀ := by
      rw [Finset.sum_eq_single p₀]
      · rw [Fintype.prod_unique]
        have hp₀Lt : p₀ 0 < n 0 := hn p₀ hp₀ 0
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hp₀Lt, a₀, k₀]
      · intro p hp hne
        rw [Fintype.prod_unique]
        have hpLt : p 0 < n 0 := hn p hp 0
        have hkNe : (⟨p 0, hpLt⟩ : Fin (n 0)) ≠ k₀ := fun hkEq ↦ by
          apply hne
          ext i
          fin_cases i
          exact congrArg Fin.val hkEq
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hpLt, a₀, hkNe]
      · intro hAbs; exact absurd hp₀ hAbs
    rw [hSingle] at hVal
    exact Finsupp.mem_support_iff.mp hp₀ hVal
  rw [hEmp]
  simp

/-- Equivalence `(A × B) ≃ ∀ i : Fin (d + 1), Fin (n i) → F` via `Fin.cons` / `Fin.tail`. -/
private def consBoxEquiv {d : ℕ} {F : Type*} (n : Fin (d + 1) → ℕ) :
    (Fin (n 0) → F) × (∀ j : Fin d, Fin (n j.succ) → F) ≃
      (∀ i : Fin (d + 1), Fin (n i) → F) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := Fin.cons_self_tail x

/-- Decomposition of `tensorBias X` for a $(d+1)$-tensor $X$ ($d \ge 1$) as the uniform average over
$a \in F^{n_0}$ of `tensorBias (contractZero (n 0) a X)`. -/
private lemma tensorBias_succ_eq_avg_contractZero {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [Field F] [Fintype F] {n : Fin (d + 1) → ℕ} (X : FinTensor (d + 1) F)
    (hX : ∀ p ∈ X.support, ∀ i, p i < n i) :
    tensorBias X =
      ((Fintype.card (Fin (n 0) → F) : ℝ)⁻¹) *
        ∑ a : Fin (n 0) → F, tensorBias (contractZero (n 0) a X) := by
  let χ₀ := Classical.choose (exists_ne_one_addChar_complex (F := F))
  have hχ₀ : χ₀ ≠ 1 := Classical.choose_spec (exists_ne_one_addChar_complex (F := F))
  let n' : Fin d → ℕ := fun j ↦ n j.succ
  let A := Fin (n 0) → F
  let B := ∀ j : Fin d, Fin (n' j) → F
  have hCard : Fintype.card (∀ i : Fin (d + 1), Fin (n i) → F) =
      Fintype.card A * Fintype.card B := by
    rw [← Fintype.card_congr (consBoxEquiv (F := F) n), Fintype.card_prod]
  have hBiasEq : biasBox χ₀ n X =
      ((Fintype.card A : ℂ)⁻¹) * ∑ a : A, biasBox χ₀ n' (contractZero (n 0) a X) := by
    rw [biasBox_eq_extBoxVec, hCard]
    have hSum : ∑ x : (∀ i : Fin (d + 1), Fin (n i) → F), χ₀ (eval X (extBoxVec n x)) =
        ∑ a : A, ∑ x' : B, χ₀ (eval (contractZero (n 0) a X) (extBoxVec n' x')) := by
      calc ∑ x : (∀ i : Fin (d + 1), Fin (n i) → F), χ₀ (eval X (extBoxVec n x))
          = ∑ p : A × B, χ₀ (eval X (extBoxVec n (Fin.cons p.1 p.2))) :=
            (Fintype.sum_equiv (consBoxEquiv (F := F) n) _ _ (fun _ ↦ rfl)).symm
        _ = ∑ a : A, ∑ x' : B, χ₀ (eval X (extBoxVec n (Fin.cons a x'))) :=
            Fintype.sum_prod_type _
        _ = ∑ a : A, ∑ x' : B, χ₀ (eval (contractZero (n 0) a X) (extBoxVec n' x')) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x' _ ↦ by
              rw [eval_contractZero a X hX x']
    rw [hSum]
    simp only [biasBox_eq_extBoxVec, ← Finset.mul_sum]
    push_cast
    rw [mul_inv_rev, mul_comm ((Fintype.card B : ℂ)⁻¹), mul_assoc]
  have hComplex : (tensorBias X : ℂ) =
      (((Fintype.card A : ℝ)⁻¹ * ∑ a : A, tensorBias (contractZero (n 0) a X) : ℝ) : ℂ) := by
    rw [coe_tensorBias_eq_biasBox (by omega) hχ₀ X hX, hBiasEq]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (coe_tensorBias_eq_biasBox hd hχ₀ (contractZero (n 0) a X)
      (contractZero_support_lt a X hX)).symm
  exact Complex.ofReal_injective hComplex

/-- Key triangle-inequality step in Lovett's proof: for every fixed shift $z \in F^{n_0}$,
$\mathbb{E}_{a \in F^{n_0}} \mathrm{bias}((T + S)_a + S_z) \le \mathrm{bias}(T + S)$. -/
private lemma avg_tensorBias_contractZero_shift_le {d : ℕ} (hd : 1 ≤ d) {F : Type*}
    [Field F] [Fintype F] {n : Fin (d + 1) → ℕ} (U S : FinTensor (d + 1) F)
    (hU : ∀ p ∈ U.support, ∀ i, p i < n i)
    (hS : ∀ p ∈ S.support, ∀ i, p i < n i)
    (z : Fin (n 0) → F) :
    ((Fintype.card (Fin (n 0) → F) : ℝ)⁻¹) *
        ∑ a : Fin (n 0) → F, tensorBias (contractZero (n 0) a U + contractZero (n 0) z S) ≤
      tensorBias U := by
  classical
  let χ₀ := Classical.choose (exists_ne_one_addChar_complex (F := F))
  have hχ₀ : χ₀ ≠ 1 := Classical.choose_spec (exists_ne_one_addChar_complex (F := F))
  let n' : Fin d → ℕ := fun j ↦ n j.succ
  let A := Fin (n 0) → F
  let B := ∀ j : Fin d, Fin (n' j) → F
  let ind : B → ℝ := fun x' ↦
    if ∀ a : A, eval U (extBoxVec n (Fin.cons a x')) = 0 then 1 else 0
  have hInnerChar : ∀ x' : B,
      ((Fintype.card A : ℂ)⁻¹) * ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) =
        (ind x' : ℂ) := by
    intro x'
    let L : A →ₗ[F] F :=
      { toFun := fun a ↦ eval U (extBoxVec n (Fin.cons a x'))
        map_add' := fun a₁ a₂ ↦ by
          rw [← eval_contractZero (a₁ + a₂) U hU x', ← eval_contractZero a₁ U hU x',
            ← eval_contractZero a₂ U hU x', contractZero_add_vec, eval_add]
        map_smul' := fun c a ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← eval_contractZero (c • a) U hU x', ← eval_contractZero a U hU x',
            contractZero_smul_vec, eval_smul_left] }
    have hSumL : ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) =
        if ∀ a : A, eval U (extBoxVec n (Fin.cons a x')) = 0 then (Fintype.card A : ℂ) else 0 :=
      sum_addChar_comp_linearMap hχ₀ L
    have hANe : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hSumL]
    dsimp only [ind]
    split_ifs <;> simp [hANe]
  have hCard : Fintype.card (∀ i : Fin (d + 1), Fin (n i) → F) =
      Fintype.card A * Fintype.card B := by
    rw [← Fintype.card_congr (consBoxEquiv (F := F) n), Fintype.card_prod]
  have hUBias : tensorBias U = ((Fintype.card B : ℝ)⁻¹) * ∑ x' : B, ind x' := by
    have hC : (tensorBias U : ℂ) = (((Fintype.card B : ℝ)⁻¹ * ∑ x' : B, ind x' : ℝ) : ℂ) := by
      rw [coe_tensorBias_eq_biasBox (by omega) hχ₀ U hU, biasBox_eq_extBoxVec, hCard]
      have hSumU : ∑ x : (∀ i : Fin (d + 1), Fin (n i) → F), χ₀ (eval U (extBoxVec n x)) =
          ∑ x' : B, ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) := by
        calc ∑ x : (∀ i : Fin (d + 1), Fin (n i) → F), χ₀ (eval U (extBoxVec n x))
            = ∑ p : A × B, χ₀ (eval U (extBoxVec n (Fin.cons p.1 p.2))) :=
              (Fintype.sum_equiv (consBoxEquiv (F := F) n) _ _ (fun _ ↦ rfl)).symm
          _ = ∑ a : A, ∑ x' : B, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) :=
              Fintype.sum_prod_type _
          _ = ∑ x' : B, ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) := Finset.sum_comm
      rw [hSumU]
      have hPull : ((Fintype.card A * Fintype.card B : ℕ) : ℂ)⁻¹ *
          ∑ x' : B, ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) =
          ((Fintype.card B : ℂ)⁻¹) *
            ∑ x' : B, (((Fintype.card A : ℂ)⁻¹) *
              ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x')))) := by
        rw [← Finset.mul_sum]
        push_cast
        rw [mul_inv_rev, mul_assoc]
      rw [hPull]
      simp_rw [hInnerChar]
      push_cast
      rfl
    exact Complex.ofReal_injective hC
  let W : ℂ := ((Fintype.card A : ℂ)⁻¹) *
    ∑ a : A, biasBox χ₀ n' (contractZero (n 0) a U + contractZero (n 0) z S)
  have hLHS : ((Fintype.card A : ℝ)⁻¹) *
      ∑ a : A, tensorBias (contractZero (n 0) a U + contractZero (n 0) z S) = W.re := by
    have hC : ((((Fintype.card A : ℝ)⁻¹) *
        ∑ a : A, tensorBias (contractZero (n 0) a U + contractZero (n 0) z S) : ℝ) : ℂ) = W := by
      dsimp only [W]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hSuppSum : ∀ q ∈ (contractZero (n 0) a U + contractZero (n 0) z S).support,
          ∀ j : Fin d, q j < n' j := fun q hq j ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hq) with hqU | hqS
        · exact contractZero_support_lt a U hU q hqU j
        · exact contractZero_support_lt z S hS q hqS j
      exact coe_tensorBias_eq_biasBox hd hχ₀ _ hSuppSum
    rw [← hC, Complex.ofReal_re]
  have hWEq : W = ((Fintype.card B : ℂ)⁻¹) *
      ∑ x' : B, χ₀ (eval S (extBoxVec n (Fin.cons z x'))) * (ind x' : ℂ) := by
    dsimp only [W]
    simp only [biasBox_eq_extBoxVec, ← Finset.mul_sum]
    have hSwap : ∑ a : A, ∑ x' : B,
          χ₀ (eval (contractZero (n 0) a U + contractZero (n 0) z S) (extBoxVec n' x')) =
        ∑ x' : B, χ₀ (eval S (extBoxVec n (Fin.cons z x'))) *
          ∑ a : A, χ₀ (eval U (extBoxVec n (Fin.cons a x'))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [eval_add, eval_contractZero a U hU x', eval_contractZero z S hS x',
        χ₀.map_add_eq_mul, mul_comm]
    rw [← mul_assoc, mul_comm ((Fintype.card A : ℂ)⁻¹) ((Fintype.card B : ℂ)⁻¹), mul_assoc,
      hSwap, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [← hInnerChar x']
    ring
  rw [hLHS, hUBias]
  calc W.re ≤ ‖W‖ := Complex.re_le_norm W
    _ = ‖((Fintype.card B : ℂ)⁻¹) *
          ∑ x' : B, χ₀ (eval S (extBoxVec n (Fin.cons z x'))) * (ind x' : ℂ)‖ := by rw [hWEq]
    _ = ((Fintype.card B : ℝ)⁻¹) *
          ‖∑ x' : B, χ₀ (eval S (extBoxVec n (Fin.cons z x'))) * (ind x' : ℂ)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
    _ ≤ ((Fintype.card B : ℝ)⁻¹) *
          ∑ x' : B, ‖χ₀ (eval S (extBoxVec n (Fin.cons z x'))) * (ind x' : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ((Fintype.card B : ℝ)⁻¹) * ∑ x' : B, ind x' := by
        congr 1
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        have hIndNonneg : 0 ≤ ind x' := by dsimp only [ind]; split_ifs <;> norm_num
        rw [norm_mul, norm_addChar_apply, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hIndNonneg]

/-- **Lovett's Bias Super-Multiplicativity Theorem**: for every $d \ge 1$ and finite field $F$,
$\mathrm{bias}(T) \cdot \mathrm{bias}(S) \le \mathrm{bias}(T + S)$. -/
theorem tensorBias_mul_le_add {d : ℕ} (hd : 1 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T S : FinTensor d F) :
    tensorBias T * tensorBias S ≤ tensorBias (T + S) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  induction m with
  | zero =>
    by_cases hT : T = 0
    · subst hT
      simp
    · rw [tensorBias_one_of_ne_zero hT, zero_mul]
      exact tensorBias_nonneg (by omega) (T + S)
  | succ k ih =>
    let d' := k + 1
    have hd' : 1 ≤ d' := by omega
    let n : Fin (d' + 1) → ℕ := fun i ↦ max (boxBound T i) (boxBound S i)
    have hSuppT : ∀ p ∈ T.support, ∀ i, p i < n i := fun p hp i ↦
      Nat.lt_of_lt_of_le (lt_boxBound_of_mem_support hp i) (le_max_left _ _)
    have hSuppS : ∀ p ∈ S.support, ∀ i, p i < n i := fun p hp i ↦
      Nat.lt_of_lt_of_le (lt_boxBound_of_mem_support hp i) (le_max_right _ _)
    have hSuppTS : ∀ p ∈ (T + S).support, ∀ i, p i < n i := fun p hp i ↦ by
      classical
      rcases Finset.mem_union.mp (Finsupp.support_add hp) with hpT | hpS
      · exact hSuppT p hpT i
      · exact hSuppS p hpS i
    let A := Fin (n 0) → F
    rw [tensorBias_succ_eq_avg_contractZero hd' T hSuppT,
      tensorBias_succ_eq_avg_contractZero hd' S hSuppS]
    have hProdExpand :
        (((Fintype.card A : ℝ)⁻¹) * ∑ a : A, tensorBias (contractZero (n 0) a T)) *
          (((Fintype.card A : ℝ)⁻¹) * ∑ b : A, tensorBias (contractZero (n 0) b S)) =
        ((Fintype.card A : ℝ)⁻¹) * ((Fintype.card A : ℝ)⁻¹) *
          ∑ a : A, ∑ b : A,
            tensorBias (contractZero (n 0) a T) * tensorBias (contractZero (n 0) b S) := by
      have hMulSums : (∑ a : A, tensorBias (contractZero (n 0) a T)) *
          (∑ b : A, tensorBias (contractZero (n 0) b S)) =
          ∑ a : A, ∑ b : A,
            tensorBias (contractZero (n 0) a T) * tensorBias (contractZero (n 0) b S) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _
      rw [← hMulSums]
      ring
    rw [hProdExpand]
    have hStepIH : ∑ a : A, ∑ b : A,
          tensorBias (contractZero (n 0) a T) * tensorBias (contractZero (n 0) b S) ≤
        ∑ a : A, ∑ b : A,
          tensorBias (contractZero (n 0) a T + contractZero (n 0) b S) :=
      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ih (by omega) _ _
    have hShift : ∑ a : A, ∑ b : A,
          tensorBias (contractZero (n 0) a T + contractZero (n 0) b S) =
        ∑ z : A, ∑ a : A,
          tensorBias (contractZero (n 0) a (T + S) + contractZero (n 0) z S) := by
      have hInnerShift : ∀ a : A,
          ∑ b : A, tensorBias (contractZero (n 0) a T + contractZero (n 0) b S) =
          ∑ z : A, tensorBias (contractZero (n 0) a (T + S) + contractZero (n 0) z S) := fun a ↦ by
        refine (Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun z ↦ ?_)).symm
        have hz : (Equiv.addLeft a) z = a + z := rfl
        rw [hz, contractZero_add_vec, contractZero_add_tensor, add_assoc]
      simp_rw [hInnerShift]
      exact Finset.sum_comm
    calc ((Fintype.card A : ℝ)⁻¹) * ((Fintype.card A : ℝ)⁻¹) *
          ∑ a : A, ∑ b : A,
            tensorBias (contractZero (n 0) a T) * tensorBias (contractZero (n 0) b S)
        ≤ ((Fintype.card A : ℝ)⁻¹) * ((Fintype.card A : ℝ)⁻¹) *
          ∑ a : A, ∑ b : A,
            tensorBias (contractZero (n 0) a T + contractZero (n 0) b S) :=
          mul_le_mul_of_nonneg_left hStepIH (by positivity)
      _ = ((Fintype.card A : ℝ)⁻¹) *
          ∑ z : A, (((Fintype.card A : ℝ)⁻¹) *
            ∑ a : A, tensorBias (contractZero (n 0) a (T + S) + contractZero (n 0) z S)) := by
          rw [hShift, ← Finset.mul_sum, ← mul_assoc]
      _ ≤ ((Fintype.card A : ℝ)⁻¹) * ∑ _z : A, tensorBias (T + S) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_) (by positivity)
          exact avg_tensorBias_contractZero_shift_le hd' (T + S) S hSuppTS hSuppS z
      _ = tensorBias (T + S) := by simp

/-- **Lovett's Analytic-Rank Sub-Additivity Theorem**: for every $d \ge 2$ and finite field $F$,
$\mathrm{arank}(T + S) \le \mathrm{arank}(T) + \mathrm{arank}(S)$. -/
theorem analyticRank_add_le {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T S : FinTensor d F) :
    analyticRank (T + S) ≤ analyticRank T + analyticRank S := by
  have hb : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hPosT : 0 < tensorBias T := tensorBias_pos hd T
  have hPosS : 0 < tensorBias S := tensorBias_pos hd S
  have hLogLe : Real.logb (Fintype.card F) (tensorBias T * tensorBias S) ≤
      Real.logb (Fintype.card F) (tensorBias (T + S)) :=
    Real.logb_le_logb_of_le hb (mul_pos hPosT hPosS) (tensorBias_mul_le_add (by omega) T S)
  rw [Real.logb_mul hPosT.ne' hPosS.ne'] at hLogLe
  rw [analyticRank_def, analyticRank_def, analyticRank_def]
  linarith

end Subadditivity

/-! ### Mode-Slice Bound and Restriction Lipschitz Property -/

section SliceAndLipschitz

/-- For $d \ge 2$, every mode slice `slice T i u` has `tensorBias` at least $|F|^{-1}$. -/
theorem inv_card_le_tensorBias_slice {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (i : Fin d) (u : ℕ) :
    (Fintype.card F : ℝ)⁻¹ ≤ tensorBias (slice T i u) := by
  classical
  let j₀ : Fin d := if i.1 = 0 then ⟨1, hd⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i := by
    intro hEq
    have hVal : j₀.1 = i.1 := congrArg Fin.val hEq
    by_cases h0 : i.1 = 0
    · simp [j₀, h0] at hVal
    · simp [j₀, h0] at hVal; omega
  let n : Fin d → ℕ := fun k ↦ max (boxBound T k) (u + 1)
  have hnSlice : ∀ p ∈ (slice T i u).support, ∀ k, p k < n k := fun p hp k ↦ by
    have hTp : p ∈ T.support := by
      rw [Finsupp.mem_support_iff] at hp ⊢
      intro h0
      apply hp
      simp [h0]
    exact Nat.lt_of_lt_of_le (lt_boxBound_of_mem_support hTp k) (le_max_left _ _)
  have huLt : u < n i := Nat.lt_of_lt_of_le (Nat.lt_succ_self u) (le_max_right _ _)
  let i' : {k : Fin d // k ≠ j₀} := ⟨i, hj₀.symm⟩
  let u' : Fin (n i'.1) := ⟨u, huLt⟩
  let B := OtherModes d j₀ n F
  rw [tensorBias_eq_modeKernelProb j₀ (slice T i u) hnSlice, modeKernelProb_eq_set]
  have hSub : Finset.univ.filter (fun x' : B ↦ x' i' u' = 0) ⊆
      modeKernelSet j₀ n (slice T i u) := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, modeKernelSet] at hx' ⊢
    intro a
    rw [eval_def]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpi : p i = u := by
      by_contra hne
      have hZero : slice T i u p = 0 := by simp [hne]
      exact Finsupp.mem_support_iff.mp hp hZero
    have hProdZero : (∏ k : Fin d, modeInsertVec j₀ n a x' k (p k)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      subst hpi
      simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, hj₀.symm, huLt, i', u', hx']
    rw [hProdZero, mul_zero]
  let Rest := ({m : Fin (n i'.1) // m ≠ u'} → F) ×
    (∀ k : {k : {k : Fin d // k ≠ j₀} // k ≠ i'}, Fin (n k.1.1) → F)
  let eSplit : B ≃ F × Rest :=
    (Equiv.piSplitAt i' (fun k : {k : Fin d // k ≠ j₀} ↦ Fin (n k.1) → F)).trans
      (((Equiv.funSplitAt u' F).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  have heSplitFst : ∀ x' : B, (eSplit x').1 = x' i' u' := fun _ ↦ rfl
  have hCardB : Fintype.card B = Fintype.card F * Fintype.card Rest := by
    rw [Fintype.card_congr eSplit, Fintype.card_prod]
  have hCardFilter : (Finset.univ.filter (fun x' : B ↦ x' i' u' = 0)).card =
      Fintype.card Rest := by
    refine Finset.card_bij (fun x' _ ↦ (eSplit x').2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : (eSplit x₁).1 = 0 := by rw [heSplitFst]; exact (Finset.mem_filter.mp hx₁).2
      have h2 : (eSplit x₂).1 = 0 := by rw [heSplitFst]; exact (Finset.mem_filter.mp hx₂).2
      exact eSplit.injective (Prod.ext (h1.trans h2.symm) hEq)
    · intro r _
      refine ⟨eSplit.symm (0, r), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← heSplitFst (eSplit.symm (0, r)), Equiv.apply_symm_apply]
  have hLe : ((Finset.univ.filter (fun x' : B ↦ x' i' u' = 0)).card : ℝ) ≤
      ((modeKernelSet j₀ n (slice T i u)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hSub
  have hRestPos : (0 : ℝ) < Fintype.card Rest := Nat.cast_pos.mpr Fintype.card_pos
  have hFPos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card F : ℝ)⁻¹
      = (((Fintype.card F * Fintype.card Rest : ℕ) : ℝ)⁻¹) * (Fintype.card Rest : ℝ) := by
        push_cast
        field_simp [hFPos.ne', hRestPos.ne']
    _ = (Fintype.card B : ℝ)⁻¹ *
          ((Finset.univ.filter (fun x' : B ↦ x' i' u' = 0)).card : ℝ) := by
        rw [hCardB, hCardFilter]
    _ ≤ (Fintype.card B : ℝ)⁻¹ * ((modeKernelSet j₀ n (slice T i u)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hLe (by positivity)

/-- For $d \ge 2$, every mode slice `slice T i u` has analytic rank at most $1$. -/
theorem analyticRank_slice_le_one {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (i : Fin d) (u : ℕ) :
    analyticRank (slice T i u) ≤ 1 := by
  have hb : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hPos : (0 : ℝ) < (Fintype.card F : ℝ)⁻¹ := inv_pos.mpr (by linarith)
  have hLogLe : Real.logb (Fintype.card F) ((Fintype.card F : ℝ)⁻¹) ≤
      Real.logb (Fintype.card F) (tensorBias (slice T i u)) :=
    Real.logb_le_logb_of_le hb hPos (inv_card_le_tensorBias_slice hd T i u)
  rw [Real.logb_inv, Real.logb_self_eq_one hb] at hLogLe
  rw [analyticRank_def]
  linarith

/-- **Restriction Lipschitz Property for Analytic Rank**: for $d \ge 2$ and all finite coordinate
sets $I_i \subseteq J_i$,
$\mathrm{arank}(T|_J) \le \mathrm{arank}(T|_I) + \sum_{i=0}^{d-1} |J_i \setminus I_i|$. -/
theorem analyticRank_restrict_lipschitz {d : ℕ} (hd : 2 ≤ d) {F : Type*} [Field F] [Fintype F]
    (T : FinTensor d F) (I J : Fin d → Finset ℕ) (hIJ : ∀ i, I i ⊆ J i) :
    analyticRank (restrict T (fun i ↦ (J i : Set ℕ))) ≤
      analyticRank (restrict T (fun i ↦ (I i : Set ℕ))) + ∑ i : Fin d, ((J i \ I i).card : ℝ) :=
  restrict_lipschitz_of_subadd_of_slice_le_one analyticRank
    (analyticRank_add_le hd) (analyticRank_slice_le_one hd) T I J hIJ

end SliceAndLipschitz

/-! ### Diagonal $2$-Tensor Formula and Concrete $\mathbb{Z}/2\mathbb{Z}$ Benchmarks -/

section DiagonalBenchmarks

/-- Over any finite field $F$, the $n$-element diagonal $2$-tensor `diagFinTensor 2 n F` has
`tensorBias` equal to $|F|^{-n}$. -/
theorem tensorBias_diagFinTensor_two {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    tensorBias (diagFinTensor 2 n F) = ((Fintype.card F : ℝ) ^ n)⁻¹ := by
  classical
  let m : Fin 2 → ℕ := fun _ ↦ n
  have hm : ∀ p ∈ (diagFinTensor 2 n F).support, ∀ i : Fin 2, p i < m i := fun p hp i ↦ by
    have hNe : diagFinTensor 2 n F p ≠ 0 := Finsupp.mem_support_iff.mp hp
    rw [diagFinTensor_apply] at hNe
    by_contra hNotLt
    apply hNe
    rw [ite_eq_right_iff]
    exact fun hBoth ↦ absurd (hBoth.1 i) hNotLt
  rw [tensorBias_eq_modeKernelProb 0 (diagFinTensor 2 n F) hm, modeKernelProb_eq_set]
  let B := OtherModes 2 0 m F
  let j₁ : {j : Fin 2 // j ≠ 0} := ⟨1, by decide⟩
  have hj₁Unique : ∀ u : {j : Fin 2 // j ≠ 0}, u = j₁ := fun ⟨j, hj⟩ ↦ by
    apply Subtype.ext
    apply Fin.ext
    have hjLt := j.2
    have hjNe : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
    change j.1 = 1
    omega
  have hBCard : Fintype.card B = Fintype.card F ^ n := by
    have hEquiv : B ≃ (Fin n → F) :=
      { toFun := fun x' ↦ x' j₁
        invFun := fun v _ ↦ v
        left_inv := fun x' ↦ by ext u k; rw [hj₁Unique u]
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hEquiv, Fintype.card_fun, Fintype.card_fin]
  have hSingleton : modeKernelSet 0 m (diagFinTensor 2 n F) = {0} := by
    ext x'
    simp only [modeKernelSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hAll
      by_contra hx'Ne
      have hEx : ∃ k₀ : Fin n, x' j₁ k₀ ≠ 0 := by
        by_contra hZero
        push Not at hZero
        apply hx'Ne
        ext u k
        rw [hj₁Unique u]
        exact hZero k
      obtain ⟨k₀, hk₀⟩ := hEx
      let a₀ : Fin n → F := fun k ↦ if k = k₀ then 1 else 0
      have hVal := hAll a₀
      let p₀ : Fin 2 → ℕ := fun _ ↦ k₀.1
      have hp₀Mem : p₀ ∈ (diagFinTensor 2 n F).support := by
        rw [Finsupp.mem_support_iff, diagFinTensor_apply]
        have hCond : (∀ i : Fin 2, p₀ i < n) ∧ (∀ i j : Fin 2, p₀ i = p₀ j) :=
          ⟨fun _ ↦ k₀.2, fun _ _ ↦ rfl⟩
        rw [ite_eq_left_iff.mpr (fun hAbs ↦ absurd hCond hAbs)]
        exact one_ne_zero
      rw [eval_def] at hVal
      have hSingle : (∑ p ∈ (diagFinTensor 2 n F).support,
          diagFinTensor 2 n F p * ∏ i : Fin 2, modeInsertVec 0 m a₀ x' i (p i)) = x' j₁ k₀ := by
        rw [Finset.sum_eq_single p₀]
        · rw [diagFinTensor_apply]
          have hCond : (∀ i : Fin 2, p₀ i < n) ∧ (∀ i j : Fin 2, p₀ i = p₀ j) :=
            ⟨fun _ ↦ k₀.2, fun _ _ ↦ rfl⟩
          rw [ite_eq_left_iff.mpr (fun hAbs ↦ absurd hCond hAbs), one_mul, Fin.prod_univ_two]
          simp [p₀, m, k₀.2, modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, a₀, j₁]
        · intro p _ hne
          rw [diagFinTensor_apply]
          split_ifs with hCond
          · rw [one_mul, Fin.prod_univ_two]
            have hp0Lt : p 0 < n := hCond.1 0
            have hkNe : (⟨p 0, hp0Lt⟩ : Fin n) ≠ k₀ := fun hkEq ↦ by
              apply hne
              ext i
              rw [hCond.2 i 0]
              exact congrArg Fin.val hkEq
            simp [m, hp0Lt, modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply, a₀, hkNe]
          · simp
        · intro hAbs; exact absurd hp₀Mem hAbs
      rw [hSingle] at hVal
      exact hk₀ hVal
    · rintro rfl a
      rw [eval_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hFac1 : modeInsertVec 0 m a 0 1 (p 1) = 0 := by
        simp [modeInsertVec, extBoxVec, Equiv.piSplitAt_symm_apply]
      rw [Fin.prod_univ_two, hFac1, mul_zero, mul_zero]
  rw [hBCard, hSingleton]
  simp

/-- Over any finite field $F$, the $n$-element diagonal $2$-tensor `diagFinTensor 2 n F` has
analytic rank equal to $n$. -/
theorem analyticRank_diagFinTensor_two {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    analyticRank (diagFinTensor 2 n F) = n := by
  have hb : (1 : ℝ) < Fintype.card F := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [analyticRank_def, tensorBias_diagFinTensor_two, Real.logb_inv, neg_neg, Real.logb_pow,
    Real.logb_self_eq_one hb, mul_one]

/-- Slicing mode $0$ of `diagFinTensor 2 2 R` at coordinate $0$ yields `diagFinTensor 2 1 R`. -/
private lemma slice_diagFinTensor_two_two_zero {R : Type*} [Semiring R] :
    slice (diagFinTensor 2 2 R) 0 0 = diagFinTensor 2 1 R := by
  ext p
  rw [slice_apply, diagFinTensor_apply, diagFinTensor_apply]
  have hIff : (p 0 = 0 ∧ ((∀ i : Fin 2, p i < 2) ∧ ∀ i j : Fin 2, p i = p j)) ↔
      ((∀ i : Fin 2, p i < 1) ∧ ∀ i j : Fin 2, p i = p j) := by
    constructor
    · rintro ⟨hp0, _, hEq⟩
      refine ⟨fun i ↦ ?_, hEq⟩
      rw [hEq i 0, hp0]
      exact Nat.zero_lt_one
    · rintro ⟨hLt1, hEq⟩
      have hp0 : p 0 = 0 := Nat.lt_one_iff.mp (hLt1 0)
      exact ⟨hp0, fun i ↦ Nat.lt_trans (hLt1 i) one_lt_two, hEq⟩
  split_ifs <;> tauto

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the $2 \times 2$ diagonal $2$-tensor has `tensorBias` equal to
$1/4$. -/
theorem tensorBias_diagFinTensor_two_zmod2 :
    tensorBias (diagFinTensor 2 2 (ZMod 2)) = 1 / 4 := by
  rw [tensorBias_diagFinTensor_two, ZMod.card 2]
  norm_num

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the $2 \times 2$ diagonal $2$-tensor has `analyticRank` equal to
$2$. -/
theorem analyticRank_diagFinTensor_two_zmod2 :
    analyticRank (diagFinTensor 2 2 (ZMod 2)) = 2 := by
  simpa using analyticRank_diagFinTensor_two (F := ZMod 2) 2

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the $(0, 0)$-slice of `diagFinTensor 2 2 (ZMod 2)` has
`tensorBias` equal to $1/2$. -/
theorem tensorBias_slice_diagFinTensor_two_zmod2 :
    tensorBias (slice (diagFinTensor 2 2 (ZMod 2)) 0 0) = 1 / 2 := by
  rw [slice_diagFinTensor_two_two_zero, tensorBias_diagFinTensor_two, ZMod.card 2]
  norm_num

/-- Over $\mathbb{Z}/2\mathbb{Z}$, the $(0, 0)$-slice of `diagFinTensor 2 2 (ZMod 2)` has
`analyticRank` equal to $1$. -/
theorem analyticRank_slice_diagFinTensor_two_zmod2 :
    analyticRank (slice (diagFinTensor 2 2 (ZMod 2)) 0 0) = 1 := by
  rw [slice_diagFinTensor_two_two_zero]
  simpa using analyticRank_diagFinTensor_two (F := ZMod 2) 1

end DiagonalBenchmarks

end PaperLib.TensorRank
