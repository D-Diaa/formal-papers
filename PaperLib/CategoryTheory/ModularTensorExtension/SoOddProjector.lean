/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddVector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Pole-Free Exterior Projectors on $S^{\otimes 2}$

This file proves `exists_soOddExtProj_reg`: for every rank $r \ge 2$ and positive integer level
$k \ge 1$, all $r + 1$ exterior projectors $P_{\Lambda^j}$ ($0 \le j \le r$) on $S^{\otimes 2}$
admit pole-free lifts over `SoOddRegAt (soOddRootVal r k)`.

The proof first establishes pole-freeness of $P_{\Lambda^1}$ via the explicit highest/lowest
weight vectors and nondegenerate invariant pairing from `SoOddVector.lean` together with the
irreducibility of the reduced module `soOddReduce (soOddRootVal r k) (W_ext 1)`. It then
separates all $r + 1$ exterior summands via regular Lagrange interpolation using the open Hopf
operator of $S$ (when $k = 1$) or $V(\Lambda^1)$ (when $k \ge 2$).
-/

@[expose] public section

namespace CategoryTheory

open scoped Matrix Kronecker

section PoleFreeExterior

/-- Chain step index $0, 1, \dots, r-1, r-1, r-2, \dots, 0$ traversing the $2r+1$ weights of
$V(\Lambda^1)$. -/
private def ext1StepIdx (r : ℕ) (t : Fin (2 * r)) : Fin r :=
  if h : t.1 < r then ⟨t.1, h⟩ else ⟨2 * r - 1 - t.1, by omega⟩

/-- Expected weight at position `t` along the $V(\Lambda^1)$ weight chain. -/
private def ext1ChainWt (r t : ℕ) (a : Fin r) : ℤ :=
  if t < r then if a.1 = t then 2 else 0
  else if t = r then 0
  else if a.1 = 2 * r - t then -2 else 0

private lemma ext1ChainWt_step {r : ℕ} (t : ℕ) (ht : t < 2 * r) :
    ext1ChainWt r (t + 1) + soOddSimpleRoot r (ext1StepIdx r ⟨t, ht⟩) = ext1ChainWt r t := by
  ext a
  simp only [Pi.add_apply, ext1ChainWt, ext1StepIdx, soOddSimpleRoot_apply]
  by_cases hlt : t < r
  · simp only [hlt, ↓reduceDIte, ↓reduceIte]
    by_cases hlast : t + 1 < r
    · simp only [hlast, ↓reduceIte]
      split_ifs <;> omega
    · have htr : t + 1 = r := by omega
      simp only [htr, lt_irrefl, ↓reduceIte]
      split_ifs <;> omega
  · have hlt' : ¬(t + 1 < r) := by omega
    have hne' : ¬(t + 1 = r) := by omega
    simp only [hlt, hlt', hne', ↓reduceDIte, ↓reduceIte]
    by_cases htr : t = r
    · simp only [htr, ↓reduceIte]
      split_ifs <;> omega
    · have hgt : 2 * r - 1 - t + 1 < r := by omega
      simp only [htr, hgt, ↓reduceIte]
      split_ifs <;> omega

private lemma ext1ChainWt_injective {r : ℕ} :
    Function.Injective (fun t : Fin (2 * r + 1) ↦ ext1ChainWt r t.1) := by
  intro t₁ t₂ h
  ext
  by_cases h1 : t₁.1 < r
  · have ha := congrFun h ⟨t₁.1, h1⟩
    simp only [ext1ChainWt, h1, ↓reduceIte] at ha
    split_ifs at ha <;> omega
  · by_cases h1' : t₁.1 = r
    · by_cases h2 : t₂.1 < r
      · have ha := congrFun h ⟨t₂.1, h2⟩
        simp [ext1ChainWt, h1', h2] at ha
      · by_cases h2' : t₂.1 = r
        · omega
        · have ha := congrFun h ⟨2 * r - t₂.1, by omega⟩
          simp [ext1ChainWt, h1', h2, h2'] at ha
    · have ha := congrFun h ⟨2 * r - t₁.1, by omega⟩
      simp only [ext1ChainWt, h1, h1', ↓reduceIte] at ha
      by_cases h2 : t₂.1 < r
      · simp only [h2, ↓reduceIte] at ha; split_ifs at ha
      · by_cases h2' : t₂.1 = r
        · simp [h2'] at ha
        · simp only [h2, h2', ↓reduceIte] at ha; split_ifs at ha; omega

/-- Chain of $2r + 1$ weight vectors spanning the reduced module `soOddReduce s₀ (W_ext 1)`. -/
private noncomputable def ext1VecChain (r : ℕ) (hr : 1 ≤ r) (s : ℂˣ) :
    ℕ → ((Fin 2 → Fin r → Bool) → ℂ)
  | 0 => soOddVecHw r hr s
  | t + 1 =>
    if h : t < 2 * r then
      (SoOddQMod.spinorPow r ℂ s 2).fOp (ext1StepIdx r ⟨t, h⟩) *ᵥ ext1VecChain r hr s t
    else 0

private lemma ext1VecChain_wt {r : ℕ} (hr : 1 ≤ r) (s : ℂˣ) :
    ∀ t ≤ 2 * r, ∀ x, ext1VecChain r hr s t x ≠ 0 →
      (SoOddQMod.spinorPow r ℂ s 2).wt x = ext1ChainWt r t := by
  intro t ht
  induction t with
  | zero =>
    intro x hx
    have hhw := (soOddVecHw_isHW hr s).1 x hx
    rw [hhw]
    ext a
    have hr0 : 0 < r := by omega
    simp only [soOddExtWt_apply, ext1ChainWt, hr0, ↓reduceIte]
    have hiff : a.1 < 1 ↔ a.1 = 0 := by omega
    simp [hiff]
  | succ t ih =>
    intro x hx
    have hlt : t < 2 * r := by omega
    simp only [ext1VecChain, hlt, ↓reduceDIte, Matrix.mulVec, dotProduct] at hx
    obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hf := (SoOddQMod.spinorPow r ℂ s 2).fOp_wt (ext1StepIdx r ⟨t, hlt⟩) x y
      (left_ne_zero_of_mul hy)
    have hwy := ih (by omega) y (right_ne_zero_of_mul hy)
    rw [hwy] at hf
    have hstep := ext1ChainWt_step (r := r) t hlt
    ext a
    have h1 := congrFun hf a
    have h2 := congrFun hstep a
    simp only [Pi.add_apply] at h1 h2
    omega

private lemma spinorPow2_wt_abs_le_two {r : ℕ} {R : Type*} [CommRing R] (s : Rˣ)
    (x : Fin 2 → Fin r → Bool) (a : Fin r) :
    -2 ≤ (SoOddQMod.spinorPow r R s 2).wt x a ∧ (SoOddQMod.spinorPow r R s 2).wt x a ≤ 2 := by
  simp only [SoOddQMod.spinorPow_wt, Fin.sum_univ_two, Pi.add_apply, spinorWt_apply]
  cases x 0 a <;> cases x 1 a <;> omega

private lemma ext1VecChain_eOp_zero_of_ne {r : ℕ} (hr : 1 ≤ r) (s : ℂˣ)
    {t : ℕ} (ht : t < 2 * r) (hne : t ≠ r) :
    (SoOddQMod.spinorPow r ℂ s 2).eOp (ext1StepIdx r ⟨t, ht⟩) *ᵥ
      ext1VecChain r hr s t = 0 := by
  let M_C := SoOddQMod.spinorPow r ℂ s 2
  ext y
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_contra hnz
  have he := M_C.eOp_wt (ext1StepIdx r ⟨t, ht⟩) y x (left_ne_zero_of_mul hnz)
  have hwx := ext1VecChain_wt hr s t (by omega) x (right_ne_zero_of_mul hnz)
  rw [hwx] at he
  by_cases hlt : t < r
  · have hbound := spinorPow2_wt_abs_le_two s y ⟨t, hlt⟩
    have ha := congrFun he ⟨t, hlt⟩
    dsimp only [M_C] at ha
    simp only [Pi.add_apply, ext1ChainWt, hlt, ext1StepIdx, soOddSimpleRoot_apply, ↓reduceDIte,
      ↓reduceIte] at ha
    split_ifs at ha <;> omega
  · have hidx : 2 * r - t < r := by omega
    have hbound := spinorPow2_wt_abs_le_two s y ⟨2 * r - t, hidx⟩
    have ha := congrFun he ⟨2 * r - t, hidx⟩
    dsimp only [M_C] at ha
    have hlt_idx : 2 * r - 1 - t + 1 < r := by omega
    simp only [Pi.add_apply, ext1ChainWt, hlt, hne, ext1StepIdx, soOddSimpleRoot_apply, hlt_idx,
      ↓reduceDIte, ↓reduceIte] at ha
    split_ifs at ha <;> omega

private lemma ext1VecChain_eOp_step {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (t : ℕ) (ht : t < 2 * r) :
    ∃ c : ℂ, c ≠ 0 ∧
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) 2).eOp (ext1StepIdx r ⟨t, ht⟩) *ᵥ
        ext1VecChain r (by omega) (soOddRootUnit r k) (t + 1) =
      c • ext1VecChain r (by omega) (soOddRootUnit r k) t := by
  let s₀ := soOddRootUnit r k
  let hr1 : 1 ≤ r := by omega
  let M_C := SoOddQMod.spinorPow r ℂ s₀ 2
  have hq2_ne : qInt (s₀ ^ 2) 2 ≠ 0 := by
    have hq2 :
        qInt (s₀ ^ 2) 2 = (((s₀ ^ 2 : ℂˣ) : ℂ) + (((s₀ ^ 2)⁻¹ : ℂˣ) : ℂ)) := by
      change qNat (s₀ ^ 2) 2 = _
      simp [qNat_succ]
    rw [hq2]
    have hm_ge : 4 ≤ soOddLevelM r k := by rw [soOddLevelM_def]; omega
    have hcos : ((s₀ ^ 2 : ℂˣ) : ℂ) + (((s₀ ^ 2)⁻¹ : ℂˣ) : ℂ) =
        ((2 * Real.cos (Real.pi / (2 * (soOddLevelM r k : ℝ))) : ℝ) : ℂ) := by
      have hp1 : ((s₀ ^ 2 : ℂˣ) : ℂ) =
          Complex.exp (Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ))) := by
        have h := soOddRootUnit_zpow r k 2
        have hsq : ((s₀ ^ 2 : ℂˣ) : ℂ) = ((s₀ ^ (2 : ℤ) : ℂˣ) : ℂ) := by norm_cast
        rw [hsq, h]; congr 1; ring
      have hp2 : (((s₀ ^ 2)⁻¹ : ℂˣ) : ℂ) =
          Complex.exp (-(Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ)))) := by
        have h := soOddRootUnit_zpow r k (-2)
        have hsq : (s₀ ^ 2)⁻¹ = s₀ ^ (-2 : ℤ) := by rw [zpow_neg]; norm_cast
        rw [hsq, h]; congr 1; push_cast; ring
      rw [hp1, hp2, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
      have h1 : Real.pi * Complex.I / (2 * (soOddLevelM r k : ℂ)) =
          ((Real.pi / (2 * (soOddLevelM r k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : -(((Real.pi / (2 * (soOddLevelM r k : ℝ)) : ℝ) : ℂ) * Complex.I) =
          -((Real.pi / (2 * (soOddLevelM r k : ℝ)) : ℝ) : ℂ) * Complex.I := by ring
      rw [h1, h2]; ring
    rw [hcos, Complex.ofReal_ne_zero]
    have hmR : (4 : ℝ) ≤ (soOddLevelM r k : ℝ) := by exact_mod_cast hm_ge
    have harg_pos : 0 < Real.pi / (2 * (soOddLevelM r k : ℝ)) :=
      div_pos Real.pi_pos (by linarith)
    have harg_lt : Real.pi / (2 * (soOddLevelM r k : ℝ)) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hpos : 0 < Real.cos (Real.pi / (2 * (soOddLevelM r k : ℝ))) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, harg_lt⟩
    linarith
  have hcomm_apply : ∀ (i : Fin r) (v : (Fin 2 → Fin r → Bool) → ℂ) (w : Fin r → ℤ),
      (∀ x, v x ≠ 0 → M_C.wt x = w) →
      M_C.eOp i *ᵥ (M_C.fOp i *ᵥ v) =
        M_C.fOp i *ᵥ (M_C.eOp i *ᵥ v) +
          qInt (soOddQi r s₀ i) (soOddCoroot r i w) • v := fun i v w hvw ↦ by
    have h := M_C.comm_eq i i
    simp only [↓reduceIte] at h
    have heq : M_C.eOp i * M_C.fOp i =
        M_C.fOp i * M_C.eOp i +
          Matrix.diagonal (fun x ↦ qInt (soOddQi r s₀ i) (soOddCoroot r i (M_C.wt x))) := by
      rw [← h]; abel
    rw [Matrix.mulVec_mulVec, heq, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
    congr 1
    ext x
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hvx : v x = 0
    · simp [hvx]
    · rw [hvw x hvx]
  have hstep_rsub1 :
      M_C.eOp (ext1StepIdx r ⟨r - 1, by omega⟩) *ᵥ
        ext1VecChain r hr1 s₀ r =
      qInt (s₀ ^ 2) 2 • ext1VecChain r hr1 s₀ (r - 1) := by
    have hlast : ext1StepIdx r ⟨r - 1, by omega⟩ = ⟨r - 1, by omega⟩ := by
      simp [ext1StepIdx, show r - 1 < r by omega]
    have hchain : ext1VecChain r hr1 s₀ r =
        M_C.fOp (ext1StepIdx r ⟨r - 1, by omega⟩) *ᵥ ext1VecChain r hr1 s₀ (r - 1) := by
      have hrr : r = (r - 1) + 1 := by omega
      conv_lhs => arg 4; rw [hrr]
      simp [ext1VecChain, show r - 1 < 2 * r by omega]; rfl
    rw [hchain, hcomm_apply _ _ (ext1ChainWt r (r - 1))
      (ext1VecChain_wt hr1 s₀ (r - 1) (by omega)),
      ext1VecChain_eOp_zero_of_ne hr1 s₀ (by omega) (by omega), Matrix.mulVec_zero, zero_add]
    have hqi : soOddQi r s₀ (ext1StepIdx r ⟨r - 1, by omega⟩) = s₀ ^ 2 := by
      rw [hlast, soOddQi_apply]; simp [show ¬(r - 1 + 1 < r) by omega]
    have hcor :
        soOddCoroot r (ext1StepIdx r ⟨r - 1, by omega⟩) (ext1ChainWt r (r - 1)) = 2 := by
      rw [hlast, soOddCoroot_apply]
      simp [show ¬(r - 1 + 1 < r) by omega, ext1ChainWt, show r - 1 < r by omega]
    rw [hqi, hcor]
  by_cases h1 : t < r - 1
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [ext1VecChain, ht, ↓reduceDIte]
    rw [hcomm_apply _ _ (ext1ChainWt r t) (ext1VecChain_wt hr1 s₀ t (by omega)),
      ext1VecChain_eOp_zero_of_ne hr1 s₀ ht (by omega), Matrix.mulVec_zero, zero_add]
    have hcor : soOddCoroot r (ext1StepIdx r ⟨t, ht⟩) (ext1ChainWt r t) = 1 := by
      have hidx : ext1StepIdx r ⟨t, ht⟩ = ⟨t, by omega⟩ := by
        simp [ext1StepIdx, show t < r by omega]
      rw [hidx, soOddCoroot_apply]
      simp [show t + 1 < r by omega, ext1ChainWt, show t < r by omega]
    rw [hcor, qInt_one]
  · by_cases h2 : t = r - 1
    · subst t
      have hrr : r - 1 + 1 = r := by omega
      refine ⟨qInt (s₀ ^ 2) 2, hq2_ne, ?_⟩
      simpa [hrr] using hstep_rsub1
    · by_cases h3 : t = r
      · subst t
        refine ⟨qInt (s₀ ^ 2) 2, hq2_ne, ?_⟩
        simp only [ext1VecChain, ht, ↓reduceDIte]
        rw [hcomm_apply _ _ (ext1ChainWt r r) (ext1VecChain_wt hr1 s₀ r (by omega))]
        have hcor : soOddCoroot r (ext1StepIdx r ⟨r, ht⟩) (ext1ChainWt r r) = 0 := by
          rw [soOddCoroot_apply]
          split_ifs <;> simp [ext1ChainWt]
        rw [hcor, qInt_zero, zero_smul, add_zero]
        have hidx_eq : ext1StepIdx r ⟨r, ht⟩ = ext1StepIdx r ⟨r - 1, by omega⟩ := by
          ext; simp [ext1StepIdx, show r - 1 < r by omega]; omega
        have hchain : ext1VecChain r hr1 s₀ r =
            M_C.fOp (ext1StepIdx r ⟨r - 1, by omega⟩) *ᵥ ext1VecChain r hr1 s₀ (r - 1) := by
          have hrr : r = (r - 1) + 1 := by omega
          conv_lhs => arg 4; rw [hrr]
          simp [ext1VecChain, show r - 1 < 2 * r by omega]; rfl
        rw [hidx_eq, hstep_rsub1, Matrix.mulVec_smul, ← hchain]
      · refine ⟨1, one_ne_zero, ?_⟩
        simp only [ext1VecChain, ht, ↓reduceDIte]
        rw [hcomm_apply _ _ (ext1ChainWt r t) (ext1VecChain_wt hr1 s₀ t (by omega)),
          ext1VecChain_eOp_zero_of_ne hr1 s₀ ht h3, Matrix.mulVec_zero, zero_add]
        have hcor : soOddCoroot r (ext1StepIdx r ⟨t, ht⟩) (ext1ChainWt r t) = 1 := by
          have hlt_r : ¬(t < r) := by omega
          have hidx : ext1StepIdx r ⟨t, ht⟩ = ⟨2 * r - 1 - t, by omega⟩ := by
            simp [ext1StepIdx, hlt_r]
          rw [hidx, soOddCoroot_apply]
          have hlt1 : 2 * r - t < r := by omega
          have hne_i : 2 * r - 1 - t ≠ 2 * r - t := by omega
          have heq_i : 2 * r - 1 - t + 1 = 2 * r - t := by omega
          simp [ext1ChainWt, hlt_r, h3, hne_i, heq_i, hlt1]
        rw [hcor, qInt_one]

private lemma sum_mulVec {ι α β R : Type*} [Fintype β] [CommSemiring R]
    (s : Finset ι) (A : ι → Matrix α β R) (v : β → R) :
    (∑ i ∈ s, A i) *ᵥ v = ∑ i ∈ s, A i *ᵥ v := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Pole-freeness of the vector-representation projector $P_{\Lambda^1}$ at
`soOddRootVal r k`. -/
private theorem exists_soOddExtProj_one_reg {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (W : Fin (r + 1) → Submodule (RatFunc ℂ) ((Fin 2 → Fin r → Bool) → RatFunc ℂ))
    (P : Fin (r + 1) → SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)
      (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2))
    (hW_irr : ∀ j, IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)
      (W j))
    (hW_hw : ∀ j, ∃ u ∈ W j, u ≠ 0 ∧
      IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (soOddExtWt r j) u)
    (hW_fin : ∀ j, Module.finrank (RatFunc ℂ) (W j) = Nat.choose (2 * r + 1) j.1)
    (hP_tr : ∀ j, Matrix.trace (P j).toMatrix = (Nat.choose (2 * r + 1) j.1 : RatFunc ℂ))
    (hP_idem : ∀ j, (P j).comp (P j) = P j)
    (hP_mem : ∀ j u, (P j).toMatrix *ᵥ u ∈ W j)
    (hP_id : ∀ j, ∀ u ∈ W j, (P j).toMatrix *ᵥ u = u)
    (hP_sum : ∑ j : Fin (r + 1), (P j).toMatrix = 1) :
    ∃ P1_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 2)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 2),
      soOddLiftHom (soOddRootVal_ne_zero r k) P1_reg = P ⟨1, by omega⟩ := by
  let hr1 : 1 ≤ r := by omega
  let j1 : Fin (r + 1) := ⟨1, by omega⟩
  let sK := soOddRatFuncXUnit
  let c := soOddRootVal r k
  have hc : c ≠ 0 := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit c hc
  let s₀ := soOddRootUnit r k
  let M_K := SoOddQMod.spinorPow r (RatFunc ℂ) sK 2
  let M_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg 2
  let M_C := SoOddQMod.spinorPow r ℂ s₀ 2
  have hvHw_mem : soOddVecHw r hr1 sK ∈ W j1 := by
    have hzero_other : ∀ j : Fin (r + 1), j ≠ j1 →
        (P j).toMatrix *ᵥ soOddVecHw r hr1 sK = 0 := fun j hj ↦ by
      by_contra hne
      obtain ⟨uj, hujW, huj0, huj_hw⟩ := hW_hw j
      have hproj_hw :
          IsSoOddHW M_K (soOddExtWt r j1) ((P j).toMatrix *ᵥ soOddVecHw r hr1 sK) := by
        refine ⟨fun y hy ↦ ?_, fun i ↦ ?_⟩
        · rw [Matrix.mulVec, dotProduct] at hy
          obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
          rw [(P j).wt_eq y x (left_ne_zero_of_mul hx)]
          exact (soOddVecHw_isHW hr1 sK).1 x (right_ne_zero_of_mul hx)
        · rw [Matrix.mulVec_mulVec, ← (P j).comm_e i, ← Matrix.mulVec_mulVec,
            (soOddVecHw_isHW hr1 sK).2 i, Matrix.mulVec_zero]
      have heq := irred_hw_weight_unique (hW_irr j) hujW huj0 huj_hw (hP_mem j _) hne hproj_hw
      exact hj (soOddExtWt_injective r heq)
    have hsum_v : (P j1).toMatrix *ᵥ soOddVecHw r hr1 sK = soOddVecHw r hr1 sK := by
      have h1 : (∑ j : Fin (r + 1), (P j).toMatrix) *ᵥ soOddVecHw r hr1 sK =
          soOddVecHw r hr1 sK := by rw [hP_sum, Matrix.one_mulVec]
      calc (P j1).toMatrix *ᵥ soOddVecHw r hr1 sK
          = ∑ j : Fin (r + 1), (P j).toMatrix *ᵥ soOddVecHw r hr1 sK := by
            symm; rw [Finset.sum_eq_single j1]
            · intro j _ hj; exact hzero_other j hj
            · intro h; exact (h (Finset.mem_univ _)).elim
        _ = (∑ j : Fin (r + 1), (P j).toMatrix) *ᵥ soOddVecHw r hr1 sK := (sum_mulVec _ _ _).symm
        _ = soOddVecHw r hr1 sK := h1
    rw [← hsum_v]
    exact hP_mem j1 _
  have hmate_P1 : spinorPowMate (P j1) = P j1 := by
    let Q := spinorPowMate (P j1)
    have hQ2 : Q.comp Q = Q := by
      rw [← spinorPowMate_comp, hP_idem j1]
    have hQ_decomp : ∀ j : Fin (r + 1), ∃ a : RatFunc ℂ,
        ∀ u ∈ W j, Q.toMatrix *ᵥ u = a • u := fun j ↦ by
      obtain ⟨uj, hujW, huj0, huj_hw⟩ := hW_hw j
      have hQ_other : ∀ j' : Fin (r + 1), j' ≠ j →
          (P j').toMatrix *ᵥ (Q.toMatrix *ᵥ uj) = 0 := fun j' hj' ↦ by
        by_contra hne
        obtain ⟨u', hu'W, hu'0, hu'_hw⟩ := hW_hw j'
        have hproj_hw :
            IsSoOddHW M_K (soOddExtWt r j) ((P j').toMatrix *ᵥ (Q.toMatrix *ᵥ uj)) := by
          refine ⟨fun y hy ↦ ?_, fun i ↦ ?_⟩
          · rw [Matrix.mulVec_mulVec] at hy
            rw [Matrix.mulVec, dotProduct] at hy
            obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
            rw [((P j').comp Q).wt_eq y x (left_ne_zero_of_mul hx)]
            exact huj_hw.1 x (right_ne_zero_of_mul hx)
          · calc M_K.eOp i *ᵥ ((P j').toMatrix *ᵥ (Q.toMatrix *ᵥ uj))
                = (P j').toMatrix *ᵥ (M_K.eOp i *ᵥ (Q.toMatrix *ᵥ uj)) := by
                  rw [Matrix.mulVec_mulVec, ← (P j').comm_e i, ← Matrix.mulVec_mulVec]
              _ = (P j').toMatrix *ᵥ (Q.toMatrix *ᵥ (M_K.eOp i *ᵥ uj)) := by
                  congr 1; rw [Matrix.mulVec_mulVec, ← Q.comm_e i, ← Matrix.mulVec_mulVec]
              _ = 0 := by rw [huj_hw.2 i, Matrix.mulVec_zero, Matrix.mulVec_zero]
        have heq :=
          irred_hw_weight_unique (hW_irr j') hu'W hu'0 hu'_hw (hP_mem j' _) hne hproj_hw
        exact hj' (soOddExtWt_injective r heq)
      have hQ_in : Q.toMatrix *ᵥ uj ∈ W j := by
        have h1 : (P j).toMatrix *ᵥ (Q.toMatrix *ᵥ uj) = Q.toMatrix *ᵥ uj := by
          have hs : (∑ j' : Fin (r + 1), (P j').toMatrix) *ᵥ (Q.toMatrix *ᵥ uj) =
              Q.toMatrix *ᵥ uj := by rw [hP_sum, Matrix.one_mulVec]
          calc (P j).toMatrix *ᵥ (Q.toMatrix *ᵥ uj)
              = ∑ j' : Fin (r + 1), (P j').toMatrix *ᵥ (Q.toMatrix *ᵥ uj) := by
                symm; rw [Finset.sum_eq_single j]
                · intro j' _ hj'; exact hQ_other j' hj'
                · intro h; exact (h (Finset.mem_univ _)).elim
            _ = (∑ j' : Fin (r + 1), (P j').toMatrix) *ᵥ (Q.toMatrix *ᵥ uj) :=
                (sum_mulVec _ _ _).symm
            _ = Q.toMatrix *ᵥ uj := hs
        rw [← h1]
        exact hP_mem j _
      have hQ_ws : Q.toMatrix *ᵥ uj ∈ soOddWeightSubspace M_K (W j) (soOddExtWt r j) := by
        refine ⟨hQ_in, fun y hy ↦ ?_⟩
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hqx : Q.toMatrix y x = 0
        · simp [hqx]
        · have hwx : M_K.wt x ≠ soOddExtWt r j := by rw [← Q.wt_eq y x hqx]; exact hy
          have hux : uj x = 0 := by_contra fun h0 ↦ hwx (huj_hw.1 x h0)
          simp [hux]
      rw [irred_weightSpace_hw_eq_span (hW_irr j) hujW huj0 huj_hw,
        Submodule.mem_span_singleton] at hQ_ws
      obtain ⟨a, ha⟩ := hQ_ws
      exact ⟨a, irred_hom_scalar_of_apply_hw (hW_irr j) hujW huj0 huj_hw Q a ha.symm⟩
    let coef : Fin (r + 1) → RatFunc ℂ := fun j ↦ (hQ_decomp j).choose
    have hcoef_act : ∀ j, ∀ u ∈ W j, Q.toMatrix *ᵥ u = coef j • u :=
      fun j ↦ (hQ_decomp j).choose_spec
    have hQ_eq : Q.toMatrix = ∑ j : Fin (r + 1), coef j • (P j).toMatrix := by
      ext y x
      have h1 : Q.toMatrix *ᵥ Pi.single x 1 =
          (∑ j : Fin (r + 1), coef j • (P j).toMatrix) *ᵥ Pi.single x 1 := by
        have hv : Pi.single x (1 : RatFunc ℂ) =
            ∑ j : Fin (r + 1), (P j).toMatrix *ᵥ Pi.single x 1 := by
          calc Pi.single x (1 : RatFunc ℂ)
              = (∑ j : Fin (r + 1), (P j).toMatrix) *ᵥ Pi.single x 1 := by
                rw [hP_sum, Matrix.one_mulVec]
            _ = ∑ j : Fin (r + 1), (P j).toMatrix *ᵥ Pi.single x 1 := sum_mulVec _ _ _
        conv_lhs => rw [hv]
        rw [Matrix.mulVec_sum]
        have hL : ∑ j : Fin (r + 1), Q.toMatrix *ᵥ ((P j).toMatrix *ᵥ Pi.single x 1) =
            ∑ j : Fin (r + 1), coef j • ((P j).toMatrix *ᵥ Pi.single x 1) :=
          Finset.sum_congr rfl fun j _ ↦ hcoef_act j _ (hP_mem j _)
        rw [hL, sum_mulVec]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.smul_mulVec]
      have h2 := congrFun h1 y
      simpa [Matrix.mulVec_single] using h2
    have hcoef_idem : ∀ j, coef j = 0 ∨ coef j = 1 := fun j ↦ by
      obtain ⟨uj, hujW, huj0, _⟩ := hW_hw j
      have h1 : Q.toMatrix *ᵥ (Q.toMatrix *ᵥ uj) = Q.toMatrix *ᵥ uj := by
        rw [Matrix.mulVec_mulVec]
        exact congrArg (· *ᵥ uj) (congrArg SoOddQHom.toMatrix hQ2)
      rw [hcoef_act j uj hujW, Matrix.mulVec_smul, hcoef_act j uj hujW, smul_smul] at h1
      have hdiff : (coef j * coef j - coef j) • uj = 0 := by
        rw [sub_smul, h1, sub_self]
      have h0 : coef j * coef j - coef j = 0 := (smul_eq_zero.mp hdiff).resolve_right huj0
      have hfac : coef j * (coef j - 1) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp hfac with hc0 | hc1
      · exact Or.inl hc0
      · exact Or.inr (sub_eq_zero.mp hc1)
    classical
    let S : Finset (Fin (r + 1)) := Finset.univ.filter fun j ↦ coef j = 1
    have htr_eq : (∑ j ∈ S, Nat.choose (2 * r + 1) j.1 : ℕ) = 2 * r + 1 := by
      have htrK : Matrix.trace Q.toMatrix = (2 * r + 1 : RatFunc ℂ) := by
        rw [spinorPowMate_trace, hP_tr j1, Nat.choose_one_right]
        push_cast; rfl
      rw [hQ_eq, Matrix.trace_sum] at htrK
      have hsumS : ∑ j : Fin (r + 1), Matrix.trace (coef j • (P j).toMatrix) =
          ((∑ j ∈ S, Nat.choose (2 * r + 1) j.1 : ℕ) : RatFunc ℂ) := by
        simp_rw [Matrix.trace_smul, smul_eq_mul, hP_tr]
        rw [Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases hcoef_idem j with hc0 | hc1
        · simp [hc0]
        · simp [hc1]
      rw [hsumS] at htrK
      have hcast : ((∑ j ∈ S, Nat.choose (2 * r + 1) j.1 : ℕ) : RatFunc ℂ) =
          ((2 * r + 1 : ℕ) : RatFunc ℂ) := by simpa using htrK
      exact Nat.cast_injective hcast
    have hchoose_ge :
        ∀ j : Fin (r + 1), 2 ≤ j.1 → 2 * r + 1 < Nat.choose (2 * r + 1) j.1 := by
      intro j hj
      have h2 : Nat.choose (2 * r + 1) 2 = (2 * r + 1) * r := by
        have := Nat.choose_two_right (2 * r + 1)
        rw [this]
        have hmul : (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) := by
          have : 2 * r + 1 - 1 = 2 * r := by omega
          rw [this]; ring
        rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
      have hmono : Nat.choose (2 * r + 1) 2 ≤ Nat.choose (2 * r + 1) j.1 := by
        have hinc : ∀ m : ℕ, 2 ≤ m → m ≤ r →
            Nat.choose (2 * r + 1) 2 ≤ Nat.choose (2 * r + 1) m := by
          intro m hm hmr
          induction m with
          | zero => omega
          | succ m ih =>
            by_cases hm2 : m + 1 = 2
            · rw [hm2]
            · have hstep : Nat.choose (2 * r + 1) m ≤ Nat.choose (2 * r + 1) (m + 1) := by
                have hid := Nat.choose_succ_right_eq (2 * r + 1) m
                have hle_mul : Nat.choose (2 * r + 1) m * (m + 1) ≤
                    Nat.choose (2 * r + 1) m * (2 * r + 1 - m) :=
                  Nat.mul_le_mul_left _ (by omega)
                rw [← hid] at hle_mul
                exact Nat.le_of_mul_le_mul_right hle_mul (by omega)
              exact le_trans (ih (by omega) (by omega)) hstep
        exact hinc j.1 hj (by omega)
      nlinarith
    have hno_ge2 : ∀ j ∈ S, j.1 < 2 := fun j hj ↦ by
      by_contra hge
      have hle : Nat.choose (2 * r + 1) j.1 ≤ ∑ i ∈ S, Nat.choose (2 * r + 1) i.1 :=
        Finset.single_le_sum (f := fun i : Fin (r + 1) ↦ Nat.choose (2 * r + 1) i.1)
          (fun _ _ ↦ Nat.zero_le _) hj
      have hgt := hchoose_ge j (by omega)
      omega
    have hj1_mem : j1 ∈ S := by
      by_contra hnot
      have hsub : S ⊆ {⟨0, by omega⟩} := by
        intro j hj
        have hlt := hno_ge2 j hj
        have hne1 : j.1 ≠ 1 := fun h1 ↦ hnot (by convert hj; exact Fin.ext h1.symm)
        simp only [Finset.mem_singleton]
        exact Fin.ext (by dsimp only; omega)
      have hle := Finset.sum_le_sum_of_subset
        (f := fun j : Fin (r + 1) ↦ Nat.choose (2 * r + 1) j.1) hsub
      simp only [Finset.sum_singleton, Nat.choose_zero_right] at hle
      omega
    have hS_eq : S = {j1} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr ⟨hj1_mem, fun j hj ↦ ?_⟩
      by_contra hne
      have hpos : 0 < Nat.choose (2 * r + 1) j.1 := Nat.choose_pos (by omega)
      have hpair : ({j1, j} : Finset (Fin (r + 1))) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset
        (f := fun j : Fin (r + 1) ↦ Nat.choose (2 * r + 1) j.1) hpair
      rw [Finset.sum_pair (Ne.symm hne), Nat.choose_one_right] at hle
      omega
    apply SoOddQHom.ext
    rw [hQ_eq, Finset.sum_eq_single j1]
    · have hc1 : coef j1 = 1 := (Finset.mem_filter.mp hj1_mem).2
      simp [hc1]
    · intro j _ hj
      have hnot : j ∉ S := by rw [hS_eq]; simp [hj]
      have hne1 : coef j ≠ 1 :=
        fun h1 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
      have hc0 : coef j = 0 := (hcoef_idem j).resolve_right hne1
      simp [hc0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hvLw_mem : soOddVecLw r hr1 sK ∈ W j1 := by
    let z : (Fin 2 → Fin r → Bool) → RatFunc ℂ :=
      soOddVecLw r hr1 sK - (P j1).toMatrix *ᵥ soOddVecLw r hr1 sK
    have hz_f : ∀ i : Fin r, M_K.fOp i *ᵥ z = 0 := fun i ↦ by
      dsimp only [M_K, z]
      rw [Matrix.mulVec_sub, soOddVecLw_fOp_zero hr1 sK i, Matrix.mulVec_mulVec,
        ← (P j1).comm_f i, ← Matrix.mulVec_mulVec, soOddVecLw_fOp_zero hr1 sK i,
        Matrix.mulVec_zero, sub_self]
    have hz_wt : ∀ x, z x ≠ 0 → M_K.wt x = -(soOddExtWt r j1) := fun x hx ↦ by
      by_cases h1 : soOddVecLw r hr1 sK x ≠ 0
      · exact soOddVecLw_wt hr1 sK x h1
      · push Not at h1
        have h2 : ((P j1).toMatrix *ᵥ soOddVecLw r hr1 sK) x ≠ 0 := by
          intro h0; exact hx (by simp [z, h1, h0])
        rw [Matrix.mulVec, dotProduct] at h2
        obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
        rw [(P j1).wt_eq x y (left_ne_zero_of_mul hy)]
        exact soOddVecLw_wt hr1 sK y (right_ne_zero_of_mul hy)
    have hz_orth :
        ∀ u : (Fin 2 → Fin r → Bool) → RatFunc ℂ, spinorPow2Form sK u z = 0 := by
      have hW_orth :
          ∀ j : Fin (r + 1), ∀ u ∈ W j, spinorPow2Form sK u z = 0 := fun j u hu ↦ by
        by_cases hj : j = j1
        · subst hj
          have huP : (P j1).toMatrix *ᵥ u = u := hP_id j1 u hu
          have hPz : (P j1).toMatrix *ᵥ z = 0 := by
            simp only [z, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
            have hidem := congrArg SoOddQHom.toMatrix (hP_idem j1)
            simp only [SoOddQHom.comp_toMatrix] at hidem
            rw [hidem, sub_self]
          rw [← huP, ← hmate_P1, ← spinorPow2Form_mate sK (P j1), hPz,
            spinorPow2Form_zero_right]
        · obtain ⟨uj, hujW, huj0, huj_hw⟩ := hW_hw j
          rw [irred_eq_span_applyFSeq (hW_irr j) hujW huj0 huj_hw] at hu
          refine Submodule.span_induction ?_ (spinorPow2Form_zero_left sK z)
            (fun a b _ _ ha hb ↦ by rw [spinorPow2Form_add_left, ha, hb, add_zero])
            (fun a x _ hx ↦ by rw [spinorPow2Form_smul_left, hx, mul_zero]) hu
          rintro _ ⟨l, rfl⟩
          cases l with
          | nil =>
            dsimp only
            rw [applyFSeq_nil, spinorPow2Form_def]
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            by_contra hnz
            have hux : uj x ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
            have hzx : z (spinorPowRevNot 2 r x) ≠ 0 := right_ne_zero_of_mul hnz
            have h1 := huj_hw.1 x hux
            have h2 := hz_wt (spinorPowRevNot 2 r x) hzx
            rw [spinorPowRevNot_wt, h1] at h2
            exact hj (soOddExtWt_injective r (neg_inj.mp h2))
          | cons i l' =>
            dsimp only
            rw [applyFSeq_cons]
            exact spinorPow2Form_fOp_left sK i _ z (hz_f i)
      intro u
      have hu_sum : u = ∑ j : Fin (r + 1), (P j).toMatrix *ᵥ u := by
        calc u = (∑ j : Fin (r + 1), (P j).toMatrix) *ᵥ u := by rw [hP_sum, Matrix.one_mulVec]
          _ = ∑ j : Fin (r + 1), (P j).toMatrix *ᵥ u := sum_mulVec _ _ _
      rw [hu_sum]
      have hsum_form : ∀ (s : Finset (Fin (r + 1))) (f : Fin (r + 1) → _),
          spinorPow2Form sK (∑ j ∈ s, f j) z = ∑ j ∈ s, spinorPow2Form sK (f j) z := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [spinorPow2Form_zero_left]
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, spinorPow2Form_add_left, ih]
      rw [hsum_form]
      exact Finset.sum_eq_zero fun j _ ↦ hW_orth j _ (hP_mem j u)
    have hz0 : z = 0 := spinorPow2Form_nondeg sK hz_orth
    have heq : (P j1).toMatrix *ᵥ soOddVecLw r hr1 sK = soOddVecLw r hr1 sK :=
      (sub_eq_zero.mp hz0).symm
    rw [← heq]
    exact hP_mem j1 _
  let W1_red := soOddReduce c (W j1)
  have hW1_sub : IsSoOddSubmod M_C W1_red := soOddReduce_isSoOddSubmod hc (W j1) (hW_irr j1).1
  have hchain_mem : ∀ t ≤ 2 * r, ext1VecChain r hr1 s₀ t ∈ W1_red := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨soOddVecHw r hr1 sReg, ?_, fun x ↦ ?_⟩
      · change (fun x ↦ ((soOddVecHw r hr1 sReg x : SoOddRegAt c) : RatFunc ℂ)) ∈ W j1
        have hEq : (fun x ↦ ((soOddVecHw r hr1 sReg x : SoOddRegAt c) : RatFunc ℂ)) =
            soOddVecHw r hr1 sK :=
          funext fun x ↦ soOddVecHw_map hr1 (SoOddRegAt c).val.toRingHom
            (soOddRegXUnit_map_subtype c hc) x
        rwa [hEq]
      · exact soOddVecHw_map hr1 (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc) x
    | succ t ih =>
      have hlt : t < 2 * r := by omega
      simp only [ext1VecChain, hlt, ↓reduceDIte]
      exact hW1_sub.2.2 (ext1StepIdx r ⟨t, hlt⟩) _ (ih (by omega))
  have hchain_ne : ∀ t ≤ 2 * r, ext1VecChain r hr1 s₀ t ≠ 0 := by
    intro t ht
    induction t with
    | zero => exact soOddVecHw_ne_zero hr1 s₀
    | succ t ih =>
      intro h0
      obtain ⟨α, hα, hstep⟩ := ext1VecChain_eOp_step hr hk t (by omega)
      rw [h0, Matrix.mulVec_zero] at hstep
      exact ih (by omega) ((smul_eq_zero.mp hstep.symm).resolve_left hα)
  have hW1_span : W1_red = Submodule.span ℂ
      (Set.range fun t : Fin (2 * r + 1) ↦ ext1VecChain r hr1 s₀ t.1) := by
    let fam : Fin (2 * r + 1) → W1_red :=
      fun t ↦ ⟨ext1VecChain r hr1 s₀ t.1, hchain_mem t.1 (by omega)⟩
    have hlin : LinearIndependent ℂ fam := by
      rw [Fintype.linearIndependent_iff]
      intro a ha t₀
      have hne0 := hchain_ne t₀.1 (by omega)
      obtain ⟨x₀, hx₀⟩ : ∃ x₀, ext1VecChain r hr1 s₀ t₀.1 x₀ ≠ 0 := by
        by_contra h; push Not at h; exact hne0 (funext h)
      have hwx₀ := ext1VecChain_wt hr1 s₀ t₀.1 (by omega) x₀ hx₀
      have hsum0 : (∑ t : Fin (2 * r + 1), a t • ext1VecChain r hr1 s₀ t.1) x₀ = 0 := by
        have := congrArg (fun u : W1_red ↦ u.1 x₀) ha
        simpa [fam, Submodule.coe_sum] using this
      rw [Finset.sum_apply, Finset.sum_eq_single t₀] at hsum0
      · exact (mul_eq_zero.mp hsum0).resolve_right hx₀
      · intro t _ ht
        have htx : ext1VecChain r hr1 s₀ t.1 x₀ = 0 := by
          by_contra hnz
          have hwt := ext1VecChain_wt hr1 s₀ t.1 (by omega) x₀ hnz
          exact ht (ext1ChainWt_injective (hwt.symm.trans hwx₀))
        simp [htx]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hfr_red : Module.finrank ℂ W1_red = 2 * r + 1 := by
      rw [finrank_soOddReduce, hW_fin j1, Nat.choose_one_right]
    have hspan_top : Submodule.span ℂ (Set.range fam) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hlin, Fintype.card_fin, hfr_red])
    apply le_antisymm
    · intro u hu
      have hu_mem : (⟨u, hu⟩ : W1_red) ∈ Submodule.span ℂ (Set.range fam) := by
        rw [hspan_top]; trivial
      have hmap := Submodule.apply_mem_span_image_of_mem_span W1_red.subtype hu_mem
      have himg : W1_red.subtype '' Set.range fam =
          Set.range fun t : Fin (2 * r + 1) ↦ ext1VecChain r hr1 s₀ t.1 := by
        ext v; simp [fam]
      rwa [himg] at hmap
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact hchain_mem t.1 (by omega)
  have hW1_irr : IsSoOddIrredSubmod M_C W1_red := by
    refine ⟨hW1_sub, ?_, fun U hU hU_le ↦ ?_⟩
    · intro hbot
      have h0 := hchain_mem 0 (by omega)
      rw [hbot, Submodule.mem_bot] at h0
      exact hchain_ne 0 (by omega) h0
    · by_cases hbot : U = ⊥
      · exact Or.inl hbot
      · right
        obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, v x₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv0 (funext h)
        let w₀ := soOddWeightProj M_C (M_C.wt x₀) v
        have hw₀U : w₀ ∈ U := hU.1 v hvU (M_C.wt x₀)
        have hw₀W : w₀ ∈ W1_red := hU_le hw₀U
        have hw₀_ne : w₀ ≠ 0 := fun h ↦ hx₀ (by
          have := congrFun h x₀; simpa [w₀, soOddWeightProj_apply] using this)
        rw [hW1_span, Finsupp.mem_span_range_iff_exists_finsupp] at hw₀W
        obtain ⟨a, ha⟩ := hw₀W
        have hproj_chain : ∀ t : Fin (2 * r + 1),
            soOddWeightProj M_C (M_C.wt x₀) (ext1VecChain r hr1 s₀ t.1) =
              if ext1ChainWt r t.1 = M_C.wt x₀ then
                ext1VecChain r hr1 s₀ t.1
              else 0 := fun t ↦ by
          ext x
          rw [soOddWeightProj_apply]
          by_cases h2 : ext1ChainWt r t.1 = M_C.wt x₀
          · simp only [h2, ↓reduceIte]
            split_ifs with h1
            · rfl
            · symm
              by_contra hnz
              exact h1 ((ext1VecChain_wt hr1 s₀ t.1 (by omega) x hnz).trans h2)
          · simp only [h2, ↓reduceIte, Pi.zero_apply]
            split_ifs with h1
            · by_contra hnz
              exact h2 ((ext1VecChain_wt hr1 s₀ t.1 (by omega) x hnz).symm.trans h1)
            · rfl
        have hw₀_eq : w₀ = ∑ t : Fin (2 * r + 1),
            a t • (if ext1ChainWt r t.1 = M_C.wt x₀ then
              ext1VecChain r hr1 s₀ t.1 else 0) := by
          have hp : soOddWeightProj M_C (M_C.wt x₀) w₀ = w₀ := by
            ext x
            by_cases h : M_C.wt x = M_C.wt x₀ <;> simp [w₀, soOddWeightProj_apply, h]
          have hsum : a.sum (fun i c ↦ c • ext1VecChain r hr1 s₀ i.1) =
              ∑ t : Fin (2 * r + 1), a t • ext1VecChain r hr1 s₀ t.1 :=
            Finsupp.sum_fintype a _ (fun _ ↦ zero_smul _ _)
          rw [← hp, ← ha, hsum, map_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [map_smul, hproj_chain t]
        have hex_t :
            ∃ t₀ : Fin (2 * r + 1), ext1ChainWt r t₀.1 = M_C.wt x₀ ∧ a t₀ ≠ 0 := by
          by_contra hall; push Not at hall
          apply hw₀_ne
          rw [hw₀_eq]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          by_cases ht : ext1ChainWt r t.1 = M_C.wt x₀
          · simp [ht, hall t ht]
          · simp [ht]
        obtain ⟨t₀, ht₀_wt, ht₀_ne⟩ := hex_t
        have hw₀_single : w₀ = a t₀ • ext1VecChain r hr1 s₀ t₀.1 := by
          rw [hw₀_eq, Finset.sum_eq_single t₀]
          · simp [ht₀_wt]
          · intro t _ ht
            have hne : ext1ChainWt r t.1 ≠ M_C.wt x₀ := fun h ↦
              ht (ext1ChainWt_injective (h.trans ht₀_wt.symm))
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have ht₀_mem : ext1VecChain r hr1 s₀ t₀.1 ∈ U := by
          have := U.smul_mem (a t₀)⁻¹ hw₀U
          rwa [hw₀_single, smul_smul, inv_mul_cancel₀ ht₀_ne, one_smul] at this
        have hdown : ∀ n : ℕ, n ≤ 2 * r → ext1VecChain r hr1 s₀ n ∈ U →
            ext1VecChain r hr1 s₀ 0 ∈ U := by
          intro n
          induction n with
          | zero => intro _ h; exact h
          | succ m ih =>
            intro hm hmem
            obtain ⟨α, hα, hstep⟩ := ext1VecChain_eOp_step hr hk m (by omega)
            have h1 : α • ext1VecChain r hr1 s₀ m ∈ U := by
              rw [← hstep]; exact hU.2.1 _ _ hmem
            have hm_mem : ext1VecChain r hr1 s₀ m ∈ U := by
              have := U.smul_mem α⁻¹ h1
              rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at this
            exact ih (by omega) hm_mem
        have h0_mem : ext1VecChain r hr1 s₀ 0 ∈ U := hdown t₀.1 (by omega) ht₀_mem
        have hall_mem : ∀ n : ℕ, n ≤ 2 * r → ext1VecChain r hr1 s₀ n ∈ U := by
          intro n
          induction n with
          | zero => intro _; exact h0_mem
          | succ m ih =>
            intro hm
            have hlt : m < 2 * r := by omega
            simp only [ext1VecChain, hlt, ↓reduceDIte]
            exact hU.2.2 (ext1StepIdx r ⟨m, hlt⟩) _ (ih (by omega))
        apply le_antisymm hU_le
        rw [hW1_span, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        exact hall_mem t.1 (by omega)
  have hP1_ne : (P j1).toMatrix ≠ 0 := by
    intro h0
    have h1 := hP_id j1 (soOddVecHw r hr1 sK) hvHw_mem
    rw [h0, Matrix.zero_mulVec] at h1
    exact soOddVecHw_ne_zero hr1 sK h1.symm
  obtain ⟨d, B, hP1_eq, hB_ev_ne⟩ := exists_soOddClearPoles_matrix c hP1_ne
  have hunif_ne : (soOddUnif c : RatFunc ℂ) ^ d ≠ 0 := zpow_ne_zero d (soOddUnif_ne_zero c)
  have hB_hom : ∃ B_hom : SoOddQHom M_reg M_reg, B_hom.toMatrix = B := by
    have hB_wt : ∀ y x, B y x ≠ 0 → M_reg.wt y = M_reg.wt x := fun y x hyx ↦ by
      have hp_nz : (P j1).toMatrix y x ≠ 0 := by
        rw [hP1_eq, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
        exact mul_ne_zero hunif_ne (fun h0 ↦ hyx (Subtype.ext h0))
      simpa [M_reg, M_K, SoOddQMod.spinorPow_wt] using (P j1).wt_eq y x hp_nz
    have hBmap : B.map Subtype.val = B.map (SoOddRegAt c).val.toRingHom := rfl
    have hB_e : ∀ i, B * M_reg.eOp i = M_reg.eOp i * B := fun i ↦ by
      ext y x
      have hcomm := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) ((P j1).comm_e i)
      rw [hP1_eq, hBmap, Matrix.smul_mul, Matrix.mul_smul] at hcomm
      have hK_e : (M_reg.eOp i).map (SoOddRegAt c).val.toRingHom = M_K.eOp i := by
        have h1 : (M_reg.eOp i).map (SoOddRegAt c).val.toRingHom =
            (SoOddQMod.spinorPow r (RatFunc ℂ)
              (Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom sReg) 2).eOp i :=
          congrArg (fun M ↦ M.eOp i) (spinorPow_baseChange_eq r (SoOddRegAt c).val.toRingHom sReg 2)
        rw [h1, soOddRegXUnit_map_subtype c hc]
      rw [← hK_e, ← Matrix.map_mul, ← Matrix.map_mul] at hcomm
      exact mul_left_cancel₀ hunif_ne hcomm
    have hB_f : ∀ i, B * M_reg.fOp i = M_reg.fOp i * B := fun i ↦ by
      ext y x
      have hcomm := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) ((P j1).comm_f i)
      rw [hP1_eq, hBmap, Matrix.smul_mul, Matrix.mul_smul] at hcomm
      have hK_f : (M_reg.fOp i).map (SoOddRegAt c).val.toRingHom = M_K.fOp i := by
        have h1 : (M_reg.fOp i).map (SoOddRegAt c).val.toRingHom =
            (SoOddQMod.spinorPow r (RatFunc ℂ)
              (Units.map (SoOddRegAt c).val.toRingHom.toMonoidHom sReg) 2).fOp i :=
          congrArg (fun M ↦ M.fOp i) (spinorPow_baseChange_eq r (SoOddRegAt c).val.toRingHom sReg 2)
        rw [h1, soOddRegXUnit_map_subtype c hc]
      rw [← hK_f, ← Matrix.map_mul, ← Matrix.map_mul] at hcomm
      exact mul_left_cancel₀ hunif_ne hcomm
    exact ⟨⟨B, hB_wt, hB_e, hB_f⟩, rfl⟩
  obtain ⟨B_hom, hB_mat⟩ := hB_hom
  by_cases hd : 0 ≤ d
  · refine ⟨SoOddQHom.smul ((soOddUnif c) ^ d.toNat) B_hom, ?_⟩
    apply SoOddQHom.ext
    rw [soOddLiftHom_smul, SoOddQHom.smul_toMatrix, soOddLiftHom_toMatrix, hB_mat, hP1_eq]
    congr 1
    rw [Subalgebra.coe_pow, ← zpow_natCast, Int.toNat_of_nonneg hd]
  · exfalso
    let B₀ : SoOddQHom M_C M_C := soOddEvHom hc B_hom
    have hB₀_ne : B₀.toMatrix ≠ 0 := by
      simpa [B₀, soOddEvHom_toMatrix, hB_mat] using hB_ev_ne
    have hrange_le : LinearMap.range B₀.toMatrix.toLin' ≤ W1_red := by
      rintro _ ⟨v, rfl⟩
      let v_reg : (Fin 2 → Fin r → Bool) → SoOddRegAt c :=
        fun x ↦ algebraMap ℂ (SoOddRegAt c) (v x)
      refine ⟨B_hom.toMatrix *ᵥ v_reg, ?_, fun y ↦ ?_⟩
      · change (fun y ↦ ((B_hom.toMatrix *ᵥ v_reg) y : RatFunc ℂ)) ∈ W j1
        have hEq : (fun y ↦ ((B_hom.toMatrix *ᵥ v_reg) y : RatFunc ℂ)) =
            ((soOddUnif c : RatFunc ℂ) ^ (-d)) •
              ((P j1).toMatrix *ᵥ fun x ↦ algebraMap ℂ (RatFunc ℂ) (v x)) := by
          ext y
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hP1_eq,
            Matrix.smul_apply, Matrix.map_apply, hB_mat, Finset.mul_sum]
          change (SoOddRegAt c).val (∑ x, B y x * algebraMap ℂ (SoOddRegAt c) (v x)) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_mul]
          have h1 :
              ((soOddUnif c : RatFunc ℂ) ^ (-d)) * ((soOddUnif c : RatFunc ℂ) ^ d) = 1 := by
            rw [← zpow_add₀ (soOddUnif_ne_zero c), neg_add_cancel, zpow_zero]
          calc (B y x : RatFunc ℂ) * algebraMap ℂ (RatFunc ℂ) (v x)
              = (((soOddUnif c : RatFunc ℂ) ^ (-d)) * ((soOddUnif c : RatFunc ℂ) ^ d)) *
                  ((B y x : RatFunc ℂ) * algebraMap ℂ (RatFunc ℂ) (v x)) := by
                rw [h1, one_mul]
            _ = _ := by ring
        rw [hEq]
        exact (W j1).smul_mem _ (hP_mem j1 _)
      · simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, v_reg, AlgHom.commutes,
          Algebra.algebraMap_self, RingHom.id_apply, B₀, soOddEvHom_toMatrix]
        rfl
    have hrange_sub : IsSoOddSubmod M_C (LinearMap.range B₀.toMatrix.toLin') := by
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨v, rfl⟩ w
        refine ⟨soOddWeightProj M_C w v, ?_⟩
        ext y
        change (B₀.toMatrix *ᵥ soOddWeightProj M_C w v) y =
          soOddWeightProj M_C w (B₀.toMatrix *ᵥ v) y
        rw [soOddWeightProj_apply, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        by_cases hwy : M_C.wt y = w
        · simp only [hwy, ↓reduceIte]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [soOddWeightProj_apply]
          by_cases hwx : M_C.wt x = w
          · simp [hwx]
          · have hb0 : B₀.toMatrix y x = 0 :=
              by_contra fun h ↦ hwx (hwy ▸ (B₀.wt_eq y x h).symm)
            simp [hb0]
        · simp only [hwy, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [soOddWeightProj_apply]
          by_cases hwx : M_C.wt x = w
          · have hb0 : B₀.toMatrix y x = 0 := by_contra fun h ↦ hwy (hwx ▸ B₀.wt_eq y x h)
            simp [hb0]
          · simp [hwx]
      · rintro i _ ⟨v, rfl⟩
        refine ⟨M_C.eOp i *ᵥ v, ?_⟩
        change B₀.toMatrix *ᵥ (M_C.eOp i *ᵥ v) = M_C.eOp i *ᵥ (B₀.toMatrix *ᵥ v)
        rw [Matrix.mulVec_mulVec, B₀.comm_e i, ← Matrix.mulVec_mulVec]
      · rintro i _ ⟨v, rfl⟩
        refine ⟨M_C.fOp i *ᵥ v, ?_⟩
        change B₀.toMatrix *ᵥ (M_C.fOp i *ᵥ v) = M_C.fOp i *ᵥ (B₀.toMatrix *ᵥ v)
        rw [Matrix.mulVec_mulVec, B₀.comm_f i, ← Matrix.mulVec_mulVec]
    have hrange_ne : LinearMap.range B₀.toMatrix.toLin' ≠ ⊥ := by
      intro hbot
      apply hB₀_ne
      ext y x
      have hmem : B₀.toMatrix *ᵥ Pi.single x 1 ∈ LinearMap.range B₀.toMatrix.toLin' :=
        ⟨Pi.single x 1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have := congrFun hmem y
      simpa [Matrix.mulVec_single] using this
    have hrange_eq : LinearMap.range B₀.toMatrix.toLin' = W1_red :=
      (hW1_irr.2.2 _ hrange_sub hrange_le).resolve_left hrange_ne
    have hvLw_red : soOddVecLw r hr1 s₀ ∈ W1_red := by
      refine ⟨soOddVecLw r hr1 sReg, ?_, fun x ↦ ?_⟩
      · change (fun x ↦ ((soOddVecLw r hr1 sReg x : SoOddRegAt c) : RatFunc ℂ)) ∈ W j1
        have hEq : (fun x ↦ ((soOddVecLw r hr1 sReg x : SoOddRegAt c) : RatFunc ℂ)) =
            soOddVecLw r hr1 sK :=
          funext fun x ↦ soOddVecLw_map hr1 (SoOddRegAt c).val.toRingHom
            (soOddRegXUnit_map_subtype c hc) x
        rwa [hEq]
      · exact soOddVecLw_map hr1 (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc) x
    rw [← hrange_eq] at hvLw_red
    obtain ⟨v_pre, hv_pre⟩ := hvLw_red
    have hB₀_mate : spinorPowMate B₀ = B₀ := by
      have hreg_mate : spinorPowMate B_hom = B_hom := by
        apply soOddLiftHom_injective hc
        rw [soOddLiftHom_mate]
        apply SoOddQHom.ext
        have h1 : (P j1).toMatrix =
            (soOddUnif c : RatFunc ℂ) ^ d • (soOddLiftHom hc B_hom).toMatrix := by
          rw [soOddLiftHom_toMatrix, hB_mat]; exact hP1_eq
        have h2 : (spinorPowMate (P j1)).toMatrix =
            (soOddUnif c : RatFunc ℂ) ^ d •
              (spinorPowMate (soOddLiftHom hc B_hom)).toMatrix := by
          ext y x
          rw [Matrix.smul_apply, smul_eq_mul, spinorPowMate_toMatrix, spinorPowMate_toMatrix,
            h1, Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hmate_P1, h1] at h2
        ext y x
        have h3 := congrArg (fun M : Matrix _ _ (RatFunc ℂ) ↦ M y x) h2
        exact (mul_left_cancel₀ hunif_ne h3).symm
      exact (soOddEvHom_mate hc B_hom).symm.trans (congrArg (soOddEvHom hc) hreg_mate)
    have hB₀_hw : B₀.toMatrix *ᵥ soOddVecHw r hr1 s₀ = 0 := by
      have hpos : 0 < (-d).toNat := by omega
      have hreg_hw : B_hom.toMatrix *ᵥ soOddVecHw r hr1 sReg =
          ((soOddUnif c) ^ (-d).toNat) • soOddVecHw r hr1 sReg := by
        ext y
        have hK_eq : (soOddLiftHom hc B_hom).toMatrix *ᵥ soOddVecHw r hr1 sK =
            ((soOddUnif c : RatFunc ℂ) ^ (-d)) • soOddVecHw r hr1 sK := by
          have hP_hw : (P j1).toMatrix *ᵥ soOddVecHw r hr1 sK = soOddVecHw r hr1 sK :=
            hP_id j1 _ hvHw_mem
          rw [hP1_eq, Matrix.smul_mulVec] at hP_hw
          have hscale := congrArg (((soOddUnif c : RatFunc ℂ) ^ (-d)) • ·) hP_hw
          rw [smul_smul, ← zpow_add₀ (soOddUnif_ne_zero c), neg_add_cancel, zpow_zero,
            one_smul] at hscale
          simpa [soOddLiftHom_toMatrix, hB_mat] using hscale
        have hL : ((B_hom.toMatrix *ᵥ soOddVecHw r hr1 sReg) y : RatFunc ℂ) =
            ((soOddLiftHom hc B_hom).toMatrix *ᵥ soOddVecHw r hr1 sK) y := by
          simp only [Matrix.mulVec, dotProduct]
          change (SoOddRegAt c).val (∑ x, B_hom.toMatrix y x * soOddVecHw r hr1 sReg x) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_mul, ← soOddVecHw_map hr1 (SoOddRegAt c).val.toRingHom
            (soOddRegXUnit_map_subtype c hc) x]
          rfl
        have hR : ((((soOddUnif c) ^ (-d).toNat) • soOddVecHw r hr1 sReg) y : RatFunc ℂ) =
            (((soOddUnif c : RatFunc ℂ) ^ (-d)) • soOddVecHw r hr1 sK) y := by
          simp only [Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_pow]
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),
            ← soOddVecHw_map hr1 (SoOddRegAt c).val.toRingHom (soOddRegXUnit_map_subtype c hc) y]
          rfl
        rw [hL, hR, hK_eq]
      ext y
      have hev := congrArg
        (fun v : (Fin 2 → Fin r → Bool) → SoOddRegAt c ↦ soOddEvAt c (v y)) hreg_hw
      have hL : soOddEvAt c ((B_hom.toMatrix *ᵥ soOddVecHw r hr1 sReg) y) =
          (B₀.toMatrix *ᵥ soOddVecHw r hr1 s₀) y := by
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, B₀, soOddEvHom_toMatrix,
          Matrix.map_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        dsimp only [sReg, s₀]
        exact congrArg (_ * ·)
          (soOddVecHw_map hr1 (soOddEvAt c).toRingHom (soOddRegXUnit_map_evAt c hc) x)
      have hR : soOddEvAt c ((((soOddUnif c) ^ (-d).toNat) • soOddVecHw r hr1 sReg) y) = 0 := by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, soOddEvAt_unif,
          zero_pow hpos.ne', zero_mul]
      rw [hL, hR] at hev
      exact hev
    have hcontra : spinorPow2Form s₀ (soOddVecHw r hr1 s₀) (soOddVecLw r hr1 s₀) = 0 := by
      have hv_eq : B₀.toMatrix *ᵥ v_pre = soOddVecLw r hr1 s₀ := hv_pre
      rw [← hv_eq, spinorPow2Form_mate s₀ B₀, hB₀_mate, hB₀_hw, spinorPow2Form_zero_left]
    exact spinorPow2Form_hw_lw_root_ne_zero hr hk hcontra

private lemma ext_shift_eq (r : ℕ) (j : Fin (r + 1)) (a : Fin r) :
    (soOddExtWt r j + soOddTwoRho r) a =
      if a.1 < j.1 then 2 * ((r - a.1 : ℕ) : ℤ) + 1
      else 2 * ((r - 1 - a.1 : ℕ) : ℤ) + 1 := by
  simp only [Pi.add_apply, soOddExtWt_apply, soOddTwoRho_def]
  split_ifs <;> omega

private lemma ext_prod_skip (r : ℕ) (j : Fin (r + 1)) (f : ℕ → ℝ) :
    (∏ a : Fin r, f (if a.1 < j.1 then r - a.1 else r - 1 - a.1)) * f (r - j.1) =
      ∏ n : Fin (r + 1), f n.1 := by
  have heq :
      ∏ n ∈ (Finset.univ : Finset (Fin (r + 1))).erase ⟨r - j.1, by omega⟩, f n.1 =
      ∏ a : Fin r, f (if a.1 < j.1 then r - a.1 else r - 1 - a.1) := by
    symm
    refine Finset.prod_bij (fun a _ ↦ ⟨if a.1 < j.1 then r - a.1 else r - 1 - a.1, by
        split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
      split_ifs <;> omega
    · intro a₁ _ a₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      ext; split_ifs at hv <;> omega
    · intro n hn
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hn
      by_cases hlt : n.1 < r - j.1
      · refine ⟨⟨r - 1 - n.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; split_ifs <;> omega
      · refine ⟨⟨r - n.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; split_ifs <;> omega
    · intro _ _; rfl
  rw [← heq, mul_comm]
  exact Finset.mul_prod_erase Finset.univ (fun n : Fin (r + 1) ↦ f n.1)
    (Finset.mem_univ ⟨r - j.1, by omega⟩)

private lemma ext_sum_skip (r : ℕ) (i : Fin (r + 1)) (g : ℕ → ℝ) :
    (∑ a : Fin r, g (if a.1 < i.1 then r - a.1 else r - 1 - a.1)) + g (r - i.1) =
      ∑ n : Fin (r + 1), g n.1 := by
  have heq :
      ∑ n ∈ (Finset.univ : Finset (Fin (r + 1))).erase ⟨r - i.1, by omega⟩, g n.1 =
      ∑ a : Fin r, g (if a.1 < i.1 then r - a.1 else r - 1 - a.1) := by
    symm
    refine Finset.sum_bij (fun a _ ↦ ⟨if a.1 < i.1 then r - a.1 else r - 1 - a.1, by
        split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
    · intro a _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
      split_ifs <;> omega
    · intro a₁ _ a₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      ext; split_ifs at hv <;> omega
    · intro n hn
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hn
      by_cases hlt : n.1 < r - i.1
      · refine ⟨⟨r - 1 - n.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; split_ifs <;> omega
      · refine ⟨⟨r - n.1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp only; split_ifs <;> omega
    · intro _ _; rfl
  rw [← heq, add_comm]
  exact Finset.add_sum_erase Finset.univ (fun n : Fin (r + 1) ↦ g n.1)
    (Finset.mem_univ ⟨r - i.1, by omega⟩)

private lemma ext_sep_k_eq_one {r : ℕ} (hr : 2 ≤ r) {j₀ j : Fin (r + 1)} (hj : j ≠ j₀) :
    soOddCharEvalUnit (soOddRootUnit r 1) (soOddExtWt r j₀ + soOddTwoRho r) (soOddSpinorChar r) ≠
      soOddCharEvalUnit (soOddRootUnit r 1) (soOddExtWt r j + soOddTwoRho r)
        (soOddSpinorChar r) := by
  rw [soOddCharEvalUnit_root_eq_charEval, soOddCharEvalUnit_root_eq_charEval,
    soOddCharEval_spinor, soOddCharEval_spinor]
  intro heqC
  have heqR :
      (∏ a : Fin r,
        2 * Real.cos (soOddRootTheta r 1 (soOddExtWt r j₀ + soOddTwoRho r) a)) =
      ∏ a : Fin r,
        2 * Real.cos (soOddRootTheta r 1 (soOddExtWt r j + soOddTwoRho r) a) := by
    have hC : ((∏ a : Fin r, 2 * Real.cos
          (soOddRootTheta r 1 (soOddExtWt r j₀ + soOddTwoRho r) a) : ℝ) : ℂ) =
        ((∏ a : Fin r, 2 * Real.cos
          (soOddRootTheta r 1 (soOddExtWt r j + soOddTwoRho r) a) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_prod] using heqC
    exact Complex.ofReal_injective hC
  let f : ℕ → ℝ :=
    fun n ↦ 2 * Real.cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (4 * (r : ℝ)))
  have hm1 : (soOddLevelM r 1 : ℝ) = 2 * (r : ℝ) := by
    rw [soOddLevelM_cast_real hr]; ring
  have hrew : ∀ i : Fin (r + 1),
      ∏ a : Fin r, 2 * Real.cos (soOddRootTheta r 1 (soOddExtWt r i + soOddTwoRho r) a) =
        ∏ a : Fin r, f (if a.1 < i.1 then r - a.1 else r - 1 - a.1) := fun i ↦ by
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [f, soOddRootTheta_apply, ext_shift_eq r i a, hm1]
    congr 2
    split_ifs <;> push_cast <;> ring
  rw [hrew j₀, hrew j] at heqR
  have hf_ne : ∀ n : Fin (r + 1), f n.1 ≠ 0 := fun n ↦ by
    dsimp only [f]
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hpos_arg : 0 < Real.pi * ((2 * n.1 + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) :=
      div_pos (mul_pos Real.pi_pos (by positivity)) (by positivity)
    by_cases hlt : n.1 < r
    · have hlt_pi2 :
          Real.pi * ((2 * n.1 + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : ((2 * n.1 + 1 : ℕ) : ℝ) < 2 * (r : ℝ) := by
          exact_mod_cast (by omega : 2 * n.1 + 1 < 2 * r)
        nlinarith [Real.pi_pos]
      have hpos := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt_pi2⟩
      linarith
    · have hgt_pi2 :
          Real.pi / 2 < Real.pi * ((2 * n.1 + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have : 2 * (r : ℝ) < ((2 * n.1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * r < 2 * n.1 + 1)
        nlinarith [Real.pi_pos]
      have hlt_pi : Real.pi * ((2 * n.1 + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) < Real.pi := by
        rw [div_lt_iff₀ (by positivity)]
        have : ((2 * n.1 + 1 : ℕ) : ℝ) < 4 * (r : ℝ) := by
          exact_mod_cast (by omega : 2 * n.1 + 1 < 4 * r)
        nlinarith [Real.pi_pos]
      have hneg : Real.cos (Real.pi * ((2 * n.1 + 1 : ℕ) : ℝ) / (4 * (r : ℝ))) < 0 := by
        rw [← neg_pos, ← Real.cos_pi_sub]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      linarith
  have htot_ne : (∏ n : Fin (r + 1), f n.1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun n _ ↦ hf_ne n
  have hmul_eq : (∏ n : Fin (r + 1), f n.1) * f (r - j.1) =
      (∏ n : Fin (r + 1), f n.1) * f (r - j₀.1) := by
    calc (∏ n : Fin (r + 1), f n.1) * f (r - j.1)
        = (∏ a : Fin r, f (if a.1 < j₀.1 then r - a.1 else r - 1 - a.1)) *
            f (r - j₀.1) * f (r - j.1) := by rw [← ext_prod_skip r j₀ f]
      _ = (∏ a : Fin r, f (if a.1 < j.1 then r - a.1 else r - 1 - a.1)) *
            f (r - j.1) * f (r - j₀.1) := by rw [heqR]; ring
      _ = (∏ n : Fin (r + 1), f n.1) * f (r - j₀.1) := by rw [ext_prod_skip r j f]
  have hf_eq : f (r - j.1) = f (r - j₀.1) := mul_left_cancel₀ htot_ne hmul_eq
  have hcos_eq : Real.cos (Real.pi * ((2 * (r - j.1) + 1 : ℕ) : ℝ) / (4 * (r : ℝ))) =
      Real.cos (Real.pi * ((2 * (r - j₀.1) + 1 : ℕ) : ℝ) / (4 * (r : ℝ))) := by
    dsimp only [f] at hf_eq; linarith
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmem_Icc : ∀ n : ℕ, n ≤ r →
      Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (4 * (r : ℝ)) ∈ Set.Icc 0 Real.pi :=
      fun n hn ↦ by
    refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : ((2 * n + 1 : ℕ) : ℝ) ≤ 4 * (r : ℝ) := by
      exact_mod_cast (by omega : 2 * n + 1 ≤ 4 * r)
    nlinarith [Real.pi_pos]
  have harg := Real.strictAntiOn_cos.injOn (hmem_Icc (r - j.1) (by omega))
    (hmem_Icc (r - j₀.1) (by omega)) hcos_eq
  have hnum := congrArg (· * (4 * (r : ℝ))) harg
  rw [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at hnum
  have hnat : ((2 * (r - j.1) + 1 : ℕ) : ℝ) = ((2 * (r - j₀.1) + 1 : ℕ) : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero hnum
  have hnat' : 2 * (r - j.1) + 1 = 2 * (r - j₀.1) + 1 := Nat.cast_injective hnat
  exact hj (Fin.ext (by omega))

private lemma ext_sep_k_ge_two {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hk1 : k ≠ 1)
    {χ : Fin (r + 1) → AddMonoidAlgebra ℤ (Fin r → ℤ)}
    (hχ : ∀ j, χ j * soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r))
    {j₀ j : Fin (r + 1)} (hj : j ≠ j₀) :
    soOddCharEvalUnit (soOddRootUnit r k) (soOddExtWt r j₀ + soOddTwoRho r) (χ ⟨1, by omega⟩) ≠
      soOddCharEvalUnit (soOddRootUnit r k) (soOddExtWt r j + soOddTwoRho r)
        (χ ⟨1, by omega⟩) := by
  rw [soOddCharEvalUnit_root_eq_charEval, soOddCharEvalUnit_root_eq_charEval,
    soOddExt_one_eval (by omega) hχ, soOddExt_one_eval (by omega) hχ]
  intro heqC
  have heqR :
      (∑ a : Fin r,
        2 * Real.cos (2 * soOddRootTheta r k (soOddExtWt r j₀ + soOddTwoRho r) a)) =
      ∑ a : Fin r,
        2 * Real.cos (2 * soOddRootTheta r k (soOddExtWt r j + soOddTwoRho r) a) := by
    have h1 : (∑ a : Fin r, ((2 * Real.cos
          (2 * soOddRootTheta r k (soOddExtWt r j₀ + soOddTwoRho r) a) : ℝ) : ℂ)) =
        ∑ a : Fin r, ((2 * Real.cos
          (2 * soOddRootTheta r k (soOddExtWt r j + soOddTwoRho r) a) : ℝ) : ℂ) := by
      linear_combination heqC
    have hC : ((∑ a : Fin r, 2 * Real.cos
          (2 * soOddRootTheta r k (soOddExtWt r j₀ + soOddTwoRho r) a) : ℝ) : ℂ) =
        ((∑ a : Fin r, 2 * Real.cos
          (2 * soOddRootTheta r k (soOddExtWt r j + soOddTwoRho r) a) : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_sum] using h1
    exact Complex.ofReal_injective hC
  let m : ℕ := soOddLevelM r k
  have hm_ge : 2 * r + 1 ≤ m := by
    rw [show m = soOddLevelM r k from rfl, soOddLevelM_def]; omega
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (soOddLevelM_pos hr hk)
  let g : ℕ → ℝ :=
    fun n ↦ 2 * Real.cos (Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (m : ℝ))
  have hrew : ∀ i : Fin (r + 1),
      ∑ a : Fin r,
        2 * Real.cos (2 * soOddRootTheta r k (soOddExtWt r i + soOddTwoRho r) a) =
        ∑ a : Fin r, g (if a.1 < i.1 then r - a.1 else r - 1 - a.1) := fun i ↦ by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [g, soOddRootTheta_apply, ext_shift_eq r i a]
    congr 2
    split_ifs <;> push_cast <;> ring
  rw [hrew j₀, hrew j] at heqR
  have hg_eq : g (r - j₀.1) = g (r - j.1) := by
    have h1 := ext_sum_skip r j₀ g
    have h2 := ext_sum_skip r j g
    linarith
  have hcos_eq : Real.cos (Real.pi * ((2 * (r - j₀.1) + 1 : ℕ) : ℝ) / (m : ℝ)) =
      Real.cos (Real.pi * ((2 * (r - j.1) + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    dsimp only [g] at hg_eq; linarith
  have hmem_Icc : ∀ n : ℕ, n ≤ r →
      Real.pi * ((2 * n + 1 : ℕ) : ℝ) / (m : ℝ) ∈ Set.Icc 0 Real.pi := fun n hn ↦ by
    refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (by positivity)) hmR_pos.le, ?_⟩
    rw [div_le_iff₀ hmR_pos]
    have : ((2 * n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (by omega : 2 * n + 1 ≤ m)
    nlinarith [Real.pi_pos]
  have harg := Real.strictAntiOn_cos.injOn (hmem_Icc (r - j₀.1) (by omega))
    (hmem_Icc (r - j.1) (by omega)) hcos_eq
  have hnum := congrArg (· * (m : ℝ)) harg
  rw [div_mul_cancel₀ _ hmR_pos.ne', div_mul_cancel₀ _ hmR_pos.ne'] at hnum
  have hnat : ((2 * (r - j₀.1) + 1 : ℕ) : ℝ) = ((2 * (r - j.1) + 1 : ℕ) : ℝ) :=
    mul_left_cancel₀ Real.pi_ne_zero hnum
  have hnat' : 2 * (r - j₀.1) + 1 = 2 * (r - j.1) + 1 := Nat.cast_injective hnat
  exact hj (Fin.ext (by omega))

/-- **Pole-Free Exterior Projectors**: for every rank $r \ge 2$ and level $k \ge 1$, all $r + 1$
exterior projectors $P_{\Lambda^j}$ ($0 \le j \le r$) on $S^{\otimes 2}$ are regular (pole-free)
at `soOddRootVal r k`. -/
theorem exists_soOddExtProj_reg {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) :
    ∃ (W : Fin (r + 1) → Submodule (RatFunc ℂ) ((Fin 2 → Fin r → Bool) → RatFunc ℂ))
      (P : Fin (r + 1) → SoOddQHom (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)
        (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2))
      (P_reg : Fin (r + 1) → SoOddQHom
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 2)
        (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
          (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) 2)),
      (∀ j, soOddLiftHom (soOddRootVal_ne_zero r k) (P_reg j) = P j) ∧
      (∀ j,
        IsSoOddIrredSubmod (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (W j)) ∧
      (∀ j, ∃ u ∈ W j, u ≠ 0 ∧
        IsSoOddHW (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (soOddExtWt r j) u) ∧
      (∀ j, soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2) (W j) *
        soOddWeylDen r = soOddWeylNum r (soOddExtWt r j + soOddTwoRho r)) ∧
      (∀ j, (P j).comp (P j) = P j) ∧
      (∀ j u, (P j).toMatrix *ᵥ u ∈ W j) ∧
      (∀ j, ∀ u ∈ W j, (P j).toMatrix *ᵥ u = u) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → (P j₁).comp (P j₂) = SoOddQHom.zero _ _) ∧
      (∑ j : Fin (r + 1), (P j).toMatrix = 1) := by
  obtain ⟨W, P, hW_irr, hW_hw, hW_char, hW_fin, hP_tr, hP_idem, hP_mem, hP_id, hP_orth,
    hP_sum⟩ := generic_spinor_two_ext_decomp (r := r) (by omega)
  let c := soOddRootVal r k
  have hc : c ≠ 0 := soOddRootVal_ne_zero r k
  let sReg := soOddRegXUnit c hc
  let M_2_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg 2
  have hsum_id : (soOddLiftHom hc (SoOddQHom.id M_2_reg)).toMatrix =
      ∑ j : Fin (r + 1), (P j).toMatrix := by
    rw [soOddLiftHom_id, hP_sum]; rfl
  have hex_reg : ∀ j₀ : Fin (r + 1),
      ∃ Q_reg : SoOddQHom M_2_reg M_2_reg, soOddLiftHom hc Q_reg = P j₀ := by
    intro j₀
    by_cases hk1 : k = 1
    · subst hk1
      let M_1_reg := SoOddQMod.spinorPow r (SoOddRegAt c) sReg 1
      let Z : Unit → SoOddQHom M_2_reg M_2_reg :=
        fun _ ↦ spinorPowOpenHopf (SoOddQHom.id M_1_reg) 2
      let ev : Unit → Fin (r + 1) → SoOddRegAt c := fun _ j ↦
        soOddCharEvalUnit sReg (soOddExtWt r j + soOddTwoRho r) (soOddSpinorChar r)
      refine soOddMultiLagrange_reg hc j₀ (SoOddQHom.id M_2_reg) P hsum_id Z ev ?_ ?_
      · intro _ j
        rw [soOddLiftHom_openHopf, soOddLiftHom_id, soOddCharEvalUnit_reg_lift]
        obtain ⟨u, huW, hu0, hu_hw⟩ := hW_hw j
        have hchar1 : soOddSubmodChar
            (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 1) ⊤ =
            soOddSpinorChar r := by
          have h := soOddSubmodChar_tensorSpinorSubmod
            (s := soOddRatFuncXUnit)
            (⊤ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ))
          have htop : tensorSpinorSubmod
              (⊤ : Submodule (RatFunc ℂ) ((Fin 0 → Fin r → Bool) → RatFunc ℂ)) = ⊤ :=
            eq_top_iff.mpr fun _ _ _ ↦ trivial
          have h0 : soOddSubmodChar
              (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ = 1 := by
            ext w
            rw [coeff_soOddSubmodChar, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
              Finsupp.single_apply]
            by_cases hw : w = 0
            · subst hw
              have hws : soOddWeightSubspace
                  (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ 0 = ⊤ := by
                rw [eq_top_iff]; intro v _
                refine ⟨trivial, fun x hx ↦ (hx ?_).elim⟩
                simp [SoOddQMod.spinorPow_wt]
              rw [hws, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unique]
              simp
            · have hws : soOddWeightSubspace
                  (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 0) ⊤ w = ⊥ := by
                rw [Submodule.eq_bot_iff]; intro v hv; ext x
                exact hv.2 x (by simp [SoOddQMod.spinorPow_wt, Ne.symm hw])
              rw [hws, finrank_bot]; simp [Ne.symm hw]
          rw [htop, h0, one_mul] at h
          exact h
        rw [← hchar1]
        exact generic_irred_openHopf_proj (hW_irr j) huW hu0 hu_hw (P j) (hP_mem j)
          (SoOddQHom.id _) (by ext y x; simp) (fun _ ↦ trivial) (fun z _ ↦ by simp)
      · intro j hj
        refine ⟨(), ?_⟩
        rw [soOddCharEvalUnit_reg_ev, soOddCharEvalUnit_reg_ev]
        exact ext_sep_k_eq_one hr hj
    · obtain ⟨P1_reg, hP1_reg⟩ := exists_soOddExtProj_one_reg hr hk W P hW_irr hW_hw hW_fin
        hP_tr hP_idem hP_mem hP_id hP_sum
      let Z : Unit → SoOddQHom M_2_reg M_2_reg := fun _ ↦ spinorPowOpenHopf P1_reg 2
      let ev : Unit → Fin (r + 1) → SoOddRegAt c := fun _ j ↦
        soOddCharEvalUnit sReg (soOddExtWt r j + soOddTwoRho r)
          (soOddSubmodChar (SoOddQMod.spinorPow r (RatFunc ℂ) soOddRatFuncXUnit 2)
            (W ⟨1, by omega⟩))
      refine soOddMultiLagrange_reg hc j₀ (SoOddQHom.id M_2_reg) P hsum_id Z ev ?_ ?_
      · intro _ j
        rw [soOddLiftHom_openHopf, hP1_reg, soOddCharEvalUnit_reg_lift]
        obtain ⟨u, huW, hu0, hu_hw⟩ := hW_hw j
        exact generic_irred_openHopf_proj (hW_irr j) huW hu0 hu_hw (P j) (hP_mem j)
          (P ⟨1, by omega⟩) (hP_idem ⟨1, by omega⟩) (hP_mem ⟨1, by omega⟩)
          (hP_id ⟨1, by omega⟩)
      · intro j hj
        refine ⟨(), ?_⟩
        rw [soOddCharEvalUnit_reg_ev, soOddCharEvalUnit_reg_ev]
        exact ext_sep_k_ge_two hr hk hk1 hW_char hj
  exact ⟨W, P, fun j ↦ (hex_reg j).choose, fun j ↦ (hex_reg j).choose_spec,
    hW_irr, hW_hw, hW_char, hP_idem, hP_mem, hP_id, hP_orth, hP_sum⟩

end PoleFreeExterior

end CategoryTheory
