/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.HeatKernel

/-!
# Smooth Differential Operators, Heat Chains, and Right-Pushed Heat Traces

Unified right-pushing of powers of `|D|` across smooth operator chains interleaved with heat
kernels, smooth differential operators `∑_{j=0}^d c_j |D|^j` representing iterated Laplacian
commutators `∇^k(B)` and `S.nablaCommutatorProd`, trace-class and quantitative bounds, and cyclic
invariance of heat-chain traces via `τ + ε` regularization.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
namespace ConnesMoscovici

section AbsDiracCalculus

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma basis_ext {κ : Type*} (b : HilbertBasis κ ℂ H) {u v : H}
    (h : ∀ k : κ, ⟪b k, u⟫_ℂ = ⟪b k, v⟫_ℂ) : u = v :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h k]

omit [CompleteSpace H] in
theorem sobolevMem_finset_sum {κ ι : Type*} {b : HilbertBasis κ ℂ H} {lam : κ → ℝ}
    {m : ℕ} (s : Finset ι) {f : ι → H} (hf : ∀ i ∈ s, sobolevMem b lam m (f i)) :
    sobolevMem b lam m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, sobolevMem_iff]
      simp [summable_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact sobolevMem_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
theorem absDiracPowApply_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ)
    (c : ℂ) {x : H} (hx : sobolevMem b lam m x) :
    absDiracPowApply b lam m (c • x) (sobolevMem_smul c hx) =
      c • absDiracPowApply b lam m x hx := by
  refine basis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_smul_right, inner_smul_right,
    inner_basis_absDiracPowApply]
  ring

omit [CompleteSpace H] in
theorem absDiracPowApply_add_vec {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {x y : H} (hx : sobolevMem b lam m x) (hy : sobolevMem b lam m y) :
    absDiracPowApply b lam m (x + y) (sobolevMem_add hx hy) =
      absDiracPowApply b lam m x hx + absDiracPowApply b lam m y hy := by
  refine basis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_add_right, inner_add_right,
    inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, mul_add]

omit [CompleteSpace H] in
theorem absDiracPowApply_finset_sum {κ ι : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) (s : Finset ι) {f : ι → H} (hf : ∀ i ∈ s, sobolevMem b lam m (f i)) :
    absDiracPowApply b lam m (∑ i ∈ s, f i) (sobolevMem_finset_sum s hf) =
      ∑ i ∈ s.attach, absDiracPowApply b lam m (f i.1) (hf i.1 i.2) := by
  refine basis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_sum, inner_sum, Finset.mul_sum]
  rw [← Finset.sum_attach (s := s)
    (f := fun i ↦ ((|lam k| ^ m : ℝ) : ℂ) * ⟪b k, f i⟫_ℂ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_basis_absDiracPowApply]

/-- First-order commutator `|D|(B x) = B(|D| x) + δ(B) x` on `H^1(D)`. -/
theorem absDiracPowApply_one_smooth {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) {x : H}
    (hx : sobolevMem b lam 1 x) :
    absDiracPowApply b lam 1 (B x) (sobolevMem_apply_of_isSmoothFor S b lam heig 1 hB hx) =
      B (absDiracPowApply b lam 1 x hx) + smoothDerivIter S B 1 x := by
  have hx1 : x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
    (mem_absDirac_domain_iff_sobolevMem_one S b lam heig x).mpr hx
  have hBx1 : B x ∈ (PaperLib.SpectralTriple.absDirac S).domain :=
    (mem_absDirac_domain_iff_sobolevMem_one S b lam heig (B x)).mpr
      (sobolevMem_apply_of_isSmoothFor S b lam heig 1 hB hx)
  have h0 := smoothDerivIter_zero S hB
  have hc := smoothDerivIter_commutator S hB 0 ⟨x, hx1⟩
  have harg : (⟨smoothDerivIter S B 0 x,
      (smoothDerivIter_isOperatorLipschitz S hB 0).map_mem_domain ⟨x, hx1⟩⟩ :
        (PaperLib.SpectralTriple.absDirac S).domain) =
      ⟨B x, hBx1⟩ := Subtype.ext (congrFun (congrArg DFunLike.coe h0) x)
  rw [harg, h0] at hc
  have h1 := eq_add_of_sub_eq' hc
  rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨B x, hBx1⟩,
    absDirac_eq_absDiracPowApply_one S b lam heig ⟨x, hx1⟩] at h1
  exact h1

/-- Iterated Leibniz formula pushing `|D|^r` to the right past a smooth operator `B`:
`|D|^r (B x) = ∑_{j=0}^r C(r, j) δ^{r-j}(B) (|D|^j x)`. -/
theorem absDiracPowApply_smooth_binomial {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∀ (r : ℕ) {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) {x : H}
      (hx : sobolevMem b lam r x),
      absDiracPowApply b lam r (B x) (sobolevMem_apply_of_isSmoothFor S b lam heig r hB hx) =
        ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) •
          smoothDerivIter S B (r - j.1)
            (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hx)) := by
  intro r
  induction r with
  | zero =>
      intro B hB x hx
      rw [absDiracPowApply_zero, Fin.sum_univ_one]
      simp [smoothDerivIter_zero S hB, absDiracPowApply_zero]
  | succ r ih =>
      intro B hB x hx
      have hxr : sobolevMem b lam r x := sobolevMem_mono (Nat.le_succ r) hx
      have hBx : sobolevMem b lam (1 + r) (B x) := by
        simpa [Nat.add_comm] using sobolevMem_apply_of_isSmoothFor S b lam heig (r + 1) hB hx
      have hsplit : absDiracPowApply b lam (r + 1) (B x)
            (sobolevMem_apply_of_isSmoothFor S b lam heig (r + 1) hB hx) =
          absDiracPowApply b lam 1
            (absDiracPowApply b lam r (B x)
              (sobolevMem_apply_of_isSmoothFor S b lam heig r hB hxr))
            (by simpa [Nat.add_comm] using
              sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := r) hBx) := by
        refine basis_ext b fun k ↦ ?_
        rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply,
          inner_basis_absDiracPowApply, ← mul_assoc, ← Complex.ofReal_mul, pow_one,
          ← pow_succ']
      rw [hsplit]
      have hterm_sob : ∀ j : Fin (r + 1), sobolevMem b lam 1
          ((r.choose j.1 : ℂ) • smoothDerivIter S B (r - j.1)
            (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hxr))) := by
        intro j
        have hxj1 : sobolevMem b lam (1 + j.1) x := sobolevMem_mono (by omega) hx
        exact sobolevMem_smul _ (sobolevMem_apply_of_isSmoothFor S b lam heig 1
          (isSmoothFor_smoothDerivIter S hB (r - j.1))
          (sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := j.1) hxj1))
      have hih := ih hB hxr
      have hstep : absDiracPowApply b lam 1
            (absDiracPowApply b lam r (B x)
              (sobolevMem_apply_of_isSmoothFor S b lam heig r hB hxr))
            (by simpa [Nat.add_comm] using
              sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := r) hBx) =
          ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) •
            (smoothDerivIter S B (r - j.1)
                (absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx)) +
              smoothDerivIter S B (r - j.1 + 1)
                (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega) hx))) := by
        have hsum_eq := absDiracPowApply_finset_sum b lam 1 (Finset.univ : Finset (Fin (r + 1)))
          (fun j _ ↦ hterm_sob j)
        have hcongr_lhs : absDiracPowApply b lam 1
              (absDiracPowApply b lam r (B x)
                (sobolevMem_apply_of_isSmoothFor S b lam heig r hB hxr))
              (by simpa [Nat.add_comm] using
                sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := r) hBx) =
            absDiracPowApply b lam 1 (∑ j : Fin (r + 1), (r.choose j.1 : ℂ) •
              smoothDerivIter S B (r - j.1)
                (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hxr)))
              (sobolevMem_finset_sum Finset.univ fun j _ ↦ hterm_sob j) := by
          refine basis_ext b fun k ↦ ?_
          rw [inner_basis_absDiracPowApply b lam 1 _ _, inner_basis_absDiracPowApply b lam 1 _ _,
            hih]
        rw [hcongr_lhs, hsum_eq, ← Finset.sum_attach (s := (Finset.univ : Finset (Fin (r + 1))))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxj1 : sobolevMem b lam (1 + j.1.1) x := sobolevMem_mono (by omega) hx
        have hy1 : sobolevMem b lam 1 (absDiracPowApply b lam j.1.1 x
            (sobolevMem_mono (Nat.lt_succ_iff.mp j.1.2) hxr)) :=
          sobolevMem_absDiracPowApply (m₁ := 1) (m₂ := j.1.1) hxj1
        rw [absDiracPowApply_smul b lam 1 (r.choose j.1.1 : ℂ)
          (sobolevMem_apply_of_isSmoothFor S b lam heig 1
            (isSmoothFor_smoothDerivIter S hB (r - j.1.1)) hy1)]
        congr 1
        rw [absDiracPowApply_one_smooth S b lam heig (isSmoothFor_smoothDerivIter S hB (r - j.1.1))
          hy1, smoothDerivIter_smoothDerivIter S hB (r - j.1.1) 1]
        congr 2
        refine basis_ext b fun k ↦ ?_
        rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply,
          inner_basis_absDiracPowApply, ← mul_assoc, ← Complex.ofReal_mul, pow_one,
          ← pow_succ']
      rw [hstep]
      simp only [smul_add, Finset.sum_add_distrib]
      let term : Fin (r + 2) → H := fun j ↦
        smoothDerivIter S B (r + 1 - j.1)
          (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hx))
      have hrew1 : ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) •
            smoothDerivIter S B (r - j.1)
              (absDiracPowApply b lam (j.1 + 1) x (sobolevMem_mono (by omega) hx)) =
          ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) • term j.succ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term, Fin.val_succ]
        rw [Nat.succ_sub_succ]
      have hrew2 : ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) •
            smoothDerivIter S B (r - j.1 + 1)
              (absDiracPowApply b lam j.1 x (sobolevMem_mono (by omega) hx)) =
          ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) • term j.castSucc := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [term, Fin.val_castSucc]
        rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp j.2)]
      rw [hrew1, hrew2]
      change _ = ∑ j : Fin (r + 2), ((r + 1).choose j.1 : ℂ) • term j
      rw [Fin.sum_univ_succ (f := fun j : Fin (r + 2) ↦ ((r + 1).choose j.1 : ℂ) • term j)]
      have hpascal : ∑ j : Fin (r + 1), ((r + 1).choose j.succ.1 : ℂ) • term j.succ =
          (∑ j : Fin (r + 1), (r.choose j.1 : ℂ) • term j.succ) +
          ∑ j : Fin (r + 1), (r.choose (j.1 + 1) : ℂ) • term j.succ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ, Nat.choose_succ_succ, Nat.cast_add, add_smul]
      rw [hpascal]
      have htail : ∑ j : Fin (r + 1), (r.choose j.1 : ℂ) • term j.castSucc =
          ((r + 1).choose 0 : ℂ) • term 0 +
          ∑ j : Fin (r + 1), (r.choose (j.1 + 1) : ℂ) • term j.succ := by
        rw [Fin.sum_univ_succ (f := fun j : Fin (r + 1) ↦
            (r.choose j.1 : ℂ) • term j.castSucc),
          Fin.sum_univ_castSucc (f := fun j : Fin (r + 1) ↦
            (r.choose (j.1 + 1) : ℂ) • term j.succ)]
        simp only [Fin.val_zero, Fin.castSucc_zero, Fin.val_last, Nat.choose_zero_right,
          Nat.choose_succ_self, Nat.cast_zero, zero_smul, add_zero]
        congr 1
      rw [htail]; simp only [Fin.val_zero]; abel

theorem sobolevMem_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : sobolevMem b lam m x) :
    sobolevMem b lam m (heatOp b lam t x) := by
  rw [sobolevMem_iff] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hx
  rw [inner_basis_heatOp b lam ht k x, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have hle : Real.exp (-t * lam k ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam k)])
  have hmul : Real.exp (-t * lam k ^ 2) * ‖⟪b k, x⟫_ℂ‖ ≤ ‖⟪b k, x⟫_ℂ‖ := by
    nlinarith [norm_nonneg ⟪b k, x⟫_ℂ]
  have h1 : |lam k| ^ m * (Real.exp (-t * lam k ^ 2) * ‖⟪b k, x⟫_ℂ‖) ≤
      |lam k| ^ m * ‖⟪b k, x⟫_ℂ‖ :=
    mul_le_mul_of_nonneg_left hmul (pow_nonneg (abs_nonneg _) m)
  exact pow_le_pow_left₀ (by positivity) h1 2

theorem absDiracPowApply_heatOp_comm {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) {x : H} (hx : sobolevMem b lam m x) :
    absDiracPowApply b lam m (heatOp b lam t x) (sobolevMem_heatOp b lam m ht hx) =
      heatOp b lam t (absDiracPowApply b lam m x hx) := by
  refine basis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_basis_heatOp b lam ht k x,
    inner_basis_heatOp b lam ht k _, inner_basis_absDiracPowApply]
  ring

theorem absDiracPowHeat_mem_sobolevMem {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m₁ m₂ : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    sobolevMem b lam m₁ (absDiracPowHeat b lam m₂ t x) := by
  rw [← absDiracPowApply_heatOp b lam m₂ ht x]
  exact sobolevMem_absDiracPowApply (m₁ := m₁) (m₂ := m₂)
    (heatOp_mem_sobolevMem b lam (m₁ + m₂) ht x)

theorem absDiracPowApply_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m₁ m₂ : ℕ) {t : ℝ} (ht : 0 < t) (x : H) :
    absDiracPowApply b lam m₁ (absDiracPowHeat b lam m₂ t x)
        (absDiracPowHeat_mem_sobolevMem b lam m₁ m₂ ht x) =
      absDiracPowHeat b lam (m₁ + m₂) t x := by
  refine basis_ext b fun k ↦ ?_
  rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowHeat b lam m₂ ht k x,
    inner_basis_absDiracPowHeat b lam (m₁ + m₂) ht k x, pow_add]
  push_cast; ring

end AbsDiracCalculus

section ChainAndPush

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Interleaved product
`X 0 * e^{-τ 0 D²} * X 1 * e^{-τ 1 D²} * ... * X (k-1) * e^{-τ (k-1) D²}`. -/
def chainOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ}, (Fin k → (H →L[ℂ] H)) → (Fin k → ℝ) → (H →L[ℂ] H)
  | 0, _, _ => 1
  | _ + 1, X, τ =>
      X 0 * heatOp b lam (τ 0) * chainOp b lam (fun i ↦ X i.succ) (fun i ↦ τ i.succ)

@[simp] theorem chainOp_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 0 → (H →L[ℂ] H)) (τ : Fin 0 → ℝ) :
    chainOp b lam X τ = 1 := by rw [chainOp]

theorem chainOp_succ {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) {k : ℕ}
    (X : Fin (k + 1) → (H →L[ℂ] H)) (τ : Fin (k + 1) → ℝ) :
    chainOp b lam X τ =
      X 0 * heatOp b lam (τ 0) * chainOp b lam (fun i ↦ X i.succ) (fun i ↦ τ i.succ) := by
  rw [chainOp]

theorem norm_chainOp_le {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (τ : Fin k → ℝ),
      ‖chainOp b lam X τ‖ ≤ ∏ i : Fin k, ‖X i‖
  | 0, _, _ => by
      simp only [chainOp_zero, Finset.univ_eq_empty, Finset.prod_empty]
      exact ContinuousLinearMap.norm_id_le
  | k + 1, X, τ => by
      rw [chainOp_succ, Fin.prod_univ_succ]
      have h1 : ‖X 0 * heatOp b lam (τ 0)‖ ≤ ‖X 0‖ := by
        calc ‖X 0 * heatOp b lam (τ 0)‖
            ≤ ‖X 0‖ * ‖heatOp b lam (τ 0)‖ := opNorm_comp_le _ _
          _ ≤ ‖X 0‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_heatOp_le_one b lam (τ 0)) (norm_nonneg _)
          _ = ‖X 0‖ := mul_one _
      calc ‖X 0 * heatOp b lam (τ 0) *
              chainOp b lam (fun i ↦ X i.succ) (fun i ↦ τ i.succ)‖
          ≤ ‖X 0 * heatOp b lam (τ 0)‖ *
              ‖chainOp b lam (fun i ↦ X i.succ) (fun i ↦ τ i.succ)‖ := opNorm_comp_le _ _
        _ ≤ ‖X 0‖ * ∏ i : Fin k, ‖X i.succ‖ :=
            mul_le_mul h1 (norm_chainOp_le b lam _ _) (norm_nonneg _) (norm_nonneg _)

/-- Strong continuity of `τ ↦ chainOp b lam X τ v` on `{τ | ∀ i, 0 ≤ τ i}`. -/
theorem continuousOn_chainOp_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (v : H),
      ContinuousOn (fun τ : Fin k → ℝ ↦ chainOp b lam X τ v) {τ | ∀ i, 0 ≤ τ i}
  | 0, _, v => by
      simp only [chainOp_zero, one_apply_eq_self]
      exact continuousOn_const
  | k + 1, X, v => by
      have h1 : ∀ w : H, ContinuousOn (fun τ : Fin (k + 1) → ℝ ↦
          (X 0 * heatOp b lam (τ 0)) w) {τ | ∀ i, 0 ≤ τ i} := fun w ↦ by
        have hc : ContinuousOn (fun τ : Fin (k + 1) → ℝ ↦ heatOp b lam (τ 0) w)
            {τ | ∀ i, 0 ≤ τ i} :=
          (continuousOn_heatOp_apply b lam w).comp (continuous_apply 0).continuousOn
            (fun τ hτ ↦ hτ 0)
        simpa only [mul_apply_eq_comp, Function.comp_def] using
          (X 0).continuous.continuousOn.comp hc (Set.mapsTo_univ _ _)
      have h2 : ∀ w : H, ContinuousOn (fun τ : Fin (k + 1) → ℝ ↦
          chainOp b lam (fun i ↦ X i.succ) (fun i ↦ τ i.succ) w)
          {τ | ∀ i, 0 ≤ τ i} := fun w ↦
        (continuousOn_chainOp_apply b lam (fun i ↦ X i.succ) w).comp
          (continuous_pi fun i ↦ continuous_apply i.succ).continuousOn
          (fun τ hτ i ↦ hτ i.succ)
      exact continuousOn_mul_apply_of_strong (M := ‖X 0‖)
        (fun τ _ ↦ by
          calc ‖X 0 * heatOp b lam (τ 0)‖
              ≤ ‖X 0‖ * ‖heatOp b lam (τ 0)‖ := opNorm_comp_le _ _
            _ ≤ ‖X 0‖ * 1 :=
                mul_le_mul_of_nonneg_left (norm_heatOp_le_one b lam _) (norm_nonneg _)
            _ = ‖X 0‖ := mul_one _)
        h1 h2 v

theorem sobolevMem_chainOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∀ {k : ℕ} {X : Fin k → (H →L[ℂ] H)},
      (∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) →
      ∀ {τ : Fin k → ℝ}, (∀ i, 0 ≤ τ i) → ∀ (m : ℕ) {x : H},
      sobolevMem b lam m x → sobolevMem b lam m (chainOp b lam X τ x)
  | 0, _, _, _, _, _, _, hx => by simpa [chainOp_zero] using hx
  | _ + 1, X, hX, τ, hτ, m, x, hx => by
      rw [chainOp_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      exact sobolevMem_apply_of_isSmoothFor S b lam heig m (hX 0)
        (sobolevMem_heatOp b lam m (hτ 0)
          (sobolevMem_chainOp S b lam heig (fun i ↦ hX i.succ) (fun i ↦ hτ i.succ) m hx))

/-- Heat factor `|D|^m e^{-t D²}` defined as `heatOp b lam t` when `m = 0` (so `t = 0` gives `1`)
and `absDiracPowHeat b lam m t` when `m ≠ 0`. Agrees with `absDiracPowHeat` for `t > 0`. -/
def powHeatFactor {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) (t : ℝ) :
    H →L[ℂ] H :=
  if m = 0 then heatOp b lam t else absDiracPowHeat b lam m t

theorem powHeatFactor_eq_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    powHeatFactor b lam m t = absDiracPowHeat b lam m t := by
  unfold powHeatFactor
  split_ifs with hm
  · subst hm; exact (absDiracPowHeat_zero_pow b lam ht).symm
  · rfl

@[simp] theorem powHeatFactor_zero {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (t : ℝ) :
    powHeatFactor b lam 0 t = heatOp b lam t := by
  simp [powHeatFactor]

theorem powHeatFactor_zero_zero {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    powHeatFactor b lam 0 0 = 1 := by
  simp [powHeatFactor]

/-- Interleaved product
`X 0 * (|D|^{r 0} e^{-τ 0 D²}) * ... * X (k-1) * (|D|^{r (k-1)} e^{-τ (k-1) D²})`. -/
def powHeatChain {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ}, (Fin k → (H →L[ℂ] H)) → (Fin k → ℕ) → (Fin k → ℝ) →
      (H →L[ℂ] H)
  | 0, _, _, _ => 1
  | _ + 1, X, r, τ =>
      X 0 * powHeatFactor b lam (r 0) (τ 0) *
        powHeatChain b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ)

@[simp] theorem powHeatChain_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (X : Fin 0 → (H →L[ℂ] H)) (r : Fin 0 → ℕ) (τ : Fin 0 → ℝ) :
    powHeatChain b lam X r τ = 1 := by rw [powHeatChain]

theorem powHeatChain_succ {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) {k : ℕ}
    (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ) (τ : Fin (k + 1) → ℝ) :
    powHeatChain b lam X r τ =
      X 0 * powHeatFactor b lam (r 0) (τ 0) *
        powHeatChain b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ) := by
  rw [powHeatChain]

theorem sobolevMem_powHeatFactor {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (hmt : m = 0 ∨ 0 < t) (n : ℕ)
    {y : H} (hy : ∀ l, sobolevMem b lam l y) :
    sobolevMem b lam n (powHeatFactor b lam m t y) := by
  unfold powHeatFactor
  split_ifs with hm
  · exact sobolevMem_heatOp b lam n ht0 (hy n)
  · have ht : 0 < t := hmt.resolve_left hm
    exact absDiracPowHeat_mem_sobolevMem b lam n m ht y

theorem absDiracPowApply_powHeatFactor {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (hmt : m = 0 ∨ 0 < t) (j : ℕ)
    {y : H} (hy : ∀ l, sobolevMem b lam l y) :
    absDiracPowApply b lam j (powHeatFactor b lam m t y)
        (sobolevMem_powHeatFactor b lam ht0 hmt j hy) =
      heatOp b lam t (absDiracPowApply b lam (j + m) y (hy (j + m))) := by
  by_cases hm : m = 0
  · subst hm
    refine basis_ext b fun k ↦ ?_
    rw [inner_basis_absDiracPowApply, powHeatFactor, ite_eq_left rfl,
      inner_basis_heatOp b lam ht0 k y, inner_basis_heatOp b lam ht0 k _,
      inner_basis_absDiracPowApply, Nat.add_zero]
    ring
  · have ht : 0 < t := hmt.resolve_left hm
    refine basis_ext b fun k ↦ ?_
    rw [inner_basis_absDiracPowApply, powHeatFactor_eq_absDiracPowHeat b lam m ht,
      inner_basis_absDiracPowHeat b lam m ht k y, inner_basis_heatOp b lam ht0 k _,
      inner_basis_absDiracPowApply, pow_add]
    push_cast; ring

theorem sobolevMem_powHeatChain_absDiracPowHeat {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∀ {k : ℕ} {X : Fin k → (H →L[ℂ] H)},
      (∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) →
      ∀ {r : Fin k → ℕ} {τ : Fin k → ℝ},
        (∀ i, 0 ≤ τ i ∧ (r i = 0 ∨ 0 < τ i)) →
      ∀ (r_end : ℕ) {t : ℝ}, 0 < t → ∀ (m : ℕ) (x : H),
      sobolevMem b lam m (powHeatChain b lam X r τ (absDiracPowHeat b lam r_end t x))
  | 0, _, _, _, _, _, r_end, t, ht, m, x => by
      simpa [powHeatChain_zero] using absDiracPowHeat_mem_sobolevMem b lam m r_end ht x
  | _ + 1, X, hX, r, τ, hτ, r_end, t, ht, m, x => by
      rw [powHeatChain_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      have hy : ∀ l, sobolevMem b lam l
          (powHeatChain b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ)
            (absDiracPowHeat b lam r_end t x)) := fun l ↦
        sobolevMem_powHeatChain_absDiracPowHeat S b lam heig (fun i ↦ hX i.succ)
          (fun i ↦ hτ i.succ) r_end ht l x
      exact sobolevMem_apply_of_isSmoothFor S b lam heig m (hX 0)
        (sobolevMem_powHeatFactor b lam (hτ 0).1 (hτ 0).2 m hy)

/-- Combinatorial expansion pushing `|D|^{acc}` and all interior powers `|D|^{r_i}` right past a
chain `X_0, ..., X_{k-1}` into a finite list of `(coeff, derivedChain, totalRightPower)` triples. -/
def pushAllAbsDiracTerms (S : SpectralTriple A H) :
    ∀ {k : ℕ}, (Fin k → (H →L[ℂ] H)) → (Fin k → ℕ) → ℕ →
      List (ℂ × (Fin k → (H →L[ℂ] H)) × ℕ)
  | 0, _, _, acc => [(1, Fin.elim0, acc)]
  | _ + 1, X, r, acc =>
      (List.finRange (acc + 1)).flatMap fun j ↦
        (pushAllAbsDiracTerms S (fun i ↦ X i.succ) (fun i ↦ r i.succ) (j.1 + r 0)).map fun p ↦
          ((acc.choose j.1 : ℂ) * p.1,
           Fin.cons (smoothDerivIter S (X 0) (acc - j.1)) p.2.1,
           p.2.2)

/-- Every term produced by `pushAllAbsDiracTerms` consists of smooth operators and has total right
power bounded by `acc + ∑ i, r i`. -/
theorem pushAllAbsDiracTerms_prop (S : SpectralTriple A H) :
    ∀ {k : ℕ} {X : Fin k → (H →L[ℂ] H)},
      (∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) →
      ∀ (r : Fin k → ℕ) (acc : ℕ) {p : ℂ × (Fin k → (H →L[ℂ] H)) × ℕ},
      p ∈ pushAllAbsDiracTerms S X r acc →
        (∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (p.2.1 i)) ∧
          p.2.2 ≤ acc + ∑ i : Fin k, r i
  | 0, _, _, _, acc, p, hp => by
      simp only [pushAllAbsDiracTerms, List.mem_singleton] at hp
      subst hp
      exact ⟨fun i ↦ Fin.elim0 i, by simp⟩
  | _ + 1, X, hX, r, acc, p, hp => by
      simp only [pushAllAbsDiracTerms, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨j, _, q, hq, rfl⟩
      obtain ⟨hq_sm, hq_le⟩ :=
        pushAllAbsDiracTerms_prop S (fun i ↦ hX i.succ) (fun i ↦ r i.succ) (j.1 + r 0) hq
      refine ⟨fun i ↦ Fin.cases
        (isSmoothFor_smoothDerivIter S (hX 0) (acc - j.1)) hq_sm i, ?_⟩
      dsimp only
      rw [Fin.sum_univ_succ]
      have hj : j.1 ≤ acc := Nat.lt_succ_iff.mp j.2
      omega

/-- Operator formed by summing the right-pushed heat-chain terms of `pushAllAbsDiracTerms` against
a terminal `absDiracPowHeat b lam (deg + r_end) t`. Well-defined for all `τ ≥ 0` and `t > 0`. -/
def pushAllAbsDiracOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (acc : ℕ)
    (τ : Fin k → ℝ) (r_end : ℕ) (t : ℝ) : H →L[ℂ] H :=
  ((pushAllAbsDiracTerms S X r acc).map fun p ↦
    p.1 • (chainOp b lam p.2.1 τ * absDiracPowHeat b lam (p.2.2 + r_end) t)).sum

omit [CompleteSpace H] in
private lemma list_sum_apply {L : List (H →L[ℂ] H)} (x : H) :
    L.sum x = (L.map fun T ↦ T x).sum := by
  induction L with
  | nil => simp
  | cons a l ih => simp [ih]

omit [CompleteSpace H] in
private lemma list_sum_map_mul_left (T : H →L[ℂ] H) {α : Type*} (l : List α)
    (f : α → (H →L[ℂ] H)) :
    (l.map fun a ↦ T * f a).sum = T * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

omit [CompleteSpace H] in
private lemma list_sum_map_smul_left (c : ℂ) {α : Type*} (l : List α)
    (f : α → (H →L[ℂ] H)) :
    (l.map fun a ↦ c • f a).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, smul_add]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma list_sum_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → H) :
    ((l.flatMap g).map f).sum = (l.map fun x ↦ ((g x).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma list_sum_finRange_eq_finset {n : ℕ} (f : Fin n → H) :
    ((List.finRange n).map f).sum = ∑ j : Fin n, f j := by
  rw [Fin.sum_univ_def]

/-- Action identity: for `τ ≥ 0` with `r i = 0 ∨ 0 < τ i` and `t > 0`, `|D|^{acc}` applied to
`powHeatChain b lam X r τ (|D|^{r_end} e^{-t D²} x)` equals `pushAllAbsDiracOp ... x`. -/
theorem absDiracPowApply_powHeatChain_eq {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    ∀ {k : ℕ} {X : Fin k → (H →L[ℂ] H)}
      (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
      {r : Fin k → ℕ} (acc : ℕ) {τ : Fin k → ℝ}
      (hτ : ∀ i, 0 ≤ τ i ∧ (r i = 0 ∨ 0 < τ i))
      (r_end : ℕ) {t : ℝ} (ht : 0 < t) (x : H),
      absDiracPowApply b lam acc
          (powHeatChain b lam X r τ (absDiracPowHeat b lam r_end t x))
          (sobolevMem_powHeatChain_absDiracPowHeat S b lam heig hX hτ r_end ht acc x) =
        pushAllAbsDiracOp S b lam X r acc τ r_end t x
  | 0, X, _, r, acc, τ, _, r_end, t, ht, x => by
      simp only [powHeatChain_zero, one_apply_eq_self, pushAllAbsDiracOp, pushAllAbsDiracTerms,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
        chainOp_zero, one_mul]
      exact absDiracPowApply_absDiracPowHeat b lam acc r_end ht x
  | k + 1, X, hX, r, acc, τ, hτ, r_end, t, ht, x => by
      set y := powHeatChain b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ)
        (absDiracPowHeat b lam r_end t x)
      have hy_sob : ∀ m : ℕ, sobolevMem b lam m y := fun m ↦
        sobolevMem_powHeatChain_absDiracPowHeat S b lam heig (fun i ↦ hX i.succ)
          (fun i ↦ hτ i.succ) r_end ht m x
      have hmid_sob : sobolevMem b lam acc (powHeatFactor b lam (r 0) (τ 0) y) :=
        sobolevMem_powHeatFactor b lam (hτ 0).1 (hτ 0).2 acc hy_sob
      have hstep := absDiracPowApply_smooth_binomial S b lam heig acc (hX 0) hmid_sob
      have hlhs : absDiracPowApply b lam acc
            (powHeatChain b lam X r τ (absDiracPowHeat b lam r_end t x))
            (sobolevMem_powHeatChain_absDiracPowHeat S b lam heig hX hτ r_end ht acc x) =
          absDiracPowApply b lam acc (X 0 (powHeatFactor b lam (r 0) (τ 0) y))
            (sobolevMem_apply_of_isSmoothFor S b lam heig acc (hX 0) hmid_sob) := by
        refine basis_ext b fun n ↦ ?_
        rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, powHeatChain_succ,
          mul_apply_eq_comp, mul_apply_eq_comp]
      rw [hlhs, hstep]
      have hterm_eq : ∀ j : Fin (acc + 1),
          (acc.choose j.1 : ℂ) • smoothDerivIter S (X 0) (acc - j.1)
            (absDiracPowApply b lam j.1 (powHeatFactor b lam (r 0) (τ 0) y)
              (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hmid_sob)) =
          ((acc.choose j.1 : ℂ) • (smoothDerivIter S (X 0) (acc - j.1) * heatOp b lam (τ 0) *
            pushAllAbsDiracOp S b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (j.1 + r 0)
              (fun i ↦ τ i.succ) r_end t)) x := by
        intro j
        have h1 : absDiracPowApply b lam j.1 (powHeatFactor b lam (r 0) (τ 0) y)
              (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hmid_sob) =
            heatOp b lam (τ 0) (absDiracPowApply b lam (j.1 + r 0) y (hy_sob (j.1 + r 0))) := by
          have haux := absDiracPowApply_powHeatFactor b lam (hτ 0).1 (hτ 0).2 j.1 hy_sob
          refine basis_ext b fun n ↦ ?_
          rw [inner_basis_absDiracPowApply, ← haux, inner_basis_absDiracPowApply]
        rw [h1, absDiracPowApply_powHeatChain_eq S b lam heig (fun i ↦ hX i.succ)
          (j.1 + r 0) (fun i ↦ hτ i.succ) r_end ht x]
        simp [mul_apply_eq_comp]
      simp_rw [hterm_eq]
      rw [← list_sum_finRange_eq_finset]
      rw [pushAllAbsDiracOp, pushAllAbsDiracTerms, list_sum_apply, List.map_map, list_sum_flatMap]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      have hinner : ((pushAllAbsDiracTerms S (fun i ↦ X i.succ)
            (fun i ↦ r i.succ) (j.1 + r 0)).map
            fun p ↦ ((acc.choose j.1 : ℂ) * p.1) •
              (chainOp b lam (Fin.cons (smoothDerivIter S (X 0) (acc - j.1)) p.2.1) τ *
                absDiracPowHeat b lam (p.2.2 + r_end) t)).sum =
          (acc.choose j.1 : ℂ) • (smoothDerivIter S (X 0) (acc - j.1) * heatOp b lam (τ 0) *
            pushAllAbsDiracOp S b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ) (j.1 + r 0)
              (fun i ↦ τ i.succ) r_end t) := by
        rw [pushAllAbsDiracOp, ← list_sum_map_mul_left, ← list_sum_map_smul_left]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        rw [chainOp_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_smul, mul_smul_comm, mul_assoc]
      have hx_eq := congrFun (congrArg DFunLike.coe hinner.symm) x
      rw [list_sum_apply, List.map_map] at hx_eq
      rw [List.map_map]
      exact hx_eq

/-- Operator equality for `acc = 0` when `∀ i, 0 ≤ τ i ∧ (r i = 0 ∨ 0 < τ i)` and `t > 0`:
`powHeatChain b lam X r τ * |D|^{r_end} e^{-t D²} = pushAllAbsDiracOp ...`. -/
theorem powHeatChain_mul_absDiracPowHeat_eq_pushAll {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {k : ℕ} {X : Fin k → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {r : Fin k → ℕ} {τ : Fin k → ℝ} (hτ : ∀ i, 0 ≤ τ i ∧ (r i = 0 ∨ 0 < τ i))
    (r_end : ℕ) {t : ℝ} (ht : 0 < t) :
    powHeatChain b lam X r τ * absDiracPowHeat b lam r_end t =
      pushAllAbsDiracOp S b lam X r 0 τ r_end t := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h := absDiracPowApply_powHeatChain_eq S b lam heig hX 0 hτ r_end ht x
  rwa [absDiracPowApply_zero, ← mul_apply_eq_comp] at h

/-- Trace-class membership of `pushAllAbsDiracOp` for ANY `τ` and `t > 0`. -/
theorem isTraceClass_pushAllAbsDiracOp {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (acc : ℕ) (τ : Fin k → ℝ)
    (r_end : ℕ) {t : ℝ} (ht : 0 < t) :
    IsTraceClass (pushAllAbsDiracOp S b lam X r acc τ r_end t) := by
  rw [pushAllAbsDiracOp]
  generalize pushAllAbsDiracTerms S X r acc = L
  induction L with
  | nil => simp [isTraceClass_zero]
  | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact isTraceClass_add
        (isTraceClass_smul p.1 (isTraceClass_mul_left _
          (isTraceClass_absDiracPowHeat b lam hfin hs hsumm (p.2.2 + r_end) ht))) ih

private lemma continuousOn_chainOp_mul_heatOp_shift {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (Y : Fin k → (H →L[ℂ] H)) (δ : ℝ) (v : H) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ ↦
        (chainOp b lam Y q.1 * heatOp b lam (q.2 - δ)) v)
      ({τ : Fin k → ℝ | ∀ i, 0 ≤ τ i} ×ˢ Set.Ioi δ) := by
  let U : Set ((Fin k → ℝ) × ℝ) := {τ : Fin k → ℝ | ∀ i, 0 ≤ τ i} ×ˢ Set.Ioi δ
  have h1 : ∀ w : H,
      ContinuousOn (fun q : (Fin k → ℝ) × ℝ ↦ chainOp b lam Y q.1 w) U := fun w ↦
    ContinuousOn.comp
      (g := fun τ : Fin k → ℝ ↦ chainOp b lam Y τ w)
      (f := fun q : (Fin k → ℝ) × ℝ ↦ q.1)
      (continuousOn_chainOp_apply b lam Y w) continuous_fst.continuousOn (fun _ hq ↦ hq.1)
  have h2 : ∀ w : H,
      ContinuousOn (fun q : (Fin k → ℝ) × ℝ ↦ heatOp b lam (q.2 - δ) w) U := fun w ↦
    ContinuousOn.comp
      (g := fun t : ℝ ↦ heatOp b lam t w)
      (f := fun q : (Fin k → ℝ) × ℝ ↦ q.2 - δ)
      (continuousOn_heatOp_apply b lam w)
      (continuous_snd.sub continuous_const).continuousOn
      (fun _ hq ↦ sub_nonneg.mpr (Set.mem_Ioi.mp hq.2).le)
  exact continuousOn_mul_apply_of_strong
    (P := fun q : (Fin k → ℝ) × ℝ ↦ chainOp b lam Y q.1)
    (Q := fun q : (Fin k → ℝ) × ℝ ↦ heatOp b lam (q.2 - δ))
    (M := ∏ i : Fin k, ‖Y i‖)
    (fun q _ ↦ norm_chainOp_le b lam Y q.1) h1 h2 v

/-- Joint continuity of `(τ, t) ↦ hilbertTrace (pushAllAbsDiracOp ... τ r_end t)` on
`{τ | ∀ i, 0 ≤ τ i} ×ˢ Ioi 0`. -/
theorem continuousOn_hilbertTrace_pushAllAbsDiracOp {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (acc : ℕ) (r_end : ℕ) :
    ContinuousOn (fun q : (Fin k → ℝ) × ℝ ↦
        hilbertTrace (pushAllAbsDiracOp S b lam X r acc q.1 r_end q.2))
      ({τ : Fin k → ℝ | ∀ i, 0 ≤ τ i} ×ˢ Set.Ioi (0 : ℝ)) := by
  intro ⟨τ₀, t₀⟩ ⟨hτ₀, ht₀⟩
  have ht₀pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  set δ := t₀ / 2
  have hδ : 0 < δ := half_pos ht₀pos
  let U : Set ((Fin k → ℝ) × ℝ) := {τ : Fin k → ℝ | ∀ i, 0 ≤ τ i} ×ˢ Set.Ioi δ
  have hU_mem :
      U ∈ 𝓝[{τ : Fin k → ℝ | ∀ i, 0 ≤ τ i} ×ˢ Set.Ioi (0 : ℝ)]
        (τ₀, t₀) := by
    have hopen : IsOpen (Set.univ ×ˢ Set.Ioi δ : Set ((Fin k → ℝ) × ℝ)) :=
      isOpen_univ.prod isOpen_Ioi
    have hmem_open : (τ₀, t₀) ∈ (Set.univ ×ˢ Set.Ioi δ : Set ((Fin k → ℝ) × ℝ)) :=
      ⟨trivial, Set.mem_Ioi.mpr (by dsimp [δ]; linarith)⟩
    refine Filter.mem_of_superset (inter_mem (nhdsWithin_le_nhds (hopen.mem_nhds hmem_open))
      self_mem_nhdsWithin) ?_
    rintro ⟨τ, t⟩ ⟨⟨_, htδ⟩, ⟨hτ, _⟩⟩
    exact ⟨hτ, htδ⟩
  suffices hcontU : ContinuousOn (fun q : (Fin k → ℝ) × ℝ ↦
      hilbertTrace (pushAllAbsDiracOp S b lam X r acc q.1 r_end q.2)) U from
    (hcontU (τ₀, t₀)
      ⟨hτ₀, Set.mem_Ioi.mpr (by dsimp [δ]; linarith)⟩).mono_of_mem_nhdsWithin hU_mem
  have hrew : Set.EqOn
      (fun q : (Fin k → ℝ) × ℝ ↦
        hilbertTrace (pushAllAbsDiracOp S b lam X r acc q.1 r_end q.2))
      (fun q : (Fin k → ℝ) × ℝ ↦ ((pushAllAbsDiracTerms S X r acc).map fun p ↦
        p.1 * hilbertTrace ((chainOp b lam p.2.1 q.1 * heatOp b lam (q.2 - δ)) *
          absDiracPowHeat b lam (p.2.2 + r_end) δ)).sum) U := by
    rintro ⟨τ, t⟩ ⟨_, ht⟩
    have htδ : 0 < t - δ := sub_pos.mpr (Set.mem_Ioi.mp ht)
    have ht_pos : 0 < t := by linarith
    have hfac : ∀ m : ℕ, absDiracPowHeat b lam m t =
        heatOp b lam (t - δ) * absDiracPowHeat b lam m δ := fun m ↦ by
      rw [heatOp_mul_absDiracPowHeat b lam m htδ.le hδ, sub_add_cancel]
    dsimp only
    rw [pushAllAbsDiracOp]
    generalize pushAllAbsDiracTerms S X r acc = L
    induction L with
    | nil => simp [hilbertTrace_zero]
    | cons p l ih =>
        have htc_p : IsTraceClass (p.1 • (chainOp b lam p.2.1 τ *
            absDiracPowHeat b lam (p.2.2 + r_end) t)) :=
          isTraceClass_smul _ (isTraceClass_mul_left _
            (isTraceClass_absDiracPowHeat b lam hfin hs hsumm _ ht_pos))
        have htc_l : IsTraceClass ((l.map fun p ↦ p.1 • (chainOp b lam p.2.1 τ *
            absDiracPowHeat b lam (p.2.2 + r_end) t)).sum) := by
          clear ih htc_p p
          induction l with
          | nil => simp [isTraceClass_zero]
          | cons q l' ihl =>
              simp only [List.map_cons, List.sum_cons]
              exact isTraceClass_add
                (isTraceClass_smul _ (isTraceClass_mul_left _
                  (isTraceClass_absDiracPowHeat b lam hfin hs hsumm _ ht_pos))) ihl
        simp only [List.map_cons, List.sum_cons]
        rw [hilbertTrace_add htc_p htc_l, ih, hilbertTrace_smul, hfac, ← mul_assoc]
  refine ContinuousOn.congr ?_ hrew
  generalize pushAllAbsDiracTerms S X r acc = L
  induction L with
  | nil => simpa using continuousOn_const
  | cons p l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ContinuousOn.add (continuousOn_const.mul ?_) ih
      have hsumm_m := (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm
        (p.2.2 + r_end) hδ).1
      refine continuousOn_hilbertTrace_strong_mul_absDiracPowHeat b lam (p.2.2 + r_end) hδ
        hsumm_m (M := ∏ i : Fin k, ‖p.2.1 i‖) (fun q _ ↦ ?_)
        (continuousOn_chainOp_mul_heatOp_shift b lam p.2.1 δ)
      calc ‖chainOp b lam p.2.1 q.1 * heatOp b lam (q.2 - δ)‖
          ≤ ‖chainOp b lam p.2.1 q.1‖ * ‖heatOp b lam (q.2 - δ)‖ := opNorm_comp_le _ _
        _ ≤ (∏ i : Fin k, ‖p.2.1 i‖) * 1 :=
            mul_le_mul (norm_chainOp_le b lam p.2.1 q.1) (norm_heatOp_le_one b lam _)
              (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        _ = ∏ i : Fin k, ‖p.2.1 i‖ := mul_one _

/-- Quantitative trace bound for `pushAllAbsDiracOp`: for all `τ` and `0 < t ≤ 1`,
`‖hilbertTrace (pushAllAbsDiracOp ...)‖ ≤ C * t ^ (-(acc + ∑ r_i + r_end + s) / 2)`. -/
theorem norm_hilbertTrace_pushAllAbsDiracOp_le {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin k → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin k → ℕ) (acc r_end : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Fin k → ℝ) {t : ℝ}, 0 < t → t ≤ 1 →
      ‖hilbertTrace (pushAllAbsDiracOp S b lam X r acc τ r_end t)‖ ≤
        C * t ^ (-(((acc + ∑ i : Fin k, r i + r_end : ℕ) : ℝ) + s) / 2) := by
  classical
  set M_deg : ℕ := acc + ∑ i : Fin k, r i + r_end
  set S_zeta : ℝ := ∑' n : κ, if lam n = 0 then (0 : ℝ) else |lam n| ^ (-s)
  have hS_zeta : 0 ≤ S_zeta := tsum_nonneg fun n ↦ by split_ifs <;> positivity
  let termBound : ℂ × (Fin k → (H →L[ℂ] H)) × ℕ → ℝ := fun p ↦
    ‖p.1‖ * (∏ i : Fin k, ‖p.2.1 i‖) *
      ((hfin.toFinset.card : ℝ) +
        (1 + ((Nat.ceil ((((p.2.2 + r_end : ℕ) : ℝ) + s) / 2)).factorial : ℝ)) * S_zeta)
  refine ⟨((pushAllAbsDiracTerms S X r acc).map termBound).sum, ?_, ?_⟩
  · refine List.sum_nonneg ?_
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨p, _, rfl⟩
    dsimp only [termBound]
    have hprod : 0 ≤ ∏ i : Fin k, ‖p.2.1 i‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  · intro τ t ht ht1
    have hmem : ∀ p ∈ pushAllAbsDiracTerms S X r acc, p.2.2 + r_end ≤ M_deg := fun p hp ↦ by
      have := (pushAllAbsDiracTerms_prop S hX r acc hp).2
      omega
    rw [pushAllAbsDiracOp]
    revert hmem
    generalize pushAllAbsDiracTerms S X r acc = L
    intro hmem
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil, hilbertTrace_zero, norm_zero, zero_mul, le_refl]
    | cons p l ih =>
        have hp_le : p.2.2 + r_end ≤ M_deg := hmem p (List.mem_cons_self ..)
        have hl_le : ∀ q ∈ l, q.2.2 + r_end ≤ M_deg := fun q hq ↦
          hmem q (List.mem_cons_of_mem p hq)
        have htc_p : IsTraceClass (p.1 • (chainOp b lam p.2.1 τ *
            absDiracPowHeat b lam (p.2.2 + r_end) t)) :=
          isTraceClass_smul _ (isTraceClass_mul_left _
            (isTraceClass_absDiracPowHeat b lam hfin hs hsumm _ ht))
        have htc_l : IsTraceClass ((l.map fun q ↦ q.1 • (chainOp b lam q.2.1 τ *
            absDiracPowHeat b lam (q.2.2 + r_end) t)).sum) := by
          clear ih htc_p hp_le hl_le hmem p
          induction l with
          | nil => simp [isTraceClass_zero]
          | cons q l' ihl =>
              simp only [List.map_cons, List.sum_cons]
              exact isTraceClass_add
                (isTraceClass_smul _ (isTraceClass_mul_left _
                  (isTraceClass_absDiracPowHeat b lam hfin hs hsumm _ ht))) ihl
        simp only [List.map_cons, List.sum_cons, add_mul]
        rw [hilbertTrace_add htc_p htc_l]
        refine (norm_add_le _ _).trans (add_le_add ?_ (ih hl_le))
        rw [hilbertTrace_smul, norm_mul]
        obtain ⟨hsumm_m, htsum_le⟩ :=
          summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm (p.2.2 + r_end) ht
        have htr := norm_hilbertTrace_mul_absDiracPowHeat_le b lam (chainOp b lam p.2.1 τ)
          (p.2.2 + r_end) ht hsumm_m
        have hpow_le : t ^ (-(((p.2.2 + r_end : ℕ) : ℝ) + s) / 2) ≤
            t ^ (-((M_deg : ℝ) + s) / 2) := by
          refine Real.rpow_le_rpow_of_exponent_ge ht ht1 ?_
          have hcast : ((p.2.2 + r_end : ℕ) : ℝ) ≤ (M_deg : ℝ) := Nat.cast_le.mpr hp_le
          linarith
        have h1_le : (1 : ℝ) ≤ t ^ (-((M_deg : ℝ) + s) / 2) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1
            (by linarith [Nat.cast_nonneg (α := ℝ) M_deg])
        have hcard_le : (if p.2.2 + r_end = 0 then (hfin.toFinset.card : ℝ) else 0) ≤
            (hfin.toFinset.card : ℝ) * t ^ (-((M_deg : ℝ) + s) / 2) := by
          split_ifs
          · nlinarith [Nat.cast_nonneg (α := ℝ) hfin.toFinset.card]
          · positivity
        set Cfac : ℝ :=
          1 + ((Nat.ceil ((((p.2.2 + r_end : ℕ) : ℝ) + s) / 2)).factorial : ℝ)
        have htsum_bound : (∑' n : κ, |lam n| ^ (p.2.2 + r_end) * Real.exp (-t * lam n ^ 2)) ≤
            ((hfin.toFinset.card : ℝ) + Cfac * S_zeta) * t ^ (-((M_deg : ℝ) + s) / 2) := by
          have h2 : Cfac * S_zeta * t ^ (-(((p.2.2 + r_end : ℕ) : ℝ) + s) / 2) ≤
              Cfac * S_zeta * t ^ (-((M_deg : ℝ) + s) / 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
          linarith
        have hprod_nn : 0 ≤ ∏ i : Fin k, ‖p.2.1 i‖ :=
          Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        have hterm_le : ‖hilbertTrace (chainOp b lam p.2.1 τ *
              absDiracPowHeat b lam (p.2.2 + r_end) t)‖ ≤
            (∏ i : Fin k, ‖p.2.1 i‖) *
              (((hfin.toFinset.card : ℝ) + Cfac * S_zeta) * t ^ (-((M_deg : ℝ) + s) / 2)) :=
          htr.trans (mul_le_mul (norm_chainOp_le b lam p.2.1 τ) htsum_bound
            (tsum_nonneg fun _ ↦ by positivity) hprod_nn)
        calc ‖p.1‖ * ‖hilbertTrace (chainOp b lam p.2.1 τ *
                absDiracPowHeat b lam (p.2.2 + r_end) t)‖
            ≤ ‖p.1‖ * ((∏ i : Fin k, ‖p.2.1 i‖) *
                (((hfin.toFinset.card : ℝ) + Cfac * S_zeta) *
                  t ^ (-((M_deg : ℝ) + s) / 2))) :=
              mul_le_mul_of_nonneg_left hterm_le (norm_nonneg _)
          _ = termBound p * t ^ (-((M_deg : ℝ) + s) / 2) := by dsimp [termBound, Cfac]; ring

end ChainAndPush

section SmoothDiffOp

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Evaluation of a smooth differential operator `∑_{j=0}^d c_j |D|^j` on `x ∈ H^d(D)`. -/
def evalDiffOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (d : ℕ)
    (c : Fin (d + 1) → (H →L[ℂ] H)) (x : H) (hx : sobolevMem b lam d x) : H :=
  ∑ j : Fin (d + 1),
    c j (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hx))

omit [CompleteSpace H] in
theorem evalDiffOp_def {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (d : ℕ)
    (c : Fin (d + 1) → (H →L[ℂ] H)) (x : H) (hx : sobolevMem b lam d x) :
    evalDiffOp b lam d c x hx =
      ∑ j : Fin (d + 1),
        c j (absDiracPowApply b lam j.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp j.2) hx)) := by
  rw [evalDiffOp]

theorem sobolevMem_evalDiffOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {d : ℕ} {c : Fin (d + 1) → (H →L[ℂ] H)}
    (hc : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
    (m : ℕ) {x : H} (hx : sobolevMem b lam (m + d) x) :
    sobolevMem b lam m (evalDiffOp b lam d c x (sobolevMem_mono (Nat.le_add_left d m) hx)) := by
  rw [evalDiffOp]
  refine sobolevMem_finset_sum Finset.univ fun j _ ↦ ?_
  have hxmj : sobolevMem b lam (m + j.1) x := sobolevMem_mono (by omega) hx
  exact sobolevMem_apply_of_isSmoothFor S b lam heig m (hc j)
    (sobolevMem_absDiracPowApply (m₁ := m) (m₂ := j.1) hxmj)

/-- Bounded heat-damped operator `∑_{j=0}^d c_j |D|^j e^{-t D²}` for `t > 0`. -/
def diffOpHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (d : ℕ)
    (c : Fin (d + 1) → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  ∑ j : Fin (d + 1), c j * absDiracPowHeat b lam j.1 t

theorem diffOpHeat_def {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (d : ℕ)
    (c : Fin (d + 1) → (H →L[ℂ] H)) (t : ℝ) :
    diffOpHeat b lam d c t = ∑ j : Fin (d + 1), c j * absDiracPowHeat b lam j.1 t := by
  rw [diffOpHeat]

theorem diffOpHeat_apply_eq_evalDiffOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) (x : H) :
    diffOpHeat b lam d c t x =
      evalDiffOp b lam d c (heatOp b lam t x) (heatOp_mem_sobolevMem b lam d ht x) := by
  rw [diffOpHeat, evalDiffOp, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp]
  congr 1
  exact (absDiracPowApply_heatOp b lam j.1 ht x).symm

theorem diffOpHeat_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) (k : κ) :
    diffOpHeat b lam d c t (b k) =
      (Real.exp (-t * lam k ^ 2) : ℂ) •
        evalDiffOp b lam d c (b k) (sobolevMem_basis b lam d k) := by
  rw [diffOpHeat, evalDiffOp, sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam j.1 ht k,
    absDiracPowApply_basis b lam j.1 k _, map_smul, map_smul, smul_smul]
  congr 1; push_cast; ring

theorem diffOpHeat_mul_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (d : ℕ)
    (c : Fin (d + 1) → (H →L[ℂ] H)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₂ : 0 ≤ t₂) :
    diffOpHeat b lam d c t₁ * heatOp b lam t₂ = diffOpHeat b lam d c (t₁ + t₂) := by
  rw [diffOpHeat, diffOpHeat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc, absDiracPowHeat_mul_heatOp b lam j.1 ht₁ ht₂]

theorem isTraceClass_diffOpHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) :
    IsTraceClass (diffOpHeat b lam d c t) := by
  rw [diffOpHeat]
  exact isTraceClass_sum Finset.univ fun j _ ↦
    isTraceClass_mul_left (c j) (isTraceClass_absDiracPowHeat b lam hfin hs hsumm j.1 ht)

theorem hasDerivAt_diffOpHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (d : ℕ) (c : Fin (d + 1) → (H →L[ℂ] H)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ diffOpHeat b lam d c u)
      (-(∑ j : Fin (d + 1), c j * absDiracPowHeat b lam (j.1 + 2) t)) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  let lmul : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
    (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (c j)).restrictScalars ℝ
  have hd := lmul.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_absDiracPowHeat b lam j.1 ht)
  simpa only [Function.comp_def, lmul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.mul_apply', map_neg] using hd

/-- Left-multiplication of a differential operator `∑ c_j |D|^j` by a bounded operator `B`. -/
def mulLeftDiffOp {d : ℕ} (B : H →L[ℂ] H) (c : Fin (d + 1) → (H →L[ℂ] H)) :
    Fin (d + 1) → (H →L[ℂ] H) :=
  fun j ↦ B * c j

omit [CompleteSpace H] in
theorem evalDiffOp_mulLeftDiffOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {d : ℕ} (B : H →L[ℂ] H) (c : Fin (d + 1) → (H →L[ℂ] H))
    {x : H} (hx : sobolevMem b lam d x) :
    evalDiffOp b lam d (mulLeftDiffOp B c) x hx = B (evalDiffOp b lam d c x hx) := by
  simp only [evalDiffOp, mulLeftDiffOp, map_sum, mul_apply_eq_comp]

theorem diffOpHeat_mulLeftDiffOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {d : ℕ} (B : H →L[ℂ] H) (c : Fin (d + 1) → (H →L[ℂ] H)) (t : ℝ) :
    diffOpHeat b lam d (mulLeftDiffOp B c) t = B * diffOpHeat b lam d c t := by
  simp only [diffOpHeat, mulLeftDiffOp, Finset.mul_sum, mul_assoc]

/-- Product `(∑ c₁ j₁ |D|^{j₁}) ∘ (∑ c₂ j₂ |D|^{j₂})` expanded in normal order
`∑_{m=0}^{d₁ + d₂} (mulDiffOp ...) m |D|^m` via
`|D|^{j₁} B = ∑ C(j₁, l) δ^{j₁-l}(B) |D|^l`. -/
def mulDiffOp (S : SpectralTriple A H) (d₁ : ℕ) (c₁ : Fin (d₁ + 1) → (H →L[ℂ] H))
    (d₂ : ℕ) (c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)) :
    Fin (d₁ + d₂ + 1) → (H →L[ℂ] H) :=
  fun m ↦
    ∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1),
      if j₂.1 ≤ m.1 ∧ m.1 - j₂.1 ≤ j₁.1 then
        (j₁.1.choose (m.1 - j₂.1) : ℂ) •
          (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (m.1 - j₂.1)))
      else 0

theorem mulDiffOp_def (S : SpectralTriple A H) (d₁ : ℕ) (c₁ : Fin (d₁ + 1) → (H →L[ℂ] H))
    (d₂ : ℕ) (c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)) (m : Fin (d₁ + d₂ + 1)) :
    mulDiffOp S d₁ c₁ d₂ c₂ m =
      ∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1),
        if j₂.1 ≤ m.1 ∧ m.1 - j₂.1 ≤ j₁.1 then
          (j₁.1.choose (m.1 - j₂.1) : ℂ) •
            (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (m.1 - j₂.1)))
        else 0 := by
  rw [mulDiffOp]

private lemma isSmoothFor_zero_op (S : SpectralTriple A H) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (0 : H →L[ℂ] H) := by
  simpa using isSmoothFor_smul (0 : ℂ) (isSmoothFor_one (PaperLib.SpectralTriple.absDirac S))

private lemma isSmoothFor_fin_sum (S : SpectralTriple A H) {n : ℕ} (s : Finset (Fin n))
    {f : Fin n → (H →L[ℂ] H)}
    (hf : ∀ i ∈ s, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (f i)) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothFor_zero_op S
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isSmoothFor_add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem mulDiffOp_isSmooth (S : SpectralTriple A H) {d₁ d₂ : ℕ}
    {c₁ : Fin (d₁ + 1) → (H →L[ℂ] H)} {c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)}
    (hc₁ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₁ j))
    (hc₂ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₂ j)) (m : Fin (d₁ + d₂ + 1)) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (mulDiffOp S d₁ c₁ d₂ c₂ m) := by
  rw [mulDiffOp]
  refine isSmoothFor_fin_sum S Finset.univ fun j₁ _ ↦
    isSmoothFor_fin_sum S Finset.univ fun j₂ _ ↦ ?_
  split_ifs
  · exact isSmoothFor_smul _
      (isSmoothFor_mul (hc₁ j₁) (isSmoothFor_smoothDerivIter S (hc₂ j₂) _))
  · exact isSmoothFor_zero_op S

private lemma inSmoothCMAlgebra_zero_op (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)} :
    PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (0 : H →L[ℂ] H) := by
  simpa using PaperLib.SpectralTriple.InSmoothCMAlgebra.smul (0 : ℂ)
    (PaperLib.SpectralTriple.InSmoothCMAlgebra.one (S := S) (extra := extra))

private lemma inSmoothCMAlgebra_fin_sum (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    {n : ℕ} (s : Finset (Fin n)) {f : Fin n → (H →L[ℂ] H)}
    (hf : ∀ i ∈ s, PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (f i)) :
    PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inSmoothCMAlgebra_zero_op S (extra := extra)
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact PaperLib.SpectralTriple.InSmoothCMAlgebra.add (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem mulDiffOp_inSmoothCMAlgebra (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    {d₁ d₂ : ℕ} {c₁ : Fin (d₁ + 1) → (H →L[ℂ] H)}
    {c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)}
    (hc₁ : ∀ j, PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (c₁ j))
    (hc₂ : ∀ j, PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (c₂ j))
    (hs₂ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₂ j))
    (m : Fin (d₁ + d₂ + 1)) :
    PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (mulDiffOp S d₁ c₁ d₂ c₂ m) := by
  rw [mulDiffOp]
  refine inSmoothCMAlgebra_fin_sum S Finset.univ fun j₁ _ ↦
    inSmoothCMAlgebra_fin_sum S Finset.univ fun j₂ _ ↦ ?_
  split_ifs
  · exact PaperLib.SpectralTriple.InSmoothCMAlgebra.smul _
      (PaperLib.SpectralTriple.InSmoothCMAlgebra.mul (hc₁ j₁)
        (inSmoothCMAlgebra_smoothDerivIter S (hc₂ j₂) (hs₂ j₂) _))
  · exact inSmoothCMAlgebra_zero_op S (extra := extra)

/-- Composition law for smooth differential operators on `H^{d₁ + d₂}(D)`. -/
theorem evalDiffOp_mulDiffOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {d₁ d₂ : ℕ} {c₁ : Fin (d₁ + 1) → (H →L[ℂ] H)}
    {c₂ : Fin (d₂ + 1) → (H →L[ℂ] H)}
    (hc₂ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c₂ j))
    {x : H} (hx : sobolevMem b lam (d₁ + d₂) x) :
    evalDiffOp b lam (d₁ + d₂) (mulDiffOp S d₁ c₁ d₂ c₂) x hx =
      evalDiffOp b lam d₁ c₁
        (evalDiffOp b lam d₂ c₂ x (sobolevMem_mono (Nat.le_add_left d₂ d₁) hx))
        (sobolevMem_evalDiffOp S b lam heig hc₂ d₁ hx) := by
  rw [evalDiffOp, evalDiffOp]
  have hlhs : ∑ m : Fin (d₁ + d₂ + 1),
        mulDiffOp S d₁ c₁ d₂ c₂ m
          (absDiracPowApply b lam m.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp m.2) hx)) =
      ∑ j₁ : Fin (d₁ + 1), ∑ j₂ : Fin (d₂ + 1), ∑ l : Fin (j₁.1 + 1),
        (j₁.1.choose l.1 : ℂ) • c₁ j₁ (smoothDerivIter S (c₂ j₂) (j₁.1 - l.1)
          (absDiracPowApply b lam (l.1 + j₂.1) x (sobolevMem_mono (by omega) hx))) := by
    simp only [mulDiffOp, sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hfilt : ∑ m : Fin (d₁ + d₂ + 1),
          (if j₂.1 ≤ m.1 ∧ m.1 - j₂.1 ≤ j₁.1 then
            (j₁.1.choose (m.1 - j₂.1) : ℂ) •
              (c₁ j₁ * smoothDerivIter S (c₂ j₂) (j₁.1 - (m.1 - j₂.1)))
          else 0) (absDiracPowApply b lam m.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp m.2) hx)) =
        ∑ m ∈ (Finset.univ : Finset (Fin (d₁ + d₂ + 1))).filter
            (fun m ↦ j₂.1 ≤ m.1 ∧ m.1 - j₂.1 ≤ j₁.1),
          (j₁.1.choose (m.1 - j₂.1) : ℂ) •
            c₁ j₁ (smoothDerivIter S (c₂ j₂) (j₁.1 - (m.1 - j₂.1))
              (absDiracPowApply b lam m.1 x (sobolevMem_mono (Nat.lt_succ_iff.mp m.2) hx))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp [mul_apply_eq_comp]
    rw [hfilt]
    symm
    refine Finset.sum_nbij'
      (fun l : Fin (j₁.1 + 1) ↦ (⟨l.1 + j₂.1, by omega⟩ : Fin (d₁ + d₂ + 1)))
      (fun m : Fin (d₁ + d₂ + 1) ↦ if h : m.1 - j₂.1 ≤ j₁.1 then
        ⟨m.1 - j₂.1, by omega⟩ else ⟨0, Nat.zero_lt_succ _⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro l _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro m _; exact Finset.mem_univ _
    · intro l _
      ext; dsimp only; split_ifs
      · simp
      · omega
    · intro m hm
      have hcond := (Finset.mem_filter.mp hm).2
      ext; dsimp only; split_ifs
      · simp [Nat.sub_add_cancel hcond.1]
      · omega
    · intro l _
      simp only [Nat.add_sub_cancel]
  rw [hlhs]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  have hterm_sob : ∀ j₂ : Fin (d₂ + 1), sobolevMem b lam j₁.1
      (c₂ j₂ (absDiracPowApply b lam j₂.1 x (sobolevMem_mono (by omega) hx))) := fun j₂ ↦
    sobolevMem_apply_of_isSmoothFor S b lam heig j₁.1 (hc₂ j₂)
      (sobolevMem_absDiracPowApply (m₁ := j₁.1) (m₂ := j₂.1)
        (sobolevMem_mono (by omega) hx))
  have hsum_eq : absDiracPowApply b lam j₁.1
        (evalDiffOp b lam d₂ c₂ x (sobolevMem_mono (Nat.le_add_left d₂ d₁) hx))
        (sobolevMem_mono (Nat.lt_succ_iff.mp j₁.2)
          (sobolevMem_evalDiffOp S b lam heig hc₂ d₁ hx)) =
      ∑ j₂ : Fin (d₂ + 1),
        absDiracPowApply b lam j₁.1
          (c₂ j₂ (absDiracPowApply b lam j₂.1 x (sobolevMem_mono (by omega) hx)))
          (hterm_sob j₂) := by
    have h1 := absDiracPowApply_finset_sum b lam j₁.1 (Finset.univ : Finset (Fin (d₂ + 1)))
      (fun j₂ _ ↦ hterm_sob j₂)
    refine basis_ext b fun k ↦ ?_
    rw [inner_basis_absDiracPowApply, evalDiffOp, ← inner_basis_absDiracPowApply b lam j₁.1 _
      (sobolevMem_finset_sum Finset.univ fun j₂ _ ↦ hterm_sob j₂), h1,
      ← Finset.sum_attach (s := (Finset.univ : Finset (Fin (d₂ + 1))))]
  rw [hsum_eq, map_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hx12 : sobolevMem b lam (j₁.1 + j₂.1) x := sobolevMem_mono (by omega) hx
  have hy : sobolevMem b lam j₁.1
      (absDiracPowApply b lam j₂.1 x (sobolevMem_mono (by omega) hx)) :=
    sobolevMem_absDiracPowApply (m₁ := j₁.1) (m₂ := j₂.1) hx12
  have hbin := absDiracPowApply_smooth_binomial S b lam heig j₁.1 (hc₂ j₂) hy
  have heq_in : absDiracPowApply b lam j₁.1
        (c₂ j₂ (absDiracPowApply b lam j₂.1 x (sobolevMem_mono (by omega) hx)))
        (hterm_sob j₂) =
      ∑ l : Fin (j₁.1 + 1), (j₁.1.choose l.1 : ℂ) •
        smoothDerivIter S (c₂ j₂) (j₁.1 - l.1)
          (absDiracPowApply b lam (l.1 + j₂.1) x (sobolevMem_mono (by omega) hx)) := by
    rw [hbin]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    congr 2
    refine basis_ext b fun k ↦ ?_
    rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, inner_basis_absDiracPowApply,
      ← mul_assoc, ← Complex.ofReal_mul, ← pow_add]
  rw [heq_in, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul]

/-- Smooth differential operator representing `∇^k(B)`
(`∑_{j=0}^k C(k, j) 2^j δ^{2k-j}(B) |D|^j`). -/
def nablaDiffOp (S : SpectralTriple A H) (B : H →L[ℂ] H) (k : ℕ) :
    Fin (k + 1) → (H →L[ℂ] H) :=
  fun j ↦ ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • smoothDerivIter S B (2 * k - j.1)

theorem nablaDiffOp_def (S : SpectralTriple A H) (B : H →L[ℂ] H) (k : ℕ) (j : Fin (k + 1)) :
    nablaDiffOp S B k j =
      ((k.choose j.1 : ℂ) * (2 : ℂ) ^ j.1) • smoothDerivIter S B (2 * k - j.1) := by
  rw [nablaDiffOp]

theorem nablaDiffOp_zero_zero (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) : nablaDiffOp S B 0 0 = B := by
  rw [nablaDiffOp_def]
  simp [smoothDerivIter_zero S hB]

theorem nablaDiffOp_isSmooth (S : SpectralTriple A H) {B : H →L[ℂ] H}
    (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (k : ℕ) (j : Fin (k + 1)) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (nablaDiffOp S B k j) :=
  isSmoothFor_smul _ (isSmoothFor_smoothDerivIter S hB _)

theorem nablaDiffOp_inSmoothCMAlgebra (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    {B : H →L[ℂ] H} (hBin : PaperLib.SpectralTriple.InSmoothCMAlgebra S extra B)
    (hBs : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (k : ℕ) (j : Fin (k + 1)) :
    PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (nablaDiffOp S B k j) :=
  PaperLib.SpectralTriple.InSmoothCMAlgebra.smul _ (inSmoothCMAlgebra_smoothDerivIter S hBin hBs _)

theorem nablaIter_apply_eq_evalDiffOp {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) (k : ℕ) {x : H}
    (hx : sobolevMem b lam (2 * k) x) :
    ∃ hxd : x ∈ (PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤)).domain,
      PaperLib.SpectralTriple.nablaIter S k ((B : H →ₗ[ℂ] H).toPMap ⊤) ⟨x, hxd⟩ =
        evalDiffOp b lam k (nablaDiffOp S B k) x (sobolevMem_mono (by omega) hx) := by
  obtain ⟨hxd, hval⟩ := nablaIter_apply_eq_sum S b lam heig hB k hx
  refine ⟨hxd, hval.trans ?_⟩
  rw [evalDiffOp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nablaDiffOp, smul_apply]

/-- Smooth differential operator of degree `∑ i, k i` representing
`S.nablaCommutatorProd m a k = [D, a_0]^{[k_0]} ⋯ [D, a_{m-1}]^{[k_{m-1}]}`. -/
def nablaChainDiffOp (S : SpectralTriple A H) :
    (m : ℕ) → (Fin m → A) → (k : Fin m → ℕ) →
      Fin ((∑ i : Fin m, k i) + 1) → (H →L[ℂ] H)
  | 0, _, _, _ => 1
  | m + 1, a, k, j =>
      mulDiffOp S (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0))
        (∑ i : Fin m, k i.succ)
        (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ))
        (Fin.cast (by rw [Fin.sum_univ_succ]) j)

theorem nablaChainDiffOp_zero (S : SpectralTriple A H) (a : Fin 0 → A) (k : Fin 0 → ℕ)
    (j : Fin ((∑ i : Fin 0, k i) + 1)) : nablaChainDiffOp S 0 a k j = 1 := by
  rw [nablaChainDiffOp]

theorem nablaChainDiffOp_succ (S : SpectralTriple A H) {m : ℕ} (a : Fin (m + 1) → A)
    (k : Fin (m + 1) → ℕ) (j : Fin ((∑ i : Fin (m + 1), k i) + 1)) :
    nablaChainDiffOp S (m + 1) a k j =
      mulDiffOp S (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0))
        (∑ i : Fin m, k i.succ)
        (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ))
        (Fin.cast (by rw [Fin.sum_univ_succ]) j) := by
  rw [nablaChainDiffOp]

theorem nablaChainDiffOp_isSmooth (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) :
    ∀ (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ) (j : Fin ((∑ i : Fin m, k i) + 1)),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (nablaChainDiffOp S m a k j)
  | 0, _, _, _ => isSmoothFor_one (PaperLib.SpectralTriple.absDirac S)
  | m + 1, a, k, _ =>
      mulDiffOp_isSmooth S
        (nablaDiffOp_isSmooth S
          (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2) (k 0))
        (nablaChainDiffOp_isSmooth S hreg m (fun i ↦ a i.succ) (fun i ↦ k i.succ)) _

theorem nablaChainDiffOp_inSmoothCMAlgebra (S : SpectralTriple A H) {extra : Set (H →L[ℂ] H)}
    (hreg : PaperLib.SpectralTriple.IsRegular S) :
    ∀ (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ) (j : Fin ((∑ i : Fin m, k i) + 1)),
      PaperLib.SpectralTriple.InSmoothCMAlgebra S extra (nablaChainDiffOp S m a k j)
  | 0, _, _, _ => PaperLib.SpectralTriple.InSmoothCMAlgebra.one
  | m + 1, a, k, _ =>
      mulDiffOp_inSmoothCMAlgebra S
        (nablaDiffOp_inSmoothCMAlgebra S
          (PaperLib.SpectralTriple.InSmoothCMAlgebra.ofCommutator (a 0))
          (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2) (k 0))
        (nablaChainDiffOp_inSmoothCMAlgebra S hreg m (fun i ↦ a i.succ) (fun i ↦ k i.succ))
        (nablaChainDiffOp_isSmooth S hreg m (fun i ↦ a i.succ) (fun i ↦ k i.succ)) _

omit [CompleteSpace H] in
private lemma evalDiffOp_comp_finCast {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (c : Fin (d₂ + 1) → (H →L[ℂ] H)) {x : H}
    (hx₁ : sobolevMem b lam d₁ x) (hx₂ : sobolevMem b lam d₂ x) :
    evalDiffOp b lam d₁ (c ∘ Fin.cast (congrArg (· + 1) h)) x hx₁ =
      evalDiffOp b lam d₂ c x hx₂ := by
  subst h
  rfl

omit [CompleteSpace H] in
private lemma pmap_eq_apply' {T₁ T₂ : H →ₗ.[ℂ] H} (hT : T₁ = T₂)
    {x : T₁.domain} {y : T₂.domain} (hxy : (x : H) = (y : H)) : T₁ x = T₂ y := by
  subst hT; congr 1; exact Subtype.ext hxy

/-- Agreement between `S.nablaCommutatorProd m a k` and `evalDiffOp` of `nablaChainDiffOp` on
`H^{2 * ∑ i, k i}(D)` (in particular on every eigenvector `b n`). -/
theorem nablaCommutatorProd_apply_eq_evalDiffOp {κ : Type*} (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n) :
    ∀ (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ) {x : H}
      (hx : sobolevMem b lam (2 * ∑ i : Fin m, k i) x),
      ∃ hxd : x ∈ (PaperLib.SpectralTriple.nablaCommutatorProd S m a k).domain,
        PaperLib.SpectralTriple.nablaCommutatorProd S m a k ⟨x, hxd⟩ =
          evalDiffOp b lam (∑ i : Fin m, k i) (nablaChainDiffOp S m a k) x
            (sobolevMem_mono (by omega) hx)
  | 0, a, k, x, hx => by
      have h0 : PaperLib.SpectralTriple.nablaCommutatorProd S 0 a k =
          ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤ :=
        PaperLib.SpectralTriple.nablaCommutatorProd_zero S a k
      have hdom : x ∈ (PaperLib.SpectralTriple.nablaCommutatorProd S 0 a k).domain := by
        rw [h0]; exact Submodule.mem_top
      refine ⟨hdom, ?_⟩
      rw [pmap_eq_apply' h0 (y := ⟨x, Submodule.mem_top⟩) rfl, evalDiffOp]
      symm
      refine (Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin ((∑ i : Fin 0, k i) + 1))
        (fun j _ hj ↦ absurd (Fin.ext (by
          have hjlt := j.2
          have hs0 : ∑ i : Fin 0, k i = 0 := Fin.sum_univ_zero k
          omega)) hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      simp only [nablaChainDiffOp, absDiracPowApply_zero, one_apply_eq_self]
      rfl
  | m + 1, a, k, x, hx => by
      set K_tail := ∑ i : Fin m, k i.succ
      have hK_eq : ∑ i : Fin (m + 1), k i = k 0 + K_tail := Fin.sum_univ_succ k
      have hx_tail : sobolevMem b lam (2 * K_tail) x := sobolevMem_mono (by omega) hx
      obtain ⟨hxd_tail, hval_tail⟩ :=
        nablaCommutatorProd_apply_eq_evalDiffOp S hreg b lam heig m (fun i ↦ a i.succ)
          (fun i ↦ k i.succ) hx_tail
      have htail_sm := nablaChainDiffOp_isSmooth S hreg m (fun i ↦ a i.succ) (fun i ↦ k i.succ)
      have hx_sob : sobolevMem b lam (2 * k 0 + K_tail) x := sobolevMem_mono (by omega) hx
      have hy_sob : sobolevMem b lam (2 * k 0)
          (PaperLib.SpectralTriple.nablaCommutatorProd S m (fun i ↦ a i.succ)
            (fun i ↦ k i.succ) ⟨x, hxd_tail⟩) := by
        rw [hval_tail]
        exact sobolevMem_evalDiffOp S b lam heig htail_sm (2 * k 0) hx_sob
      obtain ⟨hxd_head, hval_head⟩ := nablaIter_apply_eq_evalDiffOp S b lam heig
        (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2) (k 0) hy_sob
      have hsucc := PaperLib.SpectralTriple.nablaCommutatorProd_succ S m a k
      have hdom_rhs : x ∈ (pmapMaxComp
          (PaperLib.SpectralTriple.nablaIter S (k 0) ((S.commutator (a 0) : H →ₗ[ℂ] H).toPMap ⊤))
          (PaperLib.SpectralTriple.nablaCommutatorProd S m (fun i ↦ a i.succ)
            (fun i ↦ k i.succ))).domain :=
        mem_pmapMaxComp_domain.mpr ⟨hxd_tail, hxd_head⟩
      have hdom : x ∈ (PaperLib.SpectralTriple.nablaCommutatorProd S (m + 1) a k).domain := by
        rw [hsucc]; exact hdom_rhs
      refine ⟨hdom, ?_⟩
      have hcomp : PaperLib.SpectralTriple.nablaCommutatorProd S (m + 1) a k ⟨x, hdom⟩ =
          PaperLib.SpectralTriple.nablaIter S (k 0) ((S.commutator (a 0) : H →ₗ[ℂ] H).toPMap ⊤)
            ⟨PaperLib.SpectralTriple.nablaCommutatorProd S m (fun i ↦ a i.succ)
              (fun i ↦ k i.succ) ⟨x, hxd_tail⟩, hxd_head⟩ := by
        rw [pmap_eq_apply' hsucc (y := ⟨x, hdom_rhs⟩) rfl, pmapMaxComp_apply hxd_tail hxd_head]
      have hcoeff : nablaChainDiffOp S (m + 1) a k =
          mulDiffOp S (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)) K_tail
            (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ)) ∘
            Fin.cast (congrArg (· + 1) hK_eq) := rfl
      rw [hcomp, hval_head, hcoeff,
        evalDiffOp_comp_finCast b lam hK_eq _ (sobolevMem_mono (by omega) hx)
          (sobolevMem_mono (by omega) hx),
        evalDiffOp_mulDiffOp S b lam heig htail_sm (sobolevMem_mono (by omega) hx)]
      rw [evalDiffOp, evalDiffOp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      refine basis_ext b fun n ↦ ?_
      rw [inner_basis_absDiracPowApply, inner_basis_absDiracPowApply, hval_tail]

/-- Basis-vector evaluation of `B * diffOpHeat (nablaChainDiffOp)` against `S.nablaCommutatorProd`.
-/
theorem diffOpHeat_mulLeft_nablaChain_apply_basis {κ : Type*} (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (B : H →L[ℂ] H) (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ)
    {t : ℝ} (ht : 0 < t) (n : κ) :
    ∃ hnd : b n ∈ (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
        (PaperLib.SpectralTriple.nablaCommutatorProd S m a k)).domain,
      diffOpHeat b lam (∑ i : Fin m, k i) (mulLeftDiffOp B (nablaChainDiffOp S m a k)) t (b n) =
        (Real.exp (-t * lam n ^ 2) : ℂ) •
          pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
            (PaperLib.SpectralTriple.nablaCommutatorProd S m a k) ⟨b n, hnd⟩ := by
  obtain ⟨hxd, hval⟩ := nablaCommutatorProd_apply_eq_evalDiffOp S hreg b lam heig m a k
    (sobolevMem_basis b lam (2 * ∑ i : Fin m, k i) n)
  have hnd : b n ∈ (pmapMaxComp ((B : H →ₗ[ℂ] H).toPMap ⊤)
      (PaperLib.SpectralTriple.nablaCommutatorProd S m a k)).domain :=
    mem_pmapMaxComp_domain.mpr ⟨hxd, Submodule.mem_top⟩
  refine ⟨hnd, ?_⟩
  rw [diffOpHeat_apply_basis b lam _ _ ht n, evalDiffOp_mulLeftDiffOp, ← hval,
    pmapMaxComp_apply hxd Submodule.mem_top]
  rfl

end SmoothDiffOp

end ConnesMoscovici
end TauCeti
