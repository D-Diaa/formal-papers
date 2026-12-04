/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.JloExpansion

/-!
# Bounded Phase `diracSign`, Heat-Dirac Commutators, and `diracSlotBracket`

Constructs the bounded diagonal sign operator `sgn(D)` (`diracSign`) on an eigenbasis `(b, lam)` of
`D`, establishes bounded heat-Dirac and heat-Laplacian commutator identities, defines the single
Dirac-insertion trace `diracSlotTrace` and its simplex integral `diracSlotBracket`, and proves
cyclic invariance and the first-plus-last Dirac-slot commutator identity
`diracSlotBracket_zero_add_last`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp BigOperators

namespace TauCeti
namespace ConnesMoscovici

section DiracSignAndCommutator

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma basis_ext_ds {κ : Type*} (b : HilbertBasis κ ℂ H) {u v : H}
    (h : ∀ k : κ, ⟪b k, u⟫_ℂ = ⟪b k, v⟫_ℂ) : u = v :=
  b.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply, h k]

/-- Bounded diagonal sign operator `sgn(D)` on an eigenbasis `(b, lam)` of `D`. -/
def diracSign {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) : H →L[ℂ] H :=
  hilbertDiag b (mkLinfty
    (fun k ↦ if lam k = 0 then (0 : ℂ) else if 0 < lam k then 1 else -1)
    (M := 1) fun k ↦ by split_ifs <;> norm_num)

@[simp] theorem diracSign_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (k : κ) :
    diracSign b lam (b k) =
      (if lam k = 0 then (0 : ℂ) else if 0 < lam k then 1 else -1) • b k := by
  rw [diracSign, hilbertDiag_apply_basis, mkLinfty_apply]

theorem diracSign_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    (diracSign b lam).adjoint = diracSign b lam := by
  rw [diracSign]
  exact hilbertDiag_adjoint b _ _ fun k ↦ by
    rw [mkLinfty_apply]
    split_ifs <;> simp

theorem inner_basis_diracSign {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (k : κ) (x : H) :
    ⟪b k, diracSign b lam x⟫_ℂ =
      (if lam k = 0 then (0 : ℂ) else if 0 < lam k then 1 else -1) * ⟪b k, x⟫_ℂ := by
  rw [← adjoint_inner_left, diracSign_adjoint, diracSign_apply_basis, inner_smul_left]
  split_ifs <;> simp

theorem diracSign_mul_absDiracPowHeat_one {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    diracSign b lam * absDiracPowHeat b lam 1 t = diracHeat b lam t := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam 1 ht k, map_smul,
    diracSign_apply_basis, diracHeat_apply_basis b lam ht k, smul_smul]
  congr 1
  by_cases h0 : lam k = 0
  · simp [h0]
  · by_cases hp : 0 < lam k
    · simp [h0, hp, abs_of_pos hp]
    · have hn : lam k < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
      simp [h0, hp, abs_of_neg hn]

theorem absDiracPowHeat_one_mul_diracSign {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {t : ℝ} (ht : 0 < t) :
    absDiracPowHeat b lam 1 t * diracSign b lam = diracHeat b lam t := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, diracSign_apply_basis, map_smul,
    absDiracPowHeat_apply_basis b lam 1 ht k, diracHeat_apply_basis b lam ht k, smul_smul]
  congr 1
  by_cases h0 : lam k = 0
  · simp [h0]
  · by_cases hp : 0 < lam k
    · simp [h0, hp, abs_of_pos hp]
    · have hn : lam k < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
      simp [h0, hp, abs_of_neg hn]

theorem diracSign_mul_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    diracSign b lam * heatOp b lam t = heatOp b lam t * diracSign b lam := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, heatOp_apply_basis b lam ht k, diracSign_apply_basis,
    map_smul, map_smul, diracSign_apply_basis, heatOp_apply_basis b lam ht k, smul_smul,
    smul_smul, mul_comm]

/-- `diracSign b lam` commutes with `S.absDirac` and is therefore `IsSmoothFor S.absDirac`. -/
theorem isSmoothFor_diracSign {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (diracSign b lam) := by
  rw [isSmoothFor_iff]
  refine ⟨fun k ↦ if k = 0 then diracSign b lam else 0, by simp, fun k ↦ ?_⟩
  rcases k with _ | k
  · simp only [↓reduceIte, Nat.succ_ne_zero]
    have hdom : ∀ x : (PaperLib.SpectralTriple.absDirac S).domain,
        diracSign b lam x ∈ (PaperLib.SpectralTriple.absDirac S).domain := fun x ↦ by
      rw [mem_absDirac_domain_iff_sobolevMem_one S b lam heig, sobolevMem_iff]
      have hx1 : Summable (fun n ↦ (|lam n| ^ 1 * ‖⟪b n, (x : H)⟫_ℂ‖) ^ 2) :=
        (sobolevMem_iff b lam 1 (x : H)).mp
          ((mem_absDirac_domain_iff_sobolevMem_one S b lam heig (x : H)).mp x.2)
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hx1
      rw [inner_basis_diracSign, norm_mul]
      set sgn : ℂ := if lam n = 0 then 0 else if 0 < lam n then 1 else -1
      have hsgn : ‖sgn‖ ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have h1 : |lam n| ^ 1 * (‖sgn‖ * ‖⟪b n, (x : H)⟫_ℂ‖) ≤
          |lam n| ^ 1 * ‖⟪b n, (x : H)⟫_ℂ‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hsgn (norm_nonneg ⟪b n, (x : H)⟫_ℂ),
          abs_nonneg (lam n)]
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hcomm : ∀ x : (PaperLib.SpectralTriple.absDirac S).domain,
        PaperLib.SpectralTriple.absDirac S ⟨diracSign b lam x, hdom x⟩ =
          diracSign b lam (PaperLib.SpectralTriple.absDirac S x) := fun x ↦ by
      refine basis_ext_ds b fun n ↦ ?_
      rw [absDirac_eq_absDiracPowApply_one S b lam heig ⟨diracSign b lam x, hdom x⟩,
        inner_basis_absDiracPowApply,
        inner_basis_diracSign b lam n (PaperLib.SpectralTriple.absDirac S x),
        absDirac_eq_absDiracPowApply_one S b lam heig x, inner_basis_absDiracPowApply,
        inner_basis_diracSign b lam n (x : H)]
      ring
    have hlip : (PaperLib.SpectralTriple.absDirac S).IsOperatorLipschitz (diracSign b lam) :=
      LinearPMap.isOperatorLipschitz_iff.mpr ⟨hdom, 0, le_rfl, fun x ↦ by
        rw [hcomm x, sub_self, norm_zero, zero_mul]⟩
    exact ⟨hlip, fun x ↦ by rw [hcomm x, sub_self]; rfl⟩
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine ⟨LinearPMap.IsOperatorLipschitz.zero (PaperLib.SpectralTriple.absDirac S), fun x ↦ ?_⟩
    have h0 : (⟨(0 : H →L[ℂ] H) x,
        (LinearPMap.IsOperatorLipschitz.zero (PaperLib.SpectralTriple.absDirac S)).map_mem_domain
          x⟩ :
        (PaperLib.SpectralTriple.absDirac S).domain) = 0 := Subtype.ext rfl
    rw [h0, LinearPMap.map_zero]
    simp

/-- `E.grading` anticommutes with `diracSign b lam`. -/
theorem diracSign_anticommute_grading {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ E.dirac.domain, E.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k) :
    E.grading * diracSign b lam = -(diracSign b lam * E.grading) := by
  refine ext_on_hilbertBasis b fun k ↦ basis_ext_ds b fun j ↦ ?_
  rw [neg_apply, mul_apply_eq_comp, mul_apply_eq_comp, diracSign_apply_basis, map_smul,
    inner_smul_right, inner_neg_right, ← adjoint_inner_left (diracSign b lam), diracSign_adjoint,
    diracSign_apply_basis, inner_smul_left]
  obtain ⟨hkd, hke⟩ := heig k
  obtain ⟨hjd, hje⟩ := heig j
  have hgk_dom : E.grading (b k) ∈ E.dirac.domain := E.grading_mem_domain ⟨b k, hkd⟩
  have hgk_eig : E.dirac ⟨E.grading (b k), hgk_dom⟩ = (-lam k : ℂ) • E.grading (b k) := by
    rw [E.dirac_grading ⟨b k, hkd⟩, hke, map_smul, neg_smul]
  have hsym : ⟪E.dirac ⟨b j, hjd⟩, E.grading (b k)⟫_ℂ =
      ⟪b j, E.dirac ⟨E.grading (b k), hgk_dom⟩⟫_ℂ :=
    E.isSelfAdjoint_dirac.isFormalAdjoint ⟨b j, hjd⟩ ⟨E.grading (b k), hgk_dom⟩
  rw [hje, hgk_eig, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsym
  by_cases hsum : lam j + lam k = 0
  · have hlj : lam j = -lam k := by linarith
    rw [hlj]
    by_cases hk0 : lam k = 0
    · simp [hk0]
    · by_cases hkp : 0 < lam k
      · have hneg : ¬(0 < -lam k) := by linarith
        have hne : -lam k ≠ 0 := by linarith
        simp [hk0, hkp, hneg, hne]
      · have hkn : lam k < 0 := lt_of_le_of_ne (not_lt.mp hkp) hk0
        have hpos : 0 < -lam k := by linarith
        have hne : -lam k ≠ 0 := by linarith
        simp [hk0, hkp, hpos, hne]
  · have hsum_ne : (lam j : ℂ) + (lam k : ℂ) ≠ 0 := by
      intro h0; exact hsum (by have := congrArg Complex.re h0; simpa using this)
    have hzero : ⟪b j, E.grading (b k)⟫_ℂ = 0 :=
      (mul_eq_zero.mp (by linear_combination hsym :
        ((lam j : ℂ) + (lam k : ℂ)) * ⟪b j, E.grading (b k)⟫_ℂ = 0)).resolve_left hsum_ne
    simp [hzero]

/-- `E.grading` anticommutes with every Dirac commutator `E.toSpectralTriple.commutator a`. -/
theorem commutator_anticommute_grading (E : EvenSpectralTriple A H) (a : A) :
    E.grading * E.toSpectralTriple.commutator a =
      -(E.toSpectralTriple.commutator a * E.grading) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  refine (isClosed_eq (E.grading * E.toSpectralTriple.commutator a).continuous
    (-(E.toSpectralTriple.commutator a * E.grading)).continuous).closure_subset_iff.mpr
    (fun x hx ↦ ?_) (E.toSpectralTriple.dense_domain y)
  change E.grading (E.toSpectralTriple.commutator a x) =
    -(E.toSpectralTriple.commutator a (E.grading x))
  let xd : E.dirac.domain := ⟨x, hx⟩
  let gxd : E.dirac.domain := ⟨E.grading x, E.grading_mem_domain xd⟩
  rw [E.toSpectralTriple.apply_commutator_domain a xd,
    E.toSpectralTriple.apply_commutator_domain a gxd,
    map_sub, E.dirac_grading xd, map_neg, sub_neg_eq_add]
  have hcomm_rep : E.rep a (E.grading x) = E.grading (E.rep a x) := by
    have h := congrFun (congrArg DFunLike.coe (E.commute_grading_rep a).eq) x
    simpa [mul_apply_eq_comp] using h.symm
  let rxd : E.dirac.domain := ⟨E.rep a x, E.toSpectralTriple.rep_mem_domain a xd⟩
  have harg : (⟨E.rep a (gxd : H), E.toSpectralTriple.rep_mem_domain a gxd⟩ : E.dirac.domain) =
      ⟨E.grading rxd, E.grading_mem_domain rxd⟩ :=
    Subtype.ext hcomm_rep
  rw [harg, E.dirac_grading rxd]
  have hcomm_Dx : E.grading (E.rep a (E.dirac xd)) = E.rep a (E.grading (E.dirac xd)) := by
    have h := congrFun (congrArg DFunLike.coe (E.commute_grading_rep a).eq) (E.dirac xd)
    simpa [mul_apply_eq_comp] using h
  rw [hcomm_Dx]
  abel

theorem heatOp_dirac {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (z : S.dirac.domain) :
    heatOp b lam u (S.dirac z) = diracHeat b lam u (z : H) := by
  refine basis_ext_ds b fun k ↦ ?_
  rw [inner_basis_heatOp b lam hu.le k (S.dirac z), inner_basis_dirac S b lam heig z k,
    ← adjoint_inner_left (diracHeat b lam u), diracHeat_adjoint,
    diracHeat_apply_basis b lam hu k, inner_smul_left, Complex.conj_ofReal]
  push_cast; ring

/-- Bounded heat-Dirac commutator identity for `u, v > 0` and `D`-Lipschitz `A`:
`D e^{-u D²} A e^{-v D²} - e^{-u D²} A D e^{-v D²} = e^{-u D²} [D, A] e^{-v D²}`. -/
theorem diracHeat_mul_sub_mul_diracHeat {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {A_op : H →L[ℂ] H} (hA : S.dirac.IsOperatorLipschitz A_op)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    diracHeat b lam u * A_op * heatOp b lam v - heatOp b lam u * A_op * diracHeat b lam v =
      heatOp b lam u * S.dirac.commutatorCLM S.dense_domain hA * heatOp b lam v := by
  ext x
  obtain ⟨hvx, hv_eq⟩ := dirac_heatOp S b lam heig hv x
  let y : S.dirac.domain := ⟨heatOp b lam v x, hvx⟩
  simp only [sub_apply, mul_apply_eq_comp]
  rw [show S.dirac.commutatorCLM S.dense_domain hA (heatOp b lam v x) =
      S.dirac ⟨A_op y, hA.map_mem_domain y⟩ - A_op (S.dirac y) from
    S.dirac.commutatorCLM_apply_coe S.dense_domain hA y,
    map_sub, heatOp_dirac S b lam heig hu ⟨A_op y, hA.map_mem_domain y⟩, hv_eq]

/-- Bounded heat-Laplacian commutator identity for `u, v > 0` and `D`-Lipschitz `A`:
`D² e^{-u D²} A e^{-v D²} - e^{-u D²} A D² e^{-v D²} =
  D e^{-u D²} [D, A] e^{-v D²} + e^{-u D²} [D, A] D e^{-v D²}`. -/
theorem absDiracPowHeat_two_mul_sub_mul_absDiracPowHeat_two {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ S.dirac.domain, S.dirac ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {A_op : H →L[ℂ] H} (hA : S.dirac.IsOperatorLipschitz A_op)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    absDiracPowHeat b lam 2 u * A_op * heatOp b lam v -
        heatOp b lam u * A_op * absDiracPowHeat b lam 2 v =
      diracHeat b lam u * S.dirac.commutatorCLM S.dense_domain hA * heatOp b lam v +
        heatOp b lam u * S.dirac.commutatorCLM S.dense_domain hA * diracHeat b lam v := by
  have hu2 : 0 < u / 2 := half_pos hu
  have hv2 : 0 < v / 2 := half_pos hv
  have h1 := congrArg (diracHeat b lam (u / 2) * ·)
    (diracHeat_mul_sub_mul_diracHeat S b lam heig hA hu2 hv)
  have h2 := congrArg (· * diracHeat b lam (v / 2))
    (diracHeat_mul_sub_mul_diracHeat S b lam heig hA hu hv2)
  have hu_add : u / 2 + u / 2 = u := add_halves u
  have hv_add : v / 2 + v / 2 = v := add_halves v
  simp only [mul_sub, sub_mul, ← mul_assoc] at h1 h2
  rw [diracHeat_mul_diracHeat b lam hu2 hu2, diracHeat_mul_heatOp b lam hu2 hu2.le, hu_add] at h1
  simp only [mul_assoc] at h2
  rw [heatOp_mul_diracHeat b lam hv2.le hv2, diracHeat_mul_diracHeat b lam hv2 hv2, hv_add] at h2
  simp only [← mul_assoc] at h2
  calc absDiracPowHeat b lam 2 u * A_op * heatOp b lam v -
          heatOp b lam u * A_op * absDiracPowHeat b lam 2 v
      = (absDiracPowHeat b lam 2 u * A_op * heatOp b lam v -
          diracHeat b lam u * A_op * diracHeat b lam v) +
        (diracHeat b lam u * A_op * diracHeat b lam v -
          heatOp b lam u * A_op * absDiracPowHeat b lam 2 v) := by abel
    _ = diracHeat b lam u * S.dirac.commutatorCLM S.dense_domain hA * heatOp b lam v +
          heatOp b lam u * S.dirac.commutatorCLM S.dense_domain hA * diracHeat b lam v := by
        rw [h1, h2]

/-- Smooth heat-chain trace with a single Dirac insertion `D = sgn(D) |D|` at slot `j`. -/
def diracSlotTrace {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1))
    (τ : Fin (m + 1) → ℝ) : ℂ :=
  cyclicChainTrace S b lam (Function.update X j (X j * diracSign b lam)) (Pi.single j 1) τ

theorem diracSlotTrace_def {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1))
    (τ : Fin (m + 1) → ℝ) :
    diracSlotTrace S b lam X j τ =
      cyclicChainTrace S b lam (Function.update X j (X j * diracSign b lam))
        (Pi.single j 1) τ := by
  rw [diracSlotTrace]

/-- Simplex integral of `diracSlotTrace` at time scale `t`. -/
def diracSlotBracket {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (t : ℝ) : ℂ :=
  simplexIntegral m (fun σ ↦ diracSlotTrace S b lam X j (fun i ↦ t * σ i)) 1

theorem diracSlotBracket_def {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (t : ℝ) :
    diracSlotBracket S b lam X j t =
      simplexIntegral m (fun σ ↦ diracSlotTrace S b lam X j (fun i ↦ t * σ i)) 1 := by
  rw [diracSlotBracket]

theorem diracSlotTrace_comp_finRotate_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {τ : Fin (m + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i) (hsum : 0 < ∑ i : Fin (m + 1), τ i)
    (j : Fin (m + 1)) (k : ℕ) :
    diracSlotTrace S b lam
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))) i))
        ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))).symm j)
        (fun i ↦ τ ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))) i)) =
      diracSlotTrace S b lam X j τ := by
  let rot : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ k
  have hXu : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X j (X j * diracSign b lam) i) := by
    intro i
    by_cases hi : i = j
    · subst hi; simp [isSmoothFor_mul (hX i) (isSmoothFor_diracSign S b lam heig)]
    · rw [Function.update_of_ne hi]; exact hX i
  have h1 : Function.update (fun i ↦ X (rot i)) (rot.symm j)
      (X (rot (rot.symm j)) * diracSign b lam) =
      fun i ↦ Function.update X j (X j * diracSign b lam) (rot i) := by
    ext i
    by_cases hi : i = rot.symm j
    · subst hi; simp
    · have hne : rot i ≠ j := fun h ↦ hi (by rw [← h, rot.symm_apply_apply])
      rw [Function.update_of_ne hi, Function.update_of_ne hne]
  have h2 : (Pi.single (rot.symm j) 1 : Fin (m + 1) → ℕ) =
      fun i ↦ (Pi.single j 1 : Fin (m + 1) → ℕ) (rot i) := by
    ext i
    by_cases hi : i = rot.symm j
    · subst hi; simp
    · have hne : rot i ≠ j := fun h ↦ hi (by rw [← h, rot.symm_apply_apply])
      simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
  rw [diracSlotTrace_def, diracSlotTrace_def, h1, h2]
  exact cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hXu (Pi.single j 1)
    hτ hsum k

theorem diracSlotBracket_comp_finRotate_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (j : Fin (m + 1)) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    diracSlotBracket S b lam
        (fun i ↦ X ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))) i))
        ((finRotate (m + 1) ^ k : Equiv.Perm (Fin (m + 1))).symm j) t =
      diracSlotBracket S b lam X j t := by
  let rot : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ k
  have hXu : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update (fun l ↦ X (rot l)) (rot.symm j)
        (X (rot (rot.symm j)) * diracSign b lam) i) := by
    intro i
    by_cases hi : i = rot.symm j
    · rw [hi, Function.update_self]
      exact isSmoothFor_mul (hX _) (isSmoothFor_diracSign S b lam heig)
    · rw [Function.update_of_ne hi]; exact hX (rot i)
  have hcont : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      diracSlotTrace S b lam (fun i ↦ X (rot i)) (rot.symm j) (fun i ↦ t * σ i))
      (simplexSet m 1) := by
    have hmap : Continuous (fun σ : Fin (m + 1) → ℝ ↦ fun i ↦ t * σ i) :=
      continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hXu
      (Pi.single (rot.symm j) 1)).comp hmap.continuousOn fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  rw [diracSlotBracket_def, diracSlotBracket_def,
    ← simplexIntegral_comp_finRotate_pow zero_le_one k hcont]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hsum : 0 < ∑ i : Fin (m + 1), t * σ i := by
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  exact diracSlotTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hX
    (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum j k

private lemma powHeatChain_split_first_last {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 2) → (H →L[ℂ] H)) (r : Fin (m + 2) → ℕ)
    (τ : Fin (m + 2) → ℝ) :
    powHeatChain b lam X r τ =
      (X 0 * powHeatFactor b lam (r 0) (τ 0)) *
        (powHeatChain b lam (fun i : Fin m ↦ X i.succ.castSucc)
          (fun i ↦ r i.succ.castSucc) (fun i ↦ τ i.succ.castSucc) *
          X (Fin.last (m + 1))) *
        powHeatFactor b lam (r (Fin.last (m + 1))) (τ (Fin.last (m + 1))) := by
  have haux : ∀ (n : ℕ) (Y : Fin (n + 1) → (H →L[ℂ] H)) (s : Fin (n + 1) → ℕ)
      (u : Fin (n + 1) → ℝ),
      powHeatChain b lam Y s u =
        (powHeatChain b lam (fun i : Fin n ↦ Y i.castSucc)
          (fun i ↦ s i.castSucc) (fun i ↦ u i.castSucc) * Y (Fin.last n)) *
          powHeatFactor b lam (s (Fin.last n)) (u (Fin.last n)) := by
    intro n
    induction n with
    | zero =>
        intro Y s u
        rw [powHeatChain_succ, powHeatChain_zero, powHeatChain_zero, mul_one, one_mul]
        rfl
    | succ n ih =>
        intro Y s u
        conv_lhs => rw [powHeatChain_succ]
        conv_rhs => rw [powHeatChain_succ]
        rw [ih (fun i ↦ Y i.succ) (fun i ↦ s i.succ) (fun i ↦ u i.succ)]
        simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, mul_assoc]
  rw [powHeatChain_succ, haux m (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ)]
  simp only [Fin.succ_last, Fin.castSucc_succ, mul_assoc]

/-- Sum of the first and last Dirac insertions equals minus the bracket with `[D, A]`
in slot `0`. -/
theorem diracSlotBracket_zero_add_last {κ : Type*} (E : EvenSpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {A_op : H →L[ℂ] H} (hA_lip : E.dirac.IsOperatorLipschitz A_op)
    (hA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple) A_op)
    (hdA_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
      (E.dirac.commutatorCLM E.toSpectralTriple.dense_domain hA_lip))
    {Y : Fin (m + 1) → (H →L[ℂ] H)}
    (hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple) (Y i))
    {t : ℝ} (ht : 0 < t) :
    diracSlotBracket E.toSpectralTriple b lam (Fin.cons (E.grading * A_op) Y) 0 t +
        diracSlotBracket E.toSpectralTriple b lam (Fin.cons (E.grading * A_op) Y)
          (Fin.last (m + 1)) t =
      -jloBracket E.toSpectralTriple b lam
        (Fin.cons (E.grading * E.dirac.commutatorCLM E.toSpectralTriple.dense_domain hA_lip)
          Y) t := by
  let S := E.toSpectralTriple
  let X : Fin (m + 2) → (H →L[ℂ] H) := Fin.cons (E.grading * A_op) Y
  let dA : H →L[ℂ] H := E.dirac.commutatorCLM S.dense_domain hA_lip
  let X' : Fin (m + 2) → (H →L[ℂ] H) := Fin.cons (E.grading * dA) Y
  have hγ_sm : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
    isSmoothFor_grading E b lam heig
  have hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i) := fun i ↦
    Fin.cases (isSmoothFor_mul hγ_sm hA_sm) hY i
  have hX' : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X' i) := fun i ↦
    Fin.cases (isSmoothFor_mul hγ_sm hdA_sm) hY i
  have hX0 : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X 0 (X 0 * diracSign b lam) i) := fun i ↦ by
    by_cases hi : i = 0
    · rw [hi, Function.update_self]
      exact isSmoothFor_mul (hX 0) (isSmoothFor_diracSign S b lam heig)
    · rw [Function.update_of_ne hi]; exact hX i
  have hXl : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X (Fin.last (m + 1))
        (X (Fin.last (m + 1)) * diracSign b lam) i) := fun i ↦ by
    by_cases hi : i = Fin.last (m + 1)
    · rw [hi, Function.update_self]
      exact isSmoothFor_mul (hX _) (isSmoothFor_diracSign S b lam heig)
    · rw [Function.update_of_ne hi]; exact hX i
  have hpt : ∀ (τ : Fin (m + 2) → ℝ), (∀ i, 0 ≤ τ i) → 0 < ∑ i : Fin (m + 2), τ i →
      diracSlotTrace S b lam X 0 τ + diracSlotTrace S b lam X (Fin.last (m + 1)) τ =
        -cyclicChainTrace S b lam X' 0 τ := by
    intro τ hτ hsum
    have ht0 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX0
      (Pi.single 0 1) hτ hsum
    have htl := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hXl
      (Pi.single (Fin.last (m + 1)) 1) hτ hsum
    have htx := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX' 0 hτ hsum
    have hev : (fun ε : ℝ ↦
        hilbertTrace (powHeatChain b lam (Function.update X 0 (X 0 * diracSign b lam))
          (Pi.single 0 1) (fun i ↦ τ i + ε)) +
        hilbertTrace (powHeatChain b lam
          (Function.update X (Fin.last (m + 1)) (X (Fin.last (m + 1)) * diracSign b lam))
          (Pi.single (Fin.last (m + 1)) 1) (fun i ↦ τ i + ε))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
        fun ε : ℝ ↦ -hilbertTrace (powHeatChain b lam X' 0 (fun i ↦ τ i + ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos : ∀ i, 0 < τ i + ε := fun i ↦ by linarith [hτ i, Set.mem_Ioi.mp hε]
      set u0 : ℝ := τ 0 + ε
      set ul : ℝ := τ (Fin.last (m + 1)) + ε
      have hu0 : 0 < u0 := hpos 0
      have hul : 0 < ul := hpos (Fin.last (m + 1))
      let M : H →L[ℂ] H := powHeatChain b lam (fun i : Fin m ↦ X i.succ.castSucc) 0
        (fun i ↦ τ i.succ.castSucc + ε) * X (Fin.last (m + 1))
      have hne0l : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := (Fin.succ_ne_zero (Fin.last m)).symm
      have hmid_eq0 : powHeatChain b lam
          (fun i : Fin m ↦ Function.update X 0 (X 0 * diracSign b lam) i.succ.castSucc)
          (fun i ↦ (Pi.single 0 1 : Fin (m + 2) → ℕ) i.succ.castSucc)
          (fun i ↦ τ i.succ.castSucc + ε) *
          Function.update X 0 (X 0 * diracSign b lam) (Fin.last (m + 1)) = M := by
        have h1 : (fun i : Fin m ↦ Function.update X 0 (X 0 * diracSign b lam) i.succ.castSucc) =
            fun i ↦ X i.succ.castSucc := funext fun i ↦
          Function.update_of_ne (by simp [Fin.ext_iff]) _ _
        have h2 : (fun i : Fin m ↦ (Pi.single 0 1 : Fin (m + 2) → ℕ) i.succ.castSucc) = 0 :=
          funext fun i ↦ Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _
        rw [h1, h2, Function.update_of_ne hne0l.symm]
      have hmid_eql : powHeatChain b lam
          (fun i : Fin m ↦ Function.update X (Fin.last (m + 1))
            (X (Fin.last (m + 1)) * diracSign b lam) i.succ.castSucc)
          (fun i ↦ (Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → ℕ) i.succ.castSucc)
          (fun i ↦ τ i.succ.castSucc + ε) *
          Function.update X (Fin.last (m + 1))
            (X (Fin.last (m + 1)) * diracSign b lam) (Fin.last (m + 1)) = M * diracSign b lam := by
        have h1 : (fun i : Fin m ↦ Function.update X (Fin.last (m + 1))
            (X (Fin.last (m + 1)) * diracSign b lam) i.succ.castSucc) =
            fun i ↦ X i.succ.castSucc := funext fun i ↦
          Function.update_of_ne (Fin.castSucc_ne_last i.succ) _ _
        have h2 : (fun i : Fin m ↦ (Pi.single (Fin.last (m + 1)) 1 : Fin (m + 2) → ℕ)
            i.succ.castSucc) = 0 :=
          funext fun i ↦ Pi.single_eq_of_ne (Fin.castSucc_ne_last i.succ) _
        rw [h1, h2, Function.update_self, ← mul_assoc]
      have hmid_eqx : powHeatChain b lam (fun i : Fin m ↦ X' i.succ.castSucc) 0
          (fun i ↦ τ i.succ.castSucc + ε) * X' (Fin.last (m + 1)) = M := by
        have h1 : (fun i : Fin m ↦ X' i.succ.castSucc) = fun i ↦ X i.succ.castSucc :=
          funext fun i ↦ by
            rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
            simp [X, X']
        have h2 : X' (Fin.last (m + 1)) = X (Fin.last (m + 1)) := by
          rw [← Fin.succ_last]; simp [X, X']
        rw [h1, h2]
      have hterm0 : hilbertTrace (powHeatChain b lam (Function.update X 0 (X 0 * diracSign b lam))
          (Pi.single 0 1) (fun i ↦ τ i + ε)) =
          hilbertTrace ((E.grading * (heatOp b lam ul * A_op * diracHeat b lam u0)) * M) := by
        rw [powHeatChain_split_first_last, hmid_eq0, Function.update_self, Pi.single_eq_same,
          Pi.single_eq_of_ne hne0l.symm, powHeatFactor_eq_absDiracPowHeat b lam 1 hu0,
          powHeatFactor_zero]
        have htc := isTraceClass_heatOp b lam hfin hs hsumm hul
        rw [hilbertTrace_mul_comm _ htc]
        congr 1
        have hX0_eq : X 0 = E.grading * A_op := rfl
        rw [hX0_eq]
        calc heatOp b lam ul *
              ((E.grading * A_op * diracSign b lam * absDiracPowHeat b lam 1 u0) * M)
            = (heatOp b lam ul * E.grading) * A_op *
                (diracSign b lam * absDiracPowHeat b lam 1 u0) * M := by
                simp only [mul_assoc]
          _ = (E.grading * heatOp b lam ul) * A_op * diracHeat b lam u0 * M := by
                rw [heatOp_commute_grading E b lam heig hul.le,
                  diracSign_mul_absDiracPowHeat_one b lam hu0]
          _ = (E.grading * (heatOp b lam ul * A_op * diracHeat b lam u0)) * M := by
                simp only [mul_assoc]
      have hterml : hilbertTrace (powHeatChain b lam
          (Function.update X (Fin.last (m + 1)) (X (Fin.last (m + 1)) * diracSign b lam))
          (Pi.single (Fin.last (m + 1)) 1) (fun i ↦ τ i + ε)) =
          hilbertTrace ((-(E.grading * (diracHeat b lam ul * A_op * heatOp b lam u0))) * M) := by
        rw [powHeatChain_split_first_last, hmid_eql, Function.update_of_ne hne0l,
          Pi.single_eq_same, Pi.single_eq_of_ne hne0l, powHeatFactor_zero,
          powHeatFactor_eq_absDiracPowHeat b lam 1 hul]
        have hmerge : (X 0 * heatOp b lam u0) * (M * diracSign b lam) *
            absDiracPowHeat b lam 1 ul =
            (X 0 * heatOp b lam u0 * M) * diracHeat b lam ul := by
          calc (X 0 * heatOp b lam u0) * (M * diracSign b lam) * absDiracPowHeat b lam 1 ul
              = (X 0 * heatOp b lam u0 * M) * (diracSign b lam * absDiracPowHeat b lam 1 ul) := by
                  simp only [mul_assoc]
            _ = (X 0 * heatOp b lam u0 * M) * diracHeat b lam ul := by
                  rw [diracSign_mul_absDiracPowHeat_one b lam hul]
        rw [hmerge]
        have htc := isTraceClass_diracHeat b lam hfin hs hsumm hul
        rw [hilbertTrace_mul_comm _ htc]
        congr 1
        have hX0_eq : X 0 = E.grading * A_op := rfl
        rw [hX0_eq]
        have hanti : diracHeat b lam ul * E.grading = -(E.grading * diracHeat b lam ul) := by
          rw [diracHeat_anticommute_grading E b lam heig hul, neg_neg]
        calc diracHeat b lam ul * (E.grading * A_op * heatOp b lam u0 * M)
            = (diracHeat b lam ul * E.grading) * A_op * heatOp b lam u0 * M := by
                simp only [mul_assoc]
          _ = -(E.grading * diracHeat b lam ul) * A_op * heatOp b lam u0 * M := by rw [hanti]
          _ = -(E.grading * (diracHeat b lam ul * A_op * heatOp b lam u0)) * M := by
                simp only [neg_mul, mul_assoc]
      have htermx : hilbertTrace (powHeatChain b lam X' 0 (fun i ↦ τ i + ε)) =
          hilbertTrace ((E.grading * (heatOp b lam ul * dA * heatOp b lam u0)) * M) := by
        rw [powHeatChain_split_first_last]
        have h0f : (fun i : Fin m ↦ (0 : Fin (m + 2) → ℕ) i.succ.castSucc) = 0 := rfl
        rw [h0f, hmid_eqx]
        simp only [Pi.zero_apply, powHeatFactor_zero]
        have htc := isTraceClass_heatOp b lam hfin hs hsumm hul
        rw [hilbertTrace_mul_comm _ htc]
        congr 1
        have hX'0_eq : X' 0 = E.grading * dA := rfl
        rw [hX'0_eq]
        calc heatOp b lam ul * (E.grading * dA * heatOp b lam u0 * M)
            = (heatOp b lam ul * E.grading) * dA * heatOp b lam u0 * M := by
                simp only [mul_assoc]
          _ = (E.grading * heatOp b lam ul) * dA * heatOp b lam u0 * M := by
                rw [heatOp_commute_grading E b lam heig hul.le]
          _ = (E.grading * (heatOp b lam ul * dA * heatOp b lam u0)) * M := by
                simp only [mul_assoc]
      have htc0 : IsTraceClass
          ((E.grading * (heatOp b lam ul * A_op * diracHeat b lam u0)) * M) := by
        have h1 := isTraceClass_diracHeat b lam hfin hs hsumm hu0
        exact isTraceClass_mul_right
          (isTraceClass_mul_left E.grading (isTraceClass_mul_left _ h1)) M
      have htcl : IsTraceClass
          ((-(E.grading * (diracHeat b lam ul * A_op * heatOp b lam u0))) * M) := by
        have h1 := isTraceClass_heatOp b lam hfin hs hsumm hu0
        exact isTraceClass_mul_right
          (isTraceClass_neg (isTraceClass_mul_left E.grading (isTraceClass_mul_left _ h1))) M
      rw [hterm0, hterml, htermx, ← hilbertTrace_add htc0 htcl, ← hilbertTrace_neg]
      congr 1
      have hcomm := diracHeat_mul_sub_mul_diracHeat S b lam heig hA_lip hul hu0
      have hdiff : heatOp b lam ul * A_op * diracHeat b lam u0 -
          diracHeat b lam ul * A_op * heatOp b lam u0 =
          -(heatOp b lam ul * dA * heatOp b lam u0) := by
        rw [← hcomm]; abel
      calc (E.grading * (heatOp b lam ul * A_op * diracHeat b lam u0)) * M +
            -(E.grading * (diracHeat b lam ul * A_op * heatOp b lam u0)) * M
          = (E.grading * (heatOp b lam ul * A_op * diracHeat b lam u0 -
              diracHeat b lam ul * A_op * heatOp b lam u0)) * M := by
            rw [mul_sub, sub_mul, sub_eq_add_neg, neg_mul]
        _ = (E.grading * -(heatOp b lam ul * dA * heatOp b lam u0)) * M := by rw [hdiff]
        _ = -(E.grading * (heatOp b lam ul * dA * heatOp b lam u0) * M) := by
            simp only [mul_neg, neg_mul]
    exact tendsto_nhds_unique ((ht0.add htl).congr' hev) htx.neg
  have hcont0 : ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦
      diracSlotTrace S b lam X 0 (fun i ↦ t * σ i)) (simplexSet (m + 1) 1) := by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX0
      (Pi.single 0 1)).comp (continuous_pi fun i ↦ continuous_const.mul
      (continuous_apply i)).continuousOn fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hcontl : ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦
      diracSlotTrace S b lam X (Fin.last (m + 1)) (fun i ↦ t * σ i)) (simplexSet (m + 1) 1) := by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hXl
      (Pi.single (Fin.last (m + 1)) 1)).comp (continuous_pi fun i ↦ continuous_const.mul
      (continuous_apply i)).continuousOn fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  rw [diracSlotBracket_def, diracSlotBracket_def, jloBracket_def,
    ← simplexIntegral_add zero_le_one hcont0 hcontl, ← simplexIntegral_neg]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  have hsum : 0 < ∑ i : Fin (m + 2), t * σ i := by
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  exact hpt (fun i ↦ t * σ i) (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum

end DiracSignAndCommutator

end ConnesMoscovici
end TauCeti
end
