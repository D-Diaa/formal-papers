/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DuhamelSplit

/-!
# Projection Algebra, Grading Transport, and Degree-Zero Transgression

Provides the algebraic, grading-transport, and degree-zero building blocks for the JLO
transgression recursion along the decoupling path `D_s = D + s V`:

1. **Projection algebra & path commutators**: identities for `R = P - (2⁻¹) • 1`, `K = [D, P]`,
   and `V = (2 P - 1) K`, together with `[D_s, R] = (1 - s) K` and
   `D_s (γ B) + (γ B) D_s = -(γ [D_s, B])`.
2. **Grading transport & slot-`0` fusion**: moving `γ` across `rawHeatChainS`, fusing a bare `γ`
   at slot `0` via `simplexIntegral_fuse_last`, and scalar linearity of `shiftDiracBracket`.
3. **JLO tuples & degree-`0` transgression**: `oddJloTuple`, `evenJloTuple`, `oddJloInt`,
   `shiftBracket_grading_K_V_eq_odd`, the degree-`0` identity
   `rawJloBracket ![γ P] t = index + t * oddJloInt 0 t`, the alternating cyclic identity
   `fin_alt_sum_pair_eq`, and the `Fin.removeNth`/`Fin.insertNth` lookup lemma.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section TransgressionAlgebra

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] [CompleteSpace H] in
lemma proj_shifted_sq {P : H →L[ℂ] H} (hP_idemp : P * P = P) :
    (P - (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) * (P - (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) =
      (4⁻¹ : ℂ) • 1 := by
  have h1 : (P - (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) * (P - (2⁻¹ : ℂ) • (1 : H →L[ℂ] H)) =
      P * P - ((2⁻¹ : ℂ) + (2⁻¹ : ℂ)) • P +
        ((2⁻¹ : ℂ) * (2⁻¹ : ℂ)) • (1 : H →L[ℂ] H) := by
    rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_smul_comm,
      one_mul, mul_one, one_mul, add_smul]
    abel
  rw [h1, hP_idemp]
  norm_num

lemma commutator_leibniz (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    E.dirac.commutatorCLM E.dense_domain hP =
      E.dirac.commutatorCLM E.dense_domain hP * P +
        P * E.dirac.commutatorCLM E.dense_domain hP := by
  have h1 := E.dirac.commutatorCLM_mul E.dense_domain hP hP (hP.mul hP)
  rwa [LinearPMap.commutatorCLM_congr E.dense_domain (hP.mul hP) hP hP_idemp] at h1

lemma proj_shifted_anticomm_K (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    (P - (2⁻¹ : ℂ) • 1) * E.dirac.commutatorCLM E.dense_domain hP +
      E.dirac.commutatorCLM E.dense_domain hP * (P - (2⁻¹ : ℂ) • 1) = 0 := by
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hleib : K = K * P + P * K := commutator_leibniz E hP_idemp hP
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have h2 : (2⁻¹ : ℂ) • K + (2⁻¹ : ℂ) • K = K := by
    rw [← add_smul]; norm_num
  calc P * K - (2⁻¹ : ℂ) • K + (K * P - (2⁻¹ : ℂ) • K)
      = (K * P + P * K) - ((2⁻¹ : ℂ) • K + (2⁻¹ : ℂ) • K) := by abel
    _ = K - K := by rw [← hleib, h2]
    _ = 0 := sub_self K

lemma decouplingPerturb_eq_two_mul (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) :
    decouplingPerturb E P hP =
      (2 : ℂ) • ((P - (2⁻¹ : ℂ) • 1) * E.dirac.commutatorCLM E.dense_domain hP) := by
  rw [decouplingPerturb_def, ← smul_mul_assoc, smul_sub, smul_smul]
  norm_num

lemma proj_shifted_mul_K (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) :
    (P - (2⁻¹ : ℂ) • 1) * E.dirac.commutatorCLM E.dense_domain hP =
      (2⁻¹ : ℂ) • decouplingPerturb E P hP := by
  rw [decouplingPerturb_eq_two_mul E hP, smul_smul]; norm_num

lemma K_mul_proj_shifted (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    E.dirac.commutatorCLM E.dense_domain hP * (P - (2⁻¹ : ℂ) • 1) =
      -(2⁻¹ : ℂ) • decouplingPerturb E P hP := by
  have h1 := eq_neg_of_add_eq_zero_right (proj_shifted_anticomm_K E hP_idemp hP)
  rw [h1, proj_shifted_mul_K E hP, neg_smul]

lemma proj_shifted_mul_V (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    (P - (2⁻¹ : ℂ) • 1) * decouplingPerturb E P hP =
      (2⁻¹ : ℂ) • E.dirac.commutatorCLM E.dense_domain hP := by
  rw [decouplingPerturb_eq_two_mul E hP, mul_smul_comm, ← mul_assoc, proj_shifted_sq hP_idemp,
    smul_mul_assoc, one_mul, smul_smul]
  norm_num

lemma V_mul_proj_shifted (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    decouplingPerturb E P hP * (P - (2⁻¹ : ℂ) • 1) =
      -(2⁻¹ : ℂ) • E.dirac.commutatorCLM E.dense_domain hP := by
  set R : H →L[ℂ] H := P - (2⁻¹ : ℂ) • 1
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hKR : K * R = -(R * K) :=
    eq_neg_of_add_eq_zero_right (proj_shifted_anticomm_K E hP_idemp hP)
  rw [decouplingPerturb_eq_two_mul E hP, smul_mul_assoc, mul_assoc, hKR, mul_neg, ← mul_assoc,
    proj_shifted_sq hP_idemp, smul_mul_assoc, one_mul, smul_neg, smul_smul, ← neg_smul]
  norm_num

lemma grading_mul_proj_shifted (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hγP : Commute E.grading P) :
    E.grading * (P - (2⁻¹ : ℂ) • 1) = (P - (2⁻¹ : ℂ) • 1) * E.grading := by
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hγP.eq]

lemma grading_mul_R_mul_R (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) :
    (E.grading * (P - (2⁻¹ : ℂ) • 1)) * (P - (2⁻¹ : ℂ) • 1) = (4⁻¹ : ℂ) • E.grading := by
  rw [mul_assoc, proj_shifted_sq hP_idemp, mul_smul_comm, mul_one]

lemma R_mul_grading_mul_R (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hγP : Commute E.grading P) :
    (P - (2⁻¹ : ℂ) • 1) * (E.grading * (P - (2⁻¹ : ℂ) • 1)) = (4⁻¹ : ℂ) • E.grading := by
  rw [← mul_assoc, ← grading_mul_proj_shifted E hγP, grading_mul_R_mul_R E hP_idemp]

lemma perturbDirac_comm_proj (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) (s : ℝ)
    (y : (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain) :
    ∃ hPy : P y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain,
      perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨P y, hPy⟩ -
        P (perturbDirac E.dirac (decouplingPerturb E P hP) s y) =
      (((1 - s : ℝ) : ℂ) • E.dirac.commutatorCLM E.dense_domain hP) y := by
  have hPy : P y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain :=
    hP.map_mem_domain y
  refine ⟨hPy, ?_⟩
  have hcomm := commutatorCLM_vadd_smul_decouplingPerturb E hP_idemp hP s
  have happ := ((((s • decouplingPerturb E P hP : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ
    E.dirac).commutatorCLM_apply_coe E.dense_domain
      (hP.vadd (s • decouplingPerturb E P hP)) y).symm
  simpa only [perturbDirac_def, hcomm] using happ

lemma perturbDirac_comm_R (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) (s : ℝ)
    (y : (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain) :
    ∃ hRy : (P - (2⁻¹ : ℂ) • 1) y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain,
      perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨(P - (2⁻¹ : ℂ) • 1) y, hRy⟩ -
        (P - (2⁻¹ : ℂ) • 1) (perturbDirac E.dirac (decouplingPerturb E P hP) s y) =
      (((1 - s : ℝ) : ℂ) • E.dirac.commutatorCLM E.dense_domain hP) y := by
  obtain ⟨hPy, hPeq⟩ := perturbDirac_comm_proj E hP_idemp hP s y
  let Ds := perturbDirac E.dirac (decouplingPerturb E P hP) s
  have hRy : (P - (2⁻¹ : ℂ) • 1) y ∈ Ds.domain :=
    Ds.domain.sub_mem hPy (Ds.domain.smul_mem _ y.2)
  refine ⟨hRy, ?_⟩
  have hsub : (⟨(P - (2⁻¹ : ℂ) • 1) y, hRy⟩ : Ds.domain) =
      ⟨P y, hPy⟩ - (2⁻¹ : ℂ) • y := Subtype.ext (by
    change (P - (2⁻¹ : ℂ) • 1) (y : H) = P (y : H) - (2⁻¹ : ℂ) • (y : H)
    simp)
  change Ds.toFun ⟨(P - (2⁻¹ : ℂ) • 1) y, hRy⟩ - _ = _
  rw [hsub, map_sub, map_smul, sub_apply, smul_apply, one_apply_eq_self]
  change (Ds ⟨P y, hPy⟩ - (2⁻¹ : ℂ) • Ds y) - (P (Ds y) - (2⁻¹ : ℂ) • Ds y) = _
  rw [← hPeq]; abel

lemma perturbDirac_grading_anticomm (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P) (s : ℝ)
    (y : (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain) :
    perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨E.grading y, E.grading_mem_domain y⟩ =
      -E.grading (perturbDirac E.dirac (decouplingPerturb E P hP) s y) := by
  let V := decouplingPerturb E P hP
  have hγV : V (E.grading y) = -(E.grading (V y)) := by
    have h1 := DFunLike.congr_fun (grading_mul_decouplingPerturb E hγP hP) (y : H)
    have h2 : E.grading (V y) = -(V (E.grading y)) := by
      simpa [mul_apply_eq_comp, neg_apply] using h1
    exact neg_eq_iff_eq_neg.mp h2.symm
  have hyD : (y : H) ∈ E.dirac.domain := y.2
  have h1 : perturbDirac E.dirac (decouplingPerturb E P hP) s
      ⟨E.grading y, E.grading_mem_domain y⟩ =
      s • V (E.grading y) + E.dirac ⟨E.grading y, E.grading_mem_domain ⟨y.1, hyD⟩⟩ :=
    perturbDirac_apply E.dirac (decouplingPerturb E P hP) s
      ⟨E.grading y, E.grading_mem_domain ⟨y.1, hyD⟩⟩
  have h2 : perturbDirac E.dirac (decouplingPerturb E P hP) s y =
      s • V y + E.dirac ⟨y.1, hyD⟩ :=
    perturbDirac_apply E.dirac (decouplingPerturb E P hP) s ⟨y.1, hyD⟩
  rw [h1, h2, E.dirac_grading ⟨y.1, hyD⟩, hγV, map_add, map_smul_of_tower, smul_neg, neg_add]

lemma perturbDirac_anticomm_grading_mul (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P) (s : ℝ)
    {B K_B : H →L[ℂ] H}
    (hcomm : ∀ y : (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain,
      ∃ hBy : B y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain,
        perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨B y, hBy⟩ -
          B (perturbDirac E.dirac (decouplingPerturb E P hP) s y) = K_B y)
    (y : (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain) :
    ∃ hγBy : (E.grading * B) y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain,
      perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨(E.grading * B) y, hγBy⟩ +
        (E.grading * B) (perturbDirac E.dirac (decouplingPerturb E P hP) s y) =
      (-(E.grading * K_B)) y := by
  obtain ⟨hBy, hBeq⟩ := hcomm y
  have hγBy : (E.grading * B) y ∈ (perturbDirac E.dirac (decouplingPerturb E P hP) s).domain :=
    E.grading_mem_domain ⟨B y, hBy⟩
  refine ⟨hγBy, ?_⟩
  have h1 := perturbDirac_grading_anticomm E hγP hP s ⟨B y, hBy⟩
  change perturbDirac E.dirac (decouplingPerturb E P hP) s ⟨E.grading (B y), hγBy⟩ +
    E.grading (B (perturbDirac E.dirac (decouplingPerturb E P hP) s y)) = -(E.grading (K_B y))
  rw [h1, ← hBeq, map_sub]
  abel

end TransgressionAlgebra

section GradingTransportAndFusion

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma heatS_commute_grading (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) (hcomp : E.dirac.HasCompactResolvent) (s : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    heatS E.isSelfAdjoint_dirac hcomp (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s u *
        E.grading =
      E.grading *
        heatS E.isSelfAdjoint_dirac hcomp (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s
          u := by
  set hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
  set b := perturbBasis E.isSelfAdjoint_dirac hcomp hV s
  set lam := perturbEig E.isSelfAdjoint_dirac hcomp hV s
  have hf : ∀ x : ℝ, ‖((Real.exp (-u * x ^ 2) : ℝ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hdiag : heatS E.isSelfAdjoint_dirac hcomp hV s u =
      hilbertDiag b (mkLinfty (fun k ↦ ((Real.exp (-u * lam k ^ 2) : ℝ) : ℂ)) fun k ↦ hf _) := by
    rw [heatS_def]
    exact ext_on_hilbertBasis b fun k ↦ by
      rw [heatOp_apply_basis b lam hu, hilbertDiag_apply_basis, mkLinfty_apply]
  rw [hdiag]
  have h := hilbertDiag_grading_comm (isSelfAdjoint_perturbDirac E.isSelfAdjoint_dirac hV s) b lam
    (perturbEig_spec E.isSelfAdjoint_dirac hcomp hV s)
    (fun x ↦ E.grading_mem_domain x) (fun x ↦ perturbDirac_grading_anticomm E hγP hP s x)
    (fun x ↦ ((Real.exp (-u * x ^ 2) : ℝ) : ℂ)) hf 1 (fun x ↦ by simp)
  simpa using h

private lemma rawHeatChainS_move_grading_step {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {γ : H →L[ℂ] H}
    (hγH : ∀ {u : ℝ}, 0 ≤ u → heatS hD hcomp hV s u * γ = γ * heatS hD hcomp hV s u)
    {m : ℕ} (Z : Fin (m + 2) → (H →L[ℂ] H)) {u : Fin (m + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (k : Fin (m + 1)) (hanti : γ * Z k.castSucc = -(Z k.castSucc * γ)) :
    rawHeatChainS hD hcomp hV s (Function.update Z k.castSucc (γ * Z k.castSucc)) u =
      -rawHeatChainS hD hcomp hV s (Function.update Z k.succ (γ * Z k.succ)) u := by
  induction m with
  | zero =>
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      rw [rawHeatChainS_succ, rawHeatChainS_zero, rawHeatChainS_succ, rawHeatChainS_zero]
      have h0ne : (0 : Fin 2) ≠ Fin.last 1 := by decide
      have h1ne : (Fin.last 1 : Fin 2) ≠ 0 := by decide
      have hupd1 : Function.update Z 0 (γ * Z 0) 0 = γ * Z 0 := Function.update_self _ _ _
      have hupd2 : Function.update Z 0 (γ * Z 0) (Fin.last 1) = Z (Fin.last 1) :=
        Function.update_of_ne h1ne _ _
      have hupd3 : Function.update Z (Fin.last 1) (γ * Z (Fin.last 1)) 0 = Z 0 :=
        Function.update_of_ne h0ne _ _
      have hupd4 : Function.update Z (Fin.last 1) (γ * Z (Fin.last 1)) (Fin.last 1) =
          γ * Z (Fin.last 1) := Function.update_self _ _ _
      have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h0s : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0c] at hanti
      rw [h0c, h0s]
      simp only [hupd1, hupd2, hupd3, hupd4]
      rw [hanti, neg_mul, neg_mul, mul_assoc (Z 0), ← hγH (hu 0)]
      simp only [mul_assoc]
  | succ m ih =>
      revert hanti
      refine Fin.lastCases ?_ ?_ k
      · intro hanti
        conv_lhs => rw [rawHeatChainS_succ, rawHeatChainS_succ]
        conv_rhs => rw [rawHeatChainS_succ, rawHeatChainS_succ]
        have hpref1 : (fun i : Fin (m + 1) ↦
            Function.update Z (Fin.last (m + 1)).castSucc (γ * Z (Fin.last (m + 1)).castSucc)
              i.castSucc.castSucc) = fun i ↦ Z i.castSucc.castSucc :=
          funext fun i ↦ Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; simp at this; omega) _ _
        have hpref2 : (fun i : Fin (m + 1) ↦
            Function.update Z (Fin.last (m + 2)) (γ * Z (Fin.last (m + 2)))
              i.castSucc.castSucc) = fun i ↦ Z i.castSucc.castSucc :=
          funext fun i ↦ Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; simp at this; omega) _ _
        have hne1 : Fin.last (m + 2) ≠ (Fin.last (m + 1)).castSucc :=
          (Fin.castSucc_ne_last (Fin.last (m + 1))).symm
        have hne2 : (Fin.last (m + 1)).castSucc ≠ Fin.last (m + 2) :=
          Fin.castSucc_ne_last (Fin.last (m + 1))
        have hsl : (Fin.last (m + 1)).succ = Fin.last (m + 2) := Fin.succ_last (m + 1)
        simp only [hsl, hpref1, hpref2, Function.update_self, Function.update_of_ne hne1,
          Function.update_of_ne hne2]
        rw [hanti, neg_mul, mul_neg, neg_mul, mul_assoc (Z (Fin.last (m + 1)).castSucc),
          ← hγH (hu _)]
        simp only [mul_assoc]
      · intro k' hanti
        conv_lhs => rw [rawHeatChainS_succ]
        conv_rhs => rw [rawHeatChainS_succ]
        have hlast1 : Function.update Z k'.castSucc.castSucc (γ * Z k'.castSucc.castSucc)
            (Fin.last (m + 2)) = Z (Fin.last (m + 2)) :=
          Function.update_of_ne (Fin.castSucc_ne_last _).symm _ _
        have hlast2 : Function.update Z k'.castSucc.succ (γ * Z k'.castSucc.succ)
            (Fin.last (m + 2)) = Z (Fin.last (m + 2)) :=
          Function.update_of_ne (by
            intro h; have := congrArg Fin.val h; simp at this; omega) _ _
        have hupd1 : (fun i : Fin (m + 2) ↦
            Function.update Z k'.castSucc.castSucc (γ * Z k'.castSucc.castSucc) i.castSucc) =
            Function.update (fun i : Fin (m + 2) ↦ Z i.castSucc) k'.castSucc
              (γ * Z k'.castSucc.castSucc) := funext fun i ↦ by
          by_cases hi : i = k'.castSucc
          · subst hi; simp
          · simp [hi, Fin.castSucc_inj.ne.mpr hi]
        have hupd2 : (fun i : Fin (m + 2) ↦
            Function.update Z k'.castSucc.succ (γ * Z k'.castSucc.succ) i.castSucc) =
            Function.update (fun i : Fin (m + 2) ↦ Z i.castSucc) k'.succ
              (γ * Z k'.succ.castSucc) := funext fun i ↦ by
          have hcs : k'.castSucc.succ = k'.succ.castSucc := rfl
          by_cases hi : i = k'.succ
          · subst hi; rw [hcs, Function.update_self, Function.update_self]
          · rw [hcs, Function.update_of_ne (Fin.castSucc_inj.ne.mpr hi),
              Function.update_of_ne hi]
        rw [hlast1, hlast2, hupd1, hupd2,
          ih (fun i ↦ Z i.castSucc) (fun i ↦ hu i.castSucc) k' hanti, neg_mul]

lemma rawHeatChainS_move_grading_from_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {γ : H →L[ℂ] H}
    (hγH : ∀ {u : ℝ}, 0 ≤ u → heatS hD hcomp hV s u * γ = γ * heatS hD hcomp hV s u)
    {m : ℕ} (Z : Fin (m + 1) → (H →L[ℂ] H)) {u : Fin (m + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (j : Fin (m + 1)) (hanti : ∀ i : Fin (m + 1), i.val < j.val → γ * Z i = -(Z i * γ)) :
    rawHeatChainS hD hcomp hV s (Function.update Z 0 (γ * Z 0)) u =
      ((-1 : ℂ) ^ j.val) • rawHeatChainS hD hcomp hV s (Function.update Z j (γ * Z j)) u := by
  induction j using Fin.induction with
  | zero => simp
  | succ j' ih =>
      have hj' : ∀ i : Fin (m + 1), i.val < j'.castSucc.val → γ * Z i = -(Z i * γ) :=
        fun i hi ↦ hanti i (by simp at hi ⊢; omega)
      rw [ih hj']
      cases m with
      | zero => exact Fin.elim0 j'
      | succ m' =>
          have hstep := rawHeatChainS_move_grading_step hD hcomp hV s hγH Z hu j'
            (hanti j'.castSucc (by simp))
          rw [hstep, smul_neg, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Fin.val_castSucc]

private lemma rawHeatChainS_mul_left_eq_update_zero {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    (γ : H →L[ℂ] H) :
    ∀ {m : ℕ} (Z : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ),
      γ * rawHeatChainS hD hcomp hV s Z u =
        rawHeatChainS hD hcomp hV s (Function.update Z 0 (γ * Z 0)) u
  | 0, Z, u => by
      rw [rawHeatChainS_zero, rawHeatChainS_zero, Function.update_self, mul_assoc]
  | m + 1, Z, u => by
      rw [rawHeatChainS_def, rawHeatChainS_def, rawHeatChain_eq_head_mul_tail,
        rawHeatChain_eq_head_mul_tail, Function.update_self]
      have htail : (fun i : Fin (m + 1) ↦ Function.update Z 0 (γ * Z 0) i.succ) =
          fun i ↦ Z i.succ := funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [htail]; simp only [mul_assoc]

private lemma rawHeatChainS_mul_heatS_last {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {m : ℕ} (Z : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) {a : ℝ}
    (hu_last : 0 ≤ u (Fin.last m)) (ha : 0 ≤ a) :
    rawHeatChainS hD hcomp hV s Z u * heatS hD hcomp hV s a =
      rawHeatChainS hD hcomp hV s Z
        (Function.update u (Fin.last m) (u (Fin.last m) + a)) := by
  cases m with
  | zero =>
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [rawHeatChainS_zero, rawHeatChainS_zero, mul_assoc, h0,
        heatS_mul_heatS hD hcomp hV s hu_last ha, Function.update_self]
  | succ m =>
      rw [rawHeatChainS_succ, rawHeatChainS_succ, mul_assoc, mul_assoc,
        heatS_mul_heatS hD hcomp hV s hu_last ha, Function.update_self]
      have hpref : (fun i : Fin (m + 1) ↦
          Function.update u (Fin.last (m + 1)) (u (Fin.last (m + 1)) + a) i.castSucc) =
          fun i ↦ u i.castSucc :=
        funext fun i ↦ Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hpref]

lemma shiftBracket_cons_grading_fuse {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {γ : H →L[ℂ] H}
    (hγH : ∀ {u : ℝ}, 0 ≤ u → heatS hD hcomp hV s u * γ = γ * heatS hD hcomp hV s u)
    {m : ℕ} (Z : Fin (m + 1) → (H →L[ℂ] H)) (j₀ : Fin (m + 1))
    (hanti : ∀ i : Fin (m + 1), i.val < j₀.val → γ * Z i = -(Z i * γ)) :
    shiftBracket hD hcomp hV s t (Fin.cons γ Z) 0 =
      ((-1 : ℂ) ^ j₀.val) *
        simplexIntegral m (fun τ ↦ (τ (Fin.rev j₀) : ℂ) *
          hilbertTrace (rawHeatChainS hD hcomp hV s
            (fun i ↦ Function.update Z j₀ (γ * Z j₀)
              ((finRotate (m + 1) ^ j₀.val : Equiv.Perm _) i))
            (fun i ↦ t * τ i))) 1 := by
  have hrot1 : (fun i : Fin (m + 2) ↦
      Fin.cons (α := fun _ ↦ H →L[ℂ] H) γ Z ((finRotate (m + 2) ^ 1 : Equiv.Perm _) i)) =
      Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z γ := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [pow_one]; simp
    · have hrot_j : (finRotate (m + 2) ^ 1 : Equiv.Perm _) j.castSucc = j.succ := by
        ext
        rw [val_finRotate_pow (Nat.succ_pos _) 1 j.castSucc, Fin.val_castSucc, Fin.val_succ,
          Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]
      rw [hrot_j, Fin.cons_succ, Fin.snoc_castSucc]
  rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht
      (Fin.cons γ Z) (δ := 0) (fun _ ↦ le_rfl) 1, hrot1]
  have hδ0 : (fun i : Fin (m + 2) ↦
      (0 : Fin (m + 2) → ℝ) ((finRotate (m + 2) ^ 1 : Equiv.Perm _) i)) = 0 := funext fun _ ↦ rfl
  rw [hδ0, shiftBracket_def]
  simp only [Pi.zero_apply, add_zero]
  set Y : Fin (m + 1) → (H →L[ℂ] H) := Function.update Z 0 (γ * Z 0)
  have hcont_Y : ContinuousOn (fun τ : Fin (m + 1) → ℝ ↦
      hilbertTrace (rawHeatChainS hD hcomp hV s Y (fun i ↦ t * τ i))) (simplexSet m 1) := by
    simpa only [Pi.zero_apply, add_zero] using
      continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht Y
        (δ := 0) (fun _ ↦ le_rfl)
  have hcongr : ∀ σ ∈ simplexSet (m + 1) 1,
      hilbertTrace (rawHeatChainS hD hcomp hV s (Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z γ)
        (fun i ↦ t * σ i)) =
      hilbertTrace (rawHeatChainS hD hcomp hV s Y (fun i ↦ t * simplexFuseLast σ i)) := by
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    have hfused := mem_simplexSet.mp (simplexFuseLast_mem hσ)
    have hsum_pos : 0 < ∑ i : Fin (m + 1), t * simplexFuseLast σ i := by
      rw [← Finset.mul_sum, hfused.2, mul_one]; exact ht
    have htc := (norm_hilbertTrace_rawHeatChainS_le hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (by norm_num : (0 : ℝ) < 2) hs Z
      (fun i ↦ mul_nonneg ht.le (hfused.1 i)) hsum_pos).1
    have hupd : Function.update (fun i : Fin (m + 1) ↦ t * σ i.castSucc) (Fin.last m)
        (t * σ (Fin.last m).castSucc + t * σ (Fin.last (m + 1))) =
        fun i : Fin (m + 1) ↦ t * simplexFuseLast σ i := by
      funext i
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · simp [mul_add]
      · simp
    rw [rawHeatChainS_succ, Fin.snoc_last,
      show (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z γ i.castSucc) = Z from
        funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ H →L[ℂ] H) _ _ i,
      ← hγH (mul_nonneg ht.le (hσ'.1 (Fin.last (m + 1)))), ← mul_assoc,
      rawHeatChainS_mul_heatS_last hD hcomp hV s Z _
        (mul_nonneg ht.le (hσ'.1 _)) (mul_nonneg ht.le (hσ'.1 _)), hupd,
      ← hilbertTrace_mul_comm γ htc, rawHeatChainS_mul_left_eq_update_zero]
  rw [simplexIntegral_congr zero_le_one hcongr, simplexIntegral_fuse_last zero_le_one hcont_Y]
  set Zrot : Fin (m + 1) → (H →L[ℂ] H) :=
    fun i ↦ Function.update Z j₀ (γ * Z j₀) ((finRotate (m + 1) ^ j₀.val : Equiv.Perm _) i)
  have hcont_rot : ContinuousOn (fun τ : Fin (m + 1) → ℝ ↦
      (τ (Fin.rev j₀) : ℂ) * hilbertTrace (rawHeatChainS hD hcomp hV s Zrot (fun i ↦ t * τ i)))
      (simplexSet m 1) := by
    have hc1 : ContinuousOn (fun τ : Fin (m + 1) → ℝ ↦ (τ (Fin.rev j₀) : ℂ)) (simplexSet m 1) :=
      (Complex.continuous_ofReal.comp (continuous_apply (Fin.rev j₀))).continuousOn
    have hc2 : ContinuousOn (fun τ : Fin (m + 1) → ℝ ↦
        hilbertTrace (rawHeatChainS hD hcomp hV s Zrot (fun i ↦ t * τ i))) (simplexSet m 1) := by
      simpa only [Pi.zero_apply, add_zero] using
        continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht Zrot
          (δ := 0) (fun _ ↦ le_rfl)
    exact hc1.mul hc2
  rw [← simplexIntegral_comp_finRotate_pow zero_le_one j₀.val hcont_rot,
    ← simplexIntegral_const_mul]
  refine simplexIntegral_congr zero_le_one fun τ hτ ↦ ?_
  have hτ' := mem_simplexSet.mp hτ
  have hrev : (finRotate (m + 1) ^ j₀.val : Equiv.Perm _) (Fin.rev j₀) = Fin.last m := by
    ext
    rw [val_finRotate_pow (Nat.succ_pos m) j₀.val (Fin.rev j₀), Fin.val_rev, Fin.val_last]
    have h1 : m.succ - (j₀.val + 1) + j₀.val = m := by omega
    rw [h1, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
  have hmove := rawHeatChainS_move_grading_from_zero hD hcomp hV s hγH Z
    (fun i ↦ mul_nonneg ht.le (hτ'.1 i)) j₀ hanti
  have hsum_pos : 0 < ∑ i : Fin (m + 1), t * τ i := by
    rw [← Finset.mul_sum, hτ'.2, mul_one]; exact ht
  obtain ⟨hfin', hsumm'⟩ := perturbEig_summable hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV s
  have hrot_tr := rawHeatChain_hilbertTrace_finRotate_pow
    (perturbBasis hD hcomp hV s) (perturbEig hD hcomp hV s) hfin' (by linarith : 0 ≤ s₀ + 2)
    hsumm' (Function.update Z j₀ (γ * Z j₀)) (fun i ↦ mul_nonneg ht.le (hτ'.1 i)) hsum_pos j₀.val
  change (τ (Fin.last m) : ℂ) * hilbertTrace (rawHeatChainS hD hcomp hV s Y (fun i ↦ t * τ i)) =
    ((-1 : ℂ) ^ j₀.val) * ((τ ((finRotate (m + 1) ^ j₀.val : Equiv.Perm _) (Fin.rev j₀)) : ℂ) *
      hilbertTrace (rawHeatChainS hD hcomp hV s Zrot
        (fun i ↦ t * τ ((finRotate (m + 1) ^ j₀.val : Equiv.Perm _) i))))
  rw [hrev, show Y = Function.update Z 0 (γ * Z 0) from rfl, hmove, hilbertTrace_smul,
    rawHeatChainS_def, rawHeatChainS_def, hrot_tr]
  ring

lemma shiftDiracBracket_update_smul {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (δ : Fin (m + 1) → ℝ) (i j : Fin (m + 1))
    (c : ℂ) (B : H →L[ℂ] H) :
    shiftDiracBracket hD hcomp hV s t (Function.update X i (c • B)) δ j =
      c * shiftDiracBracket hD hcomp hV s t (Function.update X i B) δ j := by
  rw [shiftDiracBracket_def, shiftDiracBracket_def, ← simplexIntegral_const_mul]
  refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
  have hslot : ∀ {n : ℕ} (W : Fin (n + 1) → (H →L[ℂ] H)) (u : Fin (n + 1) → ℝ)
      (a b : Fin (n + 1)) (M : H →L[ℂ] H),
      rawHeatChainSlotS hD hcomp hV s (Function.update W a (c • B)) u b M =
        c • rawHeatChainSlotS hD hcomp hV s (Function.update W a B) u b M := by
    intro n
    induction n with
    | zero =>
        intro W u a b M
        have ha : a = 0 := Fin.eq_zero a
        subst ha
        rw [rawHeatChainSlotS_zero, rawHeatChainSlotS_zero, Function.update_self,
          Function.update_self, smul_mul_assoc]
    | succ n ih =>
        intro W u a b M
        refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · rw [rawHeatChainSlotS_last, rawHeatChainSlotS_last]
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · have hpref : ∀ C : H →L[ℂ] H,
                (fun r : Fin (n + 1) ↦ Function.update W (Fin.last (n + 1)) C r.castSucc) =
                fun r ↦ W r.castSucc :=
              fun C ↦ funext fun r ↦ Function.update_of_ne (Fin.castSucc_ne_last r) _ _
            simp only [hpref, Function.update_self, smul_mul_assoc, mul_smul_comm]
          · have hlast : ∀ C : H →L[ℂ] H,
                Function.update W a'.castSucc C (Fin.last (n + 1)) = W (Fin.last (n + 1)) :=
              fun C ↦ Function.update_of_ne (Fin.castSucc_ne_last a').symm _ _
            have hpref : ∀ C : H →L[ℂ] H,
                (fun r : Fin (n + 1) ↦ Function.update W a'.castSucc C r.castSucc) =
                Function.update (fun r : Fin (n + 1) ↦ W r.castSucc) a' C := fun C ↦ funext fun r ↦
              by by_cases hr : r = a' <;> simp [hr, Fin.castSucc_inj.ne]
            simp only [hlast, hpref, rawHeatChainS_def, rawHeatChain_update_smul, smul_mul_assoc]
        · rw [rawHeatChainSlotS_castSucc, rawHeatChainSlotS_castSucc]
          refine Fin.lastCases ?_ (fun a' ↦ ?_) a
          · have hpref : ∀ C : H →L[ℂ] H,
                (fun r : Fin (n + 1) ↦ Function.update W (Fin.last (n + 1)) C r.castSucc) =
                fun r ↦ W r.castSucc :=
              fun C ↦ funext fun r ↦ Function.update_of_ne (Fin.castSucc_ne_last r) _ _
            simp only [hpref, Function.update_self, smul_mul_assoc, mul_smul_comm]
          · have hlast : ∀ C : H →L[ℂ] H,
                Function.update W a'.castSucc C (Fin.last (n + 1)) = W (Fin.last (n + 1)) :=
              fun C ↦ Function.update_of_ne (Fin.castSucc_ne_last a').symm _ _
            have hpref : ∀ C : H →L[ℂ] H,
                (fun r : Fin (n + 1) ↦ Function.update W a'.castSucc C r.castSucc) =
                Function.update (fun r : Fin (n + 1) ↦ W r.castSucc) a' C := fun C ↦ funext fun r ↦
              by by_cases hr : r = a' <;> simp [hr, Fin.castSucc_inj.ne]
            rw [hlast, hlast, hpref, hpref, ih, smul_mul_assoc]
  rw [hslot X _ i j, hilbertTrace_smul]

end GradingTransportAndFusion

section JloTuplesAndDegreeZero

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Odd-length (`2 * q + 2`) JLO tuple `(γ V, K, ..., K)` along the decoupling path. -/
def oddJloTuple (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) : Fin (2 * q + 2) → (H →L[ℂ] H) :=
  Fin.cons (E.grading * decouplingPerturb E P hP)
    (fun _ : Fin (2 * q + 1) ↦ E.dirac.commutatorCLM E.dense_domain hP)

@[simp]
lemma oddJloTuple_zero (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) :
    oddJloTuple E hP q 0 = E.grading * decouplingPerturb E P hP := by
  rw [oddJloTuple]; rfl

@[simp]
lemma oddJloTuple_succ (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) (i : Fin (2 * q + 1)) :
    oddJloTuple E hP q i.succ = E.dirac.commutatorCLM E.dense_domain hP := by
  rw [oddJloTuple]; rfl

/-- Even-length (`2 * q + 1`) JLO tuple `(γ (P - 1/2), K, ..., K)`. -/
def evenJloTuple (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) : Fin (2 * q + 1) → (H →L[ℂ] H) :=
  Fin.cons (E.grading * (P - (2⁻¹ : ℂ) • 1))
    (fun _ : Fin (2 * q) ↦ E.dirac.commutatorCLM E.dense_domain hP)

@[simp]
lemma evenJloTuple_zero (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) :
    evenJloTuple E hP q 0 = E.grading * (P - (2⁻¹ : ℂ) • 1) := by
  rw [evenJloTuple]; rfl

@[simp]
lemma evenJloTuple_succ (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) (i : Fin (2 * q)) :
    evenJloTuple E hP q i.succ = E.dirac.commutatorCLM E.dense_domain hP := by
  rw [evenJloTuple]; rfl

lemma evenJloTuple_eq_cons (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) :
    evenJloTuple E hP q =
      Fin.cons (E.grading * (P - (2⁻¹ : ℂ) • 1))
        (fun _ : Fin (2 * q) ↦ E.dirac.commutatorCLM E.dense_domain hP) := by
  rw [evenJloTuple]

/-- Weighted `s ∈ [0, 1]` transgression integral `∫_0^1 (1 - s)^(2q + 1) ⟨γ V, K, ..., K⟩_s ds`. -/
def oddJloInt (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (q : ℕ) (t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (2 * q + 1) *
    shiftBracket E.isSelfAdjoint_dirac hcomp
      (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s t (oddJloTuple E hP q) 0

lemma oddJloInt_def (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (q : ℕ) (t : ℝ) :
    oddJloInt E hP_sa hP_idemp hP hcomp q t =
      ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) ^ (2 * q + 1) *
        shiftBracket E.isSelfAdjoint_dirac hcomp
          (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s t (oddJloTuple E hP q) 0 := by
  rw [oddJloInt]

lemma shiftBracket_grading_K_V_eq_odd {κ : Type*} (E : EvenSpectralTriple A H)
    {P : H →L[ℂ] H} (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P)
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t) (q : ℕ) (j : Fin (2 * q + 1)) :
    let V := decouplingPerturb E P hP
    let K := E.dirac.commutatorCLM E.dense_domain hP
    let U := Fin.insertNth j.succ V (evenJloTuple E hP q)
    shiftBracket E.isSelfAdjoint_dirac hcomp
        (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s t
        (Function.update U 0 (E.grading * K)) 0 =
      ((-1 : ℂ) ^ (j.val + 1)) *
        shiftBracket E.isSelfAdjoint_dirac hcomp
          (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP) s t (oddJloTuple E hP q) 0 := by
  intro V K U
  set hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
  set Z : Fin (2 * q + 2) → (H →L[ℂ] H) := Function.update (fun _ ↦ K) j.succ V
  have hU_eq : Function.update U 0 (E.grading * K) = Function.update Z 0 (E.grading * Z 0) := by
    funext i
    by_cases hi0 : i = 0
    · subst hi0
      rw [Function.update_self, Function.update_self,
        show Z 0 = K from Function.update_of_ne (Fin.succ_ne_zero j).symm _ _]
    · rw [Function.update_of_ne hi0, Function.update_of_ne hi0]
      by_cases hij : i = j.succ
      · subst hij; simp [U, Z]
      · simp only [Z, Function.update_of_ne hij]
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        simp only [U, Fin.insertNth_apply_succAbove]
        cases r using Fin.cases with
        | zero =>
            have : j.succ.succAbove 0 = 0 := Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
            exact absurd this hi0
        | succ r' => simp [K]
  have hanti : ∀ i : Fin (2 * q + 2), i.val < j.succ.val →
      E.grading * Z i = -(Z i * E.grading) := by
    intro i hi
    have hne : i ≠ j.succ := fun h ↦ by rw [h] at hi; exact lt_irrefl _ hi
    simp only [Z, Function.update_of_ne hne]
    exact grading_mul_commutatorCLM E hγP hP
  have hmove : shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
        (Function.update Z 0 (E.grading * Z 0)) 0 =
      ((-1 : ℂ) ^ j.succ.val) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
        (Function.update Z j.succ (E.grading * Z j.succ)) 0 := by
    rw [shiftBracket_def, shiftBracket_def, ← simplexIntegral_const_mul]
    refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    simp only [Pi.zero_apply, add_zero]
    rw [rawHeatChainS_move_grading_from_zero E.isSelfAdjoint_dirac hcomp hV s
      (fun hu ↦ heatS_commute_grading E hP_sa hP_idemp hγP hP hcomp s hu) Z
      (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) j.succ hanti, hilbertTrace_smul]
  rw [hU_eq, hmove]
  congr 1
  rw [← shiftBracket_comp_finRotate_pow E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
    hV hs ht (Function.update Z j.succ (E.grading * Z j.succ)) (δ := 0) (fun _ ↦ le_rfl) j.succ.val]
  congr 1
  funext i
  by_cases hi : i = 0
  · subst hi
    have hrot0 : (finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) 0 = j.succ := by
      ext
      rw [val_finRotate_pow (Nat.succ_pos _) j.succ.val 0, Fin.val_zero, zero_add,
        Nat.mod_eq_of_lt j.succ.isLt]
    change Function.update Z j.succ (E.grading * Z j.succ)
        ((finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) 0) = oddJloTuple E hP q 0
    rw [hrot0, Function.update_self, oddJloTuple_zero]
    simp [Z, V]
  · have hne : (finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) i ≠ j.succ := by
      intro h
      have h0 : (finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) 0 = j.succ := by
        ext
        rw [val_finRotate_pow (Nat.succ_pos _) j.succ.val 0, Fin.val_zero, zero_add,
          Nat.mod_eq_of_lt j.succ.isLt]
      exact hi ((finRotate (2 * q + 2) ^ j.succ.val).injective (h.trans h0.symm))
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hi
    change Function.update Z j.succ (E.grading * Z j.succ)
        ((finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) r.succ) = oddJloTuple E hP q r.succ
    rw [Function.update_of_ne hne, oddJloTuple_succ]
    change Function.update (fun _ ↦ K) j.succ V
        ((finRotate (2 * q + 2) ^ j.succ.val : Equiv.Perm _) r.succ) = K
    rw [Function.update_of_ne hne]

/-- **Degree-`0` transgression identity**: `rawJloBracket ![γ P] t = index + t * oddJloInt 0 t`. -/
theorem rawJloBracket_zero_eq_index_add {κ : Type*} (E : EvenSpectralTriple A H)
    {P : H →L[ℂ] H} (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P)
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P)
    (hcomp : E.dirac.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {t : ℝ} (ht : 0 < t) :
    rawJloBracket b₀ lam₀ (fun _ : Fin 1 ↦ E.grading * P) t =
      ((projChiralDirac E P hP_idemp hγP).index : ℂ) +
        (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp 0 t := by
  set V := decouplingPerturb E P hP
  set K := E.dirac.commutatorCLM E.dense_domain hP
  set hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
  set X : Fin 1 → (H →L[ℂ] H) := fun _ ↦ E.grading * P
  have hftc := shiftBracket_two_eps_ftc_split E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀
    hsumm hV ht X (w := fun _ ↦ (1 : ℂ)) (w' := fun _ ↦ (0 : ℂ))
    (fun _ _ ↦ hasDerivAt_const _ _) continuousOn_const
  have h0_eq : shiftBracket E.isSelfAdjoint_dirac hcomp hV 0 t X 0 =
      rawJloBracket b₀ lam₀ X t := by
    rw [shiftBracket_zero_eq_rawJloBracket, rawJloBracket_def, rawJloBracket_def]
    refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    rw [rawHeatChain_zero, rawHeatChain_zero]
    have hht : heatOp (perturbBasis E.isSelfAdjoint_dirac hcomp hV 0)
        (perturbEig E.isSelfAdjoint_dirac hcomp hV 0) (t * σ 0) = heatOp b₀ lam₀ (t * σ 0) :=
      heatOp_eq_of_same_dirac E.isSelfAdjoint_dirac _ _
        (by simpa [perturbDirac_zero] using perturbEig_spec E.isSelfAdjoint_dirac hcomp hV 0)
        b₀ lam₀ heig₀ (mul_nonneg ht.le (hσ'.1 0))
    rw [hht]
  have h1_eq : shiftBracket E.isSelfAdjoint_dirac hcomp hV 1 t X 0 =
      ((projChiralDirac E P hP_idemp hγP).index : ℂ) := by
    rw [shiftBracket_zero_eq_rawJloBracket, rawJloBracket_def, simplexIntegral_zero_dim]
    simp only [rawHeatChain_zero, X, mul_one]
    obtain ⟨hfin1, hsumm1⟩ := perturbEig_summable E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀
      hfin hs₀ hsumm hV 1
    have heig1 : ∀ k, ∃ hk : perturbBasis E.isSelfAdjoint_dirac hcomp hV 1 k ∈
          (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac.domain,
        (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac ⟨_, hk⟩ =
          (perturbEig E.isSelfAdjoint_dirac hcomp hV 1 k : ℂ) •
            perturbBasis E.isSelfAdjoint_dirac hcomp hV 1 k := by
      intro k
      obtain ⟨hk, heq⟩ := perturbEig_spec E.isSelfAdjoint_dirac hcomp hV 1 k
      have hkD : perturbBasis E.isSelfAdjoint_dirac hcomp hV 1 k ∈ E.dirac.domain := hk
      have happ := perturbDirac_apply E.dirac V 1 ⟨_, hkD⟩
      rw [one_smul] at happ
      refine ⟨hkD, ?_⟩
      change V (perturbBasis E.isSelfAdjoint_dirac hcomp hV 1 k) + E.dirac ⟨_, hkD⟩ = _
      exact happ.symm.trans heq
    exact (fredholm_and_mckeanSinger_decoupled E hP_sa hP_idemp hγP hP _ _ heig1 hfin1
      (by linarith : 0 ≤ s₀ + 2) hsumm1).2.2 ht
  have hlim1 : Tendsto (fun ε ↦ shiftBracket E.isSelfAdjoint_dirac hcomp hV 1 t X (fun _ ↦ 2 * ε))
      (𝓝[>] 0) (𝓝 ((projChiralDirac E P hP_idemp hγP).index : ℂ)) := by
    rw [← h1_eq]
    exact tendsto_shiftBracket_linear_nhdsGT_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
      hs₀ hsumm hV (by norm_num) ht X (c := fun _ ↦ 2) (fun _ ↦ by norm_num)
  have hlim0 : Tendsto (fun ε ↦ shiftBracket E.isSelfAdjoint_dirac hcomp hV 0 t X (fun _ ↦ 2 * ε))
      (𝓝[>] 0) (𝓝 (rawJloBracket b₀ lam₀ X t)) := by
    rw [← h0_eq]
    exact tendsto_shiftBracket_linear_nhdsGT_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
      hs₀ hsumm hV (by norm_num) ht X (c := fun _ ↦ 2) (fun _ ↦ by norm_num)
  set U0 : Fin 2 → (H →L[ℂ] H) := Fin.insertNth (0 : Fin 1).succ V X
  have hU0_0 : U0 0 = E.grading * P := rfl
  have hlim_int : Tendsto (fun ε : ℝ ↦
      ∫ s in (0 : ℝ)..1, (1 : ℂ) *
        (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
            (0 : Fin 1).castSucc +
          shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
            (0 : Fin 1).succ))
      (𝓝[>] 0) (𝓝 (oddJloInt E hP_sa hP_idemp hP hcomp 0 t)) := by
    have hgrad : ∀ ε > 0, ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 : ℂ) * (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
            (0 : Fin 1).castSucc +
          shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
            (0 : Fin 1).succ) =
        (-((1 - s : ℝ) : ℂ)) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Function.update U0 0 (E.grading * K)) (fun i ↦ splitCoeff 0 0 i * ε) := by
      intro ε hε s _
      rw [one_mul, add_comm]
      have hanti : ∀ y : (perturbDirac E.dirac V s).domain,
          ∃ hUy : U0 0 y ∈ (perturbDirac E.dirac V s).domain,
            perturbDirac E.dirac V s ⟨U0 0 y, hUy⟩ + U0 0 (perturbDirac E.dirac V s y) =
              ((-((1 - s : ℝ) : ℂ)) • (E.grading * K)) y := fun y ↦ by
        rw [hU0_0]
        simpa only [mul_smul_comm, smul_neg, neg_smul] using
          perturbDirac_anticomm_grading_mul E hγP hP s
            (perturbDirac_comm_proj E hP_idemp hP s) y
      have h0c : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
      have h0s : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0s, h0c, shiftDiracBracket_grading_zero E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin
        hs₀ hsumm hV ht.le U0 hanti (splitShift_pos 0 0 hε),
        shiftBracket_update_smul]
      congr 2; funext i; exact splitShift_apply 0 0 ε i
    have hlin := tendsto_intervalIntegral_shiftBracket_linear E.isSelfAdjoint_dirac hcomp b₀ lam₀
      heig₀ hfin hs₀ hsumm hV ht (Function.update U0 0 (E.grading * K))
      (splitCoeff_pos 0 0)
      (w := fun s ↦ -((1 - s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.continuousOn
    have hlim_eq : (∫ s in (0 : ℝ)..1, (-((1 - s : ℝ) : ℂ)) *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Function.update U0 0 (E.grading * K)) 0) = oddJloInt E hP_sa hP_idemp hP hcomp 0 t := by
      rw [oddJloInt_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hupd : Function.update U0 0 (E.grading * K) =
          Function.update (Fin.insertNth (0 : Fin 1).succ V (evenJloTuple E hP 0)) 0
            (E.grading * K) := by
        funext i; fin_cases i <;> rfl
      rw [hupd, shiftBracket_grading_K_V_eq_odd E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin
        hs₀ hsumm hs2 ht 0 0]
      simp only [Fin.val_zero, zero_add, pow_one, mul_zero, mul_neg, neg_mul, neg_neg, one_mul]
    rw [hlim_eq] at hlin
    refine hlin.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact (hgrad ε hε s hs).symm
  have hlim_lhs : Tendsto (fun ε : ℝ ↦
      ((1 : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV 1 t X (fun _ ↦ 2 * ε) -
        (1 : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV 0 t X (fun _ ↦ 2 * ε)) -
      ((∫ s in (0 : ℝ)..1, (0 : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X
          (fun _ ↦ 2 * ε)) -
        (t : ℂ) * ∑ j : Fin 1,
          ∫ s in (0 : ℝ)..1, (1 : ℂ) *
            (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (Fin.insertNth j.succ V X)
                (splitShift 0 j ε) j.castSucc +
              shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (Fin.insertNth j.succ V X)
                (splitShift 0 j ε) j.succ)))
      (𝓝[>] 0)
      (𝓝 (((1 : ℂ) * ((projChiralDirac E P hP_idemp hγP).index : ℂ) -
            (1 : ℂ) * rawJloBracket b₀ lam₀ X t) -
          (0 - (t : ℂ) * oddJloInt E hP_sa hP_idemp hP hcomp 0 t))) := by
    have h0i : Tendsto (fun ε : ℝ ↦ ∫ s in (0 : ℝ)..1, (0 : ℂ) *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t X (fun _ ↦ 2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      simp only [zero_mul, intervalIntegral.integral_zero]; exact tendsto_const_nhds
    have hsum1 : ∀ ε : ℝ, (∑ j : Fin 1,
        ∫ s in (0 : ℝ)..1, (1 : ℂ) *
          (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (Fin.insertNth j.succ V X)
              (splitShift 0 j ε) j.castSucc +
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t (Fin.insertNth j.succ V X)
              (splitShift 0 j ε) j.succ)) =
        ∫ s in (0 : ℝ)..1, (1 : ℂ) *
          (shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
              (0 : Fin 1).castSucc +
            shiftDiracBracket E.isSelfAdjoint_dirac hcomp hV s t U0 (splitShift 0 0 ε)
              (0 : Fin 1).succ) := fun ε ↦ Fin.sum_univ_one _
    simp_rw [hsum1]
    exact ((tendsto_const_nhds.mul hlim1).sub (tendsto_const_nhds.mul hlim0)).sub
      (h0i.sub (tendsto_const_nhds.mul hlim_int))
  have heq := tendsto_nhds_unique hlim_lhs hftc
  linear_combination -heq

/-- Alternating cyclic identity on `Fin (2 * q + 2)`:
`a j.castSucc + a j.succ = (-1)^j (a last + a 0) - ∑_{k ≠ j} (-1)^(j+k) (a k.castSucc + a k.succ)`.
-/
lemma fin_alt_sum_pair_eq {q : ℕ} (a : Fin (2 * q + 2) → ℂ) (j : Fin (2 * q + 1)) :
    a j.castSucc + a j.succ =
      ((-1 : ℂ) ^ j.val) * (a (Fin.last (2 * q + 1)) + a 0) -
        ∑ k ∈ Finset.univ.erase j,
          ((-1 : ℂ) ^ (j.val + k.val)) * (a k.castSucc + a k.succ) := by
  have htot : ∑ k : Fin (2 * q + 1), ((-1 : ℂ) ^ k.val) * (a k.castSucc + a k.succ) =
      a (Fin.last (2 * q + 1)) + a 0 := by
    have hsplit : ∀ n : ℕ, ∀ f : Fin (n + 2) → ℂ,
        ∑ k : Fin (n + 1), ((-1 : ℂ) ^ k.val) * (f k.castSucc + f k.succ) =
          f 0 + ((-1 : ℂ) ^ n) * f (Fin.last (n + 1)) := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          have hcs : ∀ i : Fin (n + 1), i.castSucc.succ = i.succ.castSucc := fun _ ↦ rfl
          simp only [Fin.val_castSucc, hcs]
          rw [ih (fun i ↦ f i.castSucc)]
          simp only [Fin.val_last, Fin.castSucc_zero, Fin.succ_last]
          rw [pow_succ, mul_neg_one]
          ring
    rw [hsplit (2 * q) a, pow_mul, neg_one_sq, one_pow, one_mul, add_comm]
  have hsep : ((-1 : ℂ) ^ j.val) * (a j.castSucc + a j.succ) +
      ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ k.val) * (a k.castSucc + a k.succ) =
      a (Fin.last (2 * q + 1)) + a 0 := by
    rw [Finset.add_sum_erase Finset.univ
      (fun k : Fin (2 * q + 1) ↦ ((-1 : ℂ) ^ k.val) * (a k.castSucc + a k.succ))
      (Finset.mem_univ j), htot]
  have hmul := congrArg (fun z : ℂ ↦ ((-1 : ℂ) ^ j.val) * z) hsep
  have hsq : ((-1 : ℂ) ^ j.val) * ((-1 : ℂ) ^ j.val) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hmul' : (a j.castSucc + a j.succ) +
      ∑ k ∈ Finset.univ.erase j, ((-1 : ℂ) ^ (j.val + k.val)) * (a k.castSucc + a k.succ) =
      ((-1 : ℂ) ^ j.val) * (a (Fin.last (2 * q + 1)) + a 0) := by
    rw [mul_add, ← mul_assoc, hsq, one_mul, Finset.mul_sum] at hmul
    rw [← hmul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← pow_add]
  exact eq_sub_of_add_eq hmul'

/-- Location of `V` inside `Fin.removeNth k.succ (Fin.insertNth j.succ V X)` for `j ≠ k`. -/
def vSlot {n : ℕ} (j k : Fin (n + 1)) : Fin (n + 1) :=
  if h : j.val < k.val then ⟨j.val + 1, by omega⟩ else j

@[simp]
lemma vSlot_val_of_lt {n : ℕ} {j k : Fin (n + 1)} (h : j.val < k.val) :
    (vSlot j k).val = j.val + 1 := by
  simp [vSlot, h]

@[simp]
lemma vSlot_of_not_lt {n : ℕ} {j k : Fin (n + 1)} (h : ¬ j.val < k.val) :
    vSlot j k = j := by
  simp [vSlot, h]

lemma removeNth_insertNth_eval {n : ℕ} {α : Type*} (x₀ K V : α)
    {j k : Fin (n + 1)} (hjk : j ≠ k) (i : Fin (n + 1)) :
    Fin.removeNth (α := fun _ ↦ α) k.succ
        (Fin.insertNth (α := fun _ ↦ α) j.succ V (Fin.cons x₀ (fun _ : Fin n ↦ K))) i =
      if i = 0 then x₀ else if i = vSlot j k then V else K := by
  set X : Fin (n + 1) → α := Fin.cons x₀ (fun _ : Fin n ↦ K)
  change Fin.insertNth (α := fun _ ↦ α) j.succ V X (k.succ.succAbove i) = _
  by_cases hi0 : i = 0
  · subst hi0
    have hs0 : k.succ.succAbove (0 : Fin (n + 1)) = 0 :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos k)
    have h0ne : (0 : Fin (n + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq h0ne
    have hr0 : r = 0 := by
      by_contra hrne
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hrne
      have hpos : 0 < (j.succ.succAbove r'.succ).val := by
        by_cases hlt : r'.succ.castSucc < j.succ
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp
        · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp
      rw [hr] at hpos; exact lt_irrefl 0 hpos
    subst hr0
    rw [hs0, ← hr, Fin.insertNth_apply_succAbove]
    simp [X]
  · simp only [hi0, ↓reduceIte]
    have hsv : k.succ.succAbove (vSlot j k) = j.succ := by
      ext
      dsimp only [vSlot]
      split_ifs with hlt
      · have hc : (⟨j.val + 1, by omega⟩ : Fin (n + 1)).castSucc < k.succ := by
          rw [Fin.lt_def]; simp; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hc]; simp
      · have hle : k.succ ≤ j.castSucc := by
          have : k.val < j.val :=
            lt_of_le_of_ne (not_lt.mp hlt) (fun heq ↦ hjk (Fin.ext heq.symm))
          rw [Fin.le_def]; simp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hle]
    by_cases hiv : i = vSlot j k
    · subst hiv; rw [hsv, Fin.insertNth_apply_same]; simp only [↓reduceIte]
    · simp only [hiv, ↓reduceIte]
      have hne : k.succ.succAbove i ≠ j.succ :=
        fun h ↦ hiv (k.succ.succAbove_right_injective (h.trans hsv.symm))
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
      rw [← hr, Fin.insertNth_apply_succAbove]
      have hrne : r ≠ 0 := by
        intro hr0; subst hr0
        have h1 : j.succ.succAbove (0 : Fin (n + 1)) = 0 :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        rw [h1] at hr
        have hpos : 0 < (k.succ.succAbove i).val := by
          have hipos : 0 < i.val := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
          by_cases hlt : i.castSucc < k.succ
          · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simpa using hipos
          · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hlt)]; simp
        rw [← hr] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hrne
      simp [X]

end JloTuplesAndDegreeZero

end ConnesMoscovici
end TauCeti
end
