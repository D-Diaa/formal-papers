/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.GradingFusion

/-!
# Boundary Cancellation Sums for JLO Transgression

Establishes the lookup, continuity, and combinatorial cancellation lemmas needed for the
higher-degree JLO transgression recursion along the decoupling path `D_s = D + s V`:

1. **Tuple lookup & continuity (`removeNth_insertNth_evenJloTuple`, `insertNth_K_removeNth_eq`,
   `continuousOn_shiftBracket_mul_right`, `continuousOn_shiftBracket_mul_left`)**.
2. **Right- and left-boundary cancellation sums (`sum_right_boundary_eq`, `sum_left_boundary_eq`)**:
   explicit evaluation of the alternating double sums of right- and left-`R`-multiplied brackets,
   matching off-diagonal `K`-terms in pairs and fusing slot-`0` grading terms into `oddJloTuple`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section TupleAndContinuityHelpers

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma removeNth_insertNth_evenJloTuple (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) {j k : Fin (2 * q + 1)} (hjk : j ≠ k)
    (i : Fin (2 * q + 1)) :
    Fin.removeNth (α := fun _ ↦ H →L[ℂ] H) k.succ
        (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ (decouplingPerturb E P hP)
          (evenJloTuple E hP q)) i =
      if i = 0 then E.grading * (P - (2⁻¹ : ℂ) • 1)
      else if i = vSlot j k then decouplingPerturb E P hP
      else E.dirac.commutatorCLM E.dense_domain hP := by
  rw [evenJloTuple_eq_cons]
  exact removeNth_insertNth_eval (E.grading * (P - (2⁻¹ : ℂ) • 1))
    (E.dirac.commutatorCLM E.dense_domain hP) (decouplingPerturb E P hP) hjk i

lemma insertNth_K_removeNth_eq (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP : E.dirac.IsOperatorLipschitz P) (q : ℕ) {j k : Fin (2 * q + 1)} (hjk : j ≠ k) :
    Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) k.succ (E.dirac.commutatorCLM E.dense_domain hP)
        (Fin.removeNth (α := fun _ ↦ H →L[ℂ] H) k.succ
          (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ (decouplingPerturb E P hP)
            (evenJloTuple E hP q))) =
      Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ (decouplingPerturb E P hP)
        (evenJloTuple E hP q) := by
  set U := Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ (decouplingPerturb E P hP)
    (evenJloTuple E hP q)
  funext i
  by_cases hik : i = k.succ
  · subst hik
    rw [Fin.insertNth_apply_same]
    have hne : k.succ ≠ j.succ := fun h ↦ hjk (Fin.succ_injective _ h).symm
    obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hne
    rw [← hr]
    change E.dirac.commutatorCLM E.dense_domain hP =
      Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ (decouplingPerturb E P hP)
        (evenJloTuple E hP q) (j.succ.succAbove r)
    rw [Fin.insertNth_apply_succAbove]
    have hr0 : r ≠ 0 := by
      intro h0; subst h0
      have hs0 : j.succ.succAbove (0 : Fin (2 * q + 1)) = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
      rw [hs0] at hr
      exact Fin.succ_ne_zero k hr.symm
    obtain ⟨r', rfl⟩ := Fin.exists_succ_eq.mpr hr0
    rw [evenJloTuple_succ]
  · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hik
    rw [Fin.insertNth_apply_succAbove]
    rfl

lemma continuousOn_shiftBracket_mul_right {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {d : Fin (m + 1) → ℝ} (hd : ∀ i, 0 < d i) {dL : ℝ} (hdL : 0 < dL) :
    ContinuousOn (fun s : ℝ ↦ shiftBracket hD hcomp hV s t
        (Function.update X j (X j * heatS hD hcomp hV s dL * A)) d)
      (Set.Icc 0 1) := by
  set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.val + 1)
  have hρ_last : ρ (Fin.last m) = j := by
    ext
    have hval := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) (Fin.last m)
    change (ρ (Fin.last m)).val = j.val
    rw [hval, Fin.val_last, show m + (j.val + 1) = j.val + (m + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
  set d' : Fin (m + 1) → ℝ := fun i ↦ d (ρ i)
  let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
  let uMap : ℝ × (Fin (m + 1) → ℝ) → ℝ × (Fin (m + 2) → ℝ) := fun p ↦
    (p.1, Fin.snoc (Fin.snoc (fun i : Fin m ↦ t * p.2 i.castSucc + d' i.castSucc) dL)
      (t * p.2 (Fin.last m) + d' (Fin.last m)))
  have hmap : Continuous uMap := by
    refine continuous_fst.prodMk (continuous_pi fun i ↦ ?_)
    refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun i'' ↦ ?_) i') i
    · simp only [Fin.snoc_last]
      exact (continuous_const.mul ((continuous_apply (Fin.last m)).comp continuous_snd)).add
        continuous_const
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]
      exact (continuous_const.mul ((continuous_apply i''.castSucc).comp continuous_snd)).add
        continuous_const
  have hhc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      hilbertTrace (rawHeatChainS hD hcomp hV p.1 (Fin.snoc Y A) (uMap p).2)) S :=
    (continuousOn_hilbertTrace_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (Fin.snoc Y A)).comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ by
        refine ⟨trivial, fun i ↦ ?_⟩
        have hσ := (mem_simplexSet.mp hp.2).1
        refine Fin.lastCases ?_ (fun i' ↦ Fin.lastCases ?_ (fun i'' ↦ ?_) i') i
        · simp only [uMap, Fin.snoc_last]
          linarith [mul_nonneg ht.le (hσ (Fin.last m)), hd (ρ (Fin.last m))]
        · simp only [uMap, Fin.snoc_castSucc, Fin.snoc_last]; exact hdL
        · simp only [uMap, Fin.snoc_castSucc]
          linarith [mul_nonneg ht.le (hσ i''.castSucc), hd (ρ i''.castSucc)]
  refine (continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
    (F := fun s σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s (Fin.snoc Y A) (uMap (s, σ)).2))
    zero_le_one hhc).congr fun s hs ↦ ?_
  have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht _
    (fun i ↦ (hd i).le) (j.val + 1)]
  have hupd : (fun i ↦ Function.update X j
      (X j * heatS hD hcomp hV s dL * A) (ρ i)) =
      Function.update Y (Fin.last m) (Y (Fin.last m) * heatS hD hcomp hV s dL * A) := by
    funext i
    by_cases hi : i = Fin.last m
    · subst hi; simp [Y, hρ_last]
    · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_last.symm))
      simp [Y, hi, hne]
  rw [hupd, shiftBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
  rw [rawHeatChainS_update_last_mul_heatS]

lemma continuousOn_shiftBracket_mul_left {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {t : ℝ} (ht : 0 < t)
    {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) (A : H →L[ℂ] H)
    {d : Fin (m + 1) → ℝ} (hd : ∀ i, 0 < d i) {dR : ℝ} (hdR : 0 < dR) :
    ContinuousOn (fun s : ℝ ↦ shiftBracket hD hcomp hV s t
        (Function.update X j (A * heatS hD hcomp hV s dR * X j)) d)
      (Set.Icc 0 1) := by
  set ρ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ j.val
  have hρ_zero : ρ 0 = j := by
    ext
    have hval := val_finRotate_pow (Nat.succ_pos m) j.val (0 : Fin (m + 1))
    change (ρ 0).val = j.val
    rw [hval, Fin.val_zero, zero_add, Nat.mod_eq_of_lt j.isLt]
  set Y : Fin (m + 1) → (H →L[ℂ] H) := fun i ↦ X (ρ i)
  set d' : Fin (m + 1) → ℝ := fun i ↦ d (ρ i)
  let S : Set (ℝ × (Fin (m + 1) → ℝ)) := Set.Icc (0 : ℝ) 1 ×ˢ simplexSet m 1
  let uMap : ℝ × (Fin (m + 1) → ℝ) → ℝ × (Fin (m + 2) → ℝ) := fun p ↦
    (p.1, Fin.cons dR (fun i ↦ t * p.2 i + d' i))
  have hmap : Continuous uMap :=
    continuous_fst.prodMk (continuous_pi fun i ↦ Fin.cases continuous_const
      (fun k ↦ (continuous_const.mul ((continuous_apply k).comp continuous_snd)).add
        continuous_const) i)
  have hhc : ContinuousOn (fun p : ℝ × (Fin (m + 1) → ℝ) ↦
      hilbertTrace (rawHeatChainS hD hcomp hV p.1 (Fin.cons A Y) (uMap p).2)) S :=
    (continuousOn_hilbertTrace_rawHeatChainS hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
      (Fin.cons A Y)).comp (hmap.continuousOn (s := S)) fun p (hp : p ∈ S) ↦ by
        refine ⟨trivial, fun i ↦ ?_⟩
        have hσ := (mem_simplexSet.mp hp.2).1
        refine Fin.cases hdR (fun k ↦ ?_) i
        simp only [uMap, Fin.cons_succ]; linarith [mul_nonneg ht.le (hσ k), hd (ρ k)]
  refine (continuousOn_simplexIntegral_fixed (S := Set.Icc (0 : ℝ) 1)
    (F := fun s σ ↦ hilbertTrace (rawHeatChainS hD hcomp hV s (Fin.cons A Y) (uMap (s, σ)).2))
    zero_le_one hhc).congr fun s hs ↦ ?_
  have hs2 : |s| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs2 ht _
    (fun i ↦ (hd i).le) j.val]
  have hupd : (fun i ↦ Function.update X j
      (A * heatS hD hcomp hV s dR * X j) (ρ i)) =
      Function.update Y 0 (A * heatS hD hcomp hV s dR * Y 0) := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [Y, hρ_zero]
    · have hne : ρ i ≠ j := fun h ↦ hi (ρ.injective (h.trans hρ_zero.symm))
      simp [Y, hi, hne]
  rw [hupd, shiftBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
  rw [rawHeatChainS_update_zero_mul_heatS]

end TupleAndContinuityHelpers

section BoundarySums

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sum_grading_fuse_odd {κ : Type*} (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) (hcomp : E.dirac.HasCompactResolvent)
    (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t) {q : ℕ} (_hq : 1 ≤ q) :
    let V := decouplingPerturb E P hP
    let K := E.dirac.commutatorCLM E.dense_domain hP
    let hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
    ∑ r : Fin (2 * (q - 1) + 2),
        ((-1 : ℂ) ^ r.val) *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading (Function.update (fun _ ↦ K) r V)) 0 =
      shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP (q - 1)) 0 := by
  intro V K hV
  let n0 : ℕ := 2 * (q - 1) + 1
  have hterm : ∀ r : Fin (n0 + 1),
      ((-1 : ℂ) ^ r.val) *
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading (Function.update (fun _ ↦ K) r V)) 0 =
        simplexIntegral n0 (fun τ ↦ (τ (Fin.rev r) : ℂ) *
          hilbertTrace (rawHeatChainS E.isSelfAdjoint_dirac hcomp hV s
            (oddJloTuple E hP (q - 1)) (fun i ↦ t * τ i))) 1 := by
    intro r
    set Z : Fin (n0 + 1) → (H →L[ℂ] H) := Function.update (fun _ ↦ K) r V
    rw [shiftBracket_cons_grading_fuse E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
      hV hs ht (fun hu ↦ heatS_commute_grading E hP_sa hP_idemp hγP hP hcomp s hu) Z r
      (fun i hi ↦ by
        have hne : i ≠ r := fun h ↦ by rw [h] at hi; exact lt_irrefl _ hi
        simp only [Z, Function.update_of_ne hne]
        exact grading_mul_commutatorCLM E hγP hP)]
    have hsq : ((-1 : ℂ) ^ r.val) * ((-1 : ℂ) ^ r.val) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hrot_eq : (fun i : Fin (n0 + 1) ↦ Function.update Z r (E.grading * Z r)
          ((finRotate (n0 + 1) ^ r.val : Equiv.Perm _) i)) = oddJloTuple E hP (q - 1) := by
      have h0 : (finRotate (n0 + 1) ^ r.val : Equiv.Perm _) 0 = r := by
        ext
        rw [val_finRotate_pow (Nat.succ_pos _) r.val 0, Fin.val_zero, zero_add,
          Nat.mod_eq_of_lt r.isLt]
      funext i
      by_cases hi : i = 0
      · subst hi; simp [h0, Z, oddJloTuple_zero, V]
      · have hne : (finRotate (n0 + 1) ^ r.val : Equiv.Perm _) i ≠ r :=
          fun h ↦ hi ((finRotate (n0 + 1) ^ r.val).injective (h.trans h0.symm))
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [Z, hne, oddJloTuple_succ, K]
    rw [← mul_assoc, hsq, one_mul, hrot_eq]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  have hcont_r : ∀ r : Fin (n0 + 1), ContinuousOn (fun τ : Fin (n0 + 1) → ℝ ↦
      (τ (Fin.rev r) : ℂ) * hilbertTrace (rawHeatChainS E.isSelfAdjoint_dirac hcomp hV s
        (oddJloTuple E hP (q - 1)) (fun i ↦ t * τ i))) (simplexSet n0 1) := fun r ↦
    (Complex.continuous_ofReal.comp (continuous_apply (Fin.rev r))).continuousOn.mul
      (by
        have h := continuousOn_shiftBracket_integrand E.isSelfAdjoint_dirac hcomp b₀ lam₀ heig₀
          hfin hs₀ hsumm hV hs ht (oddJloTuple E hP (q - 1)) (δ := 0) (fun _ ↦ le_rfl)
        simp only [Pi.zero_apply, add_zero] at h
        exact h)
  trans simplexIntegral n0 (fun τ ↦ ∑ r : Fin (n0 + 1), (τ (Fin.rev r) : ℂ) *
      hilbertTrace (rawHeatChainS E.isSelfAdjoint_dirac hcomp hV s
        (oddJloTuple E hP (q - 1)) (fun i ↦ t * τ i))) 1
  · exact (simplexIntegral_finset_sum Finset.univ zero_le_one (fun r _ ↦ hcont_r r)).symm
  rw [shiftBracket_def]
  refine simplexIntegral_congr zero_le_one fun τ hτ ↦ ?_
  have hsum1 : (∑ r : Fin (n0 + 1), (τ (Fin.rev r) : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum,
      Fintype.sum_equiv Fin.revPerm (fun r ↦ τ r.rev) τ (fun _ ↦ rfl),
      (mem_simplexSet.mp hτ).2, Complex.ofReal_one]
  rw [← Finset.sum_mul, hsum1, one_mul]
  simp only [Pi.zero_apply, add_zero]

private lemma shiftBracket_congr_dim {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s t : ℝ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (X : Fin (m₂ + 1) → (H →L[ℂ] H)) :
    shiftBracket hD hcomp hV s t (fun i : Fin (m₁ + 1) ↦ X ⟨i.val, by omega⟩) 0 =
      shiftBracket hD hcomp hV s t X 0 := by
  subst h; rfl

lemma sum_right_boundary_eq {κ : Type*} (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) (hcomp : E.dirac.HasCompactResolvent)
    (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q) :
    let V := decouplingPerturb E P hP
    let R : H →L[ℂ] H := P - (2⁻¹ : ℂ) • 1
    let hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
    let Y : Fin (2 * q + 1) → Fin (2 * q + 1) → Fin (2 * q + 1) → (H →L[ℂ] H) :=
      fun j k ↦ Fin.removeNth (α := fun _ ↦ H →L[ℂ] H) k.succ
        (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ V (evenJloTuple E hP q))
    ∑ j : Fin (2 * q + 1), ∑ k ∈ Finset.univ.erase j,
        ((-1 : ℂ) ^ (j.val + k.val)) *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) k (Y j k k * R)) 0 =
      -(4⁻¹ : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (oddJloTuple E hP (q - 1)) 0 +
        (q : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
  intro V R hV Y
  set K := E.dirac.commutatorCLM E.dense_domain hP
  let m : ℕ := 2 * q
  let F : Fin (m + 1) × Fin (m + 1) → ℂ := fun p ↦
    ((-1 : ℂ) ^ (p.1.val + p.2.val)) *
      shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
        (Function.update (Y p.1 p.2) p.2 (Y p.1 p.2 p.2 * R)) 0
  have hprod_sum : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, F (j, k) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2), F p := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp [ne_comm]) fun _ _ ↦ rfl
  change ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, F (j, k) = _
  rw [hprod_sum]
  set S_all := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2)
  set S0 := S_all.filter (fun p ↦ p.2 = 0)
  set S_rest1 := S_all.filter (fun p ↦ p.2 ≠ 0)
  set SV := S_rest1.filter (fun p ↦ p.1.val + 1 = p.2.val)
  set SK := S_rest1.filter (fun p ↦ p.1.val + 1 ≠ p.2.val)
  have hpart1 : ∑ p ∈ S_all, F p = (∑ p ∈ S0, F p) + ∑ p ∈ S_rest1, F p := by
    simpa [S0, S_rest1] using (Finset.sum_filter_add_sum_filter_not S_all (fun p ↦ p.2 = 0) F).symm
  have hpart2 : ∑ p ∈ S_rest1, F p = (∑ p ∈ SV, F p) + ∑ p ∈ SK, F p := by
    simpa [SV, SK] using
      (Finset.sum_filter_add_sum_filter_not S_rest1 (fun p ↦ p.1.val + 1 = p.2.val) F).symm
  -- 1. Evaluate `S0` (`k = 0`, `j = r.succ`).
  have hS0 : ∑ p ∈ S0, F p = -(4⁻¹ : ℂ) *
      shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP (q - 1)) 0 := by
    set n0 : ℕ := 2 * (q - 1) + 1
    have hn0 : n0 + 1 = m := by dsimp [n0, m]; omega
    have hbij : ∑ p ∈ S0, F p = ∑ r : Fin (n0 + 1), F (⟨r.val + 1, by omega⟩, 0) := by
      refine Finset.sum_bij (fun p hp ↦ ⟨p.1.val - 1, by
          have hp' := Finset.mem_filter.mp hp
          have hne : p.1 ≠ 0 := hp'.2 ▸ (Finset.mem_filter.mp hp'.1).2
          have hpos : 0 < p.1.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
          omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        have hp1' := Finset.mem_filter.mp hp1; have hp2' := Finset.mem_filter.mp hp2
        have h1ne : p1.1 ≠ 0 := hp1'.2 ▸ (Finset.mem_filter.mp hp1'.1).2
        have h2ne : p2.1 ≠ 0 := hp2'.2 ▸ (Finset.mem_filter.mp hp2'.1).2
        have hv : p1.1.val - 1 = p2.1.val - 1 := congrArg Fin.val heq
        have h1pos : 0 < p1.1.val := Nat.pos_of_ne_zero fun h ↦ h1ne (Fin.ext h)
        have h2pos : 0 < p2.1.val := Nat.pos_of_ne_zero fun h ↦ h2ne (Fin.ext h)
        exact Prod.ext (Fin.ext (by omega)) (hp1'.2.trans hp2'.2.symm)
      · intro r _
        refine ⟨(⟨r.val + 1, by omega⟩, 0), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ by have := congrArg Fin.val h; simp at this⟩, rfl⟩, by ext; simp⟩
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have h1ne : p.1 ≠ 0 := hp'.2 ▸ (Finset.mem_filter.mp hp'.1).2
        have h1pos : 0 < p.1.val := Nat.pos_of_ne_zero fun h ↦ h1ne (Fin.ext h)
        congr 1; exact Prod.ext (Fin.ext (by simp; omega)) hp'.2
    rw [hbij, ← sum_grading_fuse_odd E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
      hs ht hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set j : Fin (m + 1) := ⟨r.val + 1, by omega⟩
    have hjk : j ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [j] at this
    set Z : Fin (n0 + 1) → (H →L[ℂ] H) := Function.update (fun _ ↦ K) r V
    have hupd : Function.update (Y j 0) 0 (Y j 0 0 * R) =
        Function.update (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
          (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 ((4⁻¹ : ℂ) • E.grading) := by
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        dsimp only [Y]
        rw [Function.update_self, Function.update_self, removeNth_insertNth_evenJloTuple E hP q hjk]
        simp only [↓reduceIte]; exact grading_mul_R_mul_R E hP_idemp
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        dsimp only [Y]
        have hv0 : vSlot j 0 = j := vSlot_of_not_lt (by simp)
        rw [Function.update_of_ne (Fin.succ_ne_zero i'),
          Function.update_of_ne (Fin.succ_ne_zero i'), Fin.cons_succ,
          removeNth_insertNth_evenJloTuple E hP q hjk, hv0]
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        by_cases hir : (⟨i'.val, by omega⟩ : Fin (n0 + 1)) = r
        · have h1 : i'.succ = j := Fin.ext (by simpa [j] using congrArg Fin.val hir)
          simp [h1, hir, Z, V]
        · have h1 : i'.succ ≠ j := fun h ↦ hir (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_succ, j] at hv
            exact Nat.succ.inj hv))
          simp [h1, hir, Z, K]
    dsimp only [F]
    rw [hupd, shiftBracket_update_smul, Fin.val_zero, add_zero]
    have hcon : Function.update (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
        (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 E.grading =
        Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading (fun i : Fin m ↦ Z ⟨i.val, by omega⟩) := by
      funext i; cases i using Fin.cases with | zero => simp | succ _ => simp
    have hcast : shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
            (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 =
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z) 0 := by
      have hfun : Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
            (fun i : Fin m ↦ Z ⟨i.val, by omega⟩) =
          fun i : Fin (m + 1) ↦
            Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z ⟨i.val, by omega⟩ := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ i' =>
          change Z ⟨i'.val, by omega⟩ =
            Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z (Fin.succ ⟨i'.val, by omega⟩)
          rw [Fin.cons_succ]
      rw [hfun]
      exact shiftBracket_congr_dim E.isSelfAdjoint_dirac hcomp hV s t hn0.symm _
    rw [hcon, hcast]
    change ((-1 : ℂ) ^ (r.val + 1)) * _ = _
    rw [pow_succ]; ring
  -- 2. Evaluate `SV` (`k = j + 1`).
  have hSV : ∑ p ∈ SV, F p =
      (q : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
    have hbij : ∑ p ∈ SV, F p = ∑ j : Fin m, F (j.castSucc, j.succ) := by
      refine Finset.sum_bij (fun p hp ↦ ⟨p.1.val, by
          have hp1 := (Finset.mem_filter.mp hp).2; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        have hv : p1.1.val = p2.1.val := congrArg (fun x : Fin m ↦ x.val) heq
        exact Prod.ext (Fin.ext hv) (Fin.ext (by omega))
      · intro j _
        refine ⟨(j.castSucc, j.succ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
            have := congrArg Fin.val h; simp at this⟩, Fin.succ_ne_zero j⟩, by simp⟩,
          by ext; rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        congr 1; exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp; omega))
    rw [hbij]
    have hterm : ∀ j : Fin m, F (j.castSucc, j.succ) =
        (2⁻¹ : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
      intro j
      have hjk : j.castSucc ≠ j.succ := fun h ↦ by have := congrArg Fin.val h; simp at this
      have hv_eq : vSlot j.castSucc j.succ = j.succ := by
        ext; rw [vSlot_val_of_lt (by simp)]; simp
      have hupd : Function.update (Y j.castSucc j.succ) j.succ
            (Y j.castSucc j.succ j.succ * R) =
          Function.update (evenJloTuple E hP q) j.succ (-(2⁻¹ : ℂ) • K) := by
        funext i
        by_cases hi : i = j.succ
        · subst hi
          dsimp only [Y]
          rw [Function.update_self, Function.update_self,
            removeNth_insertNth_evenJloTuple E hP q hjk]
          simp only [Fin.succ_ne_zero, hv_eq, ↓reduceIte]
          exact V_mul_proj_shifted E hP_idemp hP
        · dsimp only [Y]
          rw [Function.update_of_ne hi, Function.update_of_ne hi,
            removeNth_insertNth_evenJloTuple E hP q hjk, hv_eq]
          cases i using Fin.cases with
          | zero => simp [evenJloTuple_zero]
          | succ i' => simp [Fin.succ_ne_zero, hi, evenJloTuple_succ]
      dsimp only [F]
      rw [hupd, shiftBracket_update_smul]
      have hcon : Function.update (evenJloTuple E hP q) j.succ K = evenJloTuple E hP q := by
        funext i; by_cases hi : i = j.succ
        · subst hi; simp [evenJloTuple_succ, K]
        · simp [hi]
      rw [hcon, Fin.val_castSucc, Fin.val_succ,
        show j.val + (j.val + 1) = 2 * j.val + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]; push_cast; ring
  -- 3. `SK` cancels to `0` via `(j, k) ↦ (k, j + 1)` from `SK_lt` to `SK_gt`.
  have hSK : ∑ p ∈ SK, F p = 0 := by
    set SK_lt := SK.filter (fun p ↦ p.1.val < p.2.val)
    set SK_gt := SK.filter (fun p ↦ ¬ p.1.val < p.2.val)
    have hsplit : ∑ p ∈ SK, F p = (∑ p ∈ SK_lt, F p) + ∑ p ∈ SK_gt, F p := by
      simpa [SK_lt, SK_gt] using
        (Finset.sum_filter_add_sum_filter_not SK (fun p ↦ p.1.val < p.2.val) F).symm
    rw [hsplit]
    have hmatch : ∑ p ∈ SK_lt, F p = -(∑ p ∈ SK_gt, F p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp ↦ (p.2, ⟨p.1.val + 1, by
          have h1 := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne1 (by
            have := congrArg Fin.val h; simp at this; omega)⟩,
          fun h ↦ by have := congrArg Fin.val h; simp at this⟩, by simp; omega⟩, by simp; omega⟩
      · intro p1 _ p2 _ heq
        have h1 : p1.2 = p2.2 := congrArg Prod.fst heq
        have h2 : p1.1.val + 1 = p2.1.val + 1 := congrArg (fun x ↦ x.2.val) heq
        exact Prod.ext (Fin.ext (by omega)) h1
      · intro p hp
        have hnotlt := (Finset.mem_filter.mp hp).2
        have hrest := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        have hk0 : p.2 ≠ 0 := (Finset.mem_filter.mp hrest).2
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrest).1).2
        have hkpos : 0 < p.2.val := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
        have hgt : p.2.val < p.1.val :=
          lt_of_le_of_ne (not_lt.mp hnotlt) (fun h ↦ hne (Fin.ext h.symm))
        refine ⟨(⟨p.2.val - 1, by omega⟩, p.1),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega⟩,
            fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega⟩,
            by simp; omega⟩, by simp; omega⟩,
          Prod.ext rfl (Fin.ext (by simp; omega))⟩
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hSKm := (Finset.mem_filter.mp hp).1
        have hne1 : p.1.val + 1 ≠ p.2.val := (Finset.mem_filter.mp hSKm).2
        have hrest := (Finset.mem_filter.mp hSKm).1
        have hk0 : p.2 ≠ 0 := (Finset.mem_filter.mp hrest).2
        have hjk : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrest).1).2
        set k' : Fin (m + 1) := ⟨p.1.val + 1, by omega⟩
        have hk'0 : k' ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [k'] at this
        have hkj' : p.2 ≠ k' := fun h ↦ hne1 (by simpa [k'] using congrArg Fin.val h.symm)
        have hv1 : vSlot p.1 p.2 = k' := by ext; rw [vSlot_val_of_lt hlt]
        have hv2 : vSlot p.2 k' = p.2 := vSlot_of_not_lt (by dsimp [k']; omega)
        set T : Fin (m + 1) → (H →L[ℂ] H) :=
          Function.update (Function.update (evenJloTuple E hP q) k' V) p.2 V
        have hTk : T p.2 = V := by simp [T]
        have hTk' : T k' = V := by simp [T, hkj'.symm]
        have hupd1 : Function.update (Y p.1 p.2) p.2 (Y p.1 p.2 p.2 * R) =
            Function.update T p.2 (-(2⁻¹ : ℂ) • V) := by
          funext i
          by_cases hi : i = p.2
          · subst hi
            dsimp only [Y]
            rw [Function.update_self, Function.update_self,
              removeNth_insertNth_evenJloTuple E hP q hjk, hv1]
            simp only [hk0, hkj', ↓reduceIte]
            exact K_mul_proj_shifted E hP_idemp hP
          · dsimp only [Y]
            rw [Function.update_of_ne hi, Function.update_of_ne hi,
              removeNth_insertNth_evenJloTuple E hP q hjk, hv1]
            dsimp only [T]; rw [Function.update_of_ne hi]
            by_cases hi0 : i = 0
            · subst hi0; rw [Function.update_of_ne hk'0.symm]; simp [evenJloTuple_zero]
            · by_cases hik' : i = k'
              · subst hik'; simp [hk'0, V]
              · rw [Function.update_of_ne hik']
                obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
                simp [Fin.succ_ne_zero, hik', evenJloTuple_succ]
        have hupd2 : Function.update (Y p.2 k') k' (Y p.2 k' k' * R) =
            Function.update T k' (-(2⁻¹ : ℂ) • V) := by
          funext i
          by_cases hi : i = k'
          · subst hi
            dsimp only [Y]
            rw [Function.update_self, Function.update_self,
              removeNth_insertNth_evenJloTuple E hP q hkj', hv2]
            simp only [hk'0, hkj'.symm, ↓reduceIte]
            exact K_mul_proj_shifted E hP_idemp hP
          · dsimp only [Y]
            rw [Function.update_of_ne hi, Function.update_of_ne hi,
              removeNth_insertNth_evenJloTuple E hP q hkj', hv2]
            dsimp only [T]
            by_cases hip2 : i = p.2
            · subst hip2; simp [hk0, V]
            · rw [Function.update_of_ne hip2, Function.update_of_ne hi]
              cases i using Fin.cases with
              | zero => simp [evenJloTuple_zero]
              | succ i' => simp [Fin.succ_ne_zero, hip2, evenJloTuple_succ]
        dsimp only [F]
        rw [hupd1, hupd2, shiftBracket_update_smul, shiftBracket_update_smul]
        have hT1 : Function.update T p.2 V = T := by
          funext i; by_cases hi : i = p.2 <;> simp [hi, hTk]
        have hT2 : Function.update T k' V = T := by
          funext i; by_cases hi : i = k' <;> simp [hi, hTk']
        rw [hT1, hT2]
        change ((-1 : ℂ) ^ (p.1.val + p.2.val)) * _ =
          -(((-1 : ℂ) ^ (p.2.val + (p.1.val + 1))) * _)
        rw [show p.2.val + (p.1.val + 1) = (p.1.val + p.2.val) + 1 by omega, pow_succ]
        ring
    rw [hmatch, neg_add_cancel]
  rw [hpart1, hpart2, hS0, hSV, hSK, add_zero]

lemma sum_left_boundary_eq {κ : Type*} (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) (hcomp : E.dirac.HasCompactResolvent)
    (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ E.dirac.domain, E.dirac ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q) :
    let V := decouplingPerturb E P hP
    let R : H →L[ℂ] H := P - (2⁻¹ : ℂ) • 1
    let hV := isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP
    let Y : Fin (2 * q + 1) → Fin (2 * q + 1) → Fin (2 * q + 1) → (H →L[ℂ] H) :=
      fun j k ↦ Fin.removeNth (α := fun _ ↦ H →L[ℂ] H) k.succ
        (Fin.insertNth (α := fun _ ↦ H →L[ℂ] H) j.succ V (evenJloTuple E hP q))
    ∑ j : Fin (2 * q + 1), ∑ k ∈ Finset.univ.erase j,
        ((-1 : ℂ) ^ (j.val + k.val)) *
          shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
            (Function.update (Y j k) (finRotate (2 * q + 1) k)
              (R * Y j k (finRotate (2 * q + 1) k))) 0 =
      (4⁻¹ : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (oddJloTuple E hP (q - 1)) 0 -
        (q : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
  intro V R hV Y
  set K := E.dirac.commutatorCLM E.dense_domain hP
  let m : ℕ := 2 * q
  let G : Fin (m + 1) × Fin (m + 1) → ℂ := fun p ↦
    ((-1 : ℂ) ^ (p.1.val + p.2.val)) *
      shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
        (Function.update (Y p.1 p.2) (finRotate (m + 1) p.2)
          (R * Y p.1 p.2 (finRotate (m + 1) p.2))) 0
  have hprod_sum : ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, G (j, k) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2), G p := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext k; simp [ne_comm]) fun _ _ ↦ rfl
  change ∑ j : Fin (m + 1), ∑ k ∈ Finset.univ.erase j, G (j, k) = _
  rw [hprod_sum]
  set S_all := Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1 ≠ p.2)
  set SL0 := S_all.filter (fun p ↦ p.2 = Fin.last m)
  set SL_rest1 := S_all.filter (fun p ↦ p.2 ≠ Fin.last m)
  set SLV := SL_rest1.filter (fun p ↦ p.1.val = p.2.val + 1)
  set SLK := SL_rest1.filter (fun p ↦ p.1.val ≠ p.2.val + 1)
  have hpart1 : ∑ p ∈ S_all, G p = (∑ p ∈ SL0, G p) + ∑ p ∈ SL_rest1, G p := by
    simpa [SL0, SL_rest1] using
      (Finset.sum_filter_add_sum_filter_not S_all (fun p ↦ p.2 = Fin.last m) G).symm
  have hpart2 : ∑ p ∈ SL_rest1, G p = (∑ p ∈ SLV, G p) + ∑ p ∈ SLK, G p := by
    simpa [SLV, SLK] using
      (Finset.sum_filter_add_sum_filter_not SL_rest1 (fun p ↦ p.1.val = p.2.val + 1) G).symm
  have hrot_last : finRotate (m + 1) (Fin.last m) = 0 := by
    ext
    simp
  have hrot_of_ne_last : ∀ k : Fin (m + 1), k ≠ Fin.last m →
      (finRotate (m + 1) k).val = k.val + 1 := fun k hk ↦ by
    have hlt : k.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
      (fun h ↦ hk (Fin.ext (by simpa [Fin.val_last] using h)))
    have hval := val_finRotate_pow (Nat.succ_pos m) 1 k
    simpa [Nat.mod_eq_of_lt (show k.val + 1 < m + 1 by omega)] using hval
  -- 1. Evaluate `SL0` (`k = Fin.last m`, `j = r.castSucc`).
  have hSL0 : ∑ p ∈ SL0, G p = (4⁻¹ : ℂ) *
      shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (oddJloTuple E hP (q - 1)) 0 := by
    set n0 : ℕ := 2 * (q - 1) + 1
    have hn0 : n0 + 1 = m := by dsimp [n0, m]; omega
    have hbij : ∑ p ∈ SL0, G p =
        ∑ r : Fin (n0 + 1), G (⟨r.val, by omega⟩, Fin.last m) := by
      refine Finset.sum_bij (fun p hp ↦ ⟨p.1.val, by
          have hp' := Finset.mem_filter.mp hp
          have hne : p.1 ≠ Fin.last m := hp'.2 ▸ (Finset.mem_filter.mp hp'.1).2
          have hlt : p.1.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.1.isLt)
            (fun h ↦ hne (Fin.ext (by simpa [Fin.val_last] using h)))
          omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        have hp1' := Finset.mem_filter.mp hp1; have hp2' := Finset.mem_filter.mp hp2
        exact Prod.ext (Fin.ext (congrArg (fun x : Fin (n0 + 1) ↦ x.val) heq))
          (hp1'.2.trans hp2'.2.symm)
      · intro r _
        refine ⟨(⟨r.val, by omega⟩, Fin.last m), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩, rfl⟩, by ext; rfl⟩
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        congr 1; exact Prod.ext (Fin.ext rfl) hp'.2
    rw [hbij, ← sum_grading_fuse_odd E hP_sa hP_idemp hγP hP hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
      hs ht hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    set j : Fin (m + 1) := ⟨r.val, by omega⟩
    have hjk : j ≠ Fin.last m := fun h ↦ by
      have := congrArg Fin.val h; simp [j] at this; omega
    have hjlt : j.val < (Fin.last m).val := by simp [j]; omega
    set Z : Fin (n0 + 1) → (H →L[ℂ] H) := Function.update (fun _ ↦ K) r V
    have hupd : Function.update (Y j (Fin.last m)) 0 (R * Y j (Fin.last m) 0) =
        Function.update (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
          (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 ((4⁻¹ : ℂ) • E.grading) := by
      funext i
      by_cases hi0 : i = 0
      · subst hi0
        dsimp only [Y]
        rw [Function.update_self, Function.update_self, removeNth_insertNth_evenJloTuple E hP q hjk]
        simp only [↓reduceIte]; exact R_mul_grading_mul_R E hP_idemp hγP
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        dsimp only [Y]
        rw [Function.update_of_ne (Fin.succ_ne_zero i'),
          Function.update_of_ne (Fin.succ_ne_zero i'), Fin.cons_succ,
          removeNth_insertNth_evenJloTuple E hP q hjk]
        simp only [Fin.succ_ne_zero, ↓reduceIte]
        have hv_eq : vSlot j (Fin.last m) = ⟨r.val + 1, by omega⟩ := by
          ext; rw [vSlot_val_of_lt hjlt]
        rw [hv_eq]
        by_cases hir : (⟨i'.val, by omega⟩ : Fin (n0 + 1)) = r
        · have h1 : i'.succ = (⟨r.val + 1, by omega⟩ : Fin (m + 1)) :=
            Fin.ext (by simpa using congrArg Fin.val hir)
          simp [h1, hir, Z, V]
        · have h1 : i'.succ ≠ (⟨r.val + 1, by omega⟩ : Fin (m + 1)) := fun h ↦ hir (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv
            exact Nat.succ.inj hv))
          simp [h1, hir, Z, K]
    dsimp only [G]
    rw [hrot_last, hupd, shiftBracket_update_smul]
    have hcon : Function.update (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
        (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 E.grading =
        Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading (fun i : Fin m ↦ Z ⟨i.val, by omega⟩) := by
      funext i; cases i using Fin.cases with | zero => simp | succ _ => simp
    have hcast : shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
            (fun i : Fin m ↦ Z ⟨i.val, by omega⟩)) 0 =
        shiftBracket E.isSelfAdjoint_dirac hcomp hV s t
          (Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z) 0 := by
      have hfun : Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading
            (fun i : Fin m ↦ Z ⟨i.val, by omega⟩) =
          fun i : Fin (m + 1) ↦
            Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z ⟨i.val, by omega⟩ := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ i' =>
          change Z ⟨i'.val, by omega⟩ =
            Fin.cons (α := fun _ ↦ H →L[ℂ] H) E.grading Z (Fin.succ ⟨i'.val, by omega⟩)
          rw [Fin.cons_succ]
      rw [hfun]
      exact shiftBracket_congr_dim E.isSelfAdjoint_dirac hcomp hV s t hn0.symm _
    rw [hcon, hcast]
    change ((-1 : ℂ) ^ (r.val + 2 * q)) * _ = _
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]; ring
  -- 2. Evaluate `SLV` (`k ≠ last`, `j = k + 1`).
  have hSLV : ∑ p ∈ SLV, G p =
      -(q : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
    have hbij : ∑ p ∈ SLV, G p = ∑ k : Fin m, G (k.succ, k.castSucc) := by
      refine Finset.sum_bij (fun p hp ↦ ⟨p.2.val, by
          have hp1 := (Finset.mem_filter.mp hp).2; omega⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro p1 hp1 p2 hp2 heq
        have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
        have hv : p1.2.val = p2.2.val := congrArg (fun x : Fin m ↦ x.val) heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext hv)
      · intro k _
        refine ⟨(k.succ, k.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
            have := congrArg Fin.val h; simp at this⟩, fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega⟩, by simp⟩,
          by ext; rfl⟩
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        congr 1; exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)
    rw [hbij]
    have hterm : ∀ k : Fin m, G (k.succ, k.castSucc) =
        -(2⁻¹ : ℂ) * shiftBracket E.isSelfAdjoint_dirac hcomp hV s t (evenJloTuple E hP q) 0 := by
      intro k
      have hjk : k.succ ≠ k.castSucc := fun h ↦ by have := congrArg Fin.val h; simp at this
      have hkne : k.castSucc ≠ Fin.last m := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hrot_k : finRotate (m + 1) k.castSucc = k.succ :=
        Fin.ext (by rw [hrot_of_ne_last k.castSucc hkne]; simp)
      have hv_eq : vSlot k.succ k.castSucc = k.succ := vSlot_of_not_lt (by simp)
      have hupd : Function.update (Y k.succ k.castSucc) k.succ
            (R * Y k.succ k.castSucc k.succ) =
          Function.update (evenJloTuple E hP q) k.succ ((2⁻¹ : ℂ) • K) := by
        funext i
        by_cases hi : i = k.succ
        · subst hi
          dsimp only [Y]
          rw [Function.update_self, Function.update_self,
            removeNth_insertNth_evenJloTuple E hP q hjk, hv_eq]
          simp only [Fin.succ_ne_zero, ↓reduceIte]
          exact proj_shifted_mul_V E hP_idemp hP
        · dsimp only [Y]
          rw [Function.update_of_ne hi, Function.update_of_ne hi,
            removeNth_insertNth_evenJloTuple E hP q hjk, hv_eq]
          cases i using Fin.cases with
          | zero => simp [evenJloTuple_zero]
          | succ i' => simp [Fin.succ_ne_zero, hi, evenJloTuple_succ]
      dsimp only [G]
      rw [hrot_k, hupd, shiftBracket_update_smul]
      have hcon : Function.update (evenJloTuple E hP q) k.succ K = evenJloTuple E hP q := by
        funext i; by_cases hi : i = k.succ
        · subst hi; simp [evenJloTuple_succ, K]
        · simp [hi]
      rw [hcon, Fin.val_succ, Fin.val_castSucc,
        show (k.val + 1) + k.val = 2 * k.val + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [m]; push_cast; ring
  -- 3. `SLK` cancels to `0` via `(j, k) ↦ (k + 1, j)` from `SLK_lt` to `SLK_gt`.
  have hSLK : ∑ p ∈ SLK, G p = 0 := by
    set SLK_lt := SLK.filter (fun p ↦ p.1.val < p.2.val)
    set SLK_gt := SLK.filter (fun p ↦ ¬ p.1.val < p.2.val)
    have hsplit : ∑ p ∈ SLK, G p = (∑ p ∈ SLK_lt, G p) + ∑ p ∈ SLK_gt, G p := by
      simpa [SLK_lt, SLK_gt] using
        (Finset.sum_filter_add_sum_filter_not SLK (fun p ↦ p.1.val < p.2.val) G).symm
    rw [hsplit]
    have hmatch : ∑ p ∈ SLK_lt, G p = -(∑ p ∈ SLK_gt, G p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p hp ↦ (⟨p.2.val + 1, by
          have hk := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
          have hlt : p.2.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
            (fun h ↦ hk (Fin.ext (by simpa [Fin.val_last] using h)))
          omega⟩, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hSLKm := (Finset.mem_filter.mp hp).1
        have hrest := (Finset.mem_filter.mp hSLKm).1
        have hk : p.2 ≠ Fin.last m := (Finset.mem_filter.mp hrest).2
        have hk_lt : p.2.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
          (fun h ↦ hk (Fin.ext (by simpa [Fin.val_last] using h)))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega⟩,
          fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩,
          by simp; omega⟩, by simp; omega⟩
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := congrArg Prod.snd heq
        have h2 : p1.2.val + 1 = p2.2.val + 1 := congrArg (fun x ↦ x.1.val) heq
        exact Prod.ext h1 (Fin.ext (by omega))
      · intro p hp
        have hnotlt := (Finset.mem_filter.mp hp).2
        have hSLKm := (Finset.mem_filter.mp hp).1
        have hne1 : p.1.val ≠ p.2.val + 1 := (Finset.mem_filter.mp hSLKm).2
        have hrest := (Finset.mem_filter.mp hSLKm).1
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrest).1).2
        have hgt : p.2.val < p.1.val :=
          lt_of_le_of_ne (not_lt.mp hnotlt) (fun h ↦ hne (Fin.ext h.symm))
        refine ⟨(p.2, ⟨p.1.val - 1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega⟩,
            fun h ↦ by have := congrArg Fin.val h; simp at this; omega⟩, by simp; omega⟩,
            by simp; omega⟩,
          Prod.ext (Fin.ext (by simp; omega)) rfl⟩
      · intro p hp
        have hlt := (Finset.mem_filter.mp hp).2
        have hSLKm := (Finset.mem_filter.mp hp).1
        have hrest := (Finset.mem_filter.mp hSLKm).1
        have hk : p.2 ≠ Fin.last m := (Finset.mem_filter.mp hrest).2
        have hjk : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrest).1).2
        have hk_lt : p.2.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
          (fun h ↦ hk (Fin.ext (by simpa [Fin.val_last] using h)))
        have hj_ne_last : p.1 ≠ Fin.last m := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        set rk : Fin (m + 1) := ⟨p.2.val + 1, by omega⟩
        set rj : Fin (m + 1) := ⟨p.1.val + 1, by omega⟩
        have hrot_k : finRotate (m + 1) p.2 = rk := Fin.ext (hrot_of_ne_last p.2 hk)
        have hrot_j : finRotate (m + 1) p.1 = rj := Fin.ext (hrot_of_ne_last p.1 hj_ne_last)
        have hrk0 : rk ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [rk] at this
        have hrj0 : rj ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [rj] at this
        have hrkj : rk ≠ rj := fun h ↦ by have := congrArg Fin.val h; simp [rk, rj] at this; omega
        have hrk_p1 : rk ≠ p.1 := fun h ↦ by have := congrArg Fin.val h; simp [rk] at this; omega
        have hv1 : vSlot p.1 p.2 = rj := by ext; rw [vSlot_val_of_lt hlt]
        have hv2 : vSlot rk p.1 = rk := vSlot_of_not_lt (by dsimp [rk]; omega)
        set T : Fin (m + 1) → (H →L[ℂ] H) :=
          Function.update (Function.update (evenJloTuple E hP q) rj V) rk V
        have hTrk : T rk = V := by simp [T]
        have hTrj : T rj = V := by simp [T, hrkj.symm]
        have hupd1 : Function.update (Y p.1 p.2) rk (R * Y p.1 p.2 rk) =
            Function.update T rk ((2⁻¹ : ℂ) • V) := by
          funext i
          by_cases hi : i = rk
          · subst hi
            dsimp only [Y]
            rw [Function.update_self, Function.update_self,
              removeNth_insertNth_evenJloTuple E hP q hjk, hv1]
            simp only [hrk0, hrkj, ↓reduceIte]
            exact proj_shifted_mul_K E hP
          · dsimp only [Y]
            rw [Function.update_of_ne hi, Function.update_of_ne hi,
              removeNth_insertNth_evenJloTuple E hP q hjk, hv1]
            dsimp only [T]; rw [Function.update_of_ne hi]
            by_cases hi0 : i = 0
            · subst hi0; rw [Function.update_of_ne hrj0.symm]; simp [evenJloTuple_zero]
            · by_cases hirj : i = rj
              · subst hirj; simp [hrj0, V]
              · rw [Function.update_of_ne hirj]
                obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
                simp [Fin.succ_ne_zero, hirj, evenJloTuple_succ]
        have hupd2 : Function.update (Y rk p.1) rj (R * Y rk p.1 rj) =
            Function.update T rj ((2⁻¹ : ℂ) • V) := by
          funext i
          by_cases hi : i = rj
          · subst hi
            dsimp only [Y]
            rw [Function.update_self, Function.update_self,
              removeNth_insertNth_evenJloTuple E hP q hrk_p1, hv2]
            simp only [hrj0, hrkj.symm, ↓reduceIte]
            exact proj_shifted_mul_K E hP
          · dsimp only [Y]
            rw [Function.update_of_ne hi, Function.update_of_ne hi,
              removeNth_insertNth_evenJloTuple E hP q hrk_p1, hv2]
            dsimp only [T]
            by_cases hirk : i = rk
            · subst hirk; simp [hrk0, V]
            · rw [Function.update_of_ne hirk, Function.update_of_ne hi]
              cases i using Fin.cases with
              | zero => simp [evenJloTuple_zero]
              | succ i' => simp [Fin.succ_ne_zero, hirk, evenJloTuple_succ]
        dsimp only [G]
        rw [hrot_k, hrot_j, hupd1, hupd2, shiftBracket_update_smul, shiftBracket_update_smul]
        have hT1 : Function.update T rk V = T := by
          funext i; by_cases hi : i = rk <;> simp [hi, hTrk]
        have hT2 : Function.update T rj V = T := by
          funext i; by_cases hi : i = rj <;> simp [hi, hTrj]
        rw [hT1, hT2]
        change ((-1 : ℂ) ^ (p.1.val + p.2.val)) * _ =
          -(((-1 : ℂ) ^ ((p.2.val + 1) + p.1.val)) * _)
        rw [show (p.2.val + 1) + p.1.val = (p.1.val + p.2.val) + 1 by omega, pow_succ]
        ring
    rw [hmatch, neg_add_cancel]
  rw [hpart1, hpart2, hSL0, hSLV, hSLK, add_zero, sub_eq_add_neg, neg_mul]

end BoundarySums


end ConnesMoscovici
end TauCeti
end
