/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.DiffOpHeat

/-!
# Trace Functionals and Cyclic Invariance of Right-Pushed Heat Chains

Bounded linear trace functionals `B ↦ hilbertTrace (B * |D|^m e^{-t D²})` and cyclic invariance
of right-pushed heat chains (`cyclicPushOp`) under arbitrary powers of `finRotate`, even when all
intermediate heat-time parameters vanish.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap PaperLib
open scoped InnerProductSpace

namespace TauCeti
namespace ConnesMoscovici

section TraceFunctionalAndCyclicity

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded linear functional `B ↦ hilbertTrace (B * |D|^m e^{-t D²})` on `H →L[ℂ] H`. -/
def traceAbsDiracPowHeatCLM {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (m : ℕ) {t : ℝ} (ht : 0 < t) : (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun B ↦ hilbertTrace (B * absDiracPowHeat b lam m t)
      map_add' := fun B₁ B₂ ↦ by
        have htc := isTraceClass_absDiracPowHeat b lam hfin hs hsumm m ht
        rw [add_mul,
          hilbertTrace_add (isTraceClass_mul_left B₁ htc) (isTraceClass_mul_left B₂ htc)]
      map_smul' := fun c B ↦ by
        rw [smul_mul_assoc, hilbertTrace_smul, RingHom.id_apply, smul_eq_mul] }
    (∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2))
    (fun B ↦ by
      have hsumm_m :=
        (summable_and_tsum_abs_pow_mul_exp_neg_sq lam hfin hs hsumm m ht).1
      change ‖hilbertTrace (B * absDiracPowHeat b lam m t)‖ ≤
        (∑' k : κ, |lam k| ^ m * Real.exp (-t * lam k ^ 2)) * ‖B‖
      rw [mul_comm]
      exact norm_hilbertTrace_mul_absDiracPowHeat_le b lam B m ht hsumm_m)

@[simp] theorem traceAbsDiracPowHeatCLM_apply {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (m : ℕ) {t : ℝ} (ht : 0 < t) (B : H →L[ℂ] H) :
    traceAbsDiracPowHeatCLM b lam hfin hs hsumm m ht B =
      hilbertTrace (B * absDiracPowHeat b lam m t) := by
  rw [traceAbsDiracPowHeatCLM]; rfl

/-- Right-pushed representation of a cyclic chain `(X, r, τ)` with terminal slot `Fin.last k`. -/
def cyclicPushOp {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    (τ : Fin (k + 1) → ℝ) : H →L[ℂ] H :=
  pushAllAbsDiracOp S b lam X (Function.update r (Fin.last k) 0) 0
    (Function.update τ (Fin.last k) 0) (r (Fin.last k)) (τ (Fin.last k))

theorem cyclicPushOp_def {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    (τ : Fin (k + 1) → ℝ) :
    cyclicPushOp S b lam X r τ =
      pushAllAbsDiracOp S b lam X (Function.update r (Fin.last k) 0) 0
        (Function.update τ (Fin.last k) 0) (r (Fin.last k)) (τ (Fin.last k)) := by
  rw [cyclicPushOp]

private lemma powHeatChain_update_last_mul {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
      (τ : Fin (k + 1) → ℝ),
      powHeatChain b lam X (Function.update r (Fin.last k) 0)
          (Function.update τ (Fin.last k) 0) *
          powHeatFactor b lam (r (Fin.last k)) (τ (Fin.last k)) =
        powHeatChain b lam X r τ
  | 0, X, r, τ => by
      simp [powHeatChain_succ, powHeatChain_zero, Fin.last_zero]
  | k + 1, X, r, τ => by
      conv_lhs => rw [powHeatChain_succ]
      conv_rhs => rw [powHeatChain_succ]
      rw [mul_assoc]
      have h0ne : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) :=
        (Fin.succ_ne_zero (Fin.last k)).symm
      rw [Function.update_of_ne h0ne, Function.update_of_ne h0ne]
      congr 1
      have hru : (fun i : Fin (k + 1) ↦ Function.update r (Fin.last (k + 1)) 0 i.succ) =
          Function.update (fun i : Fin (k + 1) ↦ r i.succ) (Fin.last k) 0 := by
        ext i
        by_cases hi : i = Fin.last k
        · subst hi; simp [Fin.succ_last]
        · have hne : i.succ ≠ Fin.last (k + 1) := by
            rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne hi
          simp [Function.update_of_ne hi, Function.update_of_ne hne]
      have hτu : (fun i : Fin (k + 1) ↦ Function.update τ (Fin.last (k + 1)) 0 i.succ) =
          Function.update (fun i : Fin (k + 1) ↦ τ i.succ) (Fin.last k) 0 := by
        ext i
        by_cases hi : i = Fin.last k
        · subst hi; simp [Fin.succ_last]
        · have hne : i.succ ≠ Fin.last (k + 1) := by
            rw [← Fin.succ_last]; exact (Fin.succ_injective _).ne hi
          simp [Function.update_of_ne hi, Function.update_of_ne hne]
      rw [hru, hτu]
      simpa only [Fin.succ_last] using
        powHeatChain_update_last_mul b lam (fun i ↦ X i.succ) (fun i ↦ r i.succ)
          (fun i ↦ τ i.succ)

theorem cyclicPushOp_eq_powHeatChain {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 < τ i) :
    cyclicPushOp S b lam X r τ = powHeatChain b lam X r τ := by
  rw [cyclicPushOp, ← powHeatChain_mul_absDiracPowHeat_eq_pushAll S b lam heig hX
    (fun i ↦ by
      by_cases hi : i = Fin.last k
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact ⟨(hτ i).le, Or.inr (hτ i)⟩) (r (Fin.last k)) (hτ (Fin.last k)),
    ← powHeatFactor_eq_absDiracPowHeat b lam (r (Fin.last k)) (hτ (Fin.last k)),
    powHeatChain_update_last_mul]

private lemma powHeatChain_comp_finRotate {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    (τ : Fin (k + 1) → ℝ) :
    powHeatChain b lam (fun i ↦ X (finRotate (k + 1) i))
        (fun i ↦ r (finRotate (k + 1) i)) (fun i ↦ τ (finRotate (k + 1) i)) =
      powHeatChain b lam (fun i : Fin k ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ τ i.succ) *
        (X 0 * powHeatFactor b lam (r 0) (τ 0)) := by
  have haux : ∀ (m : ℕ) (Y : Fin (m + 1) → (H →L[ℂ] H)) (s : Fin (m + 1) → ℕ)
      (u : Fin (m + 1) → ℝ),
      powHeatChain b lam Y s u =
        powHeatChain b lam (fun i : Fin m ↦ Y i.castSucc) (fun i ↦ s i.castSucc)
          (fun i ↦ u i.castSucc) * (Y (Fin.last m) * powHeatFactor b lam (s (Fin.last m))
            (u (Fin.last m))) := by
    intro m
    induction m with
    | zero =>
        intro Y s u
        simp [powHeatChain_succ, powHeatChain_zero, Fin.last_zero]
    | succ m ih =>
        intro Y s u
        conv_lhs => rw [powHeatChain_succ]
        conv_rhs => rw [powHeatChain_succ, mul_assoc]
        congr 1
        simpa only [Fin.castSucc_succ, Fin.succ_last] using
          ih (fun i ↦ Y i.succ) (fun i ↦ s i.succ) (fun i ↦ u i.succ)
  rw [haux k (fun i ↦ X (finRotate (k + 1) i)) (fun i ↦ r (finRotate (k + 1) i))
    (fun i ↦ τ (finRotate (k + 1) i))]
  have hcast : ∀ i : Fin k, finRotate (k + 1) i.castSucc = i.succ := fun i ↦ by
    have hne : i.castSucc ≠ Fin.last k := Fin.castSucc_ne_last i
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hne]
    simp
  have hlast : finRotate (k + 1) (Fin.last k) = 0 := by
    apply Fin.ext
    rw [coe_finRotate]
    simp
  simp only [hcast, hlast]

theorem hilbertTrace_powHeatChain_comp_finRotate_pow {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 < τ i) (j : ℕ) :
    hilbertTrace (powHeatChain b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))) =
      hilbertTrace (powHeatChain b lam X r τ) := by
  induction j with
  | zero => simp
  | succ j ih =>
      let σ : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ j
      have hpow : ∀ i : Fin (k + 1),
          (finRotate (k + 1) ^ (j + 1) : Equiv.Perm (Fin (k + 1))) i =
            σ (finRotate (k + 1) i) := fun i ↦ by
        rw [pow_succ, Equiv.Perm.coe_mul, Function.comp_apply]
      simp_rw [hpow]
      set X' : Fin (k + 1) → (H →L[ℂ] H) := fun i ↦ X (σ i)
      set r' : Fin (k + 1) → ℕ := fun i ↦ r (σ i)
      set τ' : Fin (k + 1) → ℝ := fun i ↦ τ (σ i)
      rw [powHeatChain_comp_finRotate b lam X' r' τ']
      have htc : IsTraceClass (X' 0 * powHeatFactor b lam (r' 0) (τ' 0)) := by
        rw [powHeatFactor_eq_absDiracPowHeat b lam (r' 0) (hτ (σ 0))]
        exact isTraceClass_mul_left _
          (isTraceClass_absDiracPowHeat b lam hfin hs hsumm _ (hτ (σ 0)))
      rw [hilbertTrace_mul_comm _ htc, ← powHeatChain_succ]
      exact ih

private lemma continuousOn_update_last_shift {k : ℕ} (τ : Fin (k + 1) → ℝ) :
    ContinuousOn (fun ε : ℝ ↦
        (Function.update (fun i ↦ τ i + ε) (Fin.last k) 0, τ (Fin.last k) + ε))
      (Set.Ici (0 : ℝ)) := by
  have h1 : ContinuousOn (fun ε : ℝ ↦ Function.update (fun i ↦ τ i + ε) (Fin.last k) 0)
      (Set.Ici (0 : ℝ)) := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    by_cases hi : i = Fin.last k
    · subst hi
      simpa only [Function.update_self] using
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ici 0))
    · simp only [Function.update_of_ne hi]
      exact (continuous_const.add continuous_id).continuousOn
  exact h1.prodMk (continuous_const.add continuous_id).continuousOn

/-- **Cyclic invariance of `cyclicPushOp` traces** for ANY nonnegative times `τ ≥ 0` provided the
terminal slots `Fin.last k` and `(finRotate (k + 1) ^ j) (Fin.last k)` are both strictly positive
(all intermediate slots may be `0`). -/
theorem hilbertTrace_cyclicPushOp_comp_finRotate_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i) (j : ℕ)
    (hlast : 0 < τ (Fin.last k))
    (hrot : 0 < τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) (Fin.last k))) :
    hilbertTrace (cyclicPushOp S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))) =
      hilbertTrace (cyclicPushOp S b lam X r τ) := by
  let σ : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ j
  let Xσ : Fin (k + 1) → (H →L[ℂ] H) := fun i ↦ X (σ i)
  let rσ : Fin (k + 1) → ℕ := fun i ↦ r (σ i)
  let τσ : Fin (k + 1) → ℝ := fun i ↦ τ (σ i)
  let f₁ : ℝ → ℂ :=
    fun ε ↦ hilbertTrace (cyclicPushOp S b lam Xσ rσ (fun i ↦ τσ i + ε))
  let f₂ : ℝ → ℂ :=
    fun ε ↦ hilbertTrace (cyclicPushOp S b lam X r (fun i ↦ τ i + ε))
  have heq_pos : ∀ ε : ℝ, 0 < ε → f₁ ε = f₂ ε := fun ε hε ↦ by
    dsimp only [f₁, f₂]
    have h1 : ∀ i, 0 < τσ i + ε := fun i ↦ by linarith [hτ (σ i)]
    have h2 : ∀ i, 0 < τ i + ε := fun i ↦ by linarith [hτ i]
    rw [cyclicPushOp_eq_powHeatChain S b lam heig (fun i ↦ hX (σ i)) rσ h1,
      cyclicPushOp_eq_powHeatChain S b lam heig hX r h2]
    exact hilbertTrace_powHeatChain_comp_finRotate_pow b lam hfin hs hsumm X r h2 j
  have hcont_of : ∀ (Y : Fin (k + 1) → (H →L[ℂ] H)) (s_r : Fin (k + 1) → ℕ)
      (u : Fin (k + 1) → ℝ), (∀ i, 0 ≤ u i) → 0 < u (Fin.last k) →
      ContinuousOn
        (fun ε : ℝ ↦ hilbertTrace (cyclicPushOp S b lam Y s_r (fun i ↦ u i + ε)))
        (Set.Ici (0 : ℝ)) := by
    intro Y s_r u hu hulast
    have hbase := continuousOn_hilbertTrace_pushAllAbsDiracOp S b lam hfin hs hsumm
      Y (Function.update s_r (Fin.last k) 0) 0 (s_r (Fin.last k))
    let g : ℝ → (Fin (k + 1) → ℝ) × ℝ :=
      fun ε ↦ (Function.update (fun i ↦ u i + ε) (Fin.last k) 0, u (Fin.last k) + ε)
    have hmaps : Set.MapsTo g (Set.Ici (0 : ℝ))
        ({v : Fin (k + 1) → ℝ | ∀ i, 0 ≤ v i} ×ˢ Set.Ioi (0 : ℝ)) := by
      intro ε hε
      refine ⟨fun i ↦ ?_, Set.mem_Ioi.mpr (by dsimp [g]; linarith [Set.mem_Ici.mp hε])⟩
      dsimp only [g]
      by_cases hi : i = Fin.last k
      · subst hi; simp
      · rw [Function.update_of_ne hi]; linarith [hu i, Set.mem_Ici.mp hε]
    have hcomp := ContinuousOn.comp hbase (continuousOn_update_last_shift u) hmaps
    simpa only [Function.comp_def, g, cyclicPushOp] using hcomp
  have hcont₁ : ContinuousOn f₁ (Set.Ici (0 : ℝ)) :=
    hcont_of Xσ rσ τσ (fun i ↦ hτ (σ i)) hrot
  have hcont₂ : ContinuousOn f₂ (Set.Ici (0 : ℝ)) := hcont_of X r τ hτ hlast
  have htend₁ : Tendsto f₁ (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (f₁ 0)) :=
    (hcont₁ 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have htend₂ : Tendsto f₂ (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (f₂ 0)) :=
    (hcont₂ 0 (Set.mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  have hev : f₁ =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0] f₂ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact heq_pos ε (Set.mem_Ioi.mp hε)
  have h0 : f₁ 0 = f₂ 0 := tendsto_nhds_unique (htend₁.congr' hev) htend₂
  simpa only [f₁, f₂, add_zero] using h0

private lemma val_finRotate_pow {n : ℕ} (hn : 0 < n) (m : ℕ) (i : Fin n) :
    ((finRotate n ^ m : Equiv.Perm (Fin n)) i : ℕ) = (i.1 + m) % n := by
  cases n with
  | zero => omega
  | succ k =>
      induction m with
      | zero =>
          simp [Nat.mod_eq_of_lt i.isLt]
      | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
          have hdiv := Nat.div_add_mod (i.1 + m) (k + 1)
          have hlt : (i.1 + m) % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos k)
          split_ifs with h
          · have h1 : (i.1 + m) % (k + 1) = k := by rw [← ih, h, Fin.val_last]
            have h2 : i.1 + (m + 1) = (k + 1) * ((i.1 + m) / (k + 1) + 1) := by
              rw [mul_add_one]; omega
            rw [h2, Nat.mul_mod_right]
          · have hne : (i.1 + m) % (k + 1) ≠ k := fun heq ↦
              h (Fin.ext (by rw [ih, heq, Fin.val_last]))
            have hlt1 : (i.1 + m) % (k + 1) + 1 < k + 1 := by omega
            have h2 : i.1 + (m + 1) =
                (i.1 + m) % (k + 1) + 1 + (k + 1) * ((i.1 + m) / (k + 1)) := by omega
            rw [ih, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt1]

private lemma finRotate_pow_self_eq_one (n : ℕ) :
    (finRotate n ^ n : Equiv.Perm (Fin n)) = 1 := by
  rcases n with _ | n
  · exact Subsingleton.elim _ _
  · refine Equiv.ext fun c ↦ Fin.ext ?_
    rw [val_finRotate_pow (Nat.succ_pos n), Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt,
      Equiv.Perm.one_apply]

private lemma finRotate_pow_add_one_last {k : ℕ} (j : Fin (k + 1)) :
    (finRotate (k + 1) ^ (j.1 + 1) : Equiv.Perm (Fin (k + 1))) (Fin.last k) = j := by
  refine Fin.ext ?_
  rw [val_finRotate_pow (Nat.succ_pos k), Fin.val_last]
  have h1 : k + (j.1 + 1) = (k + 1) + j.1 := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]

/-- Equality of two rotated `cyclicPushOp` traces whenever both rotations place a strictly positive
heat time in the terminal slot `Fin.last k`. -/
theorem hilbertTrace_cyclicPushOp_eq_of_pos {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i) (j₁ j₂ : ℕ)
    (h1 : 0 < τ ((finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) (Fin.last k)))
    (h2 : 0 < τ ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) (Fin.last k))) :
    hilbertTrace (cyclicPushOp S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) i))) =
      hilbertTrace (cyclicPushOp S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) i))) := by
  let d : ℕ := (k + 1) - j₂ % (k + 1) + j₁
  have hrot : (finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) *
      (finRotate (k + 1) ^ d : Equiv.Perm (Fin (k + 1))) =
      (finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) := by
    rw [← pow_add]
    have hmod : j₂ + d = (k + 1) * (j₂ / (k + 1) + 1) + j₁ := by
      have hdiv := Nat.div_add_mod j₂ (k + 1)
      have hlt : j₂ % (k + 1) < k + 1 := Nat.mod_lt j₂ (Nat.succ_pos k)
      rw [mul_add_one]
      dsimp only [d]
      omega
    rw [hmod, pow_add, pow_mul, finRotate_pow_self_eq_one, one_pow, one_mul]
  have hcomp : ∀ i : Fin (k + 1),
      (finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1)))
        ((finRotate (k + 1) ^ d : Equiv.Perm (Fin (k + 1))) i) =
      (finRotate (k + 1) ^ j₁ : Equiv.Perm (Fin (k + 1))) i := fun i ↦ by
    rw [← Equiv.Perm.mul_apply, hrot]
  have hres := hilbertTrace_cyclicPushOp_comp_finRotate_pow S b lam heig hfin hs hsumm
    (X := fun i ↦ X ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) i))
    (fun i ↦ hX _) (fun i ↦ r ((finRotate (k + 1) ^ j₂ : Equiv.Perm (Fin (k + 1))) i))
    (fun i ↦ hτ _) d h2 (by simpa only [hcomp] using h1)
  simpa only [hcomp] using hres

/-- Canonical cyclic trace of a smooth heat chain `(X, r, τ)` for any `τ ≥ 0` with `0 < ∑ i, τ i`:
rotates a maximizing coordinate `j0` of `τ` into `Fin.last k` and evaluates `cyclicPushOp`. -/
def cyclicChainTrace {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    (τ : Fin (k + 1) → ℝ) : ℂ :=
  let j0 : Fin (k + 1) := (Finset.univ.exists_max_image τ Finset.univ_nonempty).choose
  let rot : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ (j0.1 + 1)
  hilbertTrace (cyclicPushOp S b lam (fun i ↦ X (rot i)) (fun i ↦ r (rot i))
    (fun i ↦ τ (rot i)))

private lemma max_coord_pos_of_sum_pos {k : ℕ} {τ : Fin (k + 1) → ℝ}
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) :
    0 < τ (Finset.univ.exists_max_image τ Finset.univ_nonempty).choose := by
  have hspec := (Finset.univ.exists_max_image τ Finset.univ_nonempty).choose_spec.2
  by_contra hle
  push Not at hle
  have hsum_le : ∑ i : Fin (k + 1), τ i ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ (hspec i (Finset.mem_univ i)).trans hle
  linarith

/-- `cyclicChainTrace` agrees with any rotated `cyclicPushOp` placing a positive time at
`Fin.last k`. -/
theorem cyclicChainTrace_eq_cyclicPushOp_rot {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (j : ℕ) (hj : 0 < τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) (Fin.last k))) :
    cyclicChainTrace S b lam X r τ =
      hilbertTrace (cyclicPushOp S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))) := by
  have hsum : 0 < ∑ i : Fin (k + 1), τ i :=
    lt_of_lt_of_le hj (Finset.single_le_sum (fun i _ ↦ hτ i) (Finset.mem_univ _))
  have hmax : 0 < τ ((finRotate (k + 1) ^
      ((Finset.univ.exists_max_image τ Finset.univ_nonempty).choose.1 + 1) :
        Equiv.Perm (Fin (k + 1))) (Fin.last k)) := by
    rw [finRotate_pow_add_one_last]
    exact max_coord_pos_of_sum_pos hsum
  exact hilbertTrace_cyclicPushOp_eq_of_pos S b lam heig hfin hs hsumm hX r hτ _ j hmax hj

/-- `cyclicChainTrace` agrees with unrotated `cyclicPushOp` whenever `0 < τ (Fin.last k)`. -/
theorem cyclicChainTrace_eq_cyclicPushOp {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hlast : 0 < τ (Fin.last k)) :
    cyclicChainTrace S b lam X r τ = hilbertTrace (cyclicPushOp S b lam X r τ) := by
  simpa using cyclicChainTrace_eq_cyclicPushOp_rot S b lam heig hfin hs hsumm hX r hτ 0
    (by simpa using hlast)

/-- `cyclicChainTrace` agrees with `hilbertTrace (powHeatChain b lam X r τ)` when all `τ i > 0`.
-/
theorem cyclicChainTrace_eq_powHeatChain {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 < τ i) :
    cyclicChainTrace S b lam X r τ = hilbertTrace (powHeatChain b lam X r τ) := by
  rw [cyclicChainTrace_eq_cyclicPushOp S b lam heig hfin hs hsumm hX r (fun i ↦ (hτ i).le)
      (hτ (Fin.last k)),
    cyclicPushOp_eq_powHeatChain S b lam heig hX r hτ]

/-- Full cyclic invariance of `cyclicChainTrace` under `finRotate (k + 1) ^ j` for ANY `τ ≥ 0`
with `0 < ∑ i, τ i`. -/
theorem cyclicChainTrace_comp_finRotate_pow {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) (j : ℕ) :
    cyclicChainTrace S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ j : Equiv.Perm (Fin (k + 1))) i)) =
      cyclicChainTrace S b lam X r τ := by
  let σ : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ j
  have hsum' : 0 < ∑ i : Fin (k + 1), τ (σ i) := by
    rwa [Equiv.sum_comp σ τ]
  let i0 : Fin (k + 1) :=
    (Finset.univ.exists_max_image (fun i ↦ τ (σ i)) Finset.univ_nonempty).choose
  have hi0_pos : 0 < τ (σ i0) := max_coord_pos_of_sum_pos hsum'
  have hpow : ∀ i : Fin (k + 1),
      σ ((finRotate (k + 1) ^ (i0.1 + 1) : Equiv.Perm (Fin (k + 1))) i) =
        (finRotate (k + 1) ^ (j + (i0.1 + 1)) : Equiv.Perm (Fin (k + 1))) i := fun i ↦ by
    dsimp only [σ]
    rw [← Equiv.Perm.mul_apply, ← pow_add]
  have hlhs : cyclicChainTrace S b lam (fun i ↦ X (σ i)) (fun i ↦ r (σ i))
      (fun i ↦ τ (σ i)) =
      hilbertTrace (cyclicPushOp S b lam
        (fun i ↦ X ((finRotate (k + 1) ^ (j + (i0.1 + 1)) : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ r ((finRotate (k + 1) ^ (j + (i0.1 + 1)) : Equiv.Perm (Fin (k + 1))) i))
        (fun i ↦ τ ((finRotate (k + 1) ^ (j + (i0.1 + 1)) : Equiv.Perm (Fin (k + 1))) i))) := by
    simp only [cyclicChainTrace, i0, hpow]
  rw [hlhs, ← cyclicChainTrace_eq_cyclicPushOp_rot S b lam heig hfin hs hsumm hX r hτ
    (j + (i0.1 + 1)) (by
      rw [← hpow, finRotate_pow_add_one_last]
      exact hi0_pos)]

/-- Joint continuity of `τ ↦ cyclicChainTrace S b lam X r τ` on `{τ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ τ}`.
-/
theorem continuousOn_cyclicChainTrace {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) :
    ContinuousOn (fun τ : Fin (k + 1) → ℝ ↦ cyclicChainTrace S b lam X r τ)
      {τ : Fin (k + 1) → ℝ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ i, τ i} := by
  let S_pos : Set (Fin (k + 1) → ℝ) := {τ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ i, τ i}
  intro τ₀ hτ₀
  let j0 : Fin (k + 1) := (Finset.univ.exists_max_image τ₀ Finset.univ_nonempty).choose
  have hj0 : 0 < τ₀ j0 := max_coord_pos_of_sum_pos hτ₀.2
  let rot : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ (j0.1 + 1)
  have hrot_last : rot (Fin.last k) = j0 := finRotate_pow_add_one_last j0
  let V : Set (Fin (k + 1) → ℝ) := {τ | 0 < τ j0}
  have hV_open : IsOpen V := isOpen_lt continuous_const (continuous_apply j0)
  have hUV : S_pos ∩ V ∈ 𝓝[S_pos] τ₀ :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hV_open.mem_nhds hj0))
  let g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) × ℝ :=
    fun τ ↦ (Function.update (fun i ↦ τ (rot i)) (Fin.last k) 0, τ j0)
  have hg_cont : Continuous g := by
    refine Continuous.prodMk ?_ (continuous_apply j0)
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = Fin.last k
    · subst hi; simp only [Function.update_self]; exact continuous_const
    · simp only [Function.update_of_ne hi]; exact continuous_apply (rot i)
  have hg_maps : Set.MapsTo g (S_pos ∩ V)
      ({v : Fin (k + 1) → ℝ | ∀ i, 0 ≤ v i} ×ˢ Set.Ioi (0 : ℝ)) := by
    intro τ ⟨hτS, hτV⟩
    refine ⟨fun i ↦ ?_, hτV⟩
    dsimp only [g]
    by_cases hi : i = Fin.last k
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hτS.1 (rot i)
  have hbase := continuousOn_hilbertTrace_pushAllAbsDiracOp S b lam hfin hs hsumm
    (fun i ↦ X (rot i)) (Function.update (fun i ↦ r (rot i)) (Fin.last k) 0) 0 (r j0)
  have hcomp : ContinuousOn
      (fun τ ↦ hilbertTrace (cyclicPushOp S b lam (fun i ↦ X (rot i))
        (fun i ↦ r (rot i)) (fun i ↦ τ (rot i)))) (S_pos ∩ V) := by
    have hc := ContinuousOn.comp hbase hg_cont.continuousOn hg_maps
    refine hc.congr fun τ _ ↦ ?_
    simp only [Function.comp_def, g, cyclicPushOp, hrot_last]
  have heq : Set.EqOn (fun τ ↦ cyclicChainTrace S b lam X r τ)
      (fun τ ↦ hilbertTrace (cyclicPushOp S b lam (fun i ↦ X (rot i))
        (fun i ↦ r (rot i)) (fun i ↦ τ (rot i)))) (S_pos ∩ V) := by
    intro τ ⟨hτS, hτV⟩
    have hpos : 0 < τ ((finRotate (k + 1) ^ (j0.1 + 1) : Equiv.Perm (Fin (k + 1))) (Fin.last k)) :=
      by rw [finRotate_pow_add_one_last]; exact hτV
    exact cyclicChainTrace_eq_cyclicPushOp_rot S b lam heig hfin hs hsumm hX r hτS.1
      (j0.1 + 1) hpos
  exact ((hcomp.congr heq) τ₀ ⟨hτ₀, hj0⟩).mono_of_mem_nhdsWithin hUV

/-- **Positive-time regularization limit**: `hilbertTrace (powHeatChain b lam X r (τ + ε))`
converges to `cyclicChainTrace S b lam X r τ` as `ε → 0⁺` for any `τ ≥ 0` with `0 < ∑ i, τ i`.
This transfers every algebraic identity proved for `powHeatChain` at strictly positive times
directly to `cyclicChainTrace` on the entire simplex boundary. -/
theorem tendsto_powHeatChain_cyclicChainTrace {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) :
    Tendsto (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam X r (fun i ↦ τ i + ε)))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (cyclicChainTrace S b lam X r τ)) := by
  let g : ℝ → Fin (k + 1) → ℝ := fun ε i ↦ τ i + ε
  have hg_cont : Continuous g := continuous_pi fun i ↦ continuous_const.add continuous_id
  have hg_maps : Set.MapsTo g (Set.Ici (0 : ℝ))
      {v : Fin (k + 1) → ℝ | (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i} := by
    intro ε hε
    have hε0 : 0 ≤ ε := Set.mem_Ici.mp hε
    refine ⟨fun i ↦ by dsimp [g]; linarith [hτ i], ?_⟩
    have hle : ∑ i : Fin (k + 1), τ i ≤ ∑ i : Fin (k + 1), g ε i :=
      Finset.sum_le_sum fun i _ ↦ by dsimp [g]; linarith
    linarith
  have hc := (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX r).comp
    hg_cont.continuousOn hg_maps
  have htend : Tendsto (fun ε : ℝ ↦ cyclicChainTrace S b lam X r (g ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (cyclicChainTrace S b lam X r τ)) := by
    have h0 := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    simpa only [Function.comp_def, g, add_zero] using h0
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hpos : ∀ i, 0 < g ε i := fun i ↦ by dsimp [g]; linarith [hτ i, Set.mem_Ioi.mp hε]
  exact cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hX r hpos

private lemma sum_update_zero_add {α : Type*} [DecidableEq α] [Fintype α]
    (f : α → ℕ) (a : α) :
    (∑ i : α, Function.update f a 0 i) + f a = ∑ i : α, f i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ a),
    ← Finset.add_sum_erase _ (Function.update f a 0) (Finset.mem_univ a),
    Function.update_self, zero_add, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _

/-- **Uniform small-time trace bound for `cyclicChainTrace`**: there exists `C ≥ 0` such that
for EVERY `τ ≥ 0` with `0 < ∑ i, τ i ≤ 1`,
`‖cyclicChainTrace S b lam X r τ‖ ≤ C * (∑ i, τ i) ^ (-(∑ r_i + s) / 2)`. -/
theorem norm_cyclicChainTrace_le {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite)
    {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Fin (k + 1) → ℝ), (∀ i, 0 ≤ τ i) →
      0 < ∑ i : Fin (k + 1), τ i → ∑ i : Fin (k + 1), τ i ≤ 1 →
      ‖cyclicChainTrace S b lam X r τ‖ ≤
        C * (∑ i : Fin (k + 1), τ i) ^ (-(((∑ i : Fin (k + 1), r i : ℕ) : ℝ) + s) / 2) := by
  classical
  have hrot_bound : ∀ j : Fin (k + 1), ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ (u : Fin (k + 1) → ℝ) {t : ℝ}, 0 < t → t ≤ 1 →
        ‖hilbertTrace (pushAllAbsDiracOp S b lam
          (fun i ↦ X ((finRotate (k + 1) ^ (j.1 + 1) : Equiv.Perm (Fin (k + 1))) i))
          (Function.update
            (fun i ↦ r ((finRotate (k + 1) ^ (j.1 + 1) : Equiv.Perm (Fin (k + 1))) i))
            (Fin.last k) 0) 0 u (r j) t)‖ ≤
          Cj * t ^ (-(((∑ i : Fin (k + 1), r i : ℕ) : ℝ) + s) / 2) := by
    intro j
    let rot : Equiv.Perm (Fin (k + 1)) := finRotate (k + 1) ^ (j.1 + 1)
    have hdeg : 0 + (∑ i : Fin (k + 1),
        Function.update (fun i ↦ r (rot i)) (Fin.last k) 0 i) + r j =
        ∑ i : Fin (k + 1), r i := by
      rw [zero_add]
      have hrl : r (rot (Fin.last k)) = r j := by rw [finRotate_pow_add_one_last]
      rw [← hrl, sum_update_zero_add (fun i ↦ r (rot i)) (Fin.last k), Equiv.sum_comp rot r]
    obtain ⟨Cj, hCj0, hCj⟩ := norm_hilbertTrace_pushAllAbsDiracOp_le S b lam hfin hs hsumm
      (X := fun i ↦ X (rot i)) (fun i ↦ hX _)
      (Function.update (fun i ↦ r (rot i)) (Fin.last k) 0) 0 (r j)
    refine ⟨Cj, hCj0, fun u t ht ht1 ↦ ?_⟩
    simpa only [hdeg] using hCj u ht ht1
  choose Cfun hCfun0 hCfun using hrot_bound
  set e : ℝ := (((∑ i : Fin (k + 1), r i : ℕ) : ℝ) + s) / 2
  have he : 0 ≤ e := by positivity
  refine ⟨(∑ j : Fin (k + 1), Cfun j) * ((k + 1 : ℕ) : ℝ) ^ e,
    by have : 0 ≤ ∑ j : Fin (k + 1), Cfun j := Finset.sum_nonneg fun j _ ↦ hCfun0 j; positivity,
    ?_⟩
  intro τ hτ hsum hsum1
  let j0 : Fin (k + 1) := (Finset.univ.exists_max_image τ Finset.univ_nonempty).choose
  have hj0_max : ∀ i : Fin (k + 1), τ i ≤ τ j0 := fun i ↦
    (Finset.univ.exists_max_image τ Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)
  have hj0_pos : 0 < τ j0 := max_coord_pos_of_sum_pos hsum
  have hj0_le1 : τ j0 ≤ 1 :=
    (Finset.single_le_sum (fun i _ ↦ hτ i) (Finset.mem_univ j0)).trans hsum1
  have hdiv_le : (∑ i : Fin (k + 1), τ i) / ((k + 1 : ℕ) : ℝ) ≤ τ j0 := by
    rw [div_le_iff₀ (by positivity)]
    have hcard : ∑ i : Fin (k + 1), τ i ≤ Finset.univ.card • τ j0 :=
      Finset.sum_le_card_nsmul Finset.univ τ (τ j0) (fun i _ ↦ hj0_max i)
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hcard
  have hpow_le : (τ j0) ^ (-e) ≤
      ((k + 1 : ℕ) : ℝ) ^ e * (∑ i : Fin (k + 1), τ i) ^ (-e) := by
    have h1 : (τ j0) ^ (-e) ≤ ((∑ i : Fin (k + 1), τ i) / ((k + 1 : ℕ) : ℝ)) ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hdiv_le (neg_nonpos.mpr he)
    have h2 : ((∑ i : Fin (k + 1), τ i) / ((k + 1 : ℕ) : ℝ)) ^ (-e) =
        ((k + 1 : ℕ) : ℝ) ^ e * (∑ i : Fin (k + 1), τ i) ^ (-e) := by
      have hkpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Real.div_rpow hsum.le hkpos, Real.rpow_neg hkpos, div_inv_eq_mul, mul_comm]
    linarith
  have htrace_le : ‖cyclicChainTrace S b lam X r τ‖ ≤ Cfun j0 * (τ j0) ^ (-e) := by
    have hrl : (finRotate (k + 1) ^ (j0.1 + 1) : Equiv.Perm (Fin (k + 1))) (Fin.last k) = j0 :=
      finRotate_pow_add_one_last j0
    have heq : cyclicChainTrace S b lam X r τ =
        hilbertTrace (pushAllAbsDiracOp S b lam
          (fun i ↦ X ((finRotate (k + 1) ^ (j0.1 + 1) : Equiv.Perm (Fin (k + 1))) i))
          (Function.update
            (fun i ↦ r ((finRotate (k + 1) ^ (j0.1 + 1) : Equiv.Perm (Fin (k + 1))) i))
            (Fin.last k) 0) 0
          (Function.update
            (fun i ↦ τ ((finRotate (k + 1) ^ (j0.1 + 1) : Equiv.Perm (Fin (k + 1))) i))
            (Fin.last k) 0) (r j0) (τ j0)) := by
      simp only [cyclicChainTrace, j0, cyclicPushOp, hrl]
    rw [heq]
    simpa only [neg_div, e] using hCfun j0 _ hj0_pos hj0_le1
  have hC_le : Cfun j0 ≤ ∑ j : Fin (k + 1), Cfun j :=
    Finset.single_le_sum (fun j _ ↦ hCfun0 j) (Finset.mem_univ j0)
  have hsum_pow_nonneg : 0 ≤ (∑ i : Fin (k + 1), τ i) ^ (-e) := Real.rpow_nonneg hsum.le _
  have hkn_nonneg : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ e := Real.rpow_nonneg (by positivity) _
  have hstep1 : ‖cyclicChainTrace S b lam X r τ‖ ≤
      Cfun j0 * (((k + 1 : ℕ) : ℝ) ^ e * (∑ i : Fin (k + 1), τ i) ^ (-e)) :=
    htrace_le.trans (mul_le_mul_of_nonneg_left hpow_le (hCfun0 j0))
  have hstep2 : Cfun j0 * (((k + 1 : ℕ) : ℝ) ^ e * (∑ i : Fin (k + 1), τ i) ^ (-e)) ≤
      (∑ j : Fin (k + 1), Cfun j) * (((k + 1 : ℕ) : ℝ) ^ e * (∑ i : Fin (k + 1), τ i) ^ (-e)) :=
    mul_le_mul_of_nonneg_right hC_le (mul_nonneg hkn_nonneg hsum_pow_nonneg)
  simpa only [neg_div, e, mul_assoc] using hstep1.trans hstep2

/-! ### Algebraic Transfer Identities for `cyclicChainTrace` -/

theorem cyclicChainTrace_zero_dim {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {X : Fin 1 → (H →L[ℂ] H)} (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin 1 → ℕ) {τ : Fin 1 → ℝ} (hτ : 0 < τ 0) :
    cyclicChainTrace S b lam X r τ =
      hilbertTrace (X 0 * absDiracPowHeat b lam (r 0) (τ 0)) := by
  have hpos : ∀ i : Fin 1, 0 < τ i := fun i ↦ by rw [Subsingleton.elim i 0]; exact hτ
  rw [cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hX r hpos,
    powHeatChain_succ, powHeatChain_zero, mul_one,
    powHeatFactor_eq_absDiracPowHeat b lam (r 0) hτ]

private lemma isTraceClass_powHeatChain_of_pos {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 < τ i) :
    IsTraceClass (powHeatChain b lam X r τ) := by
  rw [powHeatChain_succ, powHeatFactor_eq_absDiracPowHeat b lam (r 0) (hτ 0)]
  exact isTraceClass_mul_right
    (isTraceClass_mul_left _ (isTraceClass_absDiracPowHeat b lam hfin hs hsumm (r 0) (hτ 0))) _

private lemma powHeatChain_update_zero {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (τ : Fin k → ℝ) (j : Fin k),
      powHeatChain b lam (Function.update X j 0) r τ = 0
  | 0, _, _, _, j => Fin.elim0 j
  | k + 1, X, r, τ, j => by
      cases j using Fin.cases with
      | zero => simp [powHeatChain_succ]
      | succ j' =>
          rw [powHeatChain_succ, Function.update_of_ne (Fin.succ_ne_zero j').symm]
          have hu : (fun i : Fin k ↦ Function.update X j'.succ 0 i.succ) =
              Function.update (fun i : Fin k ↦ X i.succ) j' 0 := by
            ext i
            by_cases hi : i = j'
            · subst hi; simp
            · simp [Function.update_of_ne hi,
                Function.update_of_ne ((Fin.succ_injective _).ne hi)]
          rw [hu, powHeatChain_update_zero b lam (fun i ↦ X i.succ), mul_zero]

private lemma powHeatChain_update_add {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (τ : Fin k → ℝ) (j : Fin k)
      (A₁ A₂ : H →L[ℂ] H),
      powHeatChain b lam (Function.update X j (A₁ + A₂)) r τ =
        powHeatChain b lam (Function.update X j A₁) r τ +
          powHeatChain b lam (Function.update X j A₂) r τ
  | 0, _, _, _, j, _, _ => Fin.elim0 j
  | k + 1, X, r, τ, j, A₁, A₂ => by
      cases j using Fin.cases with
      | zero =>
          simp only [powHeatChain_succ, Function.update_self]
          have hrest : ∀ B : H →L[ℂ] H,
              (fun i : Fin k ↦ Function.update X 0 B i.succ) = fun i ↦ X i.succ := fun B ↦
            funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
          simp only [hrest, add_mul]
      | succ j' =>
          simp only [powHeatChain_succ, Function.update_of_ne (Fin.succ_ne_zero j').symm]
          have hu : ∀ B : H →L[ℂ] H,
              (fun i : Fin k ↦ Function.update X j'.succ B i.succ) =
                Function.update (fun i : Fin k ↦ X i.succ) j' B := fun B ↦ by
            ext i
            by_cases hi : i = j'
            · subst hi; simp
            · simp [Function.update_of_ne hi,
                Function.update_of_ne ((Fin.succ_injective _).ne hi)]
          simp only [hu]
          rw [powHeatChain_update_add b lam (fun i ↦ X i.succ), mul_add]

private lemma powHeatChain_update_smul {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ∀ {k : ℕ} (X : Fin k → (H →L[ℂ] H)) (r : Fin k → ℕ) (τ : Fin k → ℝ) (j : Fin k)
      (c : ℂ) (B : H →L[ℂ] H),
      powHeatChain b lam (Function.update X j (c • B)) r τ =
        c • powHeatChain b lam (Function.update X j B) r τ
  | 0, _, _, _, j, _, _ => Fin.elim0 j
  | k + 1, X, r, τ, j, c, B => by
      cases j using Fin.cases with
      | zero =>
          simp only [powHeatChain_succ, Function.update_self]
          have hrest : ∀ C : H →L[ℂ] H,
              (fun i : Fin k ↦ Function.update X 0 C i.succ) = fun i ↦ X i.succ := fun C ↦
            funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
          simp only [hrest, smul_mul_assoc]
      | succ j' =>
          simp only [powHeatChain_succ, Function.update_of_ne (Fin.succ_ne_zero j').symm]
          have hu : ∀ C : H →L[ℂ] H,
              (fun i : Fin k ↦ Function.update X j'.succ C i.succ) =
                Function.update (fun i : Fin k ↦ X i.succ) j' C := fun C ↦ by
            ext i
            by_cases hi : i = j'
            · subst hi; simp
            · simp [Function.update_of_ne hi,
                Function.update_of_ne ((Fin.succ_injective _).ne hi)]
          simp only [hu]
          rw [powHeatChain_update_smul b lam (fun i ↦ X i.succ), mul_smul_comm]

theorem cyclicChainTrace_update_zero {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) (j : Fin (k + 1)) :
    cyclicChainTrace S b lam (Function.update X j 0) r τ = 0 := by
  have hX0 : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
      (Function.update X j 0 i) := fun i ↦ by
    by_cases hi : i = j
    · subst hi
      simpa using isSmoothFor_smul (0 : ℂ) (isSmoothFor_one (PaperLib.SpectralTriple.absDirac S))
    · rw [Function.update_of_ne hi]; exact hX i
  have ht := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX0 r hτ hsum
  have h0 : (fun ε : ℝ ↦
      hilbertTrace (powHeatChain b lam (Function.update X j 0) r (fun i ↦ τ i + ε))) =
      fun _ ↦ 0 := funext fun ε ↦ by
    rw [powHeatChain_update_zero, hilbertTrace_zero]
  rw [h0] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem cyclicChainTrace_update_add {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) (j : Fin (k + 1))
    {A₁ A₂ : H →L[ℂ] H} (hA₁ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A₁)
    (hA₂ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) A₂) :
    cyclicChainTrace S b lam (Function.update X j (A₁ + A₂)) r τ =
      cyclicChainTrace S b lam (Function.update X j A₁) r τ +
        cyclicChainTrace S b lam (Function.update X j A₂) r τ := by
  have hXu : ∀ {B : H →L[ℂ] H}, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B →
      ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X j B i) := fun hB i ↦ by
    by_cases hi : i = j
    · subst hi; simpa using hB
    · rw [Function.update_of_ne hi]; exact hX i
  have ht12 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm
    (hXu (isSmoothFor_add hA₁ hA₂)) r hτ hsum
  have ht1 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm (hXu hA₁) r hτ hsum
  have ht2 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm (hXu hA₂) r hτ hsum
  have hev : (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam (Function.update X j (A₁ + A₂)) r
      (fun i ↦ τ i + ε))) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam (Function.update X j A₁) r (fun i ↦ τ i + ε)) +
        hilbertTrace (powHeatChain b lam (Function.update X j A₂) r (fun i ↦ τ i + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hpos : ∀ i, 0 < τ i + ε := fun i ↦ by linarith [hτ i, Set.mem_Ioi.mp hε]
    rw [powHeatChain_update_add,
      hilbertTrace_add (isTraceClass_powHeatChain_of_pos b lam hfin hs hsumm _ r hpos)
        (isTraceClass_powHeatChain_of_pos b lam hfin hs hsumm _ r hpos)]
  exact tendsto_nhds_unique (ht12.congr' hev) (ht1.add ht2)

theorem cyclicChainTrace_update_smul {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (r : Fin (k + 1) → ℕ) {τ : Fin (k + 1) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 1), τ i) (j : Fin (k + 1)) (c : ℂ)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B) :
    cyclicChainTrace S b lam (Function.update X j (c • B)) r τ =
      c * cyclicChainTrace S b lam (Function.update X j B) r τ := by
  have hXu : ∀ {C : H →L[ℂ] H}, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) C →
      ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
        (Function.update X j C i) := fun hC i ↦ by
    by_cases hi : i = j
    · subst hi; simpa using hC
    · rw [Function.update_of_ne hi]; exact hX i
  have ht1 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm
    (hXu (isSmoothFor_smul c hB)) r hτ hsum
  have ht2 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm (hXu hB) r hτ hsum
  have heq : (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam (Function.update X j (c • B)) r
      (fun i ↦ τ i + ε))) =
      fun ε : ℝ ↦ c * hilbertTrace (powHeatChain b lam (Function.update X j B) r
        (fun i ↦ τ i + ε)) := funext fun ε ↦ by
    rw [powHeatChain_update_smul, hilbertTrace_smul]
  rw [heq] at ht1
  exact tendsto_nhds_unique ht1 (tendsto_const_nhds.mul ht2)

private lemma powHeatChain_mul_left_head {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {k : ℕ} (B : H →L[ℂ] H) (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ)
    (τ : Fin (k + 1) → ℝ) :
    B * powHeatChain b lam X r τ =
      powHeatChain b lam (Function.update X 0 (B * X 0)) r τ := by
  rw [powHeatChain_succ, powHeatChain_succ, Function.update_self]
  have hrest : (fun i : Fin k ↦ Function.update X 0 (B * X 0) i.succ) = fun i ↦ X i.succ :=
    funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
  rw [hrest]; simp only [mul_assoc]

private lemma powHeatChain_mul_right_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {k : ℕ} (X : Fin (k + 1) → (H →L[ℂ] H)) (r : Fin (k + 1) → ℕ) (τ : Fin (k + 1) → ℝ)
    (hlast : 0 < τ (Fin.last k)) {t : ℝ} (ht : 0 < t) :
    powHeatChain b lam X r τ * heatOp b lam t =
      powHeatChain b lam X r (Function.update τ (Fin.last k) (τ (Fin.last k) + t)) := by
  rw [← powHeatChain_update_last_mul b lam X r τ, mul_assoc,
    powHeatFactor_eq_absDiracPowHeat b lam (r (Fin.last k)) hlast,
    absDiracPowHeat_mul_heatOp b lam (r (Fin.last k)) hlast ht.le,
    ← powHeatFactor_eq_absDiracPowHeat b lam (r (Fin.last k)) (by linarith)]
  have h1 := powHeatChain_update_last_mul b lam X r
    (Function.update τ (Fin.last k) (τ (Fin.last k) + t))
  simpa only [Function.update_idem, Function.update_self] using h1

/-- Fusing a zero-time, zero-degree head slot `r 0 = 0, τ 0 = 0` into `X 0 * X 1`. -/
theorem cyclicChainTrace_fuse_zero_head {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 2) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {r : Fin (k + 2) → ℕ} (hr0 : r 0 = 0) {τ : Fin (k + 2) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hτ0 : τ 0 = 0) (hsum : 0 < ∑ i : Fin (k + 2), τ i) :
    cyclicChainTrace S b lam X r τ =
      cyclicChainTrace S b lam
        (Function.update (fun i : Fin (k + 1) ↦ X i.succ) 0 (X 0 * X 1))
        (fun i : Fin (k + 1) ↦ r i.succ) (fun i : Fin (k + 1) ↦ τ i.succ) := by
  let X' : Fin (k + 1) → (H →L[ℂ] H) :=
    Function.update (fun i : Fin (k + 1) ↦ X i.succ) 0 (X 0 * X 1)
  have hX' : ∀ i : Fin (k + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X' i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [X'] using isSmoothFor_mul (hX 0) (hX 1)
    · simpa [X', Function.update_of_ne hi] using hX i.succ
  have hsum_tail : 0 < ∑ i : Fin (k + 1), τ i.succ := by
    rw [Fin.sum_univ_succ, hτ0, zero_add] at hsum; exact hsum
  let g₁ : ℝ → Fin (k + 2) → ℝ := fun ε ↦ Fin.cons 0 (fun i : Fin (k + 1) ↦ τ i.succ + ε)
  let g₂ : ℝ → Fin (k + 1) → ℝ := fun ε i ↦ τ i.succ + ε
  have hg₁_cont : Continuous g₁ := continuous_pi fun i ↦ by
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact continuous_const.add continuous_id
  have hg₂_cont : Continuous g₂ := continuous_pi fun i ↦ continuous_const.add continuous_id
  have hg₁_maps : Set.MapsTo g₁ (Set.Ici (0 : ℝ))
      {v : Fin (k + 2) → ℝ | (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i} := by
    intro ε hε
    have hε0 : 0 ≤ ε := Set.mem_Ici.mp hε
    refine ⟨fun i ↦ ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simp [g₁]
      | succ j => simp only [g₁, Fin.cons_succ]; linarith [hτ j.succ]
    · rw [Fin.sum_univ_succ]
      simp only [g₁, Fin.cons_zero, Fin.cons_succ, zero_add]
      have hle : ∑ i : Fin (k + 1), τ i.succ ≤ ∑ i : Fin (k + 1), (τ i.succ + ε) :=
        Finset.sum_le_sum fun i _ ↦ by linarith
      linarith
  have hg₂_maps : Set.MapsTo g₂ (Set.Ici (0 : ℝ))
      {v : Fin (k + 1) → ℝ | (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i} := by
    intro ε hε
    have hε0 : 0 ≤ ε := Set.mem_Ici.mp hε
    refine ⟨fun i ↦ by dsimp [g₂]; linarith [hτ i.succ], ?_⟩
    have hle : ∑ i : Fin (k + 1), τ i.succ ≤ ∑ i : Fin (k + 1), (τ i.succ + ε) :=
      Finset.sum_le_sum fun i _ ↦ by linarith
    linarith
  have ht1 : Tendsto (fun ε ↦ cyclicChainTrace S b lam X r (g₁ ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (cyclicChainTrace S b lam X r τ)) := by
    have hc := (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX r).comp
      hg₁_cont.continuousOn hg₁_maps
    have h0 := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hg10 : g₁ 0 = τ := by
      ext i; cases i using Fin.cases with
      | zero => simp [g₁, hτ0]
      | succ j => simp [g₁]
    simpa only [Function.comp_def, hg10] using h0
  have ht2 : Tendsto (fun ε ↦ cyclicChainTrace S b lam X' (fun i ↦ r i.succ) (g₂ ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0)
      (𝓝 (cyclicChainTrace S b lam X' (fun i ↦ r i.succ) (fun i ↦ τ i.succ))) := by
    have hc := (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX'
      (fun i ↦ r i.succ)).comp hg₂_cont.continuousOn hg₂_maps
    have h0 := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hg20 : g₂ 0 = fun i ↦ τ i.succ := by ext i; simp [g₂]
    simpa only [Function.comp_def, hg20] using h0
  have hev : (fun ε ↦ cyclicChainTrace S b lam X r (g₁ ε)) =ᶠ[𝓝[Set.Ioi (0 : ℝ)] 0]
      fun ε ↦ cyclicChainTrace S b lam X' (fun i ↦ r i.succ) (g₂ ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := Set.mem_Ioi.mp hε
    have hg1_nn : ∀ i, 0 ≤ g₁ ε i := (hg₁_maps (Set.mem_Ici.mpr hεpos.le)).1
    have hg1_last : 0 < g₁ ε (Fin.last (k + 1)) := by
      rw [← Fin.succ_last]
      dsimp only [g₁]
      rw [Fin.cons_succ]
      linarith [hτ (Fin.last k).succ]
    have hg2_pos : ∀ i, 0 < g₂ ε i := fun i ↦ by dsimp [g₂]; linarith [hτ i.succ]
    rw [cyclicChainTrace_eq_cyclicPushOp S b lam heig hfin hs hsumm hX r hg1_nn hg1_last,
      cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hX' (fun i ↦ r i.succ) hg2_pos]
    have hcond : ∀ i : Fin (k + 2),
        0 ≤ Function.update (g₁ ε) (Fin.last (k + 1)) 0 i ∧
          (Function.update r (Fin.last (k + 1)) 0 i = 0 ∨
            0 < Function.update (g₁ ε) (Fin.last (k + 1)) 0 i) := by
      intro i
      by_cases hi : i = Fin.last (k + 1)
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        cases i using Fin.cases with
        | zero => exact ⟨le_rfl, Or.inl hr0⟩
        | succ j =>
            refine ⟨by simp only [g₁, Fin.cons_succ]; linarith [hτ j.succ],
              Or.inr (by simp only [g₁, Fin.cons_succ]; linarith [hτ j.succ])⟩
    have hpush := powHeatChain_mul_absDiracPowHeat_eq_pushAll S b lam heig hX hcond
      (r (Fin.last (k + 1))) hg1_last
    rw [cyclicPushOp, ← hpush,
      ← powHeatFactor_eq_absDiracPowHeat b lam (r (Fin.last (k + 1))) hg1_last,
      powHeatChain_update_last_mul]
    congr 1
    rw [powHeatChain_succ]
    have hf0 : powHeatFactor b lam (r 0) (g₁ ε 0) = 1 := by
      simp [hr0, g₁]
    have htail_g1 : (fun i : Fin (k + 1) ↦ g₁ ε i.succ) = g₂ ε := rfl
    rw [hf0, mul_one, htail_g1, powHeatChain_mul_left_head]
    rfl
  exact tendsto_nhds_unique (ht1.congr' hev) ht2

/-- Fusing a head operator `X 0` that commutes with `heatOp b lam t` (`t > 0`) and has `r 0 = 0`
into `(X 0 * X 1)` while adding `τ 0` to the final heat time `τ (Fin.last (k + 1))`. -/
theorem cyclicChainTrace_fuse_head_comm {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {k : ℕ} {X : Fin (k + 2) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    (hcomm : ∀ {t : ℝ}, 0 < t → X 0 * heatOp b lam t = heatOp b lam t * X 0)
    {r : Fin (k + 2) → ℕ} (hr0 : r 0 = 0) {τ : Fin (k + 2) → ℝ} (hτ : ∀ i, 0 ≤ τ i)
    (hsum : 0 < ∑ i : Fin (k + 2), τ i) :
    cyclicChainTrace S b lam X r τ =
      cyclicChainTrace S b lam
        (Function.update (fun i : Fin (k + 1) ↦ X i.succ) 0 (X 0 * X 1))
        (fun i : Fin (k + 1) ↦ r i.succ)
        (Function.update (fun i : Fin (k + 1) ↦ τ i.succ) (Fin.last k)
          (τ (Fin.last (k + 1)) + τ 0)) := by
  let X' : Fin (k + 1) → (H →L[ℂ] H) :=
    Function.update (fun i : Fin (k + 1) ↦ X i.succ) 0 (X 0 * X 1)
  have hX' : ∀ i : Fin (k + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X' i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simpa [X'] using isSmoothFor_mul (hX 0) (hX 1)
    · simpa [X', Function.update_of_ne hi] using hX i.succ
  let τ' : Fin (k + 1) → ℝ :=
    Function.update (fun i : Fin (k + 1) ↦ τ i.succ) (Fin.last k) (τ (Fin.last (k + 1)) + τ 0)
  have hsum_eq : ∀ u : Fin (k + 2) → ℝ,
      ∑ i : Fin (k + 1),
        Function.update (fun i : Fin (k + 1) ↦ u i.succ) (Fin.last k)
          (u (Fin.last (k + 1)) + u 0) i = ∑ i : Fin (k + 2), u i := by
    intro u
    rw [Fin.sum_univ_castSucc, Function.update_self]
    have hcast : ∑ i : Fin k,
        Function.update (fun i : Fin (k + 1) ↦ u i.succ) (Fin.last k)
          (u (Fin.last (k + 1)) + u 0) i.castSucc = ∑ i : Fin k, u i.succ.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
      rfl
    rw [hcast, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hsucc_last : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    rw [hsucc_last]
    have hsc : ∑ i : Fin k, u i.castSucc.succ = ∑ i : Fin k, u i.succ.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hsc]; ring
  let g₂ : ℝ → Fin (k + 1) → ℝ := fun ε ↦
    Function.update (fun i : Fin (k + 1) ↦ τ i.succ + ε) (Fin.last k)
      ((τ (Fin.last (k + 1)) + ε) + (τ 0 + ε))
  have hg₂_cont : Continuous g₂ := continuous_pi fun i ↦ by
    by_cases hi : i = Fin.last k
    · subst hi
      simp only [g₂, Function.update_self]
      exact (continuous_const.add continuous_id).add (continuous_const.add continuous_id)
    · simp only [g₂, Function.update_of_ne hi]
      exact continuous_const.add continuous_id
  have hg₂_maps : Set.MapsTo g₂ (Set.Ici (0 : ℝ))
      {v : Fin (k + 1) → ℝ | (∀ i, 0 ≤ v i) ∧ 0 < ∑ i, v i} := by
    intro ε hε
    have hε0 : 0 ≤ ε := Set.mem_Ici.mp hε
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i = Fin.last k
      · subst hi; simp only [g₂, Function.update_self]; linarith [hτ (Fin.last (k + 1)), hτ 0]
      · simp only [g₂, Function.update_of_ne hi]; linarith [hτ i.succ]
    · have hs := hsum_eq (fun i ↦ τ i + ε)
      dsimp only [g₂]
      rw [hs]
      have hle : ∑ i : Fin (k + 2), τ i ≤ ∑ i : Fin (k + 2), (τ i + ε) :=
        Finset.sum_le_sum fun i _ ↦ by linarith
      linarith
  have ht1 := tendsto_powHeatChain_cyclicChainTrace S b lam heig hfin hs hsumm hX r hτ hsum
  have ht2 : Tendsto (fun ε ↦ cyclicChainTrace S b lam X' (fun i ↦ r i.succ) (g₂ ε))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (cyclicChainTrace S b lam X' (fun i ↦ r i.succ) τ')) := by
    have hc := (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX'
      (fun i ↦ r i.succ)).comp hg₂_cont.continuousOn hg₂_maps
    have h0 := (hc 0 (Set.mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hg20 : g₂ 0 = τ' := by
      ext i; by_cases hi : i = Fin.last k
      · subst hi; simp [g₂, τ']
      · simp [g₂, τ', Function.update_of_ne hi]
    simpa only [Function.comp_def, hg20] using h0
  have hev : (fun ε : ℝ ↦ hilbertTrace (powHeatChain b lam X r (fun i ↦ τ i + ε))) =ᶠ[
      𝓝[Set.Ioi (0 : ℝ)] 0]
      fun ε ↦ cyclicChainTrace S b lam X' (fun i ↦ r i.succ) (g₂ ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := Set.mem_Ioi.mp hε
    have hpos : ∀ i, 0 < τ i + ε := fun i ↦ by linarith [hτ i]
    have hg2_pos : ∀ i, 0 < g₂ ε i := fun i ↦ by
      by_cases hi : i = Fin.last k
      · subst hi; simp only [g₂, Function.update_self]; linarith [hτ (Fin.last (k + 1)), hτ 0]
      · simp only [g₂, Function.update_of_ne hi]; linarith [hτ i.succ]
    rw [cyclicChainTrace_eq_powHeatChain S b lam heig hfin hs hsumm hX' (fun i ↦ r i.succ) hg2_pos]
    rw [powHeatChain_succ,
      powHeatFactor_eq_absDiracPowHeat b lam (r 0) (hpos 0), hr0,
      absDiracPowHeat_zero_pow b lam (hpos 0), hcomm (hpos 0), mul_assoc]
    have htc := isTraceClass_heatOp b lam hfin hs hsumm (hpos 0)
    rw [hilbertTrace_mul_comm (heatOp b lam (τ 0 + ε))
      (isTraceClass_mul_left _ (isTraceClass_powHeatChain_of_pos b lam hfin hs hsumm
        (fun i ↦ X i.succ) (fun i ↦ r i.succ) (fun i ↦ hpos i.succ)))]
    rw [powHeatChain_mul_left_head,
      show Function.update (fun i : Fin (k + 1) ↦ X i.succ) 0 (X 0 * X (Fin.succ 0)) = X' from by
        simp [X', Fin.succ_zero_eq_one],
      powHeatChain_mul_right_heatOp b lam X' (fun i ↦ r i.succ) (fun i ↦ τ i.succ + ε)
        (hpos (Fin.last k).succ) (hpos 0)]
    have hsl : (Fin.last k).succ = Fin.last (k + 1) := Fin.succ_last k
    simp only [g₂, hsl]
  exact tendsto_nhds_unique (ht1.congr' hev) ht2

end TraceFunctionalAndCyclicity

end ConnesMoscovici
end TauCeti
