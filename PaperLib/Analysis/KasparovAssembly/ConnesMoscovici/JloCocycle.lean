/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.JloBracket
public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.JloMellin
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis

/-!
# Even JLO `(b, B)`-Cocycle Identity and Connes–Moscovici Local Residue Cocycle

Proves the finite-temperature even JLO `(b, B)`-cocycle identity
`b ψ_{2q}^t + B ψ_{2q+2}^t = 0` for every unital even regular spectral triple `E`, and transfers
multilinearity, normalization, and `(b + B)`-closedness through the truncated Mellin residue
calculus (`JloMellin`) to prove `exists_connesMoscovici_cocycle` (Part 1 of the Connes–Moscovici
local index theorem).
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp BigOperators

namespace TauCeti
namespace ConnesMoscovici

/-! ### 1. The Finite-Temperature Even JLO `(b, B)`-Cocycle -/

section JloCochainMixedCocycle

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-temperature even JLO multilinear cochain `ψ_{2q}^t : A^{⊗(2q+1)} → ℂ`. -/
def jloMultilinear {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin (2 * q + 1) ↦ A) ℂ where
  toFun := jloCochain E b lam t q
  map_update_add' := by
    intro dec m i x y
    obtain rfl := Subsingleton.elim dec (instDecidableEqFin (2 * q + 1))
    let S := E.toSpectralTriple
    have hγ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
      isSmoothFor_grading E b lam heig
    have hX : ∀ (a : Fin (2 * q + 1) → A) (k : Fin (2 * q + 1)),
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S) ((Fin.cons (E.grading * E.rep (a 0))
          (fun l : Fin (2 * q) ↦ S.commutator (a l.succ)) :
            Fin (2 * q + 1) → (H →L[ℂ] H)) k) := fun a k ↦
      Fin.cases (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1)
        (fun l ↦ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a l.succ)).2) k
    simp only [jloCochain_def]
    rw [← mul_add]
    congr 1
    let X : Fin (2 * q + 1) → (H →L[ℂ] H) :=
      Fin.cons (E.grading * E.rep (m 0)) (fun l : Fin (2 * q) ↦ S.commutator (m l.succ))
    cases i using Fin.cases with
    | zero =>
        have hu : ∀ z : A, (Fin.cons (E.grading * E.rep (Function.update m 0 z 0))
            (fun l : Fin (2 * q) ↦ S.commutator (Function.update m 0 z l.succ)) :
              Fin (2 * q + 1) → (H →L[ℂ] H)) =
            Function.update X 0 (E.grading * E.rep z) := fun z ↦ by
          ext k; cases k using Fin.cases with
          | zero => simp [X]
          | succ l => simp [X]
        rw [hu (x + y), hu x, hu y, map_add, mul_add]
        exact jloBracket_update_add S b lam heig hfin hs hsumm (hX m) 0
          (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg x).1)
          (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg y).1) ht
    | succ i' =>
        have hu : ∀ z : A, (Fin.cons (E.grading * E.rep (Function.update m i'.succ z 0))
            (fun l : Fin (2 * q) ↦ S.commutator (Function.update m i'.succ z l.succ)) :
              Fin (2 * q + 1) → (H →L[ℂ] H)) =
            Function.update X i'.succ (S.commutator z) := fun z ↦ by
          ext k; cases k using Fin.cases with
          | zero => simp [X, Function.update_of_ne (Fin.succ_ne_zero i').symm]
          | succ l =>
              by_cases hl : l = i'
              · subst hl; simp [X]
              · simp [X, Function.update_of_ne ((Fin.succ_injective _).ne hl)]
        rw [hu (x + y), hu x, hu y, S.commutator_add]
        exact jloBracket_update_add S b lam heig hfin hs hsumm (hX m) i'.succ
          ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg x).2
          ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg y).2 ht
  map_update_smul' := by
    intro dec m i c x
    obtain rfl := Subsingleton.elim dec (instDecidableEqFin (2 * q + 1))
    let S := E.toSpectralTriple
    have hγ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
      isSmoothFor_grading E b lam heig
    have hX : ∀ (a : Fin (2 * q + 1) → A) (k : Fin (2 * q + 1)),
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S) ((Fin.cons (E.grading * E.rep (a 0))
          (fun l : Fin (2 * q) ↦ S.commutator (a l.succ)) :
            Fin (2 * q + 1) → (H →L[ℂ] H)) k) := fun a k ↦
      Fin.cases (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1)
        (fun l ↦ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a l.succ)).2) k
    simp only [jloCochain_def, RingHom.id_apply, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    let X : Fin (2 * q + 1) → (H →L[ℂ] H) :=
      Fin.cons (E.grading * E.rep (m 0)) (fun l : Fin (2 * q) ↦ S.commutator (m l.succ))
    cases i using Fin.cases with
    | zero =>
        have hu : ∀ z : A, (Fin.cons (E.grading * E.rep (Function.update m 0 z 0))
            (fun l : Fin (2 * q) ↦ S.commutator (Function.update m 0 z l.succ)) :
              Fin (2 * q + 1) → (H →L[ℂ] H)) =
            Function.update X 0 (E.grading * E.rep z) := fun z ↦ by
          ext k; cases k using Fin.cases with
          | zero => simp [X]
          | succ l => simp [X]
        rw [hu (c • x), hu x, map_smul, mul_smul_comm]
        exact jloBracket_update_smul S b lam heig hfin hs hsumm (hX m) 0 c
          (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg x).1) ht
    | succ i' =>
        have hu : ∀ z : A, (Fin.cons (E.grading * E.rep (Function.update m i'.succ z 0))
            (fun l : Fin (2 * q) ↦ S.commutator (Function.update m i'.succ z l.succ)) :
              Fin (2 * q + 1) → (H →L[ℂ] H)) =
            Function.update X i'.succ (S.commutator z) := fun z ↦ by
          ext k; cases k using Fin.cases with
          | zero => simp [X, Function.update_of_ne (Fin.succ_ne_zero i').symm]
          | succ l =>
              by_cases hl : l = i'
              · subst hl; simp [X]
              · simp [X, Function.update_of_ne ((Fin.succ_injective _).ne hl)]
        rw [hu (c • x), hu x, S.commutator_smul]
        exact jloBracket_update_smul S b lam heig hfin hs hsumm (hX m) i'.succ c
          ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg x).2 ht

@[simp] theorem jloMultilinear_apply {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) (a : Fin (2 * q + 1) → A) :
    jloMultilinear E hreg b lam heig hfin hs hsumm ht q a = jloCochain E b lam t q a := by
  rw [jloMultilinear]; rfl

theorem commutator_one_eq_zero (S : SpectralTriple A H) (h1 : S.rep 1 = 1) :
    S.commutator 1 = 0 := by
  rw [SpectralTriple.commutator_def,
    LinearPMap.commutatorCLM_congr S.dense_domain (S.isOperatorLipschitz_rep 1)
      (LinearPMap.IsOperatorLipschitz.one S.dirac) h1,
    S.dirac.commutatorCLM_one]

/-- Every unital (`E.rep 1 = 1`) even JLO cochain is normalized. -/
theorem jloMultilinear_mem_normalizedHochschildCochains {κ : Type*} (E : EvenSpectralTriple A H)
    (h1 : E.rep 1 = 1) (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) :
    jloMultilinear E hreg b lam heig hfin hs hsumm ht q ∈
      normalizedHochschildCochains ℂ A ℂ (2 * q) := by
  rw [mem_normalizedHochschildCochains_iff]
  intro a i hi ha
  rw [jloMultilinear_apply, jloCochain_def]
  let S := E.toSpectralTriple
  have hγ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
    isSmoothFor_grading E b lam heig
  let X : Fin (2 * q + 1) → (H →L[ℂ] H) :=
    Fin.cons (E.grading * E.rep (a 0)) (fun l : Fin (2 * q) ↦ S.commutator (a l.succ))
  have hX : ∀ k, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X k) := fun k ↦
    Fin.cases (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1)
      (fun l ↦ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a l.succ)).2) k
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
  have hXj0 : X j.succ = 0 := by
    simp only [X, Fin.cons_succ, ha, commutator_one_eq_zero S h1]
  have hupd : X = Function.update X j.succ 0 := by
    ext k; by_cases hk : k = j.succ
    · rw [hk, Function.update_self, hXj0]
    · simp [Function.update_of_ne hk]
  change (t : ℂ) ^ q * jloBracket S b lam X t = 0
  rw [hupd, jloBracket_update_zero S b lam heig hfin hs hsumm hX j.succ ht, mul_zero]

private lemma alternating_telescoping_sum {n : ℕ} (f : Fin (n + 2) → ℂ) :
    ∑ j : Fin (n + 1), (-1 : ℂ) ^ j.1 * (f j.castSucc + f j.succ) =
      f 0 + (-1 : ℂ) ^ n * f (Fin.last (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hcs : ∀ i : Fin (n + 1), i.castSucc.succ = i.succ.castSucc := fun _ ↦ Fin.ext rfl
      simp_rw [Fin.val_castSucc, hcs]
      rw [ih (fun i ↦ f i.castSucc)]
      simp only [Fin.castSucc_zero, Fin.val_last, Fin.succ_last]
      rw [pow_succ, mul_neg_one]
      ring

/-- **Hochschild coboundary of the even JLO cochain**:
`(b ψ_{2q}^t)(a₀, …, a_{2q+1}) = -t^{q+1} ⟨γ [D, a₀], [D, a₁], …, [D, a_{2q+1}]⟩_t`. -/
theorem hochschildCoboundary_jloMultilinear {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) (a : Fin (2 * q + 2) → A) :
    hochschildCoboundary ℂ A ℂ (2 * q) (jloMultilinear E hreg b lam heig hfin hs hsumm ht q) a =
      -((t : ℂ) ^ (q + 1) *
        jloBracket E.toSpectralTriple b lam
          (Fin.cons (E.grading * E.toSpectralTriple.commutator (a 0))
            (fun i : Fin (2 * q + 1) ↦ E.toSpectralTriple.commutator (a i.succ))) t) := by
  let S := E.toSpectralTriple
  have hγ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
    isSmoothFor_grading E b lam heig
  let U : Fin (2 * q + 2) → (H →L[ℂ] H) :=
    Fin.cons (E.grading * E.rep (a 0)) (fun i : Fin (2 * q + 1) ↦ S.commutator (a i.succ))
  have hU : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (U i) := fun i ↦
    Fin.cases (isSmoothFor_mul hγ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1)
      (fun l ↦ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a l.succ)).2) i
  let R : Fin (2 * q + 1) → ℂ := fun j ↦
    jloBracket S b lam
      (Function.update (Fin.removeNth j.succ U) j (Fin.removeNth j.succ U j * E.rep (a j.succ))) t
  let L : Fin (2 * q + 1) → ℂ := fun j ↦
    jloBracket S b lam
      (Function.update (Fin.removeNth j.succ U) (finRotate (2 * q + 1) j)
        (E.rep (a j.succ) * Fin.removeNth j.succ U (finRotate (2 * q + 1) j))) t
  have hR0 : jloBracket S b lam
      (Fin.cons (E.grading * E.rep (Fin.contractNth (0 : Fin (2 * q + 1)).castSucc (· * ·) a 0))
        (fun l : Fin (2 * q) ↦
          S.commutator (Fin.contractNth (0 : Fin (2 * q + 1)).castSucc (· * ·) a l.succ))) t =
      R 0 := by
    dsimp only [R]
    congr 1; ext k
    cases k using Fin.cases with
    | zero =>
        rw [Fin.cons_zero, Function.update_self,
          Fin.contractNth_apply_of_eq _ _ _ _ rfl, map_mul, Fin.castSucc_zero]
        have hrem0 : Fin.removeNth (0 : Fin (2 * q + 1)).succ U 0 = E.grading * E.rep (a 0) := by
          simp [Fin.removeNth, Fin.succAbove, U]
        rw [hrem0, mul_assoc]
    | succ l =>
        rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero l)]
        have hgt : ((0 : Fin (2 * q + 1)).castSucc : ℕ) < (l.succ : ℕ) := by simp
        rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt]
        simp only [Fin.removeNth, U]
        have hge : (0 : Fin (2 * q + 1)).succ.succAbove l.succ = l.succ.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)
        rw [hge, Fin.cons_succ]
  have hmid : ∀ i : Fin (2 * q),
      jloBracket S b lam
        (Fin.cons (E.grading * E.rep (Fin.contractNth i.succ.castSucc (· * ·) a 0))
          (fun l : Fin (2 * q) ↦
            S.commutator (Fin.contractNth i.succ.castSucc (· * ·) a l.succ))) t =
        R i.succ + L i.castSucc := by
    intro i
    let Xc : Fin (2 * q + 1) → (H →L[ℂ] H) :=
      Fin.cons (E.grading * E.rep (Fin.contractNth i.succ.castSucc (· * ·) a 0))
        (fun l : Fin (2 * q) ↦ S.commutator (Fin.contractNth i.succ.castSucc (· * ·) a l.succ))
    have hrem_eq : ∀ (k : Fin (2 * q + 1)), k ≠ i.succ →
        Fin.removeNth i.succ.succ U k = Xc k ∧ Fin.removeNth i.castSucc.succ U k = Xc k := by
      intro k hk
      cases k using Fin.cases with
      | zero =>
          have hlt1 : ((0 : Fin (2 * q + 1)) : ℕ) < (i.succ.castSucc : ℕ) := by simp
          simp only [Xc, Fin.cons_zero, Fin.contractNth_apply_of_lt _ _ _ _ hlt1, Fin.removeNth, U]
          have ha1 : i.succ.succ.succAbove 0 = 0 :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
          have ha2 : i.castSucc.succ.succAbove 0 = 0 :=
            Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)
          rw [ha1, ha2, Fin.cons_zero]
          exact ⟨rfl, rfl⟩
      | succ l =>
          have hli : l ≠ i := fun h ↦ hk (congrArg Fin.succ h)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hli) with hlt | hgt
          · have hlt' : (l.succ : ℕ) < (i.succ.castSucc : ℕ) := by simp [hlt]
            simp only [Xc, Fin.cons_succ, Fin.contractNth_apply_of_lt _ _ _ _ hlt',
              Fin.removeNth, U]
            have ha1 : i.succ.succ.succAbove l.succ = l.succ.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)
            have ha2 : i.castSucc.succ.succAbove l.succ = l.succ.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp; omega)
            rw [ha1, ha2]
            have hcs : l.succ.castSucc = l.castSucc.succ := Fin.ext rfl
            rw [hcs, Fin.cons_succ]
            exact ⟨rfl, rfl⟩
          · have hgt' : (i.succ.castSucc : ℕ) < (l.succ : ℕ) := by simp [hgt]
            simp only [Xc, Fin.cons_succ, Fin.contractNth_apply_of_gt _ _ _ _ hgt',
              Fin.removeNth, U]
            have ha1 : i.succ.succ.succAbove l.succ = l.succ.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
            have ha2 : i.castSucc.succ.succAbove l.succ = l.succ.succ :=
              Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)
            rw [ha1, ha2, Fin.cons_succ]
            exact ⟨rfl, rfl⟩
    have hXc_i : Xc i.succ = S.commutator (a i.succ.castSucc) * E.rep (a i.succ.succ) +
        E.rep (a i.succ.castSucc) * S.commutator (a i.succ.succ) := by
      simp only [Xc, Fin.cons_succ]
      rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl, S.commutator_mul]
    have hXc_upd : Xc = Function.update (Fin.removeNth i.succ.succ U) i.succ
        (S.commutator (a i.succ.castSucc) * E.rep (a i.succ.succ) +
          E.rep (a i.succ.castSucc) * S.commutator (a i.succ.succ)) := by
      ext k
      by_cases hk : k = i.succ
      · rw [hk, Function.update_self, hXc_i]
      · rw [Function.update_of_ne hk, (hrem_eq k hk).1]
    have hR_eq : Function.update (Fin.removeNth i.succ.succ U) i.succ
        (S.commutator (a i.succ.castSucc) * E.rep (a i.succ.succ)) =
        Function.update (Fin.removeNth i.succ.succ U) i.succ
          (Fin.removeNth i.succ.succ U i.succ * E.rep (a i.succ.succ)) := by
      congr 1
      have h1 : Fin.removeNth i.succ.succ U i.succ = S.commutator (a i.succ.castSucc) := by
        simp only [Fin.removeNth, U]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)]
        have hcs : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
        rw [hcs, Fin.cons_succ]
      rw [h1]
    have hL_eq : Function.update (Fin.removeNth i.succ.succ U) i.succ
        (E.rep (a i.succ.castSucc) * S.commutator (a i.succ.succ)) =
        Function.update (Fin.removeNth i.castSucc.succ U) (finRotate (2 * q + 1) i.castSucc)
          (E.rep (a i.castSucc.succ) *
            Fin.removeNth i.castSucc.succ U (finRotate (2 * q + 1) i.castSucc)) := by
      have hrot : finRotate (2 * q + 1) i.castSucc = i.succ :=
        Fin.ext (by rw [coe_finRotate, ite_eq_right (Fin.castSucc_ne_last i)]; rfl)
      rw [hrot]
      ext k
      by_cases hk : k = i.succ
      · rw [hk, Function.update_self, Function.update_self]
        have h1 : Fin.removeNth i.castSucc.succ U i.succ = S.commutator (a i.succ.succ) := by
          simp only [Fin.removeNth, U]
          rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)]
          rw [Fin.cons_succ]
        rw [h1, show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk,
          (hrem_eq k hk).1, (hrem_eq k hk).2]
    have hrem_sm : ∀ k,
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Fin.removeNth i.succ.succ U k) :=
      fun k ↦ by dsimp only [Fin.removeNth]; exact hU _
    change jloBracket S b lam Xc t = R i.succ + L i.castSucc
    rw [hXc_upd, jloBracket_update_add S b lam heig hfin hs hsumm hrem_sm i.succ
      (isSmoothFor_mul ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg _).2
        ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg _).1)
      (isSmoothFor_mul ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg _).1
        ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg _).2) ht,
      hR_eq, hL_eq]
  have hcyc : jloBracket S b lam
      (Fin.cons (E.grading * E.rep (a (Fin.last (2 * q + 1)) * a 0))
        (fun k : Fin (2 * q) ↦ S.commutator (a k.castSucc.succ))) t = L (Fin.last (2 * q)) := by
    dsimp only [L]
    congr 1; ext k
    rw [finRotate_last]
    cases k using Fin.cases with
    | zero =>
        rw [Fin.cons_zero, Function.update_self, map_mul, Fin.succ_last]
        have hrem0 : Fin.removeNth (Fin.last (2 * q + 1)) U 0 = E.grading * E.rep (a 0) := by
          simp only [Fin.removeNth, U]
          rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp), Fin.castSucc_zero,
            Fin.cons_zero]
        rw [hrem0, ← mul_assoc, ← mul_assoc,
          (E.commute_grading_rep (a (Fin.last (2 * q + 1)))).eq]
    | succ l =>
        rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero l), Fin.succ_last]
        simp only [Fin.removeNth, U]
        rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simp)]
        have hcs : l.succ.castSucc = l.castSucc.succ := Fin.ext rfl
        rw [hcs, Fin.cons_succ]
  rw [hochschildCoboundary_apply_eq_sum_contractNth_add]
  simp only [jloMultilinear_apply, jloCochain_def, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.castSucc_zero, Fin.cons_zero,
    Fin.cons_succ]
  simp only [Fin.castSucc_zero] at hR0
  have hsum_mid : ∑ x : Fin (2 * q), (-1 : ℂ) ^ (x.1 + 1) * ((t : ℂ) ^ q *
      jloBracket S b lam
        (Fin.cons (E.grading * E.rep (Fin.contractNth x.succ.castSucc (· * ·) a 0))
          (fun l : Fin (2 * q) ↦
            S.commutator (Fin.contractNth x.succ.castSucc (· * ·) a l.succ))) t) =
      (t : ℂ) ^ q * ∑ x : Fin (2 * q), (-1 : ℂ) ^ (x.1 + 1) * (R x.succ + L x.castSucc) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hmid x]; ring
  rw [show (E.toSpectralTriple : SpectralTriple A H) = S from rfl]
  rw [hR0, hsum_mid, hcyc]
  have hregroup : (t : ℂ) ^ q * R 0 +
      (t : ℂ) ^ q * ∑ x : Fin (2 * q), (-1 : ℂ) ^ (x.1 + 1) * (R x.succ + L x.castSucc) +
      (-1 : ℂ) ^ (2 * q + 1) * ((t : ℂ) ^ q * L (Fin.last (2 * q))) =
      (t : ℂ) ^ q * ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 * (R j - L j) := by
    have hsplit : ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 * (R j - L j) =
        ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 * R j -
        ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 * L j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, Fin.sum_univ_succ (f := fun j : Fin (2 * q + 1) ↦ (-1 : ℂ) ^ j.1 * R j),
      Fin.sum_univ_castSucc (f := fun j : Fin (2 * q + 1) ↦ (-1 : ℂ) ^ j.1 * L j)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    have hadd : ∑ x : Fin (2 * q), (-1 : ℂ) ^ (x.1 + 1) * (R x.succ + L x.castSucc) =
        ∑ x : Fin (2 * q), (-1 : ℂ) ^ (x.1 + 1) * R x.succ -
        ∑ x : Fin (2 * q), (-1 : ℂ) ^ x.1 * L x.castSucc := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ]; ring
    rw [hadd, pow_succ (a := (-1 : ℂ)) (n := 2 * q)]
    ring
  rw [hregroup]
  have hsplit_j : ∀ j : Fin (2 * q + 1),
      R j - L j = (t : ℂ) *
        (diracSlotBracket S b lam U j.castSucc t + diracSlotBracket S b lam U j.succ t) := fun j ↦
    jloBracket_split_slot S b lam heig hfin hs hsumm hU j (S.isOperatorLipschitz_rep (a j.succ))
      ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a j.succ)).1 rfl ht
  simp_rw [hsplit_j]
  have hfac : (t : ℂ) ^ q *
      ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 *
        ((t : ℂ) * (diracSlotBracket S b lam U j.castSucc t +
          diracSlotBracket S b lam U j.succ t)) =
      (t : ℂ) ^ (q + 1) *
        ∑ j : Fin (2 * q + 1), (-1 : ℂ) ^ j.1 *
          (diracSlotBracket S b lam U j.castSucc t + diracSlotBracket S b lam U j.succ t) := by
    rw [pow_succ, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, alternating_telescoping_sum (fun k ↦ diracSlotBracket S b lam U k t)]
  have heven : (-1 : ℂ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
  rw [heven, one_mul,
    diracSlotBracket_zero_add_last E b lam heig hfin hs hsumm
      (S.isOperatorLipschitz_rep (a 0)) ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1
      ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2
      (fun l ↦ ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a l.succ)).2) ht,
    mul_neg]
  rfl

/-- **Connes `B` operator on the even JLO cochain**:
`(B ψ_{2q+2}^t)(a₀, …, a_{2q+1}) = +t^{q+1} ⟨γ [D, a₀], [D, a₁], …, [D, a_{2q+1}]⟩_t`. -/
theorem connesB_jloMultilinear {κ : Type*} (E : EvenSpectralTriple A H)
    (h1 : E.rep 1 = 1) (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) (a : Fin (2 * q + 2) → A) :
    connesB ℂ A ℂ (2 * q + 1)
        (jloMultilinear E hreg b lam heig hfin hs hsumm ht (q + 1)) a =
      (t : ℂ) ^ (q + 1) *
        jloBracket E.toSpectralTriple b lam
          (Fin.cons (E.grading * E.toSpectralTriple.commutator (a 0))
            (fun i : Fin (2 * q + 1) ↦ E.toSpectralTriple.commutator (a i.succ))) t := by
  let S := E.toSpectralTriple
  let N : ℕ := 2 * q + 2
  have hγ : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) E.grading :=
    isSmoothFor_grading E b lam heig
  let Y : Fin N → (H →L[ℂ] H) := fun i ↦ S.commutator (a i)
  have hY : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i) := fun i ↦
    ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a i)).2
  have hYodd : ∀ i, E.grading * Y i = -(Y i * E.grading) := fun i ↦
    commutator_anticommute_grading E (a i)
  let Y0 : Fin N → (H →L[ℂ] H) := Function.update Y 0 (E.grading * Y 0)
  have hY0 : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y0 i) := fun i ↦ by
    dsimp only [Y0]
    by_cases hi : i = 0
    · rw [hi, Function.update_self]; exact isSmoothFor_mul hγ (hY 0)
    · rw [Function.update_of_ne hi]; exact hY i
  have hY0_cons : Y0 = Fin.cons (E.grading * S.commutator (a 0))
      (fun i : Fin (2 * q + 1) ↦ S.commutator (a i.succ)) := by
    ext i; cases i using Fin.cases with
    | zero => simp [Y0, Y]
    | succ l => simp [Y0, Y]
  have hnorm_q1 : jloMultilinear E hreg b lam heig hfin hs hsumm ht (q + 1) ∈
      normalizedHochschildCochains ℂ A ℂ (2 * q + 1 + 1) :=
    jloMultilinear_mem_normalizedHochschildCochains E h1 hreg b lam heig hfin hs hsumm ht (q + 1)
  rw [connesB_apply_of_mem_normalizedHochschildCochains (n := 2 * q + 1) hnorm_q1 a]
  have hterm : ∀ k ∈ Finset.range N,
      (-1 : ℤ) ^ ((2 * q + 1) * k) •
        jloMultilinear E hreg b lam heig hfin hs hsumm ht (q + 1)
          (Fin.cons 1 (a ∘ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm))) =
      (t : ℂ) ^ (q + 1) *
        simplexIntegral (2 * q + 1) (fun σ ↦
          (σ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) *
            cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i)) 1 := by
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    let rot : Equiv.Perm (Fin N) := finRotate N ^ k
    let ρ : Equiv.Perm (Fin N) := rot.symm
    have hρ_pow : ρ = finRotate N ^ (N - k) := by
      have hmul : rot * (finRotate N ^ (N - k) : Equiv.Perm (Fin N)) = 1 := by
        dsimp only [rot]
        rw [← pow_add, show k + (N - k) = N by omega]
        refine Equiv.ext fun c ↦ Fin.ext ?_
        rw [val_finRotate_pow (Nat.succ_pos _) N c, Nat.add_mod_right,
          Nat.mod_eq_of_lt c.isLt, Equiv.Perm.one_apply]
      have hinv : rot⁻¹ = finRotate N ^ (N - k) := mul_eq_one_iff_inv_eq.mp hmul
      exact hinv
    have hX_cons : (Fin.cons (E.grading * E.rep 1)
        (fun i : Fin N ↦ S.commutator ((a ∘ ρ) i)) : Fin (N + 1) → (H →L[ℂ] H)) =
        (Fin.cons E.grading (fun i : Fin N ↦ Y (ρ i)) : Fin (N + 1) → (H →L[ℂ] H)) := by
      rw [h1, mul_one]; rfl
    have hX_sm : ∀ i : Fin (N + 1),
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
          ((Fin.cons E.grading (fun l : Fin N ↦ Y (ρ l)) :
            Fin (N + 1) → (H →L[ℂ] H)) i) := fun i ↦
      Fin.cases hγ (fun l ↦ hY (ρ l)) i
    have hcomm_γ : ∀ {u : ℝ}, 0 < u →
        (Fin.cons E.grading (fun l : Fin N ↦ Y (ρ l)) : Fin (N + 1) → (H →L[ℂ] H)) 0 *
          heatOp b lam u =
        heatOp b lam u *
          (Fin.cons E.grading (fun l : Fin N ↦ Y (ρ l)) : Fin (N + 1) → (H →L[ℂ] H)) 0 :=
      fun {u} hu ↦ by simpa using heatOp_commute_grading E b lam heig hu.le
    rw [jloMultilinear_apply, jloCochain_def, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    let cvec : Fin (N + 1) → A := Fin.cons 1 (a ∘ ρ)
    have hcons_eq : (Fin.cons (E.grading * E.rep (cvec 0))
        (fun i : Fin N ↦ S.commutator (cvec i.succ)) :
          Fin (N + 1) → (H →L[ℂ] H)) =
        Fin.cons E.grading (fun i : Fin N ↦ Y (ρ i)) := by
      simpa only [cvec, Fin.cons_zero, Fin.cons_succ] using hX_cons
    change (-1 : ℂ) ^ ((2 * q + 1) * k) * ((t : ℂ) ^ (q + 1) *
      jloBracket S b lam (Fin.cons (E.grading * E.rep (cvec 0))
        (fun i : Fin N ↦ S.commutator (cvec i.succ))) t) = _
    rw [hcons_eq, jloBracket_fuse_head_comm S b lam heig hfin hs hsumm hX_sm hcomm_γ ht]
    have hsign_eq : (-1 : ℂ) ^ ((2 * q + 1) * k) = (-1 : ℂ) ^ (ρ 0).1 := by
      have hodd_pow : (-1 : ℂ) ^ ((2 * q + 1) * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul]
        have h1 : (-1 : ℂ) ^ (2 * q + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [h1]
      rw [hodd_pow, hρ_pow, val_finRotate_pow (Nat.succ_pos _) (N - k) 0, Fin.val_zero, zero_add]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [N]
      · have hlt : N - k < N := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsum_even : k + (N - k) = 2 * (q + 1) := by omega
        have hprod : (-1 : ℂ) ^ k * (-1 : ℂ) ^ (N - k) = 1 := by
          rw [← pow_add, hsum_even, pow_mul]; norm_num
        have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℂ) ^ k = (-1 : ℂ) ^ k * 1 := (mul_one _).symm
          _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (N - k)) := by rw [hprod]
          _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ (N - k) := by rw [mul_assoc]
          _ = (-1 : ℂ) ^ (N - k) := by rw [hsq, one_mul]
    rw [mul_left_comm, ← simplexIntegral_const_mul]
    congr 1
    have hcont_rhs : ContinuousOn (fun σ : Fin N → ℝ ↦
        (σ (ρ (Fin.last (2 * q + 1))) : ℂ) * cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i))
        (simplexSet (2 * q + 1) 1) := by
      have hc1 : ContinuousOn (fun σ : Fin N → ℝ ↦ (σ (ρ (Fin.last (2 * q + 1))) : ℂ))
          (simplexSet (2 * q + 1) 1) :=
        (Complex.continuous_ofReal.comp (continuous_apply _)).continuousOn
      have hc2 : ContinuousOn
          (fun σ : Fin N → ℝ ↦ cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i))
          (simplexSet (2 * q + 1) 1) := by
        refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hY0 0).comp
          (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
        intro σ hσ
        have hσ' := mem_simplexSet.mp hσ
        refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
        rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
      exact hc1.mul hc2
    rw [← simplexIntegral_comp_finRotate_pow zero_le_one k hcont_rhs]
    refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
    have hσ' := mem_simplexSet.mp hσ
    have hsum : 0 < ∑ i : Fin N, t * σ i := by
      rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
    have hupd_rot : (fun i : Fin N ↦
        Function.update (fun l : Fin N ↦ Y (ρ l)) 0 (E.grading * Y (ρ 0)) (rot i)) =
        Function.update Y (ρ 0) (E.grading * Y (ρ 0)) := by
      ext i
      by_cases hi : i = ρ 0
      · rw [hi]
        have h0 : rot (ρ 0) = 0 := rot.apply_symm_apply 0
        rw [h0, Function.update_self, Function.update_self]
      · have hne : rot i ≠ 0 := fun h ↦ hi (by rw [← h]; exact (rot.symm_apply_apply i).symm)
        rw [Function.update_of_ne hne, Function.update_of_ne hi, rot.symm_apply_apply]
    have hsm_rot : ∀ i : Fin N,
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
          (Function.update (fun l : Fin N ↦ Y (ρ l)) 0 (E.grading * Y (ρ 0)) i) := fun i ↦ by
      by_cases hi : i = 0
      · rw [hi, Function.update_self]; exact isSmoothFor_mul hγ (hY _)
      · rw [Function.update_of_ne hi]; exact hY _
    have htr_rot : cyclicChainTrace S b lam
        (Function.update (fun i : Fin N ↦ Y (ρ i)) 0 (E.grading * Y (ρ 0))) 0
          (fun i ↦ t * σ i) =
        (-1 : ℂ) ^ (ρ 0).1 * cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ (rot i)) := by
      rw [← cyclicChainTrace_comp_finRotate_pow S b lam heig hfin hs hsumm hsm_rot 0
        (fun i ↦ mul_nonneg ht.le (hσ'.1 i)) hsum k, hupd_rot]
      have hsum' : 0 < ∑ i : Fin N, t * σ (rot i) := by
        rw [Equiv.sum_comp rot (fun i ↦ t * σ i)]; exact hsum
      exact cyclicChainTrace_move_grading_left E b lam heig hfin hs hsumm hY hYodd (ρ 0)
        (fun i ↦ mul_nonneg ht.le (hσ'.1 (rot i))) hsum'
    have h1_upd : Function.update (fun i : Fin N ↦ (Fin.cons E.grading (fun l ↦ Y (ρ l)) :
          Fin (N + 1) → (H →L[ℂ] H)) i.succ) 0
        ((Fin.cons E.grading (fun l ↦ Y (ρ l)) : Fin (N + 1) → (H →L[ℂ] H)) 0 *
          (Fin.cons E.grading (fun l ↦ Y (ρ l)) : Fin (N + 1) → (H →L[ℂ] H)) 1) =
        Function.update (fun i : Fin N ↦ Y (ρ i)) 0 (E.grading * Y (ρ 0)) := by
      ext i
      by_cases hi : i = 0
      · rw [hi, Function.update_self, Function.update_self, Fin.cons_zero,
          show (1 : Fin (N + 1)) = (0 : Fin N).succ from rfl, Fin.cons_succ]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi, Fin.cons_succ]
    rw [h1_upd, htr_rot, hsign_eq]
    have hrot_last : (finRotate (2 * q + 1 + 1) ^ k : Equiv.Perm (Fin (2 * q + 1 + 1)))
        (ρ (Fin.last (2 * q + 1))) = Fin.last (2 * q + 1) := rot.apply_symm_apply _
    simp only [Function.comp_apply, hrot_last]
    have hsq : (-1 : ℂ) ^ (ρ 0).1 * (-1 : ℂ) ^ (ρ 0).1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination ((σ (Fin.last (2 * q + 1)) : ℂ) *
      cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ (rot i))) * hsq
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  have hcont_i : ∀ i : Fin N, ContinuousOn (fun σ : Fin N → ℝ ↦
      (σ i : ℂ) * cyclicChainTrace S b lam Y0 0 (fun l ↦ t * σ l))
      (simplexSet (2 * q + 1) 1) := fun i ↦ by
    have hc2 : ContinuousOn
        (fun σ : Fin N → ℝ ↦ cyclicChainTrace S b lam Y0 0 (fun l ↦ t * σ l))
        (simplexSet (2 * q + 1) 1) := by
      refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hY0 0).comp
        (continuous_pi fun l ↦ continuous_const.mul (continuous_apply l)).continuousOn ?_
      intro σ hσ
      have hσ' := mem_simplexSet.mp hσ
      refine ⟨fun l ↦ mul_nonneg ht.le (hσ'.1 l), ?_⟩
      rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
    exact (Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn.mul hc2
  have hc_finset : ∀ s' : Finset ℕ, ContinuousOn (fun σ : Fin N → ℝ ↦ ∑ l ∈ s',
      (σ ((finRotate N ^ l : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) *
        cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i))
      (simplexSet (2 * q + 1) 1) := by
    intro s'
    classical
    induction s' using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a' s'' ha' ih' =>
        have hcon : (fun σ : Fin N → ℝ ↦ ∑ l ∈ insert a' s'',
            (σ ((finRotate N ^ l : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) *
              cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i)) =
            fun σ ↦ ((σ ((finRotate N ^ a' : Equiv.Perm (Fin N)).symm
              (Fin.last (2 * q + 1))) : ℂ) *
              cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i)) +
              ∑ l ∈ s'', (σ ((finRotate N ^ l : Equiv.Perm (Fin N)).symm
                (Fin.last (2 * q + 1))) : ℂ) *
                cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i) :=
          funext fun σ ↦ Finset.sum_insert ha'
        rw [hcon]
        exact (hcont_i _).add ih'
  have hsum_int : ∀ (s_set : Finset ℕ), (∀ k ∈ s_set, k < N) →
      ∑ k ∈ s_set, simplexIntegral (2 * q + 1) (fun σ ↦
        (σ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) *
          cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i)) 1 =
      simplexIntegral (2 * q + 1) (fun σ ↦
        ∑ k ∈ s_set,
          (σ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) *
          cyclicChainTrace S b lam Y0 0 (fun i ↦ t * σ i)) 1 := by
    intro s_set
    classical
    induction s_set using Finset.induction_on with
    | empty => intro _; simp [simplexIntegral_zero]
    | insert k s' hk ih =>
        intro hmem
        rw [Finset.sum_insert hk, ih (fun l hl ↦ hmem l (Finset.mem_insert_of_mem hl)),
          ← simplexIntegral_add zero_le_one (hcont_i _) (hc_finset s')]
        refine simplexIntegral_congr zero_le_one fun σ _ ↦ ?_
        rw [Finset.sum_insert hk]
  rw [hsum_int (Finset.range N) (fun _ hk ↦ Finset.mem_range.mp hk), ← hY0_cons, jloBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hσ' := mem_simplexSet.mp hσ
  rw [← Finset.sum_mul]
  have hbij : ∑ k ∈ Finset.range N,
      (σ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ) =
      ∑ i : Fin N, (σ i : ℂ) := by
    let e : Fin N ≃ Fin N := Equiv.ofBijective
      (fun k : Fin N ↦ (finRotate N ^ k.1 : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1)))
      ((Finite.injective_iff_bijective).mp fun k₁ k₂ heq ↦ by
        have h2 : (finRotate N ^ k₂.1 : Equiv.Perm (Fin N)) (Fin.last (2 * q + 1)) =
            (finRotate N ^ k₁.1 : Equiv.Perm (Fin N)) (Fin.last (2 * q + 1)) := by
          calc (finRotate N ^ k₂.1 : Equiv.Perm (Fin N)) (Fin.last (2 * q + 1))
              = (finRotate N ^ k₂.1 : Equiv.Perm (Fin N))
                  ((finRotate N ^ k₁.1 : Equiv.Perm (Fin N))
                    ((finRotate N ^ k₁.1 : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1)))) := by
                rw [Equiv.apply_symm_apply]
            _ = (finRotate N ^ (k₂.1 + k₁.1) : Equiv.Perm (Fin N))
                  ((finRotate N ^ k₁.1 : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) := by
                rw [pow_add, Equiv.Perm.mul_apply]
            _ = (finRotate N ^ (k₁.1 + k₂.1) : Equiv.Perm (Fin N))
                  ((finRotate N ^ k₂.1 : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) := by
                rw [add_comm k₂.1 k₁.1, heq]
            _ = (finRotate N ^ k₁.1 : Equiv.Perm (Fin N))
                  ((finRotate N ^ k₂.1 : Equiv.Perm (Fin N))
                    ((finRotate N ^ k₂.1 : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1)))) := by
                rw [pow_add, Equiv.Perm.mul_apply]
            _ = (finRotate N ^ k₁.1 : Equiv.Perm (Fin N)) (Fin.last (2 * q + 1)) := by
                rw [Equiv.apply_symm_apply]
        have hv := congrArg Fin.val h2
        rw [val_finRotate_pow (Nat.succ_pos _) k₂.1 (Fin.last (2 * q + 1)),
          val_finRotate_pow (Nat.succ_pos _) k₁.1 (Fin.last (2 * q + 1)), Fin.val_last] at hv
        have hmod : ∀ x : Fin N, (2 * q + 1 + x.1) % N =
            if x.1 = 0 then 2 * q + 1 else x.1 - 1 := fun x ↦ by
          have hx := x.isLt
          by_cases hx0 : x.1 = 0
          · simp [hx0, Nat.mod_eq_of_lt (show 2 * q + 1 < N by omega)]
          · simp only [hx0, ↓reduceIte]
            have hsum : 2 * q + 1 + x.1 = N + (x.1 - 1) := by omega
            rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod k₂, hmod k₁] at hv
        refine Fin.ext ?_
        have hk1 := k₁.isLt; have hk2 := k₂.isLt
        split_ifs at hv with h20 h10 <;> omega)
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦
      (σ ((finRotate N ^ k : Equiv.Perm (Fin N)).symm (Fin.last (2 * q + 1))) : ℂ))]
    exact Fintype.sum_equiv e _ (fun i ↦ (σ i : ℂ)) fun _ ↦ rfl
  rw [hbij, ← Complex.ofReal_sum, hσ'.2, Complex.ofReal_one, one_mul]

/-- **Finite-temperature even JLO `(b, B)`-cocycle identity**:
`b ψ_{2q}^t + B ψ_{2q+2}^t = 0` for every `t > 0` and every `q : ℕ`. -/
theorem hochschildCoboundary_add_connesB_jloMultilinear {κ : Type*} (E : EvenSpectralTriple A H)
    (h1 : E.rep 1 = 1) (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {t : ℝ} (ht : 0 < t) (q : ℕ) (a : Fin (2 * q + 2) → A) :
    hochschildCoboundary ℂ A ℂ (2 * q) (jloMultilinear E hreg b lam heig hfin hs hsumm ht q) a +
      connesB ℂ A ℂ (2 * q + 1)
        (jloMultilinear E hreg b lam heig hfin hs hsumm ht (q + 1)) a = 0 := by
  rw [hochschildCoboundary_jloMultilinear E hreg b lam heig hfin hs hsumm ht q a,
    connesB_jloMultilinear E h1 hreg b lam heig hfin hs hsumm ht q a, neg_add_cancel]

end JloCochainMixedCocycle

/-! ### 2. Existence of the Connes–Moscovici Local Residue `(b, B)`-Cocycle -/

section ConnesMoscoviciCocycleExistence

variable {A H : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Raw evaluation of the degree-`2q` Connes–Moscovici local residue functional for `(E, p)`. -/
def cmRawValue (E : EvenSpectralTriple A H) (p : ℝ) (q : ℕ) (a : Fin (2 * q + 1) → A) : ℂ :=
  if q = 0 then PaperLib.EvenSpectralTriple.cmZeroTerm E (a 0)
  else if (2 * q : ℝ) ≤ p then PaperLib.EvenSpectralTriple.cmHigherTerm E q a
  else 0

theorem cmRawValue_zero (E : EvenSpectralTriple A H) (p : ℝ) (a : Fin 1 → A) :
    cmRawValue E p 0 a = PaperLib.EvenSpectralTriple.cmZeroTerm E (a 0) := by
  simp [cmRawValue]

theorem cmRawValue_pos_of_le (E : EvenSpectralTriple A H) {p : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hle : (2 * q : ℝ) ≤ p) (a : Fin (2 * q + 1) → A) :
    cmRawValue E p q a = PaperLib.EvenSpectralTriple.cmHigherTerm E q a := by
  have hne : q ≠ 0 := by omega
  simp [cmRawValue, hne, hle]

theorem cmRawValue_of_gt (E : EvenSpectralTriple A H) {p : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hgt : p < (2 * q : ℝ)) (a : Fin (2 * q + 1) → A) :
    cmRawValue E p q a = 0 := by
  have hne : q ≠ 0 := by omega
  have hnot : ¬((2 * q : ℝ) ≤ p) := not_le.mpr hgt
  simp [cmRawValue, hne, hnot]

/-- Unified Mellin-residue identification for `cmRawValue E p q a` in every even degree `2q`. -/
theorem hasMellinResidue_jloCochain_cmRawValue {κ : Type*} (E : EvenSpectralTriple A H)
    {p : ℝ} {spec : Set ℂ}
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (q : ℕ) (a : Fin (2 * q + 1) → A) :
    HasMellinResidue (fun t ↦ jloCochain E b lam t q a) (cmRawValue E p q a) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [cmRawValue_zero]
    exact hasMellinResidue_jloCochain_zero E hdisc b lam heig a
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    rcases le_or_gt (2 * q : ℝ) p with hle | hgt
    · rw [cmRawValue_pos_of_le E hq1 hle]
      exact hasMellinResidue_jloCochain_higher E hdisc b lam heig hq1 a
    · rw [cmRawValue_of_gt E hq1 hgt]
      exact hasMellinResidue_jloCochain_of_gt E hdisc b lam heig hgt a

/-- **Part 1 of the Connes–Moscovici Local Index Theorem**:
every unital even regular spectral triple `E` with discrete dimension spectrum of spectral
dimension `≤ p` admits a normalized even periodic `(b, B)`-cocycle
`φ : normalizedPeriodicCocycles ℂ A ℂ 0` satisfying `IsConnesMoscoviciCocycle E p φ.1`. -/
theorem exists_connesMoscovici_cocycle (E : EvenSpectralTriple A H) {p : ℝ} {spec : Set ℂ}
    (h1 : E.rep 1 = 1)
    (hdisc : PaperLib.EvenSpectralTriple.HasDiscreteDimensionSpectrum E p spec) :
    ∃ φ : normalizedPeriodicCocycles ℂ A ℂ 0, IsConnesMoscoviciCocycle E p φ.1 := by
  classical
  let S := E.toSpectralTriple
  have hdisc_to :
      PaperLib.SpectralTriple.HasDiscreteDimensionSpectrum S p spec {E.grading} :=
    (PaperLib.EvenSpectralTriple.hasDiscreteDimensionSpectrum_iff E p spec).mp hdisc
  have hdiscS :=
    (PaperLib.SpectralTriple.hasDiscreteDimensionSpectrum_iff S p spec {E.grading}).mp hdisc_to
  have hdim := (PaperLib.SpectralTriple.hasSpectralDimensionLe_iff S p).mp hdiscS.2.1
  have hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple := hdiscS.1
  have hp0 : 0 ≤ p := hdim.1
  have hc : S.IsCompact := hdim.2.1
  obtain ⟨κ, b, lam, heig⟩ :=
    E.isSelfAdjoint_dirac.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent hc
  have hfin : {k : κ | lam k = 0}.Finite :=
    (finite_abs_eigenvalues_le S hc b lam heig 0).subset fun k hk ↦ by
      have h0 : lam k = 0 := hk; simp [h0]
  let s : ℝ := p + 1
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)) :=
    summable_eigenvalue_rpow_neg S hdisc_to b lam heig (by dsimp [s]; linarith)
  have hbd : ∀ (q : ℕ) (a : Fin (2 * q + 1) → A),
      HasMellinBound (fun t ↦ jloCochain E b lam t q a) :=
    hasMellinBound_jloCochain E hreg b lam heig hfin hs0 hsumm
  have hres : ∀ (q : ℕ) (a : Fin (2 * q + 1) → A),
      HasMellinResidue (fun t ↦ jloCochain E b lam t q a) (cmRawValue E p q a) :=
    hasMellinResidue_jloCochain_cmRawValue E hdisc b lam heig
  let cmML (q : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin (2 * q + 1) ↦ A) ℂ :=
    { toFun := cmRawValue E p q
      map_update_add' := fun m i x y ↦ by
        have hadd := hasMellinResidue_add (hbd q (Function.update m i x))
          (hbd q (Function.update m i y)) (hres q (Function.update m i x))
          (hres q (Function.update m i y))
        have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            jloCochain E b lam t q (Function.update m i x) +
              jloCochain E b lam t q (Function.update m i y) =
            jloCochain E b lam t q (Function.update m i (x + y)) := fun t ht ↦ by
          simpa only [jloMultilinear_apply] using
            ((jloMultilinear E hreg b lam heig hfin hs0 hsumm ht.1 q).map_update_add
              m i x y).symm
        exact (hres q (Function.update m i (x + y))).unique (hasMellinResidue_congr hcongr hadd)
      map_update_smul' := fun m i c x ↦ by
        have hsm := hasMellinResidue_const_mul c (hres q (Function.update m i x))
        have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
            c * jloCochain E b lam t q (Function.update m i x) =
            jloCochain E b lam t q (Function.update m i (c • x)) := fun t ht ↦ by
          simpa only [jloMultilinear_apply, RingHom.id_apply, smul_eq_mul] using
            ((jloMultilinear E hreg b lam heig hfin hs0 hsumm ht.1 q).map_update_smul
              m i c x).symm
        simpa only [RingHom.id_apply, smul_eq_mul] using
          (hres q (Function.update m i (c • x))).unique (hasMellinResidue_congr hcongr hsm) }
  have hcm_norm : ∀ q : ℕ, cmML q ∈ normalizedHochschildCochains ℂ A ℂ (2 * q) := by
    intro q
    rw [mem_normalizedHochschildCochains_iff]
    intro a i hi ha
    have h0 : HasMellinResidue (fun _ : ℝ ↦ (0 : ℂ)) 0 := by
      simpa using hasMellinResidue_const (0 : ℂ)
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1, (0 : ℂ) = jloCochain E b lam t q a := fun t ht ↦ by
      have ht0 : 0 < t := (Set.mem_Ioc.mp ht).1
      have hmem := (mem_normalizedHochschildCochains_iff.mp
        (jloMultilinear_mem_normalizedHochschildCochains E h1 hreg b lam heig hfin hs0 hsumm
          ht0 q)) a i hi ha
      simpa only [jloMultilinear_apply] using hmem.symm
    exact (hres q a).unique (hasMellinResidue_congr hcongr h0)
  let cmNorm (q : ℕ) : normalizedHochschildCochains ℂ A ℂ (2 * q) := ⟨cmML q, hcm_norm q⟩
  have hcm_vanish : ∀ q : ℕ, p < (2 * q : ℝ) → cmNorm q = 0 := by
    intro q hgt
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0; simp at hgt; linarith
    refine Subtype.ext (MultilinearMap.ext fun a ↦ ?_)
    exact cmRawValue_of_gt E hq1 hgt a
  have hcoc_deg : ∀ (q : ℕ) (a : Fin (2 * q + 2) → A),
      hochschildCoboundary ℂ A ℂ (2 * q) (cmNorm q : MultilinearMap (RingHom.id ℂ) _ ℂ) a +
        connesB ℂ A ℂ (2 * q + 1) (cmNorm (q + 1) : MultilinearMap (RingHom.id ℂ) _ ℂ) a = 0 := by
    intro q a
    have hb_bd : HasMellinBound (fun t ↦
        ∑ i : Fin (2 * q + 2), ((-1 : ℤ) ^ (i : ℕ) : ℂ) *
          jloCochain E b lam t q (hochschildFace i a)) :=
      hasMellinBound_finsetSum Finset.univ fun i _ ↦
        hasMellinBound_const_mul _ (hbd q (hochschildFace i a))
    have hb_res : HasMellinResidue (fun t ↦
        ∑ i : Fin (2 * q + 2), ((-1 : ℤ) ^ (i : ℕ) : ℂ) *
          jloCochain E b lam t q (hochschildFace i a))
        (hochschildCoboundary ℂ A ℂ (2 * q) (cmNorm q : MultilinearMap (RingHom.id ℂ) _ ℂ) a) := by
      rw [hochschildCoboundary_apply]
      have hsum := hasMellinResidue_finsetSum (s := (Finset.univ : Finset (Fin (2 * q + 2))))
        (fun i _ ↦ hasMellinBound_const_mul (((-1 : ℤ) ^ (i : ℕ) : ℂ))
          (hbd q (hochschildFace i a)))
        (fun i _ ↦ hasMellinResidue_const_mul (((-1 : ℤ) ^ (i : ℕ) : ℂ))
          (hres q (hochschildFace i a)))
      convert hsum using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cmNorm, cmML, zsmul_eq_mul]
    have hB_bd : HasMellinBound (fun t ↦
        ∑ k ∈ Finset.range (2 * q + 2), ((-1 : ℤ) ^ ((2 * q + 1) * k) : ℂ) *
          jloCochain E b lam t (q + 1)
            (Fin.cons 1 (a ∘ (finRotate (2 * q + 2) ^ k).symm))) :=
      hasMellinBound_finsetSum (Finset.range (2 * q + 2)) fun k _ ↦
        hasMellinBound_const_mul _ (hbd (q + 1) _)
    have hB_res : HasMellinResidue (fun t ↦
        ∑ k ∈ Finset.range (2 * q + 2), ((-1 : ℤ) ^ ((2 * q + 1) * k) : ℂ) *
          jloCochain E b lam t (q + 1)
            (Fin.cons 1 (a ∘ (finRotate (2 * q + 2) ^ k).symm)))
        (connesB ℂ A ℂ (2 * q + 1)
          (cmNorm (q + 1) : MultilinearMap (RingHom.id ℂ) _ ℂ) a) := by
      have hnorm_cm : (cmNorm (q + 1) : MultilinearMap (RingHom.id ℂ) _ ℂ) ∈
          normalizedHochschildCochains ℂ A ℂ (2 * q + 1 + 1) := hcm_norm (q + 1)
      rw [connesB_apply_of_mem_normalizedHochschildCochains (n := 2 * q + 1) hnorm_cm a]
      have hsum := hasMellinResidue_finsetSum (s := Finset.range (2 * q + 2))
        (fun k _ ↦ hasMellinBound_const_mul (((-1 : ℤ) ^ ((2 * q + 1) * k) : ℂ))
          (hbd (q + 1) (Fin.cons 1 (a ∘ (finRotate (2 * q + 2) ^ k).symm))))
        (fun k _ ↦ hasMellinResidue_const_mul (((-1 : ℤ) ^ ((2 * q + 1) * k) : ℂ))
          (hres (q + 1) (Fin.cons 1 (a ∘ (finRotate (2 * q + 2) ^ k).symm))))
      convert hsum using 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cmNorm, cmML, zsmul_eq_mul]
    have htot := hasMellinResidue_add hb_bd hB_bd hb_res hB_res
    have h0 : HasMellinResidue (fun _ : ℝ ↦ (0 : ℂ)) 0 := by
      simpa using hasMellinResidue_const (0 : ℂ)
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (∑ i : Fin (2 * q + 2), ((-1 : ℤ) ^ (i : ℕ) : ℂ) *
          jloCochain E b lam t q (hochschildFace i a)) +
        (∑ k ∈ Finset.range (2 * q + 2), ((-1 : ℤ) ^ ((2 * q + 1) * k) : ℂ) *
          jloCochain E b lam t (q + 1)
            (Fin.cons 1 (a ∘ (finRotate (2 * q + 2) ^ k).symm))) = 0 := fun t ht ↦ by
      have ht0 : 0 < t := (Set.mem_Ioc.mp ht).1
      have hid := hochschildCoboundary_add_connesB_jloMultilinear E h1 hreg b lam heig hfin
        hs0 hsumm ht0 q a
      have hnorm_jlo : jloMultilinear E hreg b lam heig hfin hs0 hsumm ht0 (q + 1) ∈
          normalizedHochschildCochains ℂ A ℂ (2 * q + 1 + 1) :=
        jloMultilinear_mem_normalizedHochschildCochains E h1 hreg b lam heig hfin hs0 hsumm ht0
          (q + 1)
      rw [hochschildCoboundary_apply,
        connesB_apply_of_mem_normalizedHochschildCochains (n := 2 * q + 1) hnorm_jlo a] at hid
      simpa only [jloMultilinear_apply, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one] using hid
    exact (hasMellinResidue_congr hcongr htot).unique h0
  let M : ℕ := Nat.ceil p + 1
  let φ₀ : normalizedPeriodicCochains ℂ A ℂ 0 :=
    ∑ q ∈ Finset.range (M + 1), DFinsupp.single (evenPeriodicDeg q) (cmNorm q)
  have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → normalizedPeriodicCochains ℂ A ℂ 0)
      (k : {n : ℕ // (n : ZMod 2) = 0}), (∑ r ∈ s, f r) k = ∑ r ∈ s, f r k := fun s f k ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, DFinsupp.add_apply, ih]
  have hφ₀_apply : ∀ q : ℕ, φ₀ (evenPeriodicDeg q) = cmNorm q := by
    intro q
    dsimp only [φ₀]
    rw [hsum_apply]
    by_cases hqM : q < M + 1
    · rw [Finset.sum_eq_single q]
      · simp
      · intro r _ hrq
        exact DFinsupp.single_eq_of_ne (fun h ↦ hrq (evenPeriodicDeg_injective h.symm))
      · intro hnot; exact absurd (Finset.mem_range.mpr hqM) hnot
    · have hgt : p < (2 * q : ℝ) := by
        have h1 : p ≤ (Nat.ceil p : ℝ) := Nat.le_ceil p
        have h2 : M + 1 ≤ q := not_lt.mp hqM
        have h3 : (M + 1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2
        dsimp [M] at h3; push_cast at h3; linarith
      rw [hcm_vanish q hgt]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < M + 1 := Finset.mem_range.mp hr
      have hne : r ≠ q := by omega
      exact DFinsupp.single_eq_of_ne (fun h ↦ hne (evenPeriodicDeg_injective h.symm))
  have hφ₀_coc : φ₀ ∈ normalizedPeriodicCocycles ℂ A ℂ 0 := by
    rw [mem_normalizedPeriodicCocycles_iff]
    refine DFinsupp.ext fun ⟨n, hn⟩ ↦ ?_
    rw [DFinsupp.zero_apply]
    have hodd : n % 2 = 1 := by
      have h1 : (n : ZMod 2) = 1 := by simpa using hn
      have h2 := ZMod.val_natCast n (n := 2)
      rw [h1] at h2
      exact h2.symm.trans (by decide)
    let q : ℕ := n / 2
    have hn_eq : n = 2 * q + 1 := by omega
    have hsub : (⟨n, hn⟩ : {m : ℕ // (m : ZMod 2) = 0 + 1}) =
        ⟨2 * q + 1, by rw [Nat.cast_succ, (evenPeriodicDeg q).2]⟩ := Subtype.ext hn_eq
    rw [hsub, normalizedPeriodicDifferential_apply_succ φ₀ (2 * q) (evenPeriodicDeg q).2]
    change normalizedHochschildCoboundary ℂ A ℂ (2 * q) (φ₀ (evenPeriodicDeg q)) +
      normalizedConnesB ℂ A ℂ (2 * q + 1) (φ₀ (evenPeriodicDeg (q + 1))) = 0
    rw [hφ₀_apply q, hφ₀_apply (q + 1)]
    refine Subtype.ext (MultilinearMap.ext fun a ↦ ?_)
    rw [Submodule.coe_add, coe_normalizedHochschildCoboundary, coe_normalizedConnesB,
      add_apply, Submodule.coe_zero, zero_apply]
    exact hcoc_deg q a
  refine ⟨⟨φ₀, hφ₀_coc⟩, (isConnesMoscoviciCocycle_iff E p φ₀).mpr ⟨?_, ?_, ?_⟩⟩
  · intro q hgt
    rw [hφ₀_apply q]
    exact hcm_vanish q hgt
  · intro a
    rw [hφ₀_apply 0]
    exact cmRawValue_zero E p a
  · intro q hq hle a
    refine ⟨finite_support_cmHigherSummand E hdisc hq a, ?_⟩
    rw [hφ₀_apply q]
    exact cmRawValue_pos_of_le E hq hle a

end ConnesMoscoviciCocycleExistence

end ConnesMoscovici
end TauCeti
end
