/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.ShiftBracket

/-!
# Transgression Identities for Shifted Simplex Brackets

Establishes the commutator FTC and grading anticommutator identities for `shiftBracket` and
`shiftDiracBracket` along `D_s = D + s V`:

1. **Combinatorics & `splitShift`**: `Fin.insertNth` / `Fin.removeNth` / `finRotate` rotation
   lemmas and the split shift vector `splitShift`.
2. **Commutator FTC (`shiftDiracBracket_ftc`)**: for `[D_s, A] = K_A`,
   `t * (shiftDiracBracket (insertNth j.succ K_A Y) δ j.castSucc + ... j.succ)` equals the
   difference of two boundary-multiplied `shiftBracket`s.
3. **Anticommutator / Grading Identity (`shiftDiracBracket_grading_zero`)**: for
   `D_s (U 0) + (U 0) D_s = C`,
   `shiftDiracBracket U δ (Fin.last (m + 1)) + shiftDiracBracket U δ 0` equals
   `shiftBracket (update U 0 C) δ`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open TauCeti TauCeti.ConnesMoscovici
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace PaperLib.Analysis.KasparovAssembly.ConnesMoscovici

section TransgressionBracket

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. `Fin.insertNth` / `finRotate` Combinatorics and `splitShift` -/

/-- Shift-coefficient vector that assigns `1` to `j.castSucc` and `j.succ`, and `2` elsewhere. -/
def splitCoeff (m : ℕ) (j : Fin (m + 1)) : Fin (m + 2) → ℝ :=
  Function.update (Function.update (fun _ ↦ (2 : ℝ)) j.castSucc 1) j.succ 1

/-- Split shift vector `fun i ↦ splitCoeff m j i * ε` matching the middle integral `[ε, t σ_j + ε]`.
-/
def splitShift (m : ℕ) (j : Fin (m + 1)) (ε : ℝ) : Fin (m + 2) → ℝ :=
  fun i ↦ splitCoeff m j i * ε

@[simp] theorem splitCoeff_succ (m : ℕ) (j : Fin (m + 1)) :
    splitCoeff m j j.succ = 1 := by
  simp [splitCoeff]

@[simp] theorem splitCoeff_castSucc (m : ℕ) (j : Fin (m + 1)) :
    splitCoeff m j j.castSucc = 1 := by
  have hne : j.castSucc ≠ j.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [splitCoeff, hne]

theorem splitCoeff_pos (m : ℕ) (j : Fin (m + 1)) (i : Fin (m + 2)) :
    0 < splitCoeff m j i := by
  unfold splitCoeff
  by_cases h1 : i = j.succ
  · subst h1; simp
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = j.castSucc
    · subst h2; simp
    · rw [Function.update_of_ne h2]; norm_num

@[simp] theorem splitShift_apply (m : ℕ) (j : Fin (m + 1)) (ε : ℝ) (i : Fin (m + 2)) :
    splitShift m j ε i = splitCoeff m j i * ε := by
  unfold splitShift; rfl

theorem splitShift_pos (m : ℕ) (j : Fin (m + 1)) {ε : ℝ} (hε : 0 < ε) (i : Fin (m + 2)) :
    0 < splitShift m j ε i :=
  mul_pos (splitCoeff_pos m j i) hε

theorem finRotate_pow_succ_last {m : ℕ} (j : Fin (m + 1)) :
    (finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) (Fin.last m) = j := by
  ext
  have hval := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) (Fin.last m)
  rw [hval, Fin.val_last]
  have h1 : m + (j.val + 1) = j.val + (m + 1) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem finRotate_pow_succ_zero {m : ℕ} (j : Fin (m + 1)) :
    (finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) 0 = finRotate (m + 1) j := by
  ext
  have hval := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) (0 : Fin (m + 1))
  have h1 := val_finRotate_pow (Nat.succ_pos m) 1 j
  rw [pow_one] at h1
  rw [hval, h1, Fin.val_zero, zero_add]

theorem finRotate_pow_insert_last {m : ℕ} (j : Fin (m + 1)) :
    (finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) (Fin.last (m + 1)) = j.succ := by
  ext
  have hval := val_finRotate_pow (Nat.succ_pos (m + 1)) (j.val + 2) (Fin.last (m + 1))
  rw [hval, Fin.val_last, Fin.val_succ]
  have h1 : m + 1 + (j.val + 2) = (j.val + 1) + (m + 2) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem finRotate_pow_insert_last_castSucc {m : ℕ} (j : Fin (m + 1)) :
    (finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) (Fin.last m).castSucc = j.castSucc := by
  ext
  have hval := val_finRotate_pow (Nat.succ_pos (m + 1)) (j.val + 2) (Fin.last m).castSucc
  rw [hval, Fin.val_castSucc, Fin.val_last, Fin.val_castSucc]
  have h1 : m + (j.val + 2) = j.val + (m + 2) := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem finRotate_pow_insert_castSucc {m : ℕ} (j : Fin (m + 1)) (r : Fin (m + 1)) :
    (finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) r.castSucc =
      j.succ.succAbove ((finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) r) := by
  ext
  have hv2 := val_finRotate_pow (Nat.succ_pos (m + 1)) (j.val + 2) r.castSucc
  have hv1 := val_finRotate_pow (Nat.succ_pos m) (j.val + 1) r
  rw [hv2, Fin.val_castSucc]
  set q := (finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) r
  by_cases hlt : r.val + (j.val + 1) < m + 1
  · have hq : q.val = r.val + j.val + 1 := by
      have : q.val = (r.val + (j.val + 1)) % (m + 1) := hv1
      rw [this, Nat.mod_eq_of_lt hlt]; omega
    have hge : ¬ q.castSucc < j.succ := by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hq]; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hge), Fin.val_succ, hq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · have hq : q.val = r.val + j.val - m := by
      have : q.val = (r.val + (j.val + 1)) % (m + 1) := hv1
      have h1 : r.val + (j.val + 1) = (r.val + j.val - m) + (m + 1) := by omega
      rw [this, h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt' : q.castSucc < j.succ := by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, hq]; omega
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt', Fin.val_castSucc, hq]
    have h2 : r.val + (j.val + 2) = (r.val + j.val - m) + (m + 2) := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem insertNth_succ_comp_finRotate_pow {α : Type*} {m : ℕ} (j : Fin (m + 1)) (a : α)
    (Y : Fin (m + 1) → α) :
    (fun i : Fin (m + 2) ↦
        Fin.insertNth (α := fun _ ↦ α) j.succ a Y
          ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) i)) =
      Fin.snoc (α := fun _ ↦ α)
        (fun r : Fin (m + 1) ↦ Y ((finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) r)) a := by
  funext i
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · rw [Fin.snoc_last, finRotate_pow_insert_last, Fin.insertNth_apply_same]
  · rw [Fin.snoc_castSucc, finRotate_pow_insert_castSucc, Fin.insertNth_apply_succAbove]

theorem removeNth_castSucc_comp_finRotate_pow {α : Type*} {m : ℕ} (j : Fin (m + 1))
    (δ : Fin (m + 2) → α) :
    (fun r : Fin (m + 1) ↦
        Fin.removeNth j.castSucc δ ((finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) r)) =
      Fin.snoc
        (fun r : Fin m ↦ δ ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) r.castSucc.castSucc))
        (δ j.succ) := by
  funext r
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · rw [Fin.snoc_last, finRotate_pow_succ_last, Fin.removeNth_apply]
    have h : j.castSucc.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
    rw [h]
  · rw [Fin.snoc_castSucc, Fin.removeNth_apply, finRotate_pow_insert_castSucc]
    set q := (finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) k.castSucc
    have hne : q ≠ j := by
      intro h
      have hinj := (finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _).injective
        (h.trans (finRotate_pow_succ_last j).symm)
      exact (Fin.castSucc_lt_last k).ne hinj
    have hsucc_eq : j.castSucc.succAbove q = j.succ.succAbove q := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : q.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hlt
        have h2 : q.castSucc < j.succ := lt_trans h1 Fin.castSucc_lt_succ
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
      · have h1 : j.succ ≤ q.castSucc := by
          rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; exact hgt
        have h2 : j.castSucc ≤ q.castSucc := le_trans Fin.castSucc_lt_succ.le h1
        rw [Fin.succAbove_of_le_castSucc _ _ h2, Fin.succAbove_of_le_castSucc _ _ h1]
    rw [hsucc_eq]

theorem removeNth_succ_comp_finRotate_pow {α : Type*} {m : ℕ} (j : Fin (m + 1))
    (δ : Fin (m + 2) → α) :
    (fun r : Fin (m + 1) ↦
        Fin.removeNth j.succ δ ((finRotate (m + 1) ^ (j.val + 1) : Equiv.Perm _) r)) =
      Fin.snoc
        (fun r : Fin m ↦ δ ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) r.castSucc.castSucc))
        (δ j.castSucc) := by
  funext r
  refine Fin.lastCases ?_ (fun k ↦ ?_) r
  · rw [Fin.snoc_last, Fin.removeNth_apply, ← finRotate_pow_insert_castSucc,
      finRotate_pow_insert_last_castSucc]
  · rw [Fin.snoc_castSucc, Fin.removeNth_apply, finRotate_pow_insert_castSucc]

theorem splitShift_comp_finRotate_pow {m : ℕ} (j : Fin (m + 1)) (ε : ℝ) :
    (fun i : Fin (m + 2) ↦
        splitShift m j ε ((finRotate (m + 2) ^ (j.val + 2) : Equiv.Perm _) i)) =
      Fin.snoc (Fin.snoc (fun _ : Fin m ↦ 2 * ε) ε) ε := by
  set ρ₂ : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (j.val + 2)
  funext i
  refine Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_ (fun k ↦ ?_) r) i
  · rw [Fin.snoc_last, finRotate_pow_insert_last, splitShift_apply, splitCoeff_succ, one_mul]
  · rw [Fin.snoc_castSucc, Fin.snoc_last, finRotate_pow_insert_last_castSucc, splitShift_apply,
      splitCoeff_castSucc, one_mul]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, splitShift_apply]
    have hne1 : ρ₂ k.castSucc.castSucc ≠ j.succ := by
      intro h
      have := ρ₂.injective (h.trans (finRotate_pow_insert_last j).symm)
      exact (Fin.castSucc_lt_last k.castSucc).ne this
    have hne2 : ρ₂ k.castSucc.castSucc ≠ j.castSucc := by
      intro h
      have := ρ₂.injective (h.trans (finRotate_pow_insert_last_castSucc j).symm)
      exact (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ this)
    simp [splitCoeff, hne1, hne2]

/-! ### 2. Commutator Fundamental Theorem of Calculus (`shiftDiracBracket_ftc`) -/

private def hilbertTraceMulLeftCLM (L : H →L[ℂ] H) (hL : IsTraceClass L) :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ hilbertTrace (L * T)
      map_add' := fun T₁ T₂ ↦ by
        rw [mul_add, hilbertTrace_add (isTraceClass_mul_right hL T₁)
          (isTraceClass_mul_right hL T₂)]
      map_smul' := fun c T ↦ by
        rw [mul_smul_comm, hilbertTrace_smul]; rfl }
    (L.nuclearENorm.toReal)
    fun T ↦ (norm_hilbertTrace_le (isTraceClass_mul_right hL T)).trans (by
      have h := nuclearENorm_toReal_mul_le 1 L T hL
      rw [one_mul] at h
      have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      exact h.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg)
        (norm_nonneg T)).trans (by rw [one_mul])))

theorem rawHeatChainSlotS_snoc_last_castSucc {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (Z : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (A M : H →L[ℂ] H) (a c : ℝ) :
    rawHeatChainSlotS hD hcomp hV s Z u (Fin.last m) (M * A * heatS hD hcomp hV s c) =
      rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z A)
        (Fin.snoc (Fin.snoc (fun r : Fin m ↦ u r.castSucc) a) c) (Fin.last m).castSucc M := by
  rw [rawHeatChainSlotS_castSucc]
  have hZ : (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z A i.castSucc) = Z :=
    funext fun i ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z A (Fin.last (m + 1)) = A := by simp
  have hu_last : Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (fun r : Fin m ↦ u r.castSucc) a) c
      (Fin.last (m + 1)) = c := by simp
  rw [hZ, hlast, hu_last]
  cases m with
  | zero =>
      rw [rawHeatChainSlotS_zero, rawHeatChainSlotS_zero]; noncomm_ring
  | succ m =>
      rw [rawHeatChainSlotS_last, rawHeatChainSlotS_last]
      have hu' : (fun i : Fin (m + 1) ↦
          (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (fun r : Fin (m + 1) ↦ u r.castSucc) a) c)
            i.castSucc.castSucc) = fun i ↦ u i.castSucc :=
        funext fun i ↦ by simp
      rw [hu']; noncomm_ring

theorem rawHeatChainSlotS_snoc_last_last {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) {m : ℕ}
    (Z : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ) (A M : H →L[ℂ] H) (a c : ℝ) :
    rawHeatChainSlotS hD hcomp hV s Z u (Fin.last m) (heatS hD hcomp hV s a * A * M) =
      rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z A)
        (Fin.snoc (Fin.snoc (fun r : Fin m ↦ u r.castSucc) a) c) (Fin.last (m + 1)) M := by
  rw [rawHeatChainSlotS_last]
  have hZ : (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z A i.castSucc) = Z :=
    funext fun i ↦ by simp
  have hlast : Fin.snoc (α := fun _ ↦ H →L[ℂ] H) Z A (Fin.last (m + 1)) = A := by simp
  have hu_cast : (fun i : Fin (m + 1) ↦
      (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (fun r : Fin m ↦ u r.castSucc) a) c) i.castSucc) =
      Fin.snoc (fun r : Fin m ↦ u r.castSucc) a :=
    funext fun i ↦ by simp
  rw [hZ, hlast, hu_cast]
  cases m with
  | zero =>
      rw [rawHeatChainSlotS_zero, rawHeatChainS_zero]
      have h0 : Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin 0 ↦ u r.castSucc) a 0 = a := by
        change Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin 0 ↦ u r.castSucc) a (Fin.last 0) = a
        exact Fin.snoc_last (α := fun _ ↦ ℝ) a _
      rw [h0]; noncomm_ring
  | succ m =>
      rw [rawHeatChainSlotS_last, rawHeatChainS_succ]
      have hu' : (fun i : Fin (m + 1) ↦
          Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin (m + 1) ↦ u r.castSucc) a i.castSucc) =
          fun i ↦ u i.castSucc :=
        funext fun i ↦ by simp
      rw [hu', Fin.snoc_last]; noncomm_ring

private lemma shiftDiracBracket_ftc_last {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (Z : Fin (m + 1) → (H →L[ℂ] H)) {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : (perturbDirac D V s).domain, ∃ hAy : A y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨A y, hAy⟩ - A (perturbDirac D V s y) = K_A y)
    {d : Fin (m + 2) → ℝ} (hd : ∀ i, 0 < d i) :
    (t : ℂ) *
      (shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last m).castSucc +
        shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last (m + 1))) =
      shiftBracket hD hcomp hV s t
        (Function.update Z (Fin.last m)
          (Z (Fin.last m) * heatS hD hcomp hV s (d (Fin.last m).castSucc) * A))
        (Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) (d (Fin.last (m + 1)))) -
      shiftBracket hD hcomp hV s t
        (Function.update Z 0 (A * heatS hD hcomp hV s (d (Fin.last (m + 1))) * Z 0))
        (Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) (d (Fin.last m).castSucc)) := by
  set δ₁ : ℝ := d (Fin.last m).castSucc
  set δ₂ : ℝ := d (Fin.last (m + 1))
  have hδ₁ : 0 < δ₁ := hd _
  have hδ₂ : 0 < δ₂ := hd _
  let dR : Fin (m + 1) → ℝ := Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) δ₂
  let dL : Fin (m + 1) → ℝ := Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) δ₁
  have hdR : ∀ i, 0 ≤ dR i := fun i ↦
    Fin.lastCases (by simp only [dR, Fin.snoc_last]; exact hδ₂.le)
      (fun r ↦ by simp only [dR, Fin.snoc_castSucc]; exact (hd r.castSucc.castSucc).le) i
  have hdL : ∀ i, 0 ≤ dL i := fun i ↦
    Fin.lastCases (by simp only [dL, Fin.snoc_last]; exact hδ₁.le)
      (fun r ↦ by simp only [dL, Fin.snoc_castSucc]; exact (hd r.castSucc.castSucc).le) i
  let F : (Fin (m + 2) → ℝ) → ℂ := fun σ' ↦
    (t : ℂ) *
      (hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z K_A)
          (fun i ↦ t * σ' i + d i) (Fin.last m).castSucc
          (diracHeatS hD hcomp hV s (t * σ' (Fin.last m).castSucc + δ₁))) +
       hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z K_A)
          (fun i ↦ t * σ' i + d i) (Fin.last (m + 1))
          (diracHeatS hD hcomp hV s (t * σ' (Fin.last (m + 1)) + δ₂))))
  have hcont_dh : ∀ j : Fin (m + 2), ContinuousOn (fun σ' : Fin (m + 2) → ℝ ↦
      hilbertTrace (rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z K_A)
        (fun i ↦ t * σ' i + d i) j (diracHeatS hD hcomp hV s (t * σ' j + d j))))
      (simplexSet (m + 1) 1) := fun j ↦ by
    have hmap : Continuous (fun σ' : Fin (m + 2) → ℝ ↦ (s, fun i ↦ t * σ' i + d i)) :=
      continuous_const.prodMk (continuous_pi fun i ↦
        (continuous_const.mul (continuous_apply i)).add continuous_const)
    exact (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS hD hcomp b₀ lam₀ heig₀ hfin hs₀
      hsumm hV (Fin.snoc Z K_A) j).comp (hmap.continuousOn (s := simplexSet (m + 1) 1))
      fun σ' hσ' ↦ ⟨trivial, fun i ↦ by
        linarith [mul_nonneg ht.le ((mem_simplexSet.mp hσ').1 i), hd i]⟩
  have hF_cont : ContinuousOn F (simplexSet (m + 1) 1) :=
    continuousOn_const.mul ((hcont_dh (Fin.last m).castSucc).add (hcont_dh (Fin.last (m + 1))))
  let G : (Fin (m + 1) → ℝ) → ℝ → ℂ := fun σ w ↦
    -hilbertTrace (rawHeatChainSlotS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m)
      (heatS hD hcomp hV s (t * w + δ₁) * A * heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)))
  have hH_half : IsTraceClass (heatS hD hcomp hV s (δ₁ / 2)) :=
    (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs (half_pos hδ₁)).1
  have hG_eq : ∀ (σ : Fin (m + 1) → ℝ) (w : ℝ), 0 ≤ w → w ≤ σ (Fin.last m) →
      G σ w = -hilbertTraceMulLeftCLM
        (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
          heatS hD hcomp hV s (δ₁ / 2))
        (isTraceClass_mul_left _ hH_half)
        (heatS hD hcomp hV s (t * w + δ₁ / 2) * A *
          heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) := by
    intro σ w hw1 hw2
    have hsplit : heatS hD hcomp hV s (δ₁ / 2) * heatS hD hcomp hV s (t * w + δ₁ / 2) =
        heatS hD hcomp hV s (t * w + δ₁) := by
      rw [heatS_mul_heatS hD hcomp hV s (half_pos hδ₁).le (by nlinarith)]; congr 1; ring
    have hsuf : rawHeatChainSuffixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) = 1 := by
      cases m with
      | zero => exact rawHeatChainSuffixS_zero _ _ _ _ _ _ _
      | succ m => exact rawHeatChainSuffixS_last _ _ _ _ _ _
    simp only [G, hilbertTraceMulLeftCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    congr 2
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one, ← hsplit]
    noncomm_ring
  have hG_cont : ∀ σ ∈ simplexSet m 1, ContinuousOn (G σ) (Set.Icc 0 (σ (Fin.last m))) := by
    intro σ hσ
    let L := rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
      heatS hD hcomp hV s (δ₁ / 2)
    let φ := hilbertTraceMulLeftCLM L (isTraceClass_mul_left _ hH_half)
    have hH1 : ContinuousOn (fun w : ℝ ↦ heatS hD hcomp hV s (t * w + δ₁ / 2))
        (Set.Icc 0 (σ (Fin.last m))) :=
      (continuousOn_heatS_prod hD hcomp hV).comp
        (show Continuous (fun w : ℝ ↦ (s, t * w + δ₁ / 2)) by fun_prop).continuousOn
        fun w hw ↦ ⟨trivial, show 0 < t * w + δ₁ / 2 by linarith [mul_nonneg ht.le hw.1, hδ₁]⟩
    have hH2 : ContinuousOn (fun w : ℝ ↦ heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))
        (Set.Icc 0 (σ (Fin.last m))) :=
      (continuousOn_heatS_prod hD hcomp hV).comp
        (show Continuous (fun w : ℝ ↦ (s, t * (σ (Fin.last m) - w) + δ₂)) by
          fun_prop).continuousOn
        fun w hw ↦ ⟨trivial, show 0 < t * (σ (Fin.last m) - w) + δ₂ by
          linarith [mul_nonneg ht.le (sub_nonneg.mpr hw.2), hδ₂]⟩
    have hT : ContinuousOn (fun w : ℝ ↦
        heatS hD hcomp hV s (t * w + δ₁ / 2) * A *
          heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))
        (Set.Icc 0 (σ (Fin.last m))) :=
      (hH1.mul continuousOn_const).mul hH2
    exact (φ.continuous.neg.comp_continuousOn hT).congr fun w hw ↦ hG_eq σ w hw.1 hw.2
  have hG_deriv : ∀ σ ∈ simplexSet m 1, ∀ w ∈ Set.Ioo (0 : ℝ) (σ (Fin.last m)),
      HasDerivAt (G σ) (F (simplexSplitLast σ w)) w := by
    intro σ hσ w hw
    let L := rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
      heatS hD hcomp hV s (δ₁ / 2)
    let φ := hilbertTraceMulLeftCLM L (isTraceClass_mul_left _ hH_half)
    have ha' : 0 < t * w + δ₁ / 2 := by nlinarith [hw.1]
    have ha : 0 < t * w + δ₁ := by nlinarith [hw.1]
    have hc : 0 < t * (σ (Fin.last m) - w) + δ₂ := by nlinarith [hw.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ heatS hD hcomp hV s (t * x + δ₁ / 2))
        (t • (-sqHeatS hD hcomp hV s (t * w + δ₁ / 2))) w := by
      have hg : HasDerivAt (fun x : ℝ ↦ t * x + δ₁ / 2) t w := by
        simpa using ((hasDerivAt_id w).const_mul t).add_const (δ₁ / 2)
      exact (hasDerivAt_heatS_time hD hcomp hV s ha').scomp w hg
    have hd2 : HasDerivAt (fun x : ℝ ↦ heatS hD hcomp hV s (t * (σ (Fin.last m) - x) + δ₂))
        ((-t) • (-sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))) w := by
      have hg : HasDerivAt (fun x : ℝ ↦ t * (σ (Fin.last m) - x) + δ₂) (-t) w := by
        have hsub : HasDerivAt (fun x : ℝ ↦ σ (Fin.last m) - x) (-1) w := by
          simpa using (hasDerivAt_id w).const_sub (σ (Fin.last m))
        simpa using (hsub.const_mul t).add_const δ₂
      exact (hasDerivAt_heatS_time hD hcomp hV s hc).scomp w hg
    have hdT := (hd1.mul_const A).mul hd2
    have hd_phi : HasDerivAt (fun x ↦ -φ (heatS hD hcomp hV s (t * x + δ₁ / 2) * A *
        heatS hD hcomp hV s (t * (σ (Fin.last m) - x) + δ₂)))
        (-φ ((t • (-sqHeatS hD hcomp hV s (t * w + δ₁ / 2)) * A) *
            heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂) +
          (heatS hD hcomp hV s (t * w + δ₁ / 2) * A) *
            ((-t) • (-sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))))) w :=
      ((φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt w hdT).neg
    have hev : G σ =ᶠ[𝓝 w] fun x ↦ -φ (heatS hD hcomp hV s (t * x + δ₁ / 2) * A *
        heatS hD hcomp hV s (t * (σ (Fin.last m) - x) + δ₂)) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with x hx
      exact hG_eq σ x hx.1.le hx.2.le
    have hval_eq : -φ ((t • (-sqHeatS hD hcomp hV s (t * w + δ₁ / 2)) * A) *
          heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂) +
        (heatS hD hcomp hV s (t * w + δ₁ / 2) * A) *
          ((-t) • (-sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)))) =
        F (simplexSplitLast σ w) := by
      have hsq_re : heatS hD hcomp hV s (δ₁ / 2) * sqHeatS hD hcomp hV s (t * w + δ₁ / 2) =
          sqHeatS hD hcomp hV s (t * w + δ₁) := by
        rw [heatS_def, sqHeatS_def, sqHeatS_def,
          heatOp_mul_absDiracPowHeat _ _ 2 (half_pos hδ₁).le ha']
        congr 1; ring
      have hH_re : heatS hD hcomp hV s (δ₁ / 2) * heatS hD hcomp hV s (t * w + δ₁ / 2) =
          heatS hD hcomp hV s (t * w + δ₁) := by
        rw [heatS_mul_heatS hD hcomp hV s (half_pos hδ₁).le ha'.le]; congr 1; ring
      have hsuf : rawHeatChainSuffixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) =
          1 := by
        cases m with
        | zero => exact rawHeatChainSuffixS_zero _ _ _ _ _ _ _
        | succ m => exact rawHeatChainSuffixS_last _ _ _ _ _ _
      have hop : L * ((t • (-sqHeatS hD hcomp hV s (t * w + δ₁ / 2)) * A) *
            heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂) +
          (heatS hD hcomp hV s (t * w + δ₁ / 2) * A) *
            ((-t) • (-sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)))) =
          (t : ℂ) • (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
            (-(sqHeatS hD hcomp hV s (t * w + δ₁) * A *
                heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) +
              heatS hD hcomp hV s (t * w + δ₁) * A *
                sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))) := by
        have hsmul : ∀ (r : ℝ) (T : H →L[ℂ] H), r • T = (r : ℂ) • T := fun r T ↦ by
          rw [Complex.coe_smul]
        rw [hsmul t, hsmul (-t)]
        simp only [Complex.ofReal_neg, neg_smul, smul_neg, neg_neg, smul_mul_assoc, mul_smul_comm,
          mul_add, neg_mul, mul_neg, L]
        rw [← smul_neg, ← smul_add]
        congr 1
        calc -(rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
                heatS hD hcomp hV s (δ₁ / 2) *
                (sqHeatS hD hcomp hV s (t * w + δ₁ / 2) * A *
                  heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))) +
              rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
                heatS hD hcomp hV s (δ₁ / 2) *
                (heatS hD hcomp hV s (t * w + δ₁ / 2) * A *
                  sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))
            = rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
                (-((heatS hD hcomp hV s (δ₁ / 2) * sqHeatS hD hcomp hV s (t * w + δ₁ / 2)) *
                    A * heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) +
                  (heatS hD hcomp hV s (δ₁ / 2) * heatS hD hcomp hV s (t * w + δ₁ / 2)) *
                    A * sqHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) := by
              noncomm_ring
          _ = _ := by rw [hsq_re, hH_re]; noncomm_ring
      simp only [φ, hilbertTraceMulLeftCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [hop, neg_sqHeatS_mul_add_heatS_mul_sqHeatS_comm hD hcomp hV s hcomm ha hc]
      rw [mul_neg, smul_neg, hilbertTrace_neg, neg_neg, hilbertTrace_smul, mul_add]
      have htc1 : IsTraceClass (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i)
          (Fin.last m) * (diracHeatS hD hcomp hV s (t * w + δ₁) * K_A *
            heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))) := by
        have hdh := (uniform_nuclearENorm_diracHeatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
          hs ha).1
        simpa [mul_assoc] using isTraceClass_mul_left
          (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m))
          (isTraceClass_mul_right (isTraceClass_mul_right hdh K_A) _)
      have htc2 : IsTraceClass (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i)
          (Fin.last m) * (heatS hD hcomp hV s (t * w + δ₁) * K_A *
            diracHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂))) := by
        have hdh := (uniform_nuclearENorm_diracHeatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV
          hs hc).1
        simpa [mul_assoc] using isTraceClass_mul_left
          (rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
            heatS hD hcomp hV s (t * w + δ₁) * K_A) hdh
      rw [hilbertTrace_add htc1 htc2]
      have hu_eq : (fun i : Fin (m + 2) ↦ t * simplexSplitLast σ w i + d i) =
          Fin.snoc (Fin.snoc (fun r : Fin m ↦ t * σ r.castSucc + dL r.castSucc) (t * w + δ₁))
            (t * (σ (Fin.last m) - w) + δ₂) := by
        funext i
        refine Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_ (fun k ↦ ?_) r) i
        · simp [δ₂]
        · simp [δ₁]
        · simp [dL]
      have heq1 : rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
            (diracHeatS hD hcomp hV s (t * w + δ₁) * K_A *
              heatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) =
          rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z K_A)
            (fun i ↦ t * simplexSplitLast σ w i + d i) (Fin.last m).castSucc
            (diracHeatS hD hcomp hV s (t * simplexSplitLast σ w (Fin.last m).castSucc + δ₁)) := by
        rw [hu_eq,
          ← rawHeatChainSlotS_snoc_last_castSucc (u := fun i ↦ t * σ i + dL i),
          rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one]
        simp
      have heq2 : rawHeatChainPrefixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) *
            (heatS hD hcomp hV s (t * w + δ₁) * K_A *
              diracHeatS hD hcomp hV s (t * (σ (Fin.last m) - w) + δ₂)) =
          rawHeatChainSlotS hD hcomp hV s (Fin.snoc Z K_A)
            (fun i ↦ t * simplexSplitLast σ w i + d i) (Fin.last (m + 1))
            (diracHeatS hD hcomp hV s (t * simplexSplitLast σ w (Fin.last (m + 1)) + δ₂)) := by
        rw [hu_eq,
          ← rawHeatChainSlotS_snoc_last_last (u := fun i ↦ t * σ i + dL i),
          rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one]
        simp
      rw [heq1, heq2]
    rw [← hval_eq]
    exact hd_phi.congr_of_eventuallyEq hev
  have hftc := simplexIntegral_ftc_last zero_le_one hF_cont hG_cont hG_deriv
  have hlhs : simplexIntegral (m + 1) F 1 = (t : ℂ) *
      (shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last m).castSucc +
        shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last (m + 1))) := by
    rw [shiftDiracBracket_def, shiftDiracBracket_def,
      ← simplexIntegral_add zero_le_one (hcont_dh (Fin.last m).castSucc)
        (hcont_dh (Fin.last (m + 1))),
      ← simplexIntegral_const_mul]
  rw [← hlhs, hftc]
  have hcontR := continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht
    (Function.update Z (Fin.last m) (Z (Fin.last m) * heatS hD hcomp hV s δ₁ * A)) hdR
  have hcontL := continuousOn_shiftBracket_integrand hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht
    (Function.update Z 0 (A * heatS hD hcomp hV s δ₂ * Z 0)) hdL
  rw [shiftBracket_def, shiftBracket_def, ← simplexIntegral_sub zero_le_one hcontR hcontL]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hsuf : rawHeatChainSuffixS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m) = 1 := by
    cases m with
    | zero => exact rawHeatChainSuffixS_zero _ _ _ _ _ _ _
    | succ m => exact rawHeatChainSuffixS_last _ _ _ _ _ _
  have hG0 : -G σ 0 = hilbertTrace (rawHeatChainS hD hcomp hV s
      (Function.update Z (Fin.last m) (Z (Fin.last m) * heatS hD hcomp hV s δ₁ * A))
      (fun i ↦ t * σ i + dR i)) := by
    simp only [G, neg_neg, mul_zero, zero_add, sub_zero]
    congr 1
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one]
    cases m with
    | zero =>
        rw [rawHeatChainPrefixS_zero, rawHeatChainS_zero]
        have h0 : dR 0 = δ₂ := by
          change Fin.snoc (α := fun _ ↦ ℝ) (fun r : Fin 0 ↦ d r.castSucc.castSucc) δ₂
            (Fin.last 0) = δ₂
          exact Fin.snoc_last (α := fun _ ↦ ℝ) δ₂ _
        simp only [Fin.last_zero, Function.update_self, h0]; noncomm_ring
    | succ m =>
        rw [rawHeatChainPrefixS_last, rawHeatChainS_succ, Function.update_self]
        have hZ' : (fun i : Fin (m + 1) ↦ Function.update Z (Fin.last (m + 1))
            (Z (Fin.last (m + 1)) * heatS hD hcomp hV s δ₁ * A) i.castSucc) =
            fun i ↦ Z i.castSucc :=
          funext fun i ↦ Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
        have hd' : (fun i : Fin (m + 1) ↦ t * σ i.castSucc + dL i.castSucc) =
            fun i ↦ t * σ i.castSucc + dR i.castSucc :=
          funext fun i ↦ by simp [dL, dR]
        have hlastR : dR (Fin.last (m + 1)) = δ₂ := by simp [dR]
        rw [hZ', hd', hlastR]; noncomm_ring
  have hG1 : -G σ (σ (Fin.last m)) = hilbertTrace (rawHeatChainS hD hcomp hV s
      (Function.update Z 0 (A * heatS hD hcomp hV s δ₂ * Z 0))
      (fun i ↦ t * σ i + dL i)) := by
    simp only [G, neg_neg, sub_self, mul_zero, zero_add]
    have hH2_tc : IsTraceClass (heatS hD hcomp hV s δ₂) :=
      (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs hδ₂).1
    have h1 : rawHeatChainSlotS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m)
          (heatS hD hcomp hV s (t * σ (Fin.last m) + δ₁) * A * heatS hD hcomp hV s δ₂) =
        rawHeatChainS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) * (A * heatS hD hcomp hV s δ₂) := by
      have hlastL : dL (Fin.last m) = δ₁ := by simp [dL]
      rw [rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one,
        ← rawHeatChainSlotS_heatS hD hcomp hV s Z (fun i ↦ t * σ i + dL i) (Fin.last m),
        rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf, mul_one, hlastL]
      noncomm_ring
    rw [h1, hilbertTrace_mul_comm _ (isTraceClass_mul_left A hH2_tc)]
    congr 1
    cases m with
    | zero =>
        rw [rawHeatChainS_zero, rawHeatChainS_zero, Function.update_self]; noncomm_ring
    | succ m =>
        rw [rawHeatChainS_def, rawHeatChainS_def, rawHeatChain_eq_head_mul_tail,
          rawHeatChain_eq_head_mul_tail, Function.update_self]
        have hZ' : (fun i : Fin (m + 1) ↦
            Function.update Z 0 (A * heatS hD hcomp hV s δ₂ * Z 0) i.succ) =
            fun i ↦ Z i.succ :=
          funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [hZ']; noncomm_ring
  linear_combination -hG1 + hG0

private lemma isSelfAdjoint_real_smul {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    IsSelfAdjoint (s • V) := by
  rw [IsSelfAdjoint, star_smul, star_trivial, hV.star_eq]

omit [CompleteSpace H] in
private lemma perturbDirac_smul_one_apply (D : H →ₗ.[ℂ] H) (V : H →L[ℂ] H) (s : ℝ)
    (x : H) (hx : x ∈ (perturbDirac D (s • V) 1).domain)
    (hx' : x ∈ (perturbDirac D V s).domain) :
    perturbDirac D (s • V) 1 ⟨x, hx⟩ = perturbDirac D V s ⟨x, hx'⟩ := by
  have h1 := perturbDirac_apply D (s • V) 1 ⟨x, hx⟩
  have h2 := perturbDirac_apply D V s ⟨x, hx'⟩
  simp only [one_smul, smul_apply] at h1
  exact h1.trans h2.symm

private lemma heatS_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    heatS hD hcomp hV s u = heatS hD hcomp (isSelfAdjoint_real_smul hV s) 1 u := by
  have hV' := isSelfAdjoint_real_smul hV s
  have heig : ∀ j, ∃ hj : perturbBasis hD hcomp hV' 1 j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨perturbBasis hD hcomp hV' 1 j, hj⟩ =
        (perturbEig hD hcomp hV' 1 j : ℂ) • perturbBasis hD hcomp hV' 1 j := by
    intro j
    obtain ⟨hj, h⟩ := perturbEig_spec hD hcomp hV' 1 j
    exact ⟨hj, (perturbDirac_smul_one_apply D V s _ hj hj).symm.trans h⟩
  rw [heatS_def (hV := hV')]
  exact heatS_eq_heatOp hD hcomp hV s (perturbBasis hD hcomp hV' 1)
    (perturbEig hD hcomp hV' 1) heig hu

private lemma diracHeatS_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {u : ℝ} (hu : 0 < u) :
    diracHeatS hD hcomp hV s u = diracHeatS hD hcomp (isSelfAdjoint_real_smul hV s) 1 u := by
  have hV' := isSelfAdjoint_real_smul hV s
  have heig : ∀ j, ∃ hj : perturbBasis hD hcomp hV' 1 j ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨perturbBasis hD hcomp hV' 1 j, hj⟩ =
        (perturbEig hD hcomp hV' 1 j : ℂ) • perturbBasis hD hcomp hV' 1 j := by
    intro j
    obtain ⟨hj, h⟩ := perturbEig_spec hD hcomp hV' 1 j
    exact ⟨hj, (perturbDirac_smul_one_apply D V s _ hj hj).symm.trans h⟩
  rw [diracHeatS_def (hV := hV')]
  exact diracHeatS_eq_diracHeat hD hcomp hV s (perturbBasis hD hcomp hV' 1)
    (perturbEig hD hcomp hV' 1) heig hu

private lemma rawHeatChainS_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ), (∀ i, 0 ≤ u i) →
      rawHeatChainS hD hcomp hV s X u =
        rawHeatChainS hD hcomp (isSelfAdjoint_real_smul hV s) 1 X u
  | 0, X, u, hu => by
      rw [rawHeatChainS_zero, rawHeatChainS_zero, heatS_eq_smul_one hD hcomp hV s (hu 0)]
  | m + 1, X, u, hu => by
      rw [rawHeatChainS_succ, rawHeatChainS_succ,
        rawHeatChainS_eq_smul_one hD hcomp hV s _ _ (fun i ↦ hu i.castSucc),
        heatS_eq_smul_one hD hcomp hV s (hu (Fin.last (m + 1)))]

private lemma rawHeatChainSlotS_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ) :
    ∀ {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (u : Fin (m + 1) → ℝ), (∀ i, 0 ≤ u i) →
      ∀ (j : Fin (m + 1)) (M : H →L[ℂ] H),
        rawHeatChainSlotS hD hcomp hV s X u j M =
          rawHeatChainSlotS hD hcomp (isSelfAdjoint_real_smul hV s) 1 X u j M
  | 0, X, u, _, j, M => by
      simp only [rawHeatChainSlotS_def, rawHeatChainSlot_zero]
  | m + 1, X, u, hu, j, M => by
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [rawHeatChainSlotS_def, rawHeatChainSlot_last]
        rw [← rawHeatChainS_def, ← rawHeatChainS_def,
          rawHeatChainS_eq_smul_one hD hcomp hV s _ _ (fun i ↦ hu i.castSucc)]
      · simp only [rawHeatChainSlotS_def, rawHeatChainSlot_castSucc]
        rw [← rawHeatChainSlotS_def, ← rawHeatChainSlotS_def, ← heatS_def, ← heatS_def,
          rawHeatChainSlotS_eq_smul_one hD hcomp hV s _ _ (fun i ↦ hu i.castSucc) j' M,
          heatS_eq_smul_one hD hcomp hV s (hu (Fin.last (m + 1)))]

private lemma shiftBracket_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 ≤ δ i) :
    shiftBracket hD hcomp hV s t X δ =
      shiftBracket hD hcomp (isSelfAdjoint_real_smul hV s) 1 t X δ := by
  rw [shiftBracket_def, shiftBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  congr 1
  exact rawHeatChainS_eq_smul_one hD hcomp hV s X _ fun i ↦
    add_nonneg (mul_nonneg ht ((mem_simplexSet.mp hσ).1 i)) (hδ i)

private lemma shiftDiracBracket_eq_smul_one {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) (s : ℝ)
    {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H))
    {δ : Fin (m + 1) → ℝ} (hδ : ∀ i, 0 < δ i) (j : Fin (m + 1)) :
    shiftDiracBracket hD hcomp hV s t X δ j =
      shiftDiracBracket hD hcomp (isSelfAdjoint_real_smul hV s) 1 t X δ j := by
  rw [shiftDiracBracket_def, shiftDiracBracket_def]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  have hu_pos : ∀ i, 0 < t * σ i + δ i := fun i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg ht ((mem_simplexSet.mp hσ).1 i)) (hδ i)
  congr 1
  rw [diracHeatS_eq_smul_one hD hcomp hV s (hu_pos j)]
  exact rawHeatChainSlotS_eq_smul_one hD hcomp hV s X _ (fun i ↦ (hu_pos i).le) j _

private theorem shiftDiracBracket_ftc_of_abs_le_two {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ) (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 < t)
    {m : ℕ} (Y : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : (perturbDirac D V s).domain, ∃ hAy : A y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨A y, hAy⟩ - A (perturbDirac D V s y) = K_A y)
    {δ : Fin (m + 2) → ℝ} (hδ : ∀ i, 0 < δ i) :
    (t : ℂ) *
      (shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.castSucc +
        shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.succ) =
      shiftBracket hD hcomp hV s t
        (Function.update Y j (Y j * heatS hD hcomp hV s (δ j.castSucc) * A))
        (Fin.removeNth j.castSucc δ) -
      shiftBracket hD hcomp hV s t
        (Function.update Y (finRotate (m + 1) j)
          (A * heatS hD hcomp hV s (δ j.succ) * Y (finRotate (m + 1) j)))
        (Fin.removeNth j.succ δ) := by
  set ρ₁ : Equiv.Perm (Fin (m + 1)) := finRotate (m + 1) ^ (j.val + 1)
  set ρ₂ : Equiv.Perm (Fin (m + 2)) := finRotate (m + 2) ^ (j.val + 2)
  set Z : Fin (m + 1) → (H →L[ℂ] H) := fun r ↦ Y (ρ₁ r)
  set d : Fin (m + 2) → ℝ := fun i ↦ δ (ρ₂ i)
  have h1 : shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.castSucc =
      shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last m).castSucc := by
    rw [← shiftDiracBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht.le
      (Fin.insertNth j.succ K_A Y) hδ j.castSucc (j.val + 2)]
    have hsym : ρ₂.symm j.castSucc = (Fin.last m).castSucc := by
      apply ρ₂.injective
      rw [Equiv.apply_symm_apply, finRotate_pow_insert_last_castSucc]
    rw [insertNth_succ_comp_finRotate_pow, hsym]
  have h2 : shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.succ =
      shiftDiracBracket hD hcomp hV s t (Fin.snoc Z K_A) d (Fin.last (m + 1)) := by
    rw [← shiftDiracBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht.le
      (Fin.insertNth j.succ K_A Y) hδ j.succ (j.val + 2)]
    have hsym : ρ₂.symm j.succ = Fin.last (m + 1) := by
      apply ρ₂.injective
      rw [Equiv.apply_symm_apply, finRotate_pow_insert_last]
    rw [insertNth_succ_comp_finRotate_pow, hsym]
  have hR : shiftBracket hD hcomp hV s t
      (Function.update Y j (Y j * heatS hD hcomp hV s (δ j.castSucc) * A))
      (Fin.removeNth j.castSucc δ) =
      shiftBracket hD hcomp hV s t
        (Function.update Z (Fin.last m) (Z (Fin.last m) * heatS hD hcomp hV s
          (d (Fin.last m).castSucc) * A))
        (Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) (d (Fin.last (m + 1)))) := by
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _
      (δ := Fin.removeNth j.castSucc δ) (fun i ↦ (hδ _).le) (j.val + 1)]
    have hX : (fun r ↦ Function.update Y j (Y j * heatS hD hcomp hV s (δ j.castSucc) * A) (ρ₁ r)) =
        Function.update Z (Fin.last m)
          (Z (Fin.last m) * heatS hD hcomp hV s (d (Fin.last m).castSucc) * A) := by
      funext r
      by_cases hr : r = Fin.last m
      · subst hr
        simp only [Z, d, ρ₁, ρ₂, finRotate_pow_succ_last, finRotate_pow_insert_last_castSucc,
          Function.update_self]
      · have hne : ρ₁ r ≠ j := fun h ↦ hr (ρ₁.injective (h.trans (finRotate_pow_succ_last j).symm))
        simp [Z, hr, hne]
    rw [hX, removeNth_castSucc_comp_finRotate_pow]
    congr 1; simp [d, ρ₂, finRotate_pow_insert_last]
  have hL : shiftBracket hD hcomp hV s t
      (Function.update Y (finRotate (m + 1) j)
        (A * heatS hD hcomp hV s (δ j.succ) * Y (finRotate (m + 1) j)))
      (Fin.removeNth j.succ δ) =
      shiftBracket hD hcomp hV s t
        (Function.update Z 0 (A * heatS hD hcomp hV s (d (Fin.last (m + 1))) * Z 0))
        (Fin.snoc (fun r : Fin m ↦ d r.castSucc.castSucc) (d (Fin.last m).castSucc)) := by
    rw [← shiftBracket_comp_finRotate_pow hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht _
      (δ := Fin.removeNth j.succ δ) (fun i ↦ (hδ _).le) (j.val + 1)]
    have hX : (fun r ↦ Function.update Y (finRotate (m + 1) j)
          (A * heatS hD hcomp hV s (δ j.succ) * Y (finRotate (m + 1) j)) (ρ₁ r)) =
        Function.update Z 0 (A * heatS hD hcomp hV s (d (Fin.last (m + 1))) * Z 0) := by
      funext r
      by_cases hr : r = 0
      · subst hr
        simp only [Z, d, ρ₁, ρ₂, finRotate_pow_succ_zero, finRotate_pow_insert_last,
          Function.update_self]
      · have hne : ρ₁ r ≠ finRotate (m + 1) j :=
          fun h ↦ hr (ρ₁.injective (h.trans (finRotate_pow_succ_zero j).symm))
        dsimp only [Z]
        rw [Function.update_of_ne hne, Function.update_of_ne hr]
    rw [hX, removeNth_succ_comp_finRotate_pow]
    congr 1; simp [d, ρ₂, finRotate_pow_insert_last_castSucc]
  rw [h1, h2, hR, hL]
  exact shiftDiracBracket_ftc_last hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs ht Z hcomm
    (fun i ↦ hδ (ρ₂ i))

/-- **Commutator FTC identity for arbitrary perturbation parameter `s : ℝ`, arbitrary slot
`j : Fin (m + 1)`, and arbitrary positive shifts `δ : Fin (m + 2) → ℝ`**. -/
theorem shiftDiracBracket_ftc {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (ht : 0 < t)
    {m : ℕ} (Y : Fin (m + 1) → (H →L[ℂ] H)) (j : Fin (m + 1)) {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : (perturbDirac D V s).domain, ∃ hAy : A y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨A y, hAy⟩ - A (perturbDirac D V s y) = K_A y)
    {δ : Fin (m + 2) → ℝ} (hδ : ∀ i, 0 < δ i) :
    (t : ℂ) *
      (shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.castSucc +
        shiftDiracBracket hD hcomp hV s t (Fin.insertNth j.succ K_A Y) δ j.succ) =
      shiftBracket hD hcomp hV s t
        (Function.update Y j (Y j * heatS hD hcomp hV s (δ j.castSucc) * A))
        (Fin.removeNth j.castSucc δ) -
      shiftBracket hD hcomp hV s t
        (Function.update Y (finRotate (m + 1) j)
          (A * heatS hD hcomp hV s (δ j.succ) * Y (finRotate (m + 1) j)))
        (Fin.removeNth j.succ δ) := by
  have hcomm' : ∀ y : (perturbDirac D (s • V) 1).domain,
      ∃ hAy : A y ∈ (perturbDirac D (s • V) 1).domain,
        perturbDirac D (s • V) 1 ⟨A y, hAy⟩ - A (perturbDirac D (s • V) 1 y) = K_A y := by
    rintro ⟨y, hy⟩
    obtain ⟨hAy, h⟩ := hcomm ⟨y, hy⟩
    exact ⟨hAy, by
      rw [perturbDirac_smul_one_apply D V s (A y) hAy hAy,
        perturbDirac_smul_one_apply D V s y hy hy]
      exact h⟩
  rw [shiftDiracBracket_eq_smul_one hD hcomp hV s ht.le _ hδ,
    shiftDiracBracket_eq_smul_one hD hcomp hV s ht.le _ hδ,
    shiftBracket_eq_smul_one hD hcomp hV s ht.le _ (δ := Fin.removeNth j.castSucc δ)
      (fun i ↦ (hδ _).le),
    shiftBracket_eq_smul_one hD hcomp hV s ht.le _ (δ := Fin.removeNth j.succ δ)
      (fun i ↦ (hδ _).le),
    heatS_eq_smul_one hD hcomp hV s (hδ j.castSucc).le,
    heatS_eq_smul_one hD hcomp hV s (hδ j.succ).le]
  exact shiftDiracBracket_ftc_of_abs_le_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
    (isSelfAdjoint_real_smul hV s) (by norm_num) ht Y j hcomm' hδ

/-! ### 3. Grading / Anticommutator Identity at Slot `0` (`shiftDiracBracket_grading_zero`) -/

private theorem shiftDiracBracket_grading_zero_of_abs_le_two {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H)
    (lam₀ : κ → ℝ) (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (hs : |s| ≤ 2) (ht : 0 ≤ t)
    {m : ℕ} (U : Fin (m + 2) → (H →L[ℂ] H)) {C : H →L[ℂ] H}
    (hanti : ∀ y : (perturbDirac D V s).domain, ∃ hUy : U 0 y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨U 0 y, hUy⟩ + U 0 (perturbDirac D V s y) = C y)
    {δ : Fin (m + 2) → ℝ} (hδ : ∀ i, 0 < δ i) :
    shiftDiracBracket hD hcomp hV s t U δ (Fin.last (m + 1)) +
        shiftDiracBracket hD hcomp hV s t U δ 0 =
      shiftBracket hD hcomp hV s t (Function.update U 0 C) δ := by
  have hcont_dh : ∀ j : Fin (m + 2), ContinuousOn (fun σ : Fin (m + 2) → ℝ ↦
      hilbertTrace (rawHeatChainSlotS hD hcomp hV s U (fun i ↦ t * σ i + δ i) j
        (diracHeatS hD hcomp hV s (t * σ j + δ j)))) (simplexSet (m + 1) 1) := fun j ↦ by
    have hmap : Continuous (fun σ : Fin (m + 2) → ℝ ↦ (s, fun i ↦ t * σ i + δ i)) :=
      continuous_const.prodMk (continuous_pi fun i ↦
        (continuous_const.mul (continuous_apply i)).add continuous_const)
    exact (continuousOn_hilbertTrace_rawHeatChainSlotS_diracHeatS hD hcomp b₀ lam₀ heig₀ hfin hs₀
      hsumm hV U j).comp (hmap.continuousOn (s := simplexSet (m + 1) 1))
      fun σ hσ ↦ ⟨trivial, fun i ↦ by
        linarith [mul_nonneg ht ((mem_simplexSet.mp hσ).1 i), hδ i]⟩
  rw [shiftDiracBracket_def, shiftDiracBracket_def, shiftBracket_def,
    ← simplexIntegral_add zero_le_one (hcont_dh (Fin.last (m + 1))) (hcont_dh 0)]
  refine simplexIntegral_congr zero_le_one fun σ hσ ↦ ?_
  set u : Fin (m + 2) → ℝ := fun i ↦ t * σ i + δ i
  have hu_pos : ∀ i, 0 < u i := fun i ↦ by
    linarith [mul_nonneg ht ((mem_simplexSet.mp hσ).1 i), hδ i]
  set W : H →L[ℂ] H := rawHeatChainSlotS hD hcomp hV s (fun i : Fin (m + 1) ↦ U i.succ)
    (fun i : Fin (m + 1) ↦ u i.succ) (Fin.last m) 1
  have hW_mul : ∀ M : H →L[ℂ] H,
      rawHeatChainSlotS hD hcomp hV s (fun i : Fin (m + 1) ↦ U i.succ)
        (fun i : Fin (m + 1) ↦ u i.succ) (Fin.last m) M = W * M := fun M ↦ by
    have hsuf : rawHeatChainSuffixS hD hcomp hV s (fun i : Fin (m + 1) ↦ U i.succ)
        (fun i : Fin (m + 1) ↦ u i.succ) (Fin.last m) = 1 := by
      cases m with
      | zero => exact rawHeatChainSuffixS_zero _ _ _ _ _ _ _
      | succ m => exact rawHeatChainSuffixS_last _ _ _ _ _ _
    dsimp [W]
    rw [rawHeatChainSlotS_eq_prefix_mul_suffix, rawHeatChainSlotS_eq_prefix_mul_suffix, hsuf,
      mul_one, mul_one, mul_one]
  have hDH_last_tc : IsTraceClass (diracHeatS hD hcomp hV s (u (Fin.last (m + 1)))) :=
    (uniform_nuclearENorm_diracHeatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs
      (hu_pos _)).1
  have hH_last_tc : IsTraceClass (heatS hD hcomp hV s (u (Fin.last (m + 1)))) :=
    (uniform_nuclearENorm_heatS_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm hV hs (hu_pos _)).1
  have h1 : hilbertTrace (rawHeatChainSlotS hD hcomp hV s U u (Fin.last (m + 1))
        (diracHeatS hD hcomp hV s (u (Fin.last (m + 1))))) =
      hilbertTrace (diracHeatS hD hcomp hV s (u (Fin.last (m + 1))) * U 0 *
        heatS hD hcomp hV s (u 0) * W) := by
    have hhead : rawHeatChainSlotS hD hcomp hV s U u (Fin.last (m + 1))
          (diracHeatS hD hcomp hV s (u (Fin.last (m + 1)))) =
        (U 0 * heatS hD hcomp hV s (u 0) * W) *
          diracHeatS hD hcomp hV s (u (Fin.last (m + 1))) := by
      have hs := rawHeatChainSlot_succ_eq_head_mul_tail (perturbBasis hD hcomp hV s)
        (perturbEig hD hcomp hV s) U u (Fin.last m)
        (diracHeatS hD hcomp hV s (u (Fin.last (m + 1))))
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hfl] at hs
      rw [rawHeatChainSlotS_def, hs, ← rawHeatChainSlotS_def, hW_mul, heatS_def]; noncomm_ring
    rw [hhead, hilbertTrace_mul_comm _ hDH_last_tc]; congr 1
  have h2 : hilbertTrace (rawHeatChainSlotS hD hcomp hV s U u 0
        (diracHeatS hD hcomp hV s (u 0))) =
      hilbertTrace (heatS hD hcomp hV s (u (Fin.last (m + 1))) * U 0 *
        diracHeatS hD hcomp hV s (u 0) * W) := by
    have hhead : rawHeatChainSlotS hD hcomp hV s U u 0 (diracHeatS hD hcomp hV s (u 0)) =
        (U 0 * diracHeatS hD hcomp hV s (u 0) * W) *
          heatS hD hcomp hV s (u (Fin.last (m + 1))) := by
      have hs := rawHeatChainSlot_zero_eq_head_mul_tail (perturbBasis hD hcomp hV s)
        (perturbEig hD hcomp hV s) U u (diracHeatS hD hcomp hV s (u 0))
      rw [rawHeatChainSlotS_def, hs, ← rawHeatChainS_def,
        ← rawHeatChainSlotS_heatS hD hcomp hV s _ _ (Fin.last m), hW_mul]
      have hfl : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hfl]; noncomm_ring
    rw [hhead, hilbertTrace_mul_comm _ hH_last_tc]; congr 1
  have htc1 : IsTraceClass (diracHeatS hD hcomp hV s (u (Fin.last (m + 1))) * U 0 *
      heatS hD hcomp hV s (u 0) * W) :=
    isTraceClass_mul_right (isTraceClass_mul_right (isTraceClass_mul_right hDH_last_tc _) _) _
  have htc2 : IsTraceClass (heatS hD hcomp hV s (u (Fin.last (m + 1))) * U 0 *
      diracHeatS hD hcomp hV s (u 0) * W) :=
    isTraceClass_mul_right (isTraceClass_mul_right (isTraceClass_mul_right hH_last_tc _) _) _
  rw [h1, h2, ← hilbertTrace_add htc1 htc2, ← add_mul,
    diracHeatS_mul_grading_add_mul_diracHeatS hD hcomp hV s hanti (hu_pos _) (hu_pos _)]
  have h3 : heatS hD hcomp hV s (u (Fin.last (m + 1))) * C * heatS hD hcomp hV s (u 0) * W =
      heatS hD hcomp hV s (u (Fin.last (m + 1))) * (C * heatS hD hcomp hV s (u 0) * W) := by
    noncomm_ring
  rw [h3, ← hilbertTrace_mul_comm _ hH_last_tc]
  congr 1
  rw [rawHeatChainS_def, rawHeatChain_eq_head_mul_tail, Function.update_self, ← heatS_def]
  have hU' : (fun i : Fin (m + 1) ↦ Function.update U 0 C i.succ) = fun i ↦ U i.succ :=
    funext fun i ↦ Function.update_of_ne (Fin.succ_ne_zero i) _ _
  rw [hU', ← rawHeatChainS_def, ← rawHeatChainSlotS_heatS hD hcomp hV s _ _ (Fin.last m), hW_mul]
  have hfl : (Fin.last m).succ = Fin.last (m + 1) := rfl
  rw [hfl]; noncomm_ring

/-- **Grading anticommutator identity for arbitrary perturbation parameter `s : ℝ`**: if
`D_s (U 0) + (U 0) D_s = C`, then
`shiftDiracBracket U δ (Fin.last (m + 1)) + shiftDiracBracket U δ 0` equals
`shiftBracket (update U 0 C) δ`. -/
theorem shiftDiracBracket_grading_zero {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hcomp : D.HasCompactResolvent) (b₀ : HilbertBasis κ ℂ H) (lam₀ : κ → ℝ)
    (heig₀ : ∀ k, ∃ hk : b₀ k ∈ D.domain, D ⟨b₀ k, hk⟩ = (lam₀ k : ℂ) • b₀ k)
    (hfin : {k : κ | lam₀ k = 0}.Finite) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hsumm : Summable (fun k : κ ↦ if lam₀ k = 0 then (0 : ℝ) else |lam₀ k| ^ (-s₀)))
    {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) {s t : ℝ} (ht : 0 ≤ t)
    {m : ℕ} (U : Fin (m + 2) → (H →L[ℂ] H)) {C : H →L[ℂ] H}
    (hanti : ∀ y : (perturbDirac D V s).domain, ∃ hUy : U 0 y ∈ (perturbDirac D V s).domain,
      perturbDirac D V s ⟨U 0 y, hUy⟩ + U 0 (perturbDirac D V s y) = C y)
    {δ : Fin (m + 2) → ℝ} (hδ : ∀ i, 0 < δ i) :
    shiftDiracBracket hD hcomp hV s t U δ (Fin.last (m + 1)) +
        shiftDiracBracket hD hcomp hV s t U δ 0 =
      shiftBracket hD hcomp hV s t (Function.update U 0 C) δ := by
  have hanti' : ∀ y : (perturbDirac D (s • V) 1).domain,
      ∃ hUy : U 0 y ∈ (perturbDirac D (s • V) 1).domain,
        perturbDirac D (s • V) 1 ⟨U 0 y, hUy⟩ + U 0 (perturbDirac D (s • V) 1 y) = C y := by
    rintro ⟨y, hy⟩
    obtain ⟨hUy, h⟩ := hanti ⟨y, hy⟩
    exact ⟨hUy, by
      rw [perturbDirac_smul_one_apply D V s (U 0 y) hUy hUy,
        perturbDirac_smul_one_apply D V s y hy hy]
      exact h⟩
  rw [shiftDiracBracket_eq_smul_one hD hcomp hV s ht _ hδ,
    shiftDiracBracket_eq_smul_one hD hcomp hV s ht _ hδ,
    shiftBracket_eq_smul_one hD hcomp hV s ht _ (fun i ↦ (hδ i).le)]
  exact shiftDiracBracket_grading_zero_of_abs_le_two hD hcomp b₀ lam₀ heig₀ hfin hs₀ hsumm
    (isSelfAdjoint_real_smul hV s) (by norm_num) ht U hanti' hδ

end TransgressionBracket

end PaperLib.Analysis.KasparovAssembly.ConnesMoscovici
end
