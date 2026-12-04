module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2QuantumMod

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Tensor Products and Skew-Derivation Commutators for $U_v(\mathfrak{g}_2)$

This module equips `G2WeightMod F v` with tensor products and proves the skew-derivation
commutator identities needed for equivariance of Lusztig's quasi-$\mathcal{R}$-matrix:

- Tensor product `G2WeightMod.tensor` with raising/lowering actions
  $\Delta(E_i) = E_i \otimes 1 + K_i \otimes E_i$ and
  $\Delta(F_i) = F_i \otimes K_i^{-1} + 1 \otimes F_i$.
- Iterated coproduct formulas `evalWordList_tensorE`, `evalWordList_tensorF`, and radical
  annihilation `evalFree_tensorE_rad`, `evalFree_tensorF_rad`.
- Skew-derivation commutator identities `comm_actE_evalWordF`, `comm_actF_evalWordE`,
  `comm_actE_evalF_add`, and `comm_actF_evalE_add`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TensorProduct

variable {F : Type*} [Field F] {v : Fˣ} (M N : G2WeightMod F v)

/-- Raising operator on `M ⊗ N`: $\Delta(E_i) = E_i \otimes 1 + K_i \otimes E_i$. -/
def tensorActE (i : Fin 2) : Module.End F (M.ι × N.ι → F) :=
  kronMap (M.actE i) LinearMap.id + kronMap (M.opK i) (N.actE i)

lemma tensorActE_def (i : Fin 2) :
    tensorActE M N i = kronMap (M.actE i) LinearMap.id + kronMap (M.opK i) (N.actE i) := rfl

/-- Lowering operator on `M ⊗ N`: $\Delta(F_i) = F_i \otimes K_i^{-1} + 1 \otimes F_i$. -/
def tensorActF (i : Fin 2) : Module.End F (M.ι × N.ι → F) :=
  kronMap (M.actF i) (N.opKInv i) + kronMap LinearMap.id (N.actF i)

lemma tensorActF_def (i : Fin 2) :
    tensorActF M N i = kronMap (M.actF i) (N.opKInv i) + kronMap LinearMap.id (N.actF i) := rfl

/-- Auxiliary finite set of multidegree splits `(ν₁, ν₂)` summing to `ν`. -/
def degSplits (ν : ℕ × ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1)) ×ˢ
    (Finset.range (ν.1 + 1) ×ˢ Finset.range (ν.2 + 1))).filter (fun p ↦ p.1 + p.2 = ν)

lemma mem_degSplits_iff {ν ν₁ ν₂ : ℕ × ℕ} :
    (ν₁, ν₂) ∈ degSplits ν ↔ ν₁ + ν₂ = ν := by
  simp only [degSplits, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.ext_iff, Prod.fst_add, Prod.snd_add]
  constructor
  · intro h; exact h.2
  · intro ⟨h1, h2⟩; exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨h1, h2⟩⟩

lemma sum_degSplits_add_left {α : Type*} [AddCommMonoid α] (i : Fin 2) (ν : ℕ × ℕ)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → α) :
    (∑ q ∈ degSplits (g2UnitDeg i + ν),
      if g2HasLetter i q.1 then f (g2PredDeg i q.1, q.2) else 0) =
    ∑ p ∈ degSplits ν, f p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q ↦ (g2PredDeg i q.1, q.2))
    (fun p ↦ (g2UnitDeg i + p.1, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q₁, q₂⟩ hq
    simp only [Finset.mem_filter, mem_degSplits_iff] at hq ⊢
    apply add_left_cancel (a := g2UnitDeg i)
    rw [← add_assoc, g2UnitDeg_add_predDeg hq.2, hq.1]
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_filter, mem_degSplits_iff] at hp ⊢
    exact ⟨by rw [add_assoc, hp], g2HasLetter_add i p₁⟩
  · rintro ⟨q₁, q₂⟩ hq
    simp only [Finset.mem_filter] at hq
    exact Prod.ext (g2UnitDeg_add_predDeg hq.2) rfl
  · rintro ⟨p₁, p₂⟩ _
    exact Prod.ext (g2PredDeg_add i p₁) rfl
  · intro _ _; rfl

lemma sum_degSplits_add_right {α : Type*} [AddCommMonoid α] (i : Fin 2) (ν : ℕ × ℕ)
    (f : (ℕ × ℕ) × (ℕ × ℕ) → α) :
    (∑ q ∈ degSplits (g2UnitDeg i + ν),
      if g2HasLetter i q.2 then f (q.1, g2PredDeg i q.2) else 0) =
    ∑ p ∈ degSplits ν, f p := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q ↦ (q.1, g2PredDeg i q.2))
    (fun p ↦ (p.1, g2UnitDeg i + p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨q₁, q₂⟩ hq
    simp only [Finset.mem_filter, mem_degSplits_iff] at hq ⊢
    apply add_left_cancel (a := g2UnitDeg i)
    rw [add_left_comm, g2UnitDeg_add_predDeg hq.2, hq.1]
  · rintro ⟨p₁, p₂⟩ hp
    simp only [Finset.mem_filter, mem_degSplits_iff] at hp ⊢
    exact ⟨by rw [add_left_comm, hp], g2HasLetter_add i p₂⟩
  · rintro ⟨q₁, q₂⟩ hq
    simp only [Finset.mem_filter] at hq
    exact Prod.ext rfl (g2UnitDeg_add_predDeg hq.2)
  · rintro ⟨p₁, p₂⟩ _
    exact Prod.ext rfl (g2PredDeg_add i p₂)
  · intro _ _; rfl

/-- Iterated coproduct formula for `tensorActE`:
$\Delta(E_w) = \sum_{\nu_1 + \nu_2 = |w|} \sum_{u_1, u_2} r(w)_{u_2, u_1}
(K_{|u_2|} E_{u_1}) \otimes E_{u_2}$. -/
theorem evalWordList_tensorE (w : List (Fin 2)) :
    evalWordList (tensorActE M N) w =
      ∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
        coprodCoeff v w u₂.1 u₁.1 •
          kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1) := by
  induction w with
  | nil =>
    have hsplit : degSplits (wordDeg ([] : List (Fin 2))) = {((0, 0), (0, 0))} := by
      rw [wordDeg_nil]
      ext ⟨a, b⟩
      simp only [mem_degSplits_iff, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [hsplit, Finset.sum_singleton, Fintype.sum_unique, Fintype.sum_unique]
    change LinearMap.id = coprodCoeff v [] [] [] • kronMap (M.opKDeg (0, 0) ∘ₗ LinearMap.id)
      LinearMap.id
    simp
  | cons i w ih =>
    rw [evalWordList_cons, ih]
    have hstep :
        tensorActE M N i ∘ₗ
          (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
            coprodCoeff v w u₂.1 u₁.1 •
              kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1)) =
        (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.2) * coprodCoeff v w u₂.1 u₁.1) •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE (i :: u₁.1))
              (evalWordList N.actE u₂.1)) +
        (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          coprodCoeff v w u₂.1 u₁.1 •
            kronMap (M.opKDeg (g2UnitDeg i + p.2) ∘ₗ evalWordList M.actE u₁.1)
              (evalWordList N.actE (i :: u₂.1))) := by
      rw [tensorActE, LinearMap.add_comp, linMap_comp_sum, linMap_comp_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [LinearMap.comp_smul, kronMap_comp, LinearMap.id_comp, ← LinearMap.comp_assoc,
          M.actE_comp_opKDeg p.2 i, LinearMap.smul_comp, kronMap_smul_left, smul_smul,
          LinearMap.comp_assoc, evalWordList_cons]
        congr 1; ring
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [LinearMap.comp_smul, kronMap_comp, ← LinearMap.comp_assoc,
          G2WeightMod.opK_def, ← M.opKDeg_add (g2UnitDeg i) p.2, evalWordList_cons]
    rw [hstep]
    symm
    have hRHS_split (p : (ℕ × ℕ) × (ℕ × ℕ)) :
        (∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          coprodCoeff v (i :: w) u₂.1 u₁.1 •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1)) =
        (if g2HasLetter i p.1 then
          ∑ u₁' : G2Word (g2PredDeg i p.1), ∑ u₂ : G2Word p.2,
            ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.2) * coprodCoeff v w u₂.1 u₁'.1) •
              kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE (i :: u₁'.1))
                (evalWordList N.actE u₂.1)
          else 0) +
        (if g2HasLetter i p.2 then
          ∑ u₁ : G2Word p.1, ∑ u₂' : G2Word (g2PredDeg i p.2),
            coprodCoeff v w u₂'.1 u₁.1 •
              kronMap (M.opKDeg (g2UnitDeg i + g2PredDeg i p.2) ∘ₗ evalWordList M.actE u₁.1)
                (evalWordList N.actE (i :: u₂'.1))
          else 0) := by
      have hterm (u₁ : G2Word p.1) (u₂ : G2Word p.2) :
          coprodCoeff v (i :: w) u₂.1 u₁.1 •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1) =
          (match u₁.1 with
            | j :: u₁' => if j = i then
                ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.2) * coprodCoeff v w u₂.1 u₁') •
                  kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE (i :: u₁'))
                    (evalWordList N.actE u₂.1)
              else 0
            | [] => 0) +
          (match u₂.1 with
            | j :: u₂' => if j = i then
                coprodCoeff v w u₂' u₁.1 •
                  kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1)
                    (evalWordList N.actE (i :: u₂'))
              else 0
            | [] => 0) := by
        rw [coprodCoeff_cons, add_smul, add_comm, u₂.2]
        congr 1
        · cases u₁.1 with
          | nil => simp
          | cons j u₁' => by_cases hji : j = i <;> simp [hji]
        · cases u₂.1 with
          | nil => simp
          | cons j u₂' => by_cases hji : j = i <;> simp [hji]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        have h1 (u₂ : G2Word p.2) := sum_match_cons_g2Word i p.1 (fun u₁' ↦
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.2) * coprodCoeff v w u₂.1 u₁') •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE (i :: u₁')) (evalWordList N.actE u₂.1))
        refine (Finset.sum_congr rfl fun u₂ _ ↦ h1 u₂).trans ?_
        by_cases h1p : g2HasLetter i p.1 = true
        · simp only [h1p, ↓reduceIte]; rw [Finset.sum_comm]
        · have hf : g2HasLetter i p.1 = false := Bool.eq_false_iff.mpr h1p
          simp [hf]
      · have h2 (u₁ : G2Word p.1) := sum_match_cons_g2Word i p.2 (fun u₂' ↦
          coprodCoeff v w u₂' u₁.1 •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE (i :: u₂')))
        refine (Finset.sum_congr rfl fun u₁ _ ↦ h2 u₁).trans ?_
        by_cases h2p : g2HasLetter i p.2 = true
        · simp only [h2p, ↓reduceIte, g2UnitDeg_add_predDeg h2p]
        · have hf : g2HasLetter i p.2 = false := Bool.eq_false_iff.mpr h2p
          simp [hf]
    rw [wordDeg_cons]
    simp_rw [hRHS_split, Finset.sum_add_distrib]
    congr 1
    · exact sum_degSplits_add_left i (wordDeg w) (fun p ↦
        ∑ u₁' : G2Word p.1, ∑ u₂ : G2Word p.2,
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.2) * coprodCoeff v w u₂.1 u₁'.1) •
            kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE (i :: u₁'.1))
              (evalWordList N.actE u₂.1))
    · exact sum_degSplits_add_right i (wordDeg w) (fun p ↦
        ∑ u₁ : G2Word p.1, ∑ u₂' : G2Word p.2,
          coprodCoeff v w u₂'.1 u₁.1 •
            kronMap (M.opKDeg (g2UnitDeg i + p.2) ∘ₗ evalWordList M.actE u₁.1)
              (evalWordList N.actE (i :: u₂'.1)))

/-- Iterated coproduct formula for `tensorActF`:
$\Delta(F_w) = \sum_{\nu_1 + \nu_2 = |w|} \sum_{u_1, u_2} r(w)_{u_1, u_2}
F_{u_1} \otimes (K_{|u_1|}^{-1} F_{u_2})$. -/
theorem evalWordList_tensorF (w : List (Fin 2)) :
    evalWordList (tensorActF M N) w =
      ∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
        coprodCoeff v w u₁.1 u₂.1 •
          kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) := by
  induction w with
  | nil =>
    have hsplit : degSplits (wordDeg ([] : List (Fin 2))) = {((0, 0), (0, 0))} := by
      rw [wordDeg_nil]
      ext ⟨a, b⟩
      simp only [mem_degSplits_iff, Finset.mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
      omega
    rw [hsplit, Finset.sum_singleton, Fintype.sum_unique, Fintype.sum_unique]
    change LinearMap.id = coprodCoeff v [] [] [] • kronMap LinearMap.id
      (N.opKDegInv (0, 0) ∘ₗ LinearMap.id)
    simp
  | cons i w ih =>
    rw [evalWordList_cons, ih]
    have hstep :
        tensorActF M N i ∘ₗ
          (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
            coprodCoeff v w u₁.1 u₂.1 •
              kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1)) =
        (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          coprodCoeff v w u₁.1 u₂.1 •
            kronMap (evalWordList M.actF (i :: u₁.1))
              (N.opKDegInv (g2UnitDeg i + p.1) ∘ₗ evalWordList N.actF u₂.1)) +
        (∑ p ∈ degSplits (wordDeg w), ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.1) * coprodCoeff v w u₁.1 u₂.1) •
            kronMap (evalWordList M.actF u₁.1)
              (N.opKDegInv p.1 ∘ₗ evalWordList N.actF (i :: u₂.1))) := by
      rw [tensorActF, LinearMap.add_comp, linMap_comp_sum, linMap_comp_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [LinearMap.comp_smul, kronMap_comp, ← LinearMap.comp_assoc,
          G2WeightMod.opKInv_def, ← N.opKDegInv_add (g2UnitDeg i) p.1, evalWordList_cons]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [linMap_comp_sum]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [LinearMap.comp_smul, kronMap_comp, LinearMap.id_comp, ← LinearMap.comp_assoc,
          N.actF_comp_opKDegInv p.1 i, LinearMap.smul_comp, kronMap_smul_right, smul_smul,
          LinearMap.comp_assoc, evalWordList_cons]
        congr 1; ring
    rw [hstep]
    symm
    have hRHS_split (p : (ℕ × ℕ) × (ℕ × ℕ)) :
        (∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
          coprodCoeff v (i :: w) u₁.1 u₂.1 •
            kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1)) =
        (if g2HasLetter i p.1 then
          ∑ u₁' : G2Word (g2PredDeg i p.1), ∑ u₂ : G2Word p.2,
            coprodCoeff v w u₁'.1 u₂.1 •
              kronMap (evalWordList M.actF (i :: u₁'.1))
                (N.opKDegInv (g2UnitDeg i + g2PredDeg i p.1) ∘ₗ evalWordList N.actF u₂.1)
          else 0) +
        (if g2HasLetter i p.2 then
          ∑ u₁ : G2Word p.1, ∑ u₂' : G2Word (g2PredDeg i p.2),
            ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.1) * coprodCoeff v w u₁.1 u₂'.1) •
              kronMap (evalWordList M.actF u₁.1)
                (N.opKDegInv p.1 ∘ₗ evalWordList N.actF (i :: u₂'.1))
          else 0) := by
      have hterm (u₁ : G2Word p.1) (u₂ : G2Word p.2) :
          coprodCoeff v (i :: w) u₁.1 u₂.1 •
            kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) =
          (match u₁.1 with
            | j :: u₁' => if j = i then
                coprodCoeff v w u₁' u₂.1 •
                  kronMap (evalWordList M.actF (i :: u₁'))
                    (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1)
              else 0
            | [] => 0) +
          (match u₂.1 with
            | j :: u₂' => if j = i then
                ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.1) * coprodCoeff v w u₁.1 u₂') •
                  kronMap (evalWordList M.actF u₁.1)
                    (N.opKDegInv p.1 ∘ₗ evalWordList N.actF (i :: u₂'))
              else 0
            | [] => 0) := by
        rw [coprodCoeff_cons, add_smul, u₁.2]
        congr 1
        · cases u₁.1 with
          | nil => simp
          | cons j u₁' => by_cases hji : j = i <;> simp [hji]
        · cases u₂.1 with
          | nil => simp
          | cons j u₂' => by_cases hji : j = i <;> simp [hji]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        have h1 (u₂ : G2Word p.2) := sum_match_cons_g2Word i p.1 (fun u₁' ↦
          coprodCoeff v w u₁' u₂.1 •
            kronMap (evalWordList M.actF (i :: u₁')) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1))
        refine (Finset.sum_congr rfl fun u₂ _ ↦ h1 u₂).trans ?_
        by_cases h1p : g2HasLetter i p.1 = true
        · simp only [h1p, ↓reduceIte, g2UnitDeg_add_predDeg h1p]; rw [Finset.sum_comm]
        · have hf : g2HasLetter i p.1 = false := Bool.eq_false_iff.mpr h1p
          simp [hf]
      · have h2 (u₁ : G2Word p.1) := sum_match_cons_g2Word i p.2 (fun u₂' ↦
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.1) * coprodCoeff v w u₁.1 u₂') •
            kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF (i :: u₂')))
        refine (Finset.sum_congr rfl fun u₁ _ ↦ h2 u₁).trans ?_
        by_cases h2p : g2HasLetter i p.2 = true
        · simp only [h2p, ↓reduceIte]
        · have hf : g2HasLetter i p.2 = false := Bool.eq_false_iff.mpr h2p
          simp [hf]
    rw [wordDeg_cons]
    simp_rw [hRHS_split, Finset.sum_add_distrib]
    congr 1
    · exact sum_degSplits_add_left i (wordDeg w) (fun p ↦
        ∑ u₁' : G2Word p.1, ∑ u₂ : G2Word p.2,
          coprodCoeff v w u₁'.1 u₂.1 •
            kronMap (evalWordList M.actF (i :: u₁'.1))
              (N.opKDegInv (g2UnitDeg i + p.1) ∘ₗ evalWordList N.actF u₂.1))
    · exact sum_degSplits_add_right i (wordDeg w) (fun p ↦
        ∑ u₁ : G2Word p.1, ∑ u₂' : G2Word p.2,
          ((v : F) ^ (-g2RootDot (g2UnitDeg i) p.1) * coprodCoeff v w u₁.1 u₂'.1) •
            kronMap (evalWordList M.actF u₁.1)
              (N.opKDegInv p.1 ∘ₗ evalWordList N.actF (i :: u₂'.1)))

/-- Radical annihilation for `tensorActE` (via `g2DualBasis` and `g2Pair_mulFree`). -/
theorem evalFree_tensorE_rad (ν : ℕ × ℕ) (x : G2Free F ν) (hx : x ∈ g2Rad v ν) :
    evalFree (tensorActE M N) ν x = 0 := by
  rw [evalFree_apply]
  have h1 :
      (∑ w : G2Word ν, x w • evalWordList (tensorActE M N) w.1) =
      ∑ p ∈ degSplits ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
        (∑ w : G2Word ν, x w * coprodCoeff v w.1 u₂.1 u₁.1) •
          kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1) := by
    have hterm (w : G2Word ν) :
        x w • evalWordList (tensorActE M N) w.1 =
          ∑ p ∈ degSplits ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
            (x w * coprodCoeff v w.1 u₂.1 u₁.1) •
              kronMap (M.opKDeg p.2 ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1) := by
      rw [evalWordList_tensorE M N w.1, w.2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ by rw [smul_smul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ by rw [Finset.sum_smul]
  rw [h1]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases p with ⟨p₁, p₂⟩
  rw [mem_degSplits_iff] at hp
  have hcomm : p₂ + p₁ = ν := (add_comm p₂ p₁).trans hp
  let D₁ := g2DualBasis v p₁
  let D₂ := g2DualBasis v p₂
  have hu1 (u₁ : G2Word p₁) :
      evalWordList M.actE u₁.1 =
        ∑ r₁ : Fin D₁.dim, g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) • M.evalE p₁ (D₁.b r₁) := by
    have h0 := M.actE_rad p₁ _ (D₁.repr_b (g2BasisVec u₁))
    simp only [map_sub, map_sum, map_smul, evalFree_basisVec, sub_eq_zero] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun r₁ _ ↦ by rw [g2Pair_symm]; rfl
  have hu2 (u₂ : G2Word p₂) :
      evalWordList N.actE u₂.1 =
        ∑ r₂ : Fin D₂.dim, g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) • N.evalE p₂ (D₂.b r₂) := by
    have h0 := N.actE_rad p₂ _ (D₂.repr_b (g2BasisVec u₂))
    simp only [map_sub, map_sum, map_smul, evalFree_basisVec, sub_eq_zero] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [g2Pair_symm]; rfl
  have hexp (u₁ : G2Word p₁) (u₂ : G2Word p₂) :
      (∑ w : G2Word ν, x w * coprodCoeff v w.1 u₂.1 u₁.1) •
        kronMap (M.opKDeg p₂ ∘ₗ evalWordList M.actE u₁.1) (evalWordList N.actE u₂.1) =
      ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        ((∑ w : G2Word ν, x w * coprodCoeff v w.1 u₂.1 u₁.1) *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁)) •
        kronMap (M.opKDeg p₂ ∘ₗ M.evalE p₁ (D₁.b r₁)) (N.evalE p₂ (D₂.b r₂)) := by
    rw [hu1 u₁, hu2 u₂, linMap_comp_sum, kronMap_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [LinearMap.comp_smul, kronMap_smul_left, kronMap_sum_right, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [kronMap_smul_right, smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hexp]
  have hswap :
      (∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂, ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        ((∑ w : G2Word ν, x w * coprodCoeff v w.1 u₂.1 u₁.1) *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁)) •
        kronMap (M.opKDeg p₂ ∘ₗ M.evalE p₁ (D₁.b r₁)) (N.evalE p₂ (D₂.b r₂))) =
      ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        (∑ w : G2Word ν, x w * ∑ u₂ : G2Word p₂, ∑ u₁ : G2Word p₁,
          coprodCoeff v w.1 u₂.1 u₁.1 *
            g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) *
            g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁)) •
        kronMap (M.opKDeg p₂ ∘ₗ M.evalE p₁ (D₁.b r₁)) (N.evalE p₂ (D₂.b r₂)) := by
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext u₂
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ by ring
  rw [hswap]
  refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
  have hzero :
      (∑ w : G2Word ν, x w * ∑ u₂ : G2Word p₂, ∑ u₁ : G2Word p₁,
        coprodCoeff v w.1 u₂.1 u₁.1 *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁)) = 0 := by
    subst hcomm
    rw [← g2Pair_mulFree v (D₂.bStar r₂) (D₁.bStar r₁) x, g2Pair_symm]
    exact (mem_g2Rad_iff v).mp hx _
  rw [hzero, zero_smul]

/-- Radical annihilation for `tensorActF` (via `g2DualBasis` and `g2Pair_mulFree`). -/
theorem evalFree_tensorF_rad (ν : ℕ × ℕ) (x : G2Free F ν) (hx : x ∈ g2Rad v ν) :
    evalFree (tensorActF M N) ν x = 0 := by
  rw [evalFree_apply]
  have h1 :
      (∑ w : G2Word ν, x w • evalWordList (tensorActF M N) w.1) =
      ∑ p ∈ degSplits ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
        (∑ w : G2Word ν, x w * coprodCoeff v w.1 u₁.1 u₂.1) •
          kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) := by
    have hterm (w : G2Word ν) :
        x w • evalWordList (tensorActF M N) w.1 =
          ∑ p ∈ degSplits ν, ∑ u₁ : G2Word p.1, ∑ u₂ : G2Word p.2,
            (x w * coprodCoeff v w.1 u₁.1 u₂.1) •
              kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p.1 ∘ₗ evalWordList N.actF u₂.1) := by
      rw [evalWordList_tensorF M N w.1, w.2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun u₂ _ ↦ by rw [smul_smul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₂ _ ↦ by rw [Finset.sum_smul]
  rw [h1]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rcases p with ⟨p₁, p₂⟩
  rw [mem_degSplits_iff] at hp
  let D₁ := g2DualBasis v p₁
  let D₂ := g2DualBasis v p₂
  have hu1 (u₁ : G2Word p₁) :
      evalWordList M.actF u₁.1 =
        ∑ r₁ : Fin D₁.dim, g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) • M.evalF p₁ (D₁.b r₁) := by
    have h0 := M.actF_rad p₁ _ (D₁.repr_b (g2BasisVec u₁))
    simp only [map_sub, map_sum, map_smul, evalFree_basisVec, sub_eq_zero] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun r₁ _ ↦ by rw [g2Pair_symm]; rfl
  have hu2 (u₂ : G2Word p₂) :
      evalWordList N.actF u₂.1 =
        ∑ r₂ : Fin D₂.dim, g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂) • N.evalF p₂ (D₂.b r₂) := by
    have h0 := N.actF_rad p₂ _ (D₂.repr_b (g2BasisVec u₂))
    simp only [map_sub, map_sum, map_smul, evalFree_basisVec, sub_eq_zero] at h0
    rw [h0]
    refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [g2Pair_symm]; rfl
  have hexp (u₁ : G2Word p₁) (u₂ : G2Word p₂) :
      (∑ w : G2Word ν, x w * coprodCoeff v w.1 u₁.1 u₂.1) •
        kronMap (evalWordList M.actF u₁.1) (N.opKDegInv p₁ ∘ₗ evalWordList N.actF u₂.1) =
      ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        ((∑ w : G2Word ν, x w * coprodCoeff v w.1 u₁.1 u₂.1) *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂)) •
        kronMap (M.evalF p₁ (D₁.b r₁)) (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (D₂.b r₂)) := by
    rw [hu1 u₁, hu2 u₂, linMap_comp_sum, kronMap_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [kronMap_smul_left, kronMap_sum_right, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    rw [LinearMap.comp_smul, kronMap_smul_right, smul_smul, smul_smul]
  simp_rw [hexp]
  have hswap :
      (∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂, ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        ((∑ w : G2Word ν, x w * coprodCoeff v w.1 u₁.1 u₂.1) *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂)) •
        kronMap (M.evalF p₁ (D₁.b r₁)) (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (D₂.b r₂))) =
      ∑ r₁ : Fin D₁.dim, ∑ r₂ : Fin D₂.dim,
        (∑ w : G2Word ν, x w * ∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂,
          coprodCoeff v w.1 u₁.1 u₂.1 *
            g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) *
            g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂)) •
        kronMap (M.evalF p₁ (D₁.b r₁)) (N.opKDegInv p₁ ∘ₗ N.evalF p₂ (D₂.b r₂)) := by
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
    simp_rw [← Finset.sum_smul]
    congr 1
    simp_rw [Finset.sum_mul]
    conv_lhs =>
      arg 2; ext u₁
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ by ring
  rw [hswap]
  refine Finset.sum_eq_zero fun r₁ _ ↦ Finset.sum_eq_zero fun r₂ _ ↦ ?_
  have hzero :
      (∑ w : G2Word ν, x w * ∑ u₁ : G2Word p₁, ∑ u₂ : G2Word p₂,
        coprodCoeff v w.1 u₁.1 u₂.1 *
          g2Pair v p₁ (D₁.bStar r₁) (g2BasisVec u₁) *
          g2Pair v p₂ (D₂.bStar r₂) (g2BasisVec u₂)) = 0 := by
    subst hp
    rw [← g2Pair_mulFree v (D₁.bStar r₁) (D₂.bStar r₂) x, g2Pair_symm]
    exact (mem_g2Rad_iff v).mp hx _
  rw [hzero, zero_smul]

/-- Tensor product `M ⊗ N` of two $U_v(\mathfrak{g}_2)$-weight modules. -/
def G2WeightMod.tensor : G2WeightMod F v where
  ι := M.ι × N.ι
  wt p := M.wt p.1 + N.wt p.2
  actE := tensorActE M N
  actF := tensorActF M N
  actE_wt i a b h := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    simp only [tensorActE, LinearMap.add_apply, Pi.add_apply, kronMap_single,
      LinearMap.id_apply, M.opK_eq_diag, diagEnd_single] at h
    by_cases h1 : M.actE i (Pi.single b₁ 1) a₁ * (Pi.single b₂ (1 : F) : N.ι → F) a₂ ≠ 0
    · have hM := M.actE_wt i a₁ b₁ (left_ne_zero_of_mul h1)
      have hN : a₂ = b₂ := by
        by_contra hne
        exact (right_ne_zero_of_mul h1) (by simp [hne])
      rw [hM, hN]; abel
    · push Not at h1
      rw [h1, zero_add] at h
      have hM : a₁ = b₁ := by
        by_contra hne
        exact (left_ne_zero_of_mul h) (by simp [hne])
      have hN := N.actE_wt i a₂ b₂ (right_ne_zero_of_mul h)
      rw [hM, hN]; abel
  actF_wt i a b h := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    simp only [tensorActF, LinearMap.add_apply, Pi.add_apply, kronMap_single,
      LinearMap.id_apply, N.opKInv_eq_diag, diagEnd_single] at h
    by_cases h1 : M.actF i (Pi.single b₁ 1) a₁ *
        (if a₂ = b₂ then (v : F) ^ (-g2WeightForm3 (N.wt a₂) (g2SimpleRoot i)) else 0) ≠ 0
    · have hM := M.actF_wt i a₁ b₁ (left_ne_zero_of_mul h1)
      have hN : a₂ = b₂ := by
        by_contra hne
        exact (right_ne_zero_of_mul h1) (by simp [hne])
      rw [hM, hN]; abel
    · push Not at h1
      rw [h1, zero_add] at h
      have hM : a₁ = b₁ := by
        by_contra hne
        exact (left_ne_zero_of_mul h) (by simp [hne])
      have hN := N.actF_wt i a₂ b₂ (right_ne_zero_of_mul h)
      rw [hM, hN]; abel
  actEF_comm i j := by
    have hcross1 :
        kronMap (M.opK i) (N.actE i) ∘ₗ kronMap (M.actF j) (N.opKInv j) =
        kronMap (M.actF j) (N.opKInv j) ∘ₗ kronMap (M.opK i) (N.actE i) := by
      rw [kronMap_comp, kronMap_comp, G2WeightMod.opK_def, G2WeightMod.opKInv_def,
        M.opKDeg_comp_actF (g2UnitDeg i) j, N.opKDegInv_comp_actE (g2UnitDeg j) i,
        kronMap_smul_left, kronMap_smul_right, g2RootDot_symm (g2UnitDeg j) (g2UnitDeg i)]
    have hexp :
        tensorActE M N i ∘ₗ tensorActF M N j - tensorActF M N j ∘ₗ tensorActE M N i =
        kronMap (M.actE i ∘ₗ M.actF j - M.actF j ∘ₗ M.actE i) (N.opKInv j) +
        kronMap (M.opK i) (N.actE i ∘ₗ N.actF j - N.actF j ∘ₗ N.actE i) := by
      simp only [tensorActE, tensorActF, LinearMap.add_comp, LinearMap.comp_add, kronMap_comp,
        LinearMap.id_comp, LinearMap.comp_id, kronMap_sub_left, kronMap_sub_right]
      have h1 : kronMap (M.opK i ∘ₗ M.actF j) (N.actE i ∘ₗ N.opKInv j) =
          kronMap (M.actF j ∘ₗ M.opK i) (N.opKInv j ∘ₗ N.actE i) := by
        rw [← kronMap_comp, ← kronMap_comp, hcross1]
      rw [h1]
      abel
    rw [hexp, M.actEF_comm i j, N.actEF_comm i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, kronMap_smul_left, kronMap_smul_right, ← smul_add,
        ← M.opK_eq_diag, ← M.opKInv_eq_diag, ← N.opK_eq_diag, ← N.opKInv_eq_diag,
        kronMap_sub_left, kronMap_sub_right]
      congr 1
      have hcancel :
          kronMap (M.opK i) (N.opKInv i) - kronMap (M.opKInv i) (N.opKInv i) +
            (kronMap (M.opK i) (N.opK i) - kronMap (M.opK i) (N.opKInv i)) =
          kronMap (M.opK i) (N.opK i) - kronMap (M.opKInv i) (N.opKInv i) := by abel
      rw [hcancel, M.opK_eq_diag, N.opK_eq_diag, M.opKInv_eq_diag, N.opKInv_eq_diag,
        kronMap_diagEnd, kronMap_diagEnd]
      congr 1
      · congr 1; funext p
        have hlin : g2WeightForm3 (M.wt p.1 + N.wt p.2) (g2SimpleRoot i) =
            g2WeightForm3 (M.wt p.1) (g2SimpleRoot i) +
              g2WeightForm3 (N.wt p.2) (g2SimpleRoot i) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        rw [hlin, zpow_add₀ v.ne_zero]
      · congr 1; funext p
        have hlin : -(g2WeightForm3 (M.wt p.1 + N.wt p.2) (g2SimpleRoot i)) =
            -g2WeightForm3 (M.wt p.1) (g2SimpleRoot i) +
              (-g2WeightForm3 (N.wt p.2) (g2SimpleRoot i)) := by
          simp only [g2WeightForm3_eq, Prod.fst_add, Prod.snd_add]; ring
        rw [hlin, zpow_add₀ v.ne_zero]
    · simp [hij]
  actE_rad := evalFree_tensorE_rad M N
  actF_rad := evalFree_tensorF_rad M N

@[simp] lemma G2WeightMod.tensor_wt (p : M.ι × N.ι) :
    (M.tensor N).wt p = M.wt p.1 + N.wt p.2 := rfl

/-- Tensor product of $U_v(\mathfrak{g}_2)$-module homomorphisms. -/
def G2ModHom.tensor {M₁ M₂ N₁ N₂ : G2WeightMod F v}
    (f : G2ModHom M₁ M₂) (g : G2ModHom N₁ N₂) :
    G2ModHom (M₁.tensor N₁) (M₂.tensor N₂) where
  toFun := kronMap f.toFun g.toFun
  map_wt a b h := by
    rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
    change (kronMap f.toFun g.toFun) (Pi.single (a₁, a₂) 1) (b₁, b₂) ≠ 0 at h
    rw [kronMap_single] at h
    change M₂.wt b₁ + N₂.wt b₂ = M₁.wt a₁ + N₁.wt a₂
    rw [f.map_wt a₁ b₁ (left_ne_zero_of_mul h), g.map_wt a₂ b₂ (right_ne_zero_of_mul h)]
  map_E i := by
    change kronMap f.toFun g.toFun ∘ₗ tensorActE M₁ N₁ i =
      tensorActE M₂ N₂ i ∘ₗ kronMap f.toFun g.toFun
    simp only [tensorActE, LinearMap.comp_add, LinearMap.add_comp, kronMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, f.map_E i, g.map_E i,
      G2WeightMod.opK_def, f.map_opKDeg (g2UnitDeg i)]
  map_F i := by
    change kronMap f.toFun g.toFun ∘ₗ tensorActF M₁ N₁ i =
      tensorActF M₂ N₂ i ∘ₗ kronMap f.toFun g.toFun
    simp only [tensorActF, LinearMap.comp_add, LinearMap.add_comp, kronMap_comp,
      LinearMap.comp_id, LinearMap.id_comp, f.map_F i, g.map_F i,
      G2WeightMod.opKInv_def, g.map_opKDegInv (g2UnitDeg i)]

@[simp] lemma G2ModHom.tensor_toFun {M₁ M₂ N₁ N₂ : G2WeightMod F v}
    (f : G2ModHom M₁ M₂) (g : G2ModHom N₁ N₂) :
    (f.tensor g).toFun = kronMap f.toFun g.toFun := rfl

end TensorProduct

/-! ### 2. Commutators `[E_i, F(w)]` and `[F_i, E(w)]` -/

section Commutators

variable {F : Type*} [Field F] {v : Fˣ} (M : G2WeightMod F v)

/-- Commutator $[E_i, F_w]$ expressed via right and left skew-derivations:
$[E_i, F_w] = (v^{d_i} - v^{-d_i})^{-1} (F(r_i(w)) K_i - K_i^{-1} F({}_i r(w)))$. -/
theorem comm_actE_evalWordF (i : Fin 2) (w : List (Fin 2)) :
    M.actE i ∘ₗ evalWordList M.actF w - evalWordList M.actF w ∘ₗ M.actE i =
      if g2HasLetter i (wordDeg w) then
        (g2Denom v i)⁻¹ •
          ((∑ u : G2Word (g2PredDeg i (wordDeg w)),
              rightRCoeff v i w u.1 • evalWordList M.actF u.1) ∘ₗ M.opK i -
            M.opKInv i ∘ₗ
              (∑ u : G2Word (g2PredDeg i (wordDeg w)),
                leftRCoeff v i w u.1 • evalWordList M.actF u.1))
      else 0 := by
  induction w with
  | nil =>
    have hf : g2HasLetter i (0, 0) = false := by fin_cases i <;> decide
    simp [hf]
  | cons j w ih =>
    have hsplit :
        M.actE i ∘ₗ evalWordList M.actF (j :: w) - evalWordList M.actF (j :: w) ∘ₗ M.actE i =
        (M.actE i ∘ₗ M.actF j - M.actF j ∘ₗ M.actE i) ∘ₗ evalWordList M.actF w +
        M.actF j ∘ₗ (M.actE i ∘ₗ evalWordList M.actF w - evalWordList M.actF w ∘ₗ M.actE i) := by
      simp only [evalWordList_cons, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
      abel
    rw [hsplit, M.actEF_comm i j, ih]
    have hRHS_R :
        (if g2HasLetter i (wordDeg (j :: w)) then
          ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
            rightRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1
        else 0) =
        (if i = j then
          (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg w)) • evalWordList M.actF w
        else 0) +
        (if g2HasLetter i (wordDeg w) then
          M.actF j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
            rightRCoeff v i w u'.1 • evalWordList M.actF u'.1
        else 0) := by
      by_cases h1 : g2HasLetter i (wordDeg (j :: w)) = true
      · simp only [h1, ↓reduceIte]
        simp_rw [rightRCoeff_cons, add_smul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · by_cases hij : i = j
          · subst hij
            have hdeg : g2PredDeg i (wordDeg (i :: w)) = wordDeg w := by
              rw [wordDeg_cons, g2PredDeg_add]
            rw [Finset.sum_eq_single (⟨w, hdeg.symm⟩ : G2Word (g2PredDeg i (wordDeg (i :: w))))]
            · simp
            · intro u _ hu
              have hne : u.1 ≠ w := fun h ↦ hu (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
            ((sum_match_cons_g2Word j (g2PredDeg i (wordDeg (j :: w))) (fun u' ↦
              rightRCoeff v i w u' • (M.actF j ∘ₗ evalWordList M.actF u'))).trans ?_)
          · cases u.1 with
            | nil => simp
            | cons k u' => by_cases hkj : k = j <;> simp [hkj]
          · have hpred_eq : g2HasLetter j (g2PredDeg i (wordDeg (j :: w))) =
                g2HasLetter i (wordDeg w) := by
              rw [wordDeg_cons] at h1 ⊢
              exact g2HasLetter_predDeg_add_unit h1
            rw [hpred_eq]
            by_cases h2 : g2HasLetter i (wordDeg w) = true
            · simp only [h2, ↓reduceIte, linMap_comp_sum, LinearMap.comp_smul]
              have hd : g2PredDeg j (g2PredDeg i (wordDeg (j :: w))) = g2PredDeg i (wordDeg w) := by
                rw [wordDeg_cons]
                exact g2PredDeg_predDeg_add_unit h2
              rw [hd]
            · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
              simp [h2f]
      · have h1f : g2HasLetter i (wordDeg (j :: w)) = false := Bool.eq_false_iff.mpr h1
        have hij : i ≠ j := by
          intro heq; subst heq
          exact h1 (by rw [wordDeg_cons, g2HasLetter_add])
        have h2f : g2HasLetter i (wordDeg w) = false :=
          g2HasLetter_of_add_unit_false (wordDeg_cons j w ▸ h1f)
        rw [h1f]; simp [hij, h2f]
    have hRHS_L :
        (if g2HasLetter i (wordDeg (j :: w)) then
          ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
            leftRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1
        else 0) =
        (if i = j then evalWordList M.actF w else 0) +
        (if g2HasLetter i (wordDeg w) then
          (v : F) ^ (-g2CartanDot i j) •
            (M.actF j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
              leftRCoeff v i w u'.1 • evalWordList M.actF u'.1)
        else 0) := by
      by_cases h1 : g2HasLetter i (wordDeg (j :: w)) = true
      · simp only [h1, ↓reduceIte]
        simp_rw [leftRCoeff_cons, add_smul, Finset.sum_add_distrib]
        congr 1
        · by_cases hij : i = j
          · subst hij
            have hdeg : g2PredDeg i (wordDeg (i :: w)) = wordDeg w := by
              rw [wordDeg_cons, g2PredDeg_add]
            rw [Finset.sum_eq_single (⟨w, hdeg.symm⟩ : G2Word (g2PredDeg i (wordDeg (i :: w))))]
            · simp
            · intro u _ hu
              have hne : u.1 ≠ w := fun h ↦ hu (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
            ((sum_match_cons_g2Word j (g2PredDeg i (wordDeg (j :: w))) (fun u' ↦
              ((v : F) ^ (-g2CartanDot i j) * leftRCoeff v i w u') •
                (M.actF j ∘ₗ evalWordList M.actF u'))).trans ?_)
          · cases u.1 with
            | nil => simp
            | cons k u' => by_cases hkj : k = j <;> simp [hkj]
          · have hpred_eq : g2HasLetter j (g2PredDeg i (wordDeg (j :: w))) =
                g2HasLetter i (wordDeg w) := by
              rw [wordDeg_cons] at h1 ⊢
              exact g2HasLetter_predDeg_add_unit h1
            rw [hpred_eq]
            by_cases h2 : g2HasLetter i (wordDeg w) = true
            · simp only [h2, ↓reduceIte, linMap_comp_sum, LinearMap.comp_smul, Finset.smul_sum,
                smul_smul]
              have hd : g2PredDeg j (g2PredDeg i (wordDeg (j :: w))) = g2PredDeg i (wordDeg w) := by
                rw [wordDeg_cons]
                exact g2PredDeg_predDeg_add_unit h2
              rw [hd]
            · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
              simp [h2f]
      · have h1f : g2HasLetter i (wordDeg (j :: w)) = false := Bool.eq_false_iff.mpr h1
        have hij : i ≠ j := by
          intro heq; subst heq
          exact h1 (by rw [wordDeg_cons, g2HasLetter_add])
        have h2f : g2HasLetter i (wordDeg w) = false :=
          g2HasLetter_of_add_unit_false (wordDeg_cons j w ▸ h1f)
        rw [h1f]; simp [hij, h2f]
    have hRHS_eq :
        (if g2HasLetter i (wordDeg (j :: w)) then
          (g2Denom v i)⁻¹ •
            ((∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                rightRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1) ∘ₗ M.opK i -
              M.opKInv i ∘ₗ
                (∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                  leftRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1))
        else 0) =
        (g2Denom v i)⁻¹ •
          ((if g2HasLetter i (wordDeg (j :: w)) then
              ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                rightRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1
            else 0) ∘ₗ M.opK i -
            M.opKInv i ∘ₗ
              (if g2HasLetter i (wordDeg (j :: w)) then
                ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                  leftRCoeff v i (j :: w) u.1 • evalWordList M.actF u.1
              else 0)) := by
      split_ifs <;> simp
    rw [hRHS_eq, hRHS_R, hRHS_L]
    have hterm1 :
        (if i = j then
          (g2Denom v i)⁻¹ •
            (diagEnd (fun a ↦ (v : F) ^ g2WeightForm3 (M.wt a) (g2SimpleRoot i)) -
              diagEnd (fun a ↦ (v : F) ^ (-g2WeightForm3 (M.wt a) (g2SimpleRoot i))))
        else 0) ∘ₗ evalWordList M.actF w =
        (g2Denom v i)⁻¹ •
          ((if i = j then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg w)) • evalWordList M.actF w
            else 0) ∘ₗ M.opK i -
            M.opKInv i ∘ₗ (if i = j then evalWordList M.actF w else 0)) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ← M.opK_eq_diag, ← M.opKInv_eq_diag, LinearMap.smul_comp,
          LinearMap.sub_comp, G2WeightMod.opK_def, M.opKDeg_comp_evalWordF (g2UnitDeg i) w,
          g2RootDot_symm (wordDeg w) (g2UnitDeg i)]
      · simp [hij]
    have hterm2 :
        M.actF j ∘ₗ (if g2HasLetter i (wordDeg w) then
          (g2Denom v i)⁻¹ •
            ((∑ u : G2Word (g2PredDeg i (wordDeg w)),
                rightRCoeff v i w u.1 • evalWordList M.actF u.1) ∘ₗ M.opK i -
              M.opKInv i ∘ₗ
                (∑ u : G2Word (g2PredDeg i (wordDeg w)),
                  leftRCoeff v i w u.1 • evalWordList M.actF u.1))
        else 0) =
        (g2Denom v i)⁻¹ •
          ((if g2HasLetter i (wordDeg w) then
              M.actF j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
                rightRCoeff v i w u'.1 • evalWordList M.actF u'.1
            else 0) ∘ₗ M.opK i -
            M.opKInv i ∘ₗ
              (if g2HasLetter i (wordDeg w) then
                (v : F) ^ (-g2CartanDot i j) •
                  (M.actF j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
                    leftRCoeff v i w u'.1 • evalWordList M.actF u'.1)
              else 0)) := by
      by_cases h2 : g2HasLetter i (wordDeg w) = true
      · simp only [h2, ↓reduceIte, LinearMap.comp_smul, LinearMap.comp_sub, LinearMap.comp_assoc]
        congr 2
        rw [← LinearMap.comp_assoc, G2WeightMod.opKInv_def, M.actF_comp_opKDegInv (g2UnitDeg i) j,
          g2RootDot_unitDeg, g2CartanDot_symm j i, LinearMap.smul_comp, LinearMap.comp_assoc]
      · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
        simp [h2f]
    rw [hterm1, hterm2, ← smul_add, LinearMap.add_comp, LinearMap.comp_add]
    congr 1
    abel

/-- Commutator $[F_i, E_w]$ expressed via right and left skew-derivations:
$[F_i, E_w] = (v^{d_i} - v^{-d_i})^{-1} (E(r_i(w)) K_i^{-1} - K_i E({}_i r(w)))$. -/
theorem comm_actF_evalWordE (i : Fin 2) (w : List (Fin 2)) :
    M.actF i ∘ₗ evalWordList M.actE w - evalWordList M.actE w ∘ₗ M.actF i =
      if g2HasLetter i (wordDeg w) then
        (g2Denom v i)⁻¹ •
          ((∑ u : G2Word (g2PredDeg i (wordDeg w)),
              rightRCoeff v i w u.1 • evalWordList M.actE u.1) ∘ₗ M.opKInv i -
            M.opK i ∘ₗ
              (∑ u : G2Word (g2PredDeg i (wordDeg w)),
                leftRCoeff v i w u.1 • evalWordList M.actE u.1))
      else 0 := by
  induction w with
  | nil =>
    have hf : g2HasLetter i (0, 0) = false := by fin_cases i <;> decide
    simp [hf]
  | cons j w ih =>
    have hsplit :
        M.actF i ∘ₗ evalWordList M.actE (j :: w) - evalWordList M.actE (j :: w) ∘ₗ M.actF i =
        (M.actF i ∘ₗ M.actE j - M.actE j ∘ₗ M.actF i) ∘ₗ evalWordList M.actE w +
        M.actE j ∘ₗ (M.actF i ∘ₗ evalWordList M.actE w - evalWordList M.actE w ∘ₗ M.actF i) := by
      simp only [evalWordList_cons, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
      abel
    have hFE_comm : M.actF i ∘ₗ M.actE j - M.actE j ∘ₗ M.actF i =
        if i = j then (g2Denom v i)⁻¹ • (M.opKInv i - M.opK i) else 0 := by
      have h := M.actEF_comm j i
      have hneg : M.actF i ∘ₗ M.actE j - M.actE j ∘ₗ M.actF i =
          -(M.actE j ∘ₗ M.actF i - M.actF i ∘ₗ M.actE j) := by abel
      rw [hneg, h]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, ← M.opK_eq_diag, ← M.opKInv_eq_diag, ← smul_neg, neg_sub]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hsplit, hFE_comm, ih]
    have hRHS_R :
        (if g2HasLetter i (wordDeg (j :: w)) then
          ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
            rightRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1
        else 0) =
        (if i = j then
          (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg w)) • evalWordList M.actE w
        else 0) +
        (if g2HasLetter i (wordDeg w) then
          M.actE j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
            rightRCoeff v i w u'.1 • evalWordList M.actE u'.1
        else 0) := by
      by_cases h1 : g2HasLetter i (wordDeg (j :: w)) = true
      · simp only [h1, ↓reduceIte]
        simp_rw [rightRCoeff_cons, add_smul, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · by_cases hij : i = j
          · subst hij
            have hdeg : g2PredDeg i (wordDeg (i :: w)) = wordDeg w := by
              rw [wordDeg_cons, g2PredDeg_add]
            rw [Finset.sum_eq_single (⟨w, hdeg.symm⟩ : G2Word (g2PredDeg i (wordDeg (i :: w))))]
            · simp
            · intro u _ hu
              have hne : u.1 ≠ w := fun h ↦ hu (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
            ((sum_match_cons_g2Word j (g2PredDeg i (wordDeg (j :: w))) (fun u' ↦
              rightRCoeff v i w u' • (M.actE j ∘ₗ evalWordList M.actE u'))).trans ?_)
          · cases u.1 with
            | nil => simp
            | cons k u' => by_cases hkj : k = j <;> simp [hkj]
          · have hpred_eq : g2HasLetter j (g2PredDeg i (wordDeg (j :: w))) =
                g2HasLetter i (wordDeg w) := by
              rw [wordDeg_cons] at h1 ⊢
              exact g2HasLetter_predDeg_add_unit h1
            rw [hpred_eq]
            by_cases h2 : g2HasLetter i (wordDeg w) = true
            · simp only [h2, ↓reduceIte, linMap_comp_sum, LinearMap.comp_smul]
              have hd : g2PredDeg j (g2PredDeg i (wordDeg (j :: w))) = g2PredDeg i (wordDeg w) := by
                rw [wordDeg_cons]
                exact g2PredDeg_predDeg_add_unit h2
              rw [hd]
            · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
              simp [h2f]
      · have h1f : g2HasLetter i (wordDeg (j :: w)) = false := Bool.eq_false_iff.mpr h1
        have hij : i ≠ j := by
          intro heq; subst heq
          exact h1 (by rw [wordDeg_cons, g2HasLetter_add])
        have h2f : g2HasLetter i (wordDeg w) = false :=
          g2HasLetter_of_add_unit_false (wordDeg_cons j w ▸ h1f)
        rw [h1f]; simp [hij, h2f]
    have hRHS_L :
        (if g2HasLetter i (wordDeg (j :: w)) then
          ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
            leftRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1
        else 0) =
        (if i = j then evalWordList M.actE w else 0) +
        (if g2HasLetter i (wordDeg w) then
          (v : F) ^ (-g2CartanDot i j) •
            (M.actE j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
              leftRCoeff v i w u'.1 • evalWordList M.actE u'.1)
        else 0) := by
      by_cases h1 : g2HasLetter i (wordDeg (j :: w)) = true
      · simp only [h1, ↓reduceIte]
        simp_rw [leftRCoeff_cons, add_smul, Finset.sum_add_distrib]
        congr 1
        · by_cases hij : i = j
          · subst hij
            have hdeg : g2PredDeg i (wordDeg (i :: w)) = wordDeg w := by
              rw [wordDeg_cons, g2PredDeg_add]
            rw [Finset.sum_eq_single (⟨w, hdeg.symm⟩ : G2Word (g2PredDeg i (wordDeg (i :: w))))]
            · simp
            · intro u _ hu
              have hne : u.1 ≠ w := fun h ↦ hu (Subtype.ext h)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji]
        · refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
            ((sum_match_cons_g2Word j (g2PredDeg i (wordDeg (j :: w))) (fun u' ↦
              ((v : F) ^ (-g2CartanDot i j) * leftRCoeff v i w u') •
                (M.actE j ∘ₗ evalWordList M.actE u'))).trans ?_)
          · cases u.1 with
            | nil => simp
            | cons k u' => by_cases hkj : k = j <;> simp [hkj]
          · have hpred_eq : g2HasLetter j (g2PredDeg i (wordDeg (j :: w))) =
                g2HasLetter i (wordDeg w) := by
              rw [wordDeg_cons] at h1 ⊢
              exact g2HasLetter_predDeg_add_unit h1
            rw [hpred_eq]
            by_cases h2 : g2HasLetter i (wordDeg w) = true
            · simp only [h2, ↓reduceIte, linMap_comp_sum, LinearMap.comp_smul, Finset.smul_sum,
                smul_smul]
              have hd : g2PredDeg j (g2PredDeg i (wordDeg (j :: w))) = g2PredDeg i (wordDeg w) := by
                rw [wordDeg_cons]
                exact g2PredDeg_predDeg_add_unit h2
              rw [hd]
            · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
              simp [h2f]
      · have h1f : g2HasLetter i (wordDeg (j :: w)) = false := Bool.eq_false_iff.mpr h1
        have hij : i ≠ j := by
          intro heq; subst heq
          exact h1 (by rw [wordDeg_cons, g2HasLetter_add])
        have h2f : g2HasLetter i (wordDeg w) = false :=
          g2HasLetter_of_add_unit_false (wordDeg_cons j w ▸ h1f)
        rw [h1f]; simp [hij, h2f]
    have hRHS_eq :
        (if g2HasLetter i (wordDeg (j :: w)) then
          (g2Denom v i)⁻¹ •
            ((∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                rightRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1) ∘ₗ M.opKInv i -
              M.opK i ∘ₗ
                (∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                  leftRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1))
        else 0) =
        (g2Denom v i)⁻¹ •
          ((if g2HasLetter i (wordDeg (j :: w)) then
              ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                rightRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1
            else 0) ∘ₗ M.opKInv i -
            M.opK i ∘ₗ
              (if g2HasLetter i (wordDeg (j :: w)) then
                ∑ u : G2Word (g2PredDeg i (wordDeg (j :: w))),
                  leftRCoeff v i (j :: w) u.1 • evalWordList M.actE u.1
              else 0)) := by
      split_ifs <;> simp
    rw [hRHS_eq, hRHS_R, hRHS_L]
    have hterm1 :
        (if i = j then (g2Denom v i)⁻¹ • (M.opKInv i - M.opK i) else 0) ∘ₗ
          evalWordList M.actE w =
        (g2Denom v i)⁻¹ •
          ((if i = j then
              (v : F) ^ (-g2RootDot (g2UnitDeg i) (wordDeg w)) • evalWordList M.actE w
            else 0) ∘ₗ M.opKInv i -
            M.opK i ∘ₗ (if i = j then evalWordList M.actE w else 0)) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, LinearMap.smul_comp, LinearMap.sub_comp, G2WeightMod.opKInv_def,
          M.opKDegInv_comp_evalWordE (g2UnitDeg i) w, g2RootDot_symm (wordDeg w) (g2UnitDeg i)]
      · simp [hij]
    have hterm2 :
        M.actE j ∘ₗ (if g2HasLetter i (wordDeg w) then
          (g2Denom v i)⁻¹ •
            ((∑ u : G2Word (g2PredDeg i (wordDeg w)),
                rightRCoeff v i w u.1 • evalWordList M.actE u.1) ∘ₗ M.opKInv i -
              M.opK i ∘ₗ
                (∑ u : G2Word (g2PredDeg i (wordDeg w)),
                  leftRCoeff v i w u.1 • evalWordList M.actE u.1))
        else 0) =
        (g2Denom v i)⁻¹ •
          ((if g2HasLetter i (wordDeg w) then
              M.actE j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
                rightRCoeff v i w u'.1 • evalWordList M.actE u'.1
            else 0) ∘ₗ M.opKInv i -
            M.opK i ∘ₗ
              (if g2HasLetter i (wordDeg w) then
                (v : F) ^ (-g2CartanDot i j) •
                  (M.actE j ∘ₗ ∑ u' : G2Word (g2PredDeg i (wordDeg w)),
                    leftRCoeff v i w u'.1 • evalWordList M.actE u'.1)
              else 0)) := by
      by_cases h2 : g2HasLetter i (wordDeg w) = true
      · simp only [h2, ↓reduceIte, LinearMap.comp_smul, LinearMap.comp_sub, LinearMap.comp_assoc]
        congr 2
        rw [← LinearMap.comp_assoc, G2WeightMod.opK_def, M.actE_comp_opKDeg (g2UnitDeg i) j,
          g2RootDot_unitDeg, g2CartanDot_symm j i, LinearMap.smul_comp, LinearMap.comp_assoc]
      · have h2f : g2HasLetter i (wordDeg w) = false := Bool.eq_false_iff.mpr h2
        simp [h2f]
    rw [hterm1, hterm2, ← smul_add, LinearMap.add_comp, LinearMap.comp_add]
    congr 1
    abel

/-- Commutator $[E_i, F(x)] = 0$ when multidegree $\nu$ has no letter $i$. -/
lemma comm_actE_evalF_of_no_letter (i : Fin 2) {ν : ℕ × ℕ} (hν : g2HasLetter i ν = false)
    (x : G2Free F ν) :
    M.actE i ∘ₗ M.evalF ν x - M.evalF ν x ∘ₗ M.actE i = 0 := by
  simp only [G2WeightMod.evalF_apply, linMap_comp_sum,
    linMap_sum_comp, ← Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.smul_comp,
    ← smul_sub]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [comm_actE_evalWordF M i w.1, w.2, hν]
  simp

/-- Commutator $[E_i, F(x)]$ for $x \in f'_{e_i + \mu}$, using `rightR` and `leftR`. -/
lemma comm_actE_evalF_add (i : Fin 2) (μ : ℕ × ℕ) (x : G2Free F (g2UnitDeg i + μ)) :
    M.actE i ∘ₗ M.evalF (g2UnitDeg i + μ) x - M.evalF (g2UnitDeg i + μ) x ∘ₗ M.actE i =
      (g2Denom v i)⁻¹ •
        (M.evalF μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ), x w * rightRCoeff v i w.1 u.1) ∘ₗ
            M.opK i -
          M.opKInv i ∘ₗ M.evalF μ (leftR v i μ x)) := by
  simp only [G2WeightMod.evalF_apply, linMap_comp_sum,
    linMap_sum_comp, ← Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.smul_comp,
    ← smul_sub]
  have hterm (w : G2Word (g2UnitDeg i + μ)) :
      x w • (M.actE i ∘ₗ evalWordList M.actF w.1 - evalWordList M.actF w.1 ∘ₗ M.actE i) =
      (g2Denom v i)⁻¹ •
        ((∑ u : G2Word μ, (x w * rightRCoeff v i w.1 u.1) • (evalWordList M.actF u.1 ∘ₗ M.opK i)) -
          ∑ u : G2Word μ, (x w * leftRCoeff v i w.1 u.1) •
            (M.opKInv i ∘ₗ evalWordList M.actF u.1)) := by
    rw [comm_actE_evalWordF M i w.1, w.2, g2HasLetter_add, g2PredDeg_add]
    simp only [↓reduceIte, smul_comm (x w) (g2Denom v i)⁻¹]
    congr 1
    rw [smul_sub, linMap_sum_comp, linMap_comp_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [LinearMap.smul_comp, smul_smul]
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [LinearMap.comp_smul, smul_smul]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_smul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [leftR_apply, Finset.sum_smul]

/-- Commutator $[F_i, E(x)] = 0$ when multidegree $\nu$ has no letter $i$. -/
lemma comm_actF_evalE_of_no_letter (i : Fin 2) {ν : ℕ × ℕ} (hν : g2HasLetter i ν = false)
    (x : G2Free F ν) :
    M.actF i ∘ₗ M.evalE ν x - M.evalE ν x ∘ₗ M.actF i = 0 := by
  simp only [G2WeightMod.evalE_apply, linMap_comp_sum,
    linMap_sum_comp, ← Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.smul_comp,
    ← smul_sub]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [comm_actF_evalWordE M i w.1, w.2, hν]
  simp

/-- Commutator $[F_i, E(x)]$ for $x \in f'_{e_i + \mu}$, using `rightR` and `leftR`. -/
lemma comm_actF_evalE_add (i : Fin 2) (μ : ℕ × ℕ) (x : G2Free F (g2UnitDeg i + μ)) :
    M.actF i ∘ₗ M.evalE (g2UnitDeg i + μ) x - M.evalE (g2UnitDeg i + μ) x ∘ₗ M.actF i =
      (g2Denom v i)⁻¹ •
        (M.evalE μ (fun u ↦ ∑ w : G2Word (g2UnitDeg i + μ), x w * rightRCoeff v i w.1 u.1) ∘ₗ
            M.opKInv i -
          M.opK i ∘ₗ M.evalE μ (leftR v i μ x)) := by
  simp only [G2WeightMod.evalE_apply, linMap_comp_sum,
    linMap_sum_comp, ← Finset.sum_sub_distrib, LinearMap.comp_smul, LinearMap.smul_comp,
    ← smul_sub]
  have hterm (w : G2Word (g2UnitDeg i + μ)) :
      x w • (M.actF i ∘ₗ evalWordList M.actE w.1 - evalWordList M.actE w.1 ∘ₗ M.actF i) =
      (g2Denom v i)⁻¹ •
        ((∑ u : G2Word μ, (x w * rightRCoeff v i w.1 u.1) •
            (evalWordList M.actE u.1 ∘ₗ M.opKInv i)) -
          ∑ u : G2Word μ, (x w * leftRCoeff v i w.1 u.1) •
            (M.opK i ∘ₗ evalWordList M.actE u.1)) := by
    rw [comm_actF_evalWordE M i w.1, w.2, g2HasLetter_add, g2PredDeg_add]
    simp only [↓reduceIte, smul_comm (x w) (g2Denom v i)⁻¹]
    congr 1
    rw [smul_sub, linMap_sum_comp, linMap_comp_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [LinearMap.smul_comp, smul_smul]
    · refine Finset.sum_congr rfl fun u _ ↦ by rw [LinearMap.comp_smul, smul_smul]
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_smul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [leftR_apply, Finset.sum_smul]

end Commutators

end G2Quantum

end CategoryTheory
