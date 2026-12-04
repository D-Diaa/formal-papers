module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Main
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.TorsionFreeArithmetic
public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.TorsionFreeTower

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import PaperLib.GroupTheory.Presentation.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Computability.RE
import TauCeti.GroupTheory.FreeGroup.Centralizer

/-!
# Torsion-Free Higman Embedding Theorem

Refinement of Higman's Embedding Theorem preserving `IsMulTorsionFree`: every torsion-free
finitely generated recursively presented group embeds into a **torsion-free** finitely presented
group (`HigmanEmbedding.exists_torsionFree_fp_embedding_of_rePred_relators` and
`HigmanEmbedding.exists_torsionFree_fp_embedding_iff`).

Building on `TorsionFreeBenign`, `TorsionFreeTower`, and `TorsionFreeArithmetic`, this module
shows that zero-register halting sets of register machines and recursively enumerable subsets of
`ℕ` are torsion-free benign, constructs the torsion-free benign word-code graph in
`(FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n`, deduces that every recursively
enumerable subgroup of `FreeGroup (Fin n)` is torsion-free benign, and applies the torsion-free
Higman Rope Trick.

## Main declarations

* `HigmanEmbedding.isBenignSetTorsionFree_haltsAtZero`: the halting set `haltSet M` is
  torsion-free benign.
* `HigmanEmbedding.isBenignSetTorsionFree_of_rePred`: every c.e. subset of `ℕ` yields a
  torsion-free benign subset of `Fin 1 → ℤ`.
* `HigmanEmbedding.isBenignTorsionFree_of_rePred`,
  `HigmanEmbedding.isBenignTorsionFree_normalClosure_of_rePred`: every r.e. subgroup (and normal
  closure of an r.e. relator set) of `FreeGroup (Fin n)` is torsion-free benign.
* `HigmanEmbedding.exists_torsionFree_fp_embedding_of_rePred_relators`,
  `HigmanEmbedding.exists_torsionFree_fp_embedding_iff`: the Torsion-Free Higman Embedding Theorem.
* `HigmanEmbedding.exists_nontrivial_torsionFree_re_embeds_torsionFree_fp`,
  `HigmanEmbedding.exists_re_with_torsion_not_embeds_torsionFree_fp`: concrete positive and
  torsion-sharpness witnesses.
-/

public section

universe u

open scoped Monoid.Coprod

namespace HigmanEmbedding

open RegisterMachine RegisterMachine.Program

/-! ### 1. Register-Machine Halting Sets Are Torsion-Free Benign -/

section TorsionFreeHalting

private lemma translateAut_inv_conjC_tf (m : ℕ) (v₀ v : Fin m → ℤ) :
    (translateAut m v₀)⁻¹ (conjC m v) = conjC m (v - v₀) :=
  (translateAut m v₀).injective (by simp)

private lemma map_translateAut_conjSubgroup_tf (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀).toMonoidHom = conjSubgroup m ((· + v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ translateAut_conjC m v₀ v

private lemma map_translateAut_inv_conjSubgroup_tf (m : ℕ) (v₀ : Fin m → ℤ) (X : Set (Fin m → ℤ)) :
    (conjSubgroup m X).map (translateAut m v₀)⁻¹.toMonoidHom =
      conjSubgroup m ((· - v₀) '' X) := by
  rw [conjSubgroup_def, conjSubgroup_def, MonoidHom.map_closure, ← Set.image_comp,
    ← Set.image_comp]
  congr 1; exact Set.image_congr fun v _ ↦ translateAut_inv_conjC_tf m v₀ v

private lemma isBenignSetTorsionFree_forall_lt_nonneg (m : ℕ) :
    ∀ k : ℕ, IsBenignSetTorsionFree {v : Fin m → ℤ | ∀ i : Fin m, i.1 < k → 0 ≤ v i}
  | 0 => by
    rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.1 < 0 → 0 ≤ v i} = Set.univ by ext; simp]
    exact IsBenignSetTorsionFree.univ m
  | k + 1 => by
    by_cases hk : k < m
    · rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.1 < k + 1 → 0 ≤ v i} =
          {v : Fin m → ℤ | ∀ i : Fin m, i.1 < k → 0 ≤ v i} ∩
            {v : Fin m → ℤ | 0 ≤ v ⟨k, hk⟩} by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]; constructor
        · intro h; exact ⟨fun i hi ↦ h i (by omega), h ⟨k, hk⟩ (Nat.lt_succ_self k)⟩
        · rintro ⟨h1, h2⟩ i hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · exact h1 i hlt
          · exact (show i = ⟨k, hk⟩ from Fin.ext heq) ▸ h2]
      exact (isBenignSetTorsionFree_forall_lt_nonneg m k).inter
        (IsBenignSetTorsionFree.coord_nonneg m ⟨k, hk⟩)
    · rw [show {v : Fin m → ℤ | ∀ i : Fin m, i.1 < k + 1 → 0 ≤ v i} =
          {v : Fin m → ℤ | ∀ i : Fin m, i.1 < k → 0 ≤ v i} by
        ext v; simp only [Set.mem_ofPred_eq]
        exact ⟨fun h i hi ↦ h i (by omega), fun h i _ ↦ h i (by have := i.2; omega)⟩]
      exact isBenignSetTorsionFree_forall_lt_nonneg m k

private lemma isBenignSetTorsionFree_allRegsNonneg (r : ℕ) :
    IsBenignSetTorsionFree {v : Fin (r + 1) → ℤ | ∀ j : Fin r, 0 ≤ v j.castSucc} := by
  rw [show {v : Fin (r + 1) → ℤ | ∀ j : Fin r, 0 ≤ v j.castSucc} =
      {v : Fin (r + 1) → ℤ | ∀ i : Fin (r + 1), i.1 < r → 0 ≤ v i} by
    ext v; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h i hi ↦ h ⟨i.1, hi⟩, fun h j ↦ h j.castSucc j.2⟩]
  exact isBenignSetTorsionFree_forall_lt_nonneg (r + 1) r

private def ruleDomain_tf {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) :
    Set (Fin (r + 1) → ℤ) :=
  let allNN : Set (Fin (r + 1) → ℤ) := {v | ∀ j : Fin r, 0 ≤ v j.castSucc}
  Fin.addCases
    (fun i ↦ match M i with
      | .inc _ _ => {v | v (Fin.last r) = (i.1 : ℤ)} ∩ allNN
      | .jzdec j _ _ =>
        {v | v (Fin.last r) = (i.1 : ℤ)} ∩ ({v | v j.castSucc = 0} ∩ allNN))
    (fun i ↦ match M i with
      | .inc _ _ => {v | v (Fin.last r) = (i.1 : ℤ)} ∩ allNN
      | .jzdec j _ _ =>
        {v | v (Fin.last r) = (i.1 : ℤ)} ∩ ({v | 1 ≤ v j.castSucc} ∩ allNN))
    idx

private def ruleShift_tf {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) : Fin (r + 1) → ℤ :=
  Fin.addCases
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.1 : ℤ) - i.1)
      | .jzdec _ q₀ _ => Pi.single (Fin.last r) ((q₀.1 : ℤ) - i.1))
    (fun i ↦ match M i with
      | .inc j q' => Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.1 : ℤ) - i.1)
      | .jzdec j _ q₁ => Pi.single j.castSucc (-1 : ℤ) + Pi.single (Fin.last r) ((q₁.1 : ℤ) - i.1))
    idx

private lemma isBenignSetTorsionFree_ruleDomain {m r : ℕ}
    (M : Program m r) (idx : Fin (m + m)) :
    IsBenignSetTorsionFree (ruleDomain_tf M idx) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) idx
  · simp only [ruleDomain_tf, Fin.addCases_left]
    cases M i with
    | inc j q' =>
      exact (IsBenignSetTorsionFree.coord_eq (r + 1) (Fin.last r) (i.1 : ℤ)).inter
        (isBenignSetTorsionFree_allRegsNonneg r)
    | jzdec j q₀ q₁ =>
      exact (IsBenignSetTorsionFree.coord_eq (r + 1) (Fin.last r) (i.1 : ℤ)).inter
        ((IsBenignSetTorsionFree.coord_eq (r + 1) j.castSucc 0).inter
          (isBenignSetTorsionFree_allRegsNonneg r))
  · simp only [ruleDomain_tf, Fin.addCases_right]
    cases M i with
    | inc j q' =>
      exact (IsBenignSetTorsionFree.coord_eq (r + 1) (Fin.last r) (i.1 : ℤ)).inter
        (isBenignSetTorsionFree_allRegsNonneg r)
    | jzdec j q₀ q₁ =>
      exact (IsBenignSetTorsionFree.coord_eq (r + 1) (Fin.last r) (i.1 : ℤ)).inter
        ((IsBenignSetTorsionFree.coord_pos (r + 1) j.castSucc).inter
          (isBenignSetTorsionFree_allRegsNonneg r))

private lemma configVec_add_inc_tf {m r : ℕ} (i : Fin m) (j : Fin r) (q' : Fin (m + 1))
    (reg : Fin r → ℕ) :
    configVec (i.castSucc, reg) +
        (Pi.single j.castSucc (1 : ℤ) + Pi.single (Fin.last r) ((q'.1 : ℤ) - i.1)) =
      configVec (q', Function.update reg j (reg j + 1)) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j
  · subst haj; simp
  · simp [haj]

private lemma configVec_add_jzdec_zero_tf {m r : ℕ} (i : Fin m) (q₀ : Fin (m + 1))
    (reg : Fin r → ℕ) :
    configVec (i.castSucc, reg) + Pi.single (Fin.last r) ((q₀.1 : ℤ) - i.1) =
      configVec (q₀, reg) := by
  ext l; refine Fin.lastCases (by simp) (fun _ ↦ by simp) l

private lemma configVec_add_jzdec_pos_tf {m r : ℕ} (i : Fin m) (j : Fin r) (q₁ : Fin (m + 1))
    {reg : Fin r → ℕ} {k : ℕ} (hj : reg j = k + 1) :
    configVec (i.castSucc, reg) +
        (Pi.single j.castSucc (-1 : ℤ) + Pi.single (Fin.last r) ((q₁.1 : ℤ) - i.1)) =
      configVec (q₁, Function.update reg j k) := by
  ext l; refine Fin.lastCases (by simp) (fun a ↦ ?_) l
  by_cases haj : a = j
  · subst haj
    simp only [Pi.add_apply, configVec_castSucc, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last a), add_zero, Function.update_self, hj]
    omega
  · simp [haj]

private lemma exists_reg_of_allRegsNonneg_tf {r : ℕ} {v : Fin (r + 1) → ℤ}
    (hv : ∀ j : Fin r, 0 ≤ v j.castSucc) :
    ∃ reg : Fin r → ℕ, ∀ j : Fin r, (reg j : ℤ) = v j.castSucc :=
  ⟨fun j ↦ (v j.castSucc).toNat, fun j ↦ Int.toNat_of_nonneg (hv j)⟩

private lemma rule_sound_tf {m r : ℕ} (M : Program m r) (idx : Fin (m + m)) (v : Fin (r + 1) → ℤ)
    (hv : v ∈ ruleDomain_tf M idx) :
    ∃ c c' : Config m r, configVec c = v ∧ M.step c = some c' ∧
      v + ruleShift_tf M idx = configVec c' := by
  refine Fin.addCases (fun i hv ↦ ?_) (fun i hv ↦ ?_) idx hv
  · simp only [ruleDomain_tf, ruleShift_tf, Fin.addCases_left] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg_tf hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      exact ⟨(i.castSucc, reg), (q', Function.update reg j (reg j + 1)), hcv,
        step_castSucc_inc M hMi reg, by rw [← hcv]; exact configVec_add_inc_tf i j q' reg⟩
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hj0, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg_tf hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      have hregj : reg j = 0 := Int.ofNat.inj ((hreg j).trans hj0)
      exact ⟨(i.castSucc, reg), (q₀, reg), hcv,
        step_castSucc_jzdec_zero M hMi hregj,
        by rw [← hcv]; exact configVec_add_jzdec_zero_tf i q₀ reg⟩
  · simp only [ruleDomain_tf, ruleShift_tf, Fin.addCases_right] at hv ⊢
    cases hMi : M i with
    | inc j q' =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg_tf hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      exact ⟨(i.castSucc, reg), (q', Function.update reg j (reg j + 1)), hcv,
        step_castSucc_inc M hMi reg, by rw [← hcv]; exact configVec_add_inc_tf i j q' reg⟩
    | jzdec j q₀ q₁ =>
      simp only [hMi, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hlast, hjpos, hnn⟩ := hv
      obtain ⟨reg, hreg⟩ := exists_reg_of_allRegsNonneg_tf hnn
      have hcv : configVec (i.castSucc, reg) = v := by
        ext l; refine Fin.lastCases (by simpa using hlast.symm) (fun a ↦ by simpa using hreg a) l
      have hreg_pos : 1 ≤ reg j := by have := hreg j; omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show reg j ≠ 0 by omega)
      exact ⟨(i.castSucc, reg), (q₁, Function.update reg j k), hcv,
        step_castSucc_jzdec_pos M hMi hk,
        by rw [← hcv]; exact configVec_add_jzdec_pos_tf i j q₁ hk⟩

private lemma rule_complete_tf {m r : ℕ} (M : Program m r) (c c' : Config m r)
    (hstep : M.step c = some c') :
    ∃ idx : Fin (m + m), configVec c ∈ ruleDomain_tf M idx ∧
      configVec c + ruleShift_tf M idx = configVec c' := by
  rcases c with ⟨q, reg⟩
  refine Fin.lastCases (fun h ↦ by simp at h) (fun i h ↦ ?_) q hstep
  cases hMi : M i with
  | inc j q' =>
    rw [step_castSucc_inc M hMi] at h; obtain rfl := Option.some.inj h
    refine ⟨Fin.castAdd m i, ?_, ?_⟩
    · simp only [ruleDomain_tf, Fin.addCases_left, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨by simp, fun _ ↦ by simp⟩
    · simp only [ruleShift_tf, Fin.addCases_left, hMi]; exact configVec_add_inc_tf i j q' reg
  | jzdec j q₀ q₁ =>
    cases hj : reg j with
    | zero =>
      rw [step_castSucc_jzdec_zero M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.castAdd m i, ?_, ?_⟩
      · simp only [ruleDomain_tf, Fin.addCases_left, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨by simp, by simp [hj], fun _ ↦ by simp⟩
      · simp only [ruleShift_tf, Fin.addCases_left, hMi]
        exact configVec_add_jzdec_zero_tf i q₀ reg
    | succ k =>
      rw [step_castSucc_jzdec_pos M hMi hj] at h; obtain rfl := Option.some.inj h
      refine ⟨Fin.natAdd m i, ?_, ?_⟩
      · simp only [ruleDomain_tf, Fin.addCases_right, hMi, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨by simp, by simp [hj], fun _ ↦ by simp⟩
      · simp only [ruleShift_tf, Fin.addCases_right, hMi]
        exact configVec_add_jzdec_pos_tf i j q₁ hj

/-- The zero-register halting set of every deterministic register machine `M` is torsion-free
benign in `Fin (r + 1) → ℤ`. -/
theorem isBenignSetTorsionFree_haltsAtZero {m r : ℕ} (M : Program m r) :
    IsBenignSetTorsionFree (haltSet M) := by
  have : IsMulTorsionFree (HigmanBase (r + 1)) := isMulTorsionFree_higmanBase (r + 1)
  let haltVec : Fin (r + 1) → ℤ := configVec (Fin.last m, fun _ ↦ 0)
  let S₀ : Subgroup (HigmanBase (r + 1)) := conjSubgroup (r + 1) {haltVec}
  have hS₀_fg : Group.FG S₀ := by
    change Group.FG (conjSubgroup (r + 1) {haltVec})
    rw [conjSubgroup_def, Set.image_singleton]
    infer_instance
  let A : Fin (m + m) → Subgroup (HigmanBase (r + 1)) :=
    fun idx ↦ conjSubgroup (r + 1) (ruleDomain_tf M idx)
  let θ : Fin (m + m) → MulAut (HigmanBase (r + 1)) :=
    fun idx ↦ translateAut (r + 1) (ruleShift_tf M idx)
  let B : Fin (m + m) → Subgroup (HigmanBase (r + 1)) :=
    fun idx ↦ (A idx).map (θ idx).toMonoidHom
  have hA : ∀ idx, (A idx).IsBenignTorsionFree :=
    fun idx ↦ isBenignSetTorsionFree_ruleDomain M idx
  have hB : ∀ idx, (B idx).IsBenignTorsionFree := fun idx ↦ (hA idx).of_mulEquiv (θ idx)
  have hP_benign : (partialAutClosure S₀ A B θ).IsBenignTorsionFree :=
    (Subgroup.isBenignTorsionFree_iff _).mpr <|
      partialAutClosure_torsionFree A B θ
        (fun idx ↦ (Subgroup.isBenignTorsionFree_iff _).mp (hA idx))
        (fun idx ↦ (Subgroup.isBenignTorsionFree_iff _).mp (hB idx))
        (fun _ ↦ rfl)
  have hEq : conjSubgroup (r + 1) (haltSet M) = partialAutClosure S₀ A B θ := by
    refine le_antisymm ?_ ?_
    · rw [conjSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨v, ⟨c, hc, rfl⟩, rfl⟩
      refine M.haltsAtZero_least (S := {c | conjC (r + 1) (configVec c) ∈
          partialAutClosure S₀ A B θ}) ?_ ?_ c hc
      · exact le_partialAutClosure S₀ A B θ (Subgroup.subset_closure ⟨haltVec, rfl, rfl⟩)
      · intro c₁ c₂ hstep hc₂
        obtain ⟨idx, hdom, hshift⟩ := rule_complete_tf M c₁ c₂ hstep
        have hc₂B : conjC (r + 1) (configVec c₂) ∈ B idx := by
          refine ⟨conjC (r + 1) (configVec c₁), (conjC_mem_conjSubgroup_iff _ _ _).mpr hdom, ?_⟩
          change translateAut (r + 1) (ruleShift_tf M idx) (conjC (r + 1) (configVec c₁)) = _
          rw [translateAut_conjC, hshift]
        have hback := partialAutClosure_map_inv_le S₀ A B θ idx
          ⟨conjC (r + 1) (configVec c₂), ⟨hc₂, hc₂B⟩, rfl⟩
        change (translateAut (r + 1) (ruleShift_tf M idx))⁻¹ (conjC (r + 1) (configVec c₂)) ∈ _
          at hback
        rwa [translateAut_inv_conjC_tf, ← hshift, add_sub_cancel_right] at hback
    · rw [partialAutClosure_def]
      refine sInf_le ⟨?_, fun idx ↦ ⟨?_, ?_⟩⟩
      · dsimp only [S₀]; rw [conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨v, rfl, rfl⟩
        exact (conjC_mem_conjSubgroup_iff _ _ _).mpr ⟨(Fin.last m, fun _ ↦ 0), M.haltsAtZero_halt,
          rfl⟩
      · rw [show conjSubgroup (r + 1) (haltSet M) ⊓ A idx =
            conjSubgroup (r + 1) (haltSet M ∩ ruleDomain_tf M idx) from
              (conjSubgroup_inter _ _ _).symm,
          map_translateAut_conjSubgroup_tf, conjSubgroup_def, Subgroup.closure_le]
        rintro _ ⟨w, ⟨v, ⟨hvH, hvD⟩, rfl⟩, rfl⟩
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound_tf M idx v hvD
        have hc : M.HaltsAtZero c := (configVec_mem_haltSet_iff M c).mp (hcv.symm ▸ hvH)
        change conjC (r + 1) (v + ruleShift_tf M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, hvshift, configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mp hc
      · have hB_eq : B idx =
            conjSubgroup (r + 1) ((· + ruleShift_tf M idx) '' ruleDomain_tf M idx) :=
          map_translateAut_conjSubgroup_tf (r + 1) (ruleShift_tf M idx) (ruleDomain_tf M idx)
        rw [hB_eq, ← conjSubgroup_inter, map_translateAut_inv_conjSubgroup_tf, conjSubgroup_def,
          Subgroup.closure_le]
        rintro _ ⟨u, ⟨w, ⟨hwH, ⟨v, hvD, hvEq⟩⟩, rfl⟩, rfl⟩
        change v + ruleShift_tf M idx = w at hvEq
        obtain ⟨c, c', hcv, hstep, hvshift⟩ := rule_sound_tf M idx v hvD
        have hc' : M.HaltsAtZero c' :=
          (configVec_mem_haltSet_iff M c').mp (by rw [← hvshift, hvEq]; exact hwH)
        change conjC (r + 1) (w - ruleShift_tf M idx) ∈ conjSubgroup (r + 1) (haltSet M)
        rw [conjC_mem_conjSubgroup_iff, ← hvEq, add_sub_cancel_right, ← hcv,
          configVec_mem_haltSet_iff]
        exact (M.haltsAtZero_iff_of_step hstep).mpr hc'
  rw [isBenignSetTorsionFree_iff, hEq]; exact hP_benign

private def padZero_tf : ∀ k : ℕ, (Fin 1 → ℤ) → (Fin (k + 1) → ℤ)
  | 0, v => v
  | k + 1, v => Fin.snoc (padZero_tf k v) 0

private lemma padZero_zero_tf (v : Fin 1 → ℤ) : ∀ k : ℕ, padZero_tf k v 0 = v 0
  | 0 => rfl
  | k + 1 => by
    change Fin.snoc (α := fun _ ↦ ℤ) (padZero_tf k v) 0 (0 : Fin (k + 1)).castSucc = v 0
    rw [Fin.snoc_castSucc]; exact padZero_zero_tf v k

private lemma padZero_ne_zero_tf (v : Fin 1 → ℤ) :
    ∀ (k : ℕ) (i : Fin (k + 1)), i ≠ 0 → padZero_tf k v i = 0
  | 0, i, hi => (hi (Fin.ext (by omega))).elim
  | k + 1, i, hi => by
    refine Fin.lastCases (by simp [padZero_tf]) (fun j hj ↦ ?_) i hi
    simp only [padZero_tf, Fin.snoc_castSucc]
    exact padZero_ne_zero_tf v k j (fun h0 ↦ hj (by rw [h0]; rfl))

private lemma isBenignSetTorsionFree_of_padZero :
    ∀ (k : ℕ) (X : Set (Fin (k + 1) → ℤ)), IsBenignSetTorsionFree X →
      IsBenignSetTorsionFree {v : Fin 1 → ℤ | padZero_tf k v ∈ X}
  | 0, _, hX => hX
  | k + 1, X, hX => by
    have hSnoc := hX.of_snoc_zero
    have hih := isBenignSetTorsionFree_of_padZero k _ hSnoc
    convert hih using 1; ext v; rfl

/-- Every recursively enumerable predicate `P : ℕ → Prop` yields a torsion-free benign subset
`{v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n}` of `Fin 1 → ℤ`. -/
theorem isBenignSetTorsionFree_of_rePred {P : ℕ → Prop} (hP : REPred P) :
    IsBenignSetTorsionFree {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n} := by
  obtain ⟨m, r, M, hM⟩ := hP.exists_registerMachine_haltsAtZero
  have hlast_ne : Fin.last (r + 1) ≠ 0 := (Fin.last_pos (n := r)).ne'
  have hEq : {v : Fin 1 → ℤ | ∃ n : ℕ, v 0 = n ∧ P n} =
      {v : Fin 1 → ℤ | padZero_tf (r + 1) v ∈ haltSet M} := by
    ext v; simp only [Set.mem_ofPred_eq, mem_haltSet_iff]; constructor
    · rintro ⟨n, hv0, hPn⟩
      refine ⟨(0, Fin.cons n (fun _ ↦ 0)), (hM n).mp hPn, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [configVec_last, padZero_ne_zero_tf v (r + 1) (Fin.last (r + 1)) hlast_ne]; rfl
      · refine Fin.cases ?_ (fun l ↦ ?_) j
        · rw [configVec_castSucc]; dsimp only
          rw [Fin.cons_zero, ← hv0,
            show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) from rfl, padZero_zero_tf]
        · rw [configVec_castSucc]; dsimp only
          rw [Fin.cons_succ, padZero_ne_zero_tf v (r + 1) l.succ.castSucc]
          · rfl
          · intro h0; have := congrArg Fin.val h0; simp at this
    · rintro ⟨⟨q, reg⟩, hhalt, hcv⟩
      have hq : q = 0 := Fin.ext <| by
        have hlast := congrFun hcv (Fin.last (r + 1))
        rw [configVec_last, padZero_ne_zero_tf v (r + 1) (Fin.last (r + 1)) hlast_ne] at hlast
        exact Int.ofNat.inj hlast
      have hreg_succ : ∀ l : Fin r, reg l.succ = 0 := fun l ↦ by
        have hl := congrFun hcv l.succ.castSucc
        rw [configVec_castSucc, padZero_ne_zero_tf v (r + 1) l.succ.castSucc
          (fun h0 ↦ by have := congrArg Fin.val h0; simp at this)] at hl
        exact Int.ofNat.inj hl
      have hreg_eq : reg = Fin.cons (reg 0) (fun _ ↦ 0) := by
        ext j; refine Fin.cases (by simp) (fun l ↦ by simp [hreg_succ l]) j
      have hv0 : v 0 = (reg 0 : ℤ) := by
        have h0 := congrFun hcv (0 : Fin (r + 1)).castSucc
        rw [configVec_castSucc, show (0 : Fin (r + 1)).castSucc = (0 : Fin (r + 1 + 1)) from rfl,
          padZero_zero_tf] at h0
        exact h0.symm
      refine ⟨reg 0, hv0, (hM (reg 0)).mpr ?_⟩
      rwa [hq, hreg_eq] at hhalt
  rw [hEq]
  exact isBenignSetTorsionFree_of_padZero (r + 1) (haltSet M) (isBenignSetTorsionFree_haltsAtZero M)

end TorsionFreeHalting

/-! ### 2. Word-Code Graph & Torsion-Free Higman Embedding Theorem -/

section TorsionFreeHigman

private lemma isMulTorsionFree_prod_tf {G H : Type*} [Group G] [Group H]
    [IsMulTorsionFree G] [IsMulTorsionFree H] : IsMulTorsionFree (G × H) :=
  IsMulTorsionFree.of_not_isOfFinOrder fun ⟨a, b⟩ hne hfin ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact hne (Prod.ext ((pow_eq_one_iff_left hn.ne').mp (congrArg Prod.fst hpow))
      ((pow_eq_one_iff_left hn.ne').mp (congrArg Prod.snd hpow)))

private lemma isMulTorsionFree_wordScaleHNN (n : ℕ) : IsMulTorsionFree (wordScaleHNN n) := by
  have : IsMulTorsionFree (HigmanBase 1) := isMulTorsionFree_higmanBase 1
  exact HNNExtension.isMulTorsionFree

private lemma wordScaleHom_conjC_tf (B : ℕ) (v : Fin 1 → ℤ) :
    wordScaleHom B (conjC 1 v) = conjC 1 (fun i ↦ (B : ℤ) * v i) := by
  have hC : wordScaleHom B (baseC 1) = baseC 1 := rfl
  have hvec : wordScaleHom B (baseVec 1 v) = baseVec 1 (fun i ↦ (B : ℤ) * v i) := by
    rw [baseVec_def, baseVec_def]
    change Monoid.Coprod.inr (fun i ↦ (Multiplicative.ofAdd (v i)) ^ B) =
      Monoid.Coprod.inr (fun i ↦ Multiplicative.ofAdd ((B : ℤ) * v i))
    exact congrArg Monoid.Coprod.inr (funext fun i ↦ by rw [← ofAdd_nsmul, nsmul_eq_mul])
  rw [conjC_def, map_mul, map_mul, map_inv, hvec, hC, conjC_def]

private noncomputable def scaleConjAut_tf {n : ℕ} (ℓ : Fin n × Bool) : MulAut (wordScaleHNN n) :=
  MulAut.conj ((HNNExtension.of (φ := wordScaleEquiv n)
    (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * HNNExtension.t (φ := wordScaleEquiv n))

private lemma scaleConjAut_of_conjC_tf {n : ℕ} (ℓ : Fin n × Bool) (m : ℤ) :
    scaleConjAut_tf ℓ (HNNExtension.of (φ := wordScaleEquiv n) (conjC 1 ![m])) =
      HNNExtension.of (φ := wordScaleEquiv n)
        (conjC 1 ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)]) := by
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let tE : wordScaleHNN n := HNNExtension.t (φ := wordScaleEquiv n)
  have ht : tE * ofE (conjC 1 ![m]) * tE⁻¹ =
      ofE (conjC 1 ![(wordBase n : ℤ) * m]) := by
    have hc := (HNNExtension.equiv_eq_conj (φ := wordScaleEquiv n)
      ⟨conjC 1 ![m], Subgroup.mem_top _⟩).symm
    have hsc : ((wordScaleEquiv n ⟨conjC 1 ![m], Subgroup.mem_top _⟩ : _) : HigmanBase 1) =
        conjC 1 ![(wordBase n : ℤ) * m] := by
      change wordScaleHom (wordBase n) (conjC 1 ![m]) = _
      rw [wordScaleHom_conjC_tf]; congr 1; ext i; fin_cases i; simp
    rw [hsc] at hc; exact hc
  change ((ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE) * ofE (conjC 1 ![m]) *
      ((ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE)⁻¹ = _
  rw [mul_inv_rev, inv_inv, show (ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * tE *
        ofE (conjC 1 ![m]) * (tE⁻¹ * ofE (baseVec 1 ![(letterDigit ℓ : ℤ)])) =
      (ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]))⁻¹ * (tE * ofE (conjC 1 ![m]) * tE⁻¹) *
        ofE (baseVec 1 ![(letterDigit ℓ : ℤ)]) by group, ht]
  rw [← map_inv, ← map_mul, ← map_mul]; congr 1
  rw [conjC_def, conjC_def, show ![(wordBase n : ℤ) * m + (letterDigit ℓ : ℤ)] =
      ![(wordBase n : ℤ) * m] + ![(letterDigit ℓ : ℤ)] by ext i; fin_cases i; simp,
    baseVec_add, mul_inv_rev]
  group

private lemma freeGroup_mk_cons_tf {α : Type*} (a : α) (b : Bool) (l : List (α × Bool)) :
    FreeGroup.mk ((a, b) :: l) = (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) *
      FreeGroup.mk l := by
  cases b
  · change FreeGroup.mk ([(a, false)] ++ l) = (FreeGroup.mk [(a, true)])⁻¹ * FreeGroup.mk l
    rw [← FreeGroup.mul_mk, FreeGroup.inv_mk]; rfl
  · change FreeGroup.mk ([(a, true)] ++ l) = FreeGroup.mk [(a, true)] * FreeGroup.mk l
    exact FreeGroup.mul_mk.symm

private lemma freeGroup_mem_closure_of_iff_tf {α : Type*} [DecidableEq α] (S : Set α)
    (w : FreeGroup α) :
    w ∈ Subgroup.closure (FreeGroup.of '' S) ↔ ∀ p ∈ w.toWord, p.1 ∈ S := by
  constructor
  · intro hw
    let K : Subgroup (FreeGroup α) :=
      { carrier := {x | ∀ p ∈ x.toWord, p.1 ∈ S}
        one_mem' := by simp
        mul_mem' := fun {x y} hx hy p hp ↦
          (List.mem_append.mp ((FreeGroup.toWord_mul_sublist x y).subset hp)).elim (hx p) (hy p)
        inv_mem' := fun {x} hx p hp ↦ by
          rw [FreeGroup.toWord_inv] at hp
          simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp; exact hx q hq }
    have hle : Subgroup.closure (FreeGroup.of '' S) ≤ K := by
      rw [Subgroup.closure_le]
      rintro _ ⟨a, ha, rfl⟩ p hp
      simp only [FreeGroup.toWord_of, List.mem_singleton] at hp; exact hp ▸ ha
    exact hle hw
  · intro hw; rw [← FreeGroup.mk_toWord (x := w)]
    generalize w.toWord = l at hw; induction l with
    | nil => exact one_mem _
    | cons p rest ih =>
      rcases p with ⟨a, b⟩
      have ha : FreeGroup.of a ∈ Subgroup.closure (FreeGroup.of '' S) :=
        Subgroup.subset_closure ⟨a, hw (a, b) List.mem_cons_self, rfl⟩
      have hrest := ih (fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
      rw [freeGroup_mk_cons_tf]; cases b
      · exact mul_mem (inv_mem ha) hrest
      · exact mul_mem ha hrest

private lemma freeGroup_map_mk_tf {α β : Type*} (f : α → β) :
    ∀ l : List (α × Bool), FreeGroup.map f (FreeGroup.mk l) = FreeGroup.mk (l.map (Prod.map f id))
  | [] => map_one _
  | (a, b) :: rest => by
    rw [freeGroup_mk_cons_tf, map_mul, freeGroup_map_mk_tf f rest, List.map_cons,
      freeGroup_mk_cons_tf]
    cases b <;> simp

private lemma toWord_freeGroup_map_of_injective_tf {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    (FreeGroup.map f w).toWord = w.toWord.map (Prod.map f id) := by
  have hmk : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (Prod.map f id)) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    exact freeGroup_map_mk_tf f w.toWord
  rw [hmk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ?_
  rw [FreeGroup.IsReduced, List.isChain_map]
  exact FreeGroup.isReduced_toWord.imp fun {a b} hab hEq ↦ hab (hf hEq)

private def letterVal_tf {n : ℕ} (ℓ : Fin n × Bool) : FreeGroup (Fin n) :=
  if ℓ.2 then FreeGroup.of ℓ.1 else (FreeGroup.of ℓ.1)⁻¹

private def letterAut_tf {n : ℕ} (ℓ : Fin n × Bool) :
    MulAut (FreeGroup (Fin n) ∗ Multiplicative ℤ) :=
  let x : FreeGroup (Fin n) ∗ Multiplicative ℤ := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let fwd : FreeGroup (Fin n) ∗ Multiplicative ℤ →* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
    Monoid.Coprod.lift Monoid.Coprod.inl (zpowersHom _ (x * Monoid.Coprod.inl (letterVal_tf ℓ)))
  let bwd : FreeGroup (Fin n) ∗ Multiplicative ℤ →* FreeGroup (Fin n) ∗ Multiplicative ℤ :=
    Monoid.Coprod.lift Monoid.Coprod.inl (zpowersHom _ (x * Monoid.Coprod.inl (letterVal_tf ℓ)⁻¹))
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul
    left_inv := fun z ↦ DFunLike.congr_fun (show bwd.comp fwd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun g ↦ by simp [fwd, bwd])
        (MonoidHom.ext_mint (by
          change bwd (fwd x) = x
          have h1 : fwd x = x * Monoid.Coprod.inl (letterVal_tf ℓ) := by
            simp [fwd, x, zpowersHom_apply]
          have h2 : bwd x = x * Monoid.Coprod.inl (letterVal_tf ℓ)⁻¹ := by
            simp [bwd, x, zpowersHom_apply]
          have h3 : bwd (Monoid.Coprod.inl (letterVal_tf ℓ)) =
              Monoid.Coprod.inl (letterVal_tf ℓ) := by simp [bwd]
          rw [h1, map_mul, h2, h3, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]))) z
    right_inv := fun z ↦ DFunLike.congr_fun (show fwd.comp bwd = MonoidHom.id _ from
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun g ↦ by simp [fwd, bwd])
        (MonoidHom.ext_mint (by
          change fwd (bwd x) = x
          have h1 : bwd x = x * Monoid.Coprod.inl (letterVal_tf ℓ)⁻¹ := by
            simp [bwd, x, zpowersHom_apply]
          have h2 : fwd x = x * Monoid.Coprod.inl (letterVal_tf ℓ) := by
            simp [fwd, x, zpowersHom_apply]
          have h3 : fwd (Monoid.Coprod.inl (letterVal_tf ℓ)⁻¹) =
              Monoid.Coprod.inl (letterVal_tf ℓ)⁻¹ := by simp [fwd]
          rw [h1, map_mul, h2, h3, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]))) z }

private lemma letterAut_apply_tf {n : ℕ} (ℓ : Fin n × Bool) (w : FreeGroup (Fin n)) :
    letterAut_tf ℓ (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl w) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (letterVal_tf ℓ * w) := by
  rw [map_mul]
  have h1 : letterAut_tf ℓ (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (letterVal_tf ℓ) := by
    simp [letterAut_tf, zpowersHom_apply]
  have h2 : letterAut_tf ℓ (Monoid.Coprod.inl w) = Monoid.Coprod.inl w := by simp [letterAut_tf]
  rw [h1, h2, mul_assoc, ← map_mul]

private noncomputable def wordGraphGen_tf (n : ℕ) (w : List (Fin n × Bool)) :
    (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n :=
  (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w),
    HNNExtension.of (φ := wordScaleEquiv n) (conjC 1 ![(wordCode w : ℤ)]))

private lemma wordGraph_inf_snd_tf {n : ℕ} (X : Set (Fin 1 → ℤ)) :
    let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
    Subgroup.closure (Set.range (wordGraphGen_tf n)) ⊓
        (⊤ : Subgroup (FreeGroup (Fin n) ∗ Multiplicative ℤ)).prod ((conjSubgroup 1 X).map ofE) =
      Subgroup.closure (wordGraphGen_tf n '' {w | ![(wordCode w : ℤ)] ∈ X}) := by
  classical
  intro ofE
  refine le_antisymm ?_ (le_inf
    (Subgroup.closure_mono (by rintro _ ⟨w, -, rfl⟩; exact ⟨w, rfl⟩))
    (by
      rw [Subgroup.closure_le]
      rintro _ ⟨w, hwX, rfl⟩
      exact ⟨Subgroup.mem_top _, conjC 1 ![(wordCode w : ℤ)],
        (conjC_mem_conjSubgroup_iff 1 X _).mpr hwX, rfl⟩))
  let γ : FreeGroup (List (Fin n × Bool)) →*
      (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n := FreeGroup.lift (wordGraphGen_tf n)
  let enc : List (Fin n × Bool) → (Fin 1 → ℤ) := fun w ↦ ![(wordCode w : ℤ)]
  have henc_inj : Function.Injective enc := fun w₁ w₂ h ↦
    wordCode_injective (Int.ofNat.inj (congrFun h 0))
  have hW_range : Subgroup.closure (Set.range (wordGraphGen_tf n)) = γ.range := by
    refine le_antisymm (by rw [Subgroup.closure_le]; rintro _ ⟨w, rfl⟩; exact ⟨FreeGroup.of w, by
        simp [γ]⟩) ?_
    rintro _ ⟨u, rfl⟩
    refine FreeGroup.induction_on u (by simp) (fun w ↦ by
        simp only [γ, FreeGroup.lift_apply_of]; exact Subgroup.subset_closure ⟨w, rfl⟩)
      (fun w ih ↦ by rw [map_inv]; exact inv_mem ih)
      (fun a b iha ihb ↦ by rw [map_mul]; exact mul_mem iha ihb)
  rintro z ⟨hzW, hzP⟩
  obtain ⟨u, rfl⟩ := (hW_range ▸ hzW : z ∈ γ.range)
  have hsnd : (γ u).2 = ofE (conjCHom 1 (FreeGroup.map enc u)) := by
    have hcomp : (MonoidHom.snd _ _).comp γ = (ofE.comp (conjCHom 1)).comp (FreeGroup.map enc) := by
      ext w; simp [γ, wordGraphGen_tf, enc, ofE]
    exact DFunLike.congr_fun hcomp u
  have hu_mem : FreeGroup.map enc u ∈ Subgroup.closure (FreeGroup.of '' X) := by
    have h2 : ofE (conjCHom 1 (FreeGroup.map enc u)) ∈ (conjSubgroup 1 X).map ofE := hsnd ▸ hzP.2
    obtain ⟨y, hy, hyEq⟩ := h2
    have hy' : conjCHom 1 (FreeGroup.map enc u) ∈ conjSubgroup 1 X :=
      (HNNExtension.of_injective (φ := wordScaleEquiv n) hyEq) ▸ hy
    rw [conjSubgroup_eq_map] at hy'
    obtain ⟨v, hv, hvEq⟩ := hy'
    exact (conjCHom_injective 1 hvEq) ▸ hv
  have hu_sub : u ∈ Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X}) := by
    rw [freeGroup_mem_closure_of_iff_tf] at hu_mem ⊢
    rw [toWord_freeGroup_map_of_injective_tf henc_inj] at hu_mem
    intro p hp
    exact hu_mem (Prod.map enc id p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hle : (Subgroup.closure (FreeGroup.of '' {w | enc w ∈ X})).map γ ≤
      Subgroup.closure (wordGraphGen_tf n '' {w | enc w ∈ X}) := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨w, hwX, rfl⟩, rfl⟩
    exact Subgroup.subset_closure ⟨w, hwX, by simp [γ]⟩
  exact hle ⟨u, hu_sub, rfl⟩

private lemma isBenignTorsionFree_wordGraph_tf (n : ℕ) :
    (Subgroup.closure (Set.range (wordGraphGen_tf n))).IsBenignTorsionFree := by
  have : IsMulTorsionFree (FreeGroup (Fin n) ∗ Multiplicative ℤ) := Monoid.Coprod.isMulTorsionFree
  have : IsMulTorsionFree (wordScaleHNN n) := isMulTorsionFree_wordScaleHNN n
  have : IsMulTorsionFree ((FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n) :=
    isMulTorsionFree_prod_tf
  let Γ := (FreeGroup (Fin n) ∗ Multiplicative ℤ) × wordScaleHNN n
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let W : Subgroup Γ := Subgroup.closure (Set.range (wordGraphGen_tf n))
  let S₀ : Subgroup Γ := Subgroup.zpowers (wordGraphGen_tf n [])
  have hS₀_fg : Group.FG S₀ := inferInstance
  let eIdx : Fin (n + n) ≃ Fin n × Bool :=
    (finSumFinEquiv (m := n) (n := n)).symm.trans
      { toFun := Sum.elim (fun i ↦ (i, true)) (fun i ↦ (i, false))
        invFun := fun p ↦ if p.2 then Sum.inl p.1 else Sum.inr p.1
        left_inv := fun s ↦ by cases s <;> rfl
        right_inv := fun p ↦ by rcases p with ⟨i, b⟩; cases b <;> rfl }
  let K_nat : Subgroup (wordScaleHNN n) :=
    (conjSubgroup 1 {v : Fin 1 → ℤ | 0 ≤ v 0}).map ofE
  have hK_nat : K_nat.IsBenignTorsionFree :=
    isBenignSetTorsionFree_nonneg_one.map_of_injective
      (HNNExtension.of_injective (φ := wordScaleEquiv n))
  let A : Fin (n + n) → Subgroup Γ := fun _ ↦ (⊤ : Subgroup _).prod K_nat
  let Φ : Fin (n + n) → MulAut Γ :=
    fun idx ↦ MulEquiv.prodCongr (letterAut_tf (eIdx idx)) (scaleConjAut_tf (eIdx idx))
  let B : Fin (n + n) → Subgroup Γ := fun idx ↦ (A idx).map (Φ idx).toMonoidHom
  have hA : ∀ idx, (A idx).IsBenignTorsionFree :=
    fun _ ↦ Subgroup.IsBenignTorsionFree.top.prod hK_nat
  have hB : ∀ idx, (B idx).IsBenignTorsionFree := fun idx ↦ (hA idx).of_mulEquiv (Φ idx)
  have hΦ_gen : ∀ (idx : Fin (n + n)) (w : List (Fin n × Bool)),
      Φ idx (wordGraphGen_tf n w) = wordGraphGen_tf n (eIdx idx :: w) := fun idx w ↦ by
    refine Prod.ext ?_ ?_
    · change letterAut_tf (eIdx idx)
        (Monoid.Coprod.inr (Multiplicative.ofAdd 1) * Monoid.Coprod.inl (FreeGroup.mk w)) = _
      rw [letterAut_apply_tf]; dsimp only [letterVal_tf]
      rw [← freeGroup_mk_cons_tf (eIdx idx).1 (eIdx idx).2 w]; rfl
    · change scaleConjAut_tf (eIdx idx) (ofE (conjC 1 ![(wordCode w : ℤ)])) =
        ofE (conjC 1 ![(wordCode (eIdx idx :: w) : ℤ)])
      rw [scaleConjAut_of_conjC_tf]
      exact congrArg ofE (congrArg (conjC 1) (by ext i; fin_cases i; simp [wordCode_cons]))
  have hB_eq : ∀ idx : Fin (n + n),
      B idx = (⊤ : Subgroup _).prod ((conjSubgroup 1
        {v : Fin 1 → ℤ | ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE) :=
    fun idx ↦ by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨a, e⟩, ⟨-, he⟩, rfl⟩
        refine ⟨Subgroup.mem_top _, ?_⟩
        change scaleConjAut_tf (eIdx idx) e ∈ _
        have hle : K_nat.map (scaleConjAut_tf (eIdx idx)).toMonoidHom ≤
            (conjSubgroup 1 {v : Fin 1 → ℤ |
              ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE := by
          rw [show K_nat = Subgroup.closure ((ofE ∘ conjC 1) '' {v : Fin 1 → ℤ | 0 ≤ v 0}) by
              simp only [K_nat, conjSubgroup_def, MonoidHom.map_closure]; rw [← Set.image_comp],
            MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨_, ⟨v, hv0, rfl⟩, rfl⟩
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hv0
          have hv_eq : v = ![(m : ℤ)] := by ext i; fin_cases i; simpa using hm
          rw [hv_eq]
          change scaleConjAut_tf (eIdx idx) (ofE (conjC 1 ![(m : ℤ)])) ∈ _
          rw [scaleConjAut_of_conjC_tf]
          exact ⟨conjC 1 ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr ⟨m, by simp⟩, rfl⟩
        exact hle ⟨e, he, rfl⟩
      · rintro ⟨a, e⟩ ⟨-, he⟩
        obtain ⟨y, hy, rfl⟩ := he
        have hle : (conjSubgroup 1 {v : Fin 1 → ℤ |
            ∃ m : ℕ, v 0 = (wordBase n : ℤ) * m + letterDigit (eIdx idx)}).map ofE ≤
            K_nat.map (scaleConjAut_tf (eIdx idx)).toMonoidHom := by
          rw [conjSubgroup_def, MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨_, ⟨v, ⟨m, hm⟩, rfl⟩, rfl⟩
          have hv_eq : v = ![(wordBase n : ℤ) * m + letterDigit (eIdx idx)] := by
            ext i; fin_cases i; simpa using hm
          rw [hv_eq]
          exact ⟨ofE (conjC 1 ![(m : ℤ)]), ⟨conjC 1 ![(m : ℤ)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr (by simp), rfl⟩,
            scaleConjAut_of_conjC_tf (eIdx idx) (m : ℤ)⟩
        obtain ⟨e₀, he₀, he₀Eq⟩ := hle ⟨y, hy, rfl⟩
        exact ⟨((letterAut_tf (eIdx idx))⁻¹ a, e₀), ⟨Subgroup.mem_top _, he₀⟩,
          Prod.ext (by change letterAut_tf (eIdx idx) ((letterAut_tf (eIdx idx))⁻¹ a) = a; simp)
            (by change scaleConjAut_tf (eIdx idx) e₀ = ofE y; exact he₀Eq)⟩
  have hEq : W = partialAutClosure S₀ A B Φ := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      rintro _ ⟨w, rfl⟩
      induction w with
      | nil => exact le_partialAutClosure S₀ A B Φ (Subgroup.mem_zpowers _)
      | cons ℓ ws ih =>
        let idx := eIdx.symm ℓ
        have hA_mem : wordGraphGen_tf n ws ∈ A idx :=
          ⟨Subgroup.mem_top _, conjC 1 ![(wordCode ws : ℤ)],
            (conjC_mem_conjSubgroup_iff _ _ _).mpr (by simp), rfl⟩
        have hstep := partialAutClosure_map_le S₀ A B Φ idx
          ⟨wordGraphGen_tf n ws, ⟨ih, hA_mem⟩, rfl⟩
        change Φ idx (wordGraphGen_tf n ws) ∈ partialAutClosure S₀ A B Φ at hstep
        rwa [hΦ_gen, eIdx.apply_symm_apply] at hstep
    · rw [partialAutClosure_def]
      refine sInf_le ⟨Subgroup.zpowers_le.mpr (Subgroup.subset_closure ⟨[], rfl⟩),
        fun idx ↦ ⟨?_, ?_⟩⟩
      · refine (Subgroup.map_mono inf_le_left).trans ?_
        rw [show W = Subgroup.closure (Set.range (wordGraphGen_tf n)) from rfl,
          MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
        change Φ idx (wordGraphGen_tf n w) ∈ W
        rw [hΦ_gen]; exact Subgroup.subset_closure ⟨eIdx idx :: w, rfl⟩
      · rw [hB_eq idx, wordGraph_inf_snd_tf, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨w, ⟨m, hm⟩, rfl⟩, rfl⟩
        have hm' : wordCode w = wordBase n * m + letterDigit (eIdx idx) := by
          have : ((wordCode w : ℤ)) = (wordBase n : ℤ) * m + letterDigit (eIdx idx) := by
            simpa using hm
          exact_mod_cast this
        obtain ⟨ws, rfl, -⟩ := (wordCode_eq_add_iff w m (eIdx idx)).mp hm'
        change (Φ idx)⁻¹ (wordGraphGen_tf n (eIdx idx :: ws)) ∈ W
        rw [← hΦ_gen idx ws, MulAut.inv_apply_self]
        exact Subgroup.subset_closure ⟨ws, rfl⟩
  change W.IsBenignTorsionFree
  rw [hEq]
  exact (Subgroup.isBenignTorsionFree_iff _).mpr <|
    partialAutClosure_torsionFree A B Φ
      (fun idx ↦ (Subgroup.isBenignTorsionFree_iff _).mp (hA idx))
      (fun idx ↦ (Subgroup.isBenignTorsionFree_iff _).mp (hB idx))
      (fun _ ↦ rfl)

/-- Every recursively enumerable subgroup `R` of `FreeGroup (Fin n)` is torsion-free benign. -/
theorem isBenignTorsionFree_of_rePred {n : ℕ} {R : Subgroup (FreeGroup (Fin n))}
    (hR : REPred (· ∈ R)) : R.IsBenignTorsionFree := by
  have : IsMulTorsionFree (FreeGroup (Fin n) ∗ Multiplicative ℤ) := Monoid.Coprod.isMulTorsionFree
  have : IsMulTorsionFree (wordScaleHNN n) := isMulTorsionFree_wordScaleHNN n
  let F := FreeGroup (Fin n)
  let Fx := F ∗ Multiplicative ℤ
  let x : Fx := Monoid.Coprod.inr (Multiplicative.ofAdd 1)
  let inlF : F →* Fx := Monoid.Coprod.inl
  let ofE : HigmanBase 1 →* wordScaleHNN n := HNNExtension.of (φ := wordScaleEquiv n)
  let C_R : Set ℕ := {k | ∃ w : List (Fin n × Bool), wordCode w = k ∧ FreeGroup.mk w ∈ R}
  have hC_R : REPred (· ∈ C_R) := by
    have hpre : REPred (fun w : List (Fin n × Bool) ↦ FreeGroup.mk w ∈ R) :=
      PaperLib.REPred.preimage FreeGroup.computable_mk hR
    exact (PaperLib.REPred.image hpre (primrec_wordCode n).to_comp).of_eq fun k ↦ by
      simp only [Set.mem_ofPred_eq, C_R]
      exact ⟨fun ⟨w, hw, hwk⟩ ↦ ⟨w, hwk, hw⟩, fun ⟨w, hwk, hw⟩ ↦ ⟨w, hw, hwk⟩⟩
  let X_R : Set (Fin 1 → ℤ) := {v | ∃ k : ℕ, v 0 = k ∧ k ∈ C_R}
  have hX_R : IsBenignSetTorsionFree X_R := isBenignSetTorsionFree_of_rePred hC_R
  let K_R : Subgroup (wordScaleHNN n) := (conjSubgroup 1 X_R).map ofE
  have hK_R : K_R.IsBenignTorsionFree :=
    hX_R.map_of_injective (HNNExtension.of_injective (φ := wordScaleEquiv n))
  let W_R : Subgroup (Fx × wordScaleHNN n) :=
    Subgroup.closure (Set.range (wordGraphGen_tf n)) ⊓ (⊤ : Subgroup Fx).prod K_R
  have hW_R_benign : W_R.IsBenignTorsionFree :=
    (isBenignTorsionFree_wordGraph_tf n).inf (Subgroup.IsBenignTorsionFree.top.prod hK_R)
  have hW_R_eq : W_R = Subgroup.closure (wordGraphGen_tf n '' {w | FreeGroup.mk w ∈ R}) := by
    rw [show W_R = Subgroup.closure (Set.range (wordGraphGen_tf n)) ⊓
        (⊤ : Subgroup Fx).prod ((conjSubgroup 1 X_R).map ofE) from rfl, wordGraph_inf_snd_tf]
    congr 2; ext w; simp only [Set.mem_ofPred_eq, X_R, C_R, Matrix.cons_val_zero]
    constructor
    · rintro ⟨k, hk, w', rfl, hw'R⟩
      exact (wordCode_injective (Int.ofNat.inj hk.symm)) ▸ hw'R
    · intro hwR; exact ⟨wordCode w, rfl, w, rfl, hwR⟩
  let J : Subgroup (Fx × wordScaleHNN n) := W_R ⊔ (⊥ : Subgroup Fx).prod (⊤ : Subgroup _)
  have hJ_benign : J.IsBenignTorsionFree :=
    hW_R_benign.sup (Subgroup.IsBenignTorsionFree.bot.prod Subgroup.IsBenignTorsionFree.top)
  let P_R : Subgroup Fx := J.comap (MonoidHom.inl Fx (wordScaleHNN n))
  have hP_R_benign : P_R.IsBenignTorsionFree :=
    hJ_benign.comap_of_injective (Prod.mk_left_injective 1)
  have hP_R_eq : P_R = Subgroup.closure {y : Fx | ∃ r ∈ R, y = x * inlF r} := by
    have hfst : P_R = W_R.map (MonoidHom.fst Fx (wordScaleHNN n)) := by
      refine le_antisymm ?_ ?_
      · intro a ha
        have hle : J ≤ (W_R.map (MonoidHom.fst Fx (wordScaleHNN n))).prod ⊤ :=
          sup_le (fun p hp ↦ ⟨⟨p, hp, rfl⟩, Subgroup.mem_top _⟩)
            (by rintro ⟨u, _⟩ ⟨hu, -⟩; exact ⟨hu ▸ one_mem _, Subgroup.mem_top _⟩)
        exact (hle ha).1
      · rintro _ ⟨⟨a, e⟩, hae, rfl⟩
        change (a, 1) ∈ J
        rw [show (a, (1 : wordScaleHNN n)) = (a, e) * (1, e⁻¹) by simp]
        exact mul_mem (Subgroup.mem_sup_left hae)
          (Subgroup.mem_sup_right ⟨rfl, Subgroup.mem_top _⟩)
    rw [hfst, hW_R_eq, MonoidHom.map_closure]
    congr 1; ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hwR, rfl⟩, rfl⟩; exact ⟨FreeGroup.mk w, hwR, rfl⟩
    · rintro ⟨r, hrR, rfl⟩
      refine ⟨wordGraphGen_tf n r.toWord, ⟨r.toWord, by rwa [FreeGroup.mk_toWord], rfl⟩, ?_⟩
      change x * inlF (FreeGroup.mk r.toWord) = x * inlF r
      rw [FreeGroup.mk_toWord]
  let πF : Fx →* F := Monoid.Coprod.lift (MonoidHom.id F) 1
  have hinlF_inj : Function.Injective inlF :=
    Function.LeftInverse.injective (g := πF) fun g ↦ Monoid.Coprod.lift_apply_inl _ _ g
  have hcomap : P_R.comap inlF = R := by
    refine le_antisymm ?_ ?_
    · have hle : P_R ≤ R.comap πF := by
        rw [hP_R_eq, Subgroup.closure_le]
        rintro _ ⟨r, hrR, rfl⟩
        change πF (x * inlF r) ∈ R
        rw [map_mul, show πF x = 1 from Monoid.Coprod.lift_apply_inr _ _ _,
          show πF (inlF r) = r from Monoid.Coprod.lift_apply_inl _ _ _, one_mul]
        exact hrR
      intro g hg
      have hg' : πF (inlF g) ∈ R := hle hg
      rwa [show πF (inlF g) = g from Monoid.Coprod.lift_apply_inl _ _ _] at hg'
    · intro r hrR
      have hx : x ∈ P_R := by
        rw [hP_R_eq]; exact Subgroup.subset_closure ⟨1, R.one_mem, by simp [inlF]⟩
      have hxr : x * inlF r ∈ P_R := by
        rw [hP_R_eq]; exact Subgroup.subset_closure ⟨r, hrR, rfl⟩
      change inlF r ∈ P_R
      rw [show inlF r = x⁻¹ * (x * inlF r) by group]
      exact mul_mem (inv_mem hx) hxr
  rw [← hcomap]
  exact hP_R_benign.comap_of_injective hinlF_inj

/-- The normal closure of any recursively enumerable relator set `S ⊆ FreeGroup (Fin n)` is
torsion-free benign. -/
theorem isBenignTorsionFree_normalClosure_of_rePred {n : ℕ} {S : Set (FreeGroup (Fin n))}
    (hS : REPred (· ∈ S)) : (Subgroup.normalClosure S).IsBenignTorsionFree :=
  isBenignTorsionFree_of_rePred (Subgroup.rePred_normalClosure hS)

/-- **Torsion-free Higman Embedding Theorem (presentation form)**: every torsion-free finitely
generated recursively presented group `PresentedGroup S` (`S ⊆ FreeGroup (Fin n)` with
`REPred (· ∈ S)` and `IsMulTorsionFree (PresentedGroup S)`) embeds into a **torsion-free**
finitely presented group `H`. -/
theorem exists_torsionFree_fp_embedding_of_rePred_relators {n : ℕ} {S : Set (FreeGroup (Fin n))}
    (hS : REPred (· ∈ S)) [IsMulTorsionFree (PresentedGroup S)] :
    ∃ (H : Type) (_ : Group H) (_ : Group.IsFinitelyPresented H) (_ : IsMulTorsionFree H)
      (ι : PresentedGroup S →* H), Function.Injective ι :=
  @Subgroup.IsBenignTorsionFree.exists_torsionFree_fp_embedding_quotient (FreeGroup (Fin n)) _ _
    (Subgroup.normalClosure S) inferInstance ‹IsMulTorsionFree (PresentedGroup S)›
    (isBenignTorsionFree_normalClosure_of_rePred hS)

/-- **Torsion-free Higman Embedding Theorem**: a finitely generated group `G` embeds into a
**torsion-free** finitely presented group if and only if `G` is torsion-free and recursively
presented (`IsMulTorsionFree G` and `G ≃* PresentedGroup S` for some `n : ℕ` and recursively
enumerable relator set `S ⊆ FreeGroup (Fin n)`). -/
theorem exists_torsionFree_fp_embedding_iff {G : Type u} [Group G] [Group.FG G] :
    (∃ (H : Type u) (_ : Group H) (_ : Group.IsFinitelyPresented H) (_ : IsMulTorsionFree H)
        (ι : G →* H), Function.Injective ι) ↔
      IsMulTorsionFree G ∧
        ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))),
          REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S) := by
  constructor
  · rintro ⟨H, _, _, hHtf, ι, hι⟩
    have hGtf : IsMulTorsionFree G := hι.isMulTorsionFree ι
    obtain ⟨n, S, hS, hEq⟩ := exists_fp_embedding_iff_recursivelyPresented.mp
      ⟨H, inferInstance, inferInstance, ι, hι⟩
    exact ⟨hGtf, n, S, hS, hEq⟩
  · rintro ⟨hGtf, n, S, hS, ⟨e⟩⟩
    have : IsMulTorsionFree (PresentedGroup S) :=
      e.symm.injective.isMulTorsionFree e.symm.toMonoidHom
    obtain ⟨H₀, _, _, _, ι₀, hι₀⟩ := exists_torsionFree_fp_embedding_of_rePred_relators hS
    let eU : H₀ ≃* ULift.{u} H₀ := MulEquiv.ulift.symm
    have : Group.IsFinitelyPresented (ULift.{u} H₀) := Group.IsFinitelyPresented.equiv eU
    have : IsMulTorsionFree (ULift.{u} H₀) := eU.symm.injective.isMulTorsionFree eU.symm.toMonoidHom
    exact ⟨ULift.{u} H₀, inferInstance, inferInstance, inferInstance,
      eU.toMonoidHom.comp (ι₀.comp e.toMonoidHom),
      eU.injective.comp (hι₀.comp e.injective)⟩

end TorsionFreeHigman

section Witnesses

/-- Positive witness: `FreeGroup (Fin 1)` (isomorphic to `Multiplicative ℤ`) is nontrivial,
torsion-free, finitely generated, and recursively presented, hence embeds into a torsion-free
finitely presented group. -/
theorem exists_nontrivial_torsionFree_re_embeds_torsionFree_fp :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Nontrivial G) (_ : Group.FG G)
      (_ : IsMulTorsionFree G) (_ : Group.IsFinitelyPresented H) (_ : IsMulTorsionFree H)
      (ι : G →* H), Function.Injective ι := by
  have hS : REPred (· ∈ (∅ : Set (FreeGroup (Fin 1)))) :=
    PaperLib.REPred.finite Set.finite_empty
  let e : PresentedGroup (∅ : Set (FreeGroup (Fin 1))) ≃* FreeGroup (Fin 1) :=
    PresentedGroup.emptyRelatorsEquiv (Fin 1)
  have : IsMulTorsionFree (PresentedGroup (∅ : Set (FreeGroup (Fin 1)))) :=
    e.injective.isMulTorsionFree e.toMonoidHom
  obtain ⟨H, _, _, _, ι, hι⟩ := exists_torsionFree_fp_embedding_of_rePred_relators hS
  have hnt : Nontrivial (PresentedGroup (∅ : Set (FreeGroup (Fin 1)))) := by
    have : Nontrivial (FreeGroup (Fin 1)) := ⟨⟨FreeGroup.of 0, 1, FreeGroup.of_ne_one _⟩⟩
    exact e.symm.injective.nontrivial
  exact ⟨PresentedGroup (∅ : Set (FreeGroup (Fin 1))), H, inferInstance, inferInstance,
    hnt, inferInstance, inferInstance, inferInstance, inferInstance, ι, hι⟩

/-- Torsion-sharpness witness: `Multiplicative (ZMod 2)` is finitely generated and recursively
presented (indeed finite, hence finitely presented), yet has nontrivial 2-torsion and therefore
cannot embed into any torsion-free finitely presented group. -/
theorem exists_re_with_torsion_not_embeds_torsionFree_fp :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (_ : Nontrivial G),
      (∃ (n : ℕ) (S : Set (FreeGroup (Fin n))),
        REPred (· ∈ S) ∧ Nonempty (G ≃* PresentedGroup S)) ∧
      ¬ ∃ (H : Type) (_ : Group H) (_ : Group.IsFinitelyPresented H) (_ : IsMulTorsionFree H)
        (ι : G →* H), Function.Injective ι := by
  let S : Set (FreeGroup (Fin 1)) := {FreeGroup.of 0 * FreeGroup.of 0}
  have hS : REPred (· ∈ S) := PaperLib.REPred.finite (Set.finite_singleton _)
  let π : FreeGroup (Fin 1) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hπ_surj : Function.Surjective π := fun z ↦ by
    have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 :=
      match h : (Multiplicative.toAdd z).val with
      | 0 => .inl (ZMod.val_injective 2 h)
      | 1 => .inr (ZMod.val_injective 2 h)
      | _ + 2 => absurd h (by have := (Multiplicative.toAdd z).val_lt; omega)
    rcases hz with h0 | h1
    · exact ⟨1, Multiplicative.toAdd.injective (by simp [h0])⟩
    · exact ⟨FreeGroup.of 0, Multiplicative.toAdd.injective (by simp [π, h1])⟩
  have hker : Subgroup.normalClosure S = π.ker := by
    refine le_antisymm (Subgroup.normalClosure_le_normal ?_) ?_
    · rintro _ rfl
      change π (FreeGroup.of 0 * FreeGroup.of 0) = 1
      rw [map_mul, FreeGroup.lift_apply_of]
      exact Multiplicative.toAdd.injective
        (by simp only [toAdd_mul, toAdd_ofAdd, toAdd_one]; decide)
    · intro w hw
      rw [MonoidHom.mem_ker] at hw
      have hq : PresentedGroup.mk S w = 1 ∨
          PresentedGroup.mk S w = PresentedGroup.of (0 : Fin 1) := by
        have hmem : PresentedGroup.mk S w ∈
            Subgroup.zpowers (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) := by
          have htop : Subgroup.zpowers (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) = ⊤ := by
            rw [eq_top_iff]; intro x _
            obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective S x
            refine FreeGroup.induction_on u ⟨0, by simp⟩
              (fun i ↦ ⟨1, by
                rw [Fin.eq_zero i]
                change (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ (1 : ℤ) = _
                rw [zpow_one]; rfl⟩)
              (fun i ⟨k, hk⟩ ↦ ⟨-k, by
                change (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ (-k) = _
                rw [zpow_neg]; exact congrArg Inv.inv hk⟩)
              fun _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, by
                change (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ (k₁ + k₂) = _
                rw [zpow_add]
                change ((fun m : ℤ ↦ (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ m) k₁) *
                  ((fun m : ℤ ↦ (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ m) k₂) = _
                rw [hk₁, hk₂, map_mul]⟩
          exact htop ▸ Subgroup.mem_top _
        obtain ⟨k, hk⟩ := hmem
        have hsq : (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ (2 : ℤ) = 1 := by
          have h1 : PresentedGroup.mk S (FreeGroup.of 0 * FreeGroup.of 0) = 1 :=
            PresentedGroup.one_of_mem (Set.mem_singleton _)
          change PresentedGroup.mk S (FreeGroup.of 0) ^ (2 : ℤ) = 1
          rw [show (2 : ℤ) = (1 : ℤ) + 1 by rfl, zpow_add, zpow_one, ← map_mul]
          exact h1
        have hdiv : 2 * (k / 2) + k % 2 = k := Int.mul_ediv_add_emod k 2
        change (PresentedGroup.of (0 : Fin 1) : PresentedGroup S) ^ k = PresentedGroup.mk S w at hk
        rw [← hdiv, zpow_add, zpow_mul, hsq, one_zpow, one_mul] at hk
        have hm := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < 2)
        have hm0 := Int.emod_nonneg k (by omega : (2 : ℤ) ≠ 0)
        rcases show k % 2 = 0 ∨ k % 2 = 1 by omega with h0 | h1
        · exact .inl (hk.symm.trans (by simp [h0]))
        · exact .inr (hk.symm.trans (by simp [h1]))
      rcases hq with h1 | hgen
      · exact PresentedGroup.mk_eq_one_iff.mp h1
      · let π' : PresentedGroup S →* Multiplicative (ZMod 2) :=
          PresentedGroup.toGroup (f := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)) (by
            rintro _ rfl
            exact Multiplicative.toAdd.injective
              (by simp only [map_mul, FreeGroup.lift_apply_of, toAdd_mul, toAdd_ofAdd,
                toAdd_one]; decide))
        have hbad : π' (PresentedGroup.mk S w) = π w := rfl
        rw [hgen, hw] at hbad
        exact absurd (congrArg Multiplicative.toAdd hbad) (by decide)
  let e : Multiplicative (ZMod 2) ≃* PresentedGroup S :=
    ((QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker.symm))
  have hnt : Nontrivial (Multiplicative (ZMod 2)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance, hnt, ⟨1, S, hS, ⟨e⟩⟩, ?_⟩
  rintro ⟨H, _, _, hHtf, ι, hι⟩
  have htfG : IsMulTorsionFree (Multiplicative (ZMod 2)) := hι.isMulTorsionFree ι
  let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hx2 : x ^ 2 = 1 := Multiplicative.toAdd.injective (by
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one]; decide)
  exact (by decide : (1 : ZMod 2) ≠ 0)
    (congrArg Multiplicative.toAdd ((pow_eq_one_iff_left (a := x) (by decide : 2 ≠ 0)).mp hx2))

end Witnesses

end HigmanEmbedding
