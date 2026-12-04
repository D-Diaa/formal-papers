module

public import PaperLib.AlgebraicGeometry.FlagVarieties.SchubertVariety
public import TauCeti.GroupTheory.Coxeter.DemazureProduct

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Relative Position of Complete Flags, Matsumoto Galleries, and Braid Varieties

Develops the Weyl-group relative position calculus on `Module.CompleteFlag K n V`, its 0-Hecke and
Matsumoto word-gallery characterizations, Demazure composition bounds, framed complete flags, and
type-`A` braid matrices and affine braid varieties:

1. **Simple-reflection adjacency (`SimpleAdj`) and Bruhat-step-or-stay (`SimpleAdjOrEq`)**:
   `Module.CompleteFlag.SimpleAdj`, symmetry, irreflexivity, `LinearEquiv` invariance, the quadratic
   `(B s_i B)(B s_i B) = B ⊔ B s_i B` composition law `Module.CompleteFlag.SimpleAdj.comp_same`,
   idempotence of `SimpleAdjOrEq`, distant commutation (`|i - j| ≥ 2`), and the projective-plane
   braid hexagon (`|i - j| = 1`) over any division ring `K`.
2. **Matsumoto word-independence and Demazure triangle inequality**:
   `Module.CompleteFlag.WordGallery`, `Module.CompleteFlag.RelaxedGallery`,
   `Module.CompleteFlag.InRelativePosition`, reduced-word independence
   `Module.CompleteFlag.wordGallery_eq_of_isReduced_wordProd_eq` via `TauCeti.matsumoto` on the
   binary-relation monoid, additive-length gallery multiplication
   `Module.CompleteFlag.InRelativePosition.mul_of_length_add`, and the 0-Hecke Demazure bound
   `Module.CompleteFlag.RelaxedGallery.exists_bruhatLE_demazureProd` and
   `Module.CompleteFlag.InRelativePosition.bruhatLE_demazureProd_comp`.
3. **Successive 1D flag quotients, framed complete flags, and braid varieties**:
   `Module.CompleteFlag.stepQuotient` (`dim_K (F_{i+1} / F_i) = 1`), `Module.FramedFlag`, type-`A`
   braid matrices `Matrix.braidStepMatrix` (`det = -1`), and affine braid varieties
   `Matrix.braidVariety` cut out by upper-triangularity of `B_{i_1}(z_1) ⋯ B_{i_l}(z_l) P_w`.
4. **Nontrivial `Fin 3` witnesses**: explicit coordinate-flag gallery of length 3 in `Fl_3(ℚ³)`
   between `stdOppositeFlag ℚ 3` and `stdCompleteFlag ℚ 3` along both reduced words `[0, 1, 0]`
   and `[1, 0, 1]` of `Fin.revPerm`, plus a nonempty point of `braidVariety ℚ 3 [0, 1, 0] revPerm`.

## Main declarations

- `Module.CompleteFlag.SimpleAdj`, `Module.CompleteFlag.SimpleAdj.symm`,
  `Module.CompleteFlag.SimpleAdj.comp_same`, `Module.CompleteFlag.simpleAdj_comm_of_dist_ge_two`,
  `Module.CompleteFlag.simpleAdj_braid_of_succ`
- `Module.CompleteFlag.WordGallery`, `Module.CompleteFlag.RelaxedGallery`,
  `Module.CompleteFlag.wordGallery_eq_of_isReduced_wordProd_eq`,
  `Module.CompleteFlag.InRelativePosition`, `Module.CompleteFlag.inRelativePosition_iff_forall`,
  `Module.CompleteFlag.InRelativePosition.finrank_inf_eq`,
  `Module.CompleteFlag.InRelativePosition.unique`,
  `Module.CompleteFlag.InRelativePosition.mul_of_length_add`,
  `Module.CompleteFlag.RelaxedGallery.exists_bruhatLE_demazureProd`,
  `Module.CompleteFlag.InRelativePosition.bruhatLE_demazureProd_comp`,
  `Module.CompleteFlag.coordFlag_simpleAdj_mul_transposition`,
  `Module.CompleteFlag.inRelativePosition_stdOppositeFlag_coordFlag`
- `Module.CompleteFlag.stepQuotient`, `Module.CompleteFlag.finrank_stepQuotient`,
  `Module.FramedFlag`
- `Matrix.braidStepMatrix`, `Matrix.det_braidStepMatrix`, `Matrix.braidWordMatrix`,
  `Matrix.braidVariety`
- `Module.CompleteFlag.inRelativePosition_revPerm_stdOpposite_stdComplete_fin_three`,
  `Matrix.braidVariety_fin_three_revPerm_nonempty`
-/

public section

open TauCeti TauCeti.BraidGroup

namespace Module.CompleteFlag

section RelativePosition

variable {K : Type*} [DivisionRing K] {n : ℕ} {V W : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Index `i + 1 : Fin (n + 1)` modified by the `i`-th simple reflection `s_i`
(`i : Fin (n - 1)`). -/
def stepIndex (i : Fin (n - 1)) : Fin (n + 1) := ⟨i.val + 1, by omega⟩

@[simp]
theorem val_stepIndex (i : Fin (n - 1)) : (stepIndex i).val = i.val + 1 := by rfl

/-- Two complete flags `F₁, F₂ ∈ Fl_n(V)` are **adjacent at simple reflection `s_i`**
(`F₁ ~_{s_i} F₂`) if their `(i + 1)`-dimensional subspaces differ while all other subspaces
coincide. -/
def SimpleAdj (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) : Prop :=
  F₁.subspace (stepIndex i) ≠ F₂.subspace (stepIndex i) ∧
    ∀ j : Fin (n + 1), j ≠ stepIndex i → F₁.subspace j = F₂.subspace j

theorem simpleAdj_def (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) :
    F₁.SimpleAdj i F₂ =
      (F₁.subspace (stepIndex i) ≠ F₂.subspace (stepIndex i) ∧
        ∀ j : Fin (n + 1), j ≠ stepIndex i → F₁.subspace j = F₂.subspace j) := by rfl

theorem simpleAdj_iff {i : Fin (n - 1)} {F₁ F₂ : CompleteFlag K n V} :
    F₁.SimpleAdj i F₂ ↔
      F₁.subspace (stepIndex i) ≠ F₂.subspace (stepIndex i) ∧
        ∀ j : Fin (n + 1), j ≠ stepIndex i → F₁.subspace j = F₂.subspace j := by rfl

theorem SimpleAdj.symm {i : Fin (n - 1)} {F₁ F₂ : CompleteFlag K n V}
    (h : F₁.SimpleAdj i F₂) : F₂.SimpleAdj i F₁ := by
  exact ⟨h.1.symm, fun j hj ↦ (h.2 j hj).symm⟩

theorem simpleAdj_comm {i : Fin (n - 1)} {F₁ F₂ : CompleteFlag K n V} :
    F₁.SimpleAdj i F₂ ↔ F₂.SimpleAdj i F₁ := by
  exact ⟨SimpleAdj.symm, SimpleAdj.symm⟩

@[simp]
theorem not_simpleAdj_self (i : Fin (n - 1)) (F : CompleteFlag K n V) : ¬ F.SimpleAdj i F := by
  exact fun h ↦ h.1 rfl

theorem SimpleAdj.ne {i : Fin (n - 1)} {F₁ F₂ : CompleteFlag K n V}
    (h : F₁.SimpleAdj i F₂) : F₁ ≠ F₂ := by
  rintro rfl; exact h.1 rfl

/-- Simple-reflection adjacency is preserved under `K`-linear equivalences. -/
theorem mapEquiv_simpleAdj_iff (e : V ≃ₗ[K] W) (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) :
    (mapEquiv e F₁).SimpleAdj i (mapEquiv e F₂) ↔ F₁.SimpleAdj i F₂ := by
  have hinj : Function.Injective (Submodule.map e.toLinearMap) :=
    Submodule.map_injective_of_injective e.injective
  simp only [simpleAdj_iff, mapEquiv_subspace]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (congrArg _ h), fun j hj ↦ hinj (h2 j hj)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h1 (hinj h), fun j hj ↦ congrArg _ (h2 j hj)⟩⟩

/-- **Quadratic composition at a single simple reflection**: if `F₁ ~_{s_i} F₂ ~_{s_i} F₃`, then
either `F₁ = F₃` or `F₁ ~_{s_i} F₃` (`(B s_i B)(B s_i B) ⊆ B ⊔ B s_i B`). -/
theorem SimpleAdj.comp_same {i : Fin (n - 1)} {F₁ F₂ F₃ : CompleteFlag K n V}
    (h₁₂ : F₁.SimpleAdj i F₂) (h₂₃ : F₂.SimpleAdj i F₃) :
    F₁ = F₃ ∨ F₁.SimpleAdj i F₃ := by
  have heq : ∀ j : Fin (n + 1), j ≠ stepIndex i → F₁.subspace j = F₃.subspace j :=
    fun j hj ↦ (h₁₂.2 j hj).trans (h₂₃.2 j hj)
  by_cases hmid : F₁.subspace (stepIndex i) = F₃.subspace (stepIndex i)
  · left
    ext j x
    by_cases hj : j = stepIndex i
    · subst hj; rw [hmid]
    · rw [heq j hj]
  · exact Or.inr ⟨hmid, heq⟩

/-- Replaces the `k`-th intermediate subspace (`0 < k < n`) of a complete flag `F` by a new
subspace `U` of dimension `k` sandwiched between `F_{k-1}` and `F_{k+1}`. -/
private def replaceSubspace (F : CompleteFlag K n V) (i : Fin (n - 1)) (U : Submodule K V)
    (hlo : F.subspace ⟨i.val, by omega⟩ ≤ U) (hhi : U ≤ F.subspace ⟨i.val + 2, by omega⟩)
    (hdim : Module.finrank K U = i.val + 1) : CompleteFlag K n V where
  subspace j := if j = stepIndex i then U else F.subspace j
  subspace_zero := by
    have h0 : (0 : Fin (n + 1)) ≠ stepIndex i := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    simp [h0]
  subspace_last := by
    have hlast : Fin.last n ≠ stepIndex i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    simp [hlast]
  mono a b hab := by
    by_cases ha : a = stepIndex i <;> by_cases hb : b = stepIndex i
    · simp [ha, hb]
    · subst ha
      simp only [↓reduceIte, hb]
      have hlt : i.val + 2 ≤ b.val := by
        have hne : i.val + 1 ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
        have hle : i.val + 1 ≤ b.val := hab
        omega
      exact hhi.trans (F.mono (show (⟨i.val + 2, by omega⟩ : Fin (n + 1)) ≤ b from hlt))
    · subst hb
      simp only [ha, ↓reduceIte]
      have hlt : a.val ≤ i.val := by
        have hne : a.val ≠ i.val + 1 := fun h ↦ ha (Fin.ext h)
        have hle : a.val ≤ i.val + 1 := hab
        omega
      exact (F.mono (show a ≤ (⟨i.val, by omega⟩ : Fin (n + 1)) from hlt)).trans hlo
    · simp only [ha, hb, ↓reduceIte]
      exact F.mono hab
  finrank_subspace j := by
    by_cases hj : j = stepIndex i
    · subst hj
      rw [ite_eq_left rfl, val_stepIndex, hdim]
    · rw [ite_eq_right hj]
      exact F.finrank_subspace j

private theorem replaceSubspace_subspace (F : CompleteFlag K n V) (i : Fin (n - 1))
    (U : Submodule K V) (hlo : F.subspace ⟨i.val, by omega⟩ ≤ U)
    (hhi : U ≤ F.subspace ⟨i.val + 2, by omega⟩) (hdim : Module.finrank K U = i.val + 1)
    (j : Fin (n + 1)) :
    (replaceSubspace F i U hlo hhi hdim).subspace j =
      if j = stepIndex i then U else F.subspace j := by
  rfl

/-- **Distant braid commutation (`|i - j| ≥ 2`)**: if `F₀ ~_{s_i} F₁ ~_{s_j} F₂` with
`i + 2 ≤ j ∨ j + 2 ≤ i`, there exists an intermediate flag `F'₁` with
`F₀ ~_{s_j} F'₁ ~_{s_i} F₂`. -/
theorem simpleAdj_comm_of_dist_ge_two {i j : Fin (n - 1)}
    (hdist : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) {F₀ F₁ F₂ : CompleteFlag K n V}
    (h₀₁ : F₀.SimpleAdj i F₁) (h₁₂ : F₁.SimpleAdj j F₂) :
    ∃ F'₁ : CompleteFlag K n V, F₀.SimpleAdj j F'₁ ∧ F'₁.SimpleAdj i F₂ := by
  have hij_step : stepIndex i ≠ stepIndex j := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  have hlo_eq : F₀.subspace ⟨j.val, by omega⟩ = F₂.subspace ⟨j.val, by omega⟩ := by
    have h1 : (⟨j.val, by omega⟩ : Fin (n + 1)) ≠ stepIndex i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have h2 : (⟨j.val, by omega⟩ : Fin (n + 1)) ≠ stepIndex j := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    exact (h₀₁.2 _ h1).trans (h₁₂.2 _ h2)
  have hhi_eq : F₀.subspace ⟨j.val + 2, by omega⟩ = F₂.subspace ⟨j.val + 2, by omega⟩ := by
    have h1 : (⟨j.val + 2, by omega⟩ : Fin (n + 1)) ≠ stepIndex i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have h2 : (⟨j.val + 2, by omega⟩ : Fin (n + 1)) ≠ stepIndex j := fun h ↦ by
      have := congrArg Fin.val h; simp at this
    exact (h₀₁.2 _ h1).trans (h₁₂.2 _ h2)
  let Uj := F₂.subspace (stepIndex j)
  have hlo : F₀.subspace ⟨j.val, by omega⟩ ≤ Uj := by
    rw [hlo_eq]
    exact F₂.mono (Fin.le_def.mpr (by simp))
  have hhi : Uj ≤ F₀.subspace ⟨j.val + 2, by omega⟩ := by
    rw [hhi_eq]
    exact F₂.mono (Fin.le_def.mpr (by simp))
  let F'₁ := replaceSubspace F₀ j Uj hlo hhi (F₂.finrank_subspace (stepIndex j))
  refine ⟨F'₁, ⟨?_, fun m hm ↦ ?_⟩, ⟨?_, fun m hm ↦ ?_⟩⟩
  · simp only [F'₁, replaceSubspace, ↓reduceIte, h₀₁.2 (stepIndex j) hij_step.symm, Uj]
    exact h₁₂.1
  · simp only [F'₁, replaceSubspace, hm, ↓reduceIte]
  · simp only [F'₁, replaceSubspace, hij_step, ↓reduceIte, ← h₁₂.2 (stepIndex i) hij_step]
    exact h₀₁.1
  · by_cases hmj : m = stepIndex j
    · subst hmj; simp only [F'₁, replaceSubspace, ↓reduceIte, Uj]
    · simp only [F'₁, replaceSubspace, hmj, ↓reduceIte, h₀₁.2 m hm, h₁₂.2 m hmj]

/-- Two distinct subspaces of dimension `d + 1` both containing a `d`-dimensional subspace `U₀`
span a subspace of dimension `d + 2`. -/
private theorem finrank_sup_of_covBy_ne {U₀ L₁ L₂ : Submodule K V} [FiniteDimensional K V]
    {d : ℕ} (h₀ : Module.finrank K U₀ = d) (h₁ : Module.finrank K L₁ = d + 1)
    (h₂ : Module.finrank K L₂ = d + 1) (hle₁ : U₀ ≤ L₁) (hle₂ : U₀ ≤ L₂) (hne : L₁ ≠ L₂) :
    Module.finrank K ↥(L₁ ⊔ L₂) = d + 2 := by
  have hinf_le : L₁ ⊓ L₂ ≤ L₁ := inf_le_left
  have h₀_inf : U₀ ≤ L₁ ⊓ L₂ := le_inf hle₁ hle₂
  have hinf_ne : L₁ ⊓ L₂ ≠ L₁ := fun h ↦ by
    have hL₁₂ : L₁ ≤ L₂ := h ▸ inf_le_right
    exact hne (Submodule.eq_of_le_of_finrank_eq hL₁₂ (h₁.trans h₂.symm))
  have hdim_lt : Module.finrank K ↥(L₁ ⊓ L₂) < Module.finrank K L₁ :=
    lt_of_le_of_ne (Submodule.finrank_mono hinf_le) fun heq ↦
      hinf_ne (Submodule.eq_of_le_of_finrank_eq hinf_le heq)
  have hdim_ge : d ≤ Module.finrank K ↥(L₁ ⊓ L₂) := h₀ ▸ Submodule.finrank_mono h₀_inf
  have hdim_inf : Module.finrank K ↥(L₁ ⊓ L₂) = d := by omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L₁ L₂
  omega

/-- Dual Grassmannian step: two distinct subspaces of dimension `d + 2` inside a `(d + 3)`-space
`U₃` intersect in dimension `d + 1`. -/
private theorem finrank_inf_of_covBy_top_ne {U₃ P₁ P₂ : Submodule K V} [FiniteDimensional K V]
    {d : ℕ} (h₃ : Module.finrank K U₃ = d + 3) (h₁ : Module.finrank K P₁ = d + 2)
    (h₂ : Module.finrank K P₂ = d + 2) (hle₁ : P₁ ≤ U₃) (hle₂ : P₂ ≤ U₃) (hne : P₁ ≠ P₂) :
    Module.finrank K ↥(P₁ ⊓ P₂) = d + 1 ∧ P₁ ⊔ P₂ = U₃ := by
  have hsup_le : P₁ ⊔ P₂ ≤ U₃ := sup_le hle₁ hle₂
  have hsup_ne : P₁ ⊔ P₂ ≠ P₁ := fun h ↦ by
    have hP₂₁ : P₂ ≤ P₁ := le_sup_right.trans h.le
    exact hne (Submodule.eq_of_le_of_finrank_eq hP₂₁ (h₂.trans h₁.symm)).symm
  have hdim_gt : Module.finrank K P₁ < Module.finrank K ↥(P₁ ⊔ P₂) :=
    lt_of_le_of_ne (Submodule.finrank_mono le_sup_left) fun heq ↦
      hsup_ne (Submodule.eq_of_le_of_finrank_eq le_sup_left heq).symm
  have hdim_le : Module.finrank K ↥(P₁ ⊔ P₂) ≤ d + 3 := h₃ ▸ Submodule.finrank_mono hsup_le
  have hdim_sup : Module.finrank K ↥(P₁ ⊔ P₂) = d + 3 := by omega
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
  exact ⟨by omega, Submodule.eq_of_le_of_finrank_eq hsup_le (hdim_sup.trans h₃.symm)⟩

/-- **Adjacent braid hexagon (`j = i + 1`)**: if `F₀ ~_{s_i} F₁ ~_{s_{i+1}} F₂ ~_{s_i} F₃` with
`j = i + 1`, there exist `F'₁, F'₂` such that `F₀ ~_{s_{i+1}} F'₁ ~_{s_i} F'₂ ~_{s_{i+1}} F₃`. -/
theorem simpleAdj_braid_of_succ {i j : Fin (n - 1)} (hsucc : (i : ℕ) + 1 = j)
    {F₀ F₁ F₂ F₃ : CompleteFlag K n V}
    (h₀₁ : F₀.SimpleAdj i F₁) (h₁₂ : F₁.SimpleAdj j F₂) (h₂₃ : F₂.SimpleAdj i F₃) :
    ∃ F'₁ F'₂ : CompleteFlag K n V,
      F₀.SimpleAdj j F'₁ ∧ F'₁.SimpleAdj i F'₂ ∧ F'₂.SimpleAdj j F₃ := by
  have : FiniteDimensional K V := F₀.finiteDimensional_ambient
  have hij_step : stepIndex i ≠ stepIndex j := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  let k0 : Fin (n + 1) := ⟨i.val, by omega⟩
  let k1 : Fin (n + 1) := stepIndex i
  let k2 : Fin (n + 1) := stepIndex j
  let k3 : Fin (n + 1) := ⟨j.val + 2, by omega⟩
  have hk2_eq : k2 = ⟨i.val + 2, by omega⟩ := Fin.ext (by simp [k2]; omega)
  have hk0_i : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
  have hk0_j : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k2] at this; omega
  have hk3_i : k3 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k3, k1] at this; omega
  have hk3_j : k3 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k3, k2] at this
  let U₀ := F₀.subspace k0
  let U₃ := F₀.subspace k3
  let L₀ := F₀.subspace k1
  let L₁ := F₁.subspace k1
  let L₃ := F₃.subspace k1
  let P₀ := F₀.subspace k2
  let P₂ := F₂.subspace k2
  have hU₀_F₁ : F₁.subspace k0 = U₀ := (h₀₁.2 k0 hk0_i).symm
  have hU₀_F₂ : F₂.subspace k0 = U₀ := (h₁₂.2 k0 hk0_j).symm.trans hU₀_F₁
  have hU₀_F₃ : F₃.subspace k0 = U₀ := (h₂₃.2 k0 hk0_i).symm.trans hU₀_F₂
  have hU₃_F₂ : F₂.subspace k3 = U₃ := (h₁₂.2 k3 hk3_j).symm.trans (h₀₁.2 k3 hk3_i).symm
  have hP₀_F₁ : F₁.subspace k2 = P₀ := (h₀₁.2 k2 hij_step.symm).symm
  have hP₂_F₃ : F₃.subspace k2 = P₂ := (h₂₃.2 k2 hij_step.symm).symm
  have hL₁_F₂ : F₂.subspace k1 = L₁ := (h₁₂.2 k1 hij_step).symm
  have hP₀_ne_P₂ : P₀ ≠ P₂ := hP₀_F₁ ▸ h₁₂.1
  have hL₁_ne_L₃ : L₁ ≠ L₃ := hL₁_F₂ ▸ h₂₃.1
  have hU₀_le_L₀ : U₀ ≤ L₀ := F₀.mono (Fin.le_def.mpr (by simp [k0, k1]))
  have hU₀_le_L₁ : U₀ ≤ L₁ := hU₀_F₁ ▸ F₁.mono (Fin.le_def.mpr (by simp [k0, k1]))
  have hU₀_le_L₃ : U₀ ≤ L₃ := hU₀_F₃ ▸ F₃.mono (Fin.le_def.mpr (by simp [k0, k1]))
  have hL₀_le_P₀ : L₀ ≤ P₀ := F₀.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₁_le_P₀ : L₁ ≤ P₀ := hP₀_F₁ ▸ F₁.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₁_le_P₂ : L₁ ≤ P₂ := hL₁_F₂ ▸ F₂.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₃_le_P₂ : L₃ ≤ P₂ := hP₂_F₃ ▸ F₃.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hP₀_le_U₃ : P₀ ≤ U₃ := F₀.mono (Fin.le_def.mpr (by simp [k2, k3]))
  have hP₂_le_U₃ : P₂ ≤ U₃ := hU₃_F₂ ▸ F₂.mono (Fin.le_def.mpr (by simp [k2, k3]))
  have hsup_13_eq_P₂ : L₁ ⊔ L₃ = P₂ := by
    have hdim := finrank_sup_of_covBy_ne (F₀.finrank_subspace k0) (F₁.finrank_subspace k1)
      (F₃.finrank_subspace k1) hU₀_le_L₁ hU₀_le_L₃ hL₁_ne_L₃
    exact Submodule.eq_of_le_of_finrank_eq (sup_le hL₁_le_P₂ hL₃_le_P₂)
      (hdim.trans (by simp [P₂, k2]; omega))
  have hL₃_not_le_P₀ : ¬ (L₃ ≤ P₀) := fun h ↦ by
    have hP₂_le_P₀ : P₂ ≤ P₀ := hsup_13_eq_P₂ ▸ sup_le hL₁_le_P₀ h
    exact hP₀_ne_P₂ (Submodule.eq_of_le_of_finrank_eq hP₂_le_P₀
      ((F₂.finrank_subspace k2).trans (F₀.finrank_subspace k2).symm)).symm
  have hL₀_ne_L₃ : L₀ ≠ L₃ := fun h ↦ hL₃_not_le_P₀ (h ▸ hL₀_le_P₀)
  let P' := L₀ ⊔ L₃
  have hdim_P' : Module.finrank K P' = j.val + 1 :=
    (finrank_sup_of_covBy_ne (F₀.finrank_subspace k0) (F₀.finrank_subspace k1)
      (F₃.finrank_subspace k1) hU₀_le_L₀ hU₀_le_L₃ hL₀_ne_L₃).trans (by simp [k0]; omega)
  have hP'_ne_P₀ : P' ≠ P₀ := fun h ↦ hL₃_not_le_P₀ (le_sup_right.trans h.le)
  have hP'_ne_P₂ : P' ≠ P₂ := fun h ↦ by
    have hL₀_le_P₂ : L₀ ≤ P₂ := le_sup_left.trans h.le
    have hsup_01_eq_P₀ : L₀ ⊔ L₁ = P₀ := by
      have hd := finrank_sup_of_covBy_ne (F₀.finrank_subspace k0) (F₀.finrank_subspace k1)
        (F₁.finrank_subspace k1) hU₀_le_L₀ hU₀_le_L₁ h₀₁.1
      exact Submodule.eq_of_le_of_finrank_eq (sup_le hL₀_le_P₀ hL₁_le_P₀)
        (hd.trans (by simp [P₀, k2]; omega))
    have hP₀_le_P₂ : P₀ ≤ P₂ := hsup_01_eq_P₀ ▸ sup_le hL₀_le_P₂ hL₁_le_P₂
    exact hP₀_ne_P₂ (Submodule.eq_of_le_of_finrank_eq hP₀_le_P₂
      ((F₀.finrank_subspace k2).trans (F₂.finrank_subspace k2).symm))
  have hlo_F'₁ : F₀.subspace ⟨j.val, by omega⟩ ≤ P' := by
    have hk1_eq : (⟨j.val, by omega⟩ : Fin (n + 1)) = k1 := Fin.ext (by simp [k1]; omega)
    rw [hk1_eq]; exact le_sup_left
  have hhi_F'₁ : P' ≤ F₀.subspace ⟨j.val + 2, by omega⟩ :=
    sup_le (hL₀_le_P₀.trans hP₀_le_U₃) (hL₃_le_P₂.trans hP₂_le_U₃)
  let F'₁ := replaceSubspace F₀ j P' hlo_F'₁ hhi_F'₁ hdim_P'
  have hlo_F'₂ : F'₁.subspace ⟨i.val, by omega⟩ ≤ L₃ := by
    have h_eq : F'₁.subspace k0 = U₀ := by
      dsimp only [F'₁]; rw [replaceSubspace_subspace, ite_eq_right hk0_j]
    exact h_eq.le.trans hU₀_le_L₃
  have hhi_F'₂ : L₃ ≤ F'₁.subspace ⟨i.val + 2, by omega⟩ := by
    rw [← hk2_eq]
    have h_eq : F'₁.subspace k2 = P' := by
      dsimp only [F'₁]; rw [replaceSubspace_subspace, ite_eq_left rfl]
    exact le_sup_right.trans h_eq.ge
  let F'₂ := replaceSubspace F'₁ i L₃ hlo_F'₂ hhi_F'₂ (F₃.finrank_subspace k1)
  refine ⟨F'₁, F'₂, ⟨?_, fun m hm ↦ ?_⟩, ⟨?_, fun m hm ↦ ?_⟩, ⟨?_, fun m hm ↦ ?_⟩⟩
  · simp only [F'₁, replaceSubspace, ↓reduceIte]; exact hP'_ne_P₀.symm
  · simp only [F'₁, replaceSubspace, hm, ↓reduceIte]
  · simp only [F'₂, F'₁, replaceSubspace, hij_step, ↓reduceIte]; exact hL₀_ne_L₃
  · simp only [F'₂, replaceSubspace, hm, ↓reduceIte]
  · simp only [F'₂, F'₁, replaceSubspace, hij_step.symm, ↓reduceIte]
    change P' ≠ F₃.subspace k2; rw [hP₂_F₃]; exact hP'_ne_P₂
  · by_cases hmi : m = stepIndex i
    · subst hmi; simp only [F'₂, replaceSubspace, L₃, k1, ite_true]
    · simp only [F'₂, F'₁, replaceSubspace, hmi, hm, ↓reduceIte,
        h₀₁.2 m hmi, h₁₂.2 m hm, h₂₃.2 m hmi]

/-- Dual adjacent braid hexagon (`j + 1 = i`): if `F₀ ~_{s_i} F₁ ~_{s_j} F₂ ~_{s_i} F₃` with
`j + 1 = i`, there exist `F'₁, F'₂` such that `F₀ ~_{s_j} F'₁ ~_{s_i} F'₂ ~_{s_j} F₃`. -/
private theorem simpleAdj_braid_of_pred {i j : Fin (n - 1)} (hpred : (j : ℕ) + 1 = i)
    {F₀ F₁ F₂ F₃ : CompleteFlag K n V}
    (h₀₁ : F₀.SimpleAdj i F₁) (h₁₂ : F₁.SimpleAdj j F₂) (h₂₃ : F₂.SimpleAdj i F₃) :
    ∃ F'₁ F'₂ : CompleteFlag K n V,
      F₀.SimpleAdj j F'₁ ∧ F'₁.SimpleAdj i F'₂ ∧ F'₂.SimpleAdj j F₃ := by
  have : FiniteDimensional K V := F₀.finiteDimensional_ambient
  have hij_step : stepIndex j ≠ stepIndex i := fun h ↦ by
    have := congrArg Fin.val h; simp at this; omega
  let k0 : Fin (n + 1) := ⟨j.val, by omega⟩
  let k1 : Fin (n + 1) := stepIndex j
  let k2 : Fin (n + 1) := stepIndex i
  let k3 : Fin (n + 1) := ⟨i.val + 2, by omega⟩
  have hk2_eq : k2 = ⟨j.val + 2, by omega⟩ := Fin.ext (by simp [k2]; omega)
  have hk0_j : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
  have hk0_i : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k2] at this; omega
  have hk3_j : k3 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k3, k1] at this; omega
  have hk3_i : k3 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k3, k2] at this
  let U₀ := F₀.subspace k0
  let U₃ := F₀.subspace k3
  let L₀ := F₀.subspace k1
  let L₂ := F₂.subspace k1
  let P₀ := F₀.subspace k2
  let P₁ := F₁.subspace k2
  let P₃ := F₃.subspace k2
  have hU₀_F₂ : F₂.subspace k0 = U₀ := (h₁₂.2 k0 hk0_j).symm.trans (h₀₁.2 k0 hk0_i).symm
  have hU₃_F₁ : F₁.subspace k3 = U₃ := (h₀₁.2 k3 hk3_i).symm
  have hU₃_F₃ : F₃.subspace k3 = U₃ :=
    (h₂₃.2 k3 hk3_i).symm.trans ((h₁₂.2 k3 hk3_j).symm.trans hU₃_F₁)
  have hL₀_F₁ : F₁.subspace k1 = L₀ := (h₀₁.2 k1 hij_step).symm
  have hL₂_F₃ : F₃.subspace k1 = L₂ := (h₂₃.2 k1 hij_step).symm
  have hP₁_F₂ : F₂.subspace k2 = P₁ := (h₁₂.2 k2 hij_step.symm).symm
  have hL₀_ne_L₂ : L₀ ≠ L₂ := hL₀_F₁ ▸ h₁₂.1
  have hP₁_ne_P₃ : P₁ ≠ P₃ := hP₁_F₂ ▸ h₂₃.1
  have hU₀_le_L₀ : U₀ ≤ L₀ := F₀.mono (Fin.le_def.mpr (by simp [k0, k1]))
  have hU₀_le_L₂ : U₀ ≤ L₂ := hU₀_F₂ ▸ F₂.mono (Fin.le_def.mpr (by simp [k0, k1]))
  have hL₀_le_P₀ : L₀ ≤ P₀ := F₀.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₀_le_P₁ : L₀ ≤ P₁ := hL₀_F₁ ▸ F₁.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₂_le_P₁ : L₂ ≤ P₁ := hP₁_F₂ ▸ F₂.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hL₂_le_P₃ : L₂ ≤ P₃ := hL₂_F₃ ▸ F₃.mono (Fin.le_def.mpr (by simp [k1, k2]; omega))
  have hP₀_le_U₃ : P₀ ≤ U₃ := F₀.mono (Fin.le_def.mpr (by simp [k2, k3]))
  have hP₁_le_U₃ : P₁ ≤ U₃ := hU₃_F₁ ▸ F₁.mono (Fin.le_def.mpr (by simp [k2, k3]))
  have hP₃_le_U₃ : P₃ ≤ U₃ := hU₃_F₃ ▸ F₃.mono (Fin.le_def.mpr (by simp [k2, k3]))
  have hdim_U₃ : Module.finrank K U₃ = j.val + 3 := by
    dsimp only [U₃, k3]; rw [F₀.finrank_subspace]; dsimp; omega
  have hdim_P₀ : Module.finrank K P₀ = j.val + 2 := by
    dsimp only [P₀, k2]; rw [F₀.finrank_subspace, val_stepIndex]; omega
  have hdim_P₁ : Module.finrank K P₁ = j.val + 2 := by
    dsimp only [P₁, k2]; rw [F₁.finrank_subspace, val_stepIndex]; omega
  have hdim_P₃ : Module.finrank K P₃ = j.val + 2 := by
    dsimp only [P₃, k2]; rw [F₃.finrank_subspace, val_stepIndex]; omega
  have hP₀_not_ge_L₂ : ¬ (L₂ ≤ P₀) := fun h ↦ by
    obtain ⟨hdim01, _⟩ := finrank_inf_of_covBy_top_ne hdim_U₃ hdim_P₀ hdim_P₁
      hP₀_le_U₃ hP₁_le_U₃ h₀₁.1
    have hinf_01 : P₀ ⊓ P₁ = L₀ := (Submodule.eq_of_le_of_finrank_eq
      (le_inf hL₀_le_P₀ hL₀_le_P₁) ((F₀.finrank_subspace k1).trans hdim01.symm)).symm
    have hL₂_le_L₀ : L₂ ≤ L₀ := hinf_01 ▸ le_inf h hL₂_le_P₁
    exact hL₀_ne_L₂ (Submodule.eq_of_le_of_finrank_eq hL₂_le_L₀
      ((F₂.finrank_subspace k1).trans (F₀.finrank_subspace k1).symm)).symm
  have hP₀_ne_P₃ : P₀ ≠ P₃ := fun h ↦ hP₀_not_ge_L₂ (h ▸ hL₂_le_P₃)
  let L' := P₀ ⊓ P₃
  have hdim_L' : Module.finrank K L' = j.val + 1 :=
    (finrank_inf_of_covBy_top_ne hdim_U₃ hdim_P₀ hdim_P₃ hP₀_le_U₃ hP₃_le_U₃ hP₀_ne_P₃).1
  have hL'_ne_L₂ : L' ≠ L₂ := fun h ↦ hP₀_not_ge_L₂ (h ▸ inf_le_left)
  have hL'_ne_L₀ : L' ≠ L₀ := fun h ↦ by
    have hL₀_le_P₃ : L₀ ≤ P₃ := h ▸ inf_le_right
    have hsup_02_eq_P₁ : L₀ ⊔ L₂ = P₁ := by
      have hd := finrank_sup_of_covBy_ne (F₀.finrank_subspace k0) (F₀.finrank_subspace k1)
        (F₂.finrank_subspace k1) hU₀_le_L₀ hU₀_le_L₂ hL₀_ne_L₂
      exact Submodule.eq_of_le_of_finrank_eq (sup_le hL₀_le_P₁ hL₂_le_P₁)
        (hd.trans (by dsimp only [k0]; rw [hdim_P₁]))
    have hP₁_le_P₃ : P₁ ≤ P₃ := hsup_02_eq_P₁ ▸ sup_le hL₀_le_P₃ hL₂_le_P₃
    exact hP₁_ne_P₃ (Submodule.eq_of_le_of_finrank_eq hP₁_le_P₃ (hdim_P₁.trans hdim_P₃.symm))
  have hlo_F'₁ : F₀.subspace ⟨j.val, by omega⟩ ≤ L' :=
    le_inf (hU₀_le_L₀.trans hL₀_le_P₀) (hU₀_le_L₂.trans hL₂_le_P₃)
  have hhi_F'₁ : L' ≤ F₀.subspace ⟨j.val + 2, by omega⟩ := by
    rw [← hk2_eq]; exact inf_le_left
  let F'₁ := replaceSubspace F₀ j L' hlo_F'₁ hhi_F'₁ hdim_L'
  have hlo_F'₂ : F'₁.subspace ⟨i.val, by omega⟩ ≤ P₃ := by
    have hk1_eq : (⟨i.val, by omega⟩ : Fin (n + 1)) = k1 := Fin.ext (by simp [k1]; omega)
    dsimp only [F'₁]; rw [hk1_eq, replaceSubspace_subspace, ite_eq_left rfl]
    exact inf_le_right
  have hhi_F'₂ : P₃ ≤ F'₁.subspace ⟨i.val + 2, by omega⟩ := by
    change P₃ ≤ F'₁.subspace k3
    dsimp only [F'₁]; rw [replaceSubspace_subspace, ite_eq_right hk3_j]
    exact hP₃_le_U₃
  let F'₂ := replaceSubspace F'₁ i P₃ hlo_F'₂ hhi_F'₂ (F₃.finrank_subspace k2)
  refine ⟨F'₁, F'₂, ⟨?_, fun m hm ↦ ?_⟩, ⟨?_, fun m hm ↦ ?_⟩, ⟨?_, fun m hm ↦ ?_⟩⟩
  · simp only [F'₁, replaceSubspace, ↓reduceIte]; exact hL'_ne_L₀.symm
  · simp only [F'₁, replaceSubspace, hm, ↓reduceIte]
  · simp only [F'₂, F'₁, replaceSubspace, hij_step.symm, ↓reduceIte]; exact hP₀_ne_P₃
  · simp only [F'₂, replaceSubspace, hm, ↓reduceIte]
  · simp only [F'₂, F'₁, replaceSubspace, hij_step, ↓reduceIte]
    change L' ≠ F₃.subspace k1; rw [hL₂_F₃]; exact hL'_ne_L₂
  · by_cases hmi : m = stepIndex i
    · subst hmi; simp only [F'₂, replaceSubspace, P₃, k2, ite_true]
    · simp only [F'₂, F'₁, replaceSubspace, hmi, hm, ↓reduceIte,
        h₀₁.2 m hmi, h₁₂.2 m hm, h₂₃.2 m hmi]

/-- Symmetric adjacent braid hexagon covering both `i + 1 = j` and `j + 1 = i`. -/
theorem simpleAdj_braid {i j : Fin (n - 1)} (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i)
    {F₀ F₁ F₂ F₃ : CompleteFlag K n V}
    (h₀₁ : F₀.SimpleAdj i F₁) (h₁₂ : F₁.SimpleAdj j F₂) (h₂₃ : F₂.SimpleAdj i F₃) :
    ∃ F'₁ F'₂ : CompleteFlag K n V,
      F₀.SimpleAdj j F'₁ ∧ F'₁.SimpleAdj i F'₂ ∧ F'₂.SimpleAdj j F₃ := by
  rcases hadj with h | h
  · exact simpleAdj_braid_of_succ h h₀₁ h₁₂ h₂₃
  · exact simpleAdj_braid_of_pred h h₀₁ h₁₂ h₂₃

/-! ### 2. Word Galleries, Matsumoto Independence, and Demazure Bounds -/

/-- A **word gallery** of complete flags along a Coxeter word `ω : List (Fin (n - 1))`. -/
def WordGallery : List (Fin (n - 1)) → CompleteFlag K n V → CompleteFlag K n V → Prop
  | [], F₁, F₂ => F₁ = F₂
  | i :: ω, F₁, F₃ => ∃ F₂, F₁.SimpleAdj i F₂ ∧ WordGallery ω F₂ F₃

@[simp]
theorem wordGallery_nil (F₁ F₂ : CompleteFlag K n V) :
    WordGallery [] F₁ F₂ ↔ F₁ = F₂ := by
  rfl

@[simp]
theorem wordGallery_cons (i : Fin (n - 1)) (ω : List (Fin (n - 1)))
    (F₁ F₃ : CompleteFlag K n V) :
    WordGallery (i :: ω) F₁ F₃ ↔ ∃ F₂, F₁.SimpleAdj i F₂ ∧ WordGallery ω F₂ F₃ := by
  rfl

theorem wordGallery_singleton (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) :
    WordGallery [i] F₁ F₂ ↔ F₁.SimpleAdj i F₂ := by
  simp

theorem wordGallery_append (ω₁ ω₂ : List (Fin (n - 1))) (F₁ F₃ : CompleteFlag K n V) :
    WordGallery (ω₁ ++ ω₂) F₁ F₃ ↔
      ∃ F₂, WordGallery ω₁ F₁ F₂ ∧ WordGallery ω₂ F₂ F₃ := by
  induction ω₁ generalizing F₁ with
  | nil => simp
  | cons i ω₁ ih =>
    simp only [List.cons_append, wordGallery_cons, ih]
    exact ⟨fun ⟨G, h1, H, h2, h3⟩ ↦ ⟨H, ⟨G, h1, h2⟩, h3⟩,
      fun ⟨H, ⟨G, h1, h2⟩, h3⟩ ↦ ⟨G, h1, H, h2, h3⟩⟩

theorem wordGallery_reverse (ω : List (Fin (n - 1))) (F₁ F₂ : CompleteFlag K n V) :
    WordGallery ω.reverse F₁ F₂ ↔ WordGallery ω F₂ F₁ := by
  induction ω generalizing F₁ F₂ with
  | nil => simp [eq_comm]
  | cons i ω ih =>
    simp only [List.reverse_cons, wordGallery_append, wordGallery_cons, wordGallery_nil,
      exists_eq_right]
    constructor
    · rintro ⟨G, hG, hGF⟩
      exact ⟨G, hGF.symm, (ih F₁ G).mp hG⟩
    · rintro ⟨G, hFG, hG⟩
      exact ⟨G, (ih F₁ G).mpr hG, hFG.symm⟩

/-- A **relaxed (0-Hecke) gallery** along `ω`, allowing each step `i` either to stay at the same
flag (`F₁ = F₂`) or to move by `F₁.SimpleAdj i F₂`. -/
def RelaxedGallery : List (Fin (n - 1)) → CompleteFlag K n V → CompleteFlag K n V → Prop
  | [], F₁, F₂ => F₁ = F₂
  | i :: ω, F₁, F₃ => ∃ F₂, (F₁ = F₂ ∨ F₁.SimpleAdj i F₂) ∧ RelaxedGallery ω F₂ F₃

@[simp]
theorem relaxedGallery_nil (F₁ F₂ : CompleteFlag K n V) :
    RelaxedGallery [] F₁ F₂ ↔ F₁ = F₂ := by
  rfl

@[simp]
theorem relaxedGallery_cons (i : Fin (n - 1)) (ω : List (Fin (n - 1)))
    (F₁ F₃ : CompleteFlag K n V) :
    RelaxedGallery (i :: ω) F₁ F₃ ↔
      ∃ F₂, (F₁ = F₂ ∨ F₁.SimpleAdj i F₂) ∧ RelaxedGallery ω F₂ F₃ := by
  rfl

theorem WordGallery.relaxedGallery {ω : List (Fin (n - 1))} {F₁ F₂ : CompleteFlag K n V}
    (h : WordGallery ω F₁ F₂) : RelaxedGallery ω F₁ F₂ := by
  induction ω generalizing F₁ with
  | nil => exact h
  | cons i ω ih =>
    rcases h with ⟨G, h1, h2⟩
    exact ⟨G, Or.inr h1, ih h2⟩

theorem relaxedGallery_append (ω₁ ω₂ : List (Fin (n - 1))) (F₁ F₃ : CompleteFlag K n V) :
    RelaxedGallery (ω₁ ++ ω₂) F₁ F₃ ↔
      ∃ F₂, RelaxedGallery ω₁ F₁ F₂ ∧ RelaxedGallery ω₂ F₂ F₃ := by
  induction ω₁ generalizing F₁ with
  | nil => simp
  | cons i ω₁ ih =>
    simp only [List.cons_append, relaxedGallery_cons, ih]
    exact ⟨fun ⟨G, h1, H, h2, h3⟩ ↦ ⟨H, ⟨G, h1, h2⟩, h3⟩,
      fun ⟨H, ⟨G, h1, h2⟩, h3⟩ ↦ ⟨G, h1, H, h2, h3⟩⟩

/-- Every `RelaxedGallery ω F₁ F₂` extracts a sublist `σ ⊆ ω` realizing a strict `WordGallery`. -/
theorem RelaxedGallery.exists_sublist_wordGallery {ω : List (Fin (n - 1))}
    {F₁ F₂ : CompleteFlag K n V} (h : RelaxedGallery ω F₁ F₂) :
    ∃ σ : List (Fin (n - 1)), σ.Sublist ω ∧ WordGallery σ F₁ F₂ := by
  induction ω generalizing F₁ with
  | nil => exact ⟨[], List.Sublist.slnil, h⟩
  | cons i ω ih =>
    rcases h with ⟨G, rfl | hstep, hrest⟩
    · obtain ⟨σ, hsub, hgal⟩ := ih hrest
      exact ⟨σ, List.Sublist.cons _ hsub, hgal⟩
    · obtain ⟨σ, hsub, hgal⟩ := ih hrest
      exact ⟨i :: σ, List.Sublist.cons_cons _ hsub, ⟨G, hstep, hgal⟩⟩

theorem RelaxedGallery.of_sublist_wordGallery {σ ω : List (Fin (n - 1))}
    {F₁ F₂ : CompleteFlag K n V} (hsub : σ.Sublist ω) (hgal : WordGallery σ F₁ F₂) :
    RelaxedGallery ω F₁ F₂ := by
  induction hsub generalizing F₁ with
  | slnil => exact hgal
  | cons a _ ih => exact ⟨F₁, Or.inl rfl, ih hgal⟩
  | cons_cons a _ ih =>
    rcases hgal with ⟨G, h1, h2⟩
    exact ⟨G, Or.inr h1, ih h2⟩

/-- Binary endorelations on `CompleteFlag K n V` packaged as a monoid under relational composition,
used privately to invoke `TauCeti.matsumoto` and
`CoxeterSystem.prod_map_eq_of_wordProd_eq_demazureProd`. -/
@[ext]
private structure FlagRel where
  rel : CompleteFlag K n V → CompleteFlag K n V → Prop

private instance instMonoidFlagRel : Monoid (@FlagRel K _ n V _ _) where
  mul R₁ R₂ := ⟨fun F₁ F₃ ↦ ∃ F₂, R₁.rel F₁ F₂ ∧ R₂.rel F₂ F₃⟩
  one := ⟨Eq⟩
  mul_assoc R₁ R₂ R₃ := by
    ext F₁ F₄
    exact ⟨fun ⟨F₃, ⟨F₂, h1, h2⟩, h3⟩ ↦ ⟨F₂, h1, F₃, h2, h3⟩,
      fun ⟨F₂, h1, F₃, h2, h3⟩ ↦ ⟨F₃, ⟨F₂, h1, h2⟩, h3⟩⟩
  one_mul R := by ext F₁ F₂; change (∃ F, F₁ = F ∧ R.rel F F₂) ↔ R.rel F₁ F₂; simp
  mul_one R := by ext F₁ F₂; change (∃ F, R.rel F₁ F ∧ F = F₂) ↔ R.rel F₁ F₂; simp

private def strictStepRel (i : Fin (n - 1)) : @FlagRel K _ n V _ _ :=
  ⟨SimpleAdj i⟩

private def relaxedStepRel (i : Fin (n - 1)) : @FlagRel K _ n V _ _ :=
  ⟨fun F₁ F₂ ↦ F₁ = F₂ ∨ F₁.SimpleAdj i F₂⟩

private theorem prod_map_strictStepRel_rel (ω : List (Fin (n - 1)))
    (F₁ F₂ : CompleteFlag K n V) :
    ((ω.map (strictStepRel (K := K) (n := n) (V := V))).prod).rel F₁ F₂ ↔
      WordGallery ω F₁ F₂ := by
  induction ω generalizing F₁ with
  | nil => rfl
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, wordGallery_cons]
    exact exists_congr fun G ↦ and_congr_right fun _ ↦ ih G

private theorem prod_map_relaxedStepRel_rel (ω : List (Fin (n - 1)))
    (F₁ F₂ : CompleteFlag K n V) :
    ((ω.map (relaxedStepRel (K := K) (n := n) (V := V))).prod).rel F₁ F₂ ↔
      RelaxedGallery ω F₁ F₂ := by
  induction ω generalizing F₁ with
  | nil => rfl
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, relaxedGallery_cons]
    exact exists_congr fun G ↦ and_congr_right fun _ ↦ ih G

private theorem strictStepRel_braid (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map
      (strictStepRel (K := K) (n := n) (V := V))).prod =
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map
      (strictStepRel (K := K) (n := n) (V := V))).prod := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  ext F₀ F_end
  rw [prod_map_strictStepRel_rel, prod_map_strictStepRel_rel]
  have hv : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · have hMij : CoxeterMatrix.A (n - 1) i j = 3 := coxeterMatrixA_eq_three hadj
    have hMji : CoxeterMatrix.A (n - 1) j i = 3 := coxeterMatrixA_eq_three hadj.symm
    have hbw₁ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j = [j, i, j] := by
      rw [CoxeterSystem.braidWord, hMij]; rfl
    have hbw₂ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i = [i, j, i] := by
      rw [CoxeterSystem.braidWord, hMji]; rfl
    rw [hbw₁, hbw₂]
    simp only [wordGallery_cons, wordGallery_nil, exists_eq_right]
    constructor
    · rintro ⟨F₁, h01, F₂, h12, h23⟩
      obtain ⟨G₁, G₂, hG1, hG2, hG3⟩ := simpleAdj_braid hadj.symm h01 h12 h23
      exact ⟨G₁, hG1, G₂, hG2, hG3⟩
    · rintro ⟨F₁, h01, F₂, h12, h23⟩
      obtain ⟨G₁, G₂, hG1, hG2, hG3⟩ := simpleAdj_braid hadj h01 h12 h23
      exact ⟨G₁, hG1, G₂, hG2, hG3⟩
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    have hMij : CoxeterMatrix.A (n - 1) i j = 2 := coxeterMatrixA_eq_two h2
    have hMji : CoxeterMatrix.A (n - 1) j i = 2 := coxeterMatrixA_eq_two h2.symm
    have hbw₁ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j = [i, j] := by
      rw [CoxeterSystem.braidWord, hMij]; rfl
    have hbw₂ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i = [j, i] := by
      rw [CoxeterSystem.braidWord, hMji]; rfl
    rw [hbw₁, hbw₂]
    simp only [wordGallery_cons, wordGallery_nil, exists_eq_right]
    exact ⟨fun ⟨F₁, h01, h12⟩ ↦ simpleAdj_comm_of_dist_ge_two h2 h01 h12,
      fun ⟨F₁, h01, h12⟩ ↦ simpleAdj_comm_of_dist_ge_two h2.symm h01 h12⟩

private theorem relaxedStepRel_idem (i : Fin (n - 1)) :
    relaxedStepRel (K := K) (n := n) (V := V) i *
      relaxedStepRel (K := K) (n := n) (V := V) i =
    relaxedStepRel (K := K) (n := n) (V := V) i := by
  ext F₁ F₃
  constructor
  · rintro ⟨F₂, rfl | h12, rfl | h23⟩
    · exact Or.inl rfl
    · exact Or.inr h23
    · exact Or.inr h12
    · exact h12.comp_same h23
  · intro h
    exact ⟨F₁, Or.inl rfl, h⟩

private theorem relaxedStepRel_braid_dir {i j : Fin (n - 1)} (hij : i ≠ j)
    {F₀ F_end : CompleteFlag K n V}
    (h : RelaxedGallery (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j) F₀ F_end) :
    RelaxedGallery (CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i) F₀ F_end := by
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · have hMij : CoxeterMatrix.A (n - 1) i j = 3 := coxeterMatrixA_eq_three hadj
    have hMji : CoxeterMatrix.A (n - 1) j i = 3 := coxeterMatrixA_eq_three hadj.symm
    have hbw₁ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j = [j, i, j] := by
      rw [CoxeterSystem.braidWord, hMij]; rfl
    have hbw₂ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i = [i, j, i] := by
      rw [CoxeterSystem.braidWord, hMji]; rfl
    rw [hbw₁] at h
    rw [hbw₂]
    obtain ⟨σ, hsub, hgal⟩ := h.exists_sublist_wordGallery
    have hsub_ij : ([i, j] : List (Fin (n - 1))).Sublist [i, j, i] :=
      List.Sublist.cons_cons i (List.Sublist.cons_cons j (List.nil_sublist [i]))
    have hsub_ji : ([j, i] : List (Fin (n - 1))).Sublist [i, j, i] :=
      List.Sublist.cons i (List.Sublist.refl [j, i])
    have hsub_j : ([j] : List (Fin (n - 1))).Sublist [i, j, i] :=
      List.Sublist.cons i (List.Sublist.cons_cons j (List.nil_sublist [i]))
    rcases List.sublist_cons_iff.mp hsub with hsub0 | ⟨σ₁, rfl, hsub1⟩
    · exact RelaxedGallery.of_sublist_wordGallery (hsub0.trans hsub_ij) hgal
    · rcases List.sublist_cons_iff.mp hsub1 with hsub1' | ⟨σ₂, rfl, hsub2⟩
      · rcases List.sublist_singleton.mp hsub1' with rfl | rfl
        · exact RelaxedGallery.of_sublist_wordGallery hsub_j hgal
        · rcases hgal with ⟨F₁, h01, F₂, h12, h2end⟩
          rcases h2end with rfl
          rcases h01.comp_same h12 with rfl | h02
          · exact RelaxedGallery.of_sublist_wordGallery (List.nil_sublist _) rfl
          · exact RelaxedGallery.of_sublist_wordGallery hsub_j
              ((wordGallery_singleton j F₀ F₂).mpr h02)
      · rcases List.sublist_singleton.mp hsub2 with rfl | rfl
        · exact RelaxedGallery.of_sublist_wordGallery hsub_ji hgal
        · rcases hgal with ⟨F₁, h01, F₂, h12, G, h23, hGend⟩
          rcases hGend with rfl
          obtain ⟨G₁, G₂, hG1, hG2, hG3⟩ := simpleAdj_braid hadj.symm h01 h12 h23
          exact WordGallery.relaxedGallery ⟨G₁, hG1, G₂, hG2, G, hG3, rfl⟩
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    have hMij : CoxeterMatrix.A (n - 1) i j = 2 := coxeterMatrixA_eq_two h2
    have hMji : CoxeterMatrix.A (n - 1) j i = 2 := coxeterMatrixA_eq_two h2.symm
    have hbw₁ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j = [i, j] := by
      rw [CoxeterSystem.braidWord, hMij]; rfl
    have hbw₂ : CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i = [j, i] := by
      rw [CoxeterSystem.braidWord, hMji]; rfl
    rw [hbw₁] at h
    rw [hbw₂]
    obtain ⟨σ, hsub, hgal⟩ := h.exists_sublist_wordGallery
    have hsub_j : ([j] : List (Fin (n - 1))).Sublist [j, i] :=
      List.Sublist.cons_cons j (List.nil_sublist [i])
    have hsub_i : ([i] : List (Fin (n - 1))).Sublist [j, i] :=
      List.Sublist.cons j (List.Sublist.refl [i])
    rcases List.sublist_cons_iff.mp hsub with hsub0 | ⟨σ₁, rfl, hsub1⟩
    · exact RelaxedGallery.of_sublist_wordGallery (hsub0.trans hsub_j) hgal
    · rcases List.sublist_singleton.mp hsub1 with rfl | rfl
      · exact RelaxedGallery.of_sublist_wordGallery hsub_i hgal
      · rcases hgal with ⟨F₁, h01, G, h12, hGend⟩
        rcases hGend with rfl
        obtain ⟨F'₁, h01', h12'⟩ := simpleAdj_comm_of_dist_ge_two h2 h01 h12
        exact WordGallery.relaxedGallery ⟨F'₁, h01', G, h12', rfl⟩

private theorem relaxedStepRel_braid (i j : Fin (n - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) i j).map
      (relaxedStepRel (K := K) (n := n) (V := V))).prod =
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (n - 1)) j i).map
      (relaxedStepRel (K := K) (n := n) (V := V))).prod := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  ext F₀ F_end
  rw [prod_map_relaxedStepRel_rel, prod_map_relaxedStepRel_rel]
  exact ⟨relaxedStepRel_braid_dir hij, relaxedStepRel_braid_dir hij.symm⟩

/-- **Matsumoto word-independence of flag galleries**: any two reduced words `ω, ω'` of the same
permutation `w ∈ S_n` define identical gallery relations on `CompleteFlag K n V`. -/
theorem wordGallery_eq_of_isReduced_wordProd_eq {ω ω' : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) (hω' : (permCoxeterSystem n).IsReduced ω')
    (hprod : (permCoxeterSystem n).wordProd ω = (permCoxeterSystem n).wordProd ω')
    (F₁ F₂ : CompleteFlag K n V) :
    WordGallery ω F₁ F₂ ↔ WordGallery ω' F₁ F₂ := by
  have hm := TauCeti.matsumoto (cs := permCoxeterSystem n)
    (strictStepRel (K := K) (n := n) (V := V)) strictStepRel_braid hω hω' hprod
  rw [← prod_map_strictStepRel_rel, ← prod_map_strictStepRel_rel, hm]

/-- Complete flags `F₁, F₂ ∈ Fl_n(V)` are in **relative position `w ∈ S_n`** (`F₁ ~_w F₂`) if
there exists a reduced word `ω` of `w` in `permCoxeterSystem n` admitting a
`WordGallery ω F₁ F₂`. -/
def InRelativePosition (w : Equiv.Perm (Fin n)) (F₁ F₂ : CompleteFlag K n V) : Prop :=
  ∃ ω : List (Fin (n - 1)),
    (permCoxeterSystem n).IsReduced ω ∧
      (permCoxeterSystem n).wordProd ω = w ∧ WordGallery ω F₁ F₂

theorem inRelativePosition_def (w : Equiv.Perm (Fin n)) (F₁ F₂ : CompleteFlag K n V) :
    InRelativePosition w F₁ F₂ =
      (∃ ω : List (Fin (n - 1)),
        (permCoxeterSystem n).IsReduced ω ∧
          (permCoxeterSystem n).wordProd ω = w ∧ WordGallery ω F₁ F₂) := by
  rfl

/-- By Matsumoto word-independence, `InRelativePosition w F₁ F₂` holds if and only if **every**
reduced word `ω` of `w` admits a `WordGallery ω F₁ F₂`. -/
theorem inRelativePosition_iff_forall {w : Equiv.Perm (Fin n)} {F₁ F₂ : CompleteFlag K n V} :
    InRelativePosition w F₁ F₂ ↔
      ∀ ω : List (Fin (n - 1)),
        (permCoxeterSystem n).IsReduced ω → (permCoxeterSystem n).wordProd ω = w →
          WordGallery ω F₁ F₂ := by
  constructor
  · rintro ⟨ω₀, hred₀, rfl, hgal₀⟩ ω hred hprod
    exact (wordGallery_eq_of_isReduced_wordProd_eq hred₀ hred hprod.symm F₁ F₂).mp hgal₀
  · intro h
    obtain ⟨ω₀, hred₀, hprod₀⟩ := (permCoxeterSystem n).exists_isReduced w
    exact ⟨ω₀, hred₀, hprod₀.symm, h ω₀ hred₀ hprod₀.symm⟩

@[simp]
theorem inRelativePosition_one_iff {F₁ F₂ : CompleteFlag K n V} :
    InRelativePosition 1 F₁ F₂ ↔ F₁ = F₂ := by
  rw [inRelativePosition_iff_forall]
  have hred_nil : (permCoxeterSystem n).IsReduced [] := by
    simp [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_nil, CoxeterSystem.length_one]
  constructor
  · intro h
    exact h [] hred_nil (CoxeterSystem.wordProd_nil _)
  · rintro rfl ω hred hprod
    have hlen : ω.length = 0 := by
      rw [← hred.eq, hprod, CoxeterSystem.length_one]
    rcases List.eq_nil_of_length_eq_zero hlen with rfl
    rfl

theorem inRelativePosition_simple_iff (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) :
    InRelativePosition ((permCoxeterSystem n).simple i) F₁ F₂ ↔ F₁.SimpleAdj i F₂ := by
  rw [inRelativePosition_iff_forall]
  have hred : (permCoxeterSystem n).IsReduced [i] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton, CoxeterSystem.length_simple]
    rfl
  have hprod : (permCoxeterSystem n).wordProd [i] = (permCoxeterSystem n).simple i :=
    CoxeterSystem.wordProd_singleton _ i
  constructor
  · intro h
    exact (wordGallery_singleton i F₁ F₂).mp (h [i] hred hprod)
  · intro hadj ω hred' hprod'
    exact (wordGallery_eq_of_isReduced_wordProd_eq hred hred'
      (hprod.trans hprod'.symm) F₁ F₂).mp ((wordGallery_singleton i F₁ F₂).mpr hadj)

@[simp]
theorem inRelativePosition_transposition_iff (i : Fin (n - 1)) (F₁ F₂ : CompleteFlag K n V) :
    InRelativePosition (BraidGroup.transposition i) F₁ F₂ ↔ F₁.SimpleAdj i F₂ := by
  simpa only [permCoxeterSystem_simple] using inRelativePosition_simple_iff i F₁ F₂

theorem InRelativePosition.symm {w : Equiv.Perm (Fin n)} {F₁ F₂ : CompleteFlag K n V}
    (h : InRelativePosition w F₁ F₂) : InRelativePosition w⁻¹ F₂ F₁ := by
  rcases h with ⟨ω, hred, rfl, hgal⟩
  refine ⟨ω.reverse, hred.reverse, CoxeterSystem.wordProd_reverse _ ω, ?_⟩
  exact (wordGallery_reverse ω F₂ F₁).mpr hgal

/-- **Additive-length relative position multiplication**: if `F₁ ~_u F₂`, `F₂ ~_v F₃`, and
`ℓ(u * v) = ℓ(u) + ℓ(v)`, then `F₁ ~_{u * v} F₃`. -/
theorem InRelativePosition.mul_of_length_add {u v : Equiv.Perm (Fin n)}
    {F₁ F₂ F₃ : CompleteFlag K n V}
    (h₁₂ : InRelativePosition u F₁ F₂) (h₂₃ : InRelativePosition v F₂ F₃)
    (hlen : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    InRelativePosition (u * v) F₁ F₃ := by
  rcases h₁₂ with ⟨ω₁, hred₁, rfl, hgal₁⟩
  rcases h₂₃ with ⟨ω₂, hred₂, rfl, hgal₂⟩
  refine ⟨ω₁ ++ ω₂, ?_, CoxeterSystem.wordProd_append _ ω₁ ω₂,
    (wordGallery_append ω₁ ω₂ F₁ F₃).mpr ⟨F₂, hgal₁, hgal₂⟩⟩
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, hlen, hred₁.eq, hred₂.eq,
    List.length_append]

/-- **0-Hecke Demazure bound for relaxed galleries**: if `RelaxedGallery ω F₁ F₂` holds, there
exists `w ∈ S_n` with `BruhatLE w (demazureProd ω)` and `InRelativePosition w F₁ F₂`. -/
theorem RelaxedGallery.exists_bruhatLE_demazureProd {ω : List (Fin (n - 1))}
    {F₁ F₂ : CompleteFlag K n V} (h : RelaxedGallery ω F₁ F₂) :
    ∃ w : Equiv.Perm (Fin n),
      (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd ω) ∧
        InRelativePosition w F₁ F₂ := by
  suffices ∀ (m : ℕ) (ω : List (Fin (n - 1))) (F₁ F₂ : CompleteFlag K n V),
      ω.length = m → RelaxedGallery ω F₁ F₂ →
        ∃ w : Equiv.Perm (Fin n),
          (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd ω) ∧
            InRelativePosition w F₁ F₂ from
    this ω.length ω F₁ F₂ rfl h
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro ω F₁ F₂ rfl h
    by_cases hred : (permCoxeterSystem n).IsReduced ω
    · obtain ⟨τ, hsub, hgal⟩ := h.exists_sublist_wordGallery
      by_cases hτ : τ.length < ω.length
      · obtain ⟨w, hw_le, hw_pos⟩ := ih τ.length hτ τ F₁ F₂ rfl hgal.relaxedGallery
        exact ⟨w, hw_le.trans ((permCoxeterSystem n).bruhatLE_demazureProd_of_sublist hsub),
          hw_pos⟩
      · have hτ_eq : τ = ω := hsub.eq_of_length (le_antisymm hsub.length_le (not_lt.mp hτ))
        subst hτ_eq
        refine ⟨(permCoxeterSystem n).wordProd τ, ?_, ⟨τ, hred, rfl, hgal⟩⟩
        rw [(permCoxeterSystem n).demazureProd_eq_wordProd_of_isReduced hred]
    · obtain ⟨σ, hsub_σ, hred_σ, hprod_σ⟩ :=
        (permCoxeterSystem n).exists_sublist_isReduced_wordProd_eq_demazureProd ω
      have hlen_lt : σ.length < ω.length := by
        refine lt_of_le_of_ne hsub_σ.length_le fun heq ↦ hred ?_
        have h_eq := hsub_σ.eq_of_length heq
        subst h_eq
        exact hred_σ
      have hdem_eq := (permCoxeterSystem n).prod_map_eq_of_wordProd_eq_demazureProd
        (relaxedStepRel (K := K) (n := n) (V := V)) relaxedStepRel_braid relaxedStepRel_idem
        hred_σ hprod_σ
      have h_σ : RelaxedGallery σ F₁ F₂ := by
        rw [← prod_map_relaxedStepRel_rel, ← hdem_eq, prod_map_relaxedStepRel_rel]
        exact h
      obtain ⟨w, hw_le, hw_pos⟩ := ih σ.length hlen_lt σ F₁ F₂ rfl h_σ
      have hdem_σ : (permCoxeterSystem n).demazureProd σ =
          (permCoxeterSystem n).demazureProd ω := by
        rw [(permCoxeterSystem n).demazureProd_eq_wordProd_of_isReduced hred_σ, hprod_σ]
      exact ⟨w, hdem_σ ▸ hw_le, hw_pos⟩

private def rankCountLower (u : Equiv.Perm (Fin n)) (i : Fin (n + 1)) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ u k ≤ j).card

private theorem transposition_apply_self (r : Fin (n - 1)) (k : Fin n) :
    transposition r (transposition r k) = k :=
  congrFun (congrArg DFunLike.coe (transposition_mul_self r)) k

private theorem rankCountLower_succ_step (u : Equiv.Perm (Fin n)) {m : ℕ} (hm : m < n)
    (j : Fin n) :
    rankCountLower u ⟨m + 1, by omega⟩ j =
      rankCountLower u ⟨m, by omega⟩ j + if u ⟨m, hm⟩ ≤ j then 1 else 0 := by
  let km : Fin n := ⟨m, hm⟩
  let S₀ := Finset.univ.filter fun k : Fin n ↦ k.val < m ∧ u k ≤ j
  let S₁ := Finset.univ.filter fun k : Fin n ↦ k.val < m + 1 ∧ u k ≤ j
  change S₁.card = S₀.card + if u km ≤ j then 1 else 0
  have hkm_notMem : km ∉ S₀ := by simp [S₀, km]
  by_cases hle : u km ≤ j
  · rw [ite_eq_left hle]
    have hS : S₁ = insert km S₀ := by
      ext k
      simp only [S₁, S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, huk⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
        · exact Or.inr ⟨hlt, huk⟩
        · exact Or.inl (Fin.ext (show k.val = km.val from heq))
      · rintro (rfl | ⟨hlt, huk⟩)
        · exact ⟨Nat.lt_succ_self m, hle⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, huk⟩
    rw [hS, Finset.card_insert_of_notMem hkm_notMem]
  · rw [ite_eq_right hle, add_zero]
    congr 1; ext k
    simp only [S₁, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hk, huk⟩ ↦ ⟨?_, huk⟩, fun ⟨hk, huk⟩ ↦ ⟨Nat.lt_succ_of_lt hk, huk⟩⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
    · exact hlt
    · have hkk : k = km := Fin.ext heq
      exact absurd (hkk ▸ huk) hle

private theorem finrank_inf_eq_rankCountLower_one (E : CompleteFlag K n V)
    (i : Fin (n + 1)) (j : Fin n) :
    Module.finrank K ↥(E.subspace i ⊓ E.subspace j.succ) = rankCountLower 1 i j := by
  rcases le_total i j.succ with hij | hij
  · rw [inf_eq_left.mpr (E.mono hij), E.finrank_subspace]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦
          k.val < i.val ∧ (1 : Equiv.Perm (Fin n)) k ≤ j) =
        Finset.univ.filter fun k : Fin n ↦ k.val < i.val :=
      Finset.filter_congr fun k _ ↦ by
        simp only [Equiv.Perm.one_apply, Fin.le_def]
        exact ⟨And.left, fun hk ↦ ⟨hk, by have : i.val ≤ j.val + 1 := hij; omega⟩⟩
    change _ = (Finset.univ.filter fun k : Fin n ↦
      k.val < i.val ∧ (1 : Equiv.Perm (Fin n)) k ≤ j).card
    rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)]
  · rw [inf_eq_right.mpr (E.mono hij), E.finrank_subspace]
    have hfilt : (Finset.univ.filter fun k : Fin n ↦
          k.val < i.val ∧ (1 : Equiv.Perm (Fin n)) k ≤ j) =
        Finset.univ.filter fun k : Fin n ↦ k.val < j.succ.val :=
      Finset.filter_congr fun k _ ↦ by
        simp only [Equiv.Perm.one_apply, Fin.le_def, Fin.val_succ]
        have : j.val + 1 ≤ i.val := hij; omega
    change _ = (Finset.univ.filter fun k : Fin n ↦
      k.val < i.val ∧ (1 : Equiv.Perm (Fin n)) k ≤ j).card
    rw [hfilt, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ j.succ.isLt)]

private theorem rankCountLower_mul_transposition_of_ne (u : Equiv.Perm (Fin n))
    (r : Fin (n - 1)) {i : Fin (n + 1)} (hi : i ≠ stepIndex r) (j : Fin n) :
    rankCountLower (u * transposition r) i j = rankCountLower u i j := by
  have hval_ne : i.val ≠ r.val + 1 := fun h ↦ hi (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · refine congrArg Finset.card (Finset.filter_congr fun k _ ↦ and_congr_right fun hki ↦ ?_)
    have hkr : k ≠ strand r := fun h ↦ by subst h; simp at hki; omega
    have hkr1 : k ≠ strandSucc r := fun h ↦ by subst h; simp at hki; omega
    rw [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hkr hkr1]
  · refine Finset.card_bij (fun k _ ↦ transposition r k) ?_
      (fun _ _ _ _ h ↦ (transposition r).injective h) ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨by rw [val_transposition_apply]; split_ifs <;> omega, hk.2⟩
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨transposition r k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        transposition_apply_self r k⟩
      · rw [val_transposition_apply]; split_ifs <;> omega
      · rw [Equiv.Perm.mul_apply, transposition_apply_self]; exact hk.2

private theorem finrank_inf_step_of_simpleAdj {E F₁ F₂ : CompleteFlag K n V}
    {u : Equiv.Perm (Fin n)} {r : Fin (n - 1)}
    (hcell : ∀ (i : Fin (n + 1)) (j : Fin n),
      Module.finrank K ↥(F₁.subspace i ⊓ E.subspace j.succ) = rankCountLower u i j)
    (hadj : F₁.SimpleAdj r F₂) (hlt : u (strand r) < u (strandSucc r)) :
    ∀ (i : Fin (n + 1)) (j : Fin n),
      Module.finrank K ↥(F₂.subspace i ⊓ E.subspace j.succ) =
        rankCountLower (u * transposition r) i j := by
  have : FiniteDimensional K V := E.finiteDimensional_ambient
  intro i j
  by_cases hi : i = stepIndex r
  · subst hi
    let k0 : Fin (n + 1) := ⟨r.val, by omega⟩
    let k1 : Fin (n + 1) := stepIndex r
    let k2 : Fin (n + 1) := ⟨r.val + 2, by omega⟩
    have hk0_ne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
    have hk2_ne : k2 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k2, k1] at this
    have hF₂_k0 : F₂.subspace k0 = F₁.subspace k0 := (hadj.2 k0 hk0_ne).symm
    have hF₂_k2 : F₂.subspace k2 = F₁.subspace k2 := (hadj.2 k2 hk2_ne).symm
    let E' := E.subspace j.succ
    let A₀ := F₁.subspace k0 ⊓ E'
    let A₁ := F₁.subspace k1 ⊓ E'
    let B₁ := F₂.subspace k1 ⊓ E'
    let A₂ := F₁.subspace k2 ⊓ E'
    have h01 : k0 ≤ k1 := Fin.le_def.mpr (by simp [k0, k1])
    have h12 : k1 ≤ k2 := Fin.le_def.mpr (by simp [k1, k2])
    have hA₀_le_B₁ : A₀ ≤ B₁ := by
      change F₁.subspace k0 ⊓ E' ≤ F₂.subspace k1 ⊓ E'
      rw [← hF₂_k0]; exact inf_le_inf_right E' (F₂.mono h01)
    have hB₁_le_A₂ : B₁ ≤ A₂ := by
      change F₂.subspace k1 ⊓ E' ≤ F₁.subspace k2 ⊓ E'
      rw [← hF₂_k2]; exact inf_le_inf_right E' (F₂.mono h12)
    have hA₁_le_A₂ : A₁ ≤ A₂ := inf_le_inf_right E' (F₁.mono h12)
    have hdim_lo1 : Module.finrank K A₀ ≤ Module.finrank K B₁ := Submodule.finrank_mono hA₀_le_B₁
    have hdim_hi1 : Module.finrank K B₁ ≤ Module.finrank K A₂ := Submodule.finrank_mono hB₁_le_A₂
    have hdim_hi2 : Module.finrank K B₁ ≤ Module.finrank K A₀ + 1 := by
      have hinf : F₂.subspace k0 ⊓ B₁ = A₀ := by
        change F₂.subspace k0 ⊓ (F₂.subspace k1 ⊓ E') = F₁.subspace k0 ⊓ E'
        rw [← inf_assoc, inf_eq_left.mpr (F₂.mono h01), hF₂_k0]
      have hsup : F₂.subspace k0 ⊔ B₁ ≤ F₂.subspace k1 := sup_le (F₂.mono h01) inf_le_left
      have hg := Submodule.finrank_sup_add_finrank_inf_eq (F₂.subspace k0) B₁
      have hle := Submodule.finrank_mono hsup
      rw [hinf, F₂.finrank_subspace k0] at hg
      rw [F₂.finrank_subspace k1] at hle
      simp only [k0, k1, val_stepIndex] at hg hle; omega
    have hdim_lo2 : Module.finrank K A₂ ≤ Module.finrank K B₁ + 1 := by
      have hinf : F₂.subspace k1 ⊓ A₂ = B₁ := by
        change F₂.subspace k1 ⊓ (F₁.subspace k2 ⊓ E') = F₂.subspace k1 ⊓ E'
        rw [← hF₂_k2, ← inf_assoc, inf_eq_left.mpr (F₂.mono h12)]
      have hsup : F₂.subspace k1 ⊔ A₂ ≤ F₂.subspace k2 :=
        sup_le (F₂.mono h12) (hF₂_k2 ▸ inf_le_left)
      have hg := Submodule.finrank_sup_add_finrank_inf_eq (F₂.subspace k1) A₂
      have hle := Submodule.finrank_mono hsup
      rw [hinf, F₂.finrank_subspace k1] at hg
      rw [F₂.finrank_subspace k2] at hle
      simp only [k1, k2, val_stepIndex] at hg hle; omega
    have hr0_eq : (⟨r.val, by omega⟩ : Fin n) = strand r := Fin.ext (by simp)
    have hr1_eq : (⟨r.val + 1, by omega⟩ : Fin n) = strandSucc r := Fin.ext (by simp)
    have hc0 : Module.finrank K A₀ = rankCountLower u k0 j := hcell k0 j
    have hc1 : Module.finrank K A₁ =
        rankCountLower u k0 j + if u (strand r) ≤ j then 1 else 0 := by
      have hstep := rankCountLower_succ_step u (m := r.val) (by omega) j
      rw [hr0_eq] at hstep
      exact (hcell k1 j).trans hstep
    have hc2 : Module.finrank K A₂ =
        rankCountLower u k0 j + (if u (strand r) ≤ j then 1 else 0) +
          if u (strandSucc r) ≤ j then 1 else 0 := by
      have hstep1 := rankCountLower_succ_step u (m := r.val) (by omega) j
      have hstep2 := rankCountLower_succ_step u (m := r.val + 1) (by omega) j
      rw [hr0_eq] at hstep1
      rw [hr1_eq] at hstep2
      change Module.finrank K A₂ = _
      rw [hcell k2 j]
      exact hstep2.trans (by rw [hstep1])
    have htarget : rankCountLower (u * transposition r) k1 j =
        rankCountLower u k0 j + if u (strandSucc r) ≤ j then 1 else 0 := by
      have hstep := rankCountLower_succ_step (u * transposition r) (m := r.val) (by omega) j
      rw [hr0_eq] at hstep
      have hbase := rankCountLower_mul_transposition_of_ne u r hk0_ne j
      have happ : (u * transposition r) (strand r) = u (strandSucc r) := by
        rw [Equiv.Perm.mul_apply, transposition_apply_strand]
      exact hstep.trans (by rw [hbase, happ])
    change Module.finrank K B₁ = rankCountLower (u * transposition r) k1 j
    rw [htarget]
    by_cases hr1 : u (strandSucc r) ≤ j
    · have hr0 : u (strand r) ≤ j := hlt.le.trans hr1
      simp only [hr0, hr1, ↓reduceIte] at hc2 ⊢; omega
    · by_cases hr0 : u (strand r) ≤ j
      · simp only [hr0, hr1, ↓reduceIte, add_zero] at hc1 hc2 ⊢
        by_contra hne
        have hB₁_eq1 : Module.finrank K B₁ = rankCountLower u k0 j + 1 := by omega
        have hA₁₂ : A₁ = A₂ := Submodule.eq_of_le_of_finrank_eq hA₁_le_A₂ (hc1.trans hc2.symm)
        have hBA : B₁ = A₁ := Submodule.eq_of_le_of_finrank_eq (hA₁₂ ▸ hB₁_le_A₂)
          (hB₁_eq1.trans hc1.symm)
        have hsup₁ : F₁.subspace k0 ⊔ A₁ = F₁.subspace k1 := by
          refine Submodule.eq_of_le_of_finrank_eq (sup_le (F₁.mono h01) inf_le_left) ?_
          have hinf : F₁.subspace k0 ⊓ A₁ = A₀ := by
            change F₁.subspace k0 ⊓ (F₁.subspace k1 ⊓ E') = F₁.subspace k0 ⊓ E'
            rw [← inf_assoc, inf_eq_left.mpr (F₁.mono h01)]
          have hg := Submodule.finrank_sup_add_finrank_inf_eq (F₁.subspace k0) A₁
          rw [hinf, F₁.finrank_subspace k0] at hg
          rw [F₁.finrank_subspace k1]
          simp only [k0, k1, val_stepIndex] at hg ⊢; omega
        have hsup₂ : F₂.subspace k0 ⊔ B₁ = F₂.subspace k1 := by
          refine Submodule.eq_of_le_of_finrank_eq (sup_le (F₂.mono h01) inf_le_left) ?_
          have hinf : F₂.subspace k0 ⊓ B₁ = A₀ := by
            change F₂.subspace k0 ⊓ (F₂.subspace k1 ⊓ E') = F₁.subspace k0 ⊓ E'
            rw [← inf_assoc, inf_eq_left.mpr (F₂.mono h01), hF₂_k0]
          have hg := Submodule.finrank_sup_add_finrank_inf_eq (F₂.subspace k0) B₁
          rw [hinf, F₂.finrank_subspace k0] at hg
          rw [F₂.finrank_subspace k1]
          simp only [k0, k1, val_stepIndex] at hg ⊢; omega
        have heq_sub : F₁.subspace k1 = F₂.subspace k1 := by
          rw [← hsup₁, ← hsup₂, hF₂_k0, hBA]
        exact hadj.1 heq_sub
      · simp only [hr0, hr1, ↓reduceIte, add_zero] at hc2 ⊢; omega
  · rw [(hadj.2 i hi).symm, hcell i j, rankCountLower_mul_transposition_of_ne u r hi j]

/-- **Exact Schubert-cell intersection ranks**: if `InRelativePosition w E F` holds (`E ~_w F`),
then for all `i : Fin (n + 1)` and `j : Fin n`,
`dim_K (F_i ∩ E_{j+1}) = #{k < i | w(k) ≤ j}`. -/
theorem InRelativePosition.finrank_inf_eq {w : Equiv.Perm (Fin n)} {E F : CompleteFlag K n V}
    (h : InRelativePosition w E F) (i : Fin (n + 1)) (j : Fin n) :
    Module.finrank K ↥(F.subspace i ⊓ E.subspace j.succ) =
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ w k ≤ j).card := by
  suffices ∀ (ω : List (Fin (n - 1))) (F : CompleteFlag K n V),
      (permCoxeterSystem n).IsReduced ω → WordGallery ω E F →
        ∀ (a : Fin (n + 1)) (b : Fin n),
          Module.finrank K ↥(F.subspace a ⊓ E.subspace b.succ) =
            rankCountLower ((permCoxeterSystem n).wordProd ω) a b by
    rcases h with ⟨ω, hred, rfl, hgal⟩
    exact this ω F hred hgal i j
  intro ω
  induction ω using List.reverseRecOn with
  | nil =>
    intro F _ hgal a b
    rcases hgal with rfl
    rw [CoxeterSystem.wordProd_nil]
    exact finrank_inf_eq_rankCountLower_one E a b
  | append_singleton ω r ih =>
    intro F hred hgal a b
    obtain ⟨F₁, hgal₁, hstep⟩ := (wordGallery_append ω [r] E F).mp hgal
    have hadj : F₁.SimpleAdj r F := (wordGallery_singleton r F₁ F).mp hstep
    have hred_ω : (permCoxeterSystem n).IsReduced ω := by
      simpa [List.take_append_of_le_length (le_refl ω.length)] using hred.take ω.length
    let u := (permCoxeterSystem n).wordProd ω
    have hprod_append : (permCoxeterSystem n).wordProd (ω ++ [r]) =
        u * (permCoxeterSystem n).simple r := by
      rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton]
    have hlen_tot : (permCoxeterSystem n).length (u * (permCoxeterSystem n).simple r) =
        ω.length + 1 := by
      have heq := hred.eq
      rwa [hprod_append, List.length_append, List.length_singleton] at heq
    have hlen_u : (permCoxeterSystem n).length u = ω.length := hred_ω.eq
    have hlt_len : (permCoxeterSystem n).length u <
        (permCoxeterSystem n).length (u * Equiv.swap (strand r) (strandSucc r)) := by
      have hs : (permCoxeterSystem n).simple r = Equiv.swap (strand r) (strandSucc r) :=
        (permCoxeterSystem_simple r).trans (transposition_eq_swap r)
      rw [← hs, hlen_tot, hlen_u]
      exact Nat.lt_succ_self _
    have hlt_val : u (strand r) < u (strandSucc r) :=
      (Equiv.Perm.length_mul_swap_gt_iff
        (Fin.lt_def.mpr (by simp))).mp hlt_len
    rw [hprod_append, permCoxeterSystem_simple]
    exact finrank_inf_step_of_simpleAdj (ih F₁ hred_ω hgal₁) hadj hlt_val a b

/-- **Uniqueness of relative position**: if `F₁ ~_{w₁} F₂` and `F₁ ~_{w₂} F₂`, then `w₁ = w₂`. -/
theorem InRelativePosition.unique {w₁ w₂ : Equiv.Perm (Fin n)} {F₁ F₂ : CompleteFlag K n V}
    (h₁ : InRelativePosition w₁ F₁ F₂) (h₂ : InRelativePosition w₂ F₁ F₂) : w₁ = w₂ := by
  ext m
  have hle : ∀ j : Fin n, (w₁ m ≤ j ↔ w₂ m ≤ j) := fun j ↦ by
    have heq_succ : rankCountLower w₁ m.succ j = rankCountLower w₂ m.succ j :=
      (h₁.finrank_inf_eq m.succ j).symm.trans (h₂.finrank_inf_eq m.succ j)
    have heq_cast : rankCountLower w₁ m.castSucc j = rankCountLower w₂ m.castSucc j :=
      (h₁.finrank_inf_eq m.castSucc j).symm.trans (h₂.finrank_inf_eq m.castSucc j)
    have hs₁ : rankCountLower w₁ m.succ j =
        rankCountLower w₁ m.castSucc j + if w₁ m ≤ j then 1 else 0 :=
      rankCountLower_succ_step w₁ m.isLt j
    have hs₂ : rankCountLower w₂ m.succ j =
        rankCountLower w₂ m.castSucc j + if w₂ m ≤ j then 1 else 0 :=
      rankCountLower_succ_step w₂ m.isLt j
    rw [hs₁, hs₂, heq_cast] at heq_succ
    have hite : (if w₁ m ≤ j then 1 else 0) = (if w₂ m ≤ j then 1 else 0) :=
      Nat.add_left_cancel heq_succ
    by_cases h1 : w₁ m ≤ j <;> by_cases h2 : w₂ m ≤ j
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp [h1, h2] at hite
    · simp [h1, h2] at hite
    · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  exact le_antisymm ((hle (w₂ m)).mpr le_rfl) ((hle (w₁ m)).mp le_rfl)

/-- **Demazure triangle inequality for relative position**: if `F₁ ~_u F₂`, `F₂ ~_v F₃`, and
`F₁ ~_w F₃`, then for any reduced words `ω_u, ω_v` of `u, v`, `w ≤ demazureProd (ω_u ++ ω_v)` in
strong Bruhat order. -/
theorem InRelativePosition.bruhatLE_demazureProd_comp {u v w : Equiv.Perm (Fin n)}
    {F₁ F₂ F₃ : CompleteFlag K n V}
    (h₁₂ : InRelativePosition u F₁ F₂) (h₂₃ : InRelativePosition v F₂ F₃)
    (h₁₃ : InRelativePosition w F₁ F₃) {ω_u ω_v : List (Fin (n - 1))}
    (hred_u : (permCoxeterSystem n).IsReduced ω_u)
    (hprod_u : (permCoxeterSystem n).wordProd ω_u = u)
    (hred_v : (permCoxeterSystem n).IsReduced ω_v)
    (hprod_v : (permCoxeterSystem n).wordProd ω_v = v) :
    (permCoxeterSystem n).BruhatLE w ((permCoxeterSystem n).demazureProd (ω_u ++ ω_v)) := by
  have hgal_u : WordGallery ω_u F₁ F₂ := inRelativePosition_iff_forall.mp h₁₂ ω_u hred_u hprod_u
  have hgal_v : WordGallery ω_v F₂ F₃ := inRelativePosition_iff_forall.mp h₂₃ ω_v hred_v hprod_v
  have hgal_uv : WordGallery (ω_u ++ ω_v) F₁ F₃ :=
    (wordGallery_append ω_u ω_v F₁ F₃).mpr ⟨F₂, hgal_u, hgal_v⟩
  obtain ⟨w', hw'_le, hw'_pos⟩ := hgal_uv.relaxedGallery.exists_bruhatLE_demazureProd
  rwa [h₁₃.unique hw'_pos]

/-- Right multiplication of a coordinate flag `coordFlag K v` by `transposition r` moves it by
`SimpleAdj r`. -/
theorem coordFlag_simpleAdj_mul_transposition (v : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    (coordFlag K v).SimpleAdj r (coordFlag K (v * transposition r)) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · intro heq; let x : Fin n → K := Pi.single (Fin.rev (v (strand r))) 1
    have hx_in : x ∈ (coordFlag K v).subspace (stepIndex r) := by
      rw [mem_coordFlag_subspace_iff]; intro k hk
      have hne : k ≠ strand r := fun h ↦ by subst h; simp at hk
      exact Pi.single_eq_of_ne (Fin.rev_injective.ne (v.injective.ne hne)) 1
    rw [heq, mem_coordFlag_subspace_iff] at hx_in
    have hbad := hx_in (strandSucc r) (by simp)
    rw [Equiv.Perm.mul_apply, transposition_apply_strandSucc] at hbad; simp [x] at hbad
  · ext x; rw [mem_coordFlag_subspace_iff, mem_coordFlag_subspace_iff]
    have hval_ne : j.val ≠ r.val + 1 := fun h ↦ hj (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · constructor <;> intro hx k hk
      · have hk' : j.val ≤ (transposition r k).val := by
          rw [val_transposition_apply]; split_ifs <;> omega
        exact hx (transposition r k) hk'
      · have hk' : j.val ≤ (transposition r k).val := by
          rw [val_transposition_apply]; split_ifs <;> omega
        have h := hx (transposition r k) hk'
        rwa [Equiv.Perm.mul_apply, transposition_apply_self] at h
    · constructor <;> intro hx k hk
      · have hkr : k ≠ strand r := fun h ↦ by subst h; simp at hk; omega
        have hkr1 : k ≠ strandSucc r := fun h ↦ by subst h; simp at hk; omega
        rw [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hkr hkr1]
        exact hx k hk
      · have hkr : k ≠ strand r := fun h ↦ by subst h; simp at hk; omega
        have hkr1 : k ≠ strandSucc r := fun h ↦ by subst h; simp at hk; omega
        have h := hx k hk
        rwa [Equiv.Perm.mul_apply, transposition_eq_swap,
          Equiv.swap_apply_of_ne_of_ne hkr hkr1] at h

private theorem wordGallery_coordFlag_mul (v : Equiv.Perm (Fin n)) (ω : List (Fin (n - 1))) :
    WordGallery ω (coordFlag K v) (coordFlag K (v * (permCoxeterSystem n).wordProd ω)) := by
  induction ω generalizing v with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons r ω ih =>
    rw [wordGallery_cons]
    refine ⟨coordFlag K (v * transposition r), coordFlag_simpleAdj_mul_transposition v r, ?_⟩
    simpa [CoxeterSystem.wordProd_cons, permCoxeterSystem_simple, mul_assoc] using
      ih (v * transposition r)

/-- Every coordinate flag `coordFlag K w` lies in relative position `w` from
`stdOppositeFlag K n`. -/
theorem inRelativePosition_stdOppositeFlag_coordFlag (w : Equiv.Perm (Fin n)) :
    InRelativePosition w (stdOppositeFlag K n) (coordFlag K w) := by
  obtain ⟨ω, hred, hprod⟩ := (permCoxeterSystem n).exists_isReduced w
  refine ⟨ω, hred, hprod.symm, ?_⟩
  rw [← coordFlag_one K n]
  simpa [← hprod] using wordGallery_coordFlag_mul (K := K) (1 : Equiv.Perm (Fin n)) ω

end RelativePosition

/-! ### 3. Successive 1D Flag Quotients, Framed Flags, and Braid Varieties -/

section StepQuotient

variable {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The `i`-th **successive flag quotient** `F_{i+1} / F_i` (`i : Fin n`) of a complete flag `F`. -/
abbrev stepQuotient (F : CompleteFlag K n V) (i : Fin n) : Type _ :=
  F.subspace i.succ ⧸ (F.subspace i.castSucc).comap (F.subspace i.succ).subtype

/-- Every successive flag quotient `F_{i+1} / F_i` of `F : CompleteFlag K n V` is 1-dimensional. -/
theorem finrank_stepQuotient (F : CompleteFlag K n V) (i : Fin n) :
    Module.finrank K (F.stepQuotient i) = 1 := by
  have : FiniteDimensional K V := F.finiteDimensional_ambient
  let N := (F.subspace i.castSucc).comap (F.subspace i.succ).subtype
  have hadd := Submodule.finrank_quotient_add_finrank N
  have hmap : N.map (F.subspace i.succ).subtype = F.subspace i.castSucc := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      inf_eq_right.mpr (F.mono (Fin.castSucc_le_succ i))]
  have hN_dim : Module.finrank K N = i.val := by
    have heq := (Submodule.equivMapOfInjective (F.subspace i.succ).subtype
      Subtype.val_injective N).finrank_eq
    rwa [hmap, F.finrank_subspace i.castSucc, Fin.val_castSucc] at heq
  rw [hN_dim, F.finrank_subspace i.succ, Fin.val_succ] at hadd
  change Module.finrank K (F.subspace i.succ ⧸ N) = 1
  omega

end StepQuotient

end Module.CompleteFlag

namespace Module

/-- A **framed complete flag** (decorated flag) in `V` consists of a complete flag `F` together
with coset representatives `frameVec i ∈ F_{i+1} \ F_i` trivializing each 1-dimensional quotient
`F_{i+1} / F_i`. -/
structure FramedFlag (K : Type*) [DivisionRing K] (n : ℕ) (V : Type*)
    [AddCommGroup V] [Module K V] extends CompleteFlag K n V where
  /-- Representative vector `frameVec i ∈ F_{i+1} \ F_i` trivializing `F_{i+1} / F_i`. -/
  frameVec : Fin n → V
  frameVec_mem : ∀ i : Fin n, frameVec i ∈ toCompleteFlag.subspace i.succ
  frameVec_notMem : ∀ i : Fin n, frameVec i ∉ toCompleteFlag.subspace i.castSucc

namespace FramedFlag

variable {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The nonzero generator in `F.stepQuotient i` induced by `F.frameVec i`. -/
def quotientGen (F : FramedFlag K n V) (i : Fin n) : F.toCompleteFlag.stepQuotient i :=
  Submodule.Quotient.mk ⟨F.frameVec i, F.frameVec_mem i⟩

theorem quotientGen_ne_zero (F : FramedFlag K n V) (i : Fin n) :
    F.quotientGen i ≠ 0 := by
  intro h
  rw [quotientGen, Submodule.Quotient.mk_eq_zero] at h
  exact F.frameVec_notMem i h

end FramedFlag

end Module

namespace Matrix

/-- The **type-`A` elementary braid matrix** `B_i(z) = φ_i [[0, 1], [1, z]] ∈ GL_n(K)` at generator
`i : Fin (n - 1)` and parameter `z : K`. -/
def braidStepMatrix {K : Type*} [Ring K] (n : ℕ) (i : Fin (n - 1)) (z : K) :
    Matrix (Fin n) (Fin n) K :=
  ((1 : Matrix (Fin n) (Fin n) K).submatrix (transposition i) id).updateRow (strandSucc i)
    (((1 : Matrix (Fin n) (Fin n) K).submatrix (transposition i) id) (strandSucc i) +
      z • ((1 : Matrix (Fin n) (Fin n) K).submatrix (transposition i) id) (strand i))

theorem braidStepMatrix_apply {K : Type*} [Ring K] (n : ℕ) (i : Fin (n - 1)) (z : K)
    (r c : Fin n) :
    braidStepMatrix n i z r c =
      if r = strandSucc i then
        (if strand i = c then (1 : K) else 0) + z * (if strandSucc i = c then 1 else 0)
      else if transposition i r = c then 1 else 0 := by
  by_cases hr : r = strandSucc i
  · subst hr
    simp only [braidStepMatrix, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, transposition_apply_strandSucc,
      transposition_apply_strand, smul_eq_mul, ↓reduceIte]
  · simp only [braidStepMatrix, Matrix.updateRow_ne hr, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, hr, ↓reduceIte]

/-- Every elementary braid matrix `braidStepMatrix n i z` has determinant `-1` (hence lies in
`GL_n(K)` over any commutative ring `K`). -/
@[simp]
theorem det_braidStepMatrix {K : Type*} [CommRing K] (n : ℕ) (i : Fin (n - 1)) (z : K) :
    (braidStepMatrix n i z).det = -1 := by
  rw [braidStepMatrix, Matrix.det_updateRow_add_smul_self _ (strand_ne_strandSucc i).symm z,
    Matrix.det_permute, Matrix.det_one, mul_one, transposition_eq_swap,
    Equiv.Perm.sign_swap (strand_ne_strandSucc i)]
  simp

/-- The **braid word matrix** `B_{i_1}(z_1) ⋯ B_{i_l}(z_l) ∈ M_n(K)` along a positive braid word
`ω : List (Fin (n - 1))` evaluated at parameters `z : Fin ω.length → K`. -/
def braidWordMatrix {K : Type*} [Ring K] (n : ℕ) (ω : List (Fin (n - 1)))
    (z : Fin ω.length → K) : Matrix (Fin n) (Fin n) K :=
  (List.ofFn fun s : Fin ω.length ↦ braidStepMatrix n (ω.get s) (z s)).prod

@[simp]
theorem braidWordMatrix_nil {K : Type*} [Ring K] (n : ℕ)
    (z : Fin ([] : List (Fin (n - 1))).length → K) :
    braidWordMatrix n [] z = 1 := by
  simp [braidWordMatrix]

@[simp]
theorem braidWordMatrix_cons {K : Type*} [Ring K] (n : ℕ) (i : Fin (n - 1))
    (ω : List (Fin (n - 1))) (z : Fin (i :: ω).length → K) :
    braidWordMatrix n (i :: ω) z =
      braidStepMatrix n i (z 0) * braidWordMatrix n ω (fun s ↦ z s.succ) := by
  simp [braidWordMatrix, List.ofFn_succ]

/-- The **affine braid variety** `X(ω, w) ⊆ K^{|ω|}` cut out by requiring
`B_{i_1}(z_1) ⋯ B_{i_l}(z_l) P_w` to be upper triangular (`Matrix.IsUpperTriangular`). -/
def braidVariety (K : Type*) [CommRing K] (n : ℕ) (ω : List (Fin (n - 1)))
    (w : Equiv.Perm (Fin n)) : Set (Fin ω.length → K) :=
  {z | (braidWordMatrix n ω z *
    (1 : Matrix (Fin n) (Fin n) K).submatrix (⇑(w⁻¹)) id).IsUpperTriangular}

theorem mem_braidVariety_iff {K : Type*} [CommRing K] {n : ℕ} {ω : List (Fin (n - 1))}
    {w : Equiv.Perm (Fin n)} {z : Fin ω.length → K} :
    z ∈ braidVariety K n ω w ↔
      (braidWordMatrix n ω z *
        (1 : Matrix (Fin n) (Fin n) K).submatrix (⇑(w⁻¹)) id).IsUpperTriangular := by
  rfl

end Matrix

/-! ### 4. Concrete `Fin 3` Relative Position and Braid Variety Witnesses -/

namespace Module.CompleteFlag

/-- In `Fl_3(ℚ³)`, `stdOppositeFlag ℚ 3` and `stdCompleteFlag ℚ 3` lie in relative position
`Fin.revPerm`, and therefore admit strict length-3 galleries along both reduced words `[0, 1, 0]`
and `[1, 0, 1]`. -/
theorem inRelativePosition_revPerm_stdOpposite_stdComplete_fin_three :
    InRelativePosition Fin.revPerm (stdOppositeFlag ℚ 3) (stdCompleteFlag ℚ 3) ∧
      WordGallery [0, 1, 0] (stdOppositeFlag ℚ 3) (stdCompleteFlag ℚ 3) ∧
      WordGallery [1, 0, 1] (stdOppositeFlag ℚ 3) (stdCompleteFlag ℚ 3) := by
  have hpos : InRelativePosition Fin.revPerm (stdOppositeFlag ℚ 3) (stdCompleteFlag ℚ 3) := by
    rw [← coordFlag_revPerm ℚ 3]; exact inRelativePosition_stdOppositeFlag_coordFlag Fin.revPerm
  have hlen : (permCoxeterSystem 3).length (Fin.revPerm : Equiv.Perm (Fin 3)) = 3 := by
    rw [Equiv.Perm.length_revPerm]; decide
  have ht0 : transposition (n := 3) 0 = Equiv.swap 0 1 := by
    rw [transposition_eq_swap]; congr <;> ext <;> simp
  have ht1 : transposition (n := 3) 1 = Equiv.swap 1 2 := by
    rw [transposition_eq_swap]; congr <;> ext <;> simp
  have hp1 : (permCoxeterSystem 3).wordProd ([0, 1, 0] : List (Fin 2)) = Fin.revPerm := by
    rw [permCoxeterSystem_wordProd]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ht0, ht1]
    ext k; rw [Fin.revPerm_apply]; revert k; decide
  have hp2 : (permCoxeterSystem 3).wordProd ([1, 0, 1] : List (Fin 2)) = Fin.revPerm := by
    rw [permCoxeterSystem_wordProd]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ht0, ht1]
    ext k; rw [Fin.revPerm_apply]; revert k; decide
  have hr1 : (permCoxeterSystem 3).IsReduced ([0, 1, 0] : List (Fin 2)) := by
    rw [CoxeterSystem.IsReduced, hp1, hlen]; rfl
  have hr2 : (permCoxeterSystem 3).IsReduced ([1, 0, 1] : List (Fin 2)) := by
    rw [CoxeterSystem.IsReduced, hp2, hlen]; rfl
  exact ⟨hpos, inRelativePosition_iff_forall.mp hpos [0, 1, 0] hr1 hp1,
    inRelativePosition_iff_forall.mp hpos [1, 0, 1] hr2 hp2⟩

end Module.CompleteFlag

namespace Matrix

/-- For `ω = [0, 1, 0]` and `w = Fin.revPerm` on `Fin 3`, the braid variety
`braidVariety ℚ 3 [0, 1, 0] Fin.revPerm` is nonempty (`![0, 0, 0] ∈ X`) and proper
(`![1, 0, 0] ∉ X`). -/
theorem braidVariety_fin_three_revPerm_nonempty :
    (![0, 0, 0] : Fin 3 → ℚ) ∈ braidVariety ℚ 3 [0, 1, 0] Fin.revPerm ∧
      (![1, 0, 0] : Fin 3 → ℚ) ∉ braidVariety ℚ 3 [0, 1, 0] Fin.revPerm := by
  have ht00 : transposition (n := 3) 0 0 = 1 := Fin.ext (by rw [val_transposition_apply]; simp)
  have ht01 : transposition (n := 3) 0 1 = 0 := Fin.ext (by rw [val_transposition_apply]; simp)
  have ht02 : transposition (n := 3) 0 2 = 2 := Fin.ext (by rw [val_transposition_apply]; simp)
  have ht10 : transposition (n := 3) 1 0 = 0 := Fin.ext (by rw [val_transposition_apply]; simp)
  have ht11 : transposition (n := 3) 1 1 = 2 := Fin.ext (by rw [val_transposition_apply]; simp)
  have ht12 : transposition (n := 3) 1 2 = 1 := Fin.ext (by rw [val_transposition_apply]; simp)
  have hs0 : strand (n := 3) 0 = 0 := Fin.ext (by simp)
  have hs0' : strandSucc (n := 3) 0 = 1 := Fin.ext (by simp)
  have hs1 : strand (n := 3) 1 = 1 := Fin.ext (by simp)
  have hs1' : strandSucc (n := 3) 1 = 2 := Fin.ext (by simp)
  have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin 3))⁻¹ = Fin.revPerm := by ext k; simp
  constructor
  · rw [mem_braidVariety_iff, hrev_inv, braidWordMatrix_cons, braidWordMatrix_cons,
      braidWordMatrix_cons, braidWordMatrix_nil, Matrix.mul_one]
    intro r c hcr
    have hrc : r = 1 ∧ c = 0 ∨ r = 2 ∧ c = 0 ∨ r = 2 ∧ c = 1 := by revert r c hcr; decide
    rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Fin.isValue, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
        Fin.revPerm_apply, Fin.rev, braidStepMatrix_apply, ht00, ht01, ht02, ht10, ht11, ht12,
        hs0, hs0', hs1, hs1', Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
  · rw [mem_braidVariety_iff, hrev_inv, braidWordMatrix_cons, braidWordMatrix_cons,
      braidWordMatrix_cons, braidWordMatrix_nil, Matrix.mul_one]
    intro h; have h10 := h (show (0 : Fin 3) < (1 : Fin 3) by decide)
    simp only [Fin.isValue, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
      Fin.revPerm_apply, Fin.rev, braidStepMatrix_apply, ht00, ht01, ht02, ht10, ht11, ht12,
      hs0, hs0', hs1, hs1', Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_succ] at h10
    norm_num at h10

end Matrix
