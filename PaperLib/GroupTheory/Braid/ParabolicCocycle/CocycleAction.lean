module

public import PaperLib.GroupTheory.Braid.ParabolicCocycle.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Braid Cocycle Action on Parabolic Modules and Matrix Realization

This module constructs the Dettweiler--Wewers braid cocycle action on the ambient tuple space
`Fin r → V`, the parabolic cocycle submodules `parabolicHSubmodule g` and `parabolicESubmodule g`,
and the parabolic quotient `ParabolicQuotient g`:

1. **Elementary braid cocycle operators (`ambientBraidGenMap`, `ambientBraidGenInvMap`)**: defines
   the elementary linear maps `M(g, β_i)` and `M(g, β_i⁻¹)` on `Fin r → V` together with their
   explicit block-matrix realizations `blockBraidGenMatrix` and `blockBraidGenInvMatrix` for
   `Fin r → Matrix.GeneralLinearGroup m k`.
2. **Braid cocycle action (`ambientBraidEquiv`)**: lifts the elementary permutations on
   `(Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)` via `TauCeti.BraidGroup.lift`, proving distant
   commutation and the Artin braid relation, and extracts the linear equivalences
   `ambientBraidEquiv g b : (Fin r → V) ≃ₗ[k] (Fin r → V)` satisfying the cocycle law
   `ambientBraidEquiv g (b₁ * b₂) =
     (ambientBraidEquiv g b₁).trans (ambientBraidEquiv (hurwitzRightAction g b₁) b₂)`.
3. **Preservation of parabolic modules and `\bar{\Phi}(g, ω)` (`parabolicBraidEquiv`)**: shows
   that `ambientBraidEquiv g b` preserves `cocycleSum`, `parabolicImageSubmodule`,
   `parabolicHSubmodule`, and `parabolicESubmodule`, inducing
   `parabolicBraidEquiv g b : ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (hurwitzRightAction g b)`
   satisfying the cocycle rule and commuting with `parabolicPsiEquiv`.
4. **Rational matrix witnesses (`r = 2, 3`)**: exhibits concrete nontrivial examples over `ℚ`
   for `r = 2` and `r = 3`, including a `2`-dimensional simple quotient at `r = 3` where `sigma 1`
   stabilizes the tuple and acts nontrivially on `ParabolicQuotient`.

## Main declarations

* `TauCeti.BraidGroup.ambientBraidGenMap`, `TauCeti.BraidGroup.ambientBraidGenInvMap`:
  elementary braid operators `M(g, β_i)` and `M(g, β_i⁻¹)` on `Fin r → V`.
* `TauCeti.BraidGroup.blockBraidGenMatrix`, `TauCeti.BraidGroup.blockBraidGenInvMatrix`,
  `TauCeti.BraidGroup.blockVecMul`: explicit block-matrix form for `Fin r → GL m k`.
* `TauCeti.BraidGroup.ambientBraidRightHom`, `TauCeti.BraidGroup.ambientBraidEquiv`:
  braid cocycle action on `(Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)` and extracted linear
  equivalences.
* `TauCeti.BraidGroup.parabolicHSubmoduleBraidEquiv`, `TauCeti.BraidGroup.parabolicBraidEquiv`:
  induced braid cocycle action `\bar{\Phi}(g, b)` on `parabolicHSubmodule` and `ParabolicQuotient`.
* `TauCeti.BraidGroup.ratTwoWitness_hurwitzRightAction_ne`,
  `TauCeti.BraidGroup.ratThreeWitness_parabolicQuotient_nontrivial`,
  `TauCeti.BraidGroup.ratThreeWitness_parabolicBraidEquiv_ne_refl`: concrete `ℚ`-matrix
  witnesses for `r = 2` and `r = 3`.
-/

@[expose] public section

namespace TauCeti.BraidGroup

open PaperLib.GroupTheory.Braid.HurwitzAction

private lemma sum_fin_erase_two {r : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin (r - 1)) (F : Fin r → M) :
    (∑ a : Fin r, F a) =
      F (strand i) + F (strandSucc i) +
        ∑ a ∈ (Finset.univ.erase (strand i)).erase (strandSucc i), F a := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ (strand i))]
  have hmem : strandSucc i ∈ Finset.univ.erase (strand i) :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ F hmem, add_assoc]

/-! ### 1. Elementary Braid Cocycle Operators and Block-Matrix Form -/

section ElementaryOperators

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Elementary forward braid cocycle map `M(g, β_i) : (Fin r → V) →ₗ[k] (Fin r → V)` sending
`v (strand i)` to `v (strandSucc i)`, `v (strandSucc i)` to
`rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -`
`rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i))`,
and fixing all other coordinates. -/
def ambientBraidGenMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) :
    (Fin r → V) →ₗ[k] (Fin r → V) where
  toFun v q :=
    if q = strand i then v (strandSucc i)
    else if q = strandSucc i then
      rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
        rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i))
    else v q
  map_add' u v := by
    ext q
    by_cases h₁ : q = strand i
    · subst h₁; simp
    · by_cases h₂ : q = strandSucc i
      · subst h₂
        simp only [Pi.add_apply, (strand_ne_strandSucc i).symm, ↓reduceIte, rightAct_add]
        abel
      · simp [h₁, h₂]
  map_smul' c v := by
    ext q
    by_cases h₁ : q = strand i
    · subst h₁; simp
    · by_cases h₂ : q = strandSucc i
      · subst h₂
        simp only [Pi.smul_apply, RingHom.id_apply, (strand_ne_strandSucc i).symm, ↓reduceIte,
          rightAct_smul, smul_add, smul_sub]
      · simp [h₁, h₂]

/-- Definitional coordinatewise formula for `ambientBraidGenMap`. -/
theorem ambientBraidGenMap_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) (q : Fin r) :
    ambientBraidGenMap g i v q =
      if q = strand i then v (strandSucc i)
      else if q = strandSucc i then
        rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
          rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i))
      else v q := rfl

/-- Evaluation of `ambientBraidGenMap g i v` at `strand i`. -/
@[simp, grind =]
theorem ambientBraidGenMap_strand (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenMap g i v (strand i) = v (strandSucc i) := by
  simp [ambientBraidGenMap_def]

/-- Evaluation of `ambientBraidGenMap g i v` at `strandSucc i`. -/
@[simp, grind =]
theorem ambientBraidGenMap_strandSucc (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenMap g i v (strandSucc i) =
      rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
        rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i)) := by
  simp [ambientBraidGenMap_def, (strand_ne_strandSucc i).symm]

/-- `ambientBraidGenMap g i` fixes every coordinate distinct from `strand i` and `strandSucc i`. -/
@[simp, grind =]
theorem ambientBraidGenMap_of_ne (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) {q : Fin r} (hq₁ : q ≠ strand i) (hq₂ : q ≠ strandSucc i) :
    ambientBraidGenMap g i v q = v q := by
  simp [ambientBraidGenMap_def, hq₁, hq₂]

/-- Elementary inverse braid cocycle map `M(g, β_i⁻¹) : (Fin r → V) →ₗ[k] (Fin r → V)`. -/
def ambientBraidGenInvMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) :
    (Fin r → V) →ₗ[k] (Fin r → V) where
  toFun v q :=
    if q = strand i then
      rightAct (g (strand i))⁻¹
        (v (strandSucc i) - v (strand i) + rightAct (g (strandSucc i)) (v (strand i)))
    else if q = strandSucc i then v (strand i)
    else v q
  map_add' u v := by
    ext q
    by_cases h₁ : q = strand i
    · subst h₁
      simp only [Pi.add_apply, ↓reduceIte, rightAct_add, rightAct_sub]
      abel
    · by_cases h₂ : q = strandSucc i
      · subst h₂; simp [(strand_ne_strandSucc i).symm]
      · simp [h₁, h₂]
  map_smul' c v := by
    ext q
    by_cases h₁ : q = strand i
    · subst h₁
      simp only [Pi.smul_apply, RingHom.id_apply, ↓reduceIte]
      rw [← smul_sub, rightAct_smul, ← smul_add, rightAct_smul]
    · by_cases h₂ : q = strandSucc i
      · subst h₂; simp [(strand_ne_strandSucc i).symm]
      · simp [h₁, h₂]

/-- Definitional coordinatewise formula for `ambientBraidGenInvMap`. -/
theorem ambientBraidGenInvMap_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) (q : Fin r) :
    ambientBraidGenInvMap g i v q =
      if q = strand i then
        rightAct (g (strand i))⁻¹
          (v (strandSucc i) - v (strand i) + rightAct (g (strandSucc i)) (v (strand i)))
      else if q = strandSucc i then v (strand i)
      else v q := rfl

/-- Evaluation of `ambientBraidGenInvMap g i v` at `strand i`. -/
@[simp, grind =]
theorem ambientBraidGenInvMap_strand (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenInvMap g i v (strand i) =
      rightAct (g (strand i))⁻¹
        (v (strandSucc i) - v (strand i) + rightAct (g (strandSucc i)) (v (strand i))) := by
  simp [ambientBraidGenInvMap_def]

/-- Evaluation of `ambientBraidGenInvMap g i v` at `strandSucc i`. -/
@[simp, grind =]
theorem ambientBraidGenInvMap_strandSucc (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenInvMap g i v (strandSucc i) = v (strand i) := by
  simp [ambientBraidGenInvMap_def, (strand_ne_strandSucc i).symm]

/-- `ambientBraidGenInvMap g i` fixes every coordinate distinct from `strand i` and
`strandSucc i`. -/
@[simp, grind =]
theorem ambientBraidGenInvMap_of_ne (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) {q : Fin r} (hq₁ : q ≠ strand i) (hq₂ : q ≠ strandSucc i) :
    ambientBraidGenInvMap g i v q = v q := by
  simp [ambientBraidGenInvMap_def, hq₁, hq₂]

/-- Left cancellation: `ambientBraidGenInvMap` on `hurwitzRightAction g (sigma i)` inverts
`ambientBraidGenMap g i`. -/
theorem ambientBraidGenInvMap_ambientBraidGenMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenInvMap (hurwitzRightAction g (sigma i)) i (ambientBraidGenMap g i v) = v := by
  ext q
  by_cases hq₁ : q = strand i
  · subst hq₁
    simp only [ambientBraidGenInvMap_strand, hurwitzRightAction_sigma_strand,
      hurwitzRightAction_sigma_strandSucc, ambientBraidGenMap_strandSucc,
      ambientBraidGenMap_strand]
    have hcan :
        rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
            rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i)) -
          v (strandSucc i) +
          rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i)) =
          rightAct (g (strandSucc i)) (v (strand i)) := by
      abel
    rw [hcan, rightAct_inv_self]
  · by_cases hq₂ : q = strandSucc i
    · subst hq₂; simp
    · simp [hq₁, hq₂]

/-- Right cancellation: `ambientBraidGenMap` on `hurwitzRightAction g (sigma i)⁻¹` inverts
`ambientBraidGenInvMap g i`. -/
theorem ambientBraidGenMap_ambientBraidGenInvMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidGenMap (hurwitzRightAction g (sigma i)⁻¹) i (ambientBraidGenInvMap g i v) = v := by
  ext q
  by_cases hq₁ : q = strand i
  · subst hq₁; simp
  · by_cases hq₂ : q = strandSucc i
    · subst hq₂
      simp only [ambientBraidGenMap_strandSucc, hurwitzRightAction_sigma_inv,
        hurwitzGenFun_strandSucc, hurwitzGenFun_strand, ambientBraidGenInvMap_strand,
        ambientBraidGenInvMap_strandSucc]
      have hconj : (g (strand i))⁻¹ * (g (strand i) * g (strandSucc i) * (g (strand i))⁻¹) *
          g (strand i) = g (strandSucc i) := by
        group
      rw [hconj, rightAct_self_inv]
      abel
    · simp [hq₁, hq₂]

end ElementaryOperators

section BlockMatrices

variable {r : ℕ} {m k : Type*} [Fintype m] [Ring k]

/-- Right multiplication of a block row vector `v : Fin r → (m → k)` by a block matrix
`B : Fin r → Fin r → Matrix m m k`. -/
def blockVecMul (v : Fin r → (m → k)) (B : Fin r → Fin r → Matrix m m k) :
    Fin r → (m → k) :=
  fun b ↦ ∑ a : Fin r, Matrix.vecMul (v a) (B a b)

/-- Definitional formula for `blockVecMul`. -/
theorem blockVecMul_def (v : Fin r → (m → k)) (B : Fin r → Fin r → Matrix m m k) (b : Fin r) :
    blockVecMul v B b = ∑ a : Fin r, Matrix.vecMul (v a) (B a b) := rfl

/-- Flattening a block matrix `B : Fin r → Fin r → Matrix m m k` into
`Matrix (Fin r × m) (Fin r × m) k`. -/
def flattenBlockMatrix (B : Fin r → Fin r → Matrix m m k) :
    Matrix (Fin r × m) (Fin r × m) k :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Flattened row-vector multiplication computes `Function.uncurry (blockVecMul v B)`. -/
theorem vecMul_flattenBlockMatrix (v : Fin r → (m → k)) (B : Fin r → Fin r → Matrix m m k) :
    Matrix.vecMul (Function.uncurry v) (flattenBlockMatrix B) =
      Function.uncurry (blockVecMul v B) := by
  ext ⟨b, y⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, flattenBlockMatrix,
    Matrix.of_apply, Function.uncurry_apply_pair, blockVecMul_def, Finset.sum_apply]

variable [DecidableEq m]

/-- Explicit `r × r` block matrix of `m × m` blocks representing `M(g, β_i)` for a tuple of
general linear matrices `G : Fin r → Matrix.GeneralLinearGroup m k`. -/
def blockBraidGenMatrix (G : Fin r → Matrix.GeneralLinearGroup m k) (i : Fin (r - 1)) :
    Fin r → Fin r → Matrix m m k := fun a b ↦
  if a = strand i then
    if b = strandSucc i then (G (strandSucc i) : Matrix m m k) else 0
  else if a = strandSucc i then
    if b = strand i then (1 : Matrix m m k)
    else if b = strandSucc i then
      (1 : Matrix m m k) -
        ((G (strandSucc i))⁻¹ * G (strand i) * G (strandSucc i) :
          Matrix.GeneralLinearGroup m k).val
    else 0
  else if a = b then (1 : Matrix m m k) else 0

/-- Definitional formula for `blockBraidGenMatrix`. -/
theorem blockBraidGenMatrix_def (G : Fin r → Matrix.GeneralLinearGroup m k) (i : Fin (r - 1))
    (a b : Fin r) :
    blockBraidGenMatrix G i a b =
      if a = strand i then
        if b = strandSucc i then (G (strandSucc i) : Matrix m m k) else 0
      else if a = strandSucc i then
        if b = strand i then (1 : Matrix m m k)
        else if b = strandSucc i then
          (1 : Matrix m m k) -
            ((G (strandSucc i))⁻¹ * G (strand i) * G (strandSucc i) :
              Matrix.GeneralLinearGroup m k).val
        else 0
      else if a = b then (1 : Matrix m m k) else 0 := rfl

private lemma sum_erase_two_diag_vecMul (i : Fin (r - 1)) (v : Fin r → (m → k))
    (B : Fin r → Fin r → Matrix m m k)
    (hdiag : ∀ a : Fin r, a ≠ strand i → a ≠ strandSucc i →
      ∀ b : Fin r, B a b = if a = b then 1 else 0) (b : Fin r) :
    (∑ a ∈ (Finset.univ.erase (strand i)).erase (strandSucc i), Matrix.vecMul (v a) (B a b)) =
      if b ≠ strand i ∧ b ≠ strandSucc i then v b else 0 := by
  have hterm :
      ∀ a ∈ (Finset.univ.erase (strand i)).erase (strandSucc i),
        Matrix.vecMul (v a) (B a b) = if a = b then v b else 0 := by
    intro a ha
    rw [Finset.mem_erase, Finset.mem_erase] at ha
    rw [hdiag a ha.2.1 ha.1 b]
    split_ifs with hab
    · subst hab; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hb₁ : b = strand i
  · subst hb₁; simp
  · by_cases hb₂ : b = strandSucc i
    · subst hb₂; simp [hb₁]
    · simp [hb₁, hb₂]

/-- `ambientBraidGenMap` on `(toRightGL ∘ G)` coincides with block row-vector multiplication
by `blockBraidGenMatrix G i`. -/
theorem ambientBraidGenMap_toRightGL (G : Fin r → Matrix.GeneralLinearGroup m k)
    (i : Fin (r - 1)) (v : Fin r → (m → k)) :
    ambientBraidGenMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) i v =
      blockVecMul v (blockBraidGenMatrix G i) := by
  ext b j
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [blockVecMul_def, sum_fin_erase_two i, sum_erase_two_diag_vecMul i v _ (fun a ha₁ ha₂ c ↦ by
    simp [blockBraidGenMatrix_def, ha₁, ha₂])]
  by_cases hb₁ : b = strand i
  · subst hb₁; simp [blockBraidGenMatrix_def, hne, hne.symm]
  · by_cases hb₂ : b = strandSucc i
    · subst hb₂
      simp only [blockBraidGenMatrix_def, ↓reduceIte, hne.symm, ne_eq, not_true_eq_false,
        and_false, ambientBraidGenMap_strandSucc, Function.comp_apply, rightAct_toRightGL,
        Matrix.vecMul_sub, Matrix.vecMul_one, ← map_inv, ← map_mul, Pi.sub_apply, Pi.add_apply,
        Pi.zero_apply]
      abel
    · simp [blockBraidGenMatrix_def, hb₁, hb₂]

/-- Explicit `r × r` block matrix of `m × m` blocks representing `M(g, β_i⁻¹)` for a tuple of
general linear matrices `G : Fin r → Matrix.GeneralLinearGroup m k`. -/
def blockBraidGenInvMatrix (G : Fin r → Matrix.GeneralLinearGroup m k) (i : Fin (r - 1)) :
    Fin r → Fin r → Matrix m m k := fun a b ↦
  if a = strand i then
    if b = strand i then
      ((G (strandSucc i) : Matrix m m k) - 1) *
        ((G (strand i))⁻¹ : Matrix.GeneralLinearGroup m k).val
    else if b = strandSucc i then (1 : Matrix m m k)
    else 0
  else if a = strandSucc i then
    if b = strand i then ((G (strand i))⁻¹ : Matrix.GeneralLinearGroup m k).val else 0
  else if a = b then (1 : Matrix m m k) else 0

/-- Definitional formula for `blockBraidGenInvMatrix`. -/
theorem blockBraidGenInvMatrix_def (G : Fin r → Matrix.GeneralLinearGroup m k) (i : Fin (r - 1))
    (a b : Fin r) :
    blockBraidGenInvMatrix G i a b =
      if a = strand i then
        if b = strand i then
          ((G (strandSucc i) : Matrix m m k) - 1) *
            ((G (strand i))⁻¹ : Matrix.GeneralLinearGroup m k).val
        else if b = strandSucc i then (1 : Matrix m m k)
        else 0
      else if a = strandSucc i then
        if b = strand i then ((G (strand i))⁻¹ : Matrix.GeneralLinearGroup m k).val else 0
      else if a = b then (1 : Matrix m m k) else 0 := rfl

/-- `ambientBraidGenInvMap` on `(toRightGL ∘ G)` coincides with block row-vector multiplication
by `blockBraidGenInvMatrix G i`. -/
theorem ambientBraidGenInvMap_toRightGL (G : Fin r → Matrix.GeneralLinearGroup m k)
    (i : Fin (r - 1)) (v : Fin r → (m → k)) :
    ambientBraidGenInvMap (Matrix.GeneralLinearGroup.toRightGL ∘ G) i v =
      blockVecMul v (blockBraidGenInvMatrix G i) := by
  ext b j
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  rw [blockVecMul_def, sum_fin_erase_two i, sum_erase_two_diag_vecMul i v _ (fun a ha₁ ha₂ c ↦ by
    simp [blockBraidGenInvMatrix_def, ha₁, ha₂])]
  by_cases hb₁ : b = strand i
  · subst hb₁
    simp only [blockBraidGenInvMatrix_def, ↓reduceIte, hne.symm, ne_eq, not_true_eq_false,
      false_and, ambientBraidGenInvMap_strand, Function.comp_apply, ← map_inv,
      rightAct_toRightGL, Matrix.sub_mul, Matrix.one_mul, Matrix.vecMul_sub, Matrix.add_vecMul,
      Matrix.sub_vecMul, Matrix.vecMul_vecMul, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    abel
  · by_cases hb₂ : b = strandSucc i
    · subst hb₂; simp [blockBraidGenInvMatrix_def, hne.symm]
    · simp [blockBraidGenInvMatrix_def, hb₁, hb₂]

end BlockMatrices

/-! ### 2. Cocycle Action of the Braid Group on Tuple-Vector Pairs -/

section BraidCocycleAction

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- Elementary permutation of `(Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)` corresponding to
generator `sigma i` under the right Hurwitz action and `ambientBraidGenMap`. -/
def ambientBraidGenPerm (i : Fin (r - 1)) :
    Equiv.Perm ((Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)) where
  toFun p := (hurwitzRightAction p.1 (sigma i), ambientBraidGenMap p.1 i p.2)
  invFun p := (hurwitzRightAction p.1 (sigma i)⁻¹, ambientBraidGenInvMap p.1 i p.2)
  left_inv p := Prod.ext (hurwitzRightAction_inv_cancel p.1 (sigma i))
    (ambientBraidGenInvMap_ambientBraidGenMap p.1 i p.2)
  right_inv p := Prod.ext (hurwitzRightAction_cancel_inv p.1 (sigma i))
    (ambientBraidGenMap_ambientBraidGenInvMap p.1 i p.2)

/-- Applying `ambientBraidGenPerm i` acts by
`(hurwitzRightAction · (sigma i), ambientBraidGenMap)`. -/
@[simp, grind =]
theorem ambientBraidGenPerm_apply (i : Fin (r - 1))
    (p : (Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)) :
    ambientBraidGenPerm i p = (hurwitzRightAction p.1 (sigma i), ambientBraidGenMap p.1 i p.2) :=
  rfl

/-- Applying `(ambientBraidGenPerm i).symm` acts by
`(hurwitzRightAction · (sigma i)⁻¹, ambientBraidGenInvMap)`. -/
@[simp, grind =]
theorem ambientBraidGenPerm_symm_apply (i : Fin (r - 1))
    (p : (Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)) :
    (ambientBraidGenPerm i).symm p =
      (hurwitzRightAction p.1 (sigma i)⁻¹, ambientBraidGenInvMap p.1 i p.2) :=
  rfl

/-- Elementary braid generators with `|i - j| ≥ 2` commute under `ambientBraidGenPerm`. -/
theorem ambientBraidGenPerm_comm {i j : Fin (r - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) i) *
        MulOpposite.op (ambientBraidGenPerm j) =
      MulOpposite.op (ambientBraidGenPerm j) *
        MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) i) := by
  apply MulOpposite.unop_injective
  have hnodup := nodup_strand_strandSucc_strand_strandSucc h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    and_true, not_or] at hnodup
  rcases hnodup with ⟨⟨_, hil_jl, hil_jr⟩, ⟨hir_jl, hir_jr⟩, _⟩
  ext p
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply,
      ambientBraidGenPerm_apply, hurwitzRightAction_mul, sigma_mul_sigma_comm h]
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply,
      ambientBraidGenPerm_apply]
    rename_i q
    have hi_jl : hurwitzRightAction p.1 (sigma i) (strand j) = p.1 (strand j) :=
      hurwitzRightAction_sigma_of_ne i p.1 (Ne.symm hil_jl) (Ne.symm hir_jl)
    have hi_jr : hurwitzRightAction p.1 (sigma i) (strandSucc j) = p.1 (strandSucc j) :=
      hurwitzRightAction_sigma_of_ne i p.1 (Ne.symm hil_jr) (Ne.symm hir_jr)
    have hj_il : hurwitzRightAction p.1 (sigma j) (strand i) = p.1 (strand i) :=
      hurwitzRightAction_sigma_of_ne j p.1 hil_jl hil_jr
    have hj_ir : hurwitzRightAction p.1 (sigma j) (strandSucc i) = p.1 (strandSucc i) :=
      hurwitzRightAction_sigma_of_ne j p.1 hir_jl hir_jr
    by_cases hqi : q = strand i
    · subst hqi
      simp [hil_jl, hil_jr, hir_jl, hir_jr]
    · by_cases hqi1 : q = strandSucc i
      · subst hqi1
        simp only [ambientBraidGenMap_strandSucc, ambientBraidGenMap_of_ne _ j _ hir_jl hir_jr]
        rw [hurwitzRightAction_sigma_of_ne j p.1 hil_jl hil_jr,
          hurwitzRightAction_sigma_of_ne j p.1 hir_jl hir_jr,
          ambientBraidGenMap_of_ne _ j _ hil_jl hil_jr]
      · by_cases hqj : q = strand j
        · subst hqj
          simp [Ne.symm hil_jl, Ne.symm hil_jr, Ne.symm hir_jl, Ne.symm hir_jr]
        · by_cases hqj1 : q = strandSucc j
          · subst hqj1
            simp only [ambientBraidGenMap_strandSucc,
              ambientBraidGenMap_of_ne _ i _ (Ne.symm hil_jr) (Ne.symm hir_jr)]
            rw [hurwitzRightAction_sigma_of_ne i p.1 (Ne.symm hil_jl) (Ne.symm hir_jl),
              hurwitzRightAction_sigma_of_ne i p.1 (Ne.symm hil_jr) (Ne.symm hir_jr),
              ambientBraidGenMap_of_ne _ i _ (Ne.symm hil_jl) (Ne.symm hir_jl)]
          · simp [hqi, hqi1, hqj, hqj1]

private theorem ambientBraidGenPerm_braid_of_succ {i j : Fin (r - 1)}
    (hij : (i : ℕ) + 1 = j) :
    MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) i) *
        MulOpposite.op (ambientBraidGenPerm j) *
        MulOpposite.op (ambientBraidGenPerm i) =
      MulOpposite.op (ambientBraidGenPerm j) *
        MulOpposite.op (ambientBraidGenPerm i) *
        MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) j) := by
  apply MulOpposite.unop_injective
  have hij_ne : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
  have hmid : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hil_jl : strand i ≠ strand j := hmid ▸ strand_ne_strandSucc i
  have hil_jr : strand i ≠ strandSucc j := strand_ne_strandSucc_of_succ hij
  have hir_jr : strandSucc i ≠ strandSucc j := strandSucc_ne_strandSucc hij_ne
  ext p
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply,
      ambientBraidGenPerm_apply, hurwitzRightAction_mul]
    rw [sigma_braid (Or.inl hij)]
  · simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Equiv.Perm.mul_apply,
      ambientBraidGenPerm_apply]
    rename_i q
    set g := p.1
    set v := p.2
    have hi_c : hurwitzRightAction g (sigma i) (strandSucc j) = g (strandSucc j) :=
      hurwitzRightAction_sigma_of_ne i g hil_jr.symm hir_jr.symm
    have hj_a : hurwitzRightAction g (sigma j) (strand i) = g (strand i) :=
      hurwitzRightAction_sigma_of_ne j g hil_jl hil_jr
    have hj_b : hurwitzRightAction g (sigma j) (strandSucc i) = g (strandSucc j) := by
      rw [← hmid, hurwitzRightAction_sigma_strand]
    have hj_c : hurwitzRightAction g (sigma j) (strandSucc j) =
        (g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j) := by
      simp [hmid]
    have hij_a : hurwitzRightAction (hurwitzRightAction g (sigma i)) (sigma j) (strand i) =
        g (strandSucc i) := by
      rw [hurwitzRightAction_sigma_of_ne j _ hil_jl hil_jr, hurwitzRightAction_sigma_strand]
    have hij_b : hurwitzRightAction (hurwitzRightAction g (sigma i)) (sigma j) (strandSucc i) =
        g (strandSucc j) := by
      rw [← hmid, hurwitzRightAction_sigma_strand, hi_c]
    have hij_c : hurwitzRightAction (hurwitzRightAction g (sigma i)) (sigma j) (strandSucc j) =
        (g (strandSucc j))⁻¹ * ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) *
          g (strandSucc j) := by
      rw [← hmid, hurwitzRightAction_sigma_strandSucc, hmid, hurwitzRightAction_sigma_strandSucc,
        hi_c]
    have hji_b : hurwitzRightAction (hurwitzRightAction g (sigma j)) (sigma i) (strandSucc i) =
        (g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc j) := by
      rw [hurwitzRightAction_sigma_strandSucc, hj_a, hj_b]
    have hji_c : hurwitzRightAction (hurwitzRightAction g (sigma j)) (sigma i) (strandSucc j) =
        (g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j) := by
      rw [hurwitzRightAction_sigma_of_ne i _ hil_jr.symm hir_jr.symm, hj_c]
    have hj_s (g' : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v' : Fin r → V) :
        ambientBraidGenMap g' j v' (strandSucc i) = v' (strandSucc j) := by
      rw [← hmid, ambientBraidGenMap_strand]
    have hj_ss (g' : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v' : Fin r → V) :
        ambientBraidGenMap g' j v' (strandSucc j) =
          rightAct (g' (strandSucc j)) (v' (strandSucc i)) + v' (strandSucc j) -
            rightAct ((g' (strandSucc j))⁻¹ * g' (strandSucc i) * g' (strandSucc j))
              (v' (strandSucc j)) := by
      rw [← hmid, ambientBraidGenMap_strandSucc]
    have hj_ne_i (g' : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v' : Fin r → V) :
        ambientBraidGenMap g' j v' (strand i) = v' (strand i) :=
      ambientBraidGenMap_of_ne g' j v' hil_jl hil_jr
    have hi_ne_j2 (g' : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (v' : Fin r → V) :
        ambientBraidGenMap g' i v' (strandSucc j) = v' (strandSucc j) :=
      ambientBraidGenMap_of_ne g' i v' hil_jr.symm hir_jr.symm
    by_cases hq₀ : q = strand i
    · subst hq₀
      simp [ambientBraidGenMap_strand, hj_s, hj_ne_i, hi_ne_j2]
    · by_cases hq₁ : q = strandSucc i
      · subst hq₁
        simp only [ambientBraidGenMap_strandSucc, ambientBraidGenMap_strand, hj_s, hj_ne_i,
          hi_ne_j2, hij_a, hij_b, hmid]
      · by_cases hq₂ : q = strandSucc j
        · subst hq₂
          simp only [hi_ne_j2, hj_ss, ambientBraidGenMap_strandSucc, hj_s, hj_ne_i, hj_a, hj_b,
            hi_c, hji_b, hji_c, hurwitzRightAction_sigma_strandSucc, rightAct_add, rightAct_sub,
            ← rightAct_mul]
          have hg1 : ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) * g (strandSucc j) =
              (g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i) * g (strandSucc j) := by
            group
          have hg2 : (g (strandSucc j))⁻¹ * ((g (strandSucc i))⁻¹ * g (strand i) *
              g (strandSucc i)) * g (strandSucc j) = (g (strandSucc j))⁻¹ * (g (strandSucc i))⁻¹ *
              g (strand i) * g (strandSucc i) * g (strandSucc j) := by group
          have hg3 : g (strandSucc j) * ((g (strandSucc j))⁻¹ * g (strandSucc i) *
              g (strandSucc j)) = g (strandSucc i) * g (strandSucc j) := by group
          have hg4 : ((g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc j)) *
              ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j)) =
              (g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc i) * g (strandSucc j) := by group
          have hg5 : g (strandSucc j) * (((g (strandSucc j))⁻¹ * g (strandSucc i) *
              g (strandSucc j))⁻¹ * ((g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc j)) *
              ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j))) =
              (g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i) * g (strandSucc j) := by group
          have hg6 : ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j)) *
              (((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j))⁻¹ *
                ((g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc j)) *
                ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j))) =
              (g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc i) * g (strandSucc j) := by group
          have hg7 : ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j))⁻¹ *
              ((g (strandSucc j))⁻¹ * g (strand i) * g (strandSucc j)) *
              ((g (strandSucc j))⁻¹ * g (strandSucc i) * g (strandSucc j)) =
              (g (strandSucc j))⁻¹ * (g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i) *
                g (strandSucc j) := by group
          rw [hg1, hg2, hg3, hg4, hg5, hg6, hg7]; abel
        · have hqj : q ≠ strand j := hmid ▸ hq₁; simp [hq₀, hq₁, hqj, hq₂]

/-- Adjacent elementary braid generators satisfy the Artin braid relation under
`ambientBraidGenPerm`. -/
theorem ambientBraidGenPerm_braid {i j : Fin (r - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) i) *
        MulOpposite.op (ambientBraidGenPerm j) *
        MulOpposite.op (ambientBraidGenPerm i) =
      MulOpposite.op (ambientBraidGenPerm j) *
        MulOpposite.op (ambientBraidGenPerm i) *
        MulOpposite.op (ambientBraidGenPerm (V := V) (k := k) j) := by
  rcases h with h | h
  · exact ambientBraidGenPerm_braid_of_succ h
  · exact (ambientBraidGenPerm_braid_of_succ h).symm

variable (r k V) in
/-- The braid cocycle group homomorphism
`BraidGroup r →* (Equiv.Perm ((Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)))ᵐᵒᵖ`
sending each elementary braid `sigma i` to `MulOpposite.op (ambientBraidGenPerm i)`. -/
def ambientBraidRightHom :
    BraidGroup r →* (Equiv.Perm ((Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)))ᵐᵒᵖ :=
  lift (fun i ↦ MulOpposite.op (ambientBraidGenPerm i))
    (fun h ↦ ambientBraidGenPerm_comm h)
    (fun h ↦ ambientBraidGenPerm_braid h)

/-- Definitional formula for `ambientBraidRightHom`. -/
theorem ambientBraidRightHom_def :
    ambientBraidRightHom r k V =
      lift (fun i ↦ MulOpposite.op (ambientBraidGenPerm i))
        (fun h ↦ ambientBraidGenPerm_comm h)
        (fun h ↦ ambientBraidGenPerm_braid h) := rfl

/-- Evaluating `ambientBraidRightHom` on `sigma i` yields
`MulOpposite.op (ambientBraidGenPerm i)`. -/
@[simp, grind =]
theorem ambientBraidRightHom_sigma (i : Fin (r - 1)) :
    ambientBraidRightHom r k V (sigma i) = MulOpposite.op (ambientBraidGenPerm i) := by
  rw [ambientBraidRightHom_def, lift_sigma]

/-- First coordinate of `(ambientBraidRightHom r k V b).unop p` equals
`hurwitzRightAction p.1 b`. -/
theorem fst_ambientBraidRightHom (b : BraidGroup r)
    (p : (Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) × (Fin r → V)) :
    ((ambientBraidRightHom r k V b).unop p).1 = hurwitzRightAction p.1 b := by
  revert p
  induction b using sigma_induction_on with
  | sigma i => intro p; simp [ambientBraidRightHom_sigma]
  | one => intro p; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro p
    simp only [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    rw [hb₂, hb₁, hurwitzRightAction_mul]
  | inv b hb =>
    intro p
    have hcan : ((ambientBraidRightHom r k V b).unop
        ((ambientBraidRightHom r k V b⁻¹).unop p)).1 = p.1 := by
      rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
        MulOpposite.unop_one, Equiv.Perm.one_apply]
    rw [hb] at hcan
    have hact := congrArg (fun t ↦ hurwitzRightAction t b⁻¹) hcan
    rw [hurwitzRightAction_inv_cancel] at hact
    exact hact

/-- Cocycle multiplicativity on the second coordinate of `ambientBraidRightHom`. -/
theorem snd_ambientBraidRightHom_mul (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b₁ b₂ : BraidGroup r)
    (v : Fin r → V) :
    ((ambientBraidRightHom r k V (b₁ * b₂)).unop (g, v)).2 =
      ((ambientBraidRightHom r k V b₂).unop
        (hurwitzRightAction g b₁, ((ambientBraidRightHom r k V b₁).unop (g, v)).2)).2 := by
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
  have hp : (ambientBraidRightHom r k V b₁).unop (g, v) =
      (hurwitzRightAction g b₁, ((ambientBraidRightHom r k V b₁).unop (g, v)).2) :=
    Prod.ext (fst_ambientBraidRightHom b₁ (g, v)) rfl
  rw [hp]

/-- Left cancellation on the second coordinate of `ambientBraidRightHom`. -/
theorem snd_ambientBraidRightHom_inv_cancel (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : Fin r → V) :
    ((ambientBraidRightHom r k V b⁻¹).unop
      (hurwitzRightAction g b, ((ambientBraidRightHom r k V b).unop (g, v)).2)).2 = v := by
  rw [← snd_ambientBraidRightHom_mul, mul_inv_cancel, map_one, MulOpposite.unop_one,
    Equiv.Perm.one_apply]

/-- Right cancellation on the second coordinate of `ambientBraidRightHom`. -/
theorem snd_ambientBraidRightHom_cancel_inv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : Fin r → V) :
    ((ambientBraidRightHom r k V b).unop
      (hurwitzRightAction g b⁻¹, ((ambientBraidRightHom r k V b⁻¹).unop (g, v)).2)).2 = v := by
  rw [← snd_ambientBraidRightHom_mul, inv_mul_cancel, map_one, MulOpposite.unop_one,
    Equiv.Perm.one_apply]

/-- Additivity of the second coordinate of `ambientBraidRightHom` in the vector argument. -/
theorem snd_ambientBraidRightHom_add (b : BraidGroup r) (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (u v : Fin r → V) :
    ((ambientBraidRightHom r k V b).unop (g, u + v)).2 =
      ((ambientBraidRightHom r k V b).unop (g, u)).2 +
        ((ambientBraidRightHom r k V b).unop (g, v)).2 := by
  revert g u v
  induction b using sigma_induction_on with
  | sigma i => intro g u v; simp
  | one => intro g u v; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g u v
    rw [snd_ambientBraidRightHom_mul, snd_ambientBraidRightHom_mul,
      snd_ambientBraidRightHom_mul, hb₁, hb₂]
  | inv b hb =>
    intro g u v
    have heq :
        (ambientBraidRightHom r k V b⁻¹).unop (g, u + v) =
          (hurwitzRightAction g b⁻¹,
            ((ambientBraidRightHom r k V b⁻¹).unop (g, u)).2 +
              ((ambientBraidRightHom r k V b⁻¹).unop (g, v)).2) := by
      apply ((ambientBraidRightHom r k V b).unop).injective
      refine Prod.ext ?_ ?_
      · rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
          MulOpposite.unop_one, Equiv.Perm.one_apply, fst_ambientBraidRightHom,
          hurwitzRightAction_cancel_inv]
      · rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
          MulOpposite.unop_one, Equiv.Perm.one_apply]
        dsimp only
        rw [hb, snd_ambientBraidRightHom_cancel_inv, snd_ambientBraidRightHom_cancel_inv]
    exact congrArg Prod.snd heq

/-- `k`-homogeneity of the second coordinate of `ambientBraidRightHom` in the vector argument. -/
theorem snd_ambientBraidRightHom_smul (b : BraidGroup r) (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (c : k) (v : Fin r → V) :
    ((ambientBraidRightHom r k V b).unop (g, c • v)).2 =
      c • ((ambientBraidRightHom r k V b).unop (g, v)).2 := by
  revert g c v
  induction b using sigma_induction_on with
  | sigma i => intro g c v; simp
  | one => intro g c v; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g c v
    rw [snd_ambientBraidRightHom_mul, snd_ambientBraidRightHom_mul, hb₁, hb₂]
  | inv b hb =>
    intro g c v
    have heq :
        (ambientBraidRightHom r k V b⁻¹).unop (g, c • v) =
          (hurwitzRightAction g b⁻¹,
            c • ((ambientBraidRightHom r k V b⁻¹).unop (g, v)).2) := by
      apply ((ambientBraidRightHom r k V b).unop).injective
      refine Prod.ext ?_ ?_
      · rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
          MulOpposite.unop_one, Equiv.Perm.one_apply, fst_ambientBraidRightHom,
          hurwitzRightAction_cancel_inv]
      · rw [← Equiv.Perm.mul_apply, ← MulOpposite.unop_mul, ← map_mul, inv_mul_cancel, map_one,
          MulOpposite.unop_one, Equiv.Perm.one_apply]
        dsimp only
        rw [hb, snd_ambientBraidRightHom_cancel_inv]
    exact congrArg Prod.snd heq

/-- Extracted linear equivalence `ambientBraidEquiv g b : (Fin r → V) ≃ₗ[k] (Fin r → V)`
associated to `g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ` and `b : BraidGroup r`. -/
def ambientBraidEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    (Fin r → V) ≃ₗ[k] (Fin r → V) where
  toFun v := ((ambientBraidRightHom r k V b).unop (g, v)).2
  map_add' := snd_ambientBraidRightHom_add b g
  map_smul' := snd_ambientBraidRightHom_smul b g
  invFun v := ((ambientBraidRightHom r k V b⁻¹).unop (hurwitzRightAction g b, v)).2
  left_inv := snd_ambientBraidRightHom_inv_cancel g b
  right_inv v := by
    have h := snd_ambientBraidRightHom_cancel_inv (hurwitzRightAction g b) b v
    rwa [hurwitzRightAction_inv_cancel] at h

/-- Applying `ambientBraidEquiv g b` evaluates the second component of
`(ambientBraidRightHom r k V b).unop (g, v)`. -/
theorem ambientBraidEquiv_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) (v : Fin r → V) :
    ambientBraidEquiv g b v = ((ambientBraidRightHom r k V b).unop (g, v)).2 := rfl

/-- Applying `(ambientBraidEquiv g b).symm` equals
`ambientBraidEquiv (hurwitzRightAction g b) b⁻¹`. -/
theorem ambientBraidEquiv_symm (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    (ambientBraidEquiv g b).symm = ambientBraidEquiv (hurwitzRightAction g b) b⁻¹ := by
  ext v q
  rfl

/-- `ambientBraidEquiv g 1` is the identity equivalence. -/
@[simp, grind =]
theorem ambientBraidEquiv_one (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    ambientBraidEquiv g 1 = LinearEquiv.refl k (Fin r → V) := by
  ext v q
  simp [ambientBraidEquiv_def]

/-- Evaluation of `ambientBraidEquiv g (sigma i)` agrees with `ambientBraidGenMap g i`. -/
@[simp, grind =]
theorem ambientBraidEquiv_sigma (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) (v : Fin r → V) :
    ambientBraidEquiv g (sigma i) v = ambientBraidGenMap g i v := by
  simp [ambientBraidEquiv_def]

/-- Evaluation of `ambientBraidEquiv g (sigma i)⁻¹` agrees with `ambientBraidGenInvMap g i`. -/
@[simp, grind =]
theorem ambientBraidEquiv_sigma_inv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    ambientBraidEquiv g (sigma i)⁻¹ v = ambientBraidGenInvMap g i v := by
  rw [ambientBraidEquiv_def, map_inv, MulOpposite.unop_inv, ambientBraidRightHom_sigma,
    MulOpposite.unop_op, Equiv.Perm.inv_def, ambientBraidGenPerm_symm_apply]

/-- Cocycle rule for `ambientBraidEquiv`:
`ambientBraidEquiv g (b₁ * b₂)` equals
`(ambientBraidEquiv g b₁).trans (ambientBraidEquiv (hurwitzRightAction g b₁) b₂)`. -/
theorem ambientBraidEquiv_mul (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b₁ b₂ : BraidGroup r) :
    ambientBraidEquiv g (b₁ * b₂) =
      (ambientBraidEquiv g b₁).trans (ambientBraidEquiv (hurwitzRightAction g b₁) b₂) := by
  ext v q
  exact congrFun (snd_ambientBraidRightHom_mul g b₁ b₂ v) q

end BraidCocycleAction

/-! ### 3. Preservation of Parabolic Modules and Induced Action on `ParabolicQuotient` -/

section ParabolicPreservation

variable {r : ℕ} {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

private theorem suffixProd_hurwitzRightAction_sigma_of_ge (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (i : Fin (r - 1)) {q : Fin r} (hq : i.1 + 1 ≤ q.1) :
    suffixProd (hurwitzRightAction g (sigma i)) q = suffixProd g q := by
  rw [suffixProd_def, suffixProd_def]
  congr 1
  refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
  simp only [List.getElem_drop, List.getElem_ofFn]
  refine hurwitzRightAction_sigma_of_ne i g ?_ ?_ <;>
    simp [Fin.ext_iff, val_strand, val_strandSucc] <;> omega

private theorem suffixProd_hurwitzRightAction_sigma_strand (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (i : Fin (r - 1)) :
    suffixProd (hurwitzRightAction g (sigma i)) (strand i) =
      ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) *
        suffixProd g (strandSucc i) := by
  have hi : (strand i).1 + 1 < r := by
    simpa [val_strand] using (strandSucc i).isLt
  have hsucc : (⟨(strand i).1 + 1, hi⟩ : Fin r) = strandSucc i := by
    ext; simp
  rw [← mul_suffixProd_succ _ (strand i) hi, hsucc, hurwitzRightAction_sigma_strandSucc,
    suffixProd_hurwitzRightAction_sigma_of_ge g i (by simp)]

private theorem suffixProd_hurwitzRightAction_sigma_of_lt (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (i : Fin (r - 1)) :
    ∀ (d : ℕ) {q : Fin r}, q.1 < i.1 → i.1 - q.1 = d →
      suffixProd (hurwitzRightAction g (sigma i)) q = suffixProd g q
  | 0, q, hq, hd => by omega
  | d + 1, q, hq, hd => by
    have hq1 : q.1 + 1 < r := by have := (strand i).isLt; omega
    let q' : Fin r := ⟨q.1 + 1, hq1⟩
    have hq'val : q'.1 = q.1 + 1 := rfl
    rw [← mul_suffixProd_succ _ q hq1, ← mul_suffixProd_succ g q hq1]
    change hurwitzRightAction g (sigma i) q' * suffixProd (hurwitzRightAction g (sigma i)) q' =
      g q' * suffixProd g q'
    by_cases hqi : q'.1 = i.1
    · have hq'_eq : q' = strand i := Fin.ext (by simpa [q'] using hqi)
      rw [hq'_eq, hurwitzRightAction_sigma_strand, suffixProd_hurwitzRightAction_sigma_strand]
      have hi : (strand i).1 + 1 < r := by
        simpa [val_strand] using (strandSucc i).isLt
      have hsucc : (⟨(strand i).1 + 1, hi⟩ : Fin r) = strandSucc i := by
        ext; simp
      rw [← mul_suffixProd_succ g (strand i) hi, hsucc]
      group
    · have hq'_lt : q'.1 < i.1 := by omega
      have hne1 : q' ≠ strand i := Fin.ne_of_val_ne (by simp [hq'val]; omega)
      have hne2 : q' ≠ strandSucc i := Fin.ne_of_val_ne (by simp [hq'val]; omega)
      rw [hurwitzRightAction_sigma_of_ne i g hne1 hne2,
        suffixProd_hurwitzRightAction_sigma_of_lt g i d hq'_lt (by omega)]

private theorem cocycleSum_ambientBraidGenMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (v : Fin r → V) :
    cocycleSum (hurwitzRightAction g (sigma i)) (ambientBraidGenMap g i v) = cocycleSum g v := by
  rw [cocycleSum_def, cocycleSum_def, sum_fin_erase_two i, sum_fin_erase_two i]
  have hrest :
      (∑ q ∈ (Finset.univ.erase (strand i)).erase (strandSucc i),
        rightAct (suffixProd (hurwitzRightAction g (sigma i)) q) (ambientBraidGenMap g i v q)) =
        ∑ q ∈ (Finset.univ.erase (strand i)).erase (strandSucc i),
          rightAct (suffixProd g q) (v q) := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hq
    rcases hq with ⟨hq₂, hq₁, _⟩
    rw [ambientBraidGenMap_of_ne g i v hq₁ hq₂]
    have hval1 : q.1 ≠ i.1 := fun h ↦ hq₁ (Fin.ext (by simpa using h))
    have hval2 : q.1 ≠ i.1 + 1 := fun h ↦ hq₂ (Fin.ext (by simpa using h))
    rcases Nat.lt_or_gt_of_ne hval1 with hlt | hgt
    · rw [suffixProd_hurwitzRightAction_sigma_of_lt g i (i.1 - q.1) hlt rfl]
    · rw [suffixProd_hurwitzRightAction_sigma_of_ge g i (by omega)]
  rw [hrest]
  congr 1
  rw [ambientBraidGenMap_strand, ambientBraidGenMap_strandSucc,
    suffixProd_hurwitzRightAction_sigma_strand,
    suffixProd_hurwitzRightAction_sigma_of_ge g i (by simp), rightAct_sub, rightAct_add,
    ← rightAct_mul, ← rightAct_mul]
  have hi : (strand i).1 + 1 < r := by simpa [val_strand] using (strandSucc i).isLt
  have hsucc : (⟨(strand i).1 + 1, hi⟩ : Fin r) = strandSucc i := by ext; simp
  rw [← mul_suffixProd_succ g (strand i) hi, hsucc]
  abel

/-- `ambientBraidEquiv g b` preserves `cocycleSum`. -/
@[simp, grind =]
theorem cocycleSum_ambientBraidEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r)
    (v : Fin r → V) :
    cocycleSum (hurwitzRightAction g b) (ambientBraidEquiv g b v) = cocycleSum g v := by
  revert g v
  induction b using sigma_induction_on with
  | sigma i =>
    intro g v
    rw [ambientBraidEquiv_sigma, cocycleSum_ambientBraidGenMap]
  | one => intro g v; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g v
    rw [ambientBraidEquiv_mul, LinearEquiv.trans_apply, ← hurwitzRightAction_mul, hb₂, hb₁]
  | inv b hb =>
    intro g v
    have h := hb (hurwitzRightAction g b⁻¹) (ambientBraidEquiv g b⁻¹ v)
    rw [hurwitzRightAction_cancel_inv, ← LinearEquiv.trans_apply, ← ambientBraidEquiv_mul,
      inv_mul_cancel, ambientBraidEquiv_one, LinearEquiv.refl_apply] at h
    exact h.symm

private theorem ambientBraidGenMap_mem_parabolicImageSubmodule_iff
    (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1)) (v : Fin r → V) :
    ambientBraidGenMap g i v ∈ parabolicImageSubmodule (hurwitzRightAction g (sigma i)) ↔
      v ∈ parabolicImageSubmodule g := by
  simp only [mem_parabolicImageSubmodule, LinearMap.mem_range, LinearMap.sub_apply,
    LinearEquiv.coe_coe, LinearMap.id_apply]
  constructor
  · intro h q
    by_cases hq₁ : q = strand i
    · subst hq₁
      rcases h (strandSucc i) with ⟨u, hu⟩
      rw [hurwitzRightAction_sigma_strandSucc, ambientBraidGenMap_strandSucc] at hu
      change rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) u - u =
        rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
          rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i)) at hu
      have hre :
          rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i))
              (u + v (strandSucc i)) - (u + v (strandSucc i)) =
            rightAct (g (strandSucc i)) (v (strand i)) := by
        rw [rightAct_add]
        have hsub :
            rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) u +
                rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i))
                  (v (strandSucc i)) - (u + v (strandSucc i)) =
              (rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) u - u) +
                rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i))
                  (v (strandSucc i)) - v (strandSucc i) := by
          abel
        rw [hsub, hu]
        abel
      refine ⟨rightAct (g (strandSucc i))⁻¹ (u + v (strandSucc i)), ?_⟩
      change rightAct (g (strand i)) (rightAct (g (strandSucc i))⁻¹ (u + v (strandSucc i))) -
        rightAct (g (strandSucc i))⁻¹ (u + v (strandSucc i)) = v (strand i)
      have hact := congrArg (rightAct (g (strandSucc i))⁻¹) hre
      rw [rightAct_sub, ← rightAct_mul, ← rightAct_mul, mul_inv_cancel, rightAct_one] at hact
      have hconj : (g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i) *
          (g (strandSucc i))⁻¹ = (g (strandSucc i))⁻¹ * g (strand i) := by
        group
      rw [hconj, rightAct_mul] at hact
      exact hact
    · by_cases hq₂ : q = strandSucc i
      · subst hq₂
        rcases h (strand i) with ⟨u, hu⟩
        rw [hurwitzRightAction_sigma_strand, ambientBraidGenMap_strand] at hu
        exact ⟨u, hu⟩
      · have hq := h q
        rwa [hurwitzRightAction_sigma_of_ne i g hq₁ hq₂,
          ambientBraidGenMap_of_ne g i v hq₁ hq₂] at hq
  · intro h q
    by_cases hq₁ : q = strand i
    · subst hq₁
      rcases h (strandSucc i) with ⟨u, hu⟩
      rw [hurwitzRightAction_sigma_strand, ambientBraidGenMap_strand]
      exact ⟨u, hu⟩
    · by_cases hq₂ : q = strandSucc i
      · subst hq₂
        rcases h (strand i) with ⟨u, hu⟩
        change rightAct (g (strand i)) u - u = v (strand i) at hu
        rw [hurwitzRightAction_sigma_strandSucc, ambientBraidGenMap_strandSucc]
        refine ⟨rightAct (g (strandSucc i)) u - v (strandSucc i), ?_⟩
        change rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i))
            (rightAct (g (strandSucc i)) u - v (strandSucc i)) -
            (rightAct (g (strandSucc i)) u - v (strandSucc i)) =
          rightAct (g (strandSucc i)) (v (strand i)) + v (strandSucc i) -
            rightAct ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) (v (strandSucc i))
        have hu' := congrArg (rightAct (g (strandSucc i))) hu
        rw [rightAct_sub, ← rightAct_mul] at hu'
        rw [rightAct_sub, ← rightAct_mul]
        have hconj : g (strandSucc i) *
            ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) =
            g (strand i) * g (strandSucc i) := by
          group
        rw [hconj, ← hu']
        abel
      · have hq := h q
        rwa [hurwitzRightAction_sigma_of_ne i g hq₁ hq₂,
          ambientBraidGenMap_of_ne g i v hq₁ hq₂]

/-- `ambientBraidEquiv g b` preserves membership in `parabolicImageSubmodule` under
`hurwitzRightAction g b`. -/
@[grind =]
theorem ambientBraidEquiv_mem_parabolicImageSubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : Fin r → V) :
    ambientBraidEquiv g b v ∈ parabolicImageSubmodule (hurwitzRightAction g b) ↔
      v ∈ parabolicImageSubmodule g := by
  revert g v
  induction b using sigma_induction_on with
  | sigma i =>
    intro g v
    rw [ambientBraidEquiv_sigma, ambientBraidGenMap_mem_parabolicImageSubmodule_iff]
  | one => intro g v; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g v
    rw [ambientBraidEquiv_mul, LinearEquiv.trans_apply, ← hurwitzRightAction_mul, hb₂, hb₁]
  | inv b hb =>
    intro g v
    have h := (hb (hurwitzRightAction g b⁻¹) (ambientBraidEquiv g b⁻¹ v)).symm
    rwa [hurwitzRightAction_cancel_inv, ← LinearEquiv.trans_apply, ← ambientBraidEquiv_mul,
      inv_mul_cancel, ambientBraidEquiv_one, LinearEquiv.refl_apply] at h

/-- `ambientBraidEquiv g b` preserves membership in `parabolicHSubmodule` under
`hurwitzRightAction g b`. -/
@[grind =]
theorem ambientBraidEquiv_mem_parabolicHSubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : Fin r → V) :
    ambientBraidEquiv g b v ∈ parabolicHSubmodule (hurwitzRightAction g b) ↔
      v ∈ parabolicHSubmodule g := by
  simp only [mem_parabolicHSubmodule, ambientBraidEquiv_mem_parabolicImageSubmodule_iff,
    cocycleSum_ambientBraidEquiv]

private theorem ambientBraidGenMap_coboundaryMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (i : Fin (r - 1))
    (w : V) :
    ambientBraidGenMap g i (coboundaryMap g w) =
      coboundaryMap (hurwitzRightAction g (sigma i)) w := by
  ext q
  by_cases hq₁ : q = strand i
  · subst hq₁; simp
  · by_cases hq₂ : q = strandSucc i
    · subst hq₂
      simp only [ambientBraidGenMap_strandSucc, coboundaryMap_apply,
        hurwitzRightAction_sigma_strandSucc, rightAct_sub, ← rightAct_mul]
      have hconj :
          g (strandSucc i) * ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) =
            g (strand i) * g (strandSucc i) := by
        group
      rw [hconj]
      abel
    · simp only [coboundaryMap_apply, ambientBraidGenMap_of_ne _ i _ hq₁ hq₂,
        hurwitzRightAction_sigma_of_ne i g hq₁ hq₂]

/-- `ambientBraidEquiv g b` preserves coboundary vectors `coboundaryMap g w`. -/
@[simp, grind =]
theorem ambientBraidEquiv_coboundaryMap (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) (w : V) :
    ambientBraidEquiv g b (coboundaryMap g w) =
      coboundaryMap (hurwitzRightAction g b) w := by
  revert g
  induction b using sigma_induction_on with
  | sigma i =>
    intro g
    rw [ambientBraidEquiv_sigma, ambientBraidGenMap_coboundaryMap]
  | one => intro g; simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g
    rw [ambientBraidEquiv_mul, LinearEquiv.trans_apply, hb₁, hb₂, hurwitzRightAction_mul]
  | inv b hb =>
    intro g
    have h := hb (hurwitzRightAction g b⁻¹)
    rw [hurwitzRightAction_cancel_inv] at h
    have hback := congrArg (ambientBraidEquiv g b⁻¹) h
    conv_lhs at hback =>
      arg 1
      rw [← hurwitzRightAction_cancel_inv g b]
    rw [← LinearEquiv.trans_apply, ← ambientBraidEquiv_mul, mul_inv_cancel,
      ambientBraidEquiv_one, LinearEquiv.refl_apply] at hback
    exact hback.symm

/-- `ambientBraidEquiv g b` preserves membership in `parabolicESubmodule` under
`hurwitzRightAction g b`. -/
@[grind =]
theorem ambientBraidEquiv_mem_parabolicESubmodule_iff (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : Fin r → V) :
    ambientBraidEquiv g b v ∈ parabolicESubmodule (hurwitzRightAction g b) ↔
      v ∈ parabolicESubmodule g := by
  constructor
  · intro hv
    rw [parabolicESubmodule_def, LinearMap.mem_range] at hv ⊢
    rcases hv with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← ambientBraidEquiv_coboundaryMap g b w] at hw
    exact (ambientBraidEquiv g b).injective hw
  · intro hv
    rw [parabolicESubmodule_def, LinearMap.mem_range] at hv ⊢
    rcases hv with ⟨w, hw⟩
    exact ⟨w, by rw [← hw, ambientBraidEquiv_coboundaryMap]⟩

/-- Induced linear equivalence
`parabolicHSubmodule g ≃ₗ[k] parabolicHSubmodule (hurwitzRightAction g b)`
from `ambientBraidEquiv g b`. -/
def parabolicHSubmoduleBraidEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    parabolicHSubmodule g ≃ₗ[k] parabolicHSubmodule (hurwitzRightAction g b) where
  toFun v := ⟨ambientBraidEquiv g b v.1,
    (ambientBraidEquiv_mem_parabolicHSubmodule_iff g b v.1).mpr v.2⟩
  map_add' u v := Subtype.ext (map_add (ambientBraidEquiv g b) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (ambientBraidEquiv g b) c v.1)
  invFun v := ⟨(ambientBraidEquiv g b).symm v.1, by
    refine (ambientBraidEquiv_mem_parabolicHSubmodule_iff g b _).mp ?_
    simp⟩
  left_inv v := Subtype.ext ((ambientBraidEquiv g b).symm_apply_apply v.1)
  right_inv v := Subtype.ext ((ambientBraidEquiv g b).apply_symm_apply v.1)

/-- Applying `parabolicHSubmoduleBraidEquiv g b` acts on the underlying vector via
`ambientBraidEquiv g b`. -/
@[simp, grind =]
theorem parabolicHSubmoduleBraidEquiv_apply_val (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : parabolicHSubmodule g) :
    (parabolicHSubmoduleBraidEquiv g b v).1 = ambientBraidEquiv g b v.1 := rfl

/-- Applying `(parabolicHSubmoduleBraidEquiv g b).symm` acts on the underlying vector via
`(ambientBraidEquiv g b).symm`. -/
@[simp, grind =]
theorem parabolicHSubmoduleBraidEquiv_symm_apply_val (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) (v : parabolicHSubmodule (hurwitzRightAction g b)) :
    ((parabolicHSubmoduleBraidEquiv g b).symm v).1 = (ambientBraidEquiv g b).symm v.1 := rfl

/-- `parabolicHSubmoduleBraidEquiv g b` maps the coboundary submodule inside `H_g` onto the
coboundary submodule inside `H_{hurwitzRightAction g b}`. -/
theorem comap_parabolicESubmodule_map_braid (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    ((parabolicESubmodule g).comap (parabolicHSubmodule g).subtype).map
      (parabolicHSubmoduleBraidEquiv g b).toLinearMap =
      (parabolicESubmodule (hurwitzRightAction g b)).comap
        (parabolicHSubmodule (hurwitzRightAction g b)).subtype := by
  ext ⟨v, hv⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨u, hu⟩, hue, heq⟩
    have hval := congrArg Subtype.val heq
    dsimp only at hval
    rw [parabolicHSubmoduleBraidEquiv_apply_val] at hval
    rw [← hval]
    exact (ambientBraidEquiv_mem_parabolicESubmodule_iff g b u).mpr hue
  · intro hve
    refine ⟨(parabolicHSubmoduleBraidEquiv g b).symm ⟨v, hv⟩, ?_,
      (parabolicHSubmoduleBraidEquiv g b).apply_symm_apply ⟨v, hv⟩⟩
    rw [parabolicHSubmoduleBraidEquiv_symm_apply_val]
    refine (ambientBraidEquiv_mem_parabolicESubmodule_iff g b _).mp ?_
    simpa using hve

/-- The Dettweiler--Wewers braid cocycle isomorphism
`\bar{\Phi}(g, b) : ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (hurwitzRightAction g b)`. -/
def parabolicBraidEquiv (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    ParabolicQuotient g ≃ₗ[k] ParabolicQuotient (hurwitzRightAction g b) :=
  Submodule.Quotient.equiv _ _ (parabolicHSubmoduleBraidEquiv g b)
    (comap_parabolicESubmodule_map_braid g b)

/-- Definitional formula for `parabolicBraidEquiv g b`. -/
theorem parabolicBraidEquiv_def (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r) :
    parabolicBraidEquiv g b =
      Submodule.Quotient.equiv _ _ (parabolicHSubmoduleBraidEquiv g b)
        (comap_parabolicESubmodule_map_braid g b) := rfl

/-- Applying `parabolicBraidEquiv g b` to a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem parabolicBraidEquiv_mk (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r)
    (v : parabolicHSubmodule g) :
    parabolicBraidEquiv g b (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (parabolicHSubmoduleBraidEquiv g b v) := rfl

/-- Applying `(parabolicBraidEquiv g b).symm` to a quotient class `Submodule.Quotient.mk v`. -/
@[simp, grind =]
theorem parabolicBraidEquiv_symm_mk (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b : BraidGroup r)
    (v : parabolicHSubmodule (hurwitzRightAction g b)) :
    (parabolicBraidEquiv g b).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((parabolicHSubmoduleBraidEquiv g b).symm v) := rfl

/-- The identity braid `1` acts trivially under `parabolicBraidEquiv`. -/
theorem parabolicBraidEquiv_one (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) :
    (parabolicBraidEquiv g 1).trans (parabolicQuotientCongr (hurwitzRightAction_one g)) =
      LinearEquiv.refl k (ParabolicQuotient g) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicBraidEquiv_mk, parabolicQuotientCongr_mk,
    LinearEquiv.refl_apply, Submodule.Quotient.eq]
  have hval : (parabolicHSubmoduleBraidEquiv g 1 v).1 = v.1 := by
    simp [ambientBraidEquiv_one]
  change (⟨(parabolicHSubmoduleBraidEquiv g 1 v).1, _⟩ : parabolicHSubmodule g) - v ∈ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

/-- Cocycle composition law for `parabolicBraidEquiv` on `b₁ * b₂`. -/
theorem parabolicBraidEquiv_mul (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (b₁ b₂ : BraidGroup r) :
    (parabolicBraidEquiv g (b₁ * b₂)).trans
        (parabolicQuotientCongr (hurwitzRightAction_mul g b₁ b₂).symm) =
      (parabolicBraidEquiv g b₁).trans
        (parabolicBraidEquiv (hurwitzRightAction g b₁) b₂) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicBraidEquiv_mk, parabolicQuotientCongr_mk,
    Submodule.Quotient.eq]
  have hval :
      (parabolicHSubmoduleBraidEquiv g (b₁ * b₂) v).1 =
        (parabolicHSubmoduleBraidEquiv (hurwitzRightAction g b₁) b₂
          (parabolicHSubmoduleBraidEquiv g b₁ v)).1 :=
    congrArg (fun e : (Fin r → V) ≃ₗ[k] (Fin r → V) ↦ e v.1) (ambientBraidEquiv_mul g b₁ b₂)
  change (⟨(parabolicHSubmoduleBraidEquiv g (b₁ * b₂) v).1, _⟩ :
      parabolicHSubmodule (hurwitzRightAction (hurwitzRightAction g b₁) b₂)) -
    parabolicHSubmoduleBraidEquiv (hurwitzRightAction g b₁) b₂
      (parabolicHSubmoduleBraidEquiv g b₁ v) ∈ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

/-- Compatibility of `ambientBraidEquiv` with diagonal conjugation `ambientPsiEquiv`. -/
theorem ambientBraidEquiv_conjTuple (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) :
    (ambientPsiEquiv h).trans (ambientBraidEquiv (conjTuple h g) b) =
      (ambientBraidEquiv g b).trans (ambientPsiEquiv h) := by
  revert g
  induction b using sigma_induction_on with
  | sigma i =>
    intro g
    ext v q
    simp only [LinearEquiv.trans_apply, ambientBraidEquiv_sigma]
    by_cases hq₁ : q = strand i
    · subst hq₁; simp
    · by_cases hq₂ : q = strandSucc i
      · subst hq₂
        simp only [ambientBraidGenMap_strandSucc, ambientPsiEquiv_apply, conjTuple_apply,
          rightAct_sub, rightAct_add]
        have hc2 :
            (h * g (strandSucc i) * h⁻¹)⁻¹ * (h * g (strand i) * h⁻¹) *
                (h * g (strandSucc i) * h⁻¹) =
              h * ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) * h⁻¹ := by
          group
        rw [hc2, ← rightAct_mul, ← rightAct_mul, ← rightAct_mul, ← rightAct_mul]
        have hr1 : h⁻¹ * (h * g (strandSucc i) * h⁻¹) = g (strandSucc i) * h⁻¹ := by group
        have hr2 :
            h⁻¹ * (h * ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) * h⁻¹) =
              ((g (strandSucc i))⁻¹ * g (strand i) * g (strandSucc i)) * h⁻¹ := by
          group
        rw [hr1, hr2, rightAct_mul, rightAct_mul]
      · simp [hq₁, hq₂]
  | one =>
    intro g
    ext v q
    simp
  | mul b₁ b₂ hb₁ hb₂ =>
    intro g
    rw [ambientBraidEquiv_mul, ambientBraidEquiv_mul, ← LinearEquiv.trans_assoc, hb₁ g,
      LinearEquiv.trans_assoc, ← conjTuple_hurwitzRightAction, hb₂ (hurwitzRightAction g b₁),
      LinearEquiv.trans_assoc]
  | inv b hb =>
    intro g
    have hcomp := hb (hurwitzRightAction g b⁻¹)
    rw [conjTuple_hurwitzRightAction] at hcomp
    ext v q
    have hv := congrArg (fun e : (Fin r → V) ≃ₗ[k] (Fin r → V) ↦
      (ambientBraidEquiv (conjTuple h g) b⁻¹) (e ((ambientBraidEquiv g b⁻¹) v)) q) hcomp.symm
    simp only [LinearEquiv.trans_apply] at hv
    have hL :
        ambientBraidEquiv (conjTuple h g) b⁻¹
            (ambientBraidEquiv (hurwitzRightAction (conjTuple h g) b⁻¹) b
              (ambientPsiEquiv h (ambientBraidEquiv g b⁻¹ v))) =
          ambientPsiEquiv h (ambientBraidEquiv g b⁻¹ v) := by
      have hsymm := (ambientBraidEquiv (hurwitzRightAction (conjTuple h g) b⁻¹) b).symm_apply_apply
        (ambientPsiEquiv h (ambientBraidEquiv g b⁻¹ v))
      rwa [ambientBraidEquiv_symm, hurwitzRightAction_cancel_inv] at hsymm
    have hR :
        ambientBraidEquiv (hurwitzRightAction g b⁻¹) b (ambientBraidEquiv g b⁻¹ v) = v := by
      have hsymm := (ambientBraidEquiv (hurwitzRightAction g b⁻¹) b).apply_symm_apply v
      rwa [ambientBraidEquiv_symm, hurwitzRightAction_cancel_inv] at hsymm
    rw [hL, hR] at hv
    exact hv

/-- Compatibility of `parabolicBraidEquiv` (`\bar{\Phi}`) with diagonal conjugation
`parabolicPsiEquiv` (`\bar{\Psi}`). -/
theorem parabolicBraidEquiv_conjTuple (g : Fin r → (V ≃ₗ[k] V)ᵐᵒᵖ) (h : (V ≃ₗ[k] V)ᵐᵒᵖ)
    (b : BraidGroup r) :
    (parabolicPsiEquiv g h).trans
        ((parabolicBraidEquiv (conjTuple h g) b).trans
          (parabolicQuotientCongr (conjTuple_hurwitzRightAction h g b).symm)) =
      (parabolicBraidEquiv g b).trans (parabolicPsiEquiv (hurwitzRightAction g b) h) := by
  refine LinearEquiv.ext fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearEquiv.trans_apply, parabolicPsiEquiv_mk, parabolicBraidEquiv_mk,
    parabolicQuotientCongr_mk, Submodule.Quotient.eq]
  have hval :
      (parabolicHSubmoduleBraidEquiv (conjTuple h g) b (parabolicHSubmodulePsiEquiv g h v)).1 =
        (parabolicHSubmodulePsiEquiv (hurwitzRightAction g b) h
          (parabolicHSubmoduleBraidEquiv g b v)).1 :=
    congrArg (fun e : (Fin r → V) ≃ₗ[k] (Fin r → V) ↦ e v.1)
      (ambientBraidEquiv_conjTuple g h b)
  change (⟨(parabolicHSubmoduleBraidEquiv (conjTuple h g) b
        (parabolicHSubmodulePsiEquiv g h v)).1, _⟩ :
      parabolicHSubmodule (conjTuple h (hurwitzRightAction g b))) -
    parabolicHSubmodulePsiEquiv (hurwitzRightAction g b) h
      (parabolicHSubmoduleBraidEquiv g b v) ∈ _
  rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub, hval, sub_self]
  exact zero_mem _

end ParabolicPreservation

/-! ### 4. Concrete Rational Matrix Witnesses (`r = 2` and `r = 3`) -/

section RationalWitnesses

/-- The negation identity matrix `-I ∈ GL₂(ℚ)`. -/
def ratNegIdMat2 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℚ) else 0)
    (by rw [Matrix.det_fin_two]; norm_num)

/-- The `90°` rotation matrix `J ∈ GL₂(ℚ)` satisfying `J² = -I`. -/
def ratRot90Mat2 : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℚ) else if i = 1 ∧ j = 0 then 1 else 0)
    (by rw [Matrix.det_fin_two]; norm_num)

private lemma ratNegIdMat2_mul_rot90_sq :
    ratNegIdMat2 * ratRot90Mat2 * ratRot90Mat2 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ratNegIdMat2, ratRot90Mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ratRot90Mat2_ne_ratNegIdMat2 : ratRot90Mat2 ≠ ratNegIdMat2 := by
  intro h
  have h01 := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 2) ℚ ↦ (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h
  norm_num [ratRot90Mat2, ratNegIdMat2] at h01

private lemma ratNegIdMat2_vecMul (w : Fin 2 → ℚ) :
    Matrix.vecMul w (ratNegIdMat2 : Matrix (Fin 2) (Fin 2) ℚ) = ![-w 0, -w 1] := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp [ratNegIdMat2]

private lemma ratRot90Mat2_vecMul (w : Fin 2 → ℚ) :
    Matrix.vecMul w (ratRot90Mat2 : Matrix (Fin 2) (Fin 2) ℚ) = ![w 1, -w 0] := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp [ratRot90Mat2]

/-- Concrete `2`-tuple in `((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))ᵐᵒᵖ` witnessing nontrivial Hurwitz
and ambient braid cocycle actions over `ℚ`. -/
def ratTwoTuple : Fin 2 → ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))ᵐᵒᵖ :=
  Matrix.GeneralLinearGroup.toRightGL ∘ ![ratNegIdMat2, ratRot90Mat2]

/-- On `ratTwoTuple`, the elementary braid `sigma 0` acts nontrivially under
`hurwitzRightAction`. -/
theorem ratTwoWitness_hurwitzRightAction_ne :
    hurwitzRightAction ratTwoTuple (sigma 0) ≠ ratTwoTuple := by
  intro h
  have h0 := congrFun h (strand (0 : Fin 1))
  rw [hurwitzRightAction_sigma_strand] at h0
  have hs0 : strand (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  rw [hs0, hs1] at h0
  exact ratRot90Mat2_ne_ratNegIdMat2
    (Matrix.GeneralLinearGroup.toRightGL_injective h0)

/-- On `ratTwoTuple`, `ambientBraidEquiv ratTwoTuple (sigma 0)` is not the identity map. -/
theorem ratTwoWitness_ambientBraidEquiv_ne_refl :
    ambientBraidEquiv ratTwoTuple (sigma 0) ≠ LinearEquiv.refl ℚ _ := by
  intro h
  let v : Fin 2 → (Fin 2 → ℚ) := ![fun _ ↦ 1, fun _ ↦ 0]
  have hv := congrArg (fun e : (Fin 2 → (Fin 2 → ℚ)) ≃ₗ[ℚ] (Fin 2 → (Fin 2 → ℚ)) ↦
    e v (strand (0 : Fin 1)) (0 : Fin 2)) h
  simp only [ambientBraidEquiv_sigma, ambientBraidGenMap_strand, LinearEquiv.refl_apply] at hv
  have hs0 : strand (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  rw [hs0, hs1] at hv
  norm_num [v] at hv

/-- Concrete `3`-tuple in `((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))ᵐᵒᵖ` with trivial monodromy product
`monodromyProd = 1`, built from `(-I, J, J)` in `GL₂(ℚ)`. -/
def ratThreeTuple : Fin 3 → ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ))ᵐᵒᵖ :=
  Matrix.GeneralLinearGroup.toRightGL ∘ ![ratNegIdMat2, ratRot90Mat2, ratRot90Mat2]

/-- The rational `3`-tuple `ratThreeTuple` has trivial monodromy product `1`. -/
theorem ratThreeTuple_monodromyProd_eq_one : monodromyProd ratThreeTuple = 1 := by
  rw [ratThreeTuple, ← map_monodromyProd, monodromyProd_succ, monodromyProd_succ,
    monodromyProd_one]
  change Matrix.GeneralLinearGroup.toRightGL (ratNegIdMat2 * (ratRot90Mat2 * ratRot90Mat2)) = 1
  rw [← mul_assoc, ratNegIdMat2_mul_rot90_sq, map_one]

/-- On `ratThreeTuple`, `sigma 0` changes the tuple under `hurwitzRightAction`. -/
theorem ratThreeWitness_hurwitzRightAction_sigma_zero_ne :
    hurwitzRightAction ratThreeTuple (sigma 0) ≠ ratThreeTuple := by
  intro h
  have h0 := congrFun h (strand (0 : Fin 2))
  rw [hurwitzRightAction_sigma_strand] at h0
  have hs0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  rw [hs0, hs1] at h0
  exact ratRot90Mat2_ne_ratNegIdMat2 (Matrix.GeneralLinearGroup.toRightGL_injective h0)

/-- On `ratThreeTuple`, `sigma 1` fixes the tuple under `hurwitzRightAction`. -/
theorem ratThreeWitness_hurwitzRightAction_sigma_one_eq :
    hurwitzRightAction ratThreeTuple (sigma 1) = ratThreeTuple := by
  have hs1 : strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  have hs2 : strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (by simp)
  have h1 : ratThreeTuple 1 = ratRot90Mat2.toRightGL := rfl
  have h2 : ratThreeTuple 2 = ratRot90Mat2.toRightGL := rfl
  ext q
  fin_cases q <;> dsimp
  · rw [hurwitzRightAction_sigma_of_ne 1 ratThreeTuple (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (by simp))]
  · rw [← hs1, hurwitzRightAction_sigma_strand, hs1, hs2, h2, h1]
  · rw [← hs2, hurwitzRightAction_sigma_strandSucc, hs1, hs2, h1, h2, inv_mul_cancel, one_mul]

private def ratThreeWitnessVec : Fin 3 → (Fin 2 → ℚ) :=
  ![0, ![1, 0], ![0, 1]]

private lemma ratThreeTuple_zero : ratThreeTuple 0 = ratNegIdMat2.toRightGL := rfl

private lemma ratThreeTuple_one : ratThreeTuple 1 = ratRot90Mat2.toRightGL := rfl

private lemma ratThreeTuple_two : ratThreeTuple 2 = ratRot90Mat2.toRightGL := rfl

private lemma ratThreeWitnessVec_mem_H :
    ratThreeWitnessVec ∈ parabolicHSubmodule ratThreeTuple := by
  rw [mem_parabolicHSubmodule]
  refine ⟨?_, ?_⟩
  · rw [mem_parabolicImageSubmodule]
    intro q
    fin_cases q <;> dsimp
    · exact ⟨0, by simp [ratThreeWitnessVec]⟩
    · refine ⟨![(-1 / 2 : ℚ), (1 / 2 : ℚ)], ?_⟩
      ext k
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, ratThreeTuple_one,
        Matrix.GeneralLinearGroup.toRightGL_unop_apply, ratRot90Mat2_vecMul]
      fin_cases k <;> norm_num [ratThreeWitnessVec]
    · refine ⟨![(-1 / 2 : ℚ), (-1 / 2 : ℚ)], ?_⟩
      ext k
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply, ratThreeTuple_two,
        Matrix.GeneralLinearGroup.toRightGL_unop_apply, ratRot90Mat2_vecMul]
      fin_cases k <;> norm_num [ratThreeWitnessVec]
  · ext k
    rw [cocycleSum_def, Fin.sum_univ_three]
    have hs0 : suffixProd ratThreeTuple 0 =
        Matrix.GeneralLinearGroup.toRightGL (ratRot90Mat2 * ratRot90Mat2) := by
      rw [ratThreeTuple, ← map_suffixProd]; simp [suffixProd_def, List.ofFn_succ]
    have hs1 : suffixProd ratThreeTuple 1 = Matrix.GeneralLinearGroup.toRightGL ratRot90Mat2 := by
      rw [ratThreeTuple, ← map_suffixProd]; simp [suffixProd_def, List.ofFn_succ]
    have hs2 : suffixProd ratThreeTuple 2 = 1 := suffixProd_last _
    rw [hs0, hs1, hs2]
    simp only [Pi.add_apply, Pi.zero_apply, rightAct_toRightGL, rightAct_one,
      ratThreeWitnessVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.zero_vecMul, zero_add, ratRot90Mat2_vecMul]
    fin_cases k <;> norm_num

private lemma not_mem_parabolicESubmodule_of_zero_first (v : Fin 3 → (Fin 2 → ℚ))
    (hv0 : v 0 = 0) (hv1 : v 1 0 ≠ 0) : v ∉ parabolicESubmodule ratThreeTuple := by
  rw [mem_parabolicESubmodule]
  rintro ⟨w, hw⟩
  have h00 := congrFun (hw 0) 0
  have h01 := congrFun (hw 0) 1
  simp only [ratThreeTuple_zero, rightAct_toRightGL, ratNegIdMat2_vecMul, hv0, Pi.sub_apply,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hw0 : w 0 = 0 := by linarith
  have hw1 : w 1 = 0 := by linarith
  have h10 := congrFun (hw 1) 0
  simp only [ratThreeTuple_one, rightAct_toRightGL, ratRot90Mat2_vecMul, Pi.sub_apply,
    Matrix.cons_val_zero, hw0, hw1] at h10
  norm_num at h10
  exact hv1 h10.symm

/-- The parabolic quotient `ParabolicQuotient ratThreeTuple` is nontrivial over `ℚ`. -/
theorem ratThreeWitness_parabolicQuotient_nontrivial :
    Nontrivial (ParabolicQuotient ratThreeTuple) := by
  refine ⟨⟨Submodule.Quotient.mk ⟨ratThreeWitnessVec, ratThreeWitnessVec_mem_H⟩, 0, ?_⟩⟩
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_comap, Submodule.coe_subtype]
  exact not_mem_parabolicESubmodule_of_zero_first ratThreeWitnessVec rfl
    (by norm_num [ratThreeWitnessVec])

/-- The stabilizer braid `sigma 1` acts nontrivially on `ParabolicQuotient ratThreeTuple` under
`parabolicBraidEquiv`. -/
theorem ratThreeWitness_parabolicBraidEquiv_ne_refl :
    (parabolicBraidEquiv ratThreeTuple (sigma 1)).trans
        (parabolicQuotientCongr ratThreeWitness_hurwitzRightAction_sigma_one_eq) ≠
      LinearEquiv.refl ℚ (ParabolicQuotient ratThreeTuple) := by
  intro h
  let x : ParabolicQuotient ratThreeTuple :=
    Submodule.Quotient.mk ⟨ratThreeWitnessVec, ratThreeWitnessVec_mem_H⟩
  have hx := congrArg (fun e : ParabolicQuotient ratThreeTuple ≃ₗ[ℚ] _ ↦ e x) h
  simp only [x, LinearEquiv.trans_apply, parabolicBraidEquiv_mk, parabolicQuotientCongr_mk,
    LinearEquiv.refl_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.coe_sub, parabolicHSubmoduleBraidEquiv_apply_val, ambientBraidEquiv_sigma] at hx
  refine not_mem_parabolicESubmodule_of_zero_first _ ?_ ?_ hx
  · have hs0 : (0 : Fin 3) ≠ strand (1 : Fin 2) := Fin.ne_of_val_ne (by simp)
    have hs0' : (0 : Fin 3) ≠ strandSucc (1 : Fin 2) := Fin.ne_of_val_ne (by simp)
    simp [ambientBraidGenMap_of_ne _ 1 _ hs0 hs0']
  · have hs1 : strand (1 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
    have hs2 : strandSucc (1 : Fin 2) = (2 : Fin 3) := Fin.ext (by simp)
    change ambientBraidGenMap ratThreeTuple 1 ratThreeWitnessVec 1 0 - ratThreeWitnessVec 1 0 ≠ 0
    rw [← hs1, ambientBraidGenMap_strand, hs1, hs2]; norm_num [ratThreeWitnessVec]

end RationalWitnesses
end TauCeti.BraidGroup
