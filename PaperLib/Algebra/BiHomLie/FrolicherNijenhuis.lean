module

public import PaperLib.Algebra.BiHomLie.LieWedge

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Frölicher–Nijenhuis Graded Lie Algebra on Lie Algebra Cochains

This module constructs the degree-`0` Frölicher–Nijenhuis graded Lie algebra on the alternating
cochain space `AlternatingCochain R g := ⨁ n : ℕ, g [⋀^Fin n]→ₗ[R] g` of any Lie algebra `g`
over a commutative ring `R`, building on `PaperLib.Algebra.BiHomLie.LieWedge`:

1. **Homogeneous and total Frölicher–Nijenhuis bracket** (`LieAlgebra.fnBracketAt`,
   `LieAlgebra.fnBracket`): defined in three-term form as
   `[K, L]_{FN} = [K, L]_∧ + (-1)^{kl} • (K ∘_{NR} dL) - (L ∘_{NR} dK)`.
2. **Derived-bracket and differential intertwining identities**
   (`LieAlgebra.fnBracket_lof_eq_derived`, `LieAlgebra.nrDiff_fnBracket_lof`): proves
   `[K, L]_{FN} = (-1)^{k(l+1)} • ([dK, L]_{NR} - d(K ∘_{NR} L))` and
   `d([K, L]_{FN}) = (-1)^{kl} • [dK, dL]_{NR}`.
3. **Graded Lie algebra theorem, `(1, 1)` Nijenhuis torsion, and naturality**
   (`LieAlgebra.isGradedLieAlgebra_fnBracket`, `LieAlgebra.fnBracketAt_one_one_apply`,
   `LieAlgebra.fnBracketAt_compLinearMap`): proves `TauCeti.IsGradedLieAlgebra ... 0
   (fnBracket R g)` over any commutative ring `R`, evaluates `[N, N]_{FN}(x, y) = 2 • ([N x, N y]
   - N([N x, y] + [x, N y] - N[x, y]))`, and shows equivariance under every Lie endomorphism.

## Main declarations

- `LieAlgebra.fnBracketAt`, `LieAlgebra.fnBracket`, `LieAlgebra.fnBracket_lof_eq_three_term`,
  `LieAlgebra.fnBracket_lof_eq_derived`, `LieAlgebra.nrDiff_fnBracket_lof`,
  `LieAlgebra.fnBracketAt_compLinearMap`, `LieAlgebra.isGradedLieAlgebra_fnBracket`,
  `LieAlgebra.fnBracketAt_one_one_apply`.
-/

@[expose] public section

open scoped DirectSum

universe u v

namespace LieAlgebra

open AlternatingMap Equiv

section FrolicherNijenhuis

variable (R : Type u) (g : Type v) [CommRing R] [LieRing g] [LieAlgebra R g]

/-- The homogeneous **Frölicher–Nijenhuis bracket** `[K, L]_{FN}` of degree `0` on alternating
cochains `K : g [⋀^Fin k]→ₗ[R] g` and `L : g [⋀^Fin l]→ₗ[R] g`, defined in three-term form as
`[K, L]_∧ + (-1)^{kl} • (K ∘_{NR} dL) - (L ∘_{NR} dK)`. -/
noncomputable def fnBracketAt (k l : ℕ) :
    (g [⋀^Fin k]→ₗ[R] g) →ₗ[R] (g [⋀^Fin l]→ₗ[R] g) →ₗ[R] (g [⋀^Fin (k + l)]→ₗ[R] g) where
  toFun K :=
    { toFun := fun L ↦
        wedgeLie k l K L +
          (((k * l : ℕ) : ℤ).negOnePow •
            (compNR k (l + 1) K (nrDiffAt R g l L)).domDomCongr
              (finCongr (by omega : k + (l + 1) - 1 = k + l))) -
          (compNR l (k + 1) L (nrDiffAt R g k K)).domDomCongr
            (finCongr (by omega : l + (k + 1) - 1 = k + l))
      map_add' := fun L₁ L₂ ↦ by
        ext v
        simp only [map_add, LinearMap.add_apply, domDomCongr_apply, sub_apply, add_apply,
          smul_apply, smul_add]
        abel
      map_smul' := fun c L ↦ by
        ext v
        simp only [map_smul, LinearMap.smul_apply, domDomCongr_apply, sub_apply, add_apply,
          smul_apply, RingHom.id_apply, smul_add, smul_sub, smul_comm c] }
  map_add' K₁ K₂ := by
    ext L v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, domDomCongr_apply,
      sub_apply, add_apply, smul_apply, smul_add]
    abel
  map_smul' c K := by
    ext L v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, domDomCongr_apply,
      sub_apply, add_apply, smul_apply, RingHom.id_apply, smul_add, smul_sub, smul_comm c]

/-- The total **Frölicher–Nijenhuis bracket** `fnBracket R g` of degree `0` on
`AlternatingCochain R g`. -/
noncomputable def fnBracket :
    AlternatingCochain R g →ₗ[R] AlternatingCochain R g →ₗ[R] AlternatingCochain R g :=
  DirectSum.toModule R ℕ (AlternatingCochain R g →ₗ[R] AlternatingCochain R g) fun k ↦
    { toFun := fun K ↦ DirectSum.toModule R ℕ (AlternatingCochain R g) fun l ↦
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (k + l)).comp (fnBracketAt R g k l K)
      map_add' := fun K₁ K₂ ↦ by
        apply DirectSum.linearMap_ext R; intro l; ext L; simp
      map_smul' := fun c K ↦ by
        apply DirectSum.linearMap_ext R; intro l; ext L; simp }

variable {R g}

theorem fnBracketAt_def (k l : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g) :
    fnBracketAt R g k l K L =
      wedgeLie k l K L +
        (((k * l : ℕ) : ℤ).negOnePow •
          (compNR k (l + 1) K (nrDiffAt R g l L)).domDomCongr
            (finCongr (by omega : k + (l + 1) - 1 = k + l))) -
        (compNR l (k + 1) L (nrDiffAt R g k K)).domDomCongr
          (finCongr (by omega : l + (k + 1) - 1 = k + l)) := rfl

@[simp]
theorem fnBracket_lof_lof (k l : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g) :
    fnBracket R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) =
      DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (k + l) (fnBracketAt R g k l K L) := by
  simp [fnBracket]

/-- Three-term expansion of `fnBracket R g` on homogeneous elements in `AlternatingCochain R g`. -/
theorem fnBracket_lof_eq_three_term (k l : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g) :
    fnBracket R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) =
      wedgeLieDS R g
          (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
          (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) +
        (((k * l : ℕ) : ℤ).negOnePow •
          compNRDS R g
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
            (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L))) -
        compNRDS R g
          (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L)
          (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)) := by
  rw [fnBracket_lof_lof, fnBracketAt_def, map_sub, map_add, LinearMap.map_smul_of_tower,
    wedgeLieDS_lof_lof, nrDiff_lof, nrDiff_lof, compNRDS_lof_lof, compNRDS_lof_lof,
    lof_domDomCongr_finCongr, lof_domDomCongr_finCongr]

/-- **Derived-bracket characterization of `fnBracket`**:
`[K, L]_{FN} = (-1)^{k(l+1)} • ([dK, L]_{NR} - d(K ∘_{NR} L))` in `AlternatingCochain R g`. -/
theorem fnBracket_lof_eq_derived (k l : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g) :
    fnBracket R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) =
      (((k * (l + 1) : ℕ) : ℤ).negOnePow) •
        (bracketNR R g (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K))
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L) -
          nrDiff R g (compNRDS R g
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
            (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L))) := by
  let x : AlternatingCochain R g := DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K
  let y : AlternatingCochain R g := DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L
  let μ : AlternatingCochain R g :=
    DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) 2 (bracketAlt R g)
  change fnBracket R g x y =
    (((k * (l + 1) : ℕ) : ℤ).negOnePow) • (bracketNR R g (nrDiff R g x) y -
      nrDiff R g (compNRDS R g x y))
  have hAssoc := compNR_bracketAlt_assoc (k + l) k l rfl K L
  have hPreLie := compNRDS_right_preLie_lof R g k l 2 K L (bracketAlt R g)
  have h3 := fnBracket_lof_eq_three_term k l K L
  have hdK : nrDiff R g x = compNRDS R g μ x - (((k : ℤ) - 1).negOnePow) • compNRDS R g x μ := by
    change bracketNR R g μ x = _
    rw [bracketNR_lof_lof, show (((2 : ℕ) : ℤ) - 1) * ((k : ℤ) - 1) = (k : ℤ) - 1 by norm_num]
  have hdL : nrDiff R g y = compNRDS R g μ y - (((l : ℤ) - 1).negOnePow) • compNRDS R g y μ := by
    change bracketNR R g μ y = _
    rw [bracketNR_lof_lof, show (((2 : ℕ) : ℤ) - 1) * ((l : ℤ) - 1) = (l : ℤ) - 1 by norm_num]
  have hbr1 : bracketNR R g (nrDiff R g x) y =
      compNRDS R g (nrDiff R g x) y - (((k : ℤ) * ((l : ℤ) - 1)).negOnePow) •
        compNRDS R g y (nrDiff R g x) := by
    rw [nrDiff_lof, bracketNR_lof_lof]
    congr 2; congr 1; push_cast; ring
  have hbr2 : nrDiff R g (compNRDS R g x y) =
      compNRDS R g μ (compNRDS R g x y) -
        (((k : ℤ) + (l : ℤ) - 2).negOnePow) • compNRDS R g (compNRDS R g x y) μ := by
    rcases k with _ | k'
    · simp only [x, y, compNRDS_lof_lof, compNR_zero_left, _root_.map_zero, LinearMap.zero_apply,
        smul_zero, sub_zero]
    · change bracketNR R g μ (compNRDS R g x y) = _
      rw [compNRDS_lof_lof, bracketNR_lof_lof]
      congr 2; congr 1
      have hle : 1 ≤ k' + 1 + l := by omega
      push_cast [Nat.cast_sub hle]; ring
  have hcomp_dK_y : compNRDS R g (nrDiff R g x) y =
      compNRDS R g (compNRDS R g μ x) y -
        (((k : ℤ) - 1).negOnePow) • compNRDS R g (compNRDS R g x μ) y := by
    rw [hdK, map_sub, LinearMap.map_smul_of_tower, LinearMap.sub_apply, LinearMap.smul_apply]
  have hpre' : compNRDS R g (compNRDS R g x y) μ =
      compNRDS R g x (compNRDS R g y μ) +
        ((((l : ℤ) - 1)).negOnePow) •
          (compNRDS R g (compNRDS R g x μ) y - compNRDS R g x (compNRDS R g μ y)) := by
    have h1 : (((l : ℤ) - 1) * (((2 : ℕ) : ℤ) - 1)) = (l : ℤ) - 1 := by norm_num
    rw [h1] at hPreLie
    rw [eq_add_of_sub_eq hPreLie, add_comm]
  have hsign1 : ((k : ℤ) + (l : ℤ) - 2).negOnePow * ((l : ℤ) - 1).negOnePow =
      ((k : ℤ) - 1).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
    exact ⟨l - 1, by ring⟩
  have hsign2 : (((k * (l + 1) : ℕ) : ℤ).negOnePow) * (((k * (l + 1) : ℕ) : ℤ).negOnePow) = 1 :=
    Int.units_mul_self _
  have hsign3 : (((k * (l + 1) : ℕ) : ℤ).negOnePow) * ((k : ℤ) * ((l : ℤ) - 1)).negOnePow = 1 := by
    rw [← Int.negOnePow_add, show (((k * (l + 1) : ℕ) : ℤ) + (k : ℤ) * ((l : ℤ) - 1)) =
      2 * ((k : ℤ) * (l : ℤ)) by push_cast; ring, Int.negOnePow_two_mul]
  have hsign4 : (((k * (l + 1) : ℕ) : ℤ).negOnePow) * ((k : ℤ) - 1).negOnePow =
      -(((k * l : ℕ) : ℤ).negOnePow) := by
    rw [← Int.negOnePow_add, show (((k * (l + 1) : ℕ) : ℤ) + ((k : ℤ) - 1)) =
      ((k * l : ℕ) : ℤ) + (2 * (k : ℤ) - 1) by push_cast; ring, Int.negOnePow_add,
      show 2 * (k : ℤ) - 1 = 2 * (k : ℤ) + (-1 : ℤ) by ring, Int.negOnePow_add,
      Int.negOnePow_two_mul, Int.negOnePow_neg, Int.negOnePow_one, one_mul, mul_neg, mul_one]
  have hsign5 : (((k * (l + 1) : ℕ) : ℤ).negOnePow) * ((k : ℤ) + (l : ℤ) - 2).negOnePow =
      -(((k * l : ℕ) : ℤ).negOnePow) * ((l : ℤ) - 1).negOnePow := by
    rw [← Int.negOnePow_add, show (((k * (l + 1) : ℕ) : ℤ) + ((k : ℤ) + (l : ℤ) - 2)) =
      (((k * l : ℕ) : ℤ) + ((l : ℤ) - 1)) + (2 * (k : ℤ) - 1) by push_cast; ring,
      Int.negOnePow_add, Int.negOnePow_add, show 2 * (k : ℤ) - 1 = 2 * (k : ℤ) + (-1 : ℤ) by ring,
      Int.negOnePow_add, Int.negOnePow_two_mul, Int.negOnePow_neg, Int.negOnePow_one, one_mul,
      mul_neg, mul_one, neg_mul]
  have hcomp_x_dL : compNRDS R g x (nrDiff R g y) =
      compNRDS R g x (compNRDS R g μ y) -
        (((l : ℤ) - 1).negOnePow) • compNRDS R g x (compNRDS R g y μ) := by
    rw [hdL, map_sub, LinearMap.map_smul_of_tower]
  rw [h3, hbr1, hbr2, hcomp_dK_y, hpre', hcomp_x_dL, wedgeLieDS_lof_lof]
  have hAssoc' : compNRDS R g (compNRDS R g μ x) y - compNRDS R g μ (compNRDS R g x y) =
      (((k * (l + 1) : ℕ) : ℤ).negOnePow) •
        DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) (k + l) (wedgeLie k l K L) := hAssoc
  have hrew : (compNRDS R g (compNRDS R g μ x) y -
        ((k : ℤ) - 1).negOnePow • compNRDS R g (compNRDS R g x μ) y -
        ((k : ℤ) * ((l : ℤ) - 1)).negOnePow • compNRDS R g y (nrDiff R g x)) -
      (compNRDS R g μ (compNRDS R g x y) -
        ((k : ℤ) + (l : ℤ) - 2).negOnePow •
          (compNRDS R g x (compNRDS R g y μ) +
            ((l : ℤ) - 1).negOnePow •
              (compNRDS R g (compNRDS R g x μ) y - compNRDS R g x (compNRDS R g μ y)))) =
      (compNRDS R g (compNRDS R g μ x) y - compNRDS R g μ (compNRDS R g x y)) -
        ((k : ℤ) * ((l : ℤ) - 1)).negOnePow • compNRDS R g y (nrDiff R g x) +
        ((k : ℤ) + (l : ℤ) - 2).negOnePow • compNRDS R g x (compNRDS R g y μ) -
        ((k : ℤ) - 1).negOnePow • compNRDS R g x (compNRDS R g μ y) := by
    simp only [smul_add, smul_sub, smul_smul, hsign1]
    abel
  rw [hrew, hAssoc']
  simp only [smul_add, smul_sub, smul_smul, hsign2, hsign3, hsign4, hsign5, one_smul,
    Units.neg_smul, neg_mul]
  abel

/-- **Differential intertwining identity**:
`nrDiff ([K, L]_{FN}) = (-1)^{kl} • [dK, dL]_{NR}` on homogeneous cochains. -/
theorem nrDiff_fnBracket_lof (k l : ℕ) (K : g [⋀^Fin k]→ₗ[R] g) (L : g [⋀^Fin l]→ₗ[R] g) :
    nrDiff R g (fnBracket R g
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K)
        (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L)) =
      (((k * l : ℕ) : ℤ).negOnePow) •
        bracketNR R g
          (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K))
          (nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L)) := by
  rw [fnBracket_lof_eq_derived, LinearMap.map_smul_of_tower, map_sub, nrDiff_nrDiff, sub_zero]
  have hdK_mem : nrDiff R g (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) k K) ∈
      alternatingCochainPiece R g ((k + 1 : ℕ) : ℤ) := by
    rw [nrDiff_lof]; exact lof_mem_alternatingCochainPiece R g (k + 1) _
  have hleib := (isDGLieAlgebra_bracketNR (R := R) (g := g)).leibniz hdK_mem
    (DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) l L)
  rw [nrDiff_nrDiff, LinearMap.map_zero, LinearMap.zero_apply, zero_add] at hleib
  rw [hleib, smul_smul, show (((k + 1 : ℕ) : ℤ) + (-1 : ℤ)) = (k : ℤ) by omega,
    ← Int.negOnePow_add,
    show (((k * (l + 1) : ℕ) : ℤ) + (k : ℤ)) = ((k * l : ℕ) : ℤ) + 2 * (k : ℤ) by push_cast; ring,
    Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

/-- Naturality of `fnBracketAt` along any Lie algebra endomorphism `φ : g →ₗ⁅R⁆ g`. -/
theorem fnBracketAt_compLinearMap (k l : ℕ) (φ : g →ₗ⁅R⁆ g)
    {K : g [⋀^Fin k]→ₗ[R] g} {L : g [⋀^Fin l]→ₗ[R] g}
    (hK : K.compLinearMap φ.toLinearMap = φ.toLinearMap.compAlternatingMap K)
    (hL : L.compLinearMap φ.toLinearMap = φ.toLinearMap.compAlternatingMap L) :
    (fnBracketAt R g k l K L).compLinearMap φ.toLinearMap =
      φ.toLinearMap.compAlternatingMap (fnBracketAt R g k l K L) := by
  have hW := wedgeLie_compLinearMap k l φ hK hL
  have h1 := compNR_compLinearMap k (l + 1) φ.toLinearMap hK (nrDiffAt_compLinearMap l φ hL)
  have h2 := compNR_compLinearMap l (k + 1) φ.toLinearMap hL (nrDiffAt_compLinearMap k φ hK)
  ext v
  simp only [fnBracketAt_def, compLinearMap_apply, LinearMap.compAlternatingMap_apply,
    sub_apply, add_apply, smul_apply, domDomCongr_apply, map_sub, map_add,
    LinearMap.map_smul_of_tower]
  have hWv := congrArg (· v) hW
  have h1v := congrArg (· (v ∘ finCongr (by omega : k + (l + 1) - 1 = k + l))) h1
  have h2v := congrArg (· (v ∘ finCongr (by omega : l + (k + 1) - 1 = k + l))) h2
  simp only [compLinearMap_apply, LinearMap.compAlternatingMap_apply] at hWv h1v h2v
  change wedgeLie k l K L (fun i ↦ φ.toLinearMap (v i)) +
      (((k * l : ℕ) : ℤ).negOnePow) • compNR k (l + 1) K (nrDiffAt R g l L)
        (fun i ↦ φ.toLinearMap ((v ∘ finCongr (by omega : k + (l + 1) - 1 = k + l)) i)) -
      compNR l (k + 1) L (nrDiffAt R g k K)
        (fun i ↦ φ.toLinearMap ((v ∘ finCongr (by omega : l + (k + 1) - 1 = k + l)) i)) = _
  rw [hWv, h1v, h2v]

private lemma nrDiff_fnBracket_lof_expanded (a b : ℕ)
    (U : g [⋀^Fin a]→ₗ[R] g) (V : g [⋀^Fin b]→ₗ[R] g) :
    let u := DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) a U
    let v := DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) b V
    nrDiff R g (fnBracket R g u v) =
      (((a * b : ℕ) : ℤ).negOnePow) • compNRDS R g (nrDiff R g u) (nrDiff R g v) -
        compNRDS R g (nrDiff R g v) (nrDiff R g u) := by
  intro u v
  rw [nrDiff_fnBracket_lof a b U V]
  have hbr : bracketNR R g (nrDiff R g u) (nrDiff R g v) =
      compNRDS R g (nrDiff R g u) (nrDiff R g v) -
        (((a * b : ℕ) : ℤ).negOnePow) • compNRDS R g (nrDiff R g v) (nrDiff R g u) := by
    rw [nrDiff_lof, nrDiff_lof, bracketNR_lof_lof]
    congr 2; congr 1; push_cast; ring
  rw [hbr, smul_sub, smul_smul, Int.units_mul_self, one_smul]

private lemma fnBracket_jacobi_abel {M : Type*} [AddCommGroup M]
    (spq spr sqr : ℤˣ)
    (Wxy_z Wy_Wxz Wx_Cydz Wx_Czdy Wy_Cxdz Wy_Czdx Wz_Cxdy Wz_Cydx
      Cx_Cdydz Cx_Cdzdy Cy_Cdxdz Cy_Cdzdx Cz_Cdxdy Cz_Cdydx
      C_Cxdz_dy C_Cydz_dx C_Czdy_dx : M) :
    (Wxy_z + spq • Wy_Wxz) + sqr • Wx_Cydz - Wx_Czdy +
      (spq * spr) • (sqr • Cx_Cdydz - Cx_Cdzdy) -
      (Wz_Cydx + spq • Wy_Czdx + sqr • C_Cydz_dx - C_Czdy_dx) =
    (Wxy_z + spq • Wz_Cxdy - Wz_Cydx) +
      (spr * sqr) • (-(spq * sqr) • Wy_Cxdz + spr • Wx_Cydz +
        spq • (Cx_Cdydz + sqr • (C_Cxdz_dy - Cx_Cdzdy)) -
        (Cy_Cdxdz + spr • (C_Cydz_dx - Cy_Cdzdx))) -
      (spq • Cz_Cdxdy - Cz_Cdydx) +
      spq • (Wy_Wxz + spr • Wy_Cxdz - Wy_Czdx +
        (spq * sqr) • (spr • Cy_Cdxdz - Cy_Cdzdx) -
        (Wz_Cxdy + spq • Wx_Czdy + spr • C_Cxdz_dy -
          (Cz_Cdxdy + spq • (C_Czdy_dx - Cz_Cdydx)))) := by
  rcases Int.units_eq_one_or spq with rfl | rfl <;>
    rcases Int.units_eq_one_or spr with rfl | rfl <;>
    rcases Int.units_eq_one_or sqr with rfl | rfl <;>
    simp only [mul_one, mul_neg, neg_neg, one_smul, Units.neg_smul, smul_add, smul_sub,
      smul_neg] <;> abel

private noncomputable abbrev lofAlt (n : ℕ) (K : g [⋀^Fin n]→ₗ[R] g) : AlternatingCochain R g :=
  DirectSum.lof R ℕ (fun i ↦ g [⋀^Fin i]→ₗ[R] g) n K

private lemma fnBracket_jacobi_lof_lhs (p q r : ℕ)
    (X : g [⋀^Fin p]→ₗ[R] g) (Y : g [⋀^Fin q]→ₗ[R] g) (Z : g [⋀^Fin r]→ₗ[R] g) :
    fnBracket R g (lofAlt p X) (fnBracket R g (lofAlt q Y) (lofAlt r Z)) =
      (wedgeLieDS R g (wedgeLieDS R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) +
          ((p * q : ℕ) : ℤ).negOnePow •
            wedgeLieDS R g (lofAlt q Y) (wedgeLieDS R g (lofAlt p X) (lofAlt r Z))) +
        ((q * r : ℕ) : ℤ).negOnePow •
          wedgeLieDS R g (lofAlt p X) (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt r Z))) -
        wedgeLieDS R g (lofAlt p X) (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt q Y))) +
        (((p * q : ℕ) : ℤ).negOnePow * ((p * r : ℕ) : ℤ).negOnePow) •
          (((q * r : ℕ) : ℤ).negOnePow •
              compNRDS R g (lofAlt p X)
                (compNRDS R g (nrDiff R g (lofAlt q Y)) (nrDiff R g (lofAlt r Z))) -
            compNRDS R g (lofAlt p X)
              (compNRDS R g (nrDiff R g (lofAlt r Z)) (nrDiff R g (lofAlt q Y)))) -
        (wedgeLieDS R g (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt p X))) (lofAlt r Z) +
          ((p * q : ℕ) : ℤ).negOnePow •
            wedgeLieDS R g (lofAlt q Y) (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt p X))) +
          ((q * r : ℕ) : ℤ).negOnePow •
            compNRDS R g (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt r Z)))
              (nrDiff R g (lofAlt p X)) -
          compNRDS R g (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt q Y)))
            (nrDiff R g (lofAlt p X))) := by
  have hLHS : fnBracket R g (lofAlt p X) (fnBracket R g (lofAlt q Y) (lofAlt r Z)) =
      wedgeLieDS R g (lofAlt p X) (fnBracket R g (lofAlt q Y) (lofAlt r Z)) +
        (((p * (q + r) : ℕ) : ℤ).negOnePow) •
          compNRDS R g (lofAlt p X) (nrDiff R g (fnBracket R g (lofAlt q Y) (lofAlt r Z))) -
        compNRDS R g (fnBracket R g (lofAlt q Y) (lofAlt r Z)) (nrDiff R g (lofAlt p X)) := by
    rw [fnBracket_lof_lof, fnBracket_lof_eq_three_term p (q + r) X (fnBracketAt R g q r Y Z),
      ← fnBracket_lof_lof q r Y Z]
  have hW_jac := (isGradedLieAlgebra_wedgeLieDS (R := R) (g := g)).jacobi
    (lof_mem_alternatingCochainPiece R g p X) (lof_mem_alternatingCochainPiece R g q Y)
    (lof_mem_alternatingCochainPiece R g r Z)
  simp only [add_zero, ← Nat.cast_mul] at hW_jac
  have hWC1 := wedgeLie_compNR (q + r + (p + 1)) q r (p + 1) rfl Y Z (nrDiffAt R g p X)
  rw [← nrDiff_lof, show ((q : ℤ) * (((p + 1 : ℕ) : ℤ) - 1)) = ((p * q : ℕ) : ℤ) by
    push_cast; ring] at hWC1
  have hp_qr : ((p * (q + r) : ℕ) : ℤ).negOnePow =
      ((p * q : ℕ) : ℤ).negOnePow * ((p * r : ℕ) : ℤ).negOnePow := by
    rw [mul_add, Nat.cast_add, Int.negOnePow_add]
  rw [hLHS, nrDiff_fnBracket_lof_expanded q r Y Z, fnBracket_lof_eq_three_term q r Y Z]
  simp only [lofAlt, map_sub, map_add, LinearMap.map_smul_of_tower,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hW_jac, hWC1, hp_qr]

private lemma fnBracket_jacobi_lof_rhs1 (p q r : ℕ)
    (X : g [⋀^Fin p]→ₗ[R] g) (Y : g [⋀^Fin q]→ₗ[R] g) (Z : g [⋀^Fin r]→ₗ[R] g) :
    fnBracket R g (fnBracket R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) =
      (wedgeLieDS R g (wedgeLieDS R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) +
          ((p * q : ℕ) : ℤ).negOnePow •
            wedgeLieDS R g (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt q Y))) (lofAlt r Z) -
          wedgeLieDS R g (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt p X))) (lofAlt r Z)) +
        (((p * r : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow) •
          (-(((p * q : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow) •
              wedgeLieDS R g (lofAlt q Y) (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z))) +
            ((p * r : ℕ) : ℤ).negOnePow •
              wedgeLieDS R g (lofAlt p X) (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt r Z))) +
            ((p * q : ℕ) : ℤ).negOnePow •
              (compNRDS R g (lofAlt p X)
                  (compNRDS R g (nrDiff R g (lofAlt q Y)) (nrDiff R g (lofAlt r Z))) +
                ((q * r : ℕ) : ℤ).negOnePow •
                  (compNRDS R g (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z)))
                      (nrDiff R g (lofAlt q Y)) -
                    compNRDS R g (lofAlt p X)
                      (compNRDS R g (nrDiff R g (lofAlt r Z)) (nrDiff R g (lofAlt q Y))))) -
            (compNRDS R g (lofAlt q Y)
                (compNRDS R g (nrDiff R g (lofAlt p X)) (nrDiff R g (lofAlt r Z))) +
              ((p * r : ℕ) : ℤ).negOnePow •
                (compNRDS R g (compNRDS R g (lofAlt q Y) (nrDiff R g (lofAlt r Z)))
                    (nrDiff R g (lofAlt p X)) -
                  compNRDS R g (lofAlt q Y)
                    (compNRDS R g (nrDiff R g (lofAlt r Z)) (nrDiff R g (lofAlt p X)))))) -
        (((p * q : ℕ) : ℤ).negOnePow •
            compNRDS R g (lofAlt r Z)
              (compNRDS R g (nrDiff R g (lofAlt p X)) (nrDiff R g (lofAlt q Y))) -
          compNRDS R g (lofAlt r Z)
            (compNRDS R g (nrDiff R g (lofAlt q Y)) (nrDiff R g (lofAlt p X)))) := by
  have hRHS1 : fnBracket R g (fnBracket R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) =
      wedgeLieDS R g (fnBracket R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) +
        ((((p + q) * r : ℕ) : ℤ).negOnePow) •
          compNRDS R g (fnBracket R g (lofAlt p X) (lofAlt q Y)) (nrDiff R g (lofAlt r Z)) -
        compNRDS R g (lofAlt r Z) (nrDiff R g (fnBracket R g (lofAlt p X) (lofAlt q Y))) := by
    rw [fnBracket_lof_lof, fnBracket_lof_eq_three_term (p + q) r (fnBracketAt R g p q X Y) Z,
      ← fnBracket_lof_lof p q X Y]
  have hWC2 := wedgeLie_compNR (p + q + (r + 1)) p q (r + 1) rfl X Y (nrDiffAt R g r Z)
  rw [← nrDiff_lof, show ((p : ℤ) * (((r + 1 : ℕ) : ℤ) - 1)) = ((p * r : ℕ) : ℤ) by
    push_cast; ring] at hWC2
  have hWs_y_xdz :
      wedgeLieDS R g (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z))) (lofAlt q Y) =
        -((((p * q : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow) •
          wedgeLieDS R g (lofAlt q Y) (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z)))) := by
    have hmem : compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z)) ∈
        alternatingCochainPiece R g ((p + r : ℕ) : ℤ) := by
      simp only [lofAlt]
      rw [nrDiff_lof, compNRDS_lof_lof,
        ← lof_domDomCongr_finCongr (by omega : p + (r + 1) - 1 = p + r)]
      exact lof_mem_alternatingCochainPiece R g (p + r) _
    have h := (isGradedLieAlgebra_wedgeLieDS (R := R) (g := g)).skew
      (lof_mem_alternatingCochainPiece R g q Y) hmem
    have hs : ((q : ℤ) + 0) * (((p + r : ℕ) : ℤ) + 0) =
        ((p * q : ℕ) : ℤ) + ((q * r : ℕ) : ℤ) := by push_cast; ring
    rw [hs, Int.negOnePow_add] at h
    exact h
  have hPL_x' := compNRDS_right_preLie_lof R g p (q + 1) (r + 1) X
    (nrDiffAt R g q Y) (nrDiffAt R g r Z)
  rw [← nrDiff_lof, ← nrDiff_lof,
    show (((q + 1 : ℕ) : ℤ) - 1) * (((r + 1 : ℕ) : ℤ) - 1) = ((q * r : ℕ) : ℤ) by
      push_cast; ring] at hPL_x'
  have hPL_x'' := (eq_add_of_sub_eq hPL_x').trans (add_comm _ _)
  have hPL_y' := compNRDS_right_preLie_lof R g q (p + 1) (r + 1) Y
    (nrDiffAt R g p X) (nrDiffAt R g r Z)
  rw [← nrDiff_lof, ← nrDiff_lof,
    show (((p + 1 : ℕ) : ℤ) - 1) * (((r + 1 : ℕ) : ℤ) - 1) = ((p * r : ℕ) : ℤ) by
      push_cast; ring] at hPL_y'
  have hPL_y'' := (eq_add_of_sub_eq hPL_y').trans (add_comm _ _)
  have hpq_r : (((p + q) * r : ℕ) : ℤ).negOnePow =
      ((p * r : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow := by
    rw [add_mul, Nat.cast_add, Int.negOnePow_add]
  rw [hRHS1, nrDiff_fnBracket_lof_expanded p q X Y, fnBracket_lof_eq_three_term p q X Y]
  simp only [lofAlt, map_sub, map_add, LinearMap.map_smul_of_tower,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hWC2, hWs_y_xdz, hPL_x'',
    hPL_y'', hpq_r, Units.neg_smul]

private lemma fnBracket_jacobi_lof_rhs2 (p q r : ℕ)
    (X : g [⋀^Fin p]→ₗ[R] g) (Y : g [⋀^Fin q]→ₗ[R] g) (Z : g [⋀^Fin r]→ₗ[R] g) :
    fnBracket R g (lofAlt q Y) (fnBracket R g (lofAlt p X) (lofAlt r Z)) =
      wedgeLieDS R g (lofAlt q Y) (wedgeLieDS R g (lofAlt p X) (lofAlt r Z)) +
        ((p * r : ℕ) : ℤ).negOnePow •
          wedgeLieDS R g (lofAlt q Y) (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z))) -
        wedgeLieDS R g (lofAlt q Y) (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt p X))) +
        (((p * q : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow) •
          (((p * r : ℕ) : ℤ).negOnePow •
              compNRDS R g (lofAlt q Y)
                (compNRDS R g (nrDiff R g (lofAlt p X)) (nrDiff R g (lofAlt r Z))) -
            compNRDS R g (lofAlt q Y)
              (compNRDS R g (nrDiff R g (lofAlt r Z)) (nrDiff R g (lofAlt p X)))) -
        (wedgeLieDS R g (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt q Y))) (lofAlt r Z) +
          ((p * q : ℕ) : ℤ).negOnePow •
            wedgeLieDS R g (lofAlt p X) (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt q Y))) +
          ((p * r : ℕ) : ℤ).negOnePow •
            compNRDS R g (compNRDS R g (lofAlt p X) (nrDiff R g (lofAlt r Z)))
              (nrDiff R g (lofAlt q Y)) -
          (compNRDS R g (lofAlt r Z)
              (compNRDS R g (nrDiff R g (lofAlt p X)) (nrDiff R g (lofAlt q Y))) +
            ((p * q : ℕ) : ℤ).negOnePow •
              (compNRDS R g (compNRDS R g (lofAlt r Z) (nrDiff R g (lofAlt q Y)))
                  (nrDiff R g (lofAlt p X)) -
                compNRDS R g (lofAlt r Z)
                  (compNRDS R g (nrDiff R g (lofAlt q Y)) (nrDiff R g (lofAlt p X)))))) := by
  have hRHS2 : fnBracket R g (lofAlt q Y) (fnBracket R g (lofAlt p X) (lofAlt r Z)) =
      wedgeLieDS R g (lofAlt q Y) (fnBracket R g (lofAlt p X) (lofAlt r Z)) +
        (((q * (p + r) : ℕ) : ℤ).negOnePow) •
          compNRDS R g (lofAlt q Y) (nrDiff R g (fnBracket R g (lofAlt p X) (lofAlt r Z))) -
        compNRDS R g (fnBracket R g (lofAlt p X) (lofAlt r Z)) (nrDiff R g (lofAlt q Y)) := by
    rw [fnBracket_lof_lof, fnBracket_lof_eq_three_term q (p + r) Y (fnBracketAt R g p r X Z),
      ← fnBracket_lof_lof p r X Z]
  have hWC3 := wedgeLie_compNR (p + r + (q + 1)) p r (q + 1) rfl X Z (nrDiffAt R g q Y)
  rw [← nrDiff_lof, show ((p : ℤ) * (((q + 1 : ℕ) : ℤ) - 1)) = ((p * q : ℕ) : ℤ) by
    push_cast; ring] at hWC3
  have hPL_z' := compNRDS_right_preLie_lof R g r (p + 1) (q + 1) Z
    (nrDiffAt R g p X) (nrDiffAt R g q Y)
  rw [← nrDiff_lof, ← nrDiff_lof,
    show (((p + 1 : ℕ) : ℤ) - 1) * (((q + 1 : ℕ) : ℤ) - 1) = ((p * q : ℕ) : ℤ) by
      push_cast; ring] at hPL_z'
  have hPL_z'' := (eq_add_of_sub_eq hPL_z').trans (add_comm _ _)
  have hq_pr : ((q * (p + r) : ℕ) : ℤ).negOnePow =
      ((p * q : ℕ) : ℤ).negOnePow * ((q * r : ℕ) : ℤ).negOnePow := by
    rw [mul_add, mul_comm q p, Nat.cast_add, Int.negOnePow_add]
  rw [hRHS2, nrDiff_fnBracket_lof_expanded p r X Z, fnBracket_lof_eq_three_term p r X Z]
  simp only [lofAlt, map_sub, map_add, LinearMap.map_smul_of_tower,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, hWC3, hPL_z'', hq_pr]

private lemma fnBracket_jacobi_lof (p q r : ℕ)
    (X : g [⋀^Fin p]→ₗ[R] g) (Y : g [⋀^Fin q]→ₗ[R] g) (Z : g [⋀^Fin r]→ₗ[R] g) :
    fnBracket R g (lofAlt p X) (fnBracket R g (lofAlt q Y) (lofAlt r Z)) =
      fnBracket R g (fnBracket R g (lofAlt p X) (lofAlt q Y)) (lofAlt r Z) +
        (((p * q : ℕ) : ℤ).negOnePow) •
          fnBracket R g (lofAlt q Y) (fnBracket R g (lofAlt p X) (lofAlt r Z)) := by
  rw [fnBracket_jacobi_lof_lhs p q r X Y Z, fnBracket_jacobi_lof_rhs1 p q r X Y Z,
    fnBracket_jacobi_lof_rhs2 p q r X Y Z]
  apply fnBracket_jacobi_abel

/-- **Frölicher–Nijenhuis Graded Lie Algebra Theorem**: `(AlternatingCochain R g, fnBracket R g)`
is a graded Lie algebra of degree `0` over any commutative ring `R`. -/
theorem isGradedLieAlgebra_fnBracket :
    TauCeti.IsGradedLieAlgebra (alternatingCochainPiece R g) 0 (fnBracket R g) where
  bracket_mem {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L, rfl⟩ := hy
        rw [fnBracket_lof_lof]
        have hdeg : Int.ofNat p + Int.ofNat q + (0 : ℤ) = ((p + q : ℕ) : ℤ) := by
          change (p : ℤ) + (q : ℤ) + 0 = _; omega
        rw [hdeg]
        exact lof_mem_alternatingCochainPiece R g (p + q) (fnBracketAt R g p q K L)
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  skew {p q x y} hx hy := by
    rcases p with p | m
    · obtain ⟨K, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨L, rfl⟩ := hy
        rw [fnBracket_lof_eq_three_term q p L K, fnBracket_lof_eq_three_term p q K L]
        have hW := (isGradedLieAlgebra_wedgeLieDS (R := R) (g := g)).skew
          (lof_mem_alternatingCochainPiece R g p K) (lof_mem_alternatingCochainPiece R g q L)
        simp only [Int.ofNat_eq_natCast, add_zero] at hW ⊢
        rw [hW, mul_comm q p, Nat.cast_mul, smul_sub, smul_add, smul_smul, Int.units_mul_self,
          one_smul]
        abel
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp
  jacobi {p q r x y z} hx hy hz := by
    rcases p with p | m
    · obtain ⟨X, rfl⟩ := hx
      rcases q with q | n
      · obtain ⟨Y, rfl⟩ := hy
        rcases r with r | o
        · obtain ⟨Z, rfl⟩ := hz
          simpa [Int.ofNat_eq_natCast] using fnBracket_jacobi_lof p q r X Y Z
        · have hz0 : z = 0 := hz; subst hz0; simp
      · have hy0 : y = 0 := hy; subst hy0; simp
    · have hx0 : x = 0 := hx; subst hx0; simp

/-- Explicit `(1, 1)` Nijenhuis torsion formula:
`[N, N]_{FN}(x, y) = 2 • (⁅N x, N y⁆ - N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆))`. -/
theorem fnBracketAt_one_one_apply (N : g [⋀^Fin 1]→ₗ[R] g) (x y : g) :
    fnBracketAt R g 1 1 N N ![x, y] =
      2 • (⁅N ![x], N ![y]⁆ - N ![⁅N ![x], y⁆ + ⁅x, N ![y]⁆ - N ![⁅x, y⁆]]) := by
  rw [fnBracketAt_def]
  simp only [sub_apply, add_apply, domDomCongr_apply, mul_one, Nat.cast_one, Int.negOnePow_one,
    Units.neg_smul, one_smul, _root_.neg_apply]
  have hW : wedgeLie 1 1 N N ![x, y] = 2 • ⁅N ![x], N ![y]⁆ := by
    have hcur := congrArg (· ![y]) (curryLeft_wedgeLie_succ_succ N N x)
    simp only [curryLeft_apply_apply, domDomCongr_apply, add_apply, smul_apply,
      wedgeLie_zero_left, wedgeLie_zero_right] at hcur
    have hv : Matrix.vecCons x ![y] ∘ finCongr (by omega : 1 + 1 = 0 + 0 + 1 + 1) = ![x, y] := by
      ext i; fin_cases i <;> rfl
    rw [← hv, hcur]
    have hy2 : (![y] ∘ finCongr (by omega : 1 + 0 = 0 + 0 + 1)) ∘
        finCongr (by omega : 0 + 1 = 1 + 0) = ![y] := by ext i; fin_cases i; rfl
    have hy3 : ![y] ∘ finCongr (by omega : 0 + 1 = 0 + 0 + 1) = ![y] := by ext i; fin_cases i; rfl
    rw [hy2, hy3, show ((-1 : ℤˣ) ^ (0 + 1)) = -1 by decide, Units.neg_smul, one_smul,
      ← lie_skew (N ![x]) (N ![y]), two_nsmul]
  have hC : compNR 1 2 N (nrDiffAt R g 1 N)
        (![x, y] ∘ finCongr (by omega : 1 + 2 - 1 = 1 + 1)) =
      N ![⁅N ![x], y⁆ + ⁅x, N ![y]⁆ - N ![⁅x, y⁆]] := by
    rw [compNR_one_left]
    have hv : (![x, y] ∘ finCongr (by omega : 1 + 2 - 1 = 1 + 1)) ∘
        finCongr (by omega : 2 = 1 + 2 - 1) = ![x, y] := by ext i; fin_cases i <;> rfl
    rw [hv, nrDiffAt_one_apply]
  rw [hW, hC, two_nsmul, two_nsmul]
  abel

end FrolicherNijenhuis

end LieAlgebra
