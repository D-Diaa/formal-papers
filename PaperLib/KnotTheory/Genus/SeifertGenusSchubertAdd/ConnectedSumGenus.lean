/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Genus.SeifertGenusSchubertAdd.SeifertEulerGenus
public import TauCeti.KnotTheory.ConnectedSum.Basic
public import TauCeti.KnotTheory.SeifertSurface.Basic

import PaperLib.KnotTheory.Concordance.ConnectedSum.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.GroupTheory.Perm.SwapFactors
import TauCeti.KnotTheory.BraidWord.SeifertMatrix.ConnectedSum

import all TauCeti.KnotTheory.Markov.Basic

/-!
# Connected-Sum Genus Additivity Algebra and Smooth Seifert Genus Bridges

This module develops connected-sum invariants on Markov braids
(`PaperLib.KnotTheory.Genus.markovConnectedSum`) and smooth circle embeddings
(`TauCeti.seifertGenus`) unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Connected-sum component count and Conway polynomial multiplicativity**: we define
   `PaperLib.KnotTheory.Genus.markovConnectedSum`, prove the component-count law
   `(markovConnectedSum β₁ β₂).componentCount + 1 = β₁.componentCount + β₂.componentCount`,
   construct the explicit block-diagonal Seifert-matrix equivalence for `w₁.connectedSum w₂`, and
   deduce Conway polynomial multiplicativity.
2. **Genus additivity algebra and Alexander lower bound**: we prove
   `PaperLib.KnotTheory.Genus.algebraicGenus_markovConnectedSum`,
   `PaperLib.KnotTheory.Genus.seifertGenus_connectedSumAdd_alexanderLower`, non-existence of
   connected-sum inverses when `β₁.conwayPolynomial ≠ 1`, exact `braidSeifertGenus` additivity
   for homogeneous knot words (together with concrete trefoil connected-sum calculations), and
   right stabilization invariance.
3. **Smooth Seifert genus invariance bridges**: ambient-isotopy, turn-over, connected-sum
   commutativity/unit, and reverse-mirror invariance for `TauCeti.seifertGenus`.

## Main definitions

* `PaperLib.KnotTheory.Genus.markovConnectedSum`: braid-level connected sum of two Markov braids.

## Main results

* `PaperLib.KnotTheory.Genus.componentCount_markovConnectedSum`,
  `PaperLib.KnotTheory.Genus.isKnotMarkov_markovConnectedSum_iff`: component-count law and knot
  characterization for `markovConnectedSum`.
* `PaperLib.KnotTheory.Genus.exists_seifertMatrix_connectedSum_eq_fromBlocks`,
  `PaperLib.KnotTheory.Genus.conwayPolynomial_fromBlocks_zero`,
  `PaperLib.KnotTheory.Genus.conwayPolynomial_markovConnectedSum`: block-diagonalization of the
  connected-sum Seifert matrix and multiplicativity of the Conway polynomial.
* `PaperLib.KnotTheory.Genus.algebraicGenus_markovConnectedSum`,
  `PaperLib.KnotTheory.Genus.seifertGenus_connectedSumAdd_alexanderLower`,
  `PaperLib.KnotTheory.Genus.not_markovEquiv_unknot_markovConnectedSum`,
  `PaperLib.KnotTheory.Genus.not_markovEquiv_unknot_markovConnectedSum_of_algebraicGenus_pos`:
  algebraic genus additivity, Alexander lower bound, and non-cancellation.
* `PaperLib.KnotTheory.Genus.isHomogeneousWord_connectedSum`,
  `PaperLib.KnotTheory.Genus.braidSeifertGenus_markovConnectedSum_of_isHomogeneousWord`,
  `PaperLib.KnotTheory.Genus.braidSeifertGenus_markovConnectedSum_trefoil`: exact homogeneous
  genus additivity and trefoil connected-sum calculation.
* `PaperLib.KnotTheory.Genus.markovEquiv_markovConnectedSum_stabilize_right`,
  `PaperLib.KnotTheory.Genus.markovEquiv_markovConnectedSum_stabilizeInv_right`: right stabilization
  invariance under connected sum.
* `PaperLib.KnotTheory.Genus.seifertGenus_eq_of_smoothAmbientIsotopic`,
  `PaperLib.KnotTheory.Genus.seifertGenus_turnOver`,
  `PaperLib.KnotTheory.Genus.seifertGenus_connectedSum_comm`,
  `PaperLib.KnotTheory.Genus.seifertGenus_connectedSum_greatCircle`,
  `PaperLib.KnotTheory.Genus.seifertGenus_greatCircle_connectedSum`,
  `PaperLib.KnotTheory.Genus.seifertGenus_reverseMirror`: invariance bridges for smooth
  `TauCeti.seifertGenus`.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Springer-Verlag, New York, Chapters 2, 6, and 8, ISBN 0-387-98254-X.
* G. Burde and H. Zieschang, *Knots* (2003), 2nd ed., De Gruyter Studies in Mathematics 5,
  Walter de Gruyter, Berlin, Chapters 2, 3, and 8, ISBN 3-11-017005-1.
* J. S. Birman, *Braids, Links, and Mapping Class Groups* (1974), Annals of Mathematics Studies 82,
  Princeton University Press, Chapters 1 and 3, ISBN 0-691-08149-2.

## Tags

knot theory, connected sum, Seifert genus, Conway polynomial, Schubert additivity
-/

public section

namespace PaperLib.KnotTheory.Genus

open Equiv Equiv.Perm LaurentPolynomial Matrix Polynomial TauCeti TauCeti.BraidGroup
open scoped Manifold

section ConnectedSumAdditivity

/-- The braid-level **connected sum** of two Markov braids. -/
def markovConnectedSum (β₁ β₂ : MarkovBraid) : MarkovBraid :=
  ⟨β₁.predStrands + β₂.predStrands,
    BraidGroup.castAdd β₂.predStrands β₁.braid * BraidGroup.natAdd β₁.predStrands β₂.braid⟩

/-- Defining formula for `markovConnectedSum`. -/
theorem markovConnectedSum_def (β₁ β₂ : MarkovBraid) :
    markovConnectedSum β₁ β₂ = ⟨β₁.predStrands + β₂.predStrands,
      BraidGroup.castAdd β₂.predStrands β₁.braid *
        BraidGroup.natAdd β₁.predStrands β₂.braid⟩ := (rfl)

private theorem markovBraid_componentCount_eq (β : MarkovBraid) :
    β.componentCount = orbitCount (permHom (β.predStrands + 1) β.braid) := (rfl)

private theorem permHom_castAdd (n m : ℕ) (b : BraidGroup (n + 1)) :
    permHom (n + m + 1) (BraidGroup.castAdd m b) =
      (permHom (n + 1) b).viaEmbedding (Fin.castLEEmb (by omega)) := by
  let ι : Fin (n + 1) ↪ Fin (n + m + 1) := Fin.castLEEmb (by omega)
  have hhom : (permHom (n + m + 1)).comp (BraidGroup.castAdd m) =
      (viaEmbeddingHom ι).comp (permHom (n + 1)) := by
    apply BraidGroup.hom_ext
    intro k
    ext p
    simp only [MonoidHom.comp_apply, castAdd_sigma, permHom_sigma, viaEmbeddingHom_apply]
    by_cases hp : p.val < n + 1
    · have hmem : p = ι ⟨p.val, hp⟩ := Fin.ext rfl
      rw [hmem, viaEmbedding_apply]
      simp [ι, val_transposition_apply]
    · have hnot : p ∉ Set.range ι := by
        rintro ⟨i, hi⟩
        have hval : i.val = p.val := congrArg Fin.val hi
        omega
      rw [viaEmbedding_apply_of_notMem _ ι _ hnot]
      simp only [val_transposition_apply, Fin.val_castAdd]
      have hk : k.val < n := k.isLt
      split_ifs <;> omega
  exact DFunLike.congr_fun hhom b

private theorem permHom_natAdd (n m : ℕ) (b : BraidGroup (m + 1)) :
    permHom (n + m + 1) (BraidGroup.natAdd n b) =
      (permHom (m + 1) b).viaEmbedding (Fin.natAddEmb n) := by
  let ι : Fin (m + 1) ↪ Fin (n + m + 1) := Fin.natAddEmb n
  have hhom : (permHom (n + m + 1)).comp (BraidGroup.natAdd n) =
      (viaEmbeddingHom ι).comp (permHom (m + 1)) := by
    apply BraidGroup.hom_ext
    intro k
    ext p
    simp only [MonoidHom.comp_apply, natAdd_sigma, permHom_sigma, viaEmbeddingHom_apply]
    by_cases hp : n ≤ p.val
    · let j : Fin (m + 1) := ⟨p.val - n, by omega⟩
      have hmem : p = ι j := Fin.ext (by simp [ι, j, Fin.natAddEmb_apply]; omega)
      rw [hmem, viaEmbedding_apply]
      simp only [ι, Fin.natAddEmb_apply, Fin.val_natAdd, val_transposition_apply]
      split_ifs <;> omega
    · have hnot : p ∉ Set.range ι := by
        rintro ⟨j, hj⟩
        have hval : n + j.val = p.val := by
          simpa [ι, Fin.natAddEmb_apply] using congrArg Fin.val hj
        omega
      rw [viaEmbedding_apply_of_notMem _ ι _ hnot]
      simp only [val_transposition_apply, Fin.val_natAdd]
      split_ifs <;> omega
  exact DFunLike.congr_fun hhom b

private theorem permHom_castAdd_castLE {n m : ℕ} (b : BraidGroup (n + 1)) (i : Fin (n + 1)) :
    permHom (n + m + 1) (BraidGroup.castAdd m b) (Fin.castLE (by omega) i) =
      Fin.castLE (by omega) (permHom (n + 1) b i) := by
  rw [permHom_castAdd]
  exact viaEmbedding_apply (permHom (n + 1) b) (Fin.castLEEmb _) i

private theorem permHom_castAdd_of_gt {n m : ℕ} (b : BraidGroup (n + 1))
    {p : Fin (n + m + 1)} (hp : n < p.val) :
    permHom (n + m + 1) (BraidGroup.castAdd m b) p = p := by
  rw [permHom_castAdd]
  apply viaEmbedding_apply_of_notMem
  rintro ⟨i, hi⟩
  have hval : i.val = p.val := congrArg Fin.val hi
  omega

private theorem permHom_natAdd_natAdd {n m : ℕ} (b : BraidGroup (m + 1)) (j : Fin (m + 1)) :
    permHom (n + m + 1) (BraidGroup.natAdd n b) (Fin.natAdd n j) =
      Fin.natAdd n (permHom (m + 1) b j) := by
  rw [permHom_natAdd]
  exact viaEmbedding_apply (permHom (m + 1) b) (Fin.natAddEmb n) j

private theorem permHom_natAdd_of_lt {n m : ℕ} (b : BraidGroup (m + 1))
    {p : Fin (n + m + 1)} (hp : p.val < n) :
    permHom (n + m + 1) (BraidGroup.natAdd n b) p = p := by
  rw [permHom_natAdd]
  apply viaEmbedding_apply_of_notMem
  rintro ⟨j, hj⟩
  have hval : n + j.val = p.val := by simpa [Fin.natAddEmb_apply] using congrArg Fin.val hj
  omega

private def connectedSumStrandEquiv (n m : ℕ) :
    Fin (n + 1) ⊕ Fin (m + 1) ≃ Option (Fin (n + m + 1)) where
  toFun := Sum.elim (fun i ↦ some (Fin.castLE (by omega) i))
    (fun j ↦ if j = 0 then none else some (Fin.natAdd n j))
  invFun
    | none => Sum.inr 0
    | some p => if hp : p.val < n + 1 then Sum.inl ⟨p.val, hp⟩ else Sum.inr ⟨p.val - n, by omega⟩
  left_inv := by
    rintro (i | j)
    · simp only [Sum.elim_inl, Fin.val_castLE, i.isLt, ↓reduceDIte]
    · by_cases hj : j = 0
      · subst hj
        simp
      · have hpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
        simp only [Sum.elim_inr, hj, ↓reduceIte, Fin.val_natAdd,
          show ¬ (n + j.val < n + 1) by omega, ↓reduceDIte]
        exact congrArg Sum.inr (Fin.ext (by simp))
  right_inv := by
    rintro (_ | p)
    · rfl
    · by_cases hp : p.val < n + 1
      · simp only [hp, ↓reduceDIte, Sum.elim_inl]
        exact congrArg some (Fin.ext rfl)
      · have hne : (⟨p.val - n, by omega⟩ : Fin (m + 1)) ≠ 0 :=
          fun h ↦ by
            have hval := congrArg Fin.val h
            simp at hval
            omega
        simp only [hp, ↓reduceDIte, Sum.elim_inr, hne, ↓reduceIte]
        exact congrArg some (Fin.ext (by simp; omega))

private theorem connectedSumStrandEquiv_inl {n m : ℕ} (i : Fin (n + 1)) :
    connectedSumStrandEquiv n m (Sum.inl i) = some (Fin.castLE (by omega) i) := rfl

private theorem connectedSumStrandEquiv_inr_zero (n m : ℕ) :
    connectedSumStrandEquiv n m (Sum.inr (0 : Fin (m + 1))) = none := by
  simp [connectedSumStrandEquiv]

private theorem connectedSumStrandEquiv_inr_of_ne_zero {n m : ℕ} {j : Fin (m + 1)} (hj : j ≠ 0) :
    connectedSumStrandEquiv n m (Sum.inr j) = some (Fin.natAdd n j) := by
  simp [connectedSumStrandEquiv, hj]

private theorem permCongr_sumCongr_left_eq_optionCongr {n m : ℕ} (b₁ : BraidGroup (n + 1)) :
    (connectedSumStrandEquiv n m).permCongr (Perm.sumCongr (permHom (n + 1) b₁) 1) =
      Equiv.optionCongr (permHom (n + m + 1) (BraidGroup.castAdd m b₁)) := by
  let e := connectedSumStrandEquiv n m
  apply Equiv.Perm.ext
  intro o
  obtain ⟨x, rfl⟩ := e.surjective o
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rcases x with i | j
  · rw [Perm.sumCongr_apply, Sum.map_inl, connectedSumStrandEquiv_inl, connectedSumStrandEquiv_inl,
      Equiv.optionCongr_apply, Option.map_some]
    exact congrArg some (permHom_castAdd_castLE b₁ i).symm
  · by_cases hj : j = 0
    · subst hj
      simp [e, connectedSumStrandEquiv_inr_zero]
    · have hgt : n < (Fin.natAdd n j).val := by
        have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [Fin.val_natAdd]
        omega
      rw [Perm.sumCongr_apply, Sum.map_inr, Perm.one_apply,
        connectedSumStrandEquiv_inr_of_ne_zero hj, Equiv.optionCongr_apply, Option.map_some]
      exact congrArg some (permHom_castAdd_of_gt b₁ hgt).symm

private theorem swap_mul_permCongr_sumCongr_right_eq_optionCongr {n m : ℕ}
    (b₂ : BraidGroup (m + 1)) :
    let e := connectedSumStrandEquiv n m
    let p₀ : Fin (n + m + 1) := Fin.castLE (by omega) (Fin.last n)
    let sw : Perm (Option (Fin (n + m + 1))) := Equiv.swap (some p₀) none
    sw * e.permCongr (Perm.sumCongr 1 (permHom (m + 1) b₂)) * sw =
      Equiv.optionCongr (permHom (n + m + 1) (BraidGroup.natAdd n b₂)) := by
  intro e p₀ sw
  have hp₀_nat : p₀ = Fin.natAdd n (0 : Fin (m + 1)) := Fin.ext (by simp [p₀])
  have hsw_inr (j : Fin (m + 1)) : sw (e (Sum.inr j)) = some (Fin.natAdd n j) := by
    by_cases hj : j = 0
    · subst hj
      rw [← hp₀_nat, connectedSumStrandEquiv_inr_zero]
      simp [sw]
    · have hne : Fin.natAdd n j ≠ p₀ := by
        rw [hp₀_nat]
        exact fun h ↦ hj ((Fin.natAdd_inj n).1 h)
      rw [connectedSumStrandEquiv_inr_of_ne_zero hj]
      exact Equiv.swap_apply_of_ne_of_ne (mt Option.some.inj hne) (Option.some_ne_none _)
  apply Equiv.Perm.ext
  intro o
  obtain ⟨x, rfl⟩ := e.surjective o
  rcases x with i | j
  · by_cases hi : i = Fin.last n
    · subst hi
      have hsw_last : sw (e (Sum.inl (Fin.last n))) = e (Sum.inr 0) := by
        rw [connectedSumStrandEquiv_inl, connectedSumStrandEquiv_inr_zero]
        exact Equiv.swap_apply_left (some p₀) none
      simp only [Perm.coe_mul, Function.comp_apply, hsw_last, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr, hsw_inr,
        Equiv.optionCongr_apply]
      rw [connectedSumStrandEquiv_inl, Option.map_some]
      change some (Fin.natAdd n (permHom (m + 1) b₂ 0)) =
        some (permHom (n + m + 1) (BraidGroup.natAdd n b₂) p₀)
      rw [hp₀_nat, permHom_natAdd_natAdd]
    · have hiLt := i.isLt
      have hine : i.val ≠ n := fun h ↦ hi (Fin.ext h)
      have hlt : (Fin.castLE (by omega) i : Fin (n + m + 1)).val < n := by
        simp
        omega
      have hne : Fin.castLE (by omega) i ≠ p₀ :=
        fun h ↦ hi (Fin.ext (by simpa [p₀] using congrArg Fin.val h))
      have hfix : sw (e (Sum.inl i)) = e (Sum.inl i) := by
        rw [connectedSumStrandEquiv_inl]
        exact Equiv.swap_apply_of_ne_of_ne (mt Option.some.inj hne) (Option.some_ne_none _)
      simp only [Perm.coe_mul, Function.comp_apply, hfix, Equiv.permCongr_apply,
        Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inl, Perm.one_apply,
        Equiv.optionCongr_apply]
      rw [connectedSumStrandEquiv_inl, Option.map_some]
      exact congrArg some (permHom_natAdd_of_lt b₂ hlt).symm
  · simp only [Perm.coe_mul, Function.comp_apply]
    by_cases hj : j = 0
    · subst hj
      have hsw0 : sw none = e (Sum.inl (Fin.last n)) := by
        rw [connectedSumStrandEquiv_inl]
        exact Equiv.swap_apply_right (some p₀) none
      have hswn : sw (e (Sum.inl (Fin.last n))) = none := by
        rw [connectedSumStrandEquiv_inl]
        exact Equiv.swap_apply_left (some p₀) none
      rw [connectedSumStrandEquiv_inr_zero, hsw0, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Perm.sumCongr_apply, Sum.map_inl, Perm.one_apply, hswn]
      rfl
    · have hfix : sw (e (Sum.inr j)) = e (Sum.inr j) := by
        rw [hsw_inr j, connectedSumStrandEquiv_inr_of_ne_zero hj]
      rw [hfix, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply, Sum.map_inr,
        hsw_inr]
      rw [connectedSumStrandEquiv_inr_of_ne_zero hj, Equiv.optionCongr_apply, Option.map_some]
      exact congrArg some (permHom_natAdd_natAdd b₂ j).symm

/-- **Component-count law for braid connected sum**:
`(markovConnectedSum β₁ β₂).componentCount + 1 = β₁.componentCount + β₂.componentCount`. -/
theorem componentCount_markovConnectedSum (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).componentCount + 1 = β₁.componentCount + β₂.componentCount := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  simp only [markovConnectedSum_def, markovBraid_componentCount_eq, map_mul]
  -- Step 1: Embed `Fin (n + 1) ⊕ Fin (m + 1)` into `Option (Fin (n + m + 1))` and split factors
  let σ₁ := permHom (n + 1) b₁
  let σ₂ := permHom (m + 1) b₂
  let ρ₁ := permHom (n + m + 1) (BraidGroup.castAdd m b₁)
  let ρ₂ := permHom (n + m + 1) (BraidGroup.natAdd n b₂)
  let e := connectedSumStrandEquiv n m
  let p₀ : Fin (n + m + 1) := Fin.castLE (by omega) (Fin.last n)
  let α₁ : Perm (Option (Fin (n + m + 1))) := e.permCongr (Perm.sumCongr σ₁ 1)
  let α₂ : Perm (Option (Fin (n + m + 1))) := e.permCongr (Perm.sumCongr 1 σ₂)
  let sw : Perm (Option (Fin (n + m + 1))) := Equiv.swap (some p₀) none
  have hmul_eq : α₁ * α₂ = e.permCongr (Perm.sumCongr σ₁ σ₂) := by
    rw [← Equiv.permCongr_mul]
    congr 1
    apply Equiv.Perm.ext
    rintro (i | j) <;> simp
  have hcomm : α₁ * α₂ = α₂ * α₁ := by
    rw [hmul_eq, ← Equiv.permCongr_mul]
    congr 1
    apply Equiv.Perm.ext
    rintro (i | j) <;> simp
  -- Step 2: Match `α₁` with `optionCongr ρ₁` and `sw * α₂ * sw` with `optionCongr ρ₂`
  have hα₁ : α₁ = Equiv.optionCongr ρ₁ := permCongr_sumCongr_left_eq_optionCongr b₁
  have hα₂ : sw * α₂ * sw = Equiv.optionCongr ρ₂ :=
    swap_mul_permCongr_sumCongr_right_eq_optionCongr b₂
  -- Step 3: Conjugate `(ρ₁ * ρ₂) * sw` to `(α₁ * α₂) * sw` and equate orbit counts
  have hconj : Equiv.optionCongr (ρ₁ * ρ₂) * sw = α₂⁻¹ * ((α₁ * α₂) * sw) * α₂ := by
    have hopt : Equiv.optionCongr (ρ₁ * ρ₂) = Equiv.optionCongr ρ₁ * Equiv.optionCongr ρ₂ := by
      apply Equiv.Perm.ext
      rintro (_ | p) <;> simp
    rw [hopt, ← hα₁, ← hα₂]
    have hsw2 : sw * sw = 1 := Equiv.swap_mul_self _ _
    calc
      α₁ * (sw * α₂ * sw) * sw = α₁ * sw * α₂ * (sw * sw) := by group
      _ = α₁ * sw * α₂ := by rw [hsw2, mul_one]
      _ = α₂⁻¹ * ((α₁ * α₂) * sw) * α₂ := by rw [hcomm]; group
  have hlhs : orbitCount (Equiv.optionCongr (ρ₁ * ρ₂) * sw) = orbitCount (ρ₁ * ρ₂) := by
    have hswap := orbitCount_mul_swap_add_one (τ := Equiv.optionCongr (ρ₁ * ρ₂)) (p := none)
      (a := some p₀) rfl (Option.some_ne_none p₀)
    dsimp only [sw] at hswap ⊢
    have hopt_count : orbitCount (Equiv.optionCongr (ρ₁ * ρ₂)) = orbitCount (ρ₁ * ρ₂) + 1 :=
      (orbitCount_add_one_eq_of_semiconj (f := some) (p := none) (Option.some_injective _)
        (fun x ↦ Option.some_ne_none x)
        (fun y hy ↦ let ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hy; ⟨x, hx.symm⟩)
        (fun _ ↦ rfl)).symm
    omega
  have hrhs : orbitCount ((α₁ * α₂) * sw) + 1 = orbitCount σ₁ + orbitCount σ₂ := by
    have hnot : ¬ (α₁ * α₂).SameCycle (some p₀) none := by
      rw [hmul_eq, ← connectedSumStrandEquiv_inl (Fin.last n),
        ← connectedSumStrandEquiv_inr_zero n m, Equiv.Perm.sameCycle_permCongr]
      rintro hsc
      obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
      have hpow (t : ℕ) :
          (Perm.sumCongr σ₁ σ₂ ^ t) (Sum.inl (Fin.last n)) = Sum.inl ((σ₁ ^ t) (Fin.last n)) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', Perm.coe_mul, Function.comp_apply, ih, Perm.sumCongr_apply, Sum.map_inl,
            ← Perm.mul_apply, ← pow_succ']
      rw [hpow k] at hk
      simp at hk
    rw [orbitCount_mul_swap_add_one_of_not_sameCycle hnot, hmul_eq,
      Equiv.orbitCount_permCongr, Equiv.Perm.orbitCount_sumCongr]
  have hco := orbitCount_conj α₂⁻¹ ((α₁ * α₂) * sw)
  rw [inv_inv] at hco
  rw [← hlhs, hconj, hco, hrhs]

/-- `markovConnectedSum β₁ β₂` is a knot iff both summands are knots. -/
theorem isKnotMarkov_markovConnectedSum_iff (β₁ β₂ : MarkovBraid) :
    IsKnotMarkov (markovConnectedSum β₁ β₂) ↔ IsKnotMarkov β₁ ∧ IsKnotMarkov β₂ := by
  have hsum := componentCount_markovConnectedSum β₁ β₂
  have h1 : 0 < β₁.componentCount := Equiv.Perm.orbitCount_pos _
  have h2 : 0 < β₂.componentCount := Equiv.Perm.orbitCount_pos _
  simp only [isKnotMarkov_def]
  omega

/-- The Seifert matrix of `w₁.connectedSum w₂` is block-diagonal up to loop relabeling. -/
theorem exists_seifertMatrix_connectedSum_eq_fromBlocks {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    ∃ e : w₁.seifertLoops ⊕ w₂.seifertLoops ≃ (w₁.connectedSum w₂).seifertLoops,
      (w₁.connectedSum w₂).seifertMatrix.submatrix e e =
        Matrix.fromBlocks w₁.seifertMatrix 0 0 w₂.seifertMatrix :=
  ⟨TauCeti.BraidWord.seifertLoopsConnectedSumEquiv w₁ w₂,
    TauCeti.BraidWord.submatrix_seifertMatrix_connectedSum w₁ w₂⟩

/-- The Conway polynomial of a block-diagonal matrix is the product of the block Conway
polynomials. -/
theorem conwayPolynomial_fromBlocks_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (V₁ : Matrix ι ι ℤ) (V₂ : Matrix κ κ ℤ) :
    (Matrix.fromBlocks V₁ 0 0 V₂).conwayPolynomial =
      V₁.conwayPolynomial * V₂.conwayPolynomial := by
  symm
  rw [Matrix.conwayPolynomial_eq_iff, Polynomial.eval₂_mul, V₁.eval₂_C_conwayPolynomial,
    V₂.eval₂_C_conwayPolynomial, Matrix.seifertConwayDeterminant_def,
    Matrix.seifertConwayDeterminant_def, Matrix.seifertConwayDeterminant_def]
  have hmat : (Matrix.fromBlocks V₁ 0 0 V₂).seifertConwayMatrix =
      Matrix.fromBlocks V₁.seifertConwayMatrix 0 0 V₂.seifertConwayMatrix := by
    ext (i | j) (i' | j') <;> simp [Matrix.seifertConwayMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂]

private theorem mem_connectedSum_iff {n m : ℕ} {w₁ : BraidWord (n + 1)} {w₂ : BraidWord (m + 1)}
    {x : Fin (n + m) × ℤˣ} :
    x ∈ w₁.connectedSum w₂ ↔
      (∃ y ∈ w₁, x = (Fin.castAdd m y.1, y.2)) ∨
        (∃ y ∈ w₂, x = (Fin.natAdd n y.1, y.2)) := by
  rw [w₁.connectedSum_def, List.mem_append, List.mem_map, List.mem_map]
  exact or_congr ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩
    ⟨fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ ↦ ⟨y, hy, h.symm⟩⟩

private theorem exists_mem_connectedSum_fst_castAdd_iff {n m : ℕ} {w₁ : BraidWord (n + 1)}
    {w₂ : BraidWord (m + 1)} (i : Fin n) :
    (∃ x ∈ w₁.connectedSum w₂, x.1 = Fin.castAdd m i) ↔ ∃ y ∈ w₁, y.1 = i := by
  constructor
  · rintro ⟨x, hx, hxi⟩
    rcases mem_connectedSum_iff.1 hx with ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
    · exact ⟨y, hy, Fin.ext (by simpa using congrArg Fin.val hxi)⟩
    · exfalso
      have hval : n + y.1.val = i.val := by simpa [Fin.val_natAdd] using congrArg Fin.val hxi
      omega
  · rintro ⟨y, hy, hyi⟩
    exact ⟨(Fin.castAdd m y.1, y.2), mem_connectedSum_iff.2 (.inl ⟨y, hy, rfl⟩),
      congrArg (Fin.castAdd m) hyi⟩

private theorem exists_mem_connectedSum_fst_natAdd_iff {n m : ℕ} {w₁ : BraidWord (n + 1)}
    {w₂ : BraidWord (m + 1)} (j : Fin m) :
    (∃ x ∈ w₁.connectedSum w₂, x.1 = Fin.natAdd n j) ↔ ∃ y ∈ w₂, y.1 = j := by
  constructor
  · rintro ⟨x, hx, hxj⟩
    rcases mem_connectedSum_iff.1 hx with ⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩
    · exfalso
      have hval : y.1.val = n + j.val := by simpa using congrArg Fin.val hxj
      omega
    · exact ⟨y, hy, Fin.ext (by
        have hval : n + y.1.val = n + j.val := by
          simpa [Fin.val_natAdd] using congrArg Fin.val hxj
        omega)⟩
  · rintro ⟨y, hy, hyj⟩
    exact ⟨(Fin.natAdd n y.1, y.2), mem_connectedSum_iff.2 (.inr ⟨y, hy, rfl⟩),
      congrArg (Fin.natAdd n) hyj⟩

private theorem usesAllLevels_connectedSum_iff {n m : ℕ}
    (w₁ : BraidWord (n + 1)) (w₂ : BraidWord (m + 1)) :
    UsesAllLevels (w₁.connectedSum w₂) ↔ UsesAllLevels w₁ ∧ UsesAllLevels w₂ := by
  rw [usesAllLevels_def, usesAllLevels_def, usesAllLevels_def]
  constructor
  · intro hall
    refine ⟨fun i ↦ (exists_mem_connectedSum_fst_castAdd_iff i).1 (hall (Fin.castAdd m i)),
      fun j ↦ (exists_mem_connectedSum_fst_natAdd_iff j).1 (hall (Fin.natAdd n j))⟩
  · rintro ⟨h₁, h₂⟩ k
    by_cases hk : k.val < n
    · have hk_eq : k = Fin.castAdd m ⟨k.val, hk⟩ := Fin.ext rfl
      rw [hk_eq, exists_mem_connectedSum_fst_castAdd_iff]
      exact h₁ ⟨k.val, hk⟩
    · have hk_eq : k = Fin.natAdd n ⟨k.val - n, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hk_eq, exists_mem_connectedSum_fst_natAdd_iff]
      exact h₂ ⟨k.val - n, by omega⟩

/-- **Multiplicativity of the Conway polynomial under braid connected sum**. -/
theorem conwayPolynomial_markovConnectedSum (β₁ β₂ : MarkovBraid) :
    (markovConnectedSum β₁ β₂).conwayPolynomial =
      β₁.conwayPolynomial * β₂.conwayPolynomial := by
  rcases β₁ with ⟨n, b₁⟩
  rcases β₂ with ⟨m, b₂⟩
  obtain ⟨w₁, rfl⟩ := BraidWord.toBraid_surjective b₁
  obtain ⟨w₂, rfl⟩ := BraidWord.toBraid_surjective b₂
  rw [markovConnectedSum_def, ← w₁.toBraid_connectedSum w₂, MarkovBraid.conwayPolynomial_mk,
    MarkovBraid.conwayPolynomial_mk, MarkovBraid.conwayPolynomial_mk]
  by_cases h1 : UsesAllLevels w₁
  · by_cases h2 : UsesAllLevels w₂
    · have h12 := (usesAllLevels_connectedSum_iff w₁ w₂).2 ⟨h1, h2⟩
      rw [BraidWord.conwayPolynomial_of_forall _ ((usesAllLevels_def _).1 h12),
        BraidWord.conwayPolynomial_of_forall _ ((usesAllLevels_def _).1 h1),
        BraidWord.conwayPolynomial_of_forall _ ((usesAllLevels_def _).1 h2)]
      obtain ⟨e, he⟩ := exists_seifertMatrix_connectedSum_eq_fromBlocks w₁ w₂
      rw [← Matrix.conwayPolynomial_submatrix_equiv_self _ e, he, conwayPolynomial_fromBlocks_zero]
    · obtain ⟨j, hj⟩ := not_forall.1 (mt (usesAllLevels_def _).2 h2)
      have hnot : ¬ ∃ x ∈ w₁.connectedSum w₂, x.1 = Fin.natAdd n j :=
        (exists_mem_connectedSum_fst_natAdd_iff j).not.2 hj
      rw [BraidWord.conwayPolynomial_of_not_exists _ (Fin.natAdd n j) hnot,
        BraidWord.conwayPolynomial_of_not_exists _ j hj, mul_zero]
  · obtain ⟨i, hi⟩ := not_forall.1 (mt (usesAllLevels_def _).2 h1)
    have hnot : ¬ ∃ x ∈ w₁.connectedSum w₂, x.1 = Fin.castAdd m i :=
      (exists_mem_connectedSum_fst_castAdd_iff i).not.2 hi
    rw [BraidWord.conwayPolynomial_of_not_exists _ (Fin.castAdd m i) hnot,
      BraidWord.conwayPolynomial_of_not_exists _ i hi, zero_mul]

/-- **Additivity of algebraic genus under connected sum** for all knots `β₁, β₂`. -/
theorem algebraicGenus_markovConnectedSum {β₁ β₂ : MarkovBraid}
    (h₁ : IsKnotMarkov β₁) (h₂ : IsKnotMarkov β₂) :
    algebraicGenus (markovConnectedSum β₁ β₂) = algebraicGenus β₁ + algebraicGenus β₂ := by
  have h12 := (isKnotMarkov_markovConnectedSum_iff β₁ β₂).2 ⟨h₁, h₂⟩
  have h2_1 := two_mul_algebraicGenus_eq_natDegree h₁
  have h2_2 := two_mul_algebraicGenus_eq_natDegree h₂
  have h2_12 := two_mul_algebraicGenus_eq_natDegree h12
  rw [conwayPolynomial_markovConnectedSum,
    Polynomial.natDegree_mul (conwayPolynomial_ne_zero_of_isKnotMarkov h₁)
      (conwayPolynomial_ne_zero_of_isKnotMarkov h₂)] at h2_12
  omega

/-- **Alexander lower bound for connected-sum genus**: for all knot Markov braids `β₁, β₂`,
`algebraicGenus β₁ + algebraicGenus β₂ ≤ braidSeifertGenus (markovConnectedSum β₁ β₂)`. -/
theorem seifertGenus_connectedSumAdd_alexanderLower {β₁ β₂ : MarkovBraid}
    (h₁ : IsKnotMarkov β₁) (h₂ : IsKnotMarkov β₂) :
    algebraicGenus β₁ + algebraicGenus β₂ ≤
      braidSeifertGenus (markovConnectedSum β₁ β₂) := by
  rw [← algebraicGenus_markovConnectedSum h₁ h₂]
  exact algebraicGenus_le_braidSeifertGenus
    ((isKnotMarkov_markovConnectedSum_iff β₁ β₂).2 ⟨h₁, h₂⟩)

/-- **Non-existence of connected-sum inverses**: if `β₁` is a knot with `β₁.conwayPolynomial ≠ 1`,
then `markovConnectedSum β₁ β₂` is never Markov-equivalent to the unknot `⟨0, 1⟩`. -/
theorem not_markovEquiv_unknot_markovConnectedSum {β₁ β₂ : MarkovBraid}
    (h₁ : IsKnotMarkov β₁) (hcon : β₁.conwayPolynomial ≠ 1) :
    ¬ MarkovEquiv (markovConnectedSum β₁ β₂) ⟨0, 1⟩ := fun heq ↦ by
  have hmul : β₁.conwayPolynomial * β₂.conwayPolynomial = 1 := by
    rw [← conwayPolynomial_markovConnectedSum, heq.conwayPolynomial_eq,
      MarkovBraid.conwayPolynomial_one]
    simp
  have hne1 := conwayPolynomial_ne_zero_of_isKnotMarkov h₁
  have hne2 : β₂.conwayPolynomial ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  have hd := congrArg Polynomial.natDegree hmul
  rw [Polynomial.natDegree_mul hne1 hne2, Polynomial.natDegree_one] at hd
  have hdeg0 : β₁.conwayPolynomial.natDegree = 0 := by omega
  have hc : β₁.conwayPolynomial = Polynomial.C (β₁.conwayPolynomial.eval 0) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  rw [eval_zero_conwayPolynomial_eq_one_of_isKnotMarkov h₁, map_one] at hc
  exact hcon hc

/-- If `β₁` is a knot with positive algebraic genus, `markovConnectedSum β₁ β₂` is never
Markov-equivalent to the unknot `⟨0, 1⟩`. -/
theorem not_markovEquiv_unknot_markovConnectedSum_of_algebraicGenus_pos
    {β₁ β₂ : MarkovBraid} (h₁ : IsKnotMarkov β₁) (hpos : 0 < algebraicGenus β₁) :
    ¬ MarkovEquiv (markovConnectedSum β₁ β₂) ⟨0, 1⟩ :=
  not_markovEquiv_unknot_markovConnectedSum h₁ fun h1 ↦ by
    have h2 := two_mul_algebraicGenus_eq_natDegree h₁
    rw [h1, Polynomial.natDegree_one] at h2
    omega

private theorem isHomogeneousWord_connectedSum_left {n m : ℕ} {w₁ : BraidWord (n + 1)}
    {w₂ : BraidWord (m + 1)} {i : Fin (n + m)} (hi : i.val < n)
    (h₁ : (∀ y ∈ w₁, y.1 = ⟨i.val, hi⟩ → y.2 = 1) ∨
      (∀ y ∈ w₁, y.1 = ⟨i.val, hi⟩ → y.2 = -1)) :
    (∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = 1) ∨
      (∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = -1) := by
  have hcast :
      ∀ {c : ℤˣ}, (∀ y ∈ w₁, y.1 = ⟨i.val, hi⟩ → y.2 = c) →
        ∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = c := fun hc x hx hxi ↦ by
    rcases mem_connectedSum_iff.1 hx with ⟨y, hy, rfl⟩ | ⟨y, _, rfl⟩
    · exact hc y hy (Fin.ext (by simpa using congrArg Fin.val hxi))
    · have hval : n + y.1.val = i.val := by simpa [Fin.val_natAdd] using congrArg Fin.val hxi
      omega
  exact h₁.elim (fun h ↦ .inl (hcast h)) (fun h ↦ .inr (hcast h))

private theorem isHomogeneousWord_connectedSum_right {n m : ℕ} {w₁ : BraidWord (n + 1)}
    {w₂ : BraidWord (m + 1)} {i : Fin (n + m)} (hi : ¬ i.val < n)
    (h₂ : (∀ y ∈ w₂, y.1 = ⟨i.val - n, by omega⟩ → y.2 = 1) ∨
      (∀ y ∈ w₂, y.1 = ⟨i.val - n, by omega⟩ → y.2 = -1)) :
    (∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = 1) ∨
      (∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = -1) := by
  have hnat :
      ∀ {c : ℤˣ}, (∀ y ∈ w₂, y.1 = ⟨i.val - n, by omega⟩ → y.2 = c) →
        ∀ x ∈ w₁.connectedSum w₂, x.1 = i → x.2 = c := fun hc x hx hxi ↦ by
    rcases mem_connectedSum_iff.1 hx with ⟨y, _, rfl⟩ | ⟨y, hy, rfl⟩
    · have hval : y.1.val = i.val := by simpa using congrArg Fin.val hxi
      omega
    · have hval : n + y.1.val = i.val := by simpa [Fin.val_natAdd] using congrArg Fin.val hxi
      exact hc y hy (Fin.ext (by dsimp; omega))
  exact h₂.elim (fun h ↦ .inl (hnat h)) (fun h ↦ .inr (hnat h))

/-- The connected sum of two homogeneous braid words is homogeneous. -/
theorem isHomogeneousWord_connectedSum {n m : ℕ} {w₁ : BraidWord (n + 1)} {w₂ : BraidWord (m + 1)}
    (h₁ : IsHomogeneousWord w₁) (h₂ : IsHomogeneousWord w₂) :
    IsHomogeneousWord (w₁.connectedSum w₂) := by
  rw [isHomogeneousWord_def] at h₁ h₂ ⊢
  intro i
  by_cases hi : i.val < n
  · exact isHomogeneousWord_connectedSum_left hi (h₁ ⟨i.val, hi⟩)
  · exact isHomogeneousWord_connectedSum_right hi (h₂ ⟨i.val - n, by omega⟩)

/-- **Exact braid Seifert genus additivity and Alexander-tightness for homogeneous knot words**. -/
theorem braidSeifertGenus_markovConnectedSum_of_isHomogeneousWord {n m : ℕ}
    {w₁ : BraidWord (n + 1)} {w₂ : BraidWord (m + 1)}
    (hk₁ : IsKnotMarkov ⟨n, w₁.toBraid⟩) (hk₂ : IsKnotMarkov ⟨m, w₂.toBraid⟩)
    (hh₁ : IsHomogeneousWord w₁) (hh₂ : IsHomogeneousWord w₂) :
    braidSeifertGenus (markovConnectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) =
      braidSeifertGenus ⟨n, w₁.toBraid⟩ + braidSeifertGenus ⟨m, w₂.toBraid⟩ ∧
      IsAlexanderTightKnot (markovConnectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩) := by
  have ht₁ := ((isAlexanderTightKnot_def _).1
    (two_mul_braidSeifertGenus_of_isHomogeneousWord hk₁ hh₁).2.2).2
  have ht₂ := ((isAlexanderTightKnot_def _).1
    (two_mul_braidSeifertGenus_of_isHomogeneousWord hk₂ hh₂).2.2).2
  have hk12 : IsKnotMarkov ⟨n + m, (w₁.connectedSum w₂).toBraid⟩ := by
    rw [w₁.toBraid_connectedSum w₂]
    exact (isKnotMarkov_markovConnectedSum_iff ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩).2 ⟨hk₁, hk₂⟩
  have ht12 := (two_mul_braidSeifertGenus_of_isHomogeneousWord hk12
    (isHomogeneousWord_connectedSum hh₁ hh₂)).2.2
  have hsum : (⟨n + m, (w₁.connectedSum w₂).toBraid⟩ : MarkovBraid) =
      markovConnectedSum ⟨n, w₁.toBraid⟩ ⟨m, w₂.toBraid⟩ := by
    rw [markovConnectedSum_def, w₁.toBraid_connectedSum w₂]
  rw [hsum] at ht12
  have htight := ((isAlexanderTightKnot_def _).1 ht12).2
  exact ⟨by rw [← htight, algebraicGenus_markovConnectedSum hk₁ hk₂, ht₁, ht₂], ht12⟩

/-- The connected sum of two right-handed trefoils is a knot of exact algebraic and braid-Seifert
genus `2` and is not Markov-equivalent to the unknot. -/
theorem braidSeifertGenus_markovConnectedSum_trefoil :
    let tref : MarkovBraid := ⟨1, sigma (n := 2) 0 ^ 3⟩
    IsKnotMarkov (markovConnectedSum tref tref) ∧
      algebraicGenus (markovConnectedSum tref tref) = 2 ∧
      braidSeifertGenus (markovConnectedSum tref tref) = 2 ∧
      ¬ MarkovEquiv (markovConnectedSum tref tref) ⟨0, 1⟩ := by
  let w : BraidWord 2 := List.replicate 3 ((0 : Fin 1), (1 : ℤˣ))
  have hw : w.toBraid = sigma (n := 2) 0 ^ 3 := by
    change BraidWord.toBraid [(0, 1), (0, 1), (0, 1)] = sigma (n := 2) 0 ^ 3
    rw [BraidWord.toBraid_cons, BraidWord.toBraid_cons, BraidWord.toBraid_cons,
      BraidWord.toBraid_nil]
    simp [pow_three]
  have ht := isAlexanderTightKnot_torusTwoOdd 1
  rw [show 2 * 1 + 1 = 3 by decide] at ht
  have hhom : IsHomogeneousWord w :=
    isHomogeneousWord_of_all_pos fun x hx ↦ (List.mem_replicate.1 hx).2 ▸ rfl
  have hadd := braidSeifertGenus_markovConnectedSum_of_isHomogeneousWord
    (by rw [hw]; exact ht.1) (by rw [hw]; exact ht.1) hhom hhom
  rw [hw] at hadd
  refine ⟨(isKnotMarkov_markovConnectedSum_iff _ _).2 ⟨ht.1, ht.1⟩, ?_, ?_, ?_⟩
  · rw [algebraicGenus_markovConnectedSum ht.1 ht.1, ht.2.1]
  · rw [hadd.1, ht.2.2.1]
  · exact not_markovEquiv_unknot_markovConnectedSum_of_algebraicGenus_pos ht.1 (by omega)

private theorem connectedSum_strandIncl_eq {n m : ℕ} (b₁ : BraidGroup (n + 1))
    (b₂ : BraidGroup (m + 1)) :
    BraidGroup.castAdd (m + 1) b₁ * BraidGroup.natAdd n (strandIncl b₂) =
      strandIncl (BraidGroup.castAdd m b₁ * BraidGroup.natAdd n b₂) := by
  have hcast :
      BraidGroup.castAdd (n := n) (m + 1) = strandIncl.comp (BraidGroup.castAdd (n := n) m) := by
    apply BraidGroup.hom_ext
    intro k
    rw [MonoidHom.comp_apply, castAdd_sigma, castAdd_sigma, strandIncl_sigma]
    rfl
  have hnat :
      (BraidGroup.natAdd (m := m + 1) n).comp (strandIncl (n := m)) =
        (strandIncl (n := n + m)).comp (BraidGroup.natAdd (m := m) n) := by
    apply BraidGroup.hom_ext
    intro k
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, strandIncl_sigma, natAdd_sigma, natAdd_sigma,
      strandIncl_sigma]
    rfl
  rw [map_mul, hcast, MonoidHom.comp_apply, ← MonoidHom.comp_apply (BraidGroup.natAdd n), hnat,
    MonoidHom.comp_apply]

private theorem markovConnectedSum_stabilize_right_eq (β₁ : MarkovBraid) {m : ℕ}
    (b₂ : BraidGroup (m + 1)) (ε : ℤ) :
    markovConnectedSum β₁ ⟨m + 1, strandIncl b₂ * sigma (Fin.last m) ^ ε⟩ =
      ⟨(β₁.predStrands + m) + 1,
        strandIncl (BraidGroup.castAdd m β₁.braid * BraidGroup.natAdd β₁.predStrands b₂) *
          sigma (Fin.last (β₁.predStrands + m)) ^ ε⟩ := by
  rcases β₁ with ⟨n, b₁⟩
  have hlast : BraidGroup.natAdd n (sigma (n := m + 2) (Fin.last m) ^ ε) =
      sigma (n := n + m + 2) (Fin.last (n + m)) ^ ε := by
    rw [map_zpow, natAdd_sigma]
    congr 2
  simp only [markovConnectedSum_def, map_mul, ← mul_assoc, connectedSum_strandIncl_eq, hlast]
  rfl

/-- Right positive stabilization preserves the Markov equivalence class of `markovConnectedSum`. -/
theorem markovEquiv_markovConnectedSum_stabilize_right (β₁ : MarkovBraid) {m : ℕ}
    (b₂ : BraidGroup (m + 1)) :
    MarkovEquiv (markovConnectedSum β₁ ⟨m + 1, strandIncl b₂ * sigma (Fin.last m)⟩)
      (markovConnectedSum β₁ ⟨m, b₂⟩) := by
  have heq := markovConnectedSum_stabilize_right_eq β₁ b₂ 1
  simp only [zpow_one] at heq
  rw [heq]
  exact (IsMarkovMove.stabilize
    (BraidGroup.castAdd m β₁.braid * BraidGroup.natAdd β₁.predStrands b₂)).markovEquiv

/-- Right negative stabilization preserves the Markov equivalence class of `markovConnectedSum`. -/
theorem markovEquiv_markovConnectedSum_stabilizeInv_right (β₁ : MarkovBraid) {m : ℕ}
    (b₂ : BraidGroup (m + 1)) :
    MarkovEquiv (markovConnectedSum β₁ ⟨m + 1, strandIncl b₂ * (sigma (Fin.last m))⁻¹⟩)
      (markovConnectedSum β₁ ⟨m, b₂⟩) := by
  have heq := markovConnectedSum_stabilize_right_eq β₁ b₂ (-1)
  simp only [_root_.zpow_neg_one] at heq
  rw [heq]
  exact (IsMarkovMove.stabilizeInv
    (BraidGroup.castAdd m β₁.braid * BraidGroup.natAdd β₁.predStrands b₂)).markovEquiv

section SmoothSeifertGenusBridges

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)]

/-- Smoothly ambient-isotopic embeddings have equal `TauCeti.seifertGenus`. -/
theorem seifertGenus_eq_of_smoothAmbientIsotopic
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)}
    (h : SmoothEmbedding.SmoothAmbientIsotopic K₁ K₂) :
    TauCeti.seifertGenus K₁ = TauCeti.seifertGenus K₂ := by
  rcases (SmoothEmbedding.smoothAmbientIsotopic_def).1 h with ⟨Φ, hΦ⟩
  have hrange : Set.range (K₁.transDiffeomorph Φ.final) = Set.range K₂ := by
    ext y; simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hΦ x] using hx⟩,
           fun ⟨x, hx⟩ ↦ ⟨x, by simpa [hΦ x] using hx⟩⟩
  rw [← TauCeti.seifertGenus_transDiffeomorph (K := K₁) Φ.final,
    TauCeti.seifertGenus_congr_range hrange]

/-- Turning over a smooth circle embedding preserves `TauCeti.seifertGenus`. -/
theorem seifertGenus_turnOver (ι : ℂ →ₗᵢ[ℝ] E)
    (K : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)) :
    TauCeti.seifertGenus (SmoothCircleEmbedding.turnOver ι K) = TauCeti.seifertGenus K :=
  (seifertGenus_eq_of_smoothAmbientIsotopic
    (PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_turnOver (ι := ι) (K := K))).symm

/-- Commutativity of `TauCeti.seifertGenus` under smooth connected sum. -/
theorem seifertGenus_connectedSum_comm (ι : ℂ →ₗᵢ[ℝ] E)
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)}
    (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁)
    (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂) :
    TauCeti.seifertGenus (SmoothCircleEmbedding.connectedSum K₁ K₂ h₁ h₂) =
      TauCeti.seifertGenus (SmoothCircleEmbedding.connectedSum K₂ K₁ h₂ h₁) :=
  seifertGenus_eq_of_smoothAmbientIsotopic
    (PaperLib.SmoothCircleEmbedding.smoothAmbientIsotopic_connectedSum_comm h₁ h₂)

/-- Right unitality of `greatCircle` for `TauCeti.seifertGenus` under connected sum. -/
theorem seifertGenus_connectedSum_greatCircle (ι : ℂ →ₗᵢ[ℝ] E)
    {K₁ : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)}
    (h₁ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₁)
    (h₀ : SmoothCircleEmbedding.IsConnectedSumPosition ι (SmoothCircleEmbedding.greatCircle ι)) :
    TauCeti.seifertGenus
        (SmoothCircleEmbedding.connectedSum K₁ (SmoothCircleEmbedding.greatCircle ι) h₁ h₀) =
      TauCeti.seifertGenus K₁ := by rw [SmoothCircleEmbedding.connectedSum_greatCircle]

/-- Left unitality of `greatCircle` for `TauCeti.seifertGenus` under connected sum. -/
theorem seifertGenus_greatCircle_connectedSum (ι : ℂ →ₗᵢ[ℝ] E)
    {K₂ : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)}
    (h₀ : SmoothCircleEmbedding.IsConnectedSumPosition ι (SmoothCircleEmbedding.greatCircle ι))
    (h₂ : SmoothCircleEmbedding.IsConnectedSumPosition ι K₂) :
    TauCeti.seifertGenus
        (SmoothCircleEmbedding.connectedSum (SmoothCircleEmbedding.greatCircle ι) K₂ h₀ h₂) =
      TauCeti.seifertGenus K₂ := by
  rw [PaperLib.SmoothCircleEmbedding.greatCircle_connectedSum_eq_turnOver, seifertGenus_turnOver]

/-- Reversal-and-mirror invariance of `TauCeti.seifertGenus`. -/
theorem seifertGenus_reverseMirror (ι : ℂ →ₗᵢ[ℝ] E)
    (K : SmoothCircleEmbedding (𝓡 n) (Metric.sphere (0 : E) 1)) :
    TauCeti.seifertGenus (SmoothCircleEmbedding.reverseMirror ι K) = TauCeti.seifertGenus K := by
  rw [SmoothCircleEmbedding.reverseMirror_eq_turnOver, seifertGenus_turnOver,
    TauCeti.seifertGenus_transDiffeomorph, TauCeti.seifertGenus_reverse]

end SmoothSeifertGenusBridges

end ConnectedSumAdditivity

end PaperLib.KnotTheory.Genus
