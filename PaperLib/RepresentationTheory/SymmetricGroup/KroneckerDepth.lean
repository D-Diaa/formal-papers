/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Partition Depth and the Murnaghan–James–Kerber Kronecker Bound

This module develops the complex Specht tensor-product decomposition via Kronecker coefficients
and proves the Murnaghan–James–Kerber depth triangle inequality for Kronecker coefficients of the
symmetric group $\mathfrak{S}_n$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For a partition $\lambda \vdash n$, its **partition depth** is $d_\lambda := n - \lambda_1$, where
$\lambda_1 = (\mathrm{ofPartition}\,\lambda).\mathrm{rowLen}\,0$ is the length of the first row
of its Young diagram. Whenever $g_{\lambda, \mu, \nu} \neq 0$, the depths satisfy the triangle
inequality $\lvert d_\lambda - d_\mu \rvert \le d_\nu \le d_\lambda + d_\mu$.

## Main definitions

* `PaperLib.RepresentationTheory.SymmetricGroup.partitionDepth`: partition depth
  $d_\lambda = n - \lambda_1$ for a partition $\lambda \vdash n$.

## Main results

Inside `namespace PaperLib.RepresentationTheory.SymmetricGroup`:

* `character_tprod_spechtModuleℂ`, `finrank_intertwiningMap_tprod_spechtModuleℂ`,
  `nonempty_equiv_tprod_spechtModuleℂ`: identification of rational and complex Kronecker
  multiplicities and the complex Specht tensor-product decomposition
  $S^\lambda_{\mathbb{C}} \otimes_{\mathbb{C}} S^\mu_{\mathbb{C}} \cong
  \bigoplus_{\nu \vdash n} (S^\nu_{\mathbb{C}})^{\oplus g_{\lambda, \mu, \nu}}$.
* `rowLen_zero_ofPartition_le`, `rowLen_zero_ofPartition_add_partitionDepth`,
  `partitionDepth_le`, `partitionDepth_lt_of_pos`, `partitionDepth_indiscrete`,
  `partitionDepth_ones`, `partitionDepth_singletonSecondRow`, `partitionDepth_eq_zero_iff`,
  `partitionDepth_conjugate`: identities, bounds, conjugation formula, and special-shape
  evaluations for `partitionDepth`.
* `partitionDepth_le_add_of_spechtKroneckerCoeff_ne_zero`,
  `abs_sub_partitionDepth_le_of_spechtKroneckerCoeff_ne_zero`: the Murnaghan–James–Kerber depth
  inequality $\lvert d_\lambda - d_\mu \rvert \le d_\nu \le d_\lambda + d_\mu$ whenever
  $g_{\lambda, \mu, \nu} \neq 0$.
* `spechtKroneckerCoeff_ones_two_eq_zero`,
  `spechtKroneckerCoeff_singletonSecondRow_one_ones_sharp`: non-sufficiency counterexample on
  $\mathfrak{S}_2$ and upper-bound equality evaluation on $\mathfrak{S}_3$.

## References

* F. D. Murnaghan, *The analysis of the Kronecker product of irreducible representations of the
  symmetric group*, Amer. J. Math. **60** (1938), 761–784, `doi:10.2307/2371610`.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group*, Encyclopedia of
  Mathematics and its Applications **16**, Cambridge University Press, 1984,
  `doi:10.1017/cbo9781107340732`.
* B. E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics **203**, Springer-Verlag, New York, 2001,
  `doi:10.1007/978-1-4757-6804-6`, ISBN 978-0-387-95067-9.

## Tags

symmetric group, Kronecker coefficients, Specht module, partition depth, Murnaghan bound
-/

public section

namespace PaperLib.RepresentationTheory.SymmetricGroup

open Module CategoryTheory TauCeti
open scoped BigOperators DirectSum MonoidAlgebra TensorProduct

section ComplexTensorDecomposition

variable {n : ℕ}

/-- The character of `S^λ_ℂ ⊗_ℂ S^μ_ℂ` expands into the complex Specht characters with
multiplicities `TauCeti.spechtKroneckerCoeff lam μ ν`. -/
theorem character_tprod_spechtModuleℂ (lam μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (_root_.Representation.tprod (spechtModuleℂ lam).ρ (spechtModuleℂ μ).ρ).character σ =
      ∑ ν : n.Partition, (spechtKroneckerCoeff lam μ ν : ℂ) * (spechtModuleℂ ν).character σ := by
  rw [_root_.Representation.char_tensor, Pi.mul_apply, FDRep.character_ρ, FDRep.character_ρ,
    character_spechtModuleℂ_intCast, character_spechtModuleℂ_intCast]
  have h := congrArg (Int.cast : ℤ → ℂ)
    (spechtChar_mul_spechtChar_eq_sum_spechtKroneckerCoeff lam μ σ)
  push_cast at h
  rw [h]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [character_spechtModuleℂ_intCast]

/-- The complex Kronecker multiplicity `dim_ℂ Hom_{ℂ[Sₙ]}(S^ν_ℂ, S^λ_ℂ ⊗_ℂ S^μ_ℂ)` agrees with
the rational Specht Kronecker coefficient `TauCeti.spechtKroneckerCoeff lam μ ν`. -/
theorem finrank_intertwiningMap_tprod_spechtModuleℂ (lam μ ν : n.Partition) :
    finrank ℂ (_root_.Representation.IntertwiningMap (spechtModuleℂ ν).ρ
        (_root_.Representation.tprod (spechtModuleℂ lam).ρ (spechtModuleℂ μ).ρ)) =
      spechtKroneckerCoeff lam μ ν := by
  have htprod : Nonempty ((_root_.Representation.tprod (spechtModuleℂ lam).ρ
        (spechtModuleℂ μ).ρ).Equiv
      (_root_.Representation.baseChange ℂ
        (_root_.Representation.tprod (spechtModule (R := ℚ) lam).ρ
          (spechtModule (R := ℚ) μ).ρ))) := by
    refine _root_.Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
      _ _ (funext fun σ ↦ ?_)
    rw [_root_.Representation.character_baseChange, _root_.Representation.char_tensor,
      _root_.Representation.char_tensor, Pi.mul_apply, Pi.mul_apply, map_mul,
      FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ, FDRep.character_ρ,
      character_spechtModuleℂ, character_spechtModuleℂ]
  obtain ⟨e⟩ := htprod
  have hEquiv : _root_.Representation.IntertwiningMap (spechtModuleℂ ν).ρ
        (_root_.Representation.tprod (spechtModuleℂ lam).ρ (spechtModuleℂ μ).ρ) ≃ₗ[ℂ]
      _root_.Representation.IntertwiningMap (spechtModuleℂ ν).ρ
        (_root_.Representation.baseChange ℂ
          (_root_.Representation.tprod (spechtModule (R := ℚ) lam).ρ
            (spechtModule (R := ℚ) μ).ρ)) :=
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun g ↦ e.symm.toIntertwiningMap.comp g
      left_inv := fun f ↦ _root_.Representation.IntertwiningMap.ext <|
        LinearMap.ext fun v ↦ e.symm_apply_apply (f v)
      right_inv := fun g ↦ _root_.Representation.IntertwiningMap.ext <|
        LinearMap.ext fun v ↦ e.apply_symm_apply (g v)
      map_add' := fun f₁ f₂ ↦ _root_.Representation.IntertwiningMap.ext <|
        LinearMap.ext fun v ↦ map_add e (f₁ v) (f₂ v)
      map_smul' := fun c f ↦ _root_.Representation.IntertwiningMap.ext <|
        LinearMap.ext fun v ↦ map_smul e c (f v) }
  rw [hEquiv.finrank_eq, spechtModuleℂ_def,
    FDRep.of_ρ' (_root_.Representation.baseChange ℂ (spechtModule (R := ℚ) ν).ρ),
    _root_.Representation.finrank_intertwiningMap_baseChange, spechtKroneckerCoeff_def]

/-- **Complex Kronecker tensor-product decomposition**: over `ℂ`, `S^λ_ℂ ⊗_ℂ S^μ_ℂ` is
equivariantly equivalent to the direct sum of copies of `S^ν_ℂ` indexed by
`Σ ν : n.Partition, Fin (spechtKroneckerCoeff lam μ ν)`. -/
theorem nonempty_equiv_tprod_spechtModuleℂ (lam μ : n.Partition) :
    Nonempty ((_root_.Representation.tprod (spechtModuleℂ lam).ρ (spechtModuleℂ μ).ρ).Equiv
      (_root_.Representation.directSum fun p : Σ ν : n.Partition,
          Fin (spechtKroneckerCoeff lam μ ν) ↦
        (spechtModuleℂ p.1).ρ)) := by
  classical
  refine _root_.Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation
    _ _ (funext fun σ ↦ ?_)
  rw [character_tprod_spechtModuleℂ, _root_.Representation.char_directSum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, FDRep.character_ρ]

end ComplexTensorDecomposition

section PartitionDepth

variable {n : ℕ}

/-- The **depth** of a partition `λ ⊢ n`: `d_λ := n - λ_1`, the number of boxes outside the first
row of its Young diagram. -/
@[expose] def partitionDepth (lam : n.Partition) : ℕ :=
  n - (YoungDiagram.ofPartition lam).rowLen 0

/-- Unfolding formula for `partitionDepth`. -/
theorem partitionDepth_def (lam : n.Partition) :
    partitionDepth lam = n - (YoungDiagram.ofPartition lam).rowLen 0 := rfl

/-- The first row length of a partition of `n` is at most `n`. -/
theorem rowLen_zero_ofPartition_le (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 ≤ n := by
  rw [YoungDiagram.rowLen_ofPartition]
  rcases hsort : lam.parts.sort (· ≥ ·) with _ | ⟨a, tl⟩
  · simp only [List.getD_nil, Nat.zero_le]
  · simp only [List.getD_cons_zero]
    have hmem : a ∈ lam.parts.sort (· ≥ ·) := by rw [hsort]; exact List.mem_cons_self
    exact lam.le_of_mem_parts ((Multiset.mem_sort _).mp hmem)

private lemma rowLen_zero_ofPartition_pos {lam : n.Partition} (hn : 0 < n) :
    0 < (YoungDiagram.ofPartition lam).rowLen 0 := by
  have hcard : 0 < (YoungDiagram.ofPartition lam).cells.card := by
    rw [← YoungDiagram.card, YoungDiagram.card_ofPartition]
    exact hn
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hcard
  have hmem : (i, j) ∈ YoungDiagram.ofPartition lam := (YoungDiagram.mem_cells _).mp hij
  have h00 : (0, 0) ∈ YoungDiagram.ofPartition lam :=
    (YoungDiagram.ofPartition lam).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hmem
  exact YoungDiagram.mem_iff_lt_rowLen.mp h00

/-- The first row length and partition depth sum to `n`. -/
theorem rowLen_zero_ofPartition_add_partitionDepth (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen 0 + partitionDepth lam = n := by
  rw [partitionDepth_def]
  exact Nat.add_sub_of_le (rowLen_zero_ofPartition_le lam)

/-- The depth of a partition of `n` is at most `n`. -/
theorem partitionDepth_le (lam : n.Partition) : partitionDepth lam ≤ n := by
  rw [partitionDepth_def]
  exact Nat.sub_le n _

/-- For `n > 0`, the depth of any partition of `n` is strictly less than `n`. -/
theorem partitionDepth_lt_of_pos (hn : 0 < n) (lam : n.Partition) : partitionDepth lam < n := by
  have hpos := rowLen_zero_ofPartition_pos (lam := lam) hn
  have hadd := rowLen_zero_ofPartition_add_partitionDepth lam
  omega

/-- The trivial partition `(n)` has depth `0`. -/
@[simp]
theorem partitionDepth_indiscrete (n : ℕ) :
    partitionDepth (_root_.Nat.Partition.indiscrete n) = 0 := by
  rw [partitionDepth_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub]
  · rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts hn.ne',
      Multiset.sort_singleton]
    simp only [List.getD_cons_zero, Nat.sub_self]

/-- The all-ones partition `(1ⁿ)` has depth `n - 1`. -/
@[simp]
theorem partitionDepth_ones (n : ℕ) : partitionDepth (Nat.Partition.ones n) = n - 1 := by
  rw [partitionDepth_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_sub]
  · have hrow : (YoungDiagram.ofPartition (Nat.Partition.ones n)).rowLen 0 = 1 :=
      le_antisymm (YoungDiagram.rowLen_ofPartition_ones_le_one n 0)
        (rowLen_zero_ofPartition_pos hn)
    rw [hrow]

/-- On `m + 1`, the all-ones partition `(1^{m+1})` has depth `m`. -/
theorem partitionDepth_ones_succ (m : ℕ) :
    partitionDepth (Nat.Partition.ones (m + 1)) = m := by
  simp only [partitionDepth_ones, Nat.add_sub_cancel]

/-- The standard partition `(m + 1, 1)` of `m + 2` has depth `1`. -/
@[simp]
theorem partitionDepth_singletonSecondRow (m : ℕ) :
    partitionDepth (Nat.Partition.singletonSecondRow m) = 1 := by
  rw [partitionDepth_def, YoungDiagram.rowLen_ofPartition,
    Nat.Partition.sort_parts_singletonSecondRow]
  simp only [List.getD_cons_zero]
  omega

/-- A partition of `n` has depth `0` if and only if it is the trivial partition `(n)`. -/
theorem partitionDepth_eq_zero_iff (lam : n.Partition) :
    partitionDepth lam = 0 ↔ lam = _root_.Nat.Partition.indiscrete n := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact partitionDepth_indiscrete n⟩
  have hrow : (YoungDiagram.ofPartition lam).rowLen 0 = n := by
    have hadd := rowLen_zero_ofPartition_add_partitionDepth lam
    omega
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · apply YoungDiagram.ofPartition_injective
    apply YoungDiagram.rowLen_injective
    funext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hrow, YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts hn.ne',
        Multiset.sort_singleton]
      simp only [List.getD_cons_zero]
    · have hind : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).rowLen i = 0 :=
        YoungDiagram.rowLen_eq_zero_of_colLen_le
          ((YoungDiagram.colLen_ofPartition_indiscrete_le_one n).trans hi)
      rw [hind]
      by_contra hne
      have hpos : 0 < (YoungDiagram.ofPartition lam).rowLen i := Nat.pos_of_ne_zero hne
      have hi0 : (i, 0) ∈ YoungDiagram.ofPartition lam := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
      have hsub : insert (i, 0) ((YoungDiagram.ofPartition lam).row 0) ⊆
          (YoungDiagram.ofPartition lam).cells := by
        intro c hc
        rcases Finset.mem_insert.mp hc with rfl | hc'
        · exact (YoungDiagram.mem_cells _).mpr hi0
        · exact (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_row_iff.mp hc').1
      have hnot : (i, 0) ∉ (YoungDiagram.ofPartition lam).row 0 := by
        simp only [YoungDiagram.mem_row_iff, hi.ne', and_false, not_false_eq_true]
      have hcard_row0 : ((YoungDiagram.ofPartition lam).row 0).card = n :=
        (YoungDiagram.rowLen_eq_card _).symm.trans hrow
      have hlt_card : n + 1 ≤ (YoungDiagram.ofPartition lam).cells.card := by
        calc n + 1 = (insert (i, 0) ((YoungDiagram.ofPartition lam).row 0)).card := by
              rw [Finset.card_insert_of_notMem hnot, hcard_row0]
          _ ≤ (YoungDiagram.ofPartition lam).cells.card := Finset.card_le_card hsub
      rw [← YoungDiagram.card, YoungDiagram.card_ofPartition] at hlt_card
      omega

/-- The depth of the conjugate partition `λ'` equals `n - λ'_1`, where `λ'_1` is the first column
length of `λ`. -/
theorem partitionDepth_conjugate (lam : n.Partition) :
    partitionDepth lam.conjugate = n - (YoungDiagram.ofPartition lam).colLen 0 := by
  rw [partitionDepth_def, YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose]

end PartitionDepth

section DepthInequality

variable {n : ℕ}

private noncomputable def permRepOfPartition (κ : n.Partition) :
    Representation ℚ (Equiv.Perm (Fin n))
      (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition κ))).V :=
  (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition κ))).ρ.comp
    (finCongr (YoungDiagram.card_ofPartition κ).symm).permCongrHom.toMonoidHom

private lemma exists_leftInverse_intertwiningMap
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {ρ : Representation ℚ (Equiv.Perm (Fin n)) V}
    {σ : Representation ℚ (Equiv.Perm (Fin n)) W}
    (f : _root_.Representation.IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ g : _root_.Representation.IntertwiningMap σ ρ, g.comp f = .id ρ := by
  let fMod : ρ.asModule →ₗ[ℚ[Equiv.Perm (Fin n)]] σ.asModule :=
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ f
  have hker : LinearMap.ker fMod = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hfx : f (x : V) = 0 := hx
    exact hf (hfx.trans (map_zero f).symm)
  obtain ⟨gMod, hgMod⟩ := MonoidAlgebra.exists_leftInverse_of_injective fMod hker
  refine ⟨(_root_.Representation.IntertwiningMap.equivLinearMapAsModule σ ρ).symm gMod, ?_⟩
  ext v
  exact LinearMap.congr_fun hgMod (ρ.asModuleEquiv.symm v)

private lemma exists_surj_permRepOfPartition_to_spechtModule (κ : n.Partition) :
    ∃ (π : _root_.Representation.IntertwiningMap
        (permRepOfPartition κ) (spechtModule (R := ℚ) κ).ρ)
      (ι : _root_.Representation.IntertwiningMap
        (spechtModule (R := ℚ) κ).ρ (permRepOfPartition κ)),
      π.comp ι = .id (spechtModule (R := ℚ) κ).ρ := by
  let ι : _root_.Representation.IntertwiningMap (spechtModule (R := ℚ) κ).ρ
      (permRepOfPartition κ) :=
    { toLinearMap :=
        (spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition κ)).toSubmodule.subtype
      isIntertwining' := fun σ ↦ by
        ext ⟨v, hv⟩
        rfl }
  have hinj : Function.Injective ι := Subtype.val_injective
  obtain ⟨π, hπ⟩ := exists_leftInverse_intertwiningMap ι hinj
  exact ⟨π, ι, hπ⟩

private lemma exists_nonzero_intertwiningMap_from_permTprod {lam μ ν : n.Partition}
    (h : spechtKroneckerCoeff lam μ ν ≠ 0) :
    ∃ ψ : _root_.Representation.IntertwiningMap
        (_root_.Representation.tprod (permRepOfPartition lam) (permRepOfPartition μ))
        (spechtModule (R := ℚ) ν).ρ,
      ψ ≠ 0 := by
  have hpos : 0 < finrank ℚ (_root_.Representation.IntertwiningMap (spechtModule (R := ℚ) ν).ρ
      (_root_.Representation.tprod (spechtModule (R := ℚ) lam).ρ (spechtModule (R := ℚ) μ).ρ)) := by
    rw [← spechtKroneckerCoeff_def]
    exact Nat.pos_of_ne_zero h
  obtain ⟨f, hf0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have : _root_.Representation.IsIrreducible (spechtModule (R := ℚ) ν).ρ :=
    isIrreducible_spechtModule ν
  have hfinj : Function.Injective f :=
    (_root_.Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf0
  obtain ⟨g, hgf⟩ := exists_leftInverse_intertwiningMap f hfinj
  obtain ⟨π₁, ι₁, hπι₁⟩ := exists_surj_permRepOfPartition_to_spechtModule lam
  obtain ⟨π₂, ι₂, hπι₂⟩ := exists_surj_permRepOfPartition_to_spechtModule μ
  let ψ : _root_.Representation.IntertwiningMap
      (_root_.Representation.tprod (permRepOfPartition lam) (permRepOfPartition μ))
      (spechtModule (R := ℚ) ν).ρ :=
    g.comp (π₁.tensor π₂)
  refine ⟨ψ, fun hzero ↦ ?_⟩
  have hdim_pos : 0 < finrank ℚ (spechtModule (R := ℚ) ν) := finrank_spechtModule_pos ν
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim_pos
  have hπιδ (z : (spechtModule (R := ℚ) lam).V ⊗[ℚ] (spechtModule (R := ℚ) μ).V) :
      (π₁.tensor π₂) ((ι₁.tensor ι₂) z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      have ha := DFunLike.congr_fun hπι₁ a
      have hb := DFunLike.congr_fun hπι₂ b
      simp only [_root_.Representation.IntertwiningMap.comp_apply,
        _root_.Representation.IntertwiningMap.id_apply] at ha hb
      change π₁ (ι₁ a) ⊗ₜ[ℚ] π₂ (ι₂ b) = a ⊗ₜ[ℚ] b
      rw [ha, hb]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hcomp : ψ.comp ((ι₁.tensor ι₂).comp f) =
      _root_.Representation.IntertwiningMap.id (spechtModule (R := ℚ) ν).ρ := by
    apply _root_.Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    have h2 := DFunLike.congr_fun hgf x
    change g ((π₁.tensor π₂) ((ι₁.tensor ι₂) (f x))) = x
    rw [hπιδ (f x)]
    exact h2
  have h0v : ψ ((ι₁.tensor ι₂) (f v)) = 0 := by
    rw [hzero, _root_.Representation.IntertwiningMap.coe_zero, Pi.zero_apply]
  have hvid : ψ ((ι₁.tensor ι₂) (f v)) = v := by
    change (ψ.comp ((ι₁.tensor ι₂).comp f)) v =
      (_root_.Representation.IntertwiningMap.id (spechtModule (R := ℚ) ν).ρ) v
    rw [hcomp]
  exact hv (hvid.symm.trans h0v)

private lemma exists_tabloid_tprod_ne_zero {lam μ ν : n.Partition}
    (ψ : _root_.Representation.IntertwiningMap
      (_root_.Representation.tprod (permRepOfPartition lam) (permRepOfPartition μ))
      (spechtModule (R := ℚ) ν).ρ)
    (hψ : ψ ≠ 0) :
    ∃ (t₁ : YoungTableau (YoungDiagram.ofPartition lam))
      (t₂ : YoungTableau (YoungDiagram.ofPartition μ)),
      ψ (MonoidAlgebra.single (YoungTableau.tabloid t₁) (1 : ℚ) ⊗ₜ[ℚ]
        MonoidAlgebra.single (YoungTableau.tabloid t₂) (1 : ℚ)) ≠ 0 := by
  by_contra hnone
  push Not at hnone
  apply hψ
  apply _root_.Representation.IntertwiningMap.ext
  apply TensorProduct.ext'
  intro u v
  have hu : u ∈ Submodule.span ℚ
      (Set.range (permutationModuleBasis (R := ℚ)
        (shapePartition (YoungDiagram.ofPartition lam)))) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  have hv : v ∈ Submodule.span ℚ
      (Set.range (permutationModuleBasis (R := ℚ)
        (shapePartition (YoungDiagram.ofPartition μ)))) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  change ψ.toLinearMap (u ⊗ₜ[ℚ] v) = 0
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q₁, rfl⟩ := hx
    obtain ⟨t₁, rfl⟩ := YoungTableau.tabloid_surjective q₁
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q₂, rfl⟩ := hy
      obtain ⟨t₂, rfl⟩ := YoungTableau.tabloid_surjective q₂
      have hbasis₁ :
          permutationModuleBasis (R := ℚ) (shapePartition (YoungDiagram.ofPartition lam))
              (YoungTableau.tabloid t₁) =
            MonoidAlgebra.single (YoungTableau.tabloid t₁) (1 : ℚ) := by
        simp only [permutationModuleBasis, MonoidAlgebra.basis_apply]
      have hbasis₂ :
          permutationModuleBasis (R := ℚ) (shapePartition (YoungDiagram.ofPartition μ))
              (YoungTableau.tabloid t₂) =
            MonoidAlgebra.single (YoungTableau.tabloid t₂) (1 : ℚ) := by
        simp only [permutationModuleBasis, MonoidAlgebra.basis_apply]
      rw [hbasis₁, hbasis₂]
      exact hnone t₁ t₂
    | zero => rw [TensorProduct.tmul_zero, map_zero]
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [TensorProduct.tmul_add, map_add, hy₁, hy₂, add_zero]
    | smul r y _ hy => rw [TensorProduct.tmul_smul, map_smul, hy, smul_zero]
  | zero => rw [TensorProduct.zero_tmul, map_zero]
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [TensorProduct.add_tmul, map_add, hx₁, hx₂, add_zero]
  | smul r x _ hx =>
    rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, hx, smul_zero]

private lemma card_filter_rowIndex_finCongr (κ : n.Partition)
    (t : YoungTableau (YoungDiagram.ofPartition κ)) :
    (Finset.univ.filter fun x : Fin n ↦
      YoungTableau.rowIndex t ((finCongr (YoungDiagram.card_ofPartition κ)).symm x) = 0).card =
      (YoungDiagram.ofPartition κ).rowLen 0 := by
  let e := finCongr (YoungDiagram.card_ofPartition κ)
  have hbij :
      (Finset.univ.filter fun x : Fin n ↦ YoungTableau.rowIndex t (e.symm x) = 0) =
        Finset.map e.toEmbedding (Finset.univ.filter fun y ↦ YoungTableau.rowIndex t y = 0) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, e]
    exact ⟨fun hx ↦ ⟨e.symm x, hx, e.apply_symm_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by subst hyx; simpa only [Equiv.symm_apply_apply] using hy⟩
  rw [hbij, Finset.card_map, YoungTableau.card_filter_rowIndex_eq]

private lemma permRepOfPartition_smul_single_tabloid_eq_self
    {κ : n.Partition} (t : YoungTableau (YoungDiagram.ofPartition κ))
    {S : Finset (Fin n)}
    (hRow : S ⊆ Finset.univ.filter fun x : Fin n ↦
      YoungTableau.rowIndex t ((finCongr (YoungDiagram.card_ofPartition κ)).symm x) = 0)
    {σ : Equiv.Perm (Fin n)} (hfix : ∀ z ∉ S, σ z = z) :
    permRepOfPartition κ σ (MonoidAlgebra.single (YoungTableau.tabloid t) (1 : ℚ)) =
      MonoidAlgebra.single (YoungTableau.tabloid t) (1 : ℚ) := by
  let e := finCongr (YoungDiagram.card_ofPartition κ)
  let σ' : Equiv.Perm (Fin (YoungDiagram.ofPartition κ).card) := e.symm.permCongr σ
  have hmem : σ' ∈ YoungTableau.rowSubgroup t := by
    rw [YoungTableau.mem_rowSubgroup]
    intro y
    by_cases hy : e y ∈ S
    · have hσy : σ (e y) ∈ S := by
        by_contra hnot
        have heq := hfix (σ (e y)) hnot
        exact hnot ((σ.injective heq).symm ▸ hy)
      have h1 : YoungTableau.rowIndex t (e.symm (σ (e y))) = 0 :=
        (Finset.mem_filter.mp (hRow hσy)).2
      have h2 : YoungTableau.rowIndex t y = 0 := by
        have hmemy := (Finset.mem_filter.mp (hRow hy)).2
        simpa only [e, Equiv.symm_apply_apply] using hmemy
      change YoungTableau.rowIndex t (e.symm (σ (e y))) = YoungTableau.rowIndex t y
      rw [h1, h2]
    · have hfixy := hfix (e y) hy
      have hσ' : σ' y = y := by
        change e.symm (σ (e y)) = y
        rw [hfixy]
        exact e.symm_apply_apply y
      rw [hσ']
  have hstab := YoungTableau.smul_tabloid_eq_self_iff.mpr hmem
  change (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition κ))).ρ σ'
      (MonoidAlgebra.single (YoungTableau.tabloid t) (1 : ℚ)) =
    MonoidAlgebra.single (YoungTableau.tabloid t) (1 : ℚ)
  rw [_root_.Representation.ofMulAction_single, hstab]

private lemma sum_perm_polytabloid_eq_zero_of_rowLen_lt (ν : n.Partition) {S : Finset (Fin n)}
    (hlt : (YoungDiagram.ofPartition ν).rowLen 0 < S.card)
    (t : YoungTableau (YoungDiagram.ofPartition ν)) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ z ∉ S, σ z = z),
      (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).ρ
        ((finCongr (YoungDiagram.card_ofPartition ν)).symm.permCongr σ)
        (YoungTableau.polytabloid (R := ℚ) t) = 0 := by
  let e₃ := finCongr (YoungDiagram.card_ofPartition ν)
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ ∀ z ∉ S, σ z = z
  have himg : ∀ x ∈ S, YoungTableau.colIndex t (e₃.symm x) ∈
      Finset.range ((YoungDiagram.ofPartition ν).rowLen 0) := by
    intro x _
    rw [Finset.mem_range]
    exact (YoungTableau.colIndex_lt_rowLen t _).trans_le
      ((YoungDiagram.ofPartition ν).rowLen_anti 0 _ (Nat.zero_le _))
  have hcard_range : (Finset.range ((YoungDiagram.ofPartition ν).rowLen 0)).card < S.card := by
    simpa only [Finset.card_range] using hlt
  obtain ⟨x, hxS, y, hyS, hxy, hcol⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_range himg
  let τ : Equiv.Perm (Fin n) := Equiv.swap x y
  have hτ_inv : τ * τ = 1 := Equiv.swap_mul_self x y
  have hH_mul : ∀ σ : Equiv.Perm (Fin n), σ ∈ H ↔ σ * τ ∈ H := by
    have hm (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ H) : σ * τ ∈ H := by
      rw [Finset.mem_filter] at hσ ⊢
      refine ⟨Finset.mem_univ _, fun z hz ↦ ?_⟩
      have hzx : z ≠ x := fun h ↦ hz (h ▸ hxS)
      have hzy : z ≠ y := fun h ↦ hz (h ▸ hyS)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy]
      exact hσ.2 z hz
    intro σ
    refine ⟨hm σ, fun hστ ↦ ?_⟩
    have := hm (σ * τ) hστ
    rwa [mul_assoc, hτ_inv, mul_one] at this
  have hq_swap : e₃.symm.permCongr τ = Equiv.swap (e₃.symm x) (e₃.symm y) := by
    ext z
    rw [Equiv.permCongr_apply, Equiv.symm_symm]
    rcases eq_or_ne z (e₃.symm x) with rfl | hzx
    · simp only [Equiv.apply_symm_apply, Equiv.swap_apply_left, τ]
    · rcases eq_or_ne z (e₃.symm y) with rfl | hzy
      · simp only [Equiv.apply_symm_apply, Equiv.swap_apply_right, τ]
      · have hx' : e₃ z ≠ x := fun h ↦ hzx (e₃.eq_symm_apply.mpr h)
        have hy' : e₃ z ≠ y := fun h ↦ hzy (e₃.eq_symm_apply.mpr h)
        simp only [Equiv.swap_apply_of_ne_of_ne hx' hy', Equiv.symm_apply_apply,
          Equiv.swap_apply_of_ne_of_ne hzx hzy, τ]
  have hq_mem : e₃.symm.permCongr τ ∈ YoungTableau.colSubgroup t := by
    rw [hq_swap]
    exact YoungTableau.swap_mem_colSubgroup hcol
  have hq_sign : Equiv.Perm.sign (e₃.symm.permCongr τ) = -1 := by
    rw [hq_swap]
    exact Equiv.Perm.sign_swap (fun h ↦ hxy (e₃.symm.injective h))
  have hact : (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).ρ
      (e₃.symm.permCongr τ) (YoungTableau.polytabloid (R := ℚ) t) =
      -(YoungTableau.polytabloid (R := ℚ) t) := by
    rw [← YoungTableau.polytabloid_relabel,
      YoungTableau.polytabloid_relabel_of_mem_colSubgroup hq_mem, hq_sign]
    simp
  have hneg : ∑ σ ∈ H,
        (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).ρ
          (e₃.symm.permCongr σ) (YoungTableau.polytabloid (R := ℚ) t) =
      -(∑ σ ∈ H,
        (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).ρ
          (e₃.symm.permCongr σ) (YoungTableau.polytabloid (R := ℚ) t)) := by
    conv_lhs =>
      rw [← Finset.sum_bijective (· * τ)
        (Group.mulRight_bijective τ)
        (fun σ ↦ hH_mul σ)
        (fun σ _ ↦ rfl)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [show e₃.symm.permCongr (σ * τ) = e₃.symm.permCongr σ * e₃.symm.permCongr τ from
      map_mul e₃.symm.permCongrHom σ τ, map_mul, mul_apply_eq_comp, hact, map_neg]
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg)).resolve_left
    two_ne_zero

private lemma sum_perm_spechtModule_eq_zero_of_rowLen_lt (ν : n.Partition) {S : Finset (Fin n)}
    (hlt : (YoungDiagram.ofPartition ν).rowLen 0 < S.card)
    (v : (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V)
    (hv : v ∈ (spechtSubrepresentation (R := ℚ) (YoungDiagram.ofPartition ν)).toSubmodule) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ ∀ z ∉ S, σ z = z),
      (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).ρ
        ((finCongr (YoungDiagram.card_ofPartition ν)).symm.permCongr σ) v = 0 := by
  rw [spechtSubrepresentation_toSubmodule] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ := hx
    exact sum_perm_polytabloid_eq_zero_of_rowLen_lt ν hlt t
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x _ hx =>
    simp only [map_smul, ← Finset.smul_sum, hx, smul_zero]

/-- **Murnaghan–James–Kerber depth upper bound**: if $g_{\lambda, \mu, \nu} \neq 0$, then
$d_\nu \le d_\lambda + d_\mu$. -/
theorem partitionDepth_le_add_of_spechtKroneckerCoeff_ne_zero {lam μ ν : n.Partition}
    (h : spechtKroneckerCoeff lam μ ν ≠ 0) :
    partitionDepth ν ≤ partitionDepth lam + partitionDepth μ := by
  classical
  -- Step 1: Construct a nonzero intertwiner `ψ : M^λ ⊗_ℚ M^μ → S^ν` via Maschke splitting.
  obtain ⟨ψ, hψ_ne⟩ := exists_nonzero_intertwiningMap_from_permTprod h
  -- Step 2: Find a pure tensor of tabloids `{t₁} ⊗ {t₂}` on which `ψ` is nonzero.
  obtain ⟨t₁, t₂, hwne⟩ := exists_tabloid_tprod_ne_zero ψ hψ_ne
  set w := ψ (MonoidAlgebra.single (YoungTableau.tabloid t₁) (1 : ℚ) ⊗ₜ[ℚ]
    MonoidAlgebra.single (YoungTableau.tabloid t₂) (1 : ℚ))
  -- Step 3: Bound `n - |S|` on the intersection `S = R₁ ∩ Q₁` of first-row label sets.
  let e₁ := finCongr (YoungDiagram.card_ofPartition lam)
  let e₂ := finCongr (YoungDiagram.card_ofPartition μ)
  let R₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ YoungTableau.rowIndex t₁ (e₁.symm x) = 0
  let Q₁ : Finset (Fin n) := Finset.univ.filter fun x ↦ YoungTableau.rowIndex t₂ (e₂.symm x) = 0
  let S : Finset (Fin n) := R₁ ∩ Q₁
  have hS_bound : n - S.card ≤ partitionDepth lam + partitionDepth μ := by
    have hc_eq : (Sᶜ).card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have hR₁c : (R₁ᶜ).card = partitionDepth lam := by
      rw [Finset.card_compl, Fintype.card_fin, card_filter_rowIndex_finCongr, partitionDepth_def]
    have hQ₁c : (Q₁ᶜ).card = partitionDepth μ := by
      rw [Finset.card_compl, Fintype.card_fin, card_filter_rowIndex_finCongr, partitionDepth_def]
    rw [← hc_eq, Finset.compl_inter, ← hR₁c, ← hQ₁c]
    exact Finset.card_union_le R₁ᶜ Q₁ᶜ
  -- Step 4: Average over permutations fixing `Sᶜ`; `ν₁ < |S|` would kill every polytabloid and `w`.
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun σ ↦ ∀ z ∉ S, σ z = z
  have hH_pos : 0 < H.card :=
    Finset.card_pos.mpr ⟨1, by simp only [H, Finset.mem_filter, Finset.mem_univ,
      Equiv.Perm.one_apply, implies_true, and_self]⟩
  have hw_fix : ∀ σ ∈ H, (spechtModule (R := ℚ) ν).ρ σ w = w := by
    intro σ hσ
    have hfix : ∀ z ∉ S, σ z = z := (Finset.mem_filter.mp hσ).2
    have hfix₁ := permRepOfPartition_smul_single_tabloid_eq_self t₁ Finset.inter_subset_left hfix
    have hfix₂ := permRepOfPartition_smul_single_tabloid_eq_self t₂ Finset.inter_subset_right hfix
    change (spechtModule (R := ℚ) ν).ρ σ
      (ψ (MonoidAlgebra.single (YoungTableau.tabloid t₁) (1 : ℚ) ⊗ₜ[ℚ]
        MonoidAlgebra.single (YoungTableau.tabloid t₂) (1 : ℚ))) = w
    rw [← ψ.isIntertwining]
    dsimp only [w]
    congr 1
    rw [_root_.Representation.tprod_apply, TensorProduct.map_tmul, hfix₁, hfix₂]
  suffices hS_le : S.card ≤ (YoungDiagram.ofPartition ν).rowLen 0 by
    rw [partitionDepth_def]
    exact le_trans (Nat.sub_le_sub_left hS_le n) hS_bound
  by_contra hlt
  rw [not_le] at hlt
  have hsum_fixed : ∑ σ ∈ H, ((spechtModule (R := ℚ) ν).ρ σ w :
      (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) =
      (H.card : ℚ) • (w :
        (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) := by
    have hcongr : ∑ σ ∈ H, ((spechtModule (R := ℚ) ν).ρ σ w :
          (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) =
        ∑ _σ ∈ H, (w :
          (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [hw_fix σ hσ]
    rw [hcongr, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]
  have hzero_sum : ∑ σ ∈ H, ((spechtModule (R := ℚ) ν).ρ σ w :
      (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) = 0 :=
    sum_perm_spechtModule_eq_zero_of_rowLen_lt ν hlt (w : _) w.2
  rw [hsum_fixed] at hzero_sum
  have hw0 :
      (w : (permutationModule (R := ℚ) (shapePartition (YoungDiagram.ofPartition ν))).V) = 0 :=
    (smul_eq_zero.mp hzero_sum).resolve_left (Nat.cast_ne_zero.mpr hH_pos.ne')
  exact hwne (Subtype.ext hw0)

/-- **Murnaghan–James–Kerber depth triangle inequality**: whenever the Kronecker coefficient
$g_{\lambda, \mu, \nu}$ is nonzero, the depths $d_\lambda, d_\mu, d_\nu$ satisfy
$$\lvert d_\lambda - d_\mu \rvert \le d_\nu \le d_\lambda + d_\mu.$$ -/
theorem abs_sub_partitionDepth_le_of_spechtKroneckerCoeff_ne_zero {lam μ ν : n.Partition}
    (h : spechtKroneckerCoeff lam μ ν ≠ 0) :
    |(partitionDepth lam : ℤ) - partitionDepth μ| ≤ partitionDepth ν ∧
      partitionDepth ν ≤ partitionDepth lam + partitionDepth μ := by
  have h1 : partitionDepth ν ≤ partitionDepth lam + partitionDepth μ :=
    partitionDepth_le_add_of_spechtKroneckerCoeff_ne_zero h
  have h2 : partitionDepth lam ≤ partitionDepth μ + partitionDepth ν :=
    partitionDepth_le_add_of_spechtKroneckerCoeff_ne_zero
      (by rwa [← spechtKroneckerCoeff_rotate_left])
  have h3 : partitionDepth μ ≤ partitionDepth ν + partitionDepth lam :=
    partitionDepth_le_add_of_spechtKroneckerCoeff_ne_zero
      (by rwa [← spechtKroneckerCoeff_rotate_right])
  refine ⟨abs_sub_le_iff.mpr ⟨?_, ?_⟩, h1⟩ <;> omega

/-- **Non-sufficiency counterexample**: on $\mathfrak{S}_2$, $\lambda = \mu = \nu = (1, 1)$
satisfies $\lvert d_\lambda - d_\mu \rvert \le d_\nu \le d_\lambda + d_\mu$ (all depths equal $1$),
yet $g_{(1,1),(1,1),(1,1)} = 0$. -/
theorem spechtKroneckerCoeff_ones_two_eq_zero :
    spechtKroneckerCoeff (Nat.Partition.ones 2) (Nat.Partition.ones 2) (Nat.Partition.ones 2) = 0 ∧
      |(partitionDepth (Nat.Partition.ones 2) : ℤ) - partitionDepth (Nat.Partition.ones 2)| ≤
        partitionDepth (Nat.Partition.ones 2) ∧
      partitionDepth (Nat.Partition.ones 2) ≤
        partitionDepth (Nat.Partition.ones 2) + partitionDepth (Nat.Partition.ones 2) := by
  have hconj : (Nat.Partition.ones 2).conjugate ≠ Nat.Partition.ones 2 := by
    intro h
    have hrow : (YoungDiagram.ofPartition (Nat.Partition.ones 2).conjugate).rowLen 0 = 2 := by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
        YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
    have hrow' : (YoungDiagram.ofPartition (Nat.Partition.ones 2)).rowLen 0 = 2 := h ▸ hrow
    have hle := YoungDiagram.rowLen_ofPartition_ones_le_one 2 0
    omega
  refine ⟨?_, by simp only [partitionDepth_ones, Nat.add_one_sub_one, sub_self, abs_zero,
    Nat.cast_one, zero_le_one], by simp only [partitionDepth_ones, Nat.add_one_sub_one,
    Nat.reduceAdd, Nat.one_le_ofNat]⟩
  rw [spechtKroneckerCoeff_ones_left, ite_eq_right hconj]

/-- **Sharpness of the depth upper bound**: on $\mathfrak{S}_3$, $g_{(2,1),(2,1),(1,1,1)} = 1$
achieves $d_{(1,1,1)} = 2 = 1 + 1 = d_{(2,1)} + d_{(2,1)}$. -/
theorem spechtKroneckerCoeff_singletonSecondRow_one_ones_sharp :
    spechtKroneckerCoeff (Nat.Partition.singletonSecondRow 1)
        (Nat.Partition.singletonSecondRow 1) (Nat.Partition.ones 3) = 1 ∧
      partitionDepth (Nat.Partition.ones 3) =
        partitionDepth (Nat.Partition.singletonSecondRow 1) +
          partitionDepth (Nat.Partition.singletonSecondRow 1) := by
  exact ⟨spechtKroneckerCoeff_singletonSecondRow_one_ones,
    by simp only [partitionDepth_ones, Nat.add_one_sub_one, partitionDepth_singletonSecondRow,
      Nat.reduceAdd]⟩

end DepthInequality

end PaperLib.RepresentationTheory.SymmetricGroup
