/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.MixedTensor
public import PaperLib.RepresentationTheory.Symmetric.CentralIdempotent

import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Basic
import TauCeti.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Symmetric.Specht.Comparison

/-!
# Image and Kernel Dimensions for Walled Brauer Actions on Mixed Tensor Space

This module computes the exact characteristic-zero dimension of the image of the walled Brauer
action `MixedTensor.walledBrauerAction F N m n` and the general-linear centralizer on
`MixedTensor.MixedTensorSpace F N m n`, proves non-triviality of the kernel whenever
`N < m + n`, and provides explicit faithfulness and kernel-nontriviality witnesses. All results
are proved unconditionally under standard Lean axioms.

## Main results

* `MixedTensor.youngSymmetrizer_mem_spechtIsotypicComponent`: over any field `F` with
  `[Algebra ℚ F]`, the Young symmetrizer `μ.youngSymmetrizer F` lies in the `μ`-Specht isotypic
  component of the left regular representation `F[S_d]`.
* `MixedTensor.permTensorActionAlgHom_youngSymmetrizer_eq_zero_iff`: `permTensorActionAlgHom`
  annihilates `μ.youngSymmetrizer F` if and only if `N < (YoungDiagram.ofPartition μ).colLen 0`.
* `MixedTensor.finrank_range_permTensorActionAlgHom`,
  `MixedTensor.finrank_range_walledBrauerAction`,
  `MixedTensor.finrank_centralizer_range_mixedTensorRep`: dimension formula
  `∑_{μ ⊢ m+n, l(μ) ≤ N} (dim S^μ)^2` over any field `F` with `[Algebra ℚ F]`.
* `MixedTensor.finrank_range_walledBrauerAction_lt_of_lt`,
  `MixedTensor.ker_walledBrauerAction_ne_bot_of_lt`: whenever `N < m + n`, the image has
  dimension strictly less than `(m + n)!` and the kernel is nontrivial.
* `MixedTensor.walledBrauerAction_two_one_one_injective_witness`,
  `MixedTensor.walledBrauerAction_one_one_one_kernel_witness`: explicit witnesses at
  `(N, m, n) = (2, 1, 1)` and `(1, 1, 1)`.

## References

* G. Benkart, M. Chakrabarti, T. Halverson, R. Leduc, C. Lee, and J. Stroomer,
  *Tensor Product Representations of General Linear Groups and Their Connections with Brauer
  Algebras*, Journal of Algebra 166 (1994), 529–567, `doi:10.1006/jabr.1994.1166`.
* R. Goodman and N. R. Wallach, *Symmetry, Representations, and Invariants*, Springer, 2009,
  `doi:10.1007/978-0-387-79852-3`.
* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer, 2004,
  `doi:10.1007/978-1-4612-0979-9`.

## Tags

walled Brauer algebra, mixed tensor space, Schur–Weyl duality, Specht module, Young symmetrizer
-/

public section

open PiTensorProduct TauCeti PaperLib.WalledBrauer
open scoped Nat TensorProduct

universe u

namespace MixedTensor

section ImageDimension

private lemma neZero_factorial_of_algebraRat (F : Type u) [Field F] [Algebra ℚ F] (d : ℕ) :
    NeZero (d.factorial : F) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  exact ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'⟩

private theorem leftRegular_apply_eq {F G : Type*} [Field F] [Group G]
    (σ : G) (b : MonoidAlgebra F G) :
    Representation.leftRegular F G σ b = MonoidAlgebra.single σ (1 : F) * b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [map_add, mul_add, hx, hy]
  | single τ r =>
    simp [Representation.leftRegular, Representation.ofMulAction_single,
      MonoidAlgebra.single_mul_single]

private theorem leftRegular_asAlgebraHom_apply {F G : Type*} [Field F] [Group G]
    (a b : MonoidAlgebra F G) :
    (Representation.leftRegular F G).asAlgebraHom a b = a * b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, add_mul, hx, hy]
  | single σ r =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, leftRegular_apply_eq,
      show MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : F) by simp, smul_mul_assoc]

private theorem spechtBlockIdempotent_mul_youngSymmetrizer_of_ne_rat {d : ℕ} {μ ν : d.Partition}
    (hνμ : ν ≠ μ) :
    spechtBlockIdempotent ℚ ν * μ.youngSymmetrizer ℚ = 0 := by
  let D := YoungDiagram.ofPartition μ
  let t := (StandardYoungTableau.rowSuperstandard D).toTableau
  let eh := finCongr (YoungDiagram.card_ofPartition μ)
  let c : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)) := YoungTableau.youngSymmetrizer (R := ℚ) t
  let cI : YoungTableau.spechtIdeal t := ⟨c, YoungTableau.youngSymmetrizer_mem_spechtIdeal t⟩
  let e_ν' : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)) :=
    MonoidAlgebra.domCongr ℚ ℚ eh.symm.permCongrHom (spechtBlockIdempotent ℚ ν)
  -- Step 1: Via the comparison equivalence `spechtIdeal t ≃ S^μ`, `e_ν'` annihilates `cI`.
  have hzero_ideal :
      (YoungTableau.spechtIdealRep t).ρ.asAlgebraHom e_ν' cI = 0 := by
    let eqv := YoungTableau.spechtIdealEquivSpechtSubrepresentation t
    have heq :
        eqv.toIntertwiningMap ((YoungTableau.spechtIdealRep t).ρ.asAlgebraHom e_ν' cI) = 0 := by
      rw [eqv.toIntertwiningMap.apply_asAlgebraHom]
      have : NeZero (d.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'⟩
      have hact := asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne ℚ hνμ.symm
      have hsub :
          (spechtSubrepresentation (R := ℚ) D).toRepresentation.asAlgebraHom e_ν'
              (eqv.toIntertwiningMap cI) =
            Representation.asAlgebraHom (spechtModule (R := ℚ) μ).ρ
              (spechtBlockIdempotent ℚ ν) (eqv.toIntertwiningMap cI) := by
        have hcom :
            (spechtSubrepresentation (R := ℚ) D).toRepresentation.comp
                eh.symm.permCongrHom.toMonoidHom =
              (spechtModule (R := ℚ) μ).ρ :=
          rfl
        rw [← hcom]
        have hdom :
            Representation.asAlgebraHom
                (((spechtSubrepresentation (R := ℚ) D).toRepresentation.comp
                  eh.symm.permCongrHom.toMonoidHom) :
                  Representation ℚ (Equiv.Perm (Fin d)) _)
                (spechtBlockIdempotent ℚ ν) =
              (spechtSubrepresentation (R := ℚ) D).toRepresentation.asAlgebraHom e_ν' := by
          simp [e_ν']
        rw [hdom]
      rw [hsub, hact, LinearMap.zero_apply]
    exact eqv.injective (heq.trans (map_zero eqv).symm)
  -- Step 2: Translate the ideal action back to multiplication in `ℚ[S_{D.card}]`.
  have hc_mul : e_ν' * c = 0 := by
    have hcoe := congrArg Subtype.val hzero_ideal
    have hact : ∀ (a : MonoidAlgebra ℚ (Equiv.Perm (Fin D.card)))
        (x : YoungTableau.spechtIdeal t),
        ((YoungTableau.spechtIdealRep t).ρ.asAlgebraHom a x :
          MonoidAlgebra ℚ (Equiv.Perm (Fin D.card))) = a * (x : _) := fun a x ↦ by
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => rw [map_add, LinearMap.add_apply, Submodule.coe_add, hx₁, hx₂, add_mul]
      | single σ r =>
        rw [Representation.asAlgebraHom_single, LinearMap.smul_apply,
          Submodule.coe_smul_of_tower, YoungTableau.spechtIdealRep_ρ_apply_coe,
          show MonoidAlgebra.single σ r = r • MonoidAlgebra.single σ (1 : ℚ) by simp,
          smul_mul_assoc]
    simpa [hact] using hcoe
  -- Step 3: Transport along `eh.permCongrHom` to `ℚ[S_d]`.
  have hmap := congrArg (MonoidAlgebra.domCongr ℚ ℚ eh.permCongrHom) hc_mul
  rw [map_mul, map_zero] at hmap
  have hdom_cancel :
      MonoidAlgebra.domCongr ℚ ℚ eh.permCongrHom e_ν' = spechtBlockIdempotent ℚ ν := by
    dsimp only [e_ν']
    ext σ
    rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_domCongr]
    congr 1
  have hyoung : MonoidAlgebra.domCongr ℚ ℚ eh.permCongrHom c = μ.youngSymmetrizer ℚ := by
    rw [Nat.Partition.youngSymmetrizer_def]
    ext σ
    rw [MonoidAlgebra.coeff_domCongr, MonoidAlgebra.coeff_domCongr]
    change c.coeff (eh.permCongrHom.symm σ) =
      (YoungTableau.youngSymmetrizerOver ℚ
        (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau).coeff
        ((finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom.symm σ)
    rw [YoungTableau.youngSymmetrizerOver_coeff, Algebra.algebraMap_self_apply]
  rwa [hdom_cancel, hyoung] at hmap

private theorem mapAlgHom_spechtBlockIdempotent (F : Type u) [Field F] [Algebra ℚ F]
    {d : ℕ} (ν : d.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ F)
        (spechtBlockIdempotent ℚ ν) =
      spechtBlockIdempotent F ν := by
  ext σ
  rw [MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply, spechtBlockIdempotent_coeff,
    spechtBlockIdempotent_coeff, map_mul, map_mul, map_inv₀, map_natCast, map_natCast,
    map_intCast]

private theorem mapAlgHom_youngSymmetrizer (F : Type u) [Field F] [Algebra ℚ F]
    {d : ℕ} (μ : d.Partition) :
    MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ F) (μ.youngSymmetrizer ℚ) =
      μ.youngSymmetrizer F := by
  ext σ
  rw [MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply, Nat.Partition.youngSymmetrizer_def,
    Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr,
    MonoidAlgebra.coeff_domCongr, YoungTableau.youngSymmetrizerOver_coeff,
    YoungTableau.youngSymmetrizerOver_coeff, Algebra.algebraMap_self_apply]

/-- Over any field `F` with `[Algebra ℚ F]`, the Young symmetrizer `μ.youngSymmetrizer F` lies in
the `μ`-Specht isotypic component of the left regular representation `F[S_d]`. -/
theorem youngSymmetrizer_mem_spechtIsotypicComponent (F : Type u) [Field F] [Algebra ℚ F]
    {d : ℕ} (μ : d.Partition) :
    μ.youngSymmetrizer F ∈
      spechtIsotypicComponent (Representation.leftRegular F (Equiv.Perm (Fin d))) μ := by
  have := neZero_factorial_of_algebraRat F d
  rw [mem_spechtIsotypicComponent_iff, leftRegular_asAlgebraHom_apply]
  have hortho : ∀ ν : d.Partition, ν ≠ μ →
      spechtBlockIdempotent F ν * μ.youngSymmetrizer F = 0 := fun ν hν ↦ by
    have h0 := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin d)) (Algebra.ofId ℚ F))
      (spechtBlockIdempotent_mul_youngSymmetrizer_of_ne_rat hν)
    rwa [map_mul, map_zero, mapAlgHom_spechtBlockIdempotent, mapAlgHom_youngSymmetrizer] at h0
  calc
    spechtBlockIdempotent F μ * μ.youngSymmetrizer F
      = ∑ ν : d.Partition, spechtBlockIdempotent F ν * μ.youngSymmetrizer F := by
        rw [Finset.sum_eq_single μ (fun ν _ hν ↦ hortho ν hν) (by simp)]
    _ = (∑ ν : d.Partition, spechtBlockIdempotent F ν) * μ.youngSymmetrizer F :=
        (Finset.sum_mul _ _ _).symm
    _ = μ.youngSymmetrizer F := by rw [sum_spechtBlockIdempotent_eq_one, one_mul]

/-- The Young symmetrizer `μ.youngSymmetrizer F` is annihilated by `permTensorActionAlgHom F N d`
if and only if `N < (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem permTensorActionAlgHom_youngSymmetrizer_eq_zero_iff (F : Type u) [Field F] [Algebra ℚ F]
    {N d : ℕ} (μ : d.Partition) :
    permTensorActionAlgHom F N d (μ.youngSymmetrizer F) = 0 ↔
      N < (YoungDiagram.ofPartition μ).colLen 0 := by
  let D := YoungDiagram.ofPartition μ
  let t := (StandardYoungTableau.rowSuperstandard D).toTableau
  have hrng :
      LinearMap.range (permTensorActionAlgHom F N d (μ.youngSymmetrizer F)) = ⊥ ↔
        permTensorActionAlgHom F N d (μ.youngSymmetrizer F) = 0 :=
    LinearMap.range_eq_bot
  rw [← hrng, permTensorActionAlgHom_def, Nat.Partition.youngSymmetrizer_def,
    ← map_reindex_range_permTensorAction_asAlgebraHom F N d (YoungDiagram.card_ofPartition μ)]
  have hmap :
      (LinearMap.range ((permTensorAction F N D.card).asAlgebraHom
          (YoungTableau.youngSymmetrizerOver F t))).map
          (PiTensorProduct.reindex F (fun _ ↦ Fin N → F)
            (finCongr (YoungDiagram.card_ofPartition μ)) :
            (⨂[F]^(D.card) (Fin N → F)) →ₗ[F] (⨂[F]^d (Fin N → F))) = ⊥ ↔
        LinearMap.range ((permTensorAction F N D.card).asAlgebraHom
          (YoungTableau.youngSymmetrizerOver F t)) = ⊥ :=
    Submodule.map_eq_bot_iff
      (e := PiTensorProduct.reindex F (fun _ ↦ Fin N → F)
        (finCongr (YoungDiagram.card_ofPartition μ)))
  rw [hmap, ← permTensorActionAlgHom_def, ← YoungTableau.weylModule_toSubmodule,
    show (YoungTableau.weylModule F N t).toSubmodule = ⊥ ↔ YoungTableau.weylModule F N t = ⊥ from
      ⟨fun h ↦ Subrepresentation.toSubmodule_injective h,
       fun h ↦ congrArg Subrepresentation.toSubmodule h⟩,
    YoungTableau.weylModule_eq_bot_iff]

private theorem twoSidedIdeal_eq_bot_or_top_of_spechtIsotypic (F : Type u) [Field F]
    {d : ℕ} [NeZero (d.factorial : F)] (μ : d.Partition)
    (K : Submodule F (MonoidAlgebra F (Equiv.Perm (Fin d))))
    (hKle : K ≤ (spechtIsotypicComponent
      (Representation.leftRegular F (Equiv.Perm (Fin d))) μ).toSubmodule)
    (hK_left : ∀ a x, x ∈ K → a * x ∈ K) (hK_right : ∀ x b, x ∈ K → x * b ∈ K) :
    K = ⊥ ∨
      K = (spechtIsotypicComponent
        (Representation.leftRegular F (Equiv.Perm (Fin d))) μ).toSubmodule := by
  classical
  let ρ := Representation.leftRegular F (Equiv.Perm (Fin d))
  let I := spechtIsotypicComponent ρ μ
  by_cases hKbot : K = ⊥
  · exact Or.inl hKbot
  · right
    refine le_antisymm hKle ?_
    -- Step 1: Extract a simple `S_d`-subrepresentation `V₀ ⊆ K` and identify it as `S^μ`.
    let K_sub : Subrepresentation I.toRepresentation :=
      { toSubmodule := K.comap I.toSubmodule.subtype
        apply_mem_toSubmodule σ x hx := by
          simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
          change (I.toRepresentation σ x : MonoidAlgebra F _) ∈ K
          rw [Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
            leftRegular_apply_eq]
          exact hK_left _ _ hx }
    have hK_sub_ne : K_sub ≠ ⊥ := fun hbot ↦ hKbot <| by
      refine (Submodule.eq_bot_iff K).mpr fun x hx ↦ ?_
      have hx' : (⟨x, hKle hx⟩ : I.toSubmodule) ∈ K_sub.toSubmodule := hx
      rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hx'
      exact congrArg Subtype.val hx'
    obtain ⟨V₀, hV₀_le, hV₀_atom⟩ := Representation.exists_isAtom_le hK_sub_ne
    have hV₀_irr := Representation.isIrreducible_toRepresentation_of_isAtom hV₀_atom
    have : NeZero (Nat.card (Equiv.Perm (Fin d)) : F) := by
      rw [Nat.card_perm, Nat.card_fin]; infer_instance
    obtain ⟨ν, ⟨eν⟩, -⟩ :=
      existsUnique_nonempty_equiv_spechtModule_of_neZero_factorial V₀.toRepresentation
    have hνμ : ν = μ := by
      by_contra hne
      have : Nontrivial V₀.toSubmodule := hV₀_irr.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : V₀.toSubmodule)
      have hv_mem : ((v : I.toSubmodule) : MonoidAlgebra F _) ∈ I.toSubmodule := v.1.2
      have h1 : V₀.toRepresentation.asAlgebraHom (spechtBlockIdempotent F μ) v = v :=
        Subtype.ext <| Subtype.ext <| by
          rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
            Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
            leftRegular_asAlgebraHom_apply,
            ← leftRegular_asAlgebraHom_apply (spechtBlockIdempotent F μ) _,
            (mem_spechtIsotypicComponent_iff ρ μ).mp hv_mem]
      have h2 : eν (V₀.toRepresentation.asAlgebraHom (spechtBlockIdempotent F μ) v) = 0 := by
        rw [← Representation.Equiv.coe_toIntertwiningMap, eν.toIntertwiningMap.apply_asAlgebraHom,
          asAlgebraHom_spechtBlockIdempotent_spechtModule_of_ne F hne, LinearMap.zero_apply]
      exact hv (eν.injective ((h1 ▸ h2).trans (map_zero eν).symm))
    subst ν
    -- Step 2: Use Maschke's retraction onto `V₀` to map `V₀` onto every simple summand `T i`
    -- via a left-`S_d`-equivariant endomorphism of `F[S_d]`, i.e., right multiplication.
    obtain ⟨T, hT_int, hT_irr⟩ := exists_isInternal_spechtIsotypicComponent_copies ρ μ
    obtain ⟨π, hπ⟩ := V₀.subtype.exists_leftInverse_of_injective
      (fun a b h ↦ Subtype.ext (by simpa only [Subrepresentation.coe_subtype] using h))
    let proj : Representation.IntertwiningMap ρ I.toRepresentation :=
      { toLinearMap := (ρ.asAlgebraHom (spechtBlockIdempotent F μ)).codRestrict I.toSubmodule
          fun a ↦ ⟨a, rfl⟩
        isIntertwining' σ := LinearMap.ext fun a ↦ Subtype.ext <| by
          change ρ.asAlgebraHom (spechtBlockIdempotent F μ) (ρ σ a) =
            ρ σ (ρ.asAlgebraHom (spechtBlockIdempotent F μ) a)
          have hcomm := Subalgebra.mem_center_iff.mp (spechtBlockIdempotent_mem_center F μ)
            (MonoidAlgebra.single σ 1)
          have hact := LinearMap.congr_fun (congrArg ρ.asAlgebraHom hcomm) a
          simpa [map_mul, Representation.asAlgebraHom_single_one] using hact.symm }
    have hTi_le : ∀ i, (T i).toSubmodule.map I.toSubmodule.subtype ≤ K := fun i _ ⟨t, ht, htx⟩ ↦ by
      obtain ⟨eTi⟩ := (hT_irr i).2
      let ψ : V₀.toRepresentation.Equiv (T i).toRepresentation := eν.trans eTi.symm
      let G : Representation.IntertwiningMap ρ ρ :=
        I.subtype.comp ((T i).subtype.comp (ψ.toIntertwiningMap.comp (π.comp proj)))
      let b : MonoidAlgebra F (Equiv.Perm (Fin d)) := G 1
      have hG_eq : ∀ a : MonoidAlgebra F _, G a = a * b := fun a ↦ by
        have ha := G.apply_asAlgebraHom a 1
        rw [leftRegular_asAlgebraHom_apply, mul_one, leftRegular_asAlgebraHom_apply] at ha
        exact ha
      let t_T : (T i).toSubmodule := ⟨t, ht⟩
      let v₀ : V₀.toSubmodule := ψ.symm t_T
      have hv₀_K : ((v₀ : I.toSubmodule) : MonoidAlgebra F _) ∈ K :=
        hV₀_le v₀.2
      have hGv₀ : G ((v₀ : I.toSubmodule) : MonoidAlgebra F _) = (t : MonoidAlgebra F _) := by
        have hproj : proj ((v₀ : I.toSubmodule) : MonoidAlgebra F _) = v₀.1 := Subtype.ext <|
          (mem_spechtIsotypicComponent_iff ρ μ).mp v₀.1.2
        have hπ_v : π v₀.1 = v₀ := by
          have h := DFunLike.congr_fun hπ v₀
          simpa only [Representation.IntertwiningMap.comp_apply,
            Subrepresentation.coe_subtype, Representation.IntertwiningMap.id_apply] using h
        simp only [G, Representation.IntertwiningMap.comp_apply, hproj, hπ_v,
          Subrepresentation.coe_subtype]
        dsimp only [v₀]
        rw [Representation.Equiv.coe_toIntertwiningMap, ψ.apply_symm_apply]
      rw [← htx, Submodule.coe_subtype, ← hGv₀, hG_eq]
      exact hK_right _ b hv₀_K
    -- Step 3: Since the `T i` span `I`, conclude `I ≤ K`.
    have htop :=
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hT_int).2
    have hmap : Submodule.map I.toSubmodule.subtype (⨆ i, (T i).toSubmodule) ≤ K := by
      rw [Submodule.map_iSup]
      exact iSup_le hTi_le
    rw [htop, Submodule.map_top] at hmap
    intro x hx
    exact hmap ⟨⟨x, hx⟩, rfl⟩

private theorem isInternal_map_spechtIsotypicComponent (F : Type u) [Field F] {N d : ℕ}
    [NeZero (d.factorial : F)] :
    DirectSum.IsInternal (fun μ : d.Partition ↦
      (((spechtIsotypicComponent (Representation.leftRegular F (Equiv.Perm (Fin d)))
          μ).toSubmodule.map (permTensorActionAlgHom F N d).toLinearMap).comap
        (permTensorActionAlgHom F N d).range.toSubmodule.subtype)) := by
  let act := permTensorActionAlgHom F N d
  let ρ := Representation.leftRegular F (Equiv.Perm (Fin d))
  let I : d.Partition → Submodule F (MonoidAlgebra F (Equiv.Perm (Fin d))) := fun μ ↦
    (spechtIsotypicComponent ρ μ).toSubmodule
  let Rng : Submodule F (Module.End F (⨂[F]^d (Fin N → F))) := act.range.toSubmodule
  let S : d.Partition → Submodule F Rng := fun μ ↦
    ((I μ).map act.toLinearMap).comap Rng.subtype
  change DirectSum.IsInternal S
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro μ
    rw [Submodule.disjoint_def]
    intro y hy₁ hy₂
    have hy₁' : (y : Module.End F _) ∈ (I μ).map act.toLinearMap := hy₁
    obtain ⟨x, hx, hxy⟩ := hy₁'
    rw [AlgHom.toLinearMap_apply] at hxy
    have hfix :
        act (spechtBlockIdempotent F μ) * (y : Module.End F _) = (y : Module.End F _) := by
      rw [← hxy, ← map_mul, ← leftRegular_asAlgebraHom_apply,
        (mem_spechtIsotypicComponent_iff ρ μ).mp hx]
    have hker :
        ⨆ (ν : d.Partition) (_ : ν ≠ μ), S ν ≤
          LinearMap.ker (LinearMap.mulLeft F (act (spechtBlockIdempotent F μ)) ∘ₗ
            Rng.subtype) := by
      refine iSup₂_le fun ν hν z hz ↦ ?_
      have hz' : (z : Module.End F _) ∈ (I ν).map act.toLinearMap := hz
      obtain ⟨w, hw, hzw⟩ := hz'
      rw [AlgHom.toLinearMap_apply] at hzw
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.mulLeft_apply, ← hzw, ← map_mul]
      have hw0 : spechtBlockIdempotent F μ * w = 0 := by
        have hw' := (mem_spechtIsotypicComponent_iff ρ ν).mp hw
        rw [leftRegular_asAlgebraHom_apply] at hw'
        rw [← hw', ← mul_assoc, spechtBlockIdempotent_mul_of_ne F hν.symm, zero_mul]
      rw [hw0, map_zero]
    have h0 := LinearMap.mem_ker.mp (hker hy₂)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply] at h0
    exact Subtype.ext (hfix.symm.trans h0)
  · rw [eq_top_iff]
    intro y _
    obtain ⟨a, ha⟩ := y.2
    change act a = (y : Module.End F _) at ha
    have ha_sum : a = ∑ μ : d.Partition, spechtBlockIdempotent F μ * a := by
      rw [← Finset.sum_mul, sum_spechtBlockIdempotent_eq_one, one_mul]
    have hmem : ∀ μ : d.Partition,
        (⟨act (spechtBlockIdempotent F μ * a),
          show act (spechtBlockIdempotent F μ * a) ∈ Rng from ⟨_, rfl⟩⟩ : Rng) ∈ S μ :=
      fun μ ↦ by
        refine ⟨spechtBlockIdempotent F μ * a, ?_, rfl⟩
        dsimp only [I]
        change spechtBlockIdempotent F μ * a ∈ spechtIsotypicComponent ρ μ
        rw [mem_spechtIsotypicComponent_iff, leftRegular_asAlgebraHom_apply, ← mul_assoc,
          spechtBlockIdempotent_mul_self]
    have hy_sum :
        y = ∑ μ : d.Partition,
          (⟨act (spechtBlockIdempotent F μ * a),
            show act (spechtBlockIdempotent F μ * a) ∈ Rng from ⟨_, rfl⟩⟩ : Rng) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change (y : Module.End F _) = ∑ μ : d.Partition, act (spechtBlockIdempotent F μ * a)
      rw [← map_sum, ← ha_sum, ha]
    rw [hy_sum]
    exact Submodule.sum_mem _ fun μ _ ↦ Submodule.mem_iSup_of_mem μ (hmem μ)

private theorem finrank_map_spechtIsotypicComponent_eq (F : Type u) [Field F] [Algebra ℚ F]
    (N : ℕ) {d : ℕ} (μ : d.Partition) :
    Module.finrank F
        ((((spechtIsotypicComponent (Representation.leftRegular F (Equiv.Perm (Fin d)))
            μ).toSubmodule.map (permTensorActionAlgHom F N d).toLinearMap).comap
          (permTensorActionAlgHom F N d).range.toSubmodule.subtype)) =
      if (YoungDiagram.ofPartition μ).colLen 0 ≤ N then
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2
      else 0 := by
  have := neZero_factorial_of_algebraRat F d
  let act := permTensorActionAlgHom F N d
  let ρ := Representation.leftRegular F (Equiv.Perm (Fin d))
  let I : Submodule F (MonoidAlgebra F (Equiv.Perm (Fin d))) :=
    (spechtIsotypicComponent ρ μ).toSubmodule
  let Rng : Submodule F (Module.End F (⨂[F]^d (Fin N → F))) := act.range.toSubmodule
  let S : Submodule F Rng := (I.map act.toLinearMap).comap Rng.subtype
  change Module.finrank F S = _
  have hS_equiv : S ≃ₗ[F] I.map act.toLinearMap :=
    LinearEquiv.ofBijective
      ((Rng.subtype.comp S.subtype).codRestrict (I.map act.toLinearMap) fun z ↦ z.2)
      ⟨fun a b h ↦ by
          have h' := congrArg (Subtype.val : (I.map act.toLinearMap) → _) h
          exact Subtype.ext (Subtype.ext h'),
        fun z ↦ ⟨⟨⟨z.1, show z.1 ∈ Rng from by
          obtain ⟨x, -, hx⟩ := z.2
          exact ⟨x, hx⟩⟩, z.2⟩, Subtype.ext rfl⟩⟩
  rw [hS_equiv.finrank_eq]
  let fμ : I →ₗ[F] I.map act.toLinearMap :=
    (act.toLinearMap.comp I.subtype).codRestrict _ fun ⟨x, hx⟩ ↦ ⟨x, hx, rfl⟩
  have hfμ_surj : Function.Surjective fμ := fun ⟨y, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let K : Submodule F (MonoidAlgebra F (Equiv.Perm (Fin d))) :=
    LinearMap.ker act.toLinearMap ⊓ I
  have hK_two : (∀ a x, x ∈ K → a * x ∈ K) ∧ (∀ x b, x ∈ K → x * b ∈ K) := by
    refine ⟨fun a x ⟨hx1, hx2⟩ ↦ ⟨?_, ?_⟩, fun x b ⟨hx1, hx2⟩ ↦ ⟨?_, ?_⟩⟩
    · change act x = 0 at hx1
      change act (a * x) = 0
      rw [map_mul, hx1, mul_zero]
    · change x ∈ spechtIsotypicComponent ρ μ at hx2
      change a * x ∈ spechtIsotypicComponent ρ μ
      rw [mem_spechtIsotypicComponent_iff, leftRegular_asAlgebraHom_apply] at hx2 ⊢
      have hcomm := Subalgebra.mem_center_iff.mp (spechtBlockIdempotent_mem_center F μ) a
      rw [← mul_assoc, ← hcomm, mul_assoc, hx2]
    · change act x = 0 at hx1
      change act (x * b) = 0
      rw [map_mul, hx1, zero_mul]
    · change x ∈ spechtIsotypicComponent ρ μ at hx2
      change x * b ∈ spechtIsotypicComponent ρ μ
      rw [mem_spechtIsotypicComponent_iff, leftRegular_asAlgebraHom_apply] at hx2 ⊢
      rw [← mul_assoc, hx2]
  rcases twoSidedIdeal_eq_bot_or_top_of_spechtIsotypic F μ K inf_le_right hK_two.1 hK_two.2 with
    hK_bot | hK_top
  · have hcol : (YoungDiagram.ofPartition μ).colLen 0 ≤ N := by
      by_contra hlt
      have h0 : permTensorActionAlgHom F N d (μ.youngSymmetrizer F) = 0 :=
        (permTensorActionAlgHom_youngSymmetrizer_eq_zero_iff F μ).mpr (not_le.mp hlt)
      have hmem : μ.youngSymmetrizer F ∈ K :=
        ⟨h0, Subrepresentation.mem_toSubmodule.mpr
          (youngSymmetrizer_mem_spechtIsotypicComponent F μ)⟩
      rw [hK_bot, Submodule.mem_bot] at hmem
      have h1 := congrArg (fun x : MonoidAlgebra F _ ↦ x.coeff 1) hmem
      rw [Nat.Partition.youngSymmetrizer_coeff_one, MonoidAlgebra.coeff_zero] at h1
      exact one_ne_zero h1
    simp only [hcol, ↓reduceIte]
    have hker_fμ : LinearMap.ker fμ = ⊥ := by
      ext ⟨x, hx⟩
      simp only [LinearMap.mem_ker, fμ, LinearMap.codRestrict_apply, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.ext_iff, ZeroMemClass.coe_zero, Submodule.mem_bot]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by subst h0; simp⟩
      have hxK : x ∈ K := ⟨h0, hx⟩
      rwa [hK_bot, Submodule.mem_bot] at hxK
    have hfμ_bij : Function.Bijective fμ := ⟨LinearMap.ker_eq_bot.mp hker_fμ, hfμ_surj⟩
    rw [← (LinearEquiv.ofBijective fμ hfμ_bij).finrank_eq,
      finrank_spechtIsotypicComponent_leftRegular, finrank_spechtModule_eq_rat]
  · have hcol : N < (YoungDiagram.ofPartition μ).colLen 0 := by
      rw [← permTensorActionAlgHom_youngSymmetrizer_eq_zero_iff F μ]
      have hmem := hK_top ▸ Subrepresentation.mem_toSubmodule.mpr
        (youngSymmetrizer_mem_spechtIsotypicComponent F μ)
      exact LinearMap.mem_ker.mp hmem.1
    simp only [not_le.mpr hcol, ↓reduceIte]
    have hS0 : I.map act.toLinearMap = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro y ⟨x, hx, hxy⟩
      have hxK : x ∈ K := hK_top ▸ hx
      rw [← hxy]
      exact hxK.1
    rw [hS0, finrank_bot]

/-- **Dimension formula for the image of `k[S_d]` on `(k^N)^{⊗ d}`**: over any field `F` with
`[Algebra ℚ F]`,
`finrank F (permTensorActionAlgHom F N d).range = ∑_{μ ⊢ d, l(μ) ≤ N} (dim S^μ)^2`. -/
theorem finrank_range_permTensorActionAlgHom (F : Type u) [Field F] [Algebra ℚ F] (N d : ℕ) :
    Module.finrank F (permTensorActionAlgHom F N d).range =
      ∑ μ ∈ Finset.univ.filter
        (fun μ : d.Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  classical
  have := neZero_factorial_of_algebraRat F d
  let act := permTensorActionAlgHom F N d
  let ρ := Representation.leftRegular F (Equiv.Perm (Fin d))
  let Rng : Submodule F (Module.End F (⨂[F]^d (Fin N → F))) := act.range.toSubmodule
  let S : d.Partition → Submodule F Rng := fun μ ↦
    ((spechtIsotypicComponent ρ μ).toSubmodule.map act.toLinearMap).comap Rng.subtype
  have hS_int : DirectSum.IsInternal S := isInternal_map_spechtIsotypicComponent F
  have hfin_sum : Module.finrank F act.range = ∑ μ : d.Partition, Module.finrank F (S μ) := by
    have : Module.Free F (⨂[F]^d (Fin N → F)) :=
      Module.Free.of_basis (tensorPowerBasis F N d)
    have : Module.Finite F (⨂[F]^d (Fin N → F)) :=
      Module.Finite.of_basis (tensorPowerBasis F N d)
    have : Module.Finite F (Module.End F (⨂[F]^d (Fin N → F))) := inferInstance
    have : Module.Finite F ↥Rng := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian Rng)
    have : ∀ μ, Module.Finite F ↥(S μ) := fun μ ↦
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (S μ))
    have : ∀ μ, Module.Free F ↥(S μ) := fun μ ↦
      Module.Free.of_basis (Module.Basis.ofVectorSpace F ↥(S μ))
    rw [← Subalgebra.finrank_toSubmodule]
    change Module.finrank F Rng = _
    rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS_int).finrank_eq,
      Module.finrank_directSum]
  rw [hfin_sum]
  dsimp only [S, act, ρ, Rng]
  simp_rw [finrank_map_spechtIsotypicComponent_eq]
  rw [Finset.sum_filter]

private theorem finrank_walledBrauerAction_range_eq_of_injective (F : Type u) [Field F]
    {N m n : ℕ} (hf : Function.Injective (walledBrauerAction F N m n)) :
    Module.finrank F (walledBrauerAction F N m n).range = (m + n)! := by
  rw [← Subalgebra.finrank_toSubmodule]
  have hrng : (walledBrauerAction F N m n).range.toSubmodule =
      LinearMap.range (walledBrauerAction F N m n).toLinearMap := by
    ext x
    rfl
  rw [hrng, (LinearEquiv.ofInjective (walledBrauerAction F N m n).toLinearMap hf).finrank_eq.symm,
    finrank_walledSubalgebra]

/-- **Image dimension formula for the walled Brauer action**: over any field `F` with
`[Algebra ℚ F]`, `finrank F (walledBrauerAction F N m n).range = ∑_{μ ⊢ m+n, l(μ) ≤ N} (dim S^μ)^2`.
-/
theorem finrank_range_walledBrauerAction (F : Type u) [Field F] [Algebra ℚ F] (N m n : ℕ) :
    Module.finrank F (walledBrauerAction F N m n).range =
      ∑ μ ∈ Finset.univ.filter
        (fun μ : (m + n).Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  rw [finrank_range_walledBrauerAction_eq_finrank_range_permTensorActionAlgHom,
    finrank_range_permTensorActionAlgHom]

/-- **Commutant dimension formula on mixed tensor space**: over any infinite field `F` with
`[Algebra ℚ F]`, the centralizer of `GL(N, F)` on `MixedTensorSpace F N m n` has dimension
`∑_{μ ⊢ m+n, l(μ) ≤ N} (dim S^μ)^2`. -/
theorem finrank_centralizer_range_mixedTensorRep (F : Type u) [Field F] [Infinite F]
    [Algebra ℚ F] (N m n : ℕ) :
    Module.finrank F (Subalgebra.centralizer F (Set.range (mixedTensorRep F N m n))) =
      ∑ μ ∈ Finset.univ.filter
        (fun μ : (m + n).Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
  have := neZero_factorial_of_algebraRat F (m + n)
  rw [centralizer_range_mixedTensorRep_eq_range_walledBrauerAction,
    finrank_range_walledBrauerAction]

/-- In the non-semisimple regime `N < m + n`, the image of `walledBrauerAction F N m n` has
strictly smaller dimension than `(m + n)!`, because the sign representation `(1^{m+n})` has
column length `m + n > N`. -/
theorem finrank_range_walledBrauerAction_lt_of_lt (F : Type u) [Field F] [Algebra ℚ F]
    {N m n : ℕ} (hN : N < m + n) :
    Module.finrank F (walledBrauerAction F N m n).range < (m + n)! := by
  let signPart : (m + n).Partition := TauCeti.Nat.Partition.ones (m + n)
  have hSignCol : (YoungDiagram.ofPartition signPart).colLen 0 = m + n := by
    dsimp only [signPart]
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  have hSumEq :
      ∑ μ : (m + n).Partition, Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 = (m + n)! := by
    have h := finrank_range_walledBrauerAction F (m + n) m n
    have hRng := finrank_walledBrauerAction_range_eq_of_injective F
      (walledBrauerAction_injective_of_le F (le_refl (m + n)))
    have hAll :
        Finset.univ.filter
          (fun μ : (m + n).Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ m + n) =
          Finset.univ := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [YoungDiagram.colLen_zero_ofPartition]
      exact Nat.Partition.card_parts_le μ
    rw [hRng, hAll] at h
    exact h.symm
  rw [finrank_range_walledBrauerAction, ← hSumEq]
  have hpos : 0 < Module.finrank ℚ (spechtModule (R := ℚ) signPart) ^ 2 :=
    pow_pos (finrank_spechtModule_pos signPart) 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun μ : (m + n).Partition ↦ (YoungDiagram.ofPartition μ).colLen 0 ≤ N)]
  have hterm_pos :
      0 < ∑ μ ∈ Finset.univ.filter
        (fun μ : (m + n).Partition ↦ ¬ (YoungDiagram.ofPartition μ).colLen 0 ≤ N),
        Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 := by
    refine lt_of_lt_of_le hpos (Finset.single_le_sum
      (f := fun μ : (m + n).Partition ↦ Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2)
      (fun _ _ ↦ Nat.zero_le _) ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hSignCol]
    exact hN
  omega

/-- Whenever `N < m + n` over a characteristic-zero field, the kernel of
`walledBrauerAction F N m n` is nontrivial. -/
theorem ker_walledBrauerAction_ne_bot_of_lt (F : Type u) [Field F] [Algebra ℚ F] {N m n : ℕ}
    (hN : N < m + n) :
    LinearMap.ker (walledBrauerAction F N m n).toLinearMap ≠ ⊥ := by
  intro hbot
  have hinj : Function.Injective (walledBrauerAction F N m n) := LinearMap.ker_eq_bot.mp hbot
  have hRng := finrank_walledBrauerAction_range_eq_of_injective F hinj
  exact (finrank_range_walledBrauerAction_lt_of_lt F hN).ne hRng

/-- Positive faithfulness witness at `(N, m, n) = (2, 1, 1)`: `walledBrauerAction ℚ 2 1 1` is
injective with image dimension `2! = 2`. -/
theorem walledBrauerAction_two_one_one_injective_witness :
    Function.Injective (walledBrauerAction ℚ 2 1 1) ∧
      Module.finrank ℚ (walledBrauerAction ℚ 2 1 1).range = 2 := by
  have hinj : Function.Injective (walledBrauerAction ℚ 2 1 1) :=
    walledBrauerAction_injective_of_le ℚ (by decide)
  have hfin : Module.finrank ℚ (walledBrauerAction ℚ 2 1 1).range = 2 :=
    finrank_walledBrauerAction_range_eq_of_injective ℚ hinj
  exact ⟨hinj, hfin⟩

/-- Non-semisimple kernel witness at `(N, m, n) = (1, 1, 1)`: `1 - of (capCup 0 1)` is a nonzero
element of `walledSubalgebra ℚ 1 1 1` mapped to `0`, and
`finrank ℚ (walledBrauerAction ℚ 1 1 1).range = 1`. -/
theorem walledBrauerAction_one_one_one_kernel_witness :
    (∃ x : walledSubalgebra ℚ (1 : ℚ) 1 1, x ≠ 0 ∧ walledBrauerAction ℚ 1 1 1 x = 0) ∧
      Module.finrank ℚ (walledBrauerAction ℚ 1 1 1).range = 1 := by
  let d : BrauerDiagram (1 + 1) := capCup (0 : Fin 2) 1
  have hd_walled : IsWalled 1 1 d :=
    (isWalled_capCup_iff (m := 1) (n := 1) (by decide)).mpr (by decide)
  have hd_mem : (BrauerAlgebra.of d : BrauerAlgebra ℚ (1 : ℚ) (1 + 1)) ∈
      walledSubalgebra ℚ (1 : ℚ) 1 1 :=
    of_capCup_mem_walledSubalgebra_one_one ℚ 1
  let x : walledSubalgebra ℚ (1 : ℚ) 1 1 :=
    1 - ⟨BrauerAlgebra.of d, hd_mem⟩
  have hx_ne : x ≠ 0 := by
    intro h0
    have hc := congrArg (fun y : walledSubalgebra ℚ (1 : ℚ) 1 1 ↦ y.1.coeff (permToBrauer 1)) h0
    have hne : d ≠ permToBrauer (1 : Equiv.Perm (Fin 2)) :=
      capCup_ne_permToBrauer (by decide : (0 : Fin 2) ≠ 1) 1
    simp [x, BrauerAlgebra.coeff_one, BrauerAlgebra.coeff_of, hne.symm] at hc
  have hx_ker : walledBrauerAction ℚ 1 1 1 x = 0 := by
    apply (LinearMap.toMatrix (mixedTensorBasis ℚ 1 1 1) (mixedTensorBasis ℚ 1 1 1)).injective
    rw [map_zero]
    ext ⟨v₁, v₂⟩ ⟨u₁, u₂⟩
    have hv1 : v₁ = 0 := funext fun i ↦ Fin.eq_zero _
    have hv2 : v₂ = 0 := funext fun i ↦ Fin.eq_zero _
    have hu1 : u₁ = 0 := funext fun i ↦ Fin.eq_zero _
    have hu2 : u₂ = 0 := funext fun i ↦ Fin.eq_zero _
    subst hv1; subst hv2; subst hu1; subst hu2
    have hsub : walledBrauerAction ℚ 1 1 1 x =
        1 - walledBrauerAction ℚ 1 1 1 ⟨BrauerAlgebra.of d, hd_mem⟩ := by
      simp [x, map_sub, map_one]
    rw [hsub, map_sub, LinearMap.toMatrix_one, toMatrix_walledBrauerAction_of ℚ 1 1 1 hd_walled]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.submatrix_apply,
      BrauerDiagram.orthogonalActionMatrix_apply]
    have hconst : d.IsConstantOnArcs
        (Sum.elim (splitIndexEquiv 1 1 (Fin 1) (0, 0))
          (splitIndexEquiv 1 1 (Fin 1) (0, 0))) :=
      (BrauerDiagram.isConstantOnArcs_def _ _).mpr fun _ ↦ Subsingleton.elim _ _
    simp [hconst]
  have hfin : Module.finrank ℚ (walledBrauerAction ℚ 1 1 1).range = 1 := by
    have : Nontrivial (MixedTensorSpace ℚ 1 1 1) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_mixedTensorSpace]; decide)
    have hpos : 0 < Module.finrank ℚ (walledBrauerAction ℚ 1 1 1).range := by
      rw [← Subalgebra.finrank_toSubmodule]
      refine (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)
        (M := (walledBrauerAction ℚ 1 1 1).range.toSubmodule)).mpr ?_
      refine ⟨⟨1, show (1 : Module.End ℚ (MixedTensorSpace ℚ 1 1 1)) ∈
          (walledBrauerAction ℚ 1 1 1).range from ⟨1, (walledBrauerAction ℚ 1 1 1).map_one⟩⟩, ?_⟩
      intro h0
      exact one_ne_zero (congrArg Subtype.val h0)
    have hlt : Module.finrank ℚ (walledBrauerAction ℚ 1 1 1).range < 2 := by
      simpa using finrank_range_walledBrauerAction_lt_of_lt ℚ (N := 1) (m := 1) (n := 1) (by decide)
    omega
  exact ⟨⟨x, hx_ne, hx_ker⟩, hfin⟩

end ImageDimension

end MixedTensor
