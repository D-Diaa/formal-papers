module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import TauCeti.LinearAlgebra.RootSystem.AffineCartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.BraidRelation
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Untwisted Affine Coxeter Matrix and Transpose Lattice Quotient Duality

This module establishes two algebraic foundations for the affine Bruhat–Tits Tits system and the
Kottwitz fundamental group quotient of a split Chevalley loop group:

1. **Untwisted affine Cartan and Coxeter matrices** (`affineCartanMatrix`, `affineCoxeterMatrix`,
   `affineWallRefl`, `orderOf_affineWallRefl_mul`, `prInfinite_affWeylGrp`):
   the untwisted affine Cartan matrix on `Option (Fin t.rank)` and its Coxeter matrix, matching
   the orders of products of simple wall reflections in `(t.rationalRootSystem ht).affineWeylGroup`.
2. **Transpose lattice quotient duality** (`quotient_range_transpose_mulVecLin_equiv`):
   for any nonsingular square integer matrix `M`, the finite abelian quotients
   `ℤ^r ⧸ range Mᵀ` and `ℤ^r ⧸ range M` are additively isomorphic via finite `ZMod |det M|` duality.
-/

public section

open TauCeti TauCeti.DynkinType
open scoped DirectSum

namespace AlgebraicGeometry.Parahoric

/-! ### 1. Untwisted Affine Cartan Matrix, Coxeter Matrix, and Wall Reflections -/

section AffineCoxeter

variable (t : DynkinType) (ht : t.Valid)

/-- The untwisted affine Cartan matrix of `t` indexed by `Option (Fin t.rank)` (`none` is the
affine node `α₀ = -θ` and `some i` is Bourbaki node `i`). -/
noncomputable def affineCartanMatrix :
    Matrix (Option (Fin t.rank)) (Option (Fin t.rank)) ℤ :=
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  (t.rationalBase ht).affineCartanMatrix.submatrix
    (Option.map (t.simpleSupportEquiv ht)) (Option.map (t.simpleSupportEquiv ht))

theorem affineCartanMatrix_def :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
    affineCartanMatrix t ht =
      (t.rationalBase ht).affineCartanMatrix.submatrix
        (Option.map (t.simpleSupportEquiv ht)) (Option.map (t.simpleSupportEquiv ht)) :=
  (rfl)

@[simp]
theorem affineCartanMatrix_apply (a b : Option (Fin t.rank)) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
    affineCartanMatrix t ht a b =
      (t.rationalBase ht).affineCartanMatrix
        (a.map (t.simpleSupportEquiv ht)) (b.map (t.simpleSupportEquiv ht)) :=
  (rfl)

theorem affineCartanMatrix_diag (a : Option (Fin t.rank)) :
    affineCartanMatrix t ht a a = 2 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  rw [affineCartanMatrix_apply]
  exact (t.rationalBase ht).affineCartanMatrix_apply_same _

theorem affineCartanMatrix_some_some (i j : Fin t.rank) :
    affineCartanMatrix t ht (some i) (some j) = t.cartanMatrix i j := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  rw [affineCartanMatrix_apply, Option.map_some, Option.map_some]
  simp

theorem affineCartanMatrix_offDiag_nonpos {a b : Option (Fin t.rank)} (hab : a ≠ b) :
    affineCartanMatrix t ht a b ≤ 0 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  rw [affineCartanMatrix_apply]
  refine (t.rationalBase ht).affineCartanMatrix_le_zero_of_ne fun h => hab ?_
  exact (Option.map_injective (t.simpleSupportEquiv ht).injective) h

theorem affineCartanMatrix_eq_zero_iff_symm (a b : Option (Fin t.rank)) :
    affineCartanMatrix t ht a b = 0 ↔ affineCartanMatrix t ht b a = 0 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  rw [affineCartanMatrix_apply, affineCartanMatrix_apply]
  exact (t.rationalBase ht).affineCartanMatrix_apply_eq_zero_iff_symm

/-- The untwisted affine Coxeter matrix on `Option (Fin t.rank)` read off `affineCartanMatrix`. -/
noncomputable def affineCoxeterMatrix : CoxeterMatrix (Option (Fin t.rank)) where
  M := Matrix.of fun a b =>
    if a = b then 1
    else match affineCartanMatrix t ht a b * affineCartanMatrix t ht b a with
      | 0 => 2
      | 1 => 3
      | 2 => 4
      | 3 => 6
      | _ => 0
  isSymm := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : a = b
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_comm]
  diagonal a := by simp
  off_diagonal a b hab := by
    simp only [Matrix.of_apply, ite_eq_right hab]
    split <;> decide

theorem affineCoxeterMatrix_diag (a : Option (Fin t.rank)) :
    affineCoxeterMatrix t ht a a = 1 :=
  (affineCoxeterMatrix t ht).diagonal a

@[simp]
theorem affineCoxeterMatrix_of_ne {a b : Option (Fin t.rank)} (hab : a ≠ b) :
    affineCoxeterMatrix t ht a b =
      match affineCartanMatrix t ht a b * affineCartanMatrix t ht b a with
      | 0 => 2
      | 1 => 3
      | 2 => 4
      | 3 => 6
      | _ => 0 := by
  change (if a = b then 1 else _) = _
  exact ite_eq_right hab

/-- On finite nodes `some i, some j`, `affineCoxeterMatrix` matches the Cartan product table of
`t.cartanMatrix`. -/
theorem affineCoxeterMatrix_some_some (i j : Fin t.rank) :
    affineCoxeterMatrix t ht (some i) (some j) =
      if i = j then 1
      else match t.cartanMatrix i j * t.cartanMatrix j i with
        | 0 => 2
        | 1 => 3
        | 2 => 4
        | 3 => 6
        | _ => 0 := by
  by_cases h : i = j
  · subst h; simp
  · have hne : (some i : Option (Fin t.rank)) ≠ some j := fun h' => h (Option.some.inj h')
    rw [affineCoxeterMatrix_of_ne t ht hne, ite_eq_right h,
      affineCartanMatrix_some_some, affineCartanMatrix_some_some]

/-- The affine node `none` is connected to at least one finite node `some i`
(`M none (some i) ≠ 2`). -/
theorem exists_affineCoxeterMatrix_none_some_ne_two :
    ∃ i : Fin t.rank, affineCoxeterMatrix t ht none (some i) ≠ 2 := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  have hnull := congrFun (t.rationalBase ht).affineMarks_vecMul_affineCartanMatrix none
  rw [Matrix.vecMul, dotProduct, Fintype.sum_option] at hnull
  simp only [RootPairing.Base.affineMarks_none, one_mul,
    RootPairing.Base.affineCartanMatrix_apply_same, Pi.zero_apply] at hnull
  have hex : ∃ j : (t.rationalBase ht).support,
      (t.rationalBase ht).affineCartanMatrix (some j) none ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum : ∑ j : (t.rationalBase ht).support,
        (t.rationalBase ht).affineMarks (some j) *
          (t.rationalBase ht).affineCartanMatrix (some j) none = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hall j, mul_zero]
    omega
  obtain ⟨j, hj⟩ := hex
  let i := (t.simpleSupportEquiv ht).symm j
  refine ⟨i, ?_⟩
  have hne : (none : Option (Fin t.rank)) ≠ some i := by simp
  rw [affineCoxeterMatrix_of_ne t ht hne]
  have hA1 : affineCartanMatrix t ht (some i) none ≠ 0 := by
    simpa [affineCartanMatrix_apply, i] using hj
  have hA2 : affineCartanMatrix t ht none (some i) ≠ 0 :=
    mt (affineCartanMatrix_eq_zero_iff_symm t ht none (some i)).mp hA1
  have hmul : affineCartanMatrix t ht none (some i) * affineCartanMatrix t ht (some i) none ≠ 0 :=
    mul_ne_zero hA2 hA1
  intro heq
  revert heq
  split <;> intro heq <;> first | exact hmul (by assumption) | contradiction

/-- The simple affine wall reflections in `(t.rationalRootSystem ht).affineWeylGroup`:
`none ↦ s_{θ, 1}` and `some i ↦ s_{αᵢ, 0}`. -/
noncomputable def affineWallRefl :
    Option (Fin t.rank) → ((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ))
  | none =>
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
    (t.rationalRootSystem ht).affineCoreflection (t.rationalBase ht).highestRoot 1
  | some i => (t.rationalRootSystem ht).affineCoreflection (t.simpleIndex ht i) 0

@[simp]
theorem affineWallRefl_none :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
    affineWallRefl t ht none =
      (t.rationalRootSystem ht).affineCoreflection (t.rationalBase ht).highestRoot 1 :=
  (rfl)

@[simp]
theorem affineWallRefl_some (i : Fin t.rank) :
    affineWallRefl t ht (some i) =
      (t.rationalRootSystem ht).affineCoreflection (t.simpleIndex ht i) 0 :=
  (rfl)

theorem affineWallRefl_mem_affineWeylGroup (a : Option (Fin t.rank)) :
    affineWallRefl t ht a ∈ (t.rationalRootSystem ht).affineWeylGroup := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  cases a with
  | none =>
    simpa using (t.rationalRootSystem ht).affineCoreflection_mem_affineWeylGroup
      (t.rationalBase ht).highestRoot (1 : ℤ)
  | some i =>
    simpa using (t.rationalRootSystem ht).affineCoreflection_mem_affineWeylGroup
      (t.simpleIndex ht i) (0 : ℤ)

private lemma linearIndependent_of_isPos_ne {α β : Fin t.numRoots}
    (hposα : (t.rationalBase ht).IsPos α) (hposβ : (t.rationalBase ht).IsPos β)
    (hne : α ≠ β) :
    LinearIndependent ℚ ![(t.rationalRootSystem ht).root α, (t.rationalRootSystem ht).root β] := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  refine RootPairing.IsReduced.linearIndependent P hne fun hneg => ?_
  have h1 := b.isPos_iff.mp hposα
  have h2 := b.isPos_iff.mp hposβ
  have hneg_ref : P.root (P.reflectionPerm β β) = -P.root β := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have href : α = P.reflectionPerm β β := P.root.injective (hneg.trans hneg_ref.symm)
  have hht : b.height α = -b.height β := by
    rw [href]; exact b.height_reflectionPerm_self β
  omega

private lemma orderOf_coreflection_mul_of_coxeterWeight {α β : Fin t.numRoots}
    (hposα : (t.rationalBase ht).IsPos α) (hposβ : (t.rationalBase ht).IsPos β)
    (hne : α ≠ β) :
    orderOf ((t.rationalRootSystem ht).coreflection α *
        (t.rationalRootSystem ht).coreflection β) =
      match (t.rationalRootSystem ht).pairingIn ℤ α β *
          (t.rationalRootSystem ht).pairingIn ℤ β α with
      | 0 => 2
      | 1 => 3
      | 2 => 4
      | 3 => 6
      | _ => 0 := by
  let P := t.rationalRootSystem ht
  have hli : LinearIndependent ℚ ![P.root α, P.root β] :=
    linearIndependent_of_isPos_ne t ht hposα hposβ hne
  have hc_ne4 : P.coxeterWeightIn ℤ α β ≠ 4 := by
    let _ : Module.IsReflexive ℚ (Fin t.rank → ℚ) := .of_isPerfPair P.toLinearMap
    exact (P.linearIndependent_iff_coxeterWeightIn_ne_four ℤ).mp hli
  have hc_mem := P.coxeterWeightIn_mem_set_of_isCrystallographic α β
  have hcw : P.coxeterWeightIn ℤ α β = P.pairingIn ℤ α β * P.pairingIn ℤ β α := rfl
  let φ : P.flip.weylGroup →* ((Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)) :=
    (RootPairing.Equiv.weightHom P.flip).domRestrict P.flip.weylGroup
  have hinj : Function.Injective φ :=
    (RootPairing.Equiv.weightHom_injective P.flip).comp Subtype.val_injective
  have hmap : φ (RootPairing.weylGroup.ofIdx P.flip α * RootPairing.weylGroup.ofIdx P.flip β) =
      P.coreflection α * P.coreflection β := by
    rw [map_mul]
    simp [φ, RootPairing.weylGroup.ofIdx]
    rfl
  have hord_flip :
      orderOf (P.coreflection α * P.coreflection β) =
        orderOf (RootPairing.weylGroup.ofIdx P.flip α * RootPairing.weylGroup.ofIdx P.flip β) := by
    rw [← hmap, orderOf_injective φ hinj]
  rw [hord_flip]
  have hpair_flip : P.flip.pairing α β * P.flip.pairing β α =
      ((P.pairingIn ℤ α β * P.pairingIn ℤ β α : ℤ) : ℚ) := by
    change P.pairing β α * P.pairing α β = _
    rw [← P.algebraMap_pairingIn ℤ β α, ← P.algebraMap_pairingIn ℤ α β]
    simp [mul_comm]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc_mem
  rw [hcw] at hc_mem hc_ne4
  rcases hc_mem with h0 | h1 | h2 | h3 | h4
  · rw [h0]
    change orderOf _ = 2
    have hp0 : P.pairingIn ℤ α β = 0 ∧ P.pairingIn ℤ β α = 0 := by
      let _ : Module.IsReflexive ℚ (Fin t.rank → ℚ) := .of_isPerfPair P.toLinearMap
      rcases mul_eq_zero.mp h0 with h | h
      · exact ⟨h, (P.pairingIn_eq_zero_iff (S := ℤ)).mp h⟩
      · exact ⟨(P.pairingIn_eq_zero_iff (S := ℤ)).mpr h, h⟩
    have hcomm : P.coreflection α * P.coreflection β = P.coreflection β * P.coreflection α := by
      apply LinearEquiv.ext
      intro v
      have h1 : P.pairing β α = 0 := by
        rw [← P.algebraMap_pairingIn ℤ, hp0.2]; simp
      have h2 : P.pairing α β = 0 := by
        rw [← P.algebraMap_pairingIn ℤ, hp0.1]; simp
      change P.coreflection α (P.coreflection β v) = P.coreflection β (P.coreflection α v)
      simp [RootPairing.coreflection_apply, map_sub, map_smul, h1, h2]
      abel
    have hsq_c : ∀ i : Fin t.numRoots, P.coreflection i * P.coreflection i = 1 := fun i =>
      LinearEquiv.ext fun v => by
        change P.coreflection i (P.coreflection i v) = v
        simp [RootPairing.coreflection_apply, map_sub, map_smul]
        module
    have hsq : (RootPairing.weylGroup.ofIdx P.flip α *
        RootPairing.weylGroup.ofIdx P.flip β) ^ 2 = 1 := by
      apply hinj
      rw [map_pow, map_one, hmap, sq]
      calc (P.coreflection α * P.coreflection β) * (P.coreflection α * P.coreflection β)
          = P.coreflection α * (P.coreflection β * P.coreflection α) * P.coreflection β := by
            group
        _ = P.coreflection α * (P.coreflection α * P.coreflection β) * P.coreflection β := by
            rw [← hcomm]
        _ = (P.coreflection α * P.coreflection α) * (P.coreflection β * P.coreflection β) := by
            group
        _ = 1 := by rw [hsq_c, hsq_c, mul_one]
    have hne1 : RootPairing.weylGroup.ofIdx P.flip α *
        RootPairing.weylGroup.ofIdx P.flip β ≠ 1 := by
      intro h1
      have hval := congrArg (fun g : P.flip.weylGroup => g • P.coroot α) h1
      have h2 : P.pairing β α = 0 := by rw [← P.algebraMap_pairingIn ℤ, hp0.2]; simp
      have hact : (RootPairing.weylGroup.ofIdx P.flip α *
          RootPairing.weylGroup.ofIdx P.flip β) • P.coroot α = -P.coroot α := by
        change P.coreflection α (P.coreflection β (P.coroot α)) = -P.coroot α
        simp [RootPairing.coreflection_apply, h2]
        module
      rw [hact, one_smul] at hval
      have hzero : (2 : ℚ) • P.coroot α = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp hval.symm
      exact P.ne_zero' α ((smul_eq_zero.mp hzero).resolve_left two_ne_zero)
    exact orderOf_eq_prime hsq hne1
  · rw [h1]
    exact RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_three P.flip α β
      (by rw [hpair_flip, h1]; norm_num) (by norm_num)
  · rw [h2]
    exact RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_four P.flip α β
      (by rw [hpair_flip, h2]; norm_num) (by norm_num)
  · rw [h3]
    exact RootPairing.weylGroup.orderOf_ofIdx_mul_ofIdx_eq_six P.flip α β
      (by rw [hpair_flip, h3]; norm_num) (by norm_num) (by norm_num)
  · exact absurd h4 hc_ne4

private lemma exists_root'_eq_one_and_eq_zero {α β : Fin t.numRoots}
    (hli : LinearIndependent ℚ ![((t.rationalRootSystem ht).root α),
      ((t.rationalRootSystem ht).root β)]) :
    ∃ v : Fin t.rank → ℚ,
      (t.rationalRootSystem ht).root' α v = 1 ∧ (t.rationalRootSystem ht).root' β v = 0 := by
  let P := t.rationalRootSystem ht
  have hne : ¬ LinearMap.ker (P.root' β) ≤ LinearMap.ker (P.root' α) := by
    intro hle
    have hdep : ∃ c : ℚ, P.root' α = c • P.root' β := by
      have hβ0 : P.root' β ≠ 0 := fun h => by
        have := congrArg (fun f : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ => f (P.coroot β)) h
        simp at this
      obtain ⟨w, hw⟩ : ∃ w, P.root' β w ≠ 0 := by
        by_contra h
        push Not at h
        exact hβ0 (LinearMap.ext h)
      refine ⟨P.root' α w / P.root' β w, LinearMap.ext fun x => ?_⟩
      have hmem : x - (P.root' β x / P.root' β w) • w ∈ LinearMap.ker (P.root' β) := by
        simp [LinearMap.mem_ker, hw]
      have hα0 := hle hmem
      simp only [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hα0
      simp only [LinearMap.smul_apply, smul_eq_mul]
      field_simp [hw] at hα0 ⊢
      linarith
    obtain ⟨c, hc⟩ := hdep
    have hroot : P.root α = c • P.root β := by
      ext k
      have hk := congrArg (fun f : (Fin t.rank → ℚ) →ₗ[ℚ] ℚ => f (Pi.single k 1)) hc
      simpa [P, RootPairing.root', t.toLinearMap_rationalRootSystem ht] using hk
    rw [linearIndependent_fin2] at hli
    exact hli.2 c hroot.symm
  rw [IsConcreteLE.not_le_iff_exists] at hne
  obtain ⟨u, huβ, huα⟩ := hne
  rw [LinearMap.mem_ker] at huβ huα
  refine ⟨(P.root' α u)⁻¹ • u, ?_, ?_⟩
  · change P.root' α ((P.root' α u)⁻¹ • u) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ huα]
  · change P.root' β ((P.root' α u)⁻¹ • u) = 0
    rw [map_smul, smul_eq_mul, huβ, mul_zero]

/-- **Orders of products of simple affine wall reflections match `affineCoxeterMatrix`.** -/
theorem orderOf_affineWallRefl_mul (a b : Option (Fin t.rank)) :
    orderOf (affineWallRefl t ht a * affineWallRefl t ht b) = affineCoxeterMatrix t ht a b := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  have hinj_toAff : Function.Injective
      (LinearEquiv.toAffineEquiv (k := ℚ) (V₁ := Fin t.rank → ℚ) (V₂ := Fin t.rank → ℚ)) := by
    intro f g h
    exact LinearEquiv.ext fun x =>
      congrArg (fun e : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => e x) h
  let toAffHom : ((Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)) →*
      ((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) :=
    { toFun := LinearEquiv.toAffineEquiv
      map_one' := by ext x; rfl
      map_mul' := fun f g => by ext x; rfl }
  have htoAff_inj : Function.Injective toAffHom := hinj_toAff
  have horder_none_some : ∀ j : Fin t.rank,
      orderOf (affineWallRefl t ht none * affineWallRefl t ht (some j)) =
        affineCoxeterMatrix t ht none (some j) := by
    intro j
    rw [affineCoxeterMatrix_of_ne t ht (by simp), affineWallRefl_none, affineWallRefl_some]
    have hmulA : affineCartanMatrix t ht none (some j) * affineCartanMatrix t ht (some j) none =
        P.pairingIn ℤ rb.highestRoot (t.simpleIndex ht j) *
          P.pairingIn ℤ (t.simpleIndex ht j) rb.highestRoot := by
      simp [affineCartanMatrix_apply, P, rb]
    rw [hmulA]
    by_cases heq : rb.highestRoot = t.simpleIndex ht j
    · rw [← heq, P.pairingIn_same, P.affineCoreflection_mul_affineCoreflection]
      simp only [sub_zero, one_smul]
      have hinf : ¬ IsOfFinOrder (AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ)
          (P.coroot rb.highestRoot)) := by
        intro hfin
        rw [isOfFinOrder_iff_pow_eq_one] at hfin
        obtain ⟨n, hn, hpow⟩ := hfin
        have h0 := congrArg (fun f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => f 0) hpow
        have hpow_apply : ∀ m : ℕ,
            ((AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (P.coroot rb.highestRoot)) ^ m) 0 =
              (m : ℚ) • P.coroot rb.highestRoot := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ', AffineEquiv.coe_mul, Function.comp_apply, ihm,
              AffineEquiv.constVAdd_apply, vadd_eq_add, Nat.cast_succ, add_smul, one_smul,
              add_comm]
        rw [hpow_apply n] at h0
        simp only [AffineEquiv.coe_one, id_eq] at h0
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        exact P.ne_zero' rb.highestRoot ((smul_eq_zero.mp h0).resolve_left hn0)
      rw [orderOf_eq_zero hinf]
      norm_num
    · have hli : LinearIndependent ℚ ![P.root rb.highestRoot, P.root (t.simpleIndex ht j)] :=
        linearIndependent_of_isPos_ne t ht rb.isPos_highestRoot
          (rb.isPos_of_mem_support (t.simpleIndex_mem_support j)) heq
      obtain ⟨v, hv1, hv0⟩ := exists_root'_eq_one_and_eq_zero t ht hli
      have hv1' : P.root' rb.highestRoot v = 1 := hv1
      have hv0' : P.root' (t.simpleIndex ht j) v = 0 := hv0
      let τ : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) :=
        AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (-v)
      have hτinv : ∀ x, τ⁻¹ x = x + v := fun x => by
        apply τ.injective
        change τ (τ.symm x) = -v + (x + v)
        rw [τ.apply_symm_apply]
        abel
      have hconj1 : τ * P.affineCoreflection rb.highestRoot 1 * τ⁻¹ =
          toAffHom (P.coreflection rb.highestRoot) := by
        apply AffineEquiv.ext
        intro x
        change τ (P.affineCoreflection rb.highestRoot 1 (τ⁻¹ x)) = P.coreflection rb.highestRoot x
        rw [hτinv]
        simp only [τ, AffineEquiv.constVAdd_apply, vadd_eq_add,
          RootPairing.affineCoreflection_apply, map_add, RootPairing.coreflection_apply, hv1',
          one_smul]
        abel
      have hconj2 : τ * P.affineCoreflection (t.simpleIndex ht j) 0 * τ⁻¹ =
          toAffHom (P.coreflection (t.simpleIndex ht j)) := by
        apply AffineEquiv.ext
        intro x
        change τ (P.affineCoreflection (t.simpleIndex ht j) 0 (τ⁻¹ x)) =
          P.coreflection (t.simpleIndex ht j) x
        rw [hτinv]
        simp only [τ, AffineEquiv.constVAdd_apply, vadd_eq_add,
          RootPairing.affineCoreflection_zero, LinearEquiv.coe_toAffineEquiv, map_add,
          RootPairing.coreflection_apply, hv0', zero_smul, sub_zero]
        abel
      have hconj_mul : τ * (P.affineCoreflection rb.highestRoot 1 *
          P.affineCoreflection (t.simpleIndex ht j) 0) * τ⁻¹ =
          toAffHom (P.coreflection rb.highestRoot * P.coreflection (t.simpleIndex ht j)) := by
        calc τ * (P.affineCoreflection rb.highestRoot 1 *
              P.affineCoreflection (t.simpleIndex ht j) 0) * τ⁻¹
            = (τ * P.affineCoreflection rb.highestRoot 1 * τ⁻¹) *
                (τ * P.affineCoreflection (t.simpleIndex ht j) 0 * τ⁻¹) := by group
          _ = toAffHom (P.coreflection rb.highestRoot) *
                toAffHom (P.coreflection (t.simpleIndex ht j)) := by rw [hconj1, hconj2]
          _ = _ := (map_mul toAffHom _ _).symm
      have hord_conj :
          orderOf (P.affineCoreflection rb.highestRoot 1 *
              P.affineCoreflection (t.simpleIndex ht j) 0) =
            orderOf (τ * (P.affineCoreflection rb.highestRoot 1 *
              P.affineCoreflection (t.simpleIndex ht j) 0) * τ⁻¹) :=
        SemiconjBy.orderOf_eq τ (by rw [SemiconjBy]; group)
      rw [hord_conj, hconj_mul, orderOf_injective toAffHom htoAff_inj]
      exact orderOf_coreflection_mul_of_coxeterWeight t ht rb.isPos_highestRoot
        (rb.isPos_of_mem_support (t.simpleIndex_mem_support j)) heq
  rcases a with _ | i <;> rcases b with _ | j
  · simp [affineWallRefl_none]
  · exact horder_none_some j
  · have hcomm : orderOf (affineWallRefl t ht (some i) * affineWallRefl t ht none) =
        orderOf (affineWallRefl t ht none * affineWallRefl t ht (some i)) :=
      SemiconjBy.orderOf_eq (affineWallRefl t ht none) (by rw [SemiconjBy]; group)
    rw [hcomm, horder_none_some i, (affineCoxeterMatrix t ht).symmetric]
  · by_cases hij : i = j
    · subst hij
      rw [affineWallRefl_some, P.affineCoreflection_zero, affineCoxeterMatrix_diag,
        orderOf_eq_one_iff]
      apply AffineEquiv.ext
      intro x
      change P.coreflection (t.simpleIndex ht i) (P.coreflection (t.simpleIndex ht i) x) = x
      simp [RootPairing.coreflection_apply, map_sub, map_smul]
      module
    · have hne : (some i : Option (Fin t.rank)) ≠ some j := fun h => hij (Option.some.inj h)
      have hne_idx : t.simpleIndex ht i ≠ t.simpleIndex ht j := fun h => hij (by
        have := congrArg (t.simpleSupportEquiv ht).symm (Subtype.ext (by
          simpa [t.coe_simpleSupportEquiv ht] using h) :
          t.simpleSupportEquiv ht i = t.simpleSupportEquiv ht j)
        simpa using this)
      rw [affineWallRefl_some, affineWallRefl_some, P.affineCoreflection_zero,
        P.affineCoreflection_zero, affineCoxeterMatrix_of_ne t ht hne]
      have hprod : (P.coreflection (t.simpleIndex ht i)).toAffineEquiv *
          (P.coreflection (t.simpleIndex ht j)).toAffineEquiv =
          toAffHom (P.coreflection (t.simpleIndex ht i) * P.coreflection (t.simpleIndex ht j)) :=
        (map_mul toAffHom _ _).symm
      rw [hprod, orderOf_injective toAffHom htoAff_inj]
      have hA : affineCartanMatrix t ht (some i) (some j) *
          affineCartanMatrix t ht (some j) (some i) =
          P.pairingIn ℤ (t.simpleIndex ht i) (t.simpleIndex ht j) *
            P.pairingIn ℤ (t.simpleIndex ht j) (t.simpleIndex ht i) := by
        simp [affineCartanMatrix_apply, P]
      rw [hA]
      exact orderOf_coreflection_mul_of_coxeterWeight t ht
        (rb.isPos_of_mem_support (t.simpleIndex_mem_support i))
        (rb.isPos_of_mem_support (t.simpleIndex_mem_support j)) hne_idx

/-- The affine Weyl group of `t.rationalRootSystem ht` is infinite (it contains all integer
translations along the highest coroot). -/
theorem prInfinite_affWeylGrp : Infinite (t.rationalRootSystem ht).affineWeylGroup := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, DynkinType.rank_pos ht⟩⟩
  let P := t.rationalRootSystem ht
  let θ := (t.rationalBase ht).highestRoot
  refine Infinite.of_injective (fun n : ℤ =>
    ⟨AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (n • P.coroot θ),
      P.constVAdd_mem_affineWeylGroup
        (Submodule.smul_mem _ n (Submodule.subset_span ⟨θ, rfl⟩))⟩) ?_
  intro n m h
  have h0 := congrArg (fun f : P.affineWeylGroup => f.1 0) h
  simp only [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero] at h0
  have hsub : ((n - m : ℤ) : ℚ) • P.coroot θ = 0 := by
    rw [Int.cast_smul_eq_zsmul ℚ, sub_smul, sub_eq_zero]
    exact h0
  have hnm : (n - m : ℤ) = 0 := by
    exact_mod_cast (smul_eq_zero.mp hsub).resolve_right (P.ne_zero' θ)
  omega

end AffineCoxeter

/-! ### 2. Transpose Lattice Quotient Isomorphism via Finite `ZMod` Duality -/

section TransposeLatticeQuotient

private lemma addMonoidHom_zmod_equiv_zmod {d N : ℕ} (hd : d ∣ N) (hN : 0 < N) :
    Nonempty ((ZMod d →+ ZMod N) ≃+ ZMod d) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd
  have hm_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd hN hd) hd_pos
  let mulHom : ZMod d → {f : ℤ →+ ZMod N // f d = 0} := fun c =>
    ⟨{ toFun := fun k => ((c.val * (N / d) : ℕ) : ZMod N) * (k : ZMod N)
       map_zero' := by simp
       map_add' := fun x y => by push_cast; ring }, by
      have hprod : (c.val * (N / d)) * d = c.val * N := by
        calc (c.val * (N / d)) * d = c.val * (d * (N / d)) := by ring
          _ = c.val * N := by rw [hmul]
      change ((c.val * (N / d) : ℕ) : ZMod N) * ((d : ℤ) : ZMod N) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, hprod, Nat.cast_mul, ZMod.natCast_self, mul_zero]⟩
  let φ : ZMod d →+ (ZMod d →+ ZMod N) :=
    { toFun := fun c => ZMod.lift d (mulHom c)
      map_zero' := by
        ext x
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
        rw [ZMod.lift_coe]
        simp [mulHom]
      map_add' := fun a b => by
        ext x
        obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
        simp only [AddMonoidHom.add_apply, ZMod.lift_coe, mulHom, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk]
        have hab : ((a + b).val : ZMod d) = (a.val : ZMod d) + (b.val : ZMod d) := by simp
        have hdv : (d : ℤ) ∣ (((a + b).val : ℤ) - (a.val : ℤ) - (b.val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [hab]
          ring
        obtain ⟨q, hq⟩ := hdv
        let m : ℕ := N / d
        have heq : (((a + b).val : ℤ) * (m : ℤ)) =
            ((a.val : ℤ) * (m : ℤ) + (b.val : ℤ) * (m : ℤ)) + q * (N : ℤ) := by
          have hmulZ : (d : ℤ) * (m : ℤ) = (N : ℤ) := by exact_mod_cast hmul
          calc (((a + b).val : ℤ) * (m : ℤ))
              = ((a.val : ℤ) + (b.val : ℤ) + d * q) * (m : ℤ) := by rw [← hq]; ring
            _ = (a.val : ℤ) * (m : ℤ) + (b.val : ℤ) * (m : ℤ) +
                  q * ((d : ℤ) * (m : ℤ)) := by ring
            _ = _ := by rw [hmulZ]
        have hcast : (((a + b).val * m : ℕ) : ZMod N) =
            ((a.val * m : ℕ) : ZMod N) + ((b.val * m : ℕ) : ZMod N) := by
          have h := congrArg (Int.cast : ℤ → ZMod N) heq
          simpa [Nat.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_natCast] using h
        rw [hcast, add_mul] }
  have hval : ∀ c : ZMod d, φ c 1 = ((c.val * (N / d) : ℕ) : ZMod N) := fun c => by
    change ZMod.lift d (mulHom c) (1 : ZMod d) = _
    rw [← Int.cast_one, ZMod.lift_coe]
    simp [mulHom]
  have hbij : Function.Bijective φ := by
    constructor
    · intro a b hab
      have h1 := congrArg (fun f : ZMod d →+ ZMod N => f 1) hab
      rw [hval a, hval b] at h1
      have hdvd : (N : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) * (N / d : ℕ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [sub_mul, sub_eq_zero]
        exact_mod_cast h1
      have hN_eq : (N : ℤ) = (d : ℤ) * (N / d : ℕ) := by exact_mod_cast hmul.symm
      have hdvd' : (d : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ)) :=
        Int.dvd_of_mul_dvd_mul_right (Nat.cast_ne_zero.mpr hm_pos.ne') (hN_eq ▸ hdvd)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd'
      simpa [sub_eq_zero] using hdvd'
    · intro f
      have hzero : d • (f 1) = 0 := by
        rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]
      have hdvdN : N ∣ d * (f 1).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [nsmul_eq_mul] using hzero
      have hdvdN' : d * (N / d) ∣ d * (f 1).val := hmul.symm ▸ hdvdN
      have hdvd_val : (N / d) ∣ (f 1).val := Nat.dvd_of_mul_dvd_mul_left hd_pos hdvdN'
      obtain ⟨c, hc⟩ := hdvd_val
      have hc_lt : c < d := by
        have hlt : (f 1).val < d * (N / d) := hmul.symm ▸ (f 1).val_lt
        rw [hc] at hlt
        exact Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm (N / d) d])
      refine ⟨(c : ZMod d), ?_⟩
      ext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      have h1 : φ (c : ZMod d) 1 = f 1 := by
        rw [hval, ZMod.val_natCast_of_lt hc_lt, mul_comm, ← hc, ZMod.natCast_zmod_val]
      calc φ (c : ZMod d) (k : ZMod d) = φ (c : ZMod d) (k • (1 : ZMod d)) := by simp
        _ = k • φ (c : ZMod d) 1 := map_zsmul _ _ _
        _ = k • f 1 := by rw [h1]
        _ = f (k • (1 : ZMod d)) := (map_zsmul f k 1).symm
        _ = f (k : ZMod d) := by simp
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

private lemma addMonoidHom_zmod_equiv_self {A : Type*} [AddCommGroup A] [Finite A]
    {N : ℕ} (hN : 0 < N) (htor : ∀ x : A, N • x = 0) :
    Nonempty ((A →+ ZMod N) ≃+ A) := by
  obtain ⟨ι, hι, n, hnpos, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let _ : Fintype ι := hι
  let _ : DecidableEq ι := Classical.decEq ι
  have hdvd : ∀ i : ι, n i ∣ N := fun i => by
    let _ : NeZero (n i) := ⟨by have := hnpos i; omega⟩
    have h0 : N • (DirectSum.of (fun j => ZMod (n j)) i 1) = 0 := by
      have hA := htor (e.symm (DirectSum.of (fun j => ZMod (n j)) i 1))
      have := congrArg e hA
      simpa [map_nsmul] using this
    have h0' : DirectSum.of (fun j => ZMod (n j)) i (N • (1 : ZMod (n i))) = 0 := by
      rw [map_nsmul]
      exact h0
    have hi := congrArg (fun f : ⨁ j, ZMod (n j) => f i) h0'
    simp only [DirectSum.of_eq_same, DirectSum.zero_apply, nsmul_eq_mul, mul_one] at hi
    exact (ZMod.natCast_eq_zero_iff N (n i)).mp hi
  let eqi : ∀ i : ι, (ZMod (n i) →+ ZMod N) ≃+ ZMod (n i) := fun i =>
    Classical.choice (addMonoidHom_zmod_equiv_zmod (hdvd i) hN)
  let e1 : (A →+ ZMod N) ≃+ ((⨁ i, ZMod (n i)) →+ ZMod N) :=
    { toFun := fun f => f.comp e.symm.toAddMonoidHom
      invFun := fun g => g.comp e.toAddMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp
      map_add' := fun f g => by ext x; simp }
  let e2 : ((⨁ i, ZMod (n i)) →+ ZMod N) ≃+ (∀ i, ZMod (n i) →+ ZMod N) :=
    { toFun := fun g i => g.comp (DirectSum.of (fun j => ZMod (n j)) i)
      invFun := fun h => DirectSum.toAddMonoid h
      left_inv := fun g => by
        apply DirectSum.addHom_ext
        intro i x
        simp
      right_inv := fun h => by
        funext i
        ext x
        simp
      map_add' := fun g₁ g₂ => by
        funext i
        ext x
        simp }
  let e3 : (∀ i, ZMod (n i) →+ ZMod N) ≃+ (∀ i, ZMod (n i)) :=
    AddEquiv.piCongrRight eqi
  have hsum_eval : ∀ (s : Finset ι) (f : ∀ i, ZMod (n i)) (i : ι),
      (∑ j ∈ s, DirectSum.of (fun k => ZMod (n k)) j (f j)) i =
        if i ∈ s then f i else 0 := by
    intro s f i
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, DirectSum.add_apply, ih, DirectSum.of_apply]
      by_cases h : a = i
      · subst h; simp [ha]
      · simp [h, Ne.symm h]
  let e4 : (∀ i, ZMod (n i)) ≃+ (⨁ i, ZMod (n i)) :=
    { toFun := fun f => ∑ i : ι, DirectSum.of (fun j => ZMod (n j)) i (f i)
      invFun := fun x i => x i
      left_inv := fun f => by
        funext i
        simpa using hsum_eval Finset.univ f i
      right_inv := fun x => by
        ext i
        simpa using hsum_eval Finset.univ (fun j => x j) i
      map_add' := fun f g => by
        simp [Finset.sum_add_distrib] }
  exact ⟨(((e1.trans e2).trans e3).trans e4).trans e.symm⟩

/-- **Transpose lattice quotient isomorphism**: for any nonsingular square integer matrix `M`,
`(Fin r → ℤ) ⧸ range Mᵀ.mulVecLin ≃+ (Fin r → ℤ) ⧸ range M.mulVecLin`. -/
theorem quotient_range_transpose_mulVecLin_equiv {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ)
    (hdet : M.det ≠ 0) :
    Nonempty (((Fin r → ℤ) ⧸ LinearMap.range M.transpose.mulVecLin) ≃+
      ((Fin r → ℤ) ⧸ LinearMap.range M.mulVecLin)) := by
  let N := M.det.natAbs
  have hN : 0 < N := Int.natAbs_pos.mpr hdet
  let _ : NeZero N := ⟨hN.ne'⟩
  let L := LinearMap.range M.mulVecLin
  let Lt := LinearMap.range M.transpose.mulVecLin
  let A₁ := (Fin r → ℤ) ⧸ L.toAddSubgroup
  let mk₁ : (Fin r → ℤ) →+ A₁ := QuotientAddGroup.mk' L.toAddSubgroup
  have hsmul_one : ∀ (c : ℤ) (v : Fin r → ℤ),
      (c • (1 : Matrix (Fin r) (Fin r) ℤ)).mulVec v = c • v := fun c v => by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  have htor : ∀ x : A₁, N • x = 0 := by
    intro x
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    have hmul : M.mulVec (M.adjugate.mulVec v) = M.det • v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hsmul_one]
    rcases Int.natAbs_eq M.det with hpos | hneg
    · refine ⟨M.adjugate.mulVec v, ?_⟩
      change M.mulVec (M.adjugate.mulVec v) = (N : ℤ) • v
      rw [hmul, ← hpos]
    · refine ⟨-M.adjugate.mulVec v, ?_⟩
      change M.mulVec (-M.adjugate.mulVec v) = (N : ℤ) • v
      rw [Matrix.mulVec_neg, hmul, ← neg_smul, hneg, neg_neg]
  let _ : Finite A₁ := by
    have hsurj : Function.Surjective (fun f : Fin r → ZMod N =>
        ∑ i : Fin r, (f i).val • mk₁ (Pi.single i (1 : ℤ))) := by
      intro x
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
      refine ⟨fun i => (v i : ZMod N), ?_⟩
      have hv : v = ∑ i : Fin r, v i • Pi.single (M := fun _ => ℤ) i (1 : ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      have hdvd : (N : ℤ) ∣ (((v i : ZMod N).val : ℤ) - v i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      obtain ⟨q, hq⟩ := hdvd
      have heq : (((v i : ZMod N).val : ℤ)) = v i + q * N := by linarith
      rw [← natCast_zsmul, heq, add_zsmul, mul_zsmul, natCast_zsmul, htor, zsmul_zero, add_zero]
    exact Finite.of_surjective _ hsurj
  have hvanish : ∀ v : Fin r → ℤ, ∀ x ∈ L.toAddSubgroup,
      ((x ⬝ᵥ (M.transpose.adjugate.mulVec v) : ℤ) : ZMod N) = 0 := by
    rintro v _ ⟨z, rfl⟩
    have hdot : (M.mulVec z) ⬝ᵥ (M.transpose.adjugate.mulVec v) = M.det * (z ⬝ᵥ v) := by
      calc (M.mulVec z) ⬝ᵥ (M.transpose.adjugate.mulVec v)
          = z ⬝ᵥ (M.transpose.mulVec (M.transpose.adjugate.mulVec v)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              dotProduct_comm]
        _ = z ⬝ᵥ ((M.transpose * M.transpose.adjugate).mulVec v) := by
            rw [Matrix.mulVec_mulVec]
        _ = z ⬝ᵥ (M.det • v) := by
            rw [Matrix.mul_adjugate, Matrix.det_transpose, hsmul_one]
        _ = M.det * (z ⬝ᵥ v) := by
            rw [dotProduct_smul, smul_eq_mul]
    change (((M.mulVec z) ⬝ᵥ (M.transpose.adjugate.mulVec v) : ℤ) : ZMod N) = 0
    rw [hdot, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.natAbs_dvd.mpr dvd_rfl), zero_mul]
  let ψ : (Fin r → ℤ) →+ (A₁ →+ ZMod N) :=
    { toFun := fun v =>
        QuotientAddGroup.lift L.toAddSubgroup
          { toFun := fun x => ((x ⬝ᵥ (M.transpose.adjugate.mulVec v) : ℤ) : ZMod N)
            map_zero' := by simp
            map_add' := fun x y => by simp [add_dotProduct] }
          (fun x hx => hvanish v x hx)
      map_zero' := by
        apply AddMonoidHom.ext
        intro x
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
        simp
      map_add' := fun v₁ v₂ => by
        apply AddMonoidHom.ext
        intro x
        obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
        change (((u ⬝ᵥ M.transpose.adjugate.mulVec (v₁ + v₂) : ℤ) : ZMod N)) =
          (((u ⬝ᵥ M.transpose.adjugate.mulVec v₁ : ℤ) : ZMod N)) +
            (((u ⬝ᵥ M.transpose.adjugate.mulVec v₂ : ℤ) : ZMod N))
        simp [Matrix.mulVec_add, dotProduct_add] }
  have hker : ψ.ker = Lt.toAddSubgroup := by
    ext v
    simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, Lt, LinearMap.mem_range]
    constructor
    · intro hv
      have hcoord : ∀ i : Fin r, M.det ∣ (M.transpose.adjugate.mulVec v) i := by
        intro i
        have hi := congrArg (fun f : A₁ →+ ZMod N => f (mk₁ (Pi.single i (1 : ℤ)))) hv
        change (((Pi.single i (1 : ℤ) ⬝ᵥ M.transpose.adjugate.mulVec v : ℤ) : ZMod N)) = 0 at hi
        simp only [single_dotProduct, one_mul] at hi
        exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi)
      choose w hw using hcoord
      refine ⟨w, ?_⟩
      change M.transpose.mulVec w = v
      have h1 : M.det • (M.transpose.mulVec w) = M.det • v := by
        calc M.det • (M.transpose.mulVec w)
            = M.transpose.mulVec (M.det • w) := (Matrix.mulVec_smul M.transpose M.det w).symm
          _ = M.transpose.mulVec (M.transpose.adjugate.mulVec v) := by
              congr 1; ext i; exact (hw i).symm
          _ = (M.transpose * M.transpose.adjugate).mulVec v := Matrix.mulVec_mulVec _ _ _
          _ = (M.transpose.det • (1 : Matrix (Fin r) (Fin r) ℤ)).mulVec v := by
              rw [Matrix.mul_adjugate]
          _ = M.det • v := by
              rw [Matrix.det_transpose, hsmul_one]
      ext i
      exact mul_left_cancel₀ hdet (congrFun h1 i)
    · rintro ⟨w, rfl⟩
      apply AddMonoidHom.ext
      intro x
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
      change ((u ⬝ᵥ (M.transpose.adjugate.mulVec (M.transpose.mulVec w)) : ℤ) : ZMod N) = 0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, hsmul_one,
        dotProduct_smul, smul_eq_mul, Int.cast_mul,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natAbs_dvd.mpr dvd_rfl), zero_mul]
  have hsurj : Function.Surjective ψ := by
    intro f
    let y : Fin r → ℤ := fun i => (f (mk₁ (Pi.single i (1 : ℤ)))).val
    have hdiv : ∀ j : Fin r, M.det ∣ (M.transpose.mulVec y) j := by
      intro j
      have hf0 : f (mk₁ (M.mulVec (Pi.single j (1 : ℤ)))) = 0 := by
        have hmem : M.mulVec (Pi.single j (1 : ℤ)) ∈ L.toAddSubgroup := ⟨Pi.single j 1, rfl⟩
        have hmk : mk₁ (M.mulVec (Pi.single j (1 : ℤ))) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hmem
        rw [hmk, map_zero]
      have hdecomp : M.mulVec (Pi.single j (1 : ℤ)) =
          ∑ i : Fin r, M i j • Pi.single (M := fun _ => ℤ) i (1 : ℤ) := by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum, map_sum] at hf0
      have hsum : ((M.transpose.mulVec y) j : ZMod N) = 0 := by
        rw [← hf0]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
          y]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, map_zsmul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Int.natAbs_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsum)
    choose v hv using hdiv
    have hy : y = M.transpose.adjugate.mulVec v := by
      have h1 : M.det • y = M.det • (M.transpose.adjugate.mulVec v) := by
        calc M.det • y = (M.transpose.adjugate * M.transpose).mulVec y := by
              rw [Matrix.adjugate_mul, Matrix.det_transpose, hsmul_one]
          _ = M.transpose.adjugate.mulVec (M.transpose.mulVec y) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = M.transpose.adjugate.mulVec (M.det • v) := by
              congr 1; ext j; exact hv j
          _ = M.det • (M.transpose.adjugate.mulVec v) :=
              Matrix.mulVec_smul _ _ _
      ext i
      exact mul_left_cancel₀ hdet (congrFun h1 i)
    refine ⟨v, ?_⟩
    apply AddMonoidHom.ext
    intro x
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
    have hu : u = ∑ i : Fin r, u i • Pi.single (M := fun _ => ℤ) i (1 : ℤ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu]
    conv_rhs => rw [hu]
    simp only [map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    change (((Pi.single i (1 : ℤ) ⬝ᵥ M.transpose.adjugate.mulVec v : ℤ) : ZMod N)) =
      f (mk₁ (Pi.single i (1 : ℤ)))
    simp only [single_dotProduct, one_mul, ← hy, y, Int.cast_natCast, ZMod.natCast_zmod_val]
  have e_quot : ((Fin r → ℤ) ⧸ Lt.toAddSubgroup) ≃+ (A₁ →+ ZMod N) :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)
  obtain ⟨e_dual⟩ := addMonoidHom_zmod_equiv_self hN htor
  exact ⟨e_quot.trans e_dual⟩

end TransposeLatticeQuotient

end AlgebraicGeometry.Parahoric
