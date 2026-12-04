module

public import PaperLib.Geometry.GeneralizedPolygon.RankTwoSplit
public import TauCeti.Algebra.Lie.D4.Tripled.Triality.Basic
public import TauCeti.Algebra.Lie.D4.Tripled.Weyl
public import TauCeti.Algebra.Lie.D4.Tripled.Generated.Positive.BorelCandidate

import TauCeti.Algebra.Lie.D4.Tripled.RankOne
import TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.Braid
import TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.RankOne.Basic

/-!
# D₄ Triality Weyl Generators and Root Maps

Defines the triality-invariant Weyl generators `d4TrialityWeylLong` (`w₀ * w₂ * w₃`) and
`d4TrialityWeylShort` (`w₁`) and the six positive root families `d4TripleRoot₀`, `d4RootX₂`,
`d4TripleRoot₃`, `d4TripleRoot₄`, `d4RootX₅`, `d4RootX₆` inside `TauCeti.D4Tripled.points A` over
any commutative ring `A` (and field `F` for Bruhat identities).

## Main declarations

- `Configuration.d4TrialityWeylLong`, `Configuration.d4TrialityWeylLong_def`,
  `Configuration.d4TrialityWeylShort`, `Configuration.d4TrialityWeylShort_def`,
  `Configuration.d4TrialityWeylLong_mul_short_pow_six`,
  `Configuration.d4TrialityWeylLong_sq_eq`, `Configuration.d4TrialityWeylShort_sq_eq`,
  `Configuration.d4TrialityWeylLong_mem_normalizer_weightTorusPoints`,
  `Configuration.d4TrialityWeylShort_mem_normalizer_weightTorusPoints`,
  `Configuration.map_d4TrialityWeylLong`, `Configuration.map_d4TrialityWeylShort`,
  `Configuration.trialityPoints_d4TrialityWeylLong`,
  `Configuration.trialityPoints_d4TrialityWeylShort`,
  `Configuration.d4TrialityWeylLong_mem_monomialGroup`,
  `Configuration.d4TrialityWeylShort_mem_monomialGroup`,
  `Configuration.orderOf_monomialPerm_d4TrialityWeyl`:
  the two triality-invariant Weyl generators, their order-`6` dihedral relation, monomial
  permutations, squares, and torus normalization.
- `Configuration.d4TripleRoot₀`, `Configuration.d4TripleRoot₀_def`,
  `Configuration.d4TripleRoot₀_zero`, `Configuration.d4TripleRoot₀_add`,
  `Configuration.d4TripleRoot₀_neg`, `Configuration.d4TripleRoot₀_injective`,
  `Configuration.d4TripleRoot₀_mem_upperUnitriangularGroup`,
  `Configuration.map_d4TripleRoot₀`, `Configuration.trialityPoints_d4TripleRoot₀`,
  `Configuration.weightTorusPoints_conj_d4TripleRoot₀`,
  `Configuration.d4RootX₂`, `Configuration.d4RootX₂_def`, `Configuration.d4RootX₂_zero`,
  `Configuration.d4RootX₂_add`, `Configuration.d4RootX₂_neg`, `Configuration.d4RootX₂_injective`,
  `Configuration.d4RootX₂_mem_upperUnitriangularGroup`, `Configuration.map_d4RootX₂`,
  `Configuration.trialityPoints_d4RootX₂`, `Configuration.weightTorusPoints_conj_d4RootX₂`,
  `Configuration.d4TripleRoot₃`, `Configuration.d4TripleRoot₃_def`,
  `Configuration.d4TripleRoot₃_zero`, `Configuration.d4TripleRoot₃_add`,
  `Configuration.d4TripleRoot₃_neg`,
  `Configuration.d4TripleRoot₄`, `Configuration.d4TripleRoot₄_def`,
  `Configuration.d4TripleRoot₄_zero`, `Configuration.d4TripleRoot₄_add`,
  `Configuration.d4TripleRoot₄_neg`,
  `Configuration.d4RootX₅`, `Configuration.d4RootX₅_def`, `Configuration.d4RootX₅_zero`,
  `Configuration.d4RootX₅_add`, `Configuration.d4RootX₅_neg`,
  `Configuration.d4RootX₆`, `Configuration.d4RootX₆_def`, `Configuration.d4RootX₆_zero`,
  `Configuration.d4RootX₆_add`, `Configuration.d4RootX₆_neg`:
  the six positive root families of the `D₄` triality folding and their algebraic laws.
- `Configuration.commute_d4TrialityWeylLong_sq_d4TripleRoot₀`,
  `Configuration.commute_d4TrialityWeylShort_sq_d4RootX₂`,
  `Configuration.d4TrialityWeylLong_bruhat`, `Configuration.d4TrialityWeylShort_bruhat`:
  commutation with Weyl squares and rank-one Bruhat identities over any field.
-/

public section

namespace Configuration

open TauCeti TauCeti.D4Tripled TauCeti.MinusculeWeightTable
open TauCeti.DynkinType (d4TripledWeight d4TripledReflection)
open Matrix Matrix.GeneralLinearGroup

section ColumnMatrices

private abbrev D4Col := Fin 24 → Option (Fin 24 × ℤ)

private def rootCol (f : D4Col) : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun a b ↦ match f b with
    | some (a', c) => if a = a' then c else 0
    | none => 0

private def raisingCol (i : Fin 4) : D4Col := fun b ↦
  if d4TripledWeight b i = -1 then some (d4TripledReflection i b, 1) else none

private def loweringCol (i : Fin 4) : D4Col := fun b ↦
  if d4TripledWeight b i = 1 then some (d4TripledReflection i b, 1) else none

private def composeCol (f g : D4Col) : D4Col := fun b ↦
  (g b).bind fun (m, c₁) ↦ (f m).map fun (a, c₂) ↦ (a, c₂ * c₁)

private def eqCol (f g : D4Col) : Bool :=
  (List.finRange 24).all fun b ↦ f b == g b

private def commutesCol (f g : D4Col) : Bool :=
  eqCol (composeCol f g) (composeCol g f)

private lemma eqCol_true {f g : D4Col} (h : eqCol f g = true) : f = g := by
  funext b
  have hb : (f b == g b) = true := (List.all_eq_true.mp h) b (List.mem_finRange b)
  exact beq_iff_eq.mp hb

private lemma coe_intCastRingHom (A : Type*) [NonAssocRing A] :
    ⇑(Int.castRingHom A) = (Int.cast : ℤ → A) := rfl

private lemma map_rootCol_mul (A : Type*) [CommRing A] {M N : Matrix (Fin 24) (Fin 24) ℤ} :
    (M * N).map (Int.cast : ℤ → A) = M.map (Int.cast : ℤ → A) * N.map (Int.cast : ℤ → A) := by
  rw [← coe_intCastRingHom A, ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply,
    RingHom.mapMatrix_apply]

private lemma rootCol_raisingCol (i : Fin 4) : rootCol (raisingCol i) = raisingMatrix i := by
  ext a b
  rw [D4Tripled.raisingMatrix_apply]
  simp only [rootCol, raisingCol, Matrix.of_apply]
  by_cases hw : d4TripledWeight b i = -1
  · by_cases ha : a = d4TripledReflection i b <;> simp [hw, ha]
  · simp [hw]

private lemma rootCol_loweringCol (i : Fin 4) :
    rootCol (loweringCol i) = loweringMatrix i := by
  ext a b
  rw [D4Tripled.loweringMatrix_apply]
  simp only [rootCol, loweringCol, Matrix.of_apply]
  by_cases hw : d4TripledWeight b i = 1
  · by_cases ha : a = d4TripledReflection i b <;> simp [hw, ha]
  · simp [hw]

private lemma rootCol_mul (f g : D4Col) : rootCol f * rootCol g = rootCol (composeCol f g) := by
  ext a b
  simp only [Matrix.mul_apply, rootCol, composeCol, Matrix.of_apply]
  cases hgb : g b with
  | none => simp
  | some p =>
    rcases p with ⟨m₀, c₁⟩
    dsimp only
    rw [Finset.sum_eq_single m₀]
    · simp only [↓reduceIte]
      cases hfm : f m₀ with
      | none => simp [hfm]
      | some q =>
        rcases q with ⟨a', c₂⟩
        dsimp only
        by_cases h : a = a' <;> simp [hfm, h, mul_comm]
    · intro m _ hm
      simp [hm]
    · intro hm
      exact absurd (Finset.mem_univ m₀) hm

private lemma rootCol_comm {f g : D4Col} (h : commutesCol f g = true) :
    rootCol f * rootCol g = rootCol g * rootCol f := by
  rw [rootCol_mul, rootCol_mul, eqCol_true h]

private lemma simpleWeylMatrix_entry (j : Fin 4) (a b : Fin 24) :
    weightTable.simpleWeylMatrix j ℤ a b =
      if a = d4TripledReflection j b then
        (if d4TripledWeight b j = 1 then -1 else 1)
      else 0 := by
  have hv := congrFun (weightTable.simpleWeylMatrix_mulVec_single j ℤ b) a
  simp only [Matrix.mulVec_single, op_smul_eq_smul, smul_eq_mul, one_mul, Matrix.col_apply,
    Pi.smul_apply, Pi.single_apply, weightTable_weight, weightTable_reflection] at hv
  rw [hv]
  split_ifs <;> simp

private lemma coe_simpleWeylPoint_eq_simpleWeylMatrix (j : Fin 4) (A : Type*) [CommRing A] :
    ((simpleWeylPoint j A : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      weightTable.simpleWeylMatrix j A := by
  have hcoe := congrArg
    (fun g : points A ↦ ((g : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A))
    (simpleWeylPoint_def j A)
  simp only [Subgroup.coe_mul, Units.val_mul] at hcoe
  rw [hcoe, coe_rootSubgroupPoints_inl, coe_rootSubgroupPoints_inr,
    weightTable.simpleWeylMatrix_def, raisingMatrix_def, loweringMatrix_def]
  simp [sub_eq_add_neg]

end ColumnMatrices

section WeylGenerators

/-- Long-root triality-invariant Weyl generator `w₀ * w₂ * w₃` inside `TauCeti.D4Tripled.points A`.
-/
noncomputable def d4TrialityWeylLong (A : Type*) [CommRing A] : points A :=
  simpleWeylPoint 0 A * simpleWeylPoint 2 A * simpleWeylPoint 3 A

/-- Definitional unfolding of `Configuration.d4TrialityWeylLong`. -/
lemma d4TrialityWeylLong_def (A : Type*) [CommRing A] :
    d4TrialityWeylLong A =
      simpleWeylPoint 0 A * simpleWeylPoint 2 A * simpleWeylPoint 3 A := (rfl)

/-- Short-root triality-invariant Weyl generator `w₁` inside `TauCeti.D4Tripled.points A`. -/
noncomputable def d4TrialityWeylShort (A : Type*) [CommRing A] : points A :=
  simpleWeylPoint 1 A

/-- Definitional unfolding of `Configuration.d4TrialityWeylShort`. -/
lemma d4TrialityWeylShort_def (A : Type*) [CommRing A] :
    d4TrialityWeylShort A = simpleWeylPoint 1 A := (rfl)

private def weylCol (j : Fin 4) : D4Col := fun b ↦
  some (d4TripledReflection j b, if d4TripledWeight b j = 1 then -1 else 1)

private def idCol : D4Col := fun b ↦ some (b, 1)

private lemma rootCol_weylCol (j : Fin 4) :
    rootCol (weylCol j) = weightTable.simpleWeylMatrix j ℤ := by
  ext a b
  rw [simpleWeylMatrix_entry]
  simp [rootCol, weylCol]

private lemma rootCol_idCol : rootCol idCol = 1 := by
  ext a b
  by_cases h : a = b <;> simp [rootCol, idCol, h, Matrix.one_apply]

private def n₁₂WordCol : D4Col :=
  composeCol (composeCol (weylCol 0) (composeCol (weylCol 2) (weylCol 3))) (weylCol 1)

private def pow6Col (f : D4Col) : D4Col :=
  let f2 := composeCol f f
  let f3 := composeCol f2 f
  composeCol f3 f3

private lemma eqCol_pow6_id : eqCol (pow6Col n₁₂WordCol) idCol = true := by
  decide +kernel

private def simpleWeylPerm : Equiv.Perm (Fin 24) :=
  d4TripledReflection 0 * d4TripledReflection 2 * d4TripledReflection 3 * d4TripledReflection 1

private lemma orderOf_simpleWeylPerm : orderOf simpleWeylPerm = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  constructor
  · ext x
    revert x
    decide +kernel
  · intro m hm6 hm0 hm1
    have hnot : ∀ k : ℕ, 0 < k → k < 6 →
        ((List.finRange 24).all fun x ↦ (simpleWeylPerm ^ k) x == x) = false := by
      intro k hk0 hk6
      interval_cases k <;> decide +kernel
    have hall : ((List.finRange 24).all fun x ↦ (simpleWeylPerm ^ m) x == x) = true := by
      rw [List.all_eq_true]
      intro x _
      simp [hm1]
    exact Bool.false_ne_true ((hnot m hm0 hm6).symm.trans hall)

/-- The product `d4TrialityWeylLong A * d4TrialityWeylShort A` has order dividing `6` in
`TauCeti.D4Tripled.points A`. -/
theorem d4TrialityWeylLong_mul_short_pow_six (A : Type*) [CommRing A] :
    (d4TrialityWeylLong A * d4TrialityWeylShort A) ^ 6 = 1 := by
  have h1 : rootCol (pow6Col n₁₂WordCol) = 1 := by
    rw [eqCol_true eqCol_pow6_id, rootCol_idCol]
  have h2 : rootCol (pow6Col n₁₂WordCol) =
      (weightTable.simpleWeylMatrix 0 ℤ * weightTable.simpleWeylMatrix 2 ℤ *
        weightTable.simpleWeylMatrix 3 ℤ * weightTable.simpleWeylMatrix 1 ℤ) ^ 6 := by
    simp only [pow6Col, n₁₂WordCol, ← rootCol_mul, rootCol_weylCol,
      pow_succ, pow_zero, one_mul, mul_assoc]
  have hℤ : (weightTable.simpleWeylMatrix 0 ℤ * weightTable.simpleWeylMatrix 2 ℤ *
      weightTable.simpleWeylMatrix 3 ℤ * weightTable.simpleWeylMatrix 1 ℤ) ^ 6 = 1 :=
    h2.symm.trans h1
  have hA := congrArg (RingHom.mapMatrix (Int.castRingHom A)) hℤ
  have hm : (1 : Matrix (Fin 24) (Fin 24) ℤ).map (Int.castRingHom A) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hcoe (k : Fin 4) : ((simpleWeylPoint k A : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      (weightTable.simpleWeylMatrix k ℤ).map (Int.castRingHom A) := by
    rw [coe_simpleWeylPoint_eq_simpleWeylMatrix,
      ← weightTable.map_simpleWeylMatrix (Int.castRingHom A)]
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, d4TrialityWeylLong_def, d4TrialityWeylShort_def]
  simp only [Subgroup.coe_mul, Subgroup.coe_one, Units.val_mul, Units.val_one, hcoe]
  simpa only [map_pow, map_mul, RingHom.mapMatrix_apply, hm] using hA

private noncomputable def dWeyl (j : Fin 4) (A : Type*) [CommRing A] : Fin 24 → Aˣ :=
  fun a ↦ if d4TripledWeight a j = -1 then (-1 : Aˣ) else 1

private lemma simpleWeylPoint_eq_diagGL_mul_perm (j : Fin 4) (A : Type*) [CommRing A] :
    (simpleWeylPoint j A : GL (Fin 24) A) =
      diagGL (dWeyl j A) * permutationGL (k := A) (d4TripledReflection j) := by
  apply Units.ext
  ext a b
  rw [coe_simpleWeylPoint_eq_simpleWeylMatrix,
    ← weightTable.map_simpleWeylMatrix (Int.castRingHom A)]
  simp only [Matrix.map_apply, simpleWeylMatrix_entry, Units.val_mul, diagGL_coe,
    permutationGL_coe, Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hab : a = d4TripledReflection j b
  · have hw : d4TripledWeight a j = -d4TripledWeight b j := by
      rw [hab, ← weightTable_weight, ← weightTable_reflection]
      exact weightTable.weight_reflection_self j b
    rw [dWeyl, hw]
    simp only [hab, ↓reduceIte]
    by_cases h1 : d4TripledWeight b j = 1
    · simp [h1]
    · have hneg : -d4TripledWeight b j ≠ -1 := by omega
      simp [h1, hneg]
  · simp [Equiv.symm_apply_eq, hab]

private lemma reindexGL_diagGL (e : Fin 24 ≃ Fin 24) (A : Type*) [Semiring A] (d : Fin 24 → Aˣ) :
    e.reindexGL A (diagGL d) = diagGL (d ∘ e.symm) := by
  apply Units.ext
  ext i j
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, diagGL_apply, diagGL_apply]
  simp [e.symm.injective.eq_iff]

private lemma reindexGL_permutationGL (e : Fin 24 ≃ Fin 24) (A : Type*) [Semiring A]
    (π : Equiv.Perm (Fin 24)) :
    e.reindexGL A (permutationGL (k := A) π) = permutationGL (k := A) (e * π * e.symm) := by
  apply Units.ext
  ext i j
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, permutationGL_coe, permutationGL_coe,
    Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  change (if π⁻¹ (e.symm i) = e.symm j then (1 : A) else 0) =
    if (e * π * e.symm)⁻¹ i = j then 1 else 0
  have heq : π⁻¹ (e.symm i) = e.symm j ↔ (e * π * e.symm)⁻¹ i = j := by
    have hmul : (e * π * e.symm)⁻¹ i = e (π⁻¹ (e.symm i)) := by
      simp only [_root_.mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [hmul]
    exact Equiv.eq_symm_apply e
  rw [if_congr heq rfl rfl]

private lemma reindexGL_simpleWeylPoint_mem (j : Fin 4) (A : Type*) [CommRing A] :
    Generated.Positive.weightOrderEquiv.reindexGL A (simpleWeylPoint j A : GL (Fin 24) A) ∈
      monomialGroup (Fin 24) A := by
  rw [simpleWeylPoint_eq_diagGL_mul_perm, map_mul, reindexGL_diagGL, reindexGL_permutationGL]
  exact mem_monomialGroup_iff.mpr ⟨_, _, rfl⟩

/-- Reindexing `d4TrialityWeylLong A` by `weightOrderEquiv` lies in `monomialGroup (Fin 24) A`. -/
theorem d4TrialityWeylLong_mem_monomialGroup (A : Type*) [CommRing A] :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4TrialityWeylLong A : GL (Fin 24) A) ∈
      monomialGroup (Fin 24) A := by
  rw [d4TrialityWeylLong_def, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact (monomialGroup (Fin 24) A).mul_mem
    ((monomialGroup (Fin 24) A).mul_mem (reindexGL_simpleWeylPoint_mem 0 A)
      (reindexGL_simpleWeylPoint_mem 2 A))
    (reindexGL_simpleWeylPoint_mem 3 A)

/-- Reindexing `d4TrialityWeylShort A` by `weightOrderEquiv` lies in `monomialGroup (Fin 24) A`. -/
theorem d4TrialityWeylShort_mem_monomialGroup (A : Type*) [CommRing A] :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4TrialityWeylShort A : GL (Fin 24) A) ∈
      monomialGroup (Fin 24) A :=
  reindexGL_simpleWeylPoint_mem 1 A

private lemma monomialPerm_reindexGL_simpleWeylPoint (j : Fin 4) (A : Type*) [CommRing A]
    [Nontrivial A] :
    monomialPerm
        ⟨Generated.Positive.weightOrderEquiv.reindexGL A (simpleWeylPoint j A : GL (Fin 24) A),
          reindexGL_simpleWeylPoint_mem j A⟩ =
      Generated.Positive.weightOrderEquiv * d4TripledReflection j *
        Generated.Positive.weightOrderEquiv.symm := by
  have hfac : Generated.Positive.weightOrderEquiv.reindexGL A
        (simpleWeylPoint j A : GL (Fin 24) A) =
      diagGL (dWeyl j A ∘ Generated.Positive.weightOrderEquiv.symm) *
        permutationGL (k := A)
          (Generated.Positive.weightOrderEquiv * d4TripledReflection j *
            Generated.Positive.weightOrderEquiv.symm) := by
    rw [simpleWeylPoint_eq_diagGL_mul_perm, map_mul, reindexGL_diagGL, reindexGL_permutationGL]
  have hsub : (⟨Generated.Positive.weightOrderEquiv.reindexGL A
        (simpleWeylPoint j A : GL (Fin 24) A), reindexGL_simpleWeylPoint_mem j A⟩ :
      monomialGroup (Fin 24) A) =
      ⟨diagGL (dWeyl j A ∘ Generated.Positive.weightOrderEquiv.symm) *
        permutationGL (k := A)
          (Generated.Positive.weightOrderEquiv * d4TripledReflection j *
            Generated.Positive.weightOrderEquiv.symm),
        mem_monomialGroup_iff.mpr ⟨_, _, rfl⟩⟩ :=
    Subtype.ext hfac
  rw [hsub, monomialPerm_diagGL_mul_permutationGL]

/-- The product of the `monomialPerm` images of `d4TrialityWeylLong A` and `d4TrialityWeylShort A`
(after reindexing by `weightOrderEquiv`) has exact order `6` over any nontrivial commutative ring.
-/
theorem orderOf_monomialPerm_d4TrialityWeyl {A : Type*} [CommRing A] [Nontrivial A] :
    orderOf
        (monomialPerm ⟨Generated.Positive.weightOrderEquiv.reindexGL A
            (d4TrialityWeylLong A : GL (Fin 24) A),
            d4TrialityWeylLong_mem_monomialGroup A⟩ *
          monomialPerm ⟨Generated.Positive.weightOrderEquiv.reindexGL A
            (d4TrialityWeylShort A : GL (Fin 24) A),
            d4TrialityWeylShort_mem_monomialGroup A⟩) = 6 := by
  set e := Generated.Positive.weightOrderEquiv
  have hn1 : monomialPerm ⟨e.reindexGL A (d4TrialityWeylLong A : GL (Fin 24) A),
        d4TrialityWeylLong_mem_monomialGroup A⟩ =
      e * (d4TripledReflection 0 * d4TripledReflection 2 * d4TripledReflection 3) * e.symm := by
    have hmul : (⟨e.reindexGL A (d4TrialityWeylLong A : GL (Fin 24) A),
          d4TrialityWeylLong_mem_monomialGroup A⟩ : monomialGroup (Fin 24) A) =
        ⟨e.reindexGL A (simpleWeylPoint 0 A : GL (Fin 24) A), reindexGL_simpleWeylPoint_mem 0 A⟩ *
        ⟨e.reindexGL A (simpleWeylPoint 2 A : GL (Fin 24) A), reindexGL_simpleWeylPoint_mem 2 A⟩ *
        ⟨e.reindexGL A (simpleWeylPoint 3 A : GL (Fin 24) A),
          reindexGL_simpleWeylPoint_mem 3 A⟩ := by
      apply Subtype.ext
      simp [d4TrialityWeylLong_def, map_mul]
    rw [hmul, map_mul, map_mul, monomialPerm_reindexGL_simpleWeylPoint,
      monomialPerm_reindexGL_simpleWeylPoint, monomialPerm_reindexGL_simpleWeylPoint]
    dsimp only [e]
    ext i
    simp [Equiv.Perm.mul_apply]
  have hn2 : monomialPerm ⟨e.reindexGL A (d4TrialityWeylShort A : GL (Fin 24) A),
        d4TrialityWeylShort_mem_monomialGroup A⟩ =
      e * d4TripledReflection 1 * e.symm :=
    monomialPerm_reindexGL_simpleWeylPoint 1 A
  have hconj : monomialPerm ⟨e.reindexGL A (d4TrialityWeylLong A : GL (Fin 24) A),
        d4TrialityWeylLong_mem_monomialGroup A⟩ *
      monomialPerm ⟨e.reindexGL A (d4TrialityWeylShort A : GL (Fin 24) A),
        d4TrialityWeylShort_mem_monomialGroup A⟩ =
      MulAut.conj e simpleWeylPerm := by
    rw [hn1, hn2, MulAut.conj_apply]
    dsimp only [e]
    ext i
    simp [simpleWeylPerm, Equiv.Perm.mul_apply]
  rw [hconj, MulEquiv.orderOf_eq, orderOf_simpleWeylPerm]

/-- `d4TrialityWeylLong A` normalizes `(weightTorusPoints A).range`. -/
theorem d4TrialityWeylLong_mem_normalizer_weightTorusPoints (A : Type*) [CommRing A] :
    d4TrialityWeylLong A ∈ Subgroup.normalizer (weightTorusPoints A).range := by
  rw [d4TrialityWeylLong_def]
  exact (Subgroup.normalizer _).mul_mem
    ((Subgroup.normalizer _).mul_mem (simpleWeylPoint_mem_normalizer_weightTorusPoints 0 A)
      (simpleWeylPoint_mem_normalizer_weightTorusPoints 2 A))
    (simpleWeylPoint_mem_normalizer_weightTorusPoints 3 A)

/-- `d4TrialityWeylShort A` normalizes `(weightTorusPoints A).range`. -/
theorem d4TrialityWeylShort_mem_normalizer_weightTorusPoints (A : Type*) [CommRing A] :
    d4TrialityWeylShort A ∈ Subgroup.normalizer (weightTorusPoints A).range :=
  simpleWeylPoint_mem_normalizer_weightTorusPoints 1 A

/-- Base-change functoriality of `d4TrialityWeylLong` along any ring homomorphism. -/
theorem map_d4TrialityWeylLong {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (pointsPresentation A).map (pointsPresentation B) f (d4TrialityWeylLong A) =
      d4TrialityWeylLong B := by
  rw [d4TrialityWeylLong_def, d4TrialityWeylLong_def, map_mul, map_mul,
    map_simpleWeylPoint, map_simpleWeylPoint, map_simpleWeylPoint]

/-- Base-change functoriality of `d4TrialityWeylShort` along any ring homomorphism. -/
theorem map_d4TrialityWeylShort {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    (pointsPresentation A).map (pointsPresentation B) f (d4TrialityWeylShort A) =
      d4TrialityWeylShort B :=
  map_simpleWeylPoint f 1

private lemma rootSubgroup_comm_of_commutesCol {i j : Fin 4 ⊕ Fin 4} {f g : D4Col}
    (hf : rootCol f = (match i with | .inl k => raisingMatrix k | .inr k => loweringMatrix k))
    (hg : rootCol g = (match j with | .inl k => raisingMatrix k | .inr k => loweringMatrix k))
    (hcomm : commutesCol f g = true) (A : Type*) [CommRing A] (a b : A) :
    Commute (rootSubgroupPoints i A (Multiplicative.ofAdd a))
      (rootSubgroupPoints j A (Multiplicative.ofAdd b)) := by
  apply Subtype.ext
  apply Units.ext
  have hcol : rootCol f * rootCol g = rootCol g * rootCol f := rootCol_comm hcomm
  have hcolA : (rootCol f).map (Int.cast : ℤ → A) * (rootCol g).map (Int.cast : ℤ → A) =
      (rootCol g).map (Int.cast : ℤ → A) * (rootCol f).map (Int.cast : ℤ → A) := by
    rw [← map_rootCol_mul, hcol, map_rootCol_mul]
  have hmi : ((rootSubgroupPoints i A (Multiplicative.ofAdd a) : GL (Fin 24) A) :
      Matrix (Fin 24) (Fin 24) A) = 1 + a • (rootCol f).map (Int.cast : ℤ → A) := by
    cases i with
    | inl k => simp only [coe_rootSubgroupPoints_inl, toAdd_ofAdd, hf]
    | inr k => simp only [coe_rootSubgroupPoints_inr, toAdd_ofAdd, hf]
  have hmj : ((rootSubgroupPoints j A (Multiplicative.ofAdd b) : GL (Fin 24) A) :
      Matrix (Fin 24) (Fin 24) A) = 1 + b • (rootCol g).map (Int.cast : ℤ → A) := by
    cases j with
    | inl k => simp only [coe_rootSubgroupPoints_inl, toAdd_ofAdd, hg]
    | inr k => simp only [coe_rootSubgroupPoints_inr, toAdd_ofAdd, hg]
  change ((rootSubgroupPoints i A (Multiplicative.ofAdd a) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) *
      ((rootSubgroupPoints j A (Multiplicative.ofAdd b) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) =
    ((rootSubgroupPoints j A (Multiplicative.ofAdd b) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) *
      ((rootSubgroupPoints i A (Multiplicative.ofAdd a) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A)
  rw [hmi, hmj]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_smul, hcolA]
  rw [mul_comm a b]
  abel

private lemma commute_rankOnePoints_of_commutes {i j : Fin 4}
    (h1 : commutesCol (raisingCol i) (raisingCol j) = true)
    (h2 : commutesCol (raisingCol i) (loweringCol j) = true)
    (h3 : commutesCol (loweringCol i) (raisingCol j) = true)
    (h4 : commutesCol (loweringCol i) (loweringCol j) = true)
    (A : Type*) [Field A] (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) A) :
    Commute (rankOnePoints A i g₁) (rankOnePoints A j g₂) := by
  have hgen (a b : Multiplicative A) :
      Commute (rootSubgroupPoints (.inl i) A a) (rootSubgroupPoints (.inl j) A b) ∧
      Commute (rootSubgroupPoints (.inl i) A a) (rootSubgroupPoints (.inr j) A b) ∧
      Commute (rootSubgroupPoints (.inr i) A a) (rootSubgroupPoints (.inl j) A b) ∧
      Commute (rootSubgroupPoints (.inr i) A a) (rootSubgroupPoints (.inr j) A b) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [ofAdd_toAdd] using rootSubgroup_comm_of_commutesCol (i := .inl i) (j := .inl j)
        (rootCol_raisingCol i) (rootCol_raisingCol j) h1 A a.toAdd b.toAdd
    · simpa [ofAdd_toAdd] using rootSubgroup_comm_of_commutesCol (i := .inl i) (j := .inr j)
        (rootCol_raisingCol i) (rootCol_loweringCol j) h2 A a.toAdd b.toAdd
    · simpa [ofAdd_toAdd] using rootSubgroup_comm_of_commutesCol (i := .inr i) (j := .inl j)
        (rootCol_loweringCol i) (rootCol_raisingCol j) h3 A a.toAdd b.toAdd
    · simpa [ofAdd_toAdd] using rootSubgroup_comm_of_commutesCol (i := .inr i) (j := .inr j)
        (rootCol_loweringCol i) (rootCol_loweringCol j) h4 A a.toAdd b.toAdd
  have hmid (y : points A)
      (h01 : ∀ a, Commute (rootSubgroupPoints (.inl i) A a) y)
      (h10 : ∀ a, Commute (rootSubgroupPoints (.inr i) A a) y) :
      Commute (rankOnePoints A i g₁) y := by
    have hle : (rankOnePoints A i).range ≤ Subgroup.centralizer {y} := by
      rw [range_rankOnePoints, Subgroup.closure_le]
      rintro z (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact Subgroup.mem_centralizer_singleton_iff.mpr (h01 a).eq
      · exact Subgroup.mem_centralizer_singleton_iff.mpr (h10 a).eq
    exact Subgroup.mem_centralizer_singleton_iff.mp (hle ⟨g₁, rfl⟩)
  have hj_le : (rankOnePoints A j).range ≤ Subgroup.centralizer {rankOnePoints A i g₁} := by
    rw [range_rankOnePoints, Subgroup.closure_le]
    rintro z (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (hmid _ (fun a ↦ (hgen a b).1) (fun a ↦ (hgen a b).2.2.1)).symm.eq
    · rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      exact (hmid _ (fun a ↦ (hgen a b).2.1) (fun a ↦ (hgen a b).2.2.2)).symm.eq
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hj_le ⟨g₂, rfl⟩)).symm

private lemma commute_rankOnePoints_zero_two {F : Type*} [Field F]
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F) :
    Commute (rankOnePoints F 0 g₁) (rankOnePoints F 2 g₂) :=
  commute_rankOnePoints_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) F g₁ g₂

private lemma commute_rankOnePoints_zero_three {F : Type*} [Field F]
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F) :
    Commute (rankOnePoints F 0 g₁) (rankOnePoints F 3 g₂) :=
  commute_rankOnePoints_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) F g₁ g₂

private lemma commute_rankOnePoints_two_three {F : Type*} [Field F]
    (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) F) :
    Commute (rankOnePoints F 2 g₁) (rankOnePoints F 3 g₂) :=
  commute_rankOnePoints_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) F g₁ g₂

private lemma commute_simpleWeylPoint_of_commutes {i j : Fin 4}
    (h1 : commutesCol (raisingCol i) (raisingCol j) = true)
    (h2 : commutesCol (raisingCol i) (loweringCol j) = true)
    (h3 : commutesCol (loweringCol i) (raisingCol j) = true)
    (h4 : commutesCol (loweringCol i) (loweringCol j) = true)
    (A : Type*) [CommRing A] :
    Commute (simpleWeylPoint i A) (simpleWeylPoint j A) := by
  simp only [simpleWeylPoint_def]
  have h11 := rootSubgroup_comm_of_commutesCol (i := .inl i) (j := .inl j)
    (rootCol_raisingCol i) (rootCol_raisingCol j) h1 A
  have h12 := rootSubgroup_comm_of_commutesCol (i := .inl i) (j := .inr j)
    (rootCol_raisingCol i) (rootCol_loweringCol j) h2 A
  have h21 := rootSubgroup_comm_of_commutesCol (i := .inr i) (j := .inl j)
    (rootCol_loweringCol i) (rootCol_raisingCol j) h3 A
  have h22 := rootSubgroup_comm_of_commutesCol (i := .inr i) (j := .inr j)
    (rootCol_loweringCol i) (rootCol_loweringCol j) h4 A
  exact ((h11 1 1).mul_right (h12 1 (-1)) |>.mul_right (h11 1 1)).mul_left
    ((h21 (-1) 1).mul_right (h22 (-1) (-1)) |>.mul_right (h21 (-1) 1)) |>.mul_left
    ((h11 1 1).mul_right (h12 1 (-1)) |>.mul_right (h11 1 1))

private lemma commute_simpleWeylPoint_zero_two (A : Type*) [CommRing A] :
    Commute (simpleWeylPoint 0 A) (simpleWeylPoint 2 A) :=
  commute_simpleWeylPoint_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A

private lemma commute_simpleWeylPoint_zero_three (A : Type*) [CommRing A] :
    Commute (simpleWeylPoint 0 A) (simpleWeylPoint 3 A) :=
  commute_simpleWeylPoint_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A

private lemma commute_simpleWeylPoint_two_three (A : Type*) [CommRing A] :
    Commute (simpleWeylPoint 2 A) (simpleWeylPoint 3 A) :=
  commute_simpleWeylPoint_of_commutes
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) A

private lemma trialityPoints_simpleWeylPoint (i : Fin 4) (A : Type*) [CommRing A] :
    trialityPoints A (simpleWeylPoint i A) = simpleWeylPoint (trialityPermD4 i) A := by
  have hperm : ∀ k, trialitySymmetry.rootPerm (.inl k) = .inl (trialityPermD4 k) ∧
      trialitySymmetry.rootPerm (.inr k) = .inr (trialityPermD4 k) := by
    intro k
    exact ⟨by rw [Symmetry.rootPerm_inl, trialitySymmetry_nodePerm],
      by rw [Symmetry.rootPerm_inr, trialitySymmetry_nodePerm]⟩
  simp only [simpleWeylPoint_def, map_mul, trialityPoints_rootSubgroupPoints, (hperm i).1,
    (hperm i).2]

/-- `d4TrialityWeylLong A` is fixed by the `D₄` triality automorphism `trialityPoints A`. -/
theorem trialityPoints_d4TrialityWeylLong (A : Type*) [CommRing A] :
    trialityPoints A (d4TrialityWeylLong A) = d4TrialityWeylLong A := by
  have hp0 : trialityPermD4 0 = 2 := trialityPermD4_apply_zero
  have hp2 : trialityPermD4 2 = 3 := trialityPermD4_apply_two
  have hp3 : trialityPermD4 3 = 0 := trialityPermD4_apply_three
  rw [d4TrialityWeylLong_def, map_mul, map_mul, trialityPoints_simpleWeylPoint,
    trialityPoints_simpleWeylPoint, trialityPoints_simpleWeylPoint, hp0, hp2, hp3]
  rw [mul_assoc, (commute_simpleWeylPoint_zero_three A).symm.eq, ← mul_assoc,
    (commute_simpleWeylPoint_zero_two A).symm.eq, mul_assoc]

/-- `d4TrialityWeylShort A` is fixed by the `D₄` triality automorphism `trialityPoints A`. -/
theorem trialityPoints_d4TrialityWeylShort (A : Type*) [CommRing A] :
    trialityPoints A (d4TrialityWeylShort A) = d4TrialityWeylShort A := by
  rw [d4TrialityWeylShort_def, trialityPoints_simpleWeylPoint, trialityPermD4_apply_one]

private def wSL (A : Type*) [CommRing A] : Matrix.SpecialLinearGroup (Fin 2) A :=
  Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1 *
  Matrix.SpecialLinearGroup.transvection (by decide : (1 : Fin 2) ≠ 0) (-1) *
  Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1

private lemma rankOnePoints_wSL (i : Fin 4) (A : Type*) [CommRing A] :
    rankOnePoints A i (wSL A) = simpleWeylPoint i A := by
  simp only [wSL, map_mul, rankOnePoints_upper_transvection, rankOnePoints_lower_transvection,
    simpleWeylPoint_def]

private lemma coe_transvection_apply {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}
    [CommRing A] {i j : n} (hij : i ≠ j) (t : A) (a b : n) :
    (Matrix.SpecialLinearGroup.transvection hij t : Matrix n n A) a b =
      (if a = b then 1 else 0) + (if a = i ∧ b = j then t else 0) := by
  change (1 + Matrix.single i j t : Matrix n n A) a b = _
  simp [Matrix.one_apply, Matrix.single_apply, eq_comm]

private lemma sl2_wSL_coe (A : Type*) [CommRing A] :
    (wSL A : Matrix (Fin 2) (Fin 2) A) = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then -1 else 0)) := by
  ext a b
  simp only [wSL, Matrix.SpecialLinearGroup.coe_mul, Matrix.of_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_transvection_apply]

private lemma sl2_wSL_sq (A : Type*) [CommRing A] :
    wSL A * wSL A =
      Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) (-1) := by
  ext a b
  rw [Matrix.SpecialLinearGroup.coe_mul, sl2_wSL_coe, Matrix.SpecialLinearGroup.diag2nUnit_coe]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

private lemma sl2_wSL_sq_commute (A : Type*) [CommRing A]
    (g : Matrix.SpecialLinearGroup (Fin 2) A) :
    Commute (wSL A * wSL A) g := by
  rw [sl2_wSL_sq]
  ext a b
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.diagonal]

private lemma sl2_wSL_bruhat {F : Type*} [Field F] {t : F} (ht : t ≠ 0) :
    wSL F * Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t * (wSL F)⁻¹ =
      Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (-t⁻¹) *
        Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1)
          (Units.mk0 t⁻¹ (inv_ne_zero ht)) *
        wSL F *
        Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (-t⁻¹) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a b
  simp only [Matrix.SpecialLinearGroup.coe_mul, sl2_wSL_coe,
    Matrix.SpecialLinearGroup.diag2nUnit_coe, Units.val_mk0]
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, coe_transvection_apply, Matrix.diagonal, ht]

private lemma triple_sq_eq {G : Type*} [Monoid G] (a b c : G)
    (hab : Commute a b) (hac : Commute a c) (hbc : Commute b c) :
    (a * b * c) * (a * b * c) = (a * a) * (b * b) * (c * c) := by
  calc
    (a * b * c) * (a * b * c)
      = a * b * (c * a) * (b * c) := by simp only [mul_assoc]
    _ = a * b * (a * c) * (b * c) := by rw [hac.symm.eq]
    _ = a * (b * a) * (c * b) * c := by simp only [mul_assoc]
    _ = a * (a * b) * (b * c) * c := by rw [hab.symm.eq, hbc.symm.eq]
    _ = (a * a) * (b * b) * (c * c) := by simp only [mul_assoc]

/-- Explicit torus formula for `(d4TrialityWeylLong A) ^ 2`. -/
theorem d4TrialityWeylLong_sq_eq (A : Type*) [CommRing A] :
    d4TrialityWeylLong A * d4TrialityWeylLong A =
      weightTorusPoints A (Pi.mulSingle 0 (-1) * Pi.mulSingle 2 (-1) * Pi.mulSingle 3 (-1)) := by
  rw [d4TrialityWeylLong_def]
  have hsq (i : Fin 4) : simpleWeylPoint i A * simpleWeylPoint i A =
      weightTorusPoints A (Pi.mulSingle i (-1)) := by
    rw [← rankOnePoints_wSL, ← map_mul, sl2_wSL_sq, rankOnePoints_diag2nUnit]
  rw [triple_sq_eq _ _ _ (commute_simpleWeylPoint_zero_two A)
    (commute_simpleWeylPoint_zero_three A) (commute_simpleWeylPoint_two_three A),
    hsq 0, hsq 2, hsq 3, map_mul, map_mul]

/-- Explicit torus formula for `(d4TrialityWeylShort A) ^ 2`. -/
theorem d4TrialityWeylShort_sq_eq (A : Type*) [CommRing A] :
    d4TrialityWeylShort A * d4TrialityWeylShort A =
      weightTorusPoints A (Pi.mulSingle 1 (-1)) := by
  rw [d4TrialityWeylShort_def, ← rankOnePoints_wSL, ← map_mul, sl2_wSL_sq,
    rankOnePoints_diag2nUnit]

end WeylGenerators

section PositiveRootFamilies

/-- First positive triple-root family `x₀(t₀) * x₂(t₁) * x₃(t₂)` inside `points A`. -/
noncomputable def d4TripleRoot₀ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) : points A :=
  rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t₀) *
    rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd t₁) *
    rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t₂)

/-- Definitional unfolding of `Configuration.d4TripleRoot₀`. -/
lemma d4TripleRoot₀_def (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ =
      rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t₀) *
        rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd t₁) *
        rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t₂) := (rfl)

/-- Short positive simple-root family `x₁(u)` inside `points A`. -/
noncomputable def d4RootX₂ (A : Type*) [CommRing A] (u : A) : points A :=
  rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd u)

/-- Definitional unfolding of `Configuration.d4RootX₂`. -/
lemma d4RootX₂_def (A : Type*) [CommRing A] (u : A) :
    d4RootX₂ A u = rootSubgroupPoints (.inl 1) A (Multiplicative.ofAdd u) := (rfl)

/-- Height-two positive triple-root family `w₁⁻¹ * d4TripleRoot₀ A t₀ t₁ t₂ * w₁` inside
`points A`. -/
noncomputable def d4TripleRoot₃ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) : points A :=
  (d4TrialityWeylShort A)⁻¹ * d4TripleRoot₀ A t₀ t₁ t₂ * d4TrialityWeylShort A

/-- Definitional unfolding of `Configuration.d4TripleRoot₃`. -/
lemma d4TripleRoot₃_def (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₃ A t₀ t₁ t₂ =
      (d4TrialityWeylShort A)⁻¹ * d4TripleRoot₀ A t₀ t₁ t₂ * d4TrialityWeylShort A := (rfl)

/-- Height-three positive triple-root family `n₁⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * n₁` inside
`points A`. -/
noncomputable def d4TripleRoot₄ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) : points A :=
  (d4TrialityWeylLong A)⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * d4TrialityWeylLong A

/-- Definitional unfolding of `Configuration.d4TripleRoot₄`. -/
lemma d4TripleRoot₄_def (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₄ A t₀ t₁ t₂ =
      (d4TrialityWeylLong A)⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * d4TrialityWeylLong A := (rfl)

/-- Height-four positive root family `n₁⁻¹ * d4RootX₂ A u * n₁` inside `points A`. -/
noncomputable def d4RootX₅ (A : Type*) [CommRing A] (u : A) : points A :=
  (d4TrialityWeylLong A)⁻¹ * d4RootX₂ A u * d4TrialityWeylLong A

/-- Definitional unfolding of `Configuration.d4RootX₅`. -/
lemma d4RootX₅_def (A : Type*) [CommRing A] (u : A) :
    d4RootX₅ A u = (d4TrialityWeylLong A)⁻¹ * d4RootX₂ A u * d4TrialityWeylLong A := (rfl)

/-- Highest positive root family `w₁⁻¹ * d4RootX₅ A u * w₁` inside `points A`. -/
noncomputable def d4RootX₆ (A : Type*) [CommRing A] (u : A) : points A :=
  (d4TrialityWeylShort A)⁻¹ * d4RootX₅ A u * d4TrialityWeylShort A

/-- Definitional unfolding of `Configuration.d4RootX₆`. -/
lemma d4RootX₆_def (A : Type*) [CommRing A] (u : A) :
    d4RootX₆ A u = (d4TrialityWeylShort A)⁻¹ * d4RootX₅ A u * d4TrialityWeylShort A := (rfl)

private lemma triple_mul {A G : Type*} [AddMonoid A] [Group G] (f₀ f₁ f₂ : Multiplicative A →* G)
    (h01 : ∀ a b, f₀ (Multiplicative.ofAdd a) * f₁ (Multiplicative.ofAdd b) =
      f₁ (Multiplicative.ofAdd b) * f₀ (Multiplicative.ofAdd a))
    (h02 : ∀ a b, f₀ (Multiplicative.ofAdd a) * f₂ (Multiplicative.ofAdd b) =
      f₂ (Multiplicative.ofAdd b) * f₀ (Multiplicative.ofAdd a))
    (h12 : ∀ a b, f₁ (Multiplicative.ofAdd a) * f₂ (Multiplicative.ofAdd b) =
      f₂ (Multiplicative.ofAdd b) * f₁ (Multiplicative.ofAdd a))
    (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    (f₀ (Multiplicative.ofAdd t₀) * f₁ (Multiplicative.ofAdd t₁) * f₂ (Multiplicative.ofAdd t₂)) *
      (f₀ (Multiplicative.ofAdd s₀) * f₁ (Multiplicative.ofAdd s₁) *
        f₂ (Multiplicative.ofAdd s₂)) =
      f₀ (Multiplicative.ofAdd (t₀ + s₀)) * f₁ (Multiplicative.ofAdd (t₁ + s₁)) *
        f₂ (Multiplicative.ofAdd (t₂ + s₂)) := by
  have hf (f : Multiplicative A →* G) (a b : A) :
      f (Multiplicative.ofAdd a) * f (Multiplicative.ofAdd b) =
        f (Multiplicative.ofAdd (a + b)) := by
    rw [← map_mul, ofAdd_add]
  calc
    (f₀ (Multiplicative.ofAdd t₀) * f₁ (Multiplicative.ofAdd t₁) * f₂ (Multiplicative.ofAdd t₂)) *
        (f₀ (Multiplicative.ofAdd s₀) * f₁ (Multiplicative.ofAdd s₁) *
          f₂ (Multiplicative.ofAdd s₂))
      = f₀ (Multiplicative.ofAdd t₀) * f₁ (Multiplicative.ofAdd t₁) *
          (f₂ (Multiplicative.ofAdd t₂) * f₀ (Multiplicative.ofAdd s₀)) *
          (f₁ (Multiplicative.ofAdd s₁) * f₂ (Multiplicative.ofAdd s₂)) := by group
    _ = f₀ (Multiplicative.ofAdd t₀) * f₁ (Multiplicative.ofAdd t₁) *
          (f₀ (Multiplicative.ofAdd s₀) * f₂ (Multiplicative.ofAdd t₂)) *
          (f₁ (Multiplicative.ofAdd s₁) * f₂ (Multiplicative.ofAdd s₂)) := by
        rw [← h02 s₀ t₂]
    _ = f₀ (Multiplicative.ofAdd t₀) *
          (f₁ (Multiplicative.ofAdd t₁) * f₀ (Multiplicative.ofAdd s₀)) *
          (f₂ (Multiplicative.ofAdd t₂) * f₁ (Multiplicative.ofAdd s₁)) *
          f₂ (Multiplicative.ofAdd s₂) := by group
    _ = f₀ (Multiplicative.ofAdd t₀) *
          (f₀ (Multiplicative.ofAdd s₀) * f₁ (Multiplicative.ofAdd t₁)) *
          (f₁ (Multiplicative.ofAdd s₁) * f₂ (Multiplicative.ofAdd t₂)) *
          f₂ (Multiplicative.ofAdd s₂) := by
        rw [← h01 s₀ t₁, ← h12 s₁ t₂]
    _ = (f₀ (Multiplicative.ofAdd t₀) * f₀ (Multiplicative.ofAdd s₀)) *
          (f₁ (Multiplicative.ofAdd t₁) * f₁ (Multiplicative.ofAdd s₁)) *
          (f₂ (Multiplicative.ofAdd t₂) * f₂ (Multiplicative.ofAdd s₂)) := by
        group
    _ = f₀ (Multiplicative.ofAdd (t₀ + s₀)) * f₁ (Multiplicative.ofAdd (t₁ + s₁)) *
          f₂ (Multiplicative.ofAdd (t₂ + s₂)) := by
        rw [hf f₀, hf f₁, hf f₂]

/-- Identity evaluation `d4TripleRoot₀ A 0 0 0 = 1`. -/
@[simp]
theorem d4TripleRoot₀_zero (A : Type*) [CommRing A] : d4TripleRoot₀ A 0 0 0 = 1 := by
  simp [d4TripleRoot₀]

/-- Multiplicative law for `d4TripleRoot₀`. -/
theorem d4TripleRoot₀_add (A : Type*) [CommRing A] (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4TripleRoot₀ A s₀ s₁ s₂ =
      d4TripleRoot₀ A (t₀ + s₀) (t₁ + s₁) (t₂ + s₂) :=
  triple_mul (rootSubgroupPoints (.inl 0) A) (rootSubgroupPoints (.inl 2) A)
    (rootSubgroupPoints (.inl 3) A)
    (fun a b ↦ (rootSubgroup_comm_of_commutesCol (i := .inl 0) (j := .inl 2)
      (rootCol_raisingCol 0) (rootCol_raisingCol 2) (by decide +kernel) A a b).eq)
    (fun a b ↦ (rootSubgroup_comm_of_commutesCol (i := .inl 0) (j := .inl 3)
      (rootCol_raisingCol 0) (rootCol_raisingCol 3) (by decide +kernel) A a b).eq)
    (fun a b ↦ (rootSubgroup_comm_of_commutesCol (i := .inl 2) (j := .inl 3)
      (rootCol_raisingCol 2) (rootCol_raisingCol 3) (by decide +kernel) A a b).eq)
    t₀ t₁ t₂ s₀ s₁ s₂

/-- Inverse law for `d4TripleRoot₀`. -/
theorem d4TripleRoot₀_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TripleRoot₀ A t₀ t₁ t₂)⁻¹ = d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) := by
  rw [inv_eq_iff_mul_eq_one, d4TripleRoot₀_add, add_neg_cancel, add_neg_cancel, add_neg_cancel,
    d4TripleRoot₀_zero]

/-- Identity evaluation `d4RootX₂ A 0 = 1`. -/
@[simp]
theorem d4RootX₂_zero (A : Type*) [CommRing A] : d4RootX₂ A 0 = 1 := by
  simp [d4RootX₂]

/-- Multiplicative law for `d4RootX₂`. -/
theorem d4RootX₂_add (A : Type*) [CommRing A] (u v : A) :
    d4RootX₂ A u * d4RootX₂ A v = d4RootX₂ A (u + v) := by
  rw [d4RootX₂, d4RootX₂, d4RootX₂, ← map_mul, ofAdd_add]

/-- Inverse law for `d4RootX₂`. -/
theorem d4RootX₂_neg (A : Type*) [CommRing A] (u : A) :
    (d4RootX₂ A u)⁻¹ = d4RootX₂ A (-u) := by
  rw [inv_eq_iff_mul_eq_one, d4RootX₂_add, add_neg_cancel, d4RootX₂_zero]

/-- Identity evaluation `d4TripleRoot₃ A 0 0 0 = 1`. -/
@[simp]
theorem d4TripleRoot₃_zero (A : Type*) [CommRing A] : d4TripleRoot₃ A 0 0 0 = 1 := by
  simp [d4TripleRoot₃]

/-- Multiplicative law for `d4TripleRoot₃`. -/
theorem d4TripleRoot₃_add (A : Type*) [CommRing A] (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    d4TripleRoot₃ A t₀ t₁ t₂ * d4TripleRoot₃ A s₀ s₁ s₂ =
      d4TripleRoot₃ A (t₀ + s₀) (t₁ + s₁) (t₂ + s₂) := by
  simp only [d4TripleRoot₃]
  rw [show ((d4TrialityWeylShort A)⁻¹ * d4TripleRoot₀ A t₀ t₁ t₂ * d4TrialityWeylShort A) *
        ((d4TrialityWeylShort A)⁻¹ * d4TripleRoot₀ A s₀ s₁ s₂ * d4TrialityWeylShort A) =
      (d4TrialityWeylShort A)⁻¹ * (d4TripleRoot₀ A t₀ t₁ t₂ * d4TripleRoot₀ A s₀ s₁ s₂) *
        d4TrialityWeylShort A from by group, d4TripleRoot₀_add]

/-- Inverse law for `d4TripleRoot₃`. -/
theorem d4TripleRoot₃_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TripleRoot₃ A t₀ t₁ t₂)⁻¹ = d4TripleRoot₃ A (-t₀) (-t₁) (-t₂) := by
  rw [inv_eq_iff_mul_eq_one, d4TripleRoot₃_add, add_neg_cancel, add_neg_cancel, add_neg_cancel,
    d4TripleRoot₃_zero]

/-- Identity evaluation `d4TripleRoot₄ A 0 0 0 = 1`. -/
@[simp]
theorem d4TripleRoot₄_zero (A : Type*) [CommRing A] : d4TripleRoot₄ A 0 0 0 = 1 := by
  simp [d4TripleRoot₄]

/-- Multiplicative law for `d4TripleRoot₄`. -/
theorem d4TripleRoot₄_add (A : Type*) [CommRing A] (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    d4TripleRoot₄ A t₀ t₁ t₂ * d4TripleRoot₄ A s₀ s₁ s₂ =
      d4TripleRoot₄ A (t₀ + s₀) (t₁ + s₁) (t₂ + s₂) := by
  simp only [d4TripleRoot₄]
  rw [show ((d4TrialityWeylLong A)⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * d4TrialityWeylLong A) *
        ((d4TrialityWeylLong A)⁻¹ * d4TripleRoot₃ A s₀ s₁ s₂ * d4TrialityWeylLong A) =
      (d4TrialityWeylLong A)⁻¹ * (d4TripleRoot₃ A t₀ t₁ t₂ * d4TripleRoot₃ A s₀ s₁ s₂) *
        d4TrialityWeylLong A from by group, d4TripleRoot₃_add]

/-- Inverse law for `d4TripleRoot₄`. -/
theorem d4TripleRoot₄_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TripleRoot₄ A t₀ t₁ t₂)⁻¹ = d4TripleRoot₄ A (-t₀) (-t₁) (-t₂) := by
  rw [inv_eq_iff_mul_eq_one, d4TripleRoot₄_add, add_neg_cancel, add_neg_cancel, add_neg_cancel,
    d4TripleRoot₄_zero]

/-- Identity evaluation `d4RootX₅ A 0 = 1`. -/
@[simp]
theorem d4RootX₅_zero (A : Type*) [CommRing A] : d4RootX₅ A 0 = 1 := by
  simp [d4RootX₅]

/-- Multiplicative law for `d4RootX₅`. -/
theorem d4RootX₅_add (A : Type*) [CommRing A] (u v : A) :
    d4RootX₅ A u * d4RootX₅ A v = d4RootX₅ A (u + v) := by
  simp only [d4RootX₅]
  rw [show ((d4TrialityWeylLong A)⁻¹ * d4RootX₂ A u * d4TrialityWeylLong A) *
        ((d4TrialityWeylLong A)⁻¹ * d4RootX₂ A v * d4TrialityWeylLong A) =
      (d4TrialityWeylLong A)⁻¹ * (d4RootX₂ A u * d4RootX₂ A v) *
        d4TrialityWeylLong A from by group, d4RootX₂_add]

/-- Inverse law for `d4RootX₅`. -/
theorem d4RootX₅_neg (A : Type*) [CommRing A] (u : A) :
    (d4RootX₅ A u)⁻¹ = d4RootX₅ A (-u) := by
  rw [inv_eq_iff_mul_eq_one, d4RootX₅_add, add_neg_cancel, d4RootX₅_zero]

/-- Identity evaluation `d4RootX₆ A 0 = 1`. -/
@[simp]
theorem d4RootX₆_zero (A : Type*) [CommRing A] : d4RootX₆ A 0 = 1 := by
  simp [d4RootX₆]

/-- Multiplicative law for `d4RootX₆`. -/
theorem d4RootX₆_add (A : Type*) [CommRing A] (u v : A) :
    d4RootX₆ A u * d4RootX₆ A v = d4RootX₆ A (u + v) := by
  simp only [d4RootX₆]
  rw [show ((d4TrialityWeylShort A)⁻¹ * d4RootX₅ A u * d4TrialityWeylShort A) *
        ((d4TrialityWeylShort A)⁻¹ * d4RootX₅ A v * d4TrialityWeylShort A) =
      (d4TrialityWeylShort A)⁻¹ * (d4RootX₅ A u * d4RootX₅ A v) *
        d4TrialityWeylShort A from by group, d4RootX₅_add]

/-- Inverse law for `d4RootX₆`. -/
theorem d4RootX₆_neg (A : Type*) [CommRing A] (u : A) :
    (d4RootX₆ A u)⁻¹ = d4RootX₆ A (-u) := by
  rw [inv_eq_iff_mul_eq_one, d4RootX₆_add, add_neg_cancel, d4RootX₆_zero]

private def tripleEntryCheck : Bool :=
  (raisingCol 0 1 == some (0, 1)) && (raisingCol 2 1 == none) && (raisingCol 3 1 == none) &&
  (composeCol (raisingCol 0) (raisingCol 2) 1 == none) &&
  (composeCol (raisingCol 0) (raisingCol 3) 1 == none) &&
  (composeCol (raisingCol 2) (raisingCol 3) 1 == none) &&
  (composeCol (raisingCol 0) (composeCol (raisingCol 2) (raisingCol 3)) 1 == none) &&
  (raisingCol 2 3 == some (2, 1)) && (raisingCol 0 3 == none) && (raisingCol 3 3 == none) &&
  (composeCol (raisingCol 0) (raisingCol 2) 3 == none) &&
  (composeCol (raisingCol 0) (raisingCol 3) 3 == none) &&
  (composeCol (raisingCol 2) (raisingCol 3) 3 == none) &&
  (composeCol (raisingCol 0) (composeCol (raisingCol 2) (raisingCol 3)) 3 == none) &&
  (raisingCol 3 4 == some (2, 1)) && (raisingCol 0 4 == none) && (raisingCol 2 4 == none) &&
  (composeCol (raisingCol 0) (raisingCol 2) 4 == none) &&
  (composeCol (raisingCol 0) (raisingCol 3) 4 == none) &&
  (composeCol (raisingCol 2) (raisingCol 3) 4 == none) &&
  (composeCol (raisingCol 0) (composeCol (raisingCol 2) (raisingCol 3)) 4 == none) &&
  (raisingCol 1 2 == some (1, 1))

private lemma tripleEntryCheck_eq_true : tripleEntryCheck = true := by
  decide +kernel

private lemma rootCol_apply_none {f : D4Col} {b : Fin 24} (h : f b = none) (a : Fin 24) :
    rootCol f a b = 0 := by
  simp [rootCol, h]

private lemma rootCol_apply_some_one {f : D4Col} {a b : Fin 24} (h : f b = some (a, 1)) :
    rootCol f a b = 1 := by
  simp [rootCol, h]

private lemma coe_d4TripleRoot₀_entries {A : Type*} [CommRing A] (a b c : A) :
    ((d4TripleRoot₀ A a b c : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) 0 1 = a ∧
    ((d4TripleRoot₀ A a b c : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) 2 3 = b ∧
    ((d4TripleRoot₀ A a b c : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) 2 4 = c := by
  have hc := tripleEntryCheck_eq_true
  simp only [tripleEntryCheck, Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hf01, hf21⟩, hf31⟩, h021⟩, h031⟩, h231⟩, h0231⟩,
    hf23⟩, hf03⟩, hf33⟩, h023⟩, h033⟩, h233⟩, h0233⟩,
    hf34⟩, hf04⟩, hf24⟩, h024⟩, h034⟩, h234⟩, h0234⟩, _hf12⟩
  have hr (i : Fin 4) (t : A) :
      ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd t) : GL (Fin 24) A) :
          Matrix (Fin 24) (Fin 24) A) =
        1 + t • (rootCol (raisingCol i)).map (Int.cast : ℤ → A) := by
    rw [coe_rootSubgroupPoints_inl, toAdd_ofAdd, rootCol_raisingCol]
  have hprod : ((d4TripleRoot₀ A a b c : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + a • (rootCol (raisingCol 0)).map (Int.cast : ℤ → A) +
      b • (rootCol (raisingCol 2)).map (Int.cast : ℤ → A) +
      c • (rootCol (raisingCol 3)).map (Int.cast : ℤ → A) +
      (a * b) • (rootCol (composeCol (raisingCol 0) (raisingCol 2))).map (Int.cast : ℤ → A) +
      (a * c) • (rootCol (composeCol (raisingCol 0) (raisingCol 3))).map (Int.cast : ℤ → A) +
      (b * c) • (rootCol (composeCol (raisingCol 2) (raisingCol 3))).map (Int.cast : ℤ → A) +
      (a * b * c) • (rootCol (composeCol (raisingCol 0)
        (composeCol (raisingCol 2) (raisingCol 3)))).map (Int.cast : ℤ → A) := by
    rw [d4TripleRoot₀_def, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul,
      hr 0 a, hr 2 b, hr 3 c]
    have hm02 : (rootCol (raisingCol 0)).map (Int.cast : ℤ → A) *
        (rootCol (raisingCol 2)).map (Int.cast : ℤ → A) =
        (rootCol (composeCol (raisingCol 0) (raisingCol 2))).map (Int.cast : ℤ → A) := by
      rw [← map_rootCol_mul, rootCol_mul]
    have hm03 : (rootCol (raisingCol 0)).map (Int.cast : ℤ → A) *
        (rootCol (raisingCol 3)).map (Int.cast : ℤ → A) =
        (rootCol (composeCol (raisingCol 0) (raisingCol 3))).map (Int.cast : ℤ → A) := by
      rw [← map_rootCol_mul, rootCol_mul]
    have hm23 : (rootCol (raisingCol 2)).map (Int.cast : ℤ → A) *
        (rootCol (raisingCol 3)).map (Int.cast : ℤ → A) =
        (rootCol (composeCol (raisingCol 2) (raisingCol 3))).map (Int.cast : ℤ → A) := by
      rw [← map_rootCol_mul, rootCol_mul]
    have hm023 : (rootCol (composeCol (raisingCol 0) (raisingCol 2))).map (Int.cast : ℤ → A) *
        (rootCol (raisingCol 3)).map (Int.cast : ℤ → A) =
        (rootCol (composeCol (raisingCol 0) (composeCol (raisingCol 2) (raisingCol 3)))).map
          (Int.cast : ℤ → A) := by
      rw [← hm02, mul_assoc, hm23, ← map_rootCol_mul, rootCol_mul]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, hm02, hm03, hm23, hm023]
    rw [mul_comm b a, mul_comm c a, mul_comm c b, mul_comm c (a * b)]
    abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hprod]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      rootCol_apply_some_one hf01, rootCol_apply_none hf21, rootCol_apply_none hf31,
      rootCol_apply_none h021, rootCol_apply_none h031, rootCol_apply_none h231,
      rootCol_apply_none h0231]
  · rw [hprod]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      rootCol_apply_some_one hf23, rootCol_apply_none hf03, rootCol_apply_none hf33,
      rootCol_apply_none h023, rootCol_apply_none h033, rootCol_apply_none h233,
      rootCol_apply_none h0233]
  · rw [hprod]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      rootCol_apply_some_one hf34, rootCol_apply_none hf04, rootCol_apply_none hf24,
      rootCol_apply_none h024, rootCol_apply_none h034, rootCol_apply_none h234,
      rootCol_apply_none h0234]

/-- Injectivity of the triple-root map `Configuration.d4TripleRoot₀`. -/
theorem d4TripleRoot₀_injective {A : Type*} [CommRing A] {a b c a' b' c' : A}
    (h : d4TripleRoot₀ A a b c = d4TripleRoot₀ A a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have hm : ((d4TripleRoot₀ A a b c : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      ((d4TripleRoot₀ A a' b' c' : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) := by
    rw [h]
  have h1 := coe_d4TripleRoot₀_entries (A := A) a b c
  have h2 := coe_d4TripleRoot₀_entries (A := A) a' b' c'
  exact ⟨by rw [← h1.1, ← h2.1, hm], by rw [← h1.2.1, ← h2.2.1, hm],
    by rw [← h1.2.2, ← h2.2.2, hm]⟩

/-- Injectivity of `Configuration.d4RootX₂`. -/
theorem d4RootX₂_injective {A : Type*} [CommRing A] : Function.Injective (d4RootX₂ A) := by
  intro u v h
  have hc := tripleEntryCheck_eq_true
  simp only [tripleEntryCheck, Bool.and_eq_true, beq_iff_eq] at hc
  have hf12 := rootCol_apply_some_one hc.2
  have hentry (w : A) :
      ((d4RootX₂ A w : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) 1 2 = w := by
    rw [d4RootX₂_def, coe_rootSubgroupPoints_inl, toAdd_ofAdd, ← rootCol_raisingCol]
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, hf12]
  rw [← hentry u, ← hentry v, h]

/-- `d4TripleRoot₀ A t₀ t₁ t₂` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4TripleRoot₀_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (t₀ t₁ t₂ : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4TripleRoot₀ A t₀ t₁ t₂ : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4TripleRoot₀_def, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact (upperUnitriangularGroup (Fin 24) A).mul_mem
    ((upperUnitriangularGroup (Fin 24) A).mul_mem
      (UpperUnitriangularGroup.mem_iff.mpr
        (Generated.Positive.isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl 0 A _))
      (UpperUnitriangularGroup.mem_iff.mpr
        (Generated.Positive.isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl 2 A _)))
    (UpperUnitriangularGroup.mem_iff.mpr
      (Generated.Positive.isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl 3 A _))

/-- `d4RootX₂ A u` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4RootX₂_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (u : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4RootX₂ A u : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4RootX₂_def, UpperUnitriangularGroup.mem_iff]
  exact Generated.Positive.isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl 1 A _

/-- Base-change functoriality of `d4TripleRoot₀`. -/
theorem map_d4TripleRoot₀ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (t₀ t₁ t₂ : A) :
    (pointsPresentation A).map (pointsPresentation B) f (d4TripleRoot₀ A t₀ t₁ t₂) =
      d4TripleRoot₀ B (f t₀) (f t₁) (f t₂) := by
  rw [d4TripleRoot₀_def, d4TripleRoot₀_def, map_mul, map_mul, map_rootSubgroupPoints,
    map_rootSubgroupPoints, map_rootSubgroupPoints, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]

/-- Base-change functoriality of `d4RootX₂`. -/
theorem map_d4RootX₂ {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (u : A) :
    (pointsPresentation A).map (pointsPresentation B) f (d4RootX₂ A u) = d4RootX₂ B (f u) := by
  rw [d4RootX₂_def, d4RootX₂_def, map_rootSubgroupPoints, toAdd_ofAdd]

/-- Action of `trialityPoints A` on `d4TripleRoot₀`. -/
theorem trialityPoints_d4TripleRoot₀ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    trialityPoints A (d4TripleRoot₀ A t₀ t₁ t₂) = d4TripleRoot₀ A t₂ t₀ t₁ := by
  have hp0 : trialitySymmetry.rootPerm (.inl 0) = .inl 2 := by
    rw [Symmetry.rootPerm_inl, trialitySymmetry_nodePerm, trialityPermD4_apply_zero]
  have hp2 : trialitySymmetry.rootPerm (.inl 2) = .inl 3 := by
    rw [Symmetry.rootPerm_inl, trialitySymmetry_nodePerm, trialityPermD4_apply_two]
  have hp3 : trialitySymmetry.rootPerm (.inl 3) = .inl 0 := by
    rw [Symmetry.rootPerm_inl, trialitySymmetry_nodePerm, trialityPermD4_apply_three]
  rw [d4TripleRoot₀_def, d4TripleRoot₀_def, map_mul, map_mul, trialityPoints_rootSubgroupPoints,
    trialityPoints_rootSubgroupPoints, trialityPoints_rootSubgroupPoints, hp0, hp2, hp3]
  have h02 := (rootSubgroup_comm_of_commutesCol (i := .inl 0) (j := .inl 2)
    (rootCol_raisingCol 0) (rootCol_raisingCol 2) (by decide +kernel) A t₂ t₀).eq
  have h03 := (rootSubgroup_comm_of_commutesCol (i := .inl 0) (j := .inl 3)
    (rootCol_raisingCol 0) (rootCol_raisingCol 3) (by decide +kernel) A t₂ t₁).eq
  rw [mul_assoc, h03.symm, ← mul_assoc, h02.symm]

/-- Action of `trialityPoints A` on `d4RootX₂`. -/
theorem trialityPoints_d4RootX₂ (A : Type*) [CommRing A] (u : A) :
    trialityPoints A (d4RootX₂ A u) = d4RootX₂ A u := by
  have hp1 : trialitySymmetry.rootPerm (.inl 1) = .inl 1 := by
    rw [Symmetry.rootPerm_inl, trialitySymmetry_nodePerm, trialityPermD4_apply_one]
  rw [d4RootX₂_def, trialityPoints_rootSubgroupPoints, hp1]

/-- Conjugation by `weightTorusPoints A s` scales the three parameters of `d4TripleRoot₀`
by constants `w₀, w₂, w₃ : A`. -/
theorem weightTorusPoints_conj_d4TripleRoot₀ (A : Type*) [CommRing A] (s : Fin 4 → Aˣ) :
    ∃ w₀ w₂ w₃ : A, ∀ t₀ t₁ t₂ : A,
      weightTorusPoints A s * d4TripleRoot₀ A t₀ t₁ t₂ * (weightTorusPoints A s)⁻¹ =
        d4TripleRoot₀ A (w₀ * t₀) (w₂ * t₁) (w₃ * t₂) := by
  refine ⟨(TauCeti.torusCharacter s (TypeDStd.rootGeneratorWeight 4 (.inl 0)) : A),
    (TauCeti.torusCharacter s (TypeDStd.rootGeneratorWeight 4 (.inl 2)) : A),
    (TauCeti.torusCharacter s (TypeDStd.rootGeneratorWeight 4 (.inl 3)) : A), fun t₀ t₁ t₂ ↦ ?_⟩
  rw [d4TripleRoot₀_def, d4TripleRoot₀_def]
  have heq : weightTorusPoints A s * (rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t₀) *
        rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd t₁) *
        rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t₂)) *
      (weightTorusPoints A s)⁻¹ =
      (weightTorusPoints A s * rootSubgroupPoints (.inl 0) A (Multiplicative.ofAdd t₀) *
        (weightTorusPoints A s)⁻¹) *
      (weightTorusPoints A s * rootSubgroupPoints (.inl 2) A (Multiplicative.ofAdd t₁) *
        (weightTorusPoints A s)⁻¹) *
      (weightTorusPoints A s * rootSubgroupPoints (.inl 3) A (Multiplicative.ofAdd t₂) *
        (weightTorusPoints A s)⁻¹) := by group
  rw [heq, weightTorusPoints_conj_rootSubgroupPoints, weightTorusPoints_conj_rootSubgroupPoints,
    weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]

/-- Conjugation by `weightTorusPoints A s` scales `d4RootX₂` by a constant `w : A`. -/
theorem weightTorusPoints_conj_d4RootX₂ (A : Type*) [CommRing A] (s : Fin 4 → Aˣ) :
    ∃ w : A, ∀ u : A,
      weightTorusPoints A s * d4RootX₂ A u * (weightTorusPoints A s)⁻¹ = d4RootX₂ A (w * u) := by
  refine ⟨(TauCeti.torusCharacter s (TypeDStd.rootGeneratorWeight 4 (.inl 1)) : A), fun u ↦ ?_⟩
  rw [d4RootX₂_def, d4RootX₂_def, weightTorusPoints_conj_rootSubgroupPoints, toAdd_ofAdd]

/-- `(d4TrialityWeylLong F) ^ 2` commutes with `d4TripleRoot₀ F t₀ t₁ t₂`. -/
theorem commute_d4TrialityWeylLong_sq_d4TripleRoot₀ (F : Type*) [Field F] (t₀ t₁ t₂ : F) :
    Commute (d4TrialityWeylLong F * d4TrialityWeylLong F) (d4TripleRoot₀ F t₀ t₁ t₂) := by
  have c02 := commute_rankOnePoints_zero_two (F := F)
  have c03 := commute_rankOnePoints_zero_three (F := F)
  have c23 := commute_rankOnePoints_two_three (F := F)
  have hsq : d4TrialityWeylLong F * d4TrialityWeylLong F =
      rankOnePoints F 0 (wSL F * wSL F) * rankOnePoints F 2 (wSL F * wSL F) *
        rankOnePoints F 3 (wSL F * wSL F) := by
    rw [d4TrialityWeylLong_def, ← rankOnePoints_wSL 0 F, ← rankOnePoints_wSL 2 F,
      ← rankOnePoints_wSL 3 F, triple_sq_eq _ _ _ (c02 _ _) (c03 _ _) (c23 _ _),
      ← map_mul, ← map_mul, ← map_mul]
  have hx : d4TripleRoot₀ F t₀ t₁ t₂ =
      rankOnePoints F 0
        (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t₀) *
      rankOnePoints F 2
        (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t₁) *
      rankOnePoints F 3
        (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t₂) := by
    simp only [d4TripleRoot₀_def, rankOnePoints_upper_transvection]
  have hs0 : Commute (rankOnePoints F 0 (wSL F * wSL F))
      (rankOnePoints F 0 (Matrix.SpecialLinearGroup.transvection
        (by decide : (0 : Fin 2) ≠ 1) t₀)) :=
    (sl2_wSL_sq_commute F _).map (rankOnePoints F 0)
  have hs2 : Commute (rankOnePoints F 2 (wSL F * wSL F))
      (rankOnePoints F 2 (Matrix.SpecialLinearGroup.transvection
        (by decide : (0 : Fin 2) ≠ 1) t₁)) :=
    (sl2_wSL_sq_commute F _).map (rankOnePoints F 2)
  have hs3 : Commute (rankOnePoints F 3 (wSL F * wSL F))
      (rankOnePoints F 3 (Matrix.SpecialLinearGroup.transvection
        (by decide : (0 : Fin 2) ≠ 1) t₂)) :=
    (sl2_wSL_sq_commute F _).map (rankOnePoints F 3)
  rw [hsq, hx]
  exact (((hs0.mul_right (c02 _ _)).mul_right (c03 _ _)).mul_left
    (((c02 _ _).symm.mul_right hs2).mul_right (c23 _ _))).mul_left
    (((c03 _ _).symm.mul_right (c23 _ _).symm).mul_right hs3)

/-- `(d4TrialityWeylShort A) ^ 2` commutes with `d4RootX₂ A u`. -/
theorem commute_d4TrialityWeylShort_sq_d4RootX₂ (A : Type*) [CommRing A] (u : A) :
    Commute (d4TrialityWeylShort A * d4TrialityWeylShort A) (d4RootX₂ A u) := by
  rw [d4TrialityWeylShort_def, d4RootX₂_def, ← rankOnePoints_wSL 1 A,
    ← rankOnePoints_upper_transvection A 1 u, ← map_mul]
  exact (sl2_wSL_sq_commute A _).map (rankOnePoints A 1)

private lemma triple_hom_mul {H G : Type*} [Group H] [Group G] (f₀ f₁ f₂ : H →* G)
    (h01 : ∀ x y, Commute (f₀ x) (f₁ y)) (h02 : ∀ x y, Commute (f₀ x) (f₂ y))
    (h12 : ∀ x y, Commute (f₁ x) (f₂ y)) (x₀ x₁ x₂ y₀ y₁ y₂ : H) :
    (f₀ x₀ * f₁ x₁ * f₂ x₂) * (f₀ y₀ * f₁ y₁ * f₂ y₂) =
      f₀ (x₀ * y₀) * f₁ (x₁ * y₁) * f₂ (x₂ * y₂) := by
  calc
    (f₀ x₀ * f₁ x₁ * f₂ x₂) * (f₀ y₀ * f₁ y₁ * f₂ y₂)
      = f₀ x₀ * f₁ x₁ * (f₂ x₂ * f₀ y₀) * (f₁ y₁ * f₂ y₂) := by group
    _ = f₀ x₀ * f₁ x₁ * (f₀ y₀ * f₂ x₂) * (f₁ y₁ * f₂ y₂) := by
        rw [(h02 y₀ x₂).symm.eq]
    _ = f₀ x₀ * (f₁ x₁ * f₀ y₀) * (f₂ x₂ * f₁ y₁) * f₂ y₂ := by group
    _ = f₀ x₀ * (f₀ y₀ * f₁ x₁) * (f₁ y₁ * f₂ x₂) * f₂ y₂ := by
        rw [(h01 y₀ x₁).symm.eq, (h12 y₁ x₂).symm.eq]
    _ = (f₀ x₀ * f₀ y₀) * (f₁ x₁ * f₁ y₁) * (f₂ x₂ * f₂ y₂) := by group
    _ = f₀ (x₀ * y₀) * f₁ (x₁ * y₁) * f₂ (x₂ * y₂) := by simp only [map_mul]

private lemma triple_hom_inv {H G : Type*} [Group H] [Group G] (f₀ f₁ f₂ : H →* G)
    (h01 : ∀ x y, Commute (f₀ x) (f₁ y)) (h02 : ∀ x y, Commute (f₀ x) (f₂ y))
    (h12 : ∀ x y, Commute (f₁ x) (f₂ y)) (x₀ x₁ x₂ : H) :
    (f₀ x₀ * f₁ x₁ * f₂ x₂)⁻¹ = f₀ x₀⁻¹ * f₁ x₁⁻¹ * f₂ x₂⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, triple_hom_mul f₀ f₁ f₂ h01 h02 h12]
  simp

/-- Rank-one Bruhat identity for `d4TrialityWeylLong F` on `d4TripleRoot₀ F t₀ t₁ t₂`. -/
theorem d4TrialityWeylLong_bruhat {F : Type*} [Field F] {t₀ t₁ t₂ : F}
    (ht₀ : t₀ ≠ 0) (ht₁ : t₁ ≠ 0) (ht₂ : t₂ ≠ 0) :
    d4TrialityWeylLong F * d4TripleRoot₀ F t₀ t₁ t₂ * (d4TrialityWeylLong F)⁻¹ =
      d4TripleRoot₀ F (-t₀⁻¹) (-t₁⁻¹) (-t₂⁻¹) *
        weightTorusPoints F
          (Pi.mulSingle 0 (Units.mk0 t₀⁻¹ (inv_ne_zero ht₀)) *
           Pi.mulSingle 2 (Units.mk0 t₁⁻¹ (inv_ne_zero ht₁)) *
           Pi.mulSingle 3 (Units.mk0 t₂⁻¹ (inv_ne_zero ht₂))) *
        d4TrialityWeylLong F *
        d4TripleRoot₀ F (-t₀⁻¹) (-t₁⁻¹) (-t₂⁻¹) := by
  let f₀ := rankOnePoints F 0
  let f₂ := rankOnePoints F 2
  let f₃ := rankOnePoints F 3
  have c02 : ∀ x y, Commute (f₀ x) (f₂ y) := commute_rankOnePoints_zero_two (F := F)
  have c03 : ∀ x y, Commute (f₀ x) (f₃ y) := commute_rankOnePoints_zero_three (F := F)
  have c23 : ∀ x y, Commute (f₂ x) (f₃ y) := commute_rankOnePoints_two_three (F := F)
  have hw : d4TrialityWeylLong F = f₀ (wSL F) * f₂ (wSL F) * f₃ (wSL F) := by
    rw [d4TrialityWeylLong_def, ← rankOnePoints_wSL 0 F, ← rankOnePoints_wSL 2 F,
      ← rankOnePoints_wSL 3 F]
  have hx (a₀ a₁ a₂ : F) : d4TripleRoot₀ F a₀ a₁ a₂ =
      f₀ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) a₀) *
      f₂ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) a₁) *
      f₃ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) a₂) := by
    simp only [f₀, f₂, f₃, d4TripleRoot₀_def, rankOnePoints_upper_transvection]
  have htor : weightTorusPoints F
      (Pi.mulSingle 0 (Units.mk0 t₀⁻¹ (inv_ne_zero ht₀)) *
       Pi.mulSingle 2 (Units.mk0 t₁⁻¹ (inv_ne_zero ht₁)) *
       Pi.mulSingle 3 (Units.mk0 t₂⁻¹ (inv_ne_zero ht₂))) =
      f₀ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1)
        (Units.mk0 t₀⁻¹ (inv_ne_zero ht₀))) *
      f₂ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1)
        (Units.mk0 t₁⁻¹ (inv_ne_zero ht₁))) *
      f₃ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1)
        (Units.mk0 t₂⁻¹ (inv_ne_zero ht₂))) := by
    simp only [f₀, f₂, f₃, rankOnePoints_diag2nUnit, map_mul]
  rw [hw, hx t₀ t₁ t₂, hx (-t₀⁻¹) (-t₁⁻¹) (-t₂⁻¹), htor]
  rw [triple_hom_inv f₀ f₂ f₃ c02 c03 c23,
    triple_hom_mul f₀ f₂ f₃ c02 c03 c23,
    triple_hom_mul f₀ f₂ f₃ c02 c03 c23,
    triple_hom_mul f₀ f₂ f₃ c02 c03 c23,
    triple_hom_mul f₀ f₂ f₃ c02 c03 c23,
    triple_hom_mul f₀ f₂ f₃ c02 c03 c23]
  rw [sl2_wSL_bruhat ht₀, sl2_wSL_bruhat ht₁, sl2_wSL_bruhat ht₂]

/-- Rank-one Bruhat identity for `d4TrialityWeylShort F` on `d4RootX₂ F u`. -/
theorem d4TrialityWeylShort_bruhat {F : Type*} [Field F] {u : F} (hu : u ≠ 0) :
    d4TrialityWeylShort F * d4RootX₂ F u * (d4TrialityWeylShort F)⁻¹ =
      d4RootX₂ F (-u⁻¹) *
        weightTorusPoints F (Pi.mulSingle 1 (Units.mk0 u⁻¹ (inv_ne_zero hu))) *
        d4TrialityWeylShort F *
        d4RootX₂ F (-u⁻¹) := by
  rw [d4TrialityWeylShort_def, d4RootX₂_def, ← rankOnePoints_wSL 1 F,
    ← rankOnePoints_upper_transvection F 1 u, ← map_inv, ← map_mul, ← map_mul,
    sl2_wSL_bruhat hu]
  simp only [map_mul, rankOnePoints_upper_transvection, rankOnePoints_diag2nUnit,
    rankOnePoints_wSL, d4RootX₂_def]

end PositiveRootFamilies

end Configuration
end
