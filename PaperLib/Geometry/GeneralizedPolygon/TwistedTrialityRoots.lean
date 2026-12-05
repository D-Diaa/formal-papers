module

public import PaperLib.Geometry.GeneralizedPolygon.TwistedTrialityWeyl

import TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.Braid
import TauCeti.Algebra.Lie.Presentation.MinusculeWeightTable.RankOne.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.D.TripledWeight.Basic
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree

/-!
# D₄ Triality Positive Root Subgroups and Chevalley Relations

Develops upper-unitriangularity under `weightOrderEquiv`, explicit Weyl conjugations, and Chevalley
commutator identities for the six positive root families `d4TripleRoot₀`, `d4RootX₂`,
`d4TripleRoot₃`, `d4TripleRoot₄`, `d4RootX₅`, `d4RootX₆` inside `TauCeti.D4Tripled.points A`
over any commutative ring `A`.

## Main declarations

- `Configuration.d4TripleRoot₃_mem_upperUnitriangularGroup`,
  `Configuration.d4TripleRoot₄_mem_upperUnitriangularGroup`,
  `Configuration.d4RootX₅_mem_upperUnitriangularGroup`,
  `Configuration.d4RootX₆_mem_upperUnitriangularGroup`:
  upper-unitriangularity of the height `2`–`5` positive root families after reindexing by
  `TauCeti.D4Tripled.Generated.Positive.weightOrderEquiv`.
- `Configuration.d4TrialityWeylShort_inv_conj_d4TripleRoot₀`,
  `Configuration.d4TrialityWeylShort_inv_conj_d4TripleRoot₃`,
  `Configuration.d4TrialityWeylShort_inv_conj_d4TripleRoot₄`,
  `Configuration.d4TrialityWeylShort_inv_conj_d4RootX₅`,
  `Configuration.d4TrialityWeylShort_inv_conj_d4RootX₆`,
  `Configuration.d4TrialityWeylLong_inv_conj_d4RootX₂`,
  `Configuration.d4TrialityWeylLong_inv_conj_d4TripleRoot₃`,
  `Configuration.d4TrialityWeylLong_inv_conj_d4TripleRoot₄`,
  `Configuration.d4TrialityWeylLong_inv_conj_d4RootX₅`,
  `Configuration.d4TrialityWeylLong_inv_conj_d4RootX₆`:
  explicit conjugation actions of `d4TrialityWeylShort` and `d4TrialityWeylLong` on the six
  positive root families.
- `Configuration.d4TripleRoot₀_comm_d4RootX₅`,
  `Configuration.d4TripleRoot₀_comm_d4RootX₆`,
  `Configuration.d4RootX₂_comm_d4TripleRoot₃`,
  `Configuration.d4RootX₂_comm_d4TripleRoot₄`,
  `Configuration.d4RootX₂_comm_d4RootX₆`,
  `Configuration.d4RootX₂_mul_d4RootX₅_mul_neg`,
  `Configuration.d4TripleRoot₀_mul_d4TripleRoot₄_mul_neg`,
  `Configuration.d4TripleRoot₀_mul_d4TripleRoot₃_mul_neg`,
  `Configuration.d4TripleRoot₀_mul_d4RootX₂_mul_neg`:
  exact Chevalley commutation and commutator formulas for the `³D₄` folding.
-/

public section

namespace Configuration

open TauCeti TauCeti.D4Tripled TauCeti.MinusculeWeightTable
open TauCeti.DynkinType (D cartanMatrix_D d4TripledWeight d4TripledReflection
  d4TripledReflection_apply_apply weightDegree_cartanMatrix_row)
open Matrix Matrix.GeneralLinearGroup

section D4RootMatrices

private abbrev D4Col := Fin 24 → Option (Fin 24 × ℤ)

private def rootCol (f : D4Col) : Matrix (Fin 24) (Fin 24) ℤ :=
  Matrix.of fun a b ↦ match f b with
    | some (a', c) => if a = a' then c else 0
    | none => 0

private def raisingCol (i : Fin 4) : D4Col := fun b ↦
  if d4TripledWeight b i = -1 then some (d4TripledReflection i b, 1) else none

private def conjColInv (j : Fin 4) (f : D4Col) : D4Col := fun b ↦
  (f (d4TripledReflection j b)).map fun (a, c) ↦
    (d4TripledReflection j a,
      c * (if d4TripledWeight b j = 1 then -1 else 1) *
        (if d4TripledWeight a j = -1 then -1 else 1))

private def composeCol (f g : D4Col) : D4Col := fun b ↦
  (g b).bind fun (m, c₁) ↦ (f m).map fun (a, c₂) ↦ (a, c₂ * c₁)

private def negCol (f : D4Col) : D4Col := fun b ↦
  (f b).map fun (a, c) ↦ (a, -c)

private def disjointSubCol (f g : D4Col) : D4Col := fun b ↦
  match f b with
  | some x => some x
  | none => negCol g b

private def eqCol (f g : D4Col) : Bool :=
  (List.finRange 24).all fun b ↦ f b == g b

private def commutesCol (f g : D4Col) : Bool :=
  eqCol (composeCol f g) (composeCol g f)

private def commRelCol (f g h : D4Col) : Bool :=
  (List.finRange 24).all fun b ↦
    (composeCol f f b).isNone &&
    (composeCol g g b).isNone &&
    (composeCol f (composeCol g f) b).isNone &&
    (composeCol g (composeCol f g) b).isNone &&
    ((composeCol f g b).isNone || (composeCol g f b).isNone) &&
    (disjointSubCol (composeCol f g) (composeCol g f) b == h b)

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

private lemma map_rootCol_sub (A : Type*) [CommRing A] {M N : Matrix (Fin 24) (Fin 24) ℤ} :
    (M - N).map (Int.cast : ℤ → A) = M.map (Int.cast : ℤ → A) - N.map (Int.cast : ℤ → A) := by
  ext i j
  simp

private lemma rootCol_raisingCol (i : Fin 4) : rootCol (raisingCol i) = raisingMatrix i := by
  ext a b
  rw [D4Tripled.raisingMatrix_apply]
  simp only [rootCol, raisingCol, Matrix.of_apply]
  by_cases hw : d4TripledWeight b i = -1
  · by_cases ha : a = d4TripledReflection i b <;> simp [hw, ha]
  · simp [hw]

private lemma rootCol_negCol (f : D4Col) : rootCol (negCol f) = -rootCol f := by
  ext a b
  simp only [rootCol, negCol, Matrix.neg_apply, Matrix.of_apply]
  cases hfb : f b with
  | none => simp
  | some p =>
    rcases p with ⟨a', c⟩
    dsimp only
    by_cases h : a = a' <;> simp [h]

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

private lemma rootCol_compose_eq_zero {f g : D4Col}
    (h : (List.finRange 24).all (fun b ↦ (composeCol f g b).isNone) = true) :
    rootCol f * rootCol g = 0 := by
  rw [rootCol_mul]
  ext a b
  have hb := (List.all_eq_true.mp h) b (List.mem_finRange b)
  simp only [Option.isNone_iff_eq_none] at hb
  simp [rootCol, hb]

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

private lemma simpleWeylMatrix_mul_conjColInv (j : Fin 4) (f : D4Col) :
    weightTable.simpleWeylMatrix j ℤ * rootCol (conjColInv j f) =
      rootCol f * weightTable.simpleWeylMatrix j ℤ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (d4TripledReflection j a),
    Finset.sum_eq_single (d4TripledReflection j b)]
  · rw [simpleWeylMatrix_entry, simpleWeylMatrix_entry]
    have ha : d4TripledReflection j (d4TripledReflection j a) = a :=
      d4TripledReflection_apply_apply j a
    have hw : d4TripledWeight (d4TripledReflection j a) j = -d4TripledWeight a j := by
      rw [← weightTable_weight, ← weightTable_reflection]
      exact weightTable.weight_reflection_self j a
    rw [ha, hw]
    simp only [↓reduceIte, neg_eq_iff_eq_neg, rootCol, conjColInv, Matrix.of_apply]
    cases hf : f (d4TripledReflection j b) with
    | none => simp
    | some p =>
      rcases p with ⟨x, c⟩
      dsimp only
      have hrefl : (d4TripledReflection j a = d4TripledReflection j x) ↔ a = x :=
        ⟨fun h ↦ (d4TripledReflection j).injective h, fun h ↦ congrArg _ h⟩
      by_cases hax : a = x
      · subst hax
        simp only [Option.map_some, ↓reduceIte]
        split_ifs <;> ring
      · have hneq : d4TripledReflection j a ≠ d4TripledReflection j x := by
          rwa [ne_eq, hrefl]
        simp [Option.map_some, hneq, hax]
  · intro m _ hm
    rw [simpleWeylMatrix_entry]
    simp [hm]
  · intro hm
    exact absurd (Finset.mem_univ _) hm
  · intro m _ hm
    rw [simpleWeylMatrix_entry]
    have hneq : a ≠ d4TripledReflection j m := fun heq ↦
      hm (by rw [heq, d4TripledReflection_apply_apply])
    simp [hneq]
  · intro hm
    exact absurd (Finset.mem_univ _) hm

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

private lemma simpleWeylPoint_inv_conj_add_rootCol (j : Fin 4) (f : D4Col) {A : Type*}
    [CommRing A] (t : A) (g : GL (Fin 24) A)
    (hg : (g : Matrix (Fin 24) (Fin 24) A) = 1 + t • (rootCol f).map (Int.cast : ℤ → A)) :
    (((simpleWeylPoint j A : GL (Fin 24) A)⁻¹ * g * simpleWeylPoint j A : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol (conjColInv j f)).map (Int.cast : ℤ → A) := by
  have hmulℤ := simpleWeylMatrix_mul_conjColInv j f
  have hmulA : weightTable.simpleWeylMatrix j A * (rootCol (conjColInv j f)).map Int.cast =
      (rootCol f).map Int.cast * weightTable.simpleWeylMatrix j A := by
    rw [← weightTable.map_simpleWeylMatrix (Int.castRingHom A) j, coe_intCastRingHom,
      ← map_rootCol_mul, hmulℤ, map_rootCol_mul]
  set S : GL (Fin 24) A := (simpleWeylPoint j A : GL (Fin 24) A)
  have hSM : (S : Matrix (Fin 24) (Fin 24) A) = weightTable.simpleWeylMatrix j A :=
    coe_simpleWeylPoint_eq_simpleWeylMatrix j A
  have hinv : ((S⁻¹ : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) *
      (S : Matrix (Fin 24) (Fin 24) A) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hconjM : ((S⁻¹ : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) *
      (rootCol f).map Int.cast * (S : Matrix (Fin 24) (Fin 24) A) =
      (rootCol (conjColInv j f)).map Int.cast := by
    rw [hSM, mul_assoc, ← hmulA, ← mul_assoc, ← hSM, hinv, one_mul]
  rw [Units.val_mul, Units.val_mul, hg]
  calc
    ((S⁻¹ : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) *
        (1 + t • (rootCol f).map Int.cast) * (S : Matrix (Fin 24) (Fin 24) A)
      = ((S⁻¹ : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) * (S : Matrix (Fin 24) (Fin 24) A) +
          t • (((S⁻¹ : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) *
            (rootCol f).map Int.cast * (S : Matrix (Fin 24) (Fin 24) A)) := by
        simp [mul_add, add_mul]
    _ = 1 + t • (rootCol (conjColInv j f)).map Int.cast := by
        rw [hinv, hconjM]

private lemma commRelCol_matrix_eq {f g h : D4Col} (hrel : commRelCol f g h = true) :
    rootCol f * rootCol f = 0 ∧ rootCol g * rootCol g = 0 ∧
    rootCol f * (rootCol g * rootCol f) = 0 ∧ rootCol g * (rootCol f * rootCol g) = 0 ∧
    rootCol f * rootCol g - rootCol g * rootCol f = rootCol h := by
  have hall := fun b ↦ (List.all_eq_true.mp hrel) b (List.mem_finRange b)
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hall
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply rootCol_compose_eq_zero
    rw [List.all_eq_true]; intro b _; exact (hall b).1.1.1.1.1
  · apply rootCol_compose_eq_zero
    rw [List.all_eq_true]; intro b _; exact (hall b).1.1.1.1.2
  · rw [rootCol_mul]; apply rootCol_compose_eq_zero
    rw [List.all_eq_true]; intro b _; exact (hall b).1.1.1.2
  · rw [rootCol_mul]; apply rootCol_compose_eq_zero
    rw [List.all_eq_true]; intro b _; exact (hall b).1.1.2
  · rw [rootCol_mul, rootCol_mul]
    ext a b
    rw [Matrix.sub_apply]
    have hdisj := (hall b).1.2
    have heq := (hall b).2
    simp only [Option.isNone_iff_eq_none] at hdisj
    simp only [rootCol, disjointSubCol, negCol, Matrix.of_apply] at heq ⊢
    rw [← heq]
    rcases hdisj with hfg | hgf
    · simp only [hfg]
      cases hgb : composeCol g f b with
      | none => simp
      | some p =>
        rcases p with ⟨a', c⟩
        dsimp only
        by_cases h' : a = a' <;> simp [h']
    · simp only [hgf]
      cases hfb : composeCol f g b with
      | none => simp
      | some p =>
        rcases p with ⟨a', c⟩
        dsimp only
        by_cases h' : a = a' <;> simp [h']

private lemma one_add_smul_commutator {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}
    [CommRing A] {X Y Z : Matrix n n A}
    (hX : X * X = 0) (hY : Y * Y = 0)
    (hXYX : X * (Y * X) = 0) (hYXY : Y * (X * Y) = 0) (hZ : X * Y - Y * X = Z)
    (t u : A) :
    (1 + t • X) * (1 + u • Y) * (1 - t • X) = (1 + u • Y) * (1 + (t * u) • Z) := by
  have hYZ : Y * Z = 0 := by
    rw [← hZ, mul_sub, hYXY, ← mul_assoc, hY, zero_mul, sub_zero]
  have h1 : (1 + t • X) * (1 + u • Y) = 1 + t • X + u • Y + (t * u) • (X * Y) := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_smul, mul_comm u t]
    abel
  have h2 : (1 + t • X + u • Y + (t * u) • (X * Y)) * (1 - t • X) =
      1 + u • Y + (t * u) • (X * Y - Y * X) := by
    simp only [mul_sub, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_smul, smul_sub]
    rw [hX, mul_assoc X Y X, hXYX, smul_zero, smul_zero]
    abel
  have h3 : (1 + u • Y) * (1 + (t * u) • Z) =
      1 + u • Y + (t * u) • Z + (u * (t * u)) • (Y * Z) := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
      smul_add, smul_smul, mul_comm u (t * u)]
    abel
  rw [h1, h2, hZ, h3, hYZ, smul_zero, add_zero]

private def rootVec (c₀ c₁ c₂ c₃ : ℤ) : Fin 4 → ℤ := fun k ↦
  c₀ * CartanMatrix.D 4 0 k + c₁ * CartanMatrix.D 4 1 k +
  c₂ * CartanMatrix.D 4 2 k + c₃ * CartanMatrix.D 4 3 k

private def hasPosShift (f : D4Col) (c₀ c₁ c₂ c₃ : ℤ) : Bool :=
  (List.finRange 24).all fun b ↦
    match f b with
    | none => true
    | some (a, _) => (List.finRange 4).all fun k ↦
        d4TripledWeight a k - d4TripledWeight b k == rootVec c₀ c₁ c₂ c₃ k

private lemma weightDegree_rootVec {c₀ c₁ c₂ c₃ : ℤ} :
    (D 4).weightDegree (by decide) (fun k : Fin (D 4).rank ↦
        rootVec c₀ c₁ c₂ c₃ (Fin.cast (by decide) k)) =
      ((c₀ + c₁ + c₂ + c₃ : ℤ) : ℚ) := by
  have hrow (i : Fin (D 4).rank) (c : ℤ) :
      (D 4).weightDegree (by decide) (fun j ↦ c * (D 4).cartanMatrix i j) = (c : ℚ) := by
    have hv : (fun j ↦ c * (D 4).cartanMatrix i j) =
        c • (fun j ↦ (D 4).cartanMatrix i j) := by
      ext j
      exact (zsmul_eq_mul ((D 4).cartanMatrix i j) c).symm
    rw [hv, map_zsmul, weightDegree_cartanMatrix_row, zsmul_eq_mul, mul_one]
  have heq : (fun k : Fin (D 4).rank ↦ rootVec c₀ c₁ c₂ c₃ (Fin.cast (by decide) k)) =
      (fun k ↦ c₀ * (D 4).cartanMatrix ⟨0, by decide⟩ k) +
      (fun k ↦ c₁ * (D 4).cartanMatrix ⟨1, by decide⟩ k) +
      (fun k ↦ c₂ * (D 4).cartanMatrix ⟨2, by decide⟩ k) +
      (fun k ↦ c₃ * (D 4).cartanMatrix ⟨3, by decide⟩ k) := by
    ext k
    simp only [Pi.add_apply, cartanMatrix_D, rootVec]
    rfl
  rw [heq, map_add, map_add, map_add, hrow, hrow, hrow, hrow]
  push_cast
  ring

private lemma isUpperUnitriangular_reindexGL_of_hasPosShift {f : D4Col} (c₀ c₁ c₂ c₃ : ℤ)
    (hshift : hasPosShift f c₀ c₁ c₂ c₃ = true) (hc : 0 < c₀ + c₁ + c₂ + c₃)
    {A : Type*} [CommRing A] (t : A) (g : GL (Fin 24) A)
    (hg : (g : Matrix (Fin 24) (Fin 24) A) = 1 + t • (rootCol f).map (Int.cast : ℤ → A)) :
    Generated.Positive.weightOrderEquiv.reindexGL A g ∈ upperUnitriangularGroup (Fin 24) A := by
  rw [UpperUnitriangularGroup.mem_iff]
  have hcoe (i j : Fin 24) :
      ((Generated.Positive.weightOrderEquiv.reindexGL A g : GL (Fin 24) A) :
          Matrix (Fin 24) (Fin 24) A) i j =
        (if i = j then 1 else 0) +
          t * (rootCol f (Generated.Positive.weightOrderEquiv.symm i)
            (Generated.Positive.weightOrderEquiv.symm j) : A) := by
    rw [Equiv.coe_reindexGL, Matrix.submatrix_apply, hg]
    simp [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
      Generated.Positive.weightOrderEquiv.symm.injective.eq_iff]
  have hlt : ∀ a b : Fin 24, f b = some (a, (f b).getD (0, 0) |>.2) →
      Generated.Positive.weightOrderEquiv a < Generated.Positive.weightOrderEquiv b := by
    intro a b hfb
    have hball := (List.all_eq_true.mp hshift) b (List.mem_finRange b)
    rw [hfb] at hball
    dsimp only at hball
    have hdiff : d4TripledWeight a - d4TripledWeight b = rootVec c₀ c₁ c₂ c₃ := by
      ext k
      have hk := (List.all_eq_true.mp hball) k (List.mem_finRange k)
      exact beq_iff_eq.mp hk
    have haeq : d4TripledWeight a = d4TripledWeight b + rootVec c₀ c₁ c₂ c₃ :=
      eq_add_of_sub_eq' hdiff
    have hdeg : (D 4).weightDegree (by decide) (fun k : Fin (D 4).rank ↦
          d4TripledWeight b (Fin.cast (by decide) k)) <
        (D 4).weightDegree (by decide) (fun k : Fin (D 4).rank ↦
          d4TripledWeight a (Fin.cast (by decide) k)) := by
      have haeq' : (fun k : Fin (D 4).rank ↦ d4TripledWeight a (Fin.cast (by decide) k)) =
          (fun k : Fin (D 4).rank ↦ d4TripledWeight b (Fin.cast (by decide) k)) +
            (fun k : Fin (D 4).rank ↦ rootVec c₀ c₁ c₂ c₃ (Fin.cast (by decide) k)) := by
        ext k
        exact congrFun haeq (Fin.cast (by decide) k)
      rw [haeq', map_add, weightDegree_rootVec]
      have hpos : (0 : ℚ) < ((c₀ + c₁ + c₂ + c₃ : ℤ) : ℚ) := by exact_mod_cast hc
      linarith
    rw [Generated.Positive.weightOrderEquiv_def]
    exact UniversalEnvelopingAlgebra.orderedWeightIndexEquiv_lt_of_degree_lt _ _ hdeg
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hij' : i ≠ j := hij.ne'
    rw [hcoe i j]
    simp only [hij', ↓reduceIte]
    have hzero : rootCol f (Generated.Positive.weightOrderEquiv.symm i)
        (Generated.Positive.weightOrderEquiv.symm j) = 0 := by
      simp only [rootCol, Matrix.of_apply]
      cases hfb : f (Generated.Positive.weightOrderEquiv.symm j) with
      | none => rfl
      | some p =>
        rcases p with ⟨a, c⟩
        have hltij := hlt a (Generated.Positive.weightOrderEquiv.symm j) (by simp [hfb])
        simp only [Equiv.apply_symm_apply] at hltij
        have hne : Generated.Positive.weightOrderEquiv.symm i ≠ a := by
          intro heq
          have hi : i = Generated.Positive.weightOrderEquiv a := by
            rw [← Equiv.apply_symm_apply Generated.Positive.weightOrderEquiv i, heq]
          exact absurd (hi ▸ hltij) (not_lt_of_gt hij)
        simp [hne]
    rw [hzero, Int.cast_zero, mul_zero, zero_add]
  · rw [hcoe i i]
    simp only [↓reduceIte]
    have hzero : rootCol f (Generated.Positive.weightOrderEquiv.symm i)
        (Generated.Positive.weightOrderEquiv.symm i) = 0 := by
      simp only [rootCol, Matrix.of_apply]
      cases hfb : f (Generated.Positive.weightOrderEquiv.symm i) with
      | none => rfl
      | some p =>
        rcases p with ⟨a, c⟩
        have hlti := hlt a (Generated.Positive.weightOrderEquiv.symm i) (by simp [hfb])
        simp only [Equiv.apply_symm_apply] at hlti
        have hne : Generated.Positive.weightOrderEquiv.symm i ≠ a := fun heq ↦ by
          have hia : i = Generated.Positive.weightOrderEquiv a := by
            rw [← Equiv.apply_symm_apply Generated.Positive.weightOrderEquiv i, heq]
          exact hlti.ne hia.symm
        simp [hne]
    rw [hzero, Int.cast_zero, mul_zero, add_zero]

private def colOfList (xs : List (ℕ × (Fin 24 × ℤ))) : D4Col := fun b ↦
  (xs.find? (fun p ↦ p.1 == b.1)).map (·.2)

private def f₀ : D4Col :=
  colOfList [(1, 0, 1), (7, 6, 1), (11, 10, 1), (13, 12, 1), (19, 18, 1), (21, 20, 1)]

private def f₁ : D4Col :=
  colOfList [(2, 1, 1), (6, 5, 1), (10, 9, 1), (14, 13, 1), (18, 17, 1), (22, 21, 1)]

private def f₂ : D4Col :=
  colOfList [(3, 2, 1), (5, 4, 1), (9, 8, 1), (15, 14, 1), (20, 18, 1), (21, 19, 1)]

private def f₃ : D4Col :=
  colOfList [(4, 2, 1), (5, 3, 1), (12, 10, 1), (13, 11, 1), (17, 16, 1), (23, 22, 1)]

private def f₀₁ : D4Col :=
  colOfList [(2, 0, 1), (7, 5, -1), (11, 9, -1), (14, 12, 1), (19, 17, -1), (22, 20, 1)]

private def f₂₁ : D4Col :=
  colOfList [(3, 1, -1), (6, 4, 1), (10, 8, 1), (15, 13, -1), (20, 17, -1), (22, 19, 1)]

private def f₃₁ : D4Col :=
  colOfList [(4, 1, -1), (6, 3, 1), (12, 9, -1), (14, 11, 1), (18, 16, 1), (23, 21, -1)]

private def f₁₂₃ : D4Col :=
  colOfList [(5, 1, 1), (6, 2, 1), (12, 8, -1), (15, 11, -1), (20, 16, -1), (23, 19, -1)]

private def f₁₃₀ : D4Col :=
  colOfList [(4, 0, -1), (7, 3, -1), (13, 9, 1), (14, 10, 1), (19, 16, -1), (23, 20, -1)]

private def f₁₀₂ : D4Col :=
  colOfList [(3, 0, -1), (7, 4, -1), (11, 8, -1), (15, 12, -1), (21, 17, 1), (22, 18, 1)]

private def f₀₁₂₃ : D4Col :=
  colOfList [(5, 0, -1), (7, 2, 1), (13, 8, -1), (15, 10, 1), (21, 16, -1), (23, 18, 1)]

private def f₀₁₁₂₃ : D4Col :=
  colOfList [(6, 0, -1), (7, 1, -1), (14, 8, -1), (15, 9, -1), (22, 16, -1), (23, 17, -1)]

private lemma eqCol_raising :
    eqCol (raisingCol 0) f₀ = true ∧ eqCol (raisingCol 1) f₁ = true ∧
    eqCol (raisingCol 2) f₂ = true ∧ eqCol (raisingCol 3) f₃ = true := by
  decide +kernel

end D4RootMatrices

section RootMaps

private noncomputable def conjAut {G : Type*} [Group G] (n : G) : G →* G :=
  (MulAut.conj n⁻¹).toMonoidHom

private lemma conjAut_apply {G : Type*} [Group G] (n x : G) :
    conjAut n x = n⁻¹ * x * n := by
  change (MulAut.conj n⁻¹) x = _
  rw [MulAut.conj_apply, inv_inv]

private noncomputable def x₀ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  rootSubgroupPoints (.inl 0) A

private noncomputable def x₁ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  rootSubgroupPoints (.inl 1) A

private noncomputable def x₂ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  rootSubgroupPoints (.inl 2) A

private noncomputable def x₃ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  rootSubgroupPoints (.inl 3) A

private noncomputable def x₀₁ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylShort A)).comp (x₀ A)

private noncomputable def x₂₁ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylShort A)).comp (x₂ A)

private noncomputable def x₃₁ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylShort A)).comp (x₃ A)

private noncomputable def x₁₂₃ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylLong A)).comp (x₀₁ A)

private noncomputable def x₁₃₀ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylLong A)).comp (x₂₁ A)

private noncomputable def x₁₀₂ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylLong A)).comp (x₃₁ A)

private noncomputable def x₀₁₂₃ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylLong A)).comp (x₁ A)

private noncomputable def x₀₁₁₂₃ (A : Type*) [CommRing A] : Multiplicative A →* points A :=
  (conjAut (d4TrialityWeylShort A)).comp (x₀₁₂₃ A)

private lemma coe_xRoot_of_eq (i : Fin 4) (f : D4Col) (h : eqCol (raisingCol i) f = true)
    (A : Type*) [CommRing A] (t : A) :
    ((rootSubgroupPoints (.inl i) A (Multiplicative.ofAdd t) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A) := by
  rw [coe_rootSubgroupPoints_inl, toAdd_ofAdd, ← rootCol_raisingCol, eqCol_true h]

private lemma coe_conj_simple (j : Fin 4) {f g : D4Col} (h : eqCol (conjColInv j f) g = true)
    (A : Type*) [CommRing A] (t : A) (x : points A)
    (hx : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A)) :
    ((((simpleWeylPoint j A)⁻¹ * x * simpleWeylPoint j A : points A) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol g).map (Int.cast : ℤ → A) := by
  have hcoe := simpleWeylPoint_inv_conj_add_rootCol j f t (x : GL (Fin 24) A) hx
  rw [← eqCol_true h]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using hcoe

private lemma coe_conj_n1 {f g₃ : D4Col} (g₁ g₂ : D4Col)
    (h1 : eqCol (conjColInv 0 f) g₁ = true)
    (h2 : eqCol (conjColInv 2 g₁) g₂ = true)
    (h3 : eqCol (conjColInv 3 g₂) g₃ = true)
    (A : Type*) [CommRing A] (t : A) (x : points A)
    (hx : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A)) :
    ((((d4TrialityWeylLong A)⁻¹ * x * d4TrialityWeylLong A : points A) : GL (Fin 24) A) :
        Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol g₃).map (Int.cast : ℤ → A) := by
  have hstep1 := coe_conj_simple 0 h1 A t x hx
  have hstep2 := coe_conj_simple 2 h2 A t _ hstep1
  have hstep3 := coe_conj_simple 3 h3 A t _ hstep2
  have heq : (d4TrialityWeylLong A)⁻¹ * x * d4TrialityWeylLong A =
      (simpleWeylPoint 3 A)⁻¹ * ((simpleWeylPoint 2 A)⁻¹ *
        ((simpleWeylPoint 0 A)⁻¹ * x * simpleWeylPoint 0 A) *
        simpleWeylPoint 2 A) * simpleWeylPoint 3 A := by
    simp only [d4TrialityWeylLong_def]
    group
  rw [heq]
  exact hstep3

private lemma coe_x₀ (A : Type*) [CommRing A] (t : A) :
    ((x₀ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₀).map (Int.cast : ℤ → A) :=
  coe_xRoot_of_eq 0 f₀ eqCol_raising.1 A t

private lemma coe_x₁ (A : Type*) [CommRing A] (t : A) :
    ((x₁ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₁).map (Int.cast : ℤ → A) :=
  coe_xRoot_of_eq 1 f₁ eqCol_raising.2.1 A t

private lemma coe_x₂ (A : Type*) [CommRing A] (t : A) :
    ((x₂ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₂).map (Int.cast : ℤ → A) :=
  coe_xRoot_of_eq 2 f₂ eqCol_raising.2.2.1 A t

private lemma coe_x₃ (A : Type*) [CommRing A] (t : A) :
    ((x₃ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₃).map (Int.cast : ℤ → A) :=
  coe_xRoot_of_eq 3 f₃ eqCol_raising.2.2.2 A t

private lemma coe_x₀₁ (A : Type*) [CommRing A] (t : A) :
    ((x₀₁ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₀₁).map (Int.cast : ℤ → A) := by
  simpa only [x₀₁, MonoidHom.comp_apply, conjAut_apply, d4TrialityWeylShort_def] using
    coe_conj_simple 1 (by decide +kernel) A t _ (coe_x₀ A t)

private lemma coe_x₂₁ (A : Type*) [CommRing A] (t : A) :
    ((x₂₁ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₂₁).map (Int.cast : ℤ → A) := by
  simpa only [x₂₁, MonoidHom.comp_apply, conjAut_apply, d4TrialityWeylShort_def] using
    coe_conj_simple 1 (by decide +kernel) A t _ (coe_x₂ A t)

private lemma coe_x₃₁ (A : Type*) [CommRing A] (t : A) :
    ((x₃₁ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₃₁).map (Int.cast : ℤ → A) := by
  simpa only [x₃₁, MonoidHom.comp_apply, conjAut_apply, d4TrialityWeylShort_def] using
    coe_conj_simple 1 (by decide +kernel) A t _ (coe_x₃ A t)

private lemma coe_x₁₂₃ (A : Type*) [CommRing A] (t : A) :
    ((x₁₂₃ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₁₂₃).map (Int.cast : ℤ → A) := by
  simpa only [x₁₂₃, MonoidHom.comp_apply, conjAut_apply] using
    coe_conj_n1 f₁ (negCol f₂₁)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) A t _ (coe_x₀₁ A t)

private lemma coe_x₁₃₀ (A : Type*) [CommRing A] (t : A) :
    ((x₁₃₀ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₁₃₀).map (Int.cast : ℤ → A) := by
  simpa only [x₁₃₀, MonoidHom.comp_apply, conjAut_apply] using
    coe_conj_n1 (negCol f₁₀₂) (negCol f₀₁)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) A t _ (coe_x₂₁ A t)

private lemma coe_x₁₀₂ (A : Type*) [CommRing A] (t : A) :
    ((x₁₀₂ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₁₀₂).map (Int.cast : ℤ → A) := by
  simpa only [x₁₀₂, MonoidHom.comp_apply, conjAut_apply] using
    coe_conj_n1 (negCol f₁₃₀) (negCol f₀₁₂₃)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) A t _ (coe_x₃₁ A t)

private lemma coe_x₀₁₂₃ (A : Type*) [CommRing A] (t : A) :
    ((x₀₁₂₃ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₀₁₂₃).map (Int.cast : ℤ → A) := by
  simpa only [x₀₁₂₃, MonoidHom.comp_apply, conjAut_apply] using
    coe_conj_n1 (negCol f₀₁) f₁₀₂
      (by decide +kernel) (by decide +kernel) (by decide +kernel) A t _ (coe_x₁ A t)

private lemma coe_x₀₁₁₂₃ (A : Type*) [CommRing A] (t : A) :
    ((x₀₁₁₂₃ A (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f₀₁₁₂₃).map (Int.cast : ℤ → A) := by
  simpa only [x₀₁₁₂₃, MonoidHom.comp_apply, conjAut_apply, d4TrialityWeylShort_def] using
    coe_conj_simple 1 (by decide +kernel) A t _ (coe_x₀₁₂₃ A t)

private lemma points_eq_of_matrix_eq {A : Type*} [CommRing A] {x y : points A}
    (h : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      ((y : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A)) : x = y :=
  Subtype.ext (Units.ext h)

private lemma comm_of_commutesCol {A : Type*} [CommRing A]
    (x y : Multiplicative A →* points A) {f g : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hcomm : commutesCol f g = true) (t s : A) :
    x (Multiplicative.ofAdd t) * y (Multiplicative.ofAdd s) =
      y (Multiplicative.ofAdd s) * x (Multiplicative.ofAdd t) := by
  apply points_eq_of_matrix_eq
  have hcol : rootCol f * rootCol g = rootCol g * rootCol f := rootCol_comm hcomm
  have hcolA : (rootCol f).map (Int.cast : ℤ → A) * (rootCol g).map (Int.cast : ℤ → A) =
      (rootCol g).map (Int.cast : ℤ → A) * (rootCol f).map (Int.cast : ℤ → A) := by
    rw [← map_rootCol_mul, hcol, map_rootCol_mul]
  simp only [Subgroup.coe_mul, Units.val_mul, hx, hy]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
    smul_smul, hcolA]
  rw [mul_comm t s]
  abel

private lemma commRel_of_commRelCol {A : Type*} [CommRing A]
    (x y z : Multiplicative A →* points A) {f g h : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hz : ∀ w, ((z (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol h).map (Int.cast : ℤ → A))
    (hrel : commRelCol f g h = true) (t s : A) :
    x (Multiplicative.ofAdd t) * y (Multiplicative.ofAdd s) * x (Multiplicative.ofAdd (-t)) =
      y (Multiplicative.ofAdd s) * z (Multiplicative.ofAdd (t * s)) := by
  apply points_eq_of_matrix_eq
  obtain ⟨h1, h2, h3, h4, h5⟩ := commRelCol_matrix_eq hrel
  have hm (M N : Matrix (Fin 24) (Fin 24) ℤ) (hMN : M * N = 0) :
      M.map (Int.cast : ℤ → A) * N.map (Int.cast : ℤ → A) = 0 := by
    rw [← map_rootCol_mul, hMN]
    ext i j
    simp
  have h5A : (rootCol f).map (Int.cast : ℤ → A) * (rootCol g).map (Int.cast : ℤ → A) -
      (rootCol g).map (Int.cast : ℤ → A) * (rootCol f).map (Int.cast : ℤ → A) =
      (rootCol h).map (Int.cast : ℤ → A) := by
    rw [← map_rootCol_mul, ← map_rootCol_mul, ← map_rootCol_sub, h5]
  have hX := hm _ _ h1
  have hY := hm _ _ h2
  have hXYX : (rootCol f).map (Int.cast : ℤ → A) *
      ((rootCol g).map (Int.cast : ℤ → A) * (rootCol f).map (Int.cast : ℤ → A)) = 0 := by
    rw [← map_rootCol_mul, ← map_rootCol_mul, h3]
    ext i j
    simp
  have hYXY : (rootCol g).map (Int.cast : ℤ → A) *
      ((rootCol f).map (Int.cast : ℤ → A) * (rootCol g).map (Int.cast : ℤ → A)) = 0 := by
    rw [← map_rootCol_mul, ← map_rootCol_mul, h4]
    ext i j
    simp
  have hcalc := one_add_smul_commutator hX hY hXYX hYXY h5A t s
  have hneg : 1 + (-t) • (rootCol f).map (Int.cast : ℤ → A) =
      1 - t • (rootCol f).map (Int.cast : ℤ → A) := by
    rw [neg_smul, sub_eq_add_neg]
  simp only [Subgroup.coe_mul, Units.val_mul, hx, hy, hz, hneg]
  exact hcalc

private def mulNegHom (A : Type*) [AddCommGroup A] : Multiplicative A →* Multiplicative A where
  toFun a := Multiplicative.ofAdd (-Multiplicative.toAdd a)
  map_one' := by simp
  map_mul' a b := by
    change Multiplicative.ofAdd (-Multiplicative.toAdd (a * b)) =
      Multiplicative.ofAdd (-Multiplicative.toAdd a) *
        Multiplicative.ofAdd (-Multiplicative.toAdd b)
    rw [toAdd_mul, neg_add, ofAdd_add]

private lemma commRel_neg_of_commRelCol {A : Type*} [CommRing A]
    (x y z : Multiplicative A →* points A) {f g h : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hz : ∀ w, ((z (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol h).map (Int.cast : ℤ → A))
    (hrel : commRelCol f g (negCol h) = true) (t s : A) :
    x (Multiplicative.ofAdd t) * y (Multiplicative.ofAdd s) * x (Multiplicative.ofAdd (-t)) =
      y (Multiplicative.ofAdd s) * z (Multiplicative.ofAdd (-(t * s))) := by
  have hz' : ∀ w, (((z.comp (mulNegHom A) : Multiplicative A →* points A)
        (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol (negCol h)).map (Int.cast : ℤ → A) := by
    intro w
    rw [rootCol_negCol]
    simpa [mulNegHom, Matrix.map_neg, smul_neg, neg_smul] using hz (-w)
  exact commRel_of_commRelCol x y (z.comp (mulNegHom A)) hx hy hz' hrel t s

private lemma commRel_swap_of_commRelCol {A : Type*} [CommRing A]
    (x y z : Multiplicative A →* points A) {f g h : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hz : ∀ w, ((z (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol h).map (Int.cast : ℤ → A))
    (hrel : commRelCol f g (negCol h) = true) (a b : A) :
    y (Multiplicative.ofAdd b) * x (Multiplicative.ofAdd a) =
      x (Multiplicative.ofAdd a) * y (Multiplicative.ofAdd b) *
        z (Multiplicative.ofAdd (a * b)) := by
  have h1 : x (Multiplicative.ofAdd (-a)) * y (Multiplicative.ofAdd b) *
      x (Multiplicative.ofAdd a) =
      y (Multiplicative.ofAdd b) * z (Multiplicative.ofAdd (a * b)) := by
    simpa [← neg_mul, neg_neg] using
      commRel_neg_of_commRelCol x y z hx hy hz hrel (-a) b
  have hxinv : x (Multiplicative.ofAdd a) * x (Multiplicative.ofAdd (-a)) = 1 := by
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]
  calc y (Multiplicative.ofAdd b) * x (Multiplicative.ofAdd a)
      = x (Multiplicative.ofAdd a) *
          (x (Multiplicative.ofAdd (-a)) * y (Multiplicative.ofAdd b) *
            x (Multiplicative.ofAdd a)) := by
        rw [← mul_assoc, ← mul_assoc, hxinv, one_mul]
    _ = x (Multiplicative.ofAdd a) * y (Multiplicative.ofAdd b) *
          z (Multiplicative.ofAdd (a * b)) := by
        rw [h1, mul_assoc]

private lemma d4TripleRoot₀_eq (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ =
      x₀ A (Multiplicative.ofAdd t₀) * x₂ A (Multiplicative.ofAdd t₁) *
        x₃ A (Multiplicative.ofAdd t₂) :=
  d4TripleRoot₀_def A t₀ t₁ t₂

private lemma d4RootX₂_eq (A : Type*) [CommRing A] (u : A) :
    d4RootX₂ A u = x₁ A (Multiplicative.ofAdd u) :=
  d4RootX₂_def A u

private lemma d4TripleRoot₃_eq (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₃ A t₀ t₁ t₂ =
      x₀₁ A (Multiplicative.ofAdd t₀) * x₂₁ A (Multiplicative.ofAdd t₁) *
        x₃₁ A (Multiplicative.ofAdd t₂) := by
  rw [d4TripleRoot₃_def, d4TripleRoot₀_eq]
  simp only [x₀₁, x₂₁, x₃₁, MonoidHom.comp_apply, conjAut_apply]
  group

private lemma d4TripleRoot₄_eq (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    d4TripleRoot₄ A t₀ t₁ t₂ =
      x₁₂₃ A (Multiplicative.ofAdd t₀) * x₁₃₀ A (Multiplicative.ofAdd t₁) *
        x₁₀₂ A (Multiplicative.ofAdd t₂) := by
  rw [d4TripleRoot₄_def, d4TripleRoot₃_eq]
  simp only [x₁₂₃, x₁₃₀, x₁₀₂, MonoidHom.comp_apply, conjAut_apply]
  group

private lemma d4RootX₅_eq (A : Type*) [CommRing A] (u : A) :
    d4RootX₅ A u = x₀₁₂₃ A (Multiplicative.ofAdd u) := by
  rw [d4RootX₅_def, d4RootX₂_eq]
  simp only [x₀₁₂₃, MonoidHom.comp_apply, conjAut_apply]

private lemma d4RootX₆_eq (A : Type*) [CommRing A] (u : A) :
    d4RootX₆ A u = x₀₁₁₂₃ A (Multiplicative.ofAdd u) := by
  rw [d4RootX₆_def, d4RootX₅_eq]
  simp only [x₀₁₁₂₃, MonoidHom.comp_apply, conjAut_apply]

/-- `d4TripleRoot₃ A t₀ t₁ t₂` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4TripleRoot₃_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (t₀ t₁ t₂ : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4TripleRoot₃ A t₀ t₁ t₂ : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4TripleRoot₃_eq, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact (upperUnitriangularGroup (Fin 24) A).mul_mem
    ((upperUnitriangularGroup (Fin 24) A).mul_mem
      (isUpperUnitriangular_reindexGL_of_hasPosShift 1 1 0 0 (by decide +kernel) (by omega) t₀ _
        (coe_x₀₁ A t₀))
      (isUpperUnitriangular_reindexGL_of_hasPosShift 0 1 1 0 (by decide +kernel) (by omega) t₁ _
        (coe_x₂₁ A t₁)))
    (isUpperUnitriangular_reindexGL_of_hasPosShift 0 1 0 1 (by decide +kernel) (by omega) t₂ _
      (coe_x₃₁ A t₂))

/-- `d4TripleRoot₄ A t₀ t₁ t₂` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4TripleRoot₄_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (t₀ t₁ t₂ : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4TripleRoot₄ A t₀ t₁ t₂ : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4TripleRoot₄_eq, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  exact (upperUnitriangularGroup (Fin 24) A).mul_mem
    ((upperUnitriangularGroup (Fin 24) A).mul_mem
      (isUpperUnitriangular_reindexGL_of_hasPosShift 0 1 1 1 (by decide +kernel) (by omega) t₀ _
        (coe_x₁₂₃ A t₀))
      (isUpperUnitriangular_reindexGL_of_hasPosShift 1 1 0 1 (by decide +kernel) (by omega) t₁ _
        (coe_x₁₃₀ A t₁)))
    (isUpperUnitriangular_reindexGL_of_hasPosShift 1 1 1 0 (by decide +kernel) (by omega) t₂ _
      (coe_x₁₀₂ A t₂))

/-- `d4RootX₅ A u` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4RootX₅_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (u : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4RootX₅ A u : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4RootX₅_eq]
  exact isUpperUnitriangular_reindexGL_of_hasPosShift 1 1 1 1 (by decide +kernel) (by omega) u _
    (coe_x₀₁₂₃ A u)

/-- `d4RootX₆ A u` is upper-unitriangular after reindexing by `weightOrderEquiv`. -/
theorem d4RootX₆_mem_upperUnitriangularGroup {A : Type*} [CommRing A] (u : A) :
    Generated.Positive.weightOrderEquiv.reindexGL A (d4RootX₆ A u : GL (Fin 24) A) ∈
      upperUnitriangularGroup (Fin 24) A := by
  rw [d4RootX₆_eq]
  exact isUpperUnitriangular_reindexGL_of_hasPosShift 1 2 1 1 (by decide +kernel) (by omega) u _
    (coe_x₀₁₁₂₃ A u)

private lemma inv_conj_simple_root {j : Fin 4} {f g : D4Col} (h : eqCol (conjColInv j f) g = true)
    (A : Type*) [CommRing A] (t : A) (x y : points A)
    (hx : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ((y : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol g).map (Int.cast : ℤ → A)) :
    (simpleWeylPoint j A)⁻¹ * x * simpleWeylPoint j A = y := by
  apply points_eq_of_matrix_eq
  rw [coe_conj_simple j h A t x hx, hy]

private lemma inv_conj_n1_root {f g₃ : D4Col} (g₁ g₂ : D4Col)
    (h1 : eqCol (conjColInv 0 f) g₁ = true) (h2 : eqCol (conjColInv 2 g₁) g₂ = true)
    (h3 : eqCol (conjColInv 3 g₂) g₃ = true) (A : Type*) [CommRing A] (t : A) (x y : points A)
    (hx : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ((y : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol g₃).map (Int.cast : ℤ → A)) :
    (d4TrialityWeylLong A)⁻¹ * x * d4TrialityWeylLong A = y := by
  apply points_eq_of_matrix_eq
  rw [coe_conj_n1 g₁ g₂ h1 h2 h3 A t x hx, hy]

/-- Short Weyl conjugation maps `d4TripleRoot₀ A t₀ t₁ t₂` to `d4TripleRoot₃ A t₀ t₁ t₂`. -/
theorem d4TrialityWeylShort_inv_conj_d4TripleRoot₀ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TrialityWeylShort A)⁻¹ * d4TripleRoot₀ A t₀ t₁ t₂ * d4TrialityWeylShort A =
      d4TripleRoot₃ A t₀ t₁ t₂ :=
  (d4TripleRoot₃_def A t₀ t₁ t₂).symm

/-- Short Weyl conjugation maps `d4TripleRoot₃ A t₀ t₁ t₂` to `d4TripleRoot₀ A (-t₀) (-t₁) (-t₂)`.
-/
theorem d4TrialityWeylShort_inv_conj_d4TripleRoot₃ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TrialityWeylShort A)⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * d4TrialityWeylShort A =
      d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) := by
  have hx (x y : points A) (f g : D4Col) (t : A) (h : eqCol (conjColInv 1 f) (negCol g) = true)
      (hxM : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
        1 + t • (rootCol f).map (Int.cast : ℤ → A))
      (hyM : ((y : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
        1 + (-t) • (rootCol g).map (Int.cast : ℤ → A)) :
      (d4TrialityWeylShort A)⁻¹ * x * d4TrialityWeylShort A = y := by
    rw [d4TrialityWeylShort_def]
    apply inv_conj_simple_root h A t x y hxM
    rw [rootCol_negCol, hyM]
    simp [Matrix.map_neg, smul_neg, neg_smul]
  have h0 := hx _ _ f₀₁ f₀ t₀ (by decide +kernel) (coe_x₀₁ A t₀) (coe_x₀ A (-t₀))
  have h2 := hx _ _ f₂₁ f₂ t₁ (by decide +kernel) (coe_x₂₁ A t₁) (coe_x₂ A (-t₁))
  have h3 := hx _ _ f₃₁ f₃ t₂ (by decide +kernel) (coe_x₃₁ A t₂) (coe_x₃ A (-t₂))
  rw [d4TripleRoot₃_eq, d4TripleRoot₀_eq]
  have hmul : (d4TrialityWeylShort A)⁻¹ * (x₀₁ A (Multiplicative.ofAdd t₀) *
        x₂₁ A (Multiplicative.ofAdd t₁) * x₃₁ A (Multiplicative.ofAdd t₂)) *
      d4TrialityWeylShort A =
      ((d4TrialityWeylShort A)⁻¹ * x₀₁ A (Multiplicative.ofAdd t₀) * d4TrialityWeylShort A) *
      ((d4TrialityWeylShort A)⁻¹ * x₂₁ A (Multiplicative.ofAdd t₁) * d4TrialityWeylShort A) *
      ((d4TrialityWeylShort A)⁻¹ * x₃₁ A (Multiplicative.ofAdd t₂) * d4TrialityWeylShort A) := by
    group
  rw [hmul, h0, h2, h3]

/-- Short Weyl conjugation fixes `d4TripleRoot₄`. -/
theorem d4TrialityWeylShort_inv_conj_d4TripleRoot₄ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TrialityWeylShort A)⁻¹ * d4TripleRoot₄ A t₀ t₁ t₂ * d4TrialityWeylShort A =
      d4TripleRoot₄ A t₀ t₁ t₂ := by
  have h0 : (d4TrialityWeylShort A)⁻¹ * x₁₂₃ A (Multiplicative.ofAdd t₀) * d4TrialityWeylShort A =
      x₁₂₃ A (Multiplicative.ofAdd t₀) := by
    rw [d4TrialityWeylShort_def]
    exact inv_conj_simple_root (by decide +kernel) A t₀ _ _ (coe_x₁₂₃ A t₀) (coe_x₁₂₃ A t₀)
  have h2 : (d4TrialityWeylShort A)⁻¹ * x₁₃₀ A (Multiplicative.ofAdd t₁) * d4TrialityWeylShort A =
      x₁₃₀ A (Multiplicative.ofAdd t₁) := by
    rw [d4TrialityWeylShort_def]
    exact inv_conj_simple_root (by decide +kernel) A t₁ _ _ (coe_x₁₃₀ A t₁) (coe_x₁₃₀ A t₁)
  have h3 : (d4TrialityWeylShort A)⁻¹ * x₁₀₂ A (Multiplicative.ofAdd t₂) * d4TrialityWeylShort A =
      x₁₀₂ A (Multiplicative.ofAdd t₂) := by
    rw [d4TrialityWeylShort_def]
    exact inv_conj_simple_root (by decide +kernel) A t₂ _ _ (coe_x₁₀₂ A t₂) (coe_x₁₀₂ A t₂)
  rw [d4TripleRoot₄_eq]
  have hmul : (d4TrialityWeylShort A)⁻¹ * (x₁₂₃ A (Multiplicative.ofAdd t₀) *
        x₁₃₀ A (Multiplicative.ofAdd t₁) * x₁₀₂ A (Multiplicative.ofAdd t₂)) *
      d4TrialityWeylShort A =
      ((d4TrialityWeylShort A)⁻¹ * x₁₂₃ A (Multiplicative.ofAdd t₀) * d4TrialityWeylShort A) *
      ((d4TrialityWeylShort A)⁻¹ * x₁₃₀ A (Multiplicative.ofAdd t₁) * d4TrialityWeylShort A) *
      ((d4TrialityWeylShort A)⁻¹ * x₁₀₂ A (Multiplicative.ofAdd t₂) * d4TrialityWeylShort A) := by
    group
  rw [hmul, h0, h2, h3]

/-- Short Weyl conjugation maps `d4RootX₅ A u` to `d4RootX₆ A u`. -/
theorem d4TrialityWeylShort_inv_conj_d4RootX₅ (A : Type*) [CommRing A] (u : A) :
    (d4TrialityWeylShort A)⁻¹ * d4RootX₅ A u * d4TrialityWeylShort A = d4RootX₆ A u :=
  (d4RootX₆_def A u).symm

/-- Short Weyl conjugation maps `d4RootX₆ A u` to `d4RootX₅ A (-u)`. -/
theorem d4TrialityWeylShort_inv_conj_d4RootX₆ (A : Type*) [CommRing A] (u : A) :
    (d4TrialityWeylShort A)⁻¹ * d4RootX₆ A u * d4TrialityWeylShort A = d4RootX₅ A (-u) := by
  rw [d4TrialityWeylShort_def, d4RootX₆_eq, d4RootX₅_eq]
  apply inv_conj_simple_root (g := negCol f₀₁₂₃) (by decide +kernel) A u _ _ (coe_x₀₁₁₂₃ A u)
  rw [rootCol_negCol, coe_x₀₁₂₃ A (-u)]
  simp [Matrix.map_neg, smul_neg, neg_smul]

/-- Long Weyl conjugation maps `d4RootX₂ A u` to `d4RootX₅ A u`. -/
theorem d4TrialityWeylLong_inv_conj_d4RootX₂ (A : Type*) [CommRing A] (u : A) :
    (d4TrialityWeylLong A)⁻¹ * d4RootX₂ A u * d4TrialityWeylLong A = d4RootX₅ A u :=
  (d4RootX₅_def A u).symm

/-- Long Weyl conjugation maps `d4TripleRoot₃ A t₀ t₁ t₂` to `d4TripleRoot₄ A t₀ t₁ t₂`. -/
theorem d4TrialityWeylLong_inv_conj_d4TripleRoot₃ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TrialityWeylLong A)⁻¹ * d4TripleRoot₃ A t₀ t₁ t₂ * d4TrialityWeylLong A =
      d4TripleRoot₄ A t₀ t₁ t₂ :=
  (d4TripleRoot₄_def A t₀ t₁ t₂).symm

/-- Long Weyl conjugation maps `d4TripleRoot₄ A t₀ t₁ t₂` to `d4TripleRoot₃ A (-t₀) (-t₁) (-t₂)`.
-/
theorem d4TrialityWeylLong_inv_conj_d4TripleRoot₄ (A : Type*) [CommRing A] (t₀ t₁ t₂ : A) :
    (d4TrialityWeylLong A)⁻¹ * d4TripleRoot₄ A t₀ t₁ t₂ * d4TrialityWeylLong A =
      d4TripleRoot₃ A (-t₀) (-t₁) (-t₂) := by
  have hx (x y : points A) (f g₁ g₂ g : D4Col) (t : A)
      (h1 : eqCol (conjColInv 0 f) g₁ = true) (h2 : eqCol (conjColInv 2 g₁) g₂ = true)
      (h3 : eqCol (conjColInv 3 g₂) (negCol g) = true)
      (hxM : ((x : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
        1 + t • (rootCol f).map (Int.cast : ℤ → A))
      (hyM : ((y : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
        1 + (-t) • (rootCol g).map (Int.cast : ℤ → A)) :
      (d4TrialityWeylLong A)⁻¹ * x * d4TrialityWeylLong A = y := by
    apply inv_conj_n1_root g₁ g₂ h1 h2 h3 A t x y hxM
    rw [rootCol_negCol, hyM]
    simp [Matrix.map_neg, smul_neg, neg_smul]
  have h0 := hx _ _ f₁₂₃ f₀₁₂₃ (negCol f₁₃₀) f₀₁ t₀
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coe_x₁₂₃ A t₀) (coe_x₀₁ A (-t₀))
  have h2 := hx _ _ f₁₃₀ f₃₁ (negCol f₁₂₃) f₂₁ t₁
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coe_x₁₃₀ A t₁) (coe_x₂₁ A (-t₁))
  have h3 := hx _ _ f₁₀₂ f₂₁ f₁ f₃₁ t₂
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (coe_x₁₀₂ A t₂) (coe_x₃₁ A (-t₂))
  rw [d4TripleRoot₄_eq, d4TripleRoot₃_eq]
  have hmul : (d4TrialityWeylLong A)⁻¹ * (x₁₂₃ A (Multiplicative.ofAdd t₀) *
        x₁₃₀ A (Multiplicative.ofAdd t₁) * x₁₀₂ A (Multiplicative.ofAdd t₂)) *
      d4TrialityWeylLong A =
      ((d4TrialityWeylLong A)⁻¹ * x₁₂₃ A (Multiplicative.ofAdd t₀) * d4TrialityWeylLong A) *
      ((d4TrialityWeylLong A)⁻¹ * x₁₃₀ A (Multiplicative.ofAdd t₁) * d4TrialityWeylLong A) *
      ((d4TrialityWeylLong A)⁻¹ * x₁₀₂ A (Multiplicative.ofAdd t₂) * d4TrialityWeylLong A) := by
    group
  rw [hmul, h0, h2, h3]

/-- Long Weyl conjugation maps `d4RootX₅ A u` to `d4RootX₂ A (-u)`. -/
theorem d4TrialityWeylLong_inv_conj_d4RootX₅ (A : Type*) [CommRing A] (u : A) :
    (d4TrialityWeylLong A)⁻¹ * d4RootX₅ A u * d4TrialityWeylLong A = d4RootX₂ A (-u) := by
  rw [d4RootX₅_eq, d4RootX₂_eq]
  apply inv_conj_n1_root (g₃ := negCol f₁) (negCol f₁₂₃) (negCol f₃₁)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) A u _ _ (coe_x₀₁₂₃ A u)
  rw [rootCol_negCol, coe_x₁ A (-u)]
  simp [Matrix.map_neg, smul_neg, neg_smul]

/-- Long Weyl conjugation fixes `d4RootX₆`. -/
theorem d4TrialityWeylLong_inv_conj_d4RootX₆ (A : Type*) [CommRing A] (u : A) :
    (d4TrialityWeylLong A)⁻¹ * d4RootX₆ A u * d4TrialityWeylLong A = d4RootX₆ A u := by
  rw [d4RootX₆_eq]
  exact inv_conj_n1_root f₀₁₁₂₃ f₀₁₁₂₃
    (by decide +kernel) (by decide +kernel) (by decide +kernel) A u _ _
    (coe_x₀₁₁₂₃ A u) (coe_x₀₁₁₂₃ A u)

/-- `d4TripleRoot₀` commutes with `d4RootX₅`. -/
theorem d4TripleRoot₀_comm_d4RootX₅ (A : Type*) [CommRing A] (t₀ t₁ t₂ u : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4RootX₅ A u = d4RootX₅ A u * d4TripleRoot₀ A t₀ t₁ t₂ := by
  have c0 := comm_of_commutesCol (x₀ A) (x₀₁₂₃ A) (coe_x₀ A) (coe_x₀₁₂₃ A) (by decide +kernel) t₀ u
  have c2 := comm_of_commutesCol (x₂ A) (x₀₁₂₃ A) (coe_x₂ A) (coe_x₀₁₂₃ A) (by decide +kernel) t₁ u
  have c3 := comm_of_commutesCol (x₃ A) (x₀₁₂₃ A) (coe_x₃ A) (coe_x₀₁₂₃ A) (by decide +kernel) t₂ u
  rw [d4TripleRoot₀_eq, d4RootX₅_eq, mul_assoc _ (x₃ A _) (x₀₁₂₃ A _), c3,
    ← mul_assoc (x₀ A _ * x₂ A _) (x₀₁₂₃ A _), mul_assoc (x₀ A _) (x₂ A _), c2,
    ← mul_assoc (x₀ A _), c0]
  group

/-- `d4TripleRoot₀` commutes with `d4RootX₆`. -/
theorem d4TripleRoot₀_comm_d4RootX₆ (A : Type*) [CommRing A] (t₀ t₁ t₂ u : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4RootX₆ A u = d4RootX₆ A u * d4TripleRoot₀ A t₀ t₁ t₂ := by
  have c0 := comm_of_commutesCol (x₀ A) (x₀₁₁₂₃ A) (coe_x₀ A) (coe_x₀₁₁₂₃ A)
    (by decide +kernel) t₀ u
  have c2 := comm_of_commutesCol (x₂ A) (x₀₁₁₂₃ A) (coe_x₂ A) (coe_x₀₁₁₂₃ A)
    (by decide +kernel) t₁ u
  have c3 := comm_of_commutesCol (x₃ A) (x₀₁₁₂₃ A) (coe_x₃ A) (coe_x₀₁₁₂₃ A)
    (by decide +kernel) t₂ u
  rw [d4TripleRoot₀_eq, d4RootX₆_eq, mul_assoc _ (x₃ A _) (x₀₁₁₂₃ A _), c3,
    ← mul_assoc (x₀ A _ * x₂ A _) (x₀₁₁₂₃ A _), mul_assoc (x₀ A _) (x₂ A _), c2,
    ← mul_assoc (x₀ A _), c0]
  group

/-- `d4RootX₂` commutes with `d4TripleRoot₃`. -/
theorem d4RootX₂_comm_d4TripleRoot₃ (A : Type*) [CommRing A] (u s₀ s₁ s₂ : A) :
    d4RootX₂ A u * d4TripleRoot₃ A s₀ s₁ s₂ = d4TripleRoot₃ A s₀ s₁ s₂ * d4RootX₂ A u := by
  have c0 := comm_of_commutesCol (x₁ A) (x₀₁ A) (coe_x₁ A) (coe_x₀₁ A) (by decide +kernel) u s₀
  have c2 := comm_of_commutesCol (x₁ A) (x₂₁ A) (coe_x₁ A) (coe_x₂₁ A) (by decide +kernel) u s₁
  have c3 := comm_of_commutesCol (x₁ A) (x₃₁ A) (coe_x₁ A) (coe_x₃₁ A) (by decide +kernel) u s₂
  rw [d4RootX₂_eq, d4TripleRoot₃_eq]
  calc x₁ A (Multiplicative.ofAdd u) *
        (x₀₁ A (Multiplicative.ofAdd s₀) * x₂₁ A (Multiplicative.ofAdd s₁) *
          x₃₁ A (Multiplicative.ofAdd s₂))
      = (x₁ A (Multiplicative.ofAdd u) * x₀₁ A (Multiplicative.ofAdd s₀)) *
          x₂₁ A (Multiplicative.ofAdd s₁) * x₃₁ A (Multiplicative.ofAdd s₂) := by group
    _ = x₀₁ A (Multiplicative.ofAdd s₀) *
          (x₁ A (Multiplicative.ofAdd u) * x₂₁ A (Multiplicative.ofAdd s₁)) *
          x₃₁ A (Multiplicative.ofAdd s₂) := by rw [c0]; group
    _ = x₀₁ A (Multiplicative.ofAdd s₀) * x₂₁ A (Multiplicative.ofAdd s₁) *
          (x₁ A (Multiplicative.ofAdd u) * x₃₁ A (Multiplicative.ofAdd s₂)) := by rw [c2]; group
    _ = x₀₁ A (Multiplicative.ofAdd s₀) * x₂₁ A (Multiplicative.ofAdd s₁) *
          x₃₁ A (Multiplicative.ofAdd s₂) * x₁ A (Multiplicative.ofAdd u) := by rw [c3]; group

/-- `d4RootX₂` commutes with `d4TripleRoot₄`. -/
theorem d4RootX₂_comm_d4TripleRoot₄ (A : Type*) [CommRing A] (u s₀ s₁ s₂ : A) :
    d4RootX₂ A u * d4TripleRoot₄ A s₀ s₁ s₂ = d4TripleRoot₄ A s₀ s₁ s₂ * d4RootX₂ A u := by
  have c0 := comm_of_commutesCol (x₁ A) (x₁₂₃ A) (coe_x₁ A) (coe_x₁₂₃ A) (by decide +kernel) u s₀
  have c2 := comm_of_commutesCol (x₁ A) (x₁₃₀ A) (coe_x₁ A) (coe_x₁₃₀ A) (by decide +kernel) u s₁
  have c3 := comm_of_commutesCol (x₁ A) (x₁₀₂ A) (coe_x₁ A) (coe_x₁₀₂ A) (by decide +kernel) u s₂
  rw [d4RootX₂_eq, d4TripleRoot₄_eq]
  calc x₁ A (Multiplicative.ofAdd u) *
        (x₁₂₃ A (Multiplicative.ofAdd s₀) * x₁₃₀ A (Multiplicative.ofAdd s₁) *
          x₁₀₂ A (Multiplicative.ofAdd s₂))
      = (x₁ A (Multiplicative.ofAdd u) * x₁₂₃ A (Multiplicative.ofAdd s₀)) *
          x₁₃₀ A (Multiplicative.ofAdd s₁) * x₁₀₂ A (Multiplicative.ofAdd s₂) := by group
    _ = x₁₂₃ A (Multiplicative.ofAdd s₀) *
          (x₁ A (Multiplicative.ofAdd u) * x₁₃₀ A (Multiplicative.ofAdd s₁)) *
          x₁₀₂ A (Multiplicative.ofAdd s₂) := by rw [c0]; group
    _ = x₁₂₃ A (Multiplicative.ofAdd s₀) * x₁₃₀ A (Multiplicative.ofAdd s₁) *
          (x₁ A (Multiplicative.ofAdd u) * x₁₀₂ A (Multiplicative.ofAdd s₂)) := by rw [c2]; group
    _ = x₁₂₃ A (Multiplicative.ofAdd s₀) * x₁₃₀ A (Multiplicative.ofAdd s₁) *
          x₁₀₂ A (Multiplicative.ofAdd s₂) * x₁ A (Multiplicative.ofAdd u) := by rw [c3]; group

/-- `d4RootX₂` commutes with `d4RootX₆`. -/
theorem d4RootX₂_comm_d4RootX₆ (A : Type*) [CommRing A] (u v : A) :
    d4RootX₂ A u * d4RootX₆ A v = d4RootX₆ A v * d4RootX₂ A u := by
  rw [d4RootX₂_eq, d4RootX₆_eq]
  exact comm_of_commutesCol (x₁ A) (x₀₁₁₂₃ A) (coe_x₁ A) (coe_x₀₁₁₂₃ A) (by decide +kernel) u v

/-- Chevalley commutator relation `[d4RootX₂, d4RootX₅]`. -/
theorem d4RootX₂_mul_d4RootX₅_mul_neg (A : Type*) [CommRing A] (u v : A) :
    d4RootX₂ A u * d4RootX₅ A v * d4RootX₂ A (-u) = d4RootX₅ A v * d4RootX₆ A (-(u * v)) := by
  simp only [d4RootX₂_eq, d4RootX₅_eq, d4RootX₆_eq]
  exact commRel_neg_of_commRelCol (x₁ A) (x₀₁₂₃ A) (x₀₁₁₂₃ A)
    (coe_x₁ A) (coe_x₀₁₂₃ A) (coe_x₀₁₁₂₃ A) (by decide +kernel) u v

private lemma conj_ofAdd_eq_mulAut {A : Type*} [CommRing A]
    (f : Multiplicative A →* points A) (t : A) (g : points A) :
    f (Multiplicative.ofAdd t) * g * f (Multiplicative.ofAdd (-t)) =
      MulAut.conj (f (Multiplicative.ofAdd t)) g := by
  have hinv : (f (Multiplicative.ofAdd t))⁻¹ = f (Multiplicative.ofAdd (-t)) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one])
  rw [MulAut.conj_apply, hinv]

private lemma mulAut_conj_comm_of_commutesCol {A : Type*} [CommRing A]
    (x y : Multiplicative A →* points A) {f g : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hcomm : commutesCol f g = true) (t s : A) :
    MulAut.conj (x (Multiplicative.ofAdd t)) (y (Multiplicative.ofAdd s)) =
      y (Multiplicative.ofAdd s) := by
  rw [← conj_ofAdd_eq_mulAut, comm_of_commutesCol x y hx hy hcomm, mul_assoc,
    ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one, mul_one]

private lemma mulAut_conj_of_commRelCol {A : Type*} [CommRing A]
    (x y z : Multiplicative A →* points A) {f g h : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hz : ∀ w, ((z (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol h).map (Int.cast : ℤ → A))
    (hrel : commRelCol f g h = true) (t s : A) :
    MulAut.conj (x (Multiplicative.ofAdd t)) (y (Multiplicative.ofAdd s)) =
      y (Multiplicative.ofAdd s) * z (Multiplicative.ofAdd (t * s)) := by
  rw [← conj_ofAdd_eq_mulAut]
  exact commRel_of_commRelCol x y z hx hy hz hrel t s

private lemma mulAut_conj_neg_of_commRelCol {A : Type*} [CommRing A]
    (x y z : Multiplicative A →* points A) {f g h : D4Col}
    (hx : ∀ t, ((x (Multiplicative.ofAdd t) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + t • (rootCol f).map (Int.cast : ℤ → A))
    (hy : ∀ s, ((y (Multiplicative.ofAdd s) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + s • (rootCol g).map (Int.cast : ℤ → A))
    (hz : ∀ w, ((z (Multiplicative.ofAdd w) : GL (Fin 24) A) : Matrix (Fin 24) (Fin 24) A) =
      1 + w • (rootCol h).map (Int.cast : ℤ → A))
    (hrel : commRelCol f g (negCol h) = true) (t s : A) :
    MulAut.conj (x (Multiplicative.ofAdd t)) (y (Multiplicative.ofAdd s)) =
      y (Multiplicative.ofAdd s) * z (Multiplicative.ofAdd (-(t * s))) := by
  rw [← conj_ofAdd_eq_mulAut]
  exact commRel_neg_of_commRelCol x y z hx hy hz hrel t s

private lemma mul_comm_left {G : Type*} [Semigroup G] {a b : G} (h : a * b = b * a) (c : G) :
    a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, h, mul_assoc]

private lemma mul_twist_left {G : Type*} [Semigroup G] {a b z : G}
    (h : a * b = b * a * z) (c : G) :
    a * (b * c) = b * (a * (z * c)) := by
  rw [← mul_assoc, h, mul_assoc, mul_assoc]

private lemma mul_add_self {A G : Type*} [AddZeroClass A] [Monoid G]
    (f : Multiplicative A →* G) (a b : A) :
    f (Multiplicative.ofAdd a) * f (Multiplicative.ofAdd b) =
      f (Multiplicative.ofAdd (a + b)) := by
  rw [← map_mul, ← ofAdd_add]

private lemma mul_add_left {A G : Type*} [AddZeroClass A] [Monoid G]
    (f : Multiplicative A →* G) (a b : A) (c : G) :
    f (Multiplicative.ofAdd a) * (f (Multiplicative.ofAdd b) * c) =
      f (Multiplicative.ofAdd (a + b)) * c := by
  rw [← mul_assoc, mul_add_self]

private lemma d4TripleRoot₀_conj_eq {A : Type*} [CommRing A] (t₀ t₁ t₂ : A) (g : points A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * g * d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) =
      MulAut.conj (x₀ A (Multiplicative.ofAdd t₀))
        (MulAut.conj (x₂ A (Multiplicative.ofAdd t₁))
          (MulAut.conj (x₃ A (Multiplicative.ofAdd t₂)) g)) := by
  have c02 := comm_of_commutesCol (x₀ A) (x₂ A) (coe_x₀ A) (coe_x₂ A)
    (by decide +kernel) (-t₀) (-t₁)
  have c03 := comm_of_commutesCol (x₀ A) (x₃ A) (coe_x₀ A) (coe_x₃ A)
    (by decide +kernel) (-t₀) (-t₂)
  have c23 := comm_of_commutesCol (x₂ A) (x₃ A) (coe_x₂ A) (coe_x₃ A)
    (by decide +kernel) (-t₁) (-t₂)
  have hneg : x₀ A (Multiplicative.ofAdd (-t₀)) * x₂ A (Multiplicative.ofAdd (-t₁)) *
      x₃ A (Multiplicative.ofAdd (-t₂)) =
      x₃ A (Multiplicative.ofAdd (-t₂)) * x₂ A (Multiplicative.ofAdd (-t₁)) *
        x₀ A (Multiplicative.ofAdd (-t₀)) := by
    calc x₀ A (Multiplicative.ofAdd (-t₀)) * x₂ A (Multiplicative.ofAdd (-t₁)) *
          x₃ A (Multiplicative.ofAdd (-t₂))
        = x₀ A (Multiplicative.ofAdd (-t₀)) *
            (x₂ A (Multiplicative.ofAdd (-t₁)) * x₃ A (Multiplicative.ofAdd (-t₂))) := by
          rw [mul_assoc]
      _ = x₀ A (Multiplicative.ofAdd (-t₀)) *
            (x₃ A (Multiplicative.ofAdd (-t₂)) * x₂ A (Multiplicative.ofAdd (-t₁))) := by
          rw [c23]
      _ = (x₀ A (Multiplicative.ofAdd (-t₀)) * x₃ A (Multiplicative.ofAdd (-t₂))) *
            x₂ A (Multiplicative.ofAdd (-t₁)) := by rw [← mul_assoc]
      _ = (x₃ A (Multiplicative.ofAdd (-t₂)) * x₀ A (Multiplicative.ofAdd (-t₀))) *
            x₂ A (Multiplicative.ofAdd (-t₁)) := by rw [c03]
      _ = x₃ A (Multiplicative.ofAdd (-t₂)) *
            (x₀ A (Multiplicative.ofAdd (-t₀)) * x₂ A (Multiplicative.ofAdd (-t₁))) := by
          rw [mul_assoc]
      _ = x₃ A (Multiplicative.ofAdd (-t₂)) *
            (x₂ A (Multiplicative.ofAdd (-t₁)) * x₀ A (Multiplicative.ofAdd (-t₀))) := by
          rw [c02]
      _ = x₃ A (Multiplicative.ofAdd (-t₂)) * x₂ A (Multiplicative.ofAdd (-t₁)) *
            x₀ A (Multiplicative.ofAdd (-t₀)) := by rw [← mul_assoc]
  simp only [d4TripleRoot₀_eq, ← conj_ofAdd_eq_mulAut]
  rw [hneg]
  group

/-- Chevalley commutator relation `[d4TripleRoot₀, d4TripleRoot₄]`. -/
theorem d4TripleRoot₀_mul_d4TripleRoot₄_mul_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4TripleRoot₄ A s₀ s₁ s₂ * d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) =
      d4TripleRoot₄ A s₀ s₁ s₂ * d4RootX₅ A (-(t₀ * s₀ + t₁ * s₁ + t₂ * s₂)) := by
  have h040 := mulAut_conj_neg_of_commRelCol (x₀ A) (x₁₂₃ A) (x₀₁₂₃ A)
    (coe_x₀ A) (coe_x₁₂₃ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have h241 := mulAut_conj_neg_of_commRelCol (x₂ A) (x₁₃₀ A) (x₀₁₂₃ A)
    (coe_x₂ A) (coe_x₁₃₀ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have h342 := mulAut_conj_neg_of_commRelCol (x₃ A) (x₁₀₂ A) (x₀₁₂₃ A)
    (coe_x₃ A) (coe_x₁₀₂ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have c0_41 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₁₃₀ A)
    (coe_x₀ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c0_42 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₁₀₂ A)
    (coe_x₀ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c0_5 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₀₁₂₃ A)
    (coe_x₀ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have c2_40 := mulAut_conj_comm_of_commutesCol (x₂ A) (x₁₂₃ A)
    (coe_x₂ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c2_42 := mulAut_conj_comm_of_commutesCol (x₂ A) (x₁₀₂ A)
    (coe_x₂ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c2_5 := mulAut_conj_comm_of_commutesCol (x₂ A) (x₀₁₂₃ A)
    (coe_x₂ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have c3_40 := mulAut_conj_comm_of_commutesCol (x₃ A) (x₁₂₃ A)
    (coe_x₃ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c3_41 := mulAut_conj_comm_of_commutesCol (x₃ A) (x₁₃₀ A)
    (coe_x₃ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c5_42 := comm_of_commutesCol (x₀₁₂₃ A) (x₁₀₂ A)
    (coe_x₀₁₂₃ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c5_41 := comm_of_commutesCol (x₀₁₂₃ A) (x₁₃₀ A)
    (coe_x₀₁₂₃ A) (coe_x₁₃₀ A) (by decide +kernel)
  rw [d4TripleRoot₀_conj_eq, d4TripleRoot₄_eq, d4RootX₅_eq]
  simp only [map_mul, c3_40, c3_41, h342]
  simp only [map_mul, c2_40, h241, c2_42, c2_5]
  simp only [h040, c0_41, c0_42, c0_5]
  simp only [mul_assoc,
    fun t s c ↦ mul_comm_left (c5_41 t s) c,
    fun t s c ↦ mul_comm_left (c5_42 t s) c,
    mul_add_self (x₀₁₂₃ A)]
  ring_nf

/-- Chevalley commutator relation `[d4TripleRoot₀, d4TripleRoot₃]`. -/
theorem d4TripleRoot₀_mul_d4TripleRoot₃_mul_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ s₀ s₁ s₂ : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4TripleRoot₃ A s₀ s₁ s₂ * d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) =
      d4TripleRoot₃ A s₀ s₁ s₂ *
        d4TripleRoot₄ A (t₁ * s₂ + t₂ * s₁) (t₂ * s₀ + t₀ * s₂) (t₀ * s₁ + t₁ * s₀) *
        d4RootX₅ A (-(s₀ * t₁ * t₂ + s₁ * t₀ * t₂ + s₂ * t₀ * t₁)) *
        d4RootX₆ A (s₀ * s₁ * t₂ + s₀ * s₂ * t₁ + s₁ * s₂ * t₀) := by
  have r3_01 := mulAut_conj_of_commRelCol (x₃ A) (x₀₁ A) (x₁₃₀ A)
    (coe_x₃ A) (coe_x₀₁ A) (coe_x₁₃₀ A) (by decide +kernel)
  have r3_21 := mulAut_conj_of_commRelCol (x₃ A) (x₂₁ A) (x₁₂₃ A)
    (coe_x₃ A) (coe_x₂₁ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c3_31 := mulAut_conj_comm_of_commutesCol (x₃ A) (x₃₁ A)
    (coe_x₃ A) (coe_x₃₁ A) (by decide +kernel)
  have r2_01 := mulAut_conj_of_commRelCol (x₂ A) (x₀₁ A) (x₁₀₂ A)
    (coe_x₂ A) (coe_x₀₁ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c2_21 := mulAut_conj_comm_of_commutesCol (x₂ A) (x₂₁ A)
    (coe_x₂ A) (coe_x₂₁ A) (by decide +kernel)
  have r2_31 := mulAut_conj_of_commRelCol (x₂ A) (x₃₁ A) (x₁₂₃ A)
    (coe_x₂ A) (coe_x₃₁ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c2_40 := mulAut_conj_comm_of_commutesCol (x₂ A) (x₁₂₃ A)
    (coe_x₂ A) (coe_x₁₂₃ A) (by decide +kernel)
  have r2_41 := mulAut_conj_neg_of_commRelCol (x₂ A) (x₁₃₀ A) (x₀₁₂₃ A)
    (coe_x₂ A) (coe_x₁₃₀ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have c0_01 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₀₁ A)
    (coe_x₀ A) (coe_x₀₁ A) (by decide +kernel)
  have r0_21 := mulAut_conj_of_commRelCol (x₀ A) (x₂₁ A) (x₁₀₂ A)
    (coe_x₀ A) (coe_x₂₁ A) (coe_x₁₀₂ A) (by decide +kernel)
  have r0_31 := mulAut_conj_of_commRelCol (x₀ A) (x₃₁ A) (x₁₃₀ A)
    (coe_x₀ A) (coe_x₃₁ A) (coe_x₁₃₀ A) (by decide +kernel)
  have r0_40 := mulAut_conj_neg_of_commRelCol (x₀ A) (x₁₂₃ A) (x₀₁₂₃ A)
    (coe_x₀ A) (coe_x₁₂₃ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have c0_41 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₁₃₀ A)
    (coe_x₀ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c0_42 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₁₀₂ A)
    (coe_x₀ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c0_5 := mulAut_conj_comm_of_commutesCol (x₀ A) (x₀₁₂₃ A)
    (coe_x₀ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have sw_41_21 := commRel_swap_of_commRelCol (x₂₁ A) (x₁₃₀ A) (x₀₁₁₂₃ A)
    (coe_x₂₁ A) (coe_x₁₃₀ A) (coe_x₀₁₁₂₃ A) (by decide +kernel)
  have sw_42_31 := commRel_swap_of_commRelCol (x₃₁ A) (x₁₀₂ A) (x₀₁₁₂₃ A)
    (coe_x₃₁ A) (coe_x₁₀₂ A) (coe_x₀₁₁₂₃ A) (by decide +kernel)
  have c40_31 := comm_of_commutesCol (x₁₂₃ A) (x₃₁ A) (coe_x₁₂₃ A) (coe_x₃₁ A) (by decide +kernel)
  have c41_31 := comm_of_commutesCol (x₁₃₀ A) (x₃₁ A) (coe_x₁₃₀ A) (coe_x₃₁ A) (by decide +kernel)
  have c42_21 := comm_of_commutesCol (x₁₀₂ A) (x₂₁ A) (coe_x₁₀₂ A) (coe_x₂₁ A) (by decide +kernel)
  have c41_40 := comm_of_commutesCol (x₁₃₀ A) (x₁₂₃ A)
    (coe_x₁₃₀ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c42_40 := comm_of_commutesCol (x₁₀₂ A) (x₁₂₃ A)
    (coe_x₁₀₂ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c42_41 := comm_of_commutesCol (x₁₀₂ A) (x₁₃₀ A)
    (coe_x₁₀₂ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c5_21 := comm_of_commutesCol (x₀₁₂₃ A) (x₂₁ A)
    (coe_x₀₁₂₃ A) (coe_x₂₁ A) (by decide +kernel)
  have c5_31 := comm_of_commutesCol (x₀₁₂₃ A) (x₃₁ A)
    (coe_x₀₁₂₃ A) (coe_x₃₁ A) (by decide +kernel)
  have c5_40 := comm_of_commutesCol (x₀₁₂₃ A) (x₁₂₃ A)
    (coe_x₀₁₂₃ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c5_41 := comm_of_commutesCol (x₀₁₂₃ A) (x₁₃₀ A)
    (coe_x₀₁₂₃ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c5_42 := comm_of_commutesCol (x₀₁₂₃ A) (x₁₀₂ A)
    (coe_x₀₁₂₃ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c6_31 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₃₁ A)
    (coe_x₀₁₁₂₃ A) (coe_x₃₁ A) (by decide +kernel)
  have c6_40 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₁₂₃ A)
    (coe_x₀₁₁₂₃ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c6_41 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₁₃₀ A)
    (coe_x₀₁₁₂₃ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c6_42 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₁₀₂ A)
    (coe_x₀₁₁₂₃ A) (coe_x₁₀₂ A) (by decide +kernel)
  have c6_5 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₀₁₂₃ A)
    (coe_x₀₁₁₂₃ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  rw [d4TripleRoot₀_conj_eq, d4TripleRoot₃_eq, d4TripleRoot₄_eq, d4RootX₅_eq, d4RootX₆_eq]
  simp only [map_mul, r3_01, r3_21, c3_31]
  simp only [map_mul, r2_01, c2_21, r2_31, c2_40, r2_41]
  simp only [c0_01, r0_21, r0_31, r0_40, c0_41, c0_42, c0_5]
  simp only [mul_assoc,
    fun a b c ↦ mul_twist_left (sw_41_21 a b) c,
    fun a b c ↦ mul_twist_left (sw_42_31 a b) c,
    fun t s c ↦ mul_comm_left (c40_31 t s) c,
    fun t s c ↦ mul_comm_left (c41_31 t s) c,
    fun t s c ↦ mul_comm_left (c42_21 t s) c,
    fun t s c ↦ mul_comm_left (c41_40 t s) c,
    fun t s c ↦ mul_comm_left (c42_40 t s) c,
    fun t s c ↦ mul_comm_left (c42_41 t s) c,
    fun t s c ↦ mul_comm_left (c5_21 t s) c,
    fun t s c ↦ mul_comm_left (c5_31 t s) c,
    fun t s c ↦ mul_comm_left (c5_40 t s) c,
    fun t s c ↦ mul_comm_left (c5_41 t s) c,
    fun t s c ↦ mul_comm_left (c5_42 t s) c,
    fun t s c ↦ mul_comm_left (c6_31 t s) c,
    fun t s c ↦ mul_comm_left (c6_40 t s) c,
    fun t s c ↦ mul_comm_left (c6_41 t s) c,
    fun t s c ↦ mul_comm_left (c6_42 t s) c,
    c6_5, fun t s c ↦ mul_comm_left (c6_5 t s) c,
    mul_add_left (x₁₂₃ A),
    mul_add_left (x₁₃₀ A),
    mul_add_left (x₁₀₂ A),
    mul_add_left (x₀₁₂₃ A),
    mul_add_self (x₀₁₁₂₃ A)]
  ring_nf

/-- Chevalley commutator relation `[d4TripleRoot₀, d4RootX₂]`. -/
theorem d4TripleRoot₀_mul_d4RootX₂_mul_neg (A : Type*) [CommRing A] (t₀ t₁ t₂ u : A) :
    d4TripleRoot₀ A t₀ t₁ t₂ * d4RootX₂ A u * d4TripleRoot₀ A (-t₀) (-t₁) (-t₂) =
      d4RootX₂ A u *
        d4TripleRoot₃ A (t₀ * u) (t₁ * u) (t₂ * u) *
        d4TripleRoot₄ A (t₁ * t₂ * u) (t₀ * t₂ * u) (t₀ * t₁ * u) *
        d4RootX₅ A (-(t₀ * t₁ * t₂ * u)) *
        d4RootX₆ A (t₀ * t₁ * t₂ * (u * u)) := by
  have r3_1 := mulAut_conj_of_commRelCol (x₃ A) (x₁ A) (x₃₁ A)
    (coe_x₃ A) (coe_x₁ A) (coe_x₃₁ A) (by decide +kernel)
  have r2_1 := mulAut_conj_of_commRelCol (x₂ A) (x₁ A) (x₂₁ A)
    (coe_x₂ A) (coe_x₁ A) (coe_x₂₁ A) (by decide +kernel)
  have r2_31 := mulAut_conj_of_commRelCol (x₂ A) (x₃₁ A) (x₁₂₃ A)
    (coe_x₂ A) (coe_x₃₁ A) (coe_x₁₂₃ A) (by decide +kernel)
  have r0_1 := mulAut_conj_of_commRelCol (x₀ A) (x₁ A) (x₀₁ A)
    (coe_x₀ A) (coe_x₁ A) (coe_x₀₁ A) (by decide +kernel)
  have r0_21 := mulAut_conj_of_commRelCol (x₀ A) (x₂₁ A) (x₁₀₂ A)
    (coe_x₀ A) (coe_x₂₁ A) (coe_x₁₀₂ A) (by decide +kernel)
  have r0_31 := mulAut_conj_of_commRelCol (x₀ A) (x₃₁ A) (x₁₃₀ A)
    (coe_x₀ A) (coe_x₃₁ A) (coe_x₁₃₀ A) (by decide +kernel)
  have r0_40 := mulAut_conj_neg_of_commRelCol (x₀ A) (x₁₂₃ A) (x₀₁₂₃ A)
    (coe_x₀ A) (coe_x₁₂₃ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  have sw_42_31 := commRel_swap_of_commRelCol (x₃₁ A) (x₁₀₂ A) (x₀₁₁₂₃ A)
    (coe_x₃₁ A) (coe_x₁₀₂ A) (coe_x₀₁₁₂₃ A) (by decide +kernel)
  have c41_40 := comm_of_commutesCol (x₁₃₀ A) (x₁₂₃ A)
    (coe_x₁₃₀ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c42_40 := comm_of_commutesCol (x₁₀₂ A) (x₁₂₃ A)
    (coe_x₁₀₂ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c42_41 := comm_of_commutesCol (x₁₀₂ A) (x₁₃₀ A)
    (coe_x₁₀₂ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c6_40 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₁₂₃ A)
    (coe_x₀₁₁₂₃ A) (coe_x₁₂₃ A) (by decide +kernel)
  have c6_41 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₁₃₀ A)
    (coe_x₀₁₁₂₃ A) (coe_x₁₃₀ A) (by decide +kernel)
  have c6_5 := comm_of_commutesCol (x₀₁₁₂₃ A) (x₀₁₂₃ A)
    (coe_x₀₁₁₂₃ A) (coe_x₀₁₂₃ A) (by decide +kernel)
  rw [d4TripleRoot₀_conj_eq, d4RootX₂_eq, d4TripleRoot₃_eq, d4TripleRoot₄_eq,
    d4RootX₅_eq, d4RootX₆_eq]
  simp only [map_mul, r3_1]
  simp only [map_mul, r2_1, r2_31]
  simp only [r0_1, r0_21, r0_31, r0_40]
  simp only [mul_assoc,
    fun a b c ↦ mul_twist_left (sw_42_31 a b) c,
    fun t s c ↦ mul_comm_left (c41_40 t s) c,
    fun t s c ↦ mul_comm_left (c42_40 t s) c,
    fun t s c ↦ mul_comm_left (c42_41 t s) c,
    fun t s c ↦ mul_comm_left (c6_40 t s) c,
    fun t s c ↦ mul_comm_left (c6_41 t s) c,
    c6_5]
  ring_nf

end RootMaps

end Configuration
end
