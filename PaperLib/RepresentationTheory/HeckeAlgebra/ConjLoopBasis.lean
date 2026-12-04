module

public import PaperLib.RepresentationTheory.HeckeAlgebra.CylinderLoopBasis
public import TauCeti.Algebra.TypeAHeckeAlgebra.CosetBasis
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.OrzechProperty

/-!
# Conjugated Lambropoulou Basis and Stage Coset Decomposition

Let $R$ be a commutative ring and $u \in R^\times$. Building on the Bernstein basis $\Sigma_n$
and the $\ell^1$-degree filtration from
`PaperLib.RepresentationTheory.HeckeAlgebra.CylinderLoopBasis`, this module establishes the
conjugated Lambropoulou basis $\Sigma'_n$ (`conjLoopBasis`) and the inductive stage coset
decomposition (`conjLoopCosetEquiv`) of $\mathcal{H}_{1,n+1}(u)$ over $\mathcal{H}_{1,n}(u)$.

## Main declarations

* `HeckeAlgebra.GeneralizedTypeB.conjLoopMonomial`: ordered products of integer powers of the
  conjugated looping elements $t'_0, \dots, t'_{n-1}$.
* `HeckeAlgebra.GeneralizedTypeB.typeACosetRep`, `HeckeAlgebra.GeneralizedTypeB.cosetRep`,
  `HeckeAlgebra.GeneralizedTypeB.typeACosetEquiv`: descending coset representatives $c_m$ and
  stage coset decomposition of $\mathcal{H}_{n+1}(u)$ over $\mathcal{H}_n(u)$.
* `HeckeAlgebra.GeneralizedTypeB.conjLoopBasis`,
  `HeckeAlgebra.GeneralizedTypeB.conjLoopTypeAEquiv`,
  `HeckeAlgebra.GeneralizedTypeB.conjLoopCosetEquiv`: the conjugated Lambropoulou basis $\Sigma'_n$
  and the inductive stage coset isomorphism.
-/

public section

namespace HeckeAlgebra.GeneralizedTypeB

private lemma list_finRange_succ_last (n : ℕ) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    by_cases h : i < n
    · simp [List.getElem_append_left, h]
    · have hi' : i = n := by simp at hi; omega
      subst hi'
      simp [List.getElem_append_right, Fin.ext_iff]

private noncomputable def finsuppProdEquiv (R : Type*) [CommRing R] (u : Rˣ) (n : ℕ) :
    (((Fin n → ℤ) × Equiv.Perm (Fin n)) →₀ R) ≃ₗ[R]
      ((Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) :=
  (Finsupp.curryLinearEquiv R).trans
    (Finsupp.mapRange.linearEquiv
      (TauCeti.TypeAHeckeAlgebra.basisTw u (TauCeti.permCoxeterSystem n)).repr.symm)

/-! ### 2. Conjugated Lambropoulou Basis $\Sigma'_n$ and Stage Coset Decomposition -/

section ConjLoopBasis

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- Ordered product of integer powers of the conjugated looping elements:
`conjLoopMonomial u f = (t'_0)^{f 0} * (t'_1)^{f 1} * ... * (t'_{n-1})^{f (n-1)}`. -/
noncomputable def conjLoopMonomial {n : ℕ} (f : Fin n → ℤ) : GeneralizedTypeB R u n :=
  ((List.finRange n).map fun i ↦
    ((unitConjLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)).prod

/-- `conjLoopMonomial u 0 = 1`. -/
@[simp]
theorem conjLoopMonomial_zero {n : ℕ} : conjLoopMonomial (R := R) u (0 : Fin n → ℤ) = 1 := by
  unfold conjLoopMonomial
  have h : (List.finRange n).map (fun i ↦
      ((unitConjLoop u i ^ (0 : Fin n → ℤ) i : (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)) = List.replicate n 1 := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  rw [h, List.prod_replicate, one_pow]

/-- Decomposition of `conjLoopMonomial` on `Fin.snoc f k`. -/
theorem conjLoopMonomial_snoc {n : ℕ} (f : Fin n → ℤ) (k : ℤ) :
    conjLoopMonomial (R := R) u (Fin.snoc f k) =
      strandIncl R u n (conjLoopMonomial u f) *
        ((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1)) := by
  unfold conjLoopMonomial
  rw [list_finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Fin.snoc_last, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.snoc_castSucc, strandIncl_unitConjLoop_zpow]

/-- `strandIncl` maps `conjLoopMonomial u f` to `conjLoopMonomial u (Fin.snoc f 0)`. -/
@[simp]
theorem strandIncl_conjLoopMonomial {n : ℕ} (f : Fin n → ℤ) :
    strandIncl R u n (conjLoopMonomial u f) = conjLoopMonomial u (Fin.snoc f 0) := by
  rw [conjLoopMonomial_snoc, zpow_zero, Units.val_one, mul_one]

/-- In `GeneralizedTypeB R u (n + 1)`, every power of the top conjugated looping element `t'_n`
commutes with `strandIncl R u n (typeAHom R u n x)` for all `x ∈ TypeAHeckeAlgebra R u n`. -/
theorem commute_conjLoop_last_strandIncl_typeAHom {n : ℕ} (k : ℤ)
    (x : TauCeti.TypeAHeckeAlgebra R u n) :
    Commute
      (((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)))
      (strandIncl R u n (typeAHom R u n x)) := by
  obtain ⟨p, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := R) (q := u) (n := n) x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    simp only [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right _ _
  | grade1 i =>
    rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι, typeAHom_T, strandIncl_g]
    rcases n with _ | m
    · exact Fin.elim0 i
    change Fin m at i
    have hcomm : Commute (unitConjLoop (R := R) u (Fin.last (m + 1)))
        (unitG (n := m + 2) u ⟨i.1, by omega⟩) := by
      rw [commute_iff_eq, Units.ext_iff, Units.val_mul, Units.val_mul, val_unitConjLoop, val_unitG]
      exact (commute_conjLoop_g_of_lt u ⟨i.1, by omega⟩ (Fin.last (m + 1))
        (by simp)).eq
    rw [commute_iff_eq, ← val_unitG, ← Units.val_mul, ← Units.val_mul, (hcomm.zpow_left k).eq]
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add_right hb
  | mul a b ha hb =>
    simp only [map_mul]
    exact ha.mul_right hb

/-- Type-$A$ descending coset representative `T (n - 1) * ... * T m` in
`TypeAHeckeAlgebra R u (n + 1)`. -/
noncomputable def typeACosetRep (n m : ℕ) : TauCeti.TypeAHeckeAlgebra R u (n + 1) :=
  (TauCeti.TypeAHeckeAlgebra.stageEquiv R u (n + 1)).symm
    ⟨TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep u n m,
      TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_mem_stage n m⟩

/-- Descending coset representative `g_{n-1} * ... * g_m` of $\mathfrak{S}_{n+1} / \mathfrak{S}_n$
inside `GeneralizedTypeB R u (n + 1)`. -/
noncomputable def cosetRep (n m : ℕ) : GeneralizedTypeB R u (n + 1) :=
  typeAHom R u (n + 1) (typeACosetRep u n m)

/-- `cosetRep u n m = 1` when `n ≤ m`. -/
theorem cosetRep_of_le {n m : ℕ} (h : n ≤ m) :
    cosetRep (R := R) u n m = 1 := by
  have h1 : typeACosetRep (R := R) u n m = 1 := by
    apply (TauCeti.TypeAHeckeAlgebra.toInfinite_injective R u (n + 1))
    simp [typeACosetRep, TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_of_le h]
  simp [cosetRep, h1]

/-- `cosetRep u n n = 1`. -/
@[simp]
theorem cosetRep_self (n : ℕ) : cosetRep (R := R) u n n = 1 :=
  cosetRep_of_le u le_rfl

/-- Recurrence `cosetRep u (n + 1) m = g_n * strandIncl (cosetRep u n m)` for `m ≤ n`. -/
theorem cosetRep_succ {n m : ℕ} (h : m ≤ n) :
    cosetRep (R := R) u (n + 1) m =
      g (n := n + 2) u (Fin.last n) * strandIncl R u (n + 1) (cosetRep u n m) := by
  have hA : typeACosetRep (R := R) u (n + 1) m =
      TauCeti.TypeAHeckeAlgebra.T (n := n + 2) u (Fin.last n) *
        TauCeti.TypeAHeckeAlgebra.strandIncl R u (n + 1) (typeACosetRep u n m) := by
    apply (TauCeti.TypeAHeckeAlgebra.toInfinite_injective R u (n + 2))
    simp [typeACosetRep, TauCeti.TypeAHeckeAlgebra.toInfinite_strandIncl,
      TauCeti.InfiniteTypeAHeckeAlgebra.cosetRep_succ h]
  rw [cosetRep, hA, map_mul, typeAHom_T, ← strandIncl_typeAHom, ← cosetRep]

variable (R) in
/-- Type-$A$ coset isomorphism `(Fin (n + 1) → TypeAHeckeAlgebra R u n) ≃ₗ[R]
TypeAHeckeAlgebra R u (n + 1)` transported from `TauCeti.InfiniteTypeAHeckeAlgebra.cosetEquiv`. -/
noncomputable def typeACosetEquiv (n : ℕ) :
    (Fin (n + 1) → TauCeti.TypeAHeckeAlgebra R u n) ≃ₗ[R]
      TauCeti.TypeAHeckeAlgebra R u (n + 1) :=
  (LinearEquiv.piCongrRight fun _ ↦ (TauCeti.TypeAHeckeAlgebra.stageEquiv R u n).toLinearEquiv) ≪≫ₗ
    TauCeti.InfiniteTypeAHeckeAlgebra.cosetEquiv R u n ≪≫ₗ
    (TauCeti.TypeAHeckeAlgebra.stageEquiv R u (n + 1)).symm.toLinearEquiv

/-- Formula for `typeACosetEquiv`. -/
theorem typeACosetEquiv_apply {n : ℕ} (a : Fin (n + 1) → TauCeti.TypeAHeckeAlgebra R u n) :
    typeACosetEquiv R u n a =
      ∑ m : Fin (n + 1),
        TauCeti.TypeAHeckeAlgebra.strandIncl R u n (a m) * typeACosetRep u n m := by
  apply (TauCeti.TypeAHeckeAlgebra.toInfinite_injective R u (n + 1))
  simp [typeACosetEquiv, typeACosetRep, map_sum,
    TauCeti.TypeAHeckeAlgebra.toInfinite_strandIncl]

/-- Key identity `(t'_n)^k * cosetRep u n 0 = cosetRep u n 0 * t^k` in
`GeneralizedTypeB R u (n + 1)`. -/
theorem conjLoop_last_zpow_mul_cosetRep_zero {n : ℕ} (k : ℤ) :
    ((unitConjLoop (R := R) u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)) * cosetRep u n 0 =
      cosetRep u n 0 *
        ((unitT u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1)) := by
  induction n with
  | zero =>
    simp [cosetRep_self, show (Fin.last 0 : Fin 1) = 0 from rfl]
  | succ n ih =>
    have hgn := conjLoop_last_zpow_mul_g_last (R := R) (n := n) u k
    have hsc := (strandIncl_unitConjLoop_zpow (R := R) u (Fin.last n) k).symm
    have hst := (strandIncl_unitT_zpow (R := R) (n := n) u k).symm
    rw [cosetRep_succ u (Nat.zero_le n), ← mul_assoc, hgn, hsc, mul_assoc, ← map_mul, ih,
      map_mul, ← hst, ← mul_assoc]

/-- For `1 ≤ m`, `cosetRep u n m` commutes with all integer powers of `t`. -/
theorem commute_t_zpow_cosetRep_of_pos {n m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    Commute
      (((unitT (R := R) u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)))
      (cosetRep u n m) := by
  induction n with
  | zero => rw [cosetRep_of_le u (Nat.zero_le m)]; exact Commute.one_right _
  | succ n ih =>
    by_cases hle : m ≤ n
    · rw [cosetRep_succ u hle]
      have hcg : Commute (unitT (R := R) (n := n + 1) u) (unitG (n := n + 2) u (Fin.last n)) := by
        rw [commute_iff_eq, Units.ext_iff, Units.val_mul, Units.val_mul, val_unitT, val_unitG]
        exact (commute_t_g (R := R) (u := u) (i := Fin.last n) (by simp; omega)).eq
      have hcg_k : Commute
          (((unitT (R := R) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
            GeneralizedTypeB R u (n + 2)))
          (g (n := n + 2) u (Fin.last n)) := by
        rw [commute_iff_eq, ← val_unitG, ← Units.val_mul, ← Units.val_mul, (hcg.zpow_left k).eq]
      have hst := (strandIncl_unitT_zpow (R := R) (n := n) u k).symm
      have hih : Commute
          (((unitT (R := R) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
            GeneralizedTypeB R u (n + 2)))
          (strandIncl R u (n + 1) (cosetRep u n m)) := by
        rw [hst, commute_iff_eq, ← map_mul, ← map_mul, ih.eq]
      exact hcg_k.mul_right hih
    · rw [cosetRep_of_le u (by omega)]
      exact Commute.one_right _

/-- Unit descending product `g_n * ... * g_1` in `(GeneralizedTypeB R u (n + 2))ˣ`. -/
private noncomputable def upperBraidUnit : (n : ℕ) → (GeneralizedTypeB R u (n + 2))ˣ
  | 0 => 1
  | n + 1 =>
    unitG (n := n + 3) u (Fin.last (n + 1)) *
      Units.map (strandIncl R u (n + 2)).toMonoidHom (upperBraidUnit n)

private lemma commute_upperBraidUnit_unitT (n : ℕ) :
    Commute (upperBraidUnit (R := R) u n) (unitT u) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    unfold upperBraidUnit
    have h1 : Commute (unitG (R := R) (n := n + 3) u (Fin.last (n + 1))) (unitT u) := by
      rw [commute_iff_eq, Units.ext_iff, Units.val_mul, Units.val_mul, val_unitG, val_unitT]
      exact (commute_t_g (R := R) (u := u) (i := Fin.last (n + 1)) (by simp)).symm.eq
    have h2 : Commute
        (Units.map (strandIncl R u (n + 2)).toMonoidHom (upperBraidUnit u n)) (unitT u) := by
      have hu : Units.map (strandIncl R u (n + 2)).toMonoidHom (unitT (n := n + 1) u) =
          unitT (n := n + 2) u := Units.ext (by simp)
      rw [← hu]
      exact ih.map (Units.map (strandIncl R u (n + 2)).toMonoidHom)
    exact h1.mul_left h2

private lemma upperBraidUnit_conj_conjLoop_one (n : ℕ) :
    upperBraidUnit (R := R) u n * unitConjLoop u ⟨1, by omega⟩ * (upperBraidUnit u n)⁻¹ =
      unitConjLoop u (Fin.last (n + 1)) := by
  induction n with
  | zero => simp [upperBraidUnit, show (Fin.last 1 : Fin 2) = ⟨1, by omega⟩ from rfl]
  | succ n ih =>
    have hmap : Units.map (strandIncl R u (n + 2)).toMonoidHom (unitConjLoop u ⟨1, by omega⟩) =
        unitConjLoop (n := n + 3) u ⟨1, by omega⟩ :=
      Units.ext (by simp)
    have hmap_last : Units.map (strandIncl R u (n + 2)).toMonoidHom
        (unitConjLoop u (Fin.last (n + 1))) =
        unitConjLoop u (Fin.last (n + 1)).castSucc :=
      Units.ext (by simp)
    have hih := congrArg (Units.map (strandIncl R u (n + 2)).toMonoidHom) ih
    simp only [map_mul, map_inv, hmap, hmap_last] at hih
    calc upperBraidUnit u (n + 1) * unitConjLoop u ⟨1, by omega⟩ *
            (upperBraidUnit u (n + 1))⁻¹
        = unitG (n := n + 3) u (Fin.last (n + 1)) *
            (Units.map (strandIncl R u (n + 2)).toMonoidHom (upperBraidUnit u n) *
              unitConjLoop u ⟨1, by omega⟩ *
              (Units.map (strandIncl R u (n + 2)).toMonoidHom (upperBraidUnit u n))⁻¹) *
            (unitG (n := n + 3) u (Fin.last (n + 1)))⁻¹ := by
          simp only [upperBraidUnit, mul_inv_rev, mul_assoc]
      _ = unitG (n := n + 3) u (Fin.last (n + 1)) *
            unitConjLoop u (Fin.last (n + 1)).castSucc *
            (unitG (n := n + 3) u (Fin.last (n + 1)))⁻¹ := by rw [hih]
      _ = unitConjLoop u (Fin.last (n + 2)) := (unitConjLoop_succ u (Fin.last (n + 1))).symm

private lemma upperBraidUnit_mul_g_zero (n : ℕ) :
    (upperBraidUnit (R := R) u n : GeneralizedTypeB R u (n + 2)) *
      g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ = cosetRep u (n + 1) 0 := by
  induction n with
  | zero =>
    rw [upperBraidUnit, Units.val_one, one_mul, cosetRep_succ u (Nat.zero_le 0), cosetRep_self,
      map_one, mul_one]
    rfl
  | succ n ih =>
    have hg0 : strandIncl R u (n + 2) (g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩) =
        g (n := n + 3) u ⟨0, Nat.zero_lt_succ (n + 1)⟩ :=
      strandIncl_g R u (n + 2) ⟨0, Nat.zero_lt_succ n⟩
    dsimp only [upperBraidUnit]
    rw [Units.val_mul, val_unitG, mul_assoc, ← hg0]
    have hcoe : (↑(Units.map (strandIncl R u (n + 2)).toMonoidHom (upperBraidUnit u n)) :
        GeneralizedTypeB R u (n + 3)) =
        strandIncl R u (n + 2) (upperBraidUnit u n : GeneralizedTypeB R u (n + 2)) := rfl
    rw [hcoe, ← map_mul, ih, cosetRep_succ u (Nat.zero_le (n + 1))]

private lemma inv_upperBraidUnit_mem_typeAHom (n : ℕ) :
    ∃ z : TauCeti.TypeAHeckeAlgebra R u (n + 2),
      (↑(upperBraidUnit (R := R) u n)⁻¹ : GeneralizedTypeB R u (n + 2)) =
        typeAHom R u (n + 2) z := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    dsimp only [upperBraidUnit]
    simp
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨TauCeti.TypeAHeckeAlgebra.strandIncl R u (n + 2) z *
      (↑(TauCeti.TypeAHeckeAlgebra.unitT (n := n + 3) u (Fin.last (n + 1)))⁻¹ :
        TauCeti.TypeAHeckeAlgebra R u (n + 3)), ?_⟩
    dsimp only [upperBraidUnit]
    rw [mul_inv_rev, Units.val_mul, map_mul, ← strandIncl_typeAHom, ← hz, typeAHom_inv_unitT]
    rfl

/-- Commutator identity for `(t'_{n+1})^k` and `t` in `GeneralizedTypeB R u (n + 2)`. -/
private lemma conjLoop_last_zpow_commutator_t (n : ℕ) (k : ℤ) :
    ((unitConjLoop (R := R) u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * t u -
      t u * ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) =
    ((u : R) - ↑u⁻¹) •
      ((strandIncl R u (n + 1)
            (((unitT u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1))) *
          ((unitConjLoop u (Fin.last (n + 1)) ^ (1 : ℤ) : (GeneralizedTypeB R u (n + 2))ˣ) :
            GeneralizedTypeB R u (n + 2)) * cosetRep u (n + 1) 0 -
        ((unitConjLoop u (Fin.last (n + 1)) ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
            GeneralizedTypeB R u (n + 2)) * cosetRep u (n + 1) 0) *
        (↑(upperBraidUnit u n)⁻¹ : GeneralizedTypeB R u (n + 2))) := by
  set U : (GeneralizedTypeB R u (n + 2))ˣ := upperBraidUnit (R := R) u n
  set Uinv : GeneralizedTypeB R u (n + 2) := ((U⁻¹ : (GeneralizedTypeB R u (n + 2))ˣ) :
    GeneralizedTypeB R u (n + 2))
  have hU_t : Commute (U : GeneralizedTypeB R u (n + 2)) (t u) := by
    rw [commute_iff_eq, ← val_unitT, ← Units.val_mul, ← Units.val_mul,
      (commute_upperBraidUnit_unitT u n).eq]
  have hU_tpow : ∀ m : ℤ,
      Commute (U : GeneralizedTypeB R u (n + 2))
        (((unitT (n := n + 1) u ^ m : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2))) := fun m ↦ by
    rw [commute_iff_eq, ← Units.val_mul, ← Units.val_mul,
      ((commute_upperBraidUnit_unitT u n).zpow_right m).eq]
  have hconj : ((unitConjLoop (R := R) u (Fin.last (n + 1)) ^ k :
        (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2)) =
      (U : GeneralizedTypeB R u (n + 2)) *
        ((unitConjLoop u ⟨1, by omega⟩ ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) * Uinv := by
    rw [← upperBraidUnit_conj_conjLoop_one u n, conj_zpow]
    dsimp only [U, Uinv]
    simp only [Units.val_mul, mul_assoc]
  have hbase := conjLoop_one_zpow_commutator_t (R := R) (n := n) u k
  have h1 := congrArg (fun x ↦ (U : GeneralizedTypeB R u (n + 2)) * x * Uinv) hbase
  have hlhs : (U : GeneralizedTypeB R u (n + 2)) *
      (((unitConjLoop u ⟨1, by omega⟩ ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) * t u -
        t u * ((unitConjLoop u ⟨1, by omega⟩ ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2))) * Uinv =
      ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) * t u -
        t u * ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) := by
    have hUinv_t : Uinv * t u = t u * Uinv := by
      dsimp only [Uinv]
      rw [← val_unitT, ← Units.val_mul, ← Units.val_mul,
        ((commute_upperBraidUnit_unitT u n).inv_left).eq]
    rw [mul_sub, sub_mul, hconj]
    simp only [mul_assoc]
    rw [← hUinv_t, ← mul_assoc (U : GeneralizedTypeB R u (n + 2)) (t u), hU_t.eq,
      mul_assoc (t u : GeneralizedTypeB R u (n + 2)) (U : GeneralizedTypeB R u (n + 2))]
  have hst := (strandIncl_unitT_zpow (R := R) (n := n) u k).symm
  rw [hlhs, mul_smul_comm, smul_mul_assoc] at h1
  rw [h1]
  congr 1
  rw [mul_sub, sub_mul]
  have hc0_1 := (conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := n + 1) u 1).symm
  have hc0_k1 := (conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := n + 1) u (k + 1)).symm
  set tk1 : GeneralizedTypeB R u (n + 2) :=
    ((unitT (n := n + 1) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) : GeneralizedTypeB R u (n + 2))
  set tk0 : GeneralizedTypeB R u (n + 1) :=
    ((unitT (n := n) u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1))
  set tk1_succ : GeneralizedTypeB R u (n + 2) :=
    ((unitT (n := n + 1) u ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tp1 : GeneralizedTypeB R u (n + 2) :=
    ((unitConjLoop u (Fin.last (n + 1)) ^ (1 : ℤ) : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tpk1 : GeneralizedTypeB R u (n + 2) :=
    ((unitConjLoop u (Fin.last (n + 1)) ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  have ht1 : (U : GeneralizedTypeB R u (n + 2)) *
      (tk1 * g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u) =
      strandIncl R u (n + 1) tk0 * tp1 * cosetRep u (n + 1) 0 := by
    calc (U : GeneralizedTypeB R u (n + 2)) *
            (tk1 * g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u)
        = ((U : GeneralizedTypeB R u (n + 2)) * tk1) *
            g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u := by simp only [mul_assoc]
      _ = tk1 * ((U : GeneralizedTypeB R u (n + 2)) *
            g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩) * t u := by
          dsimp only [tk1]
          rw [(hU_tpow k).eq]; simp only [mul_assoc]
      _ = strandIncl R u (n + 1) tk0 * (cosetRep u (n + 1) 0 * t u) := by
          rw [upperBraidUnit_mul_g_zero u n]
          dsimp only [tk1, tk0]
          rw [← hst, mul_assoc]
      _ = strandIncl R u (n + 1) tk0 * tp1 * cosetRep u (n + 1) 0 := by
          have ht_eq : (t u : GeneralizedTypeB R u (n + 2)) =
              ((unitT (n := n + 1) u ^ (1 : ℤ) : (GeneralizedTypeB R u (n + 2))ˣ) :
                GeneralizedTypeB R u (n + 2)) := by simp
          rw [ht_eq, hc0_1]
          dsimp only [tp1]
          rw [mul_assoc]
  have ht2 : (U : GeneralizedTypeB R u (n + 2)) *
      (g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * tk1_succ) =
      tpk1 * cosetRep u (n + 1) 0 := by
    rw [← mul_assoc, upperBraidUnit_mul_g_zero u n]
    exact hc0_k1
  change (U : GeneralizedTypeB R u (n + 2)) *
        (tk1 * g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * t u) * Uinv -
      (U : GeneralizedTypeB R u (n + 2)) *
        (g (n := n + 2) u ⟨0, Nat.zero_lt_succ n⟩ * tk1_succ) * Uinv =
    (strandIncl R u (n + 1) tk0 * tp1 * cosetRep u (n + 1) 0 -
      tpk1 * cosetRep u (n + 1) 0) * Uinv
  rw [ht1, ht2, ← sub_mul]

/-- Commutator identity for `(t'_{n+1})^k` and `t⁻¹` in `GeneralizedTypeB R u (n + 2)`. -/
private lemma conjLoop_last_zpow_commutator_inv_t (n : ℕ) (k : ℤ) :
    ((unitConjLoop (R := R) u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * (↑(unitT (n := n + 1) u)⁻¹ : GeneralizedTypeB R u (n + 2)) -
      (↑(unitT (n := n + 1) u)⁻¹ : GeneralizedTypeB R u (n + 2)) *
        ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) =
    ((u : R) - ↑u⁻¹) •
      ((strandIncl R u (n + 1)
            (((unitT (n := n) u ^ (-1 : ℤ) : (GeneralizedTypeB R u (n + 1))ˣ) :
              GeneralizedTypeB R u (n + 1))) *
          ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
            GeneralizedTypeB R u (n + 2)) * cosetRep u (n + 1) 0 -
        strandIncl R u (n + 1)
            (((unitT (n := n) u ^ (k - 1) : (GeneralizedTypeB R u (n + 1))ˣ) :
              GeneralizedTypeB R u (n + 1))) * cosetRep u (n + 1) 0) *
        (↑(upperBraidUnit u n)⁻¹ : GeneralizedTypeB R u (n + 2))) := by
  set U : (GeneralizedTypeB R u (n + 2))ˣ := upperBraidUnit (R := R) u n
  set Uinv : GeneralizedTypeB R u (n + 2) := ((U⁻¹ : (GeneralizedTypeB R u (n + 2))ˣ) :
    GeneralizedTypeB R u (n + 2))
  set tinv : GeneralizedTypeB R u (n + 2) :=
    (((unitT (n := n + 1) u)⁻¹ : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tp : GeneralizedTypeB R u (n + 2) :=
    ((unitConjLoop u (Fin.last (n + 1)) ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tp1 : GeneralizedTypeB R u (n + 2) :=
    ((unitConjLoop u (Fin.last (n + 1)) ^ (1 : ℤ) : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tpk1 : GeneralizedTypeB R u (n + 2) :=
    ((unitConjLoop u (Fin.last (n + 1)) ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
      GeneralizedTypeB R u (n + 2))
  set tk0 : GeneralizedTypeB R u (n + 1) :=
    ((unitT (n := n) u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1))
  set tk0_sub : GeneralizedTypeB R u (n + 1) :=
    ((unitT (n := n) u ^ (k - 1) : (GeneralizedTypeB R u (n + 1))ˣ) :
      GeneralizedTypeB R u (n + 1))
  set tk0_neg1 : GeneralizedTypeB R u (n + 1) :=
    ((unitT (n := n) u ^ (-1 : ℤ) : (GeneralizedTypeB R u (n + 1))ˣ) :
      GeneralizedTypeB R u (n + 1))
  set c0 : GeneralizedTypeB R u (n + 2) := cosetRep u (n + 1) 0
  have h1 := congrArg (fun x ↦ -(tinv * x * tinv)) (conjLoop_last_zpow_commutator_t (R := R) u n k)
  have hlhs : -(tinv * (tp * t u - t u * tp) * tinv) = tp * tinv - tinv * tp := by
    have ht_inv : (t u : GeneralizedTypeB R u (n + 2)) * tinv = 1 := by
      rw [← val_unitT]; exact Units.mul_inv (unitT (n := n + 1) u)
    have hinv_t : tinv * (t u : GeneralizedTypeB R u (n + 2)) = 1 := by
      rw [← val_unitT]; exact Units.inv_mul (unitT (n := n + 1) u)
    rw [mul_sub, sub_mul]
    calc -(tinv * (tp * t u) * tinv - tinv * (t u * tp) * tinv)
        = (tinv * t u) * tp * tinv - tinv * tp * (t u * tinv) := by
          simp only [mul_assoc]; abel
      _ = _ := by rw [hinv_t, ht_inv, one_mul, mul_one]
  change -(tinv * (tp * t u - t u * tp) * tinv) =
    -(tinv * (((u : R) - ↑u⁻¹) •
      ((strandIncl R u (n + 1) tk0 * tp1 * c0 - tpk1 * c0) * Uinv)) * tinv) at h1
  rw [hlhs, mul_smul_comm, smul_mul_assoc, ← smul_neg] at h1
  change tp * tinv - tinv * tp =
    ((u : R) - ↑u⁻¹) • ((strandIncl R u (n + 1) tk0_neg1 * tp * c0 -
      strandIncl R u (n + 1) tk0_sub * c0) * Uinv)
  rw [h1]
  congr 1
  have hUinv_tinv : Uinv * tinv = tinv * Uinv := by
    dsimp only [Uinv, tinv]
    rw [← Units.val_mul, ← Units.val_mul,
      ((commute_upperBraidUnit_unitT u n).inv_left.inv_right).eq]
  have hst : ∀ m : ℤ, _ := fun m ↦ (strandIncl_unitT_zpow (R := R) (n := n) u m).symm
  have hc0_1 : tp1 * c0 =
      c0 * ((unitT (n := n + 1) u ^ (1 : ℤ) : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) :=
    conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := n + 1) u 1
  have hc0_k1 : tpk1 * c0 =
      c0 * ((unitT (n := n + 1) u ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) :=
    conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := n + 1) u (k + 1)
  have hc0_k : c0 * ((unitT (n := n + 1) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) = tp * c0 :=
    (conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := n + 1) u k).symm
  have hpush : tinv * ((strandIncl R u (n + 1) tk0 * tp1 * c0 - tpk1 * c0) * Uinv) * tinv =
      (tinv * (strandIncl R u (n + 1) tk0 * (tp1 * c0) * tinv) -
        tinv * ((tpk1 * c0) * tinv)) * Uinv := by
    simp only [mul_sub, sub_mul, mul_assoc, hUinv_tinv]
  rw [hpush, ← neg_mul, neg_sub]
  congr 1
  have hterm1 : tinv * (strandIncl R u (n + 1) tk0 * (tp1 * c0) * tinv) =
      strandIncl R u (n + 1) tk0_sub * c0 := by
    rw [hc0_1, zpow_one, mul_assoc (strandIncl R u (n + 1) tk0), mul_assoc c0,
      show ((unitT (n := n + 1) u : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * tinv = 1 from Units.mul_inv (unitT (n := n + 1) u),
      mul_one, ← mul_assoc]
    dsimp only [tk0, tk0_sub]
    rw [← hst k]
    have hpow : tinv *
        ((unitT (n := n + 1) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) =
        ((unitT (n := n + 1) u ^ (k - 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) := by
      change (↑((unitT (n := n + 1) u)⁻¹ * unitT (n := n + 1) u ^ k) :
        GeneralizedTypeB R u (n + 2)) = _
      congr 1
      rw [← zpow_neg_one, ← zpow_add, sub_eq_add_neg, add_comm (-1 : ℤ) k]
    rw [hpow, hst (k - 1)]
  have hterm2 : tinv * ((tpk1 * c0) * tinv) = strandIncl R u (n + 1) tk0_neg1 * tp * c0 := by
    rw [hc0_k1, mul_assoc c0]
    have hpow : ((unitT (n := n + 1) u ^ (k + 1) : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) * tinv =
        ((unitT (n := n + 1) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
          GeneralizedTypeB R u (n + 2)) := by
      change (↑(unitT (n := n + 1) u ^ (k + 1) * (unitT (n := n + 1) u)⁻¹) :
        GeneralizedTypeB R u (n + 2)) = _
      congr 1
      rw [zpow_add_one, mul_inv_cancel_right]
    have htinv_eq : tinv = strandIncl R u (n + 1) tk0_neg1 := by
      dsimp only [tinv, tk0_neg1]
      rw [zpow_neg_one, ← strandIncl_inv_unitT]
    rw [hpow, hc0_k, htinv_eq, ← mul_assoc]
  rw [hterm1, hterm2]

/-- Conjugated basis candidate element `(t'_0)^{f 0} ... (t'_{n-1})^{f (n-1)} * typeAHom (T_w)`. -/
private noncomputable def conjLoopElem {n : ℕ}
    (p : (Fin n → ℤ) × Equiv.Perm (Fin n)) : GeneralizedTypeB R u n :=
  conjLoopMonomial u p.1 *
    typeAHom R u n (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) p.2)

variable (R) in
/-- Filtered $R$-submodule spanned by `conjLoopElem u (f, w)` with `∑ i, (f i).natAbs ≤ N`. -/
private noncomputable def conjDegSubmodule (n N : ℕ) :
    Submodule R (GeneralizedTypeB R u n) :=
  Submodule.span R {y | ∃ p : (Fin n → ℤ) × Equiv.Perm (Fin n),
    (∑ i, (p.1 i).natAbs) ≤ N ∧ y = conjLoopElem u p}

/-- Every `conjLoopElem` of $\ell^1$-degree $\le N$ lies in `loopDegSubmodule R u n N`. -/
private lemma conjDegSubmodule_le_loopDegSubmodule (n N : ℕ) :
    conjDegSubmodule R u n N ≤ loopDegSubmodule R u n N := by
  have hunitConj : ∀ (j : Fin n) (k : ℤ) {M : ℕ} {y : GeneralizedTypeB R u n},
      y ∈ loopDegSubmodule R u n M →
        ((unitConjLoop u j ^ k : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) * y ∈
          loopDegSubmodule R u n (M + k.natAbs) := by
    intro ⟨j, hj⟩
    induction j with
    | zero =>
      intro k M y hy
      rcases n with _ | m
      · omega
      change ((unitConjLoop u (0 : Fin (m + 1)) ^ k : _) : _) * y ∈ _
      rw [unitConjLoop_zero, ← unitLoop_zero]
      exact unitLoop_zpow_mul_mem_loopDegSubmodule u (0 : Fin (m + 1)) k hy
    | succ j ih =>
      intro k M y hy
      rcases n with _ | m
      · omega
      have hconj : unitConjLoop (R := R) u ⟨j + 1, hj⟩ ^ k =
          unitG (n := m + 1) u ⟨j, by omega⟩ *
            unitConjLoop u (⟨j, by omega⟩ : Fin m).castSucc ^ k *
            (unitG (n := m + 1) u ⟨j, by omega⟩)⁻¹ := by
        rw [show (⟨j + 1, hj⟩ : Fin (m + 1)) = (⟨j, by omega⟩ : Fin m).succ from rfl,
          unitConjLoop_succ, conj_zpow]
      rw [hconj, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc]
      have h1 : (↑(unitG (n := m + 1) u ⟨j, by omega⟩)⁻¹ : GeneralizedTypeB R u (m + 1)) * y ∈
          loopDegSubmodule R u (m + 1) M := by
        rw [val_inv_unitG, sub_mul, ← Algebra.smul_def]
        exact sub_mem (g_mul_mem_loopDegSubmodule u ⟨j, by omega⟩ hy) (Submodule.smul_mem _ _ hy)
      have h2 := ih (by omega) k h1
      rw [val_unitG]
      exact g_mul_mem_loopDegSubmodule u ⟨j, by omega⟩ h2
  rw [conjDegSubmodule, Submodule.span_le]
  rintro _ ⟨⟨f, w⟩, hf, rfl⟩
  unfold conjLoopElem conjLoopMonomial
  have htw : typeAHom R u n (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) w) ∈
      loopDegSubmodule R u n 0 := by
    have h0 := mul_typeAHom_mem_loopDegSubmodule u (one_mem_loopDegSubmodule u n)
      (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) w)
    rwa [one_mul] at h0
  have hlist : ∀ (l : List (Fin n)) {M : ℕ} {y : GeneralizedTypeB R u n},
      y ∈ loopDegSubmodule R u n M →
      (l.map fun i ↦ ((unitConjLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)).prod * y ∈
        loopDegSubmodule R u n (M + (l.map fun i ↦ (f i).natAbs).sum) := by
    intro l
    induction l with
    | nil => intro M y hy; simpa using hy
    | cons i l ih =>
      intro M y hy
      simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_assoc]
      have hstep := hunitConj i (f i) (ih hy)
      simpa only [add_assoc, add_comm (f i).natAbs] using hstep
  have htot := hlist (List.finRange n) htw
  refine loopDegSubmodule_mono u ?_ htot
  simpa [Fin.sum_univ_def] using hf

variable (R) in
private def MulTClosed : ℕ → Prop
  | 0 => True
  | m + 1 => ∀ (M : ℕ) (e : ℤ), e.natAbs ≤ 1 → ∀ y ∈ loopDegSubmodule R u (m + 1) M,
      y * ((unitT u ^ e : (GeneralizedTypeB R u (m + 1))ˣ) : GeneralizedTypeB R u (m + 1)) ∈
        loopDegSubmodule R u (m + 1) (M + 1)

/-- Equality of filtered submodules `loopDegSubmodule R u n N = conjDegSubmodule R u n N`. -/
private lemma loopDegSubmodule_eq_conjDegSubmodule (n N : ℕ) :
    loopDegSubmodule R u n N = conjDegSubmodule R u n N := by
  suffices hall : ∀ m : ℕ,
      (∀ K : ℕ, loopDegSubmodule R u m K ≤ conjDegSubmodule R u m K) ∧ MulTClosed R u m from
    le_antisymm ((hall n).1 N) (conjDegSubmodule_le_loopDegSubmodule u n N)
  intro m
  induction m with
  | zero =>
    refine ⟨fun K ↦ ?_, trivial⟩
    rw [loopDegSubmodule_le_iff]
    intro f x _
    have hf0 : f = 0 := Subsingleton.elim _ _
    subst hf0
    rw [loopMonomial_zero, one_mul]
    set cs0 := TauCeti.permCoxeterSystem 0
    have hx := (TauCeti.TypeAHeckeAlgebra.basisTw (R := R) u cs0).sum_repr x
    rw [← hx, map_sum]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(0, w), by simp, ?_⟩)
    rw [conjLoopElem, conjLoopMonomial_zero, one_mul]
    simp [cs0, TauCeti.TypeAHeckeAlgebra.coe_basisTw]
  | succ n ih =>
    rcases ih with ⟨ihn, iht⟩
    let stageBall : ℕ → Submodule R (GeneralizedTypeB R u (n + 1)) := fun M ↦
      Submodule.span R {z | ∃ (j : Fin (n + 1)) (k : ℤ) (a : GeneralizedTypeB R u n),
        k.natAbs ≤ M ∧ a ∈ loopDegSubmodule R u n (M - k.natAbs) ∧
        z = strandIncl R u n a *
          ((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
            GeneralizedTypeB R u (n + 1)) * cosetRep u n j}
    have hball_mono : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → stageBall M₁ ≤ stageBall M₂ :=
      fun h ↦ Submodule.span_mono fun _ ⟨j, k, a, hk, ha, hz⟩ ↦
        ⟨j, k, a, le_trans hk h, loopDegSubmodule_mono u (by omega) ha, hz⟩
    have hball_le_conj : ∀ M : ℕ, stageBall M ≤ conjDegSubmodule R u (n + 1) M := by
      intro M
      rw [Submodule.span_le]
      rintro _ ⟨j, k, a, hk, ha, rfl⟩
      have ha' : a ∈ conjDegSubmodule R u n (M - k.natAbs) := ihn (M - k.natAbs) ha
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add, add_mul, add_mul]; exact add_mem hx hy)
        (fun r x _ hx ↦ by
          rw [map_smul, smul_mul_assoc, smul_mul_assoc]
          exact Submodule.smul_mem _ r hx) ha'
      rintro _ ⟨⟨f₀, v⟩, hf₀, rfl⟩
      dsimp only [conjLoopElem]
      rw [map_mul, mul_assoc (strandIncl R u n (conjLoopMonomial u f₀)),
        (commute_conjLoop_last_strandIncl_typeAHom u k _).symm.eq,
        ← mul_assoc (strandIncl R u n (conjLoopMonomial u f₀)), ← conjLoopMonomial_snoc,
        mul_assoc (conjLoopMonomial u (Fin.snoc f₀ k)), strandIncl_typeAHom, cosetRep, ← map_mul]
      set hA := TauCeti.TypeAHeckeAlgebra.strandIncl R u n
        (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) v) * typeACosetRep u n j
      set cs1 := TauCeti.permCoxeterSystem (n + 1)
      have hrepr := (TauCeti.TypeAHeckeAlgebra.basisTw (R := R) u cs1).sum_repr hA
      rw [← hrepr, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun w _ ↦ ?_
      rw [map_smul, mul_smul_comm]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Fin.snoc f₀ k, w), ?_, ?_⟩)
      · rw [Fin.sum_univ_castSucc]
        dsimp only at hf₀
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
      · simp [conjLoopElem, cs1, TauCeti.TypeAHeckeAlgebra.coe_basisTw]
    have hball_mul_typeA : ∀ {M : ℕ} {z : GeneralizedTypeB R u (n + 1)},
        z ∈ stageBall M → ∀ h : TauCeti.TypeAHeckeAlgebra R u (n + 1),
          z * typeAHom R u (n + 1) h ∈ stageBall M := by
      intro M z hz h
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
        (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hz
      rintro _ ⟨j, k, a, hk, ha, rfl⟩
      rw [mul_assoc, cosetRep, ← map_mul]
      set q := typeACosetRep (R := R) u n j * h
      have hq : q = typeACosetEquiv R u n ((typeACosetEquiv R u n).symm q) :=
        (LinearEquiv.apply_symm_apply _ _).symm
      rw [hq, typeACosetEquiv_apply, map_sum, Finset.mul_sum]
      refine Submodule.sum_mem _ fun m' _ ↦ ?_
      rw [map_mul, ← strandIncl_typeAHom, ← cosetRep, ← mul_assoc,
        mul_assoc (strandIncl R u n a),
        (commute_conjLoop_last_strandIncl_typeAHom u k _).eq,
        ← mul_assoc (strandIncl R u n a), ← map_mul]
      exact Submodule.subset_span ⟨m', k, a * typeAHom R u n ((typeACosetEquiv R u n).symm q m'),
        hk, mul_typeAHom_mem_loopDegSubmodule u ha _, rfl⟩
    have hball_mul_g : ∀ {M : ℕ} (i : Fin n) {z : GeneralizedTypeB R u (n + 1)},
        z ∈ stageBall M → z * g (n := n + 1) u i ∈ stageBall M := by
      intro M i z hz
      rw [← typeAHom_T]
      exact hball_mul_typeA hz _
    have hball_mul_t : ∀ {M : ℕ} (e : ℤ), e.natAbs ≤ 1 →
        ∀ {z : GeneralizedTypeB R u (n + 1)}, z ∈ stageBall M →
          z * ((unitT u ^ e : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1)) ∈
            stageBall (M + 1) := by
      intro M e he z hz
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
      · simpa using hball_mono (Nat.le_succ M) hz
      · refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
          (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hz
        rintro _ ⟨j, k, a, hk, ha, rfl⟩
        rcases n with _ | d
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [hlast0, Fin.val_zero, cosetRep_self, mul_one, unitConjLoop_zero]
          change strandIncl R u 0 a * ↑(unitT (n := 0) u ^ k) * ↑(unitT (n := 0) u ^ (1 : ℤ)) ∈ _
          rw [mul_assoc, ← Units.val_mul, ← zpow_add]
          refine Submodule.subset_span ⟨0, k + 1, a, ?_, loopDegSubmodule_mono u (by omega) ha,
            by simp [cosetRep_self, hlast0]⟩
          have := Int.natAbs_add_le k 1; simpa using le_trans this (Nat.add_le_add_right hk 1)
        · have hiter : ∀ (r : ℤ) {K : ℕ} {x : GeneralizedTypeB R u (d + 1)},
              x ∈ loopDegSubmodule R u (d + 1) K →
              x * ↑(unitT (n := d) u ^ r) ∈ loopDegSubmodule R u (d + 1) (K + r.natAbs) := by
            intro r
            induction r using Int.induction_on with
            | zero => intro K x hx; simpa using hx
            | succ l ihl =>
              intro K x hx
              have hnat : ((l : ℤ) + 1).natAbs = l + 1 := by omega
              rw [hnat, zpow_add_one, Units.val_mul, ← mul_assoc]
              have h1 := ihl hx
              rw [Int.natAbs_natCast] at h1
              have h2 := iht (K + l) 1 (by simp) _ h1
              simpa only [zpow_one, add_assoc] using h2
            | pred l ihl =>
              intro K x hx
              have hnat : (-(l : ℤ) - 1).natAbs = l + 1 := by omega
              rw [hnat, sub_eq_add_neg, zpow_add, Units.val_mul, ← mul_assoc]
              have h1 := ihl hx
              rw [Int.natAbs_neg, Int.natAbs_natCast] at h1
              simpa only [add_assoc] using iht (K + l) (-1) (by simp) _ h1
          by_cases hj0 : j.1 = 0
          · have hj' : j = 0 := Fin.ext hj0
            subst hj'
            simp only [Fin.val_zero, mul_assoc]
            rw [← mul_assoc ↑(unitConjLoop u (Fin.last (d + 1)) ^ k) (cosetRep u (d + 1) 0),
              conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := d + 1) u k,
              mul_assoc (cosetRep u (d + 1) 0), ← Units.val_mul, ← zpow_add,
              ← conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := d + 1) u (k + 1),
              ← mul_assoc]
            refine Submodule.subset_span ⟨0, k + 1, a, ?_,
              loopDegSubmodule_mono u (by omega) ha, by simp [mul_assoc]⟩
            have := Int.natAbs_add_le k 1
            exact le_trans this (Nat.add_le_add_right hk 1)
          · have hj_pos : 1 ≤ j.1 := by omega
            have hc_comm :=
              (commute_t_zpow_cosetRep_of_pos (R := R) (n := d + 1) u hj_pos 1).symm.eq
            rw [mul_assoc _ (cosetRep u (d + 1) j), hc_comm, zpow_one, val_unitT]
            simp only [← mul_assoc]
            rw [mul_assoc (strandIncl R u (d + 1) a) _ (t u)]
            have hcomm := eq_add_of_sub_eq (conjLoop_last_zpow_commutator_t (R := R) u d k)
            rw [hcomm, mul_add, add_mul]
            refine add_mem ?_ ?_
            · obtain ⟨zU, hzU⟩ := inv_upperBraidUnit_mem_typeAHom (R := R) u d
              have hcj : typeAHom R u (d + 2) zU * cosetRep u (d + 1) j =
                  typeAHom R u (d + 2) (zU * typeACosetRep u (d + 1) j) := by
                rw [cosetRep, ← map_mul]
              rw [mul_smul_comm, smul_mul_assoc]
              refine Submodule.smul_mem _ _ ?_
              rw [← mul_assoc (strandIncl R u (d + 1) a), mul_assoc _ _ (cosetRep u (d + 1) j),
                hzU, hcj]
              refine hball_mul_typeA ?_ _
              rw [mul_sub]
              refine sub_mem ?_ ?_
              · rw [← mul_assoc, ← mul_assoc, ← map_mul]
                refine Submodule.subset_span ⟨0, 1, a * ↑(unitT (n := d) u ^ k), by simp, ?_, rfl⟩
                have h1' := hiter k ha
                exact loopDegSubmodule_mono u (by omega) h1'
              · rw [← mul_assoc]
                refine Submodule.subset_span ⟨0, k + 1, a, ?_,
                  loopDegSubmodule_mono u (by omega) ha, rfl⟩
                have := Int.natAbs_add_le k 1; simpa using le_trans this (Nat.add_le_add_right hk 1)
            · have hst : (t u : GeneralizedTypeB R u (d + 2)) = strandIncl R u (d + 1) (t u) :=
                (strandIncl_t R u d).symm
              rw [hst, ← mul_assoc (strandIncl R u (d + 1) a), ← map_mul]
              refine Submodule.subset_span ⟨j, k, a * t u, by omega, ?_, rfl⟩
              have hat := iht (M - k.natAbs) 1 (by simp) a ha
              simp only [zpow_one, val_unitT] at hat
              exact loopDegSubmodule_mono u (by omega) hat
      · refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact add_mem hx hy)
          (fun r x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx) hz
        rintro _ ⟨j, k, a, hk, ha, rfl⟩
        rcases n with _ | d
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [hlast0, Fin.val_zero, cosetRep_self, mul_one, unitConjLoop_zero]
          change strandIncl R u 0 a * ↑(unitT (n := 0) u ^ k) * ↑(unitT (n := 0) u ^ (-1 : ℤ)) ∈ _
          rw [mul_assoc, ← Units.val_mul, ← zpow_add]
          refine Submodule.subset_span ⟨0, k + (-1), a, ?_,
            loopDegSubmodule_mono u (by omega) ha, by simp [cosetRep_self, hlast0]⟩
          have := Int.natAbs_add_le k (-1); simpa using le_trans this (Nat.add_le_add_right hk 1)
        · have hiter : ∀ (r : ℤ) {K : ℕ} {x : GeneralizedTypeB R u (d + 1)},
              x ∈ loopDegSubmodule R u (d + 1) K →
              x * ↑(unitT (n := d) u ^ r) ∈ loopDegSubmodule R u (d + 1) (K + r.natAbs) := by
            intro r
            induction r using Int.induction_on with
            | zero => intro K x hx; simpa using hx
            | succ l ihl =>
              intro K x hx
              have hnat : ((l : ℤ) + 1).natAbs = l + 1 := by omega
              rw [hnat, zpow_add_one, Units.val_mul, ← mul_assoc]
              have h1 := ihl hx
              rw [Int.natAbs_natCast] at h1
              have h2 := iht (K + l) 1 (by simp) _ h1
              simpa only [zpow_one, add_assoc] using h2
            | pred l ihl =>
              intro K x hx
              have hnat : (-(l : ℤ) - 1).natAbs = l + 1 := by omega
              rw [hnat, sub_eq_add_neg, zpow_add, Units.val_mul, ← mul_assoc]
              have h1 := ihl hx
              rw [Int.natAbs_neg, Int.natAbs_natCast] at h1
              simpa only [add_assoc] using iht (K + l) (-1) (by simp) _ h1
          by_cases hj0 : j.1 = 0
          · have hj' : j = 0 := Fin.ext hj0
            subst hj'
            simp only [Fin.val_zero, mul_assoc]
            rw [← mul_assoc ↑(unitConjLoop u (Fin.last (d + 1)) ^ k) (cosetRep u (d + 1) 0),
              conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := d + 1) u k,
              mul_assoc (cosetRep u (d + 1) 0), ← Units.val_mul, ← zpow_add,
              ← conjLoop_last_zpow_mul_cosetRep_zero (R := R) (n := d + 1) u (k + (-1)),
              ← mul_assoc]
            refine Submodule.subset_span ⟨0, k + (-1), a, ?_,
              loopDegSubmodule_mono u (by omega) ha, by simp [mul_assoc]⟩
            have := Int.natAbs_add_le k (-1)
            simpa using le_trans this (Nat.add_le_add_right hk 1)
          · have hj_pos : 1 ≤ j.1 := by omega
            have hc_comm :=
              (commute_t_zpow_cosetRep_of_pos (R := R) (n := d + 1) u hj_pos (-1)).symm.eq
            rw [mul_assoc _ (cosetRep u (d + 1) j), hc_comm, zpow_neg_one]
            simp only [← mul_assoc]
            rw [mul_assoc (strandIncl R u (d + 1) a) _ ↑(unitT (n := d + 1) u)⁻¹]
            have hcomm := eq_add_of_sub_eq (conjLoop_last_zpow_commutator_inv_t (R := R) u d k)
            rw [hcomm, mul_add, add_mul]
            refine add_mem ?_ ?_
            · obtain ⟨zU, hzU⟩ := inv_upperBraidUnit_mem_typeAHom (R := R) u d
              have hcj : typeAHom R u (d + 2) zU * cosetRep u (d + 1) j =
                  typeAHom R u (d + 2) (zU * typeACosetRep u (d + 1) j) := by
                rw [cosetRep, ← map_mul]
              rw [mul_smul_comm, smul_mul_assoc]
              refine Submodule.smul_mem _ _ ?_
              rw [← mul_assoc (strandIncl R u (d + 1) a), mul_assoc _ _ (cosetRep u (d + 1) j),
                hzU, hcj]
              refine hball_mul_typeA ?_ _
              rw [mul_sub]
              refine sub_mem ?_ ?_
              · rw [← mul_assoc, ← mul_assoc, ← map_mul]
                refine Submodule.subset_span
                  ⟨0, k, a * ↑(unitT (n := d) u ^ (-1 : ℤ)), by omega, ?_, rfl⟩
                have hat := iht (M - k.natAbs) (-1) (by simp) a ha
                exact loopDegSubmodule_mono u (by omega) hat
              · refine Submodule.subset_span
                  ⟨0, 0, a * ↑(unitT (n := d) u ^ (k - 1)), by simp, ?_,
                    by simp [← mul_assoc, map_mul]⟩
                have hk1_abs : (k - 1).natAbs ≤ k.natAbs + 1 := by
                  have := Int.natAbs_add_le k (-1); simpa [sub_eq_add_neg] using this
                have h1' := hiter (k - 1) ha
                exact loopDegSubmodule_mono u (by omega) h1'
            · have hst : (↑(unitT (n := d + 1) u)⁻¹ : GeneralizedTypeB R u (d + 2)) =
                  strandIncl R u (d + 1) (↑(unitT (n := d) u)⁻¹) :=
                (strandIncl_inv_unitT R u d).symm
              rw [hst, ← mul_assoc (strandIncl R u (d + 1) a), ← map_mul]
              refine Submodule.subset_span ⟨j, k, a * ↑(unitT (n := d) u)⁻¹, by omega, ?_, rfl⟩
              have hat := iht (M - k.natAbs) (-1) (by simp) a ha
              simp only [zpow_neg_one] at hat
              exact loopDegSubmodule_mono u (by omega) hat
    have hball_mul_loop : ∀ (j : Fin (n + 1)) (m : ℤ) {M : ℕ} {z : GeneralizedTypeB R u (n + 1)},
        z ∈ stageBall M →
        z * ((unitLoop u j ^ m : (GeneralizedTypeB R u (n + 1))ˣ) : GeneralizedTypeB R u (n + 1)) ∈
          stageBall (M + m.natAbs) := by
      have h1 : ∀ (j : Fin (n + 1)) {M : ℕ} {z : GeneralizedTypeB R u (n + 1)},
          z ∈ stageBall M →
          z * loop u j ∈ stageBall (M + 1) ∧
          z * (↑(unitLoop u j)⁻¹ : GeneralizedTypeB R u (n + 1)) ∈ stageBall (M + 1) := by
        intro ⟨j, hj⟩
        induction j with
        | zero =>
          intro M z hz
          change z * loop u (0 : Fin (n + 1)) ∈ _ ∧ z * ↑(unitLoop u (0 : Fin (n + 1)))⁻¹ ∈ _
          rw [loop_zero, unitLoop_zero]
          exact ⟨by simpa using hball_mul_t 1 (by simp) hz,
            by simpa using hball_mul_t (-1) (by simp) hz⟩
        | succ j ihj =>
          intro M z hz
          have hstep : unitLoop (R := R) u ⟨j + 1, hj⟩ =
              unitG (n := n + 1) u ⟨j, by omega⟩ * unitLoop u ⟨j, by omega⟩ *
                unitG (n := n + 1) u ⟨j, by omega⟩ :=
            unitLoop_succ u (⟨j, by omega⟩ : Fin n)
          have hinv_g : ∀ {K : ℕ} {w : GeneralizedTypeB R u (n + 1)}, w ∈ stageBall K →
              w * (↑(unitG (n := n + 1) u ⟨j, by omega⟩)⁻¹ : GeneralizedTypeB R u (n + 1)) ∈
                stageBall K := fun {K w} hw ↦ by
            rw [val_inv_unitG, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]
            exact sub_mem (hball_mul_g ⟨j, by omega⟩ hw) (Submodule.smul_mem _ _ hw)
          constructor
          · rw [← val_unitLoop]
            rw [hstep, Units.val_mul, Units.val_mul, val_unitG, val_unitLoop, ← mul_assoc,
              ← mul_assoc]
            exact hball_mul_g ⟨j, by omega⟩ (ihj (by omega) (hball_mul_g ⟨j, by omega⟩ hz)).1
          · rw [hstep, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul,
              ← mul_assoc, ← mul_assoc]
            exact hinv_g (ihj (by omega) (hinv_g hz)).2
      intro j m
      induction m using Int.induction_on with
      | zero => intro M z hz; simpa using hz
      | succ k ihk =>
        intro M z hz
        have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by omega
        rw [hnat, zpow_add_one, Units.val_mul, ← mul_assoc, val_unitLoop]
        have hk := ihk hz
        rw [Int.natAbs_natCast] at hk
        simpa only [add_assoc] using (h1 j hk).1
      | pred k ihk =>
        intro M z hz
        have hnat : (-(k : ℤ) - 1).natAbs = k + 1 := by omega
        rw [hnat, sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg_one, ← mul_assoc]
        have hk := ihk hz
        rw [Int.natAbs_neg, Int.natAbs_natCast] at hk
        simpa only [add_assoc] using (h1 j hk).2
    have hloop_le_ball : ∀ N : ℕ, loopDegSubmodule R u (n + 1) N ≤ stageBall N := by
      intro N
      rw [loopDegSubmodule_le_iff]
      intro f x hf
      have h1 : (1 : GeneralizedTypeB R u (n + 1)) ∈ stageBall 0 :=
        Submodule.subset_span ⟨Fin.last n, 0, 1, by simp, one_mem_loopDegSubmodule u n,
          by simp [cosetRep_self]⟩
      have hfin : ∀ s : Finset (Fin (n + 1)),
          loopMonomial u (∑ i ∈ s, Pi.single i (f i)) ∈
            stageBall (∑ i ∈ s, (f i).natAbs) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          simpa using h1
        | cons i s hi ihs =>
          rw [Finset.sum_cons, Finset.sum_cons,
            add_comm (Pi.single (M := fun _ ↦ ℤ) i (f i)),
            loopMonomial_add, loopMonomial_single, add_comm (f i).natAbs]
          exact hball_mul_loop i (f i) ihs
      have hf_eq : (∑ i : Fin (n + 1), Pi.single i (f i)) = f := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hmon' : loopMonomial u f ∈ stageBall N := by
        have hmon := hfin Finset.univ
        rw [hf_eq] at hmon
        exact hball_mono hf hmon
      exact hball_mul_typeA hmon' x
    refine ⟨fun K ↦ le_trans (hloop_le_ball K) (hball_le_conj K), fun M e he y hy ↦ ?_⟩
    exact conjDegSubmodule_le_loopDegSubmodule u (n + 1) (M + 1)
      (hball_le_conj (M + 1) (hball_mul_t e he (hloop_le_ball M hy)))

private def idxFinset (n N : ℕ) : Finset ((Fin n → ℤ) × Equiv.Perm (Fin n)) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun f ↦ (∑ i, (f i).natAbs) ≤ N) ×ˢ Finset.univ

private lemma mem_idxFinset {n N : ℕ} {p : (Fin n → ℤ) × Equiv.Perm (Fin n)} :
    p ∈ idxFinset n N ↔ (∑ i, (p.1 i).natAbs) ≤ N := by
  simp only [idxFinset, Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  have hi : (p.1 i).natAbs ≤ ∑ j : Fin n, (p.1 j).natAbs :=
    Finset.single_le_sum (f := fun j : Fin n ↦ (p.1 j).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hle : (p.1 i).natAbs ≤ N := le_trans hi h
  have habs := Int.abs_eq_natAbs (p.1 i)
  omega

private lemma loopDegSubmodule_eq_span_idxFinset (n N : ℕ) :
    loopDegSubmodule R u n N =
      Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ loopBasis R u n q.1) := by
  apply le_antisymm
  · rw [loopDegSubmodule_le_iff]
    intro f x hf
    set cs := TauCeti.permCoxeterSystem n
    have hx := (TauCeti.TypeAHeckeAlgebra.basisTw (R := R) u cs).sum_repr x
    rw [← hx, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem _ fun w _ ↦ ?_
    rw [map_smul, mul_smul_comm]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(f, w), mem_idxFinset.mpr hf⟩, ?_⟩)
    simp [loopBasis_apply, cs, TauCeti.TypeAHeckeAlgebra.coe_basisTw]
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    rcases q with ⟨⟨f, w⟩, hmem⟩
    dsimp only
    have hf := mem_idxFinset.mp hmem
    rw [loopBasis_apply]
    exact loopMonomial_mul_typeAHom_mem_loopDegSubmodule u f
      (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) w) hf

private lemma conjDegSubmodule_eq_span_idxFinset (n N : ℕ) :
    conjDegSubmodule R u n N =
      Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ conjLoopElem u q.1) := by
  apply le_antisymm
  · rw [conjDegSubmodule, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    exact Submodule.subset_span ⟨⟨p, mem_idxFinset.mpr hp⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    rcases q with ⟨p, hp⟩
    exact Submodule.subset_span ⟨p, mem_idxFinset.mp hp, rfl⟩

variable (R)

/-- Lambropoulou conjugated basis $\Sigma'_n$ of `GeneralizedTypeB R u n` indexed by
`(Fin n → ℤ) × Equiv.Perm (Fin n)`. -/
noncomputable def conjLoopBasis (n : ℕ) :
    Module.Basis ((Fin n → ℤ) × Equiv.Perm (Fin n)) R (GeneralizedTypeB R u n) := by
  classical
  have hli_N : ∀ N : ℕ,
      LinearIndependent R (fun q : ↥(idxFinset n N) ↦ conjLoopElem (R := R) u q.1) := fun N ↦ by
    set V := loopDegSubmodule R u n N
    have hV : V = Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ loopBasis R u n q.1) :=
      loopDegSubmodule_eq_span_idxFinset u n N
    have hli_loop : LinearIndependent R (fun q : ↥(idxFinset n N) ↦ loopBasis R u n q.1) :=
      (loopBasis R u n).linearIndependent.comp Subtype.val Subtype.val_injective
    have hmem_loop : ∀ q : ↥(idxFinset n N), loopBasis R u n q.1 ∈ V := fun q ↦ by
      rw [hV]; exact Submodule.subset_span ⟨q, rfl⟩
    have hbV_li : LinearIndependent R
        (fun q : ↥(idxFinset n N) ↦ (⟨loopBasis R u n q.1, hmem_loop q⟩ : V)) :=
      LinearIndependent.of_comp V.subtype hli_loop
    have hbV_sp : ⊤ ≤ Submodule.span R
        (Set.range fun q : ↥(idxFinset n N) ↦ (⟨loopBasis R u n q.1, hmem_loop q⟩ : V)) := by
      intro x _
      have hx : (x : GeneralizedTypeB R u n) ∈
          Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ loopBasis R u n q.1) := by
        rw [← hV]; exact x.2
      refine Submodule.span_induction (p := fun y hy ↦ (⟨y, by rw [hV]; exact hy⟩ : V) ∈ _)
        (fun y hy ↦ by rcases hy with ⟨q, rfl⟩; exact Submodule.subset_span ⟨q, rfl⟩)
        (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hx
    let bV : Module.Basis (↥(idxFinset n N)) R V := Module.Basis.mk hbV_li hbV_sp
    have : Module.Finite R V := Module.Finite.of_basis bV
    have hV_conj : V =
        Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ conjLoopElem (R := R) u q.1) :=
      (loopDegSubmodule_eq_conjDegSubmodule u n N).trans (conjDegSubmodule_eq_span_idxFinset u n N)
    have hmem_conj : ∀ q : ↥(idxFinset n N), conjLoopElem (R := R) u q.1 ∈ V := fun q ↦ by
      rw [hV_conj]; exact Submodule.subset_span ⟨q, rfl⟩
    let E : V →ₗ[R] V := bV.constr R fun q ↦ ⟨conjLoopElem u q.1, hmem_conj q⟩
    have hE_surj : Function.Surjective E := by
      intro v
      have hv : (v : GeneralizedTypeB R u n) ∈
          Submodule.span R (Set.range fun q : ↥(idxFinset n N) ↦ conjLoopElem (R := R) u q.1) := by
        rw [← hV_conj]; exact v.2
      have hrange : (⟨(v : GeneralizedTypeB R u n), v.2⟩ : V) ∈ LinearMap.range E := by
        refine Submodule.span_induction
          (p := fun y hy ↦ (⟨y, by rw [hV_conj]; exact hy⟩ : V) ∈ LinearMap.range E)
          (fun y hy ↦ by rcases hy with ⟨q, rfl⟩; exact ⟨bV q, by simp [E]⟩)
          (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb)
          (fun r _ _ ha ↦ Submodule.smul_mem _ r ha) hv
      exact hrange
    have hE_inj : Function.Injective E :=
      (OrzechProperty.bijective_of_surjective_endomorphism E hE_surj).1
    have hli_sub : LinearIndependent R
        (fun q : ↥(idxFinset n N) ↦ (⟨conjLoopElem u q.1, hmem_conj q⟩ : V)) := by
      have heq :
          (fun q : ↥(idxFinset n N) ↦ (⟨conjLoopElem u q.1, hmem_conj q⟩ : V)) = E ∘ bV := by
        ext q; simp [E]
      rw [heq]
      exact bV.linearIndependent.map' E (LinearMap.ker_eq_bot.mpr hE_inj)
    exact hli_sub.map' V.subtype V.ker_subtype
  have hli : LinearIndependent R (conjLoopElem (R := R) u (n := n)) := by
    rw [linearIndependent_iff']
    intro s c hc p hp
    let N : ℕ := s.sup fun q ↦ ∑ i, (q.1 i).natAbs
    have hs_sub : ∀ q ∈ s, q ∈ idxFinset n N := fun q hq ↦
      mem_idxFinset.mpr (Finset.le_sup (f := fun r : (Fin n → ℤ) × Equiv.Perm (Fin n) ↦
        ∑ i, (r.1 i).natAbs) hq)
    let d : ↥(idxFinset n N) → R := fun q ↦ if q.1 ∈ s then c q.1 else 0
    have hsum : ∑ q : ↥(idxFinset n N), d q • conjLoopElem (R := R) u q.1 = 0 := by
      have h1 : ∑ q : ↥(idxFinset n N), d q • conjLoopElem (R := R) u q.1 =
          ∑ q ∈ idxFinset n N, (if q ∈ s then c q else 0) • conjLoopElem u q := by
        simpa [d] using (Finset.sum_attach (idxFinset n N) fun q ↦
          (if q ∈ s then c q else 0) • conjLoopElem (R := R) u q)
      rw [h1]
      have hsub : s ⊆ idxFinset n N := fun q hq ↦ hs_sub q hq
      have h2 : ∑ q ∈ idxFinset n N, (if q ∈ s then c q else 0) • conjLoopElem (R := R) u q =
          ∑ q ∈ s, c q • conjLoopElem u q := by
        have h2a : ∑ q ∈ idxFinset n N, (if q ∈ s then c q else 0) • conjLoopElem (R := R) u q =
            ∑ q ∈ (idxFinset n N).filter (· ∈ s),
              (if q ∈ s then c q else 0) • conjLoopElem (R := R) u q := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
          have hqs : q ∉ s := fun hs ↦ hnot (Finset.mem_filter.mpr ⟨hq, hs⟩)
          simp [hqs]
        rw [h2a]
        refine Finset.sum_congr ?_ fun q hq ↦ by simp [hq]
        ext q
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
      exact h2.trans hc
    have h0 := Fintype.linearIndependent_iff.mp (hli_N N) d hsum ⟨p, hs_sub p hp⟩
    simpa [d, hp] using h0
  have hspan : ⊤ ≤ Submodule.span R (Set.range (conjLoopElem (R := R) u (n := n))) := by
    rw [← (loopBasis R u n).span_eq, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    set N := ∑ i, (p.1 i).natAbs
    have hp_in : loopBasis R u n p ∈ loopDegSubmodule R u n N := by
      rw [loopDegSubmodule_eq_span_idxFinset]
      exact Submodule.subset_span ⟨⟨p, mem_idxFinset.mpr le_rfl⟩, rfl⟩
    rw [loopDegSubmodule_eq_conjDegSubmodule] at hp_in
    refine Submodule.span_mono ?_ hp_in
    rintro _ ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  exact Module.Basis.mk hli hspan

/-- Evaluation of `conjLoopBasis` on `(f, w)`. -/
@[simp]
theorem conjLoopBasis_apply {n : ℕ} (f : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    conjLoopBasis R u n (f, w) =
      conjLoopMonomial u f *
        typeAHom R u n (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) w) := by
  simp [conjLoopBasis, conjLoopElem]

/-- Canonical $R$-linear isomorphism
`((Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n) ≃ₗ[R] GeneralizedTypeB R u n` sending
`single f x ↦ conjLoopMonomial u f * typeAHom R u n x`. -/
noncomputable def conjLoopTypeAEquiv (n : ℕ) :
    ((Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) ≃ₗ[R] GeneralizedTypeB R u n :=
  (finsuppProdEquiv R u n).symm.trans (conjLoopBasis R u n).repr.symm

/-- Evaluation of `conjLoopTypeAEquiv` on `Finsupp.single f x`. -/
@[simp]
theorem conjLoopTypeAEquiv_single {n : ℕ} (f : Fin n → ℤ) (x : TauCeti.TypeAHeckeAlgebra R u n) :
    conjLoopTypeAEquiv R u n (Finsupp.single f x) = conjLoopMonomial u f * typeAHom R u n x := by
  set cs := TauCeti.permCoxeterSystem n
  have hx := (TauCeti.TypeAHeckeAlgebra.basisTw (R := R) u cs).sum_repr x
  conv_lhs => rw [← hx, ← Finsupp.lsingle_apply (R := R), map_sum]
  conv_rhs => rw [← hx]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.lsingle_apply, map_smul, mul_smul_comm]
  congr 1
  have hcurry : (Finsupp.curryLinearEquiv R).symm
      (Finsupp.single f (Finsupp.single w (1 : R))) = Finsupp.single (f, w) 1 := by
    apply (Finsupp.curryLinearEquiv R).injective
    rw [LinearEquiv.apply_symm_apply]
    ext g v
    simp [Finsupp.curryLinearEquiv, Finsupp.single_apply]
  have hfp : (finsuppProdEquiv R u n).symm
      (Finsupp.single f (TauCeti.TypeAHeckeAlgebra.basisTw u cs w)) = Finsupp.single (f, w) 1 := by
    apply (finsuppProdEquiv R u n).injective
    rw [LinearEquiv.apply_symm_apply, ← hcurry, finsuppProdEquiv, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
    simp [cs, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
  rw [conjLoopTypeAEquiv, LinearEquiv.trans_apply, hfp, Module.Basis.repr_symm_apply,
    Finsupp.linearCombination_single, one_smul, conjLoopBasis_apply]
  simp [cs, TauCeti.TypeAHeckeAlgebra.coe_basisTw]

private def snocIndexEquiv (n : ℕ) :
    ((ℤ × Fin (n + 1)) × (Fin n → ℤ)) ≃ ((Fin (n + 1) → ℤ) × Fin (n + 1)) where
  toFun p := (Fin.snoc (α := fun _ ↦ ℤ) p.2 p.1.1, p.1.2)
  invFun q := ((q.1 (Fin.last n), q.2), Fin.init q.1)
  left_inv p := by
    rcases p with ⟨⟨k, m⟩, f₀⟩
    ext <;> simp [Fin.init]
  right_inv q := by
    rcases q with ⟨f, m⟩
    ext i
    · simp [Fin.snoc_init_self]
    · rfl

/-- Inductive Lambropoulou stage coset isomorphism
`(ℤ × Fin (n + 1) →₀ GeneralizedTypeB R u n) ≃ₗ[R] GeneralizedTypeB R u (n + 1)`
sending `single (k, m) a` to `strandIncl R u n a * (t'_n)^k * cosetRep u n m`. -/
noncomputable def conjLoopCosetEquiv (n : ℕ) :
    (ℤ × Fin (n + 1) →₀ GeneralizedTypeB R u n) ≃ₗ[R] GeneralizedTypeB R u (n + 1) :=
  (Finsupp.mapRange.linearEquiv (conjLoopTypeAEquiv R u n).symm) ≪≫ₗ
    (Finsupp.curryLinearEquiv R).symm ≪≫ₗ
    Finsupp.domLCongr (snocIndexEquiv n) ≪≫ₗ
    Finsupp.curryLinearEquiv R ≪≫ₗ
    Finsupp.mapRange.linearEquiv
      (Finsupp.linearEquivFunOnFinite R (TauCeti.TypeAHeckeAlgebra R u n) (Fin (n + 1))) ≪≫ₗ
    Finsupp.mapRange.linearEquiv (typeACosetEquiv R u n) ≪≫ₗ
    conjLoopTypeAEquiv R u (n + 1)

/-- Evaluation of `conjLoopCosetEquiv` on `Finsupp.single (k, m) a`. -/
@[simp]
theorem conjLoopCosetEquiv_single {n : ℕ} (k : ℤ) (m : Fin (n + 1))
    (a : GeneralizedTypeB R u n) :
    conjLoopCosetEquiv R u n (Finsupp.single (k, m) a) =
      strandIncl R u n a *
        ((unitConjLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1)) * cosetRep u n m := by
  have ha : a = conjLoopTypeAEquiv R u n ((conjLoopTypeAEquiv R u n).symm a) :=
    (LinearEquiv.apply_symm_apply _ _).symm
  rw [ha]
  set v := (conjLoopTypeAEquiv R u n).symm a
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ hv₁ hv₂ =>
    rw [map_add, Finsupp.single_add, map_add, hv₁, hv₂, map_add, add_mul, add_mul]
  | single f₀ x =>
    have hstep1 : (Finsupp.curryLinearEquiv (R := R)).symm
        (Finsupp.single (k, m) (Finsupp.single f₀ x)) = Finsupp.single ((k, m), f₀) x := by
      apply (Finsupp.curryLinearEquiv (R := R)).injective
      rw [LinearEquiv.apply_symm_apply]
      ext ⟨k', m'⟩ f'
      simp [Finsupp.curryLinearEquiv, Finsupp.single_apply]
    have hstep2 : Finsupp.curryLinearEquiv (R := R)
        (Finsupp.single (Fin.snoc (α := fun _ ↦ ℤ) f₀ k, m) x) =
        Finsupp.single (Fin.snoc (α := fun _ ↦ ℤ) f₀ k) (Finsupp.single m x) := by
      ext g j
      simp [Finsupp.curryLinearEquiv, Finsupp.single_apply]
    have hcoset : typeACosetEquiv R u n (Pi.single m x) =
        TauCeti.TypeAHeckeAlgebra.strandIncl R u n x * typeACosetRep u n m := by
      rw [typeACosetEquiv_apply, Finset.sum_eq_single m
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
      simp
    have hsymm0 : (conjLoopTypeAEquiv R u n).symm (conjLoopTypeAEquiv R u n (Finsupp.single f₀ x)) =
        Finsupp.single f₀ x := LinearEquiv.symm_apply_apply _ _
    rw [conjLoopCosetEquiv]
    simp only [LinearEquiv.trans_apply, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single]
    rw [hsymm0, hstep1]
    simp only [Finsupp.domLCongr_single, snocIndexEquiv, Equiv.coe_fn_mk]
    rw [hstep2]
    simp only [Finsupp.mapRange_single, Finsupp.linearEquivFunOnFinite_single, hcoset,
      conjLoopTypeAEquiv_single]
    rw [map_mul (typeAHom R u (n + 1)), ← strandIncl_typeAHom, ← cosetRep, conjLoopMonomial_snoc,
      map_mul (strandIncl R u n)]
    calc strandIncl R u n (conjLoopMonomial u f₀) *
            ↑(unitConjLoop u (Fin.last n) ^ k) *
            (strandIncl R u n (typeAHom R u n x) * cosetRep u n m)
        = strandIncl R u n (conjLoopMonomial u f₀) *
            (↑(unitConjLoop u (Fin.last n) ^ k) * strandIncl R u n (typeAHom R u n x)) *
            cosetRep u n m := by simp only [mul_assoc]
      _ = strandIncl R u n (conjLoopMonomial u f₀) *
            (strandIncl R u n (typeAHom R u n x) * ↑(unitConjLoop u (Fin.last n) ^ k)) *
            cosetRep u n m := by rw [(commute_conjLoop_last_strandIncl_typeAHom u k x).eq]
      _ = _ := by simp only [mul_assoc]

end ConjLoopBasis

end HeckeAlgebra.GeneralizedTypeB
