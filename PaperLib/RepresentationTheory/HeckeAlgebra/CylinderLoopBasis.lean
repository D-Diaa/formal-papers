/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.HeckeAlgebra.BernsteinRepresentation
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Algebra.TypeAHeckeAlgebra.Basis
public import TauCeti.GroupTheory.Perm.Coxeter
import TauCeti.Algebra.TypeAHeckeAlgebra.Embedding

/-!
# Faithfulness and Lambropoulou Bernstein Basis of Generalized Type-B Hecke Algebras

Let $R$ be a commutative ring and $u \in R^\times$. Building on the Bernstein–Lusztig
representation from `PaperLib.RepresentationTheory.HeckeAlgebra.BernsteinRepresentation`, this
module establishes the $\ell^1$-degree filtration `HeckeAlgebra.GeneralizedTypeB.loopDegSubmodule`,
faithfulness of `bernsteinRep`, injectivity of `typeAHom` and `strandIncl`, and the Lambropoulou
Bernstein basis $\Sigma_n$ (`HeckeAlgebra.GeneralizedTypeB.loopBasis`) of $\mathcal{H}_{1,n}(u)$,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `HeckeAlgebra.GeneralizedTypeB.loopMonomial`: ordered Bernstein loop monomials
  $t_0^{f(0)} \cdots t_{n-1}^{f(n-1)}$.
* `HeckeAlgebra.GeneralizedTypeB.loopDegSubmodule`: the $\ell^1$-degree filtration
  $F_N \mathcal{H}_{1,n}(u)$ spanned by `loopMonomial u f * typeAHom R u n x` with
  `∑ i, (f i).natAbs ≤ N`.
* `HeckeAlgebra.GeneralizedTypeB.loopTypeAEquiv`: canonical $R$-linear isomorphism
  `((Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n) ≃ₗ[R] GeneralizedTypeB R u n`.
* `HeckeAlgebra.GeneralizedTypeB.loopBasisEquiv`, `HeckeAlgebra.GeneralizedTypeB.loopBasis`:
  the Lambropoulou Bernstein basis $\Sigma_n$ indexed by `(Fin n → ℤ) × Equiv.Perm (Fin n)`.

## Main results

* `HeckeAlgebra.GeneralizedTypeB.mul_typeAHom_mem_loopDegSubmodule`,
  `HeckeAlgebra.GeneralizedTypeB.unitLoop_zpow_mul_mem_loopDegSubmodule`,
  `HeckeAlgebra.GeneralizedTypeB.g_mul_mem_loopDegSubmodule`: stability of the $\ell^1$-degree
  filtration under right multiplication by $\mathcal{H}_n(u)$ and left multiplication by
  loop powers and braiding generators.
* `HeckeAlgebra.GeneralizedTypeB.bernsteinRep_loopMonomial_mul_typeAHom`: exact action of
  basis blocks on `Finsupp.single 0 1`.
* `HeckeAlgebra.GeneralizedTypeB.bernsteinRep_injective`,
  `HeckeAlgebra.GeneralizedTypeB.typeAHom_injective`,
  `HeckeAlgebra.GeneralizedTypeB.strandIncl_injective`: faithfulness of the Bernstein–Lusztig
  representation and injectivity of the type-$A$ embedding and strand inclusions.
* `HeckeAlgebra.GeneralizedTypeB.loopBasis_apply`: basis element evaluation formula.

## References

* M. Geck and S. Lambropoulou, *Markov traces and knot invariants related to Iwahori–Hecke
  algebras of type B*, J. Reine Angew. Math. **482** (1997), 191–214,
  `doi:10.1515/crll.1997.482.191`.
* S. Lambropoulou, *Knot theory related to generalized and cyclotomic Hecke algebras of type B*,
  J. Knot Theory Ramifications **8** (1999), no. 5, 621–658,
  `doi:10.1142/s0218216599000419`.

## Tags

Hecke algebra, type B, Bernstein basis, Lambropoulou basis, faithfulness
-/

public section

namespace HeckeAlgebra.GeneralizedTypeB

/-! ### 1. Lambropoulou Basis $\Sigma_n$ and Faithfulness of `bernsteinRep` -/

section LoopBasis

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- Ordered product of integer powers of the Bernstein looping elements:
`loopMonomial u f = t_0^{f 0} * t_1^{f 1} * ... * t_{n-1}^{f (n-1)}`. -/
noncomputable def loopMonomial {n : ℕ} (f : Fin n → ℤ) : GeneralizedTypeB R u n :=
  ((List.finRange n).map fun i ↦
    ((unitLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)).prod

/-- `loopMonomial u 0 = 1`. -/
@[simp]
theorem loopMonomial_zero {n : ℕ} : loopMonomial (R := R) u (0 : Fin n → ℤ) = 1 :=
  List.prod_eq_one fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    simp

/-- Multiplicativity of `loopMonomial`:
`loopMonomial u (f + g) = loopMonomial u f * loopMonomial u g`. -/
theorem loopMonomial_add {n : ℕ} (f g : Fin n → ℤ) :
    loopMonomial (R := R) u (f + g) = loopMonomial u f * loopMonomial u g := by
  have hcomm : ∀ i j : Fin n, ∀ a b : ℤ,
      Commute ((unitLoop (R := R) u i ^ a : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)
        ((unitLoop u j ^ b : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) :=
    fun i j a b ↦ congrArg Units.val ((commute_unitLoop u i j).zpow_left a |>.zpow_right b).eq
  unfold loopMonomial
  suffices ∀ l : List (Fin n),
      (l.map fun i ↦ ((unitLoop u i ^ (f i + g i) : (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)).prod =
      (l.map fun i ↦ ((unitLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)).prod *
      (l.map fun i ↦ ((unitLoop u i ^ g i : (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)).prod from this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.map_cons, List.prod_cons, zpow_add, Units.val_mul]
    have hc : Commute
        ((unitLoop (R := R) u i ^ g i : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)
        (l.map fun j ↦ ((unitLoop u j ^ f j : (GeneralizedTypeB R u n)ˣ) :
          GeneralizedTypeB R u n)).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact hcomm i j (g i) (f j)
    calc ((unitLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) *
            ↑(unitLoop u i ^ g i) *
            ((l.map fun j ↦ (↑(unitLoop u j ^ f j) : GeneralizedTypeB R u n)).prod *
              (l.map fun j ↦ (↑(unitLoop u j ^ g j) : GeneralizedTypeB R u n)).prod)
        = ↑(unitLoop u i ^ f i) *
            (↑(unitLoop u i ^ g i) *
              (l.map fun j ↦ (↑(unitLoop u j ^ f j) : GeneralizedTypeB R u n)).prod) *
            (l.map fun j ↦ (↑(unitLoop u j ^ g j) : GeneralizedTypeB R u n)).prod := by
              simp only [mul_assoc]
      _ = ↑(unitLoop u i ^ f i) *
            ((l.map fun j ↦ (↑(unitLoop u j ^ f j) : GeneralizedTypeB R u n)).prod *
              ↑(unitLoop u i ^ g i)) *
            (l.map fun j ↦ (↑(unitLoop u j ^ g j) : GeneralizedTypeB R u n)).prod := by
              rw [hc.eq]
      _ = _ := by simp only [mul_assoc]

/-- Evaluation of `loopMonomial` on a single-coordinate exponent vector. -/
@[simp]
theorem loopMonomial_single {n : ℕ} (k : Fin n) (m : ℤ) :
    loopMonomial (R := R) u (Pi.single k m) =
      ((unitLoop u k ^ m : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) := by
  unfold loopMonomial
  have h : ∀ l : List (Fin n), l.Nodup →
      (l.map fun i ↦ ((unitLoop (R := R) u i ^ (Pi.single k m : Fin n → ℤ) i :
        (GeneralizedTypeB R u n)ˣ) :
        GeneralizedTypeB R u n)).prod =
      if k ∈ l then ((unitLoop u k ^ m : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)
      else 1 := by
    intro l hnd
    induction l with
    | nil => simp
    | cons i l ih =>
      obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.prod_cons, ih hnd', List.mem_cons]
      by_cases hki : k = i
      · subst hki; simp [hi]
      · simp [hki]
  simpa [List.mem_finRange] using h (List.finRange n) (List.nodup_finRange n)

private lemma algHom_units_zpow {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (x : Aˣ) (y : Bˣ) (h : φ (x : A) = (y : B)) (k : ℤ) :
    φ ((x ^ k : Aˣ) : A) = ((y ^ k : Bˣ) : B) := by
  have hu : Units.map φ.toMonoidHom x = y := Units.ext h
  calc φ ((x ^ k : Aˣ) : A)
      = ((Units.map φ.toMonoidHom (x ^ k) : Bˣ) : B) := (Units.coe_map φ.toMonoidHom _).symm
    _ = ((Units.map φ.toMonoidHom x ^ k : Bˣ) : B) := congrArg Units.val (map_zpow _ _ _)
    _ = ((y ^ k : Bˣ) : B) := by rw [hu]

/-- `strandIncl` commutes with integer powers of `unitLoop`. -/
@[simp]
theorem strandIncl_unitLoop_zpow {n : ℕ} (i : Fin n) (k : ℤ) :
    strandIncl R u n
        ((unitLoop u i ^ k : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) =
      ((unitLoop u i.castSucc ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)) :=
  algHom_units_zpow (strandIncl R u n) (unitLoop u i) (unitLoop u i.castSucc) (by simp) k

/-- `strandIncl` commutes with integer powers of `unitConjLoop`. -/
@[simp]
theorem strandIncl_unitConjLoop_zpow {n : ℕ} (i : Fin n) (k : ℤ) :
    strandIncl R u n
        ((unitConjLoop u i ^ k : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) =
      ((unitConjLoop u i.castSucc ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
        GeneralizedTypeB R u (n + 1)) :=
  algHom_units_zpow (strandIncl R u n) (unitConjLoop u i) (unitConjLoop u i.castSucc) (by simp) k

/-- `strandIncl` commutes with integer powers of `unitT`. -/
@[simp]
theorem strandIncl_unitT_zpow {n : ℕ} (k : ℤ) :
    strandIncl R u (n + 1)
        ((unitT (n := n) u ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1)) =
      ((unitT (n := n + 1) u ^ k : (GeneralizedTypeB R u (n + 2))ˣ) :
        GeneralizedTypeB R u (n + 2)) :=
  algHom_units_zpow (strandIncl R u (n + 1)) (unitT (n := n) u) (unitT (n := n + 1) u) (by simp) k

/-- Decomposition of `loopMonomial` on `Fin.snoc f k`. -/
theorem loopMonomial_snoc {n : ℕ} (f : Fin n → ℤ) (k : ℤ) :
    loopMonomial (R := R) u (Fin.snoc f k) =
      strandIncl R u n (loopMonomial u f) *
        ((unitLoop u (Fin.last n) ^ k : (GeneralizedTypeB R u (n + 1))ˣ) :
          GeneralizedTypeB R u (n + 1)) := by
  unfold loopMonomial
  rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Fin.snoc_last, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply, Fin.snoc_castSucc, strandIncl_unitLoop_zpow]

/-- `strandIncl` maps `loopMonomial u f` to `loopMonomial u (Fin.snoc f 0)`. -/
@[simp]
theorem strandIncl_loopMonomial {n : ℕ} (f : Fin n → ℤ) :
    strandIncl R u n (loopMonomial u f) = loopMonomial u (Fin.snoc f 0) := by
  rw [loopMonomial_snoc, zpow_zero, Units.val_one, mul_one]

private lemma bernsteinRep_unitLoop_zpow {n : ℕ} (k : Fin n) (m : ℤ) (g : Fin n → ℤ)
    (h : TauCeti.TypeAHeckeAlgebra R u n) :
    bernsteinRep R u n ((unitLoop u k ^ m : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n)
      (Finsupp.single g h) = Finsupp.single (g + Pi.single k m) h := by
  have hinv : ∀ v : Fin n → ℤ,
      bernsteinRep R u n ((↑(unitLoop u k)⁻¹ : GeneralizedTypeB R u n)) (Finsupp.single v h) =
        Finsupp.single (v + Pi.single k (-1)) h := fun v ↦ by
    have hstep := bernsteinRep_loop R u k (v + Pi.single k (-1)) h
    have hcancel : v + Pi.single k (-1) + Pi.single k (1 : ℤ) = v := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    rw [hcancel] at hstep
    have hmul := congrArg (bernsteinRep R u n (↑(unitLoop u k)⁻¹ : GeneralizedTypeB R u n)) hstep
    have hid : bernsteinRep R u n (↑(unitLoop u k)⁻¹ : GeneralizedTypeB R u n)
        (bernsteinRep R u n (loop u k) (Finsupp.single (v + Pi.single k (-1)) h)) =
        Finsupp.single (v + Pi.single k (-1)) h := by
      rw [← val_unitLoop, ← mul_apply_eq_comp, ← map_mul, Units.inv_mul, map_one,
        one_apply_eq_self]
    exact hmul.symm.trans hid
  induction m using Int.induction_on generalizing g with
  | zero => simp
  | succ j ih =>
    rw [add_comm (j : ℤ) 1, zpow_one_add, Units.val_mul, map_mul, mul_apply_eq_comp,
      val_unitLoop, ih, bernsteinRep_loop, add_assoc, ← Pi.single_add, add_comm 1]
  | pred j ih =>
    rw [sub_eq_add_neg, add_comm (-(j : ℤ)) (-1), zpow_add, Units.val_mul, zpow_neg_one, map_mul,
      mul_apply_eq_comp, ih, hinv, add_assoc, ← Pi.single_add, add_comm (-1 : ℤ)]

/-- Evaluation of `bernsteinRep` on `loopMonomial u f * typeAHom R u n x` at `single 0 1`. -/
theorem bernsteinRep_loopMonomial_mul_typeAHom {n : ℕ} (f : Fin n → ℤ)
    (x : TauCeti.TypeAHeckeAlgebra R u n) :
    bernsteinRep R u n (loopMonomial u f * typeAHom R u n x) (Finsupp.single 0 1) =
      Finsupp.single f x := by
  have hprod : ∀ (l : List (Fin n)) (v : Fin n → ℤ),
      bernsteinRep R u n
        ((l.map fun i ↦ ((unitLoop u i ^ f i : (GeneralizedTypeB R u n)ˣ) :
          GeneralizedTypeB R u n)).prod) (Finsupp.single v x) =
      Finsupp.single (v + (l.map fun i ↦ Pi.single i (f i)).sum) x := by
    intro l
    induction l with
    | nil => intro v; simp
    | cons i l ih =>
      intro v
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, mul_apply_eq_comp,
        ih, bernsteinRep_unitLoop_zpow]
      congr 1; abel
  have hsum : ((List.finRange n).map fun i ↦ Pi.single i (f i)).sum = f := by
    rw [← Fin.sum_univ_def]
    ext k
    simp
  rw [map_mul, mul_apply_eq_comp, bernsteinRep_typeAHom_single_zero, mul_one, loopMonomial,
    hprod, hsum, zero_add]

private noncomputable def loopTypeAMap (n : ℕ) :
    ((Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) →ₗ[R] GeneralizedTypeB R u n :=
  Finsupp.lsum R fun f ↦ (LinearMap.mulLeft R (loopMonomial u f)).comp (typeAHom R u n).toLinearMap

private lemma loopTypeAMap_single {n : ℕ} (f : Fin n → ℤ) (x : TauCeti.TypeAHeckeAlgebra R u n) :
    loopTypeAMap (R := R) u n (Finsupp.single f x) = loopMonomial u f * typeAHom R u n x := by
  simp [loopTypeAMap]

variable (R) in
/-- Filtered $R$-submodule of elements of loop $\ell^1$-degree at most $N$: spanned by
`loopMonomial u f * typeAHom R u n x` with `∑ i, (f i).natAbs ≤ N`. -/
noncomputable def loopDegSubmodule (n N : ℕ) :
    Submodule R (GeneralizedTypeB R u n) :=
  Submodule.span R {y | ∃ (f : Fin n → ℤ) (x : TauCeti.TypeAHeckeAlgebra R u n),
    (∑ i, (f i).natAbs) ≤ N ∧ y = loopMonomial u f * typeAHom R u n x}

/-- Generators `loopMonomial u f * typeAHom R u n x` of $\ell^1$-degree $\le N$ lie in
`loopDegSubmodule R u n N`. -/
theorem loopMonomial_mul_typeAHom_mem_loopDegSubmodule {n N : ℕ} (f : Fin n → ℤ)
    (x : TauCeti.TypeAHeckeAlgebra R u n) (hf : (∑ i, (f i).natAbs) ≤ N) :
    loopMonomial u f * typeAHom R u n x ∈ loopDegSubmodule R u n N :=
  Submodule.subset_span ⟨f, x, hf, rfl⟩

/-- Universal span characterization of `loopDegSubmodule R u n N`. -/
theorem loopDegSubmodule_le_iff {n N : ℕ} {S : Submodule R (GeneralizedTypeB R u n)} :
    loopDegSubmodule R u n N ≤ S ↔
      ∀ (f : Fin n → ℤ) (x : TauCeti.TypeAHeckeAlgebra R u n),
        (∑ i, (f i).natAbs) ≤ N → loopMonomial u f * typeAHom R u n x ∈ S := by
  rw [loopDegSubmodule, Submodule.span_le]
  constructor
  · intro h f x hf
    exact h ⟨f, x, hf, rfl⟩
  · rintro h _ ⟨f, x, hf, rfl⟩
    exact h f x hf

/-- Monotonicity of `loopDegSubmodule` in the degree bound. -/
@[gcongr]
theorem loopDegSubmodule_mono {n M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    loopDegSubmodule R u n M₁ ≤ loopDegSubmodule R u n M₂ :=
  Submodule.span_mono fun _ ⟨f, x, hf, hy⟩ ↦ ⟨f, x, le_trans hf h, hy⟩

/-- The identity `1` has loop $\ell^1$-degree `0`. -/
theorem one_mem_loopDegSubmodule (n : ℕ) :
    (1 : GeneralizedTypeB R u n) ∈ loopDegSubmodule R u n 0 :=
  Submodule.subset_span ⟨0, 1, by simp, by simp⟩

/-- Right multiplication by `typeAHom R u n z` preserves `loopDegSubmodule`. -/
theorem mul_typeAHom_mem_loopDegSubmodule {n M : ℕ} {y : GeneralizedTypeB R u n}
    (hy : y ∈ loopDegSubmodule R u n M) (z : TauCeti.TypeAHeckeAlgebra R u n) :
    y * typeAHom R u n z ∈ loopDegSubmodule R u n M := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [add_mul]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha) hy
  rintro _ ⟨f, x, hf, rfl⟩
  rw [mul_assoc, ← map_mul]
  exact Submodule.subset_span ⟨f, x * z, hf, rfl⟩

private lemma loopMonomial_mul_mem_loopDegSubmodule {n K : ℕ} (g : Fin n → ℤ)
    {z : GeneralizedTypeB R u n} (hz : z ∈ loopDegSubmodule R u n K) :
    loopMonomial u g * z ∈ loopDegSubmodule R u n (K + ∑ j, (g j).natAbs) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hz
  rintro _ ⟨f, x, hf, rfl⟩
  rw [← mul_assoc, ← loopMonomial_add]
  refine Submodule.subset_span ⟨g + f, x, ?_, rfl⟩
  calc ∑ j : Fin n, (g j + f j).natAbs
      ≤ ∑ j : Fin n, ((g j).natAbs + (f j).natAbs) :=
          Finset.sum_le_sum fun j _ ↦ Int.natAbs_add_le _ _
    _ = (∑ j : Fin n, (g j).natAbs) + ∑ j : Fin n, (f j).natAbs := Finset.sum_add_distrib
    _ ≤ K + ∑ j : Fin n, (g j).natAbs := by omega

/-- Left multiplication by `(unitLoop u k)^m` shifts `loopDegSubmodule` by `|m|`. -/
theorem unitLoop_zpow_mul_mem_loopDegSubmodule {n M : ℕ} (k : Fin n) (m : ℤ)
    {y : GeneralizedTypeB R u n} (hy : y ∈ loopDegSubmodule R u n M) :
    ((unitLoop u k ^ m : (GeneralizedTypeB R u n)ˣ) : GeneralizedTypeB R u n) * y ∈
      loopDegSubmodule R u n (M + m.natAbs) := by
  rw [← loopMonomial_single]
  have hsum : ∑ j : Fin n, (Pi.single (M := fun _ ↦ ℤ) k m j).natAbs = m.natAbs := by
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
    simp
  simpa only [hsum] using loopMonomial_mul_mem_loopDegSubmodule u (Pi.single k m) hy

private lemma unitLoop_pair_mul_typeAHom_mem {m : ℕ} (i : Fin m) (j : Fin (m + 1))
    (e a b : ℤ) (x : TauCeti.TypeAHeckeAlgebra R u (m + 1)) :
    ((unitLoop u j ^ e : (GeneralizedTypeB R u (m + 1))ˣ) : GeneralizedTypeB R u (m + 1)) *
      (((unitLoop u i.castSucc ^ a : (GeneralizedTypeB R u (m + 1))ˣ) :
        GeneralizedTypeB R u (m + 1)) *
        ((unitLoop u i.succ ^ b : (GeneralizedTypeB R u (m + 1))ˣ) :
          GeneralizedTypeB R u (m + 1)) * typeAHom R u (m + 1) x) ∈
      loopDegSubmodule R u (m + 1) (a.natAbs + b.natAbs + e.natAbs) := by
  have hx : typeAHom R u (m + 1) x ∈ loopDegSubmodule R u (m + 1) 0 := by
    simpa using mul_typeAHom_mem_loopDegSubmodule u (one_mem_loopDegSubmodule u (m + 1)) x
  have h1 := unitLoop_zpow_mul_mem_loopDegSubmodule u i.succ b hx
  rw [zero_add] at h1
  have h2 := unitLoop_zpow_mul_mem_loopDegSubmodule u i.castSucc a h1
  have h3 := unitLoop_zpow_mul_mem_loopDegSubmodule u j e h2
  rw [mul_assoc]
  exact loopDegSubmodule_mono u (by omega) h3

private lemma g_mul_unitLoop_succ_zpow_mul_typeAHom_mem {m : ℕ} (i : Fin m) (b : ℤ)
    (x : TauCeti.TypeAHeckeAlgebra R u (m + 1)) :
    g (n := m + 1) u i *
      (((unitLoop u i.succ ^ b : (GeneralizedTypeB R u (m + 1))ˣ) :
        GeneralizedTypeB R u (m + 1)) * typeAHom R u (m + 1) x) ∈
      loopDegSubmodule R u (m + 1) b.natAbs := by
  induction b using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, one_mul, ← typeAHom_T R u (m + 1) i, ← map_mul, Int.natAbs_zero]
    simpa using mul_typeAHom_mem_loopDegSubmodule u (one_mem_loopDegSubmodule u (m + 1))
      (TauCeti.TypeAHeckeAlgebra.T (n := m + 1) u i * x)
  | succ k ih =>
    have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [hnat, add_comm (k : ℤ) 1, zpow_one_add, Units.val_mul, ← mul_assoc, ← mul_assoc,
      val_unitLoop, g_mul_loop_right, add_mul, add_mul, mul_assoc, mul_assoc, smul_mul_assoc,
      smul_mul_assoc]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [← val_unitLoop, ← zpow_one (unitLoop u i.castSucc)]
      simpa only [Int.natAbs_natCast, Int.natAbs_one] using
        unitLoop_zpow_mul_mem_loopDegSubmodule u i.castSucc 1 ih
    · have hmem := unitLoop_pair_mul_typeAHom_mem u i i.succ 1 0 (k : ℤ) x
      simpa only [zpow_zero, Units.val_one, one_mul, zpow_one, val_unitLoop,
        Int.natAbs_zero, zero_add, Int.natAbs_natCast, Int.natAbs_one, mul_assoc] using hmem
  | pred k ih =>
    have hnat : (-(k : ℤ) - 1).natAbs = k + 1 := by omega
    rw [hnat, sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, Units.val_mul, zpow_neg_one,
      ← mul_assoc, ← mul_assoc, g_mul_loop_inv_right, sub_mul, sub_mul, mul_assoc, mul_assoc,
      smul_mul_assoc, smul_mul_assoc]
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · rw [← zpow_neg_one (unitLoop u i.castSucc)]
      simpa only [Int.natAbs_neg, Int.natAbs_natCast, Int.reduceNeg, Int.natAbs_one] using
        unitLoop_zpow_mul_mem_loopDegSubmodule u i.castSucc (-1) ih
    · have hmem := unitLoop_pair_mul_typeAHom_mem u i i.castSucc (-1) 0 (-(k : ℤ)) x
      simpa only [zpow_zero, Units.val_one, one_mul, zpow_neg_one, Int.reduceNeg,
        Int.natAbs_zero, zero_add, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one,
        mul_assoc] using hmem

private lemma g_mul_unitLoop_pair_zpow_mul_typeAHom_mem {m : ℕ} (i : Fin m) (a b : ℤ)
    (x : TauCeti.TypeAHeckeAlgebra R u (m + 1)) :
    g (n := m + 1) u i *
      (((unitLoop u i.castSucc ^ a : (GeneralizedTypeB R u (m + 1))ˣ) :
        GeneralizedTypeB R u (m + 1)) *
        ((unitLoop u i.succ ^ b : (GeneralizedTypeB R u (m + 1))ˣ) :
          GeneralizedTypeB R u (m + 1)) * typeAHom R u (m + 1) x) ∈
      loopDegSubmodule R u (m + 1) (a.natAbs + b.natAbs) := by
  induction a using Int.induction_on with
  | zero => simpa using g_mul_unitLoop_succ_zpow_mul_typeAHom_mem u i b x
  | succ k ih =>
    have hnat : ((k : ℤ) + 1).natAbs + b.natAbs = (k + b.natAbs) + 1 := by omega
    rw [hnat, add_comm (k : ℤ) 1, zpow_one_add, Units.val_mul, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, val_unitLoop, g_mul_loop_left, sub_mul, sub_mul, sub_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    refine sub_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have hih : g (n := m + 1) u i *
          (↑(unitLoop u i.castSucc ^ (k : ℤ)) *
            (↑(unitLoop u i.succ ^ b) * typeAHom R u (m + 1) x)) ∈
          loopDegSubmodule R u (m + 1) (k + b.natAbs) := by
        simpa only [mul_assoc, Int.natAbs_natCast] using ih
      have hstep := unitLoop_zpow_mul_mem_loopDegSubmodule u i.succ 1 hih
      simpa only [zpow_one, val_unitLoop, mul_assoc, Int.natAbs_one] using hstep
    · have hmem := unitLoop_pair_mul_typeAHom_mem u i i.succ 1 (k : ℤ) b x
      simpa only [zpow_one, val_unitLoop, mul_assoc, Int.natAbs_natCast, Int.natAbs_one] using hmem
  | pred k ih =>
    have hnat : (-(k : ℤ) - 1).natAbs + b.natAbs = (k + b.natAbs) + 1 := by omega
    rw [hnat, sub_eq_add_neg, add_comm (-(k : ℤ)) (-1), zpow_add, Units.val_mul, zpow_neg_one,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, g_mul_loop_inv_left, add_mul, add_mul, add_mul,
      smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have hih : g (n := m + 1) u i *
          (↑(unitLoop u i.castSucc ^ (-(k : ℤ))) *
            (↑(unitLoop u i.succ ^ b) * typeAHom R u (m + 1) x)) ∈
          loopDegSubmodule R u (m + 1) (k + b.natAbs) := by
        simpa only [mul_assoc, Int.natAbs_neg, Int.natAbs_natCast] using ih
      have hstep := unitLoop_zpow_mul_mem_loopDegSubmodule u i.succ (-1) hih
      simpa only [zpow_neg_one, mul_assoc, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one] using
        hstep
    · have hmem := unitLoop_pair_mul_typeAHom_mem u i i.castSucc (-1) (-(k : ℤ)) b x
      simpa only [zpow_neg_one, mul_assoc, Int.reduceNeg, Int.natAbs_neg, Int.natAbs_natCast,
        Int.natAbs_one] using hmem

/-- Left multiplication by a braid generator `g u i` preserves `loopDegSubmodule`. -/
theorem g_mul_mem_loopDegSubmodule {n M : ℕ} (i : Fin (n - 1))
    {y : GeneralizedTypeB R u n} (hy : y ∈ loopDegSubmodule R u n M) :
    g u i * y ∈ loopDegSubmodule R u n M := by
  rcases n with _ | m
  · exact Fin.elim0 i
  change Fin m at i
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha) hy
  rintro _ ⟨f, x, hf, rfl⟩
  -- Step 1: Split `f` into `fRest` supported away from `{i, i + 1}` and the `{i, i + 1}` pair.
  let fRest : Fin (m + 1) → ℤ := fun j ↦
    if j = i.castSucc ∨ j = i.succ then 0 else f j
  have hne : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
  have hf_eq : f = fRest + Pi.single i.castSucc (f i.castSucc) +
      Pi.single i.succ (f i.succ) := by
    ext j
    by_cases hj1 : j = i.castSucc
    · subst hj1; simp [fRest, hne]
    · by_cases hj2 : j = i.succ
      · subst hj2; simp [fRest, hne.symm]
      · simp [fRest, hj1, hj2]
  -- Step 2: Commute `g u i` past `loopMonomial u fRest`.
  have hcomm_rest : Commute (g (n := m + 1) u i) (loopMonomial u fRest) := by
    unfold loopMonomial
    refine Commute.list_prod_right _ _ fun z hz ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
    by_cases hj : j = i.castSucc ∨ j = i.succ
    · simp [fRest, hj]
    · push Not at hj
      have hcg : Commute (unitG (n := m + 1) u i) (unitLoop u j) := by
        rw [commute_iff_eq, Units.ext_iff, Units.val_mul, Units.val_mul, val_unitG, val_unitLoop]
        exact (commute_g_loop_of_ne u i j hj.1 hj.2).eq
      rw [commute_iff_eq, ← val_unitG, ← Units.val_mul, ← Units.val_mul,
        (hcg.zpow_right (fRest j)).eq]
  -- Step 3: Reduce the `{i, i + 1}` factor and reassemble the $\ell^1$-degree bound.
  rw [hf_eq, loopMonomial_add, loopMonomial_add, loopMonomial_single, loopMonomial_single]
  simp only [mul_assoc]
  rw [← mul_assoc (g (n := m + 1) u i) (loopMonomial u fRest), hcomm_rest.eq]
  simp only [mul_assoc]
  have hpair : g (n := m + 1) u i *
      (↑(unitLoop u i.castSucc ^ f i.castSucc) *
        (↑(unitLoop u i.succ ^ f i.succ) * typeAHom R u (m + 1) x)) ∈
      loopDegSubmodule R u (m + 1) ((f i.castSucc).natAbs + (f i.succ).natAbs) := by
    simpa only [mul_assoc] using g_mul_unitLoop_pair_zpow_mul_typeAHom_mem u i
      (f i.castSucc) (f i.succ) x
  have htot := loopMonomial_mul_mem_loopDegSubmodule u fRest hpair
  refine loopDegSubmodule_mono u ?_ htot
  have hsplit : (f i.castSucc).natAbs + (f i.succ).natAbs + ∑ j : Fin (m + 1), (fRest j).natAbs =
      ∑ j : Fin (m + 1), (f j).natAbs := by
    have h1 : ∀ j : Fin (m + 1),
        (if j = i.castSucc then (f i.castSucc).natAbs else 0) +
          (if j = i.succ then (f i.succ).natAbs else 0) + (fRest j).natAbs = (f j).natAbs := by
      intro j
      by_cases hj1 : j = i.castSucc
      · subst hj1; simp [fRest, hne]
      · by_cases hj2 : j = i.succ
        · subst hj2; simp [fRest, hne.symm]
        · simp [fRest, hj1, hj2]
    calc (f i.castSucc).natAbs + (f i.succ).natAbs + ∑ j : Fin (m + 1), (fRest j).natAbs
        = (∑ j : Fin (m + 1), if j = i.castSucc then (f i.castSucc).natAbs else 0) +
          (∑ j : Fin (m + 1), if j = i.succ then (f i.succ).natAbs else 0) +
          ∑ j : Fin (m + 1), (fRest j).natAbs := by simp
      _ = ∑ j : Fin (m + 1),
            ((if j = i.castSucc then (f i.castSucc).natAbs else 0) +
              (if j = i.succ then (f i.succ).natAbs else 0) + (fRest j).natAbs) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin (m + 1), (f j).natAbs := Finset.sum_congr rfl fun j _ ↦ h1 j
  omega

private lemma loopDegSubmodule_le_range_loopTypeAMap (n N : ℕ) :
    loopDegSubmodule R u n N ≤ LinearMap.range (loopTypeAMap u n) := by
  rw [loopDegSubmodule, Submodule.span_le]
  rintro _ ⟨f, x, _, rfl⟩
  exact ⟨Finsupp.single f x, loopTypeAMap_single u f x⟩

private lemma artinHom_gen_mul_mem_loopDegSubmodule {n M : ℕ} (k : Fin n)
    {y : GeneralizedTypeB R u n} (hy : y ∈ loopDegSubmodule R u n M) :
    (artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k) :
      GeneralizedTypeB R u n) * y ∈ loopDegSubmodule R u n (M + 1) ∧
    (↑(artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k))⁻¹ :
      GeneralizedTypeB R u n) * y ∈ loopDegSubmodule R u n (M + 1) := by
  by_cases hk : k.1 = n - 1
  · rcases n with _ | m
    · exact Fin.elim0 k
    have hk' : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
    subst hk'
    constructor
    · have h1 := unitLoop_zpow_mul_mem_loopDegSubmodule u (0 : Fin (m + 1)) 1 hy
      simpa only [artinHom_gen_last, unitLoop_zero, zpow_one, Int.natAbs_one] using h1
    · have h1 := unitLoop_zpow_mul_mem_loopDegSubmodule u (0 : Fin (m + 1)) (-1) hy
      simpa only [artinHom_gen_last, unitLoop_zero, zpow_neg_one, Int.reduceNeg,
        Int.natAbs_neg, Int.natAbs_one] using h1
  · let i : Fin (n - 1) := ⟨n - 2 - k.1, by omega⟩
    have hki : k = ⟨n - 2 - i.1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
    have hu : artinHom R u n (TauCeti.ArtinGroup.gen (CoxeterMatrix.B n) k) = unitG u i := by
      rw [hki]; exact artinHom_gen_braid u i
    constructor
    · rw [hu, val_unitG]
      exact loopDegSubmodule_mono u (Nat.le_succ M) (g_mul_mem_loopDegSubmodule u i hy)
    · rw [hu, val_inv_unitG, sub_mul, ← Algebra.smul_def]
      exact loopDegSubmodule_mono u (Nat.le_succ M)
        (sub_mem (g_mul_mem_loopDegSubmodule u i hy) (Submodule.smul_mem _ _ hy))

private lemma loopTypeAMap_surjective (n : ℕ) :
    Function.Surjective (loopTypeAMap (R := R) u n) := by
  set S : Submodule R (GeneralizedTypeB R u n) := LinearMap.range (loopTypeAMap u n)
  -- Step 1: Every Artin-group generator word stabilizes the filtration up to a finite shift.
  have hartin : ∀ x : TauCeti.ArtinGroup (CoxeterMatrix.B n),
      (artinHom R u n x : GeneralizedTypeB R u n) ∈ S := by
    intro x
    let P : TauCeti.ArtinGroup (CoxeterMatrix.B n) → Prop := fun x ↦
      (∀ {M : ℕ} {y : GeneralizedTypeB R u n}, y ∈ loopDegSubmodule R u n M →
        ∃ K, (artinHom R u n x : GeneralizedTypeB R u n) * y ∈ loopDegSubmodule R u n K) ∧
      (∀ {M : ℕ} {y : GeneralizedTypeB R u n}, y ∈ loopDegSubmodule R u n M →
        ∃ K, (↑(artinHom R u n x)⁻¹ : GeneralizedTypeB R u n) * y ∈ loopDegSubmodule R u n K)
    have hP : P x := TauCeti.ArtinGroup.gen_induction_on (M := CoxeterMatrix.B n) x
      (fun k ↦ ⟨fun hy ↦ ⟨_, (artinHom_gen_mul_mem_loopDegSubmodule u k hy).1⟩,
        fun hy ↦ ⟨_, (artinHom_gen_mul_mem_loopDegSubmodule u k hy).2⟩⟩)
      ⟨fun hy ↦ ⟨_, by simpa using hy⟩, fun hy ↦ ⟨_, by simpa using hy⟩⟩
      (fun a b ha hb ↦
        ⟨fun hy ↦ by
          obtain ⟨K₁, h₁⟩ := hb.1 hy
          obtain ⟨K₂, h₂⟩ := ha.1 h₁
          exact ⟨K₂, by simpa only [map_mul, Units.val_mul, mul_assoc] using h₂⟩,
         fun hy ↦ by
          obtain ⟨K₁, h₁⟩ := ha.2 hy
          obtain ⟨K₂, h₂⟩ := hb.2 h₁
          exact ⟨K₂, by simpa only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc] using h₂⟩⟩)
      (fun a ha ↦
        ⟨fun hy ↦ by simpa only [map_inv] using ha.2 hy,
         fun hy ↦ by simpa only [map_inv, inv_inv] using ha.1 hy⟩)
    obtain ⟨K, hK⟩ := hP.1 (one_mem_loopDegSubmodule u n)
    rw [mul_one] at hK
    exact loopDegSubmodule_le_range_loopTypeAMap u n K hK
  -- Step 2: Conclude by linearity and surjectivity of `mkAlgHom`.
  intro z
  obtain ⟨p, rfl⟩ := mkAlgHom_surjective R u n z
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact S.zero_mem
  | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact S.add_mem hp₁ hp₂
  | single x r =>
    have h1' : mkAlgHom R u n (MonoidAlgebra.single x r) =
        r • (artinHom R u n x : GeneralizedTypeB R u n) := by
      rw [val_artinHom, MonoidAlgebra.of_apply, ← map_smul, MonoidAlgebra.smul_single', mul_one]
    rw [h1']
    exact S.smul_mem r (hartin x)

variable (R)

/-- Canonical $R$-linear isomorphism
`((Fin n → ℤ) →₀ TypeAHeckeAlgebra R u n) ≃ₗ[R] GeneralizedTypeB R u n` sending
`single f x ↦ loopMonomial u f * typeAHom R u n x`. -/
noncomputable def loopTypeAEquiv (n : ℕ) :
    ((Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) ≃ₗ[R] GeneralizedTypeB R u n :=
  LinearEquiv.ofLinearMap (loopTypeAMap u n)
    { toFun := fun a ↦ bernsteinRep R u n a (Finsupp.single 0 1)
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp }
    (by
      refine LinearMap.ext fun a ↦ ?_
      obtain ⟨v, rfl⟩ := loopTypeAMap_surjective u n a
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ hv₁ hv₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hv₁ hv₂ ⊢
        rw [hv₁, hv₂]
      | single f x =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [loopTypeAMap_single, bernsteinRep_loopMonomial_mul_typeAHom, loopTypeAMap_single])
    (by
      refine Finsupp.lhom_ext' fun f ↦ LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.lsingle_apply]
      rw [loopTypeAMap_single, bernsteinRep_loopMonomial_mul_typeAHom])

/-- Evaluation of `GeneralizedTypeB.loopTypeAEquiv` on `Finsupp.single f x`. -/
@[simp]
theorem loopTypeAEquiv_single {n : ℕ} (f : Fin n → ℤ) (x : TauCeti.TypeAHeckeAlgebra R u n) :
    loopTypeAEquiv R u n (Finsupp.single f x) = loopMonomial u f * typeAHom R u n x :=
  loopTypeAMap_single u f x

/-- Inverse evaluation of `GeneralizedTypeB.loopTypeAEquiv`. -/
theorem loopTypeAEquiv_symm_apply {n : ℕ} (a : GeneralizedTypeB R u n) :
    (loopTypeAEquiv R u n).symm a = bernsteinRep R u n a (Finsupp.single 0 1) := by rfl

/-- The Bernstein representation `GeneralizedTypeB.bernsteinRep` is faithful (injective). -/
theorem bernsteinRep_injective (n : ℕ) :
    Function.Injective (bernsteinRep R u n) := by
  intro a b hab
  apply (loopTypeAEquiv R u n).symm.injective
  simpa only [loopTypeAEquiv_symm_apply] using congrArg (fun F ↦ F (Finsupp.single 0 1)) hab

/-- The canonical embedding `GeneralizedTypeB.typeAHom` is injective. -/
theorem typeAHom_injective (n : ℕ) :
    Function.Injective (typeAHom R u n) := by
  intro x y hxy
  have h := congrArg (fun a ↦ bernsteinRep R u n a (Finsupp.single 0 1)) hxy
  simp only [bernsteinRep_typeAHom_single_zero, mul_one] at h
  simpa using DFunLike.congr_fun h (0 : Fin n → ℤ)

/-- The canonical strand inclusion `GeneralizedTypeB.strandIncl` is injective. -/
theorem strandIncl_injective (n : ℕ) :
    Function.Injective (strandIncl R u n) := by
  intro a b hab
  have hcomp : ∀ v : (Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n,
      (loopTypeAEquiv R u (n + 1)).symm (strandIncl R u n (loopTypeAEquiv R u n v)) =
        (v.mapRange (TauCeti.TypeAHeckeAlgebra.strandIncl R u n) (map_zero _)).mapDomain
          (fun f : Fin n → ℤ ↦ Fin.snoc (α := fun _ ↦ ℤ) f 0) := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ hv₁ hv₂ =>
      rw [map_add, map_add, map_add, hv₁, hv₂,
        Finsupp.mapRange_add (f := TauCeti.TypeAHeckeAlgebra.strandIncl R u n)
          (hf := map_zero _) (fun _ _ ↦ map_add _ _ _),
        Finsupp.mapDomain_add]
    | single f x =>
      rw [loopTypeAEquiv_single, map_mul, strandIncl_loopMonomial, strandIncl_typeAHom,
        ← loopTypeAEquiv_single, LinearEquiv.symm_apply_apply, Finsupp.mapRange_single,
        Finsupp.mapDomain_single]
  have hsnoc : Function.Injective (fun f : Fin n → ℤ ↦ Fin.snoc (α := fun _ ↦ ℤ) f 0) := by
    intro f g hfg
    ext i
    simpa only [Fin.snoc_castSucc] using congrFun hfg i.castSucc
  apply (loopTypeAEquiv R u n).symm.injective
  set va := (loopTypeAEquiv R u n).symm a
  set vb := (loopTypeAEquiv R u n).symm b
  have h1 : (loopTypeAEquiv R u (n + 1)).symm (strandIncl R u n (loopTypeAEquiv R u n va)) =
      (loopTypeAEquiv R u (n + 1)).symm (strandIncl R u n (loopTypeAEquiv R u n vb)) := by
    simp [va, vb, hab]
  rw [hcomp va, hcomp vb] at h1
  have h2 := Finsupp.mapDomain_injective hsnoc h1
  ext f
  have h3 := DFunLike.congr_fun h2 f
  simp only [Finsupp.mapRange_apply] at h3
  exact TauCeti.TypeAHeckeAlgebra.strandIncl_injective R u n h3

private noncomputable def finsuppProdEquiv (n : ℕ) :
    (((Fin n → ℤ) × Equiv.Perm (Fin n)) →₀ R) ≃ₗ[R]
      ((Fin n → ℤ) →₀ TauCeti.TypeAHeckeAlgebra R u n) :=
  (Finsupp.curryLinearEquiv R).trans
    (Finsupp.mapRange.linearEquiv
      (TauCeti.TypeAHeckeAlgebra.basisTw u (TauCeti.permCoxeterSystem n)).repr.symm)

/-- Lambropoulou basis equivalence
`(((Fin n → ℤ) × Equiv.Perm (Fin n)) →₀ R) ≃ₗ[R] GeneralizedTypeB R u n`
sending `single (f, w) 1` to `loopMonomial u f * typeAHom R u n (Tw u cs w)`. -/
noncomputable def loopBasisEquiv (n : ℕ) :
    (((Fin n → ℤ) × Equiv.Perm (Fin n)) →₀ R) ≃ₗ[R] GeneralizedTypeB R u n :=
  (finsuppProdEquiv R u n).trans (loopTypeAEquiv R u n)

/-- Lambropoulou basis $\Sigma_n$ of `GeneralizedTypeB R u n` indexed by
`(Fin n → ℤ) × Equiv.Perm (Fin n)`. -/
noncomputable def loopBasis (n : ℕ) :
    Module.Basis ((Fin n → ℤ) × Equiv.Perm (Fin n)) R (GeneralizedTypeB R u n) :=
  Module.Basis.ofRepr (loopBasisEquiv R u n).symm

/-- Evaluation of the Lambropoulou basis $\Sigma_n$ on `(f, w)`. -/
@[simp]
theorem loopBasis_apply {n : ℕ} (f : Fin n → ℤ) (w : Equiv.Perm (Fin n)) :
    loopBasis R u n (f, w) =
      loopMonomial u f *
        typeAHom R u n (TauCeti.TypeAHeckeAlgebra.Tw u (TauCeti.permCoxeterSystem n) w) := by
  change loopBasisEquiv R u n (Finsupp.single (f, w) 1) = _
  have hcurry : Finsupp.curryLinearEquiv (R := R) (Finsupp.single (f, w) (1 : R)) =
      Finsupp.single f (Finsupp.single w 1) := by
    ext g v
    simp [Finsupp.curryLinearEquiv, Finsupp.single_apply]
  simp only [loopBasisEquiv, finsuppProdEquiv, LinearEquiv.trans_apply, hcurry,
    Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, Module.Basis.repr_symm_apply,
    Finsupp.linearCombination_single, one_smul, TauCeti.TypeAHeckeAlgebra.coe_basisTw,
    loopTypeAEquiv_single]

end LoopBasis

end HeckeAlgebra.GeneralizedTypeB
