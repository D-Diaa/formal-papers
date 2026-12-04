/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Simplicial Linear Groups, Affine Path Contractibility, and Bass--Heller--Swan Nil Invariance

Following Gersten (1972), Wagoner (1973), and Weibel (2013, *The K-Book*, Ch. III--IV), we
formalize simplex rings `Δ^p_R`, Moore normality and Eckmann--Hilton commutativity, elementary
simplicial groups `elemDeltaGroup R N`, the Whitehead fibration, affine cone path contractions,
Bass--Heller--Swan nil invariance `IsKRegular`, and dual-number sharpness over `𝔽_5[ε]/(ε^2)`.
-/

public section
universe u v

namespace PaperLib.NumberTheory.Iwasawa.SimplicialPlusBridge.VolodinAffineAcyclic

/-! ### 1. Polynomial Simplex Rings `Δ^p_R` and Simplicial Algebra Operators -/

/-- Barycentric coordinate functions `t_0, ..., t_p ∈ Δ^p_R` satisfying `∑_{i=0}^p t_i = 1`. -/
@[expose] noncomputable def baryCoord (R : Type u) [CommRing R] (p : ℕ) (i : Fin (p + 1)) :
    MvPolynomial (Fin p) R :=
  Fin.cases (1 - ∑ m : Fin p, MvPolynomial.X m) (fun m => MvPolynomial.X m) i
@[simp] theorem baryCoord_zero (R : Type u) [CommRing R] (p : ℕ) :
    baryCoord R p 0 = 1 - ∑ m : Fin p, MvPolynomial.X m := rfl
@[simp] theorem baryCoord_succ (R : Type u) [CommRing R] (p : ℕ) (m : Fin p) :
    baryCoord R p m.succ = MvPolynomial.X m := rfl

/-- Universal `R`-algebra lift `Δ^p_R →ₐ[R] A` sending `X_m ↦ w_{m+1}` for `w : Fin (p + 1) → A`. -/
@[expose] noncomputable def liftDeltaAlgHom {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] {p : ℕ} (w : Fin (p + 1) → A) : MvPolynomial (Fin p) R →ₐ[R] A :=
  MvPolynomial.aeval (fun m : Fin p => w m.succ)

/-- Partition of unity `∑_{i=0}^p t_i = 1` on `Δ^p_R`. -/
theorem sum_baryCoord (R : Type u) [CommRing R] (p : ℕ) :
    (∑ i : Fin (p + 1), baryCoord R p i) = 1 := by
  rw [Fin.sum_univ_succ, baryCoord_zero]
  simp only [baryCoord_succ, sub_add_cancel]

/-- Evaluation of `liftDeltaAlgHom w` on every barycentric coordinate when `∑ w_i = 1`. -/
theorem liftDeltaAlgHom_baryCoord {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] {p : ℕ} (w : Fin (p + 1) → A) (hw : (∑ i : Fin (p + 1), w i) = 1)
    (i : Fin (p + 1)) : liftDeltaAlgHom (R := R) w (baryCoord R p i) = w i := by
  refine Fin.cases ?_ (fun m => MvPolynomial.aeval_X (fun k : Fin p => w k.succ) m) i
  change MvPolynomial.aeval (fun m : Fin p => w m.succ) (1 - ∑ m : Fin p, MvPolynomial.X m) = w 0
  rw [map_sub, map_one, map_sum]
  simp only [MvPolynomial.aeval_X]
  rw [Fin.sum_univ_succ] at hw
  rw [← hw, add_sub_cancel_right]

/-- Two `R`-algebra homomorphisms out of `Δ^p_R` are equal iff they agree on all `baryCoord`. -/
theorem deltaAlgHom_ext {R : Type u} [CommRing R] {A : Type v} [CommRing A] [Algebra R A]
    {p : ℕ} {f g : MvPolynomial (Fin p) R →ₐ[R] A}
    (h : ∀ i : Fin (p + 1), f (baryCoord R p i) = g (baryCoord R p i)) : f = g :=
  MvPolynomial.algHom_ext fun m => h m.succ

/-- Weight tuple inserting `0` at index `i : Fin (n + 1)` into `w : Fin n → A`. -/
@[expose] def insertZeroTuple {A : Type v} [Zero A] :
    ∀ {n : ℕ}, Fin (n + 1) → (Fin n → A) → Fin (n + 1) → A
  | 0, _, w => Fin.cases 0 w
  | _ + 1, i, w => Fin.cases (Fin.cases 0 w)
      (fun i' => Fin.cases (w 0) (insertZeroTuple i' (fun m => w m.succ))) i
@[simp] private theorem insertZeroTuple_zero {A : Type v} [Zero A] {n : ℕ} (w : Fin n → A) :
    insertZeroTuple 0 w = Fin.cases 0 w := Nat.casesOn n (fun _ => rfl) (fun _ _ => rfl) w
@[simp] private theorem insertZeroTuple_succ {A : Type v} [Zero A] {m : ℕ} (i' : Fin (m + 1))
    (w : Fin (m + 1) → A) :
    insertZeroTuple i'.succ w = Fin.cases (w 0) (insertZeroTuple i' (fun x => w x.succ)) := rfl
/-- Weight tuple summing adjacent entries `u_j + u_{j+1}` at `j : Fin (n + 1)`. -/
@[expose] def mergeAdjTuple {A : Type v} [Add A] :
    ∀ {n : ℕ}, Fin (n + 1) → (Fin (n + 2) → A) → Fin (n + 1) → A
  | 0, _, u => fun _ => u 0 + u 1
  | _ + 1, j, u => Fin.cases (Fin.cases (u 0 + u 1) (fun m => u m.succ.succ))
      (fun j' => Fin.cases (u 0) (mergeAdjTuple j' (fun m => u m.succ))) j
private theorem sum_insertZeroTuple {A : Type v} [AddCommMonoid A] :
    ∀ {n : ℕ} (i : Fin (n + 1)) (w : Fin n → A),
      (∑ r : Fin (n + 1), insertZeroTuple i w r) = ∑ s : Fin n, w s
  | 0, i, _ => by
    rw [Fin.eq_zero i, insertZeroTuple_zero, Fin.sum_univ_one, Fin.cases_zero, Fin.sum_univ_zero]
  | _ + 1, i, w => Fin.cases (by
      rw [insertZeroTuple_zero, Fin.sum_univ_succ, Fin.cases_zero]
      simp only [Fin.cases_succ, zero_add])
    (fun i' => by
      rw [insertZeroTuple_succ, Fin.sum_univ_succ, Fin.cases_zero]
      simp only [Fin.cases_succ]
      rw [sum_insertZeroTuple i' (fun x => w x.succ), ← Fin.sum_univ_succ]) i
private theorem sum_mergeAdjTuple {A : Type v} [AddCommMonoid A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (u : Fin (n + 2) → A),
      (∑ r : Fin (n + 1), mergeAdjTuple j u r) = ∑ q : Fin (n + 2), u q
  | 0, _, _ => by
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    rfl
  | _ + 1, j, u => Fin.cases (by
      dsimp only [mergeAdjTuple, Fin.cases_zero]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := u), Fin.sum_univ_succ (f := fun x => u x.succ)]
      simp only [Fin.cases_zero, Fin.cases_succ]
      exact add_assoc (u 0) (u 1) _)
    (fun j' => by
      dsimp only [mergeAdjTuple, Fin.cases_succ]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := u)]
      simp only [Fin.cases_zero, Fin.cases_succ]
      rw [sum_mergeAdjTuple j' (fun x => u x.succ)]) j
private theorem insertZeroTuple_comm {A : Type v} [Zero A] :
    ∀ {n : ℕ} (i j : Fin (n + 1)), (i : ℕ) ≤ (j : ℕ) → ∀ (w : Fin n → A),
      insertZeroTuple j.succ (insertZeroTuple i w) =
        insertZeroTuple i.castSucc (insertZeroTuple j w)
  | 0, i, j, _, _ => by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    exact funext (Fin.cases rfl (Fin.cases rfl fun x => Fin.elim0 x))
  | _ + 1, i, j, hij, w => by
    refine Fin.cases (fun _ => Fin.cases
      (funext (Fin.cases rfl fun r' => Fin.cases rfl (fun _ => rfl) r')) (fun _ => rfl) j)
      (fun i' => Fin.cases (fun hbad => False.elim (Nat.not_succ_le_zero i'.1 hbad))
        (fun j' hij' => ?_) j) i hij
    have hcast : (i'.succ).castSucc = (i'.castSucc).succ := rfl
    rw [hcast, insertZeroTuple_succ, insertZeroTuple_succ, insertZeroTuple_succ,
      insertZeroTuple_succ]
    refine funext (Fin.cases rfl fun r' => ?_)
    simp only [Fin.cases_succ]
    exact congrFun (insertZeroTuple_comm i' j' (Nat.le_of_succ_le_succ hij') (fun x => w x.succ)) r'
private theorem mergeAdj_insertZero_castSucc {A : Type v} [AddZeroClass A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      mergeAdjTuple j (insertZeroTuple j.castSucc w) = w
  | 0, j, w => funext fun r => by
    rw [Fin.eq_zero j, Fin.eq_zero r]
    exact zero_add (w 0)
  | _ + 1, j, w => Fin.cases (funext (Fin.cases (zero_add (w 0)) fun _ => rfl))
      (fun j' => funext (Fin.cases rfl fun r' =>
        congrFun (mergeAdj_insertZero_castSucc j' (fun x => w x.succ)) r')) j
private theorem mergeAdj_insertZero_succ {A : Type v} [AddZeroClass A] :
    ∀ {n : ℕ} (j : Fin (n + 1)) (w : Fin (n + 1) → A),
      mergeAdjTuple j (insertZeroTuple j.succ w) = w
  | 0, j, w => funext fun r => by
    rw [Fin.eq_zero j, Fin.eq_zero r]
    exact add_zero (w 0)
  | _ + 1, j, w => Fin.cases (funext (Fin.cases (add_zero (w 0)) fun _ => rfl))
      (fun j' => funext (Fin.cases rfl fun r' =>
        congrFun (mergeAdj_insertZero_succ j' (fun x => w x.succ)) r')) j
private theorem mergeAdj_insertZero_lt {A : Type v} [AddZeroClass A] :
    ∀ {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)), (i : ℕ) ≤ (j : ℕ) → ∀ (w : Fin (n + 2) → A),
      mergeAdjTuple j.succ (insertZeroTuple i.castSucc w) = insertZeroTuple i (mergeAdjTuple j w)
  | 0, i, j, hij, _ => by
    have hi0 : i = 0 :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt_of_le_of_lt hij j.2)))
    rw [hi0, Fin.eq_zero j]
    exact funext (Fin.cases rfl (Fin.cases rfl fun x => Fin.elim0 x))
  | _ + 1, i, j, hij, w => Fin.cases (fun _ => funext (Fin.cases rfl fun _ => rfl))
      (fun i' => Fin.cases (fun hbad => False.elim (Nat.not_succ_le_zero i'.1 hbad))
        (fun j' hij' => funext (Fin.cases rfl fun q' => congrFun
          (mergeAdj_insertZero_lt i' j' (Nat.le_of_succ_le_succ hij') (fun x => w x.succ)) q')) j)
      i hij
private theorem mergeAdj_insertZero_gt {A : Type v} [AddZeroClass A] :
    ∀ {n : ℕ} (j k : Fin (n + 1)), (j : ℕ) ≤ (k : ℕ) → ∀ (w : Fin (n + 2) → A),
      mergeAdjTuple j.castSucc (insertZeroTuple k.succ.succ w) =
        insertZeroTuple k.succ (mergeAdjTuple j w)
  | 0, j, k, _, _ => by
    rw [Fin.eq_zero j, Fin.eq_zero k]
    exact funext (Fin.cases rfl (Fin.cases rfl fun x => Fin.elim0 x))
  | _ + 1, j, k, hjk, w => Fin.cases (fun _ => funext (Fin.cases rfl fun _ => rfl))
      (fun j' => Fin.cases (fun hbad => False.elim (Nat.not_succ_le_zero j'.1 hbad))
        (fun k' hjk' => funext (Fin.cases rfl fun q' => congrFun
          (mergeAdj_insertZero_gt j' k' (Nat.le_of_succ_le_succ hjk') (fun x => w x.succ)) q')) k)
      j hjk
private theorem map_insertZeroTuple {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (φ : F) :
    ∀ {n : ℕ} (a : Fin (n + 1)) (w : Fin n → A) (q : Fin (n + 1)),
      φ (insertZeroTuple a w q) = insertZeroTuple a (fun s => φ (w s)) q
  | 0, a, _, q => by
    rw [Fin.eq_zero a, Fin.eq_zero q]
    exact map_zero φ
  | _ + 1, a, w, q => Fin.cases (Fin.cases (map_zero φ) (fun _ => rfl) q)
      (fun a' => Fin.cases rfl (fun q' => map_insertZeroTuple φ a' (fun x => w x.succ) q') q) a
private theorem map_mergeAdjTuple {A B : Type*} [AddZeroClass A] [AddZeroClass B]
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (φ : F) :
    ∀ {n : ℕ} (a : Fin (n + 1)) (u : Fin (n + 2) → A) (r : Fin (n + 1)),
      φ (mergeAdjTuple a u r) = mergeAdjTuple a (fun q => φ (u q)) r
  | 0, _, u, r => by
    rw [Fin.eq_zero r]
    exact map_add φ (u 0) (u 1)
  | _ + 1, a, u, r => Fin.cases (Fin.cases (map_add φ (u 0) (u 1)) (fun _ => rfl) r)
      (fun a' => Fin.cases rfl (fun r' => map_mergeAdjTuple φ a' (fun x => u x.succ) r') r) a

/-- Simplicial face `R`-algebra homomorphism `∂_i : Δ^{p+1}_R →ₐ[R] Δ^p_R` (`0 ≤ i ≤ p + 1`). -/
@[expose] noncomputable def deltaFaceAlgHom (R : Type u) [CommRing R] (p : ℕ) (i : Fin (p + 2)) :
    MvPolynomial (Fin (p + 1)) R →ₐ[R] MvPolynomial (Fin p) R :=
  liftDeltaAlgHom (insertZeroTuple i (baryCoord R p))
/-- Simplicial degeneracy `R`-algebra homomorphism `s_j : Δ^p_R →ₐ[R] Δ^{p+1}_R` (`0 ≤ j ≤ p`). -/
@[expose] noncomputable def deltaDegenAlgHom (R : Type u) [CommRing R] (p : ℕ) (j : Fin (p + 1)) :
    MvPolynomial (Fin p) R →ₐ[R] MvPolynomial (Fin (p + 1)) R :=
  liftDeltaAlgHom (mergeAdjTuple j (baryCoord R (p + 1)))
/-- Vertex evaluation `R`-algebra homomorphism `ev_v : Δ^p_R →ₐ[R] R` at vertex `v`. -/
@[expose] noncomputable def deltaVertexAlgHom (R : Type u) [CommRing R] (p : ℕ) (v : Fin (p + 1)) :
    MvPolynomial (Fin p) R →ₐ[R] R :=
  liftDeltaAlgHom (fun i : Fin (p + 1) => if i = v then 1 else 0)
@[simp] theorem deltaFaceAlgHom_baryCoord (R : Type u) [CommRing R] (p : ℕ) (i q : Fin (p + 2)) :
    deltaFaceAlgHom R p i (baryCoord R (p + 1) q) = insertZeroTuple i (baryCoord R p) q :=
  liftDeltaAlgHom_baryCoord _ (by rw [sum_insertZeroTuple, sum_baryCoord]) q
@[simp] theorem deltaDegenAlgHom_baryCoord (R : Type u) [CommRing R] (p : ℕ) (j r : Fin (p + 1)) :
    deltaDegenAlgHom R p j (baryCoord R p r) = mergeAdjTuple j (baryCoord R (p + 1)) r :=
  liftDeltaAlgHom_baryCoord _ (by rw [sum_mergeAdjTuple, sum_baryCoord]) r
/-- Polynomial peeling `R`-algebra isomorphism `Δ^{p+1}_R ≃ₐ[R] (Δ^p_R)[T]` peeling `X_0` as `T`. -/
@[expose] noncomputable def deltaSuccPolyEquiv (R : Type u) [CommRing R] (p : ℕ) :
    MvPolynomial (Fin (p + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin p) R) :=
  MvPolynomial.finSuccEquiv R p

/-- **Simplicial Face Commutation Law (`∂_i ∘ ∂_{j+1} = ∂_j ∘ ∂_i` for `i ≤ j`)** on `Δ^{p+2}_R`. -/
theorem deltaFaceAlgHom_comp_le (R : Type u) [CommRing R] (p : ℕ) (i j : Fin (p + 2))
    (hij : i ≤ j) :
    (deltaFaceAlgHom R p i).comp (deltaFaceAlgHom R (p + 1) j.succ) =
      (deltaFaceAlgHom R p j).comp (deltaFaceAlgHom R (p + 1) i.castSucc) :=
  deltaAlgHom_ext fun q => by
    simp only [AlgHom.comp_apply, deltaFaceAlgHom_baryCoord, map_insertZeroTuple]
    exact congrFun (insertZeroTuple_comm i j hij (baryCoord R p)) q

/-- **Full Simplicial Degeneracy-Face Laws** on `Δ^p_R`: section laws, lower (`i ≤ j`), upper. -/
theorem deltaFaceAlgHom_degen_laws (R : Type u) [CommRing R] (p : ℕ) :
    (∀ j : Fin (p + 1),
      (deltaFaceAlgHom R p j.castSucc).comp (deltaDegenAlgHom R p j) = AlgHom.id R _ ∧
        (deltaFaceAlgHom R p j.succ).comp (deltaDegenAlgHom R p j) = AlgHom.id R _) ∧
    (∀ (i : Fin (p + 2)) (j : Fin (p + 1)), (i : ℕ) ≤ (j : ℕ) →
      (deltaFaceAlgHom R (p + 1) i.castSucc).comp (deltaDegenAlgHom R (p + 1) j.succ) =
        (deltaDegenAlgHom R p j).comp (deltaFaceAlgHom R p i)) ∧
    (∀ (j k : Fin (p + 1)), j ≤ k →
      (deltaFaceAlgHom R (p + 1) k.succ.succ).comp (deltaDegenAlgHom R (p + 1) j.castSucc) =
        (deltaDegenAlgHom R p j).comp (deltaFaceAlgHom R p k.succ)) := by
  refine ⟨fun j => ⟨deltaAlgHom_ext fun r => ?_, deltaAlgHom_ext fun r => ?_⟩,
    fun i j hij => deltaAlgHom_ext fun r => ?_, fun j k hjk => deltaAlgHom_ext fun r => ?_⟩
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, deltaDegenAlgHom_baryCoord,
      map_mergeAdjTuple, deltaFaceAlgHom_baryCoord]
    exact congrFun (mergeAdj_insertZero_castSucc j (baryCoord R p)) r
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, deltaDegenAlgHom_baryCoord,
      map_mergeAdjTuple, deltaFaceAlgHom_baryCoord]
    exact congrFun (mergeAdj_insertZero_succ j (baryCoord R p)) r
  · simp only [AlgHom.comp_apply, deltaDegenAlgHom_baryCoord, map_mergeAdjTuple,
      deltaFaceAlgHom_baryCoord, map_insertZeroTuple]
    exact congrFun (mergeAdj_insertZero_lt i j hij (baryCoord R (p + 1))) r
  · simp only [AlgHom.comp_apply, deltaDegenAlgHom_baryCoord, map_mergeAdjTuple,
      deltaFaceAlgHom_baryCoord, map_insertZeroTuple]
    exact congrFun (mergeAdj_insertZero_gt j k hjk (baryCoord R (p + 1))) r

/-! ### 2. Non-Abelian Simplicial Groups, Moore Homotopy `mooreHomotopy`, and `deltaGroup R N` -/

/-- Non-abelian simplicial group operators `(∂_i, s_j)` on a graded family of groups `G`. -/
structure SimplicialGroup (G : ℕ → Type v) [∀ p, Group (G p)] where
  /-- Simplicial face homomorphisms `∂_i : G_{p+1} →* G_p`. -/
  face : ∀ p : ℕ, Fin (p + 2) → (G (p + 1) →* G p)
  /-- Simplicial degeneracy homomorphisms `s_j : G_p →* G_{p+1}`. -/
  degen : ∀ p : ℕ, Fin (p + 1) → (G p →* G (p + 1))

/-- Full simplicial group face-degeneracy compatibility laws on `SimplicialGroup`. -/
@[expose] def IsSimplicialGroup {G : ℕ → Type v} [∀ p, Group (G p)] (S : SimplicialGroup G) :
    Prop :=
  (∀ (p : ℕ) (i j : Fin (p + 2)), i ≤ j →
    (S.face p i).comp (S.face (p + 1) j.succ) = (S.face p j).comp (S.face (p + 1) i.castSucc)) ∧
  (∀ (p : ℕ) (j : Fin (p + 1)),
    (S.face p j.castSucc).comp (S.degen p j) = MonoidHom.id (G p) ∧
      (S.face p j.succ).comp (S.degen p j) = MonoidHom.id (G p)) ∧
  (∀ (p : ℕ) (i : Fin (p + 2)) (j : Fin (p + 1)), (i : ℕ) ≤ (j : ℕ) →
    (S.face (p + 1) i.castSucc).comp (S.degen (p + 1) j.succ) = (S.degen p j).comp (S.face p i)) ∧
  (∀ (p : ℕ) (j k : Fin (p + 1)), j ≤ k →
    (S.face (p + 1) k.succ.succ).comp (S.degen (p + 1) j.castSucc) =
      (S.degen p j).comp (S.face p k.succ))

/-- Multiplicative group commutator `groupComm x y = x * y * x⁻¹ * y⁻¹`. -/
@[expose] def groupComm {G : Type v} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹
/-- Derived subgroup `[G, G]` generated by all multiplicative commutators `groupComm x y`. -/
@[expose] def derivedGrp (G : Type v) [Group G] : Subgroup G :=
  Subgroup.closure {g : G | ∃ x y : G, groupComm x y = g}
/-- Vanishing of `groupComm x y` for commuting elements, and conjugation identity. -/
theorem groupComm_identities {G : Type v} [Group G] (x y : G) :
    (x * y = y * x → groupComm x y = 1) ∧
      (x * y)⁻¹ * (y * x) = (x * y)⁻¹ * groupComm y x * (x * y) :=
  ⟨fun h => by
    dsimp only [groupComm]
    rw [h]
    group, by
    dsimp only [groupComm]
    group⟩
private theorem map_groupComm {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (groupComm x y) = groupComm (f x) (f y) := by
  simp only [groupComm, map_mul, map_inv]

/-- Moore normalization subgroup `N_p(G) = ⋂_{i=1}^p ker(∂_i) ≤ G_p` (`N_0 = G_0`). -/
@[expose] def mooreNormals {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) : ∀ p : ℕ, Subgroup (G p)
  | 0 => ⊤
  | m + 1 => ⨅ i : Fin (m + 1), (S.face m i.succ).ker
/-- Characterization of membership in `mooreNormals S (m + 1)`. -/
theorem mem_mooreNormals_succ_iff {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (m : ℕ) (x : G (m + 1)) :
    x ∈ mooreNormals S (m + 1) ↔ ∀ i : Fin (m + 1), S.face m i.succ x = 1 := by
  rw [mooreNormals, Subgroup.mem_iInf]
  rfl
/-- Moore spherical cycle subgroup `Z_p(G) = ⋂_{i=0}^p ker(∂_i) ≤ G_p` (`Z_0 = G_0`). -/
@[expose] def mooreCycles {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) : ∀ p : ℕ, Subgroup (G p)
  | 0 => ⊤
  | m + 1 => ⨅ i : Fin (m + 2), (S.face m i).ker
/-- Normal Moore boundary subgroup `B_p(G) ◁ Z_p(G)` generated by `∂_0(N_{p+1}(G)) ∩ Z_p(G)`. -/
@[expose] def mooreBoundaries {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (p : ℕ) : Subgroup (mooreCycles S p) :=
  Subgroup.normalClosure
    (((Subgroup.map (S.face p 0) (mooreNormals S (p + 1))).comap
      (mooreCycles S p).subtype) : Set (mooreCycles S p))
instance instNormalMooreBoundaries {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (p : ℕ) : Subgroup.Normal (mooreBoundaries S p) :=
  Subgroup.normalClosure_normal

/-- **Moore's Normality Theorem (Weibel Lemma IV.11.1)**. -/
theorem mooreBoundaries_normal {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) (p : ℕ) :
    Subgroup.map (S.face p 0) (mooreNormals S (p + 1)) ≤ mooreCycles S p ∧
      mooreBoundaries S p =
        (Subgroup.map (S.face p 0) (mooreNormals S (p + 1))).comap (mooreCycles S p).subtype := by
  let rawB := (Subgroup.map (S.face p 0) (mooreNormals S (p + 1))).comap (mooreCycles S p).subtype
  have hraw_norm : Subgroup.Normal rawB := ⟨fun b ⟨w, hw, hbw⟩ z =>
    ⟨S.degen p 0 z.1 * w * (S.degen p 0 z.1)⁻¹, by
      rw [SetLike.mem_coe, mem_mooreNormals_succ_iff] at hw ⊢
      intro j
      rw [map_mul, map_mul, map_inv, hw j, mul_one]
      cases p with
      | zero => exact mul_inv_cancel _
      | succ m =>
        refine Fin.cases (mul_inv_cancel _) (fun k => ?_) j
        have hcomm := DFunLike.congr_fun (hS.2.2.2 m 0 k (Fin.zero_le k)) z.1
        simp only [MonoidHom.comp_apply, Fin.castSucc_zero] at hcomm
        have hz_k : S.face m k.succ z.1 = 1 := (Subgroup.mem_iInf.mp z.2) k.succ
        rw [hcomm, hz_k, map_one, mul_inv_cancel], by
      change S.face p 0 (S.degen p 0 z.1 * w * (S.degen p 0 z.1)⁻¹) = z.1 * b.1 * z.1⁻¹
      have hs0 : S.face p 0 (S.degen p 0 z.1) = z.1 := DFunLike.congr_fun (hS.2.1 p 0).1 z.1
      have hbw' : S.face p 0 w = b.1 := hbw
      rw [map_mul, map_mul, map_inv, hs0, hbw']⟩⟩
  refine ⟨?_, le_antisymm (@Subgroup.normalClosure_le_normal _ _ _ rawB hraw_norm fun _ hx => hx)
    fun _ hx => Subgroup.subset_normalClosure hx⟩
  cases p with
  | zero => exact le_top
  | succ m =>
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, mem_mooreNormals_succ_iff] at hw
    rw [mooreCycles, Subgroup.mem_iInf]
    intro i
    have hcomm := DFunLike.congr_fun (hS.1 m 0 i (Fin.zero_le i)) w
    simp only [MonoidHom.comp_apply, Fin.castSucc_zero] at hcomm
    rw [MonoidHom.mem_ker, ← hcomm, hw i, map_one]

/-- **Moore Simplicial Homotopy Group `π_p(S) = Z_p(S) ⧸ B_p(S)`**. -/
@[expose] def mooreHomotopy {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (p : ℕ) : Type v := ↥(mooreCycles S p) ⧸ mooreBoundaries S p
instance instGroupMooreHomotopy {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (p : ℕ) : Group (mooreHomotopy S p) :=
  QuotientGroup.Quotient.group (mooreBoundaries S p)
/-- Canonical quotient map `Z_p(S) →* mooreHomotopy S p`. -/
@[expose] def mooreHomotopyMk {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) (p : ℕ) : mooreCycles S p →* mooreHomotopy S p :=
  QuotientGroup.mk' (mooreBoundaries S p)

/-- **Higher Simplicial Eckmann--Hilton Commutativity**: `mooreHomotopy S (m + 1)` is abelian. -/
theorem mooreHomotopy_mul_comm {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) (m : ℕ) :
    ∀ x y : mooreHomotopy S (m + 1), x * y = y * x := by
  intro x y
  obtain ⟨cx, rfl⟩ := QuotientGroup.mk'_surjective (mooreBoundaries S (m + 1)) x
  obtain ⟨cy, rfl⟩ := QuotientGroup.mk'_surjective (mooreBoundaries S (m + 1)) y
  change QuotientGroup.mk (cx * cy) = QuotientGroup.mk (cy * cx)
  rw [QuotientGroup.eq, (groupComm_identities cx cy).2]
  have hcomm_mem : groupComm cy cx ∈ mooreBoundaries S (m + 1) := by
    let u := S.degen (m + 1) 0 cy.1
    let v := S.degen (m + 1) 0 cx.1 * (S.degen (m + 1) ⟨1, by omega⟩ cx.1)⁻¹
    refine Subgroup.subset_normalClosure ⟨groupComm u v, ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_mooreNormals_succ_iff]
      intro j
      rw [map_groupComm]
      refine Fin.cases ?_ (fun k => ?_) j
      · have hv1_a : S.face (m + 1) 1 (S.degen (m + 1) 0 cx.1) = cx.1 :=
          DFunLike.congr_fun (hS.2.1 (m + 1) 0).2 cx.1
        have hv1_b : S.face (m + 1) 1 (S.degen (m + 1) ⟨1, by omega⟩ cx.1) = cx.1 :=
          DFunLike.congr_fun (hS.2.1 (m + 1) ⟨1, by omega⟩).1 cx.1
        have hv1 : S.face (m + 1) 1 v = 1 := by
          dsimp only [v]
          rw [map_mul, map_inv, hv1_a, hv1_b, mul_inv_cancel]
        have h1 : (0 : Fin (m + 2)).succ = 1 := rfl
        rw [h1, hv1]
        dsimp only [groupComm]
        group
      · have hc := DFunLike.congr_fun (hS.2.2.2 m 0 k (Fin.zero_le k)) cy.1
        simp only [MonoidHom.comp_apply, Fin.castSucc_zero] at hc
        rw [hc, (Subgroup.mem_iInf.mp cy.2) k.succ, map_one]
        dsimp only [groupComm]
        group
    · change S.face (m + 1) 0 (groupComm u v) = (groupComm cy cx).1
      rw [map_groupComm]
      have hu0 : S.face (m + 1) 0 u = cy.1 := DFunLike.congr_fun (hS.2.1 (m + 1) 0).1 cy.1
      have hv0_a : S.face (m + 1) 0 (S.degen (m + 1) 0 cx.1) = cx.1 :=
        DFunLike.congr_fun (hS.2.1 (m + 1) 0).1 cx.1
      have hc := DFunLike.congr_fun (hS.2.2.1 m 0 0 le_rfl) cx.1
      simp only [MonoidHom.comp_apply, Fin.castSucc_zero] at hc
      have h1_idx : (0 : Fin (m + 1)).succ = ⟨1, by omega⟩ := rfl
      have hv0_b : S.face (m + 1) 0 (S.degen (m + 1) ⟨1, by omega⟩ cx.1) = 1 := by
        rw [← h1_idx, hc, (Subgroup.mem_iInf.mp cx.2) 0, map_one]
      have hv0 : S.face (m + 1) 0 v = cx.1 := by
        dsimp only [v]
        rw [map_mul, map_inv, hv0_a, hv0_b, inv_one, mul_one]
      rw [hu0, hv0]
      rfl
  have hconj := (Subgroup.normalClosure_normal).conj_mem _ hcomm_mem (cx * cy)⁻¹
  rw [inv_inv] at hconj
  exact hconj

/-- Functorial pushforward `GL_N(f) : GL_N(A) →* GL_N(B)` along `f : A →+* B`. -/
@[expose] def mapGLMonoidHom {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (N : ℕ) (f : A →+* B) :
    Matrix.GeneralLinearGroup (Fin N) A →* Matrix.GeneralLinearGroup (Fin N) B where
  toFun g :=
    { val := Matrix.of fun i j => f (g.val i j)
      inv := Matrix.of fun i j => f (g.inv i j)
      val_inv := Matrix.ext fun i j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← map_mul, ← map_sum]
        have h := congr_fun (congr_fun g.val_inv i) j
        rw [Matrix.mul_apply] at h
        rw [h, Matrix.one_apply, apply_ite f, map_one, map_zero]
      inv_val := Matrix.ext fun i j => by
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← map_mul, ← map_sum]
        have h := congr_fun (congr_fun g.inv_val i) j
        rw [Matrix.mul_apply] at h
        rw [h, Matrix.one_apply, apply_ite f, map_one, map_zero] }
  map_one' := Units.ext <| Matrix.ext fun i j => by
    simp only [Units.val_one, Matrix.of_apply, Matrix.one_apply, apply_ite f, map_one, map_zero]
  map_mul' _ _ := Units.ext <| Matrix.ext fun _ _ => by
    simp only [Units.val_mul, Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul]
@[simp] theorem mapGLMonoidHom_val {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (N : ℕ) (f : A →+* B) (g : Matrix.GeneralLinearGroup (Fin N) A) (i j : Fin N) :
    (mapGLMonoidHom N f g).val i j = f (g.val i j) := rfl
theorem mapGLMonoidHom_id (A : Type u) [CommRing A] (N : ℕ) :
    mapGLMonoidHom N (RingHom.id A) = MonoidHom.id (Matrix.GeneralLinearGroup (Fin N) A) :=
  MonoidHom.ext fun _ => Units.ext <| Matrix.ext fun _ _ => rfl
theorem mapGLMonoidHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (N : ℕ) (g : B →+* C) (f : A →+* B) :
    mapGLMonoidHom N (g.comp f) = (mapGLMonoidHom N g).comp (mapGLMonoidHom N f) :=
  MonoidHom.ext fun _ => Units.ext <| Matrix.ext fun _ _ => rfl

/-- **Karoubi--Villamayor Polynomial Simplicial Linear Group `deltaGroup R N = GL_N(Δ^∙_R)`**. -/
@[expose] noncomputable def deltaGroup (R : Type u) [CommRing R] (N : ℕ) :
    SimplicialGroup (fun p => Matrix.GeneralLinearGroup (Fin N) (MvPolynomial (Fin p) R)) where
  face p i := mapGLMonoidHom N (deltaFaceAlgHom R p i).toRingHom
  degen p j := mapGLMonoidHom N (deltaDegenAlgHom R p j).toRingHom

/-- `deltaGroup R N` satisfies `IsSimplicialGroup` for every commutative ring `R` and rank `N`. -/
theorem isSimplicialGroup_deltaGroup (R : Type u) [CommRing R] (N : ℕ) :
    IsSimplicialGroup (deltaGroup R N) :=
  ⟨fun p i j hij => MonoidHom.ext fun g => Units.ext <| Matrix.ext fun a b =>
      DFunLike.congr_fun (deltaFaceAlgHom_comp_le R p i j hij) (g.val a b),
    fun p j => ⟨MonoidHom.ext fun g => Units.ext <| Matrix.ext fun a b =>
        DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).1 j).1 (g.val a b),
      MonoidHom.ext fun g => Units.ext <| Matrix.ext fun a b =>
        DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).1 j).2 (g.val a b)⟩,
    fun p i j hij => MonoidHom.ext fun g => Units.ext <| Matrix.ext fun a b =>
      DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).2.1 i j hij) (g.val a b),
    fun p j k hjk => MonoidHom.ext fun g => Units.ext <| Matrix.ext fun a b =>
      DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).2.2 j k hjk) (g.val a b)⟩
noncomputable instance instCommGroupMooreHomotopyDeltaSucc (R : Type u) [CommRing R] (N m : ℕ) :
    CommGroup (mooreHomotopy (deltaGroup R N) (m + 1)) :=
  { instGroupMooreHomotopy (deltaGroup R N) (m + 1) with
    mul_comm := mooreHomotopy_mul_comm (isSimplicialGroup_deltaGroup R N) m }

/-! ### 3. Elementary/Steinberg Simplicial Group `E_N(Δ^∙_R)` and Short Exact Fibration -/

/-- Off-diagonal single-entry matrix `r · E_{ij} ∈ M_N(A)` (`0` everywhere except `(i, j)`). -/
@[expose] def singleEntryMat (A : Type u) [CommRing A] (N : ℕ) (i j : Fin N) (r : A) :
    Matrix (Fin N) (Fin N) A := Matrix.of fun a b => if a = i ∧ b = j then r else 0
private theorem singleEntryMat_mul {A : Type u} [CommRing A] {N : ℕ}
    (i j k l : Fin N) (r s : A) :
    singleEntryMat A N i j r * singleEntryMat A N k l s =
      if j = k then singleEntryMat A N i l (r * s) else 0 :=
  Matrix.ext fun a b => by
    rw [Matrix.mul_apply]
    dsimp only [singleEntryMat, Matrix.of_apply]
    rw [Finset.sum_eq_single j (fun x _ hxj => by rw [ite_eq_right (fun h => hxj h.2), zero_mul])
      (fun hj => False.elim (hj (Finset.mem_univ j)))]
    by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl]
      dsimp only [Matrix.of_apply]
      by_cases hai : a = i
      · subst hai
        by_cases hbl : b = l
        · simp [hbl]
        · simp [hbl]
      · simp [hai]
    · rw [ite_eq_right hjk, Matrix.zero_apply, ite_eq_right (fun h : j = k ∧ b = l => hjk h.1),
        mul_zero]

private theorem singleEntryMat_add {A : Type u} [CommRing A] {N : ℕ} (i j : Fin N) (r s : A) :
    singleEntryMat A N i j r + singleEntryMat A N i j s = singleEntryMat A N i j (r + s) :=
  Matrix.ext fun _ _ => by
    simp only [singleEntryMat, Matrix.add_apply, Matrix.of_apply]
    split_ifs
    · rfl
    · exact add_zero 0

private theorem singleEntryMat_zero {A : Type u} [CommRing A] {N : ℕ} (i j : Fin N) :
    singleEntryMat A N i j 0 = 0 := Matrix.ext fun _ _ => by simp [singleEntryMat]

private theorem add_singleEntry_mul {A : Type u} [CommRing A] {N : ℕ}
    {i j : Fin N} (hij : i ≠ j) (r s : A) :
    (1 + singleEntryMat A N i j r) * (1 + singleEntryMat A N i j s) =
      1 + singleEntryMat A N i j (r + s) := by
  have hmul : singleEntryMat A N i j r * singleEntryMat A N i j s = 0 := by
    rw [singleEntryMat_mul, ite_eq_right hij.symm]
  calc (1 + singleEntryMat A N i j r) * (1 + singleEntryMat A N i j s)
      = 1 + (singleEntryMat A N i j r + singleEntryMat A N i j s) +
          singleEntryMat A N i j r * singleEntryMat A N i j s := by noncomm_ring
    _ = 1 + singleEntryMat A N i j (r + s) := by rw [hmul, add_zero, singleEntryMat_add]

/-- Elementary transvection `e_{ij}(r) = I_N + r E_{ij} ∈ GL_N(A)` for `i ≠ j`. -/
def elemTransvection (A : Type u) [CommRing A] (N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (r : A) : Matrix.GeneralLinearGroup (Fin N) A where
  val := 1 + singleEntryMat A N i j r
  inv := 1 + singleEntryMat A N i j (-r)
  val_inv := by rw [add_singleEntry_mul hij r (-r), add_neg_cancel, singleEntryMat_zero, add_zero]
  inv_val := by rw [add_singleEntry_mul hij (-r) r, neg_add_cancel, singleEntryMat_zero, add_zero]

/-- Addition, functoriality, and **Steinberg Commutator Relation** for transvections. -/
theorem elemTransvection_steinberg_laws {A : Type u} [CommRing A] {N : ℕ} :
    (∀ (i j : Fin N) (hij : i ≠ j) (r s : A),
      elemTransvection A N i j hij r * elemTransvection A N i j hij s =
        elemTransvection A N i j hij (r + s)) ∧
    (∀ {B : Type u} [CommRing B] (f : A →+* B) (i j : Fin N) (hij : i ≠ j) (r : A),
      mapGLMonoidHom N f (elemTransvection A N i j hij r) = elemTransvection B N i j hij (f r)) ∧
    (∀ (i j k : Fin N) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (r s : A),
      groupComm (elemTransvection A N i j hij r) (elemTransvection A N j k hjk s) =
        elemTransvection A N i k hik (r * s)) := by
  refine ⟨fun i j hij r s => Units.ext (add_singleEntry_mul hij r s),
    fun f i j hij r => Units.ext (Matrix.ext fun a b => ?_),
    fun i j k hij hjk hik r s => Units.ext ?_⟩
  · simp only [mapGLMonoidHom_val, elemTransvection, singleEntryMat, Matrix.add_apply,
      Matrix.one_apply, Matrix.of_apply, map_add, apply_ite f, map_one, map_zero]
  · have hinv1 : (elemTransvection A N i j hij r)⁻¹.val = 1 + singleEntryMat A N i j (-r) := rfl
    have hinv2 : (elemTransvection A N j k hjk s)⁻¹.val = 1 + singleEntryMat A N j k (-s) := rfl
    change (elemTransvection A N i j hij r * elemTransvection A N j k hjk s *
      (elemTransvection A N i j hij r)⁻¹ * (elemTransvection A N j k hjk s)⁻¹).val =
      1 + singleEntryMat A N i k (r * s)
    rw [Units.val_mul, Units.val_mul, Units.val_mul, hinv1, hinv2]
    dsimp only [elemTransvection]
    set Eij := singleEntryMat A N i j r
    set Eij' := singleEntryMat A N i j (-r)
    set Ejk := singleEntryMat A N j k s
    set Ejk' := singleEntryMat A N j k (-s)
    have hstep1 : (1 + Eij) * (1 + Ejk) * (1 + Eij') =
        1 + Ejk + singleEntryMat A N i k (r * s) := by
      calc (1 + Eij) * (1 + Ejk) * (1 + Eij')
          = 1 + (Eij + Eij') + Ejk + Eij * Ejk + Eij * Eij' + Ejk * Eij' +
              (Eij * Ejk) * Eij' := by noncomm_ring
        _ = 1 + Ejk + singleEntryMat A N i k (r * s) := by
          dsimp only [Eij, Eij', Ejk]
          rw [singleEntryMat_add, add_neg_cancel, singleEntryMat_zero, add_zero,
            singleEntryMat_mul, ite_eq_left rfl, singleEntryMat_mul, ite_eq_right hij.symm,
            singleEntryMat_mul, ite_eq_right hik.symm, singleEntryMat_mul, ite_eq_right hik.symm,
            add_zero, add_zero, add_zero]
    rw [hstep1]
    calc (1 + Ejk + singleEntryMat A N i k (r * s)) * (1 + Ejk')
        = 1 + (Ejk + Ejk') + singleEntryMat A N i k (r * s) + Ejk * Ejk' +
            singleEntryMat A N i k (r * s) * Ejk' := by noncomm_ring
      _ = 1 + singleEntryMat A N i k (r * s) := by
        dsimp only [Ejk, Ejk']
        rw [singleEntryMat_add, add_neg_cancel, singleEntryMat_zero, add_zero,
          singleEntryMat_mul, ite_eq_right hjk.symm, singleEntryMat_mul, ite_eq_right hjk.symm,
          add_zero, add_zero]

/-- Elementary subgroup `E_N(A) ≤ GL_N(A)` generated by all `elemTransvection A N i j hij r`. -/
@[expose] def elemSubgroup (A : Type u) [CommRing A] (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) A) :=
  Subgroup.closure {g | ∃ (i j : Fin N) (hij : i ≠ j) (r : A), g = elemTransvection A N i j hij r}

/-- Polynomial homotopy-zero normal subgroup `GL_N(R)_0 = ∂_0(ker(∂_1 : GL_N(Δ^1_R) → GL_N(R)))`. -/
@[expose] noncomputable def glHomotopyZero (R : Type u) [CommRing R] (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) R) :=
  Subgroup.map ((mapGLMonoidHom N (deltaVertexAlgHom R 0 0).toRingHom).comp
    ((deltaGroup R N).face 0 0)) (mooreNormals (deltaGroup R N) 1)

/-- `glHomotopyZero R N` is a normal subgroup of `GL_N(R)` for every `R` and `N`. -/
theorem glHomotopyZero_normal (R : Type u) [CommRing R] (N : ℕ) :
    Subgroup.Normal (glHomotopyZero R N) := by
  refine ⟨fun x hx y => ?_⟩
  rcases hx with ⟨w, hw, rfl⟩
  let y1 := mapGLMonoidHom N (algebraMap R (MvPolynomial (Fin 1) R)) y
  have hy_ev : mapGLMonoidHom N (deltaVertexAlgHom R 0 0).toRingHom
      ((deltaGroup R N).face 0 0 y1) = y := by
    have hid : ((deltaVertexAlgHom R 0 0).toRingHom.comp
        (deltaFaceAlgHom R 0 0).toRingHom).comp (algebraMap R (MvPolynomial (Fin 1) R)) =
        RingHom.id R :=
      RingHom.ext fun r => by
        change deltaVertexAlgHom R 0 0 (deltaFaceAlgHom R 0 0 (algebraMap R _ r)) = r
        rw [(deltaFaceAlgHom R 0 0).commutes, (deltaVertexAlgHom R 0 0).commutes]
        rfl
    dsimp only [y1, deltaGroup]
    rw [← MonoidHom.comp_apply, ← mapGLMonoidHom_comp, ← MonoidHom.comp_apply,
      ← mapGLMonoidHom_comp, hid, mapGLMonoidHom_id]
    rfl
  refine ⟨y1 * w * y1⁻¹, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_mooreNormals_succ_iff]
    intro idx
    rw [Fin.eq_zero idx, map_mul, map_mul, map_inv,
      (mem_mooreNormals_succ_iff (deltaGroup R N) 0 w).mp hw 0, mul_one, mul_inv_cancel]
  · simp only [MonoidHom.comp_apply, map_mul, map_inv, hy_ev]

instance instNormalGLHomotopyZero (R : Type u) [CommRing R] (N : ℕ) :
    Subgroup.Normal (glHomotopyZero R N) := glHomotopyZero_normal R N

/-- **Elementary Path Triviality (`E_N(R) ≤ GL_N(R)_0`) and Steinberg Perfection (`N ≥ 3`)**. -/
theorem elemSubgroup_le_glHomotopyZero_and_derived (R : Type u) [CommRing R] (N : ℕ) :
    elemSubgroup R N ≤ glHomotopyZero R N ∧
      (3 ≤ N → elemSubgroup R N ≤ derivedGrp (Matrix.GeneralLinearGroup (Fin N) R)) := by
  refine ⟨(Subgroup.closure_le (glHomotopyZero R N)).mpr ?_,
    fun hN => (Subgroup.closure_le _).mpr ?_⟩
  · rintro g ⟨i, j, hij, r, rfl⟩
    let cr : MvPolynomial (Fin 1) R := algebraMap R (MvPolynomial (Fin 1) R) r
    refine ⟨elemTransvection (MvPolynomial (Fin 1) R) N i j hij (cr * baryCoord R 1 1), ?_, ?_⟩
    · rw [SetLike.mem_coe, mem_mooreNormals_succ_iff]
      intro idx
      rw [Fin.eq_zero idx]
      dsimp only [deltaGroup]
      rw [(elemTransvection_steinberg_laws).2.1]
      have hz1 : insertZeroTuple (1 : Fin 2) (baryCoord R 0) 1 = 0 := rfl
      have hface1 : deltaFaceAlgHom R 0 1 (cr * baryCoord R 1 1) = 0 := by
        rw [map_mul, deltaFaceAlgHom_baryCoord, hz1, mul_zero]
      change elemTransvection _ N i j hij (deltaFaceAlgHom R 0 1 (cr * baryCoord R 1 1)) = 1
      rw [hface1]
      exact Units.ext <| Matrix.ext fun _ _ => by simp [elemTransvection, singleEntryMat]
    · simp only [MonoidHom.comp_apply, deltaGroup]
      rw [(elemTransvection_steinberg_laws).2.1, (elemTransvection_steinberg_laws).2.1]
      have hv0 : deltaVertexAlgHom R 0 0 (baryCoord R 0 0) = 1 :=
        liftDeltaAlgHom_baryCoord _ (by simp) 0
      have heval : deltaVertexAlgHom R 0 0 (deltaFaceAlgHom R 0 0 (cr * baryCoord R 1 1)) = r := by
        rw [map_mul, (deltaFaceAlgHom R 0 0).commutes r, deltaFaceAlgHom_baryCoord]
        change deltaVertexAlgHom R 0 0 (algebraMap R _ r * baryCoord R 0 0) = r
        rw [map_mul, (deltaVertexAlgHom R 0 0).commutes r, hv0, mul_one]
        rfl
      change elemTransvection R N i j hij
        (deltaVertexAlgHom R 0 0 (deltaFaceAlgHom R 0 0 (cr * baryCoord R 1 1))) = _
      rw [heval]
  · rintro g ⟨i, k, hik, r, rfl⟩
    let c0 : Fin N := ⟨0, by omega⟩
    let c1 : Fin N := ⟨1, by omega⟩
    let c2 : Fin N := ⟨2, by omega⟩
    have hex : ∃ j : Fin N, j ≠ i ∧ j ≠ k := by
      by_cases h0 : c0 ≠ i ∧ c0 ≠ k
      · exact ⟨c0, h0⟩
      · by_cases h1 : c1 ≠ i ∧ c1 ≠ k
        · exact ⟨c1, h1⟩
        · have h0v : i.1 = 0 ∨ k.1 = 0 := by
            by_contra hc
            exact h0 ⟨fun e => hc (Or.inl (congrArg Fin.val e.symm)),
              fun e => hc (Or.inr (congrArg Fin.val e.symm))⟩
          have h1v : i.1 = 1 ∨ k.1 = 1 := by
            by_contra hc
            exact h1 ⟨fun e => hc (Or.inl (congrArg Fin.val e.symm)),
              fun e => hc (Or.inr (congrArg Fin.val e.symm))⟩
          have hik_v : i.1 ≠ k.1 := fun e => hik (Fin.ext e)
          exact ⟨c2, fun e => by
              have hv : 2 = i.1 := congrArg Fin.val e
              omega,
            fun e => by
              have hv : 2 = k.1 := congrArg Fin.val e
              omega⟩
    obtain ⟨j, hji, hjk⟩ := hex
    have hst := (elemTransvection_steinberg_laws (A := R) (N := N)).2.2 i j k hji.symm hjk hik r 1
    rw [mul_one] at hst
    exact Subgroup.subset_closure ⟨_, _, hst⟩

/-- Functoriality of `elemSubgroup` and Kan surjectivity when `f` is surjective. -/
theorem mapGL_elemSubgroup {A B : Type u} [CommRing A] [CommRing B] (N : ℕ) (f : A →+* B) :
    Subgroup.map (mapGLMonoidHom N f) (elemSubgroup A N) ≤ elemSubgroup B N ∧
      (Function.Surjective f →
        Subgroup.map (mapGLMonoidHom N f) (elemSubgroup A N) = elemSubgroup B N) := by
  have hle : Subgroup.map (mapGLMonoidHom N f) (elemSubgroup A N) ≤ elemSubgroup B N := by
    rw [Subgroup.map_le_iff_le_comap, elemSubgroup, Subgroup.closure_le]
    rintro g ⟨i, j, hij, r, rfl⟩
    change mapGLMonoidHom N f (elemTransvection A N i j hij r) ∈ elemSubgroup B N
    rw [(elemTransvection_steinberg_laws).2.1]
    exact Subgroup.subset_closure ⟨i, j, hij, f r, rfl⟩
  refine ⟨hle, fun hsurj => le_antisymm hle ((Subgroup.closure_le _).mpr ?_)⟩
  rintro g ⟨i, j, hij, s, rfl⟩
  obtain ⟨r, rfl⟩ := hsurj s
  exact ⟨elemTransvection A N i j hij r, Subgroup.subset_closure ⟨i, j, hij, r, rfl⟩,
    (elemTransvection_steinberg_laws).2.1 f i j hij r⟩

private theorem isSimplicialGroup_of_sub {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S)
    {H : ∀ p, Subgroup (G p)} (T : SimplicialGroup (fun p => H p))
    (hf : ∀ p i (x : H (p + 1)), (T.face p i x).1 = S.face p i x.1)
    (hd : ∀ p j (x : H p), (T.degen p j x).1 = S.degen p j x.1) : IsSimplicialGroup T :=
  ⟨fun p i j hij => MonoidHom.ext fun x => Subtype.ext <| by
      simpa only [MonoidHom.comp_apply, hf] using DFunLike.congr_fun (hS.1 p i j hij) x.1,
    fun p j => ⟨MonoidHom.ext fun x => Subtype.ext <| by
        simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, hd] using
          DFunLike.congr_fun (hS.2.1 p j).1 x.1,
      MonoidHom.ext fun x => Subtype.ext <| by
        simpa only [MonoidHom.comp_apply, MonoidHom.id_apply, hf, hd] using
          DFunLike.congr_fun (hS.2.1 p j).2 x.1⟩,
    fun p i j hij => MonoidHom.ext fun x => Subtype.ext <| by
      simpa only [MonoidHom.comp_apply, hf, hd] using DFunLike.congr_fun (hS.2.2.1 p i j hij) x.1,
    fun p j k hjk => MonoidHom.ext fun x => Subtype.ext <| by
      simpa only [MonoidHom.comp_apply, hf, hd] using DFunLike.congr_fun (hS.2.2.2 p j k hjk) x.1⟩

/-- **Elementary/Steinberg Simplicial Group `E_N(Δ^∙_R)`**. -/
@[expose] noncomputable def elemDeltaGroup (R : Type u) [CommRing R] (N : ℕ) :
    SimplicialGroup (fun p => elemSubgroup (MvPolynomial (Fin p) R) N) where
  face p i := MonoidHom.codRestrict
      (((deltaGroup R N).face p i).comp (elemSubgroup (MvPolynomial (Fin (p + 1)) R) N).subtype)
      (elemSubgroup (MvPolynomial (Fin p) R) N)
      (fun x => (mapGL_elemSubgroup N (deltaFaceAlgHom R p i).toRingHom).1 ⟨x.1, x.2, rfl⟩)
  degen p j := MonoidHom.codRestrict
      (((deltaGroup R N).degen p j).comp (elemSubgroup (MvPolynomial (Fin p) R) N).subtype)
      (elemSubgroup (MvPolynomial (Fin (p + 1)) R) N)
      (fun x => (mapGL_elemSubgroup N (deltaDegenAlgHom R p j).toRingHom).1 ⟨x.1, x.2, rfl⟩)

/-- `elemDeltaGroup R N` is a simplicial group whose face maps are all surjective. -/
theorem isSimplicialGroup_elemDeltaGroup (R : Type u) [CommRing R] (N : ℕ) :
    IsSimplicialGroup (elemDeltaGroup R N) ∧
      (∀ (p : ℕ) (i : Fin (p + 2)), Function.Surjective ((elemDeltaGroup R N).face p i)) := by
  refine ⟨isSimplicialGroup_of_sub (isSimplicialGroup_deltaGroup R N) (elemDeltaGroup R N)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl), fun p i y => ?_⟩
  have hsurj_alg : Function.Surjective (deltaFaceAlgHom R p i).toRingHom :=
    Fin.lastCases (fun z => ⟨deltaDegenAlgHom R p (Fin.last p) z,
        DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).1 (Fin.last p)).2 z⟩)
      (fun j z => ⟨deltaDegenAlgHom R p j z,
        DFunLike.congr_fun ((deltaFaceAlgHom_degen_laws R p).1 j).1 z⟩) i
  have hmap_eq := (mapGL_elemSubgroup N (deltaFaceAlgHom R p i).toRingHom).2 hsurj_alg
  let yg : Matrix.GeneralLinearGroup (Fin N) (MvPolynomial (Fin p) R) := y.1
  have hy_mem : yg ∈ elemSubgroup (MvPolynomial (Fin p) R) N := y.2
  rw [← hmap_eq] at hy_mem
  rcases hy_mem with ⟨x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

/-- Normal Whitehead subgroup `W_N(A) = normalClosure(E_N(A) ∪ [GL_N(A), GL_N(A)]) ◁ GL_N(A)`. -/
@[expose] def whiteheadKernel (A : Type u) [CommRing A] (N : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin N) A) :=
  Subgroup.normalClosure
    ((elemSubgroup A N : Set (Matrix.GeneralLinearGroup (Fin N) A)) ∪
      (derivedGrp (Matrix.GeneralLinearGroup (Fin N) A) : Set _))

instance instNormalWhiteheadKernel (A : Type u) [CommRing A] (N : ℕ) :
    Subgroup.Normal (whiteheadKernel A N) := Subgroup.normalClosure_normal

/-- Characterization of normal subgroups containing `whiteheadKernel A N`, and `W_1(A) = ⊥`. -/
theorem whiteheadKernel_le_and_one_bot (A : Type u) [CommRing A] :
    (∀ {N : ℕ} {H : Subgroup (Matrix.GeneralLinearGroup (Fin N) A)} [Subgroup.Normal H],
      whiteheadKernel A N ≤ H ↔
        elemSubgroup A N ≤ H ∧ derivedGrp (Matrix.GeneralLinearGroup (Fin N) A) ≤ H) ∧
    whiteheadKernel A 1 = ⊥ := by
  refine ⟨fun {N H} [hN : Subgroup.Normal H] =>
    ⟨fun h => ⟨fun _ hx => h (Subgroup.subset_normalClosure (Or.inl hx)),
      fun _ hx => h (Subgroup.subset_normalClosure (Or.inr hx))⟩,
    fun ⟨h1, h2⟩ => @Subgroup.normalClosure_le_normal _ _ _ H hN (Set.union_subset h1 h2)⟩, ?_⟩
  rw [eq_bot_iff, whiteheadKernel]
  refine Subgroup.normalClosure_le_normal ?_
  rintro g (he | hd)
  · refine (Subgroup.closure_le (⊥ : Subgroup _)).mpr ?_ he
    rintro _ ⟨i, j, hij, _, _⟩
    exact False.elim (hij ((Fin.eq_zero i).trans (Fin.eq_zero j).symm))
  · refine (Subgroup.closure_le (⊥ : Subgroup _)).mpr ?_ hd
    rintro _ ⟨u, v, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    refine (groupComm_identities u v).1 (Units.ext <| Matrix.ext fun i j => ?_)
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, mul_comm]

private theorem mapGL_whiteheadKernel_le {A B : Type u} [CommRing A] [CommRing B]
    (N : ℕ) (f : A →+* B) :
    whiteheadKernel A N ≤ (whiteheadKernel B N).comap (mapGLMonoidHom N f) := by
  let H := (whiteheadKernel B N).comap (mapGLMonoidHom N f)
  have hnorm : Subgroup.Normal H := (instNormalWhiteheadKernel B N).comap (mapGLMonoidHom N f)
  refine @Subgroup.normalClosure_le_normal _ _ _ H hnorm (Set.union_subset
    (fun g hg => Subgroup.subset_normalClosure (Or.inl ((mapGL_elemSubgroup N f).1 ⟨g, hg, rfl⟩)))
    ((Subgroup.closure_le H).mpr ?_))
  rintro _ ⟨u, v, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, map_groupComm]
  exact Subgroup.subset_normalClosure
    (Or.inr (Subgroup.subset_closure ⟨mapGLMonoidHom N f u, mapGLMonoidHom N f v, rfl⟩))

/-- Unstable/Whitehead `K_1` quotient group `K_{1,N}(A) = GL_N(A) ⧸ W_N(A)`. -/
@[expose] def k1WhiteheadGroup (A : Type u) [CommRing A] (N : ℕ) : Type u :=
  Matrix.GeneralLinearGroup (Fin N) A ⧸ whiteheadKernel A N

instance instCommGroupK1Whitehead (A : Type u) [CommRing A] (N : ℕ) :
    CommGroup (k1WhiteheadGroup A N) :=
  { QuotientGroup.Quotient.group (whiteheadKernel A N) with
    mul_comm := fun a b => by
      obtain ⟨ga, rfl⟩ := QuotientGroup.mk'_surjective (whiteheadKernel A N) a
      obtain ⟨gb, rfl⟩ := QuotientGroup.mk'_surjective (whiteheadKernel A N) b
      change QuotientGroup.mk (ga * gb) = QuotientGroup.mk (gb * ga)
      rw [QuotientGroup.eq, (groupComm_identities ga gb).2]
      have hmem : groupComm gb ga ∈ whiteheadKernel A N :=
        Subgroup.subset_normalClosure (Or.inr (Subgroup.subset_closure ⟨gb, ga, rfl⟩))
      simpa only [inv_inv] using (instNormalWhiteheadKernel A N).conj_mem _ hmem (ga * gb)⁻¹ }
/-- Functorial pushforward `K_{1,N}(f) : K_{1,N}(A) →* K_{1,N}(B)`. -/
def mapK1Whitehead {A B : Type u} [CommRing A] [CommRing B] (N : ℕ) (f : A →+* B) :
    k1WhiteheadGroup A N →* k1WhiteheadGroup B N :=
  QuotientGroup.map _ _ (mapGLMonoidHom N f) (mapGL_whiteheadKernel_le N f)
/-- Degreewise short exact fibration of simplicial groups `1 → K_• → G_• → Q_• → 1`. -/
structure SimplicialGroupFibration (K G Q : ℕ → Type v)
    [∀ p, Group (K p)] [∀ p, Group (G p)] [∀ p, Group (Q p)] where
  /-- Fiber simplicial group `K_•`. -/
  fiber : SimplicialGroup K
  /-- Total simplicial group `G_•`. -/
  total : SimplicialGroup G
  /-- Base simplicial group `Q_•`. -/
  base : SimplicialGroup Q
  /-- Degreewise fiber-to-total inclusion homomorphisms `K_p →* G_p`. -/
  inc : ∀ p : ℕ, K p →* G p
  /-- Degreewise total-to-base projection homomorphisms `G_p →* Q_p`. -/
  proj : ∀ p : ℕ, G p →* Q p
/-- Exactness and simplicial compatibility predicate for `SimplicialGroupFibration`. -/
@[expose] def IsExactSimplicialFibration {K G Q : ℕ → Type v}
    [∀ p, Group (K p)] [∀ p, Group (G p)] [∀ p, Group (Q p)]
    (F : SimplicialGroupFibration K G Q) : Prop :=
  (IsSimplicialGroup F.fiber ∧ IsSimplicialGroup F.total ∧ IsSimplicialGroup F.base) ∧
  (∀ (p : ℕ) (i : Fin (p + 2)),
    (F.inc p).comp (F.fiber.face p i) = (F.total.face p i).comp (F.inc (p + 1)) ∧
      (F.proj p).comp (F.total.face p i) = (F.base.face p i).comp (F.proj (p + 1))) ∧
  (∀ p : ℕ, Function.Injective (F.inc p) ∧ Function.Surjective (F.proj p) ∧
    (F.proj p).ker = (F.inc p).range)

/-- **Simplicial Whitehead Fibration `1 → W_N(Δ^∙_R) → GL_N(Δ^∙_R) → K_{1,N}(Δ^∙_R) → 1`**. -/
noncomputable def whiteheadSimplicialFibration (R : Type u) [CommRing R] (N : ℕ) :
    SimplicialGroupFibration
      (fun p => whiteheadKernel (MvPolynomial (Fin p) R) N)
      (fun p => Matrix.GeneralLinearGroup (Fin N) (MvPolynomial (Fin p) R))
      (fun p => k1WhiteheadGroup (MvPolynomial (Fin p) R) N) where
  fiber :=
    { face := fun p i => MonoidHom.codRestrict
          (((deltaGroup R N).face p i).comp
            (whiteheadKernel (MvPolynomial (Fin (p + 1)) R) N).subtype)
          (whiteheadKernel (MvPolynomial (Fin p) R) N)
          (fun x => mapGL_whiteheadKernel_le N (deltaFaceAlgHom R p i).toRingHom x.2)
      degen := fun p j => MonoidHom.codRestrict
          (((deltaGroup R N).degen p j).comp (whiteheadKernel (MvPolynomial (Fin p) R) N).subtype)
          (whiteheadKernel (MvPolynomial (Fin (p + 1)) R) N)
          (fun x => mapGL_whiteheadKernel_le N (deltaDegenAlgHom R p j).toRingHom x.2) }
  total := deltaGroup R N
  base :=
    { face := fun p i => mapK1Whitehead N (deltaFaceAlgHom R p i).toRingHom
      degen := fun p j => mapK1Whitehead N (deltaDegenAlgHom R p j).toRingHom }
  inc p := (whiteheadKernel (MvPolynomial (Fin p) R) N).subtype
  proj p := QuotientGroup.mk' (whiteheadKernel (MvPolynomial (Fin p) R) N)

/-- `whiteheadSimplicialFibration R N` is a degreewise short exact simplicial fibration. -/
theorem isExact_whiteheadSimplicialFibration (R : Type u) [CommRing R] (N : ℕ) :
    IsExactSimplicialFibration (whiteheadSimplicialFibration R N) ∧
      ∀ p : ℕ, whiteheadKernel (MvPolynomial (Fin p) R) 1 = ⊥ := by
  have hGL := isSimplicialGroup_deltaGroup R N
  refine ⟨⟨⟨isSimplicialGroup_of_sub hGL (whiteheadSimplicialFibration R N).fiber
      (fun _ _ _ => rfl) (fun _ _ _ => rfl), hGL, ?_⟩,
    fun _ _ => ⟨MonoidHom.ext fun _ => rfl, MonoidHom.ext fun _ => rfl⟩,
    fun p => ⟨Subtype.val_injective, QuotientGroup.mk'_surjective _, ?_⟩⟩,
    fun p => (whiteheadKernel_le_and_one_bot (MvPolynomial (Fin p) R)).2⟩
  · refine ⟨fun p i j hij => MonoidHom.ext fun x => ?_,
      fun p j => ⟨MonoidHom.ext fun x => ?_, MonoidHom.ext fun x => ?_⟩,
      fun p i j hij => MonoidHom.ext fun x => ?_, fun p j k hjk => MonoidHom.ext fun x => ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact congrArg (QuotientGroup.mk' _) (DFunLike.congr_fun (hGL.1 p i j hij) g)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact congrArg (QuotientGroup.mk' _) (DFunLike.congr_fun (hGL.2.1 p j).1 g)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact congrArg (QuotientGroup.mk' _) (DFunLike.congr_fun (hGL.2.1 p j).2 g)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact congrArg (QuotientGroup.mk' _) (DFunLike.congr_fun (hGL.2.2.1 p i j hij) g)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
      exact congrArg (QuotientGroup.mk' _) (DFunLike.congr_fun (hGL.2.2.2 p j k hjk) g)
  · change (QuotientGroup.mk' (whiteheadKernel (MvPolynomial (Fin p) R) N)).ker =
      (whiteheadKernel (MvPolynomial (Fin p) R) N).subtype.range
    rw [QuotientGroup.ker_mk', Subgroup.range_subtype]

/-! ### 4. Polynomial Path Space `P GL_N(Δ^∙_R)` Contractibility via Affine Cone Homotopies -/

/-- Explicit affine cone scaling `g(T) ↦ g(s · T)` on `GL_N((Δ^p_R)[T])` for `s ∈ Δ^p_R`. -/
@[expose] noncomputable def affineConeScaleGL (R : Type u) [CommRing R] (N p : ℕ)
    (s : MvPolynomial (Fin p) R) :
    Matrix.GeneralLinearGroup (Fin N) (Polynomial (MvPolynomial (Fin p) R)) →*
      Matrix.GeneralLinearGroup (Fin N) (Polynomial (MvPolynomial (Fin p) R)) :=
  mapGLMonoidHom N (Polynomial.eval₂RingHom Polynomial.C (Polynomial.C s * Polynomial.X))

/-- **Polynomial Path Cone Contraction Theorem**: `affineConeScaleGL` contracts `g(0) = 1` at
`s = 0` to `1` and equals `g` at `s = 1`. -/
theorem affineConeScaleGL_contracts_paths (R : Type u) [CommRing R] (N p : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin N) (Polynomial (MvPolynomial (Fin p) R)))
    (hg0 : mapGLMonoidHom N (Polynomial.evalRingHom 0) g = 1) :
    affineConeScaleGL R N p 0 g = 1 ∧ affineConeScaleGL R N p 1 g = g := by
  have hring0 : Polynomial.eval₂RingHom Polynomial.C
      (Polynomial.C (0 : MvPolynomial (Fin p) R) * Polynomial.X) =
      Polynomial.C.comp (Polynomial.evalRingHom 0) := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun a => ?_) ?_
    · change Polynomial.eval₂ Polynomial.C (Polynomial.C 0 * Polynomial.X) (Polynomial.C a) =
        Polynomial.C ((Polynomial.C a).eval 0)
      rw [Polynomial.eval₂_C, Polynomial.eval_C]
    · change Polynomial.eval₂ Polynomial.C (Polynomial.C 0 * Polynomial.X) Polynomial.X =
        Polynomial.C (Polynomial.X.eval 0)
      rw [Polynomial.eval₂_X, map_zero, zero_mul, Polynomial.eval_X, map_zero]
  have hring1 : Polynomial.eval₂RingHom Polynomial.C
      (Polynomial.C (1 : MvPolynomial (Fin p) R) * Polynomial.X) =
      RingHom.id (Polynomial (MvPolynomial (Fin p) R)) := by
    refine Polynomial.ringHom_ext' (RingHom.ext fun _ => Polynomial.eval₂_C _ _) ?_
    change Polynomial.eval₂ Polynomial.C (Polynomial.C 1 * Polynomial.X) Polynomial.X = Polynomial.X
    rw [Polynomial.eval₂_X, map_one, one_mul]
  refine ⟨?_, ?_⟩
  · dsimp only [affineConeScaleGL]
    rw [hring0, mapGLMonoidHom_comp, MonoidHom.comp_apply, hg0, map_one]
  · dsimp only [affineConeScaleGL]
    rw [hring1, mapGLMonoidHom_id]
    rfl

/-- Iterated tail-face evaluation `vertexZeroHom S p : G_p →* G_0` at vertex `0`. -/
@[expose] def vertexZeroHom {G : ℕ → Type v} [∀ p, Group (G p)]
    (S : SimplicialGroup G) : ∀ p : ℕ, G p →* G 0
  | 0 => MonoidHom.id (G 0)
  | m + 1 => (vertexZeroHom S m).comp (S.face m (Fin.last (m + 1)))

private theorem vertexZeroHom_comp_succ_face {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) :
    ∀ (p : ℕ) (i : Fin (p + 2)),
      (vertexZeroHom S (p + 1)).comp (S.face (p + 1) i.succ) = vertexZeroHom S (p + 2)
  | 0, i => by
    fin_cases i
    · change (MonoidHom.id (G 0)).comp ((S.face 0 1).comp (S.face 1 1)) =
        (MonoidHom.id (G 0)).comp ((S.face 0 1).comp (S.face 1 2))
      rw [MonoidHom.id_comp, MonoidHom.id_comp]
      exact (hS.1 0 1 1 le_rfl).symm
    · rfl
  | m + 1, i => Fin.lastCases rfl (fun j => by
      change (vertexZeroHom S (m + 1)).comp
          ((S.face (m + 1) (Fin.last (m + 2))).comp (S.face (m + 2) j.castSucc.succ)) =
        (vertexZeroHom S (m + 1)).comp
          ((S.face (m + 1) (Fin.last (m + 2))).comp (S.face (m + 2) (Fin.last (m + 3))))
      have hc := hS.1 (m + 1) j.succ (Fin.last (m + 2)) (Fin.le_last _)
      have hlast : (Fin.last (m + 2)).succ = Fin.last (m + 3) := rfl
      have hcast : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      rw [hlast, hcast] at hc
      rw [← hc, ← MonoidHom.comp_assoc, vertexZeroHom_comp_succ_face hS m j]
      exact MonoidHom.comp_assoc _ _ _) i

private theorem vertexZeroHom_comp_degen_zero {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) :
    ∀ p : ℕ, (vertexZeroHom S (p + 1)).comp (S.degen p 0) = vertexZeroHom S p
  | 0 => (MonoidHom.id_comp _).trans (hS.2.1 0 0).2
  | m + 1 => by
    change ((vertexZeroHom S (m + 1)).comp (S.face (m + 1) (Fin.last (m + 2)))).comp
      (S.degen (m + 1) 0) = vertexZeroHom S (m + 1)
    have hlast : Fin.last (m + 2) = (Fin.last m).succ.succ := rfl
    have hc := hS.2.2.2 m 0 (Fin.last m) (Fin.zero_le _)
    simp only [Fin.castSucc_zero] at hc
    rw [MonoidHom.comp_assoc, hlast, hc, ← MonoidHom.comp_assoc, vertexZeroHom_comp_degen_zero hS m]
    rfl

private theorem vertexZeroHom_comp_succ_degen {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) (p : ℕ) (j : Fin (p + 1)) :
    (vertexZeroHom S (p + 2)).comp (S.degen (p + 1) j.succ) = vertexZeroHom S (p + 1) := by
  have hs := (hS.2.1 (p + 1) j.succ).1
  have hcast : j.succ.castSucc = (⟨j.1, by omega⟩ : Fin (p + 2)).succ := Fin.ext rfl
  rw [hcast] at hs
  rw [← vertexZeroHom_comp_succ_face hS p ⟨j.1, by omega⟩, MonoidHom.comp_assoc, hs,
    MonoidHom.comp_id]

/-- **Based Simplicial Path Group `P_0(S)`** (`(P_0 G)_p = ker(vertex_0 : G_{p+1} → G_0)`). -/
def basedPathSimplicialGroup {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) :
    SimplicialGroup (fun p => (vertexZeroHom S (p + 1)).ker) where
  face p i := MonoidHom.codRestrict
      ((S.face (p + 1) i.succ).comp (vertexZeroHom S (p + 2)).ker.subtype)
      (vertexZeroHom S (p + 1)).ker
      (fun x => MonoidHom.mem_ker.mpr
        ((DFunLike.congr_fun (vertexZeroHom_comp_succ_face hS p i) x.1).trans
          (MonoidHom.mem_ker.mp x.2)))
  degen p j := MonoidHom.codRestrict
      ((S.degen (p + 1) j.succ).comp (vertexZeroHom S (p + 1)).ker.subtype)
      (vertexZeroHom S (p + 2)).ker
      (fun x => MonoidHom.mem_ker.mpr
        ((DFunLike.congr_fun (vertexZeroHom_comp_succ_degen hS p j) x.1).trans
          (MonoidHom.mem_ker.mp x.2)))

/-- `basedPathSimplicialGroup hS` satisfies `IsSimplicialGroup` for every simplicial group `S`. -/
theorem isSimplicialGroup_basedPath {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) :
    IsSimplicialGroup (basedPathSimplicialGroup hS) :=
  ⟨fun p i j hij => MonoidHom.ext fun x => Subtype.ext <| by
      change S.face (p + 1) i.succ (S.face (p + 2) j.succ.succ x.1) =
        S.face (p + 1) j.succ (S.face (p + 2) i.castSucc.succ x.1)
      have hc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [hc]
      exact DFunLike.congr_fun (hS.1 (p + 1) i.succ j.succ (Nat.succ_le_succ hij)) x.1,
    fun p j => ⟨MonoidHom.ext fun x => Subtype.ext <| by
        change S.face (p + 1) j.castSucc.succ (S.degen (p + 1) j.succ x.1) = x.1
        have hc : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
        rw [hc]
        exact DFunLike.congr_fun (hS.2.1 (p + 1) j.succ).1 x.1,
      MonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun (hS.2.1 (p + 1) j.succ).2 x.1)⟩,
    fun p i j hij => MonoidHom.ext fun x => Subtype.ext <| by
      change S.face (p + 2) i.castSucc.succ (S.degen (p + 2) j.succ.succ x.1) =
        S.degen (p + 1) j.succ (S.face (p + 1) i.succ x.1)
      have hc : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [hc]
      exact DFunLike.congr_fun (hS.2.2.1 (p + 1) i.succ j.succ (Nat.succ_le_succ hij)) x.1,
    fun p j k hjk => MonoidHom.ext fun x => Subtype.ext <| by
      change S.face (p + 2) k.succ.succ.succ (S.degen (p + 2) j.castSucc.succ x.1) =
        S.degen (p + 1) j.succ (S.face (p + 1) k.succ.succ x.1)
      have hc : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
      rw [hc]
      exact DFunLike.congr_fun (hS.2.2.2 (p + 1) j.succ k.succ (Nat.succ_le_succ hjk)) x.1⟩

/-- **Simplicial Path Space Contractibility (Wagoner 1973 / Weibel Prop. IV.11.4)**:
Every Moore homotopy group `mooreHomotopy (basedPathSimplicialGroup hS) p` vanishes identically. -/
theorem mooreHomotopy_basedPath_eq_one {G : ℕ → Type v} [∀ p, Group (G p)]
    {S : SimplicialGroup G} (hS : IsSimplicialGroup S) (p : ℕ)
    (z : mooreHomotopy (basedPathSimplicialGroup hS) p) : z = 1 := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective
    (mooreBoundaries (basedPathSimplicialGroup hS) p) z
  change QuotientGroup.mk (s := mooreBoundaries (basedPathSimplicialGroup hS) p) c = 1
  rw [QuotientGroup.eq_one_iff]
  have hw_ker : S.degen (p + 1) 0 c.1.1 ∈ (vertexZeroHom S (p + 2)).ker :=
    (DFunLike.congr_fun (vertexZeroHom_comp_degen_zero hS (p + 1)) c.1.1).trans c.1.2
  refine Subgroup.subset_normalClosure ⟨⟨S.degen (p + 1) 0 c.1.1, hw_ker⟩, ?_,
    Subtype.ext (DFunLike.congr_fun (hS.2.1 (p + 1) 0).2 c.1.1)⟩
  rw [SetLike.mem_coe, mem_mooreNormals_succ_iff]
  intro j
  ext : 1
  change S.face (p + 1) j.succ.succ (S.degen (p + 1) 0 c.1.1) = 1
  have hcomm := DFunLike.congr_fun (hS.2.2.2 p 0 j (Fin.zero_le j)) c.1.1
  simp only [MonoidHom.comp_apply, Fin.castSucc_zero] at hcomm
  rw [hcomm]
  cases p with
  | zero =>
    rw [Fin.eq_zero j]
    have hz0 : S.face 0 (Fin.last 1) c.1.1 = 1 := c.1.2
    have hlast : (0 : Fin 1).succ = Fin.last 1 := rfl
    rw [hlast, hz0, map_one]
  | succ m =>
    have hcf : S.face (m + 1) j.succ c.1.1 = 1 :=
      congrArg Subtype.val ((Subgroup.mem_iInf.mp c.2) j)
    rw [hcf, map_one]

/-! ### 5. Bass--Heller--Swan Nil Invariance `NK_n(R) = 0` and Dual-Number Sharpness -/

/-- Graded additive invariant functor `F_*(A)` on commutative rings (zero `Prop` fields),
abstracting graded ring invariants such as `K_0`/`K_1` determinant-rank functors or algebraic
`K`-groups without committing to a specific spectrum model. -/
structure GradedRingInvariant (K : ∀ (A : Type u) [CommRing A], ℕ → Type v)
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)] where
  /-- Induced additive homomorphism `F_n(f) : F_n(A) →+ F_n(B)` along `f : A →+* B`. -/
  mapRing : ∀ {A B : Type u} [CommRing A] [CommRing B] (n : ℕ), (A →+* B) → (K A n →+ K B n)
/-- Covariant functoriality predicate (`id` and `comp`) for `GradedRingInvariant`. -/
@[expose] def IsFunctorialRingInvariant {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    (Φ : GradedRingInvariant K) : Prop :=
  (∀ (A : Type u) [CommRing A] (n : ℕ), Φ.mapRing n (RingHom.id A) = AddMonoidHom.id (K A n)) ∧
  (∀ {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (n : ℕ) (g : B →+* C) (f : A →+* B),
    Φ.mapRing n (g.comp f) = (Φ.mapRing n g).comp (Φ.mapRing n f))
/-- **Bass Nil-Subgroup `NF_n(R) = ker(ev_0 : F_n(R[t]) →+ F_n(R))`** (specializing to `NK_n(R)`
for algebraic `K`-theory functors). -/
@[expose] noncomputable def nkSubgroup {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    (Φ : GradedRingInvariant K) (R : Type u) [CommRing R] (n : ℕ) :
    AddSubgroup (K (Polynomial R) n) := (Φ.mapRing n (Polynomial.evalRingHom 0)).ker

/-- **Bass--Heller--Swan Direct-Sum Splitting `F_n(R[t]) ≃+ F_n(R) × NF_n(R)`** for any
functorial `GradedRingInvariant`. -/
@[expose] noncomputable def bhsDirectSumEquiv {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    {Φ : GradedRingInvariant K} (hΦ : IsFunctorialRingInvariant Φ)
    (R : Type u) [CommRing R] (n : ℕ) :
    K (Polynomial R) n ≃+ K R n × nkSubgroup Φ R n :=
  let ev := Φ.mapRing n (Polynomial.evalRingHom (0 : R))
  let inc := Φ.mapRing n (Polynomial.C : R →+* Polynomial R)
  have hretract : ev.comp inc = AddMonoidHom.id (K R n) := by
    rw [← hΦ.2 n (Polynomial.evalRingHom 0) Polynomial.C,
      show (Polynomial.evalRingHom (0 : R)).comp Polynomial.C = RingHom.id R from
        RingHom.ext fun _ => Polynomial.eval_C, hΦ.1 R n]
  { toFun := fun x => (ev x, ⟨x - inc (ev x), by
        have hx : ev (inc (ev x)) = ev x := DFunLike.congr_fun hretract (ev x)
        change ev (x - inc (ev x)) = 0
        rw [map_sub, hx, sub_self]⟩)
    invFun := fun p => inc p.1 + p.2.1
    left_inv := fun x => add_sub_cancel (inc (ev x)) x
    right_inv := fun ⟨a, ⟨y, hy⟩⟩ => by
      have hy0 : ev y = 0 := hy
      have ha : ev (inc a) = a := DFunLike.congr_fun hretract a
      have hev : ev (inc a + y) = a := by rw [map_add, ha, hy0, add_zero]
      exact Prod.ext hev (Subtype.ext (by
        change (inc a + y) - inc (ev (inc a + y)) = y
        rw [hev]
        exact add_sub_cancel_left (inc a) y))
    map_add' := fun x y => Prod.ext (map_add ev x y) (Subtype.ext <| by
      change (x + y) - inc (ev (x + y)) = (x - inc (ev x)) + (y - inc (ev y))
      rw [map_add, map_add]
      abel) }

/-- Quillen--Weibel `K_*`-regularity predicate: `NK_n(Δ^p_R) = ⊥` across all `p, n ∈ ℕ`. -/
@[expose] def IsKRegular {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    (Φ : GradedRingInvariant K) (R : Type u) [CommRing R] : Prop :=
  ∀ (p n : ℕ), nkSubgroup Φ (MvPolynomial (Fin p) R) n = ⊥
private theorem mapRing_bijective_of_inv {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    {Φ : GradedRingInvariant K} (hΦ : IsFunctorialRingInvariant Φ) {A B : Type u}
    [CommRing A] [CommRing B] (n : ℕ) (f : A →+* B) (g : B →+* A)
    (hgf : g.comp f = RingHom.id A) (hfg : f.comp g = RingHom.id B) :
    Function.Bijective (Φ.mapRing n f) := by
  have hl : (Φ.mapRing n g).comp (Φ.mapRing n f) = AddMonoidHom.id _ := by rw [← hΦ.2, hgf, hΦ.1]
  have hr : (Φ.mapRing n f).comp (Φ.mapRing n g) = AddMonoidHom.id _ := by rw [← hΦ.2, hfg, hΦ.1]
  exact ⟨Function.HasLeftInverse.injective ⟨_, fun x => DFunLike.congr_fun hl x⟩,
    Function.HasRightInverse.surjective ⟨_, fun y => DFunLike.congr_fun hr y⟩⟩

/-- **Fundamental Homotopy Invariance Criterion (Weibel Def. IV.11.6)**. -/
theorem kRegular_iff_delta_bijective {K : ∀ (A : Type u) [CommRing A], ℕ → Type v}
    [∀ (A : Type u) [CommRing A] (n : ℕ), AddCommGroup (K A n)]
    {Φ : GradedRingInvariant K} (hΦ : IsFunctorialRingInvariant Φ) (R : Type u) [CommRing R] :
    IsKRegular Φ R ↔
      ∀ (p n : ℕ), Function.Bijective (Φ.mapRing n (algebraMap R (MvPolynomial (Fin p) R))) := by
  have hevC : ∀ (A : Type u) [CommRing A] (n : ℕ),
      (Φ.mapRing n (Polynomial.evalRingHom (0 : A))).comp (Φ.mapRing n Polynomial.C) =
        AddMonoidHom.id (K A n) := fun A _ n => by
    rw [← hΦ.2, show (Polynomial.evalRingHom (0 : A)).comp Polynomial.C = RingHom.id A from
      RingHom.ext fun _ => Polynomial.eval_C, hΦ.1]
  refine ⟨fun hReg p n => ?_, fun hbij p n => eq_bot_iff.mpr fun x hx => ?_⟩
  · induction p with
    | zero =>
      refine mapRing_bijective_of_inv hΦ n (algebraMap R (MvPolynomial (Fin 0) R))
        (deltaVertexAlgHom R 0 0).toRingHom
        (RingHom.ext fun r => (deltaVertexAlgHom R 0 0).commutes r)
        (MvPolynomial.ringHom_ext' (RingHom.ext fun r => ?_) fun m => Fin.elim0 m)
      change algebraMap R (MvPolynomial (Fin 0) R)
        (deltaVertexAlgHom R 0 0 (algebraMap R _ r)) = _
      rw [(deltaVertexAlgHom R 0 0).commutes r]
      rfl
    | succ p ih =>
      have hC_bij : Function.Bijective (Φ.mapRing n
          (Polynomial.C : MvPolynomial (Fin p) R →+* Polynomial (MvPolynomial (Fin p) R))) := by
        have hret := hevC (MvPolynomial (Fin p) R) n
        refine ⟨Function.HasLeftInverse.injective ⟨_, fun a => DFunLike.congr_fun hret a⟩,
          fun x => ?_⟩
        let sp := bhsDirectSumEquiv hΦ (MvPolynomial (Fin p) R) n x
        let y : K (Polynomial (MvPolynomial (Fin p) R)) n := sp.2.1
        have hm : y ∈ nkSubgroup Φ (MvPolynomial (Fin p) R) n := sp.2.2
        rw [hReg p n, AddSubgroup.mem_bot] at hm
        have hlinv := (bhsDirectSumEquiv hΦ (MvPolynomial (Fin p) R) n).left_inv x
        change Φ.mapRing n Polynomial.C sp.1 + y = x at hlinv
        rw [hm, add_zero] at hlinv
        exact ⟨sp.1, hlinv⟩
      let eqv := deltaSuccPolyEquiv R p
      have heqv_bij := mapRing_bijective_of_inv hΦ n eqv.symm.toRingHom eqv.toRingHom
        (RingHom.ext eqv.apply_symm_apply) (RingHom.ext eqv.symm_apply_apply)
      have halg : algebraMap R (MvPolynomial (Fin (p + 1)) R) =
          eqv.symm.toRingHom.comp (Polynomial.C.comp (algebraMap R (MvPolynomial (Fin p) R))) :=
        RingHom.ext fun r => (eqv.symm.commutes r).symm
      rw [halg, hΦ.2, hΦ.2]
      exact heqv_bij.comp (hC_bij.comp ih)
  · let eqv := deltaSuccPolyEquiv R p
    have halg : algebraMap R (MvPolynomial (Fin (p + 1)) R) =
        (eqv.symm.toRingHom.comp Polynomial.C).comp (algebraMap R (MvPolynomial (Fin p) R)) :=
      RingHom.ext fun r => (eqv.symm.commutes r).symm
    have hcomp_surj : Function.Surjective ((Φ.mapRing n (eqv.symm.toRingHom.comp Polynomial.C)) ∘
        (Φ.mapRing n (algebraMap R (MvPolynomial (Fin p) R)))) := by
      change Function.Surjective ((Φ.mapRing n (eqv.symm.toRingHom.comp Polynomial.C)).comp _)
      rw [← hΦ.2, ← halg]
      exact (hbij (p + 1) n).2
    have heqv_bij := mapRing_bijective_of_inv hΦ n eqv.symm.toRingHom eqv.toRingHom
      (RingHom.ext eqv.apply_symm_apply) (RingHom.ext eqv.symm_apply_apply)
    obtain ⟨a, ha⟩ := Function.Surjective.of_comp hcomp_surj (Φ.mapRing n eqv.symm.toRingHom x)
    have ha' : Φ.mapRing n eqv.symm.toRingHom (Φ.mapRing n Polynomial.C a) =
        Φ.mapRing n eqv.symm.toRingHom x := by
      rw [← AddMonoidHom.comp_apply, ← hΦ.2]
      exact ha
    have hx_eq : Φ.mapRing n Polynomial.C a = x := heqv_bij.1 ha'
    have hx0 : Φ.mapRing n (Polynomial.evalRingHom 0) (Φ.mapRing n Polynomial.C a) = 0 := by
      rw [hx_eq]
      exact hx
    have ha0 : a = 0 := (DFunLike.congr_fun (hevC (MvPolynomial (Fin p) R) n) a).symm.trans hx0
    rw [← hx_eq, ha0, map_zero]
    exact AddSubgroup.zero_mem ⊥

/-- Concrete `K_0`/`K_1`-level determinant-unit + rank invariant carrier `Additive Aˣ × ℤ`. -/
@[expose] def unitRankInvariantGroup (A : Type u) [CommRing A] (_ : ℕ) : Type u :=
  Additive Aˣ × ℤ
instance instAddCommGroupUnitRankInvariant (A : Type u) [CommRing A] (n : ℕ) :
    AddCommGroup (unitRankInvariantGroup A n) := inferInstanceAs (AddCommGroup (Additive Aˣ × ℤ))
/-- Concrete `K_0`/`K_1`-level determinant-unit + rank graded ring invariant
`unitRankRingInvariant` (`(u, k) ↦ (f(u), k)`). -/
@[expose] def unitRankRingInvariant : GradedRingInvariant unitRankInvariantGroup where
  mapRing _ f :=
    { toFun := fun p => (Additive.ofMul (Units.map f.toMonoidHom (Additive.toMul p.1)), p.2)
      map_zero' := Prod.ext (congrArg Additive.ofMul (map_one _)) rfl
      map_add' := fun _ _ => Prod.ext (congrArg Additive.ofMul (map_mul _ _ _)) rfl }

/-- Every polynomial unit `u ∈ R[t]ˣ` over an integral domain `R` is constant (`u = C(u(0))`). -/
theorem domain_poly_unit_eq_const (R : Type u) [CommRing R] [IsDomain R]
    (u : (Polynomial R)ˣ) : (u : Polynomial R) = Polynomial.C ((u : Polynomial R).eval 0) := by
  have hdeg := Polynomial.natDegree_mul (Units.ne_zero u) (Units.ne_zero u⁻¹)
  rw [Units.mul_inv, Polynomial.natDegree_one] at hdeg
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (by omega : (u : Polynomial R).natDegree = 0)
  have hev : (u : Polynomial R).eval 0 = (u : Polynomial R).coeff 0 := by
    conv_lhs => rw [hc]
    exact Polynomial.eval_C
  exact hev.symm ▸ hc

/-- **Bass--Heller--Swan Homotopy Invariance for Domains**. -/
theorem domain_isKRegular_unitRank (R : Type u) [CommRing R] [IsDomain R] :
    IsFunctorialRingInvariant (unitRankRingInvariant.{u}) ∧ IsKRegular unitRankRingInvariant R := by
  refine ⟨⟨fun _ _ _ => AddMonoidHom.ext fun _ =>
      Prod.ext (congrArg Additive.ofMul (Units.ext rfl)) rfl,
    fun _ _ _ => AddMonoidHom.ext fun _ =>
      Prod.ext (congrArg Additive.ofMul (Units.ext rfl)) rfl⟩, fun p n => eq_bot_iff.mpr ?_⟩
  intro x hx
  have hev : unitRankRingInvariant.mapRing n (Polynomial.evalRingHom 0) x = 0 := hx
  let u : (Polynomial (MvPolynomial (Fin p) R))ˣ := Additive.toMul x.1
  have hu1 : u = 1 := Units.ext <| by
    have hv := congrArg Units.val (congrArg Additive.toMul (congrArg Prod.fst hev))
    change (u : Polynomial (MvPolynomial (Fin p) R)).eval 0 = 1 at hv
    rw [domain_poly_unit_eq_const (MvPolynomial (Fin p) R) u, hv, map_one]
    rfl
  have hk0 : x.2 = 0 := congrArg Prod.snd hev
  have hx0 : x = 0 := Prod.ext (congrArg Additive.ofMul hu1) hk0
  exact hx0 ▸ AddSubgroup.zero_mem ⊥

private theorem dualNil_mul_add {R : Type u} [CommRing R] (q₁ q₂ : Polynomial R) :
    (1 + Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q₁ *
        Polynomial.C DualNumber.eps) *
      (1 + Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q₂ *
        Polynomial.C DualNumber.eps) =
      1 + Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) (q₁ + q₂) *
        Polynomial.C DualNumber.eps := by
  rw [Polynomial.map_add]
  set P₁ := Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q₁
  set P₂ := Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q₂
  have heps : Polynomial.C (DualNumber.eps : DualNumber R) * Polynomial.C DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hring : (1 + P₁ * Polynomial.C DualNumber.eps) * (1 + P₂ * Polynomial.C DualNumber.eps) =
      1 + (P₁ + P₂) * Polynomial.C DualNumber.eps +
        P₁ * P₂ * (Polynomial.C DualNumber.eps * Polynomial.C DualNumber.eps) := by ring
  rw [hring, heps, mul_zero, add_zero]
  ring

/-- Unipotent polynomial unit `1 + X · q(X) · ε ∈ (DualNumber R)[X]ˣ` witnessing non-zero `NK_1`. -/
noncomputable def dualNilUnit (R : Type u) [CommRing R] (q : Polynomial R) :
    (Polynomial (DualNumber R))ˣ where
  val := 1 + Polynomial.X * Polynomial.map (algebraMap R _) q * Polynomial.C DualNumber.eps
  inv := 1 + Polynomial.X * Polynomial.map (algebraMap R _) (-q) * Polynomial.C DualNumber.eps
  val_inv := by
    rw [dualNil_mul_add, add_neg_cancel, Polynomial.map_zero, mul_zero, zero_mul, add_zero]
  inv_val := by
    rw [dualNil_mul_add, neg_add_cancel, Polynomial.map_zero, mul_zero, zero_mul, add_zero]

/-- **Sharpness Isomorphism on Dual Numbers (`NK_1(R[ε]/(ε^2)) ≃+ R[t] ≅ t R[t]`)**. -/
noncomputable def dualNilIso (R : Type u) [CommRing R] [IsDomain R] :
    Polynomial R ≃+ nkSubgroup unitRankRingInvariant (DualNumber R) 1 := by
  let fstHom : DualNumber R →+* R := (TrivSqZeroExt.fstHom R R R).toRingHom
  let liftPair : Polynomial R → unitRankInvariantGroup (Polynomial (DualNumber R)) 1 :=
    fun q => (Additive.ofMul (α := (Polynomial (DualNumber R))ˣ) (dualNilUnit R q), 0)
  have hmem : ∀ q, liftPair q ∈ nkSubgroup unitRankRingInvariant (DualNumber R) 1 := fun q => by
    refine Prod.ext (congrArg Additive.ofMul (Units.ext ?_)) rfl
    change (1 + Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q *
      Polynomial.C DualNumber.eps).eval 0 = 1
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      zero_mul, add_zero]
  have hcoeff_succ : ∀ (q : Polynomial R) (n : ℕ),
      ((dualNilUnit R q : Polynomial (DualNumber R)).coeff (n + 1)) =
        TrivSqZeroExt.inr (q.coeff n) := fun q n => by
    dsimp only [dualNilUnit]
    have h1c : (1 : Polynomial (DualNumber R)).coeff (n + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_one.trans_lt (by omega))
    rw [Polynomial.coeff_add, h1c, zero_add, mul_assoc, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_map]
    refine TrivSqZeroExt.ext (by simp) ?_
    change q.coeff n * 1 + 0 * 0 = q.coeff n
    ring
  let fwdHom : Polynomial R →+ nkSubgroup unitRankRingInvariant (DualNumber R) 1 :=
    { toFun := fun q => ⟨liftPair q, hmem q⟩
      map_zero' := Subtype.ext <| Prod.ext (congrArg Additive.ofMul <| Units.ext <| by
        dsimp only [dualNilUnit]
        rw [Polynomial.map_zero, mul_zero, zero_mul, add_zero]
        rfl) rfl
      map_add' := fun q₁ q₂ => Subtype.ext <| Prod.ext
        (congrArg Additive.ofMul <| Units.ext (dualNil_mul_add q₁ q₂).symm) (add_zero 0).symm }
  refine AddEquiv.ofBijective fwdHom ⟨fun q₁ q₂ hq =>
    AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_), ?_⟩
  · have hu : dualNilUnit R q₁ = dualNilUnit R q₂ :=
      congrArg Additive.toMul (congrArg Prod.fst (congrArg Subtype.val hq))
    have hc := congrArg (fun p : Polynomial (DualNumber R) => (p.coeff (n + 1)).snd)
      (congrArg Units.val hu)
    rw [hcoeff_succ q₁ n, hcoeff_succ q₂ n, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr] at hc
    exact hc
  · rintro ⟨⟨u_add, k⟩, hnk⟩
    have hev : unitRankRingInvariant.mapRing 1 (Polynomial.evalRingHom 0) (u_add, k) = 0 := hnk
    have hk0 : k = 0 := congrArg Prod.snd hev
    subst hk0
    let u : (Polynomial (DualNumber R))ˣ := Additive.toMul u_add
    have hu_ev0 : (u : Polynomial (DualNumber R)).eval 0 = 1 :=
      congrArg Units.val (congrArg Additive.toMul (congrArg Prod.fst hev))
    let u0 : (Polynomial R)ˣ := Units.map (Polynomial.mapRingHom fstHom).toMonoidHom u
    have hu0_const : (u0 : Polynomial R) = 1 := by
      have hev0 : (u0 : Polynomial R).eval 0 = 1 := by
        change (Polynomial.map fstHom (u : Polynomial (DualNumber R))).eval 0 = 1
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
          Polynomial.coeff_zero_eq_eval_zero, hu_ev0, map_one]
      rw [domain_poly_unit_eq_const R u0, hev0, map_one]
    let q : Polynomial R :=
      ∑ n ∈ Finset.range ((u : Polynomial (DualNumber R)).natDegree + 1),
        Polynomial.monomial n (((u : Polynomial (DualNumber R)).coeff (n + 1)).snd)
    have hq_unit : dualNilUnit R q = u := Units.ext <| AddMonoidAlgebra.ext <|
      Finsupp.ext fun m => by
        cases m with
        | zero =>
          change (1 + Polynomial.X * Polynomial.map (algebraMap R (DualNumber R)) q *
            Polynomial.C DualNumber.eps).coeff 0 = (u : Polynomial (DualNumber R)).coeff 0
          rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, hu_ev0]
          simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_X, zero_mul, add_zero]
        | succ n =>
          rw [hcoeff_succ q n]
          have hq_coeff : q.coeff n = ((u : Polynomial (DualNumber R)).coeff (n + 1)).snd := by
            let coeffHom : Polynomial R →+ R :=
              { toFun := fun p => p.coeff n, map_zero' := Polynomial.coeff_zero n,
                map_add' := fun a b => Polynomial.coeff_add a b n }
            have hmc : ∀ b : ℕ, coeffHom (Polynomial.monomial b
                (((u : Polynomial (DualNumber R)).coeff (b + 1)).snd)) =
                if b = n then ((u : Polynomial (DualNumber R)).coeff (b + 1)).snd else 0 :=
              fun b => by
                change (Polynomial.monomial b _).coeff n = _
                rw [Polynomial.coeff_monomial, Finsupp.single_apply]
            change coeffHom (∑ b ∈ Finset.range ((u : Polynomial (DualNumber R)).natDegree + 1),
                Polynomial.monomial b (((u : Polynomial (DualNumber R)).coeff (b + 1)).snd)) = _
            rw [map_sum, Finset.sum_congr rfl fun b _ => hmc b]
            by_cases hlt : n < (u : Polynomial (DualNumber R)).natDegree + 1
            · rw [Finset.sum_eq_single n (fun b _ hbn => ite_eq_right hbn)
                (fun hn => False.elim (hn (Finset.mem_range.mpr hlt))), ite_eq_left rfl]
            · have hb_ne : ∀ b ∈ Finset.range ((u : Polynomial (DualNumber R)).natDegree + 1),
                  b ≠ n := fun b hb => by
                have hbr := Finset.mem_range.mp hb
                omega
              rw [Finset.sum_eq_zero fun b hb => ite_eq_right (hb_ne b hb),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : u.1.natDegree < n + 1)]
              rfl
          have hfst0 : ((u : Polynomial (DualNumber R)).coeff (n + 1)).fst = 0 := by
            have hm := congrArg (fun p : Polynomial R => p.coeff (n + 1)) hu0_const
            change (Polynomial.map fstHom (u : Polynomial (DualNumber R))).coeff (n + 1) =
              (1 : Polynomial R).coeff (n + 1) at hm
            have h1r : (1 : Polynomial R).coeff (n + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (Polynomial.natDegree_one.trans_lt (Nat.zero_lt_succ n))
            rw [Polynomial.coeff_map, h1r] at hm
            exact hm
          exact hq_coeff ▸ TrivSqZeroExt.ext hfst0.symm rfl
    exact ⟨q, Subtype.ext (Prod.ext (congrArg Additive.ofMul hq_unit) rfl)⟩

/-! ### 6. Closed Ground Models over `ℤ`, `𝔽_5`, `ℤ[1/5]` and Dual-Number Counterexample -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance instIsDomainAwayFive : IsDomain (Localization.Away (5 : ℤ)) :=
  IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (by norm_num : (5 : ℤ) ≠ 0)))

/-- Closed ground transvection `I_3 + 5 E_{0,1} ∈ GL_3(ℤ)`. -/
@[expose] def intGroundTransvection3 : Matrix.GeneralLinearGroup (Fin 3) ℤ :=
  elemTransvection ℤ 3 0 1 (by omega) 5

/-- Closed ground element in the based path simplicial group `(P_0 GL_3(Δ^∙_ℤ))_0`. -/
@[expose] noncomputable def intBasedPathElem : (vertexZeroHom (deltaGroup ℤ 3) 1).ker :=
  ⟨elemTransvection (MvPolynomial (Fin 1) ℤ) 3 0 1 (by omega) (baryCoord ℤ 1 1), by
    rw [MonoidHom.mem_ker]
    change mapGLMonoidHom 3 (deltaFaceAlgHom ℤ 0 (Fin.last 1)).toRingHom
      (elemTransvection (MvPolynomial (Fin 1) ℤ) 3 0 1 (by omega) (baryCoord ℤ 1 1)) = 1
    rw [(elemTransvection_steinberg_laws).2.1]
    change elemTransvection _ 3 0 1 _ (deltaFaceAlgHom ℤ 0 (Fin.last 1) (baryCoord ℤ 1 1)) = 1
    have hz : insertZeroTuple (Fin.last 1) (baryCoord ℤ 0) 1 = 0 := rfl
    rw [deltaFaceAlgHom_baryCoord, hz]
    exact Units.ext <| Matrix.ext fun _ _ => by simp [elemTransvection, singleEntryMat]⟩

/-- **Ground Verification over `ℤ`, `𝔽_5`, `ℤ[1/5]` and Dual-Number Sharpness over `𝔽_5[ε]/(ε^2)`**:
`IsKRegular` holds over `ℤ`, `ZMod 5`, and `ℤ[1/5]`, while `dualNilIso (ZMod 5) 1 ≠ 0` refutes
`IsKRegular` over `DualNumber (ZMod 5)`. -/
theorem ground_rings_and_dual_sharpness :
    (IsKRegular unitRankRingInvariant ℤ ∧ IsKRegular unitRankRingInvariant (ZMod 5) ∧
      IsKRegular unitRankRingInvariant (Localization.Away (5 : ℤ))) ∧
    (intGroundTransvection3 ∈ glHomotopyZero ℤ 3 ∧
      mooreHomotopyMk (basedPathSimplicialGroup (isSimplicialGroup_deltaGroup ℤ 3)) 0
        ⟨intBasedPathElem, trivial⟩ = 1) ∧
    (dualNilIso (ZMod 5) 1 ≠ 0 ∧ nkSubgroup unitRankRingInvariant (DualNumber (ZMod 5)) 1 ≠ ⊥ ∧
      ¬ IsKRegular unitRankRingInvariant (DualNumber (ZMod 5))) := by
  let D5 := DualNumber (ZMod 5)
  have hne : dualNilIso (ZMod 5) 1 ≠ 0 := fun h0 =>
    one_ne_zero ((dualNilIso (ZMod 5)).injective (h0.trans (AddEquiv.map_zero _).symm))
  have hnk_ne : nkSubgroup unitRankRingInvariant D5 1 ≠ ⊥ := fun hbot => by
    let y : unitRankInvariantGroup (Polynomial D5) 1 := (dualNilIso (ZMod 5) 1).1
    have hm : y ∈ nkSubgroup unitRankRingInvariant D5 1 := (dualNilIso (ZMod 5) 1).2
    rw [hbot, AddSubgroup.mem_bot] at hm
    exact hne (Subtype.ext hm)
  refine ⟨⟨(domain_isKRegular_unitRank ℤ).2, (domain_isKRegular_unitRank (ZMod 5)).2,
      (domain_isKRegular_unitRank (Localization.Away (5 : ℤ))).2⟩,
    ⟨(elemSubgroup_le_glHomotopyZero_and_derived ℤ 3).1
      (Subgroup.subset_closure ⟨0, 1, by omega, 5, rfl⟩),
      mooreHomotopy_basedPath_eq_one (isSimplicialGroup_deltaGroup ℤ 3) 0 _⟩,
    ⟨hne, hnk_ne, fun hreg => ?_⟩⟩
  have hbij := (kRegular_iff_delta_bijective (domain_isKRegular_unitRank ℤ).1 D5).mp hreg 1 1
  let eps1 : MvPolynomial (Fin 1) D5 := algebraMap D5 (MvPolynomial (Fin 1) D5) DualNumber.eps
  have heps1 : eps1 * eps1 = 0 := by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have hu_mul : ∀ s : MvPolynomial (Fin 1) D5, (1 + s * eps1) * (1 - s * eps1) = 1 := fun s => by
    have hr : (1 + s * eps1) * (1 - s * eps1) = 1 + -(s * s) * (eps1 * eps1) := by ring
    rw [hr, heps1, mul_zero, add_zero]
  let u1 : (MvPolynomial (Fin 1) D5)ˣ :=
    { val := 1 + baryCoord D5 1 1 * eps1, inv := 1 - baryCoord D5 1 1 * eps1,
      val_inv := hu_mul _, inv_val := (mul_comm _ _).trans (hu_mul _) }
  obtain ⟨⟨c_add, _⟩, hc⟩ := hbij.2 (Additive.ofMul (α := (MvPolynomial (Fin 1) D5)ˣ) u1, 0)
  let cu : D5ˣ := Additive.toMul c_add
  have hu_eq : algebraMap D5 (MvPolynomial (Fin 1) D5) cu = 1 + baryCoord D5 1 1 * eps1 :=
    congrArg Units.val (congrArg Additive.toMul (congrArg Prod.fst hc))
  have hv0 := congrArg (deltaVertexAlgHom D5 1 0) hu_eq
  have hv1 := congrArg (deltaVertexAlgHom D5 1 1) hu_eq
  have h10 : (1 : Fin 2) ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have hx0 : deltaVertexAlgHom D5 1 0 (baryCoord D5 1 1) = 0 :=
    (liftDeltaAlgHom_baryCoord (fun i : Fin 2 => if i = 0 then (1 : D5) else 0)
      (by rw [Fin.sum_univ_two, ite_eq_left rfl, ite_eq_right h10, add_zero]) 1).trans
      (ite_eq_right h10)
  have hx1 : deltaVertexAlgHom D5 1 1 (baryCoord D5 1 1) = 1 :=
    (liftDeltaAlgHom_baryCoord (fun i : Fin 2 => if i = 1 then (1 : D5) else 0)
      (by rw [Fin.sum_univ_two, ite_eq_right h10.symm, ite_eq_left rfl, zero_add]) 1).trans
      (ite_eq_left rfl)
  rw [(deltaVertexAlgHom D5 1 0).commutes, map_add, map_one, map_mul, hx0, zero_mul, add_zero]
    at hv0
  rw [(deltaVertexAlgHom D5 1 1).commutes, map_add, map_one, map_mul, hx1, one_mul,
    (deltaVertexAlgHom D5 1 1).commutes] at hv1
  have hsnd := congrArg TrivSqZeroExt.snd (hv0.symm.trans hv1)
  change (0 : ZMod 5) = 0 + 1 at hsnd
  rw [zero_add] at hsnd
  exact one_ne_zero hsnd.symm

end PaperLib.NumberTheory.Iwasawa.SimplicialPlusBridge.VolodinAffineAcyclic
