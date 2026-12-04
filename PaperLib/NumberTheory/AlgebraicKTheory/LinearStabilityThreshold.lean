module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# General Linear Homology Stability Slope and Finite-Matrix Chern Factorization

General linear group homology stabilization, Steinberg commutators, Euclidean degree-one stability,
mapping-cone exactness, and finite-matrix Chern factorization (van der Kallen 1980, Knudson 2001).
-/

@[expose] public section
namespace NumberTheory.AlgebraicKTheory.LinearStabilityThreshold
open Matrix NumberField
open scoped commutatorElement
universe u v w

section BlockStabilization
private def blockIndexEquiv {N M : ℕ} (hNM : N ≤ M) : Fin N ⊕ Fin (M - N) ≃ Fin M :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM))
private lemma blockIndexEquiv_symm_lt {N M : ℕ} (hNM : N ≤ M) (r : Fin M) (hr : r.1 < N) :
    (blockIndexEquiv hNM).symm r = Sum.inl ⟨r.1, hr⟩ :=
  (blockIndexEquiv hNM).injective (Fin.ext (by simp [blockIndexEquiv]))
private lemma blockIndexEquiv_symm_ge {N M : ℕ} (hNM : N ≤ M) (r : Fin M) (hr : ¬ r.1 < N) :
    (blockIndexEquiv hNM).symm r = Sum.inr ⟨r.1 - N, Nat.sub_lt_left_of_lt_add
      (Nat.not_lt.mp hr) (r.2.trans_eq (Nat.add_sub_of_le hNM).symm)⟩ :=
  (blockIndexEquiv hNM).injective <| (Equiv.apply_symm_apply _ _).trans <| Fin.ext <| by
    simp only [blockIndexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_right, Fin.val_natAdd]
    omega
/-- Upper-left block-diagonal stabilization of an `N × N` matrix into an `M × M` matrix. -/
def glTransitionMatrix (R : Type u) [CommRing R] {N M : ℕ} (hNM : N ≤ M)
    (X : Matrix (Fin N) (Fin N) R) : Matrix (Fin M) (Fin M) R :=
  reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM)))
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM)))
    (fromBlocks X 0 0 (1 : Matrix (Fin (M - N)) (Fin (M - N)) R))
/-- Upper-left block-diagonal stabilization preserves identity, products, and determinants. -/
theorem glTransitionMatrix_mul_and_det (R : Type u) [CommRing R] {N M : ℕ} (hNM : N ≤ M)
    (X Y : Matrix (Fin N) (Fin N) R) : glTransitionMatrix R hNM 1 = 1 ∧
      glTransitionMatrix R hNM (X * Y) = glTransitionMatrix R hNM X * glTransitionMatrix R hNM Y ∧
      (glTransitionMatrix R hNM X).det = X.det := by
  let e := reindexAlgEquiv R R (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hNM)))
  refine ⟨show e (fromBlocks 1 0 0 1) = 1 by rw [fromBlocks_one, map_one], ?_, by
    rw [glTransitionMatrix, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]⟩
  change e _ = e _ * e _
  rw [← map_mul, fromBlocks_multiply]
  simp
private lemma glTransitionMatrix_apply (R : Type u) [CommRing R] {N M : ℕ} (hNM : N ≤ M)
    (X : Matrix (Fin N) (Fin N) R) (r s : Fin M) : glTransitionMatrix R hNM X r s =
      if hr : r.1 < N then if hs : s.1 < N then X ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if s.1 < N then 0 else if r = s then 1 else 0 := by
  change reindex (blockIndexEquiv hNM) (blockIndexEquiv hNM)
    (fromBlocks X 0 0 (1 : Matrix (Fin (M - N)) (Fin (M - N)) R)) r s = _
  rw [reindex_apply, submatrix_apply]
  by_cases hr : r.1 < N
  · by_cases hs : s.1 < N
    · simp [hr, hs, blockIndexEquiv_symm_lt hNM r hr, blockIndexEquiv_symm_lt hNM s hs]
    · simp [hr, hs, blockIndexEquiv_symm_lt hNM r hr, blockIndexEquiv_symm_ge hNM s hs]
  · by_cases hs : s.1 < N
    · simp [hr, hs, blockIndexEquiv_symm_ge hNM r hr, blockIndexEquiv_symm_lt hNM s hs]
    · simp only [hr, hs, ↓reduceDIte, ↓reduceIte, blockIndexEquiv_symm_ge hNM r hr,
        blockIndexEquiv_symm_ge hNM s hs, fromBlocks_apply₂₂, Matrix.one_apply, Fin.ext_iff]
      have hrM := r.2
      have hsM := s.2
      by_cases hrs : r.1 - N = s.1 - N
      · simp [show r.1 = s.1 by omega]
      · simp [hrs, show r.1 ≠ s.1 by omega]
/-- Block-diagonal stabilization monoid homomorphism `GL (Fin N) R →* GL (Fin M) R` for `N ≤ M`. -/
def glTransitionHom (R : Type u) [CommRing R] {N M : ℕ} (hNM : N ≤ M) :
    GL (Fin N) R →* GL (Fin M) R where
  toFun g := { val := glTransitionMatrix R hNM g.val, inv := glTransitionMatrix R hNM g.inv
               val_inv := by rw [← (glTransitionMatrix_mul_and_det R hNM g.val g.inv).2.1,
                               g.val_inv, (glTransitionMatrix_mul_and_det R hNM 1 1).1]
               inv_val := by rw [← (glTransitionMatrix_mul_and_det R hNM g.inv g.val).2.1,
                               g.inv_val, (glTransitionMatrix_mul_and_det R hNM 1 1).1] }
  map_one' := Units.ext (glTransitionMatrix_mul_and_det R hNM 1 1).1
  map_mul' x y := Units.ext (glTransitionMatrix_mul_and_det R hNM x.val y.val).2.1
/-- Identity stabilization `glTransitionHom R (le_refl N)` is the identity homomorphism. -/
@[scoped simp] theorem glTransitionHom_self (R : Type u) [CommRing R] (N : ℕ) :
    glTransitionHom R (le_refl N) = MonoidHom.id (GL (Fin N) R) :=
  MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun r s ↦ by
    change (glTransitionHom R (le_refl N) g).val r s = g.val r s
    simp [glTransitionHom, glTransitionMatrix_apply, r.2, s.2]
/-- Transitivity of upper-left block stabilization across `N ≤ M ≤ K`. -/
theorem glTransitionHom_comp (R : Type u) [CommRing R] {N M K : ℕ} (hNM : N ≤ M) (hMK : M ≤ K) :
    (glTransitionHom R hMK).comp (glTransitionHom R hNM) = glTransitionHom R (hNM.trans hMK) :=
  MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun r s ↦ by
    change (glTransitionHom R hMK (glTransitionHom R hNM g)).val r s =
      (glTransitionHom R (hNM.trans hMK) g).val r s
    simp only [glTransitionHom, MonoidHom.coe_mk, OneHom.coe_mk, glTransitionMatrix_apply]
    split_ifs
    all_goals first | rfl | omega | simp_all [Fin.ext_iff]
/-- Canonical single-step upper-left stabilization `GL (Fin N) R →* GL (Fin (N + 1)) R`. -/
def glStabilizeStep (R : Type u) [CommRing R] (N : ℕ) : GL (Fin N) R →* GL (Fin (N + 1)) R :=
  glTransitionHom R (Nat.le_succ N)
private lemma glStabilizeStep_val_castSucc (R : Type u) [CommRing R] (N : ℕ) (g : GL (Fin N) R)
    (i j : Fin N) : (glStabilizeStep R N g).val i.castSucc j.castSucc = g.val i j := by
  simp [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, i.2, j.2]
private lemma glStabilizeStep_val_castSucc_last (R : Type u) [CommRing R] (N : ℕ)
    (g : GL (Fin N) R) (i : Fin N) : (glStabilizeStep R N g).val i.castSucc (Fin.last N) = 0 := by
  simp [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, i.2]
private lemma glStabilizeStep_val_last (R : Type u) [CommRing R] (N : ℕ) (g : GL (Fin N) R) :
    (glStabilizeStep R N g).val (Fin.last N) (Fin.last N) = 1 := by
  simp [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply]
/-- Single-step stabilization is injective for every commutative ring `R` and rank `N`. -/
theorem glStabilizeStep_injective (R : Type u) [CommRing R] (N : ℕ) :
    Function.Injective (glStabilizeStep R N) := fun _ _ h ↦ Units.ext <| Matrix.ext fun i j ↦ by
  simpa [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, i.2, j.2] using
    (GeneralLinearGroup.ext_iff _ _).mp h i.castSucc j.castSucc
/-- Single-step stabilization preserves the determinant `GL (Fin N) R →* Rˣ`. -/
@[scoped simp] theorem det_glStabilizeStep (R : Type u) [CommRing R] (N : ℕ) (g : GL (Fin N) R) :
    GeneralLinearGroup.det (glStabilizeStep R N g) = GeneralLinearGroup.det g :=
  Units.ext (glTransitionMatrix_mul_and_det R (Nat.le_succ N) g.val 1).2.2
/-- Canonical multiplicative equivalence `GL (Fin M) R ≃* GL (Fin N) R` induced by `M = N`. -/
def glCastEquiv (R : Type u) [CommRing R] {M N : ℕ} (hMN : M = N) : GL (Fin M) R ≃* GL (Fin N) R :=
  Units.mapEquiv (reindexAlgEquiv R R (finCongr hMN)).toMulEquiv
/-- Iterated `k`-step block stabilization `GL (Fin N) R →* GL (Fin (N + k)) R`. -/
def glStabilizeIter (R : Type u) [CommRing R] (N k : ℕ) : GL (Fin N) R →* GL (Fin (N + k)) R :=
  glTransitionHom R (Nat.le_add_right N k)
/-- Cocycle composition identity for iterated block-diagonal stabilization. -/
theorem glStabilizeIter_comp (R : Type u) [CommRing R] (N k l : ℕ) :
    (glStabilizeIter R (N + k) l).comp (glStabilizeIter R N k) =
      (glCastEquiv R (Nat.add_assoc N k l).symm).toMonoidHom.comp
        (glStabilizeIter R N (k + l)) := by
  rw [glStabilizeIter, glStabilizeIter, glTransitionHom_comp]
  refine MonoidHom.ext fun g ↦ Units.ext <| Matrix.ext fun r s ↦ ?_
  let σ := (finCongr (Nat.add_assoc N k l).symm).symm
  change glTransitionMatrix R ((Nat.le_add_right N k).trans (Nat.le_add_right (N + k) l))
    g.val r s = glTransitionMatrix R (Nat.le_add_right N (k + l)) g.val (σ r) (σ s)
  simp only [σ, glTransitionMatrix_apply, finCongr_symm_apply, Fin.val_cast]
  split_ifs
  all_goals first | rfl | omega | simp_all [Fin.ext_iff]
end BlockStabilization
section UntwistedBarHomology
private lemma sum_ite_partition {α β : Type*} [Fintype α] [AddCommGroup β] (P : α → Prop)
    [DecidablePred P] (f : α → β) :
    (∑ x : α, f x) = (∑ x : α, if P x then f x else 0) + ∑ x : α, if ¬ P x then f x else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs
  all_goals simp
/-- Degree-`m` inhomogeneous bar chain group `(Fin m → G) →₀ A` with untwisted coefficients. -/
def BarChain (G : Type u) (A : Type v) [AddCommGroup A] (m : ℕ) : Type (max u v) := (Fin m → G) →₀ A
/-- Additive commutative group structure on `BarChain G A m`. -/
noncomputable scoped instance instAddCommGroupBarChain (G : Type u) (A : Type v) [AddCommGroup A]
    (m : ℕ) : AddCommGroup (BarChain G A m) := Finsupp.instAddCommGroup
open scoped NumberTheory.AlgebraicKTheory.LinearStabilityThreshold
/-- Elementary inhomogeneous `m`-chain supported on a bar tuple `σ : Fin m → G`. -/
noncomputable def barSimplex (G : Type u) (A : Type v) [AddCommGroup A] {m : ℕ} (σ : Fin m → G)
    (a : A) : BarChain G A m := Finsupp.single σ a
private lemma barChain_hom_ext {G : Type u} {A : Type v} {B : Type*} [AddCommGroup A]
    [AddCommGroup B] {m : ℕ} {φ ψ : BarChain G A m →+ B}
    (h : ∀ (σ : Fin m → G) (a : A), φ (barSimplex G A σ a) = ψ (barSimplex G A σ a)) : φ = ψ :=
  Finsupp.addHom_ext' fun σ ↦ AddMonoidHom.ext fun a ↦ h σ a
/-- The `i`-th simplicial face map `(Fin (m + 1) → G) → (Fin m → G)` for `i : Fin (m + 2)`. -/
def barFace (G : Type u) [Mul G] {m : ℕ} (i : Fin (m + 2)) (σ : Fin (m + 1) → G) (k : Fin m) : G :=
  if k.1 + 1 < i.1 then σ k.castSucc
  else if k.1 + 1 = i.1 then σ k.castSucc * σ k.succ else σ k.succ
/-- Simplicial face identity `d_i (d_{j+1} τ) = d_j (d_i τ)` for `i ≤ j` on bar simplices. -/
theorem barFace_simplicial (G : Type u) [Semigroup G] {m : ℕ} (i j : Fin (m + 2)) (hij : i ≤ j)
    (τ : Fin (m + 2) → G) :
    barFace G i (barFace G j.succ τ) = barFace G j (barFace G i.castSucc τ) := funext fun k ↦ by
  have hijVal : i.1 ≤ j.1 := hij
  dsimp only [barFace, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  all_goals first | rfl | exact (mul_assoc _ _ _).symm | omega
/-- Untwisted inhomogeneous bar differential `BarChain G A (m + 1) →+ BarChain G A m`. -/
noncomputable def barBoundary (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] (m : ℕ) :
    BarChain G A (m + 1) →+ BarChain G A m :=
  Finsupp.liftAddHom fun σ ↦
    { toFun := fun a ↦ ∑ i : Fin (m + 2), ((-1 : ℤ) ^ i.1) • barSimplex G A (barFace G i σ) a
      map_zero' := Finset.sum_eq_zero fun i _ ↦ by
        rw [show barSimplex G A (barFace G i σ) 0 = 0 from Finsupp.single_zero _, smul_zero]
      map_add' := fun a b ↦ (Finset.sum_congr rfl fun i _ ↦ by
        rw [show barSimplex G A (barFace G i σ) (a + b) = barSimplex G A (barFace G i σ) a +
          barSimplex G A (barFace G i σ) b from Finsupp.single_add _ a b,
          smul_add]).trans Finset.sum_add_distrib }
private lemma barBoundary_simplex (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] (m : ℕ)
    (σ : Fin (m + 1) → G) (a : A) : barBoundary G A m (barSimplex G A σ a) =
      ∑ i : Fin (m + 2), ((-1 : ℤ) ^ i.1) • barSimplex G A (barFace G i σ) a :=
  Finsupp.liftAddHom_apply_single _ σ a
/-- For untwisted constant coefficients `A`, `barBoundary G A 0` vanishes identically. -/
@[scoped simp] theorem barBoundary_zero_eq_zero (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] :
    barBoundary G A 0 = 0 := barChain_hom_ext fun σ a ↦ by
  rw [barBoundary_simplex, Fin.sum_univ_two, AddMonoidHom.zero_apply,
    show barFace G 0 σ = barFace G 1 σ from funext fun k ↦ (Nat.not_lt_zero k.1 k.2).elim]
  simp
/-- Explicit formula `∂_1(a [g_0 | g_1]) = a [g_1] - a [g_0 * g_1] + a [g_0]`. -/
theorem barBoundary_one_simplex (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] (σ : Fin 2 → G)
    (a : A) : barBoundary G A 1 (barSimplex G A σ a) = barSimplex G A (fun _ ↦ σ 1) a -
      barSimplex G A (fun _ ↦ σ 0 * σ 1) a + barSimplex G A (fun _ ↦ σ 0) a := by
  rw [barBoundary_simplex, Fin.sum_univ_three]
  have hf (i : Fin 3) (v : G) (hv : barFace G i σ 0 = v) : barFace G i σ = fun _ ↦ v :=
    funext fun k ↦ (congrArg (barFace G i σ) (Subsingleton.elim k 0)).trans hv
  rw [hf 0 _ rfl, hf 1 _ rfl, hf 2 _ rfl]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, Fin.val_two,
    show (-1 : ℤ) ^ 2 = 1 by norm_num]
  abel
/-- Fundamental chain complex identity `∂_m ∘ ∂_{m+1} = 0` for the untwisted bar complex. -/
theorem barBoundary_comp_barBoundary (G : Type u) (A : Type v) [Semigroup G] [AddCommGroup A]
    (m : ℕ) : (barBoundary G A m).comp (barBoundary G A (m + 1)) = 0 :=
  barChain_hom_ext fun τ a ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, barBoundary_simplex, map_sum]
    let term : Fin (m + 3) → Fin (m + 2) → BarChain G A m := fun p q ↦
      ((-1 : ℤ) ^ p.1 * (-1 : ℤ) ^ q.1) • barSimplex G A (barFace G q (barFace G p τ)) a
    have hexpand : (∑ p : Fin (m + 3), barBoundary G A m (((-1 : ℤ) ^ p.1) •
        barSimplex G A (barFace G p τ) a)) =
        (∑ q : Fin (m + 2), ∑ p : Fin (m + 3), if p ≤ q.castSucc then term p q else 0) +
          ∑ q : Fin (m + 2), ∑ p : Fin (m + 3), if ¬ p ≤ q.castSucc then term p q else 0 :=
      (Finset.sum_congr rfl fun p _ ↦ by
        rw [map_zsmul, barBoundary_simplex, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _).trans
        (Finset.sum_comm.trans ((Finset.sum_congr rfl fun q _ ↦
          sum_ite_partition (fun p ↦ p ≤ q.castSucc) (term · q)).trans Finset.sum_add_distrib))
    have hlow : (∑ q : Fin (m + 2), ∑ p : Fin (m + 3), if p ≤ q.castSucc then term p q else 0) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if i ≤ j then term i.castSucc j else 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans Finset.sum_comm
      rw [Fin.sum_univ_castSucc]
      simp [show ¬ Fin.last (m + 2) ≤ j.castSucc from not_le.mpr (show j.castSucc < _ from j.2)]
    have hhigh : (∑ q : Fin (m + 2), ∑ p : Fin (m + 3), if ¬ p ≤ q.castSucc then term p q else 0) =
        ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), if i ≤ j then term j.succ i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_succ]
        simp only [Fin.zero_le, not_true_eq_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hiff : (¬ j.succ ≤ i.castSucc) ↔ i ≤ j := not_le.trans Nat.lt_succ_iff
        by_cases hij : i ≤ j
        · simp only [hiff.mpr hij, not_false_eq_true, hij, ↓reduceIte]
        · simp only [mt hiff.mp hij, hij, ↓reduceIte]
    rw [hexpand, hlow, hhigh, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_add_distrib.symm.trans
      (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte, term, barFace_simplicial G i j hij τ]
      have hs : (-1 : ℤ) ^ j.succ.1 * (-1 : ℤ) ^ i.1 =
          -((-1 : ℤ) ^ i.castSucc.1 * (-1 : ℤ) ^ j.1) := by
        change (-1 : ℤ) ^ (j.1 + 1) * (-1 : ℤ) ^ i.1 = -((-1 : ℤ) ^ i.1 * (-1 : ℤ) ^ j.1)
        ring
      rw [hs, neg_zsmul, add_neg_cancel]
    · simp [hij]
/-- Subgroup of `m`-cycles in `BarChain G A m` (`⊤` at `0`, `ker ∂_{m-1}` at `m + 1`). -/
noncomputable def BarCycles (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] :
    (m : ℕ) → AddSubgroup (BarChain G A m)
  | 0 => ⊤
  | m + 1 => (barBoundary G A m).ker
/-- Subgroup of `m`-boundaries `range ∂_m` in `BarChain G A m`. -/
noncomputable def BarBoundaries (G : Type u) (A : Type v) [Mul G] [AddCommGroup A] (m : ℕ) :
    AddSubgroup (BarChain G A m) := (barBoundary G A m).range
/-- Every bar boundary is a bar cycle (`range ∂_m ≤ BarCycles G A m`). -/
theorem barBoundaries_le_barCycles (G : Type u) (A : Type v) [Semigroup G] [AddCommGroup A]
    (m : ℕ) : BarBoundaries G A m ≤ BarCycles G A m := match m with
  | 0 => le_top
  | k + 1 => fun _ ⟨y, hy⟩ ↦ hy ▸ DFunLike.congr_fun (barBoundary_comp_barBoundary G A k) y
/-- Untwisted group homology `H_m(G, A)` as cycles modulo pulled-back bar boundaries. -/
def UntwistedGroupHomology (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (m : ℕ) :
    Type (max u v) := BarCycles G A m ⧸ (BarBoundaries G A m).comap (BarCycles G A m).subtype
/-- Additive commutative group structure on `UntwistedGroupHomology G A m`. -/
noncomputable scoped instance instAddCommGroupUntwistedHomology (G : Type u) (A : Type v)
    [Group G] [AddCommGroup A] (m : ℕ) : AddCommGroup (UntwistedGroupHomology G A m) :=
  QuotientAddGroup.Quotient.addCommGroup _
private noncomputable def homologyClassMk (G : Type u) (A : Type v) [Group G] [AddCommGroup A]
    (m : ℕ) : BarCycles G A m →+ UntwistedGroupHomology G A m := QuotientAddGroup.mk' _
private lemma homologyClassMk_eq_zero_iff {G : Type u} {A : Type v} [Group G] [AddCommGroup A]
    {m : ℕ} (z : BarCycles G A m) : homologyClassMk G A m z = 0 ↔ z.1 ∈ BarBoundaries G A m :=
  QuotientAddGroup.eq_zero_iff z
private lemma homologyClassMk_eq_iff {G : Type u} {A : Type v} [Group G] [AddCommGroup A]
    {m : ℕ} (z₁ z₂ : BarCycles G A m) :
    homologyClassMk G A m z₁ = homologyClassMk G A m z₂ ↔ -z₁.1 + z₂.1 ∈ BarBoundaries G A m :=
  QuotientAddGroup.eq
/-- Canonical `1`-cycle class `[g] • a` in `UntwistedGroupHomology G A 1`. -/
noncomputable def degreeOneCycleClass (G : Type u) (A : Type v) [Group G] [AddCommGroup A]
    (g : G) (a : A) : UntwistedGroupHomology G A 1 :=
  QuotientAddGroup.mk' _ ⟨barSimplex G A (fun _ ↦ g) a,
    DFunLike.congr_fun (barBoundary_zero_eq_zero G A) _⟩
/-- Functorial pushforward on bar chains induced by `f : G →* H`. -/
noncomputable def barChainMap (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) : BarChain G A m →+ BarChain H A m :=
  Finsupp.liftAddHom fun σ ↦ Finsupp.singleAddHom (fun k ↦ f (σ k))
private lemma barChainMap_simplex {G : Type u} {H : Type w} [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) (σ : Fin m → G) (a : A) :
    barChainMap G H f A m (barSimplex G A σ a) = barSimplex H A (fun k ↦ f (σ k)) a :=
  Finsupp.liftAddHom_apply_single _ σ a
/-- Naturality of the bar differential with respect to group homomorphisms `f : G →* H`. -/
theorem barChainMap_comm_boundary (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) :
    (barBoundary H A m).comp (barChainMap G H f A (m + 1)) =
      (barChainMap G H f A m).comp (barBoundary G A m) := barChain_hom_ext fun σ a ↦ by
  simp only [AddMonoidHom.comp_apply, barChainMap_simplex, barBoundary_simplex, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : barFace H i (fun k ↦ f (σ k)) = fun k ↦ f (barFace G i σ k) := funext fun k ↦ by
    dsimp only [barFace]
    split_ifs
    all_goals first | rfl | exact (map_mul f _ _).symm
  rw [map_zsmul, barChainMap_simplex, hf]
/-- Functorial group homology pushforward `H_m(G, A) →+ H_m(H, A)` induced by `f : G →* H`. -/
noncomputable def homologyPushforward (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) :
    UntwistedGroupHomology G A m →+ UntwistedGroupHomology H A m :=
  QuotientAddGroup.map _ _
    { toFun := fun z ↦ ⟨barChainMap G H f A m z.1, match m, z with
        | 0, _ => trivial
        | k + 1, ⟨c, hc⟩ => (DFunLike.congr_fun (barChainMap_comm_boundary G H f A k) c).trans
            ((congrArg (barChainMap G H f A k) (show barBoundary G A k c = 0 from hc)).trans
              (map_zero _))⟩
      map_zero' := Subtype.ext (map_zero (barChainMap G H f A m))
      map_add' := fun x y ↦ Subtype.ext (map_add (barChainMap G H f A m) x.1 y.1) }
    (fun _ ⟨w, hw⟩ ↦ ⟨barChainMap G H f A (m + 1) w,
      (DFunLike.congr_fun (barChainMap_comm_boundary G H f A m) w).trans
        (congrArg (barChainMap G H f A m) (show barBoundary G A m w = _ from hw))⟩)
private lemma homologyPushforward_mk {G : Type u} {H : Type w} [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) (z : BarCycles G A m) :
    homologyPushforward G H f A m (homologyClassMk G A m z) =
      homologyClassMk H A m ⟨barChainMap G H f A m z.1, match m, z with
        | 0, _ => trivial
        | k + 1, ⟨c, hc⟩ => (DFunLike.congr_fun (barChainMap_comm_boundary G H f A k) c).trans
            ((congrArg (barChainMap G H f A k) (show barBoundary G A k c = 0 from hc)).trans
              (map_zero _))⟩ := rfl
private lemma homologyPushforward_degreeOneCycleClass {G : Type u} {H : Type w} [Group G] [Group H]
    (f : G →* H) (A : Type v) [AddCommGroup A] (g : G) (a : A) :
    homologyPushforward G H f A 1 (degreeOneCycleClass G A g a) = degreeOneCycleClass H A (f g) a :=
  (homologyPushforward_mk f A 1 _).trans
    (congrArg (homologyClassMk H A 1) (Subtype.ext (barChainMap_simplex f A 1 (fun _ ↦ g) a)))
/-- Identity group homomorphisms induce the identity map on untwisted homology. -/
@[scoped simp] theorem homologyPushforward_id (G : Type u) (A : Type v) [Group G] [AddCommGroup A]
    (m : ℕ) : homologyPushforward G G (MonoidHom.id G) A m =
      AddMonoidHom.id (UntwistedGroupHomology G A m) := by
  ext ⟨c, hc⟩
  exact (homologyPushforward_mk (MonoidHom.id G) A m ⟨c, hc⟩).trans (congrArg _ (Subtype.ext
    (DFunLike.congr_fun (barChain_hom_ext fun σ a ↦ barChainMap_simplex (MonoidHom.id G) A m σ a :
      barChainMap G G (MonoidHom.id G) A m = AddMonoidHom.id _) c)))
/-- Group homology pushforward preserves composition of monoid homomorphisms in every degree. -/
theorem homologyPushforward_comp (G : Type u) (H : Type w) (K : Type*) [Group G] [Group H]
    [Group K] (g : H →* K) (f : G →* H) (A : Type v) [AddCommGroup A] (m : ℕ) :
    homologyPushforward G K (g.comp f) A m =
      (homologyPushforward H K g A m).comp (homologyPushforward G H f A m) := by
  ext ⟨c, hc⟩
  exact (homologyPushforward_mk (g.comp f) A m ⟨c, hc⟩).trans (congrArg (homologyClassMk K A m)
    (Subtype.ext (DFunLike.congr_fun (barChain_hom_ext fun σ a ↦ by simp [barChainMap_simplex] :
      barChainMap G K (g.comp f) A m = (barChainMap H K g A m).comp (barChainMap G H f A m)) c)))
/-- Degree-one prism chain homotopy `BarChain G A 1 →+ BarChain G A 2` for conjugation by `h`. -/
noncomputable def conjPrismHomotopyOne (G : Type u) [Group G] (h : G) (A : Type v)
    [AddCommGroup A] : BarChain G A 1 →+ BarChain G A 2 :=
  Finsupp.liftAddHom fun σ ↦
    Finsupp.singleAddHom (fun k : Fin 2 ↦ if k.1 = 0 then h⁻¹ else h * σ 0 * h⁻¹) -
      Finsupp.singleAddHom (fun k : Fin 2 ↦ if k.1 = 0 then σ 0 else h⁻¹)
/-- Prism chain homotopy identity `∂_1(P_1 c) = (conj h)_*(c) - c` on degree-one bar chains. -/
theorem conjPrismHomotopyOne_chain_id (G : Type u) [Group G] (h : G) (A : Type v) [AddCommGroup A]
    (c : BarChain G A 1) : barBoundary G A 1 (conjPrismHomotopyOne G h A c) =
      barChainMap G G (MulAut.conj h).toMonoidHom A 1 c - c := by
  suffices hhom : (barBoundary G A 1).comp (conjPrismHomotopyOne G h A) =
      barChainMap G G (MulAut.conj h).toMonoidHom A 1 - AddMonoidHom.id _ from
    DFunLike.congr_fun hhom c
  refine barChain_hom_ext fun σ a ↦ ?_
  have hp : conjPrismHomotopyOne G h A (barSimplex G A σ a) =
      barSimplex G A (fun k : Fin 2 ↦ if k.1 = 0 then h⁻¹ else h * σ 0 * h⁻¹) a -
        barSimplex G A (fun k : Fin 2 ↦ if k.1 = 0 then σ 0 else h⁻¹) a :=
    Finsupp.liftAddHom_apply_single _ σ a
  have hσc : (fun _ ↦ h * σ 0 * h⁻¹) = fun k ↦ (MulAut.conj h).toMonoidHom (σ k) :=
    funext fun k ↦ (Subsingleton.elim k 0 ▸ (MulAut.conj_apply h (σ 0)).symm)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, hp, map_sub,
    barBoundary_one_simplex, barChainMap_simplex, Fin.val_zero, ↓reduceIte, Fin.val_one,
    one_ne_zero, show h⁻¹ * (h * σ 0 * h⁻¹) = σ 0 * h⁻¹ by group,
    show (fun _ ↦ σ 0) = σ from funext fun k ↦ congrArg σ (Subsingleton.elim 0 k), hσc]
  abel
/-- Inner conjugation `MulAut.conj h` induces the identity on `H_0(G, A)` and `H_1(G, A)`. -/
theorem homologyPushforward_conj_eq_id (G : Type u) (A : Type v) [Group G] [AddCommGroup A]
    (h : G) : homologyPushforward G G (MulAut.conj h).toMonoidHom A 0 = AddMonoidHom.id _ ∧
      homologyPushforward G G (MulAut.conj h).toMonoidHom A 1 = AddMonoidHom.id _ := by
  refine ⟨?_, ?_⟩
  · ext ⟨c, hc⟩
    have h0 : barChainMap G G (MulAut.conj h).toMonoidHom A 0 c = c := DFunLike.congr_fun
      (barChain_hom_ext fun σ a ↦
        (barChainMap_simplex (MulAut.conj h).toMonoidHom A 0 σ a).trans
          (congrArg (barSimplex G A (m := 0) · a)
            (funext fun k ↦ (Nat.not_lt_zero k.1 k.2).elim)) :
        barChainMap G G (MulAut.conj h).toMonoidHom A 0 = AddMonoidHom.id _) c
    exact (homologyPushforward_mk _ A 0 ⟨c, hc⟩).trans
      (congrArg (homologyClassMk G A 0) (Subtype.ext h0))
  · ext ⟨c, hc⟩
    refine (homologyPushforward_mk _ A 1 ⟨c, hc⟩).trans
      ((homologyClassMk_eq_iff _ _).mpr ⟨-conjPrismHomotopyOne G h A c, ?_⟩)
    change barBoundary G A 1 (-conjPrismHomotopyOne G h A c) = -barChainMap G G _ A 1 c + c
    rw [map_neg, conjPrismHomotopyOne_chain_id]
    abel
/-- Inner conjugation leaves every degree-one homology class invariant. -/
theorem degreeOneCycleClass_conj (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (h g : G)
    (a : A) : degreeOneCycleClass G A (h * g * h⁻¹) a = degreeOneCycleClass G A g a := by
  simpa [homologyPushforward_degreeOneCycleClass, MulAut.conj_apply] using
    DFunLike.congr_fun (homologyPushforward_conj_eq_id G A h).2 (degreeOneCycleClass G A g a)
end UntwistedBarHomology
section SteinbergAndEuclideanDegreeOne
private lemma degreeOneCycleClass_one (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (a : A) :
    degreeOneCycleClass G A 1 a = 0 := (homologyClassMk_eq_zero_iff _).mpr
      ⟨barSimplex G A (fun _ ↦ 1) a, by simpa using barBoundary_one_simplex G A (fun _ ↦ 1) a⟩
/-- Multiplicative-to-additive law `[x * y] • a = [x] • a + [y] • a` in `H_1(G, A)`. -/
theorem degreeOneCycleClass_mul (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (x y : G)
    (a : A) : degreeOneCycleClass G A (x * y) a =
      degreeOneCycleClass G A x a + degreeOneCycleClass G A y a := by
  have hm (z : G) : barSimplex G A (fun _ ↦ z) a ∈ BarCycles G A 1 :=
    DFunLike.congr_fun (barBoundary_zero_eq_zero G A) _
  symm
  refine (map_add (homologyClassMk G A 1) ⟨_, hm x⟩ ⟨_, hm y⟩).symm.trans
    ((homologyClassMk_eq_iff _ _).mpr
      ⟨barSimplex G A (fun k : Fin 2 ↦ if k.1 = 0 then x else y) (-a), ?_⟩)
  rw [barBoundary_one_simplex]
  have hneg (g : G) : (barSimplex G A (fun _ ↦ g) (-a) : BarChain G A 1) =
      -barSimplex G A (fun _ ↦ g) a := Finsupp.single_neg _ a
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, hneg, AddSubgroup.coe_add]
  abel
private lemma degreeOneCycleClass_inv (G : Type u) (A : Type v) [Group G] [AddCommGroup A] (x : G)
    (a : A) : degreeOneCycleClass G A x⁻¹ a = -degreeOneCycleClass G A x a :=
  eq_neg_of_add_eq_zero_left
    (by rw [← degreeOneCycleClass_mul, inv_mul_cancel, degreeOneCycleClass_one])
/-- Every group commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹` maps to `0` in `H_1(G, A)`. -/
@[scoped simp] theorem degreeOneCycleClass_commutator (G : Type u) (A : Type v) [Group G]
    [AddCommGroup A] (x y : G) (a : A) : degreeOneCycleClass G A ⁅x, y⁆ a = 0 := by
  rw [commutatorElement_def, degreeOneCycleClass_mul, degreeOneCycleClass_mul,
    degreeOneCycleClass_mul, degreeOneCycleClass_inv, degreeOneCycleClass_inv]
  abel
private lemma degreeOneCycleClass_mem_commutator {G : Type u} (A : Type v) [Group G]
    [AddCommGroup A] {g : G} (hg : g ∈ commutator G) (a : A) : degreeOneCycleClass G A g a = 0 := by
  rw [commutator_eq_closure] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨x, y, rfl⟩
    exact degreeOneCycleClass_commutator G A x y a
  | one => exact degreeOneCycleClass_one G A a
  | mul _ _ _ _ ihx ihy => rw [degreeOneCycleClass_mul, ihx, ihy, add_zero]
  | inv _ _ ihx => rw [degreeOneCycleClass_inv, ihx, neg_zero]
private lemma degreeOneHomology_hom_ext (G : Type u) (A : Type v) (B : Type w) [Group G]
    [AddCommGroup A] [AddCommGroup B] {φ ψ : UntwistedGroupHomology G A 1 →+ B}
    (h : ∀ (g : G) (a : A), φ (degreeOneCycleClass G A g a) = ψ (degreeOneCycleClass G A g a)) :
    φ = ψ := by
  let lift1 : BarChain G A 1 →+ BarCycles G A 1 :=
    { toFun := fun x ↦ ⟨x, DFunLike.congr_fun (barBoundary_zero_eq_zero G A) x⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hchain : φ.comp ((homologyClassMk G A 1).comp lift1) =
      ψ.comp ((homologyClassMk G A 1).comp lift1) := barChain_hom_ext fun σ a ↦
    (funext fun k ↦ congrArg σ (Subsingleton.elim 0 k) : (fun _ ↦ σ 0) = σ) ▸ h (σ 0) a
  ext ⟨c, _⟩
  exact DFunLike.congr_fun hchain c
/-- Pairwise-distinct index condition `i ≠ j ∧ i ≠ k ∧ k ≠ j` for Steinberg commutators. -/
def IsSteinbergIndexTriple {N : ℕ} (i k j : Fin N) : Prop := i ≠ j ∧ i ≠ k ∧ k ≠ j
/-- Leading indices `0, 1, 2` in `Fin (N + 3)` form a valid `IsSteinbergIndexTriple`. -/
theorem isSteinbergTriple_zero_one_two (N : ℕ) :
    IsSteinbergIndexTriple (⟨0, by omega⟩ : Fin (N + 3)) ⟨1, by omega⟩ ⟨2, by omega⟩ :=
  ⟨by simp, by simp, by simp⟩
/-- Elementary transvection `I + a E_{ij}` in `GL (Fin N) R` for `i ≠ j`. -/
def glTransvection (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j) (a : R) :
    GL (Fin N) R := GeneralLinearGroup.transvection i j hij a
private lemma glTransvection_zero (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j) :
    glTransvection R N i j hij 0 = 1 := Units.ext <| Matrix.ext fun _ _ ↦ by simp [glTransvection]
/-- Additivity `E_{ij}(a) * E_{ij}(b) = E_{ij}(a + b)` of elementary transvections. -/
theorem glTransvection_mul_same (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (a b : R) : glTransvection R N i j hij a * glTransvection R N i j hij b =
      glTransvection R N i j hij (a + b) :=
  Units.ext (transvection_mul_transvection_same i j hij a b)
private lemma glTransvection_inv (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (a : R) : (glTransvection R N i j hij a)⁻¹ = glTransvection R N i j hij (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [glTransvection_mul_same, add_neg_cancel, glTransvection_zero])
/-- Every elementary transvection has determinant `1`. -/
@[scoped simp] theorem det_glTransvection (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N)
    (hij : i ≠ j) (a : R) : GeneralLinearGroup.det (glTransvection R N i j hij a) = 1 :=
  Units.ext (det_transvection_of_ne i j hij a)
/-- Block stabilization sends `E_{ij}(a)` in `GL_N(R)` to `E_{i,j}(a)` in `GL_{N+1}(R)`. -/
theorem glStabilizeStep_glTransvection (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (a : R) : glStabilizeStep R N (glTransvection R N i j hij a) =
      glTransvection R (N + 1) i.castSucc j.castSucc ((Fin.castSucc_injective N).ne hij) a :=
  Units.ext <| Matrix.ext fun r s ↦ Fin.lastCases (Fin.lastCases
    (by simp [glStabilizeStep_val_last, glTransvection, transvection, Fin.castSucc_ne_last i])
    (fun q ↦ by simp [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, q.2,
      glTransvection, transvection, (Fin.castSucc_ne_last q).symm]) s)
    (fun p ↦ Fin.lastCases
      (by simp [glStabilizeStep_val_castSucc_last, glTransvection, transvection,
        Fin.castSucc_ne_last p])
      (fun q ↦ by simp [glStabilizeStep_val_castSucc, glTransvection, transvection, single_apply,
        Matrix.one_apply, (Fin.castSucc_injective N).eq_iff]) s) r
/-- Steinberg commutator identity `[E_{ik}(a), E_{kj}(b)] = E_{ij}(a * b)`. -/
theorem steinberg_commutator_glTransvection (R : Type u) [CommRing R] (N : ℕ) {i k j : Fin N}
    (htri : IsSteinbergIndexTriple i k j) (a b : R) :
    ⁅glTransvection R N i k htri.2.1 a, glTransvection R N k j htri.2.2 b⁆ =
      glTransvection R N i j htri.1 (a * b) := by
  rcases htri with ⟨hij, hik, hkj⟩
  rw [commutatorElement_def, glTransvection_inv, glTransvection_inv]
  refine Units.ext ?_
  change (1 + single i k a) * (1 + single k j b) * (1 + single i k (-a)) * (1 + single k j (-b)) =
    1 + single i j (a * b)
  have hcan (p q : Fin N) (x : R) : single p q x + single p q (-x) = 0 := by
    rw [← single_add, add_neg_cancel, single_zero]
  have h12 : (1 + single i k a) * (1 + single k j b) * (1 + single i k (-a)) =
      1 + single k j b + single i j (a * b) := by
    have hsum : single i k a + (single k j b + (single i j (a * b) + single i k (-a))) =
        single k j b + single i j (a * b) := by
      rw [show single i k a + (single k j b + (single i j (a * b) + single i k (-a))) =
        (single i k a + single i k (-a)) + (single k j b + single i j (a * b)) by abel,
        hcan i k a, zero_add]
    simpa [Matrix.add_mul, Matrix.mul_add, hik.symm, hij.symm, add_assoc] using hsum
  have h34 : single k j b + (single i j (a * b) + single k j (-b)) = single i j (a * b) := by
    rw [show single k j b + (single i j (a * b) + single k j (-b)) =
      (single k j b + single k j (-b)) + single i j (a * b) by abel, hcan k j b, zero_add]
  rw [h12]
  simpa [Matrix.add_mul, Matrix.mul_add, hkj.symm, add_assoc] using h34
private lemma exists_steinberg_pivot {N : ℕ} (hN : 3 ≤ N) {i j : Fin N} (hij : i ≠ j) :
    ∃ k : Fin N, IsSteinbergIndexTriple i k j := by
  let c : Fin 3 → Fin N := Fin.castLE hN
  have hc : Function.Injective c := Fin.castLE_injective hN
  by_cases h0 : i ≠ c 0 ∧ c 0 ≠ j
  · exact ⟨c 0, hij, h0.1, h0.2⟩
  · by_cases h1 : i ≠ c 1 ∧ c 1 ≠ j
    · exact ⟨c 1, hij, h1.1, h1.2⟩
    · exact ⟨c 2, hij,
        fun hi2 ↦ if hj0 : j = c 0 then h1 ⟨hi2 ▸ hc.ne (by decide), hj0 ▸ hc.ne (by decide)⟩
          else h0 ⟨hi2 ▸ hc.ne (by decide), Ne.symm hj0⟩,
        fun h2j ↦ if hi0 : i = c 0 then h1 ⟨hi0 ▸ hc.ne (by decide), h2j ▸ hc.ne (by decide)⟩
          else h0 ⟨hi0, h2j ▸ hc.ne (by decide)⟩⟩
/-- Elementary subgroup `E_N(R) ≤ GL (Fin N) R` generated by all elementary transvections. -/
def elementarySubgroup (R : Type u) [CommRing R] (N : ℕ) : Subgroup (GL (Fin N) R) :=
  Subgroup.closure {g | ∃ (i j : Fin N) (hij : i ≠ j) (a : R), g = glTransvection R N i j hij a}
private lemma glTransvection_mem_elementary (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N)
    (hij : i ≠ j) (a : R) : glTransvection R N i j hij a ∈ elementarySubgroup R N :=
  Subgroup.subset_closure ⟨i, j, hij, a, rfl⟩
/-- For `3 ≤ N`, every elementary transvection lies in `[GL_N(R), GL_N(R)]`. -/
theorem glTransvection_mem_commutator_three (R : Type u) [CommRing R] {N : ℕ} (hN : 3 ≤ N)
    (i j : Fin N) (hij : i ≠ j) (a : R) :
    glTransvection R N i j hij a ∈ commutator (GL (Fin N) R) := by
  obtain ⟨k, htri⟩ := exists_steinberg_pivot hN hij
  have hstein := steinberg_commutator_glTransvection R N htri a 1
  rw [mul_one] at hstein
  exact hstein ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
/-- Unconditional vanishing of every elementary transvection in `H_1(GL_N(R), A)` for `3 ≤ N`. -/
theorem degreeOneCycle_glTransvection_zero (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] {N : ℕ} (hN : 3 ≤ N) (i j : Fin N) (hij : i ≠ j) (a : R) (c : A) :
    degreeOneCycleClass (GL (Fin N) R) A (glTransvection R N i j hij a) c = 0 :=
  degreeOneCycleClass_mem_commutator A (glTransvection_mem_commutator_three R hN i j hij a) c
/-- First-coordinate diagonal embedding `u ↦ diag(u, 1, ..., 1)` in `GL (Fin N) R` (`1 ≤ N`). -/
def glFirstDiag (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) : Rˣ →* GL (Fin N) R where
  toFun u := GeneralLinearGroup.rowScale ⟨0, hN⟩ u
  map_one' := Units.ext <| Matrix.ext fun _ _ ↦ by simp [GeneralLinearGroup.rowScale]
  map_mul' u v := Units.ext (rowScale_mul_rowScale (⟨0, hN⟩ : Fin N) u.val v.val).symm
private lemma det_glFirstDiag (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) (u : Rˣ) :
    GeneralLinearGroup.det (glFirstDiag R hN u) = u :=
  Units.ext <| (Matrix.det_diagonal (d := Pi.mulSingle (⟨0, hN⟩ : Fin N) (u : R))).trans <|
    (Finset.prod_eq_single (⟨0, hN⟩ : Fin N)
      (fun _ _ hj ↦ Pi.mulSingle_eq_of_ne (M := fun _ : Fin N ↦ R) hj (u : R))
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans
        (Pi.mulSingle_eq_same (M := fun _ : Fin N ↦ R) (⟨0, hN⟩ : Fin N) (u : R))
private lemma glStabilizeStep_comp_glFirstDiag (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    (glStabilizeStep R N).comp (glFirstDiag R hN) = glFirstDiag R (Nat.le_succ_of_le hN) :=
  MonoidHom.ext fun u ↦ Units.ext <| Matrix.ext fun r s ↦ by
    change (glStabilizeStep R N (glFirstDiag R hN u)).val r s =
      (glFirstDiag R (Nat.le_succ_of_le hN) u).val r s
    simp only [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, glFirstDiag,
      MonoidHom.coe_mk, OneHom.coe_mk, GeneralLinearGroup.rowScale, rowScale, diagonal_apply,
      Pi.mulSingle_apply, Fin.ext_iff]
    split_ifs
    all_goals first | rfl | omega
/-- Single-step stabilization pushforward on untwisted group homology `H_m(GL_N(R), A)`. -/
noncomputable def glStabilizeHomology (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    (N m : ℕ) : UntwistedGroupHomology (GL (Fin N) R) A m →+
      UntwistedGroupHomology (GL (Fin (N + 1)) R) A m :=
  homologyPushforward _ _ (glStabilizeStep R N) A m
/-- Determinant-induced homology pushforward `H_1(GL_N(R), A) →+ H_1(Rˣ, A)`. -/
noncomputable def detHomologyPushforward (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    (N : ℕ) : UntwistedGroupHomology (GL (Fin N) R) A 1 →+ UntwistedGroupHomology Rˣ A 1 :=
  homologyPushforward _ _ GeneralLinearGroup.det A 1
/-- First-entry diagonal section `H_1(Rˣ, A) →+ H_1(GL_N(R), A)` for `1 ≤ N`. -/
noncomputable def firstDiagHomologySection (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    {N : ℕ} (hN : 1 ≤ N) : UntwistedGroupHomology Rˣ A 1 →+
      UntwistedGroupHomology (GL (Fin N) R) A 1 := homologyPushforward _ _ (glFirstDiag R hN) A 1
/-- Determinant homology pushforward commutes with `glStabilizeHomology`. -/
@[scoped simp] theorem detPushforward_comp_stabilize (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] (N : ℕ) : (detHomologyPushforward R A (N + 1)).comp
      (glStabilizeHomology R A N 1) = detHomologyPushforward R A N := by
  rw [detHomologyPushforward, glStabilizeHomology, ← homologyPushforward_comp]
  exact congrArg (fun φ ↦ homologyPushforward _ _ φ A 1) (MonoidHom.ext (det_glStabilizeStep R N))
/-- `firstDiagHomologySection` is a right inverse to `detHomologyPushforward` for all `1 ≤ N`. -/
@[scoped simp] theorem detHomologyPushforward_comp_section (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] {N : ℕ} (hN : 1 ≤ N) : (detHomologyPushforward R A N).comp
      (firstDiagHomologySection R A hN) = AddMonoidHom.id (UntwistedGroupHomology Rˣ A 1) := by
  rw [detHomologyPushforward, firstDiagHomologySection, ← homologyPushforward_comp,
    show GeneralLinearGroup.det.comp (glFirstDiag R hN) = MonoidHom.id Rˣ from
      MonoidHom.ext (det_glFirstDiag R hN), homologyPushforward_id]
/-- Stabilization commutes with `firstDiagHomologySection` for every `N ≥ 1`. -/
theorem glStabilizeHomology_comp_section (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    {N : ℕ} (hN : 1 ≤ N) : (glStabilizeHomology R A N 1).comp (firstDiagHomologySection R A hN) =
      firstDiagHomologySection R A (Nat.le_succ_of_le hN) := by
  rw [glStabilizeHomology, firstDiagHomologySection, ← homologyPushforward_comp,
    glStabilizeStep_comp_glFirstDiag, firstDiagHomologySection]
private def glMonomialSwap (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j) (v : Rˣ) :
    GL (Fin N) R := glTransvection R N i j hij v.val *
      (glTransvection R N j i hij.symm (-(v⁻¹ : Rˣ).val) * glTransvection R N i j hij v.val)
private lemma glMonomialSwap_mem_elementary (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N)
    (hij : i ≠ j) (v : Rˣ) : glMonomialSwap R N i j hij v ∈ elementarySubgroup R N :=
  mul_mem (glTransvection_mem_elementary R N i j hij _)
    (mul_mem (glTransvection_mem_elementary R N j i hij.symm _)
      (glTransvection_mem_elementary R N i j hij _))
private lemma glMonomialSwap_mul_val (R : Type u) [CommRing R] (N : ℕ) (i j : Fin N) (hij : i ≠ j)
    (v : Rˣ) (g : GL (Fin N) R) (s : Fin N) :
    ((glMonomialSwap R N i j hij v * g).val j s = -(v⁻¹ : Rˣ).val * g.val i s) ∧
      ((glMonomialSwap R N i j hij v * g).val i s = v.val * g.val j s) ∧
      (∀ r : Fin N, r ≠ i → r ≠ j → (glMonomialSwap R N i j hij v * g).val r s = g.val r s) := by
  have hcoe : (glMonomialSwap R N i j hij v * g).val = transvection i j v.val *
      (transvection j i (-(v⁻¹ : Rˣ).val) * (transvection i j v.val * g.val)) := by
    simp [glMonomialSwap, glTransvection, Matrix.mul_assoc]
  rw [hcoe]
  refine ⟨?_, ?_, fun r hri hrj ↦ by simp [hri, hrj]⟩
  · simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne i j j s hij.symm]
    linear_combination (-g.val j s) * Units.inv_mul v
  · simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne i j j s hij.symm,
      transvection_mul_apply_of_ne j i i s hij]
    linear_combination (g.val i s + v.val * g.val j s) * (Units.mul_inv v).symm
private lemma euclidean_clear_single_col_entry (R : Type u) [EuclideanDomain R] (n : ℕ) (i : Fin n)
    (g : GL (Fin (n + 1)) R) : ∃ e ∈ elementarySubgroup R (n + 1),
      (e * g).val i.castSucc (Fin.last n) = 0 ∧ ∀ r : Fin (n + 1), r ≠ i.castSucc →
        r ≠ Fin.last n → ∀ s : Fin (n + 1), (e * g).val r s = g.val r s := by
  have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
  let sw := glMonomialSwap R (n + 1) i.castSucc (Fin.last n) hne (-1)
  have hswMem : sw ∈ elementarySubgroup R (n + 1) :=
    glMonomialSwap_mem_elementary R (n + 1) _ _ hne _
  refine (EuclideanDomain.r_wellFounded (R := R)).induction
    (C := fun b ↦ ∀ M : GL (Fin (n + 1)) R, M.val (Fin.last n) (Fin.last n) = b →
      ∃ e ∈ elementarySubgroup R (n + 1), (e * M).val i.castSucc (Fin.last n) = 0 ∧
        ∀ r, r ≠ i.castSucc → r ≠ Fin.last n → ∀ s, (e * M).val r s = M.val r s)
    (g.val (Fin.last n) (Fin.last n)) (fun b ih M hMb ↦ ?_) g rfl
  by_cases ha : M.val i.castSucc (Fin.last n) = 0
  · exact ⟨1, one_mem _, by simpa using ha, fun _ _ _ _ ↦ by simp⟩
  · by_cases hb : b = 0
    · refine ⟨sw, hswMem, ?_, fun r hri hrl s ↦
        (glMonomialSwap_mul_val R (n + 1) i.castSucc (Fin.last n) hne (-1) M s).2.2 r hri hrl⟩
      rw [(glMonomialSwap_mul_val R (n + 1) i.castSucc (Fin.last n) hne (-1) M (Fin.last n)).2.1,
        hMb, hb, mul_zero]
    · let t := glTransvection R (n + 1) i.castSucc (Fin.last n) hne
        (-(M.val i.castSucc (Fin.last n) / b))
      have he₁ : sw * t ∈ elementarySubgroup R (n + 1) :=
        mul_mem hswMem (glTransvection_mem_elementary R (n + 1) _ _ hne _)
      have hmod : ((sw * t) * M).val (Fin.last n) (Fin.last n) =
          M.val i.castSucc (Fin.last n) % b := by
        rw [mul_assoc, (glMonomialSwap_mul_val R (n + 1) _ _ hne (-1) (t * M) (Fin.last n)).1]
        change (-((-1 : Rˣ)⁻¹ : Rˣ).val) * (transvection i.castSucc (Fin.last n)
          (-(M.val i.castSucc (Fin.last n) / b)) * M.val) i.castSucc (Fin.last n) = _
        rw [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_neg, one_mul,
          transvection_mul_apply_same, hMb, EuclideanDomain.mod_eq_sub_mul_div]
        ring
      obtain ⟨e₂, he₂, hzero, hpres⟩ := ih _ (EuclideanDomain.remainder_lt _ hb) ((sw * t) * M) hmod
      refine ⟨e₂ * (sw * t), mul_mem he₂ he₁, by simpa [mul_assoc] using hzero,
        fun r hri hrl s ↦ ?_⟩
      rw [mul_assoc, hpres r hri hrl s, mul_assoc,
        (glMonomialSwap_mul_val R (n + 1) i.castSucc (Fin.last n) hne (-1) (t * M) s).2.2 r hri hrl]
      exact transvection_mul_apply_of_ne i.castSucc (Fin.last n) r s hri _ M.val
private lemma euclidean_clear_last_col (R : Type u) [EuclideanDomain R] (n : ℕ)
    (g : GL (Fin (n + 1)) R) :
    ∃ e ∈ elementarySubgroup R (n + 1), ∀ i : Fin n, (e * g).val i.castSucc (Fin.last n) = 0 := by
  suffices hstep : ∀ k : ℕ, k ≤ n → ∃ e ∈ elementarySubgroup R (n + 1),
      ∀ i : Fin n, i.1 < k → (e * g).val i.castSucc (Fin.last n) = 0 from
    let ⟨e, he, h⟩ := hstep n (le_refl n)
    ⟨e, he, fun i ↦ h i i.2⟩
  intro k hk
  induction k with
  | zero => exact ⟨1, one_mem _, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨e₁, he₁, h₁⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨e₂, he₂, hzero, hpres⟩ := euclidean_clear_single_col_entry R n ⟨k, hk⟩ (e₁ * g)
    refine ⟨e₂ * e₁, mul_mem he₂ he₁, fun i hi ↦ ?_⟩
    rw [mul_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact (hpres i.castSucc (fun h ↦ Nat.ne_of_lt hlt
        (congrArg Fin.val ((Fin.castSucc_injective n) h)))
        (Fin.castSucc_ne_last i) (Fin.last n)).trans (h₁ i hlt)
    · exact (Fin.ext heq : i = ⟨k, hk⟩) ▸ hzero
private lemma unipotent_bottom_row_mem_elementary (R : Type u) [CommRing R] (n : ℕ)
    (u : GL (Fin (n + 1)) R) (htop : ∀ (i : Fin n) (s : Fin (n + 1)),
      u.val i.castSucc s = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc s)
    (hlast : u.val (Fin.last n) (Fin.last n) = 1) : u ∈ elementarySubgroup R (n + 1) := by
  suffices hstep : ∀ k : ℕ, k ≤ n → ∃ e ∈ elementarySubgroup R (n + 1),
      (∀ (i : Fin n) (s : Fin (n + 1)),
        e.val i.castSucc s = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc s) ∧
      e.val (Fin.last n) (Fin.last n) = 1 ∧ (∀ j : Fin n, e.val (Fin.last n) j.castSucc =
        if j.1 < k then u.val (Fin.last n) j.castSucc else 0) by
    obtain ⟨e, he, heTop, heLast, heBot⟩ := hstep n (le_refl n)
    exact (Units.ext <| Matrix.ext fun r s ↦ Fin.lastCases (Fin.lastCases (hlast.trans heLast.symm)
      (fun j ↦ by simpa [j.2] using (heBot j).symm) s)
      (fun i ↦ (htop i s).trans (heTop i s).symm) r : u = e) ▸ he
  intro k hk
  induction k with
  | zero =>
    exact ⟨1, one_mem _, fun _ _ ↦ rfl, by simp, fun j ↦ by simp [(Fin.castSucc_ne_last j).symm]⟩
  | succ k ih =>
    obtain ⟨e, he, heTop, heLast, heBot⟩ := ih (Nat.le_of_succ_le hk)
    let jk : Fin n := ⟨k, hk⟩
    have hne : Fin.last n ≠ jk.castSucc := (Fin.castSucc_ne_last jk).symm
    let cRow : R := u.val (Fin.last n) jk.castSucc
    refine ⟨glTransvection R (n + 1) (Fin.last n) jk.castSucc hne cRow * e,
      mul_mem (glTransvection_mem_elementary R (n + 1) _ _ hne _) he,
      fun i s ↦ ?_, ?_, fun j ↦ ?_⟩
    · change (transvection (Fin.last n) jk.castSucc cRow * e.val) i.castSucc s = _
      rw [transvection_mul_apply_of_ne _ _ _ _ (Fin.castSucc_ne_last i), heTop i s]
    · change (transvection (Fin.last n) jk.castSucc cRow * e.val) (Fin.last n) (Fin.last n) = 1
      rw [transvection_mul_apply_same, heLast, heTop jk (Fin.last n)]
      simp [Fin.castSucc_ne_last jk]
    · change (transvection (Fin.last n) jk.castSucc cRow * e.val) (Fin.last n) j.castSucc = _
      rw [transvection_mul_apply_same, heBot j, heTop jk j.castSucc]
      simp only [Matrix.one_apply, (Fin.castSucc_injective n).eq_iff]
      rcases eq_or_ne jk j with rfl | hjk
      · simp [cRow, jk]
      · simp [hjk, show (j.1 < k + 1) ↔ j.1 < k from
          ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) (fun hv ↦ hjk (Fin.ext hv.symm)),
            Nat.lt_succ_of_lt⟩]
private lemma det_eq_one_of_mem_elementarySubgroup (R : Type u) [CommRing R] (N : ℕ)
    {e : GL (Fin N) R} (he : e ∈ elementarySubgroup R N) : GeneralLinearGroup.det e = 1 := by
  rw [elementarySubgroup] at he
  refine (Subgroup.closure_le GeneralLinearGroup.det.ker).mpr ?_ he
  rintro _ ⟨i, j, hij, a, rfl⟩
  exact det_glTransvection R N i j hij a
private lemma glStabilizeStep_mem_elementarySubgroup (R : Type u) [CommRing R] (N : ℕ)
    {e : GL (Fin N) R} (he : e ∈ elementarySubgroup R N) :
    glStabilizeStep R N e ∈ elementarySubgroup R (N + 1) := by
  rw [elementarySubgroup] at he
  refine (Subgroup.closure_le ((elementarySubgroup R (N + 1)).comap (glStabilizeStep R N))).mpr
    ?_ he
  rintro _ ⟨i, j, hij, a, rfl⟩
  exact show glStabilizeStep R N _ ∈ elementarySubgroup R (N + 1) from
    (glStabilizeStep_glTransvection R N i j hij a).symm ▸
      glTransvection_mem_elementary R (N + 1) _ _ _ a
private lemma upperLeft_mul_eq_one {R : Type u} [CommRing R] {n : ℕ}
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hXY : X * Y = 1)
    (hcol : ∀ i : Fin n, X i.castSucc (Fin.last n) = 0) :
    (of fun i j : Fin n ↦ X i.castSucc j.castSucc) *
      (of fun i j : Fin n ↦ Y i.castSucc j.castSucc) = 1 := Matrix.ext fun i j ↦ by
  have hm := Matrix.ext_iff.mpr hXY i.castSucc j.castSucc
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcol i, zero_mul, add_zero] at hm
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using hm
/-- Over a Euclidean domain, every `g ∈ GL_N(R)` factors as elementary times `glFirstDiag`. -/
theorem euclid_exists_elementary_firstDiag (R : Type u) [EuclideanDomain R] {N : ℕ}
    (hN : 1 ≤ N) (g : GL (Fin N) R) :
    ∃ e ∈ elementarySubgroup R N, g = e * glFirstDiag R hN (GeneralLinearGroup.det g) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · obtain ⟨eL, heL, hcol⟩ := euclidean_clear_last_col R n g
      let g₁ := eL * g
      have huInv : (g₁⁻¹).val (Fin.last n) (Fin.last n) * g₁.val (Fin.last n) (Fin.last n) = 1 := by
        have hmul := Matrix.ext_iff.mpr g₁.inv_val (Fin.last n) (Fin.last n)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply_eq] at hmul
        rwa [Finset.sum_eq_zero fun i _ ↦ by rw [hcol i, mul_zero], zero_add] at hmul
      let u : Rˣ := ⟨g₁.val (Fin.last n) (Fin.last n), (g₁⁻¹).val (Fin.last n) (Fin.last n),
        (mul_comm _ _).trans huInv, huInv⟩
      let c0 : Fin (n + 1) := (⟨0, hn⟩ : Fin n).castSucc
      have hc0 : c0 ≠ Fin.last n := Fin.castSucc_ne_last _
      let w := glMonomialSwap R (n + 1) c0 (Fin.last n) hc0 u *
        glMonomialSwap R (n + 1) c0 (Fin.last n) hc0 (-1)
      have hw : w ∈ elementarySubgroup R (n + 1) := mul_mem
        (glMonomialSwap_mem_elementary R _ c0 _ hc0 u)
        (glMonomialSwap_mem_elementary R _ c0 _ hc0 (-1))
      let g₂ := w * g₁
      have hg₂assoc : g₂ = glMonomialSwap R (n + 1) c0 (Fin.last n) hc0 u *
          (glMonomialSwap R (n + 1) c0 (Fin.last n) hc0 (-1) * g₁) := mul_assoc _ _ _
      have hg₂col : ∀ i : Fin n, g₂.val i.castSucc (Fin.last n) = 0 := fun i ↦ by
        rw [hg₂assoc]
        by_cases hi0 : i.castSucc = c0
        · rw [hi0, (glMonomialSwap_mul_val R (n + 1) c0 _ hc0 u _ _).2.1,
            (glMonomialSwap_mul_val R (n + 1) c0 _ hc0 (-1) g₁ _).1,
            show g₁.val c0 (Fin.last n) = 0 from hcol ⟨0, hn⟩, mul_zero, mul_zero]
        · rw [(glMonomialSwap_mul_val R (n + 1) c0 _ hc0 u _ _).2.2 _ hi0 (Fin.castSucc_ne_last i),
            (glMonomialSwap_mul_val R (n + 1) c0 _ hc0 (-1) g₁ _).2.2 _ hi0
              (Fin.castSucc_ne_last i), hcol i]
      have hg₂diag : g₂.val (Fin.last n) (Fin.last n) = 1 := by
        rw [hg₂assoc, (glMonomialSwap_mul_val R (n + 1) c0 _ hc0 u _ _).1,
          (glMonomialSwap_mul_val R (n + 1) c0 _ hc0 (-1) g₁ _).2.1, Units.val_neg, Units.val_one]
        linear_combination Units.inv_mul u
      have hg₂invCol : ∀ i : Fin n, (g₂⁻¹).val i.castSucc (Fin.last n) = 0 := fun i ↦ by
        have hm := Matrix.ext_iff.mpr g₂.inv_val i.castSucc (Fin.last n)
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂diag, mul_one,
          Finset.sum_eq_zero fun q _ ↦ by rw [hg₂col q, mul_zero], zero_add] at hm
        simpa [Matrix.one_apply, Fin.castSucc_ne_last i] using hm
      let g₀ : GL (Fin n) R :=
        ⟨of fun i j ↦ g₂.val i.castSucc j.castSucc, of fun i j ↦ (g₂⁻¹).val i.castSucc j.castSucc,
          upperLeft_mul_eq_one g₂.val_inv hg₂col, upperLeft_mul_eq_one g₂.inv_val hg₂invCol⟩
      let U := g₂ * (glStabilizeStep R n g₀)⁻¹
      have hUg₀ : U * glStabilizeStep R n g₀ = g₂ := mul_inv_cancel_right g₂ _
      have hUmem : U ∈ elementarySubgroup R (n + 1) := by
        refine unipotent_bottom_row_mem_elementary R n U (fun i s ↦ ?_) ?_
        · refine Fin.lastCases ?_ (fun j ↦ ?_) s
          · have hm := (GeneralLinearGroup.ext_iff _ _).mp hUg₀ i.castSucc (Fin.last n)
            rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂col i] at hm
            simpa [glStabilizeStep_val_castSucc_last, glStabilizeStep_val_last,
              Matrix.one_apply, Fin.castSucc_ne_last i] using hm
          · have htopeq : (of fun p q : Fin n ↦ U.val p.castSucc q.castSucc) * g₀.val = g₀.val :=
              Matrix.ext fun p q ↦ by
                have hpq := (GeneralLinearGroup.ext_iff _ _).mp hUg₀ p.castSucc q.castSucc
                rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc,
                  show (glStabilizeStep R n g₀).val (Fin.last n) q.castSucc = 0 by
                    simp [glStabilizeStep, glTransitionHom, glTransitionMatrix_apply, q.2],
                  mul_zero, add_zero] at hpq
                simpa [g₀, glStabilizeStep_val_castSucc, Matrix.mul_apply] using hpq
            have hUtop1 : (of fun p q : Fin n ↦ U.val p.castSucc q.castSucc) = 1 := by
              rw [← Matrix.mul_one (of fun p q : Fin n ↦ U.val p.castSucc q.castSucc),
                ← g₀.val_inv, ← Matrix.mul_assoc, htopeq, g₀.val_inv]
            simpa [Matrix.one_apply, (Fin.castSucc_injective n).eq_iff] using
              Matrix.ext_iff.mpr hUtop1 i j
        · have hm := (GeneralLinearGroup.ext_iff _ _).mp hUg₀ (Fin.last n) (Fin.last n)
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc, hg₂diag] at hm
          simpa [glStabilizeStep_val_castSucc_last, glStabilizeStep_val_last] using hm
      obtain ⟨e₀, he₀, hg₀eq⟩ := ih hn g₀
      let v : Rˣ := GeneralLinearGroup.det g₀
      let D := glFirstDiag R (Nat.le_succ_of_le hn) v
      have hstab : glStabilizeStep R n g₀ = glStabilizeStep R n e₀ * D :=
        (congrArg _ hg₀eq).trans ((map_mul _ _ _).trans
          (congrArg _ (DFunLike.congr_fun (glStabilizeStep_comp_glFirstDiag R hn) v)))
      let eTot := eL⁻¹ * w⁻¹ * U * glStabilizeStep R n e₀
      have hgForm : g = eTot * D := by
        calc g = eL⁻¹ * (w⁻¹ * (U * glStabilizeStep R n g₀)) := by simp [U, g₂, g₁]
          _ = eL⁻¹ * (w⁻¹ * (U * (glStabilizeStep R n e₀ * D))) := by rw [hstab]
          _ = eTot * D := by simp [eTot, mul_assoc]
      have heTot : eTot ∈ elementarySubgroup R (n + 1) :=
        mul_mem (mul_mem (mul_mem (inv_mem heL) (inv_mem hw)) hUmem)
          (glStabilizeStep_mem_elementarySubgroup R n he₀)
      have hvDet : v = GeneralLinearGroup.det g := by
        simpa [D, det_eq_one_of_mem_elementarySubgroup R (n + 1) heTot, det_glFirstDiag] using
          (congrArg GeneralLinearGroup.det hgForm).symm
      exact ⟨eTot, heTot, hvDet ▸ hgForm⟩
    · obtain rfl : n = 0 := by omega
      refine ⟨1, one_mem _, ?_⟩
      rw [one_mul]
      refine Units.ext <| Matrix.ext fun i j ↦ ?_
      rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.2),
        show j = 0 from Fin.ext (Nat.lt_one_iff.mp j.2)]
      change g.val 0 0 = diagonal (Pi.mulSingle 0 (GeneralLinearGroup.det g).val) 0 0
      simp [GeneralLinearGroup.det]
/-- Over a Euclidean domain `R` (`1 ≤ N`), `elementarySubgroup R N` coincides with `ker det`. -/
theorem euclid_mem_elementary_iff_det_one (R : Type u) [EuclideanDomain R] {N : ℕ}
    (hN : 1 ≤ N) (g : GL (Fin N) R) :
    g ∈ elementarySubgroup R N ↔ GeneralLinearGroup.det g = 1 := by
  refine ⟨det_eq_one_of_mem_elementarySubgroup R N, fun hdet ↦ ?_⟩
  obtain ⟨e, he, hgeq⟩ := euclid_exists_elementary_firstDiag R hN g
  rwa [hgeq, hdet, map_one, mul_one]
/-- Over any Euclidean domain `R` (`3 ≤ N`), `detHomologyPushforward R A N` is bijective. -/
theorem euclid_detPushforward_bijective (R : Type u) (A : Type v) [EuclideanDomain R]
    [AddCommGroup A] {N : ℕ} (hN : 3 ≤ N) : Function.Bijective (detHomologyPushforward R A N) := by
  have hleft : (firstDiagHomologySection R A (show 1 ≤ N by omega)).comp
      (detHomologyPushforward R A N) = AddMonoidHom.id _ :=
    degreeOneHomology_hom_ext _ _ _ fun g a ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, detHomologyPushforward,
        firstDiagHomologySection, homologyPushforward_degreeOneCycleClass]
      obtain ⟨e, he, hgeq⟩ := euclid_exists_elementary_firstDiag R (by omega) g
      have heComm : e ∈ commutator (GL (Fin N) R) := by
        rw [elementarySubgroup] at he
        refine (Subgroup.closure_le (commutator (GL (Fin N) R))).mpr ?_ he
        rintro _ ⟨i, j, hij, s, rfl⟩
        exact glTransvection_mem_commutator_three R hN i j hij s
      conv_rhs => rw [hgeq]
      rw [degreeOneCycleClass_mul, degreeOneCycleClass_mem_commutator A heComm a, zero_add]
  exact (AddMonoidHom.toAddEquiv (detHomologyPushforward R A N)
    (firstDiagHomologySection R A (by omega)) hleft
    (detHomologyPushforward_comp_section R A (by omega))).bijective
/-- Over a Euclidean domain `R` (`3 ≤ N`), `detHomologyPushforward` is an additive equivalence. -/
noncomputable def euclideanDetHomologyEquiv (R : Type u) (A : Type v) [EuclideanDomain R]
    [AddCommGroup A] {N : ℕ} (hN : 3 ≤ N) :
    UntwistedGroupHomology (GL (Fin N) R) A 1 ≃+ UntwistedGroupHomology Rˣ A 1 :=
  AddEquiv.ofBijective _ (euclid_detPushforward_bijective R A hN)
/-- Over any Euclidean domain `R`, `glStabilizeHomology R A N 1` is surjective for `2 ≤ N`. -/
theorem euclid_glStabilize_surjective_two (R : Type u) (A : Type v)
    [EuclideanDomain R] [AddCommGroup A] {N : ℕ} (hN : 2 ≤ N) :
    Function.Surjective (glStabilizeHomology R A N 1) := fun y ↦ by
  let eSucc := euclideanDetHomologyEquiv R A (show 3 ≤ N + 1 by omega)
  refine ⟨firstDiagHomologySection R A (by omega) (detHomologyPushforward R A (N + 1) y), ?_⟩
  rw [show glStabilizeHomology R A N 1 (firstDiagHomologySection R A (by omega) _) =
    firstDiagHomologySection R A (by omega) (detHomologyPushforward R A (N + 1) y) from
      DFunLike.congr_fun (glStabilizeHomology_comp_section R A (by omega)) _]
  exact eSucc.injective (DFunLike.congr_fun (detHomologyPushforward_comp_section R A (by omega)) _)
/-- Over any Euclidean domain `R`, `glStabilizeHomology R A N 1` is bijective for `3 ≤ N`. -/
theorem euclid_glStabilize_bijective_three (R : Type u) (A : Type v)
    [EuclideanDomain R] [AddCommGroup A] {N : ℕ} (hN : 3 ≤ N) :
    Function.Bijective (glStabilizeHomology R A N 1) := by
  let eN := euclideanDetHomologyEquiv R A hN
  let eSucc := euclideanDetHomologyEquiv R A (show 3 ≤ N + 1 by omega)
  have heq : (glStabilizeHomology R A N 1 : _ → _) = eSucc.symm ∘ eN := funext fun x ↦
    eSucc.injective (by simp [show eSucc (glStabilizeHomology R A N 1 x) = eN x from
      DFunLike.congr_fun (detPushforward_comp_stabilize R A N) x])
  exact heq ▸ eSucc.symm.bijective.comp eN.bijective
end SteinbergAndEuclideanDegreeOne
section VanDerKallenSlopeConeAndChern
/-- Van der Kallen surjectivity threshold `2 * m + d - 1` for Krull dimension `d` and degree `m`. -/
def vanDerKallenSurjBound (d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => 2 * k + d + 1
/-- Van der Kallen isomorphism threshold `2 * m + d` for Krull dimension `d` and degree `m`. -/
def vanDerKallenIsoBound (d m : ℕ) : ℕ := 2 * m + d
/-- Surjectivity stability range predicate `1 ≤ m ∧ vanDerKallenSurjBound d m ≤ N`. -/
def IsInVanDerKallenSurjRange (d m N : ℕ) : Prop := 1 ≤ m ∧ vanDerKallenSurjBound d m ≤ N
/-- Isomorphism stability range predicate `1 ≤ m ∧ 2 * m + d ≤ N`. -/
def IsInVanDerKallenIsoRange (d m N : ℕ) : Prop := 1 ≤ m ∧ vanDerKallenIsoBound d m ≤ N
/-- For `1 ≤ m`, `vanDerKallenSurjBound d m + 1` equals `vanDerKallenIsoBound d m`. -/
theorem vanDerKallenSurjBound_add_one {d m : ℕ} (hm : 1 ≤ m) :
    vanDerKallenSurjBound d m + 1 = vanDerKallenIsoBound d m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  simp only [vanDerKallenSurjBound, vanDerKallenIsoBound]
  omega
/-- Total degree-`n` chain group `∏_{p=0}^n D_{p, n-p}` of a first-quadrant bicomplex `D`. -/
def TotalChain (D : ℕ → ℕ → Type u) (n : ℕ) : Type u :=
  ∀ p : Fin (n + 1), D p.1 (n - p.1)
/-- Additive commutative group structure on `TotalChain D n`. -/
scoped instance instAddCommGroupTotalChain (D : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (D p q)]
    (n : ℕ) : AddCommGroup (TotalChain D n) := Pi.addCommGroup
/-- Column filtration `F_K TotalChain D n` supported in horizontal degrees `p ≤ K`. -/
def columnFiltration (D : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (D p q)] (K n : ℕ) :
    AddSubgroup (TotalChain D n) where
  carrier := {c | ∀ p : Fin (n + 1), K < p.1 → c p = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' hx hy p hp := (congrArg₂ (· + ·) (hx p hp) (hy p hp)).trans (add_zero 0)
  neg_mem' hx p hp := (congrArg Neg.neg (hx p hp)).trans neg_zero
/-- Monotonicity and exhaustiveness of the bicomplex column filtration on `TotalChain D n`. -/
theorem columnFiltration_mono_and_exhausts (D : ℕ → ℕ → Type u) [∀ p q, AddCommGroup (D p q)]
    {K₁ K₂ n : ℕ} (hK : K₁ ≤ K₂) (hn : n ≤ K₂) :
    columnFiltration D K₁ n ≤ columnFiltration D K₂ n ∧
      ∀ c : TotalChain D n, c ∈ columnFiltration D K₂ n :=
  ⟨fun c hc p hp ↦ hc p (Nat.lt_of_le_of_lt hK hp), fun _ _ hp ↦ absurd hp (not_lt.mpr (by omega))⟩
/-- Desuspended algebraic mapping-cone chain group `BarChain G A m × BarChain H A (m + 1)`. -/
def ConeChain (G : Type u) (H : Type w) (A : Type v) [AddCommGroup A] (m : ℕ) :
    Type (max u w v) := BarChain G A m × BarChain H A (m + 1)
/-- Additive commutative group structure on `ConeChain G H A m`. -/
noncomputable scoped instance instAddCommGroupConeChain (G : Type u) (H : Type w) (A : Type v)
    [AddCommGroup A] (m : ℕ) : AddCommGroup (ConeChain G H A m) := Prod.instAddCommGroup
/-- Mapping-cone differential `(x, y) ↦ (-∂_m^G x, ∂_{m+1}^H y + f_* x)`. -/
noncomputable def coneBoundary (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) : ConeChain G H A (m + 1) →+ ConeChain G H A m :=
  (-(barBoundary G A m).comp (AddMonoidHom.fst _ _)).prod
    ((barBoundary H A (m + 1)).comp (AddMonoidHom.snd _ _) +
      (barChainMap G H f A (m + 1)).comp (AddMonoidHom.fst _ _))
/-- Degree-zero cone augmentation `(x, y) ↦ ∂_0^H y + f_* x` into `BarChain H A 0`. -/
noncomputable def coneAugmentation (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] : ConeChain G H A 0 →+ BarChain H A 0 :=
  (barBoundary H A 0).comp (AddMonoidHom.snd _ _) +
    (barChainMap G H f A 0).comp (AddMonoidHom.fst _ _)
/-- Mapping-cone differential and augmentation satisfy `∂_m ∘ ∂_{m+1} = 0` and `ε ∘ ∂_0 = 0`. -/
theorem coneBoundary_comp_coneBoundary (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) :
    (coneBoundary G H f A m).comp (coneBoundary G H f A (m + 1)) = 0 ∧
      ∀ xy : ConeChain G H A 1, coneAugmentation G H f A (coneBoundary G H f A 0 xy) = 0 := by
  refine ⟨AddMonoidHom.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_, fun ⟨x, y⟩ ↦ ?_⟩
  · change -barBoundary G A m (-barBoundary G A (m + 1) x) = 0
    simpa using DFunLike.congr_fun (barBoundary_comp_barBoundary G A m) x
  · change barBoundary H A (m + 1) (barBoundary H A (m + 2) y + barChainMap G H f A (m + 2) x) +
      barChainMap G H f A (m + 1) (-barBoundary G A (m + 1) x) = 0
    rw [map_add, show barBoundary H A (m + 1) (barBoundary H A (m + 2) y) = 0 from
      DFunLike.congr_fun (barBoundary_comp_barBoundary H A (m + 1)) y, zero_add, map_neg,
      show barBoundary H A (m + 1) (barChainMap G H f A (m + 2) x) =
        barChainMap G H f A (m + 1) (barBoundary G A (m + 1) x) from
        DFunLike.congr_fun (barChainMap_comm_boundary G H f A (m + 1)) x, add_neg_cancel]
  · change barBoundary H A 0 (barBoundary H A 1 y + barChainMap G H f A 1 x) +
      barChainMap G H f A 0 (-barBoundary G A 0 x) = 0
    simp
/-- Cycles of the mapping cone (`ker coneAugmentation` at `0`, `ker coneBoundary k` at `k + 1`). -/
noncomputable def ConeCycles (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] : (m : ℕ) → AddSubgroup (ConeChain G H A m)
  | 0 => (coneAugmentation G H f A).ker
  | k + 1 => (coneBoundary G H f A k).ker
/-- Boundaries `range (coneBoundary G H f A m)` of the mapping cone. -/
noncomputable def ConeBoundaries (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) : AddSubgroup (ConeChain G H A m) :=
  (coneBoundary G H f A m).range
/-- Every mapping-cone boundary is a mapping-cone cycle. -/
theorem coneBoundaries_le_coneCycles (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) : ConeBoundaries G H f A m ≤ ConeCycles G H f A m :=
  match m with
  | 0 => fun _ ⟨w, hw⟩ ↦ hw ▸ (coneBoundary_comp_coneBoundary G H f A 0).2 w
  | k + 1 => fun _ ⟨w, hw⟩ ↦
      hw ▸ DFunLike.congr_fun (coneBoundary_comp_coneBoundary G H f A k).1 w
/-- Relative mapping-cone homology group `H_m(Cone(f), A)` of a group homomorphism. -/
def ConeHomology (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H) (A : Type v)
    [AddCommGroup A] (m : ℕ) : Type (max u w v) :=
  ConeCycles G H f A m ⧸ (ConeBoundaries G H f A m).comap (ConeCycles G H f A m).subtype
/-- Additive commutative group structure on `ConeHomology G H f A m`. -/
noncomputable scoped instance instAddCommGroupConeHomology (G : Type u) (H : Type w) [Group G]
    [Group H] (f : G →* H) (A : Type v) [AddCommGroup A] (m : ℕ) :
    AddCommGroup (ConeHomology G H f A m) := QuotientAddGroup.Quotient.addCommGroup _
/-- Connecting homomorphism `δ_m : ConeHomology G H f A m →+ UntwistedGroupHomology G A m`. -/
noncomputable def coneConnectingHom (G : Type u) (H : Type w) [Group G] [Group H] (f : G →* H)
    (A : Type v) [AddCommGroup A] (m : ℕ) :
    ConeHomology G H f A m →+ UntwistedGroupHomology G A m :=
  QuotientAddGroup.map _ _
    { toFun := fun z ↦ ⟨z.1.1, match m, z with
        | 0, _ => trivial
        | k + 1, ⟨xy, hz⟩ =>
          neg_eq_zero.mp (congrArg Prod.fst (show coneBoundary G H f A k xy = 0 from hz))⟩
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ ⟨⟨x, _⟩, hxy⟩ ↦ ⟨-x, (map_neg (barBoundary G A m) x).trans (congrArg Prod.fst hxy)⟩)
/-- Vanishing of `ConeHomology G H f A m` forces `homologyPushforward G H f A m` to be injective. -/
theorem pushforward_injective_of_cone_zero (G : Type u) (H : Type w) [Group G]
    [Group H] (f : G →* H) (A : Type v) [AddCommGroup A] (m : ℕ)
    (hvan : ∀ z : ConeHomology G H f A m, z = 0) :
    Function.Injective (homologyPushforward G H f A m) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨x, hx⟩ hfx
  rcases (homologyClassMk_eq_zero_iff _).mp ((homologyPushforward_mk f A m ⟨x, hx⟩).symm.trans hfx)
    with ⟨y, hy⟩
  have hmem : (x, -y) ∈ ConeCycles G H f A m := by
    cases m with
    | zero =>
      change barBoundary H A 0 (-y) + barChainMap G H f A 0 x = 0
      rw [map_neg, show barBoundary H A 0 y = barChainMap G H f A 0 x from hy, neg_add_cancel]
    | succ k =>
      refine Prod.ext (neg_eq_zero.mpr (show barBoundary G A k x = 0 from hx)) ?_
      change barBoundary H A (k + 1) (-y) + barChainMap G H f A (k + 1) x = 0
      rw [map_neg, show barBoundary H A (k + 1) y = _ from hy, neg_add_cancel]
  let cz : ConeHomology G H f A m := QuotientAddGroup.mk' _ ⟨(x, -y), hmem⟩
  exact (show coneConnectingHom G H f A m cz = 0 by rw [hvan cz, map_zero])
/-- Surjectivity of `homologyPushforward` at `k + 1` is equivalent to injectivity of `δ_k`. -/
theorem pushforward_surj_iff_coneHom_inj (G : Type u) (H : Type w)
    [Group G] [Group H] (f : G →* H) (A : Type v) [AddCommGroup A] (k : ℕ) :
    Function.Surjective (homologyPushforward G H f A (k + 1)) ↔
      Function.Injective (coneConnectingHom G H f A k) := by
  let subN := (ConeBoundaries G H f A k).comap (ConeCycles G H f A k).subtype
  rw [injective_iff_map_eq_zero]
  refine ⟨fun hsurj z ↦ ?_, fun hinj y ↦ ?_⟩
  · refine QuotientAddGroup.induction_on z fun ⟨⟨x, w⟩, hxw⟩ hconn ↦ ?_
    rcases (homologyClassMk_eq_zero_iff _).mp hconn with ⟨u, rfl⟩
    have hwCycle : w + barChainMap G H f A (k + 1) u ∈ BarCycles H A (k + 1) := by
      cases k with
      | zero => exact DFunLike.congr_fun (barBoundary_zero_eq_zero H A) _
      | succ r =>
        change barBoundary H A (r + 1) (w + barChainMap G H f A (r + 2) u) = 0
        rw [map_add, show barBoundary H A (r + 1) (barChainMap G H f A (r + 2) u) = _ from
          DFunLike.congr_fun (barChainMap_comm_boundary G H f A (r + 1)) u]
        exact congrArg Prod.snd hxw
    obtain ⟨q, hq⟩ := hsurj
      (homologyClassMk H A (k + 1) ⟨w + barChainMap G H f A (k + 1) u, hwCycle⟩)
    refine QuotientAddGroup.induction_on q (fun ⟨v, hv⟩ hqv ↦ ?_) hq
    rcases (homologyClassMk_eq_iff _ _).mp
      ((homologyPushforward_mk f A (k + 1) ⟨v, hv⟩).symm.trans hqv) with ⟨s, hs⟩
    let elem1 : ConeCycles G H f A k := ⟨((barBoundary G A k u, w) : ConeChain G H A k), hxw⟩
    refine (@QuotientAddGroup.eq_zero_iff (ConeCycles G H f A k) _ subN _ elem1).mpr
      ⟨(v - u, s), Prod.ext ?_ ?_⟩
    · change -barBoundary G A k (v - u) = barBoundary G A k u
      rw [map_sub, show barBoundary G A k v = 0 from hv, zero_sub, neg_neg]
    · change barBoundary H A (k + 1) s + barChainMap G H f A (k + 1) (v - u) = w
      rw [map_sub, show barBoundary H A (k + 1) s =
        -barChainMap G H f A (k + 1) v + (w + barChainMap G H f A (k + 1) u) from hs]
      abel
  · refine QuotientAddGroup.induction_on y fun ⟨w, hw⟩ ↦ ?_
    have h0w : ((0 : BarChain G A k), w) ∈ ConeCycles G H f A k := by
      cases k with
      | zero =>
        change barBoundary H A 0 w + barChainMap G H f A 0 0 = 0
        simp
      | succ r =>
        refine Prod.ext (neg_eq_zero.mpr (map_zero (barBoundary G A r))) ?_
        change barBoundary H A (r + 1) w + barChainMap G H f A (r + 1) 0 = 0
        rw [show barBoundary H A (r + 1) w = 0 from hw, map_zero, add_zero]
    let elem0 : ConeCycles G H f A k := ⟨((0, w) : ConeChain G H A k), h0w⟩
    have hzero0 := hinj (QuotientAddGroup.mk' subN elem0) (map_zero (QuotientAddGroup.mk' _))
    rcases (@QuotientAddGroup.eq_zero_iff (ConeCycles G H f A k) _ subN _ elem0).mp hzero0 with
      ⟨⟨x, s⟩, hxs⟩
    have hxCycle : x ∈ BarCycles G A (k + 1) := neg_eq_zero.mp (congrArg Prod.fst hxs)
    refine ⟨homologyClassMk G A (k + 1) ⟨x, hxCycle⟩,
      (homologyPushforward_mk f A (k + 1) ⟨x, hxCycle⟩).trans
        ((homologyClassMk_eq_iff _ _).mpr ⟨s, ?_⟩)⟩
    change barBoundary H A (k + 1) s = -barChainMap G H f A (k + 1) x + w
    rw [← show barBoundary H A (k + 1) s + barChainMap G H f A (k + 1) x = w from
      congrArg Prod.snd hxs]
    abel
/-- Homological stability predicate above rank `N₀` in degree `m`. -/
def IsHomologyStableAbove (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] (m N₀ : ℕ) :
    Prop := (∀ N : ℕ, N₀ ≤ N + 1 → Function.Surjective (glStabilizeHomology R A N m)) ∧
      (∀ N : ℕ, N₀ ≤ N → Function.Bijective (glStabilizeHomology R A N m))
/-- Cone-homology vanishing in the van der Kallen range implies `IsHomologyStableAbove`. -/
theorem isStableAbove_of_cone_vanishing (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] (d k : ℕ)
    (hsurjCone : ∀ N : ℕ, vanDerKallenSurjBound d (k + 1) ≤ N →
      Function.Injective (coneConnectingHom _ _ (glStabilizeStep R N) A k))
    (hisoCone : ∀ N : ℕ, vanDerKallenIsoBound d (k + 1) ≤ N →
      ∀ z : ConeHomology _ _ (glStabilizeStep R N) A (k + 1), z = 0) :
    IsHomologyStableAbove R A (k + 1) (vanDerKallenIsoBound d (k + 1)) := by
  have hbound := vanDerKallenSurjBound_add_one (d := d) (Nat.le_add_left 1 k)
  have hsurj : ∀ N : ℕ, vanDerKallenIsoBound d (k + 1) ≤ N + 1 →
      Function.Surjective (glStabilizeHomology R A N (k + 1)) := fun N hN ↦
    (pushforward_surj_iff_coneHom_inj _ _
      (glStabilizeStep R N) A k).mpr (hsurjCone N (by omega))
  exact ⟨hsurj, fun N hN ↦
    ⟨pushforward_injective_of_cone_zero _ _ (glStabilizeStep R N) A (k + 1)
      (hisoCone N hN), hsurj N (Nat.le_succ_of_le hN)⟩⟩
/-- Unconditional degree-one homology stability above `N₀ = 3` over any Euclidean domain `R`. -/
theorem isStableAbove_euclid_degree_one (R : Type u) (A : Type v) [EuclideanDomain R]
    [AddCommGroup A] : IsHomologyStableAbove R A 1 3 :=
  ⟨fun _ hN ↦ euclid_glStabilize_surjective_two R A (by omega),
    fun _ hN ↦ euclid_glStabilize_bijective_three R A hN⟩
/-- Directed transition maps `H_m(GL_N(R), A) →+ H_m(GL_M(R), A)` for `N ≤ M`. -/
noncomputable def glHomologyTransition (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    (m N M : ℕ) (hNM : N ≤ M) :
    UntwistedGroupHomology (GL (Fin N) R) A m →+ UntwistedGroupHomology (GL (Fin M) R) A m :=
  homologyPushforward _ _ (glTransitionHom R hNM) A m
private lemma glHomologyTransition_comp (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    (m : ℕ) {N M K : ℕ} (hNM : N ≤ M) (hMK : M ≤ K) :
    (glHomologyTransition R A m M K hMK).comp (glHomologyTransition R A m N M hNM) =
      glHomologyTransition R A m N K (hNM.trans hMK) := by
  rw [glHomologyTransition, glHomologyTransition, ← homologyPushforward_comp,
    glTransitionHom_comp, glHomologyTransition]
/-- `DirectedSystem` instance on `N ↦ H_m(GL_N(R), A)` along `glHomologyTransition`. -/
scoped instance instDirectedSystemGlHomology (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] (m : ℕ) : DirectedSystem (fun N ↦ UntwistedGroupHomology (GL (Fin N) R) A m)
      (fun i j h ↦ glHomologyTransition R A m i j h) where
  map_self _ _ := by simp [glHomologyTransition]
  map_map {_ _ _} hij hjk x := DFunLike.congr_fun (glHomologyTransition_comp R A m hij hjk) x
/-- Stabilized general linear group homology colimit `lim_{→ M} H_m(GL_M(R), A)`. -/
def StableGLHomology (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] (m : ℕ) :
    Type (max u v) := AddCommGroup.DirectLimit (fun N ↦ UntwistedGroupHomology (GL (Fin N) R) A m)
      (glHomologyTransition R A m)
/-- Additive commutative group structure on `StableGLHomology R A m`. -/
noncomputable scoped instance instAddCommGroupStableGLHomology (R : Type u) (A : Type v)
    [CommRing R] [AddCommGroup A] (m : ℕ) : AddCommGroup (StableGLHomology R A m) :=
  AddCommGroup.DirectLimit.addCommGroup _ _
/-- Canonical colimit insertion `H_m(GL_N(R), A) →+ StableGLHomology R A m`. -/
noncomputable def stableGLHomologyOf (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    (m N : ℕ) : UntwistedGroupHomology (GL (Fin N) R) A m →+ StableGLHomology R A m :=
  AddCommGroup.DirectLimit.of _ (glHomologyTransition R A m) N
/-- Multi-step homological stability: `glHomologyTransition` is bijective for `N₀ ≤ N ≤ M`. -/
theorem glTransition_bijective_of_stable (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] {m N₀ N M : ℕ} (hstab : IsHomologyStableAbove R A m N₀) (hN₀ : N₀ ≤ N)
    (hNM : N ≤ M) : Function.Bijective (glHomologyTransition R A m N M hNM) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction k with
  | zero => simpa [glHomologyTransition] using Function.bijective_id
  | succ k ih =>
    rw [← glHomologyTransition_comp R A m (Nat.le_add_right N k)
      (show N + k ≤ N + (k + 1) by omega)]
    exact (hstab.2 (N + k) (by omega)).comp (ih (Nat.le_add_right N k))
/-- Multi-step homology isomorphism `H_m(GL_N(R), A) ≃+ H_m(GL_M(R), A)` for `N₀ ≤ N ≤ M`. -/
noncomputable def multiStepStabilityEquiv (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    {m N₀ N M : ℕ} (hstab : IsHomologyStableAbove R A m N₀) (hN₀ : N₀ ≤ N) (hNM : N ≤ M) :
    UntwistedGroupHomology (GL (Fin N) R) A m ≃+ UntwistedGroupHomology (GL (Fin M) R) A m :=
  AddEquiv.ofBijective _ (glTransition_bijective_of_stable R A hstab hN₀ hNM)
/-- Canonical colimit isomorphism `H_m(GL_N(R), A) ≃+ StableGLHomology R A m` for `N₀ ≤ N`. -/
noncomputable def colimitStabilityEquiv (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    {m N₀ N : ℕ} (hstab : IsHomologyStableAbove R A m N₀) (hN₀ : N₀ ≤ N) :
    UntwistedGroupHomology (GL (Fin N) R) A m ≃+ StableGLHomology R A m := by
  let Gsys := fun K ↦ UntwistedGroupHomology (GL (Fin K) R) A m
  let fsys := glHomologyTransition R A m
  refine AddEquiv.ofBijective (stableGLHomologyOf R A m N) ⟨?_, fun z ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨M, hNM, hfx⟩ := AddCommGroup.DirectLimit.of.zero_exact (G := Gsys) (f := fsys) N x hx
    exact (glTransition_bijective_of_stable R A hstab hN₀ hNM).1
      (hfx.trans (map_zero _).symm)
  · refine AddCommGroup.DirectLimit.induction_on (G := Gsys) (f := fsys) z fun M y ↦ ?_
    by_cases hMN : M ≤ N
    · exact ⟨fsys M N hMN y, AddCommGroup.DirectLimit.of_f (G := Gsys) (f := fsys) hMN y⟩
    · have hNM : N ≤ M := Nat.le_of_not_ge hMN
      obtain ⟨x, rfl⟩ := (glTransition_bijective_of_stable R A hstab hN₀ hNM).2 y
      exact ⟨x, (AddCommGroup.DirectLimit.of_f (G := Gsys) (f := fsys) hNM x).symm⟩
/-- Unconditional colimit equivalence `H_1(GL_3(R), A) ≃+ StableGLHomology R A 1` over `R`. -/
noncomputable def euclideanDegOneColimitEquiv (R : Type u) (A : Type v) [EuclideanDomain R]
    [AddCommGroup A] : UntwistedGroupHomology (GL (Fin 3) R) A 1 ≃+ StableGLHomology R A 1 :=
  colimitStabilityEquiv R A (isStableAbove_euclid_degree_one R A) (le_refl 3)
/-- Induced colimit homomorphism `StableGLHomology R A m →+ E` from a compatible family `c`. -/
noncomputable def colimitCharacteristicLift (R : Type u) (A : Type v) (E : Type w) [CommRing R]
    [AddCommGroup A] [AddCommGroup E] {m : ℕ}
    (c : ∀ M : ℕ, UntwistedGroupHomology (GL (Fin M) R) A m →+ E)
    (hc : ∀ M : ℕ, (c (M + 1)).comp (glStabilizeHomology R A M m) = c M) :
    StableGLHomology R A m →+ E :=
  AddCommGroup.DirectLimit.lift (fun M ↦ UntwistedGroupHomology (GL (Fin M) R) A m)
    (glHomologyTransition R A m) E c (fun N M hNM x ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
      induction k with
      | zero => simp [glHomologyTransition]
      | succ k ih =>
        have hcomp : (glStabilizeHomology R A (N + k) m).comp
            (glHomologyTransition R A m N (N + k) (Nat.le_add_right N k)) =
            glHomologyTransition R A m N (N + (k + 1)) hNM :=
          glHomologyTransition_comp R A m (Nat.le_add_right N k) (Nat.le_succ (N + k))
        rw [← hcomp, AddMonoidHom.comp_apply]
        exact (DFunLike.congr_fun (hc (N + k)) _).trans (ih (Nat.le_add_right N k)))
/-- Finite-matrix factorization of degree-`m` Chern classes over `𝓞 F` through `GL_{2m+1}(𝓞 F)`. -/
theorem etaleChern_finiteMat_factorization (F : Type u) [Field F] (K : Type v)
    (E : Type w) [AddCommGroup K] [AddCommGroup E] (ℓ ν m : ℕ) [Fact (Nat.Prime ℓ)] (hν : 1 ≤ ν)
    (hstab : IsHomologyStableAbove (𝓞 F) (ZMod (ℓ ^ ν)) m (2 * m + 1))
    (c : ∀ M : ℕ, UntwistedGroupHomology (GL (Fin M) (𝓞 F)) (ZMod (ℓ ^ ν)) m →+ E)
    (hc : ∀ M : ℕ, (c (M + 1)).comp (glStabilizeHomology (𝓞 F) (ZMod (ℓ ^ ν)) M m) = c M)
    (hurewicz : K →+ StableGLHomology (𝓞 F) (ZMod (ℓ ^ ν)) m) :
    Nontrivial (ZMod (ℓ ^ ν)) ∧
      ((colimitCharacteristicLift _ _ E c hc).comp hurewicz = (c (2 * m + 1)).comp
        ((colimitStabilityEquiv _ _ hstab (le_refl (2 * m + 1))).symm.toAddMonoidHom.comp
          hurewicz)) ∧
      (∀ M : ℕ, (hM : 2 * m + 1 ≤ M) → c M = (c (2 * m + 1)).comp
        (multiStepStabilityEquiv _ _ hstab (le_refl (2 * m + 1)) hM).symm.toAddMonoidHom) ∧
      (∀ cFin : UntwistedGroupHomology (GL (Fin (2 * m + 1)) (𝓞 F)) (ZMod (ℓ ^ ν)) m →+ E,
        cFin.comp (colimitStabilityEquiv _ _ hstab (le_refl (2 * m + 1))).symm.toAddMonoidHom =
          colimitCharacteristicLift _ _ E c hc → cFin = c (2 * m + 1)) := by
  let Gsys := fun K ↦ UntwistedGroupHomology (GL (Fin K) (𝓞 F)) (ZMod (ℓ ^ ν)) m
  let fsys := glHomologyTransition (𝓞 F) (ZMod (ℓ ^ ν)) m
  let eColim := colimitStabilityEquiv _ _ hstab (le_refl (2 * m + 1))
  have hliftOf (M : ℕ) : (colimitCharacteristicLift _ _ E c hc).comp
      (stableGLHomologyOf (𝓞 F) (ZMod (ℓ ^ ν)) m M) = c M := AddMonoidHom.ext fun x ↦ by
    rw [AddMonoidHom.comp_apply, colimitCharacteristicLift, stableGLHomologyOf]
    exact AddCommGroup.DirectLimit.lift_of (G := Gsys) (f := fsys) E c _ M x
  have hcolimEq : colimitCharacteristicLift _ _ E c hc =
      (c (2 * m + 1)).comp eColim.symm.toAddMonoidHom := AddMonoidHom.ext fun z ↦ by
    conv_lhs => rw [← eColim.apply_symm_apply z]
    exact DFunLike.congr_fun (hliftOf (2 * m + 1)) (eColim.symm z)
  refine ⟨ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ (Fact.out : Nat.Prime ℓ).one_lt
      (Nat.ne_of_gt hν))), by rw [hcolimEq, AddMonoidHom.comp_assoc],
    fun M hM ↦ AddMonoidHom.ext fun y ↦ ?_, fun cFin hcFin ↦ AddMonoidHom.ext fun x ↦ ?_⟩
  · let eStep := multiStepStabilityEquiv _ _ hstab (le_refl (2 * m + 1)) hM
    have hof : stableGLHomologyOf _ _ m M y =
        stableGLHomologyOf _ _ m (2 * m + 1) (eStep.symm y) := by
      conv_lhs => rw [← eStep.apply_symm_apply y]
      exact AddCommGroup.DirectLimit.of_f (G := Gsys) (f := fsys) hM (eStep.symm y)
    exact (DFunLike.congr_fun (hliftOf M) y).symm.trans ((congrArg
      (colimitCharacteristicLift _ _ E c hc) hof).trans (DFunLike.congr_fun (hliftOf _) _))
  · have hx := DFunLike.congr_fun hcFin (eColim x)
    have hsymm : (colimitStabilityEquiv _ _ hstab (le_refl (2 * m + 1))).symm (eColim x) = x :=
      eColim.symm_apply_apply x
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, hsymm] at hx
    exact hx.trans (DFunLike.congr_fun (hliftOf (2 * m + 1)) x)
/-- Degree-one determinant Chern class vanishing and unique factorization through `GL_3(𝓞 F)`. -/
theorem ringOfInt_degreeOne_detChern_props (F : Type u) [Field F]
    (E : Type w) [AddCommGroup E] (ℓ ν : ℕ) [Fact (Nat.Prime ℓ)] (hν : 1 ≤ ν) {M : ℕ}
    (hM : 3 ≤ M) (i j : Fin M) (hij : i ≠ j) (a : 𝓞 F) (z : ZMod (ℓ ^ ν)) :
    detHomologyPushforward (𝓞 F) (ZMod (ℓ ^ ν)) M
        (degreeOneCycleClass _ _ (glTransvection _ M i j hij a) z) = 0 ∧
      (detHomologyPushforward (𝓞 F) (ZMod (ℓ ^ ν)) M).comp
        (glHomologyTransition (𝓞 F) (ZMod (ℓ ^ ν)) 1 3 M hM) =
          detHomologyPushforward (𝓞 F) (ZMod (ℓ ^ ν)) 3 ∧
      (∀ ψ₁ ψ₂ : UntwistedGroupHomology (𝓞 F)ˣ (ZMod (ℓ ^ ν)) 1 →+ E,
        ψ₁.comp (detHomologyPushforward (𝓞 F) (ZMod (ℓ ^ ν)) 3) =
          ψ₂.comp (detHomologyPushforward (𝓞 F) (ZMod (ℓ ^ ν)) 3) → ψ₁ = ψ₂) ∧
      Nontrivial (ZMod (ℓ ^ ν)) := by
  refine ⟨?_, ?_, fun ψ₁ ψ₂ hψ ↦ ?_, ZMod.nontrivial_iff.mpr
    (ne_of_gt (one_lt_pow₀ (Fact.out : Nat.Prime ℓ).one_lt (Nat.ne_of_gt hν)))⟩
  · rw [degreeOneCycle_glTransvection_zero _ _ hM i j hij a z, map_zero]
  · rw [detHomologyPushforward, glHomologyTransition, ← homologyPushforward_comp]
    exact congrArg (fun φ ↦ homologyPushforward _ _ φ _ 1)
      (MonoidHom.ext fun g ↦ Units.ext (glTransitionMatrix_mul_and_det (𝓞 F) hM g.val 1).2.2)
  · have hsec := detHomologyPushforward_comp_section (𝓞 F) (ZMod (ℓ ^ ν)) (by decide : 1 ≤ 3)
    calc ψ₁ = (ψ₁.comp (detHomologyPushforward _ _ 3)).comp (firstDiagHomologySection _ _ _) := by
              rw [AddMonoidHom.comp_assoc, hsec, AddMonoidHom.comp_id]
      _ = ψ₂ := by rw [hψ, AddMonoidHom.comp_assoc, hsec, AddMonoidHom.comp_id]
end VanDerKallenSlopeConeAndChern
section GroundProducersAndSharpness
/-- Configuration of a Steinberg commutator pair `(E_{ik}(a), E_{kj}(b))` in `GL_N(R)`. -/
structure SteinbergTripleConfig (R : Type u) (N : ℕ) where
  /-- Target row index `i` of the commutator transvection. -/ rowIdx : Fin N
  /-- Intermediate Steinberg pivot index `k` for transvection commutation. -/ pivotIdx : Fin N
  /-- Target column index `j` of the commutator transvection. -/ colIdx : Fin N
  /-- Left elementary transvection scalar entry `a` in the ring. -/ leftScalar : R
  /-- Right elementary transvection scalar entry `b` in the ring. -/ rightScalar : R
/-- Non-degeneracy predicate exercising all five fields of `SteinbergTripleConfig`. -/
def IsSteinbergConfig (R : Type u) [Zero R] {N : ℕ} (cfg : SteinbergTripleConfig R N) : Prop :=
  IsSteinbergIndexTriple cfg.rowIdx cfg.pivotIdx cfg.colIdx ∧
    cfg.leftScalar ≠ 0 ∧ cfg.rightScalar ≠ 0
/-- Admissible `SteinbergTripleConfig` data realize `E_{ij}(a * b)` with zero homology class. -/
theorem steinbergConfig_comm_cycle_zero (R : Type u) (A : Type v) [CommRing R]
    [AddCommGroup A] {N : ℕ} (cfg : SteinbergTripleConfig R N) (hcfg : IsSteinbergConfig R cfg)
    (z : A) : ⁅glTransvection R N cfg.rowIdx cfg.pivotIdx hcfg.1.2.1 cfg.leftScalar,
      glTransvection R N cfg.pivotIdx cfg.colIdx hcfg.1.2.2 cfg.rightScalar⁆ =
      glTransvection R N cfg.rowIdx cfg.colIdx hcfg.1.1 (cfg.leftScalar * cfg.rightScalar) ∧
    degreeOneCycleClass (GL (Fin N) R) A (glTransvection R N cfg.rowIdx cfg.colIdx hcfg.1.1
      (cfg.leftScalar * cfg.rightScalar)) z = 0 := by
  have hcomm := steinberg_commutator_glTransvection R N hcfg.1 cfg.leftScalar cfg.rightScalar
  exact ⟨hcomm, hcomm ▸ degreeOneCycleClass_commutator _ A _ _ z⟩
/-- Concrete ground Steinberg triple configuration over `ℤ` in rank `3`. -/
def intSteinbergTripleRankThree : SteinbergTripleConfig ℤ 3 := ⟨0, 1, 2, 2, -3⟩
/-- Concrete ground Steinberg triple configuration over `GaussianInt` in rank `4`. -/
def gaussianSteinbergTripleRankFour : SteinbergTripleConfig GaussianInt 4 :=
  ⟨1, 2, 3, ⟨1, 2⟩, ⟨3, -1⟩⟩
/-- Ground verification theorem for `intSteinbergTripleRankThree` in `H_1(GL_3(ℤ), ZMod 9)`. -/
theorem intSteinbergTripleRankThree_verified :
    IsSteinbergIndexTriple intSteinbergTripleRankThree.rowIdx
      intSteinbergTripleRankThree.pivotIdx intSteinbergTripleRankThree.colIdx ∧
    IsSteinbergConfig ℤ intSteinbergTripleRankThree ∧
    ⁅glTransvection ℤ 3 intSteinbergTripleRankThree.rowIdx intSteinbergTripleRankThree.pivotIdx
        (by decide) intSteinbergTripleRankThree.leftScalar,
      glTransvection ℤ 3 intSteinbergTripleRankThree.pivotIdx intSteinbergTripleRankThree.colIdx
        (by decide) intSteinbergTripleRankThree.rightScalar⁆ ≠ 1 ∧
    degreeOneCycleClass (GL (Fin 3) ℤ) (ZMod 9) (glTransvection ℤ 3
      intSteinbergTripleRankThree.rowIdx intSteinbergTripleRankThree.colIdx (by decide)
      (intSteinbergTripleRankThree.leftScalar *
        intSteinbergTripleRankThree.rightScalar)) 1 = 0 := by
  have hcfg : IsSteinbergConfig ℤ intSteinbergTripleRankThree :=
    ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩
  obtain ⟨hcomm, hzero⟩ := steinbergConfig_comm_cycle_zero ℤ (ZMod 9) _ hcfg 1
  refine ⟨hcfg.1, hcfg, fun h ↦ ?_, hzero⟩
  have hent := (GeneralLinearGroup.ext_iff _ _).mp (hcomm.symm.trans h) 0 2
  norm_num [intSteinbergTripleRankThree, glTransvection, transvection, single_apply] at hent
/-- Ground verification theorem for `gaussianSteinbergTripleRankFour` in rank four. -/
theorem gaussianSteinbergRankFour_verified :
    IsSteinbergConfig GaussianInt gaussianSteinbergTripleRankFour ∧
    ⁅glTransvection GaussianInt 4 gaussianSteinbergTripleRankFour.rowIdx
        gaussianSteinbergTripleRankFour.pivotIdx (by decide)
        gaussianSteinbergTripleRankFour.leftScalar,
      glTransvection GaussianInt 4 gaussianSteinbergTripleRankFour.pivotIdx
        gaussianSteinbergTripleRankFour.colIdx (by decide)
        gaussianSteinbergTripleRankFour.rightScalar⁆ ≠ 1 ∧
    degreeOneCycleClass (GL (Fin 4) GaussianInt) (ZMod 25) (glTransvection GaussianInt 4
      gaussianSteinbergTripleRankFour.rowIdx gaussianSteinbergTripleRankFour.colIdx (by decide)
      (gaussianSteinbergTripleRankFour.leftScalar *
        gaussianSteinbergTripleRankFour.rightScalar)) 1 = 0 := by
  have hcfg : IsSteinbergConfig GaussianInt gaussianSteinbergTripleRankFour :=
    ⟨⟨by decide, by decide, by decide⟩,
      fun h ↦ by simpa [gaussianSteinbergTripleRankFour] using congrArg Zsqrtd.re h,
      fun h ↦ by simpa [gaussianSteinbergTripleRankFour] using congrArg Zsqrtd.re h⟩
  obtain ⟨hcomm, hzero⟩ := steinbergConfig_comm_cycle_zero GaussianInt (ZMod 25) _ hcfg 1
  refine ⟨hcfg, fun h ↦ ?_, hzero⟩
  have hent := congrArg Zsqrtd.re ((GeneralLinearGroup.ext_iff _ _).mp (hcomm.symm.trans h) 1 3)
  norm_num [gaussianSteinbergTripleRankFour, glTransvection, transvection, single_apply] at hent
/-- Numerical parameter frame for van der Kallen homology stability and `ℓ^ν`-Chern classes. -/
structure ChernStabilityFrame where
  /-- Effective Krull and Bass stable-range dimension offset `d`. -/ krullDim : ℕ
  /-- Homological degree `m` of the general linear group homology. -/ homologicalDegree : ℕ
  /-- Prime-power torsion exponent `ν` of the finite coefficient ring. -/ torsionExponent : ℕ
  /-- Rational prime base `ℓ` of the torsion coefficient modulus. -/ primeBase : ℕ
  /-- Finite matrix group rank `N` above the stability bound. -/ matrixRank : ℕ
/-- Admissibility predicate exercising all five fields of `ChernStabilityFrame`. -/
def IsAdmissibleChernFrame (fr : ChernStabilityFrame) : Prop :=
  1 ≤ fr.krullDim ∧ 1 ≤ fr.torsionExponent ∧ Nat.Prime fr.primeBase ∧
    IsInVanDerKallenIsoRange fr.krullDim fr.homologicalDegree fr.matrixRank
/-- Every admissible `ChernStabilityFrame` has modulus `> 1` and exceeds the surjectivity bound. -/
theorem chernFrame_modulus_and_surjRange (fr : ChernStabilityFrame)
    (hfr : IsAdmissibleChernFrame fr) :
    1 < fr.primeBase ^ fr.torsionExponent ∧
      IsInVanDerKallenSurjRange fr.krullDim fr.homologicalDegree fr.matrixRank ∧
      vanDerKallenSurjBound fr.krullDim fr.homologicalDegree < fr.matrixRank := by
  rcases hfr with ⟨_, hν, hprime, hiso⟩
  have hstep := vanDerKallenSurjBound_add_one (d := fr.krullDim) hiso.1
  have hiso2 := hiso.2
  exact ⟨one_lt_pow₀ hprime.one_lt (Nat.ne_of_gt hν), ⟨hiso.1, by omega⟩, by omega⟩
/-- Ground Dedekind (`d = 1`) stability frame at `m = 2`, `5^3`-coefficients, `N = 6`. -/
def dedekindDegreeTwoModFiveFrame : ChernStabilityFrame := ⟨1, 2, 3, 5, 6⟩
/-- Ground dimension-`2` stability frame at `m = 4`, `7^5`-coefficients, `N = 11`. -/
def surfaceDegreeFourModSevenFrame : ChernStabilityFrame := ⟨2, 4, 5, 7, 11⟩
/-- Ground verification theorem for the Dedekind frame `dedekindDegreeTwoModFiveFrame`. -/
theorem dedekindDegTwoModFiveFrame_verified :
    IsAdmissibleChernFrame dedekindDegreeTwoModFiveFrame ∧
    IsInVanDerKallenSurjRange dedekindDegreeTwoModFiveFrame.krullDim
      dedekindDegreeTwoModFiveFrame.homologicalDegree dedekindDegreeTwoModFiveFrame.matrixRank ∧
    1 < dedekindDegreeTwoModFiveFrame.primeBase ^ dedekindDegreeTwoModFiveFrame.torsionExponent ∧
    vanDerKallenSurjBound dedekindDegreeTwoModFiveFrame.krullDim
      dedekindDegreeTwoModFiveFrame.homologicalDegree <
        dedekindDegreeTwoModFiveFrame.matrixRank := by
  have hadm : IsAdmissibleChernFrame dedekindDegreeTwoModFiveFrame :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hpow, hsurj, hlt⟩ := chernFrame_modulus_and_surjRange _ hadm
  exact ⟨hadm, hsurj, hpow, hlt⟩
/-- Ground verification theorem for the surface frame `surfaceDegreeFourModSevenFrame`. -/
theorem surfaceDegFourModSevenFrame_verified :
    IsAdmissibleChernFrame surfaceDegreeFourModSevenFrame ∧
    IsInVanDerKallenIsoRange surfaceDegreeFourModSevenFrame.krullDim
      surfaceDegreeFourModSevenFrame.homologicalDegree surfaceDegreeFourModSevenFrame.matrixRank ∧
    1 < surfaceDegreeFourModSevenFrame.primeBase ^ surfaceDegreeFourModSevenFrame.torsionExponent ∧
    vanDerKallenSurjBound surfaceDegreeFourModSevenFrame.krullDim
      surfaceDegreeFourModSevenFrame.homologicalDegree <
        surfaceDegreeFourModSevenFrame.matrixRank := by
  have hadm : IsAdmissibleChernFrame surfaceDegreeFourModSevenFrame :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨hpow, _, hlt⟩ := chernFrame_modulus_and_surjRange _ hadm
  exact ⟨hadm, hadm.2.2.2, hpow, hlt⟩
/-- Concrete ground homology stability, determinant bijection, and colimit bijection over `ℤ`. -/
theorem isStableAbove_int_modNine_ground :
    IsHomologyStableAbove ℤ (ZMod 9) 1 3 ∧
      Function.Bijective (euclideanDetHomologyEquiv ℤ (ZMod 9) (le_refl 3)) ∧
      Function.Bijective (euclideanDegOneColimitEquiv ℤ (ZMod 9)) :=
  ⟨isStableAbove_euclid_degree_one ℤ (ZMod 9),
    (euclideanDetHomologyEquiv ℤ (ZMod 9) (le_refl 3)).bijective,
    (euclideanDegOneColimitEquiv ℤ (ZMod 9)).bijective⟩
private def glTwoZModTwoSignRaw (g : GL (Fin 2) (ZMod 2)) : ZMod 2 :=
  g.val 0 0 + g.val 1 1 + g.val 0 1 + g.val 1 0 + g.val 0 1 * g.val 1 0
private lemma rankTwo_transvection_cycleClass_ne_zero :
    degreeOneCycleClass (GL (Fin 2) ℤ) (ZMod 2) (glTransvection ℤ 2 0 1 (by decide) 1) 1 ≠ 0 := by
  intro hzero
  rcases (homologyClassMk_eq_zero_iff _).mp hzero with ⟨w, hw⟩
  let s : GL (Fin 2) ℤ → ZMod 2 := fun g ↦
    glTwoZModTwoSignRaw (GeneralLinearGroup.map (Int.castRingHom (ZMod 2)) g)
  have hsMul (x y : GL (Fin 2) ℤ) : s (x * y) = s x + s y := by
    have h2 : ∀ a b : GL (Fin 2) (ZMod 2),
        glTwoZModTwoSignRaw (a * b) = glTwoZModTwoSignRaw a + glTwoZModTwoSignRaw b := by decide
    simpa [s, map_mul] using h2 _ _
  let ev : BarChain (GL (Fin 2) ℤ) (ZMod 2) 1 →+ ZMod 2 :=
    Finsupp.liftAddHom fun σ ↦ AddMonoidHom.mulRight (s (σ 0))
  have hev (g : GL (Fin 2) ℤ) (z : ZMod 2) : ev (barSimplex _ _ (fun _ ↦ g) z) = z * s g :=
    Finsupp.liftAddHom_apply_single _ (fun _ ↦ g) z
  have hevZero : ev.comp (barBoundary (GL (Fin 2) ℤ) (ZMod 2) 1) = 0 :=
    Finsupp.addHom_ext' fun τ ↦ AddMonoidHom.ext fun a ↦ by
      change ev (barBoundary (GL (Fin 2) ℤ) (ZMod 2) 1 (barSimplex _ _ τ a)) = 0
      rw [barBoundary_one_simplex, map_add, map_sub, hev, hev, hev, hsMul]
      ring
  have hcongr : (ev.comp (barBoundary _ _ 1)) w =
      ev (barSimplex _ _ (fun _ ↦ glTransvection ℤ 2 0 1 (by decide) 1) 1) := congrArg ev hw
  rw [hevZero, AddMonoidHom.zero_apply, hev, one_mul,
    show s (glTransvection ℤ 2 0 1 (by decide) 1) = 1 by decide] at hcongr
  exact zero_ne_one hcongr
/-- Sharpness at `N = 2` versus `N = 3` for membership of `E_{01}(1)` in `[GL_N(ℤ), GL_N(ℤ)]`. -/
theorem sharpness_rankTwo_comm_vs_rankThree :
    glTransvection ℤ 2 0 1 (by decide) 1 ∉ commutator (GL (Fin 2) ℤ) ∧
    glTransvection ℤ 3 0 1 (by decide) 1 ∈ commutator (GL (Fin 3) ℤ) ∧
    glTransvection ℤ 3 0 1 (by decide) 1 ≠ 1 := by
  refine ⟨fun hmem ↦ rankTwo_transvection_cycleClass_ne_zero
      (degreeOneCycleClass_mem_commutator (ZMod 2) hmem 1),
    glTransvection_mem_commutator_three ℤ (le_refl 3) 0 1 (by decide) 1, fun h ↦ ?_⟩
  have hent := (GeneralLinearGroup.ext_iff _ _).mp h 0 1
  norm_num [glTransvection, transvection, single_apply] at hent
/-- At `N = 2 < 3`, `glStabilizeHomology ℤ (ZMod 2) 2 1` is surjective yet fails to be injective. -/
theorem sharpness_rankTwo_glStabilize_not_inj :
    Function.Surjective (glStabilizeHomology ℤ (ZMod 2) 2 1) ∧
      ¬ Function.Injective (glStabilizeHomology ℤ (ZMod 2) 2 1) := by
  refine ⟨euclid_glStabilize_surjective_two ℤ (ZMod 2) (le_refl 2), ?_⟩
  rw [injective_iff_map_eq_zero]
  push Not
  refine ⟨degreeOneCycleClass (GL (Fin 2) ℤ) (ZMod 2) (glTransvection ℤ 2 0 1 (by decide) 1) 1,
    ?_, rankTwo_transvection_cycleClass_ne_zero⟩
  rw [glStabilizeHomology, homologyPushforward_degreeOneCycleClass, glStabilizeStep_glTransvection]
  exact degreeOneCycle_glTransvection_zero ℤ (ZMod 2) (le_refl 3) _ _ _ 1 1
end GroundProducersAndSharpness

end NumberTheory.AlgebraicKTheory.LinearStabilityThreshold
