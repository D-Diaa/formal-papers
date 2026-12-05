module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Data.Fin.StrictMono

/-!
# Spherical Tits Buildings, Steinberg Homology Ranks, and Quillen's Cusp Class-Group Invariant

Spherical Tits building `𝒯_n(F)` (`ProperSubspace F n`, `SubspaceFlagChain F n k`), strict dimension
bound `n - 2`, chamber/line transitivity and Borel stabilizer (`eq_span_of_mem_finrank_one`),
Solomon–Tits Steinberg ranks `q` and `q ^ 3`, Quillen's Steinitz cusp bijection
`(ℙ¹(F) / GL_2(𝓞 F)) ≃ ClassGroup (𝓞 F)` (Quillen 1973 LNM 341 §2–§4, Solomon 1969,
Borel–Serre 1973 §8), and finite-field `K`-order divisibility laws.
-/

public section

namespace PaperLib.Algebra.KTheory.SteinbergFlag
open Matrix Module
open scoped NumberField nonZeroDivisors
/-! ## §1. Spherical Tits Building Poset, Dimension Bound, Chambers, and Borel Stabilizer -/
/-- The poset of proper nonzero `F`-linear subspaces `0 < W < F^n` (`𝒯_n(F)` vertices). -/
abbrev ProperSubspace (F : Type*) [Field F] (n : ℕ) : Type _ :=
  {W : Submodule F (Fin n → F) // W ≠ ⊥ ∧ W ≠ ⊤}

theorem ProperSubspace.lt_iff {F : Type*} [Field F] {n : ℕ} (W₁ W₂ : ProperSubspace F n) : W₁ < W₂ ↔
    (W₁ : Submodule F (Fin n → F)) < (W₂ : Submodule F (Fin n → F)) := by exact Iff.rfl

theorem ProperSubspace.one_le_finrank {F : Type*} [Field F] {n : ℕ} (W : ProperSubspace F n) : 1 ≤
    finrank F W.1 := by
  by_contra h
  exact W.2.1 (Submodule.finrank_eq_zero.mp (by omega))

theorem ProperSubspace.finrank_lt {F : Type*} [Field F] {n : ℕ} (W : ProperSubspace F n) : finrank F
    W.1 < n := by simpa [Module.finrank_fin_fun] using Submodule.finrank_lt W.2.2

theorem isEmpty_properSubspace_of_le_one (F : Type*) [Field F] {n : ℕ} (hn : n ≤ 1) : IsEmpty
    (ProperSubspace F n) :=
  ⟨fun W => Nat.not_lt_of_ge hn (lt_of_le_of_lt W.one_le_finrank W.finrank_lt)⟩

/-- `ProperSubspace F 0` is empty. -/
theorem isEmpty_properSubspace_zero (F : Type*) [Field F] : IsEmpty (ProperSubspace F 0) :=
  isEmpty_properSubspace_of_le_one F (Nat.zero_le 1)

/-- `ProperSubspace F 1` is empty. -/
theorem isEmpty_properSubspace_one (F : Type*) [Field F] : IsEmpty (ProperSubspace F 1) :=
  isEmpty_properSubspace_of_le_one F (le_refl 1)

/-- A `k`-simplex of `𝒯_n(F)`: a strict chain `W_0 < W_1 < ⋯ < W_k` in `ProperSubspace F n`. -/
@[ext] structure SubspaceFlagChain (F : Type*) [Field F] (n k : ℕ) where
  /-- The `(k + 1)` subspaces forming the flag. -/
  subspace : Fin (k + 1) → ProperSubspace F n
  /-- Strict inclusion along the flag. -/
  strictMono : StrictMono subspace

theorem SubspaceFlagChain.strictMono_finrank {F : Type*} [Field F] {n k : ℕ} (C : SubspaceFlagChain
    F n k) : StrictMono (fun i : Fin (k + 1) => finrank F (C.subspace i).1) :=
  fun _ _ hij => Submodule.finrank_lt_finrank_of_lt (C.strictMono hij)

theorem SubspaceFlagChain.add_one_le_finrank {F : Type*} [Field F] {n k : ℕ} (C : SubspaceFlagChain
    F n k) (i : Fin (k + 1)) : (i : ℕ) + 1 ≤ finrank F (C.subspace i).1 := by
  have h0 := (C.subspace 0).one_le_finrank
  have hgap := C.strictMono_finrank.add_sub_le_nat (Fin.zero_le i)
  simp only [Fin.val_zero, Nat.sub_zero] at hgap
  omega

theorem SubspaceFlagChain.length_add_two_le {F : Type*} [Field F] {n k : ℕ} (C : SubspaceFlagChain F
    n k) : k + 2 ≤ n := by
  have hlow := C.add_one_le_finrank (Fin.last k)
  have hhigh := (C.subspace (Fin.last k)).finrank_lt
  simp only [Fin.val_last] at hlow
  omega

/-- **Strict Dimension Theorem**: `SubspaceFlagChain F n k` is empty whenever `n < k + 2`. -/
theorem isEmpty_subspaceFlagChain_of_gt (F : Type*) [Field F] {n k : ℕ} (h : n < k + 2) : IsEmpty
    (SubspaceFlagChain F n k) := ⟨fun C => Nat.not_le_of_gt h C.length_add_two_le⟩

/-- In a maximal flag `C : SubspaceFlagChain F n (n - 2)` (`n ≥ 2`), `finrank (W_i) = i + 1`. -/
theorem SubspaceFlagChain.finrank_eq_of_maximal {F : Type*} [Field F] {n : ℕ} (C : SubspaceFlagChain
    F n (n - 2)) (i : Fin (n - 2 + 1)) : finrank F (C.subspace i).1 = (i : ℕ) + 1 := by
  have hlen := C.length_add_two_le
  have hlow := C.add_one_le_finrank i
  have hhigh := (C.subspace (Fin.last (n - 2))).finrank_lt
  have hgap := C.strictMono_finrank.add_sub_le_nat (Fin.le_last i)
  have hi : (i : ℕ) ≤ n - 2 := Fin.le_last i
  simp only [Fin.val_last] at hgap
  omega

/-- Coordinate prefix submodule `{v : Fin n → F | ∀ j ≥ m, v j = 0} = span {e_0, …, e_{m-1}}`. -/
def coordPrefixSubmodule (F : Type*) [Field F] (n m : ℕ) : Submodule F (Fin n → F) where
  carrier := {v : Fin n → F | ∀ j : Fin n, m ≤ (j : ℕ) → v j = 0}
  add_mem' hx hy j hj := by simp [hx j hj, hy j hj]
  zero_mem' _ _ := by rfl
  smul_mem' _ _ hx j hj := by simp [hx j hj]

lemma single_mem_coordPrefix {F : Type*} [Field F] {n m : ℕ} (j : Fin n) (hjm : (j : ℕ) < m) :
    (Pi.single j (1 : F) : Fin n → F) ∈ coordPrefixSubmodule F n m := by
  intro k hk
  have hne : k ≠ j := Fin.ne_of_val_ne (by omega)
  simp [hne]

theorem coordPrefixSubmodule_eq_span (F : Type*) [Field F] (n m : ℕ) : coordPrefixSubmodule F n m =
      Submodule.span F ((fun j : Fin n => Pi.single j (1 : F)) '' {j : Fin n | (j : ℕ) < m}) := by
  apply le_antisymm
  · intro v hv
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hjm : (j : ℕ) < m
    · exact Submodule.smul_mem _ (v j) (Submodule.subset_span ⟨j, hjm, rfl⟩)
    · simp [hv j (by omega)]
  · rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact single_mem_coordPrefix j hj

theorem coordPrefixSubmodule_proper (F : Type*) [Field F] {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    coordPrefixSubmodule F n m ≠ ⊥ ∧ coordPrefixSubmodule F n m ≠ ⊤ := by
  refine ⟨fun hbot => ?_, fun htop => ?_⟩
  · have hmem := single_mem_coordPrefix (F := F) (⟨0, by omega⟩ : Fin n) hm1
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (α := F) (by simpa using congrFun hmem ⟨0, by omega⟩)
  · have hmem : (Pi.single ⟨m, hmn⟩ (1 : F) : Fin n → F) ∈ coordPrefixSubmodule F n m :=
      htop ▸ Submodule.mem_top
    have h0 := hmem ⟨m, hmn⟩ (le_refl m)
    simp at h0

theorem coordPrefixSubmodule_strictMono (F : Type*) [Field F] {n m₁ m₂ : ℕ} (h12 : m₁ < m₂) (hm2 :
    m₂ ≤ n) : coordPrefixSubmodule F n m₁ < coordPrefixSubmodule F n m₂ := by
  rw [lt_iff_le_not_ge]
  refine ⟨fun v hv j hj => hv j (by omega), fun hge => ?_⟩
  have hmem2 := single_mem_coordPrefix (F := F) (⟨m₁, by omega⟩ : Fin n) h12
  have h0 := hge hmem2 ⟨m₁, by omega⟩ (le_refl m₁)
  simp at h0

/-- The **standard coordinate chamber** `span {e_0} < ⋯ < span {e_0, …, e_{n-2}}` (`n ≥ 2`). -/
def standardCoordinateFlag (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) : SubspaceFlagChain F n (n -
    2) where
  subspace i := ⟨coordPrefixSubmodule F n ((i : ℕ) + 1),
    coordPrefixSubmodule_proper F (Nat.le_add_left 1 i) (by omega)⟩
  strictMono _ _ hij := coordPrefixSubmodule_strictMono F (Nat.add_lt_add_right hij 1) (by omega)

@[scoped simp]
theorem standardCoordinateFlag_subspace_coe (F : Type*) [Field F] (n : ℕ) (hn : 2 ≤ n) (i :
    Fin (n - 2 + 1)) : ((standardCoordinateFlag F n hn).subspace i).1 = coordPrefixSubmodule F n ((i
    : ℕ) + 1) := by rfl

/-- Non-emptiness of `𝒯_n(F)` in top simplicial dimension `n - 2` for `n ≥ 2`. -/
theorem nonempty_subspaceFlagChain_top (F : Type*) [Field F] {n : ℕ} (hn : 2 ≤ n) : Nonempty
    (SubspaceFlagChain F n (n - 2)) := ⟨standardCoordinateFlag F n hn⟩

/-- Canonical linear automorphism of `Fin n → F` induced by `g : GL (Fin n) F`. -/
@[expose]
def glLinearEquiv {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) : (Fin n → F) ≃ₗ[F] (Fin n → F)
    where
  toLinearMap := Matrix.mulVecLin (g : Matrix (Fin n) (Fin n) F)
  invFun := Matrix.mulVecLin (↑g⁻¹ : Matrix (Fin n) (Fin n) F)
  left_inv v := by
    change (↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ ((g : Matrix (Fin n) (Fin n) F) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv v := by
    change (g : Matrix (Fin n) (Fin n) F) *ᵥ ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

@[scoped simp]
theorem glLinearEquiv_apply {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) (v : Fin n → F) :
    glLinearEquiv g v = (g : Matrix (Fin n) (Fin n) F) *ᵥ v := by rfl

@[scoped simp]
theorem glLinearEquiv_symm_apply {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) (v : Fin n → F) :
    (glLinearEquiv g).symm v = (↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ v := by rfl

lemma proper_of_finrank {F : Type*} [Field F] {n : ℕ} {W : Submodule F (Fin n → F)} (h1 : 1 ≤
    finrank F W) (hn : finrank F W < n) : W ≠ ⊥ ∧ W ≠ ⊤ :=
  ⟨fun hb => by rw [hb, finrank_bot] at h1
                omega,
   fun ht => by rw [ht, finrank_top, Module.finrank_fin_fun] at hn
                omega⟩

/-- Action of `g : GL (Fin n) F` on `ProperSubspace F n` by linear image. -/
def glActProperSubspace {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) (W : ProperSubspace F n) :
    ProperSubspace F n :=
  ⟨W.1.map (glLinearEquiv g).toLinearMap,
    proper_of_finrank ((LinearEquiv.finrank_map_eq (glLinearEquiv g) W.1).symm ▸ W.one_le_finrank)
      ((LinearEquiv.finrank_map_eq (glLinearEquiv g) W.1).symm ▸ W.finrank_lt)⟩

@[scoped simp] theorem glActProperSubspace_coe {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) (W :
    ProperSubspace F n) : (glActProperSubspace g W).1 = W.1.map (glLinearEquiv g).toLinearMap := by
      rfl

@[scoped simp]
theorem glActProperSubspace_one {F : Type*} [Field F] {n : ℕ} (W : ProperSubspace F n) :
    glActProperSubspace (1 : GL (Fin n) F) W = W :=
  Subtype.ext (SetLike.ext fun _ => by simp)

theorem glActProperSubspace_mul {F : Type*} [Field F] {n : ℕ} (g₁ g₂ : GL (Fin n) F) (W :
    ProperSubspace F n) : glActProperSubspace (g₁ * g₂) W = glActProperSubspace g₁
    (glActProperSubspace g₂ W) := by
  apply Subtype.ext
  ext v
  simp only [glActProperSubspace_coe, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    glLinearEquiv_apply, Units.val_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, Matrix.mulVec_mulVec w _ _⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (Matrix.mulVec_mulVec w _ _).symm⟩

theorem glActProperSubspace_strictMono {F : Type*} [Field F] {n : ℕ} (g : GL (Fin n) F) : StrictMono
    (glActProperSubspace g) := by
  intro W₁ W₂ hlt
  rw [ProperSubspace.lt_iff, lt_iff_le_not_ge] at hlt ⊢
  refine ⟨Submodule.map_mono hlt.1, fun hge => hlt.2 fun v hv => ?_⟩
  obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp (hge (Submodule.mem_map_of_mem hv))
  rwa [← (glLinearEquiv g).injective hEq]

/-- Simplicial action of `g : GL (Fin n) F` on `SubspaceFlagChain F n k`. -/
def glActFlagChain {F : Type*} [Field F] {n k : ℕ} (g : GL (Fin n) F) (C : SubspaceFlagChain F n k)
    : SubspaceFlagChain F n k where
  subspace i := glActProperSubspace g (C.subspace i)
  strictMono := (glActProperSubspace_strictMono g).comp C.strictMono

@[scoped simp]
theorem glActFlagChain_subspace {F : Type*} [Field F] {n k : ℕ} (g : GL (Fin n) F) (C :
    SubspaceFlagChain F n k) (i : Fin (k + 1)) : (glActFlagChain g C).subspace i =
    glActProperSubspace g (C.subspace i) := by rfl

theorem glActFlagChain_mul {F : Type*} [Field F] {n k : ℕ} (g₁ g₂ : GL (Fin n) F) (C :
    SubspaceFlagChain F n k) : glActFlagChain (g₁ * g₂) C = glActFlagChain g₁ (glActFlagChain g₂ C)
    := SubspaceFlagChain.ext (funext fun i => glActProperSubspace_mul g₁ g₂ (C.subspace i))

lemma linearMap_sum_single_mul {F : Type*} [Field F] {n : ℕ} (L : (Fin n → F) →ₗ[F] (Fin n → F)) (v
    : Fin n → F) (r : Fin n) : (∑ k : Fin n, L (Pi.single k (1 : F)) r * v k) = L v r := by
  have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : F) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma matrix_of_equiv_mul_symm {F : Type*} [Field F] {n : ℕ} (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    (Matrix.of fun i j => e (Pi.single j (1 : F)) i) *
      (Matrix.of fun i j => e.symm (Pi.single j (1 : F)) i) = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hsum := linearMap_sum_single_mul e.toLinearMap (e.symm (Pi.single j (1 : F))) i
  dsimp only [LinearEquiv.coe_coe] at hsum
  rw [hsum, e.apply_symm_apply, Pi.single_apply]

private def glOfLinearEquiv {F : Type*} [Field F] {n : ℕ}
    (e : (Fin n → F) ≃ₗ[F] (Fin n → F)) : GL (Fin n) F where
  val := Matrix.of fun i j => e (Pi.single j (1 : F)) i
  inv := Matrix.of fun i j => e.symm (Pi.single j (1 : F)) i
  val_inv := matrix_of_equiv_mul_symm e
  inv_val := matrix_of_equiv_mul_symm e.symm

private theorem glOfLinearEquiv_mulVec {F : Type*} [Field F] {n : ℕ} (e : (Fin n → F) ≃ₗ[F] (Fin n →
    F)) (v : Fin n → F) : (glOfLinearEquiv e : Matrix (Fin n) (Fin n) F) *ᵥ v = e v :=
  funext fun i => linearMap_sum_single_mul e.toLinearMap v i

private lemma exists_adapted_basis_of_chain {F : Type*} [Field F] {n : ℕ}
    (U : ℕ → Submodule F (Fin n → F)) (hmono : ∀ i : ℕ, i + 1 < n → U i ≤ U (i + 1))
    (hrank : ∀ i : ℕ, i < n → finrank F (U i) = i + 1) :
    ∃ v : Fin n → (Fin n → F), LinearIndependent F v ∧
      ∀ i : ℕ, i < n → Submodule.span F (v '' {j : Fin n | (j : ℕ) < i + 1}) = U i := by
  suffices hstep : ∀ m : ℕ, m ≤ n → ∃ w : Fin m → (Fin n → F), LinearIndependent F w ∧
      ∀ i : ℕ, i < m → Submodule.span F (w '' {j : Fin m | (j : ℕ) < i + 1}) = U i by
    exact hstep n (le_refl n)
  intro m hm
  induction m with
  | zero => exact ⟨Fin.elim0, linearIndependent_empty_type, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ m ih =>
    obtain ⟨w, hli, hsp⟩ := ih (Nat.le_of_succ_le hm)
    let prev : Submodule F (Fin n → F) := Submodule.span F (Set.range w)
    have hprev_le : prev ≤ U m := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have hj := j.isLt
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
      have hsp_k := hsp k (Nat.lt_succ_self k)
      have huniv : {t : Fin (k + 1) | (t : ℕ) < k + 1} = Set.univ :=
        Set.eq_univ_of_forall fun t => t.isLt
      rw [huniv, Set.image_univ] at hsp_k
      exact hmono k hm (hsp_k ▸ Submodule.subset_span ⟨j, rfl⟩)
    have hnot_le : ¬ U m ≤ prev := fun hbad => by
      have hpr : finrank F prev = m := (finrank_span_eq_card hli).trans (Fintype.card_fin m)
      have hrm := hrank m hm
      rw [le_antisymm hbad hprev_le, hpr] at hrm
      omega
    obtain ⟨x, hxU, hxnot⟩ : ∃ x ∈ U m, x ∉ prev := by
      by_contra hall
      push Not at hall
      exact hnot_le hall
    have hli' : LinearIndependent F (Fin.snoc w x) := hli.finSnoc hxnot
    refine ⟨Fin.snoc w x, hli', fun i hi => ?_⟩
    by_cases him : i < m
    · have himg : (Fin.snoc w x '' {j : Fin (m + 1) | (j : ℕ) < i + 1}) =
          (w '' {j : Fin m | (j : ℕ) < i + 1}) := by
        ext y
        constructor
        · rintro ⟨j, hj, rfl⟩
          have hj' : (j : ℕ) < i + 1 := hj
          let j₀ : Fin m := ⟨j, by omega⟩
          have hjeq : j = j₀.castSucc := Fin.ext rfl
          exact ⟨j₀, hj, by simp [hjeq]⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨j.castSucc, hj, by simp⟩
      exact himg ▸ hsp i him
    · have him_eq : i = m := by omega
      subst him_eq
      have huniv : {j : Fin (i + 1) | (j : ℕ) < i + 1} = Set.univ :=
        Set.eq_univ_of_forall fun j => j.isLt
      rw [huniv, Set.image_univ]
      refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
      · rintro _ ⟨j, rfl⟩
        refine Fin.lastCases (by simpa [Fin.snoc_last] using hxU) (fun j0 => ?_) j
        simpa [Fin.snoc_castSucc] using hprev_le (Submodule.subset_span ⟨j0, rfl⟩)
      · rw [finrank_span_eq_card hli', Fintype.card_fin, hrank i hm]

theorem exists_gl_map_standard_to_maximal_flag {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) (C :
    SubspaceFlagChain F n (n - 2)) : ∃ g : GL (Fin n) F, glActFlagChain g (standardCoordinateFlag F
    n hn) = C := by
  let U : ℕ → Submodule F (Fin n → F) := fun i =>
    if hi : i < n - 2 + 1 then (C.subspace ⟨i, hi⟩).1 else ⊤
  have hmono : ∀ i : ℕ, i + 1 < n → U i ≤ U (i + 1) := fun i hi => by
    dsimp only [U]
    split_ifs with hi0 hi1
    · exact (C.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))).le
    · exact le_top
    · omega
    · exact le_top
  have hrank : ∀ i : ℕ, i < n → finrank F (U i) = i + 1 := fun i hi => by
    by_cases hi0 : i < n - 2 + 1
    · have hUi : U i = (C.subspace ⟨i, hi0⟩).1 := by
        dsimp only [U]
        split_ifs
        rfl
      exact hUi ▸ C.finrank_eq_of_maximal ⟨i, hi0⟩
    · have hUi : U i = ⊤ := by
        dsimp only [U]
        split_ifs
        rfl
      rw [hUi, finrank_top, Module.finrank_fin_fun]
      omega
  obtain ⟨v, hli, hsp⟩ := exists_adapted_basis_of_chain U hmono hrank
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let b : Basis (Fin n) F (Fin n → F) := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := (Pi.basisFun F (Fin n)).equiv b (Equiv.refl (Fin n))
  refine ⟨glOfLinearEquiv e, SubspaceFlagChain.ext (funext fun i => Subtype.ext ?_)⟩
  change (coordPrefixSubmodule F n ((i : ℕ) + 1)).map
    (glLinearEquiv (glOfLinearEquiv e)).toLinearMap = (C.subspace i).1
  rw [coordPrefixSubmodule_eq_span, Submodule.map_span, ← Set.image_comp]
  have hcomp : ((glLinearEquiv (glOfLinearEquiv e)).toLinearMap ∘
      fun j : Fin n => Pi.single j (1 : F)) = v := by
    ext j k
    change ((glOfLinearEquiv e : Matrix (Fin n) (Fin n) F) *ᵥ Pi.single j (1 : F)) k = v j k
    rw [glOfLinearEquiv_mulVec, ← Pi.basisFun_apply, Basis.equiv_apply, Equiv.refl_apply]
    simp [b]
  rw [hcomp, hsp i (by omega)]
  simp only [U, i.isLt, ↓reduceDIte]

/-- **Transitivity of `GL_n(F)` on Complete Flags (`n ≥ 2`)**. -/
theorem exists_gl_map_maximal_flag {F : Type*} [Field F] {n : ℕ} (C₁ C₂ : SubspaceFlagChain F n (n -
    2)) : ∃ g : GL (Fin n) F, glActFlagChain g C₁ = C₂ := by
  have hn : 2 ≤ n := le_trans (by omega) C₁.length_add_two_le
  obtain ⟨g₁, rfl⟩ := exists_gl_map_standard_to_maximal_flag hn C₁
  obtain ⟨g₂, rfl⟩ := exists_gl_map_standard_to_maximal_flag hn C₂
  exact ⟨g₂ * g₁⁻¹, by rw [← glActFlagChain_mul, mul_assoc, inv_mul_cancel, mul_one]⟩

/-- **Transitivity of `GL_n(F)` on Projective Lines (`1`-Dimensional Subspaces)**. -/
theorem exists_gl_map_line {F : Type*} [Field F] {n : ℕ} (L₁ L₂ : ProperSubspace F n) (hL₁ : finrank
    F L₁.1 = 1) (hL₂ : finrank F L₂.1 = 1) : ∃ g : GL (Fin n) F, glActProperSubspace g L₁ = L₂ := by
  obtain ⟨Q₁, hQ₁⟩ := Submodule.exists_isCompl L₁.1
  obtain ⟨Q₂, hQ₂⟩ := Submodule.exists_isCompl L₂.1
  have hrQ : finrank F Q₁ = finrank F Q₂ := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hQ₁
    have h2 := Submodule.finrank_add_eq_of_isCompl hQ₂
    omega
  let eL : L₁.1 ≃ₗ[F] L₂.1 := LinearEquiv.ofFinrankEq L₁.1 L₂.1 (hL₁.trans hL₂.symm)
  let eQ : Q₁ ≃ₗ[F] Q₂ := LinearEquiv.ofFinrankEq Q₁ Q₂ hrQ
  let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := (Submodule.prodEquivOfIsCompl L₁.1 Q₁ hQ₁).symm.trans
    ((eL.prodCongr eQ).trans (Submodule.prodEquivOfIsCompl L₂.1 Q₂ hQ₂))
  refine ⟨glOfLinearEquiv e, Subtype.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · rintro _ ⟨v, hv, rfl⟩
    change (glOfLinearEquiv e : Matrix (Fin n) (Fin n) F) *ᵥ v ∈ L₂.1
    rw [glOfLinearEquiv_mulVec]
    let x : L₁.1 := ⟨v, hv⟩
    have hex : e x = (eL x : Fin n → F) := by
      dsimp only [e, LinearEquiv.trans_apply]
      rw [Submodule.prodEquivOfIsCompl_symm_apply_left]
      simp
    exact hex ▸ (eL x).2
  · rw [glActProperSubspace_coe, LinearEquiv.finrank_map_eq, hL₁, hL₂]

lemma map_coordPrefix_of_upperTriangular {F : Type*} [Field F] {n : ℕ} {g : GL (Fin n) F}
    (hg : ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) F) i j = 0) (m : ℕ) :
    (coordPrefixSubmodule F n m).map (glLinearEquiv g).toLinearMap =
      coordPrefixSubmodule F n m := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩ i hi
    simp only [LinearEquiv.coe_toLinearMap, glLinearEquiv_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hti : t < i
    · rw [hg i t hti, zero_mul]
    · rw [hv t (le_trans hi (not_lt.mp hti)), mul_zero]
  · exact LinearEquiv.finrank_map_eq (glLinearEquiv g) _

/-- The **standard upper-triangular Borel subgroup** `B_n(F) ≤ GL (Fin n) F`. -/
def borelSubgroup (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) where
  carrier := {g : GL (Fin n) F | ∀ i j : Fin n, j < i → (g : Matrix (Fin n) (Fin n) F) i j = 0}
  one_mem' _ _ hij := Matrix.one_apply_ne (ne_of_gt hij)
  mul_mem' hg₁ hg₂ i j hij := by
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [hg₁ i k hki, zero_mul]
    · rw [hg₂ k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero]
  inv_mem' {g} hg i j hij := by
    have hsingle := single_mem_coordPrefix (F := F) j (Nat.lt_succ_self (j : ℕ))
    rw [← map_coordPrefix_of_upperTriangular hg ((j : ℕ) + 1)] at hsingle
    obtain ⟨w, hw, hgw⟩ := Submodule.mem_map.mp hsingle
    have hw_eq : (↑g⁻¹ : Matrix (Fin n) (Fin n) F) *ᵥ Pi.single j (1 : F) = w := by
      simpa using (congrArg (glLinearEquiv g).symm hgw).symm
    have hwi : w i = 0 := hw i (by omega)
    rw [← hw_eq] at hwi
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hwi

/-- **Borel Stabilizer Theorem**: `g` fixes `standardCoordinateFlag` iff `g ∈ borelSubgroup`. -/
theorem glActFlagChain_standard_eq_iff_mem_borel {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n)
    (g : GL (Fin n) F) :
    glActFlagChain g (standardCoordinateFlag F n hn) = standardCoordinateFlag F n hn ↔
      g ∈ borelSubgroup F n := by
  refine ⟨fun hfix i j hij => ?_, fun hg =>
    SubspaceFlagChain.ext (funext fun k =>
      Subtype.ext (map_coordPrefix_of_upperTriangular hg ((k : ℕ) + 1)))⟩
  let idx : Fin (n - 2 + 1) := ⟨(j : ℕ), by omega⟩
  have hstep := congrArg (fun C => (C.subspace idx).1) hfix
  simp only [glActFlagChain_subspace, glActProperSubspace_coe,
    standardCoordinateFlag_subspace_coe, idx] at hstep
  have hsingle := single_mem_coordPrefix (F := F) j (Nat.lt_succ_self (j : ℕ))
  have himg : (glLinearEquiv g).toLinearMap (Pi.single j (1 : F)) ∈ coordPrefixSubmodule F n ((j :
    ℕ) + 1) := hstep ▸ Submodule.mem_map_of_mem hsingle
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using himg i (by omega)

/-! ## §2. Solomon–Tits Steinberg Ranks and Finite-Field Building Euler Characteristic -/

lemma finrank_properSubspace_two {F : Type*} [Field F] (W : ProperSubspace F 2) : finrank F W.1 = 1
    := by
  have h1 := W.one_le_finrank
  have h2 := W.finrank_lt
  omega

lemma vecTwo_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma vecThree_ext {α : Type*} {u v : Fin 3 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma proper_span_singleton {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) {v : Fin n → F} (hv : v ≠ 0)
    : Submodule.span F ({v} : Set (Fin n → F)) ≠ ⊥ ∧ Submodule.span F ({v} : Set (Fin n → F)) ≠ ⊤ :=
  proper_of_finrank (by rw [finrank_span_singleton hv]) (by
    rw [finrank_span_singleton hv]
    omega)

/-- Reduced-echelon parameterization `Option F → ProperSubspace F 2` of `ℙ¹(F)`. -/
def optionToProperSubspaceTwo (F : Type*) [Field F] : Option F → ProperSubspace F 2
  | none => ⟨Submodule.span F ({![(0 : F), 1]} : Set (Fin 2 → F)),
      proper_span_singleton (le_refl 2)
        fun h => one_ne_zero (α := F) (by simpa using congrFun h 1)⟩
  | some t => ⟨Submodule.span F ({![(1 : F), t]} : Set (Fin 2 → F)),
      proper_span_singleton (le_refl 2)
        fun h => one_ne_zero (α := F) (by simpa using congrFun h 0)⟩

lemma mem_span_singleton_apply_eq {F : Type*} [Field F] {n : ℕ} {u v : Fin n → F} (h : u ∈
    Submodule.span F ({v} : Set (Fin n → F))) : ∃ c : F, ∀ i, c * v i = u i := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
  exact ⟨c, fun i => by simpa using congrFun hc i⟩

theorem eq_span_of_mem_finrank_one {F : Type*} [Field F] {n : ℕ}
    {W : Submodule F (Fin n → F)} (hW : finrank F W = 1) {u : Fin n → F} (huW : u ∈ W)
    (hu0 : u ≠ 0) : Submodule.span F ({u} : Set (Fin n → F)) = W :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem u W).mpr huW)
    (by rw [finrank_span_singleton hu0, hW])

/-- Canonical bijection `ProperSubspace F 2 ≃ Option F` (`ℙ¹(F) ≃ F ⊔ {∞}`). -/
noncomputable def properSubspaceTwoEquivOption (F : Type*) [Field F] : ProperSubspace F 2 ≃ Option F
    := by
  have hnone_some : ∀ t : F, optionToProperSubspaceTwo F none ≠
      optionToProperSubspaceTwo F (some t) := fun t hEq => by
    have hm : (![(1 : F), t] : Fin 2 → F) ∈ (optionToProperSubspaceTwo F none).1 := by
      rw [congrArg Subtype.val hEq]
      exact Submodule.subset_span (Set.mem_singleton (![(1 : F), t] : Fin 2 → F))
    obtain ⟨c, hc⟩ := mem_span_singleton_apply_eq hm
    exact one_ne_zero (α := F) (by simpa using (hc 0).symm)
  refine (Equiv.ofBijective (optionToProperSubspaceTwo F) ⟨?_, ?_⟩).symm
  · intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some t => exact (hnone_some t hxy).elim
    | some s =>
      cases y with
      | none => exact (hnone_some s hxy.symm).elim
      | some t =>
        have hm : (![(1 : F), s] : Fin 2 → F) ∈ (optionToProperSubspaceTwo F (some t)).1 := by
          rw [← congrArg Subtype.val hxy]
          exact Submodule.subset_span (Set.mem_singleton (![(1 : F), s] : Fin 2 → F))
        obtain ⟨c, hc⟩ := mem_span_singleton_apply_eq hm
        have hc0 : c = 1 := by simpa using hc 0
        have hc1 : c * t = s := by simpa using hc 1
        exact congrArg Option.some (by rw [← hc1, hc0, one_mul])
  · intro W
    have hrankW : finrank F W.1 = 1 := finrank_properSubspace_two W
    by_cases h0 : ∃ v ∈ W.1, v 0 ≠ 0
    · obtain ⟨v, hvW, hv0⟩ := h0
      let u : Fin 2 → F := (v 0)⁻¹ • v
      have hu_eq : ![(1 : F), u 1] = u := vecTwo_ext (by simp [u, inv_mul_cancel₀ hv0]) rfl
      refine ⟨some (u 1), Subtype.ext ?_⟩
      have huW : (![(1 : F), u 1] : Fin 2 → F) ∈ W.1 := hu_eq.symm ▸ W.1.smul_mem (v 0)⁻¹ hvW
      exact eq_span_of_mem_finrank_one hrankW huW
        (fun hb => one_ne_zero (α := F) (by simpa using congrFun hb 0))
    · push Not at h0
      obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot W.2.1
      have hv1 : v 1 ≠ 0 := fun hv1 => hv_ne (vecTwo_ext (h0 v hvW) hv1)
      let u : Fin 2 → F := (v 1)⁻¹ • v
      have hu_eq : ![(0 : F), 1] = u :=
        vecTwo_ext (by simp [u, h0 v hvW]) (by simp [u, inv_mul_cancel₀ hv1])
      refine ⟨none, Subtype.ext ?_⟩
      have huW : (![(0 : F), 1] : Fin 2 → F) ∈ W.1 := hu_eq.symm ▸ W.1.smul_mem (v 1)⁻¹ hvW
      exact eq_span_of_mem_finrank_one hrankW huW
        (fun hb => one_ne_zero (α := F) (by simpa using congrFun hb 1))

/-- Exact line count `|ProperSubspace F 2| = q + 1` over a finite field `F`. -/
theorem natCard_properSubspace_two (F : Type*) [Field F] [Fintype F] : Nat.card (ProperSubspace F 2)
    = Fintype.card F + 1 := by
  rw [Nat.card_congr (properSubspaceTwoEquivOption F), Nat.card_eq_fintype_card,
    Fintype.card_option]

/-- Finite type structure on `ProperSubspace F n` over a finite field `F`. -/
noncomputable local instance instFintypeProperSubspace (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    Fintype (ProperSubspace F n) := Fintype.ofFinite (ProperSubspace F n)

/-- `ℤ`-linear augmentation `f ↦ ∑ L, f L` on `0`-chains of `𝒯_2(F)`. -/
noncomputable def steinbergLineAugmentation (F : Type*) [Field F] [Fintype F] : (ProperSubspace F 2
    → ℤ) →ₗ[ℤ] ℤ where
  toFun f := ∑ L : ProperSubspace F 2, f L
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Integral **Steinberg module** `SteinbergLineZeroSum F` (`∑ L, f L = 0`). -/
noncomputable abbrev SteinbergLineZeroSum (F : Type*) [Field F] [Fintype F] : Submodule ℤ
    (ProperSubspace F 2 → ℤ) := LinearMap.ker (steinbergLineAugmentation F)

theorem mem_steinbergLineZeroSum {F : Type*} [Field F] [Fintype F] {f : ProperSubspace F 2 → ℤ} : f
    ∈ SteinbergLineZeroSum F ↔ (∑ L : ProperSubspace F 2, f L) = 0 := LinearMap.mem_ker

private noncomputable def steinbergLineZeroSumEquivPi (F : Type*) [Field F] [Fintype F] :
    SteinbergLineZeroSum F ≃ₗ[ℤ] (F → ℤ) where
  toFun f t := f.1 ((properSubspaceTwoEquivOption F).symm (some t))
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  invFun g := ⟨fun L => match properSubspaceTwoEquivOption F L with
        | some t => g t
        | none => -∑ s : F, g s,
      by
        rw [mem_steinbergLineZeroSum, ← Equiv.sum_comp (properSubspaceTwoEquivOption F).symm]
        simp [Fintype.sum_option]⟩
  left_inv f := by
    ext L
    dsimp only
    generalize hL : properSubspaceTwoEquivOption F L = o
    have hL' : L = (properSubspaceTwoEquivOption F).symm o :=
      (properSubspaceTwoEquivOption F).eq_symm_apply.mpr hL
    cases o with
    | some t => rw [hL']
    | none =>
      have hf0 := mem_steinbergLineZeroSum.mp f.2
      rw [← Equiv.sum_comp (properSubspaceTwoEquivOption F).symm, Fintype.sum_option] at hf0
      rw [hL']
      linarith
  right_inv g := funext fun _ => by simp

/-- **Solomon–Tits Freeness (`n = 2`)**: `SteinbergLineZeroSum F` is a free `ℤ`-module. -/
theorem moduleFree_steinbergLineZeroSum (F : Type*) [Field F] [Fintype F] : Module.Free ℤ
    (SteinbergLineZeroSum F) := Module.Free.of_equiv (steinbergLineZeroSumEquivPi F).symm

/-- **Solomon–Tits Rank (`n = 2`)**: `finrank ℤ (SteinbergLineZeroSum F) = Fintype.card F`. -/
theorem finrank_steinbergLineZeroSum (F : Type*) [Field F] [Fintype F] : finrank ℤ
    (SteinbergLineZeroSum F) = Fintype.card F :=
  (steinbergLineZeroSumEquivPi F).finrank_eq.trans (Module.finrank_pi (R := ℤ))

/-- **Solomon–Tits Power Formula (`n = 2`)**: `finrank ℤ (SteinbergLineZeroSum F) = q ^ C(2, 2)`. -/
theorem finrank_steinbergLineZeroSum_eq_pow_choose (F : Type*) [Field F] [Fintype F] : finrank ℤ
    (SteinbergLineZeroSum F) = (Fintype.card F) ^ Nat.choose 2 2 := by
  simp [finrank_steinbergLineZeroSum]

/-- Points of `ℙ²(F)` (`1`-dimensional subspaces of `F^3`). -/
abbrev ProjectivePlanePoint (F : Type*) [Field F] : Type _ :=
  {W : ProperSubspace F 3 // finrank F W.1 = 1}

/-- Lines of `ℙ²(F)` (`2`-dimensional subspaces / planes in `F^3`). -/
abbrev ProjectivePlaneLine (F : Type*) [Field F] : Type _ :=
  {W : ProperSubspace F 3 // finrank F W.1 = 2}

private def affineToProjectivePlanePoint (F : Type*) [Field F] (p : F × F) : ProjectivePlanePoint F
    :=
  have hv : (![p.1, p.2, (1 : F)] : Fin 3 → F) ≠ 0 :=
    fun h => one_ne_zero (α := F) (by simpa using congrFun h 2)
  ⟨⟨Submodule.span F ({![p.1, p.2, (1 : F)]} : Set (Fin 3 → F)),
    proper_span_singleton (by decide) hv⟩, finrank_span_singleton hv⟩

private noncomputable def pointsOnPlaneEquiv (F : Type*) [Field F] (H : ProjectivePlaneLine F) : {P
    : ProjectivePlanePoint F // P.1 ≤ H.1} ≃ ProperSubspace F 2 := by
  let eH : H.1.1 ≃ₗ[F] (Fin 2 → F) :=
    LinearEquiv.ofFinrankEq H.1.1 (Fin 2 → F) (by rw [H.2, Module.finrank_fin_fun])
  let f : H.1.1 →ₗ[F] (Fin 3 → F) := H.1.1.subtype
  refine
    { toFun := fun P => ⟨(P.1.1.1.comap f).map eH.toLinearMap, by
        have hle : P.1.1.1 ≤ H.1.1 := P.2
        have hmc : (P.1.1.1.comap f).map f = P.1.1.1 := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
        have hr : finrank F ((P.1.1.1.comap f).map eH.toLinearMap) = 1 := by
          rw [LinearEquiv.finrank_map_eq eH]
          have hs := Submodule.finrank_map_subtype_eq H.1.1 (P.1.1.1.comap f)
          change finrank F ((P.1.1.1.comap f).map f) = _ at hs
          rw [hmc, P.1.2] at hs
          exact hs.symm
        exact proper_of_finrank (by omega) (by omega)⟩
      invFun := fun L =>
        let U : Submodule F (Fin 3 → F) := (L.1.map eH.symm.toLinearMap).map f
        have hrU : finrank F U = 1 := by
          dsimp only [U, f]
          rw [Submodule.finrank_map_subtype_eq, LinearEquiv.finrank_map_eq eH.symm,
            finrank_properSubspace_two L]
        ⟨⟨⟨U, proper_of_finrank (by omega) (by omega)⟩, hrU⟩, by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Submodule.mem_map.mp hx
          exact y.2⟩
      left_inv := fun P => Subtype.ext (Subtype.ext (Subtype.ext (by
        dsimp only
        have hsymm : ((P.1.1.1.comap f).map eH.toLinearMap).map eH.symm.toLinearMap =
            P.1.1.1.comap f := SetLike.ext fun _ => by simp
        have hle : P.1.1.1 ≤ H.1.1 := P.2
        rw [hsymm, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle])))
      right_inv := fun L => Subtype.ext (by
        dsimp only
        rw [Submodule.comap_map_eq_of_injective Subtype.val_injective]
        exact SetLike.ext fun _ => by simp) }

private noncomputable def projectivePlanePointEquiv (F : Type*) [Field F] : ProjectivePlanePoint F ≃
    (F × F) ⊕ ProperSubspace F 2 := by
  let H₀ : ProjectivePlaneLine F := ⟨(standardCoordinateFlag F 3 (by decide)).subspace 1,
    (standardCoordinateFlag F 3 (by decide)).finrank_eq_of_maximal 1⟩
  let affMap : F × F → {P : ProjectivePlanePoint F // ¬ P.1 ≤ H₀.1} := fun p =>
    ⟨affineToProjectivePlanePoint F p, fun hle => by
      have hm : (![p.1, p.2, (1 : F)] : Fin 3 → F) ∈ coordPrefixSubmodule F 3 2 :=
        hle (Submodule.subset_span (Set.mem_singleton (![p.1, p.2, (1 : F)] : Fin 3 → F)))
      exact one_ne_zero (α := F) (by simpa using hm 2 (le_refl 2))⟩
  let eAff : {P : ProjectivePlanePoint F // ¬ P.1 ≤ H₀.1} ≃ F × F := by
    refine (Equiv.ofBijective affMap ⟨fun p q hpq => ?_, fun ⟨P, hP⟩ => ?_⟩).symm
    · have hm : (![p.1, p.2, (1 : F)] : Fin 3 → F) ∈ (affineToProjectivePlanePoint F q).1.1 := by
        have hsub := congrArg (fun x : {P : ProjectivePlanePoint F // ¬ P.1 ≤ H₀.1} => x.1.1.1) hpq
        rw [← hsub]
        exact Submodule.subset_span (Set.mem_singleton (![p.1, p.2, (1 : F)] : Fin 3 → F))
      obtain ⟨r, hr⟩ := mem_span_singleton_apply_eq hm
      have hr2 : r = 1 := by simpa using hr 2
      exact Prod.ext (by simpa [hr2] using (hr 0).symm) (by simpa [hr2] using (hr 1).symm)
    · have hex : ∃ v ∈ P.1.1, v 2 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hP fun v hv j hj => by
          simp only [Fin.val_one] at hj
          have hj_lt := j.isLt
          have hj_val : (j : ℕ) = 2 := by omega
          have hj2 : j = 2 := Fin.ext hj_val
          exact hj2 ▸ hall v hv
      obtain ⟨v, hvP, hv2⟩ := hex
      let u : Fin 3 → F := (v 2)⁻¹ • v
      have hu : ![u 0, u 1, (1 : F)] = u := vecThree_ext rfl rfl (by simp [u, inv_mul_cancel₀ hv2])
      refine ⟨(u 0, u 1), Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      have huP : (![u 0, u 1, (1 : F)] : Fin 3 → F) ∈ P.1.1 := hu.symm ▸ P.1.1.smul_mem (v 2)⁻¹ hvP
      exact eq_span_of_mem_finrank_one P.2 huP
        (fun h => one_ne_zero (α := F) (by simpa using congrFun h 2))
  let eSplit := @Equiv.sumCompl (ProjectivePlanePoint F) (fun P => P.1 ≤ H₀.1) (Classical.decPred _)
  exact eSplit.symm.trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCongr eAff (pointsOnPlaneEquiv F H₀)))

/-- Exact point count `|ProjectivePlanePoint F| = q^2 + q + 1`. -/
theorem natCard_projectivePlanePoint (F : Type*) [Field F] [Fintype F] : Nat.card
    (ProjectivePlanePoint F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Nat.card_congr (projectivePlanePointEquiv F), Nat.card_sum, natCard_properSubspace_two,
    Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

private noncomputable def projectivePlanePolarity (F : Type*) [Field F] : ProjectivePlaneLine F ≃
    ProjectivePlanePoint F := by
  let e : (Fin 3 → F) ≃ₗ[F] Module.Dual F (Fin 3 → F) :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm
  refine
    { toFun := fun H =>
        have hr : finrank F (H.1.1.dualAnnihilator.map e.symm.toLinearMap) = 1 := by
          rw [LinearEquiv.finrank_map_eq]
          have h := Subspace.finrank_add_finrank_dualAnnihilator_eq H.1.1
          rw [H.2, Module.finrank_fin_fun] at h
          omega
        ⟨⟨H.1.1.dualAnnihilator.map e.symm.toLinearMap,
          proper_of_finrank (by omega) (by omega)⟩, hr⟩
      invFun := fun P =>
        have hr : finrank F (P.1.1.map e.toLinearMap).dualCoannihilator = 2 := by
          have h := Subspace.finrank_add_finrank_dualCoannihilator_eq (P.1.1.map e.toLinearMap)
          rw [LinearEquiv.finrank_map_eq, P.2, Module.finrank_fin_fun] at h
          omega
        ⟨⟨(P.1.1.map e.toLinearMap).dualCoannihilator,
          proper_of_finrank (by omega) (by omega)⟩, hr⟩
      left_inv := fun H => Subtype.ext (Subtype.ext (by
        have hm : (H.1.1.dualAnnihilator.map e.symm.toLinearMap).map e.toLinearMap =
            H.1.1.dualAnnihilator := SetLike.ext fun _ => by simp
        dsimp only
        rw [hm, Subspace.dualAnnihilator_dualCoannihilator_eq]))
      right_inv := fun P => Subtype.ext (Subtype.ext (by
        let Φ := P.1.1.map e.toLinearMap
        have hco : Φ = Φ.dualCoannihilator.dualAnnihilator := by
          apply Submodule.eq_of_le_of_finrank_eq
          · intro φ hφ
            exact (Submodule.mem_dualAnnihilator φ).mpr
              fun v hv => (Submodule.mem_dualCoannihilator v).mp hv φ hφ
          · have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
            have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq Φ.dualCoannihilator
            omega
        dsimp only
        rw [← hco]
        exact SetLike.ext fun _ => by simp [Φ])) }

/-- Exact plane count `|ProjectivePlaneLine F| = q^2 + q + 1`. -/
theorem natCard_projectivePlaneLine (F : Type*) [Field F] [Fintype F] : Nat.card
    (ProjectivePlaneLine F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Nat.card_congr (projectivePlanePolarity F), natCard_projectivePlanePoint]

private noncomputable def properSubspaceThreeEquivSum (F : Type*) [Field F] : ProperSubspace F 3 ≃
    ProjectivePlanePoint F ⊕ ProjectivePlaneLine F where
  toFun W := if h1 : finrank F W.1 = 1 then Sum.inl ⟨W, h1⟩ else Sum.inr ⟨W, by
    have hlo := W.one_le_finrank
    have hhi := W.finrank_lt
    omega⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv W := by
    by_cases h1 : finrank F W.1 = 1
    · simp [h1]
    · simp [h1]
  right_inv := fun x => by
    rcases x with P | H
    · dsimp only [Sum.elim_inl]
      simp [P.2]
    · dsimp only [Sum.elim_inr]
      have hne : finrank F H.1.1 ≠ 1 := by omega
      simp [hne]

theorem natCard_properSubspace_three (F : Type*) [Field F] [Fintype F] :
    Nat.card (ProperSubspace F 3) =
      (Fintype.card F ^ 2 + Fintype.card F + 1) + (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  rw [Nat.card_congr (properSubspaceThreeEquivSum F), Nat.card_sum, natCard_projectivePlanePoint,
    natCard_projectivePlaneLine]

private def mkEdgeThree {F : Type*} [Field F] (P H : ProperSubspace F 3) (hPH : P < H) :
    SubspaceFlagChain F 3 1 where
  subspace i := if (i : ℕ) = 0 then P else H
  strictMono i j hij := by
    fin_cases i
    · fin_cases j
      · exact (lt_irrefl _ hij).elim
      · simpa using hPH
    · fin_cases j
      · exact (not_lt_of_gt (by decide : (0 : Fin 2) < 1) hij).elim
      · exact (lt_irrefl _ hij).elim

private noncomputable def flagThreeOneEquivLineProd (F : Type*) [Field F] : SubspaceFlagChain F 3 1
    ≃ ProjectivePlaneLine F × ProperSubspace F 2 := by
  let eSigma : SubspaceFlagChain F 3 1 ≃
      Σ H : ProjectivePlaneLine F, {P : ProjectivePlanePoint F // P.1 ≤ H.1} :=
    { toFun := fun C =>
        ⟨⟨C.subspace 1, C.finrank_eq_of_maximal 1⟩,
          ⟨⟨C.subspace 0, C.finrank_eq_of_maximal 0⟩,
            (C.strictMono (by decide : (0 : Fin 2) < 1)).le⟩⟩
      invFun := fun ⟨H, P⟩ =>
        mkEdgeThree P.1.1 H.1 (lt_of_le_of_ne P.2 fun hEq => by
          have hfr := congrArg (fun S : ProperSubspace F 3 => finrank F S.1) hEq
          rw [P.1.2, H.2] at hfr
          omega)
      left_inv := fun C => SubspaceFlagChain.ext (funext fun i => by
        fin_cases i
        · rfl
        · rfl)
      right_inv := fun ⟨_, _⟩ => rfl }
  exact eSigma.trans ((Equiv.sigmaCongrRight (pointsOnPlaneEquiv F)).trans
    (Equiv.sigmaEquivProd (ProjectivePlaneLine F) (ProperSubspace F 2)))

/-- Finite type structure on `SubspaceFlagChain F n k` over a finite field `F`. -/
noncomputable local instance instFintypeFlagChain (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    Fintype (SubspaceFlagChain F n k) :=
  Fintype.ofInjective SubspaceFlagChain.subspace fun _ _ h => SubspaceFlagChain.ext h

/-- Incident point-line flag count `|SubspaceFlagChain F 3 1| = (q + 1) * (q^2 + q + 1)`. -/
theorem natCard_subspaceFlagChain_three_one (F : Type*) [Field F] [Fintype F] :
    Nat.card (SubspaceFlagChain F 3 1) =
      (Fintype.card F + 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  rw [Nat.card_congr (flagThreeOneEquivLineProd F), Nat.card_prod, natCard_projectivePlaneLine,
    natCard_properSubspace_two, mul_comm]

/-- **Solomon–Tits Reduced Euler Characteristic Identity for `GL_3(𝔽_q)`**. -/
theorem solomon_tits_euler_char_three (q : ℤ) :
    1 - ((q ^ 2 + q + 1) + (q ^ 2 + q + 1)) + (q + 1) * (q ^ 2 + q + 1) =
      (-1 : ℤ) ^ 2 * q ^ Nat.choose 3 2 := by
  rw [show Nat.choose 3 2 = 3 by decide]
  ring

/-- Characteristic `0`-chain `δ_W` of a vertex `W : ProperSubspace F 3`. -/
noncomputable def deltaVertex {F : Type*} [Field F] (W₀ : ProperSubspace F 3) : ProperSubspace F 3 →
    ℚ := fun W => @ite ℚ (W = W₀) (Classical.propDecidable _) 1 0

/-- Simplicial boundary `∂_1` sending `e = (W_0 < W_1)` to `δ_{W_1} - δ_{W_0}`. -/
noncomputable def incidenceBoundary (F : Type*) [Field F] [Fintype F] : (SubspaceFlagChain F 3 1 →
    ℚ) →ₗ[ℚ] (ProperSubspace F 3 → ℚ) where
  toFun c := ∑ e : SubspaceFlagChain F 3 1,
    c e • (deltaVertex (e.subspace 1) - deltaVertex (e.subspace 0))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

/-- `ℚ`-linear vertex augmentation `f ↦ ∑ W, f W` on `0`-chains of `𝒯_3(F)`. -/
noncomputable def vertexAugmentationThree (F : Type*) [Field F] [Fintype F] : (ProperSubspace F 3 →
    ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ W : ProperSubspace F 3, f W
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Bipartite `1`-cycle space `IncidenceCycleSpace F = ker(incidenceBoundary F)`. -/
noncomputable abbrev IncidenceCycleSpace (F : Type*) [Field F] [Fintype F] : Submodule ℚ
    (SubspaceFlagChain F 3 1 → ℚ) := LinearMap.ker (incidenceBoundary F)

private lemma vertexAugmentationThree_delta {F : Type*} [Field F] [Fintype F] (W₀ : ProperSubspace F
    3) : vertexAugmentationThree F (deltaVertex W₀) = 1 := by
  change (∑ W : ProperSubspace F 3, @ite ℚ (W = W₀) (Classical.propDecidable _) 1 0) = 1
  rw [Finset.sum_eq_single W₀ (fun _ _ hne => by simp [hne])
    (fun h => (h (Finset.mem_univ W₀)).elim)]
  simp

private lemma edge_diff_mem_of_le_finrank_ne {F : Type*} [Field F] [Fintype F] {P H : ProperSubspace
    F 3} (hle : P.1 ≤ H.1) (hne : finrank F P.1 ≠ finrank F H.1) : deltaVertex H - deltaVertex P ∈
    LinearMap.range (incidenceBoundary F) := by
  let e₀ := mkEdgeThree P H (lt_of_le_of_ne hle fun h =>
    hne (congrArg (fun S : ProperSubspace F 3 => finrank F S.1) h))
  refine ⟨fun e => @ite ℚ (e = e₀) (Classical.propDecidable _) 1 0, ?_⟩
  change (∑ e : SubspaceFlagChain F 3 1, (@ite ℚ (e = e₀) (Classical.propDecidable _) 1 0) •
    (deltaVertex (e.subspace 1) - deltaVertex (e.subspace 0))) = _
  rw [Finset.sum_eq_single e₀ (fun _ _ hne' => by simp [hne'])
    (fun h => (h (Finset.mem_univ e₀)).elim)]
  simp [e₀, mkEdgeThree]

/-- **Connectedness of `𝒯_3(F)` (`H̃_0 = 0`)**: `range(incidenceBoundary) = ker(augmentation)`. -/
theorem range_incidenceBoundary_eq_ker_augmentation (F : Type*) [Field F] [Fintype F] :
    LinearMap.range (incidenceBoundary F) = LinearMap.ker (vertexAugmentationThree F) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker]
    change vertexAugmentationThree F (∑ e : SubspaceFlagChain F 3 1,
      c e • (deltaVertex (e.subspace 1) - deltaVertex (e.subspace 0))) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [map_smul, map_sub, vertexAugmentationThree_delta, vertexAugmentationThree_delta, sub_self,
      smul_zero]
  · intro f hf
    rw [LinearMap.mem_ker] at hf
    let P₀ : ProperSubspace F 3 := (standardCoordinateFlag F 3 (by decide)).subspace 0
    have hP₀ : finrank F P₀.1 = 1 :=
      (standardCoordinateFlag F 3 (by decide)).finrank_eq_of_maximal 0
    have hpoint : ∀ P : ProperSubspace F 3, finrank F P.1 = 1 →
        deltaVertex P - deltaVertex P₀ ∈ LinearMap.range (incidenceBoundary F) := fun P hP => by
      by_cases hPP : P = P₀
      · exact hPP ▸ (sub_self (deltaVertex P) ▸ Submodule.zero_mem _)
      · have hinf0 : finrank F ↥(P.1 ⊓ P₀.1) = 0 := by
          have hle := Submodule.finrank_mono (inf_le_left : P.1 ⊓ P₀.1 ≤ P.1)
          by_contra hnz
          have h1 : finrank F ↥(P.1 ⊓ P₀.1) = 1 := by omega
          exact hPP (Subtype.ext ((Submodule.eq_of_le_of_finrank_eq inf_le_left
            (h1.trans hP.symm)).symm.trans (Submodule.eq_of_le_of_finrank_eq inf_le_right
              (h1.trans hP₀.symm))))
        have hsup : finrank F ↥(P.1 ⊔ P₀.1) = 2 := by
          have hgr := Submodule.finrank_sup_add_finrank_inf_eq P.1 P₀.1
          omega
        let H : ProperSubspace F 3 := ⟨P.1 ⊔ P₀.1, proper_of_finrank (by omega) (by omega)⟩
        have hHr : finrank F H.1 = 2 := hsup
        have he1 := edge_diff_mem_of_le_finrank_ne (P := P₀) (H := H) le_sup_right (by omega)
        have he2 := edge_diff_mem_of_le_finrank_ne (P := P) (H := H) le_sup_left (by omega)
        exact (show deltaVertex P - deltaVertex P₀ =
          (deltaVertex H - deltaVertex P₀) - (deltaVertex H - deltaVertex P) by abel) ▸
            Submodule.sub_mem _ he1 he2
    have hdiff_all : ∀ W : ProperSubspace F 3,
        deltaVertex W - deltaVertex P₀ ∈ LinearMap.range (incidenceBoundary F) := fun W => by
      by_cases hW1 : finrank F W.1 = 1
      · exact hpoint W hW1
      · have hW2 : finrank F W.1 = 2 := by
          have hlo := W.one_le_finrank
          have hhi := W.finrank_lt
          omega
        obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot W.2.1
        let P₁ : ProperSubspace F 3 :=
          ⟨Submodule.span F ({x} : Set (Fin 3 → F)), proper_span_singleton (by decide) hx0⟩
        have hP₁ : finrank F P₁.1 = 1 := finrank_span_singleton hx0
        have hedge := edge_diff_mem_of_le_finrank_ne (P := P₁) (H := W)
          ((Submodule.span_singleton_le_iff_mem x W.1).mpr hxW) (by omega)
        exact (show deltaVertex W - deltaVertex P₀ =
          (deltaVertex W - deltaVertex P₁) + (deltaVertex P₁ - deltaVertex P₀) by abel) ▸
            Submodule.add_mem _ hedge (hpoint P₁ hP₁)
    have hf_decomp : f = ∑ W : ProperSubspace F 3, f W • (deltaVertex W - deltaVertex P₀) := by
      ext U
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib]
      have h1 : (∑ W : ProperSubspace F 3, f W * deltaVertex W U) = f U := by
        rw [Finset.sum_eq_single U (fun W _ hWU => by simp [deltaVertex, Ne.symm hWU])
          (fun hm => (hm (Finset.mem_univ U)).elim)]
        simp [deltaVertex]
      have hf0 : ∑ W : ProperSubspace F 3, f W = 0 := hf
      rw [h1, ← Finset.sum_mul, hf0, zero_mul, sub_zero]
    rw [hf_decomp]
    exact Submodule.sum_mem _ fun W _ => Submodule.smul_mem _ (f W) (hdiff_all W)

/-- **Solomon–Tits Rank (`n = 3`)**: `finrank ℚ (IncidenceCycleSpace F) = (Fintype.card F) ^ 3`. -/
theorem finrank_incidenceCycleSpace (F : Type*) [Field F] [Fintype F] : finrank ℚ
    (IncidenceCycleSpace F) = (Fintype.card F) ^ 3 := by
  have haug_surj : Function.Surjective (vertexAugmentationThree F) := fun r => by
    let P₀ : ProperSubspace F 3 := (standardCoordinateFlag F 3 (by decide)).subspace 0
    refine ⟨r • deltaVertex P₀, ?_⟩
    rw [map_smul, vertexAugmentationThree_delta, smul_eq_mul, mul_one]
  have hrn_aug := LinearMap.finrank_range_add_finrank_ker (vertexAugmentationThree F)
  rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self,
    Module.finrank_pi (R := ℚ), ← Nat.card_eq_fintype_card, natCard_properSubspace_three] at hrn_aug
  have hrn_bd := LinearMap.finrank_range_add_finrank_ker (incidenceBoundary F)
  rw [range_incidenceBoundary_eq_ker_augmentation, Module.finrank_pi (R := ℚ),
    ← Nat.card_eq_fintype_card, natCard_subspaceFlagChain_three_one] at hrn_bd
  change _ + finrank ℚ (IncidenceCycleSpace F) = _ at hrn_bd
  zify at hrn_aug hrn_bd ⊢
  linarith

/-! ## §3. Quillen's Arithmetic Cusp-Orbit Finiteness and Steinitz Class Bijection -/

/-- Canonical group homomorphism `GL (Fin n) (𝓞 F) →* GL (Fin n) F` for a number field `F`. -/
def glRingOfIntegersToField (F : Type*) [Field F] (n : ℕ) : GL (Fin n) (𝓞 F) →* GL (Fin n) F :=
  Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F)

/-- Coordinate `𝓞 F`-fractional ideal generated by `v 0, …, v (n - 1)` in `F`. -/
noncomputable def lineFractionalIdeal {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : Fin n → F)
    : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanFinset (𝓞 F) Finset.univ v

@[scoped simp]
theorem lineFractionalIdeal_coe {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : Fin n → F) :
    (lineFractionalIdeal v : Submodule (𝓞 F) F) = Submodule.span (𝓞 F) (Set.range v) := by
  simp [lineFractionalIdeal]

theorem lineFractionalIdeal_ne_zero {F : Type*} [Field F] [NumberField F] {n : ℕ} {v : Fin n → F}
    (hv : v ≠ 0) : lineFractionalIdeal v ≠ 0 := by
  rw [lineFractionalIdeal, FractionalIdeal.spanFinset_ne_zero]
  by_contra hall
  push Not at hall
  exact hv (funext fun j => hall j (Finset.mem_univ j))

theorem lineFractionalIdeal_smul {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (c : F) (v : Fin n → F) :
    lineFractionalIdeal (c • v) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ c * lineFractionalIdeal v := by
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.coeToSubmodule_spanSingleton,
    lineFractionalIdeal_coe, lineFractionalIdeal_coe, Submodule.span_mul_span]
  exact congrArg (Submodule.span (𝓞 F)) (Set.ext fun _ => by simp)

/-- **Exact `GL_n(𝓞 F)`-Invariance of `lineFractionalIdeal`**. -/
@[scoped simp] theorem lineFractionalIdeal_glAct {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (𝓞 F)) (v : Fin n → F) :
    lineFractionalIdeal ((glRingOfIntegersToField F n g : Matrix (Fin n) (Fin n) F) *ᵥ v) =
      lineFractionalIdeal v := by
  have hle : ∀ (h : GL (Fin n) (𝓞 F)) (w : Fin n → F),
      lineFractionalIdeal ((glRingOfIntegersToField F n h : Matrix (Fin n) (Fin n) F) *ᵥ w) ≤
        lineFractionalIdeal w := fun h w => by
    rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, lineFractionalIdeal_coe,
      lineFractionalIdeal_coe, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change (∑ j : Fin n, algebraMap (𝓞 F) F ((h : Matrix (Fin n) (Fin n) (𝓞 F)) i j) * w j) ∈ _
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  apply le_antisymm (hle g v)
  have hinv := hle g⁻¹ ((glRingOfIntegersToField F n g : Matrix (Fin n) (Fin n) F) *ᵥ v)
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    Matrix.one_mulVec] at hinv

/-- **Steinitz coordinate ideal class** `[lineFractionalIdeal v] ∈ ClassGroup (𝓞 F)`. -/
noncomputable def lineSteinitzClass {F : Type*} [Field F] [NumberField F] {n : ℕ} (v : Fin n → F)
    (hv : v ≠ 0) : ClassGroup (𝓞 F) :=
  ClassGroup.mk F (Units.mk0 (lineFractionalIdeal v) (lineFractionalIdeal_ne_zero hv))

/-- **`Fˣ`-Scaling Invariance of `lineSteinitzClass`**. -/
@[scoped simp]
theorem lineSteinitzClass_smul {F : Type*} [Field F] [NumberField F] {n : ℕ} (c : Fˣ) {v :
    Fin n → F} (hv : v ≠ 0) : lineSteinitzClass ((c : F) • v) (smul_ne_zero c.ne_zero hv) =
    lineSteinitzClass v hv := by
  dsimp only [lineSteinitzClass]
  have hu : Units.mk0 (lineFractionalIdeal ((c : F) • v))
      (lineFractionalIdeal_ne_zero (smul_ne_zero c.ne_zero hv)) =
      toPrincipalIdeal (𝓞 F) F c * Units.mk0 (lineFractionalIdeal v)
        (lineFractionalIdeal_ne_zero hv) := by
    ext
    simp [lineFractionalIdeal_smul]
  rw [hu, map_mul]
  have hprin : ClassGroup.mk F (toPrincipalIdeal (𝓞 F) F c) = 1 := by
    apply (ClassGroup.equiv F).injective
    rw [map_one, ClassGroup.equiv_mk]
    simp [QuotientGroup.eq_one_iff]
  rw [hprin, one_mul]

/-- **`GL_n(𝓞 F)`-Invariance of `lineSteinitzClass`**. -/
@[scoped simp] theorem lineSteinitzClass_glAct {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (𝓞 F)) {v : Fin n → F} (hv : v ≠ 0) :
    lineSteinitzClass ((glRingOfIntegersToField F n g : Matrix (Fin n) (Fin n) F) *ᵥ v)
      (fun hz => hv ((glLinearEquiv (glRingOfIntegersToField F n g)).map_eq_zero_iff.mp hz)) =
      lineSteinitzClass v hv :=
  congrArg (ClassGroup.mk F) (Units.ext (lineFractionalIdeal_glAct g v))

private lemma exists_span_pair_of_dedekind {R : Type*} [CommRing R] [IsDedekindDomain R] (I : Ideal
    R) (hI : I ≠ ⊥) : ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ Ideal.span ({a, b} : Set R) = I := by
  let _ : DecidableEq (Ideal R) := Classical.decEq (Ideal R)
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have ha_ne : Ideal.span ({a} : Set R) ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha0
  obtain ⟨K, hIK⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
  have hK0 : K ≠ ⊥ := fun hK => ha_ne (by rw [hIK, hK, Ideal.mul_bot])
  let s : Finset (Ideal R) := (UniqueFactorizationMonoid.normalizedFactors K).toFinset
  have hmax : ∀ P : s, P.1.IsMaximal := fun ⟨P, hP⟩ =>
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
    (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  have hx_ex : ∀ P : s, ∃ x ∈ I, x ∉ I * P.1 := fun P => by
    have hlt : I * P.1 < I := Ideal.dvdNotUnit_iff_lt.mp
      ⟨hI, P.1, mt Ideal.isUnit_iff.mp (hmax P).ne_top, rfl⟩
    by_contra hall
    push Not at hall
    exact hlt.not_ge hall
  choose xFun hxI hxNot using hx_ex
  have hcop : Pairwise (Function.onFun IsCoprime fun P : s => P.1) := fun P Q hne =>
    Ideal.isCoprime_iff_sup_eq.mpr ((hmax P).coprime_of_ne (hmax Q) (Subtype.coe_injective.ne hne))
  have he_ex : ∀ P : s, ∃ e : R, ∀ Q : s, e - (if Q = P then 1 else 0) ∈ Q.1 := fun P =>
    Ideal.exists_forall_sub_mem_ideal hcop (fun Q => if Q = P then 1 else 0)
  choose eFun heFun using he_ex
  let b : R := ∑ P : s, eFun P * xFun P
  have hbI : b ∈ I := Submodule.sum_mem I fun P _ => Ideal.mul_mem_left I (eFun P) (hxI P)
  refine ⟨a, b, Or.inl ha0, ?_⟩
  have hle : Ideal.span ({a, b} : Set R) ≤ I :=
    Ideal.span_le.mpr fun y hy => hy.elim (fun h => h ▸ haI) (fun h => h ▸ hbI)
  have hsub_ab : Ideal.span ({a} : Set R) ≤ Ideal.span ({a, b} : Set R) :=
    Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert a {b}))
  have hne : Ideal.span ({a, b} : Set R) ≠ ⊥ := ne_bot_of_le_ne_bot ha_ne hsub_ab
  obtain ⟨M, hIM⟩ := Ideal.dvd_iff_le.mpr hle
  have hM0 : M ≠ ⊥ := fun hM => hne (by rw [hIM, hM, Ideal.mul_bot])
  by_cases hMt : M = ⊤
  · rw [hIM, hMt, Ideal.mul_top]
  · obtain ⟨P, hPM⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors hM0 (mt Ideal.isUnit_iff.mp hMt)
    have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPM
    have hMP : M ≤ P :=
      Ideal.dvd_iff_le.mp (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPM)
    have hIK_le : I * K ≤ I * P := hIK ▸ hsub_ab.trans (hIM ▸ Ideal.mul_mono_right hMP)
    have hPK_dvd : P ∣ K := (mul_dvd_mul_iff_left hI).mp (Ideal.dvd_iff_le.mpr hIK_le)
    have hPs : P ∈ s := Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hK0).mpr
      ⟨Ideal.isPrime_of_prime hp, Ideal.le_of_dvd hPK_dvd⟩)
    let P₀ : s := ⟨P, hPs⟩
    have hb_IP : b ∈ I * P := Ideal.mul_mono_right hMP
      (hIM ▸ Ideal.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b)))
    have hdiff : b - xFun P₀ ∈ I * P := by
      have hsplit : b - xFun P₀ = (eFun P₀ - 1) * xFun P₀ +
          ∑ Q ∈ Finset.univ.erase P₀, eFun Q * xFun Q := by
        dsimp only [b]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P₀)]
        ring
      rw [hsplit, mul_comm I P]
      refine Submodule.add_mem _ (Ideal.mul_mem_mul (by simpa using heFun P₀ P₀) (hxI P₀)) ?_
      refine Submodule.sum_mem _ fun Q hQ => Ideal.mul_mem_mul ?_ (hxI Q)
      simpa [Ne.symm (Finset.ne_of_mem_erase hQ)] using heFun Q P₀
    have hx_in : xFun P₀ ∈ I * P := by
      have heq : xFun P₀ = b - (b - xFun P₀) := by ring
      exact heq ▸ Submodule.sub_mem _ hb_IP hdiff
    exact (hxNot P₀ hx_in).elim

/-- **Surjectivity of `lineSteinitzClass` for `n ≥ 2`**. -/
theorem lineSteinitzClass_surjective (F : Type*) [Field F] [NumberField F] {n : ℕ} (hn : 2 ≤ n) (C :
    ClassGroup (𝓞 F)) : ∃ (v : Fin n → F) (hv : v ≠ 0), lineSteinitzClass v hv = C := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  obtain ⟨a, b, hab_nz, hab_span⟩ := exists_span_pair_of_dedekind (I : Ideal (𝓞 F))
    (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
  let v : Fin n → F := fun j => if (j : ℕ) = 0 then algebraMap (𝓞 F) F a else algebraMap (𝓞 F) F b
  have hv0 : v ≠ 0 := fun hz => by
    rcases hab_nz with ha | hb
    · exact ha (IsFractionRing.injective (𝓞 F) F (by simpa [v] using congrFun hz ⟨0, by omega⟩))
    · exact hb (IsFractionRing.injective (𝓞 F) F (by simpa [v] using congrFun hz ⟨1, by omega⟩))
  refine ⟨v, hv0, ?_⟩
  have hfrac : lineFractionalIdeal v = (I : FractionalIdeal (𝓞 F)⁰ F) := by
    apply FractionalIdeal.coeToSubmodule_injective
    dsimp only
    rw [lineFractionalIdeal_coe, FractionalIdeal.coeToSubmodule_coeIdeal, ← hab_span]
    change Submodule.span (𝓞 F) (Set.range v) =
      Submodule.map (Algebra.linearMap (𝓞 F) F) (Submodule.span (𝓞 F) ({a, b} : Set (𝓞 F)))
    rw [Submodule.map_span]
    congr 1
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl⟩
      by_cases hj0 : (j : ℕ) = 0
      · exact ⟨a, Set.mem_insert a {b}, by simp [v, hj0]⟩
      · exact ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b), by simp [v, hj0]⟩
    · rintro ⟨r, rfl | rfl, rfl⟩
      · exact ⟨⟨0, by omega⟩, by simp [v]⟩
      · exact ⟨⟨1, by omega⟩, by simp [v]⟩
  dsimp only [lineSteinitzClass]
  rw [show Units.mk0 (lineFractionalIdeal v) (lineFractionalIdeal_ne_zero hv0) =
    FractionalIdeal.mk0 F I from Units.ext hfrac, ClassGroup.mk_mk0]

private lemma exists_inv_lin_comb_eq_one {F : Type*} [Field F] [NumberField F] {v : Fin 2 → F}
    (hv : v ≠ 0) :
    ∃ α β : F, α ∈ (lineFractionalIdeal v)⁻¹ ∧ β ∈ (lineFractionalIdeal v)⁻¹ ∧
      v 0 * α + v 1 * β = 1 := by
  let I : FractionalIdeal (𝓞 F)⁰ F := lineFractionalIdeal v
  let J : FractionalIdeal (𝓞 F)⁰ F := I⁻¹
  have hmul : I * J = 1 := mul_inv_cancel₀ (lineFractionalIdeal_ne_zero hv)
  let S : Submodule (𝓞 F) F := (J : Submodule (𝓞 F) F).map (LinearMap.mulLeft (𝓞 F) (v 0)) ⊔ (J :
    Submodule (𝓞 F) F).map (LinearMap.mulLeft (𝓞 F) (v 1))
  have hle : ((I * J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≤ S := by
    rw [FractionalIdeal.coeToSubmodule_mul, Submodule.mul_le]
    intro x hx y hy
    have hx' : x ∈ Submodule.span (𝓞 F) (Set.range v) := by rwa [← lineFractionalIdeal_coe]
    have hspan : Submodule.span (𝓞 F) (Set.range v) ≤ S.comap (LinearMap.mulRight (𝓞 F) y) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.mem_sup_left ⟨y, hy, rfl⟩
      · exact Submodule.mem_sup_right ⟨y, hy, rfl⟩
    exact hspan hx'
  obtain ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, hxy⟩ :=
    Submodule.mem_sup.mp (hle (hmul ▸ FractionalIdeal.coe_mem_one (𝓞 F)⁰ 1))
  exact ⟨α, β, hα, hβ, hxy⟩

private lemma exists_sl_ringOfIntegers_of_eq_lineFractionalIdeal {F : Type*} [Field F]
    [NumberField F] {v w : Fin 2 → F} (hv : v ≠ 0)
    (hEq : lineFractionalIdeal v = lineFractionalIdeal w) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F),
      (glRingOfIntegersToField F 2 (Matrix.SpecialLinearGroup.toGL γ) :
        Matrix (Fin 2) (Fin 2) F) *ᵥ w = v := by
  have hw : w ≠ 0 := fun hw0 => lineFractionalIdeal_ne_zero hv (by
    rw [hEq, hw0, lineFractionalIdeal]
    exact FractionalIdeal.spanFinset_eq_zero.mpr fun _ _ => rfl)
  obtain ⟨α, β, hα, hβ, hab⟩ := exists_inv_lin_comb_eq_one hv
  obtain ⟨γ₀, δ₀, hγ₀, hδ₀, hcd⟩ := exists_inv_lin_comb_eq_one hw
  rw [← hEq] at hγ₀ hδ₀
  let I : FractionalIdeal (𝓞 F)⁰ F := lineFractionalIdeal v
  have hv_mem : ∀ i : Fin 2, v i ∈ I := fun i => Submodule.subset_span ⟨i, Finset.mem_univ i, rfl⟩
  have hw_mem : ∀ i : Fin 2, w i ∈ I := fun i => by
    change w i ∈ lineFractionalIdeal v
    rw [hEq]
    exact Submodule.subset_span ⟨i, Finset.mem_univ i, rfl⟩
  have hp : ∀ {p q : F}, p ∈ I → q ∈ I⁻¹ → p * q ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    fun h1 h2 =>
      mul_inv_cancel₀ (lineFractionalIdeal_ne_zero hv) ▸ FractionalIdeal.mul_mem_mul h1 h2
  obtain ⟨m00, hm00⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    (mul_comm γ₀ (v 0) ▸ Submodule.add_mem _ (hp (hv_mem 0) hγ₀) (hp (hw_mem 1) hβ))
  obtain ⟨m01, hm01⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    (mul_comm δ₀ (v 0) ▸ Submodule.sub_mem _ (hp (hv_mem 0) hδ₀) (hp (hw_mem 0) hβ))
  obtain ⟨m10, hm10⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    (mul_comm γ₀ (v 1) ▸ Submodule.sub_mem _ (hp (hv_mem 1) hγ₀) (hp (hw_mem 1) hα))
  obtain ⟨m11, hm11⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    (mul_comm δ₀ (v 1) ▸ Submodule.add_mem _ (hp (hv_mem 1) hδ₀) (hp (hw_mem 0) hα))
  let M : Matrix (Fin 2) (Fin 2) (𝓞 F) := Matrix.of ![![m00, m01], ![m10, m11]]
  have hdetM : M.det = 1 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [map_one, Matrix.det_fin_two_of]
    simp only [map_sub, map_mul, hm00, hm01, hm10, hm11]
    linear_combination (w 0 * γ₀ + w 1 * δ₀) * hab + hcd
  let G : Matrix (Fin 2) (Fin 2) F :=
    glRingOfIntegersToField F 2 (Matrix.SpecialLinearGroup.toGL ⟨M, hdetM⟩)
  refine ⟨⟨M, hdetM⟩, vecTwo_ext ?_ ?_⟩
  · have hrow0 : (G *ᵥ w) 0 = algebraMap (𝓞 F) F m00 * w 0 + algebraMap (𝓞 F) F m01 * w 1 := by
      simp [G, glRingOfIntegersToField, Matrix.SpecialLinearGroup.toGL, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, M]
    change (G *ᵥ w) 0 = v 0
    rw [hrow0, hm00, hm01]
    linear_combination v 0 * hcd
  · have hrow1 : (G *ᵥ w) 1 = algebraMap (𝓞 F) F m10 * w 0 + algebraMap (𝓞 F) F m11 * w 1 := by
      simp [G, glRingOfIntegersToField, Matrix.SpecialLinearGroup.toGL, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, M]
    change (G *ᵥ w) 1 = v 1
    rw [hrow1, hm10, hm11]
    linear_combination v 1 * hcd

/-- Well-defined **Steinitz ideal-class invariant** `ProperSubspace F 2 → ClassGroup (𝓞 F)`. -/
noncomputable def ProjectiveLineSteinitzClass (F : Type*) [Field F] [NumberField F] (L :
    ProperSubspace F 2) : ClassGroup (𝓞 F) :=
  lineSteinitzClass (Submodule.exists_mem_ne_zero_of_ne_bot L.2.1).choose
    (Submodule.exists_mem_ne_zero_of_ne_bot L.2.1).choose_spec.2

theorem projectiveLineSteinitzClass_eq_of_mem {F : Type*} [Field F] [NumberField F] (L :
    ProperSubspace F 2) {v : Fin 2 → F} (hvL : v ∈ L.1) (hv : v ≠ 0) : ProjectiveLineSteinitzClass F
    L = lineSteinitzClass v hv := by
  dsimp only [ProjectiveLineSteinitzClass]
  set w := (Submodule.exists_mem_ne_zero_of_ne_bot L.2.1).choose
  have hwL : w ∈ L.1 := (Submodule.exists_mem_ne_zero_of_ne_bot L.2.1).choose_spec.1
  have hw0 : w ≠ 0 := (Submodule.exists_mem_ne_zero_of_ne_bot L.2.1).choose_spec.2
  have hspan := eq_span_of_mem_finrank_one (finrank_properSubspace_two L) hvL hv
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hwL)
  have hc0 : c ≠ 0 := fun hcz => hw0 (by rw [← hc, hcz, zero_smul])
  have hw_eq : w = (Units.mk0 c hc0 : F) • v := hc.symm
  have hcongr := congrArg (fun z : {u : Fin 2 → F // u ≠ 0} => lineSteinitzClass z.1 z.2)
    (Subtype.ext hw_eq : (⟨w, hw0⟩ : {u : Fin 2 → F // u ≠ 0}) = ⟨(Units.mk0 c hc0 : F) • v,
    smul_ne_zero (Units.mk0 c hc0).ne_zero hv⟩)
  exact hcongr.trans (lineSteinitzClass_smul (Units.mk0 c hc0) hv)

private lemma exists_sl_ringOfIntegers_map_line_of_eq_class {F : Type*} [Field F] [NumberField F]
    {L₁ L₂ : ProperSubspace F 2}
    (hEq : ProjectiveLineSteinitzClass F L₁ = ProjectiveLineSteinitzClass F L₂) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) (𝓞 F),
      glActProperSubspace (glRingOfIntegersToField F 2 (Matrix.SpecialLinearGroup.toGL γ)) L₁ =
        L₂ := by
  obtain ⟨v₁, hv₁L, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot L₁.2.1
  obtain ⟨v₂, hv₂L, hv₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot L₂.2.1
  rw [projectiveLineSteinitzClass_eq_of_mem L₁ hv₁L hv₁0,
    projectiveLineSteinitzClass_eq_of_mem L₂ hv₂L hv₂0] at hEq
  dsimp only [lineSteinitzClass] at hEq
  let u₁ := Units.mk0 (lineFractionalIdeal v₁) (lineFractionalIdeal_ne_zero hv₁0)
  let u₂ := Units.mk0 (lineFractionalIdeal v₂) (lineFractionalIdeal_ne_zero hv₂0)
  have heq1 : ClassGroup.equiv F (ClassGroup.mk F (u₁⁻¹ * u₂)) = 1 := by
    rw [map_mul, map_inv, inv_mul_eq_one.mpr hEq, map_one]
  rw [ClassGroup.equiv_mk, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    MonoidHom.mem_range] at heq1
  obtain ⟨c, hc⟩ := heq1
  have hval := congrArg Units.val hc
  simp only [coe_toPrincipalIdeal, Units.coe_mapEquiv, RingEquiv.coe_toMulEquiv,
    FractionalIdeal.canonicalEquiv_self, RingEquiv.refl_apply, Units.val_mul] at hval
  have hfrac : lineFractionalIdeal ((c : F) • v₁) = lineFractionalIdeal v₂ := by
    have hm :=
      congrArg (fun z : FractionalIdeal (𝓞 F)⁰ F => z * (u₁ : FractionalIdeal (𝓞 F)⁰ F)) hval
    have hu1 : (↑u₁⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (u₁ : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
      exact_mod_cast Units.inv_mul u₁
    rw [lineFractionalIdeal_smul]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F) * (u₁ : FractionalIdeal (𝓞 F)⁰ F) = u₂.1
    rw [hm, mul_right_comm, hu1, one_mul]
  have hcv₁0 : (c : F) • v₁ ≠ 0 := smul_ne_zero c.ne_zero hv₁0
  obtain ⟨γ, hγ⟩ := exists_sl_ringOfIntegers_of_eq_lineFractionalIdeal hcv₁0 hfrac
  refine ⟨γ⁻¹, Subtype.ext ?_⟩
  have hact : (glRingOfIntegersToField F 2 (Matrix.SpecialLinearGroup.toGL γ⁻¹) :
      Matrix (Fin 2) (Fin 2) F) *ᵥ ((c : F) • v₁) = v₂ := by
    rw [← hγ, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel,
      map_one, map_one, Units.val_one, Matrix.one_mulVec]
  rw [glActProperSubspace_coe, ← eq_span_of_mem_finrank_one (finrank_properSubspace_two L₁)
    (L₁.1.smul_mem (c : F) hv₁L) hcv₁0, ← eq_span_of_mem_finrank_one (finrank_properSubspace_two L₂)
    hv₂L hv₂0, Submodule.map_span, Set.image_singleton]
  exact congrArg (Submodule.span F) (congrArg Set.singleton hact)

/-- **Steinitz Cusp Equivalence**: equal Steinitz class iff equal `GL_2(𝓞 F)`-orbit. -/
theorem projectiveLineSteinitzClass_eq_iff_orbit {F : Type*} [Field F] [NumberField F]
    (L₁ L₂ : ProperSubspace F 2) :
    ProjectiveLineSteinitzClass F L₁ = ProjectiveLineSteinitzClass F L₂ ↔ ∃ g : GL (Fin 2) (𝓞 F),
        glActProperSubspace (glRingOfIntegersToField F 2 g) L₁ = L₂ := by
  refine ⟨fun hEq => ?_, fun ⟨g, hg⟩ => ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_sl_ringOfIntegers_map_line_of_eq_class hEq
    exact ⟨Matrix.SpecialLinearGroup.toGL γ, hγ⟩
  · subst hg
    obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot L₁.2.1
    let w : Fin 2 → F := (glRingOfIntegersToField F 2 g : Matrix (Fin 2) (Fin 2) F) *ᵥ v
    have hw0 : w ≠ 0 :=
      fun hz => hv0 ((glLinearEquiv (glRingOfIntegersToField F 2 g)).map_eq_zero_iff.mp hz)
    rw [projectiveLineSteinitzClass_eq_of_mem (glActProperSubspace (glRingOfIntegersToField F 2 g)
      L₁) (Submodule.mem_map_of_mem hvL) hw0, projectiveLineSteinitzClass_eq_of_mem L₁ hvL hv0]
    exact (lineSteinitzClass_glAct g hv0).symm

/-- Canonical group homomorphism `GL (Fin n) ℤ →* GL (Fin n) ℚ`. -/
def glIntToRat (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) ℚ :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)

/-- Canonical group homomorphism `SL (Fin 2) ℤ →* GL (Fin 2) ℚ`. -/
def slTwoIntToGLRat : Matrix.SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℚ :=
  (glIntToRat 2).comp Matrix.SpecialLinearGroup.toGL

private lemma classNumber_rat_eq_one : NumberField.classNumber ℚ = 1 :=
  NumberField.classNumber_eq_one_iff.mpr
    (IsPrincipalIdealRing.of_surjective _ Rat.ringOfIntegersEquiv.symm.surjective)

/-- **Bézout Cusp Transitivity over `ℤ`**: `SL_2(ℤ)` acts transitively on `ProperSubspace ℚ 2`. -/
theorem exists_sl_two_int_map_line (L₁ L₂ : ProperSubspace ℚ 2) :
    ∃ γ : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      glActProperSubspace (slTwoIntToGLRat γ) L₁ = L₂ := by
  have hsub : Subsingleton (ClassGroup (𝓞 ℚ)) :=
    Fintype.card_le_one_iff_subsingleton.mp classNumber_rat_eq_one.le
  obtain ⟨γ₀, hγ₀⟩ := exists_sl_ringOfIntegers_map_line_of_eq_class (F := ℚ) (Subsingleton.elim _ _)
  refine ⟨Matrix.SpecialLinearGroup.map Rat.ringOfIntegersEquiv.toRingHom γ₀, ?_⟩
  have hmap : slTwoIntToGLRat (Matrix.SpecialLinearGroup.map Rat.ringOfIntegersEquiv.toRingHom γ₀) =
      glRingOfIntegersToField ℚ 2 (Matrix.SpecialLinearGroup.toGL γ₀) := by
    ext i j
    simp [slTwoIntToGLRat, glIntToRat, glRingOfIntegersToField, Matrix.SpecialLinearGroup.toGL,
      Rat.ringOfIntegersEquiv_apply_coe]
  rwa [hmap]

/-- **Transitivity of `GL_2(ℤ)` on `ProperSubspace ℚ 2` (`ℙ¹(ℚ)`)**. -/
theorem exists_gl_two_int_map_line (L₁ L₂ : ProperSubspace ℚ 2) : ∃ g : GL (Fin 2) ℤ,
    glActProperSubspace (glIntToRat 2 g) L₁ = L₂ := by
  obtain ⟨γ, hγ⟩ := exists_sl_two_int_map_line L₁ L₂
  exact ⟨Matrix.SpecialLinearGroup.toGL γ, hγ⟩

theorem projectiveLineSteinitzClass_surjective (F : Type*) [Field F] [NumberField F] :
    Function.Surjective (ProjectiveLineSteinitzClass F) := fun C => by
  obtain ⟨v, hv0, rfl⟩ := lineSteinitzClass_surjective F (le_refl 2) C
  let L : ProperSubspace F 2 :=
    ⟨Submodule.span F ({v} : Set (Fin 2 → F)), proper_span_singleton (le_refl 2) hv0⟩
  exact ⟨L, projectiveLineSteinitzClass_eq_of_mem L
    (Submodule.subset_span (Set.mem_singleton v)) hv0⟩

/-- Equivalence relation on `ProperSubspace F 2` generated by `GL (Fin 2) (𝓞 F)`. -/
def arithmeticLineSetoid (F : Type*) [Field F] : Setoid (ProperSubspace F 2) where
  r L₁ L₂ := ∃ g : GL (Fin 2) (𝓞 F), glActProperSubspace (glRingOfIntegersToField F 2 g) L₁ = L₂
  iseqv := ⟨fun _ => ⟨1, by simp⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by
      rw [← hg, ← glActProperSubspace_mul, ← map_mul, inv_mul_cancel, map_one,
        glActProperSubspace_one]⟩,
    fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₂ * g₁, by rw [map_mul, glActProperSubspace_mul, hg₁, hg₂]⟩⟩

/-- Arithmetic cusp quotient `ProperSubspace F 2 / GL_2(𝓞 F)`. -/
def ArithmeticProjectiveLineQuotient (F : Type*) [Field F] : Type _ :=
  Quotient (arithmeticLineSetoid F)

/-- **Hurwitz–Borel–Quillen Bijection**: `ArithmeticProjectiveLineQuotient F ≃ ClassGroup (𝓞 F)`. -/
noncomputable def arithmeticProjectiveLineQuotientEquivClassGroup (F : Type*) [Field F] [NumberField
    F] : ArithmeticProjectiveLineQuotient F ≃ ClassGroup (𝓞 F) :=
  Equiv.ofBijective (Quotient.lift (ProjectiveLineSteinitzClass F) fun L₁ L₂ h =>
      (projectiveLineSteinitzClass_eq_iff_orbit L₁ L₂).mpr h)
    ⟨Quotient.ind₂ fun L₁ L₂ h =>
        Quotient.sound ((projectiveLineSteinitzClass_eq_iff_orbit L₁ L₂).mp h),
      fun C => let ⟨L, hL⟩ := projectiveLineSteinitzClass_surjective F C
        ⟨Quotient.mk (arithmeticLineSetoid F) L, hL⟩⟩

/-- **Quillen's Arithmetic Cusp-Orbit Finiteness Theorem (`Quillen 1973 LNM 341, §3`)**. -/
theorem finite_gl_orbits_projective_lines (F : Type*) [Field F] [NumberField F] : Finite
    (ArithmeticProjectiveLineQuotient F) :=
  Finite.of_equiv (ClassGroup (𝓞 F)) (arithmeticProjectiveLineQuotientEquivClassGroup F).symm

/-- Exact cusp count `|ProperSubspace F 2 / GL_2(𝓞 F)| = NumberField.classNumber F`. -/
theorem natCard_gl_orbits_projective_lines (F : Type*) [Field F] [NumberField F] : Nat.card
    (ArithmeticProjectiveLineQuotient F) = NumberField.classNumber F := by
  rw [Nat.card_congr (arithmeticProjectiveLineQuotientEquivClassGroup F), Nat.card_eq_fintype_card,
    NumberField.classNumber]

/-- Over `ℚ`, `ArithmeticProjectiveLineQuotient ℚ` has exact cardinality `1`. -/
theorem natCard_gl_orbits_projective_lines_rat : Nat.card (ArithmeticProjectiveLineQuotient ℚ) = 1
    :=
  (natCard_gl_orbits_projective_lines ℚ).trans classNumber_rat_eq_one

/-! ## §4. Quillen's Finite-Field `K`-Theory Order Formula and Sharpness Contrast -/

/-- **Quillen's Finite-Field `K`-Theory Order Formula (`Quillen 1972, Ann. of Math. 96`)**. -/
def quillenFiniteFieldKOrder (q m : ℕ) : ℕ :=
  if m = 0 then 0 else if Even m then 1 else q ^ ((m + 1) / 2) - 1

@[scoped simp]
theorem quillenFiniteFieldKOrder_zero (q : ℕ) : quillenFiniteFieldKOrder q 0 = 0 := by rfl

/-- Even-degree vanishing law `|K_{2i}(𝔽_q)| = 1` for `i ≥ 1`. -/
@[scoped simp] theorem quillenFiniteFieldKOrder_two_mul {i : ℕ} (hi : 1 ≤ i) (q : ℕ) :
    quillenFiniteFieldKOrder q (2 * i) = 1 := by
  simp [quillenFiniteFieldKOrder, show 2 * i ≠ 0 by omega, show Even (2 * i) from ⟨i, by ring⟩]

/-- Odd-degree cyclotomic order formula `|K_{2i-1}(𝔽_q)| = q ^ i - 1` for `i ≥ 1`. -/
@[scoped simp] theorem quillenFiniteFieldKOrder_two_mul_sub_one {i : ℕ} (hi : 1 ≤ i) (q : ℕ) :
    quillenFiniteFieldKOrder q (2 * i - 1) = q ^ i - 1 := by
  have hnot_ev : ¬ Even (2 * i - 1) := fun ⟨k, hk⟩ => by omega
  simp [quillenFiniteFieldKOrder, show 2 * i - 1 ≠ 0 by omega, hnot_ev,
    show (2 * i - 1 + 1) / 2 = i by omega]

/-- Positivity of `quillenFiniteFieldKOrder q m` for `q ≥ 2` and `m ≥ 1`. -/
theorem quillenFiniteFieldKOrder_pos {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) : 0 <
    quillenFiniteFieldKOrder q m := by
  by_cases hev : Even m
  · simp [quillenFiniteFieldKOrder, show m ≠ 0 by omega, hev]
  · simp only [quillenFiniteFieldKOrder, show m ≠ 0 by omega, hev, ↓reduceIte]
    have hp : 2 ≤ q ^ ((m + 1) / 2) :=
      le_trans (by simp [hq] : 2 ≤ q ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    omega

/-- **Prime-to-Characteristic Coprimality** of `quillenFiniteFieldKOrder (p ^ f) (2 * i - 1)`. -/
theorem coprime_quillenFiniteFieldKOrder_odd {p f i : ℕ} (hp : 1 ≤ p) (hf : 1 ≤ f) (hi : 1 ≤ i) :
    Nat.Coprime p (quillenFiniteFieldKOrder (p ^ f) (2 * i - 1)) := by
  rw [quillenFiniteFieldKOrder_two_mul_sub_one hi, ← pow_mul]
  rcases eq_or_ne p 1 with rfl | hp1
  · exact Nat.coprime_one_left _
  · have hfi : 1 ≤ f * i := Nat.mul_le_mul hf hi
    obtain ⟨k, hk⟩ : ∃ k : ℕ, f * i = k + 1 := ⟨f * i - 1, by omega⟩
    rw [hk, pow_succ', Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    have hpk := Nat.one_le_pow k p hp
    have hge1 : 1 ≤ p * p ^ k := by nlinarith
    have hdvd := Nat.dvd_sub (dvd_mul_of_dvd_left (Nat.gcd_dvd_left p (p * p ^ k - 1)) (p ^ k))
      (Nat.gcd_dvd_right p (p * p ^ k - 1))
    rwa [show p * p ^ k - (p * p ^ k - 1) = 1 by omega] at hdvd

/-- **Galois Descent Divisibility Law**: `d ∣ f → |K_{2i-1}(𝔽_{q^d})| ∣ |K_{2i-1}(𝔽_{q^f})|`. -/
theorem quillenFiniteFieldKOrder_dvd_of_dvd {q d f : ℕ} (i : ℕ) (hd : d ∣ f) :
    quillenFiniteFieldKOrder (q ^ d) (2 * i - 1) ∣
      quillenFiniteFieldKOrder (q ^ f) (2 * i - 1) := by
  by_cases hi : i = 0
  · simp [hi]
  · have hi1 : 1 ≤ i := by omega
    obtain ⟨k, rfl⟩ := hd
    rw [quillenFiniteFieldKOrder_two_mul_sub_one hi1, quillenFiniteFieldKOrder_two_mul_sub_one hi1]
    have hdvd : q ^ (d * i) - 1 ∣ (q ^ (d * i)) ^ k - 1 ^ k :=
      @Nat.sub_dvd_pow_sub_pow (q ^ (d * i)) 1 k
    rwa [one_pow, ← pow_mul, show d * i * k = d * k * i by ring, pow_mul, pow_mul] at hdvd

/-- Over any infinite field `F` and `n ≥ 2`, `ProperSubspace F n` is infinite. -/
theorem infinite_properSubspace_of_infinite (F : Type*) [Field F] [Infinite F] {n : ℕ} (hn : 2 ≤ n)
    : Infinite (ProperSubspace F n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  let e0 : Fin n → F := Pi.single i0 (1 : F)
  let e1 : Fin n → F := Pi.single i1 (1 : F)
  let embed : F → ProperSubspace F n := fun t =>
    ⟨Submodule.span F ({e0 + t • e1} : Set (Fin n → F)),
      proper_span_singleton hn fun hz =>
        one_ne_zero (α := F) (by simpa [e0, e1, Pi.single_apply, h01] using congrFun hz i0)⟩
  refine Infinite.of_injective embed fun s t hst => ?_
  have hm : e0 + s • e1 ∈ (embed t).1 := by
    rw [← congrArg Subtype.val hst]
    exact Submodule.subset_span (Set.mem_singleton (e0 + s • e1))
  obtain ⟨c, hc⟩ := mem_span_singleton_apply_eq hm
  have hc0 : c = 1 := by simpa [e0, e1, Pi.single_apply, h01] using hc i0
  have hc1 : c * t = s := by simpa [e0, e1, Pi.single_apply, h01.symm] using hc i1
  exact (one_mul t ▸ hc0 ▸ hc1).symm

/-- `ProperSubspace ℚ 2` (`ℙ¹(ℚ)`) is infinite. -/
theorem infinite_properSubspace_rat_two : Infinite (ProperSubspace ℚ 2) :=
  infinite_properSubspace_of_infinite ℚ (le_refl 2)

/-- **Sharpness Contrast**: `ProperSubspace ℚ 2` is infinite with singleton `GL_2(ℤ)`-quotient. -/
theorem infinite_building_yet_singleton_cusp_rat : ¬ Finite (ProperSubspace ℚ 2) ∧ Nat.card
    (ArithmeticProjectiveLineQuotient ℚ) = 1 :=
  ⟨(@not_finite_iff_infinite (ProperSubspace ℚ 2)).mpr infinite_properSubspace_rat_two,
    natCard_gl_orbits_projective_lines_rat⟩
end PaperLib.Algebra.KTheory.SteinbergFlag
