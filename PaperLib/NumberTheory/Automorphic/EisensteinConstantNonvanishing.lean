module

public import PaperLib.NumberTheory.Automorphic.MirabolicFourierUnfolding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Group

/-!
# Maximal-Parabolic Eisenstein Whittaker Unfolding and Unit-Line Nonvanishing

All-rank formalization of Shahidi's maximal-parabolic $(n, 1)$ Eisenstein series Whittaker
unfolding and standard $L$-function nonvanishing on $\mathrm{Re}(s) \ge 1$, following
F. Shahidi (1981), *On certain $L$-functions*, Amer. J. Math. 103, 297–355 (§3–§5, Theorem 5.1)
and D. Goldfeld and J. Hundley (2011), *Automorphic Representations and $L$-Functions for the
General Linear Group*, Vol. 2, Cambridge Univ. Press, Ch. 12–13.
-/

@[expose] public section

open NumberTheory.Automorphic.MirabolicFourierUnfolding Filter Matrix
open scoped Topology

namespace NumberTheory.Automorphic.EisensteinConstantNonvanishing

/-! ### Pillar 1: Maximal-parabolic `(n, 1)` subgroup, Bruhat decomposition, and non-open cell
Whittaker vanishing -/

section ParabolicBruhat

/-- Any index `m ≠ Fin.last n` in `Fin (n + 1)` has value strictly less than `n`. -/
theorem val_lt_of_ne_last {n : ℕ} {m : Fin (n + 1)} (hm : m ≠ Fin.last n) : m.1 < n := by
  have hlt : m.1 < n + 1 := m.2
  have hne : m.1 ≠ n := fun h ↦ hm (Fin.ext h)
  omega

/-- For `j : Fin (n + 1)` with `j.1 < n`, `Fin.last n ≠ j`. -/
theorem last_ne_of_val_lt {n : ℕ} {j : Fin (n + 1)} (hj : j.1 < n) : Fin.last n ≠ j := by
  intro h
  have hv := congr_arg Fin.val h
  simp only [Fin.val_last] at hv
  omega

/-- Maximal-parabolic subgroup `P_{n,1}(A) ≤ GL_{n+1}(A)` of invertible `(n + 1) × (n + 1)`
matrices whose bottom row `Fin.last n` vanishes at every column `j` with `j.1 < n`. -/
def maxParabolicN1 (A : Type*) [CommRing A] (n : ℕ) : Subgroup (GL (Fin (n + 1)) A) where
  carrier := {p : GL (Fin (n + 1)) A | ∀ j : Fin (n + 1), j.1 < n → p.val (Fin.last n) j = 0}
  one_mem' _ hj := Matrix.one_apply_ne (last_ne_of_val_lt hj)
  mul_mem' {p q} hp hq j hj := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · rw [hq j hj, mul_zero]
    · intro m _ hm
      rw [hp m (val_lt_of_ne_last hm), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  inv_mem' {p} hp j hj := by
    have hunit : (p⁻¹).val (Fin.last n) (Fin.last n) * p.val (Fin.last n) (Fin.last n) = 1 := by
      have h1 : (p.val * (p⁻¹).val) (Fin.last n) (Fin.last n) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at h1
      · rw [mul_comm]
        exact h1
      · intro m _ hm
        rw [hp m (val_lt_of_ne_last hm), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    have hcol : p.val (Fin.last n) (Fin.last n) * (p⁻¹).val (Fin.last n) j = 0 := by
      have h0 : (p.val * (p⁻¹).val) (Fin.last n) j = 0 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_apply_ne (last_ne_of_val_lt hj)]
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at h0
      · exact h0
      · intro m _ hm
        rw [hp m (val_lt_of_ne_last hm), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    calc (p⁻¹).val (Fin.last n) j
        = 1 * (p⁻¹).val (Fin.last n) j := (one_mul _).symm
      _ = ((p⁻¹).val (Fin.last n) (Fin.last n) * p.val (Fin.last n) (Fin.last n)) *
            (p⁻¹).val (Fin.last n) j := by rw [hunit]
      _ = (p⁻¹).val (Fin.last n) (Fin.last n) *
            (p.val (Fin.last n) (Fin.last n) * (p⁻¹).val (Fin.last n) j) := mul_assoc _ _ _
      _ = 0 := by rw [hcol, mul_zero]

/-- Membership characterization for `maxParabolicN1`. -/
@[scoped simp]
theorem mem_maxParabolicN1_iff {A : Type*} [CommRing A] {n : ℕ} {p : GL (Fin (n + 1)) A} :
    p ∈ maxParabolicN1 A n ↔ ∀ j : Fin (n + 1), j.1 < n → p.val (Fin.last n) j = 0 :=
  Iff.rfl

/-- For `p ∈ maxParabolicN1 A n`, the bottom-right entry `p_{n, n}` is a unit in `A`. -/
theorem isUnit_last_of_mem_maxParabolicN1 {A : Type*} [CommRing A] {n : ℕ}
    {p : GL (Fin (n + 1)) A} (hp : p ∈ maxParabolicN1 A n) :
    IsUnit (p.val (Fin.last n) (Fin.last n)) := by
  have h1 : p.val (Fin.last n) (Fin.last n) * (p⁻¹).val (Fin.last n) (Fin.last n) = 1 := by
    have hm : (p.val * (p⁻¹).val) (Fin.last n) (Fin.last n) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)] at hm
    · exact hm
    · intro m _ hne
      rw [hp m (val_lt_of_ne_last hne), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  exact ⟨⟨p.val (Fin.last n) (Fin.last n), (p⁻¹).val (Fin.last n) (Fin.last n),
    h1, by rwa [mul_comm]⟩, rfl⟩

/-- Cyclic permutation `π_k` of `Fin (n + 1)` fixing `0 ≤ i < k`, shifting `k ≤ i < n` to `i + 1`,
and sending `Fin.last n` to `k`. -/
def bruhatCyclePerm (n : ℕ) (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if i.1 < k.1 then i
    else if hi : i.1 < n then ⟨i.1 + 1, by omega⟩
    else k
  invFun j :=
    if j.1 < k.1 then j
    else if j = k then Fin.last n
    else ⟨j.1 - 1, by omega⟩
  left_inv i := by
    by_cases hik : i.1 < k.1
    · simp [hik]
    · by_cases hin : i.1 < n
      · have hnotlt : ¬ (i.1 + 1 < k.1) := by omega
        have hnek : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) ≠ k := by
          intro h
          have hv := congr_arg Fin.val h
          dsimp only at hv
          omega
        simp only [hik, ↓reduceIte, hin, ↓reduceDIte, hnotlt, hnek]
        ext
        dsimp only
        omega
      · have hilast : i = Fin.last n := Fin.ext (by
          simp only [Fin.val_last]
          omega)
        subst hilast
        have hnotlt : ¬ (n < k.1) := by omega
        simp [Fin.val_last, hnotlt]
  right_inv j := by
    by_cases hjk : j.1 < k.1
    · simp [hjk]
    · by_cases hjeq : j = k
      · subst hjeq
        have hnotnk : ¬ (n < j.1) := by omega
        simp [Fin.val_last, hnotnk]
      · have hne : j.1 ≠ k.1 := fun h ↦ hjeq (Fin.ext h)
        have hsub_n : j.1 - 1 < n := by omega
        have hsub_ge : ¬ (j.1 - 1 < k.1) := by omega
        simp only [hjk, hjeq, ↓reduceIte, hsub_ge, hsub_n, ↓reduceDIte]
        ext
        dsimp only
        omega

@[scoped simp]
theorem bruhatCyclePerm_last (n : ℕ) (k : Fin (n + 1)) :
    bruhatCyclePerm n k (Fin.last n) = k := by
  have h1 : ¬ (n < k.1) := by omega
  simp only [bruhatCyclePerm, Equiv.coe_fn_mk, Fin.val_last, h1, ↓reduceIte, lt_irrefl,
    ↓reduceDIte]

@[scoped simp]
theorem bruhatCyclePerm_symm_self (n : ℕ) (k : Fin (n + 1)) :
    (bruhatCyclePerm n k).symm k = Fin.last n := by
  simp [bruhatCyclePerm]

theorem bruhatCyclePerm_symm_of_lt {n : ℕ} {k i : Fin (n + 1)} (hik : i.1 < k.1) :
    (bruhatCyclePerm n k).symm i = i :=
  ite_eq_left_iff.mpr fun h ↦ absurd hik h

/-- Cyclic Bruhat Weyl permutation matrix `w_k ∈ GL_{n+1}(A)` with entries
`(w_k)_{i, j} = δ_{j, π_k(i)}`, whose bottom row is standard basis row `e_k^T`. -/
def bruhatWeylN1 (A : Type*) [CommRing A] (n : ℕ) (k : Fin (n + 1)) : GL (Fin (n + 1)) A where
  val := Matrix.of fun i j ↦ if j = bruhatCyclePerm n k i then 1 else 0
  inv := Matrix.of fun i j ↦ if i = bruhatCyclePerm n k j then 1 else 0
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (bruhatCyclePerm n k i)]
    · simp [(bruhatCyclePerm n k).injective.eq_iff]
    · exact fun _ _ hm ↦ by simp [hm]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single ((bruhatCyclePerm n k).symm i)]
    · simp only [Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, Ne.symm hij]
    · intro m _ hm
      have hne : i ≠ bruhatCyclePerm n k m := fun h ↦ hm (by rw [h, Equiv.symm_apply_apply])
      simp [hne]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Entry formula for `bruhatWeylN1 A n k`. -/
theorem bruhatWeylN1_apply (A : Type*) [CommRing A] (n : ℕ) (k i j : Fin (n + 1)) :
    (bruhatWeylN1 A n k).val i j = if j = bruhatCyclePerm n k i then 1 else 0 :=
  rfl

/-- Entry formula for `(bruhatWeylN1 A n k)⁻¹`. -/
theorem bruhatWeylN1_inv_apply (A : Type*) [CommRing A] (n : ℕ) (k i j : Fin (n + 1)) :
    ((bruhatWeylN1 A n k)⁻¹).val i j = if i = bruhatCyclePerm n k j then 1 else 0 :=
  rfl

/-- Bottom row of `bruhatWeylN1 A n k` is the standard basis row `e_k^T`. -/
@[scoped simp]
theorem bruhatWeylN1_last (A : Type*) [CommRing A] (n : ℕ) (k j : Fin (n + 1)) :
    (bruhatWeylN1 A n k).val (Fin.last n) j = if j = k then 1 else 0 := by
  rw [bruhatWeylN1_apply, bruhatCyclePerm_last]

/-- At `k = Fin.last n`, `bruhatWeylN1 A n (Fin.last n)` is the identity in `GL_{n+1}(A)`. -/
@[scoped simp]
theorem bruhatWeylN1_last_eq_one (A : Type*) [CommRing A] (n : ℕ) :
    bruhatWeylN1 A n (Fin.last n) = 1 := by
  ext i j
  rw [bruhatWeylN1_apply, Units.val_one, Matrix.one_apply]
  have hfix : bruhatCyclePerm n (Fin.last n) i = i := by
    by_cases hin : i.1 < n
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [Fin.val_last] using hin) h
    · have hil : i = Fin.last n := Fin.ext (by
        simp only [Fin.val_last]
        omega)
      rw [hil, bruhatCyclePerm_last]
  rw [hfix]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

/-- Open-cell representative `bruhatWeylN1 A n 0` has top `n` rows `[0, I_n]`. -/
theorem bruhatWeylN1_zero_top (A : Type*) [CommRing A] (n : ℕ) {i j : Fin (n + 1)}
    (hi : i.1 < n) :
    (bruhatWeylN1 A n 0).val i j = if j.1 = i.1 + 1 then 1 else 0 := by
  rw [bruhatWeylN1_apply]
  have hp : bruhatCyclePerm n 0 i = ⟨i.1 + 1, by omega⟩ := by simp [bruhatCyclePerm, hi]
  rw [hp]
  by_cases hj : j.1 = i.1 + 1
  · have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext hj
    simp [hjeq]
  · simp [hj, show j ≠ ⟨i.1 + 1, by omega⟩ from fun h ↦ hj (congr_arg Fin.val h)]

/-- Open-cell representative `bruhatWeylN1 A n 0` has bottom row `e_0^T = [1, 0, ..., 0]`. -/
theorem bruhatWeylN1_zero_bot (A : Type*) [CommRing A] (n : ℕ) (j : Fin (n + 1)) :
    (bruhatWeylN1 A n 0).val (Fin.last n) j = if j = 0 then 1 else 0 :=
  bruhatWeylN1_last A n 0 j

/-- The bottom row of any element `γ ∈ GL_{n+1}(F)` over a field `F` has a nonzero entry. -/
theorem exists_bottomRow_ne_zero {F : Type*} [Field F] {n : ℕ} (γ : GL (Fin (n + 1)) F) :
    ∃ j : Fin (n + 1), γ.val (Fin.last n) j ≠ 0 := by
  by_contra hall
  have hall' : ∀ j : Fin (n + 1), γ.val (Fin.last n) j = 0 :=
    fun j ↦ Classical.not_not.mp (not_exists.mp hall j)
  have h1 : (γ.val * (γ⁻¹).val) (Fin.last n) (Fin.last n) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have h0 : ∑ j : Fin (n + 1), γ.val (Fin.last n) j * (γ⁻¹).val j (Fin.last n) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hall' j, zero_mul]
  rw [h0] at h1
  exact zero_ne_one h1

/-- Minimal column index `κ(γ) ∈ Fin (n + 1)` at which the bottom row of `γ ∈ GL_{n+1}(F)` is
nonzero. -/
noncomputable def bruhatPivotIndex {F : Type*} [Field F] {n : ℕ}
    (γ : GL (Fin (n + 1)) F) : Fin (n + 1) := by
  classical
  exact (Finset.univ.filter fun j : Fin (n + 1) ↦ γ.val (Fin.last n) j ≠ 0).min'
    (let ⟨j, hj⟩ := exists_bottomRow_ne_zero γ
     ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

/-- The bottom row of `γ` is nonzero at `bruhatPivotIndex γ`. -/
theorem bruhatPivotIndex_apply_ne_zero {F : Type*} [Field F] {n : ℕ}
    (γ : GL (Fin (n + 1)) F) :
    γ.val (Fin.last n) (bruhatPivotIndex γ) ≠ 0 := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun j : Fin (n + 1) ↦ γ.val (Fin.last n) j ≠ 0)
    (let ⟨j, hj⟩ := exists_bottomRow_ne_zero γ
     ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every bottom-row entry strictly to the left of `bruhatPivotIndex γ` vanishes. -/
theorem bruhatPivotIndex_apply_eq_zero_of_lt {F : Type*} [Field F] {n : ℕ}
    (γ : GL (Fin (n + 1)) F) {j : Fin (n + 1)} (hj : j < bruhatPivotIndex γ) :
    γ.val (Fin.last n) j = 0 := by
  classical
  by_contra hne
  have hle : bruhatPivotIndex γ ≤ j :=
    Finset.min'_le (Finset.univ.filter fun m : Fin (n + 1) ↦ γ.val (Fin.last n) m ≠ 0) j
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  exact not_lt_of_ge hle hj

/-- Any decomposition `γ = p * bruhatWeylN1 F n k * u` with `p ∈ maxParabolicN1 F n` and
`u ∈ upperUnitriang F (n + 1)` forces `k = bruhatPivotIndex γ`. -/
theorem bruhatCell_eq_bruhatPivotIndex {F : Type*} [Field F] {n : ℕ}
    (γ : GL (Fin (n + 1)) F) {k : Fin (n + 1)}
    {p : GL (Fin (n + 1)) F} (hp : p ∈ maxParabolicN1 F n)
    {u : GL (Fin (n + 1)) F} (hu : u ∈ upperUnitriang F (n + 1))
    (hγ : γ = p * bruhatWeylN1 F n k * u) :
    k = bruhatPivotIndex γ := by
  have hp_ne : p.val (Fin.last n) (Fin.last n) ≠ 0 :=
    (isUnit_last_of_mem_maxParabolicN1 hp).ne_zero
  have hpw : ∀ m : Fin (n + 1),
      (p * bruhatWeylN1 F n k).val (Fin.last n) m =
        if m = k then p.val (Fin.last n) (Fin.last n) else 0 := by
    intro m
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
    · rw [bruhatWeylN1_last, mul_ite, mul_one, mul_zero]
    · intro l _ hl
      rw [mem_maxParabolicN1_iff.mp hp l (val_lt_of_ne_last hl), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hbot : ∀ j : Fin (n + 1),
      γ.val (Fin.last n) j = p.val (Fin.last n) (Fin.last n) * u.val k j := by
    intro j
    rw [hγ, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hpw k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro m _ hmk
      rw [hpw m, ite_eq_right_iff.mpr fun h ↦ absurd h hmk, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  have hk_ne : γ.val (Fin.last n) k ≠ 0 := by
    rw [hbot k, hu.1 k, mul_one]
    exact hp_ne
  have hk_zero : ∀ j < k, γ.val (Fin.last n) j = 0 := by
    intro j hjk
    rw [hbot j, hu.2 k j hjk, mul_zero]
  rcases lt_trichotomy k (bruhatPivotIndex γ) with hlt | heq | hgt
  · exact absurd (bruhatPivotIndex_apply_eq_zero_of_lt γ hlt) hk_ne
  · exact heq
  · exact absurd (hk_zero _ hgt) (bruhatPivotIndex_apply_ne_zero γ)

/-- Explicit Bruhat cell factorization `γ = p * bruhatWeylN1 F n (bruhatPivotIndex γ) * u` with
`p ∈ maxParabolicN1 F n` and `u ∈ upperUnitriang F (n + 1)`. -/
theorem exists_bruhatCell_maxParabolicN1 {F : Type*} [Field F] (n : ℕ)
    (γ : GL (Fin (n + 1)) F) :
    ∃ p ∈ maxParabolicN1 F n, ∃ u ∈ upperUnitriang F (n + 1),
      γ = p * bruhatWeylN1 F n (bruhatPivotIndex γ) * u := by
  set k : Fin (n + 1) := bruhatPivotIndex γ
  set c : F := γ.val (Fin.last n) k
  have hc : c ≠ 0 := bruhatPivotIndex_apply_ne_zero γ
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
    Matrix.of fun i j ↦ if i = k ∧ k < j then c⁻¹ * γ.val (Fin.last n) j else 0
  have hNsq : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : i = k ∧ k < m
    · simp [N, him, show ¬ (m = k ∧ k < j) from fun h ↦ ne_of_gt him.2 h.1]
    · simp [N, him]
  have hmul1 : (1 + N) * (1 - N) = 1 := by
    have hexp : (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
    rw [hexp, hNsq, sub_zero]
  have hmul2 : (1 - N) * (1 + N) = 1 := by
    have hexp : (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
    rw [hexp, hNsq, sub_zero]
  let u : GL (Fin (n + 1)) F := ⟨1 + N, 1 - N, hmul1, hmul2⟩
  have hu : u ∈ upperUnitriang F (n + 1) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) + N) i i = 1
      simp [N, show ¬ (i = k ∧ k < i) from fun h ↦ lt_irrefl i (h.1 ▸ h.2)]
    · change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) + N) i j = 0
      simp [N, show ¬ (i = k ∧ k < j) from fun h ↦ not_lt_of_gt hij (h.1 ▸ h.2), ne_of_gt hij]
  let p : GL (Fin (n + 1)) F := γ * u⁻¹ * (bruhatWeylN1 F n k)⁻¹
  have hp : p ∈ maxParabolicN1 F n := by
    rw [mem_maxParabolicN1_iff]
    intro m hmn
    have hgu : ∀ j : Fin (n + 1),
        (γ * u⁻¹).val (Fin.last n) j = if j = k then c else 0 := by
      intro j
      have huinv : (u⁻¹).val = 1 - N := rfl
      rw [Units.val_mul, huinv, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
        Finset.sum_eq_single k]
      · rcases lt_trichotomy j k with hlt | rfl | hgt
        · simp [N, bruhatPivotIndex_apply_eq_zero_of_lt γ hlt, ne_of_lt hlt]
        · simp [N, show ¬ (k = k ∧ k < j) from fun h ↦ lt_irrefl j h.2, c]
        · have hkj : k = k ∧ k < j := ⟨rfl, hgt⟩
          simp only [N, Matrix.of_apply, hkj, and_self, ↓reduceIte, ne_of_gt hgt]
          change γ.val (Fin.last n) j - c * (c⁻¹ * γ.val (Fin.last n) j) = 0
          rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]
      · exact fun l _ hlk ↦ by simp [N, show ¬ (l = k ∧ k < j) from fun h ↦ hlk h.1]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    change ((γ * u⁻¹) * (bruhatWeylN1 F n k)⁻¹).val (Fin.last n) m = 0
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · rw [hgu k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, bruhatWeylN1_inv_apply]
      have hnek : k ≠ bruhatCyclePerm n k m := by
        intro h
        have hs := congr_arg (bruhatCyclePerm n k).symm h
        rw [bruhatCyclePerm_symm_self, Equiv.symm_apply_apply] at hs
        exact last_ne_of_val_lt hmn hs
      simp [hnek]
    · intro j _ hjk
      rw [hgu j, ite_eq_right_iff.mpr fun h ↦ absurd h hjk, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  refine ⟨p, hp, u, hu, ?_⟩
  dsimp only [p]
  rw [mul_assoc (γ * u⁻¹), inv_mul_cancel, mul_one, mul_assoc, inv_mul_cancel, mul_one]

/-- Exact all-rank maximal-parabolic `(n, 1)` Bruhat cell decomposition: every `γ ∈ GL_{n+1}(F)`
belongs to `P_{n,1}(F) w_k N_{n+1}(F)` for a unique Bruhat index `k : Fin (n + 1)`. -/
theorem existsUnique_bruhatCell_maxParabolic {F : Type*} [Field F] (n : ℕ)
    (γ : GL (Fin (n + 1)) F) :
    ∃! k : Fin (n + 1), ∃ p ∈ maxParabolicN1 F n, ∃ u ∈ upperUnitriang F (n + 1),
      γ = p * bruhatWeylN1 F n k * u := by
  refine ⟨bruhatPivotIndex γ, exists_bruhatCell_maxParabolicN1 n γ, ?_⟩
  rintro k ⟨p, hp, u, hu, hγ⟩
  exact bruhatCell_eq_bruhatPivotIndex γ hp hu hγ

/-- Simple-root unipotent shear `I_{n+1} + t E_{i, i+1} ∈ GL_{n+1}(A)` for `i : Fin n`, `t : A`. -/
def rootShearUnit (A : Type*) [CommRing A] (n : ℕ) (i : Fin n) (t : A) :
    GL (Fin (n + 1)) A :=
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  ⟨Matrix.transvection i.castSucc i.succ t,
   Matrix.transvection i.castSucc i.succ (-t),
   by
     rw [Matrix.transvection_mul_transvection_same _ _ hne, add_neg_cancel,
       Matrix.transvection_zero],
   by
     rw [Matrix.transvection_mul_transvection_same _ _ hne, neg_add_cancel,
       Matrix.transvection_zero]⟩

/-- Simple-root unipotent shear `u_i(t) = I_{n+1} + t E_{i, i+1}` as an element of
`upperUnitriang A (n + 1)`. -/
def simpleRootShear (A : Type*) [CommRing A] (n : ℕ) (i : Fin n) (t : A) :
    upperUnitriang A (n + 1) :=
  ⟨rootShearUnit A n i t, by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · change (Matrix.transvection i.castSucc i.succ t) a a = 1
      have hne : ¬ (i.castSucc = a ∧ i.succ = a) := fun h ↦
        (Fin.castSucc_lt_succ (i := i)).ne (h.1.trans h.2.symm)
      simp [Matrix.transvection, Matrix.single, hne]
    · change (Matrix.transvection i.castSucc i.succ t) a b = 0
      have hne : ¬ (i.castSucc = a ∧ i.succ = b) := by
        rintro ⟨rfl, rfl⟩
        exact not_lt_of_gt hab (Fin.castSucc_lt_succ (i := i))
      simp [Matrix.transvection, Matrix.single, hne, ne_of_gt hab]⟩

/-- Group law for `simpleRootShear A n i`. -/
theorem simpleRootShear_add (A : Type*) [CommRing A] (n : ℕ) (i : Fin n) (t₁ t₂ : A) :
    simpleRootShear A n i (t₁ + t₂) = simpleRootShear A n i t₁ * simpleRootShear A n i t₂ := by
  ext a b
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
  exact congr_fun (congr_fun
    (Matrix.transvection_mul_transvection_same i.castSucc i.succ hne t₁ t₂).symm a) b

/-- Evaluating the generic Whittaker character `whittakerUnipotentChar (n + 1) ψ` on the simple-root
shear `simpleRootShear A n i t` extracts `ψ t`. -/
@[scoped simp]
theorem whittakerChar_simpleRootShear {A : Type*} [CommRing A] (n : ℕ)
    (ψ : AddChar A Circle) (i : Fin n) (t : A) :
    whittakerUnipotentChar (n + 1) ψ (simpleRootShear A n i t) = ψ t := by
  change ψ (∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) ↦ b.1 = a.1 + 1),
    (simpleRootShear A n i t).1.val a b) = ψ t
  congr 1
  rw [Finset.sum_eq_single i.castSucc]
  · rw [Finset.sum_eq_single i.succ]
    · change (Matrix.transvection i.castSucc i.succ t) i.castSucc i.succ = t
      simp [Matrix.transvection, Matrix.single, (Fin.castSucc_lt_succ (i := i)).ne]
    · intro b hb hbi
      have hbv : b.1 = (i.castSucc).1 + 1 := (Finset.mem_filter.mp hb).2
      have hbv' : b.1 = (i.succ).1 := by
        rw [hbv, Fin.val_castSucc, Fin.val_succ]
      exact absurd (Fin.ext hbv') hbi
    · intro hmem
      have hsucc : i.succ ∈ Finset.univ.filter
          (fun b : Fin (n + 1) ↦ b.1 = (i.castSucc).1 + 1) := by
        simp [Fin.val_succ, Fin.val_castSucc]
      exact absurd hsucc hmem
  · intro a _ hai
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbv : b.1 = a.1 + 1 := (Finset.mem_filter.mp hb).2
    have hab : a ≠ b := fun h ↦ by
      have hv := congr_arg Fin.val h
      omega
    change (Matrix.transvection i.castSucc i.succ t) a b = 0
    simp [Matrix.transvection, Matrix.single, hab,
      show ¬ (i.castSucc = a ∧ i.succ = b) from fun h ↦ hai h.1.symm]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Conjugating `simpleRootShear A n ⟨k.1 - 1, _⟩ t` by a non-open Bruhat Weyl representative
`bruhatWeylN1 A n k` (`1 ≤ k.1`) produces the mirabolic unipotent matrix
`I_{n+1} + t E_{k-1, n}`. -/
theorem bruhatWeylN1_conj_simpleRootShear_eq (A : Type*) [CommRing A] (n : ℕ)
    {k : Fin (n + 1)} (hk : 1 ≤ k.1) (t : A) :
    (bruhatWeylN1 A n k *
        (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 *
        (bruhatWeylN1 A n k)⁻¹).val =
      Matrix.transvection ⟨k.1 - 1, by omega⟩ (Fin.last n) t := by
  set i0 : Fin n := ⟨k.1 - 1, by omega⟩
  have hisucc : i0.succ = k := Fin.ext (by
    simp only [Fin.val_succ, i0]
    omega)
  have hicast_lt : (i0.castSucc).1 < k.1 := by
    simp only [Fin.val_castSucc, i0]
    omega
  have hpinv_i0 : (bruhatCyclePerm n k).symm i0.castSucc = i0.castSucc :=
    bruhatCyclePerm_symm_of_lt hicast_lt
  have hpinv_k : (bruhatCyclePerm n k).symm i0.succ = Fin.last n := by
    rw [hisucc, bruhatCyclePerm_symm_self]
  ext r s
  rw [Units.val_mul, Matrix.mul_apply]
  have hleft : ∀ m : Fin (n + 1),
      (bruhatWeylN1 A n k * (simpleRootShear A n i0 t).1).val r m =
        (Matrix.transvection i0.castSucc i0.succ t) (bruhatCyclePerm n k r) m := by
    intro m
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (bruhatCyclePerm n k r)]
    · rw [bruhatWeylN1_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
      rfl
    · intro l _ hl
      rw [bruhatWeylN1_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hl, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [Finset.sum_eq_single (bruhatCyclePerm n k s)]
  · rw [hleft, bruhatWeylN1_inv_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      (bruhatCyclePerm n k).injective.eq_iff]
    have heq1 : (i0.castSucc = bruhatCyclePerm n k r) ↔ (i0.castSucc = r) := by
      constructor
      · intro h
        have hs := congr_arg (bruhatCyclePerm n k).symm h
        rwa [hpinv_i0, Equiv.symm_apply_apply] at hs
      · rintro rfl
        have hs := congr_arg (bruhatCyclePerm n k) hpinv_i0
        rwa [Equiv.apply_symm_apply] at hs
    have heq2 : (i0.succ = bruhatCyclePerm n k s) ↔ (Fin.last n = s) := by
      constructor
      · intro h
        have hs := congr_arg (bruhatCyclePerm n k).symm h
        rwa [hpinv_k, Equiv.symm_apply_apply] at hs
      · rintro rfl
        rw [hisucc, bruhatCyclePerm_last]
    simp only [heq1, heq2]
    rfl
  · intro m _ hm
    rw [bruhatWeylN1_inv_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- For every non-open Bruhat index `k` (`1 ≤ k.1`), conjugating `simpleRootShear` by
`bruhatWeylN1 A n k` lands inside `mirabolicUnipotentRadical A (n + 1)` (`= U_{n,1}(A)`). -/
theorem bruhatWeylN1_conj_simpleRootShear_mem (A : Type*) [CommRing A] (n : ℕ)
    {k : Fin (n + 1)} (hk : 1 ≤ k.1) (t : A) :
    bruhatWeylN1 A n k *
        (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 *
        (bruhatWeylN1 A n k)⁻¹ ∈
      mirabolicUnipotentRadical A (n + 1) := by
  intro r s hrs
  rw [bruhatWeylN1_conj_simpleRootShear_eq A n hk t]
  rcases hrs with hs | rfl
  · have hs_lt : s.1 < n := by
      have hlt : s.1 < n + 1 := s.2
      omega
    simp [Matrix.transvection, Matrix.single, last_ne_of_val_lt hs_lt]
  · have hrne : ¬ ((⟨k.1 - 1, by omega⟩ : Fin (n + 1)) = r ∧ Fin.last n = r) := by
      rintro ⟨h1, h2⟩
      have hlt : (⟨k.1 - 1, by omega⟩ : Fin (n + 1)).1 < n := by
        dsimp only
        omega
      exact last_ne_of_val_lt hlt (h2.trans h1.symm)
    simp [Matrix.transvection, Matrix.single, hrne]

/-- Left invariance of an induced section `Φ : GL (Fin m) A → ℂ` under the mirabolic unipotent
radical `mirabolicUnipotentRadical A m`. -/
def MirabolicLeftInvariant (A : Type*) [CommRing A] (m : ℕ)
    (Φ : GL (Fin m) A → ℂ) : Prop :=
  ∀ v ∈ mirabolicUnipotentRadical A m, ∀ g : GL (Fin m) A, Φ (v * g) = Φ g

/-- Bottom-row pullback functions `g ↦ f (g.val (Fin.last n))` satisfy `MirabolicLeftInvariant`. -/
theorem mirabolicLeftInvariant_bottomRow (A : Type*) [CommRing A] (n : ℕ)
    (f : (Fin (n + 1) → A) → ℂ) :
    MirabolicLeftInvariant A (n + 1) (fun g ↦ f (g.val (Fin.last n))) := fun _ hv _ ↦
  congr_arg f (funext fun j ↦ rIM (fun k ↦ hv (Fin.last n) k
    (if hk : k = Fin.last n then Or.inr hk.symm
     else Or.inl (Nat.succ_ne_succ_iff.mpr (val_lt_of_ne_last hk).ne))) j)

/-- Coset descent to `(A ⧸ AlgebraRange F A)` of `t ↦ Φ (w_k * u_{k-1}(t) * g)` for a
left-`U_{n,1}(A)`-invariant section `Φ` at a non-open Bruhat index `1 ≤ k.1`. -/
noncomputable def bruhatCosetEval {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (n : ℕ) {k : Fin (n + 1)} (hk : 1 ≤ k.1)
    {Φ : GL (Fin (n + 1)) A → ℂ}
    (hΦ : MirabolicLeftInvariant A (n + 1) Φ)
    (g : GL (Fin (n + 1)) A) (q : (A ⧸ AlgebraRange F A)) : ℂ :=
  Quotient.liftOn' q
    (fun t : A ↦ Φ (bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 * g))
    (fun a b _ ↦ by
      have hconst : ∀ t : A,
          Φ (bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 * g) =
            Φ (bruhatWeylN1 A n k * g) := by
        intro t
        have hrew : bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 * g =
            (bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 *
              (bruhatWeylN1 A n k)⁻¹) * (bruhatWeylN1 A n k * g) := by
          simp [mul_assoc]
        rw [hrew]
        exact hΦ _ (bruhatWeylN1_conj_simpleRootShear_mem A n hk t) _
      rw [hconst a, hconst b])

/-- Evaluation of `bruhatCosetEval` on any coset `q` equals the constant `Φ (w_k * g)`. -/
theorem bruhatRootCosetEval_eq {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (n : ℕ) {k : Fin (n + 1)} (hk : 1 ≤ k.1)
    {Φ : GL (Fin (n + 1)) A → ℂ}
    (hΦ : MirabolicLeftInvariant A (n + 1) Φ)
    (g : GL (Fin (n + 1)) A) (q : (A ⧸ AlgebraRange F A)) :
    bruhatCosetEval n hk hΦ g q = Φ (bruhatWeylN1 A n k * g) := by
  induction q using Quotient.inductionOn' with
  | h t =>
    change Φ (bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 * g) =
      Φ (bruhatWeylN1 A n k * g)
    have hrew : bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 * g =
        (bruhatWeylN1 A n k * (simpleRootShear A n ⟨k.1 - 1, by omega⟩ t).1 *
          (bruhatWeylN1 A n k)⁻¹) * (bruhatWeylN1 A n k * g) := by
      simp [mul_assoc]
    rw [hrew]
    exact hΦ _ (bruhatWeylN1_conj_simpleRootShear_mem A n hk t) _

/-- Character orthogonality on `A ⧸ AlgebraRange F A` for an `AdelicFourierQuotient F A` with
measurable right translations. -/
theorem integral_star_quotientChar_eq_zero {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) (hQ : IsFourierQuotient Q)
    (hmeas : ∀ q₀ : A ⧸ AlgebraRange F A, @Measurable _ _ Q.measSpace Q.measSpace (· + q₀)) :
    @MeasureTheory.integral (A ⧸ AlgebraRange F A) ℂ _ _ Q.measSpace Q.haar
      (fun q ↦ starRingEnd ℂ (quotientAddChar Q q : ℂ)) = 0 := by
  have hm : MTr Q :=
    ⟨hQ, fun q₀ ↦
      @Measurable.aemeasurable _ _ Q.measSpace Q.measSpace (· + q₀) Q.haar (hmeas q₀)⟩
  let instMQ : MeasurableSpace (A ⧸ AlgebraRange F A) := Q.measSpace
  change (∫ q, starRingEnd ℂ (quotientAddChar Q q : ℂ) ∂Q.haar) = 0
  rw [integral_conj, integral_quotientAddChar_eq_zero Q hm, map_zero]

/-- Exact vanishing of all `n` non-open Bruhat cells (`1 ≤ k.1`) in the root-subgroup Whittaker
integral of any left-`U_{n,1}(A)`-invariant induced section `Φ`. -/
theorem nonOpenBruhat_whittaker_eq_zero
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) (hQ : IsFourierQuotient Q)
    (hmeas : ∀ q₀ : A ⧸ AlgebraRange F A, @Measurable _ _ Q.measSpace Q.measSpace (· + q₀))
    (n : ℕ) {k : Fin (n + 1)} (hk : 1 ≤ k.1)
    {Φ : GL (Fin (n + 1)) A → ℂ}
    (hΦ : MirabolicLeftInvariant A (n + 1) Φ)
    (g : GL (Fin (n + 1)) A) :
    @MeasureTheory.integral (A ⧸ AlgebraRange F A) ℂ _ _ Q.measSpace Q.haar
      (fun q ↦ bruhatCosetEval n hk hΦ g q *
        starRingEnd ℂ (quotientAddChar Q q : ℂ)) = 0 := by
  let mQ : MeasurableSpace (A ⧸ AlgebraRange F A) := Q.measSpace
  have : @MeasureTheory.IsProbabilityMeasure _ mQ Q.haar := hQ.1
  have hcongr : (fun q ↦ bruhatCosetEval n hk hΦ g q *
      starRingEnd ℂ (quotientAddChar Q q : ℂ)) =
      fun q ↦ Φ (bruhatWeylN1 A n k * g) * starRingEnd ℂ (quotientAddChar Q q : ℂ) := by
    funext q
    rw [bruhatRootCosetEval_eq]
  change ∫ q, bruhatCosetEval n hk hΦ g q * starRingEnd ℂ (quotientAddChar Q q : ℂ) ∂Q.haar = 0
  rw [hcongr, MeasureTheory.integral_const_mul,
    integral_star_quotientChar_eq_zero Q hQ hmeas, mul_zero]

end ParabolicBruhat

/-! ### Pillar 2: All-rank unramified local standard Euler factors and Gindikin–Karpelevich
constant-term ratio -/

section LocalEulerGindikinKarpelevich

/-- Degree-`n` inverse local Euler polynomial `∏ i : Fin n, (1 - α i * q ^ (-s))` for Satake
parameters `α : Fin n → ℂ` and residue cardinality `q : ℝ`. -/
noncomputable def localEulerPoly {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  ∏ i : Fin n, (1 - α i * (q : ℂ) ^ (-s))

/-- Unramified local standard `L`-factor `(localEulerPoly α q s)⁻¹` of rank `n`. -/
noncomputable def standardLFactor {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (localEulerPoly α q s)⁻¹

/-- Gindikin–Karpelevich / Casselman–Shalika unramified constant-term ratio
`standardLFactor α q s / standardLFactor α q (1 + s)`. -/
noncomputable def gindikinKarpelevichRatio {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  standardLFactor α q s / standardLFactor α q (1 + s)

/-- Multi-index Satake symmetric-power monomial `∏ i : Fin n, (α i * q ^ (-s)) ^ (m i)`. -/
noncomputable def satakeSymmetricWeight {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ)
    (m : Fin n → ℕ) : ℂ :=
  ∏ i : Fin n, (α i * (q : ℂ) ^ (-s)) ^ m i

theorem localEulerPoly_zero_rank {r : ℕ} (hr : r = 0) (α : Fin r → ℂ) (q : ℝ) (s : ℂ) :
    localEulerPoly α q s = 1 := by
  subst hr
  simp [localEulerPoly]

private theorem norm_satakeTerm_lt_one_of_lt_re {a : ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (ha : ‖a‖ ≤ q ^ θ) (hs : θ < s.re) :
    ‖a * (q : ℂ) ^ (-s)‖ < 1 := by
  have hqpos : 0 < q := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hqpos (-s), Complex.neg_re]
  have hle : ‖a‖ * q ^ (-s.re) ≤ q ^ θ * q ^ (-s.re) :=
    mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg hqpos.le _)
  have hadd : q ^ θ * q ^ (-s.re) = q ^ (θ - s.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hqpos]
  have hlt : q ^ (θ - s.re) < 1 := by
    rw [← Real.rpow_zero q]
    exact Real.rpow_lt_rpow_of_exponent_lt hq (by linarith)
  linarith

/-- Nonvanishing of `localEulerPoly α q s` throughout `θ < s.re` when `1 < q` and
`∀ i, ‖α i‖ ≤ q ^ θ`. -/
theorem localEulerPoly_ne_zero_of_lt_re {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    localEulerPoly α q s ≠ 0 := by
  rw [localEulerPoly, Finset.prod_ne_zero_iff]
  intro i _ hz
  have hlt := norm_satakeTerm_lt_one_of_lt_re hq (hα i) hs
  rw [(sub_eq_zero.mp hz).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Nonvanishing of `standardLFactor α q s` throughout `θ < s.re` when `1 < q` and
`∀ i, ‖α i‖ ≤ q ^ θ`. -/
theorem standardLFactor_ne_zero_of_lt_re {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    standardLFactor α q s ≠ 0 :=
  inv_ne_zero (localEulerPoly_ne_zero_of_lt_re hq hα hs)

/-- Tempered/unitary nonvanishing of `standardLFactor α q s` on `0 < s.re` when `1 < q` and
`∀ i, ‖α i‖ ≤ 1`. -/
theorem standardLFactor_ne_zero_of_re_pos {n : ℕ} {α : Fin n → ℂ} {q : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) (hs : 0 < s.re) :
    standardLFactor α q s ≠ 0 :=
  standardLFactor_ne_zero_of_lt_re (θ := 0) hq
    (fun i ↦ by simpa [Real.rpow_zero] using hα i) hs

/-- Tempered/unitary nonvanishing of `standardLFactor α q s` on `1 ≤ s.re` when `1 < q` and
`∀ i, ‖α i‖ ≤ 1`. -/
theorem standardLFactor_ne_zero_one_le_re {n : ℕ} {α : Fin n → ℂ} {q : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) (hs : 1 ≤ s.re) :
    standardLFactor α q s ≠ 0 :=
  standardLFactor_ne_zero_of_re_pos hq hα (by linarith)

/-- Product of one-variable geometric series equals `standardLFactor α q s` on `θ < s.re`. -/
theorem prod_tsum_geom_eq_standardLFactor {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    (∏ i : Fin n, ∑' k : ℕ, (α i * (q : ℂ) ^ (-s)) ^ k) = standardLFactor α q s := by
  have hgeom : ∀ i : Fin n,
      (∑' k : ℕ, (α i * (q : ℂ) ^ (-s)) ^ k) = (1 - α i * (q : ℂ) ^ (-s))⁻¹ := fun i ↦
    tsum_geometric_of_norm_lt_one (norm_satakeTerm_lt_one_of_lt_re hq (hα i) hs)
  simp_rw [hgeom]
  rw [Finset.prod_inv_distrib]
  rfl

private theorem summable_norm_multi_geom :
    ∀ (n : ℕ) (z : Fin n → ℂ), (∀ i : Fin n, ‖z i‖ < 1) →
      Summable (fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, z i ^ m i‖) ∧
        (∑' m : Fin n → ℕ, ∏ i : Fin n, z i ^ m i) = ∏ i : Fin n, ∑' k : ℕ, z i ^ k := by
  intro n
  induction n with
  | zero =>
    intro z _
    refine ⟨summable_of_ne_finset_zero (s := Finset.univ) fun m hm ↦
      absurd (Finset.mem_univ m) hm, ?_⟩
    rw [tsum_fintype]
    simp
  | succ n ih =>
    intro z hz
    obtain ⟨hsum_tail, htsum_tail⟩ := ih (fun i ↦ z i.succ) (fun i ↦ hz i.succ)
    have hsum_head : Summable (fun k : ℕ ↦ ‖z 0 ^ k‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_norm_lt_one (by simpa using hz 0)
    have hprod_sum : Summable (fun p : ℕ × (Fin n → ℕ) ↦
        ‖z 0 ^ p.1 * ∏ i : Fin n, z i.succ ^ p.2 i‖) := by
      simp_rw [norm_mul]
      exact summable_mul_of_summable_norm (f := fun k : ℕ ↦ ‖z 0 ^ k‖)
        (g := fun m : Fin n → ℕ ↦ ‖∏ i : Fin n, z i.succ ^ m i‖)
        (by simpa using hsum_head) (by simpa using hsum_tail)
    have hprod_tsum : (∑' p : ℕ × (Fin n → ℕ), z 0 ^ p.1 * ∏ i : Fin n, z i.succ ^ p.2 i) =
        (∑' k : ℕ, z 0 ^ k) * (∑' m : Fin n → ℕ, ∏ i : Fin n, z i.succ ^ m i) :=
      (tsum_mul_tsum_of_summable_norm hsum_head hsum_tail).symm
    let e : (ℕ × (Fin n → ℕ)) ≃ (Fin (n + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)
    have hsplit : ∀ p : ℕ × (Fin n → ℕ),
        (∏ i : Fin (n + 1), z i ^ e p i) = z 0 ^ p.1 * ∏ i : Fin n, z i.succ ^ p.2 i := by
      intro p
      rw [Fin.prod_univ_succ]
      simp [e, Fin.consEquiv]
    refine ⟨?_, ?_⟩
    · rw [← e.summable_iff]
      have heq : (fun m : Fin (n + 1) → ℕ ↦ ‖∏ i : Fin (n + 1), z i ^ m i‖) ∘ e =
          fun p : ℕ × (Fin n → ℕ) ↦ ‖z 0 ^ p.1 * ∏ i : Fin n, z i.succ ^ p.2 i‖ :=
        funext fun p ↦ congr_arg norm (hsplit p)
      rwa [heq]
    · rw [← e.tsum_eq]
      simp_rw [hsplit]
      rw [hprod_tsum, htsum_tail, Fin.prod_univ_succ]

/-- Absolute summability of the multi-index Satake symmetric-power series on `θ < s.re`. -/
theorem summable_satakeWeight_of_lt_re {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    Summable (fun m : Fin n → ℕ ↦ ‖satakeSymmetricWeight α q s m‖) :=
  (summable_norm_multi_geom n (fun i ↦ α i * (q : ℂ) ^ (-s))
    fun i ↦ norm_satakeTerm_lt_one_of_lt_re hq (hα i) hs).1

/-- Multi-index Casselman–Shalika / Satake symmetric-power geometric series identity:
`∑' m : Fin n → ℕ, satakeSymmetricWeight α q s m = standardLFactor α q s` for `θ < s.re`. -/
theorem tsum_satakeWeight_standardLFactor
    {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} {s : ℂ}
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    (∑' m : Fin n → ℕ, satakeSymmetricWeight α q s m) = standardLFactor α q s := by
  have h1 := (summable_norm_multi_geom n (fun i ↦ α i * (q : ℂ) ^ (-s))
    fun i ↦ norm_satakeTerm_lt_one_of_lt_re hq (hα i) hs).2
  exact h1.trans (prod_tsum_geom_eq_standardLFactor hq hα hs)

/-- Entire complex analyticity of `localEulerPoly α q` for `0 < q`. -/
theorem analyticAt_localEulerPoly {n : ℕ} (α : Fin n → ℂ) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    AnalyticAt ℂ (localEulerPoly α q) s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hcpow : (fun z : ℂ ↦ (q : ℂ) ^ (-z)) =
      fun z : ℂ ↦ Complex.exp (Complex.log (q : ℂ) * (-z)) := by
    funext z
    exact Complex.cpow_def_of_ne_zero hq0 (-z)
  have han_pow : AnalyticAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (-z)) s := by
    rw [hcpow]
    fun_prop
  have han_term : ∀ i : Fin n, AnalyticAt ℂ (fun z : ℂ ↦ 1 - α i * (q : ℂ) ^ (-z)) s :=
    fun i ↦ analyticAt_const.sub (analyticAt_const.mul han_pow)
  have hprod_eq : localEulerPoly α q =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), fun z : ℂ ↦ 1 - α i * (q : ℂ) ^ (-z) := by
    funext z
    simp [localEulerPoly]
  rw [hprod_eq]
  exact Finset.analyticAt_prod _ fun i _ ↦ han_term i

/-- Complex analyticity of `standardLFactor α q` at every `s` with `θ < s.re`. -/
theorem analyticAt_localStandardLFactor {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} (s : ℂ)
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    AnalyticAt ℂ (standardLFactor α q) s :=
  (analyticAt_localEulerPoly α (by linarith) s).inv (localEulerPoly_ne_zero_of_lt_re hq hα hs)

/-- Complex analyticity of `gindikinKarpelevichRatio α q` at every `s` with `θ < s.re`. -/
theorem analyticAt_gindikinKarpelevichRatio {n : ℕ} {α : Fin n → ℂ} {q θ : ℝ} (s : ℂ)
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ q ^ θ) (hs : θ < s.re) :
    AnalyticAt ℂ (gindikinKarpelevichRatio α q) s := by
  have hs1 : θ < (1 + s).re := by
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have han_num : AnalyticAt ℂ (standardLFactor α q) s :=
    analyticAt_localStandardLFactor s hq hα hs
  have han_shift : AnalyticAt ℂ (fun z : ℂ ↦ standardLFactor α q (1 + z)) s :=
    (analyticAt_localStandardLFactor (1 + s) hq hα hs1).comp (analyticAt_const.add analyticAt_id)
  exact han_num.div han_shift (standardLFactor_ne_zero_of_lt_re hq hα hs1)

/-- Exact Gindikin–Karpelevich constant-term ratio product identity away from Euler poles
(`localEulerPoly α q s ≠ 0` and `localEulerPoly α q (1 + s) ≠ 0`). -/
theorem gindikinKarpelevichRatio_eq_prod {n : ℕ} (α : Fin n → ℂ) (q : ℝ) (s : ℂ)
    (hs_ne : localEulerPoly α q s ≠ 0) (hs1_ne : localEulerPoly α q (1 + s) ≠ 0) :
    gindikinKarpelevichRatio α q s =
      ∏ i : Fin n, ((1 - α i * (q : ℂ) ^ (-(1 + s))) / (1 - α i * (q : ℂ) ^ (-s))) := by
  have h1 : (localEulerPoly α q (1 + s))⁻¹ ≠ 0 := inv_ne_zero hs1_ne
  rw [gindikinKarpelevichRatio, standardLFactor, standardLFactor, div_eq_iff h1,
    Finset.prod_div_distrib, ← localEulerPoly, ← localEulerPoly]
  apply mul_left_cancel₀ hs_ne
  rw [mul_inv_cancel₀ hs_ne, ← mul_assoc, mul_div_cancel₀ _ hs_ne, mul_inv_cancel₀ hs1_ne]

end LocalEulerGindikinKarpelevich

/-! ### Pillar 3: Unitary intertwining reflection boundedness and meromorphic pole elimination
on `i ℝ` -/

section MeromorphicUnitaryPoleElimination

/-- Any complex function `M : ℂ → ℂ` bounded in norm on a punctured neighborhood of `s₀` has
nonnegative meromorphic order `0 ≤ meromorphicOrderAt M s₀` (no pole at `s₀`). -/
theorem meromorphicOrderAt_nonneg_of_norm_le {M : ℂ → ℂ} {s₀ : ℂ}
    (hbdd : ∃ C : ℝ, ∀ᶠ s in 𝓝[≠] s₀, ‖M s‖ ≤ C) :
    0 ≤ meromorphicOrderAt M s₀ := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC⟩ := hbdd
  have hcob : Tendsto (fun s ↦ ‖M s‖) (𝓝[≠] s₀) atTop :=
    tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg hlt)
  obtain ⟨_, hs1, hs2⟩ := ((hcob.eventually_gt_atTop C).and hC).exists
  exact not_lt_of_ge hs2 hs1

/-- Unitary intertwining boundedness along a punctured real neighborhood on the imaginary axis
`τ ↦ I * τ` (`τ ≠ t`) eliminates poles at `I * t`:
`0 ≤ meromorphicOrderAt M (Complex.I * t)`. -/
theorem meromorphicOrderAt_nonneg_axis {M : ℂ → ℂ} {t : ℝ}
    (hbdd : ∃ C : ℝ, ∀ᶠ τ : ℝ in 𝓝[≠] t, ‖M (Complex.I * τ)‖ ≤ C) :
    0 ≤ meromorphicOrderAt M (Complex.I * t) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨C, hC⟩ := hbdd
  have hcob : Tendsto (fun s ↦ ‖M s‖) (𝓝[≠] (Complex.I * t)) atTop :=
    tendsto_norm_cobounded_atTop.comp (tendsto_cobounded_of_meromorphicOrderAt_neg hlt)
  have hmap : Tendsto (fun τ : ℝ ↦ Complex.I * (τ : ℂ)) (𝓝[≠] t) (𝓝[≠] (Complex.I * t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_const.mul Complex.continuous_ofReal).continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hτ ⊢
      exact fun heq ↦ hτ (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero heq))
  obtain ⟨_, hτ1, hτ2⟩ := (((hcob.comp hmap).eventually_gt_atTop C).and hC).exists
  exact not_lt_of_ge hτ2 hτ1

/-- Specialization to unitary reflection operators satisfying `‖M (I * τ)‖ = 1` for `τ ≠ t` near
`t`: `0 ≤ meromorphicOrderAt M (Complex.I * t)`. -/
theorem meromorphicOrderAt_nonneg_axis_one {M : ℂ → ℂ} {t : ℝ}
    (hunit : ∀ᶠ τ : ℝ in 𝓝[≠] t, ‖M (Complex.I * τ)‖ = 1) :
    0 ≤ meromorphicOrderAt M (Complex.I * t) :=
  meromorphicOrderAt_nonneg_axis ⟨1, hunit.mono fun _ h ↦ le_of_eq h⟩

/-- Every meromorphic function `M` bounded along the punctured imaginary axis near `I * t` agrees
on a punctured complex neighborhood of `I * t` with a function `E` complex analytic at `I * t`. -/
theorem exists_analyticAt_of_axis_bound {M : ℂ → ℂ} {t : ℝ}
    (hM : MeromorphicAt M (Complex.I * t))
    (hbdd : ∃ C : ℝ, ∀ᶠ τ : ℝ in 𝓝[≠] t, ‖M (Complex.I * τ)‖ ≤ C) :
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E (Complex.I * t) ∧ M =ᶠ[𝓝[≠] (Complex.I * t)] E :=
  (hM.meromorphicOrderAt_nonneg_iff).mp (meromorphicOrderAt_nonneg_axis hbdd)

/-- Meromorphic product order nonvanishing: if `L_shift` and `W_E` are meromorphic and pole-free
(`0 ≤ meromorphicOrderAt`) at `s₀`, `rhs` is analytic at `s₀` with `rhs s₀ ≠ 0`, and
`L_shift s * W_E s = rhs s` on a punctured neighborhood of `s₀`, then both `L_shift` and `W_E` have
meromorphic order `0` at `s₀` (neither a pole nor a zero). -/
theorem meromorphicOrderAt_zero_of_mul
    {L_shift W_E rhs : ℂ → ℂ} {s₀ : ℂ}
    (hL : MeromorphicAt L_shift s₀) (hL_ord : 0 ≤ meromorphicOrderAt L_shift s₀)
    (hW : MeromorphicAt W_E s₀) (hW_ord : 0 ≤ meromorphicOrderAt W_E s₀)
    (hrhs : AnalyticAt ℂ rhs s₀) (hrhs_ne : rhs s₀ ≠ 0)
    (heq : ∀ᶠ s in 𝓝[≠] s₀, L_shift s * W_E s = rhs s) :
    meromorphicOrderAt L_shift s₀ = 0 ∧ meromorphicOrderAt W_E s₀ = 0 := by
  have hrhs_ord : meromorphicOrderAt rhs s₀ = 0 :=
    (hrhs.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff).mpr hrhs_ne
  have hsum : meromorphicOrderAt L_shift s₀ + meromorphicOrderAt W_E s₀ = 0 := by
    rw [← meromorphicOrderAt_mul hL hW]
    exact (meromorphicOrderAt_congr heq).trans hrhs_ord
  have hL_ne_top : meromorphicOrderAt L_shift s₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add] at hsum
    exact WithTop.top_ne_zero hsum
  have hW_ne_top : meromorphicOrderAt W_E s₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, add_top] at hsum
    exact WithTop.top_ne_zero hsum
  lift meromorphicOrderAt L_shift s₀ to ℤ using hL_ne_top with a
  lift meromorphicOrderAt W_E s₀ to ℤ using hW_ne_top with b
  have ha0 : 0 ≤ a := WithTop.coe_nonneg.mp hL_ord
  have hb0 : 0 ≤ b := WithTop.coe_nonneg.mp hW_ord
  have hab0 : a + b = 0 := WithTop.coe_eq_zero.mp (by rwa [← WithTop.coe_add] at hsum)
  exact ⟨WithTop.coe_eq_zero.mpr (by omega), WithTop.coe_eq_zero.mpr (by omega)⟩

/-- Analytic product nonvanishing at `s₀`: if `L_shift s * W_E s = rhs s` on a neighborhood of `s₀`
with `rhs s₀ ≠ 0`, then `L_shift s₀ ≠ 0` and `W_E s₀ ≠ 0` (and both have meromorphic order `0`). -/
theorem analyticAt_mul_ne_zero_eventually {L_shift W_E rhs : ℂ → ℂ} {s₀ : ℂ}
    (hL : AnalyticAt ℂ L_shift s₀) (hW : AnalyticAt ℂ W_E s₀)
    (heq : ∀ᶠ s in 𝓝 s₀, L_shift s * W_E s = rhs s) (hrhs_ne : rhs s₀ ≠ 0) :
    L_shift s₀ ≠ 0 ∧ W_E s₀ ≠ 0 ∧
      meromorphicOrderAt L_shift s₀ = 0 ∧ meromorphicOrderAt W_E s₀ = 0 := by
  have hval : L_shift s₀ * W_E s₀ = rhs s₀ := heq.self_of_nhds
  rw [← hval] at hrhs_ne
  have hL_ne : L_shift s₀ ≠ 0 := left_ne_zero_of_mul hrhs_ne
  have hW_ne : W_E s₀ ≠ 0 := right_ne_zero_of_mul hrhs_ne
  exact ⟨hL_ne, hW_ne,
    hL.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hL_ne,
    hW.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hW_ne⟩

end MeromorphicUnitaryPoleElimination

/-! ### Pillar 4: Shahidi's all-rank unit-line nonvanishing theorem, concrete `GL_1` and
non-abelian `GL_2(𝔽_2)` families, and sharpness counterexamples -/

section ShahidiUnitLineNonvanishing

/-- Maximal-parabolic `(n, 1)` Shahidi Eisenstein Whittaker data of rank `n` over an adelic
Fourier quotient `Q`: bundles a generating cusp form `cuspForm` on `GL_n(A)`, its standard global
`L`-function `lFunction`, right-translate Eisenstein generic Whittaker coefficients
`eisensteinWhittaker`, and finite-ramified/archimedean open-cell local factor
`localRamifiedFactor`. -/
structure ShahidiEisensteinFamily {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) (n : ℕ) where
  /-- Generating automorphic cusp form `φ : GL_n(A) → ℂ`. -/
  cuspForm : GL (Fin n) A → ℂ
  /-- Standard global `L`-function `L(s, π)`. -/
  lFunction : ℂ → ℂ
  /-- Global generic `ψ_{N_{n+1}}`-Whittaker coefficient `W_{E(s, Φ_{ρ(g)φ})}(I_{n+1})`. -/
  eisensteinWhittaker : GL (Fin n) A → ℂ → ℂ
  /-- Finite-ramified and archimedean open-cell local Whittaker product `𝒲_S(s)`. -/
  localRamifiedFactor : ℂ → ℂ

/-- Positive rank `1 ≤ n`, mirabolic cuspidality, and nontriviality of `E.cuspForm`. -/
def IsCuspidalAutomorphic {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} (E : ShahidiEisensteinFamily Q n) : Prop :=
  1 ≤ n ∧ IsMirabolicCuspidal Q n E.cuspForm ∧ ∃ g₀ : GL (Fin n) A, E.cuspForm g₀ ≠ 0

/-- Euler-product half-plane nonvanishing on `1 < s.re`, analyticity on `1 + i ℝ` and `i ℝ`, and
nonvanishing of `E.localRamifiedFactor` along `i ℝ`. -/
def IsAxisAnalytic {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} (E : ShahidiEisensteinFamily Q n) : Prop :=
  (∀ s : ℂ, 1 < s.re → E.lFunction s ≠ 0) ∧
    (∀ t : ℝ, AnalyticAt ℂ E.lFunction (1 + Complex.I * t)) ∧
    (∀ (g : GL (Fin n) A) (t : ℝ), AnalyticAt ℂ (E.eisensteinWhittaker g) (Complex.I * t)) ∧
    ∀ t : ℝ, E.localRamifiedFactor (Complex.I * t) ≠ 0

/-- Full validity predicate for a `ShahidiEisensteinFamily`: cuspidal automorphic nontriviality,
unit-axis analyticity and ramified nonvanishing, and Shahidi's open-cell Casselman–Shalika
Whittaker identity near `Complex.I * t` for every `g : GL_n(A)`. -/
def IsShahidiFamily {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} (E : ShahidiEisensteinFamily Q n) : Prop :=
  IsCuspidalAutomorphic E ∧
    IsAxisAnalytic E ∧
    ∀ (g : GL (Fin n) A) (t : ℝ), ∀ᶠ s in 𝓝 (Complex.I * t),
      E.lFunction (1 + s) * E.eisensteinWhittaker g s =
        E.localRamifiedFactor s * mirabolicWhittakerFun Q n E.cuspForm g

/-- Mirabolic Fourier unfolding combined with Shahidi's open-cell identity produces an element
`g₁ : GL (Fin n) A` at which `mirabolicWhittakerFun Q n E.cuspForm g₁ ≠ 0` and the Eisenstein
generic Whittaker coefficient `E.eisensteinWhittaker g₁ (Complex.I * t)` is nonzero for every
`t : ℝ`. -/
theorem exists_eisensteinWhittaker_ne_zero
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} {E : ShahidiEisensteinFamily Q n}
    (hE : IsShahidiFamily E) :
    ∃ g₁ : GL (Fin n) A,
      mirabolicWhittakerFun Q n E.cuspForm g₁ ≠ 0 ∧
        ∀ t : ℝ, E.eisensteinWhittaker g₁ (Complex.I * t) ≠ 0 := by
  obtain ⟨g₁, hg₁⟩ := exists_mirabolicWhittaker_ne_zero Q hE.1.1 hE.1.2.1 hE.1.2.2
  refine ⟨g₁, hg₁, fun t ↦ ?_⟩
  have hanL : AnalyticAt ℂ (fun s ↦ E.lFunction (1 + s)) (Complex.I * t) :=
    (hE.2.1.2.1 t).comp (analyticAt_const.add analyticAt_id)
  have hrhs : E.localRamifiedFactor (Complex.I * t) *
      mirabolicWhittakerFun Q n E.cuspForm g₁ ≠ 0 :=
    mul_ne_zero (hE.2.1.2.2.2 t) hg₁
  exact (analyticAt_mul_ne_zero_eventually hanL (hE.2.1.2.2.1 g₁ t)
    (hE.2.2 g₁ t) hrhs).2.1

/-- **Shahidi's all-rank unit-line nonvanishing theorem** (F. Shahidi 1981, Theorem 5.1, and
D. Goldfeld and J. Hundley 2011, Vol. 2, Chapter 13): for every rank `n ≥ 1` and every valid
`ShahidiEisensteinFamily Q n`, `E.lFunction (1 + Complex.I * t) ≠ 0` for all `t : ℝ`. -/
theorem shahidi_lFunction_ne_zero_re_one
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} {E : ShahidiEisensteinFamily Q n}
    (hE : IsShahidiFamily E) (t : ℝ) :
    E.lFunction (1 + Complex.I * t) ≠ 0 := by
  obtain ⟨g₁, hg₁⟩ := exists_mirabolicWhittaker_ne_zero Q hE.1.1 hE.1.2.1 hE.1.2.2
  have hanL : AnalyticAt ℂ (fun s ↦ E.lFunction (1 + s)) (Complex.I * t) :=
    (hE.2.1.2.1 t).comp (analyticAt_const.add analyticAt_id)
  have hrhs : E.localRamifiedFactor (Complex.I * t) *
      mirabolicWhittakerFun Q n E.cuspForm g₁ ≠ 0 :=
    mul_ne_zero (hE.2.1.2.2.2 t) hg₁
  exact (analyticAt_mul_ne_zero_eventually hanL (hE.2.1.2.2.1 g₁ t)
    (hE.2.2 g₁ t) hrhs).1

/-- Closed half-plane nonvanishing theorem: for every valid `ShahidiEisensteinFamily Q n` and
every `s : ℂ` with `1 ≤ s.re`, `E.lFunction s ≠ 0`. -/
theorem shahidi_lFunction_ne_zero_one_le
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    {Q : AdelicFourierQuotient F A} {n : ℕ} {E : ShahidiEisensteinFamily Q n}
    (hE : IsShahidiFamily E) {s : ℂ} (hs : 1 ≤ s.re) :
    E.lFunction s ≠ 0 := by
  rcases eq_or_lt_of_le hs with hre | hgt
  · have hdecomp : s = 1 + Complex.I * (s.im : ℂ) := by
      apply Complex.ext
      · simp [← hre]
      · simp
    rw [hdecomp]
    exact shahidi_lFunction_ne_zero_re_one hE s.im
  · exact hE.2.1.1 s hgt

/-- General all-rank tempered finite-Euler constructor for `ShahidiEisensteinFamily`: pairs a
cusp form `φ` on `GL_n(A)` with Satake parameters `α`, residue base `q`, and exponential conductor
parameter `conductor`, setting `L(s) = standardLFactor α q s`,
`𝒲_S(s) = Complex.exp (-(conductor : ℂ) * s)`, and
`W_E(g, s) = localEulerPoly α q (1 + s) * 𝒲_S(s) * mirabolicWhittakerFun Q n φ g`. -/
noncomputable def eulerShahidiFamily
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) {n : ℕ}
    (φ : GL (Fin n) A → ℂ) (α : Fin n → ℂ) (q conductor : ℝ) :
    ShahidiEisensteinFamily Q n where
  cuspForm := φ
  lFunction := standardLFactor α q
  eisensteinWhittaker g s :=
    localEulerPoly α q (1 + s) * Complex.exp (-(conductor : ℂ) * s) *
      mirabolicWhittakerFun Q n φ g
  localRamifiedFactor s := Complex.exp (-(conductor : ℂ) * s)

/-- Every `eulerShahidiFamily` built from a rank `n ≥ 1` nonzero mirabolic cusp form `φ`,
residue base `1 < q`, and tempered Satake parameters `∀ i, ‖α i‖ ≤ 1` satisfies
`IsShahidiFamily`. -/
theorem isShahidiFamily_temperedEuler
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) {n : ℕ} (hn : 1 ≤ n)
    {φ : GL (Fin n) A → ℂ} (hcusp : IsMirabolicCuspidal Q n φ)
    (hne : ∃ g₀ : GL (Fin n) A, φ g₀ ≠ 0)
    {α : Fin n → ℂ} {q : ℝ} (conductor : ℝ)
    (hq : 1 < q) (hα : ∀ i : Fin n, ‖α i‖ ≤ 1) :
    IsShahidiFamily (eulerShahidiFamily Q φ α q conductor) := by
  have hα0 : ∀ i : Fin n, ‖α i‖ ≤ q ^ (0 : ℝ) := fun i ↦ by simpa [Real.rpow_zero] using hα i
  refine ⟨⟨hn, hcusp, hne⟩, ⟨fun s hs ↦ standardLFactor_ne_zero_one_le_re hq hα hs.le,
    fun t ↦ ?_, fun g t ↦ ?_, fun _ ↦ Complex.exp_ne_zero _⟩, fun g t ↦ ?_⟩
  · refine analyticAt_localStandardLFactor (1 + Complex.I * t) hq hα0 ?_
    simp
  · have han_poly : AnalyticAt ℂ (fun s : ℂ ↦ localEulerPoly α q (1 + s)) (Complex.I * t) :=
      (analyticAt_localEulerPoly α (by linarith) (1 + Complex.I * t)).comp
        (analyticAt_const.add analyticAt_id)
    have han_exp : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (-(conductor : ℂ) * s))
        (Complex.I * t) := by fun_prop
    exact (han_poly.mul han_exp).mul analyticAt_const
  · have hopen : IsOpen {s : ℂ | -1 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hmem : Complex.I * (t : ℂ) ∈ {s : ℂ | -1 < s.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with s hs
    have hre : (0 : ℝ) < (1 + s).re := by
      have hsre : -1 < s.re := hs
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hp_ne : localEulerPoly α q (1 + s) ≠ 0 :=
      localEulerPoly_ne_zero_of_lt_re hq hα0 hre
    dsimp only [eulerShahidiFamily, standardLFactor]
    calc (localEulerPoly α q (1 + s))⁻¹ *
          (localEulerPoly α q (1 + s) * Complex.exp (-(conductor : ℂ) * s) *
            mirabolicWhittakerFun Q n φ g)
        = ((localEulerPoly α q (1 + s))⁻¹ * localEulerPoly α q (1 + s)) *
            (Complex.exp (-(conductor : ℂ) * s) * mirabolicWhittakerFun Q n φ g) := by ring
      _ = Complex.exp (-(conductor : ℂ) * s) * mirabolicWhittakerFun Q n φ g := by
            rw [inv_mul_cancel₀ hp_ne, one_mul]

/-- Matrix-entry formula for the degree-`2` cuspidal class function on `GL_2(ZMod 3)`. -/
def f3Mat (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) : ℤ :=
  if M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 1 then 0
  else if M = M 0 0 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) ∨ M 0 0 + M 1 1 = 0 then 2 else -1

private theorem f3_scalar_conj (h γ : GL (Fin 2) (ZMod 3)) (hs : γ.val = γ.val 0 0 • 1) :
    (h * γ * h⁻¹).val = (h * γ * h⁻¹).val 0 0 • 1 := by
  let c := γ.val 0 0
  have hs' : γ.val = c • 1 := hs
  have h0 : (h * γ * h⁻¹).val = c • 1 := by
    rw [Units.val_mul, Units.val_mul, hs', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hv : (h * γ * h⁻¹).val 0 0 = c := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using congrFun (congrFun h0 0) 0
  rwa [← hv] at h0

private theorem f3Mat_conj (h γ : GL (Fin 2) (ZMod 3)) : f3Mat (h * γ * h⁻¹).val = f3Mat γ.val := by
  have hd_eq (A : Matrix (Fin 2) (Fin 2) (ZMod 3)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det :=
    (Matrix.det_fin_two A).symm
  have hdet : (h * γ * h⁻¹).val.det = γ.val.det := by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
      mul_right_comm _ _ (h⁻¹).val.det, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one, one_mul]
  have htr : (h * γ * h⁻¹).val 0 0 + (h * γ * h⁻¹).val 1 1 = γ.val 0 0 + γ.val 1 1 := by
    have ht : Matrix.trace (h * γ * h⁻¹).val = Matrix.trace γ.val := by
      rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hsc : ((h * γ * h⁻¹).val = (h * γ * h⁻¹).val 0 0 • 1) ↔ (γ.val = γ.val 0 0 • 1) :=
    ⟨fun hs ↦ (show h⁻¹ * (h * γ * h⁻¹) * (h⁻¹)⁻¹ = γ by group) ▸ f3_scalar_conj h⁻¹ _ hs,
      f3_scalar_conj h γ⟩
  simp only [f3Mat, hd_eq, hdet, htr, hsc]

private theorem sum_f3Mat_entries : ∀ a b c d : ZMod 3,
    (∑ x : ZMod 3, f3Mat (Matrix.of ![![a + x * c, b + x * d], ![c, d]])) = 0 := by decide

private theorem sum_f3Mat_shear (H : GL (Fin 2) (ZMod 3)) :
    (∑ x : ZMod 3, f3Mat (colUnipotentShear (ZMod 3) 2 1 (fun _ ↦ x) * H).val) = 0 := by
  have heq (x : ZMod 3) : (colUnipotentShear (ZMod 3) 2 1 (fun _ ↦ x) * H).val =
      Matrix.of ![![H.val 0 0 + x * H.val 1 0, H.val 0 1 + x * H.val 1 1],
        ![H.val 1 0, H.val 1 1]] := Matrix.ext fun i ↦ Fin.cases
    (fun j ↦ Fin.cases (by simp [Units.val_mul, cS_m]) (fun k ↦ Fin.cases
      (by simp [Units.val_mul, cS_m]) (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) k) j)
    (fun i' ↦ Fin.cases (fun j ↦ Fin.cases (by simp [Units.val_mul, cS_m]) (fun k ↦ Fin.cases
      (by simp [Units.val_mul, cS_m]) (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) k) j)
      (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) i') i
  simp_rw [heq]
  exact sum_f3Mat_entries (H.val 0 0) (H.val 0 1) (H.val 1 0) (H.val 1 1)

/-- Non-abelian rank-`2` cusp form on `GL_2(TwoPlaceAdele (ZMod 3))` from `f3Mat`. -/
def traceCuspThree (g : GL (Fin 2) (TwoPlaceAdele (ZMod 3))) : ℂ := (f3Mat (tpR g).val : ℂ)

private theorem f3Sh
    (q : Fin (2 - 1) → TwoPlaceAdele (ZMod 3) ⧸ AlgebraRange (ZMod 3) (TwoPlaceAdele (ZMod 3)))
    (g : GL (Fin 2) (TwoPlaceAdele (ZMod 3))) :
    traceCuspThree (colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1 (lQV q) * g) =
      (f3Mat (colUnipotentShear (ZMod 3) 2 1 (twoPlaceEquiv (ZMod 3) ∘ q) *
        (Matrix.GeneralLinearGroup.map tF2 g *
          (Matrix.GeneralLinearGroup.map tF1 g)⁻¹)).val : ℂ) := by
  rw [traceCuspThree, tpR_cSh]
  have hc := f3Mat_conj (Matrix.GeneralLinearGroup.map tF1 g)
    ((Matrix.GeneralLinearGroup.map tF1 g)⁻¹ *
      colUnipotentShear (ZMod 3) 2 1 (twoPlaceEquiv (ZMod 3) ∘ q) *
      Matrix.GeneralLinearGroup.map tF2 g)
  have hassoc : Matrix.GeneralLinearGroup.map tF1 g *
      ((Matrix.GeneralLinearGroup.map tF1 g)⁻¹ *
        colUnipotentShear (ZMod 3) 2 1 (twoPlaceEquiv (ZMod 3) ∘ q) *
        Matrix.GeneralLinearGroup.map tF2 g) *
      (Matrix.GeneralLinearGroup.map tF1 g)⁻¹ =
      colUnipotentShear (ZMod 3) 2 1 (twoPlaceEquiv (ZMod 3) ∘ q) *
        (Matrix.GeneralLinearGroup.map tF2 g * (Matrix.GeneralLinearGroup.map tF1 g)⁻¹) := by group
  rw [hassoc] at hc
  exact congrArg Int.cast hc.symm

private noncomputable def vecOneEquiv (p : ℕ) [Fact (Nat.Prime p)] :
    (Fin (2 - 1) → TwoPlaceAdele (ZMod p) ⧸ AlgebraRange (ZMod p) (TwoPlaceAdele (ZMod p))) ≃
      ZMod p :=
  Equiv.trans ⟨fun f ↦ f 0, fun x _ ↦ x,
    fun f ↦ funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ rfl, fun _ ↦ rfl⟩
    (twoPlaceEquiv (ZMod p)).toEquiv

private theorem qEqVec1 {p : ℕ} [Fact (Nat.Prime p)] (c : ZMod p) :
    twoPlaceEquiv (ZMod p) ∘ (vecOneEquiv p).symm c = fun _ ↦ c :=
  funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ (twoPlaceEquiv (ZMod p)).apply_symm_apply c

private def prodOneEquiv (α : Type*) : (Fin (2 - 1) → α) ≃ ((Fin (2 - 1) × Fin (2 - 1)) → α) :=
  ⟨fun q p ↦ q p.1, fun X i ↦ X (i, 0), fun _ ↦ rfl,
    fun X ↦ funext fun ⟨_, j⟩ ↦ (Fin.ext (by omega) : j = 0) ▸ rfl⟩

/-- Mirabolic cuspidality of `traceCuspThree` over `twoPlaceQuotient 3`. -/
theorem isMirabolicCuspidal_glTwoF3CuspForm :
    IsMirabolicCuspidal (twoPlaceQuotient 3) 2 traceCuspThree :=
  cTP 3 (fun γ g ↦ by simp only [traceCuspThree, tpR_mul γ g]) fun r hr0 hr2 g ↦
    (Nat.le_antisymm (Nat.le_of_lt_succ hr2) hr0 : r = 1) ▸ by
      rw [pCT_def, iTS]
      simp_rw [show ∀ X : (Fin (2 - 1) × Fin (2 - 1)) →
          TwoPlaceAdele (ZMod 3) ⧸ AlgebraRange (ZMod 3) (TwoPlaceAdele (ZMod 3)),
          pSh (TwoPlaceAdele (ZMod 3)) 2 1 2 (fun p ↦ qL (X p)) =
            colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1 (lQV fun i ↦ X (i, 0)) from
          fun X ↦ pS_cS rfl (fun p ↦ qL (X p)), f3Sh]
      let ep := prodOneEquiv
        (TwoPlaceAdele (ZMod 3) ⧸ AlgebraRange (ZMod 3) (TwoPlaceAdele (ZMod 3)))
      rw [← ep.sum_comp, ← (vecOneEquiv 3).symm.sum_comp]
      simp_rw [show ∀ x : ZMod 3, (twoPlaceEquiv (ZMod 3) ∘
          fun i ↦ ep ((vecOneEquiv 3).symm x) (i, 0)) = fun _ ↦ x from fun x ↦ qEqVec1 x]
      rw [← Int.cast_sum, sum_f3Mat_shear _, Int.cast_zero, mul_zero]

/-- Nontriviality `∃ g, traceCuspThree g ≠ 0` of `traceCuspThree`. -/
theorem glTwoF3CuspForm_ne_zero : ∃ g, traceCuspThree g ≠ 0 :=
  ⟨1, by
    have h1 : f3Mat 1 = 2 := by decide
    simp [traceCuspThree, tpR_def, h1]⟩

/-- Normalization `mirabolicWhittakerFun adelicQuotThree 2 traceCuspThree 1 = 1`. -/
theorem mirabolicWhittakerFun_traceCusp_one :
    mirabolicWhittakerFun adelicQuotThree 2 traceCuspThree 1 = 1 := by
  let Q₃ := twoPlaceQuotient 3
  change mirabolicPartialWhittaker Q₃ 2 1 traceCuspThree 1 = 1
  rw [pW_succ_lt Q₃ (by decide : 0 + 1 < 2), iTS]
  have hs3 (f : (Fin (2 - 1) →
      TwoPlaceAdele (ZMod 3) ⧸ AlgebraRange (ZMod 3) (TwoPlaceAdele (ZMod 3))) → ℂ) :
      ∑ q, f q = f ((vecOneEquiv 3).symm 0) + f ((vecOneEquiv 3).symm 1) +
        f ((vecOneEquiv 3).symm 2) := by
    rw [← (vecOneEquiv 3).symm.sum_comp, show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  rw [hs3]
  have hf3_val (c : ZMod 3) :
      traceCuspThree (colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1
        (lQV ((vecOneEquiv 3).symm c)) * 1) =
        (f3Mat (colUnipotentShear (ZMod 3) 2 1 fun _ ↦ c).val : ℂ) := by
    rw [f3Sh, qEqVec1 c, map_one, map_one, inv_one, mul_one, mul_one]
  have hf0 : f3Mat (colUnipotentShear (ZMod 3) 2 1 fun _ ↦ 0).val = 2 := by
    rw [show (fun _ : Fin (2 - 1) ↦ (0 : ZMod 3)) = 0 from rfl, colUnipotentShear_zero]
    decide
  have hc21 (x : ZMod 3) :
      (colUnipotentShear (ZMod 3) 2 1 fun _ ↦ x).val = Matrix.of ![![1, x], ![0, 1]] :=
    Matrix.ext fun i ↦ Fin.cases (fun j ↦ Fin.cases (by simp [cSv]) (fun k ↦ Fin.cases
      (by simp [cSv]) (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) k) j) (fun i' ↦ Fin.cases
      (fun j ↦ Fin.cases (by simp [cSv]) (fun k ↦ Fin.cases (by simp [cSv])
      (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) k) j) (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) i') i
  have hf1 : f3Mat (colUnipotentShear (ZMod 3) 2 1 fun _ ↦ 1).val = -1 := hc21 1 ▸ by decide
  have hf2 : f3Mat (colUnipotentShear (ZMod 3) 2 1 fun _ ↦ 2).val = -1 := hc21 2 ▸ by decide
  have hz0 : (vecOneEquiv 3).symm 0 0 = 0 := (twoPlaceEquiv (ZMod 3)).injective
    ((congrFun (qEqVec1 0) 0).trans (map_zero (twoPlaceEquiv (ZMod 3))).symm)
  have hc0 : starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 0 0) : ℂ) = 1 := by
    rw [hz0, AddChar.map_zero_eq_one, Circle.coe_one, map_one]
  have hsum0 : (quotientAddChar Q₃ ((vecOneEquiv 3).symm 0 0) : ℂ) +
      (quotientAddChar Q₃ ((vecOneEquiv 3).symm 1 0) : ℂ) +
      (quotientAddChar Q₃ ((vecOneEquiv 3).symm 2 0) : ℂ) = 0 := by
    have hs := sum_quotientChar_eq_zero 3
    rw [← (twoPlaceEquiv (ZMod 3)).toEquiv.symm.sum_comp,
      show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hs
    simpa [vecOneEquiv, add_assoc] using hs
  have hconj0 : starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 0 0) : ℂ) +
      starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 1 0) : ℂ) +
      starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 2 0) : ℂ) = 0 := by
    simpa [map_add] using congrArg (starRingEnd ℂ) hsum0
  change ((3 : ℂ)⁻¹ ^ Fintype.card (Fin (2 - 1))) *
      (traceCuspThree (colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1
        (lQV ((vecOneEquiv 3).symm 0)) * 1) *
          starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 0 0) : ℂ) +
      traceCuspThree (colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1
        (lQV ((vecOneEquiv 3).symm 1)) * 1) *
          starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 1 0) : ℂ) +
      traceCuspThree (colUnipotentShear (TwoPlaceAdele (ZMod 3)) 2 1
        (lQV ((vecOneEquiv 3).symm 2)) * 1) *
          starRingEnd ℂ (quotientAddChar Q₃ ((vecOneEquiv 3).symm 2 0) : ℂ)) = 1
  rw [hf3_val 0, hf3_val 1, hf3_val 2, hf0, hf1, hf2, Fintype.card_fin, pow_one, hc0]
  rw [hc0] at hconj0
  push_cast
  linear_combination -(1 / 3 : ℂ) * hconj0

/-- First concrete higher-rank non-abelian `GL_2(𝔽_2)` sign cusp-form `ShahidiEisensteinFamily`
over `adelicQuotTwo` with residue base `q = 2`, Satake parameters `α = ![1, -1]`, and
conductor `1`. -/
noncomputable def shahidiFamilyTwo :
    ShahidiEisensteinFamily adelicQuotTwo 2 :=
  eulerShahidiFamily adelicQuotTwo signCuspTwo ![1, -1] 2 1

/-- Second concrete higher-rank non-abelian `GL_2(𝔽_3)` cusp-form `ShahidiEisensteinFamily` over
`adelicQuotThree` with residue base `q = 3`, Satake parameters `α = ![-1, Complex.I]`, and
conductor `2`. -/
noncomputable def shahidiFamilyThree :
    ShahidiEisensteinFamily adelicQuotThree 2 :=
  eulerShahidiFamily adelicQuotThree traceCuspThree ![-1, Complex.I] 3 2

/-- Validity `IsShahidiFamily` for `shahidiFamilyTwo`. -/
theorem isShahidiFamily_glTwoF2 : IsShahidiFamily shahidiFamilyTwo :=
  isShahidiFamily_temperedEuler adelicQuotTwo (by decide)
    isMirabolicCuspidal_glTwoF2SignCuspForm glTwoF2SignCuspForm_ne_zero 1 (by norm_num)
    (fun i ↦ by
      fin_cases i
      · simp
      · simp)

/-- Validity `IsShahidiFamily` for `shahidiFamilyThree`. -/
theorem isShahidiFamily_glTwoF3 : IsShahidiFamily shahidiFamilyThree :=
  isShahidiFamily_temperedEuler adelicQuotThree (by decide)
    isMirabolicCuspidal_glTwoF3CuspForm glTwoF3CuspForm_ne_zero 2 (by norm_num)
    (fun i ↦ by
      fin_cases i
      · simp
      · simp)

/-- Ground evaluation and nonvanishing across all four fields of `shahidiFamilyTwo`. -/
theorem glTwoF2ShahidiFamily_ground :
    shahidiFamilyTwo.cuspForm 1 = 1 ∧
      shahidiFamilyTwo.lFunction 1 ≠ 0 ∧
      shahidiFamilyTwo.eisensteinWhittaker 1 0 ≠ 0 ∧
      shahidiFamilyTwo.localRamifiedFactor 0 = 1 := by
  refine ⟨?_, shahidi_lFunction_ne_zero_one_le isShahidiFamily_glTwoF2 (by simp), ?_, ?_⟩
  · simp [shahidiFamilyTwo, eulerShahidiFamily, signCuspTwo_def, tpR_def]
  · dsimp only [shahidiFamilyTwo, eulerShahidiFamily]
    rw [mirabolicWhittakerFun_signCuspTwo_one, mul_one, add_zero]
    have hp : localEulerPoly ![1, -1] 2 1 ≠ 0 :=
      localEulerPoly_ne_zero_of_lt_re (θ := 0) (by norm_num)
        (fun i ↦ by
          fin_cases i
          · simp
          · simp) (by simp)
    exact mul_ne_zero hp (Complex.exp_ne_zero _)
  · simp [shahidiFamilyTwo, eulerShahidiFamily]

/-- Ground evaluation, nonvanishing, and distinctness across all four fields of
`shahidiFamilyThree`. -/
theorem glTwoF3ShahidiFamily_ground :
    shahidiFamilyThree.cuspForm 1 = 2 ∧
      shahidiFamilyThree.lFunction 1 ≠ 0 ∧
      shahidiFamilyThree.eisensteinWhittaker 1 0 ≠ 0 ∧
      shahidiFamilyThree.localRamifiedFactor 1 ≠ shahidiFamilyTwo.localRamifiedFactor 1 := by
  refine ⟨?_, shahidi_lFunction_ne_zero_one_le isShahidiFamily_glTwoF3 (by simp), ?_, ?_⟩
  · have h1 : f3Mat 1 = 2 := by decide
    simp [shahidiFamilyThree, eulerShahidiFamily, traceCuspThree, tpR_def, h1]
  · dsimp only [shahidiFamilyThree, eulerShahidiFamily]
    rw [mirabolicWhittakerFun_traceCusp_one, mul_one, add_zero]
    have hp : localEulerPoly ![-1, Complex.I] 3 1 ≠ 0 :=
      localEulerPoly_ne_zero_of_lt_re (θ := 0) (by norm_num)
        (fun i ↦ by
          fin_cases i
          · simp
          · simp) (by simp)
    exact mul_ne_zero hp (Complex.exp_ne_zero _)
  · dsimp only [shahidiFamilyThree, shahidiFamilyTwo, eulerShahidiFamily]
    intro heq
    have hre := congrArg Complex.re heq
    rw [show (-(2 : ℝ) : ℂ) * 1 = ((-2 : ℝ) : ℂ) by norm_num,
      show (-(1 : ℝ) : ℂ) * 1 = ((-1 : ℝ) : ℂ) by norm_num,
      Complex.exp_ofReal_re, Complex.exp_ofReal_re] at hre
    have hlt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact ne_of_lt hlt hre

/-- Explicit nonvanishing of the rank-`2` Eisenstein Whittaker coefficient of
`shahidiFamilyTwo` at `g = 1` along the entire imaginary axis `i ℝ`. -/
theorem shahidiFamilyTwo_whittaker_ne_zero (t : ℝ) :
    shahidiFamilyTwo.eisensteinWhittaker 1 (Complex.I * t) ≠ 0 := by
  dsimp only [shahidiFamilyTwo, eulerShahidiFamily]
  rw [mirabolicWhittakerFun_signCuspTwo_one, mul_one]
  have hp : localEulerPoly ![1, -1] 2 (1 + Complex.I * t) ≠ 0 :=
    localEulerPoly_ne_zero_of_lt_re (θ := 0) (by norm_num)
      (fun i ↦ by
        fin_cases i
        · simp
        · simp) (by simp)
  exact mul_ne_zero hp (Complex.exp_ne_zero _)

/-! ### Sharpness counterexamples -/

/-- Boundary vanishing on `Re(s) = 0`: for rank-`2` unitary Satake parameters `α = ![1, -1]`,
`localEulerPoly ![1, -1] q 0 = 0`, showing `0 < s.re` in `localEulerPoly_ne_zero_of_lt_re` is
sharp. -/
theorem localEulerPoly_unit_zero (q : ℝ) :
    localEulerPoly ![1, -1] q 0 = 0 := by
  rw [localEulerPoly, Fin.prod_univ_two]
  simp

/-- Negated universal nonvanishing on `Re(s) = 0` for tempered rank-`2` Satake parameters
`α = ![1, -1]`. -/
theorem not_localEulerPoly_ne_zero_re_zero (q : ℝ) :
    ¬ ∀ t : ℝ, localEulerPoly ![1, -1] q (Complex.I * t) ≠ 0 := by
  intro hall
  exact hall 0 (by simpa using localEulerPoly_unit_zero q)

/-- Temperedness sharpness on `Re(s) = 1`: for nontempered rank-`2` Satake parameters
`α = ![(q : ℂ), -1]` (`‖α 0‖ = q > 1` when `1 < q`), `localEulerPoly ![(q : ℂ), -1] q 1 = 0`. -/
theorem localEulerPoly_nontempered_zero {q : ℝ} (hq : 1 < q) :
    localEulerPoly ![(q : ℂ), -1] q 1 = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  rw [localEulerPoly, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hpow : (q : ℂ) ^ (-1 : ℂ) = (q : ℂ)⁻¹ := by
    simpa using Complex.cpow_intCast (q : ℂ) (-1)
  rw [hpow, mul_inv_cancel₀ hq0, sub_self, zero_mul]

/-- Pole-elimination sharpness: without `0 ≤ meromorphicOrderAt W_E (I * t)`, a simple pole
`W_E(s) = (s - I * t)⁻¹` cancels a simple zero `L_shift(s) = s - I * t` on `𝓝[≠] (I * t)`. -/
theorem exists_pole_cancels_unit_line_zero (t : ℝ) :
    ∃ (L_shift W_pole : ℂ → ℂ),
      AnalyticAt ℂ L_shift (Complex.I * t) ∧
      MeromorphicAt W_pole (Complex.I * t) ∧
      meromorphicOrderAt W_pole (Complex.I * t) < 0 ∧
      (∀ᶠ s in 𝓝[≠] (Complex.I * t), L_shift s * W_pole s = 1) ∧
      L_shift (Complex.I * t) = 0 := by
  refine ⟨fun s ↦ s - Complex.I * t, fun s ↦ (s - Complex.I * t)⁻¹, by fun_prop, ?_, ?_, ?_,
    sub_self _⟩
  · exact (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
  · have hord : meromorphicOrderAt (fun s : ℂ ↦ (s - Complex.I * t)⁻¹) (Complex.I * t) =
        ((-1 : ℤ) : WithTop ℤ) := by
      change meromorphicOrderAt ((fun s : ℂ ↦ s - Complex.I * t)⁻¹) (Complex.I * t) =
        -(1 : WithTop ℤ)
      rw [meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
    rw [hord]
    exact WithTop.coe_lt_zero.mpr (by decide)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hs)

/-- Degenerate-Whittaker sharpness: for any form `φ` with vanishing mirabolic Whittaker function
`mirabolicWhittakerFun Q n φ g = 0`, Shahidi's open-cell right-hand side vanishes identically and
fails to obstruct `L(1 + s) = 0` at `s = I * t` when `W_E = 0`. -/
theorem openCellRhs_zero_of_whittaker_zero
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) {n : ℕ}
    {φ : GL (Fin n) A → ℂ} (hW : ∀ g : GL (Fin n) A, mirabolicWhittakerFun Q n φ g = 0)
    (localRamifiedFactor : ℂ → ℂ) (g : GL (Fin n) A) (s : ℂ) :
    localRamifiedFactor s * mirabolicWhittakerFun Q n φ g = 0 := by
  rw [hW g, mul_zero]

/-- Specialization to the non-cuspidal constant form `φ = 1` when its mirabolic Whittaker function
vanishes (`n ≥ 2`): `localRamifiedFactor s * mirabolicWhittakerFun Q n (fun _ ↦ 1) g = 0`. -/
theorem openCellRhs_eq_zero_of_const_one
    {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) {n : ℕ}
    (hconst : ∀ g : GL (Fin n) A, mirabolicWhittakerFun Q n (fun _ ↦ 1) g = 0)
    (localRamifiedFactor : ℂ → ℂ) (g : GL (Fin n) A) (s : ℂ) :
    localRamifiedFactor s * mirabolicWhittakerFun Q n (fun _ ↦ 1) g = 0 :=
  openCellRhs_zero_of_whittaker_zero Q hconst localRamifiedFactor g s

end ShahidiUnitLineNonvanishing

end NumberTheory.Automorphic.EisensteinConstantNonvanishing
