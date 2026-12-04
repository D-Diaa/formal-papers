module

public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Level-Two Congruence Subgroups, Even Transvections, and Permutation Reductions

For `n : ℕ` (and general finite index types `ι`), this module develops the level-`2` reduction
homomorphism `modTwoHom n : GL (Fin n) ℤ →* GL (Fin n) (ZMod 2)`, its kernel
`principalCongruenceSubgroupZMod (Fin n) 2` (`Γ(2)`), the permutation-modulo-`2` congruence
subgroup `permCongruenceSubgroup n` (`CA(n)`), explicit generating sets, and block-upper-triangular
modulo-`2` lifting theorems.

## Main declarations

* `Matrix.GeneralLinearGroup.modTwoHom`, `Matrix.GeneralLinearGroup.ker_modTwoHom`,
  `Matrix.GeneralLinearGroup.surjective_modTwoHom`: reduction modulo `2` from `GL (Fin n) ℤ` onto
  `GL (Fin n) (ZMod 2)` with kernel `principalCongruenceSubgroupZMod (Fin n) 2`.
* `Matrix.GeneralLinearGroup.evenTransvection`,
  `Matrix.GeneralLinearGroup.diagGL_mem_principalCongruenceSubgroupZMod_two`,
  `Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_two_eq_closure`: even elementary
  transvections `I + 2 E_{ij}` (`i ≠ j`), `TauCeti.diagGL` sign-diagonal matrices, and generation of
  `Γ(2)`.
* `Matrix.GeneralLinearGroup.permMatrixSubgroup`,
  `Matrix.GeneralLinearGroup.permCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.mem_permCongruenceSubgroup_iff_exists_perm`,
  `Matrix.GeneralLinearGroup.transposeGL`,
  `Matrix.GeneralLinearGroup.transposeGL_mem_permCongruenceSubgroup_iff`,
  `Matrix.GeneralLinearGroup.permCongruenceSubgroup_eq_closure`,
  `Matrix.GeneralLinearGroup.surjective_modTwoHom_permCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.permCongruenceSubgroupQuotientEquiv`:
  structural properties, generators, and `S_n` quotient isomorphism for `CA(n)` via
  `TauCeti.permutationGL`.
* `Matrix.GeneralLinearGroup.exists_gl_lift_of_blockUpperTriangular`,
  `Matrix.GeneralLinearGroup.exists_mem_principalCongruenceSubgroupZMod_two_mulVec_eq`:
  block-upper-triangular modulo-`2` lifting and `Γ(2)`-vector transport.
* `Matrix.GeneralLinearGroup.evenTransvection_zero_one_mem_permCongruenceSubgroup`,
  `Matrix.GeneralLinearGroup.swap_permutationGL_mem_permCongruenceSubgroup_not_principal`,
  `Matrix.GeneralLinearGroup.exists_not_mem_permCongruenceSubgroup_fin_two`:
  nontriviality of `Γ(2)` and strict inclusions `Γ(2) < CA(2) < GL (Fin 2) ℤ`.
-/

public section

open Finset

namespace Matrix.GeneralLinearGroup

/-! ### Mod-2 reduction homomorphism -/

/-- Entrywise reduction modulo `2` as a group homomorphism `GL (Fin n) ℤ →* GL (Fin n) (ZMod 2)`. -/
def modTwoHom (n : ℕ) : GL (Fin n) ℤ →* GL (Fin n) (ZMod 2) :=
  map (Int.castRingHom (ZMod 2))

theorem modTwoHom_def (n : ℕ) : modTwoHom n = map (Int.castRingHom (ZMod 2)) := by rfl

@[simp, grind =]
theorem modTwoHom_apply (n : ℕ) (g : GL (Fin n) ℤ) (i j : Fin n) :
    (modTwoHom n g : Matrix (Fin n) (Fin n) (ZMod 2)) i j =
      ((g : Matrix (Fin n) (Fin n) ℤ) i j : ZMod 2) := by rfl

/-- The kernel of `modTwoHom n` is `principalCongruenceSubgroupZMod (Fin n) 2`. -/
@[simp, grind =]
theorem ker_modTwoHom (n : ℕ) :
    (modTwoHom n).ker = principalCongruenceSubgroupZMod (Fin n) 2 := by
  rw [modTwoHom_def, principalCongruenceSubgroupZMod_def]

/-- Reduction modulo `2` from `GL (Fin n) ℤ` to `GL (Fin n) (ZMod 2)` is surjective. -/
theorem surjective_modTwoHom (n : ℕ) : Function.Surjective (modTwoHom n) := by
  intro g
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdet1 : (g : Matrix (Fin n) (Fin n) (ZMod 2)).det = 1 := by
    simpa [val_det_apply] using congrArg Units.val (Subsingleton.elim g.det 1)
  let s : SpecialLinearGroup (Fin n) (ZMod 2) := ⟨g, hdet1⟩
  have hs_mem : s ∈ Subgroup.closure (Set.range
      (Matrix.TransvectionStruct.toSpecialLinearGroup :
        Matrix.TransvectionStruct (Fin n) (ZMod 2) → SpecialLinearGroup (Fin n) (ZMod 2))) := by
    rw [Matrix.SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]; trivial
  obtain ⟨u, hu⟩ : ∃ u : SpecialLinearGroup (Fin n) ℤ,
      SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) u = s := by
    refine Subgroup.closure_induction (p := fun x _ ↦ ∃ u : SpecialLinearGroup (Fin n) ℤ,
        SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) u = x) ?_ ?_ ?_ ?_ hs_mem
    · rintro _ ⟨⟨i, j, hij, c⟩, rfl⟩
      refine ⟨SpecialLinearGroup.transvection hij (c.val : ℤ), ?_⟩
      rw [Matrix.TransvectionStruct.toSpecialLinearGroup_mk, SpecialLinearGroup.map_transvection]
      simp
    · exact ⟨1, map_one _⟩
    · rintro x y _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u * v, map_mul _ u v⟩
    · rintro x _ ⟨u, rfl⟩; exact ⟨u⁻¹, map_inv _ u⟩
  refine ⟨SpecialLinearGroup.toGL u, ?_⟩
  ext i j
  simpa [modTwoHom_apply, s] using congrArg
    (fun x : SpecialLinearGroup (Fin n) (ZMod 2) ↦ (x : Matrix (Fin n) (Fin n) (ZMod 2)) i j) hu

/-! ### Even elementary transvections and sign-diagonal matrices -/

/-- The even elementary transvection `I + 2 E_{ij}` (`i ≠ j`) in `GL (Fin n) ℤ`. -/
def evenTransvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) : GL (Fin n) ℤ :=
  TauCeti.transvectionUnit hij (2 : ℤ)

theorem evenTransvection_def {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    evenTransvection i j hij = TauCeti.transvectionUnit hij (2 : ℤ) := by rfl

@[simp, grind =]
theorem coe_evenTransvection {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (evenTransvection i j hij : Matrix (Fin n) (Fin n) ℤ) = Matrix.transvection i j 2 := by
  rw [evenTransvection_def, TauCeti.coe_transvectionUnit]

@[simp, grind =]
theorem evenTransvection_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : Fin n) :
    (evenTransvection i j hij : Matrix (Fin n) (Fin n) ℤ) a b =
      (if a = b then 1 else 0) + (if a = i ∧ b = j then 2 else 0) := by
  simp [coe_evenTransvection, Matrix.transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]

@[simp]
theorem evenTransvection_zpow {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℤ) :
    evenTransvection i j hij ^ k = TauCeti.transvectionUnit hij (2 * k) := by
  rw [evenTransvection_def, ← TauCeti.toGL_transvection_eq_transvectionUnit,
    ← TauCeti.toGL_transvection_eq_transvectionUnit, ← map_zpow,
    SpecialLinearGroup.transvection_zpow, zsmul_eq_mul, mul_comm]; rfl

/-- Left multiplication by `evenTransvection i j hij ^ k` adds `2 * k` times row `j` to row `i`. -/
theorem evenTransvection_zpow_mul_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℤ)
    (g : GL (Fin n) ℤ) (a b : Fin n) :
    ((evenTransvection i j hij ^ k * g : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) a b =
      if a = i then (g : Matrix (Fin n) (Fin n) ℤ) i b + 2 * k * (g : Matrix (Fin n) (Fin n) ℤ) j b
      else (g : Matrix (Fin n) (Fin n) ℤ) a b := by
  rw [evenTransvection_zpow, Units.val_mul, TauCeti.coe_transvectionUnit]
  split_ifs with ha
  · subst ha; simp
  · exact Matrix.transvection_mul_apply_of_ne i j a b ha (2 * k) (g : Matrix (Fin n) (Fin n) ℤ)

/-- Right multiplication by `evenTransvection i j hij ^ k` adds `2 * k` times column `i` to
column `j`. -/
theorem mul_evenTransvection_zpow_apply {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℤ)
    (g : GL (Fin n) ℤ) (a b : Fin n) :
    ((g * evenTransvection i j hij ^ k : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ) a b =
      if b = j then (g : Matrix (Fin n) (Fin n) ℤ) a j + 2 * k * (g : Matrix (Fin n) (Fin n) ℤ) a i
      else (g : Matrix (Fin n) (Fin n) ℤ) a b := by
  rw [evenTransvection_zpow, Units.val_mul, TauCeti.coe_transvectionUnit]
  split_ifs with hb
  · subst hb; simp
  · exact Matrix.mul_transvection_apply_of_ne i j a b hb (2 * k) (g : Matrix (Fin n) (Fin n) ℤ)

/-- Every even elementary transvection belongs to `principalCongruenceSubgroupZMod (Fin n) 2`. -/
theorem evenTransvection_mem_principalCongruenceSubgroupZMod_two {n : ℕ} (i j : Fin n)
    (hij : i ≠ j) :
    evenTransvection i j hij ∈ principalCongruenceSubgroupZMod (Fin n) 2 := by
  rw [mem_principalCongruenceSubgroupZMod_iff_dvd]; intro a b
  rw [evenTransvection_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Every sign-diagonal matrix belongs to `principalCongruenceSubgroupZMod (Fin n) 2`. -/
theorem diagGL_mem_principalCongruenceSubgroupZMod_two {n : ℕ} (ε : Fin n → ℤˣ) :
    TauCeti.diagGL ε ∈ principalCongruenceSubgroupZMod (Fin n) 2 := by
  rw [mem_principalCongruenceSubgroupZMod_iff_dvd]; intro i j
  rw [TauCeti.diagGL_apply, Matrix.one_apply]
  split_ifs
  · rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  · simp

/-! ### Private Euclidean-reduction helpers for generation of `Γ(2)` -/

private def gammaTwoGenSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure
    ({g | ∃ (i j : Fin n) (hij : i ≠ j), g = evenTransvection i j hij} ∪
      {g | ∃ ε : Fin n → ℤˣ, g = TauCeti.diagGL ε})

private lemma evenTransvection_zpow_mem_gammaTwoGenSubgroup {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (k : ℤ) : evenTransvection i j hij ^ k ∈ gammaTwoGenSubgroup n :=
  Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl ⟨i, j, hij, rfl⟩)) k

private lemma diagGL_mem_gammaTwoGenSubgroup {n : ℕ} (ε : Fin n → ℤˣ) :
    TauCeti.diagGL ε ∈ gammaTwoGenSubgroup n :=
  Subgroup.subset_closure (Or.inr ⟨ε, rfl⟩)

private lemma gammaTwoGenSubgroup_le_principal (n : ℕ) :
    gammaTwoGenSubgroup n ≤ principalCongruenceSubgroupZMod (Fin n) 2 := by
  rw [gammaTwoGenSubgroup, Subgroup.closure_le]
  rintro g (⟨i, j, hij, rfl⟩ | ⟨ε, rfl⟩)
  · exact evenTransvection_mem_principalCongruenceSubgroupZMod_two i j hij
  · exact diagGL_mem_principalCongruenceSubgroupZMod_two ε

private lemma exists_even_shift_abs_lt {x y : ℤ} (hy : y ≠ 0) (hlt : y.natAbs < x.natAbs) :
    ∃ k : ℤ, (x + 2 * k * y).natAbs < x.natAbs := by
  have hy2 : 2 * y ≠ 0 := mul_ne_zero (by decide) hy
  let r := x % (2 * y)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg x hy2
  have hr_lt : r < |2 * y| := by
    change x % (2 * y) < |2 * y|; rw [← Int.emod_abs]; exact Int.emod_lt_of_pos x (abs_pos.mpr hy2)
  have habs2y : |2 * y| = 2 * |y| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
  have hx_eq : x - (x / (2 * y)) * (2 * y) = r := by linarith [Int.mul_ediv_add_emod x (2 * y)]
  by_cases hle : r ≤ |y|
  · refine ⟨-(x / (2 * y)), ?_⟩
    have hval : x + 2 * -(x / (2 * y)) * y = r := by linarith
    have hr_nat : r.natAbs ≤ y.natAbs := Int.ofNat_le.mp (by
      rw [Int.natAbs_of_nonneg hr_nonneg, Int.natCast_natAbs]; exact hle)
    rw [hval]; exact lt_of_le_of_lt hr_nat hlt
  · push Not at hle
    have hlt_abs : abs (r - 2 * |y|) < |y| := by
      rw [abs_lt]; constructor <;> linarith [habs2y ▸ hr_lt]
    have hnat : (r - 2 * |y|).natAbs < y.natAbs :=
      Int.ofNat_lt.mp (by simpa only [Int.natCast_natAbs] using hlt_abs)
    rcases le_or_gt 0 y with h | h
    · refine ⟨-(x / (2 * y)) - 1, ?_⟩
      have hval : x + 2 * (-(x / (2 * y)) - 1) * y = r - 2 * |y| := by
        have := abs_of_nonneg h; linarith
      rw [hval]; exact lt_trans hnat hlt
    · refine ⟨-(x / (2 * y)) + 1, ?_⟩
      have hval : x + 2 * (-(x / (2 * y)) + 1) * y = r - 2 * |y| := by
        have := abs_of_neg h; linarith
      rw [hval]; exact lt_trans hnat hlt

private lemma clear_col0_entry {m : ℕ} (i : Fin (m + 1)) (hi : i ≠ 0) :
    ∀ (s : ℕ) (g : GL (Fin (m + 1)) ℤ),
      g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 →
      ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0).natAbs +
          ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0).natAbs ≤ s →
      ∃ u ∈ gammaTwoGenSubgroup (m + 1),
        ((u * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0 ∧
        ∀ a : Fin (m + 1), a ≠ 0 → a ≠ i →
          ((u * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) a 0 =
            (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) a 0 := by
  intro s; induction s using Nat.strongRecOn with | _ s ih => ?_
  intro g hg hs
  let x := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0
  let y := (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0
  by_cases hy0 : y = 0
  · exact ⟨1, (gammaTwoGenSubgroup (m + 1)).one_mem, by simpa [y] using hy0, fun a _ _ ↦ by simp⟩
  · have hx_odd : ¬ (2 : ℤ) ∣ x := fun h2 ↦ by
      have h1 : (2 : ℤ) ∣ x - 1 := by
        simpa [x, Matrix.one_apply] using mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg 0 0
      have h1' : (2 : ℤ) ∣ (1 : ℤ) := by have := dvd_sub h2 h1; simp at this
      omega
    have hy_even : (2 : ℤ) ∣ y := by
      simpa [y, Matrix.one_apply, hi] using mem_principalCongruenceSubgroupZMod_iff_dvd.mp hg i 0
    have hne_abs : x.natAbs ≠ y.natAbs := fun heq ↦ hx_odd <|
      Int.ofNat_dvd_left.mpr (heq ▸ Int.ofNat_dvd_left.mp hy_even)
    have hx0 : x ≠ 0 := fun h ↦ hx_odd (h ▸ dvd_zero 2)
    rcases lt_or_gt_of_ne hne_abs with hlt | hgt
    · obtain ⟨k, hk⟩ := exists_even_shift_abs_lt hx0 hlt
      let e := evenTransvection i 0 hi ^ k
      have he_mem : e ∈ gammaTwoGenSubgroup (m + 1) :=
        evenTransvection_zpow_mem_gammaTwoGenSubgroup i 0 hi k
      have heg : e * g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
        (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem
          (gammaTwoGenSubgroup_le_principal (m + 1) he_mem) hg
      have he0 : ((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = x := by
        rw [evenTransvection_zpow_mul_apply]; simp [hi.symm, x]
      have hei : ((e * g : GL (Fin (m + 1)) ℤ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = y + 2 * k * x := by
        rw [evenTransvection_zpow_mul_apply]; simp [x, y]
      have hsum_lt :
          (((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0).natAbs +
          (((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0).natAbs <
          s := by rw [he0, hei]; omega
      obtain ⟨u', hu'_mem, hu'i, hu'oth⟩ := ih _ hsum_lt (e * g) heg le_rfl
      refine ⟨u' * e, (gammaTwoGenSubgroup (m + 1)).mul_mem hu'_mem he_mem,
        by simpa [mul_assoc] using hu'i, fun a ha0 hai ↦ ?_⟩
      rw [mul_assoc, hu'oth a ha0 hai, evenTransvection_zpow_mul_apply]; simp [hai]
    · obtain ⟨k, hk⟩ := exists_even_shift_abs_lt hy0 hgt
      let e := evenTransvection 0 i hi.symm ^ k
      have he_mem : e ∈ gammaTwoGenSubgroup (m + 1) :=
        evenTransvection_zpow_mem_gammaTwoGenSubgroup 0 i hi.symm k
      have heg : e * g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
        (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem
          (gammaTwoGenSubgroup_le_principal (m + 1) he_mem) hg
      have he0 : ((e * g : GL (Fin (m + 1)) ℤ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = x + 2 * k * y := by
        rw [evenTransvection_zpow_mul_apply]; simp [x, y]
      have hei : ((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = y := by
        rw [evenTransvection_zpow_mul_apply]; simp [hi, y]
      have hsum_lt :
          (((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0).natAbs +
          (((e * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0).natAbs <
          s := by rw [he0, hei]; omega
      obtain ⟨u', hu'_mem, hu'i, hu'oth⟩ := ih _ hsum_lt (e * g) heg le_rfl
      refine ⟨u' * e, (gammaTwoGenSubgroup (m + 1)).mul_mem hu'_mem he_mem,
        by simpa [mul_assoc] using hu'i, fun a ha0 hai ↦ ?_⟩
      rw [mul_assoc, hu'oth a ha0 hai, evenTransvection_zpow_mul_apply]; simp [ha0]

private lemma clear_col0_all {m : ℕ} (g : GL (Fin (m + 1)) ℤ)
    (hg : g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2) :
    ∃ u ∈ gammaTwoGenSubgroup (m + 1), ∀ i : Fin (m + 1), i ≠ 0 →
      ((u * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0 := by
  suffices h : ∀ (r : ℕ), r ≤ m + 1 → ∃ u ∈ gammaTwoGenSubgroup (m + 1),
      ∀ i : Fin (m + 1), i ≠ 0 → (i : ℕ) < r →
        ((u * g : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0 by
    obtain ⟨u, hu, hclear⟩ := h (m + 1) le_rfl; exact ⟨u, hu, fun i hi ↦ hclear i hi i.isLt⟩
  intro r; induction r with
  | zero => exact fun _ ↦ ⟨1, (gammaTwoGenSubgroup (m + 1)).one_mem,
      fun _ _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | succ r ih =>
    intro hr; obtain ⟨u, hu, hprev⟩ := ih (Nat.le_of_succ_le hr)
    by_cases hr0 : r = 0
    · subst hr0; exact ⟨u, hu, fun i hi hlt ↦ (hi (Fin.ext (Nat.lt_one_iff.mp hlt))).elim⟩
    · let i₀ : Fin (m + 1) := ⟨r, hr⟩
      have hi₀ : i₀ ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
      have hug : u * g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
        (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem
          (gammaTwoGenSubgroup_le_principal (m + 1) hu) hg
      obtain ⟨v, hv, hvi₀, hvoth⟩ := clear_col0_entry i₀ hi₀ _ (u * g) hug le_rfl
      refine ⟨v * u, (gammaTwoGenSubgroup (m + 1)).mul_mem hv hu, fun i hi hlt ↦ ?_⟩
      rw [mul_assoc]
      by_cases hii₀ : i = i₀
      · subst hii₀; exact hvi₀
      · rw [hvoth i hi hii₀]
        exact hprev i hi (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h ↦ hii₀ (Fin.ext h)))

private lemma col0_pivot_isUnit {m : ℕ} (g : GL (Fin (m + 1)) ℤ)
    (hcol : ∀ i : Fin (m + 1), i ≠ 0 → (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0) :
    IsUnit ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0) := by
  refine isUnit_of_dvd_unit ?_ g.det.isUnit
  rw [val_det_apply, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  change (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 ∣
    ((Equiv.Perm.sign σ : ℤ) * ∏ i, (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) (σ i) i)
  rw [Fin.prod_univ_succ]
  by_cases hσ : σ 0 = 0
  · rw [hσ, ← mul_assoc]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [hcol (σ 0) hσ, zero_mul, mul_zero]; exact dvd_zero _

private lemma clear_row0_all {m : ℕ} (g : GL (Fin (m + 1)) ℤ)
    (hg : g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2)
    (h00 : (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1)
    (hcol : ∀ i : Fin (m + 1), i ≠ 0 → (g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0) :
    ∃ v ∈ gammaTwoGenSubgroup (m + 1),
      ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1 ∧
      (∀ i : Fin (m + 1), i ≠ 0 →
        ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0) ∧
      (∀ j : Fin (m + 1), j ≠ 0 →
        ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 j = 0) := by
  suffices h : ∀ (r : ℕ), r ≤ m + 1 → ∃ v ∈ gammaTwoGenSubgroup (m + 1),
      ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1 ∧
      (∀ i : Fin (m + 1), i ≠ 0 →
        ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0) ∧
      (∀ j : Fin (m + 1), j ≠ 0 → (j : ℕ) < r →
        ((g * v : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 j = 0) by
    obtain ⟨v, hv, h0, hc, hr⟩ := h (m + 1) le_rfl; exact ⟨v, hv, h0, hc, fun j hj ↦ hr j hj j.isLt⟩
  intro r; induction r with
  | zero => exact fun _ ↦ ⟨1, (gammaTwoGenSubgroup (m + 1)).one_mem, by simpa using h00,
      fun i hi ↦ by simpa using hcol i hi, fun _ _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
  | succ r ih =>
    intro hr; obtain ⟨v, hv, hv00, hvcol, hvrow⟩ := ih (Nat.le_of_succ_le hr)
    by_cases hr0 : r = 0
    · subst hr0
      exact ⟨v, hv, hv00, hvcol, fun j hj hlt ↦ (hj (Fin.ext (Nat.lt_one_iff.mp hlt))).elim⟩
    · let j₀ : Fin (m + 1) := ⟨r, hr⟩
      have hj₀ : j₀ ≠ 0 := fun h ↦ hr0 (congrArg Fin.val h)
      have hgv : g * v ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
        (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem hg
          (gammaTwoGenSubgroup_le_principal (m + 1) hv)
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ ((g * v : GL (Fin (m + 1)) ℤ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 j₀ := by
        simpa [Matrix.one_apply, hj₀.symm] using
          mem_principalCongruenceSubgroupZMod_iff_dvd.mp hgv 0 j₀
      let e := evenTransvection 0 j₀ hj₀.symm ^ (-k)
      have he_mem : e ∈ gammaTwoGenSubgroup (m + 1) :=
        evenTransvection_zpow_mem_gammaTwoGenSubgroup 0 j₀ hj₀.symm (-k)
      refine ⟨v * e, (gammaTwoGenSubgroup (m + 1)).mul_mem hv he_mem, ?_, ?_, ?_⟩
      · rw [← mul_assoc, mul_evenTransvection_zpow_apply]; simp [hj₀.symm, hv00]
      · intro i hi; rw [← mul_assoc, mul_evenTransvection_zpow_apply]; simp [hj₀.symm, hvcol i hi]
      · intro j hj hlt
        rw [← mul_assoc, mul_evenTransvection_zpow_apply]
        by_cases hjj₀ : j = j₀
        · subst hjj₀; simp [hv00, hk]
        · simp only [hjj₀, ↓reduceIte]
          exact hvrow j hj (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h ↦ hjj₀ (Fin.ext h)))

private def lowerRightEmbed (m : ℕ) : GL (Fin m) ℤ →* GL (Fin (m + 1)) ℤ :=
  let e : Unit ⊕ Fin m ≃ Fin (m + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun i ↦ by refine Fin.cases rfl (fun _ ↦ rfl) i }
  (e.reindexGL ℤ).toMonoidHom.comp
    (TauCeti.fromBlocksGL.comp (MonoidHom.inr (GL Unit ℤ) (GL (Fin m) ℤ)))

private lemma coe_lowerRightEmbed_zero_zero {m : ℕ} (h : GL (Fin m) ℤ) :
    ((lowerRightEmbed m h : GL (Fin (m + 1)) ℤ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1 := by simp [lowerRightEmbed]

private lemma coe_lowerRightEmbed_zero_succ {m : ℕ} (h : GL (Fin m) ℤ) (j : Fin m) :
    ((lowerRightEmbed m h : GL (Fin (m + 1)) ℤ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 j.succ = 0 := by simp [lowerRightEmbed]

private lemma coe_lowerRightEmbed_succ_zero {m : ℕ} (h : GL (Fin m) ℤ) (i : Fin m) :
    ((lowerRightEmbed m h : GL (Fin (m + 1)) ℤ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i.succ 0 = 0 := by simp [lowerRightEmbed]

private lemma coe_lowerRightEmbed_succ_succ {m : ℕ} (h : GL (Fin m) ℤ) (i j : Fin m) :
    ((lowerRightEmbed m h : GL (Fin (m + 1)) ℤ) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i.succ j.succ = (h : Matrix (Fin m) (Fin m) ℤ) i j := by
  simp [lowerRightEmbed]

private lemma lowerRightEmbed_evenTransvection {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    lowerRightEmbed m (evenTransvection i j hij) =
      evenTransvection i.succ j.succ ((Fin.succ_injective m).ne hij) := by
  ext a b; refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
  · simp [coe_lowerRightEmbed_zero_zero, (Fin.succ_ne_zero i).symm]
  · simp [coe_lowerRightEmbed_zero_succ, (Fin.succ_ne_zero b').symm, (Fin.succ_ne_zero i).symm]
  · simp [coe_lowerRightEmbed_succ_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
  · simp [coe_lowerRightEmbed_succ_succ, Fin.succ_inj]

private lemma lowerRightEmbed_diagGL {m : ℕ} (ε : Fin m → ℤˣ) :
    lowerRightEmbed m (TauCeti.diagGL ε) = TauCeti.diagGL (Fin.cases 1 ε) := by
  ext a b; refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
  · simp [coe_lowerRightEmbed_zero_zero]
  · simp [coe_lowerRightEmbed_zero_succ, (Fin.succ_ne_zero b').symm]
  · simp [coe_lowerRightEmbed_succ_zero, Fin.succ_ne_zero]
  · simp [coe_lowerRightEmbed_succ_succ, Fin.succ_inj]

private lemma map_lowerRightEmbed_gammaTwoGenSubgroup (m : ℕ) :
    (gammaTwoGenSubgroup m).map (lowerRightEmbed m) ≤ gammaTwoGenSubgroup (m + 1) := by
  rw [Subgroup.map_le_iff_le_comap, gammaTwoGenSubgroup, Subgroup.closure_le]
  rintro g (⟨i, j, hij, rfl⟩ | ⟨ε, rfl⟩)
  · rw [SetLike.mem_coe, Subgroup.mem_comap, lowerRightEmbed_evenTransvection]
    exact Subgroup.subset_closure (Or.inl ⟨_, _, _, rfl⟩)
  · rw [SetLike.mem_coe, Subgroup.mem_comap, lowerRightEmbed_diagGL]
    exact diagGL_mem_gammaTwoGenSubgroup _

/-- **Generation of `Γ(2) ≤ GL (Fin n) ℤ`**: the level-`2` principal congruence subgroup
`principalCongruenceSubgroupZMod (Fin n) 2` is generated by the even elementary transvections
`I + 2 E_{ij}` (`i ≠ j`) and the sign-diagonal matrices `diag(ε₁, ..., εₙ)` (`εᵢ ∈ {±1}`). -/
theorem principalCongruenceSubgroupZMod_two_eq_closure (n : ℕ) :
    principalCongruenceSubgroupZMod (Fin n) 2 =
      Subgroup.closure
        ({g | ∃ (i j : Fin n) (hij : i ≠ j), g = evenTransvection i j hij} ∪
          {g | ∃ ε : Fin n → ℤˣ, g = TauCeti.diagGL ε}) := by
  change principalCongruenceSubgroupZMod (Fin n) 2 = gammaTwoGenSubgroup n
  refine le_antisymm ?_ (gammaTwoGenSubgroup_le_principal n)
  induction n with
  | zero => intro g _; rw [Subsingleton.elim g 1]; exact (gammaTwoGenSubgroup 0).one_mem
  | succ m ih =>
    intro g hg
    obtain ⟨u, hu, hucol⟩ := clear_col0_all g hg
    have hug : u * g ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
      (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem
        (gammaTwoGenSubgroup_le_principal (m + 1) hu) hg
    obtain ⟨u0, hu0⟩ := col0_pivot_isUnit (u * g) hucol
    let d : GL (Fin (m + 1)) ℤ := TauCeti.diagGL (Fin.cases u0⁻¹ (fun _ ↦ 1))
    have hd_mem : d ∈ gammaTwoGenSubgroup (m + 1) := diagGL_mem_gammaTwoGenSubgroup _
    have hdug : d * (u * g) ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
      (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem
        (gammaTwoGenSubgroup_le_principal (m + 1) hd_mem) hug
    have hd00 : ((d * (u * g) : GL (Fin (m + 1)) ℤ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1 := by
      rw [Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul]; simp only [Fin.cases_zero]
      change ((u0⁻¹ : ℤˣ) : ℤ) * ((u * g : GL (Fin (m + 1)) ℤ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) 0 0 = 1
      rw [hu0.symm]; exact u0.inv_val
    have hdcol : ∀ i : Fin (m + 1), i ≠ 0 →
        ((d * (u * g) : GL (Fin (m + 1)) ℤ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) i 0 = 0 :=
      fun i hi ↦ by
        rw [Units.val_mul, TauCeti.diagGL_coe, Matrix.diagonal_mul, hucol i hi, mul_zero]
    obtain ⟨v, hv, hv00, hvcol, hvrow⟩ := clear_row0_all (d * (u * g)) hdug hd00 hdcol
    let M : GL (Fin (m + 1)) ℤ := d * (u * g) * v
    have hM_mem : M ∈ principalCongruenceSubgroupZMod (Fin (m + 1)) 2 :=
      (principalCongruenceSubgroupZMod (Fin (m + 1)) 2).mul_mem hdug
        (gammaTwoGenSubgroup_le_principal (m + 1) hv)
    let B : Matrix (Fin m) (Fin m) ℤ :=
      (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).submatrix Fin.succ Fin.succ
    have hdetB : IsUnit B.det := by
      have hdetM : (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ).det = B.det := by
        rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))
          (fun j _ hj ↦ by simp [M, hvrow j hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [M, Fin.succAbove_zero, hv00, B]
      exact hdetM ▸ M.det.isUnit
    let Bgl : GL (Fin m) ℤ := mk'' B hdetB
    have hBgl_cong : Bgl ∈ principalCongruenceSubgroupZMod (Fin m) 2 :=
      mem_principalCongruenceSubgroupZMod_iff_dvd.mpr fun i j ↦ by
        simpa [Bgl, B, Matrix.one_apply, Fin.succ_inj] using
          mem_principalCongruenceSubgroupZMod_iff_dvd.mp hM_mem i.succ j.succ
    have hM_eq : M = lowerRightEmbed m Bgl := by
      ext a b; refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · rw [hv00, coe_lowerRightEmbed_zero_zero]
      · rw [hvrow b'.succ (Fin.succ_ne_zero b'), coe_lowerRightEmbed_zero_succ]
      · rw [hvcol a'.succ (Fin.succ_ne_zero a'), coe_lowerRightEmbed_succ_zero]
      · rw [coe_lowerRightEmbed_succ_succ]; rfl
    have hM_gen : M ∈ gammaTwoGenSubgroup (m + 1) :=
      hM_eq ▸ map_lowerRightEmbed_gammaTwoGenSubgroup m ⟨Bgl, ih hBgl_cong, rfl⟩
    have hg_eq : g = u⁻¹ * (d⁻¹ * (M * v⁻¹)) := by simp [M, mul_assoc]
    rw [hg_eq]
    exact (gammaTwoGenSubgroup (m + 1)).mul_mem ((gammaTwoGenSubgroup (m + 1)).inv_mem hu)
      ((gammaTwoGenSubgroup (m + 1)).mul_mem ((gammaTwoGenSubgroup (m + 1)).inv_mem hd_mem)
        ((gammaTwoGenSubgroup (m + 1)).mul_mem hM_gen ((gammaTwoGenSubgroup (m + 1)).inv_mem hv)))

/-! ### Permutation matrices and the permutation-modulo-2 congruence subgroup `CA(n)` -/

/-- The subgroup of permutation matrices in `GL ι R`. -/
noncomputable def permMatrixSubgroup (ι R : Type*) [Fintype ι] [DecidableEq ι] [Semiring R] :
    Subgroup (GL ι R) :=
  (TauCeti.permutationGL (k := R)).range

section PermMatrixSemiring
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

@[simp, grind =]
theorem permutationGL_apply (σ : Equiv.Perm ι) (i j : ι) :
    (TauCeti.permutationGL (k := R) σ : Matrix ι ι R) i j = if i = σ j then 1 else 0 := by
  rw [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have h : (σ.symm i = j) ↔ (i = σ j) := by rw [Equiv.symm_apply_eq, eq_comm]
  simp only [Equiv.Perm.inv_def, Option.mem_def, Option.some.injEq, h]

/-- Over a nontrivial semiring, `TauCeti.permutationGL` is injective. -/
theorem permutationGL_injective [Nontrivial R] :
    Function.Injective (TauCeti.permutationGL (ι := ι) (k := R)) := by
  intro σ τ h; ext j
  have h1 := congrArg (fun g : GL ι R ↦ (g : Matrix ι ι R) (σ j) j) h
  simp only [permutationGL_apply, ↓reduceIte] at h1
  by_contra hne; rw [ite_eq_right hne] at h1; exact one_ne_zero h1

theorem permMatrixSubgroup_def :
    permMatrixSubgroup ι R = (TauCeti.permutationGL (k := R)).range := by rfl

theorem mem_permMatrixSubgroup_iff {g : GL ι R} :
    g ∈ permMatrixSubgroup ι R ↔
      ∃ σ : Equiv.Perm ι, TauCeti.permutationGL (k := R) σ = g :=
  MonoidHom.mem_range

end PermMatrixSemiring

/-- The transpose operation on `GL ι R` (`g ↦ gᵀ`), defined via `transposeMulEquiv`. -/
def transposeGL {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (g : GL ι R) : GL ι R :=
  (transposeMulEquiv ι g).unop

theorem transposeGL_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (g : GL ι R) :
    transposeGL g = (transposeMulEquiv ι g).unop := by rfl

@[simp, grind =]
theorem coe_transposeGL {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (g : GL ι R) :
    (transposeGL g : Matrix ι ι R) = (g : Matrix ι ι R)ᵀ := by rfl

@[simp]
theorem transposeGL_transposeGL {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (g : GL ι R) : transposeGL (transposeGL g) = g :=
  Units.ext (Matrix.transpose_transpose (g : Matrix ι ι R))

@[simp]
theorem map_transposeGL {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (f : R →+* S) (g : GL ι R) : map f (transposeGL g) = transposeGL (map f g) := by ext i j; rfl

@[simp]
theorem transposeGL_permutationGL {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (σ : Equiv.Perm ι) :
    transposeGL (TauCeti.permutationGL (k := R) σ) = TauCeti.permutationGL (k := R) σ⁻¹ := by
  ext i j
  rw [coe_transposeGL, Matrix.transpose_apply, permutationGL_apply, permutationGL_apply]
  have h : (j = σ i) ↔ (i = σ⁻¹ j) := by rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]
  simp [h]

/-- The permutation-modulo-`2` congruence subgroup `CA(n) ≤ GL (Fin n) ℤ`, defined as the preimage
under `modTwoHom n` of `permMatrixSubgroup (Fin n) (ZMod 2)`. -/
noncomputable def permCongruenceSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  (permMatrixSubgroup (Fin n) (ZMod 2)).comap (modTwoHom n)

theorem permCongruenceSubgroup_def (n : ℕ) :
    permCongruenceSubgroup n = (permMatrixSubgroup (Fin n) (ZMod 2)).comap (modTwoHom n) := by rfl

@[simp, grind =]
theorem mem_permCongruenceSubgroup_iff {n : ℕ} {g : GL (Fin n) ℤ} :
    g ∈ permCongruenceSubgroup n ↔ modTwoHom n g ∈ permMatrixSubgroup (Fin n) (ZMod 2) := Iff.rfl

/-- `Γ(2) ≤ CA(n)`: the level-`2` principal congruence subgroup is contained in
`permCongruenceSubgroup n`. -/
theorem principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup (n : ℕ) :
    principalCongruenceSubgroupZMod (Fin n) 2 ≤ permCongruenceSubgroup n := fun g hg ↦ by
  rw [mem_permCongruenceSubgroup_iff]
  have h1 : modTwoHom n g = 1 := by rwa [← MonoidHom.mem_ker, ker_modTwoHom]
  rw [h1]; exact (permMatrixSubgroup (Fin n) (ZMod 2)).one_mem

/-- `permCongruenceSubgroup n` is a congruence subgroup of `GL (Fin n) ℤ`. -/
theorem isCongruenceSubgroup_permCongruenceSubgroup (n : ℕ) :
    IsCongruenceSubgroup (permCongruenceSubgroup n) :=
  isCongruenceSubgroup_iff.mpr
    ⟨2, two_ne_zero, principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup n⟩

/-- Every integral permutation matrix belongs to `permCongruenceSubgroup n`. -/
theorem permutationGL_mem_permCongruenceSubgroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    TauCeti.permutationGL (k := ℤ) σ ∈ permCongruenceSubgroup n := by
  rw [mem_permCongruenceSubgroup_iff, modTwoHom_def, TauCeti.map_permutationGL]
  exact mem_permMatrixSubgroup_iff.mpr ⟨σ, rfl⟩

/-- Explicit characterization of `CA(n)`: `g ∈ permCongruenceSubgroup n` iff there exist a
permutation `σ` and an integral matrix `Q` with `g = P_σ + 2 Q`. -/
theorem mem_permCongruenceSubgroup_iff_exists_perm {n : ℕ} {g : GL (Fin n) ℤ} :
    g ∈ permCongruenceSubgroup n ↔
      ∃ (σ : Equiv.Perm (Fin n)) (Q : Matrix (Fin n) (Fin n) ℤ),
        (g : Matrix (Fin n) (Fin n) ℤ) =
          (TauCeti.permutationGL (k := ℤ) σ : Matrix (Fin n) (Fin n) ℤ) + (2 : ℤ) • Q := by
  rw [mem_permCongruenceSubgroup_iff, mem_permMatrixSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    have hdvd : ∀ i j, (2 : ℤ) ∣ ((g : Matrix (Fin n) (Fin n) ℤ) i j -
        (TauCeti.permutationGL (k := ℤ) σ : Matrix (Fin n) (Fin n) ℤ) i j) := fun i j ↦ by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
      rw [Int.cast_sub, sub_eq_zero]
      simpa [modTwoHom_apply, permutationGL_apply] using (congrArg
        (fun x : GL (Fin n) (ZMod 2) ↦ (x : Matrix (Fin n) (Fin n) (ZMod 2)) i j) hσ).symm
    refine ⟨σ, fun i j ↦ ((g : Matrix (Fin n) (Fin n) ℤ) i j -
      (TauCeti.permutationGL (k := ℤ) σ : Matrix (Fin n) (Fin n) ℤ) i j) / 2,
      Matrix.ext fun i j ↦ ?_⟩
    have hmul := Int.mul_ediv_cancel' (hdvd i j)
    change (g : Matrix (Fin n) (Fin n) ℤ) i j =
      (TauCeti.permutationGL (k := ℤ) σ : Matrix (Fin n) (Fin n) ℤ) i j +
      (2 : ℤ) * (((g : Matrix (Fin n) (Fin n) ℤ) i j -
        (TauCeti.permutationGL (k := ℤ) σ : Matrix (Fin n) (Fin n) ℤ) i j) / 2)
    linarith
  · rintro ⟨σ, Q, hQ⟩
    refine ⟨σ, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
    rw [modTwoHom_apply, hQ]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, add_zero]; simp [permutationGL_apply]

/-- `permCongruenceSubgroup n` is closed under transposition: `gᵀ ∈ CA(n) ↔ g ∈ CA(n)`. -/
theorem transposeGL_mem_permCongruenceSubgroup_iff {n : ℕ} {g : GL (Fin n) ℤ} :
    transposeGL g ∈ permCongruenceSubgroup n ↔ g ∈ permCongruenceSubgroup n := by
  constructor <;> intro hg <;>
    obtain ⟨σ, hσ⟩ := mem_permMatrixSubgroup_iff.mp (mem_permCongruenceSubgroup_iff.mp hg) <;>
    refine mem_permCongruenceSubgroup_iff.mpr (mem_permMatrixSubgroup_iff.mpr ⟨σ⁻¹, ?_⟩)
  · rw [← transposeGL_permutationGL, hσ, modTwoHom_def, ← map_transposeGL, transposeGL_transposeGL]
  · rw [← transposeGL_permutationGL, hσ, modTwoHom_def, ← map_transposeGL]

/-- **Generation of `CA(n)`**: `permCongruenceSubgroup n` is generated by even elementary
transvections `I + 2 E_{ij}` (`i ≠ j`), sign-diagonal matrices, and integral permutation
matrices. -/
theorem permCongruenceSubgroup_eq_closure (n : ℕ) :
    permCongruenceSubgroup n =
      Subgroup.closure
        (({g | ∃ (i j : Fin n) (hij : i ≠ j), g = evenTransvection i j hij} ∪
          {g | ∃ ε : Fin n → ℤˣ, g = TauCeti.diagGL ε}) ∪
          {g | ∃ σ : Equiv.Perm (Fin n), g = TauCeti.permutationGL (k := ℤ) σ}) := by
  let S : Set (GL (Fin n) ℤ) :=
    ({g | ∃ (i j : Fin n) (hij : i ≠ j), g = evenTransvection i j hij} ∪
      {g | ∃ ε : Fin n → ℤˣ, g = TauCeti.diagGL ε}) ∪
      {g | ∃ σ : Equiv.Perm (Fin n), g = TauCeti.permutationGL (k := ℤ) σ}
  change permCongruenceSubgroup n = Subgroup.closure S
  refine le_antisymm ?_ ?_
  · intro g hg
    obtain ⟨σ, hσ⟩ := mem_permMatrixSubgroup_iff.mp (mem_permCongruenceSubgroup_iff.mp hg)
    have hker :
        (TauCeti.permutationGL (k := ℤ) σ)⁻¹ * g ∈ principalCongruenceSubgroupZMod (Fin n) 2 := by
      rw [← ker_modTwoHom, MonoidHom.mem_ker, map_mul, map_inv, modTwoHom_def,
        TauCeti.map_permutationGL, ← modTwoHom_def, ← hσ, inv_mul_cancel]
    rw [principalCongruenceSubgroupZMod_two_eq_closure] at hker
    have hker' : (TauCeti.permutationGL (k := ℤ) σ)⁻¹ * g ∈ Subgroup.closure S :=
      Subgroup.closure_mono (Set.subset_union_left (t := {g | ∃ σ : Equiv.Perm (Fin n),
        g = TauCeti.permutationGL (k := ℤ) σ})) hker
    simpa [mul_inv_cancel_left] using
      (Subgroup.closure S).mul_mem (Subgroup.subset_closure (Or.inr ⟨σ, rfl⟩)) hker'
  · rw [Subgroup.closure_le]
    rintro g ((⟨i, j, hij, rfl⟩ | ⟨ε, rfl⟩) | ⟨σ, rfl⟩)
    · exact principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup n
        (evenTransvection_mem_principalCongruenceSubgroupZMod_two i j hij)
    · exact principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup n
        (diagGL_mem_principalCongruenceSubgroupZMod_two ε)
    · exact permutationGL_mem_permCongruenceSubgroup σ

/-- The restriction of `modTwoHom n` to `permCongruenceSubgroup n` maps surjectively onto
`permMatrixSubgroup (Fin n) (ZMod 2)`. -/
theorem surjective_modTwoHom_permCongruenceSubgroup (n : ℕ) :
    Function.Surjective (fun g : permCongruenceSubgroup n ↦
      (⟨modTwoHom n g.1, mem_permCongruenceSubgroup_iff.mp g.2⟩ :
        permMatrixSubgroup (Fin n) (ZMod 2))) := by
  rintro ⟨p, hp⟩; obtain ⟨σ, rfl⟩ := mem_permMatrixSubgroup_iff.mp hp
  refine ⟨⟨TauCeti.permutationGL (k := ℤ) σ, permutationGL_mem_permCongruenceSubgroup σ⟩, ?_⟩
  ext i j; simp [modTwoHom_def]

/-- The canonical isomorphism `CA(n) ⧸ Γ(2) ≃* Equiv.Perm (Fin n)`. -/
noncomputable def permCongruenceSubgroupQuotientEquiv (n : ℕ) :
    (permCongruenceSubgroup n ⧸
      (principalCongruenceSubgroupZMod (Fin n) 2).subgroupOf (permCongruenceSubgroup n)) ≃*
      Equiv.Perm (Fin n) := by
  let ePerm : Equiv.Perm (Fin n) ≃* permMatrixSubgroup (Fin n) (ZMod 2) :=
    MulEquiv.ofBijective ((TauCeti.permutationGL (ι := Fin n) (k := ZMod 2)).rangeRestrict)
      ⟨fun σ τ h ↦ permutationGL_injective (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  let φ : permCongruenceSubgroup n →* permMatrixSubgroup (Fin n) (ZMod 2) :=
    { toFun := fun g ↦ ⟨modTwoHom n g.1, mem_permCongruenceSubgroup_iff.mp g.2⟩
      map_one' := Subtype.ext (map_one (modTwoHom n))
      map_mul' := fun g h ↦ Subtype.ext (map_mul (modTwoHom n) g.1 h.1) }
  have hker : φ.ker =
      (principalCongruenceSubgroupZMod (Fin n) 2).subgroupOf (permCongruenceSubgroup n) := by
    ext g; simp [φ, Subgroup.mem_subgroupOf, ← ker_modTwoHom, MonoidHom.mem_ker, Subtype.ext_iff]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivOfSurjective φ
      (surjective_modTwoHom_permCongruenceSubgroup n)).trans ePerm.symm)

/-- `permCongruenceSubgroupQuotientEquiv n` sends the coset of `P_σ` to `σ`. -/
@[simp]
theorem permCongruenceSubgroupQuotientEquiv_mk_permutationGL (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permCongruenceSubgroupQuotientEquiv n
      (QuotientGroup.mk
        ⟨TauCeti.permutationGL (k := ℤ) σ, permutationGL_mem_permCongruenceSubgroup σ⟩) = σ := by
  apply (permutationGL_injective (ι := Fin n) (R := ZMod 2))
  let ePerm : Equiv.Perm (Fin n) ≃* permMatrixSubgroup (Fin n) (ZMod 2) :=
    MulEquiv.ofBijective ((TauCeti.permutationGL (ι := Fin n) (k := ZMod 2)).rangeRestrict)
      ⟨fun σ τ h ↦ permutationGL_injective (congrArg Subtype.val h),
        MonoidHom.rangeRestrict_surjective _⟩
  change (ePerm (permCongruenceSubgroupQuotientEquiv n
    (QuotientGroup.mk
      ⟨TauCeti.permutationGL (k := ℤ) σ, permutationGL_mem_permCongruenceSubgroup σ⟩)) :
    GL (Fin n) (ZMod 2)) = TauCeti.permutationGL (k := ZMod 2) σ
  have hval : (ePerm (permCongruenceSubgroupQuotientEquiv n
      (QuotientGroup.mk
        ⟨TauCeti.permutationGL (k := ℤ) σ, permutationGL_mem_permCongruenceSubgroup σ⟩)) :
      GL (Fin n) (ZMod 2)) = modTwoHom n (TauCeti.permutationGL (k := ℤ) σ) := by
    simp only [permCongruenceSubgroupQuotientEquiv, MulEquiv.trans_apply,
      QuotientGroup.quotientMulEquivOfEq_mk]
    have hq : ∀ (φ : permCongruenceSubgroup n →* permMatrixSubgroup (Fin n) (ZMod 2))
        (hφ : Function.Surjective φ) (x : permCongruenceSubgroup n),
        QuotientGroup.quotientKerEquivOfSurjective φ hφ (QuotientGroup.mk x) = φ x :=
      fun _ _ _ ↦ rfl
    rw [hq, MulEquiv.apply_symm_apply]; rfl
  rw [hval, modTwoHom_def, TauCeti.map_permutationGL]

/-! ### Block-upper-triangular mod-2 lifting theorem -/

private def liftZModTwoMatrix {α β : Type*} (M : Matrix α β (ZMod 2)) : Matrix α β ℤ :=
  M.map fun x ↦ (x.val : ℤ)

/-- **Block-upper-triangular modulo-`2` lifting theorem**: given `A ∈ GL (Fin k) ℤ`, a block
`Btilde : Matrix (Fin k) (Fin m) (ZMod 2)`, and `Dtilde ∈ GL (Fin m) (ZMod 2)`, there exists a
block-upper-triangular lift `Y ∈ GL (Fin k ⊕ Fin m) ℤ` whose upper-left block is `A`, whose
lower-left block is `0`, and whose entrywise reduction modulo `2` is
`Matrix.fromBlocks (modTwoHom k A) Btilde 0 Dtilde`. -/
theorem exists_gl_lift_of_blockUpperTriangular {k m : ℕ}
    (A : GL (Fin k) ℤ) (Btilde : Matrix (Fin k) (Fin m) (ZMod 2))
    (Dtilde : GL (Fin m) (ZMod 2)) :
    ∃ Y : GL (Fin k ⊕ Fin m) ℤ,
      (Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ).toBlocks₁₁ = (A : Matrix (Fin k) (Fin k) ℤ) ∧
      (Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ).toBlocks₂₁ = 0 ∧
      (map (Int.castRingHom (ZMod 2)) Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) =
        Matrix.fromBlocks (modTwoHom k A : Matrix (Fin k) (Fin k) (ZMod 2)) Btilde 0
          (Dtilde : Matrix (Fin m) (Fin m) (ZMod 2)) := by
  obtain ⟨D, hD⟩ := surjective_modTwoHom m Dtilde
  let B : Matrix (Fin k) (Fin m) ℤ := liftZModTwoMatrix Btilde
  let Y : GL (Fin k ⊕ Fin m) ℤ :=
    Matrix.upperBlockGL (B * ((D⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ)) *
      TauCeti.fromBlocksGL (A, D)
  have hYval : (Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) =
      Matrix.fromBlocks (A : Matrix (Fin k) (Fin k) ℤ) B 0 (D : Matrix (Fin m) (Fin m) ℤ) := by
    have hDinv : ((D⁻¹ : GL (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ) *
        (D : Matrix (Fin m) (Fin m) ℤ) = 1 := D.inv_mul
    simp only [Y, Units.val_mul, Matrix.coe_upperBlockGL, TauCeti.coe_fromBlocksGL,
      Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, Matrix.mul_assoc, hDinv, Matrix.mul_one]
  refine ⟨Y, by rw [hYval, Matrix.toBlocks_fromBlocks₁₁],
    by rw [hYval, Matrix.toBlocks_fromBlocks₂₁], ?_⟩
  ext (i | i) (j | j)
  · simp [congrFun (congrFun hYval (Sum.inl i)) (Sum.inl j), modTwoHom_apply]
  · simp [congrFun (congrFun hYval (Sum.inl i)) (Sum.inr j), B, liftZModTwoMatrix]
  · simp [congrFun (congrFun hYval (Sum.inr i)) (Sum.inl j)]
  · simpa [congrFun (congrFun hYval (Sum.inr i)) (Sum.inr j), modTwoHom_apply] using
      congrArg (fun g : GL (Fin m) (ZMod 2) ↦ (g : Matrix (Fin m) (Fin m) (ZMod 2)) i j) hD

/-- **Vector-transport lifting in `Γ(2)`**: given two integral bases of `ℤ^(k + m)` represented by
`W, V ∈ GL (Fin (k + m)) ℤ` whose first `k` columns agree modulo `2`, there exists
`g ∈ principalCongruenceSubgroupZMod (Fin (k + m)) 2` carrying the first `k` columns of `W` to
the first `k` columns of `V`. -/
theorem exists_mem_principalCongruenceSubgroupZMod_two_mulVec_eq {k m : ℕ}
    (W V : GL (Fin (k + m)) ℤ)
    (hmod : ∀ (j : Fin k) (i : Fin (k + m)),
      ((W : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) i (Fin.castAdd m j) : ZMod 2) =
      ((V : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) i (Fin.castAdd m j) : ZMod 2)) :
    ∃ g ∈ principalCongruenceSubgroupZMod (Fin (k + m)) 2,
      ∀ j : Fin k,
        (g : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *ᵥ
          (W : Matrix (Fin (k + m)) (Fin (k + m)) ℤ).col (Fin.castAdd m j) =
        (V : Matrix (Fin (k + m)) (Fin (k + m)) ℤ).col (Fin.castAdd m j) := by
  let e : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  let X : GL (Fin (k + m)) ℤ := W⁻¹ * V
  let Xbar : GL (Fin k ⊕ Fin m) (ZMod 2) := (e.symm.reindexGL (ZMod 2)) (modTwoHom (k + m) X)
  have hXbar_col : ∀ (j : Fin k) (a : Fin k ⊕ Fin m),
      (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) a (Sum.inl j) =
        (1 : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) a (Sum.inl j) := by
    intro j a
    have hWV : (modTwoHom (k + m) W : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) *ᵥ
        Pi.single (Fin.castAdd m j) 1 =
        (modTwoHom (k + m) V : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) *ᵥ
        Pi.single (Fin.castAdd m j) 1 := by
      ext i; simp [Matrix.mulVec_single, modTwoHom_apply, hmod j i]
    have hX1 : (modTwoHom (k + m) X : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) *ᵥ
        Pi.single (Fin.castAdd m j) 1 = Pi.single (Fin.castAdd m j) 1 := by
      have : (modTwoHom (k + m) X : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) =
          ((modTwoHom (k + m) W)⁻¹ : GL (Fin (k + m)) (ZMod 2)) *
          (modTwoHom (k + m) V : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2)) := by
        simp [X, map_mul, map_inv]
      rw [this, ← Matrix.mulVec_mulVec, ← hWV, Matrix.mulVec_mulVec,
        (modTwoHom (k + m) W).inv_mul, Matrix.one_mulVec]
    have hent0 := congrFun hX1 (e a)
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.single_apply,
      Matrix.col_apply] at hent0
    have hej : e (Sum.inl j) = Fin.castAdd m j := rfl
    have hXbar_eq : (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) a (Sum.inl j) =
        (modTwoHom (k + m) X : Matrix (Fin (k + m)) (Fin (k + m)) (ZMod 2))
          (e a) (Fin.castAdd m j) := by simp [Xbar, ← hej]
    rw [hXbar_eq, hent0, Matrix.one_apply]
    by_cases h : a = Sum.inl j
    · subst h; simp [hej]
    · have hne : e a ≠ Fin.castAdd m j := fun h' ↦ h (e.injective (h'.trans hej.symm))
      simp [h, hne]
  have h11 : (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₁₁ = 1 :=
    Matrix.ext fun i j ↦ by
      simpa [Matrix.toBlocks₁₁, Matrix.one_apply] using hXbar_col j (Sum.inl i)
  have h21 : (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₁ = 0 :=
    Matrix.ext fun i j ↦ by
      simpa [Matrix.toBlocks₂₁, Matrix.one_apply] using hXbar_col j (Sum.inr i)
  have hXbar_blocks : (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) =
      Matrix.fromBlocks 1 (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₁₂
        0 (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₂ := by
    rw [← h11, ← h21, Matrix.fromBlocks_toBlocks]
  have hdetD : IsUnit
      ((Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₂).det := by
    have hdetX : (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).det =
        ((Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₂).det := by
      conv_lhs => rw [hXbar_blocks]
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
    exact hdetX ▸ Xbar.det.isUnit
  let Dtilde : GL (Fin m) (ZMod 2) :=
    mk'' (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₂ hdetD
  obtain ⟨Y, hY11, hY21, hYmod⟩ :=
    exists_gl_lift_of_blockUpperTriangular (1 : GL (Fin k) ℤ)
      (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₁₂ Dtilde
  let Y' : GL (Fin (k + m)) ℤ := e.reindexGL ℤ Y
  let g : GL (Fin (k + m)) ℤ := V * Y'⁻¹ * W⁻¹
  have hY'mod : modTwoHom (k + m) Y' = modTwoHom (k + m) X := by
    refine (e.symm.reindexGL (ZMod 2)).injective (Units.ext ?_)
    have lhs_eq :
        ((e.symm.reindexGL (ZMod 2) (modTwoHom (k + m) Y')) :
          Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) =
        (map (Int.castRingHom (ZMod 2)) Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)) := by
      ext a b; simp [Y', modTwoHom_apply]
    have h1 : (modTwoHom k 1 : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by simp [map_one]
    have hD : (Dtilde : Matrix (Fin m) (Fin m) (ZMod 2)) =
        (Xbar : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) (ZMod 2)).toBlocks₂₂ := rfl
    rw [lhs_eq, hYmod, h1, hD, ← hXbar_blocks]
  have hg_mem : g ∈ principalCongruenceSubgroupZMod (Fin (k + m)) 2 := by
    rw [← ker_modTwoHom, MonoidHom.mem_ker]; simp only [g, map_mul, map_inv, hY'mod, X]; group
  refine ⟨g, hg_mem, fun j ↦ ?_⟩
  have hY'col : (Y' : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *ᵥ
      Pi.single (Fin.castAdd m j) 1 = Pi.single (Fin.castAdd m j) 1 := by
    ext i
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.single_apply]
    have hi : i = e (e.symm i) := (e.apply_symm_apply i).symm
    have hY'ent : (Y' : Matrix (Fin (k + m)) (Fin (k + m)) ℤ).col (Fin.castAdd m j) i =
        (Y : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℤ) (e.symm i) (e.symm (Fin.castAdd m j)) := by
      simp [Y']
    have hej : e.symm (Fin.castAdd m j) = Sum.inl j := e.injective (by simp [e])
    rw [hY'ent, hej]
    cases ha : e.symm i with
    | inl i' =>
      have hii' : i = Fin.castAdd m i' := by rw [hi, ha]; rfl
      have h1 := congrFun (congrFun hY11 i') j
      simp only [Matrix.toBlocks₁₁, Matrix.of_apply, coe_one, Matrix.one_apply] at h1
      rw [h1, hii']
      by_cases h : i' = j
      · subst h; simp
      · simp [h, Fin.castAdd_inj]
    | inr i' =>
      have hii' : i = Fin.natAdd k i' := by rw [hi, ha]; rfl
      have h0 := congrFun (congrFun hY21 i') j
      simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at h0
      rw [h0, hii']
      have hne : Fin.natAdd k i' ≠ Fin.castAdd m j := fun heq ↦ by
        have := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at this; omega
      simp [hne]
  have hY'inv_col : ((Y'⁻¹ : GL (Fin (k + m)) ℤ) : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *ᵥ
      Pi.single (Fin.castAdd m j) 1 = Pi.single (Fin.castAdd m j) 1 := by
    have h := congrArg (((Y'⁻¹ : GL (Fin (k + m)) ℤ) :
      Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *ᵥ ·) hY'col
    rw [Matrix.mulVec_mulVec, Y'.inv_mul, Matrix.one_mulVec] at h; exact h.symm
  have hcol_eq (M : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) :
      M.col (Fin.castAdd m j) = M *ᵥ Pi.single (Fin.castAdd m j) 1 := by
    ext i; simp [Matrix.mulVec_single]
  rw [hcol_eq, hcol_eq, Matrix.mulVec_mulVec]
  have hgW : (g : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *
      (W : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) =
      (V : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) *
      ((Y'⁻¹ : GL (Fin (k + m)) ℤ) : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) := by
    change ((g * W : GL (Fin (k + m)) ℤ) : Matrix (Fin (k + m)) (Fin (k + m)) ℤ) = _
    simp [g, mul_assoc]
  rw [hgW, ← Matrix.mulVec_mulVec, hY'inv_col]

/-! ### Strict inclusions `Γ(2) < CA(2) < GL (Fin 2) ℤ` -/

/-- The even transvection `I + 2 E_{01}` lies in `Γ(2) ≤ CA(2)` and is nontrivial. -/
theorem evenTransvection_zero_one_mem_permCongruenceSubgroup :
    evenTransvection (0 : Fin 2) 1 (by decide) ∈ permCongruenceSubgroup 2 ∧
      evenTransvection (0 : Fin 2) 1 (by decide) ≠ 1 := by
  refine ⟨principalCongruenceSubgroupZMod_two_le_permCongruenceSubgroup 2
    (evenTransvection_mem_principalCongruenceSubgroupZMod_two 0 1 (by decide)), fun h1 ↦ ?_⟩
  have h01 := congrArg (fun g : GL (Fin 2) ℤ ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h1
  simp at h01

/-- The transposition matrix swapping coordinates `0` and `1` lies in `CA(2)` but not in
`Γ(2)`, showing that `Γ(2) < CA(2)` for `n = 2`. -/
theorem swap_permutationGL_mem_permCongruenceSubgroup_not_principal :
    TauCeti.permutationGL (k := ℤ) (Equiv.swap (0 : Fin 2) 1) ∈ permCongruenceSubgroup 2 ∧
      TauCeti.permutationGL (k := ℤ) (Equiv.swap (0 : Fin 2) 1) ∉
        principalCongruenceSubgroupZMod (Fin 2) 2 := by
  refine ⟨permutationGL_mem_permCongruenceSubgroup _, fun hmem ↦ ?_⟩
  have h00 := mem_principalCongruenceSubgroupZMod_iff_dvd.mp hmem 0 0
  simp [permutationGL_apply] at h00

/-- The subgroup `permCongruenceSubgroup 2` is proper in `GL (Fin 2) ℤ`: the unit transvection
`I + E_{01}` does not lie in `CA(2)`. -/
theorem exists_not_mem_permCongruenceSubgroup_fin_two :
    ∃ g : GL (Fin 2) ℤ, g ∉ permCongruenceSubgroup 2 := by
  refine ⟨TauCeti.transvectionUnit (by decide : (0 : Fin 2) ≠ 1) (1 : ℤ), fun hmem ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := mem_permMatrixSubgroup_iff.mp (mem_permCongruenceSubgroup_iff.mp hmem)
  have h00 := congrArg (fun x : GL (Fin 2) (ZMod 2) ↦
    (x : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 0) hσ
  have h01 := congrArg (fun x : GL (Fin 2) (ZMod 2) ↦
    (x : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1) hσ
  simp only [modTwoHom_apply, permutationGL_apply, TauCeti.coe_transvectionUnit,
    Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    Fin.isValue, zero_ne_one, and_self, ↓reduceIte, zero_add, Int.cast_one] at h00 h01
  have hσ0 : σ 0 = 0 := by by_contra hne; simp [Ne.symm hne] at h00
  have hσ1 : σ 1 = 0 := by by_contra hne; simp [Ne.symm hne] at h01
  exact zero_ne_one (σ.injective (hσ0.trans hσ1.symm))

end Matrix.GeneralLinearGroup
