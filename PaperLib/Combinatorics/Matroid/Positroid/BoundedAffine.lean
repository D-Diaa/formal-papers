module

public import PaperLib.Combinatorics.Matroid.Rank
public import PaperLib.GroupTheory.Perm.Bruhat

import Mathlib.Data.Int.Interval

/-!
# Bounded Affine Permutations, Juggling Sequences, and Schubert Matroids

This module develops bounded affine permutations `PaperLib.BoundedAffinePerm n` of quasiperiod `n`,
their exceedance rank, juggling sequences and Grassmann necklaces, Schubert matroids
`PaperLib.Matroid.schubertMatroid` defined by Gale dominance, and the Oh–Postnikov positroid basis
family `PaperLib.BoundedAffinePerm.positroidBases` together with its cyclic-interval threshold
characterization and Grassmann-necklace membership theorem.

## Main declarations

- `PaperLib.BoundedAffinePerm`, `PaperLib.BoundedAffinePerm.ext`,
  `PaperLib.BoundedAffinePerm.apply_add_mul`, `PaperLib.BoundedAffinePerm.symm_periodic`,
  `PaperLib.BoundedAffinePerm.id`, `PaperLib.BoundedAffinePerm.shift`,
  `PaperLib.BoundedAffinePerm.ofWindow`, `PaperLib.BoundedAffinePerm.ofWindow_apply_fin`:
  bounded affine permutations of quasiperiod `n`, `EquivLike` instance, window construction, and
  `Nontrivial` witness.
- `PaperLib.BoundedAffinePerm.exceedanceRank`, `PaperLib.BoundedAffinePerm.juggling`,
  `PaperLib.BoundedAffinePerm.card_juggling`, `PaperLib.BoundedAffinePerm.grassmannNecklace`,
  `PaperLib.BoundedAffinePerm.card_grassmannNecklace`:
  exceedance rank, juggling sequences, equicardinality via integer-window transitions, and the
  associated Grassmann necklace.
- `PaperLib.Matroid.schubert_exchangeProperty`, `PaperLib.Matroid.schubertMatroid`,
  `PaperLib.Matroid.schubertMatroid_ground`,
  `PaperLib.Matroid.schubertMatroid_isBase_coe_iff`, `PaperLib.Matroid.schubertMatroid_rank`:
  Schubert matroids on `Fin n` ordered by `Finset.GaleLe`.
- `PaperLib.BoundedAffinePerm.positroidBases`,
  `PaperLib.BoundedAffinePerm.mem_positroidBases_iff`,
  `PaperLib.BoundedAffinePerm.mem_positroidBases_iff_card_filter_le`,
  `PaperLib.BoundedAffinePerm.mem_positroidBases_iff_forall_schubertMatroid`,
  `PaperLib.BoundedAffinePerm.grassmannNecklace_mem_positroidBases`,
  `PaperLib.BoundedAffinePerm.positroidBases_nonempty`,
  `PaperLib.BoundedAffinePerm.exists_mem_positroidBases_and_not_mem`:
  the Oh–Postnikov positroid basis family, threshold-count and rotated-Schubert characterizations,
  non-emptiness via Grassmann-necklace membership, and nontrivial membership witnesses.
-/

public section

open Set Function

namespace PaperLib

/-! ### 1. Bounded Affine Permutations -/

/-- A *bounded affine permutation* of quasiperiod `n` is a bijection `f : ℤ ≃ ℤ` satisfying
`f (i + n) = f i + n` and `i ≤ f i ≤ i + n` for all `i : ℤ`. -/
structure BoundedAffinePerm (n : ℕ) where
  /-- The underlying bijection on `ℤ`. -/
  toEquiv : ℤ ≃ ℤ
  /-- Quasiperiodicity with period `n`: `f (i + n) = f i + n`. -/
  periodic : ∀ i : ℤ, toEquiv (i + n) = toEquiv i + n
  /-- Lower bound `i ≤ f i`. -/
  lower_le : ∀ i : ℤ, i ≤ toEquiv i
  /-- Upper bound `f i ≤ i + n`. -/
  le_upper : ∀ i : ℤ, toEquiv i ≤ i + n

namespace BoundedAffinePerm

section BasicAPI

variable {n : ℕ}

/-- `EquivLike` instance for `BoundedAffinePerm n`. -/
instance instEquivLike : EquivLike (BoundedAffinePerm n) ℤ ℤ where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  coe_injective' f g h _ := by
    cases f; cases g
    congr 1
    exact Equiv.coe_fn_injective h
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv

@[simp, grind =]
theorem coe_toEquiv (f : BoundedAffinePerm n) : ⇑f.toEquiv = f := rfl

/-- Extensionality for bounded affine permutations: two bounded affine permutations with the same
values on `ℤ` are equal. -/
@[ext]
theorem ext {f g : BoundedAffinePerm n} (h : ∀ i : ℤ, f i = g i) : f = g :=
  DFunLike.ext f g h

/-- Lower bound `i ≤ f i` in function-application form. -/
theorem self_le_apply (f : BoundedAffinePerm n) (i : ℤ) : i ≤ f i :=
  f.lower_le i

/-- Upper bound `f i ≤ i + n` in function-application form. -/
theorem apply_le_add_nat (f : BoundedAffinePerm n) (i : ℤ) : f i ≤ i + n :=
  f.le_upper i

@[simp, grind =]
theorem symm_apply_apply (f : BoundedAffinePerm n) (i : ℤ) : f.toEquiv.symm (f i) = i :=
  f.toEquiv.symm_apply_apply i

@[simp, grind =]
theorem apply_symm_apply (f : BoundedAffinePerm n) (i : ℤ) : f (f.toEquiv.symm i) = i :=
  f.toEquiv.apply_symm_apply i

/-- Quasiperiodicity in function-application form. -/
@[simp, grind =]
theorem apply_add_nat (f : BoundedAffinePerm n) (i : ℤ) : f (i + n) = f i + n :=
  f.periodic i

/-- Subtracting one period `n` commutes with `f`. -/
@[simp, grind =]
theorem apply_sub_nat (f : BoundedAffinePerm n) (i : ℤ) : f (i - n) = f i - n := by
  have h := f.apply_add_nat (i - n)
  rw [sub_add_cancel] at h
  linarith

/-- Integer multiples of the period `n` commute with `f`. -/
theorem apply_add_mul (f : BoundedAffinePerm n) (i q : ℤ) : f (i + q * n) = f i + q * n := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : i + ((k : ℤ) + 1) * n = (i + (k : ℤ) * n) + n := by ring
    rw [h1, f.apply_add_nat, ih]
    ring
  | pred k ih =>
    have h1 : i + (-(k : ℤ) - 1) * n = (i + -(k : ℤ) * n) - n := by ring
    rw [h1, f.apply_sub_nat, ih]
    ring

/-- The inverse bijection `f.toEquiv.symm` is also quasiperiodic with period `n`. -/
@[simp, grind =]
theorem symm_periodic (f : BoundedAffinePerm n) (i : ℤ) :
    f.toEquiv.symm (i + n) = f.toEquiv.symm i + n := by
  apply f.toEquiv.injective
  rw [Equiv.apply_symm_apply, f.periodic, Equiv.apply_symm_apply]

/-- Subtracting one period `n` commutes with `f.toEquiv.symm`. -/
@[simp, grind =]
theorem symm_sub_nat (f : BoundedAffinePerm n) (i : ℤ) :
    f.toEquiv.symm (i - n) = f.toEquiv.symm i - n := by
  have h := f.symm_periodic (i - n)
  rw [sub_add_cancel] at h
  linarith

/-- Upper bound on the inverse: `f⁻¹(i) ≤ i`. -/
theorem symm_le (f : BoundedAffinePerm n) (i : ℤ) : f.toEquiv.symm i ≤ i := by
  have h := f.self_le_apply (f.toEquiv.symm i)
  rwa [apply_symm_apply] at h

/-- Lower bound on the inverse: `i - n ≤ f⁻¹(i)`. -/
theorem sub_le_symm (f : BoundedAffinePerm n) (i : ℤ) : i - n ≤ f.toEquiv.symm i := by
  have h := f.apply_le_add_nat (f.toEquiv.symm i)
  rw [apply_symm_apply] at h
  linarith

/-- Equivalence characterizing `f⁻¹(y) < a` in terms of an existential preimage `j < a`. -/
theorem symm_lt_iff (f : BoundedAffinePerm n) (y a : ℤ) :
    f.toEquiv.symm y < a ↔ ∃ j : ℤ, j < a ∧ f j = y :=
  ⟨fun h ↦ ⟨f.toEquiv.symm y, h, f.apply_symm_apply y⟩,
    fun ⟨j, hja, hj⟩ ↦ by rwa [← hj, symm_apply_apply]⟩

/-- The identity bounded affine permutation `i ↦ i` of quasiperiod `n`. -/
def id (n : ℕ) : BoundedAffinePerm n where
  toEquiv := Equiv.refl ℤ
  periodic _ := rfl
  lower_le _ := le_rfl
  le_upper _ := by simp

@[simp, grind =]
theorem id_apply (i : ℤ) : BoundedAffinePerm.id n i = i := by rfl

/-- The full-shift bounded affine permutation `i ↦ i + n` of quasiperiod `n`. -/
def shift (n : ℕ) : BoundedAffinePerm n where
  toEquiv := Equiv.addRight (n : ℤ)
  periodic _ := rfl
  lower_le _ := by simp
  le_upper _ := by simp

@[simp, grind =]
theorem shift_apply (i : ℤ) : BoundedAffinePerm.shift n i = i + n := by rfl

/-- For positive quasiperiod `n + 1`, `BoundedAffinePerm (n + 1)` is nontrivial (`id ≠ shift`). -/
instance instNontrivial : Nontrivial (BoundedAffinePerm (n + 1)) :=
  ⟨⟨BoundedAffinePerm.id (n + 1), BoundedAffinePerm.shift (n + 1), fun h ↦ by
    have h0 : BoundedAffinePerm.id (n + 1) 0 = BoundedAffinePerm.shift (n + 1) 0 :=
      congr_fun (congr_arg DFunLike.coe h) 0
    simp only [id_apply, shift_apply, zero_add] at h0
    omega⟩⟩

end BasicAPI

section OfWindow

variable {n : ℕ}

private def ofWindowFun [NeZero n] (w : Fin n → ℤ) (x : ℤ) : ℤ :=
  w ⟨(x % (n : ℤ)).toNat, by
    have hn_zpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hnn : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn_zpos.ne'
    have hlt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn_zpos
    omega⟩ + (x / (n : ℤ)) * (n : ℤ)

private lemma ofWindowFun_bijective [NeZero n] (w : Fin n → ℤ)
    (hmod : Function.Injective fun i : Fin n ↦ w i % (n : ℤ)) :
    Function.Bijective (ofWindowFun w) := by
  have hn_zpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
  let toFin : ℤ → Fin n := fun x ↦ ⟨(x % (n : ℤ)).toNat, by
    have hnn : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn_zpos.ne'
    have hlt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn_zpos
    omega⟩
  have htoFin_val : ∀ x : ℤ, ((toFin x : ℕ) : ℤ) = x % (n : ℤ) := fun x ↦
    Int.toNat_of_nonneg (Int.emod_nonneg x hn_zpos.ne')
  have hfun_eq : ∀ x : ℤ, ofWindowFun w x = w (toFin x) + (x / (n : ℤ)) * (n : ℤ) := fun _ ↦ rfl
  let r : Fin n → Fin n := fun i ↦ toFin (w i)
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    apply hmod
    have hval : ((r i : ℕ) : ℤ) = ((r j : ℕ) : ℤ) := by exact_mod_cast congr_arg Fin.val hij
    rwa [htoFin_val, htoFin_val] at hval
  have hr_bij : Function.Bijective r := Finite.injective_iff_bijective.mp hr_inj
  have hf_mod : ∀ x : ℤ, ofWindowFun w x % (n : ℤ) = w (toFin x) % (n : ℤ) := fun x ↦ by
    rw [hfun_eq, Int.add_mul_emod_self_right]
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hmod_xy : w (toFin x) % (n : ℤ) = w (toFin y) % (n : ℤ) := by
      rw [← hf_mod x, ← hf_mod y, hxy]
    have hfin_eq : toFin x = toFin y := hmod hmod_xy
    have hrem : x % (n : ℤ) = y % (n : ℤ) := by
      rw [← htoFin_val x, ← htoFin_val y, hfin_eq]
    have hq_mul : (x / (n : ℤ)) * (n : ℤ) = (y / (n : ℤ)) * (n : ℤ) := by
      rw [hfun_eq, hfun_eq, hfin_eq] at hxy
      linarith
    have hdiv : x / (n : ℤ) = y / (n : ℤ) := mul_right_cancel₀ hn_zpos.ne' hq_mul
    have hx := Int.emod_add_mul_ediv x (n : ℤ)
    have hy := Int.emod_add_mul_ediv y (n : ℤ)
    rw [← hx, ← hy, hrem, hdiv]
  · obtain ⟨i, hi⟩ := hr_bij.2 (toFin z)
    have hrem : w i % (n : ℤ) = z % (n : ℤ) := by
      have hval : ((r i : ℕ) : ℤ) = ((toFin z : ℕ) : ℤ) := by exact_mod_cast congr_arg Fin.val hi
      rwa [htoFin_val, htoFin_val] at hval
    let q : ℤ := (z - w i) / (n : ℤ)
    have hdvd : (n : ℤ) ∣ z - w i := Int.dvd_iff_emod_eq_zero.mpr (by
      rw [Int.sub_emod, hrem, sub_self, Int.zero_emod])
    have hqz : w i + q * (n : ℤ) = z := by
      have hmul : q * (n : ℤ) = z - w i := Int.ediv_mul_cancel hdvd
      linarith
    let x : ℤ := (i : ℤ) + q * (n : ℤ)
    have hx_mod : x % (n : ℤ) = (i : ℤ) := by
      dsimp only [x]
      rw [Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)]
    have hx_fin : toFin x = i := Fin.ext (by
      have h1 := htoFin_val x
      rw [hx_mod] at h1
      exact_mod_cast h1)
    have hx_div : x / (n : ℤ) = q := by
      have h2 := Int.emod_add_mul_ediv x (n : ℤ)
      rw [hx_mod] at h2
      have h3 : (x / (n : ℤ)) * (n : ℤ) = q * (n : ℤ) := by dsimp only [x] at h2; linarith
      exact mul_right_cancel₀ hn_zpos.ne' h3
    exact ⟨x, by rw [hfun_eq, hx_fin, hx_div, hqz]⟩

/-- Construct a `BoundedAffinePerm n` (for `[NeZero n]`) from its window values `w : Fin n → ℤ`
satisfying `i ≤ w i ≤ i + n` and having pairwise distinct residues modulo `n`. -/
noncomputable def ofWindow [NeZero n] (w : Fin n → ℤ)
    (hl : ∀ i : Fin n, (i : ℤ) ≤ w i)
    (hu : ∀ i : Fin n, w i ≤ (i : ℤ) + n)
    (hmod : Function.Injective fun i : Fin n ↦ w i % (n : ℤ)) :
    BoundedAffinePerm n where
  toEquiv := Equiv.ofBijective (ofWindowFun w) (ofWindowFun_bijective w hmod)
  periodic x := by
    have hn_zpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change ofWindowFun w (x + (n : ℤ)) = ofWindowFun w x + (n : ℤ)
    have h2 : (x + (n : ℤ)) / (n : ℤ) = x / (n : ℤ) + (n : ℤ) / (n : ℤ) :=
      Int.add_ediv_of_dvd_right (dvd_refl _)
    dsimp only [ofWindowFun]
    simp only [Int.add_emod_right]
    rw [h2, Int.ediv_self hn_zpos.ne']
    ring
  lower_le x := by
    have hn_zpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change x ≤ ofWindowFun w x
    dsimp only [ofWindowFun]
    have hx := Int.emod_add_mul_ediv x (n : ℤ)
    have hle := hl ⟨(x % (n : ℤ)).toNat, by
      have hnn := Int.emod_nonneg x hn_zpos.ne'
      have hlt := Int.emod_lt_of_pos x hn_zpos
      omega⟩
    have hval : (((x % (n : ℤ)).toNat : ℕ) : ℤ) = x % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg x hn_zpos.ne')
    dsimp only at hle
    rw [hval] at hle
    linarith
  le_upper x := by
    have hn_zpos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (NeZero.pos n)
    change ofWindowFun w x ≤ x + (n : ℤ)
    dsimp only [ofWindowFun]
    have hx := Int.emod_add_mul_ediv x (n : ℤ)
    have hle := hu ⟨(x % (n : ℤ)).toNat, by
      have hnn := Int.emod_nonneg x hn_zpos.ne'
      have hlt := Int.emod_lt_of_pos x hn_zpos
      omega⟩
    have hval : (((x % (n : ℤ)).toNat : ℕ) : ℤ) = x % (n : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg x hn_zpos.ne')
    dsimp only at hle
    rw [hval] at hle
    linarith

/-- On the fundamental window `0 ≤ i < n`, `ofWindow w hl hu hmod` evaluates to `w i`. -/
@[simp, grind =]
theorem ofWindow_apply_fin [NeZero n] (w : Fin n → ℤ)
    (hl : ∀ i : Fin n, (i : ℤ) ≤ w i)
    (hu : ∀ i : Fin n, w i ≤ (i : ℤ) + n)
    (hmod : Function.Injective fun i : Fin n ↦ w i % (n : ℤ))
    (i : Fin n) :
    ofWindow w hl hu hmod (i : ℤ) = w i := by
  have hmod_i : (i : ℤ) % (n : ℤ) = (i : ℤ) :=
    Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
  have hdiv_i : (i : ℤ) / (n : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr i.isLt)
  change ofWindowFun w (i : ℤ) = w i
  dsimp only [ofWindowFun]
  rw [hdiv_i, zero_mul, add_zero]
  congr 1
  exact Fin.ext (by simp [hmod_i])

end OfWindow

/-! ### 2. Exceedance Rank, Juggling Sequences, and Grassmann Necklaces -/

section Juggling

variable {n : ℕ}

/-- The *exceedance rank* (or average shift) of a bounded affine permutation `f` of quasiperiod `n`:
the number of indices `i ∈ Fin n` with `n ≤ f i`. -/
def exceedanceRank (f : BoundedAffinePerm n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ (n : ℤ) ≤ f i).card

/-- Definitional unfolding of `BoundedAffinePerm.exceedanceRank`. -/
theorem exceedanceRank_def (f : BoundedAffinePerm n) :
    f.exceedanceRank = (Finset.univ.filter fun i : Fin n ↦ (n : ℤ) ≤ f i).card := by rfl

/-- The exceedance rank of `f : BoundedAffinePerm n` is at most `n`. -/
theorem exceedanceRank_le (f : BoundedAffinePerm n) : f.exceedanceRank ≤ n := by
  simpa [exceedanceRank_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ (n : ℤ) ≤ f i)

@[simp]
theorem exceedanceRank_id (n : ℕ) : (BoundedAffinePerm.id n).exceedanceRank = 0 := by
  rw [exceedanceRank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp only [id_apply, not_le]
  exact Nat.cast_lt.mpr i.isLt

@[simp]
theorem exceedanceRank_shift (n : ℕ) : (BoundedAffinePerm.shift n).exceedanceRank = n := by
  rw [exceedanceRank_def]
  have h : (Finset.univ.filter fun i : Fin n ↦ (n : ℤ) ≤ BoundedAffinePerm.shift n i) =
      Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ by
      rw [shift_apply]
      omega
  rw [h, Finset.card_univ, Fintype.card_fin]

/-- The `i`-th *juggling set* (shifted Grassmann necklace) of a bounded affine permutation `f`:
those offsets `r : Fin n` such that `i + r = f j` for some integer `j < i`. -/
def juggling (f : BoundedAffinePerm n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ f.toEquiv.symm ((i : ℤ) + (r : ℤ)) < (i : ℤ)

/-- Definitional unfolding of `BoundedAffinePerm.juggling`. -/
theorem juggling_def (f : BoundedAffinePerm n) (i : Fin n) :
    f.juggling i =
      Finset.univ.filter fun r : Fin n ↦ f.toEquiv.symm ((i : ℤ) + (r : ℤ)) < (i : ℤ) := by rfl

/-- Membership characterization for `BoundedAffinePerm.juggling`. -/
@[simp, grind =]
theorem mem_juggling_iff (f : BoundedAffinePerm n) (i r : Fin n) :
    r ∈ f.juggling i ↔ f.toEquiv.symm ((i : ℤ) + (r : ℤ)) < (i : ℤ) := by
  simp [juggling]

/-- Preimage characterization of `BoundedAffinePerm.juggling`: `r ∈ f.juggling i` iff there exists
`j < i` with `f j = i + r`. -/
theorem mem_juggling_iff_exists (f : BoundedAffinePerm n) (i r : Fin n) :
    r ∈ f.juggling i ↔ ∃ j : ℤ, j < (i : ℤ) ∧ f j = (i : ℤ) + (r : ℤ) := by
  rw [mem_juggling_iff, symm_lt_iff]

private def jugglingWindow (f : BoundedAffinePerm n) (a : ℤ) : Finset ℤ :=
  (Finset.Ico a (a + n)).filter fun y ↦ f.toEquiv.symm y < a

private lemma card_jugglingWindow_succ (f : BoundedAffinePerm n) (a : ℤ) :
    (jugglingWindow f (a + 1)).card = (jugglingWindow f a).card := by
  by_cases hfix : f a = a
  · have hsymm_a : f.toEquiv.symm a = a := by
      conv_lhs => rw [← hfix]
      exact f.symm_apply_apply a
    have heq : jugglingWindow f (a + 1) = jugglingWindow f a := by
      ext y
      simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hay, hyn⟩, hlt⟩
        have hy_ne : y ≠ a + n := by
          intro hyn'
          subst hyn'
          have h1 : f.toEquiv.symm (a + n) = a + n := by rw [f.symm_periodic, hsymm_a]
          omega
        have hlt_a : f.toEquiv.symm y < a := by
          have hne_a : f.toEquiv.symm y ≠ a := fun h ↦ by
            have h2 := congr_arg f h
            rw [f.apply_symm_apply, hfix] at h2
            omega
          omega
        exact ⟨⟨by omega, by omega⟩, hlt_a⟩
      · rintro ⟨⟨hay, hyn⟩, hlt⟩
        have hy_ne : y ≠ a := fun h ↦ by subst h; omega
        exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [heq]
  · have hlt_fa : a < f a := lt_of_le_of_ne (f.self_le_apply a) (Ne.symm hfix)
    have hub_a : f a ≤ a + n := f.apply_le_add_nat a
    have ha_mem : a ∈ jugglingWindow f a := by
      simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨le_rfl, by omega⟩, ?_⟩
      have hne : f.toEquiv.symm a ≠ a := fun h ↦ hfix (by
        have h2 := congr_arg f h
        rwa [f.apply_symm_apply, eq_comm] at h2)
      exact lt_of_le_of_ne (f.symm_le a) hne
    have hfa_not_mem : f a ∉ (jugglingWindow f a).erase a := by
      simp only [Finset.mem_erase, jugglingWindow, Finset.mem_filter, Finset.mem_Ico, not_and]
      intro _ _ hlt
      have : f.toEquiv.symm (f a) = a := f.symm_apply_apply a
      omega
    have heq : jugglingWindow f (a + 1) = insert (f a) ((jugglingWindow f a).erase a) := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_erase, jugglingWindow, Finset.mem_filter,
        Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hay, hyn⟩, hlt⟩
        by_cases hyfa : y = f a
        · exact Or.inl hyfa
        · refine Or.inr ⟨by omega, ⟨by omega, ?_⟩, ?_⟩
          · by_contra hge
            have hyn' : y = a + n := by omega
            subst hyn'
            have h2 := f.sub_le_symm (a + n)
            have h3 : f.toEquiv.symm (a + n) = a := by omega
            have h4 : f a = a + n := by
              conv_lhs => rw [← h3]
              exact f.apply_symm_apply (a + n)
            exact hyfa h4.symm
          · have hne_a : f.toEquiv.symm y ≠ a := fun h ↦ hyfa (by
              rw [← h, f.apply_symm_apply])
            omega
      · rintro (rfl | ⟨hya, ⟨hay, hyn⟩, hlt⟩)
        · exact ⟨⟨by omega, by omega⟩, by rw [f.symm_apply_apply]; omega⟩
        · exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [heq, Finset.card_insert_of_notMem hfa_not_mem, Finset.card_erase_of_mem ha_mem]
    have hpos : 0 < (jugglingWindow f a).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    omega

private lemma card_juggling_eq_window (f : BoundedAffinePerm n) (i : Fin n) :
    (f.juggling i).card = (jugglingWindow f (i : ℤ)).card := by
  refine Finset.card_bij (fun r _ ↦ (i : ℤ) + (r : ℤ)) ?_ ?_ ?_
  · intro r hr
    simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by have := r.isLt; omega⟩, (mem_juggling_iff f i r).mp hr⟩
  · intro r₁ _ r₂ _ h
    exact Fin.ext (by omega)
  · intro y hy
    simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico] at hy
    refine ⟨⟨(y - (i : ℤ)).toNat, by omega⟩, ?_, by dsimp only; omega⟩
    rw [mem_juggling_iff]
    have hval : (i : ℤ) + (((y - (i : ℤ)).toNat : ℕ) : ℤ) = y := by omega
    dsimp only
    rw [hval]
    exact hy.2

private lemma card_jugglingWindow_zero (f : BoundedAffinePerm n) :
    (jugglingWindow f 0).card = f.exceedanceRank := by
  rw [exceedanceRank_def]
  refine Finset.card_bij
    (fun y hy ↦ ⟨(f.toEquiv.symm y + n).toNat, by
      simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico] at hy
      have hlb := f.sub_le_symm y
      omega⟩) ?_ ?_ ?_
  · intro y hy
    simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hlb := f.sub_le_symm y
    have hval : (((f.toEquiv.symm y + n).toNat : ℕ) : ℤ) = f.toEquiv.symm y + n := by omega
    rw [hval, f.apply_add_nat, f.apply_symm_apply]
    omega
  · intro y₁ hy₁ y₂ hy₂ h
    simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico] at hy₁ hy₂
    have hlb₁ := f.sub_le_symm y₁
    have hlb₂ := f.sub_le_symm y₂
    have hval : (f.toEquiv.symm y₁ + n).toNat = (f.toEquiv.symm y₂ + n).toNat :=
      congr_arg Fin.val h
    have heq : f.toEquiv.symm y₁ = f.toEquiv.symm y₂ := by omega
    exact f.toEquiv.symm.injective heq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨f (j : ℤ) - n, ?_, ?_⟩
    · simp only [jugglingWindow, Finset.mem_filter, Finset.mem_Ico]
      have hub := f.apply_le_add_nat (j : ℤ)
      have hsymm : f.toEquiv.symm (f (j : ℤ) - n) = (j : ℤ) - n := by
        rw [f.symm_sub_nat, f.symm_apply_apply]
      have hj_lt := j.isLt
      exact ⟨⟨by omega, by omega⟩, by rw [hsymm]; omega⟩
    · apply Fin.ext
      have hsymm : f.toEquiv.symm (f (j : ℤ) - n) = (j : ℤ) - n := by
        rw [f.symm_sub_nat, f.symm_apply_apply]
      simp [hsymm]

/-- Every juggling set `f.juggling i` has cardinality equal to `f.exceedanceRank`. -/
@[simp]
theorem card_juggling (f : BoundedAffinePerm n) (i : Fin n) :
    (f.juggling i).card = f.exceedanceRank := by
  rw [card_juggling_eq_window, ← card_jugglingWindow_zero]
  suffices h : ∀ m : ℕ, (jugglingWindow f (m : ℤ)).card = (jugglingWindow f 0).card from h i.val
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    push_cast
    rw [card_jugglingWindow_succ, ih]

/-- The `i`-th element of the *Grassmann necklace* of `f : BoundedAffinePerm n`, obtained by
unshifting `f.juggling i` by `finCycle i` (`r ↦ r + i` mod `n`). -/
def grassmannNecklace (f : BoundedAffinePerm n) (i : Fin n) : Finset (Fin n) :=
  (f.juggling i).map (finCycle i).toEmbedding

/-- Definitional unfolding of `BoundedAffinePerm.grassmannNecklace`. -/
theorem grassmannNecklace_def (f : BoundedAffinePerm n) (i : Fin n) :
    f.grassmannNecklace i = (f.juggling i).map (finCycle i).toEmbedding := by rfl

/-- Every Grassmann-necklace subset `f.grassmannNecklace i` has cardinality `f.exceedanceRank`. -/
@[simp]
theorem card_grassmannNecklace (f : BoundedAffinePerm n) (i : Fin n) :
    (f.grassmannNecklace i).card = f.exceedanceRank := by
  rw [grassmannNecklace_def, Finset.card_map, card_juggling]

/-- Rotating `f.grassmannNecklace i` back by `(finCycle i).symm` recovers `f.juggling i`. -/
@[simp]
theorem grassmannNecklace_map_finCycle_symm (f : BoundedAffinePerm n) (i : Fin n) :
    (f.grassmannNecklace i).map (finCycle i).symm.toEmbedding = f.juggling i := by
  rw [grassmannNecklace_def, Finset.map_map]
  ext r
  simp

end Juggling

end BoundedAffinePerm

/-! ### 3. Schubert Matroids -/

namespace Matroid

section SchubertMatroid

open _root_.Matroid

private lemma finset_card_filter_le_add_gt {α : Type*} [LinearOrder α] (B : Finset α) (t : α) :
    (B.filter (· ≤ t)).card + (B.filter (t < ·)).card = B.card := by
  have h := Finset.card_filter_add_card_filter_not (s := B) (p := fun x ↦ x ≤ t)
  simpa only [not_le] using h

private lemma card_filter_le_insert_erase_of_le {α : Type*} [LinearOrder α]
    {B : Finset α} {x y : α} (hx : x ∈ B) (hy : y ∉ B) (hxy : x ≤ y) (t : α) :
    ((insert y (B.erase x)).filter (· ≤ t)).card ≤ (B.filter (· ≤ t)).card := by
  rw [Finset.filter_insert, Finset.filter_erase]
  by_cases hyt : y ≤ t
  · have hxt : x ≤ t := hxy.trans hyt
    have hx_flt : x ∈ B.filter (· ≤ t) := Finset.mem_filter.mpr ⟨hx, hxt⟩
    have hy_flt : y ∉ (B.filter (· ≤ t)).erase x := fun h ↦
      hy (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
    rw [ite_eq_left hyt, Finset.card_insert_of_notMem hy_flt, Finset.card_erase_of_mem hx_flt]
    have hpos : 0 < (B.filter (· ≤ t)).card := Finset.card_pos.mpr ⟨x, hx_flt⟩
    omega
  · rw [ite_eq_right hyt]
    exact Finset.card_erase_le

/-- The Gale-dominance family `{B : Finset (Fin n) | J.GaleLe B}` satisfies the matroid basis
exchange property. -/
theorem schubert_exchangeProperty {n : ℕ} (J : Finset (Fin n)) :
    ExchangeProperty fun B : Set (Fin n) ↦
      ∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = B ∧ J.GaleLe Bf := by
  rintro B₁ B₂ ⟨Bf₁, rfl, hJ₁⟩ ⟨Bf₂, rfl, hJ₂⟩ x ⟨hx₁, hx₂⟩
  have hcard_eq : Bf₁.card = Bf₂.card := hJ₁.card_eq.symm.trans hJ₂.card_eq
  have hdiff_ne : (Bf₂ \ Bf₁).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have heq : Bf₂ = Bf₁ := Finset.eq_of_subset_of_card_le hempty hcard_eq.le
    exact hx₂ (heq ▸ hx₁)
  have hle_filter₁ : ∀ t : Fin n, (Bf₁.filter (· ≤ t)).card ≤ (J.filter (· ≤ t)).card :=
    ((Finset.galeLe_iff_card_filter_le J Bf₁).mp hJ₁).2
  have hle_filter₂ : ∀ t : Fin n, (Bf₂.filter (· ≤ t)).card ≤ (J.filter (· ≤ t)).card :=
    ((Finset.galeLe_iff_card_filter_le J Bf₂).mp hJ₂).2
  have hx₁' : x ∈ Bf₁ := hx₁
  have hx₂' : x ∉ Bf₂ := hx₂
  by_cases hex : ∃ y ∈ Bf₂ \ Bf₁, x ≤ y
  · obtain ⟨y, hy, hxy⟩ := hex
    have hy₂ : y ∈ Bf₂ := (Finset.mem_sdiff.mp hy).1
    have hy₁ : y ∉ Bf₁ := (Finset.mem_sdiff.mp hy).2
    refine ⟨y, ⟨hy₂, hy₁⟩, insert y (Bf₁.erase x), by simp, ?_⟩
    rw [Finset.galeLe_iff_card_filter_le]
    refine ⟨?_, fun t ↦ (card_filter_le_insert_erase_of_le hx₁' hy₁ hxy t).trans (hle_filter₁ t)⟩
    have hcard_ins : (insert y (Bf₁.erase x)).card = Bf₁.card := by
      rw [Finset.card_insert_of_notMem (fun h ↦ hy₁ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem hx₁']
      have hpos : 0 < Bf₁.card := Finset.card_pos.mpr ⟨x, hx₁'⟩
      omega
    exact hJ₁.card_eq.trans hcard_ins.symm
  · push Not at hex
    let y : Fin n := (Bf₂ \ Bf₁).max' hdiff_ne
    have hy_mem : y ∈ Bf₂ \ Bf₁ := Finset.max'_mem _ hdiff_ne
    have hy₂ : y ∈ Bf₂ := (Finset.mem_sdiff.mp hy_mem).1
    have hy₁ : y ∉ Bf₁ := (Finset.mem_sdiff.mp hy_mem).2
    refine ⟨y, ⟨hy₂, hy₁⟩, insert y (Bf₁.erase x), by simp, ?_⟩
    rw [Finset.galeLe_iff_card_filter_le]
    refine ⟨?_, fun t ↦ ?_⟩
    · have hcard_ins : (insert y (Bf₁.erase x)).card = Bf₁.card := by
        rw [Finset.card_insert_of_notMem (fun h ↦ hy₁ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hx₁']
        have hpos : 0 < Bf₁.card := Finset.card_pos.mpr ⟨x, hx₁'⟩
        omega
      exact hJ₁.card_eq.trans hcard_ins.symm
    · rw [Finset.filter_insert, Finset.filter_erase]
      by_cases hyt : y ≤ t
      · rw [ite_eq_left hyt]
        by_cases hxt : x ≤ t
        · have hx_flt : x ∈ Bf₁.filter (· ≤ t) := Finset.mem_filter.mpr ⟨hx₁', hxt⟩
          have hy_flt : y ∉ (Bf₁.filter (· ≤ t)).erase x := fun h ↦
            hy₁ (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
          rw [Finset.card_insert_of_notMem hy_flt, Finset.card_erase_of_mem hx_flt]
          have hpos : 0 < (Bf₁.filter (· ≤ t)).card := Finset.card_pos.mpr ⟨x, hx_flt⟩
          have h1 := hle_filter₁ t
          omega
        · push Not at hxt
          have hssub : Bf₂.filter (t < ·) ⊂ Bf₁.filter (t < ·) := by
            rw [Finset.ssubset_iff_of_subset]
            · exact ⟨x, Finset.mem_filter.mpr ⟨hx₁', hxt⟩,
                fun h ↦ hx₂' (Finset.mem_filter.mp h).1⟩
            · intro z hz
              obtain ⟨hz₂, htz⟩ := Finset.mem_filter.mp hz
              refine Finset.mem_filter.mpr ⟨?_, htz⟩
              by_contra hz₁
              have hle := Finset.le_max' (Bf₂ \ Bf₁) z (Finset.mem_sdiff.mpr ⟨hz₂, hz₁⟩)
              exact not_lt_of_ge (hle.trans hyt) htz
          have hlt_gt : (Bf₂.filter (t < ·)).card < (Bf₁.filter (t < ·)).card :=
            Finset.card_lt_card hssub
          have hsum₁ := finset_card_filter_le_add_gt Bf₁ t
          have hsum₂ := finset_card_filter_le_add_gt Bf₂ t
          have hlt_le : (Bf₁.filter (· ≤ t)).card < (Bf₂.filter (· ≤ t)).card := by omega
          have hle_card : (insert y ((Bf₁.filter (· ≤ t)).erase x)).card ≤
              (Bf₁.filter (· ≤ t)).card + 1 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_erase_le 1)
          have hJ2 := hle_filter₂ t
          omega
      · rw [ite_eq_right hyt]
        exact Finset.card_erase_le.trans (hle_filter₁ t)

/-- The **Schubert matroid** on `Fin n` associated to a threshold set `J : Finset (Fin n)`:
its ground set is `Set.univ` and its bases are the subsets `B : Finset (Fin n)` satisfying
`J.GaleLe B`. -/
def schubertMatroid {n : ℕ} (J : Finset (Fin n)) : _root_.Matroid (Fin n) :=
  _root_.Matroid.ofIsBaseOfFinite (Set.finite_univ : (Set.univ : Set (Fin n)).Finite)
    (fun B ↦ ∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = B ∧ J.GaleLe Bf)
    ⟨(J : Set (Fin n)), J, rfl, Finset.GaleLe.refl J⟩
    (schubert_exchangeProperty J)
    (fun _ _ ↦ Set.subset_univ _)

/-- The ground set of `PaperLib.Matroid.schubertMatroid J` is `Set.univ`. -/
@[simp, grind =]
theorem schubertMatroid_ground {n : ℕ} (J : Finset (Fin n)) :
    (schubertMatroid J).E = Set.univ := by rfl

/-- A finite set `B : Finset (Fin n)` is a base of `PaperLib.Matroid.schubertMatroid J` iff
`J.GaleLe B`. -/
@[simp, grind =]
theorem schubertMatroid_isBase_coe_iff {n : ℕ} (J B : Finset (Fin n)) :
    (schubertMatroid J).IsBase (B : Set (Fin n)) ↔ J.GaleLe B := by
  change (∃ Bf : Finset (Fin n), (Bf : Set (Fin n)) = (B : Set (Fin n)) ∧ J.GaleLe Bf) ↔
    J.GaleLe B
  exact ⟨fun ⟨Bf, hBf, hJ⟩ ↦ Finset.coe_injective hBf ▸ hJ, fun hJ ↦ ⟨B, rfl, hJ⟩⟩

/-- `J` itself is a base of `PaperLib.Matroid.schubertMatroid J`. -/
theorem schubertMatroid_isBase_self {n : ℕ} (J : Finset (Fin n)) :
    (schubertMatroid J).IsBase (J : Set (Fin n)) :=
  (schubertMatroid_isBase_coe_iff J J).mpr (Finset.GaleLe.refl J)

/-- The rank of `PaperLib.Matroid.schubertMatroid J` equals `J.card`. -/
@[simp]
theorem schubertMatroid_rank {n : ℕ} (J : Finset (Fin n)) :
    (schubertMatroid J).rank = J.card := by
  have hnc := (schubertMatroid_isBase_self J).ncard_eq_rank
  rw [Set.ncard_coe_finset] at hnc
  exact hnc.symm

end SchubertMatroid

end Matroid

/-! ### 4. Oh–Postnikov Positroid Bases and Grassmann-Necklace Membership -/

namespace BoundedAffinePerm

section PositroidBases

variable {n : ℕ}

/-- The **Oh–Postnikov positroid basis family** of a bounded affine permutation `f`: those
`f.exceedanceRank`-element subsets `I : Finset (Fin n)` satisfying the cyclic Gale condition
`(f.juggling i).GaleLe (I.map (finCycle i).symm.toEmbedding)` for every `i : Fin n`. -/
noncomputable def positroidBases (f : BoundedAffinePerm n) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n))
    (fun I ↦ I.card = f.exceedanceRank ∧
      ∀ i : Fin n, (f.juggling i).GaleLe (I.map (finCycle i).symm.toEmbedding))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `BoundedAffinePerm.positroidBases`. -/
theorem positroidBases_def (f : BoundedAffinePerm n) :
    f.positroidBases =
      @Finset.filter (Finset (Fin n))
        (fun I ↦ I.card = f.exceedanceRank ∧
          ∀ i : Fin n, (f.juggling i).GaleLe (I.map (finCycle i).symm.toEmbedding))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `BoundedAffinePerm.positroidBases`. -/
@[grind =]
theorem mem_positroidBases_iff (f : BoundedAffinePerm n) (I : Finset (Fin n)) :
    I ∈ f.positroidBases ↔
      I.card = f.exceedanceRank ∧
        ∀ i : Fin n, (f.juggling i).GaleLe (I.map (finCycle i).symm.toEmbedding) := by
  classical
  simp [positroidBases]

/-- Cyclic-interval threshold-count characterization of `BoundedAffinePerm.positroidBases`. -/
theorem mem_positroidBases_iff_card_filter_le (f : BoundedAffinePerm n) (I : Finset (Fin n)) :
    I ∈ f.positroidBases ↔
      I.card = f.exceedanceRank ∧
        ∀ i m : Fin n,
          ((I.map (finCycle i).symm.toEmbedding).filter (· ≤ m)).card ≤
            ((f.juggling i).filter (· ≤ m)).card := by
  rw [mem_positroidBases_iff]
  refine and_congr_right fun hcard ↦ ?_
  constructor
  · intro hall i m
    exact ((Finset.galeLe_iff_card_filter_le _ _).mp (hall i)).2 m
  · intro hcnt i
    rw [Finset.galeLe_iff_card_filter_le]
    exact ⟨by rw [card_juggling, Finset.card_map, hcard], hcnt i⟩

/-- Rotated Schubert-matroid characterization of `BoundedAffinePerm.positroidBases`: `I` belongs to
`f.positroidBases` iff `I.card = f.exceedanceRank` and every cyclic rotation
`I.map (finCycle i).symm.toEmbedding` is a base of
`PaperLib.Matroid.schubertMatroid (f.juggling i)`. -/
theorem mem_positroidBases_iff_forall_schubertMatroid (f : BoundedAffinePerm n)
    (I : Finset (Fin n)) :
    I ∈ f.positroidBases ↔
      I.card = f.exceedanceRank ∧
        ∀ i : Fin n,
          (Matroid.schubertMatroid (f.juggling i)).IsBase
            ((I.map (finCycle i).symm.toEmbedding) : Set (Fin n)) := by
  simp only [mem_positroidBases_iff, Matroid.schubertMatroid_isBase_coe_iff]

private lemma card_preimage_band_eq_image_band (f : BoundedAffinePerm n) {b a : ℤ}
    (habn : a < b + n) :
    ((Finset.Ico b a).filter fun y ↦ a - n ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < b).card =
      ((Finset.Ico b a).filter fun j ↦ a ≤ f j ∧ f j < b + n).card := by
  let L₁ := (Finset.Ico b a).filter fun j ↦ f j < a
  let L₂ := (Finset.Ico b a).filter fun j ↦ a ≤ f j ∧ f j < b + n
  let L₃ := (Finset.Ico b a).filter fun j ↦ b + n ≤ f j
  let R₁ := (Finset.Ico b a).filter fun y ↦ b ≤ f.toEquiv.symm y
  let R₂ := (Finset.Ico b a).filter fun y ↦ a - n ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < b
  let R₃ := (Finset.Ico b a).filter fun y ↦ f.toEquiv.symm y < a - n
  have hL_sum : L₁.card + L₂.card + L₃.card = (Finset.Ico b a).card := by
    have hd12 : Disjoint L₁ L₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (L₁ ∪ L₂) L₃ := Finset.disjoint_left.mpr fun j hj12 hj3 ↦ by
      simp only [L₁, L₂, L₃, Finset.mem_union, Finset.mem_filter] at hj12 hj3
      omega
    have hu : L₁ ∪ L₂ ∪ L₃ = Finset.Ico b a := by
      ext j
      simp only [L₁, L₂, L₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hj
        by_cases h1 : f j < a
        · exact Or.inl (Or.inl ⟨hj, h1⟩)
        · by_cases h2 : f j < b + n
          · exact Or.inl (Or.inr ⟨hj, by omega, h2⟩)
          · exact Or.inr ⟨hj, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have hR_sum : R₁.card + R₂.card + R₃.card = (Finset.Ico b a).card := by
    have hd12 : Disjoint R₁ R₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hd123 : Disjoint (R₁ ∪ R₂) R₃ := Finset.disjoint_left.mpr fun y hy12 hy3 ↦ by
      simp only [R₁, R₂, R₃, Finset.mem_union, Finset.mem_filter] at hy12 hy3
      omega
    have hu : R₁ ∪ R₂ ∪ R₃ = Finset.Ico b a := by
      ext y
      simp only [R₁, R₂, R₃, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hy
        by_cases h1 : b ≤ f.toEquiv.symm y
        · exact Or.inl (Or.inl ⟨hy, h1⟩)
        · by_cases h2 : a - n ≤ f.toEquiv.symm y
          · exact Or.inl (Or.inr ⟨hy, h2, by omega⟩)
          · exact Or.inr ⟨hy, by omega⟩
    rw [← hu, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have h1_eq : L₁.card = R₁.card := by
    refine Finset.card_bij (fun j _ ↦ f j) ?_ (fun _ _ _ _ h ↦ f.toEquiv.injective h) ?_
    · intro j hj
      simp only [L₁, R₁, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      have hlb := f.self_le_apply j
      refine ⟨⟨by omega, hj.2⟩, ?_⟩
      rw [f.symm_apply_apply]
      exact hj.1.1
    · intro y hy
      simp only [L₁, R₁, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
      have hub := f.symm_le y
      refine ⟨f.toEquiv.symm y, ⟨⟨hy.2, by omega⟩, ?_⟩, f.apply_symm_apply y⟩
      rw [f.apply_symm_apply]
      exact hy.1.2
  have h3_eq : L₃.card = R₃.card := by
    refine Finset.card_bij (fun j _ ↦ f j - n) ?_
      (fun j₁ _ j₂ _ h ↦ f.toEquiv.injective (show f j₁ = f j₂ by omega)) ?_
    · intro j hj
      simp only [L₃, R₃, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      have hub := f.apply_le_add_nat j
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [f.symm_sub_nat, f.symm_apply_apply]
      omega
    · intro y hy
      simp only [L₃, R₃, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
      have hlb := f.sub_le_symm y
      refine ⟨f.toEquiv.symm y + n, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · rw [f.apply_add_nat, f.apply_symm_apply]
        omega
      · rw [f.apply_add_nat, f.apply_symm_apply]
        omega
  change R₂.card = L₂.card
  omega

private lemma mem_map_finCycle_symm_grassmannNecklace_iff (f : BoundedAffinePerm n)
    (a b r : Fin n) :
    let aZ : ℤ := if b ≤ a then (a : ℤ) else (a : ℤ) + n
    r ∈ (f.grassmannNecklace a).map (finCycle b).symm.toEmbedding ↔
      if (b : ℤ) + (r : ℤ) < aZ then f.toEquiv.symm ((b : ℤ) + (r : ℤ)) < aZ - n
      else f.toEquiv.symm ((b : ℤ) + (r : ℤ)) < aZ := by
  intro aZ
  have _ : NeZero n := ⟨Nat.ne_of_gt a.pos⟩
  have hba : (b : ℤ) ≤ aZ := by
    dsimp only [aZ]
    split_ifs with h
    · exact_mod_cast h
    · have := b.isLt; omega
  have habn : aZ < (b : ℤ) + n := by
    dsimp only [aZ]
    split_ifs with h
    · have := a.isLt; omega
    · push Not at h
      have : (a : ℤ) < (b : ℤ) := by exact_mod_cast h
      omega
  have hcycle_mod : ∀ s : Fin n,
      (((finCycle b).symm (finCycle a s) : ℕ) : ℤ) % (n : ℤ) =
        ((a : ℤ) + (s : ℤ) - (b : ℤ)) % (n : ℤ) := by
    intro s
    have h1 : (finCycle b).symm (finCycle a s) = s + a - b := rfl
    rw [h1]
    have hval : ((s + a - b : Fin n) : ℕ) = (s.val + a.val + (n - b.val)) % n := by
      rw [Fin.val_sub, Fin.val_add]
      simp only [Nat.add_mod_mod]
      rw [Nat.add_comm]
    have hlt_n : ((s + a - b : Fin n) : ℕ) < n := (s + a - b).isLt
    rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hlt_n), hval]
    have hb_le : (b.val : ℤ) ≤ (n : ℤ) := by exact_mod_cast b.isLt.le
    have hsub : ((n - b.val : ℕ) : ℤ) = (n : ℤ) - (b.val : ℤ) := by omega
    rw [Int.natCast_emod]
    push_cast
    rw [hsub]
    have heq : (s.val : ℤ) + (a.val : ℤ) + ((n : ℤ) - (b.val : ℤ)) =
        ((a.val : ℤ) + (s.val : ℤ) - (b.val : ℤ)) + 1 * (n : ℤ) := by ring
    rw [heq, Int.add_mul_emod_self_right]
  let y : ℤ := (b : ℤ) + (r : ℤ)
  let sZ : ℤ := if y < aZ then y + n - aZ else y - aZ
  have hsZ_lt : sZ.toNat < n := by
    dsimp only [sZ, y]
    split_ifs <;> have := r.isLt <;> omega
  let s₀ : Fin n := ⟨sZ.toNat, hsZ_lt⟩
  have hs₀_val : (s₀ : ℤ) = sZ := by
    dsimp only [s₀, sZ, y]
    split_ifs <;> omega
  have hs₀_cyc : (finCycle b).symm (finCycle a s₀) = r := by
    apply Fin.ext
    have hm := hcycle_mod s₀
    have hlt_lhs : (((finCycle b).symm (finCycle a s₀) : ℕ) : ℤ) < n :=
      Nat.cast_lt.mpr ((finCycle b).symm (finCycle a s₀)).isLt
    have hnn_lhs : 0 ≤ (((finCycle b).symm (finCycle a s₀) : ℕ) : ℤ) := Nat.cast_nonneg _
    rw [Int.emod_eq_of_lt hnn_lhs hlt_lhs] at hm
    have hr_mod : ((a : ℤ) + (s₀ : ℤ) - (b : ℤ)) % (n : ℤ) = (r : ℤ) := by
      have hr_lt := r.isLt
      have ha_lt := a.isLt
      have hb_lt := b.isLt
      rw [hs₀_val]
      dsimp only [sZ, aZ, y]
      split_ifs with h1 h2 h3
      · have heq : (a : ℤ) + ((b : ℤ) + (r : ℤ) + (n : ℤ) - (a : ℤ)) - (b : ℤ) =
            (r : ℤ) + 1 * (n : ℤ) := by ring
        rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      · have heq : (a : ℤ) + ((b : ℤ) + (r : ℤ) - (a : ℤ)) - (b : ℤ) = (r : ℤ) := by ring
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
      · have heq : (a : ℤ) + ((b : ℤ) + (r : ℤ) + (n : ℤ) - ((a : ℤ) + (n : ℤ))) - (b : ℤ) =
            (r : ℤ) := by ring
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega)]
      · have heq : (a : ℤ) + ((b : ℤ) + (r : ℤ) - ((a : ℤ) + (n : ℤ))) - (b : ℤ) =
            (r : ℤ) + (-1) * (n : ℤ) := by ring
        rw [heq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    have hval_eq : (((finCycle b).symm (finCycle a s₀) : ℕ) : ℤ) = (r : ℤ) := hm.trans hr_mod
    exact_mod_cast hval_eq
  rw [grassmannNecklace_def, Finset.map_map, Finset.mem_map]
  have hs₀_shift : f.toEquiv.symm (aZ + (s₀ : ℤ)) < aZ ↔ s₀ ∈ f.juggling a := by
    rw [mem_juggling_iff]
    dsimp only [aZ]
    split_ifs
    · rfl
    · have : (a : ℤ) + (n : ℤ) + (s₀ : ℤ) = ((a : ℤ) + (s₀ : ℤ)) + (n : ℤ) := by ring
      rw [this, f.symm_periodic]
      omega
  constructor
  · rintro ⟨s, hs_jug, hs_cyc⟩
    have hss₀ : s = s₀ :=
      (finCycle a).injective ((finCycle b).symm.injective (hs_cyc.trans hs₀_cyc.symm))
    subst hss₀
    have hshift := hs₀_shift.mpr hs_jug
    by_cases hy : (b : ℤ) + (r : ℤ) < aZ
    · rw [ite_eq_left hy]
      have hsum : aZ + (s₀ : ℤ) = ((b : ℤ) + (r : ℤ)) + (n : ℤ) := by
        rw [hs₀_val]; dsimp only [sZ, y]; rw [ite_eq_left hy]; ring
      rw [hsum, f.symm_periodic] at hshift
      omega
    · rw [ite_eq_right hy]
      have hsum : aZ + (s₀ : ℤ) = (b : ℤ) + (r : ℤ) := by
        rw [hs₀_val]; dsimp only [sZ, y]; rw [ite_eq_right hy]; ring
      rwa [hsum] at hshift
  · intro hcond
    refine ⟨s₀, hs₀_shift.mp ?_, hs₀_cyc⟩
    by_cases hy : (b : ℤ) + (r : ℤ) < aZ
    · rw [ite_eq_left hy] at hcond
      have hsum : aZ + (s₀ : ℤ) = ((b : ℤ) + (r : ℤ)) + (n : ℤ) := by
        rw [hs₀_val]; dsimp only [sZ, y]; rw [ite_eq_left hy]; ring
      rw [hsum, f.symm_periodic]
      omega
    · rw [ite_eq_right hy] at hcond
      have hsum : aZ + (s₀ : ℤ) = (b : ℤ) + (r : ℤ) := by
        rw [hs₀_val]; dsimp only [sZ, y]; rw [ite_eq_right hy]; ring
      rwa [hsum]

/-- Every Grassmann-necklace subset `f.grassmannNecklace a` belongs to `f.positroidBases`. -/
theorem grassmannNecklace_mem_positroidBases (f : BoundedAffinePerm n) (a : Fin n) :
    f.grassmannNecklace a ∈ f.positroidBases := by
  rw [mem_positroidBases_iff_card_filter_le]
  refine ⟨card_grassmannNecklace f a, fun b m ↦ ?_⟩
  let aZ : ℤ := if b ≤ a then (a : ℤ) else (a : ℤ) + n
  have hba : (b : ℤ) ≤ aZ := by
    dsimp only [aZ]
    split_ifs with h
    · exact_mod_cast h
    · have := b.isLt; omega
  have habn : aZ < (b : ℤ) + n := by
    dsimp only [aZ]
    split_ifs with h
    · have := a.isLt; omega
    · push Not at h
      have : (a : ℤ) < (b : ℤ) := by exact_mod_cast h
      omega
  have hmem_I : ∀ r : Fin n,
      r ∈ (f.grassmannNecklace a).map (finCycle b).symm.toEmbedding ↔
        if (b : ℤ) + (r : ℤ) < aZ then f.toEquiv.symm ((b : ℤ) + (r : ℤ)) < aZ - n
        else f.toEquiv.symm ((b : ℤ) + (r : ℤ)) < aZ :=
    fun r ↦ mem_map_finCycle_symm_grassmannNecklace_iff f a b r
  let U := Finset.Icc (b : ℤ) ((b : ℤ) + (m : ℤ))
  have hlhs : ((f.grassmannNecklace a).map (finCycle b).symm.toEmbedding |>.filter (· ≤ m)).card =
      (U.filter fun y ↦
        if y < aZ then f.toEquiv.symm y < aZ - n else f.toEquiv.symm y < aZ).card := by
    refine Finset.card_bij (fun r _ ↦ (b : ℤ) + (r : ℤ)) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, U] at hr ⊢
      have hrm : (r.val : ℤ) ≤ (m.val : ℤ) := Nat.cast_le.mpr hr.2
      exact ⟨⟨by omega, by omega⟩, (hmem_I r).mp hr.1⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc, U] at hy
      have hm_lt := m.isLt
      refine ⟨⟨(y - (b : ℤ)).toNat, by omega⟩, ?_, by dsimp only; omega⟩
      have hval : (b : ℤ) + (((y - (b : ℤ)).toNat : ℕ) : ℤ) = y := by omega
      simp only [Finset.mem_filter]
      exact ⟨(hmem_I _).mpr (by dsimp only; rw [hval]; exact hy.2),
        Fin.le_def.mpr (by dsimp only; omega)⟩
  have hrhs : ((f.juggling b).filter (· ≤ m)).card =
      (U.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card := by
    refine Finset.card_bij (fun r _ ↦ (b : ℤ) + (r : ℤ)) ?_ (fun _ _ _ _ h ↦ Fin.ext (by omega)) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc, mem_juggling_iff, U] at hr ⊢
      have hrm : (r.val : ℤ) ≤ (m.val : ℤ) := Nat.cast_le.mpr hr.2
      exact ⟨⟨by omega, by omega⟩, hr.1⟩
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_Icc, U] at hy
      have hm_lt := m.isLt
      refine ⟨⟨(y - (b : ℤ)).toNat, by omega⟩, ?_, by dsimp only; omega⟩
      have hval : (b : ℤ) + (((y - (b : ℤ)).toNat : ℕ) : ℤ) = y := by omega
      simp only [Finset.mem_filter, mem_juggling_iff]
      exact ⟨by rw [hval]; exact hy.2, Fin.le_def.mpr (by dsimp only; omega)⟩
  rw [hlhs, hrhs]
  by_cases hbm : (b : ℤ) + (m : ℤ) < aZ
  · refine Finset.card_le_card fun y hy ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, U] at hy ⊢
    have hya : y < aZ := by omega
    rw [ite_eq_left hya] at hy
    exact ⟨hy.1, by omega⟩
  · push Not at hbm
    let U₁ := Finset.Ico (b : ℤ) aZ
    let U₂ := Finset.Icc aZ ((b : ℤ) + (m : ℤ))
    have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
      simp only [U₁, U₂, Finset.mem_Ico, Finset.mem_Icc] at hy₁ hy₂
      omega
    have hunion : U₁ ∪ U₂ = U := by
      ext y
      simp only [U₁, U₂, U, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
      omega
    have hL_split :
        (U.filter fun y ↦
            if y < aZ then f.toEquiv.symm y < aZ - n else f.toEquiv.symm y < aZ).card =
          (U₁.filter fun y ↦ f.toEquiv.symm y < aZ - n).card +
            (U₂.filter fun y ↦ f.toEquiv.symm y < aZ).card := by
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj)]
      congr 1
      · refine Finset.card_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro y hy
          simp only [Finset.mem_filter, U₁, Finset.mem_Ico] at hy ⊢
          rw [ite_eq_left hy.1.2] at hy
          exact hy
        · intro y hy
          simp only [Finset.mem_filter, U₁, Finset.mem_Ico] at hy ⊢
          exact ⟨y, ⟨hy.1, by rw [ite_eq_left hy.1.2]; exact hy.2⟩, rfl⟩
      · refine Finset.card_bij (fun y _ ↦ y) ?_ (fun _ _ _ _ h ↦ h) ?_
        · intro y hy
          simp only [Finset.mem_filter, U₂, Finset.mem_Icc] at hy ⊢
          have hnot : ¬ y < aZ := by omega
          rw [ite_eq_right hnot] at hy
          exact hy
        · intro y hy
          simp only [Finset.mem_filter, U₂, Finset.mem_Icc] at hy ⊢
          have hnot : ¬ y < aZ := by omega
          exact ⟨y, ⟨hy.1, by rw [ite_eq_right hnot]; exact hy.2⟩, rfl⟩
    have hR_split :
        (U.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card =
          (U₁.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card +
            (U₂.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card := by
      rw [← hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj)]
    have hU₁_split :
        (U₁.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card =
          (U₁.filter fun y ↦ f.toEquiv.symm y < aZ - n).card +
            (U₁.filter fun y ↦ aZ - n ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < (b : ℤ)).card := by
      have hd : Disjoint (U₁.filter fun y ↦ f.toEquiv.symm y < aZ - n)
          (U₁.filter fun y ↦ aZ - n ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < (b : ℤ)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [← Finset.card_union_of_disjoint hd]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hy, hlt⟩
        by_cases h : f.toEquiv.symm y < aZ - n
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, by omega, hlt⟩
      · rintro (⟨hy, h⟩ | ⟨hy, _, h⟩)
        · exact ⟨hy, by omega⟩
        · exact ⟨hy, h⟩
    have hU₂_split :
        (U₂.filter fun y ↦ f.toEquiv.symm y < aZ).card =
          (U₂.filter fun y ↦ f.toEquiv.symm y < (b : ℤ)).card +
            (U₂.filter fun y ↦ (b : ℤ) ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < aZ).card := by
      have hd : Disjoint (U₂.filter fun y ↦ f.toEquiv.symm y < (b : ℤ))
          (U₂.filter fun y ↦ (b : ℤ) ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < aZ) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [← Finset.card_union_of_disjoint hd]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hy, hlt⟩
        by_cases h : f.toEquiv.symm y < (b : ℤ)
        · exact Or.inl ⟨hy, h⟩
        · exact Or.inr ⟨hy, by omega, hlt⟩
      · rintro (⟨hy, h⟩ | ⟨hy, _, h⟩)
        · exact ⟨hy, by omega⟩
        · exact ⟨hy, h⟩
    have hcross :
        (U₂.filter fun y ↦ (b : ℤ) ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < aZ).card ≤
          (U₁.filter fun y ↦ aZ - n ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < (b : ℤ)).card := by
      rw [card_preimage_band_eq_image_band f habn]
      have hinj :
          (U₂.filter fun y ↦ (b : ℤ) ≤ f.toEquiv.symm y ∧ f.toEquiv.symm y < aZ).card =
            ((Finset.Ico (b : ℤ) aZ).filter fun j ↦ aZ ≤ f j ∧ f j ≤ (b : ℤ) + (m : ℤ)).card := by
        refine Finset.card_bij (fun y _ ↦ f.toEquiv.symm y) ?_
          (fun _ _ _ _ h ↦ f.toEquiv.symm.injective h) ?_
        · intro y hy
          simp only [U₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hy ⊢
          rw [f.apply_symm_apply]
          exact ⟨hy.2, hy.1⟩
        · intro j hj
          simp only [U₂, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
          refine ⟨f j, ⟨hj.2, ?_⟩, f.symm_apply_apply j⟩
          rw [f.symm_apply_apply]
          exact hj.1
      rw [hinj]
      refine Finset.card_le_card fun j hj ↦ ?_
      simp only [Finset.mem_filter] at hj ⊢
      have hm_lt := m.isLt
      exact ⟨hj.1, hj.2.1, by omega⟩
    omega

/-- The Oh–Postnikov positroid basis family `f.positroidBases` is always nonempty. -/
theorem positroidBases_nonempty (f : BoundedAffinePerm n) : f.positroidBases.Nonempty := by
  cases n with
  | zero =>
    refine ⟨∅, ?_⟩
    rw [mem_positroidBases_iff]
    exact ⟨by simp [exceedanceRank_def], fun i ↦ i.elim0⟩
  | succ n' =>
    exact ⟨f.grassmannNecklace 0, grassmannNecklace_mem_positroidBases f 0⟩

/-- Non-vacuity and non-tautology witnesses for `BoundedAffinePerm.positroidBases` on `Fin 2`. -/
theorem exists_mem_positroidBases_and_not_mem :
    ∃ f : BoundedAffinePerm 2,
      (∃ I : Finset (Fin 2), I ∈ f.positroidBases) ∧
      (∃ I : Finset (Fin 2), I ∉ f.positroidBases) := by
  refine ⟨BoundedAffinePerm.id 2,
    ⟨∅, by
      rw [mem_positroidBases_iff]
      refine ⟨by simp, fun i ↦ ?_⟩
      have hj : (BoundedAffinePerm.id 2).juggling i = ∅ := by
        ext r
        simp only [mem_juggling_iff, Finset.notMem_empty, iff_false]
        change ¬ ((i : ℤ) + (r : ℤ) < (i : ℤ))
        omega
      rw [hj]
      exact Finset.GaleLe.refl ∅⟩,
    ⟨{0}, fun h ↦ by
      have hc := (mem_positroidBases_iff _ _).mp h |>.1
      simp at hc⟩⟩

end PositroidBases

end BoundedAffinePerm

end PaperLib

end
