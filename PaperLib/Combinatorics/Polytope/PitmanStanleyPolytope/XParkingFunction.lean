module

public import PaperLib.Combinatorics.ParkingFunction.UParking
public import PaperLib.Combinatorics.Polytope.PitmanStanleyPolytope.Basic

import PaperLib.Combinatorics.Polytope.PitmanStanleyPolytope.Volume

/-!
# Generalized `x`-Parking Functions and `u`-Parking Functions

This module develops the theory of generalized `x`-parking functions for nonnegative integer
vectors `x : Fin n → ℕ`, together with their bridge to `Combinatorics.IsUParkingFunction` and
`Combinatorics.uParkingDiff` from `PaperLib.Combinatorics.ParkingFunction.UParking`:

1. **`x`-parking functions (`IsXParkingFunction`, `xParkingFunctions`)**: sequences
   `a : Fin n → ℕ` with `1 ≤ a i` whose nondecreasing rearrangement `a ∘ Tuple.sort a` satisfies
   `a (Tuple.sort a i) ≤ ∑ j ≤ i, x j`, together with permutation invariance, prefix-count
   characterization, monotonicity in both arguments, and equivalence
   `xParkingFunctionsConstOneEquiv` with classical parking functions when `x = fun _ ↦ 1`.
2. **Bridge to `u`-parking functions**: sup-norm entry bound for `Combinatorics.IsUParkingFunction`,
   positivity of `Combinatorics.uParkingDiff` for strictly monotone `u`, and identification of
   `Combinatorics.uParkingFunctions u` with `xParkingFunctions (uParkingDiff u)` when `Monotone u`.
3. **Enumeration (`card_xParkingFunctions_eq_sum_parkingFunctions`,
   `card_xParkingFunctions_eq_eval_psParkingPoly`,
   `card_xParkingFunctions_eq_factorial_mul_volume`)**:
   bijection-by-fibers over `parkingFunctions n` via the block-index map, proving
   `|(xParkingFunctions x)| = ∑ a ∈ parkingFunctions n, ∏ r, x (a r)`
   and equating this count with `MvPolynomial.eval x (psParkingPoly n)` and
   `n! * volume.real (pitmanStanleyPolytope x)`.

## Main definitions

* `PaperLib.PitmanStanleyPolytope.IsXParkingFunction`,
  `PaperLib.PitmanStanleyPolytope.xParkingFunctions`,
  `PaperLib.PitmanStanleyPolytope.xParkingFunctionsConstOneEquiv`:
  `x`-parking functions and equivalence with classical parking functions when `x = fun _ ↦ 1`.

## Main results

* `PaperLib.PitmanStanleyPolytope.isXParkingFunction_comp_equiv`,
  `PaperLib.PitmanStanleyPolytope.isXParkingFunction_le_sum`,
  `PaperLib.PitmanStanleyPolytope.isXParkingFunction_iff_prefix_card`,
  `PaperLib.PitmanStanleyPolytope.isXParkingFunction_of_le`,
  `PaperLib.PitmanStanleyPolytope.isXParkingFunction_const_one_iff_isParkingFunction`,
  `PaperLib.PitmanStanleyPolytope.card_xParkingFunctions_const_one`:
  characterizations, monotonicity, and classical specialization of `x`-parking functions.
* `PaperLib.PitmanStanleyPolytope.isUParkingFunction_le_sup`,
  `PaperLib.PitmanStanleyPolytope.one_le_uParkingDiff_of_strictMono`,
  `PaperLib.PitmanStanleyPolytope.isUParkingFunction_iff_isXParkingFunction`,
  `PaperLib.PitmanStanleyPolytope.uParkingFunctions_eq_xParkingFunctions`:
  bridge between `Combinatorics.IsUParkingFunction` / `Combinatorics.uParkingDiff` and
  `x`-parking functions for monotone `u`.
* `PaperLib.PitmanStanleyPolytope.card_xParkingFunctions_eq_sum_parkingFunctions`,
  `PaperLib.PitmanStanleyPolytope.card_xParkingFunctions_eq_eval_psParkingPoly`,
  `PaperLib.PitmanStanleyPolytope.card_xParkingFunctions_eq_factorial_mul_volume`:
  enumeration of `x`-parking functions via `parkingFunctions n`, `psParkingPoly n`, and the
  Pitman–Stanley polytope volume.

## References

* J. Pitman and R. P. Stanley, *A polytope related to empirical distributions, plane trees,
  parking functions, and the associahedron*, Discrete Comput. Geom. 27 (2002), 603–640.
  DOI: 10.1007/s00454-002-2776-6.
* A. G. Konheim and B. Weiss, *An occupancy discipline and applications*, SIAM J. Appl. Math. 14
  (1966), 1266–1274. DOI: 10.1137/0114101.
* D. Foata and J. Riordan, *Mappings of acyclic and parking functions*, Aequationes Math. 10
  (1974), 10–22. DOI: 10.1007/bf01834776.
* R. P. Stanley, *Parking functions and noncrossing partitions*, Electron. J. Combin. 4 (1997),
  no. 2, Research Paper 20. DOI: 10.37236/1335.
* A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
-/

public section

namespace PaperLib.PitmanStanleyPolytope

open Combinatorics

/-! ### Private helpers -/

private theorem card_filter_comp_equiv {n : ℕ} (p : ℕ → Prop) [DecidablePred p]
    (a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ p ((a ∘ σ) i)).card =
      (Finset.univ.filter fun i : Fin n ↦ p (a i)).card := by
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, by simpa using hi, by simp⟩)

private theorem filter_le_eq_singleton_of_zero {n : ℕ} {j : Fin n} (hj : j.1 = 0) :
    Finset.univ.filter (· ≤ j) = {j} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
    Fin.le_def]
  omega

private theorem filter_le_eq_insert_pred {n : ℕ} {j : Fin n} (hj : 0 < j.1) :
    Finset.univ.filter (· ≤ j) =
      insert j (Finset.univ.filter (· ≤ (⟨j.1 - 1, by omega⟩ : Fin n))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
    Fin.le_def]
  omega

private theorem card_filter_le_fin {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i ≤ j).card = j.1 + 1 := by
  rw [← Finset.card_range (j.1 + 1)]
  refine Finset.card_bij (fun i _ ↦ i.1)
    (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) j.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩, rfl⟩)

/-! ### `x`-Parking Functions -/

section XParkingFunctions

/-- A sequence `a : Fin n → ℕ` is an **`x`-parking function** for `x : Fin n → ℕ` if every
coordinate satisfies `1 ≤ a i` and its nondecreasing rearrangement `a ∘ Tuple.sort a` satisfies
`a (Tuple.sort a i) ≤ ∑ j ≤ i, x j` for all `i : Fin n`. -/
@[expose] def IsXParkingFunction {n : ℕ} (x a : Fin n → ℕ) : Prop :=
  (∀ i, 1 ≤ a i) ∧
    ∀ i : Fin n, a (Tuple.sort a i) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), x j

/-- Definitional unfolding of `IsXParkingFunction`. -/
theorem isXParkingFunction_def {n : ℕ} (x a : Fin n → ℕ) :
    IsXParkingFunction x a =
      ((∀ i, 1 ≤ a i) ∧
        ∀ i : Fin n, a (Tuple.sort a i) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), x j) :=
  rfl

/-- Characterization of `IsXParkingFunction`. -/
@[grind =]
theorem isXParkingFunction_iff {n : ℕ} {x a : Fin n → ℕ} :
    IsXParkingFunction x a ↔
      (∀ i, 1 ≤ a i) ∧
        ∀ i : Fin n, a (Tuple.sort a i) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), x j :=
  Iff.rfl

/-- Decidability instance for `IsXParkingFunction`. -/
instance instDecidablePredIsXParkingFunction {n : ℕ} (x : Fin n → ℕ) :
    DecidablePred (@IsXParkingFunction n x) :=
  fun a ↦
    decidable_of_iff
      ((∀ i, 1 ≤ a i) ∧
        ∀ i : Fin n, a (Tuple.sort a i) ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), x j)
      isXParkingFunction_iff.symm

/-- `x`-parking functions are invariant under permuting the indices of `a`. -/
@[simp 1100, grind =]
theorem isXParkingFunction_comp_equiv {n : ℕ} (x a : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    IsXParkingFunction x (a ∘ σ) ↔ IsXParkingFunction x a := by
  have hpos : (∀ i, 1 ≤ (a ∘ σ) i) ↔ ∀ i, 1 ≤ a i :=
    ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have hsort : ∀ i : Fin n, (a ∘ σ) (Tuple.sort (a ∘ σ) i) = a (Tuple.sort a i) :=
    fun i ↦ congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := a) (σ := σ)) i
  simp only [isXParkingFunction_iff, hpos, hsort]

/-- Every entry of an `x`-parking function is bounded above by `∑ j : Fin n, x j`. -/
theorem isXParkingFunction_le_sum {n : ℕ} {x a : Fin n → ℕ}
    (ha : IsXParkingFunction x a) (i : Fin n) :
    a i ≤ ∑ j : Fin n, x j := by
  let k : Fin n := (Tuple.sort a).symm i
  have h1 : a i = a (Tuple.sort a k) := by simp [k]
  have h2 : a (Tuple.sort a k) ≤ ∑ j ∈ Finset.univ.filter (· ≤ k), x j := ha.2 k
  have h3 : ∑ j ∈ Finset.univ.filter (· ≤ k), x j ≤ ∑ j : Fin n, x j :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  exact h1 ▸ h2.trans h3

/-- The finset of all `x`-parking functions of length `n`. -/
@[expose] def xParkingFunctions {n : ℕ} (x : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (∑ j : Fin n, x j)).filter
    (IsXParkingFunction x)

/-- Definitional unfolding of `xParkingFunctions`. -/
theorem xParkingFunctions_def {n : ℕ} (x : Fin n → ℕ) :
    xParkingFunctions x =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.Icc 1 (∑ j : Fin n, x j)).filter
        (IsXParkingFunction x) :=
  rfl

/-- Membership characterization for `xParkingFunctions`. -/
@[simp, grind =]
theorem mem_xParkingFunctions {n : ℕ} {x a : Fin n → ℕ} :
    a ∈ xParkingFunctions x ↔ IsXParkingFunction x a := by
  simp only [xParkingFunctions_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ⟨h.1 i, isXParkingFunction_le_sum h i⟩, h⟩⟩

/-- Prefix-cardinality characterization of `IsXParkingFunction`: `a` is an
`x`-parking function if and only if `1 ≤ a i` for all `i` and at least `j.1 + 1` coordinates
satisfy `a i ≤ ∑ k ≤ j, x k` for every `j : Fin n`. -/
theorem isXParkingFunction_iff_prefix_card {n : ℕ} (x a : Fin n → ℕ) :
    IsXParkingFunction x a ↔
      (∀ i, 1 ≤ a i) ∧
        ∀ j : Fin n,
          j.1 + 1 ≤
            (Finset.univ.filter fun i : Fin n ↦
              a i ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), x k).card := by
  rw [isXParkingFunction_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  have hcard :
      (Finset.univ.filter fun i : Fin n ↦
          (a ∘ Tuple.sort a) i ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), x k).card =
        (Finset.univ.filter fun i : Fin n ↦
          a i ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), x k).card :=
    card_filter_comp_equiv (· ≤ ∑ k ∈ Finset.univ.filter (· ≤ j), x k) a (Tuple.sort a)
  have hlt := Tuple.lt_card_le_iff_apply_le_of_monotone (j := j)
    (a := ∑ k ∈ Finset.univ.filter (· ≤ j), x k) (Tuple.monotone_sort a)
  rw [hcard] at hlt
  exact Iff.trans hlt.symm Nat.succ_le_iff

/-- Decreasing preference entries (while remaining `≥ 1`) and increasing `x` pointwise both
preserve the `x`-parking function property. -/
theorem isXParkingFunction_of_le {n : ℕ} {x x' a b : Fin n → ℕ}
    (ha : IsXParkingFunction x a) (hb : ∀ i, 1 ≤ b i) (hba : b ≤ a)
    (hxx' : ∀ i, x i ≤ x' i) :
    IsXParkingFunction x' b := by
  rw [isXParkingFunction_iff_prefix_card] at ha ⊢
  refine ⟨hb, fun j ↦ (ha.2 j).trans (Finset.card_le_card fun i hi ↦ ?_)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hsum : ∑ k ∈ Finset.univ.filter (· ≤ j), x k ≤
      ∑ k ∈ Finset.univ.filter (· ≤ j), x' k :=
    Finset.sum_le_sum fun k _ ↦ hxx' k
  exact (hba i).trans (hi.trans hsum)

private theorem sum_filter_le_const_one {n : ℕ} (j : Fin n) :
    ∑ _k ∈ Finset.univ.filter (· ≤ j), (1 : ℕ) = j.1 + 1 := by
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_le_fin]

/-- For `x = fun _ ↦ 1`, `a : Fin n → ℕ` is an `x`-parking function if and only if `1 ≤ a i ≤ n`
for all `i` and the zero-indexed shift `fun i ↦ ⟨a i - 1, _⟩` is a classical parking function. -/
theorem isXParkingFunction_const_one_iff_isParkingFunction {n : ℕ} (a : Fin n → ℕ) :
    IsXParkingFunction (fun _ ↦ 1) a ↔
      (∀ i, 1 ≤ a i ∧ a i ≤ n) ∧
        ∃ h : ∀ i, a i - 1 < n, IsParkingFunction fun i ↦ ⟨a i - 1, h i⟩ := by
  constructor
  · intro ha
    have hbound : ∀ i, 1 ≤ a i ∧ a i ≤ n := fun i ↦ by
      refine ⟨ha.1 i, ?_⟩
      simpa using isXParkingFunction_le_sum ha i
    have hlt : ∀ i, a i - 1 < n := fun i ↦ by
      have hi := hbound i
      omega
    refine ⟨hbound, hlt, ?_⟩
    rw [isParkingFunction_iff]
    have hcard := (isXParkingFunction_iff_prefix_card (fun _ ↦ 1) a).mp ha |>.2
    intro j
    refine (hcard j).trans_eq (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_))
    rw [sum_filter_le_const_one j]
    have hi := (hbound i).1
    simp only [Fin.le_def]
    omega
  · rintro ⟨hbound, hlt, hpf⟩
    rw [isXParkingFunction_iff_prefix_card]
    refine ⟨fun i ↦ (hbound i).1, fun j ↦ ?_⟩
    rw [isParkingFunction_iff] at hpf
    refine (hpf j).trans_eq (congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_))
    rw [sum_filter_le_const_one j]
    have hi := (hbound i).1
    simp only [Fin.le_def]
    omega

/-- Explicit bijection between `xParkingFunctions (fun _ : Fin n ↦ 1)` and classical
`parkingFunctions n`, shifting each coordinate by `1`. -/
@[expose] def xParkingFunctionsConstOneEquiv (n : ℕ) :
    {a : Fin n → ℕ // a ∈ xParkingFunctions (fun _ ↦ 1)} ≃
      {b : Fin n → Fin n // b ∈ parkingFunctions n} where
  toFun a :=
    let ha := (isXParkingFunction_const_one_iff_isParkingFunction a.1).mp
      (mem_xParkingFunctions.mp a.2)
    let hlt : ∀ i, a.1 i - 1 < n := fun i ↦ by
      have hi := ha.1 i
      omega
    ⟨fun i ↦ ⟨a.1 i - 1, hlt i⟩, mem_parkingFunctions.mpr (by
      obtain ⟨_, hh⟩ := ha.2
      convert hh)⟩
  invFun b :=
    ⟨fun i ↦ (b.1 i).1 + 1, by
      rw [mem_xParkingFunctions, isXParkingFunction_const_one_iff_isParkingFunction]
      refine ⟨fun i ↦ ⟨by omega, (b.1 i).2⟩, fun i ↦ by simp, ?_⟩
      simpa using mem_parkingFunctions.mp b.2⟩
  left_inv a := by
    ext i
    have ha : 1 ≤ a.1 i := (mem_xParkingFunctions.mp a.2).1 i
    dsimp only
    omega
  right_inv b := by
    ext i
    dsimp only
    simp

/-- Forward coordinate formula for `xParkingFunctionsConstOneEquiv`. -/
@[simp]
theorem xParkingFunctionsConstOneEquiv_apply_coe (n : ℕ)
    (a : {a : Fin n → ℕ // a ∈ xParkingFunctions (fun _ ↦ 1)}) (i : Fin n) :
    (((xParkingFunctionsConstOneEquiv n a : Fin n → Fin n) i) : ℕ) = a.1 i - 1 :=
  rfl

/-- Inverse coordinate formula for `xParkingFunctionsConstOneEquiv`. -/
@[simp]
theorem xParkingFunctionsConstOneEquiv_symm_apply_coe (n : ℕ)
    (b : {b : Fin n → Fin n // b ∈ parkingFunctions n}) (i : Fin n) :
    ((xParkingFunctionsConstOneEquiv n).symm b : Fin n → ℕ) i = (b.1 i).1 + 1 :=
  rfl

/-- When `x = fun _ ↦ 1`, the number of `x`-parking functions of length `n` equals
`(n + 1) ^ (n - 1)`. -/
theorem card_xParkingFunctions_const_one (n : ℕ) :
    (xParkingFunctions (fun _ : Fin n ↦ 1)).card = (n + 1) ^ (n - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (xParkingFunctionsConstOneEquiv n),
    Fintype.card_coe, card_parkingFunctions]

end XParkingFunctions

/-! ### Bridge to `u`-Parking Functions -/

section UParkingFunctions

/-- Every entry of a `u`-parking function is bounded above by `Finset.sup Finset.univ u`. -/
theorem isUParkingFunction_le_sup {n : ℕ} {u a : Fin n → ℕ}
    (ha : IsUParkingFunction u a) (i : Fin n) :
    a i ≤ Finset.sup Finset.univ u := by
  let k : Fin n := (Tuple.sort a).symm i
  have h1 : a i = (a ∘ Tuple.sort a) k := by simp [k]
  have h2 : (a ∘ Tuple.sort a) k ≤ u k := (isUParkingFunction_iff.mp ha).2 k
  have h3 : u k ≤ Finset.sup Finset.univ u := Finset.le_sup (Finset.mem_univ k)
  exact h1 ▸ h2.trans h3

/-- When `u : Fin n → ℕ` is strictly monotone and satisfies `1 ≤ u i` for all `i`, every entry
of `Combinatorics.uParkingDiff u` is at least `1`. -/
theorem one_le_uParkingDiff_of_strictMono {n : ℕ} {u : Fin n → ℕ}
    (hu : StrictMono u) (hpos : ∀ i, 1 ≤ u i) (i : Fin n) :
    1 ≤ uParkingDiff u i := by
  rw [uParkingDiff_def]
  dsimp only
  split_ifs with h0
  · exact hpos i
  · have hlt : (⟨i.1 - 1, by omega⟩ : Fin n) < i := by
      simp only [Fin.lt_def]
      omega
    have hu_lt := hu hlt
    omega

/-- When `u : Fin n → ℕ` is monotone, `u`-parking functions coincide with
`(uParkingDiff u)`-parking functions. -/
theorem isUParkingFunction_iff_isXParkingFunction {n : ℕ} {u a : Fin n → ℕ}
    (hu : Monotone u) :
    IsUParkingFunction u a ↔ IsXParkingFunction (uParkingDiff u) a := by
  simp only [isUParkingFunction_iff, isXParkingFunction_iff,
    sum_uParkingDiff_filter_le hu, Function.comp_apply]

/-- When `u : Fin n → ℕ` is monotone,
`uParkingFunctions u = xParkingFunctions (uParkingDiff u)`. -/
theorem uParkingFunctions_eq_xParkingFunctions {n : ℕ} {u : Fin n → ℕ} (hu : Monotone u) :
    uParkingFunctions u = xParkingFunctions (uParkingDiff u) := by
  ext a
  rw [mem_uParkingFunctions, mem_xParkingFunctions, isUParkingFunction_iff_isXParkingFunction hu]

end UParkingFunctions

/-! ### Enumeration of `x`-Parking Functions -/

section Enumeration

private def blockIdx {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (m : ℕ) : Fin n :=
  if h : (Finset.univ.filter fun j : Fin n ↦
      m ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i).Nonempty
  then (Finset.univ.filter fun j : Fin n ↦
      m ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i).min' h
  else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

private theorem blockIdx_filter_nonempty {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) {m : ℕ}
    (hm : m ≤ ∑ i : Fin n, x i) :
    (Finset.univ.filter fun j : Fin n ↦
      m ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i).Nonempty := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  refine ⟨last, Finset.mem_filter.mpr ⟨Finset.mem_univ last, ?_⟩⟩
  have huniv : Finset.univ.filter (· ≤ last) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, last, iff_true]
    omega
  rwa [huniv]

private theorem blockIdx_le_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) {m : ℕ}
    (hm : m ≤ ∑ i : Fin n, x i) (j : Fin n) :
    blockIdx hn x m ≤ j ↔ m ≤ ∑ i ∈ Finset.univ.filter (· ≤ j), x i := by
  have hne := blockIdx_filter_nonempty hn x hm
  have hdef : blockIdx hn x m = (Finset.univ.filter fun k : Fin n ↦
      m ≤ ∑ i ∈ Finset.univ.filter (· ≤ k), x i).min' hne := by
    simp [blockIdx, hne]
  rw [hdef]
  constructor
  · intro hle
    have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hsub : Finset.univ.filter (· ≤ (Finset.univ.filter fun k : Fin n ↦
        m ≤ ∑ i ∈ Finset.univ.filter (· ≤ k), x i).min' hne) ⊆
        Finset.univ.filter (· ≤ j) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hle
    exact hmem.trans (Finset.sum_le_sum_of_subset hsub)
  · intro hmj
    exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmj⟩)

private theorem card_filter_Icc_blockIdx_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ) (j : Fin n) :
    ((Finset.Icc 1 (∑ i : Fin n, x i)).filter fun m ↦ blockIdx hn x m = j).card = x j := by
  let S := ∑ i : Fin n, x i
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · have hflt : (Finset.Icc 1 S).filter (fun m ↦ blockIdx hn x m = j) = Finset.Icc 1 (x j) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hmS⟩, hbj⟩
        have hle : blockIdx hn x m ≤ j := le_of_eq hbj
        rw [blockIdx_le_iff hn x hmS j, filter_le_eq_singleton_of_zero hj0,
          Finset.sum_singleton] at hle
        exact ⟨hm1, hle⟩
      · rintro ⟨hm1, hmx⟩
        have hsum : x j ≤ S := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        have hmS : m ≤ S := hmx.trans hsum
        refine ⟨⟨hm1, hmS⟩, ?_⟩
        have hle : blockIdx hn x m ≤ j := by
          rw [blockIdx_le_iff hn x hmS j, filter_le_eq_singleton_of_zero hj0, Finset.sum_singleton]
          exact hmx
        exact Fin.ext (by simp only [Fin.le_def] at hle; omega)
    rw [hflt, Nat.card_Icc]
    omega
  · let j' : Fin n := ⟨j.1 - 1, by omega⟩
    let A := ∑ i ∈ Finset.univ.filter (· ≤ j'), x i
    have hjnot : j ∉ Finset.univ.filter (· ≤ j') := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def, j']
      omega
    have hB : ∑ i ∈ Finset.univ.filter (· ≤ j), x i = A + x j := by
      rw [filter_le_eq_insert_pred hjpos, Finset.sum_insert hjnot, add_comm]
    have hBS : A + x j ≤ S := by
      rw [← hB]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hflt : (Finset.Icc 1 S).filter (fun m ↦ blockIdx hn x m = j) =
        Finset.Ioc A (A + x j) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨_, hmS⟩, hbj⟩
        have hle : blockIdx hn x m ≤ j := le_of_eq hbj
        have hnotle : ¬ blockIdx hn x m ≤ j' := by
          rw [hbj]
          simp only [not_le, Fin.lt_def, j']
          omega
        rw [blockIdx_le_iff hn x hmS j, hB] at hle
        rw [blockIdx_le_iff hn x hmS j', not_le] at hnotle
        exact ⟨hnotle, hle⟩
      · rintro ⟨hAm, hmB⟩
        have hm1 : 1 ≤ m := by omega
        have hmS : m ≤ S := hmB.trans hBS
        refine ⟨⟨hm1, hmS⟩, ?_⟩
        have hle : blockIdx hn x m ≤ j := by
          rw [blockIdx_le_iff hn x hmS j, hB]
          exact hmB
        have hnotle : ¬ blockIdx hn x m ≤ j' := by
          rw [blockIdx_le_iff hn x hmS j', not_le]
          exact hAm
        simp only [Fin.le_def, not_le, j'] at hle hnotle
        exact Fin.ext (by omega)
    rw [hflt, Nat.card_Ioc, Nat.add_sub_cancel_left]

private theorem isXParkingFunction_iff_isParkingFunction_blockIdx {n : ℕ} (hn : 0 < n)
    {x b : Fin n → ℕ} (hb : ∀ r, 1 ≤ b r ∧ b r ≤ ∑ i : Fin n, x i) :
    IsXParkingFunction x b ↔ IsParkingFunction fun r ↦ blockIdx hn x (b r) := by
  rw [isXParkingFunction_iff_prefix_card, isParkingFunction_iff]
  refine and_iff_right (fun r ↦ (hb r).1) |>.trans (forall_congr' fun j ↦ ?_)
  refine iff_of_eq (congrArg (j.1 + 1 ≤ ·)
    (congrArg Finset.card (Finset.filter_congr fun r _ ↦ ?_)))
  exact (blockIdx_le_iff hn x (hb r).2 j).symm

/-- **Combinatorial enumeration of `x`-parking functions**: the cardinality of
`xParkingFunctions x` equals `∑ a ∈ parkingFunctions n, ∏ r, x (a r)`. -/
theorem card_xParkingFunctions_eq_sum_parkingFunctions {n : ℕ} (x : Fin n → ℕ) :
    (xParkingFunctions x).card = ∑ a ∈ parkingFunctions n, ∏ r : Fin n, x (a r) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : xParkingFunctions x = {Fin.elim0} := by
      ext a
      simp only [mem_xParkingFunctions, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    have hp0 : parkingFunctions 0 = {Fin.elim0} := by
      ext a
      simp only [mem_parkingFunctions, isParkingFunction_iff, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
    rw [hx0, hp0]
    simp
  · let S := ∑ i : Fin n, x i
    let Φ : (Fin n → ℕ) → (Fin n → Fin n) := fun b r ↦ blockIdx hn x (b r)
    have hmaps : ∀ b ∈ xParkingFunctions x, Φ b ∈ parkingFunctions n := by
      intro b hb
      rw [mem_xParkingFunctions] at hb
      rw [mem_parkingFunctions]
      exact (isXParkingFunction_iff_isParkingFunction_blockIdx hn
        fun r ↦ ⟨hb.1 r, isXParkingFunction_le_sum hb r⟩).mp hb
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hfib : (xParkingFunctions x).filter (fun b ↦ Φ b = a) =
        Fintype.piFinset fun r : Fin n ↦
          (Finset.Icc 1 S).filter fun m ↦ blockIdx hn x m = a r := by
      ext b
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, mem_xParkingFunctions]
      constructor
      · rintro ⟨hb, hba⟩
        intro r
        refine ⟨⟨hb.1 r, isXParkingFunction_le_sum hb r⟩, ?_⟩
        exact congrFun hba r
      · intro hb
        have hbound : ∀ r, 1 ≤ b r ∧ b r ≤ S := fun r ↦ (hb r).1
        have hba : Φ b = a := funext fun r ↦ (hb r).2
        have hpf : IsParkingFunction fun r ↦ blockIdx hn x (b r) := by
          change IsParkingFunction (Φ b)
          rw [hba]
          exact mem_parkingFunctions.mp ha
        exact ⟨(isXParkingFunction_iff_isParkingFunction_blockIdx hn hbound).mpr hpf, hba⟩
    rw [hfib, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun r _ ↦ card_filter_Icc_blockIdx_eq hn x (a r)

/-- **Polynomial evaluation identity for `x`-parking functions**:
`(xParkingFunctions x).card = MvPolynomial.eval x (psParkingPoly n)`. -/
theorem card_xParkingFunctions_eq_eval_psParkingPoly {n : ℕ} (x : Fin n → ℕ) :
    (xParkingFunctions x).card = MvPolynomial.eval x (psParkingPoly n) := by
  rw [card_xParkingFunctions_eq_sum_parkingFunctions, eval_psParkingPoly]

/-- **Pitman–Stanley volume enumeration of `x`-parking functions**:
`(xParkingFunctions x).card = n! * volume.real (pitmanStanleyPolytope x)`. -/
theorem card_xParkingFunctions_eq_factorial_mul_volume {n : ℕ} (x : Fin n → ℕ) :
    ((xParkingFunctions x).card : ℝ) =
      (n.factorial : ℝ) * MeasureTheory.volume.real (pitmanStanleyPolytope fun i ↦ (x i : ℝ)) := by
  rw [card_xParkingFunctions_eq_sum_parkingFunctions,
    sum_parkingFunctions_prod_nat_eq_factorial_mul_volume]

private theorem parkingFunctions_two_eq :
    parkingFunctions 2 =
      { (![0, 0] : Fin 2 → Fin 2), (![0, 1] : Fin 2 → Fin 2),
        (![1, 0] : Fin 2 → Fin 2) } := by
  ext a
  rw [mem_parkingFunctions, isParkingFunction_iff]
  have hdec : ∀ a : Fin 2 → Fin 2,
      (∀ j : Fin 2, j.1 + 1 ≤ (Finset.univ.filter fun i : Fin 2 ↦ a i ≤ j).card) ↔
        a ∈ ({ (![0, 0] : Fin 2 → Fin 2), (![0, 1] : Fin 2 → Fin 2),
          (![1, 0] : Fin 2 → Fin 2) } : Finset (Fin 2 → Fin 2)) := by
    decide
  exact hdec a

example : (xParkingFunctions (![1, 2] : Fin 2 → ℕ)).card = 5 := by
  rw [card_xParkingFunctions_eq_sum_parkingFunctions, parkingFunctions_two_eq]
  decide

example : (![1, 3] : Fin 2 → ℕ) ∈ xParkingFunctions (![1, 2] : Fin 2 → ℕ) := by
  rw [mem_xParkingFunctions, isXParkingFunction_iff_prefix_card]
  decide

example : (![2, 2] : Fin 2 → ℕ) ∉ xParkingFunctions (![1, 2] : Fin 2 → ℕ) := by
  rw [mem_xParkingFunctions, isXParkingFunction_iff_prefix_card]
  decide

example : uParkingDiff (![2, 2] : Fin 2 → ℕ) 1 = 0 := by
  rw [uParkingDiff_def]
  decide

example : (uParkingFunctions (![2, 2] : Fin 2 → ℕ)).card = 4 := by
  have hmono : Monotone (![2, 2] : Fin 2 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [uParkingFunctions_eq_xParkingFunctions hmono, card_xParkingFunctions_eq_sum_parkingFunctions,
    parkingFunctions_two_eq, uParkingDiff_def]
  decide

end Enumeration

end PaperLib.PitmanStanleyPolytope
