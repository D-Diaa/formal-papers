module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Subset-Element Incidence Matrices and Kernel Lattices

Given a finite type `α` and a subset size `k : ℕ`, the subset-element incidence matrix
`Matrix.subsetIncidence R k α` has rows indexed by `Set.powersetCard α k` and columns indexed
by `α`, with `(I, j)`-entry `1` when `j ∈ (I : Finset α)` and `0` otherwise. Over `ℤ`, its left
kernel
`Matrix.subsetIncidenceLeftKer k α := LinearMap.ker (Matrix.subsetIncidence ℤ k α)ᵀ.mulVecLin`
governs invariant Laurent monomials under diagonal torus scaling on the Grassmannian
$\mathrm{Gr}(k, |\alpha|)$, and corresponds to the $t = 1$ inclusion matrix in Wilson's diagonal
form theory.

## Main declarations

- `Matrix.subsetIncidence`, `Matrix.subsetIncidence_def`, `Matrix.subsetIncidence_apply`,
  `Matrix.subsetIncidence_map`, `Matrix.subsetIncidence_map_intCast`,
  `Matrix.subsetIncidence_one_singleton_apply`, `Matrix.subsetIncidence_card_apply`,
  `Matrix.subsetIncidenceLeftKer`, `Matrix.subsetIncidenceLeftKer_def`,
  `Matrix.mem_subsetIncidenceLeftKer_iff`, `Matrix.mem_subsetIncidenceLeftKer_iff_sum_filter`:
  the subset-element incidence matrix, base-change rules, and integral left kernel lattice.
- `Matrix.rank_subsetIncidence_zero`, `Matrix.rank_subsetIncidence_eq_zero_of_lt`,
  `Matrix.rank_subsetIncidence_card`, `Matrix.rank_subsetIncidence_of_eq_card`,
  `Matrix.rank_subsetIncidence_of_lt`, `Matrix.rank_subsetIncidence_eq`,
  `Matrix.rank_subsetIncidence_eq_rat`: exact rank formulas over characteristic-zero fields.
- `Matrix.instModuleFreeRangeSubsetIncidence`, `Matrix.instModuleFiniteRangeSubsetIncidence`,
  `Matrix.instModuleFreeSubsetIncidenceLeftKer`, `Matrix.instModuleFiniteSubsetIncidenceLeftKer`,
  `Matrix.finrank_range_subsetIncidence_transpose`, `Matrix.finrank_subsetIncidenceLeftKer`,
  `Matrix.finrank_subsetIncidenceLeftKer_of_lt`: integral freeness, finite generation, and ranks.
- `Matrix.sum_eq_zero_of_mem_subsetIncidenceLeftKer`, `Matrix.exchangeVector` (with `_def`,
  `_apply`, and kernel membership characterizations): sum-zero law and exchange vectors.
- `Matrix.fin4PairEquiv`, `Matrix.witness24Vec1`, `Matrix.witness24Vec2`, `Matrix.witness24Basis`,
  `Matrix.subsetIncidenceLeftKer_one_eq_bot`, `Matrix.subsetIncidenceLeftKer_card_eq_bot`, and
  `(4, 2)`, `(3, 1)`, `(3, 3)` witnesses: explicit `ℤ`-basis and concrete evaluations.
-/

public section

namespace Matrix

/-! ### Incidence matrix and integral left kernel -/

section Defs

/-- The subset-element incidence matrix `W_{k, α}` over `R`, whose `(I, j)`-entry is `1` if
`j ∈ (I : Finset α)` and `0` otherwise. -/
def subsetIncidence (R : Type*) [Zero R] [One R] (k : ℕ) (α : Type*) [DecidableEq α] :
    Matrix (Set.powersetCard α k) α R :=
  Matrix.of fun (I : Set.powersetCard α k) (j : α) ↦ if j ∈ (I : Finset α) then 1 else 0

/-- Definitional equation for `Matrix.subsetIncidence`. -/
theorem subsetIncidence_def (R : Type*) [Zero R] [One R] (k : ℕ) (α : Type*) [DecidableEq α] :
    subsetIncidence R k α =
      Matrix.of fun (I : Set.powersetCard α k) (j : α) ↦ if j ∈ (I : Finset α) then 1 else 0 := by
  rfl

/-- Entrywise evaluation formula for `Matrix.subsetIncidence`. -/
@[simp, grind =]
theorem subsetIncidence_apply {R : Type*} [Zero R] [One R] {k : ℕ} {α : Type*} [DecidableEq α]
    (I : Set.powersetCard α k) (j : α) :
    subsetIncidence R k α I j = if j ∈ (I : Finset α) then 1 else 0 := by
  rfl

/-- Base-change compatibility for `Matrix.subsetIncidence` under any ring homomorphism. -/
@[simp]
theorem subsetIncidence_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ)
    (α : Type*) [DecidableEq α] :
    (subsetIncidence R k α).map φ = subsetIncidence S k α := by
  ext I j
  by_cases hj : j ∈ (I : Finset α) <;> simp [hj]

/-- Integer-cast base change for `Matrix.subsetIncidence`. -/
theorem subsetIncidence_map_intCast {R : Type*} [Ring R] (k : ℕ) (α : Type*) [DecidableEq α] :
    (subsetIncidence ℤ k α).map (Int.cast : ℤ → R) = subsetIncidence R k α :=
  subsetIncidence_map (Int.castRingHom R) k α

/-- At `k = 1`, evaluating `Matrix.subsetIncidence` on singleton `{i}` recovers the identity
matrix entry `(1 : Matrix α α R) i j`. -/
theorem subsetIncidence_one_singleton_apply {R : Type*} [Zero R] [One R] {α : Type*}
    [DecidableEq α] (i j : α) :
    subsetIncidence R 1 α ⟨{i}, Set.powersetCard.mem_iff.mpr (Finset.card_singleton i)⟩ j =
      (1 : Matrix α α R) i j := by
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, eq_comm]

/-- Entrywise `subsetIncidence` at `k = Fintype.card α` is identically `1`. -/
theorem subsetIncidence_card_apply {R : Type*} [Zero R] [One R] {α : Type*} [Fintype α]
    [DecidableEq α] (I : Set.powersetCard α (Fintype.card α)) (j : α) :
    subsetIncidence R (Fintype.card α) α I j = 1 := by
  have hI : (I : Finset α) = Finset.univ := Finset.eq_univ_of_card _ I.2
  simp [hI]

/-- The integral left kernel `ker ((Matrix.subsetIncidence ℤ k α)ᵀ.mulVecLin)` of the
subset-element incidence matrix. -/
def subsetIncidenceLeftKer (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Submodule ℤ (Set.powersetCard α k → ℤ) :=
  LinearMap.ker (subsetIncidence ℤ k α)ᵀ.mulVecLin

/-- Definitional equation for `Matrix.subsetIncidenceLeftKer`. -/
theorem subsetIncidenceLeftKer_def (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    subsetIncidenceLeftKer k α = LinearMap.ker (subsetIncidence ℤ k α)ᵀ.mulVecLin := by
  rfl

/-- Membership characterization for `Matrix.subsetIncidenceLeftKer` as vanishing elementwise
sums. -/
@[simp, grind =]
theorem mem_subsetIncidenceLeftKer_iff {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {v : Set.powersetCard α k → ℤ} :
    v ∈ subsetIncidenceLeftKer k α ↔
      ∀ j : α, (∑ I : Set.powersetCard α k, if j ∈ (I : Finset α) then v I else 0) = 0 := by
  rw [subsetIncidenceLeftKer_def, LinearMap.mem_ker, mulVecLin_apply, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp [mulVec, dotProduct, ite_mul]

/-- Filtered-sum characterization of `Matrix.subsetIncidenceLeftKer`. -/
theorem mem_subsetIncidenceLeftKer_iff_sum_filter {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {v : Set.powersetCard α k → ℤ} :
    v ∈ subsetIncidenceLeftKer k α ↔
      ∀ j : α,
        (∑ I ∈ Finset.univ.filter (fun I : Set.powersetCard α k ↦ j ∈ (I : Finset α)), v I) =
          0 := by
  rw [mem_subsetIncidenceLeftKer_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Finset.sum_filter]

end Defs

/-! ### Rank over characteristic-zero fields -/

section Rank

private lemma sum_subsetIncidence_row {R : Type*} [CommSemiring R] {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hk : 1 ≤ k) (j : α) :
    (∑ I : Set.powersetCard α k, (subsetIncidence R k α).row I) j =
      (Nat.choose (Fintype.card α - 1) (k - 1) : R) := by
  rw [Finset.sum_apply]
  have hsum : (∑ I : Set.powersetCard α k, (subsetIncidence R k α).row I j) =
      ((Finset.univ.filter fun I : Set.powersetCard α k ↦ j ∈ (I : Finset α)).card : R) := by
    simp [Finset.sum_boole]
  rw [hsum]
  congr 1
  have hcard :
      (Finset.univ.filter fun I : Set.powersetCard α k ↦ j ∈ (I : Finset α)).card =
        (((Finset.univ : Finset α).powersetCard k).filter ({j} ⊆ ·)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨I, hI⟩ ↦ ⟨I.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hI).2⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨⟨s, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.singleton_subset_iff.mp (Finset.mem_filter.mp hs).2⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard, Finset.card_filter_powersetCard_subset {j} Finset.univ k (Finset.subset_univ _)
    (by simpa using hk)]
  simp [Finset.card_univ]

/-- When `k = 0`, `Matrix.subsetIncidence K 0 α` is the zero matrix and has rank `0`. -/
theorem rank_subsetIncidence_zero (K : Type*) [Field K] (α : Type*) [Fintype α] [DecidableEq α] :
    (subsetIncidence K 0 α).rank = 0 := by
  have hzero : subsetIncidence K 0 α = 0 := by
    ext I j
    have hI : (I : Finset α) = ∅ := Finset.card_eq_zero.mp I.2
    simp [hI]
  rw [hzero, Matrix.rank_zero]

/-- When `k > Fintype.card α`, `Set.powersetCard α k` is empty and `Matrix.subsetIncidence K k α`
has rank `0`. -/
theorem rank_subsetIncidence_eq_zero_of_lt (K : Type*) [Field K] {k : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (hk : Fintype.card α < k) :
    (subsetIncidence K k α).rank = 0 := by
  have hempty : IsEmpty (Set.powersetCard α k) :=
    not_nonempty_iff.mp ((Set.powersetCard.nonempty_iff).not.mpr hk.not_ge)
  have hzero : subsetIncidence K k α = 0 := by
    ext I
    exact hempty.elim I
  rw [hzero, Matrix.rank_zero]

/-- When `k = Fintype.card α` and `1 ≤ Fintype.card α`, `Matrix.subsetIncidence K k α` has a
unique nonzero all-ones row and therefore rank `1`. -/
theorem rank_subsetIncidence_card (K : Type*) [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) :
    (subsetIncidence K (Fintype.card α) α).rank = 1 := by
  let I₀ : Set.powersetCard α (Fintype.card α) := ⟨Finset.univ, Finset.card_univ⟩
  have hrange : Set.range (subsetIncidence K (Fintype.card α) α).row = {fun _ : α ↦ (1 : K)} := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨I, rfl⟩
      simp only [Set.mem_singleton_iff]
      ext j
      rw [row_apply, subsetIncidence_card_apply]
    · rintro rfl
      refine ⟨I₀, ?_⟩
      ext j
      rw [row_apply, subsetIncidence_card_apply]
  have hne : (fun _ : α ↦ (1 : K)) ≠ 0 := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hα
    intro h
    exact one_ne_zero (congrFun h j)
  rw [Matrix.rank_eq_finrank_span_row, hrange, finrank_span_singleton hne]

/-- When `k = Fintype.card α` and `1 ≤ Fintype.card α`, `Matrix.subsetIncidence K k α` has
rank `1`. -/
theorem rank_subsetIncidence_of_eq_card (K : Type*) [Field K] {k : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (hk : k = Fintype.card α) (hα : 1 ≤ Fintype.card α) :
    (subsetIncidence K k α).rank = 1 := by
  subst hk
  exact rank_subsetIncidence_card K hα

/-- When `1 ≤ k` and `k < Fintype.card α`, the rows of `Matrix.subsetIncidence K k α` span
`α → K` over any characteristic-zero field `K`, so its rank equals `Fintype.card α`. -/
theorem rank_subsetIncidence_of_lt (K : Type*) [Field K] [CharZero K] {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card α) :
    (subsetIncidence K k α).rank = Fintype.card α := by
  let A := subsetIncidence K k α
  let W : Submodule K (α → K) := Submodule.span K (Set.range A.row)
  have hdiff : ∀ a b : α, Pi.single a (1 : K) - Pi.single b (1 : K) ∈ W := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp
    · have hcard : k - 1 ≤ (Finset.univ.erase a |>.erase b).card := by
        have ha : a ∈ (Finset.univ : Finset α) := Finset.mem_univ a
        have hb : b ∈ (Finset.univ : Finset α).erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, Finset.card_univ]
        omega
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
      have haS : a ∉ S := fun ha ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (hSsub ha)).2).1 rfl
      have hbS : b ∉ S := fun hb ↦ (Finset.mem_erase.mp (hSsub hb)).1 rfl
      let Ia : Set.powersetCard α k := ⟨insert a S, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem haS, hScard]
        omega⟩
      let Ib : Set.powersetCard α k := ⟨insert b S, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hbS, hScard]
        omega⟩
      have hrow : A.row Ia - A.row Ib = Pi.single a (1 : K) - Pi.single b (1 : K) := by
        ext j
        simp only [Pi.sub_apply, row_apply, A, subsetIncidence_apply, Ia, Ib, Finset.mem_insert]
        by_cases hja : j = a
        · subst hja
          simp [hab, haS]
        · by_cases hjb : j = b
          · subst hjb
            simp [hja, hbS]
          · simp [hja, hjb]
      rw [← hrow]
      exact W.sub_mem (Submodule.subset_span ⟨Ia, rfl⟩) (Submodule.subset_span ⟨Ib, rfl⟩)
  have hsum_mem : (∑ I : Set.powersetCard α k, A.row I) ∈ W :=
    W.sum_mem fun I _ ↦ Submodule.subset_span ⟨I, rfl⟩
  have hsum_eq : (∑ I : Set.powersetCard α k, A.row I) =
      (Nat.choose (Fintype.card α - 1) (k - 1) : K) • fun _ : α ↦ (1 : K) := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
    exact sum_subsetIncidence_row (R := K) hk₁ j
  have hchoose_pos : 0 < Nat.choose (Fintype.card α - 1) (k - 1) :=
    Nat.choose_pos (by omega)
  have hchoose_ne : (Nat.choose (Fintype.card α - 1) (k - 1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr hchoose_pos.ne'
  have hconst : (fun _ : α ↦ (1 : K)) ∈ W := by
    have hsmul := W.smul_mem ((Nat.choose (Fintype.card α - 1) (k - 1) : K)⁻¹)
      (hsum_eq ▸ hsum_mem)
    rwa [smul_smul, inv_mul_cancel₀ hchoose_ne, one_smul] at hsmul
  have hsingle : ∀ a : α, Pi.single a (1 : K) ∈ W := by
    intro a
    have hcomb : (fun _ : α ↦ (1 : K)) + ∑ b : α, (Pi.single a (1 : K) - Pi.single b (1 : K)) ∈ W :=
      W.add_mem hconst (W.sum_mem fun b _ ↦ hdiff a b)
    have hcomb_eq : (fun _ : α ↦ (1 : K)) + ∑ b : α, (Pi.single a (1 : K) - Pi.single b (1 : K)) =
        (Fintype.card α : K) • Pi.single a (1 : K) := by
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [Finset.mem_univ]
    have hn_ne : (Fintype.card α : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsmul := W.smul_mem (Fintype.card α : K)⁻¹ (hcomb_eq ▸ hcomb)
    rwa [smul_smul, inv_mul_cancel₀ hn_ne, one_smul] at hsmul
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ a : α, v a • Pi.single a (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact W.sum_mem fun a _ ↦ W.smul_mem (v a) (hsingle a)
  rw [Matrix.rank_eq_finrank_span_row]
  change Module.finrank K W = Fintype.card α
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card]

/-- Unified rank formula for `Matrix.subsetIncidence K k α` over any characteristic-zero field
`K`. -/
theorem rank_subsetIncidence_eq (K : Type*) [Field K] [CharZero K] (k : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] :
    (subsetIncidence K k α).rank =
      if k = 0 then 0
      else if k < Fintype.card α then Fintype.card α
      else if k = Fintype.card α then 1
      else 0 := by
  split_ifs with hk0 hklt hkeq
  · subst hk0
    exact rank_subsetIncidence_zero K α
  · exact rank_subsetIncidence_of_lt K (Nat.pos_of_ne_zero hk0) hklt
  · subst hkeq
    exact rank_subsetIncidence_card K (Nat.pos_of_ne_zero hk0)
  · exact rank_subsetIncidence_eq_zero_of_lt K (by omega)

/-- The rank of `Matrix.subsetIncidence K k α` over any characteristic-zero field `K` equals its
rank over `ℚ`. -/
theorem rank_subsetIncidence_eq_rat (K : Type*) [Field K] [CharZero K] (k : ℕ) (α : Type*)
    [Fintype α] [DecidableEq α] :
    (subsetIncidence K k α).rank = (subsetIncidence ℚ k α).rank := by
  rw [rank_subsetIncidence_eq K, rank_subsetIncidence_eq ℚ]

end Rank

/-! ### Integral freeness, finite generation, and kernel rank -/

section IntegralStructure

/-- The image of `(Matrix.subsetIncidence ℤ k α)ᵀ.mulVecLin` is a free `ℤ`-module. -/
instance instModuleFreeRangeSubsetIncidence (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.Free ℤ (LinearMap.range (subsetIncidence ℤ k α)ᵀ.mulVecLin) :=
  Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ α) _).2

/-- The image of `(Matrix.subsetIncidence ℤ k α)ᵀ.mulVecLin` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteRangeSubsetIncidence (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.Finite ℤ (LinearMap.range (subsetIncidence ℤ k α)ᵀ.mulVecLin) :=
  Module.Finite.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ α) _).2

/-- The integral left kernel `Matrix.subsetIncidenceLeftKer k α` is a free `ℤ`-module. -/
instance instModuleFreeSubsetIncidenceLeftKer (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.Free ℤ (subsetIncidenceLeftKer k α) :=
  Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ (Set.powersetCard α k)) _).2

/-- The integral left kernel `Matrix.subsetIncidenceLeftKer k α` is a finitely generated
`ℤ`-module. -/
instance instModuleFiniteSubsetIncidenceLeftKer (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.Finite ℤ (subsetIncidenceLeftKer k α) :=
  Module.Finite.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ (Set.powersetCard α k)) _).2

/-- The `ℤ`-rank of `LinearMap.range (Matrix.subsetIncidence ℤ k α)ᵀ.mulVecLin` equals the
rational rank `(Matrix.subsetIncidence ℚ k α).rank`. -/
theorem finrank_range_subsetIncidence_transpose (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.finrank ℤ (LinearMap.range (subsetIncidence ℤ k α)ᵀ.mulVecLin) =
      (subsetIncidence ℚ k α).rank := by
  let ι : (α → ℤ) →ₗ[ℤ] (α → ℚ) :=
    { toFun := fun v j ↦ (v j : ℚ)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c v ↦ by ext j; simp }
  have hι : Function.Injective ι := by
    intro u v h
    ext j
    exact Int.cast_injective (congrFun h j)
  have hrange : LinearMap.range (subsetIncidence ℤ k α)ᵀ.mulVecLin =
      Submodule.span ℤ (Set.range (subsetIncidence ℤ k α).row) := by
    rw [Matrix.range_mulVecLin, col_transpose]
  have hrow : (fun I : Set.powersetCard α k ↦ ι ((subsetIncidence ℤ k α).row I)) =
      (subsetIncidence ℚ k α).row := by
    ext I j
    change ((subsetIncidence ℤ k α).row I j : ℚ) = (subsetIncidence ℚ k α).row I j
    by_cases hj : j ∈ (I : Finset α) <;> simp [hj]
  have hmap : Submodule.map ι (Submodule.span ℤ (Set.range (subsetIncidence ℤ k α).row)) =
      Submodule.span ℤ (Set.range (subsetIncidence ℚ k α).row) := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact congrArg (Submodule.span ℤ) (congrArg Set.range hrow)
  have hfin : Module.Finite ℤ (Submodule.span ℤ (Set.range (subsetIncidence ℚ k α).row)) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range _)
  rw [hrange, (Submodule.equivMapOfInjective ι hι _).finrank_eq, hmap,
    ← Submodule.finrank_span_eq_finrank_span ℤ ℚ (Set.range (subsetIncidence ℚ k α).row),
    ← Matrix.rank_eq_finrank_span_row]

/-- The `ℤ`-rank of `Matrix.subsetIncidenceLeftKer k α` equals
`Nat.choose (Fintype.card α) k - (Matrix.subsetIncidence ℚ k α).rank`. -/
theorem finrank_subsetIncidenceLeftKer (k : ℕ) (α : Type*) [Fintype α] [DecidableEq α] :
    Module.finrank ℤ (subsetIncidenceLeftKer k α) =
      Nat.choose (Fintype.card α) k - (subsetIncidence ℚ k α).rank := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (subsetIncidence ℤ k α)ᵀ.mulVecLin
  have hcard : Fintype.card (Set.powersetCard α k) = Nat.choose (Fintype.card α) k := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  rw [finrank_range_subsetIncidence_transpose, ← subsetIncidenceLeftKer_def,
    Module.finrank_fintype_fun_eq_card, hcard] at hnull
  omega

/-- When `1 ≤ k` and `k < Fintype.card α`, the `ℤ`-rank of `Matrix.subsetIncidenceLeftKer k α`
equals `Nat.choose (Fintype.card α) k - Fintype.card α`. -/
theorem finrank_subsetIncidenceLeftKer_of_lt {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hk₁ : 1 ≤ k) (hk₂ : k < Fintype.card α) :
    Module.finrank ℤ (subsetIncidenceLeftKer k α) =
      Nat.choose (Fintype.card α) k - Fintype.card α := by
  rw [finrank_subsetIncidenceLeftKer, rank_subsetIncidence_of_lt ℚ hk₁ hk₂]

end IntegralStructure

/-! ### Sum-zero law and exchange vectors -/

section KernelProperties

/-- Whenever `1 ≤ k`, every vector in `Matrix.subsetIncidenceLeftKer k α` has vanishing
coordinate sum. -/
theorem sum_eq_zero_of_mem_subsetIncidenceLeftKer {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (hk : 1 ≤ k) {v : Set.powersetCard α k → ℤ} (hv : v ∈ subsetIncidenceLeftKer k α) :
    ∑ I : Set.powersetCard α k, v I = 0 := by
  have hsum : (∑ j : α, ∑ I : Set.powersetCard α k,
      if j ∈ (I : Finset α) then v I else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ mem_subsetIncidenceLeftKer_iff.mp hv j
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ I : Set.powersetCard α k,
      (∑ j : α, if j ∈ (I : Finset α) then v I else 0) = (k : ℤ) * v I := by
    intro I
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : Finset.univ.filter (fun j : α ↦ j ∈ (I : Finset α)) = (I : Finset α) := by
      ext j
      simp
    rw [hf, I.2]
  simp_rw [hinner, ← Finset.mul_sum] at hsum
  have hk_ne : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hk_ne

/-- The exchange vector `e_{I₁} + e_{J₁} - e_{I₂} - e_{J₂}` in `Set.powersetCard α k → ℤ`. -/
def exchangeVector {k : ℕ} {α : Type*} [DecidableEq α]
    (I₁ J₁ I₂ J₂ : Set.powersetCard α k) : Set.powersetCard α k → ℤ :=
  Pi.single I₁ 1 + Pi.single J₁ 1 - Pi.single I₂ 1 - Pi.single J₂ 1

/-- Definitional equation for `Matrix.exchangeVector`. -/
theorem exchangeVector_def {k : ℕ} {α : Type*} [DecidableEq α]
    (I₁ J₁ I₂ J₂ : Set.powersetCard α k) :
    exchangeVector I₁ J₁ I₂ J₂ =
      Pi.single I₁ 1 + Pi.single J₁ 1 - Pi.single I₂ 1 - Pi.single J₂ 1 := by
  rfl

/-- Coordinate evaluation of `Matrix.exchangeVector`. -/
@[simp, grind =]
theorem exchangeVector_apply {k : ℕ} {α : Type*} [DecidableEq α]
    (I₁ J₁ I₂ J₂ K : Set.powersetCard α k) :
    exchangeVector I₁ J₁ I₂ J₂ K =
      (if K = I₁ then (1 : ℤ) else 0) + (if K = J₁ then 1 else 0) -
        (if K = I₂ then 1 else 0) - (if K = J₂ then 1 else 0) := by
  simp [exchangeVector, Pi.single_apply]

private lemma sum_ite_mem_pi_single {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (I : Set.powersetCard α k) (j : α) :
    (∑ K : Set.powersetCard α k,
      if j ∈ (K : Finset α) then (Pi.single I (1 : ℤ) : Set.powersetCard α k → ℤ) K else 0) =
      if j ∈ (I : Finset α) then 1 else 0 := by
  rw [Finset.sum_eq_single I]
  · simp
  · intro K _ hKI
    simp [hKI]
  · intro hI
    exact (hI (Finset.mem_univ I)).elim

/-- An exchange vector `Matrix.exchangeVector I₁ J₁ I₂ J₂` lies in
`Matrix.subsetIncidenceLeftKer k α` if and only if every element `j : α` has the same indicator
sum in `(I₁, J₁)` and `(I₂, J₂)`. -/
theorem exchangeVector_mem_subsetIncidenceLeftKer_iff {k : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (I₁ J₁ I₂ J₂ : Set.powersetCard α k) :
    exchangeVector I₁ J₁ I₂ J₂ ∈ subsetIncidenceLeftKer k α ↔
      ∀ j : α,
        (if j ∈ (I₁ : Finset α) then (1 : ℤ) else 0) +
            (if j ∈ (J₁ : Finset α) then 1 else 0) =
          (if j ∈ (I₂ : Finset α) then 1 else 0) +
            (if j ∈ (J₂ : Finset α) then 1 else 0) := by
  rw [mem_subsetIncidenceLeftKer_iff]
  refine forall_congr' fun j ↦ ?_
  have hsplit : (∑ K : Set.powersetCard α k,
      if j ∈ (K : Finset α) then exchangeVector I₁ J₁ I₂ J₂ K else 0) =
      (if j ∈ (I₁ : Finset α) then (1 : ℤ) else 0) + (if j ∈ (J₁ : Finset α) then 1 else 0) -
        (if j ∈ (I₂ : Finset α) then 1 else 0) - (if j ∈ (J₂ : Finset α) then 1 else 0) := by
    have hK : ∀ K : Set.powersetCard α k,
        (if j ∈ (K : Finset α) then exchangeVector I₁ J₁ I₂ J₂ K else 0) =
          (if j ∈ (K : Finset α) then
            (Pi.single I₁ (1 : ℤ) : Set.powersetCard α k → ℤ) K else 0) +
          (if j ∈ (K : Finset α) then
            (Pi.single J₁ (1 : ℤ) : Set.powersetCard α k → ℤ) K else 0) -
          (if j ∈ (K : Finset α) then
            (Pi.single I₂ (1 : ℤ) : Set.powersetCard α k → ℤ) K else 0) -
          (if j ∈ (K : Finset α) then
            (Pi.single J₂ (1 : ℤ) : Set.powersetCard α k → ℤ) K else 0) := by
      intro K
      by_cases hj : j ∈ (K : Finset α) <;> simp [hj, Pi.single_apply]
    simp_rw [hK, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_mem_pi_single]
  rw [hsplit, sub_sub, sub_eq_zero]

/-- An exchange vector `Matrix.exchangeVector I₁ J₁ I₂ J₂` lies in
`Matrix.subsetIncidenceLeftKer k α` if and only if the multiset unions
`(I₁ : Finset α).val + (J₁ : Finset α).val` and `(I₂ : Finset α).val + (J₂ : Finset α).val`
are equal. -/
theorem exchangeVector_mem_subsetIncidenceLeftKer_iff_val_add_eq {k : ℕ} {α : Type*}
    [Fintype α] [DecidableEq α] (I₁ J₁ I₂ J₂ : Set.powersetCard α k) :
    exchangeVector I₁ J₁ I₂ J₂ ∈ subsetIncidenceLeftKer k α ↔
      (I₁ : Finset α).val + (J₁ : Finset α).val =
        (I₂ : Finset α).val + (J₂ : Finset α).val := by
  rw [exchangeVector_mem_subsetIncidenceLeftKer_iff]
  have hfin : ∀ (I : Set.powersetCard α k) (j : α),
      ((I : Finset α).val.count j : ℤ) = if j ∈ (I : Finset α) then 1 else 0 := by
    intro I j
    by_cases hj : j ∈ (I : Finset α)
    · have h1 : (I : Finset α).val.count j = 1 :=
        Multiset.count_eq_one_of_mem I.1.nodup hj
      simp [hj, h1]
    · simp [hj]
  refine ⟨fun h ↦ Multiset.ext.mpr fun j ↦ ?_, fun h j ↦ ?_⟩
  · have hj := h j
    simp_rw [← hfin, ← Nat.cast_add, ← Multiset.count_add] at hj
    exact Int.ofNat.inj hj
  · have hcount := congrArg (Multiset.count j) h
    have hcount_z := congrArg (Nat.cast (R := ℤ)) hcount
    simp only [Multiset.count_add, Nat.cast_add, hfin] at hcount_z
    exact hcount_z

/-- An exchange vector `Matrix.exchangeVector I₁ J₁ I₂ J₂` lies in
`Matrix.subsetIncidenceLeftKer k α` whenever the multiset union `(I₁ : Finset α).val +
(J₁ : Finset α).val` equals `(I₂ : Finset α).val + (J₂ : Finset α).val`. -/
theorem exchangeVector_mem_subsetIncidenceLeftKer {k : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (I₁ J₁ I₂ J₂ : Set.powersetCard α k)
    (h : (I₁ : Finset α).val + (J₁ : Finset α).val = (I₂ : Finset α).val + (J₂ : Finset α).val) :
    exchangeVector I₁ J₁ I₂ J₂ ∈ subsetIncidenceLeftKer k α :=
  (exchangeVector_mem_subsetIncidenceLeftKer_iff_val_add_eq I₁ J₁ I₂ J₂).mpr h

end KernelProperties

/-! ### Concrete incidence witnesses -/

section Witnesses

private lemma mem_fin4Pair_cases (I : Set.powersetCard (Fin 4) 2) :
    (I : Finset (Fin 4)) = {0, 1} ∨ (I : Finset (Fin 4)) = {0, 2} ∨
      (I : Finset (Fin 4)) = {0, 3} ∨ (I : Finset (Fin 4)) = {1, 2} ∨
      (I : Finset (Fin 4)) = {1, 3} ∨ (I : Finset (Fin 4)) = {2, 3} := by
  have huniv : ((Finset.univ : Finset (Fin 4)).powersetCard 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide
  have hmem : (I : Finset (Fin 4)) ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩
  rw [huniv] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

/-- Lexicographic enumeration of `Set.powersetCard (Fin 4) 2` by `Fin 6`. -/
def fin4PairEquiv : Fin 6 ≃ Set.powersetCard (Fin 4) 2 where
  toFun
    | 0 => ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
    | 1 => ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
    | 2 => ⟨{0, 3}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
    | 3 => ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
    | 4 => ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
    | 5 => ⟨{2, 3}, Set.powersetCard.mem_iff.mpr (Finset.card_pair (by decide))⟩
  invFun I :=
    if (I : Finset (Fin 4)) = {0, 1} then 0
    else if (I : Finset (Fin 4)) = {0, 2} then 1
    else if (I : Finset (Fin 4)) = {0, 3} then 2
    else if (I : Finset (Fin 4)) = {1, 2} then 3
    else if (I : Finset (Fin 4)) = {1, 3} then 4
    else 5
  left_inv i := by fin_cases i <;> decide
  right_inv I := by
    apply Subtype.ext
    dsimp only
    rcases mem_fin4Pair_cases I with h | h | h | h | h | h <;> (rw [h]; decide)

/-- First explicit `ℤ`-basis vector `(1, 0, -1, -1, 0, 1)` in `Matrix.subsetIncidenceLeftKer 2
(Fin 4)` (under lexicographic enumeration). -/
def witness24Vec1 : Set.powersetCard (Fin 4) 2 → ℤ :=
  exchangeVector (fin4PairEquiv 0) (fin4PairEquiv 5) (fin4PairEquiv 2) (fin4PairEquiv 3)

/-- Second explicit `ℤ`-basis vector `(0, 1, -1, -1, 1, 0)` in `Matrix.subsetIncidenceLeftKer 2
(Fin 4)` (under lexicographic enumeration). -/
def witness24Vec2 : Set.powersetCard (Fin 4) 2 → ℤ :=
  exchangeVector (fin4PairEquiv 1) (fin4PairEquiv 4) (fin4PairEquiv 2) (fin4PairEquiv 3)

/-- Coordinate values of `Matrix.witness24Vec1` under lexicographic enumeration of `Fin 4` pairs. -/
theorem witness24Vec1_comp_fin4PairEquiv :
    witness24Vec1 ∘ fin4PairEquiv = ![1, 0, -1, -1, 0, 1] := by
  ext i
  fin_cases i <;> simp [witness24Vec1]

/-- Coordinate values of `Matrix.witness24Vec2` under lexicographic enumeration of `Fin 4` pairs. -/
theorem witness24Vec2_comp_fin4PairEquiv :
    witness24Vec2 ∘ fin4PairEquiv = ![0, 1, -1, -1, 1, 0] := by
  ext i
  fin_cases i <;> simp [witness24Vec2]

/-- `Matrix.witness24Vec1` lies in `Matrix.subsetIncidenceLeftKer 2 (Fin 4)`. -/
theorem witness24Vec1_mem : witness24Vec1 ∈ subsetIncidenceLeftKer 2 (Fin 4) :=
  exchangeVector_mem_subsetIncidenceLeftKer _ _ _ _ (by decide)

/-- `Matrix.witness24Vec2` lies in `Matrix.subsetIncidenceLeftKer 2 (Fin 4)`. -/
theorem witness24Vec2_mem : witness24Vec2 ∈ subsetIncidenceLeftKer 2 (Fin 4) :=
  exchangeVector_mem_subsetIncidenceLeftKer _ _ _ _ (by decide)

/-- Rank witness for `(n, k) = (4, 2)`: `(Matrix.subsetIncidence ℚ 2 (Fin 4)).rank = 4`. -/
theorem rank_subsetIncidence_two_fin4 :
    (subsetIncidence ℚ 2 (Fin 4)).rank = 4 := by
  simpa using rank_subsetIncidence_of_lt ℚ (k := 2) (α := Fin 4) (by decide) (by decide)

/-- Kernel rank witness for `(n, k) = (4, 2)`:
`Module.finrank ℤ (Matrix.subsetIncidenceLeftKer 2 (Fin 4)) = 2`. -/
theorem finrank_subsetIncidenceLeftKer_two_fin4 :
    Module.finrank ℤ (subsetIncidenceLeftKer 2 (Fin 4)) = 2 := by
  rw [finrank_subsetIncidenceLeftKer_of_lt (k := 2) (α := Fin 4) (by decide) (by decide)]
  decide

private lemma mem_fin4PairEquiv_iff (j : Fin 4) (i : Fin 6) :
    j ∈ (fin4PairEquiv i : Finset (Fin 4)) ↔
      match i, j with
      | 0, 0 | 0, 1 | 1, 0 | 1, 2 | 2, 0 | 2, 3
      | 3, 1 | 3, 2 | 4, 1 | 4, 3 | 5, 2 | 5, 3 => True
      | _, _ => False := by
  fin_cases i <;> fin_cases j <;> simp [fin4PairEquiv]

private lemma ker_2_4_coords {v : Set.powersetCard (Fin 4) 2 → ℤ}
    (hv : v ∈ subsetIncidenceLeftKer 2 (Fin 4)) :
    v (fin4PairEquiv 2) = -v (fin4PairEquiv 0) - v (fin4PairEquiv 1) ∧
      v (fin4PairEquiv 3) = -v (fin4PairEquiv 0) - v (fin4PairEquiv 1) ∧
      v (fin4PairEquiv 4) = v (fin4PairEquiv 1) ∧
      v (fin4PairEquiv 5) = v (fin4PairEquiv 0) := by
  have heq : ∀ j : Fin 4, (∑ i : Fin 6,
      if j ∈ (fin4PairEquiv i : Finset (Fin 4)) then v (fin4PairEquiv i) else 0) = 0 := by
    intro j
    rw [Equiv.sum_comp fin4PairEquiv
      (fun I ↦ if j ∈ (I : Finset (Fin 4)) then v I else 0)]
    exact mem_subsetIncidenceLeftKer_iff.mp hv j
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  simp only [Fin.sum_univ_six, mem_fin4PairEquiv_iff, ite_true, ite_false,
    add_zero, zero_add] at h0 h1 h2 h3
  omega

/-- Explicit `ℤ`-basis of `Matrix.subsetIncidenceLeftKer 2 (Fin 4)` given by
`(Matrix.witness24Vec1, Matrix.witness24Vec2)`. -/
noncomputable def witness24Basis : Module.Basis (Fin 2) ℤ (subsetIncidenceLeftKer 2 (Fin 4)) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦ ![v.1 (fin4PairEquiv 0), v.1 (fin4PairEquiv 1)]
      invFun := fun c ↦
        c 0 • ⟨witness24Vec1, witness24Vec1_mem⟩ + c 1 • ⟨witness24Vec2, witness24Vec2_mem⟩
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r v ↦ by
        ext i
        fin_cases i <;> simp
      left_inv := fun ⟨v, hv⟩ ↦ by
        obtain ⟨hp2, hp3, hp4, hp5⟩ := ker_2_4_coords hv
        ext I
        obtain ⟨i, rfl⟩ := fin4PairEquiv.surjective I
        fin_cases i <;> simp [witness24Vec1, witness24Vec2] <;> omega
      right_inv := fun c ↦ by
        ext i
        fin_cases i <;> simp [witness24Vec1, witness24Vec2] }

/-- The `0`-th basis vector of `Matrix.witness24Basis` has underlying vector
`Matrix.witness24Vec1`. -/
@[simp]
theorem coe_witness24Basis_zero :
    (witness24Basis 0 : Set.powersetCard (Fin 4) 2 → ℤ) = witness24Vec1 := by
  simp [witness24Basis, Module.Basis.coe_ofEquivFun]

/-- The `1`-st basis vector of `Matrix.witness24Basis` has underlying vector
`Matrix.witness24Vec2`. -/
@[simp]
theorem coe_witness24Basis_one :
    (witness24Basis 1 : Set.powersetCard (Fin 4) 2 → ℤ) = witness24Vec2 := by
  simp [witness24Basis, Module.Basis.coe_ofEquivFun]

/-- For `k = 1`, `Matrix.subsetIncidenceLeftKer 1 α` is trivial (`⊥`). -/
theorem subsetIncidenceLeftKer_one_eq_bot (α : Type*) [Fintype α] [DecidableEq α] :
    subsetIncidenceLeftKer 1 α = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  ext I
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp I.2
  have hja := mem_subsetIncidenceLeftKer_iff.mp hv a
  rw [Finset.sum_eq_single I] at hja
  · simpa [ha] using hja
  · intro J _ hJI
    have hna : a ∉ (J : Finset α) := by
      intro hmem
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp J.2
      rw [hb, Finset.mem_singleton] at hmem
      exact hJI (Subtype.ext (by rw [hb, ha, hmem]))
    simp [hna]
  · intro hI
    exact (hI (Finset.mem_univ I)).elim

/-- For `k = Fintype.card α` with `1 ≤ Fintype.card α`,
`Matrix.subsetIncidenceLeftKer (Fintype.card α) α` is trivial (`⊥`). -/
theorem subsetIncidenceLeftKer_card_eq_bot {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 1 ≤ Fintype.card α) :
    subsetIncidenceLeftKer (Fintype.card α) α = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp hα
  ext I
  have hj := mem_subsetIncidenceLeftKer_iff.mp hv j
  rw [Finset.sum_eq_single I] at hj
  · have hI : (I : Finset α) = Finset.univ := Finset.eq_univ_of_card _ I.2
    simpa [hI] using hj
  · intro J _ hJI
    exfalso
    exact hJI (Subtype.ext ((Finset.eq_univ_of_card _ J.2).trans
      (Finset.eq_univ_of_card _ I.2).symm))
  · intro hI
    exact (hI (Finset.mem_univ I)).elim

/-- Rank witness for `(n, k) = (3, 1)`: `(Matrix.subsetIncidence ℚ 1 (Fin 3)).rank = 3`. -/
theorem rank_subsetIncidence_one_fin3 :
    (subsetIncidence ℚ 1 (Fin 3)).rank = 3 := by
  simpa using rank_subsetIncidence_of_lt ℚ (k := 1) (α := Fin 3) (by decide) (by decide)

/-- Kernel witness for `(n, k) = (3, 1)`: `Matrix.subsetIncidenceLeftKer 1 (Fin 3) = ⊥`. -/
theorem subsetIncidenceLeftKer_one_fin3 :
    subsetIncidenceLeftKer 1 (Fin 3) = ⊥ :=
  subsetIncidenceLeftKer_one_eq_bot (Fin 3)

/-- Rank witness for `(n, k) = (3, 3)`: `(Matrix.subsetIncidence ℚ 3 (Fin 3)).rank = 1`. -/
theorem rank_subsetIncidence_three_fin3 :
    (subsetIncidence ℚ 3 (Fin 3)).rank = 1 :=
  rank_subsetIncidence_card ℚ (α := Fin 3) (by decide)

/-- Kernel witness for `(n, k) = (3, 3)`: `Matrix.subsetIncidenceLeftKer 3 (Fin 3) = ⊥`. -/
theorem subsetIncidenceLeftKer_three_fin3 :
    subsetIncidenceLeftKer 3 (Fin 3) = ⊥ :=
  subsetIncidenceLeftKer_card_eq_bot (α := Fin 3) (by decide)

end Witnesses

end Matrix
