module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AdjointReflection
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankTwoClassification

/-!
# Induced-Cycle and Rank-Two Root-Vector Obstructions for Diagonal Nichols Algebras

Under standard Lean axioms, characteristic-`0` skew-derivation infinity criteria for diagonal
braided vector spaces,
together with minimal induced-cycle extraction for simple graphs:

- `NicholsAlgebra.not_finite_of_diagonal_family`: lifts infiniteness of `NicholsAlgebra q` from a
  linearly independent diagonal family inside a braided vector space `V`.
- `NicholsAlgebra.not_finite_diagonal_of_induced_cycle`: induced `k`-cycle (`Ã_{k-1}`, `k ≥ 3`)
  obstruction for arbitrary `ζ ≠ 0, 1` (including `ζ = -1`).
- `NicholsAlgebra.not_finite_diagonal_of_rankTwo_rootVector`: rank-`2` root-vector obstruction
  at a primitive `p`-th root of unity.
- `NicholsAlgebra.exists_induced_cycle_of_cycle`: minimal chordless cycle extraction from any
  injective cycle of length `d ≥ 3`.
-/

@[expose] public section

open scoped Matrix TensorProduct

namespace NicholsAlgebra

/-! ### 1. Diagonal Subspace and Homogeneous Power Criteria -/

section DiagonalHelpers

/-- Lift infinite-dimensionality of `NicholsAlgebra q` from any linearly independent family of
vectors in `V` with diagonal braiding matrix `q` of nonzero entries. -/
theorem not_finite_of_diagonal_family {I K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [BraidedVectorSpace K V] {v : I → V} (hli : LinearIndependent K v)
    (q : Matrix I I K) (hq : ∀ i j, q i j ≠ 0)
    (hbraid : ∀ i j, BraidedVectorSpace.braid (v i ⊗ₜ[K] v j) = q i j • (v j ⊗ₜ[K] v i))
    (hinf : ¬ Module.Finite K (NicholsAlgebra q)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K V) := by
  let S := Submodule.span K (Set.range v)
  let b : Module.Basis I K S := Module.Basis.span hli
  let _ := BraidedVectorSpace.ofDiagonalSubmodule (V := V) S b q hq
  exact not_finite_of_injective_braided
    (isBraidedLinearMap_subtype_ofDiagonalSubmodule (V := V) S b q hq fun i j ↦ by
      rw [Module.Basis.coe_span_apply hli i, Module.Basis.coe_span_apply hli j]
      exact hbraid i j)
    S.subtype_injective (by
      rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q
        (isDiagonalBraiding_ofDiagonalSubmodule (V := V) S b q hq)]
      exact hinf)

private theorem not_finite_nichols_of_homogeneous_pow_ne_zero {I K : Type*} [Field K]
    {q : Matrix I I K} {d : ℕ} (hd : 1 ≤ d) {u : NicholsAlgebra q}
    (hu_hom : u ∈ nicholsHomogeneousSubmodule q d) (hpow_ne : ∀ n : ℕ, u ^ n ≠ 0) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  have hpow_hom : ∀ n : ℕ, u ^ n ∈ nicholsHomogeneousSubmodule q (d * n) := fun n ↦ by
    simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded n hu_hom
  have hli : LinearIndependent K (fun n : ℕ ↦ u ^ n) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, injective_iff_map_eq_zero]
    intro l hl
    ext k
    classical
    have hp := congrArg (nicholsHomogeneousProj q (d * k)) hl
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, map_zero] at hp
    by_cases hk : k ∈ l.support
    · rw [Finset.sum_eq_single k (fun n _ hnk ↦ by
            have hne : d * n ≠ d * k := fun heq ↦ hnk (Nat.eq_of_mul_eq_mul_left (by omega) heq)
            rw [nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
              DirectSum.decompose_of_mem_ne _ (hpow_hom n) hne, smul_zero])
          (fun h ↦ False.elim (h hk)), nicholsHomogeneousProj_def, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same _ (hpow_hom k)] at hp
      exact (smul_eq_zero.mp hp).resolve_right (hpow_ne k)
    · exact Finsupp.notMem_support_iff.mp hk
  exact fun _ ↦ Module.Finite.not_linearIndependent_of_infinite _ hli

private theorem nicholsSkewDeriv_nicholsRowTwist {I R : Type*} [CommRing R] (q : Matrix I I R)
    (k i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (nicholsRowTwist q i x) =
      q i k • nicholsRowTwist q i (nicholsSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := NicholsAlgebra.mk_surjective q x
  rw [nicholsRowTwist_mk, nicholsSkewDeriv_mk, skewDeriv_rowTwist, map_smul, ← nicholsRowTwist_mk,
    ← nicholsSkewDeriv_mk]

private theorem nicholsSkewDeriv_nicholsColTwist {I R : Type*} [CommRing R] (q : Matrix I I R)
    (k i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (nicholsColTwist q i x) =
      q k i • nicholsColTwist q i (nicholsSkewDeriv q k x) := by
  obtain ⟨u, rfl⟩ := NicholsAlgebra.mk_surjective q x
  rw [nicholsColTwist_mk, nicholsSkewDeriv_mk, skewDeriv_colTwist, map_smul, ← nicholsColTwist_mk,
    ← nicholsSkewDeriv_mk]

private theorem nicholsRowTwist_nicholsBraidedAdjoint {I R : Type*} [CommRing R] (q : Matrix I I R)
    (k i : I) (x : NicholsAlgebra q) :
    nicholsRowTwist q k (nicholsBraidedAdjoint q i x) =
      q k i • nicholsBraidedAdjoint q i (nicholsRowTwist q k x) := by
  obtain ⟨u, rfl⟩ := NicholsAlgebra.mk_surjective q x
  rw [← mk_braidedAdjoint, nicholsRowTwist_mk, rowTwist_braidedAdjoint, map_smul,
    mk_braidedAdjoint, nicholsRowTwist_mk]

private theorem nicholsColTwist_nicholsBraidedAdjoint {I R : Type*} [CommRing R] (q : Matrix I I R)
    (k i : I) (x : NicholsAlgebra q) :
    nicholsColTwist q k (nicholsBraidedAdjoint q i x) =
      q i k • nicholsBraidedAdjoint q i (nicholsColTwist q k x) := by
  obtain ⟨u, rfl⟩ := NicholsAlgebra.mk_surjective q x
  rw [← mk_braidedAdjoint, nicholsColTwist_mk, colTwist_braidedAdjoint, map_smul,
    mk_braidedAdjoint, nicholsColTwist_mk]

private theorem nicholsBraidedAdjoint_mem_homogeneousSubmodule {I R : Type*} [CommRing R]
    (q : Matrix I I R) (i : I) {n : ℕ} {x : NicholsAlgebra q}
    (hx : x ∈ nicholsHomogeneousSubmodule q n) :
    nicholsBraidedAdjoint q i x ∈ nicholsHomogeneousSubmodule q (n + 1) := by
  obtain ⟨u, hu, rfl⟩ := mem_nicholsHomogeneousSubmodule_iff.mp hx
  rw [← mk_braidedAdjoint]
  exact mk_mem_nicholsHomogeneousSubmodule q (braidedAdjoint_mem_homogeneousSubmodule q i hu)

private theorem nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne {I R : Type*} [CommRing R]
    (q : Matrix I I R) {j i : I} (hji : j ≠ i) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q j (nicholsBraidedAdjoint q i x) =
      q i j • nicholsBraidedAdjoint q i (nicholsSkewDeriv q j x) := by
  rw [nicholsBraidedAdjoint_apply, nicholsBraidedAdjoint_apply, map_sub, nicholsSkewDeriv_mul,
    nicholsSkewDeriv_mul, nicholsSkewDeriv_ι_of_ne q hji.symm, nicholsColTwist_ι,
    nicholsSkewDeriv_nicholsRowTwist]
  simp only [zero_mul, zero_add, mul_zero, add_zero, Algebra.smul_mul_assoc, smul_sub]

private theorem nicholsSkewDeriv_nicholsBraidedAdjoint_self {I R : Type*} [CommRing R]
    (q : Matrix I I R) (i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q i (nicholsBraidedAdjoint q i x) =
      (x - nicholsColTwist q i (nicholsRowTwist q i x)) +
        q i i • nicholsBraidedAdjoint q i (nicholsSkewDeriv q i x) := by
  rw [nicholsBraidedAdjoint_apply, nicholsBraidedAdjoint_apply, map_sub, nicholsSkewDeriv_mul,
    nicholsSkewDeriv_mul, nicholsSkewDeriv_ι_self, nicholsColTwist_ι,
    nicholsSkewDeriv_nicholsRowTwist]
  simp only [one_mul, mul_one, Algebra.smul_mul_assoc, smul_sub]
  abel

private theorem nicholsBraidedAdjoint_mul {I R : Type*} [CommRing R] (q : Matrix I I R)
    (i : I) (x y : NicholsAlgebra q) :
    nicholsBraidedAdjoint q i (x * y) =
      nicholsBraidedAdjoint q i x * y + nicholsRowTwist q i x * nicholsBraidedAdjoint q i y := by
  simp only [nicholsBraidedAdjoint_apply, map_mul, sub_mul, mul_sub, mul_assoc]
  abel

private theorem nicholsBraidedAdjoint_ι_eq_zero_of_mutual_one {I K : Type*} [Field K]
    (q : Matrix I I K) {i j : I} (hmut : mutualBraiding q i j = 1) :
    nicholsBraidedAdjoint q i (NicholsAlgebra.ι q j) = 0 := by
  rw [nicholsBraidedAdjoint_apply, nicholsRowTwist_ι, Algebra.smul_mul_assoc, sub_eq_zero]
  by_cases hij : i = j
  · subst hij
    have hcases : q i i = 1 ∨ q i i = -1 := by simpa [mutualBraiding_def] using hmut
    rcases hcases with h1 | hneg
    · simp [h1]
    · have hpow0 : NicholsAlgebra.ι q i ^ 2 = 0 := by
        rw [NicholsAlgebra.ι_pow_eq_zero_iff, hneg]
        simp [QAnalogue.qFactorial_succ, QAnalogue.qInt_succ]
      rw [← sq, hpow0, smul_zero]
  · exact (mul_ι_eq_smul_comm_iff q hij).mpr hmut

private theorem nicholsSkewDeriv_pow_eq_zero {I R : Type*} [CommRing R] (q : Matrix I I R)
    (j : I) {x : NicholsAlgebra q} (hx : nicholsSkewDeriv q j x = 0) (n : ℕ) :
    nicholsSkewDeriv q j (x ^ n) = 0 := by
  induction n with
  | zero => simpa using nicholsSkewDeriv_algebraMap q j (1 : R)
  | succ n ih => rw [pow_succ', nicholsSkewDeriv_mul, hx, ih, zero_mul, mul_zero, add_zero]

private theorem linearMap_iterate_add {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (x y : M) : f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private theorem linearMap_iterate_smul {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (n : ℕ) (r : R) (x : M) : f^[n] (r • x) = r • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private theorem one_sub_smul_eq {I K : Type*} [Field K] {q : Matrix I I K}
    (c : K) (x : NicholsAlgebra q) : x - c • x = (1 - c) • x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_sub, map_one, sub_mul, one_mul]

end DiagonalHelpers

/-! ### 2. Induced `k`-Cycle (`Ã_{k-1}`) Obstruction -/

section InducedCycleObstruction

/-- **Lemma A (Induced `k`-cycle obstruction `Ã_{k-1}`)**: over a char-`0` field `K`, an induced
`k`-cycle (`k ≥ 3`) with diagonal entries `ζ ≠ 0, 1`, edge mutual braidings `ζ⁻¹`, and non-edge
mutual braidings `1` forces `NicholsAlgebra q` to be infinite-dimensional. -/
theorem not_finite_diagonal_of_induced_cycle {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 3 ≤ k) {ζ : K} (hζ0 : ζ ≠ 0) (hζ1 : ζ ≠ 1) {q : Matrix (Fin k) (Fin k) K}
    (hdiag : ∀ i, q i i = ζ)
    (hedge : ∀ i j : Fin k, ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) →
      mutualBraiding q i j = ζ⁻¹)
    (hnonedge : ∀ i j : Fin k, i ≠ j → (i.val + 1) % k ≠ j.val → (j.val + 1) % k ≠ i.val →
      mutualBraiding q i j = 1) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  have hk0 : 0 < k := by omega
  let idx : ℕ → Fin k := fun m ↦ ⟨m % k, Nat.mod_lt m hk0⟩
  have hidx_val : ∀ {m : ℕ}, m < k → (idx m).val = m := fun hm ↦ Nat.mod_eq_of_lt hm
  let D : ℕ → (NicholsAlgebra q →ₗ[K] NicholsAlgebra q) := fun j ↦ nicholsSkewDeriv q (idx j)
  let S : ℕ → (NicholsAlgebra q →ₐ[K] NicholsAlgebra q) := fun j ↦ nicholsRowTwist q (idx j)
  let T : ℕ → (NicholsAlgebra q →ₐ[K] NicholsAlgebra q) := fun j ↦ nicholsColTwist q (idx j)
  let ad : ℕ → (NicholsAlgebra q →ₗ[K] NicholsAlgebra q) :=
    fun j ↦ nicholsBraidedAdjoint q (idx j)
  let w : ℕ → NicholsAlgebra q := Nat.rec (NicholsAlgebra.ι q (idx 0)) fun m prev ↦ ad (m + 1) prev
  let v : ℕ → NicholsAlgebra q := fun r ↦ ad (k - 1) (w r)
  let u : NicholsAlgebra q := w (k - 1)
  have hu_eq : u = ad (k - 1) (w (k - 2)) := by
    change w (k - 1) = ad (k - 1) (w (k - 2))
    rw [show k - 1 = (k - 2) + 1 by omega]
  have hw_hom : ∀ m : ℕ, w m ∈ nicholsHomogeneousSubmodule q (m + 1) := fun m ↦ by
    induction m with
    | zero => exact ι_mem_nicholsHomogeneousSubmodule_one q (idx 0)
    | succ m ih => exact nicholsBraidedAdjoint_mem_homogeneousSubmodule q (idx (m + 1)) ih
  have hu_hom : u ∈ nicholsHomogeneousSubmodule q k := by
    have h := hw_hom (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hw_S : ∀ (a m : ℕ), S a (w m) = (∏ r ∈ Finset.range (m + 1), q (idx a) (idx r)) • w m := by
    intro a m
    induction m with
    | zero => simp [S, w]
    | succ m ih =>
      change nicholsRowTwist q (idx a) (nicholsBraidedAdjoint q (idx (m + 1)) (w m)) = _
      rw [nicholsRowTwist_nicholsBraidedAdjoint, ih, map_smul, smul_smul,
        Finset.prod_range_succ _ (m + 1), mul_comm]
  have hw_T : ∀ (a m : ℕ), T a (w m) = (∏ r ∈ Finset.range (m + 1), q (idx r) (idx a)) • w m := by
    intro a m
    induction m with
    | zero => simp [T, w]
    | succ m ih =>
      change nicholsColTwist q (idx a) (nicholsBraidedAdjoint q (idx (m + 1)) (w m)) = _
      rw [nicholsColTwist_nicholsBraidedAdjoint, ih, map_smul, smul_smul,
        Finset.prod_range_succ _ (m + 1), mul_comm]
  have hw_TS : ∀ (a m : ℕ),
      T a (S a (w m)) = (∏ r ∈ Finset.range (m + 1), mutualBraiding q (idx a) (idx r)) • w m := by
    intro a m
    rw [hw_S, map_smul, hw_T, smul_smul, ← Finset.prod_mul_distrib]
    rfl
  have hmut_edge_step : ∀ {r : ℕ}, r + 1 < k → mutualBraiding q (idx (r + 1)) (idx r) = ζ⁻¹ := by
    intro r hr
    exact hedge (idx (r + 1)) (idx r) (Or.inr (by
      rw [hidx_val (by omega : r < k), hidx_val hr, Nat.mod_eq_of_lt hr]))
  have hmut_edge_close : mutualBraiding q (idx (k - 1)) (idx 0) = ζ⁻¹ := by
    exact hedge (idx (k - 1)) (idx 0) (Or.inl (by
      rw [hidx_val (by omega : k - 1 < k), hidx_val hk0, show k - 1 + 1 = k by omega,
        Nat.mod_self]))
  have hmut_nonedge : ∀ {a b : ℕ}, a < k → b < k → a ≠ b → (a + 1) % k ≠ b → (b + 1) % k ≠ a →
      mutualBraiding q (idx a) (idx b) = 1 := by
    intro a b ha hb hab h1 h2
    exact hnonedge (idx a) (idx b) (fun heq ↦ hab (by
      have := congrArg Fin.val heq; rwa [hidx_val ha, hidx_val hb] at this))
      (by rwa [hidx_val ha, hidx_val hb]) (by rwa [hidx_val ha, hidx_val hb])
  have had_w_zero : ∀ {a m : ℕ}, m + 1 < a → a < k - 1 → ad a (w m) = 0 := by
    intro a m hma ha
    induction m with
    | zero =>
      refine nicholsBraidedAdjoint_ι_eq_zero_of_mutual_one q
        (hmut_nonedge (by omega) hk0 (by omega) ?_ ?_)
      · rw [Nat.mod_eq_of_lt (by omega : a + 1 < k)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]; omega
    | succ m ih =>
      change ad a (ad (m + 1) (w m)) = 0
      have hmut_b : mutualBraiding q (idx a) (idx (m + 1)) = 1 :=
        hmut_nonedge (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega : a + 1 < k)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < k)]; omega)
      have hι : ad a (NicholsAlgebra.ι q (idx (m + 1))) = 0 :=
        nicholsBraidedAdjoint_ι_eq_zero_of_mutual_one q hmut_b
      have hwm : ad a (w m) = 0 := ih (by omega)
      rw [show ad (m + 1) (w m) = NicholsAlgebra.ι q (idx (m + 1)) * w m -
          S (m + 1) (w m) * NicholsAlgebra.ι q (idx (m + 1)) from rfl,
        hw_S, Algebra.smul_mul_assoc, map_sub, map_smul, nicholsBraidedAdjoint_mul,
        nicholsBraidedAdjoint_mul, hι, hwm]
      simp
  have hprod_step : ∀ {m : ℕ}, m + 1 < k - 1 →
      (∏ r ∈ Finset.range (m + 1), mutualBraiding q (idx (m + 1)) (idx r)) = ζ⁻¹ := by
    intro m hm
    rw [Finset.prod_eq_single m (fun r hr hrm ↦ by
        simp only [Finset.mem_range] at hr
        exact hmut_nonedge (by omega) (by omega) (by omega)
          (by rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < k)]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega : r + 1 < k)]; omega))
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_self m))))]
    exact hmut_edge_step (by omega)
  have hDw : ∀ {m : ℕ}, m ≤ k - 2 →
      (∀ {j : ℕ}, j < k → j ≠ m → D j (w m) = 0) ∧
      (∀ (_ : 1 ≤ m), D m (w m) = (1 - ζ⁻¹) • w (m - 1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun {j} hj hjm ↦ ?_, fun h1 ↦ by omega⟩
      exact nicholsSkewDeriv_ι_of_ne q (fun heq ↦ hjm (by
        have := congrArg Fin.val heq; rw [hidx_val hk0, hidx_val hj] at this; exact this.symm))
    | succ m ih =>
      intro hm
      obtain ⟨ih_ne, ih_self⟩ := ih (by omega)
      refine ⟨fun {j} hj hjm ↦ ?_, fun _ ↦ ?_⟩
      · have hji : idx j ≠ idx (m + 1) := fun heq ↦ hjm (by
          have := congrArg Fin.val heq; rwa [hidx_val hj, hidx_val (by omega)] at this)
        change nicholsSkewDeriv q (idx j) (nicholsBraidedAdjoint q (idx (m + 1)) (w m)) = 0
        rw [nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne q hji]
        by_cases hjeq : j = m
        · subst j
          cases m with
          | zero =>
            have h0 : D 0 (w 0) = 1 := nicholsSkewDeriv_ι_self q (idx 0)
            change q (idx 1) (idx 0) • ad 1 (D 0 (w 0)) = 0
            rw [h0]
            simp [ad, nicholsBraidedAdjoint_apply]
          | succ m' =>
            change q (idx (m' + 2)) (idx (m' + 1)) • ad (m' + 2) (D (m' + 1) (w (m' + 1))) = 0
            rw [ih_self (by omega), map_smul, show m' + 1 - 1 = m' by omega,
              had_w_zero (by omega) (by omega), smul_zero, smul_zero]
        · change q (idx (m + 1)) (idx j) • ad (m + 1) (D j (w m)) = 0
          rw [ih_ne hj hjeq, map_zero, smul_zero]
      · change nicholsSkewDeriv q (idx (m + 1)) (nicholsBraidedAdjoint q (idx (m + 1)) (w m)) = _
        rw [nicholsSkewDeriv_nicholsBraidedAdjoint_self, hw_TS, hprod_step (by omega),
          show D (m + 1) (w m) = 0 from ih_ne (by omega) (by omega), map_zero, smul_zero,
          add_zero, show m + 1 - 1 = m by omega]
        exact one_sub_smul_eq ζ⁻¹ (w m)
  have hprod_close_r : ∀ {r : ℕ}, r ≤ k - 3 →
      (∏ s ∈ Finset.range (r + 1), mutualBraiding q (idx (k - 1)) (idx s)) = ζ⁻¹ := by
    intro r hr
    rw [Finset.prod_eq_single 0 (fun s hs hs0 ↦ by
        simp only [Finset.mem_range] at hs
        exact hmut_nonedge (by omega) (by omega) (by omega)
          (by rw [show k - 1 + 1 = k by omega, Nat.mod_self]; omega)
          (by rw [Nat.mod_eq_of_lt (by omega : s + 1 < k)]; omega))
      (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.succ_pos r))))]
    exact hmut_edge_close
  have hprod_u : (∏ s ∈ Finset.range (k - 1), mutualBraiding q (idx (k - 1)) (idx s)) =
      ζ⁻¹ * ζ⁻¹ := by
    have hprev : (∏ s ∈ Finset.range (k - 2), mutualBraiding q (idx (k - 1)) (idx s)) = ζ⁻¹ := by
      have h := hprod_close_r (le_refl (k - 3))
      rwa [show k - 3 + 1 = k - 2 by omega] at h
    have hstep : mutualBraiding q (idx (k - 1)) (idx (k - 2)) = ζ⁻¹ := by
      have h := hmut_edge_step (show k - 2 + 1 < k by omega)
      rwa [show k - 2 + 1 = k - 1 by omega] at h
    have hsplit : Finset.range (k - 1) = Finset.range ((k - 2) + 1) := by
      congr 1; omega
    rw [hsplit, Finset.prod_range_succ, hprev, hstep]
  have hDu_lt : ∀ {j : ℕ}, j ≤ k - 3 → D j u = 0 := by
    intro j hj
    have hji : idx j ≠ idx (k - 1) := fun heq ↦ by
      have := congrArg Fin.val heq; rw [hidx_val (by omega), hidx_val (by omega)] at this; omega
    rw [hu_eq]
    change nicholsSkewDeriv q (idx j) (nicholsBraidedAdjoint q (idx (k - 1)) (w (k - 2))) = 0
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne q hji]
    change q (idx (k - 1)) (idx j) • ad (k - 1) (D j (w (k - 2))) = 0
    rw [(hDw (le_refl _)).1 (by omega) (by omega), map_zero, smul_zero]
  have hDu_prev : D (k - 2) u = (q (idx (k - 1)) (idx (k - 2)) * (1 - ζ⁻¹)) • v (k - 3) := by
    have hji : idx (k - 2) ≠ idx (k - 1) := fun heq ↦ by
      have := congrArg Fin.val heq; rw [hidx_val (by omega), hidx_val (by omega)] at this; omega
    rw [hu_eq]
    change nicholsSkewDeriv q (idx (k - 2)) (nicholsBraidedAdjoint q (idx (k - 1)) (w (k - 2))) = _
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne q hji]
    change q (idx (k - 1)) (idx (k - 2)) • ad (k - 1) (D (k - 2) (w (k - 2))) = _
    rw [(hDw (le_refl _)).2 (by omega), show k - 2 - 1 = k - 3 by omega, map_smul, smul_smul]
  have hDu_last : D (k - 1) u = (1 - ζ⁻¹ * ζ⁻¹) • w (k - 2) := by
    rw [hu_eq]
    change nicholsSkewDeriv q (idx (k - 1)) (nicholsBraidedAdjoint q (idx (k - 1)) (w (k - 2))) = _
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_self, hw_TS, show k - 2 + 1 = k - 1 by omega,
      hprod_u]
    change (w (k - 2) - (ζ⁻¹ * ζ⁻¹) • w (k - 2)) +
        q (idx (k - 1)) (idx (k - 1)) • ad (k - 1) (D (k - 1) (w (k - 2))) = _
    rw [(hDw (le_refl _)).1 (by omega) (by omega), map_zero, smul_zero, add_zero]
    exact one_sub_smul_eq (ζ⁻¹ * ζ⁻¹) (w (k - 2))
  have hDv_last : ∀ {r : ℕ}, r ≤ k - 3 → D (k - 1) (v r) = (1 - ζ⁻¹) • w r := by
    intro r hr
    change nicholsSkewDeriv q (idx (k - 1)) (nicholsBraidedAdjoint q (idx (k - 1)) (w r)) = _
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_self, hw_TS, hprod_close_r hr]
    change (w r - ζ⁻¹ • w r) + q (idx (k - 1)) (idx (k - 1)) • ad (k - 1) (D (k - 1) (w r)) = _
    rw [(hDw (by omega)).1 (by omega) (by omega), map_zero, smul_zero, add_zero]
    exact one_sub_smul_eq ζ⁻¹ (w r)
  have hDv_zero : D 0 (v 0) = 0 := by
    have hji : idx 0 ≠ idx (k - 1) := fun heq ↦ by
      have := congrArg Fin.val heq; rw [hidx_val hk0, hidx_val (by omega)] at this; omega
    change nicholsSkewDeriv q (idx 0) (nicholsBraidedAdjoint q (idx (k - 1)) (w 0)) = 0
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne q hji]
    have h0 : D 0 (w 0) = 1 := nicholsSkewDeriv_ι_self q (idx 0)
    change q (idx (k - 1)) (idx 0) • ad (k - 1) (D 0 (w 0)) = 0
    rw [h0]
    simp [ad, nicholsBraidedAdjoint_apply]
  have hDv_step : ∀ {r : ℕ}, r + 1 ≤ k - 3 →
      D (r + 1) (v (r + 1)) = (q (idx (k - 1)) (idx (r + 1)) * (1 - ζ⁻¹)) • v r := by
    intro r hr
    have hji : idx (r + 1) ≠ idx (k - 1) := fun heq ↦ by
      have := congrArg Fin.val heq; rw [hidx_val (by omega), hidx_val (by omega)] at this; omega
    change nicholsSkewDeriv q (idx (r + 1)) (nicholsBraidedAdjoint q (idx (k - 1)) (w (r + 1))) = _
    rw [nicholsSkewDeriv_nicholsBraidedAdjoint_of_ne q hji]
    change q (idx (k - 1)) (idx (r + 1)) • ad (k - 1) (D (r + 1) (w (r + 1))) = _
    rw [(hDw (by omega)).2 (by omega), show r + 1 - 1 = r by omega, map_smul, smul_smul]
  let L : ℕ → (NicholsAlgebra q →ₗ[K] NicholsAlgebra q) :=
    Nat.rec (D 0) fun r prev ↦ prev.comp (D (r + 1))
  have hL_mul_left : ∀ (r : ℕ) {x : NicholsAlgebra q} {μ : ℕ → K},
      (∀ j ≤ r, D j x = 0) → (∀ j ≤ r, T j x = μ j • x) →
      ∀ y : NicholsAlgebra q, L r (x * y) = (∏ j ∈ Finset.range (r + 1), μ j) • (x * L r y) := by
    intro r
    induction r with
    | zero =>
      intro x μ hDx hTx y
      change D 0 (x * y) = _
      rw [Finset.range_one, Finset.prod_singleton, nicholsSkewDeriv_mul, hDx 0 (le_refl _),
        zero_mul, zero_add, hTx 0 (le_refl _), Algebra.smul_mul_assoc]
      rfl
    | succ r ih =>
      intro x μ hDx hTx y
      change L r (D (r + 1) (x * y)) = _
      rw [nicholsSkewDeriv_mul, hDx (r + 1) (le_refl _), zero_mul, zero_add,
        hTx (r + 1) (le_refl _), Algebra.smul_mul_assoc, map_smul,
        ih (fun j hj ↦ hDx j (by omega)) (fun j hj ↦ hTx j (by omega)), smul_smul,
        Finset.prod_range_succ _ (r + 1), mul_comm]
      rfl
  have hL_mul_right : ∀ (r : ℕ) {y : NicholsAlgebra q},
      (∀ j ≤ r, D j y = 0) → ∀ x : NicholsAlgebra q, L r (x * y) = L r x * y := by
    intro r
    induction r with
    | zero =>
      intro y hDy x
      change D 0 (x * y) = D 0 x * y
      rw [nicholsSkewDeriv_mul, hDy 0 (le_refl _), mul_zero, add_zero]
    | succ r ih =>
      intro y hDy x
      change L r (D (r + 1) (x * y)) = L r (D (r + 1) x) * y
      rw [nicholsSkewDeriv_mul, hDy (r + 1) (le_refl _), mul_zero, add_zero,
        ih (fun j hj ↦ hDy j (by omega))]
  have hL_v : ∀ {r : ℕ}, r ≤ k - 3 → L r (v r) = 0 := by
    intro r
    induction r with
    | zero => intro _; exact hDv_zero
    | succ r ih =>
      intro hr
      change L r (D (r + 1) (v (r + 1))) = 0
      rw [hDv_step hr, map_smul, ih (by omega), smul_zero]
  have hL_w : ∀ {r : ℕ}, r ≤ k - 3 → L r (w r) = (1 - ζ⁻¹) ^ r • (1 : NicholsAlgebra q) := by
    intro r
    induction r with
    | zero => intro _; simp [L, D, w]
    | succ r ih =>
      intro hr
      change L r (D (r + 1) (w (r + 1))) = _
      rw [(hDw (by omega)).2 (by omega), show r + 1 - 1 = r by omega, map_smul, ih (by omega),
        smul_smul, pow_succ']
  let lam : ℕ → K := fun j ↦ ∏ r ∈ Finset.range k, q (idx r) (idx j)
  have hu_T : ∀ j : ℕ, T j u = lam j • u := fun j ↦ by
    have h := hw_T j (k - 1)
    rwa [show k - 1 + 1 = k by omega] at h
  have hlam_prod : (∏ j ∈ Finset.range k, lam j) = 1 := by
    have hfin : (∏ j ∈ Finset.range k, lam j) = ∏ j : Fin k, ∏ i : Fin k, q i j := by
      have h1 : ∀ j : ℕ, lam j = ∏ i : Fin k, q i (idx j) := fun j ↦ by
        dsimp only [lam]
        rw [← Fin.prod_univ_eq_prod_range (fun i ↦ q (idx i) (idx j)) k]
        exact Finset.prod_congr rfl fun i _ ↦ by
          congr 1; exact Fin.ext (hidx_val i.isLt)
      simp_rw [h1]
      rw [← Fin.prod_univ_eq_prod_range (fun j ↦ ∏ i : Fin k, q i (idx j)) k]
      exact Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ by
        congr 1; exact Fin.ext (hidx_val j.isLt)
    rw [hfin]
    have hsq_prod : (∏ j : Fin k, ∏ i : Fin k, q i j) =
        (∏ i : Fin k, q i i) * (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
          mutualBraiding q i j) := by
      have hsplit : ∀ i : Fin k, (∏ j : Fin k, q i j) =
          q i i * (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), q i j) *
            (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), q i j) := fun i ↦ by
        classical
        have hunion : (Finset.univ : Finset (Fin k)) =
            insert i (Finset.univ.filter (fun j : Fin k ↦ i < j) ∪
              Finset.univ.filter (fun j : Fin k ↦ j < i)) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
            Finset.mem_filter, true_and, true_iff]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact Or.inr (Or.inl hlt)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hgt)
        have hnotmem : i ∉ Finset.univ.filter (fun j : Fin k ↦ i < j) ∪
            Finset.univ.filter (fun j : Fin k ↦ j < i) := by
          simp
        have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k ↦ i < j))
            (Finset.univ.filter (fun j : Fin k ↦ j < i)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
        conv_lhs => rw [hunion, Finset.prod_insert hnotmem, Finset.prod_union hdisj, ← mul_assoc]
      rw [Finset.prod_comm]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      rw [mul_assoc]
      congr 1
      have hswap : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), q i j) =
          ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), q j i := by
        calc (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), q i j)
            = ∏ i : Fin k, ∏ j : Fin k, (if j < i then q i j else 1) :=
              Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_filter]
          _ = ∏ j : Fin k, ∏ i : Fin k, (if j < i then q i j else 1) := Finset.prod_comm
          _ = ∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), q j i :=
              Finset.prod_congr rfl fun i _ ↦ by rw [Finset.prod_filter]
      rw [hswap, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ (mutualBraiding_def q i j).symm
    rw [hsq_prod]
    have hdiag_prod : (∏ i : Fin k, q i i) = ζ ^ k := by simp [hdiag]
    have hpair_prod : (∏ i : Fin k, ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
        mutualBraiding q i j) = (ζ⁻¹) ^ k := by
      have hstep : ∀ i : Fin k,
          (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), mutualBraiding q i j) =
            if i.val = 0 then (ζ⁻¹) ^ 2 else if i.val + 1 < k then ζ⁻¹ else 1 := fun i ↦ by
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte]
          let j1 : Fin k := ⟨1, by omega⟩
          let j2 : Fin k := ⟨k - 1, by omega⟩
          have hj12 : j1 ≠ j2 := fun h ↦ by
            have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
          have hmem1 : j1 ∈ Finset.univ.filter (fun j : Fin k ↦ i < j) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            change i.val < j1.val; dsimp [j1]; omega
          have hmem2 : j2 ∈ Finset.univ.filter (fun j : Fin k ↦ i < j) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            change i.val < j2.val; dsimp [j2]; omega
          have hsub : ({j1, j2} : Finset (Fin k)) ⊆ Finset.univ.filter (fun j : Fin k ↦ i < j) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.prod_subset hsub (fun x hx hnot ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            refine hnonedge i x (ne_of_lt hx) ?_ ?_
            · rw [hi0, Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]
              exact fun heq ↦ hnot.1 (Fin.ext heq.symm)
            · intro heq
              have hxlt : x.val < k := x.isLt
              by_cases hxk : x.val + 1 = k
              · exact hnot.2 (Fin.ext (by dsimp [j2]; omega))
              · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < k)] at heq; omega),
            Finset.prod_pair hj12, sq]
          congr 1
          · exact hedge i j1 (Or.inl (by rw [hi0, Nat.mod_eq_of_lt (by omega : 0 + 1 < k)]))
          · exact hedge i j2 (Or.inr (by
              dsimp [j2]; rw [show k - 1 + 1 = k by omega, Nat.mod_self, hi0]))
        · simp only [hi0, ↓reduceIte]
          by_cases hilt : i.val + 1 < k
          · simp only [hilt, ↓reduceIte]
            let j1 : Fin k := ⟨i.val + 1, hilt⟩
            have hj1mem : j1 ∈ Finset.univ.filter (fun j : Fin k ↦ i < j) := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, ?_⟩
              change i.val < i.val + 1; omega
            rw [Finset.prod_eq_single j1 (fun x hx hxj1 ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                refine hnonedge i x (ne_of_lt hx) ?_ ?_
                · rw [Nat.mod_eq_of_lt hilt]
                  exact fun heq ↦ hxj1 (Fin.ext heq.symm)
                · intro heq
                  by_cases hxk : x.val + 1 = k
                  · rw [hxk, Nat.mod_self] at heq; exact hi0 heq.symm
                  · rw [Nat.mod_eq_of_lt (by omega : x.val + 1 < k)] at heq
                    have : i.val < x.val := hx; omega)
              (fun h ↦ False.elim (h hj1mem))]
            exact hedge i j1 (Or.inl (by rw [Nat.mod_eq_of_lt hilt]))
          · simp only [hilt, ↓reduceIte]
            exact Finset.prod_eq_one fun x hx ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              have : i.val < x.val := hx; omega
      simp_rw [hstep]
      let fval : ℕ → K := fun i ↦ if i = 0 then (ζ⁻¹) ^ 2 else if i + 1 < k then ζ⁻¹ else 1
      change (∏ i : Fin k, fval i.val) = (ζ⁻¹) ^ k
      rw [Fin.prod_univ_eq_prod_range fval k]
      have hsplit1 : Finset.range k = Finset.range ((k - 1) + 1) := by congr 1; omega
      have hsplit2 : Finset.range (k - 1) = Finset.range ((k - 2) + 1) := by congr 1; omega
      have hlast : fval (k - 1) = 1 := by
        dsimp only [fval]; simp [show k - 1 ≠ 0 by omega, show ¬ (k - 1 + 1 < k) by omega]
      have hzero : fval 0 = (ζ⁻¹) ^ 2 := by dsimp only [fval]; simp
      have hmid : (∏ i ∈ Finset.range (k - 2), fval (i + 1)) = (ζ⁻¹) ^ (k - 2) := by
        calc (∏ i ∈ Finset.range (k - 2), fval (i + 1))
            = ∏ _i ∈ Finset.range (k - 2), ζ⁻¹ := Finset.prod_congr rfl fun i hi ↦ by
                simp only [Finset.mem_range] at hi
                simp [fval, show i + 1 + 1 < k by omega]
          _ = (ζ⁻¹) ^ (k - 2) := by rw [Finset.prod_const, Finset.card_range]
      rw [hsplit1, Finset.prod_range_succ, hlast, mul_one, hsplit2, Finset.prod_range_succ',
        hzero, hmid, ← pow_add, show k - 2 + 2 = k by omega]
    rw [hdiag_prod, hpair_prod, ← mul_pow, mul_inv_cancel₀ hζ0, one_pow]
  have hDu_pow_lt : ∀ (n : ℕ) {j : ℕ}, j ≤ k - 3 → D j (u ^ n) = 0 := fun n {j} hj ↦
    nicholsSkewDeriv_pow_eq_zero q (idx j) (hDu_lt hj) n
  have hDDlast_lt : ∀ (n : ℕ) {j : ℕ}, j ≤ k - 3 → D j (D (k - 1) (u ^ n)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro j _
      have h0 : D (k - 1) (1 : NicholsAlgebra q) = 0 := by
        simpa using nicholsSkewDeriv_algebraMap q (idx (k - 1)) (1 : K)
      rw [pow_zero, h0, map_zero]
    | succ n ih =>
      intro j hj
      rw [pow_succ', nicholsSkewDeriv_mul, hDu_last, hu_T, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, map_add, map_smul, map_smul, nicholsSkewDeriv_mul,
        nicholsSkewDeriv_mul, (hDw (le_refl _)).1 (by omega) (by omega), hDu_pow_lt n hj,
        hDu_lt hj, ih hj]
      simp
  have hLDprev : ∀ n : ℕ, L (k - 3) (D (k - 2) (u ^ n)) = 0 := by
    intro n
    induction n with
    | zero =>
      have h0 : D (k - 2) (1 : NicholsAlgebra q) = 0 := by
        simpa using nicholsSkewDeriv_algebraMap q (idx (k - 2)) (1 : K)
      rw [pow_zero, h0, map_zero]
    | succ n ih =>
      rw [pow_succ', nicholsSkewDeriv_mul, hDu_prev, hu_T, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, map_add, map_smul, map_smul,
        hL_mul_right (k - 3) (fun j hj ↦ hDu_pow_lt n hj), hL_v (le_refl _),
        hL_mul_left (k - 3) (fun j hj ↦ hDu_lt hj) (fun j _ ↦ hu_T j), ih]
      simp
  let cTot : K := q (idx (k - 1)) (idx (k - 2)) * (1 - ζ⁻¹) ^ (k - 1)
  have hcTot_ne : cTot ≠ 0 := by
    have hqne : q (idx (k - 1)) (idx (k - 2)) ≠ 0 := by
      intro h0
      have hm := hmut_edge_step (show k - 2 + 1 < k by omega)
      rw [show k - 2 + 1 = k - 1 by omega, mutualBraiding_def, h0, zero_mul] at hm
      exact inv_ne_zero hζ0 hm.symm
    have hsub : 1 - ζ⁻¹ ≠ 0 := sub_ne_zero.mpr fun heq ↦
      hζ1 (by rw [← inv_inv ζ, ← heq, inv_one])
    exact mul_ne_zero hqne (pow_ne_zero _ hsub)
  have hprod_split : (∏ j ∈ Finset.range (k - 2), lam j) * (lam (k - 2) * lam (k - 1)) = 1 := by
    rw [← mul_assoc, ← Finset.prod_range_succ, show k - 2 + 1 = k - 1 by omega,
      ← Finset.prod_range_succ, show k - 1 + 1 = k by omega]
    exact hlam_prod
  have hmain : ∀ n : ℕ, L (k - 3) (D (k - 1) (D (k - 2) (u ^ (n + 1)))) =
      (((n + 1 : ℕ) : K) * cTot) • u ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_one, pow_zero, hDu_prev, map_smul, hDv_last (le_refl _), map_smul, map_smul,
        hL_w (le_refl _), smul_smul, smul_smul]
      congr 1
      have hexp : (1 - ζ⁻¹) ^ (k - 1) = (1 - ζ⁻¹) * ((1 - ζ⁻¹) * (1 - ζ⁻¹) ^ (k - 3)) := by
        rw [show k - 1 = (k - 3) + 1 + 1 by omega, pow_succ, pow_succ]; ring
      simp only [cTot, hexp]; ring
    | succ n ih =>
      rw [pow_succ' u (n + 1), nicholsSkewDeriv_mul, hDu_prev, hu_T, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, map_add, map_smul, map_smul, nicholsSkewDeriv_mul,
        nicholsSkewDeriv_mul, hDv_last (le_refl _), hDu_last, hu_T]
      have hv_T : ∃ μv : K, T (k - 1) (v (k - 3)) = μv • v (k - 3) := by
        refine ⟨q (idx (k - 1)) (idx (k - 1)) * ∏ r ∈ Finset.range (k - 2),
            q (idx r) (idx (k - 1)), ?_⟩
        change nicholsColTwist q (idx (k - 1)) (nicholsBraidedAdjoint q (idx (k - 1)) (w (k - 3)))
          = _
        rw [nicholsColTwist_nicholsBraidedAdjoint, hw_T, show k - 3 + 1 = k - 2 by omega,
          map_smul, smul_smul]
      obtain ⟨μv, hμv⟩ := hv_T
      rw [hμv, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, map_add, map_smul, map_smul, map_add, map_smul, map_add,
        map_smul, map_smul, map_smul,
        hL_mul_right (k - 3) (fun j hj ↦ hDu_pow_lt (n + 1) hj), hL_w (le_refl _),
        hL_mul_right (k - 3) (fun j hj ↦ hDDlast_lt (n + 1) hj), hL_v (le_refl _),
        hL_mul_left (k - 3) (fun j hj ↦ (hDw (le_refl _)).1 (by omega) (by omega))
          (fun j _ ↦ hw_T j (k - 2)), hLDprev (n + 1),
        hL_mul_left (k - 3) (fun j hj ↦ hDu_lt hj) (fun j _ ↦ hu_T j), ih]
      simp only [zero_mul, mul_zero, smul_zero, add_zero, zero_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, one_mul, smul_smul, ← pow_succ' u n, show k - 3 + 1 = k - 2 by omega]
      rw [← add_smul]
      congr 1
      have hterm1 : q (idx (k - 1)) (idx (k - 2)) * (1 - ζ⁻¹) * ((1 - ζ⁻¹) * (1 - ζ⁻¹) ^ (k - 3)) =
          cTot := by
        have hexp : (1 - ζ⁻¹) ^ (k - 1) = (1 - ζ⁻¹) * ((1 - ζ⁻¹) * (1 - ζ⁻¹) ^ (k - 3)) := by
          rw [show k - 1 = (k - 3) + 1 + 1 by omega, pow_succ, pow_succ]; ring
        simp only [cTot, hexp]; ring
      have hterm2 : lam (k - 2) * (lam (k - 1) *
          ((∏ j ∈ Finset.range (k - 2), lam j) * (((n + 1 : ℕ) : K) * cTot))) =
          ((n + 1 : ℕ) : K) * cTot := by
        calc lam (k - 2) * (lam (k - 1) *
              ((∏ j ∈ Finset.range (k - 2), lam j) * (((n + 1 : ℕ) : K) * cTot)))
            = ((∏ j ∈ Finset.range (k - 2), lam j) * (lam (k - 2) * lam (k - 1))) *
                (((n + 1 : ℕ) : K) * cTot) := by ring
          _ = ((n + 1 : ℕ) : K) * cTot := by rw [hprod_split, one_mul]
      rw [hterm1, hterm2]
      push_cast; ring
  have hpow_ne : ∀ n : ℕ, u ^ n ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have h := hmain n
      rw [h0, map_zero, map_zero, map_zero] at h
      have hne : (((n + 1 : ℕ) : K) * cTot) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hcTot_ne
      exact ih ((smul_eq_zero.mp h.symm).resolve_left hne)
  exact not_finite_nichols_of_homogeneous_pow_ne_zero (by omega) hu_hom hpow_ne

end InducedCycleObstruction

/-! ### 3. Rank-Two Root-Vector Obstruction -/

section RankTwoObstruction

private theorem nicholsSkewDeriv_iterate_colTwist {I R : Type*} [CommRing R] (q : Matrix I I R)
    (k i : I) (j : ℕ) (x : NicholsAlgebra q) :
    (nicholsSkewDeriv q k)^[j] (nicholsColTwist q i x) =
      q k i ^ j • nicholsColTwist q i ((nicholsSkewDeriv q k)^[j] x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, nicholsSkewDeriv_nicholsColTwist,
      linearMap_iterate_smul, ih, Function.iterate_succ_apply, smul_smul, pow_succ']

private theorem nicholsSkewDeriv_iterate_mul_of_vanish {I R : Type*} [CommRing R]
    (q : Matrix I I R) (i₀ i₁ : I) (m : ℕ) :
    ∀ x y : NicholsAlgebra q,
      (∀ j < m, nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[j] x) = 0) →
      (∀ j < m, nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[j] y) = 0) →
      nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[m] (x * y)) =
        nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[m] x) * y +
          nicholsColTwist q i₁ ((nicholsColTwist q i₀)^[m] x) *
            nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[m] y) := by
  induction m with
  | zero =>
    intro x y _ _
    simpa using nicholsSkewDeriv_mul q i₁ x y
  | succ m ih =>
    intro x y hx hy
    have hDx : ∀ j < m,
        nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[j] (nicholsSkewDeriv q i₀ x)) = 0 := by
      intro j hj
      rw [← Function.iterate_succ_apply (nicholsSkewDeriv q i₀) j x]
      exact hx (j + 1) (by omega)
    have hDy : ∀ j < m,
        nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[j] (nicholsSkewDeriv q i₀ y)) = 0 := by
      intro j hj
      rw [← Function.iterate_succ_apply (nicholsSkewDeriv q i₀) j y]
      exact hy (j + 1) (by omega)
    have hTx : ∀ j < m + 1,
        nicholsSkewDeriv q i₁ ((nicholsSkewDeriv q i₀)^[j] (nicholsColTwist q i₀ x)) = 0 := by
      intro j hj
      rw [nicholsSkewDeriv_iterate_colTwist, map_smul, nicholsSkewDeriv_nicholsColTwist, hx j hj,
        map_zero, smul_zero, smul_zero]
    rw [Function.iterate_succ_apply (nicholsSkewDeriv q i₀) m (x * y), nicholsSkewDeriv_mul,
      linearMap_iterate_add, map_add,
      ih (nicholsSkewDeriv q i₀ x) y hDx (fun j hj ↦ hy j (by omega)),
      ih (nicholsColTwist q i₀ x) (nicholsSkewDeriv q i₀ y) (fun j hj ↦ hTx j (by omega)) hDy,
      hy m (Nat.lt_succ_self m), hTx m (Nat.lt_succ_self m), mul_zero, zero_mul, add_zero,
      zero_add, ← Function.iterate_succ_apply (nicholsSkewDeriv q i₀) m x,
      ← Function.iterate_succ_apply (nicholsSkewDeriv q i₀) m y,
      ← Function.iterate_succ_apply (nicholsColTwist q i₀) m x]

/-- **Lemma B (Rank-2 root-vector obstruction)**: over a char-`0` field `K`, for a primitive `p`-th
root of unity `ζ`, if `q 0 0 = q 1 1 = ζ`, `mutualBraiding q 0 1 = ζ ^ v.val` (`v ≠ 0`), and
`1 ≤ a ≤ (-v : ZMod p).val` satisfies `a² + v a + 1 = 0` in `ZMod p`, then `NicholsAlgebra q` is
infinite-dimensional. -/
theorem not_finite_diagonal_of_rankTwo_rootVector {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [Fact p.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {q : Matrix (Fin 2) (Fin 2) K}
    (hq00 : q 0 0 = ζ) (hq11 : q 1 1 = ζ) {v : ZMod p}
    (hmut : mutualBraiding q 0 1 = ζ ^ v.val) {a : ℕ} (ha1 : 1 ≤ a)
    (ha_le : a ≤ (-v : ZMod p).val) (ha_eq : (a : ZMod p) ^ 2 + v * (a : ZMod p) + 1 = 0) :
    ¬ Module.Finite K (NicholsAlgebra q) := by
  have hp : p.Prime := Fact.out
  let u : NicholsAlgebra q := nicholsRootVector q 0 1 a
  have hu_hom : u ∈ nicholsHomogeneousSubmodule q (a + 1) := by
    rw [show u = NicholsAlgebra.mk q (rootVector q 0 1 a) from (mk_rootVector q 0 1 a).symm]
    exact mk_mem_nicholsHomogeneousSubmodule q (rootVector_mem_homogeneousSubmodule q 0 1 a)
  have hD0_root : ∀ j ≤ a, ∃ c : K,
      (nicholsSkewDeriv q 0)^[j] u = c • nicholsRootVector q 0 1 (a - j) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨1, by simp [u]⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ := ih (by omega)
      refine ⟨c * serreFactor q 0 1 (a - (j + 1)), ?_⟩
      rw [Function.iterate_succ_apply', hc, map_smul, show a - j = (a - (j + 1)) + 1 by omega,
        nicholsSkewDeriv_nicholsRootVector_self_succ q (show (0 : Fin 2) ≠ 1 by decide), smul_smul]
  have hu_van : ∀ j < a, nicholsSkewDeriv q 1 ((nicholsSkewDeriv q 0)^[j] u) = 0 := by
    intro j hj
    obtain ⟨c, hc⟩ := hD0_root j (by omega)
    rw [hc, map_smul,
      nicholsSkewDeriv_nicholsRootVector_of_ne q (show (1 : Fin 2) ≠ 0 by decide) (by omega),
      smul_zero]
  have hpow_van : ∀ (n : ℕ) {j : ℕ}, j < a →
      nicholsSkewDeriv q 1 ((nicholsSkewDeriv q 0)^[j] (u ^ n)) = 0 := by
    intro n
    induction n with
    | zero =>
      intro j _
      have h1 : ∀ r : ℕ, (nicholsSkewDeriv q 0)^[r] (1 : NicholsAlgebra q) =
          if r = 0 then 1 else 0 := fun r ↦ by
        cases r with
        | zero => rfl
        | succ r =>
          rw [Function.iterate_succ_apply, show (1 : NicholsAlgebra q) =
              algebraMap K (NicholsAlgebra q) 1 from rfl, nicholsSkewDeriv_algebraMap]
          have h0 : ∀ s : ℕ, (nicholsSkewDeriv q 0)^[s] (0 : NicholsAlgebra q) = 0 := fun s ↦ by
            induction s with
            | zero => rfl
            | succ s ihs => rw [Function.iterate_succ_apply', ihs, map_zero]
          simp [h0]
      rw [pow_zero, h1]
      split_ifs
      · simpa using nicholsSkewDeriv_algebraMap q 1 (1 : K)
      · exact map_zero _
    | succ n ih =>
      intro j hj
      rw [pow_succ', nicholsSkewDeriv_iterate_mul_of_vanish q 0 1 j u (u ^ n)
        (fun r hr ↦ hu_van r (by omega)) (fun r hr ↦ ih (by omega)), hu_van j hj, ih hj,
        zero_mul, mul_zero, add_zero]
  have hiter_mk : ∀ (r : ℕ) (x : FreeAlgebra K (Fin 2)),
      (nicholsSkewDeriv q 0)^[r] (NicholsAlgebra.mk q x) =
        NicholsAlgebra.mk q (iteratedSkewDeriv q (List.replicate r 0) x) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro x
      rw [Function.iterate_succ_apply', ih, List.replicate_succ, iteratedSkewDeriv_cons_apply,
        nicholsSkewDeriv_mk]
  have hD1_D0a_u : nicholsSkewDeriv q 1 ((nicholsSkewDeriv q 0)^[a] u) =
      serreProd q 0 1 (a - 1) • (1 : NicholsAlgebra q) := by
    rw [show u = NicholsAlgebra.mk q (rootVector q 0 1 a) from (mk_rootVector q 0 1 a).symm,
      hiter_mk]
    conv_lhs => rw [show a = (a - 1) + 1 by omega]
    rw [iteratedSkewDeriv_replicate_rootVector_succ q (show (0 : Fin 2) ≠ 1 by decide),
      map_smul, NicholsAlgebra.mk_ι, map_smul, nicholsSkewDeriv_ι_self]
  have hT_u : nicholsColTwist q 1 ((nicholsColTwist q 0)^[a] u) = u := by
    have hT0_iter : ∀ r : ℕ, (nicholsColTwist q 0)^[r] u = ((q 0 0 ^ a * q 1 0) ^ r) • u := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', ih, map_smul,
          nicholsColTwist_nicholsRootVector q 0 0 1 a, smul_smul, pow_succ]
    rw [hT0_iter a, map_smul, nicholsColTwist_nicholsRootVector q 1 0 1 a, smul_smul]
    have hcoeff : (q 0 0 ^ a * q 1 0) ^ a * (q 0 1 ^ a * q 1 1) = 1 := by
      have hexpr : (q 0 0 ^ a * q 1 0) ^ a * (q 0 1 ^ a * q 1 1) =
          ζ ^ (a ^ 2 + v.val * a + 1) := by
        calc (q 0 0 ^ a * q 1 0) ^ a * (q 0 1 ^ a * q 1 1)
            = (q 0 0 ^ a) ^ a * (q 0 1 * q 1 0) ^ a * q 1 1 := by ring
          _ = (ζ ^ a) ^ a * (mutualBraiding q 0 1) ^ a * ζ := by
              rw [hq00, hq11, mutualBraiding_def]
          _ = ζ ^ (a ^ 2 + v.val * a + 1) := by
              rw [hmut, ← pow_mul, ← pow_mul, sq, pow_succ, ← pow_add]
      rw [hexpr, hζ.pow_eq_one_iff_dvd]
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [ZMod.natCast_zmod_val, mul_comm] using ha_eq
    rw [hcoeff, one_smul]
  have hserre_ne : serreProd q 0 1 (a - 1) ≠ 0 := by
    rw [serreProd_def, Finset.prod_ne_zero_iff]
    intro s hs
    simp only [Finset.mem_range] at hs
    have hsa : s < a := by omega
    have hnegv_lt : (-v : ZMod p).val < p := ZMod.val_lt _
    rw [serreFactor_def, hq00, hmut]
    refine mul_ne_zero ?_ ?_
    · have hqord : quantumTruncOrder ζ = (p : ℕ∞) := hζ.quantumTruncOrder_eq hp.two_le
      exact qInt_ne_zero_of_lt_quantumTruncOrder (by omega)
        (by rw [hqord]; exact_mod_cast (by omega : s + 1 < p))
    · refine sub_ne_zero.mpr fun h1 ↦ ?_
      rw [← pow_add] at h1
      have hdvd : p ∣ s + v.val := (hζ.pow_eq_one_iff_dvd _).mp h1.symm
      have hz : ((s + v.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      have hseq : (s : ZMod p) = -v := eq_neg_of_add_eq_zero_left hz
      have hval := congrArg ZMod.val hseq
      rw [ZMod.val_natCast_of_lt (by omega : s < p)] at hval
      omega
  have hmain : ∀ n : ℕ, nicholsSkewDeriv q 1 ((nicholsSkewDeriv q 0)^[a] (u ^ (n + 1))) =
      (((n + 1 : ℕ) : K) * serreProd q 0 1 (a - 1)) • u ^ n := by
    intro n
    induction n with
    | zero => simpa using hD1_D0a_u
    | succ n ih =>
      rw [pow_succ' u (n + 1),
        nicholsSkewDeriv_iterate_mul_of_vanish q 0 1 a u (u ^ (n + 1)) hu_van
          (fun j hj ↦ hpow_van (n + 1) hj),
        hD1_D0a_u, hT_u, ih, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
        ← pow_succ' u n, ← add_smul]
      congr 1
      push_cast; ring
  have hpow_ne : ∀ n : ℕ, u ^ n ≠ 0 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h0
      have h := hmain n
      rw [h0] at h
      have h0_iter : ∀ r : ℕ, (nicholsSkewDeriv q 0)^[r] (0 : NicholsAlgebra q) = 0 := fun r ↦ by
        induction r with
        | zero => rfl
        | succ r ihr => rw [Function.iterate_succ_apply', ihr, map_zero]
      rw [h0_iter a, map_zero] at h
      have hne : (((n + 1 : ℕ) : K) * serreProd q 0 1 (a - 1)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hserre_ne
      exact ih ((smul_eq_zero.mp h.symm).resolve_left hne)
  exact not_finite_nichols_of_homogeneous_pow_ne_zero (by omega) hu_hom hpow_ne

end RankTwoObstruction

/-! ### 4. Minimal Induced Cycle Extraction -/

section MinimalInducedCycle

/-- Extract an induced (chordless) cycle of length `k ≥ 3` from any injective cycle of length
`d ≥ 3` in a symmetric graph. -/
theorem exists_induced_cycle_of_cycle {α : Type*} {adj : α → α → Prop}
    (hsym : ∀ a b, adj a b → adj b a) {d : ℕ} (hd : 3 ≤ d) (f : Fin d → α)
    (hfinj : Function.Injective f)
    (hfadj : ∀ i : Fin d, adj (f i) (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (k : ℕ) (_ : 3 ≤ k) (g : Fin k → α), Function.Injective g ∧
      (∀ i j : Fin k, ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) → adj (g i) (g j)) ∧
      (∀ i j : Fin k, i ≠ j → (i.val + 1) % k ≠ j.val → (j.val + 1) % k ≠ i.val →
        ¬ adj (g i) (g j)) := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (hk : 3 ≤ k) (g : Fin k → α), Function.Injective g ∧
    ∀ i : Fin k, adj (g i) (g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
  have hex : ∃ k, P k := ⟨d, hd, f, hfinj, hfadj⟩
  let k := Nat.find hex
  have hspec : P k := Nat.find_spec hex
  obtain ⟨hk, g, hginj, hgadj⟩ := hspec
  refine ⟨k, hk, g, hginj, ?_, ?_⟩
  · intro i j hij
    rcases hij with h1 | h2
    · have hj : j = ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hj]; exact hgadj i
    · have hi : i = ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      rw [hi]; exact hsym _ _ (hgadj j)
  · intro i j hij h1 h2 hadj
    have hlt_chord : ∀ a b : Fin k, a.val < b.val → (a.val + 1) % k ≠ b.val →
        (b.val + 1) % k ≠ a.val → adj (g a) (g b) → False := by
      intro a b hab h1' h2' hadj'
      have hdiff_ge : 2 ≤ b.val - a.val := by
        by_contra hlt
        have heq : a.val + 1 = b.val := by omega
        exact h1' (by rw [heq, Nat.mod_eq_of_lt b.isLt])
      have hdiff_le : b.val - a.val ≤ k - 2 := by
        by_contra hgt
        have ha0 : a.val = 0 := by omega
        have hb1 : b.val + 1 = k := by omega
        exact h2' (by rw [hb1, Nat.mod_self, ha0])
      let r : ℕ := b.val - a.val + 1
      have hr3 : 3 ≤ r := by omega
      have hrk : r < k := by omega
      let g' : Fin r → α := fun t ↦ g ⟨a.val + t.val, by omega⟩
      have hg'inj : Function.Injective g' := fun t₁ t₂ ht ↦ by
        have hval := congrArg Fin.val (hginj ht)
        dsimp only at hval
        exact Fin.ext (by omega)
      have hg'adj : ∀ t : Fin r, adj (g' t) (g' ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
        intro t
        by_cases htlast : t.val + 1 < r
        · have hmod : (t.val + 1) % r = t.val + 1 := Nat.mod_eq_of_lt htlast
          have hstep := hgadj ⟨a.val + t.val, by omega⟩
          have hmodk : (a.val + t.val + 1) % k = a.val + (t.val + 1) :=
            Nat.mod_eq_of_lt (by omega)
          have hfin : (⟨(a.val + t.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
              ⟨a.val + (t.val + 1) % r, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [g', hfin] using hstep
        · have ht_eq : t.val = b.val - a.val := by omega
          have hmod : (t.val + 1) % r = 0 := by
            rw [show t.val + 1 = r by omega, Nat.mod_self]
          have hgt : g' t = g b := by
            dsimp [g']; congr 1; exact Fin.ext (by dsimp; omega)
          have hg0 : g' ⟨(t.val + 1) % r, Nat.mod_lt _ (by omega)⟩ = g a := by
            dsimp [g']; congr 1; exact Fin.ext (by dsimp; omega)
          rw [hgt, hg0]
          exact hsym _ _ hadj'
      exact Nat.find_min hex hrk ⟨hr3, g', hg'inj, hg'adj⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_chord i j hlt h1 h2 hadj
    · exact hlt_chord j i hgt h2 h1 (hsym _ _ hadj)

end MinimalInducedCycle

end NicholsAlgebra
