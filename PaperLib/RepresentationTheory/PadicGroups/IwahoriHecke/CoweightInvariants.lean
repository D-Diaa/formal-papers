module

public import PaperLib.RepresentationTheory.PadicGroups.IwahoriHecke.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.PiLex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Weyl-Invariant Coweight Algebras, Lexicographic Torsion-Freeness, and Demazure Operators

This module establishes the commutative-algebraic foundations on the coweight group algebra
$R[X_*(T_n)] = \text{MonoidAlgebra } R\ (\text{Multiplicative } (\text{CoweightLattice } n))$
underlying the Bernstein–Lusztig presentation and Bernstein's center theorem for
$\mathrm{GL}_n(F)$:

1. **Weyl action and invariant subalgebra**: the `R`-algebra automorphism action
   `PadicGroups.coweightGroupAlgAct` of `S_n` on `R[X_*(T_n)]`, the invariant subalgebra
   `PadicGroups.wInvariantCoweightSubalgebra R n`, the adjacent-transposition criterion
   `PadicGroups.mem_wInvariantCoweightSubalgebra_iff_adjacent`, and generation over arbitrary
   commutative rings by distinct-element orbit sums `PadicGroups.coweightOrbitSum`.
2. **Lexicographic non-zero-divisor lemma**: over any integral domain `R`, binomials `1 - c e^δ`
   (`δ ≠ 0`, `c ≠ 0`) and `e^μ - e^ν` (`μ ≠ ν`) are non-zero-divisors in `R[X_*(T_n)]`
   (`PadicGroups.one_sub_single_mul_eq_zero_iff`, `PadicGroups.single_sub_single_mul_eq_zero_iff`).
3. **Simple coroots and Demazure–Lusztig operators**: simple coroots `PadicGroups.simpleCoroot` and
   the explicit `R`-linear divided-difference operator `PadicGroups.coweightDemazureOp` satisfying
   `(1 - e^{-α_i^∨}) Δ_i(f) = f - s_i(f)` (`PadicGroups.coweightDemazureOp_spec`).

## Main declarations

* `PadicGroups.coweightPermMulEquiv`, `PadicGroups.coweightGroupAlgAct`,
  `PadicGroups.wInvariantCoweightSubalgebra`,
  `PadicGroups.mem_wInvariantCoweightSubalgebra_iff_adjacent`
* `PadicGroups.coweightOrbit`, `PadicGroups.coweightOrbitSum`,
  `PadicGroups.wInvariantCoweightSubalgebra_toSubmodule_eq_span_orbitSum`,
  `PadicGroups.wInvariantCoweightSubalgebra_eq_adjoin_orbitSum`
* `PadicGroups.one_sub_single_mul_eq_zero_iff`, `PadicGroups.single_sub_single_mul_eq_zero_iff`
* `PadicGroups.simpleCoroot`, `PadicGroups.coweightDemazureOp`,
  `PadicGroups.coweightDemazureOp_spec`, `PadicGroups.coweightDemazureOp_eq_zero_iff`

## References

* G. Lusztig (1989), *Affine Hecke algebras and their graded version*, J. Amer. Math. Soc. 2,
  599–635.
* N. Chriss and V. Ginzburg (1997), *Representation Theory and Complex Geometry*, Birkhäuser,
  Chapter 7.
-/

@[expose] public section

namespace PadicGroups

/-! ### 1. Weyl Action on Coweight Group Algebras and the Invariant Subalgebra -/

/-- Multiplicative group automorphism of `Multiplicative (CoweightLattice n)` induced by the
coordinate permutation action `coweightPermAct σ` of `σ ∈ S_n`. -/
def coweightPermMulEquiv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Multiplicative (CoweightLattice n) ≃* Multiplicative (CoweightLattice n) where
  toFun m := Multiplicative.ofAdd (coweightPermAct σ (Multiplicative.toAdd m))
  invFun m := Multiplicative.ofAdd (coweightPermAct σ⁻¹ (Multiplicative.toAdd m))
  left_inv m := by
    change Multiplicative.ofAdd
      (coweightPermAct σ⁻¹ (coweightPermAct σ (Multiplicative.toAdd m))) = m
    rw [← coweightPermAct_mul, inv_mul_cancel, coweightPermAct_one]
    rfl
  right_inv m := by
    change Multiplicative.ofAdd
      (coweightPermAct σ (coweightPermAct σ⁻¹ (Multiplicative.toAdd m))) = m
    rw [← coweightPermAct_mul, mul_inv_cancel, coweightPermAct_one]
    rfl
  map_mul' m₁ m₂ := by
    change Multiplicative.ofAdd
        (coweightPermAct σ (Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂)) =
      Multiplicative.ofAdd (coweightPermAct σ (Multiplicative.toAdd m₁)) *
        Multiplicative.ofAdd (coweightPermAct σ (Multiplicative.toAdd m₂))
    rw [coweightPermAct_add, ofAdd_add]

@[simp]
theorem coweightPermMulEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n) :
    coweightPermMulEquiv n σ (Multiplicative.ofAdd μ) =
      Multiplicative.ofAdd (coweightPermAct σ μ) :=
  rfl

@[simp]
theorem coweightPermMulEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (coweightPermMulEquiv n σ).symm = coweightPermMulEquiv n σ⁻¹ :=
  rfl

@[simp]
theorem coweightPermMulEquiv_one (n : ℕ) :
    coweightPermMulEquiv n 1 = MulEquiv.refl (Multiplicative (CoweightLattice n)) := by
  ext m k
  simp [coweightPermMulEquiv]

theorem coweightPermMulEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    coweightPermMulEquiv n (σ * τ) =
      (coweightPermMulEquiv n τ).trans (coweightPermMulEquiv n σ) := by
  ext m k
  simp [coweightPermMulEquiv, coweightPermAct_mul]

/-- The `R`-algebra automorphism of `MonoidAlgebra R (Multiplicative (CoweightLattice n))`
induced by the left action of `σ ∈ S_n` on coweights. -/
noncomputable def coweightGroupAlgAct (R : Type*) [CommRing R] (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) ≃ₐ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  MonoidAlgebra.domCongr R R (coweightPermMulEquiv n σ)

@[simp]
theorem coweightGroupAlgAct_single (R : Type*) [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (μ : CoweightLattice n) (r : R) :
    coweightGroupAlgAct R n σ (MonoidAlgebra.single (Multiplicative.ofAdd μ) r) =
      MonoidAlgebra.single (Multiplicative.ofAdd (coweightPermAct σ μ)) r := by
  simp [coweightGroupAlgAct]

@[simp]
theorem coeff_coweightGroupAlgAct (R : Type*) [CommRing R] {n : ℕ} (σ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) (μ : CoweightLattice n) :
    (coweightGroupAlgAct R n σ f).coeff (Multiplicative.ofAdd μ) =
      f.coeff (Multiplicative.ofAdd (coweightPermAct σ⁻¹ μ)) := by
  simp [coweightGroupAlgAct]

@[simp]
theorem coweightGroupAlgAct_one (R : Type*) [CommRing R] {n : ℕ}
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    coweightGroupAlgAct R n 1 f = f := by
  simp [coweightGroupAlgAct]

theorem coweightGroupAlgAct_mul (R : Type*) [CommRing R] {n : ℕ} (σ τ : Equiv.Perm (Fin n))
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    coweightGroupAlgAct R n (σ * τ) f =
      coweightGroupAlgAct R n σ (coweightGroupAlgAct R n τ f) := by
  rw [coweightGroupAlgAct, coweightPermMulEquiv_mul, ← MonoidAlgebra.trans_domCongr_domCongr]
  rfl

/-- The `S_n`-invariant subalgebra `R[X_*(T_n)]^{S_n}` of the coweight group algebra. -/
noncomputable def wInvariantCoweightSubalgebra (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra R (MonoidAlgebra R (Multiplicative (CoweightLattice n))) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), coweightGroupAlgAct R n σ f = f}
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  one_mem' σ := map_one (coweightGroupAlgAct R n σ)
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' σ := map_zero (coweightGroupAlgAct R n σ)
  algebraMap_mem' r σ := (coweightGroupAlgAct R n σ).commutes r

@[simp]
theorem mem_wInvariantCoweightSubalgebra_iff {R : Type*} [CommRing R] {n : ℕ}
    {f : MonoidAlgebra R (Multiplicative (CoweightLattice n))} :
    f ∈ wInvariantCoweightSubalgebra R n ↔
      ∀ σ : Equiv.Perm (Fin n), coweightGroupAlgAct R n σ f = f :=
  Iff.rfl

/-- `Equiv.Perm (Fin n)` is generated as a submonoid by adjacent transpositions
`Equiv.swap i ⟨i.val + 1, hi⟩`. -/
theorem perm_mclosure_adjacent_swaps (n : ℕ) :
    Submonoid.closure
      {σ : Equiv.Perm (Fin n) | ∃ (i : Fin n) (hi : i.val + 1 < n),
        σ = Equiv.swap i ⟨i.val + 1, hi⟩} = ⊤ := by
  cases n with
  | zero =>
    rw [eq_top_iff]
    intro σ _
    rw [Subsingleton.elim σ 1]
    exact Submonoid.one_mem _
  | succ m =>
    have hrange :
        (Set.range fun i : Fin m ↦ Equiv.swap i.castSucc i.succ) ⊆
          {σ : Equiv.Perm (Fin (m + 1)) | ∃ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
            σ = Equiv.swap i ⟨i.val + 1, hi⟩} := by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Nat.succ_lt_succ i.isLt, rfl⟩
    rw [eq_top_iff, ← Equiv.Perm.mclosure_swap_castSucc_succ m]
    exact Submonoid.closure_mono hrange

/-- An element of `R[X_*(T_n)]` is `S_n`-invariant if and only if it is fixed by every adjacent
transposition `(i, i + 1)`. -/
theorem mem_wInvariantCoweightSubalgebra_iff_adjacent {R : Type*} [CommRing R] {n : ℕ}
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    f ∈ wInvariantCoweightSubalgebra R n ↔
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        coweightGroupAlgAct R n (Equiv.swap i ⟨i.val + 1, hi⟩) f = f := by
  refine ⟨fun hf i hi ↦ hf (Equiv.swap i ⟨i.val + 1, hi⟩), fun hadj ↦ ?_⟩
  rw [mem_wInvariantCoweightSubalgebra_iff]
  let M : Submonoid (Equiv.Perm (Fin n)) :=
    { carrier := {σ | coweightGroupAlgAct R n σ f = f}
      one_mem' := coweightGroupAlgAct_one R f
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change coweightGroupAlgAct R n (σ * τ) f = f
        rw [coweightGroupAlgAct_mul, hτ, hσ] }
  have htop : M = ⊤ := by
    rw [eq_top_iff, ← perm_mclosure_adjacent_swaps n, Submonoid.closure_le]
    rintro σ ⟨i, hi, rfl⟩
    exact hadj i hi
  intro σ
  have hmem : σ ∈ M := by
    rw [htop]
    trivial
  exact hmem

/-- The finite `S_n`-orbit `{σ • μ | σ ∈ S_n}` of a coweight `μ ∈ X_*(T_n)`. -/
noncomputable def coweightOrbit {n : ℕ} (μ : CoweightLattice n) : Finset (CoweightLattice n) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin n) ↦ coweightPermAct σ μ

@[simp]
theorem mem_coweightOrbit_iff {n : ℕ} {μ ν : CoweightLattice n} :
    ν ∈ coweightOrbit μ ↔ ∃ σ : Equiv.Perm (Fin n), coweightPermAct σ μ = ν := by
  simp [coweightOrbit]

theorem self_mem_coweightOrbit {n : ℕ} (μ : CoweightLattice n) : μ ∈ coweightOrbit μ :=
  mem_coweightOrbit_iff.mpr ⟨1, coweightPermAct_one μ⟩

/-- The distinct-element `S_n`-orbit sum `∑_{ν ∈ S_n · μ} e^ν` in `R[X_*(T_n)]`. -/
noncomputable def coweightOrbitSum (R : Type*) [CommRing R] {n : ℕ} (μ : CoweightLattice n) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  ∑ ν ∈ coweightOrbit μ, MonoidAlgebra.single (Multiplicative.ofAdd ν) 1

theorem coeff_coweightOrbitSum (R : Type*) [CommRing R] {n : ℕ} (μ ν : CoweightLattice n) :
    (coweightOrbitSum R μ).coeff (Multiplicative.ofAdd ν) =
      if ν ∈ coweightOrbit μ then 1 else 0 := by
  classical
  unfold coweightOrbitSum
  rw [MonoidAlgebra.coeff_sum]
  change Finsupp.lapply (R := R) (Multiplicative.ofAdd ν)
      (∑ τ ∈ coweightOrbit μ, (MonoidAlgebra.single (Multiplicative.ofAdd τ) 1).coeff) =
    if ν ∈ coweightOrbit μ then 1 else 0
  rw [map_sum]
  simp only [Finsupp.lapply_apply, MonoidAlgebra.coeff_single]
  split_ifs with hν
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro τ _ hτ
      have hne : Multiplicative.ofAdd ν ≠ Multiplicative.ofAdd τ :=
        fun h ↦ hτ (Multiplicative.ofAdd.injective h).symm
      exact Finsupp.single_eq_of_ne hne
    · intro hnot
      exact absurd hν hnot
  · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : Multiplicative.ofAdd ν ≠ Multiplicative.ofAdd τ :=
      fun h ↦ hν (Multiplicative.ofAdd.injective h ▸ hτ)
    exact Finsupp.single_eq_of_ne hne

/-- Every orbit sum `coweightOrbitSum R μ` lies in `wInvariantCoweightSubalgebra R n`. -/
theorem coweightOrbitSum_mem_wInvariantCoweightSubalgebra (R : Type*) [CommRing R] {n : ℕ}
    (μ : CoweightLattice n) :
    coweightOrbitSum R μ ∈ wInvariantCoweightSubalgebra R n := by
  rw [mem_wInvariantCoweightSubalgebra_iff]
  intro σ
  ext m
  obtain ⟨ν, rfl⟩ : ∃ ν : CoweightLattice n, Multiplicative.ofAdd ν = m :=
    ⟨Multiplicative.toAdd m, rfl⟩
  rw [coeff_coweightGroupAlgAct, coeff_coweightOrbitSum, coeff_coweightOrbitSum]
  have horb : coweightPermAct σ⁻¹ ν ∈ coweightOrbit μ ↔ ν ∈ coweightOrbit μ := by
    simp only [mem_coweightOrbit_iff]
    refine ⟨fun ⟨τ, hτ⟩ ↦ ⟨σ * τ, ?_⟩, fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ, ?_⟩⟩
    · rw [coweightPermAct_mul, hτ, ← coweightPermAct_mul, mul_inv_cancel, coweightPermAct_one]
    · rw [coweightPermAct_mul, hτ]
  simp only [horb]

private theorem mem_span_orbitSum_of_support_card {R : Type*} [CommRing R] {n : ℕ} :
    ∀ (k : ℕ) (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))),
      f.coeff.support.card ≤ k →
      f ∈ wInvariantCoweightSubalgebra R n →
        f ∈ Submodule.span R (Set.range (coweightOrbitSum R (n := n))) := by
  classical
  intro k
  induction k with
  | zero =>
    intro f hcard _
    have hempty : f.coeff.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hf0 : f = 0 := by
      ext m
      exact Finsupp.notMem_support_iff.mp (hempty ▸ Finset.notMem_empty m)
    rw [hf0]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro f hcard hf
    by_cases hsupp : f.coeff.support.Nonempty
    · obtain ⟨m₀, hm₀⟩ := hsupp
      let μ₀ : CoweightLattice n := Multiplicative.toAdd m₀
      have hm₀_eq : Multiplicative.ofAdd μ₀ = m₀ := rfl
      let c : R := f.coeff m₀
      let g : MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
        f - c • coweightOrbitSum R μ₀
      have hg_inv : g ∈ wInvariantCoweightSubalgebra R n :=
        (wInvariantCoweightSubalgebra R n).sub_mem hf
          ((wInvariantCoweightSubalgebra R n).smul_mem
            (coweightOrbitSum_mem_wInvariantCoweightSubalgebra R μ₀) c)
      have hcoeff_orb : ∀ ν ∈ coweightOrbit μ₀, f.coeff (Multiplicative.ofAdd ν) = c := by
        intro ν hν
        obtain ⟨σ, rfl⟩ := mem_coweightOrbit_iff.mp hν
        have hact :=
          congrArg (fun x ↦ x.coeff (Multiplicative.ofAdd (coweightPermAct σ μ₀))) (hf σ)
        rw [coeff_coweightGroupAlgAct, ← coweightPermAct_mul, inv_mul_cancel,
          coweightPermAct_one, hm₀_eq] at hact
        exact hact.symm
      have hg_sub : g.coeff.support ⊆ f.coeff.support.erase m₀ := by
        intro m hm
        have hgm : g.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
        let ν : CoweightLattice n := Multiplicative.toAdd m
        have hνm : Multiplicative.ofAdd ν = m := rfl
        rw [← hνm] at hgm
        have hg_val :
            g.coeff (Multiplicative.ofAdd ν) =
              f.coeff (Multiplicative.ofAdd ν) -
                c * (if ν ∈ coweightOrbit μ₀ then (1 : R) else 0) := by
          simp [g, coeff_coweightOrbitSum]
        by_cases horb : ν ∈ coweightOrbit μ₀
        · exfalso
          simp only [horb, ↓reduceIte, mul_one, hcoeff_orb ν horb, sub_self] at hg_val
          exact hgm hg_val
        · simp only [horb, ↓reduceIte, mul_zero, sub_zero] at hg_val
          rw [hg_val, hνm] at hgm
          refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr hgm⟩
          intro heq
          apply horb
          have hν0 : ν = μ₀ := by simp [ν, μ₀, heq]
          rw [hν0]
          exact self_mem_coweightOrbit μ₀
      have hg_card : g.coeff.support.card ≤ k := by
        have h1 := Finset.card_le_card hg_sub
        have h2 := Finset.card_erase_add_one hm₀
        omega
      have hfeq : f = g + c • coweightOrbitSum R μ₀ := by simp [g]
      rw [hfeq]
      exact Submodule.add_mem _ (ih g hg_card hg_inv)
        (Submodule.smul_mem _ c (Submodule.subset_span ⟨μ₀, rfl⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsupp
      have hf0 : f = 0 := by
        ext m
        exact Finsupp.notMem_support_iff.mp (hsupp ▸ Finset.notMem_empty m)
      rw [hf0]
      exact Submodule.zero_mem _

/-- As an `R`-submodule, `wInvariantCoweightSubalgebra R n` is spanned by the distinct-element
`S_n`-orbit sums `coweightOrbitSum R μ` (`μ ∈ X_*(T_n)`). -/
theorem wInvariantCoweightSubalgebra_toSubmodule_eq_span_orbitSum
    (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra.toSubmodule (wInvariantCoweightSubalgebra R n) =
      Submodule.span R (Set.range (coweightOrbitSum R (n := n))) := by
  apply le_antisymm
  · intro f hf
    exact mem_span_orbitSum_of_support_card f.coeff.support.card f le_rfl hf
  · rw [Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    exact coweightOrbitSum_mem_wInvariantCoweightSubalgebra R μ

/-- The invariant subalgebra `wInvariantCoweightSubalgebra R n` is generated as an `R`-algebra by
the `S_n`-orbit sums `coweightOrbitSum R μ`. -/
theorem wInvariantCoweightSubalgebra_eq_adjoin_orbitSum (R : Type*) [CommRing R] (n : ℕ) :
    Algebra.adjoin R (Set.range (coweightOrbitSum R (n := n))) =
      wInvariantCoweightSubalgebra R n := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨μ, rfl⟩
    exact coweightOrbitSum_mem_wInvariantCoweightSubalgebra R μ
  · intro f hf
    have hspan : f ∈ Submodule.span R (Set.range (coweightOrbitSum R (n := n))) := by
      rw [← wInvariantCoweightSubalgebra_toSubmodule_eq_span_orbitSum]
      exact hf
    have hsub :
        Set.range (coweightOrbitSum R (n := n)) ⊆
          (Subalgebra.toSubmodule
            (Algebra.adjoin R (Set.range (coweightOrbitSum R (n := n)))) : Set _) :=
      Algebra.subset_adjoin
    exact (Submodule.span_le.mpr hsub) hspan

/-! ### 2. Lexicographic Non-Zero-Divisor Lemma, Simple Coroots, and Demazure Operators -/

private theorem toLex_add_lt_add_left {n : ℕ} (μ : CoweightLattice n)
    {x y : CoweightLattice n} (hxy : toLex x < toLex y) :
    toLex (μ + x) < toLex (μ + y) := by
  rcases hxy with ⟨i, hprev, hlt⟩
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hj_eq : x j = y j := hprev j hj
    change μ j + x j = μ j + y j
    rw [hj_eq]
  · have hi_lt : x i < y i := hlt
    change μ i + x i < μ i + y i
    omega

private theorem coeff_one_sub_single_mul_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {δ μ₀ : CoweightLattice n} {c : R} (hc : c ≠ 0)
    {f : MonoidAlgebra R (Multiplicative (CoweightLattice n))}
    (h_in : Multiplicative.ofAdd μ₀ ∈ f.coeff.support)
    (h_out : Multiplicative.ofAdd (μ₀ + δ) ∉ f.coeff.support) :
    (1 - MonoidAlgebra.single (Multiplicative.ofAdd δ) c) * f ≠ 0 := by
  intro hmul
  have hcoeff0 :
      (((1 - MonoidAlgebra.single (Multiplicative.ofAdd δ) c) * f).coeff
        (Multiplicative.ofAdd (μ₀ + δ))) = 0 := by
    rw [hmul, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h1 : (1 * f).coeff (Multiplicative.ofAdd (μ₀ + δ)) = 0 := by
    rw [one_mul]
    exact Finsupp.notMem_support_iff.mp h_out
  have hshift :
      (MonoidAlgebra.single (Multiplicative.ofAdd δ) c * f).coeff
          (Multiplicative.ofAdd (μ₀ + δ)) =
        c * f.coeff (Multiplicative.ofAdd μ₀) := by
    refine MonoidAlgebra.coeff_single_mul_eq_mul_coeff (Multiplicative.ofAdd μ₀) ?_
    intro m' _
    obtain ⟨ν, rfl⟩ : ∃ ν : CoweightLattice n, Multiplicative.ofAdd ν = m' :=
      ⟨Multiplicative.toAdd m', rfl⟩
    rw [← ofAdd_add, Multiplicative.ofAdd.injective.eq_iff,
      Multiplicative.ofAdd.injective.eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext k
      have hk := congrFun h k
      dsimp at hk
      omega
    · subst h
      abel
  rw [sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, h1, hshift, zero_sub,
    neg_eq_zero] at hcoeff0
  exact mul_ne_zero hc (Finsupp.mem_support_iff.mp h_in) hcoeff0

/-- **Lexicographic Non-Zero-Divisor Lemma**: over any integral domain `R`, if `δ ∈ X_*(T_n)` is
nonzero and `c ∈ R` is nonzero, then `1 - c e^δ` is a non-zero-divisor in `R[X_*(T_n)]`. -/
theorem one_sub_single_mul_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {δ : CoweightLattice n} (hδ : δ ≠ 0) {c : R} (hc : c ≠ 0)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    (1 - MonoidAlgebra.single (Multiplicative.ofAdd δ) c) * f = 0 ↔ f = 0 := by
  refine ⟨fun hmul ↦ ?_, fun hf ↦ by rw [hf, mul_zero]⟩
  by_contra hf
  have hsupp : f.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h0 ↦ hf (MonoidAlgebra.coeff_eq_zero.mp h0)
  let S : Finset (Lex (CoweightLattice n)) :=
    f.coeff.support.image fun m ↦ toLex (Multiplicative.toAdd m)
  have hS : S.Nonempty := hsupp.image _
  have hδ_lex : toLex (0 : CoweightLattice n) ≠ toLex δ := fun heq ↦
    hδ (toLex.injective heq).symm
  rcases lt_or_gt_of_ne hδ_lex with hpos | hneg
  · let x_max : Lex (CoweightLattice n) := S.max' hS
    let μ_max : CoweightLattice n := ofLex x_max
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    have hμ_in : Multiplicative.ofAdd μ_max ∈ f.coeff.support := by
      have hm_add : Multiplicative.toAdd m₀ = μ_max := toLex.injective hm₀_eq
      rw [← hm_add]
      exact hm₀
    have hμ_out : Multiplicative.ofAdd (μ_max + δ) ∉ f.coeff.support := by
      intro hin
      have hinS : toLex (μ_max + δ) ∈ S :=
        Finset.mem_image.mpr ⟨Multiplicative.ofAdd (μ_max + δ), hin, rfl⟩
      have hle : toLex (μ_max + δ) ≤ x_max := Finset.le_max' S _ hinS
      have hlt : x_max < toLex (μ_max + δ) := by
        simpa [μ_max] using toLex_add_lt_add_left μ_max hpos
      exact not_lt_of_ge hle hlt
    exact coeff_one_sub_single_mul_ne_zero hc hμ_in hμ_out hmul
  · let x_min : Lex (CoweightLattice n) := S.min' hS
    let μ_min : CoweightLattice n := ofLex x_min
    obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    have hμ_in : Multiplicative.ofAdd μ_min ∈ f.coeff.support := by
      have hm_add : Multiplicative.toAdd m₀ = μ_min := toLex.injective hm₀_eq
      rw [← hm_add]
      exact hm₀
    have hμ_out : Multiplicative.ofAdd (μ_min + δ) ∉ f.coeff.support := by
      intro hin
      have hinS : toLex (μ_min + δ) ∈ S :=
        Finset.mem_image.mpr ⟨Multiplicative.ofAdd (μ_min + δ), hin, rfl⟩
      have hle : x_min ≤ toLex (μ_min + δ) := Finset.min'_le S _ hinS
      have hlt : toLex (μ_min + δ) < x_min := by
        simpa [μ_min] using toLex_add_lt_add_left μ_min hneg
      exact not_lt_of_ge hle hlt
    exact coeff_one_sub_single_mul_ne_zero hc hμ_in hμ_out hmul

/-- Over any integral domain `R`, distinct coweight monomials `e^μ - e^ν` (`μ ≠ ν`) form a
non-zero-divisor in `R[X_*(T_n)]`. -/
theorem single_sub_single_mul_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {μ ν : CoweightLattice n} (hμν : μ ≠ ν)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    (MonoidAlgebra.single (Multiplicative.ofAdd μ) (1 : R) -
      MonoidAlgebra.single (Multiplicative.ofAdd ν) (1 : R)) * f = 0 ↔ f = 0 := by
  refine ⟨fun hmul ↦ ?_, fun hf ↦ by rw [hf, mul_zero]⟩
  have hδ : ν - μ ≠ 0 := sub_ne_zero.mpr hμν.symm
  have hunit :
      MonoidAlgebra.single (Multiplicative.ofAdd (-μ)) (1 : R) *
        ((MonoidAlgebra.single (Multiplicative.ofAdd μ) (1 : R) -
          MonoidAlgebra.single (Multiplicative.ofAdd ν) (1 : R)) * f) = 0 := by
    rw [hmul, mul_zero]
  have hfactor :
      MonoidAlgebra.single (Multiplicative.ofAdd (-μ)) (1 : R) *
          (MonoidAlgebra.single (Multiplicative.ofAdd μ) (1 : R) -
            MonoidAlgebra.single (Multiplicative.ofAdd ν) (1 : R)) =
        1 - MonoidAlgebra.single (Multiplicative.ofAdd (ν - μ)) (1 : R) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
      ← ofAdd_add, ← ofAdd_add, neg_add_cancel, ofAdd_zero, ← MonoidAlgebra.one_def]
    have hsub : -μ + ν = ν - μ := by abel
    rw [hsub]
  rw [← mul_assoc, hfactor] at hunit
  exact (one_sub_single_mul_eq_zero_iff hδ one_ne_zero f).mp hunit

/-- The `i`-th simple coroot `α_i^∨ = e_i - e_{i+1}` in `CoweightLattice n` for `i + 1 < n`. -/
def simpleCoroot {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : CoweightLattice n :=
  Pi.single i 1 - Pi.single ⟨i.val + 1, hi⟩ 1

theorem simpleCoroot_ne_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    simpleCoroot i hi ≠ 0 := by
  intro h0
  have hval := congrFun h0 i
  have hne : i ≠ (⟨i.val + 1, hi⟩ : Fin n) := fun heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  simp [simpleCoroot, hne] at hval

theorem neg_simpleCoroot_ne_zero {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    -simpleCoroot i hi ≠ 0 :=
  neg_ne_zero.mpr (simpleCoroot_ne_zero i hi)

/-- An adjacent swap `s_i = (i, i + 1)` acts on `μ ∈ X_*(T_n)` by simple reflection
`s_i(μ) = μ - (μ_i - μ_{i+1}) α_i^∨`. -/
theorem coweightPermAct_adjacent_swap {n : ℕ} (i : Fin n) (hi : i.val + 1 < n)
    (μ : CoweightLattice n) :
    coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) μ =
      μ - (μ i - μ ⟨i.val + 1, hi⟩) • simpleCoroot i hi := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  let ei : CoweightLattice n := Pi.single i 1
  let ej : CoweightLattice n := Pi.single j 1
  have hij : i ≠ j := fun heq ↦ by
    have hv := congrArg Fin.val heq
    dsimp [j] at hv
    omega
  funext k
  change μ ((Equiv.swap i j)⁻¹ k) = μ k - (μ i - μ j) * (ei k - ej k)
  rw [Equiv.swap_inv]
  by_cases hki : k = i
  · subst hki
    dsimp [ei, ej]
    rw [Equiv.swap_apply_left, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    ring
  · by_cases hkj : k = j
    · subst hkj
      dsimp [ei, ej]
      rw [Equiv.swap_apply_right, Pi.single_eq_of_ne hij.symm, Pi.single_eq_same]
      ring
    · dsimp [ei, ej]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
      ring

/-- Divided-difference value `(e^μ - e^{s_i(μ)}) / (1 - e^{-α_i^∨})` on a single coweight `μ`. -/
noncomputable def coweightDemazureSingle (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (μ : CoweightLattice n) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  let m : ℤ := μ i - μ ⟨i.val + 1, hi⟩
  if 0 ≤ m then
    ∑ t ∈ Finset.range m.natAbs,
      MonoidAlgebra.single (Multiplicative.ofAdd (μ - (t : ℤ) • simpleCoroot i hi)) 1
  else
    -∑ t ∈ Finset.range (-m).natAbs,
      MonoidAlgebra.single (Multiplicative.ofAdd (μ + ((t + 1 : ℕ) : ℤ) • simpleCoroot i hi)) 1

private theorem sum_range_telescope {G : Type*} [AddCommGroup G] (g : ℕ → G) :
    ∀ k : ℕ, ∑ t ∈ Finset.range k, (g t - g (t + 1)) = g 0 - g k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_range_telescope g k]
    abel

theorem one_sub_coroot_mul_coweightDemazureSingle (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (μ : CoweightLattice n) :
    (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) (1 : R)) *
        coweightDemazureSingle R i hi μ =
      MonoidAlgebra.single (Multiplicative.ofAdd μ) 1 -
        MonoidAlgebra.single
          (Multiplicative.ofAdd (coweightPermAct (Equiv.swap i ⟨i.val + 1, hi⟩) μ)) 1 := by
  let α : CoweightLattice n := simpleCoroot i hi
  let m : ℤ := μ i - μ ⟨i.val + 1, hi⟩
  unfold coweightDemazureSingle
  dsimp only
  split_ifs with hm
  · rw [Finset.mul_sum]
    let g : ℕ → MonoidAlgebra R (Multiplicative (CoweightLattice n)) := fun t ↦
      MonoidAlgebra.single (Multiplicative.ofAdd (μ - (t : ℤ) • α)) 1
    have hterm : ∀ t : ℕ,
        (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-α)) (1 : R)) * g t =
          g t - g (t + 1) := by
      intro t
      rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
      have hadd : -α + (μ - (t : ℤ) • α) = μ - ((t + 1 : ℕ) : ℤ) • α := by
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [hadd]
    have hsum :
        (∑ x ∈ Finset.range m.natAbs,
          (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-α)) (1 : R)) * g x) =
          ∑ x ∈ Finset.range m.natAbs, (g x - g (x + 1)) :=
      Finset.sum_congr rfl fun x _ ↦ hterm x
    rw [hsum, sum_range_telescope g m.natAbs]
    have hm_eq : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg hm
    simp only [g, Nat.cast_zero, zero_smul, sub_zero, hm_eq]
    rw [coweightPermAct_adjacent_swap]
  · rw [mul_neg, Finset.mul_sum]
    let h : ℕ → MonoidAlgebra R (Multiplicative (CoweightLattice n)) := fun t ↦
      MonoidAlgebra.single (Multiplicative.ofAdd (μ + (t : ℤ) • α)) 1
    have hterm : ∀ t : ℕ,
        (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-α)) (1 : R)) * h (t + 1) =
          h (t + 1) - h t := by
      intro t
      rw [sub_mul, one_mul, MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
      have hadd : -α + (μ + ((t + 1 : ℕ) : ℤ) • α) = μ + (t : ℤ) • α := by
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [hadd]
    have hsum :
        -(∑ x ∈ Finset.range (-m).natAbs,
            (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-α)) (1 : R)) * h (x + 1)) =
          ∑ x ∈ Finset.range (-m).natAbs, (h x - h (x + 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hterm x]
      abel
    rw [hsum, sum_range_telescope h (-m).natAbs]
    have hm_neg : 0 ≤ -m := by omega
    have hm_eq : (((-m).natAbs : ℕ) : ℤ) = -m := Int.natAbs_of_nonneg hm_neg
    simp only [h, Nat.cast_zero, zero_smul, add_zero, hm_eq, neg_smul, ← sub_eq_add_neg]
    rw [coweightPermAct_adjacent_swap]

/-- The Demazure–Lusztig divided-difference `R`-linear operator `Δ_i` on `R[X_*(T_n)]`. -/
noncomputable def coweightDemazureOp (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) :
    MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
  (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).constr R fun m ↦
    coweightDemazureSingle R i hi (Multiplicative.toAdd m)

@[simp]
theorem coweightDemazureOp_single_one (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n) (μ : CoweightLattice n) :
    coweightDemazureOp R i hi (MonoidAlgebra.single (Multiplicative.ofAdd μ) 1) =
      coweightDemazureSingle R i hi μ := by
  change (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).constr R
      (fun m ↦ coweightDemazureSingle R i hi (Multiplicative.toAdd m))
      (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R (Multiplicative.ofAdd μ)) =
    coweightDemazureSingle R i hi μ
  rw [Module.Basis.constr_basis]
  rfl

/-- Fundamental divided-difference identity `(1 - e^{-α_i^∨}) Δ_i(f) = f - s_i(f)` on
`R[X_*(T_n)]`. -/
theorem coweightDemazureOp_spec (R : Type*) [CommRing R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) (1 : R)) *
        coweightDemazureOp R i hi f =
      f - coweightGroupAlgAct R n (Equiv.swap i ⟨i.val + 1, hi⟩) f := by
  let lhsMap :
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
        MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    (LinearMap.mulLeft R
      (1 - MonoidAlgebra.single (Multiplicative.ofAdd (-simpleCoroot i hi)) (1 : R))).comp
      (coweightDemazureOp R i hi)
  let rhsMap :
      MonoidAlgebra R (Multiplicative (CoweightLattice n)) →ₗ[R]
        MonoidAlgebra R (Multiplicative (CoweightLattice n)) :=
    LinearMap.id - (coweightGroupAlgAct R n (Equiv.swap i ⟨i.val + 1, hi⟩)).toLinearMap
  have heq : lhsMap = rhsMap := by
    refine (MonoidAlgebra.basis (Multiplicative (CoweightLattice n)) R).ext fun m ↦ ?_
    obtain ⟨μ, rfl⟩ : ∃ μ : CoweightLattice n, Multiplicative.ofAdd μ = m :=
      ⟨Multiplicative.toAdd m, rfl⟩
    simp only [lhsMap, rhsMap, MonoidAlgebra.basis_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.sub_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
      coweightDemazureOp_single_one, coweightGroupAlgAct_single]
    exact one_sub_coroot_mul_coweightDemazureSingle R i hi μ
  exact LinearMap.congr_fun heq f

/-- Over an integral domain `R`, `coweightDemazureOp R i hi f = 0` iff `f` is fixed by the
adjacent transposition `s_i`. -/
theorem coweightDemazureOp_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (i : Fin n) (hi : i.val + 1 < n)
    (f : MonoidAlgebra R (Multiplicative (CoweightLattice n))) :
    coweightDemazureOp R i hi f = 0 ↔
      coweightGroupAlgAct R n (Equiv.swap i ⟨i.val + 1, hi⟩) f = f := by
  rw [← one_sub_single_mul_eq_zero_iff (neg_simpleCoroot_ne_zero i hi) one_ne_zero,
    coweightDemazureOp_spec, sub_eq_zero, eq_comm]

end PadicGroups
