module

public import PaperLib.Dynamics.CellularAutomata.NonUniformCellularAutomaton.Basic
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Reversibility, Garden-of-Eden Patterns, and the Moore–Myhill Theorem

This module builds on the canonical shift action and sliding-block codes in
`PaperLib.Dynamics.SymbolicDynamics.SlidingBlock` (`SymbolicDynamics.FullShift.shift`,
`SymbolicDynamics.FullShift.slidingBlockCode`, and the Curtis–Hedlund–Lyndon characterization
`SymbolicDynamics.FullShift.continuous_and_shift_comm_iff_exists_slidingBlockCode`) together with
the lattice geometry and asymptotic/pre-injectivity API in
`PaperLib.Dynamics.CellularAutomata.NonUniformCellularAutomaton.Basic`
(`PaperLib.Dynamics.AreAsymptotic`, `PaperLib.Dynamics.IsPreInjective`,
`PaperLib.Dynamics.hypercube`, `PaperLib.Dynamics.hypercubeSubcube`,
`PaperLib.Dynamics.innerHypercube`, `PaperLib.Dynamics.radiusBall`). All results are proved under
standard Lean axioms.

## Main definitions

* `PaperLib.Dynamics.HasGardenOfEden`: a map `(G → A) → (G → A)` is not surjective.
* `PaperLib.Dynamics.HasGardenOfEdenPattern`: existence of a finite pattern `p : U → A` that
  never occurs in `F x` for any configuration `x : G → A`.

## Main results

* `PaperLib.SymbolicDynamics.FullShift.shift_neg_cancel`,
  `PaperLib.SymbolicDynamics.FullShift.bijective_shift`,
  `PaperLib.SymbolicDynamics.FullShift.shift_comm_symm_of_bijective`: shift inversion and shift
  equivariance of inverses of bijective shift-commuting maps.
* `PaperLib.SymbolicDynamics.FullShift.isClosed_range_of_slidingBlockCode`,
  `PaperLib.SymbolicDynamics.FullShift.reversible_slidingBlockCode_inv`,
  `PaperLib.SymbolicDynamics.FullShift.exists_inv_slidingBlockCode_of_bijective`,
  `PaperLib.SymbolicDynamics.FullShift.shift_slidingBlockCode_bijective`: closedness of
  sliding-block ranges, reversibility of bijective sliding-block codes over finite discrete
  alphabets, and lattice shift automorphisms.
* `PaperLib.Dynamics.hasGardenOfEden_iff`, `PaperLib.Dynamics.hasGardenOfEdenPattern_iff`,
  `PaperLib.Dynamics.hasGardenOfEden_iff_hasGardenOfEdenPattern`: topological equivalence between
  non-surjectivity and existence of a finite Garden-of-Eden pattern.
* `PaperLib.Dynamics.exists_folner_counting_lt`: elementary Følner counting inequality for cube
  tilings.
* `PaperLib.Dynamics.moore_surjective_imp_preInjective`,
  `PaperLib.Dynamics.myhill_preInjective_imp_surjective`,
  `PaperLib.Dynamics.mooreMyhill_surjective_iff_preInjective`,
  `PaperLib.Dynamics.injective_imp_bijective_and_reversible`: Moore's theorem, Myhill's theorem,
  their Garden-of-Eden equivalence, and surjunctivity with reversibility on `(Fin d → ℤ) → A`.

## References

* E. F. Moore, *Machine models of self-reproduction*, Proc. Sympos. Appl. Math. **14** (1962),
  17–33.
* J. Myhill, *The converse of Moore's Garden-of-Eden theorem*, Proc. Amer. Math. Soc. **14**
  (1963), 685–686.
* G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Math. Systems
  Theory **3** (1969), 320–375.
* D. Richardson, *Tessellations with local transformations*, J. Comput. System Sci. **6** (1972),
  373–388.
* T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer Monographs
  in Mathematics, Springer-Verlag, Berlin, 2010.

## Tags

cellular automaton, sliding-block code, Garden of Eden, Moore-Myhill theorem, reversibility,
surjunctivity, symbolic dynamics
-/

public section

namespace PaperLib

/-! ### Shift Inversion, Closed Image, and Reversibility -/

namespace SymbolicDynamics.FullShift

open _root_.SymbolicDynamics.FullShift

section Reversibility

/-- Shifting by `-g` cancels shifting by `g` on configurations `G → A` over an additive group. -/
theorem shift_neg_cancel {G A : Type*} [AddGroup G] (g : G) (x : G → A) :
    shift (-g) (shift g x) = x := by
  ext h
  simp [shift_apply]

/-- Left translation `shift g` on `G → A` is bijective when `G` is an additive group. -/
theorem bijective_shift {G A : Type*} [AddGroup G] (g : G) :
    Function.Bijective (shift (A := A) g) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨shift (-g) y, ?_⟩⟩
  · simpa [shift_neg_cancel] using congrArg (shift (-g)) h
  · ext h
    simp [shift_apply]

/-- The inverse of a bijective shift-commuting self-map on `G → A` commutes with `shift`. -/
theorem shift_comm_symm_of_bijective {G A : Type*} [AddMonoid G] {F : (G → A) → (G → A)}
    (heq : ∀ (g : G) (x : G → A), F (shift g x) = shift g (F x))
    (hbij : Function.Bijective F) :
    ∀ (g : G) (y : G → A),
      (Equiv.ofBijective F hbij).symm (shift g y) =
        shift g ((Equiv.ofBijective F hbij).symm y) := by
  intro g y
  let e := Equiv.ofBijective F hbij
  have h1 : F (shift g (e.symm y)) = shift g y := by
    rw [heq g (e.symm y)]
    exact congrArg (shift g) (Equiv.ofBijective_apply_symm_apply F hbij y)
  exact ((Equiv.ofBijective_symm_apply_apply F hbij (shift g (e.symm y))).symm.trans
    (congrArg e.symm h1)).symm

/-- The range of a sliding-block code over a finite discrete alphabet into a Hausdorff alphabet is
closed in the product topology. -/
theorem isClosed_range_of_slidingBlockCode
    {G A B : Type*} [AddMonoid G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [T2Space B] (U : Finset G) (f : (U → A) → B) :
    IsClosed (Set.range (slidingBlockCode U f)) := by
  have : CompactSpace A := Finite.compactSpace
  rw [← Set.image_univ]
  exact (isCompact_univ.image (continuous_slidingBlockCode_of_discrete U f)).isClosed

/-- **Reversibility of Bijective Sliding-Block Codes**: if `slidingBlockCode U f` on `G → A` over
an additive monoid `G` and finite discrete alphabet `A` is bijective, then its set-theoretic
inverse is also a sliding-block code. -/
theorem reversible_slidingBlockCode_inv
    {G A : Type*} [AddMonoid G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {U : Finset G} {f : (U → A) → A}
    (hbij : Function.Bijective (slidingBlockCode U f)) :
    ∃ (V : Finset G) (g : (V → A) → A),
      ((Equiv.ofBijective (slidingBlockCode U f) hbij).symm : (G → A) → (G → A)) =
        slidingBlockCode V g := by
  have : CompactSpace A := Finite.compactSpace
  let e := Equiv.ofBijective (slidingBlockCode U f) hbij
  have hhomeo : Continuous e.symm :=
    ((continuous_slidingBlockCode_of_discrete U f).homeoOfEquivCompactToT2
      (f := e)).continuous_symm
  have heq := shift_comm_symm_of_bijective (slidingBlockCode_shift U f) hbij
  exact (continuous_and_shift_comm_iff_exists_slidingBlockCode e.symm).mp ⟨hhomeo, heq⟩

/-- Existential formulation of reversibility: every bijective sliding-block code over a finite
discrete alphabet admits a two-sided inverse that is itself a sliding-block code. -/
theorem exists_inv_slidingBlockCode_of_bijective
    {G A : Type*} [AddMonoid G] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    {U : Finset G} {f : (U → A) → A}
    (hbij : Function.Bijective (slidingBlockCode U f)) :
    ∃ (V : Finset G) (g : (V → A) → A),
      Function.LeftInverse (slidingBlockCode V g) (slidingBlockCode U f) ∧
        Function.RightInverse (slidingBlockCode V g) (slidingBlockCode U f) := by
  let e := Equiv.ofBijective (slidingBlockCode U f) hbij
  obtain ⟨V, g, hg⟩ := reversible_slidingBlockCode_inv hbij
  refine ⟨V, g, ?_, ?_⟩
  · intro x
    have hx := congrFun hg (slidingBlockCode U f x)
    exact hx.symm.trans (e.left_inv x)
  · intro y
    have hy := congrFun hg y
    rw [← hy]
    exact e.right_inv y

/-- Left translation `shift g` on `(Fin d → ℤ) → A` is a bijective sliding-block code whose
inverse `shift (-g)` is also a sliding-block code. -/
theorem shift_slidingBlockCode_bijective (d : ℕ) {A : Type*} (g : Fin d → ℤ) :
    (∃ (U : Finset (Fin d → ℤ)) (f : (U → A) → A), shift (A := A) g = slidingBlockCode U f) ∧
      Function.Bijective (shift (A := A) g) ∧
      (∃ (V : Finset (Fin d → ℤ)) (f : (V → A) → A),
        shift (A := A) (-g) = slidingBlockCode V f) := by
  refine ⟨⟨{g}, fun p ↦ p ⟨g, Finset.mem_singleton_self g⟩, ?_⟩, bijective_shift g,
    ⟨{-g}, fun p ↦ p ⟨-g, Finset.mem_singleton_self (-g)⟩, ?_⟩⟩
  · ext x h; simp [shift_apply, add_comm]
  · ext x h; simp [shift_apply, add_comm]

end Reversibility

end SymbolicDynamics.FullShift

/-! ### Garden-of-Eden Patterns and Moore–Myhill Theorem on `ℤ^d` -/

namespace Dynamics

open _root_.SymbolicDynamics.FullShift
open PaperLib.SymbolicDynamics.FullShift

section GardenOfEden

/-- A map `F : (G → A) → (G → A)` has a Garden of Eden if it is not surjective. -/
def HasGardenOfEden {G A : Type*} (F : (G → A) → (G → A)) : Prop :=
  ¬ Function.Surjective F

/-- Characterization of `HasGardenOfEden`. -/
theorem hasGardenOfEden_iff {G A : Type*} (F : (G → A) → (G → A)) :
    HasGardenOfEden F ↔ ¬ Function.Surjective F := Iff.rfl

/-- A map `F : (G → A) → (G → A)` has a Garden-of-Eden pattern if there is a finite pattern
`p : U → A` that never occurs in `F x` for any configuration `x`. -/
def HasGardenOfEdenPattern {G A : Type*} (F : (G → A) → (G → A)) : Prop :=
  ∃ (U : Finset G) (p : U → A), ∀ x : G → A, ∃ u : U, F x u.1 ≠ p u

/-- Characterization of `HasGardenOfEdenPattern`. -/
theorem hasGardenOfEdenPattern_iff {G A : Type*} (F : (G → A) → (G → A)) :
    HasGardenOfEdenPattern F ↔
      ∃ (U : Finset G) (p : U → A), ∀ x : G → A, ∃ u : U, F x u.1 ≠ p u := Iff.rfl

/-- A sliding-block code over a nonempty finite discrete alphabet has a Garden of Eden if and
only if it admits a finite Garden-of-Eden pattern. -/
theorem hasGardenOfEden_iff_hasGardenOfEdenPattern
    {G A : Type*} [AddMonoid G] [Finite A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    (U : Finset G) (f : (U → A) → A) :
    HasGardenOfEden (slidingBlockCode U f) ↔ HasGardenOfEdenPattern (slidingBlockCode U f) := by
  classical
  refine ⟨fun hnot ↦ ?_, fun ⟨V, p, hp⟩ hsurj ↦ ?_⟩
  · have hnot_univ : Set.range (slidingBlockCode U f) ≠ Set.univ := by
      intro huniv
      exact hnot fun y ↦ Set.mem_range.mp (huniv ▸ Set.mem_univ y)
    obtain ⟨y, hy⟩ : ∃ y : G → A, y ∈ (Set.range (slidingBlockCode U f))ᶜ := by
      by_contra h
      push Not at h
      exact hnot_univ (Set.eq_univ_iff_forall.mpr fun y ↦ Classical.byContradiction (h y))
    have hopen : IsOpen (Set.range (slidingBlockCode U f))ᶜ :=
      (isClosed_range_of_slidingBlockCode U f).isOpen_compl
    rcases isOpen_pi_iff.mp hopen y hy with ⟨V, s, hVs, hsU⟩
    refine ⟨V, fun v ↦ y v.1, fun x ↦ ?_⟩
    by_contra hx
    push Not at hx
    have hxV : slidingBlockCode U f x ∈ (V : Set G).pi s := fun v hv ↦ by
      rw [hx ⟨v, hv⟩]
      exact (hVs v hv).2
    exact hsU hxV (Set.mem_range_self x)
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    let y : G → A := fun g ↦ if hg : g ∈ V then p ⟨g, hg⟩ else a₀
    rcases hsurj y with ⟨x, hx⟩
    rcases hp x with ⟨v, hv⟩
    have hxv : slidingBlockCode U f x v.1 = y v.1 := congrFun hx v.1
    simp only [y, v.2, ↓reduceDIte] at hxv
    exact hv hxv

end GardenOfEden

/-! ### Elementary Følner Counting Inequality -/

section FolnerCounting

private lemma nat_pow_sub_pow_le {b a d : ℕ} (hba : b ≤ a) (hd : 1 ≤ d) :
    a ^ d - b ^ d ≤ (a - b) * d * a ^ (d - 1) := by
  have hZ : (a : ℤ) ^ d - (b : ℤ) ^ d ≤ ((a : ℤ) - (b : ℤ)) * (d : ℤ) * (a : ℤ) ^ (d - 1) := by
    induction d with
    | zero => omega
    | succ d ih =>
      rcases d with _ | d'
      · simp
      · have ih' := ih (by omega)
        have hbaZ : (b : ℤ) ≤ a := Int.ofNat_le.mpr hba
        have hpow : (b : ℤ) ^ (d' + 1) ≤ (a : ℤ) ^ (d' + 1) :=
          pow_le_pow_left₀ (Int.natCast_nonneg b) hbaZ (d' + 1)
        have hstep1 : (a : ℤ) ^ (d' + 2) - (b : ℤ) ^ (d' + 2) =
            (a : ℤ) * ((a : ℤ) ^ (d' + 1) - (b : ℤ) ^ (d' + 1)) +
              ((a : ℤ) - (b : ℤ)) * (b : ℤ) ^ (d' + 1) := by ring
        have hstep2 : (a : ℤ) * ((a : ℤ) ^ (d' + 1) - (b : ℤ) ^ (d' + 1)) ≤
            (a : ℤ) * (((a : ℤ) - (b : ℤ)) * ((d' + 1 : ℕ) : ℤ) * (a : ℤ) ^ d') :=
          mul_le_mul_of_nonneg_left ih' (Int.natCast_nonneg a)
        have hstep3 : ((a : ℤ) - (b : ℤ)) * (b : ℤ) ^ (d' + 1) ≤
            ((a : ℤ) - (b : ℤ)) * (a : ℤ) ^ (d' + 1) :=
          mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hbaZ)
        have hstep4 :
            (a : ℤ) * (((a : ℤ) - (b : ℤ)) * ((d' + 1 : ℕ) : ℤ) * (a : ℤ) ^ d') +
              ((a : ℤ) - (b : ℤ)) * (a : ℤ) ^ (d' + 1) =
            ((a : ℤ) - (b : ℤ)) * ((d' + 2 : ℕ) : ℤ) * (a : ℤ) ^ (d' + 1) := by push_cast; ring
        have hsub1 : d' + 1 + 1 - 1 = d' + 1 := rfl
        have hadd2 : d' + 1 + 1 = d' + 2 := rfl
        rw [hsub1, hadd2]
        linarith
  have hpowNat : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hba d
  rw [← Int.ofNat_le, Nat.cast_sub hpowNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hba]
  push_cast
  exact hZ

/-- **Elementary Følner Counting Inequality**: for any alphabet size `q ≥ 2`, dimension `d ≥ 1`,
block size `N ≥ 1`, and neighborhood radius `R : ℕ`, there exists `k : ℕ` with `2 * R < k * N`
such that `(q ^ (N ^ d) - 1) ^ (k ^ d) < q ^ ((k * N - 2 * R) ^ d)`. -/
theorem exists_folner_counting_lt {q d N : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hN : 1 ≤ N) (R : ℕ) :
    ∃ k : ℕ, 2 * R < k * N ∧ (q ^ (N ^ d) - 1) ^ (k ^ d) < q ^ ((k * N - 2 * R) ^ d) := by
  -- Step 1: Set `M = q ^ (N ^ d) ≥ 2`, `β = M / (M - 1) > 1`, and choose `k > max (2R) (q^E / δ)`.
  let M : ℕ := q ^ (N ^ d)
  have hNd : 1 ≤ N ^ d := Nat.one_le_pow d N hN
  have hM2 : 2 ≤ M := le_trans hq (Nat.le_self_pow (by omega : N ^ d ≠ 0) q)
  have hM1R : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hMsubPos : (0 : ℝ) < (M : ℝ) - 1 := sub_pos.mpr hM1R
  let β : ℝ := (M : ℝ) / ((M : ℝ) - 1)
  have hβ1 : 1 < β := (one_lt_div hMsubPos).mpr (by linarith)
  let E : ℕ := 2 * R * d * N ^ (d - 1)
  let δ : ℝ := β - 1
  have hδ : 0 < δ := sub_pos.mpr hβ1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((q : ℝ) ^ E / δ)
  let k : ℕ := max (2 * R + 1) k₀
  have hk_ge : 2 * R + 1 ≤ k := le_max_left _ _
  have hk₀_le : k₀ ≤ k := le_max_right _ _
  have hkN : 2 * R < k * N := by
    have h1 : k ≤ k * N := Nat.le_mul_of_pos_right k hN
    omega
  refine ⟨k, hkN, ?_⟩
  -- Step 2: Use Bernoulli's inequality for `(M - 1) ^ k * q ^ E < M ^ k`, raising to `k ^ (d - 1)`.
  have hk_pow : (q : ℝ) ^ E < β ^ k := by
    rw [div_lt_iff₀ hδ] at hk₀
    have h1 : (q : ℝ) ^ E < (k : ℝ) * δ :=
      lt_of_lt_of_le hk₀ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₀_le) (le_of_lt hδ))
    have h2 : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := one_add_mul_le_pow (by linarith) k
    have h3 : (1 + δ) ^ k = β ^ k := by simp [δ]
    linarith
  have hβ_eq : β ^ k = (M : ℝ) ^ k / ((M : ℝ) - 1) ^ k := div_pow (M : ℝ) ((M : ℝ) - 1) k
  rw [hβ_eq, lt_div_iff₀ (pow_pos hMsubPos k)] at hk_pow
  have hMsubCast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hNat1 : (M - 1) ^ k * q ^ E < M ^ k := by
    rw [← Nat.cast_lt (α := ℝ)]
    push_cast
    rw [hMsubCast, mul_comm (((M : ℝ) - 1) ^ k)]
    exact hk_pow
  have hkpos : 0 < k := by omega
  have hmpos : 0 < k ^ (d - 1) := Nat.pow_pos hkpos
  have hNat2 : ((M - 1) ^ k * q ^ E) ^ (k ^ (d - 1)) < (M ^ k) ^ (k ^ (d - 1)) :=
    Nat.pow_lt_pow_left hNat1 (by omega)
  have hkd : k * k ^ (d - 1) = k ^ d := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [pow_succ']
  have hLHS : ((M - 1) ^ k * q ^ E) ^ (k ^ (d - 1)) =
      (M - 1) ^ (k ^ d) * q ^ (E * k ^ (d - 1)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, hkd]
  have hRHS : (M ^ k) ^ (k ^ (d - 1)) = q ^ ((k * N) ^ d) := by
    rw [← pow_mul, hkd]
    change (q ^ (N ^ d)) ^ (k ^ d) = q ^ ((k * N) ^ d)
    rw [← pow_mul, mul_comm (N ^ d) (k ^ d), ← mul_pow]
  rw [hLHS, hRHS] at hNat2
  -- Step 3: Bound `(k * N) ^ d - (k * N - 2 * R) ^ d ≤ E * k ^ (d - 1)` and cancel the factor.
  have hdiff : (k * N) ^ d - (k * N - 2 * R) ^ d ≤ E * k ^ (d - 1) := by
    have hle := nat_pow_sub_pow_le (by omega : k * N - 2 * R ≤ k * N) hd
    have hsub : k * N - (k * N - 2 * R) = 2 * R := by omega
    have hmul : 2 * R * d * (k * N) ^ (d - 1) = E * k ^ (d - 1) := by
      rw [mul_pow]; simp only [E]; ring
    rwa [hsub, hmul] at hle
  have hpow_le : (k * N) ^ d ≤ (k * N - 2 * R) ^ d + E * k ^ (d - 1) := by
    have hbase : (k * N - 2 * R) ^ d ≤ (k * N) ^ d := Nat.pow_le_pow_left (by omega) d
    omega
  have hq_le : q ^ ((k * N) ^ d) ≤ q ^ ((k * N - 2 * R) ^ d) * q ^ (E * k ^ (d - 1)) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega : 1 ≤ q) hpow_le
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hNat2 hq_le)

end FolnerCounting

/-! ### Moore–Myhill Garden-of-Eden Theorem on `ℤ^d` -/

section MooreMyhill

private def tileOrigin {d k : ℕ} (N : ℕ) (c : Fin d → Fin k) : Fin d → ℤ :=
  fun i ↦ (c i : ℤ) * (N : ℤ)

private lemma mem_hypercube_sub_origin {d : ℕ} {v g : Fin d → ℤ} {m : ℕ}
    (hg : g ∈ hypercube v m) : g - v ∈ hypercube 0 m := by
  rw [mem_hypercube_iff] at hg ⊢
  intro i
  obtain ⟨hl, hu⟩ := hg i
  simp only [Pi.zero_apply, zero_add, Pi.sub_apply]
  constructor <;> linarith

private lemma mem_hypercubeSubcube_zero_iff {d k N : ℕ} {c : Fin d → Fin k} {h : Fin d → ℤ} :
    h ∈ hypercubeSubcube 0 N c ↔ h ∈ hypercube (tileOrigin N c) N := by
  rw [mem_hypercubeSubcube_iff, mem_hypercube_iff]
  simp only [Pi.zero_apply, zero_add, tileOrigin]

private lemma card_avoidTiles (d k N : ℕ) {A : Type*} [Fintype A] [DecidableEq A]
    (b₀ : hypercube (d := d) 0 N → A) :
    Fintype.card ((Fin d → Fin k) → {b : hypercube (d := d) 0 N → A // b ≠ b₀}) =
      (Fintype.card A ^ (N ^ d) - 1) ^ (k ^ d) := by
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_coe, card_hypercube]

private lemma slidingBlockCode_eqOn_exterior {d : ℕ} {A : Type*}
    (W : Finset (Fin d → ℤ)) (μ : (W → A) → A) {R M : ℕ}
    (hWR : W ⊆ radiusBall R) (hM : 2 * R ≤ M) {x y : (Fin d → ℤ) → A}
    (hxy : ∀ z, z ∉ innerHypercube 0 M R → x z = y z) :
    ∀ g, g ∉ hypercube 0 M → slidingBlockCode W μ x g = slidingBlockCode W μ y g := by
  intro g hg
  simp only [slidingBlockCode_apply]
  congr 1
  ext w
  refine hxy (g + w.1) ?_
  intro hmem
  apply hg
  have hw := mem_radiusBall_iff.mp (hWR w.2)
  rw [mem_innerHypercube_iff] at hmem
  rw [mem_hypercube_iff]
  intro i
  obtain ⟨hl, hu⟩ := hmem i
  obtain ⟨hwl, hwu⟩ := hw i
  have hsub : ((M - 2 * R : ℕ) : ℤ) = (M : ℤ) - 2 * (R : ℤ) := by
    rw [Nat.cast_sub hM]; push_cast; ring
  simp only [Pi.zero_apply, zero_add, Pi.add_apply] at hl hu ⊢
  constructor <;> linarith

private def tileCoord (d k N : ℕ) (hk : 0 < k) (h : Fin d → ℤ) : Fin d → Fin k :=
  fun i ↦
    if hi : 0 ≤ h i ∧ h i < (N : ℤ) * (k : ℤ) then
      ⟨(h i).toNat / N, Nat.div_lt_of_lt_mul (by
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg hi.1]
        push_cast
        exact hi.2)⟩
    else ⟨0, hk⟩

private lemma mem_tile_iff_tileCoord (d k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    {h : Fin d → ℤ} (hh : h ∈ hypercube 0 (k * N)) (c : Fin d → Fin k) :
    h ∈ hypercubeSubcube 0 N c ↔ tileCoord d k N hk h = c := by
  have hmem_self : h ∈ hypercubeSubcube 0 N (tileCoord d k N hk h) := by
    rw [mem_hypercubeSubcube_zero_iff, mem_hypercube_iff]
    rw [mem_hypercube_iff] at hh
    intro i
    obtain ⟨hl, hu⟩ := hh i
    simp only [Pi.zero_apply, zero_add] at hl hu
    have hi : 0 ≤ h i ∧ h i < (N : ℤ) * (k : ℤ) := ⟨hl, by push_cast at hu; linarith⟩
    simp only [tileOrigin, tileCoord, hi]
    have h1 : (h i).toNat / N * N ≤ (h i).toNat := Nat.div_mul_le_self _ _
    have h2 : (h i).toNat < (h i).toNat / N * N + N := Nat.lt_div_mul_add hN
    have h1' := Int.ofNat_le.mpr h1
    have h2' := Int.ofNat_lt.mpr h2
    rw [Int.toNat_of_nonneg hl] at h1' h2'
    push_cast at h1' h2' ⊢
    exact ⟨h1', h2'⟩
  constructor
  · intro hc
    by_contra hne
    have hdisj := pairwiseDisjoint_hypercubeSubcube (d := d) (k := k) 0 N
      (Set.mem_univ _) (Set.mem_univ _) hne
    exact Finset.disjoint_left.mp hdisj hmem_self hc
  · rintro rfl
    exact hmem_self

private lemma tileOrigin_add_mem {d k N : ℕ} (c : Fin d → Fin k) {r : Fin d → ℤ}
    (hr : r ∈ hypercube 0 N) :
    tileOrigin N c + r ∈ hypercubeSubcube 0 N c := by
  rw [mem_hypercubeSubcube_zero_iff, mem_hypercube_iff]
  rw [mem_hypercube_iff] at hr
  intro i
  obtain ⟨hl, hu⟩ := hr i
  simp only [Pi.zero_apply, zero_add] at hl hu
  simp only [Pi.add_apply, tileOrigin]
  constructor <;> linarith

private lemma tileOrigin_add_mem_big {d k N : ℕ} (c : Fin d → Fin k) {r : Fin d → ℤ}
    (hr : r ∈ hypercube 0 N) :
    tileOrigin N c + r ∈ hypercube 0 (k * N) := by
  rw [hypercube_mul_eq_biUnion_subcube 0 k N]
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, tileOrigin_add_mem c hr⟩

private lemma sub_tileOrigin_mem (d k N : ℕ) (hk : 0 < k) (hN : 0 < N)
    {h : Fin d → ℤ} (hh : h ∈ hypercube 0 (k * N)) :
    h - tileOrigin N (tileCoord d k N hk h) ∈ hypercube 0 N :=
  mem_hypercube_sub_origin <|
    mem_hypercubeSubcube_zero_iff.mp
      ((mem_tile_iff_tileCoord d k N hk hN hh (tileCoord d k N hk h)).mpr rfl)

private lemma moore_slidingBlockCode_replaceTile_eq {d k N R : ℕ} {A : Type*}
    (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hk_pos : 0 < k) (hN1 : 1 ≤ N) (hWR : W ⊆ radiusBall R) (hkN : 2 * R < k * N)
    {x₀ y₀ z z_dec : (Fin d → ℤ) → A}
    (hFx₀y₀ : slidingBlockCode W μ x₀ = slidingBlockCode W μ y₀)
    (hx₀y₀_diff : ∀ r : Fin d → ℤ, x₀ r ≠ y₀ r →
      ∀ i : Fin d, 2 * (R : ℤ) ≤ r i ∧ r i < (N : ℤ) - 2 * (R : ℤ))
    (htile : ∀ c : Fin d → Fin k,
      (∀ r ∈ hypercube 0 N, z_dec (tileOrigin N c + r) = z (tileOrigin N c + r)) ∨
        (∀ r ∈ hypercube 0 N,
          z_dec (tileOrigin N c + r) = x₀ r ∧ z (tileOrigin N c + r) = y₀ r))
    {g : Fin d → ℤ} (hg : g ∈ innerHypercube 0 (k * N) R) :
    slidingBlockCode W μ z_dec g = slidingBlockCode W μ z g := by
  by_cases hdiff : ∃ w₀ ∈ W, z_dec (g + w₀) ≠ z (g + w₀)
  · obtain ⟨w₀, hw₀, hne⟩ := hdiff
    have hgw₀_mem : g + w₀ ∈ hypercube 0 (k * N) :=
      add_mem_hypercube_of_mem_innerHypercube (by omega) hg (hWR hw₀)
    let c := tileCoord d k N hk_pos (g + w₀)
    let r₀ : Fin d → ℤ := (g + w₀) - tileOrigin N c
    have hr₀_mem : r₀ ∈ hypercube 0 N := sub_tileOrigin_mem d k N hk_pos hN1 hgw₀_mem
    have hgw₀_eq : tileOrigin N c + r₀ = g + w₀ := add_sub_cancel _ _
    have hswap : ∀ r ∈ hypercube 0 N,
        z_dec (tileOrigin N c + r) = x₀ r ∧ z (tileOrigin N c + r) = y₀ r := by
      refine (htile c).resolve_left fun hsame ↦ hne ?_
      rw [← hgw₀_eq]
      exact hsame r₀ hr₀_mem
    have hr₀_diff : x₀ r₀ ≠ y₀ r₀ := by
      obtain ⟨h1, h2⟩ := hswap r₀ hr₀_mem
      rw [← h1, ← h2, hgw₀_eq]
      exact hne
    let r_g : Fin d → ℤ := g - tileOrigin N c
    have hrg_bounds : ∀ i : Fin d, (R : ℤ) ≤ r_g i ∧ r_g i < (N : ℤ) - (R : ℤ) := by
      intro i
      obtain ⟨hl, hu⟩ := hx₀y₀_diff r₀ hr₀_diff i
      obtain ⟨hwl, hwu⟩ := mem_radiusBall_iff.mp (hWR hw₀) i
      have hrg_eq : r_g i = r₀ i - w₀ i := by
        simp only [r_g, r₀, Pi.sub_apply, Pi.add_apply]; ring
      rw [hrg_eq]
      constructor <;> linarith
    have hw_in_box : ∀ w ∈ W, r_g + w ∈ hypercube 0 N := by
      intro w hw
      rw [mem_hypercube_iff]
      intro i
      obtain ⟨hl, hu⟩ := hrg_bounds i
      obtain ⟨hwl, hwu⟩ := mem_radiusBall_iff.mp (hWR hw) i
      simp only [Pi.zero_apply, zero_add, Pi.add_apply]
      constructor <;> linarith
    have hgw_eq : ∀ w : Fin d → ℤ, tileOrigin N c + (r_g + w) = g + w := fun w ↦ by
      ext i; simp only [r_g, Pi.add_apply, Pi.sub_apply]; ring
    have hdec_tile : slidingBlockCode W μ z_dec g = slidingBlockCode W μ x₀ r_g := by
      simp only [slidingBlockCode_apply]; congr 1; ext w
      rw [← hgw_eq w.1]
      exact (hswap (r_g + w.1) (hw_in_box w.1 w.2)).1
    have hz_tile : slidingBlockCode W μ z g = slidingBlockCode W μ y₀ r_g := by
      simp only [slidingBlockCode_apply]; congr 1; ext w
      rw [← hgw_eq w.1]
      exact (hswap (r_g + w.1) (hw_in_box w.1 w.2)).2
    rw [hdec_tile, hz_tile, hFx₀y₀]
  · push Not at hdiff
    simp only [slidingBlockCode_apply]; congr 1; ext w; exact hdiff w.1 w.2

private lemma moore_main_case {d : ℕ} {A : Type*} [Fintype A]
    (hq : 2 ≤ Fintype.card A) (hd : 1 ≤ d)
    (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hsurj : Function.Surjective (slidingBlockCode W μ))
    {x y : (Fin d → ℤ) → A} (hasym : AreAsymptotic x y)
    (hFxy : slidingBlockCode W μ x = slidingBlockCode W μ y) (hxy_ne : x ≠ y) :
    False := by
  classical
  -- Step 1: Translate `(x, y)` into the `2R`-interior of `[0, N)^d` to get `px₀ ≠ py₀`.
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  obtain ⟨R, hWR⟩ := exists_radiusBall_supset W
  let S : Finset (Fin d → ℤ) := hasym.toFinset
  obtain ⟨M_S, hSM⟩ := exists_radiusBall_supset S
  let v₀ : Fin d → ℤ := fun _ ↦ -((M_S + 2 * R : ℕ) : ℤ)
  let N : ℕ := 2 * M_S + 4 * R + 1
  have hN1 : 1 ≤ N := by omega
  let x₀ : (Fin d → ℤ) → A := shift v₀ x
  let y₀ : (Fin d → ℤ) → A := shift v₀ y
  have hFx₀y₀ : slidingBlockCode W μ x₀ = slidingBlockCode W μ y₀ := by
    rw [slidingBlockCode_shift W μ v₀ x, slidingBlockCode_shift W μ v₀ y, hFxy]
  have hx₀y₀_diff : ∀ r : Fin d → ℤ, x₀ r ≠ y₀ r →
      ∀ i : Fin d, 2 * (R : ℤ) ≤ r i ∧ r i < (N : ℤ) - 2 * (R : ℤ) := by
    intro r hr i
    have hmemS : v₀ + r ∈ S := (Set.Finite.mem_toFinset hasym).mpr hr
    have hrad := mem_radiusBall_iff.mp (hSM hmemS) i
    have hvri : (v₀ + r) i = r i - (M_S : ℤ) - 2 * (R : ℤ) := by
      simp only [Pi.add_apply, v₀]; push_cast; ring
    have hNcast : (N : ℤ) - 2 * (R : ℤ) = 2 * (M_S : ℤ) + 2 * (R : ℤ) + 1 := by
      push_cast [N]; ring
    rw [hvri] at hrad
    rw [hNcast]
    constructor <;> linarith
  let px₀ : hypercube 0 N → A := fun r ↦ x₀ r.1
  let py₀ : hypercube 0 N → A := fun r ↦ y₀ r.1
  have hpxy_ne : px₀ ≠ py₀ := by
    obtain ⟨s, hs⟩ : ∃ s, x s ≠ y s := by by_contra h; push Not at h; exact hxy_ne (funext h)
    let r₀ : Fin d → ℤ := s - v₀
    have hr₀_ne : x₀ r₀ ≠ y₀ r₀ := by simpa [x₀, y₀, r₀, shift_apply, add_sub_cancel] using hs
    have hr₀_mem : r₀ ∈ hypercube 0 N := by
      rw [mem_hypercube_iff]
      intro i
      obtain ⟨hl, hu⟩ := hx₀y₀_diff r₀ hr₀_ne i
      simp only [Pi.zero_apply, zero_add]
      constructor <;> linarith
    exact fun heq ↦ hr₀_ne (congrFun heq ⟨r₀, hr₀_mem⟩)
  -- Step 2: Choose `k` so `py₀`-avoiding `k^d`-tilings are fewer than inner blocks.
  obtain ⟨k, hkN, hcount⟩ := exists_folner_counting_lt hq hd hN1 R
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    simp at hkN
  let Q : Finset (Fin d → ℤ) := hypercube 0 (k * N)
  let Q_in : Finset (Fin d → ℤ) := innerHypercube 0 (k * N) R
  let AvoidTiles := (c : Fin d → Fin k) → {b : hypercube 0 N → A // b ≠ py₀}
  let InnerConfigs := Q_in → A
  have hcard_lt : Fintype.card AvoidTiles < Fintype.card InnerConfigs := by
    rw [card_avoidTiles d k N py₀]
    simpa only [InnerConfigs, Q_in, Fintype.card_fun, Fintype.card_coe,
      card_innerHypercube] using hcount
  -- Step 3: Lift any inner block via surjectivity and swap `py₀`-tiles to `px₀`.
  let decodeConfig : AvoidTiles → (Fin d → ℤ) → A := fun B g ↦
    if hg : g ∈ Q then
      let c := tileCoord d k N hk_pos g
      (B c).1 ⟨g - tileOrigin N c, sub_tileOrigin_mem d k N hk_pos hN1 hg⟩
    else a₀
  have hdecode_tile : ∀ (B : AvoidTiles) (c : Fin d → Fin k) {r : Fin d → ℤ}
      (hr : r ∈ hypercube 0 N), decodeConfig B (tileOrigin N c + r) = (B c).1 ⟨r, hr⟩ := by
    intro B c r hr
    have hg : tileOrigin N c + r ∈ Q := tileOrigin_add_mem_big c hr
    have hc : tileCoord d k N hk_pos (tileOrigin N c + r) = c :=
      (mem_tile_iff_tileCoord d k N hk_pos hN1 hg c).mp (tileOrigin_add_mem c hr)
    simp only [decodeConfig, hg, ↓reduceDIte]
    have haux : ∀ (c' : Fin d → Fin k)
        (hmem : tileOrigin N c + r - tileOrigin N c' ∈ hypercube 0 N),
        c' = c → (B c').1 ⟨tileOrigin N c + r - tileOrigin N c', hmem⟩ = (B c).1 ⟨r, hr⟩ := by
      rintro c' hmem rfl; simp
    exact haux _ _ hc
  let Ψ : AvoidTiles → InnerConfigs := fun B g ↦ slidingBlockCode W μ (decodeConfig B) g.1
  have hΨ_surj : Function.Surjective Ψ := by
    intro u
    let uExt : (Fin d → ℤ) → A := fun g ↦ if hg : g ∈ Q_in then u ⟨g, hg⟩ else a₀
    obtain ⟨z, hz⟩ := hsurj uExt
    let blockOf : (Fin d → Fin k) → (hypercube 0 N → A) := fun c r ↦ z (tileOrigin N c + r.1)
    let B : AvoidTiles := fun c ↦
      if h : blockOf c = py₀ then ⟨px₀, hpxy_ne⟩ else ⟨blockOf c, h⟩
    refine ⟨B, funext fun ⟨g, hg⟩ ↦ ?_⟩
    have htile : ∀ c : Fin d → Fin k,
        (∀ r ∈ hypercube 0 N, decodeConfig B (tileOrigin N c + r) = z (tileOrigin N c + r)) ∨
          (∀ r ∈ hypercube 0 N,
            decodeConfig B (tileOrigin N c + r) = x₀ r ∧ z (tileOrigin N c + r) = y₀ r) := by
      intro c
      by_cases hbc : blockOf c = py₀
      · refine Or.inr fun r hr ↦ ⟨?_, ?_⟩
        · rw [hdecode_tile B c hr]; simp [B, hbc, px₀]
        · simpa [blockOf, py₀] using congrFun hbc ⟨r, hr⟩
      · refine Or.inl fun r hr ↦ ?_
        rw [hdecode_tile B c hr]; simp [B, hbc, blockOf]
    have hgQ := moore_slidingBlockCode_replaceTile_eq W μ hk_pos hN1 hWR hkN hFx₀y₀ hx₀y₀_diff
      htile hg
    change slidingBlockCode W μ (decodeConfig B) g = u ⟨g, hg⟩
    rw [hgQ, hz]
    simp [uExt, hg]
  have hle := Fintype.card_le_of_surjective Ψ hΨ_surj
  omega

/-- **Moore's Theorem**: every surjective sliding-block code on `Fin d → ℤ` over a finite
alphabet is pre-injective. -/
theorem moore_surjective_imp_preInjective
    {d : ℕ} {A : Type*} [Finite A] (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hsurj : Function.Surjective (slidingBlockCode W μ)) :
    IsPreInjective (slidingBlockCode W μ) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  intro x y hasym hFxy
  by_contra hxy_ne
  by_cases hcard : Fintype.card A < 2
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hxy_ne (Subsingleton.elim x y)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hinj : Function.Injective (slidingBlockCode W μ) :=
        Finite.injective_iff_surjective.mpr hsurj
      exact hxy_ne (hinj hFxy)
    · exact moore_main_case (by omega) hd W μ hsurj hasym hFxy hxy_ne

private lemma myhill_main_case {d : ℕ} {A : Type*} [Fintype A]
    (hq : 2 ≤ Fintype.card A) (hd : 1 ≤ d)
    (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hpre : IsPreInjective (slidingBlockCode W μ))
    (hnot_surj : ¬ Function.Surjective (slidingBlockCode W μ)) :
    False := by
  classical
  -- Step 1: Extract a finite Garden-of-Eden pattern and translate it into `[0, M)^d`.
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨U, pU, hpU⟩ :=
    (hasGardenOfEden_iff_hasGardenOfEdenPattern W μ).mp hnot_surj
  obtain ⟨M_U, hUM⟩ := exists_radiusBall_supset U
  let v₀ : Fin d → ℤ := fun _ ↦ -(M_U : ℤ)
  let M : ℕ := 2 * M_U + 1
  have hM1 : 1 ≤ M := by omega
  have hU_sub : ∀ u ∈ U, u - v₀ ∈ hypercube 0 M := by
    intro u hu
    rw [mem_hypercube_iff]
    intro i
    obtain ⟨hl, hu'⟩ := mem_radiusBall_iff.mp (hUM hu) i
    simp only [Pi.zero_apply, zero_add, Pi.sub_apply, v₀]
    push_cast [M]
    constructor <;> linarith
  let p₀ : hypercube 0 M → A := fun z ↦
    if hz : v₀ + z.1 ∈ U then pU ⟨v₀ + z.1, hz⟩ else a₀
  have hp₀_avoid : ∀ (x : (Fin d → ℤ) → A) (g : Fin d → ℤ),
      ∃ z : hypercube 0 M, slidingBlockCode W μ x (g + z.1) ≠ p₀ z := by
    intro x g
    obtain ⟨u, hu⟩ := hpU (shift (g - v₀) x)
    have hu_mem : u.1 - v₀ ∈ hypercube 0 M := hU_sub u.1 u.2
    refine ⟨⟨u.1 - v₀, hu_mem⟩, ?_⟩
    have hshift : slidingBlockCode W μ (shift (g - v₀) x) u.1 =
        slidingBlockCode W μ x (g + (u.1 - v₀)) := by
      rw [slidingBlockCode_shift W μ (g - v₀) x, shift_apply]
      congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hp₀_eq : p₀ ⟨u.1 - v₀, hu_mem⟩ = pU u := by
      have hadd : v₀ + (u.1 - v₀) = u.1 := add_sub_cancel _ _
      simp only [p₀, hadd, u.2, ↓reduceDIte, Subtype.eta]
    rw [← hshift, hp₀_eq]
    exact hu
  -- Step 2: Choose `k` so inner configurations outnumber `p₀`-avoiding `k^d`-tilings.
  obtain ⟨R, hWR⟩ := exists_radiusBall_supset W
  obtain ⟨k, hkM, hcount⟩ := exists_folner_counting_lt hq hd hM1 R
  let Q : Finset (Fin d → ℤ) := hypercube 0 (k * M)
  let Q_in : Finset (Fin d → ℤ) := innerHypercube 0 (k * M) R
  let InnerConfigs := Q_in → A
  let AvoidTiles := (c : Fin d → Fin k) → {b : hypercube 0 M → A // b ≠ p₀}
  have hcard_lt : Fintype.card AvoidTiles < Fintype.card InnerConfigs := by
    rw [card_avoidTiles d k M p₀]
    simpa only [InnerConfigs, Q_in, Fintype.card_fun, Fintype.card_coe,
      card_innerHypercube] using hcount
  -- Step 3: Pigeonhole gives two distinct asymptotic extensions with equal images.
  let extInner : InnerConfigs → (Fin d → ℤ) → A := fun f g ↦
    if hg : g ∈ Q_in then f ⟨g, hg⟩ else a₀
  let Φ : InnerConfigs → AvoidTiles := fun f c ↦
    let b : hypercube 0 M → A := fun z ↦ slidingBlockCode W μ (extInner f) (tileOrigin M c + z.1)
    have hb : b ≠ p₀ := fun heq ↦ by
      obtain ⟨z, hz⟩ := hp₀_avoid (extInner f) (tileOrigin M c)
      exact hz (congrFun heq z)
    ⟨b, hb⟩
  obtain ⟨f₁, f₂, hf_ne, hΦ_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt Φ hcard_lt
  let x₁ : (Fin d → ℤ) → A := extInner f₁
  let x₂ : (Fin d → ℤ) → A := extInner f₂
  have hx_ne : x₁ ≠ x₂ := fun heq ↦ hf_ne (funext fun ⟨g, hg⟩ ↦ by
    simpa [x₁, x₂, extInner, hg] using congrFun heq g)
  have hasym : AreAsymptotic x₁ x₂ := by
    rw [areAsymptotic_iff]
    refine Q_in.finite_toSet.subset fun g hg ↦ ?_
    by_contra hg_not
    have hg' : g ∉ Q_in := fun h ↦ hg_not (Finset.mem_coe.mpr h)
    exact hg (by simp [x₁, x₂, extInner, hg'])
  have hFx_eq : slidingBlockCode W μ x₁ = slidingBlockCode W μ x₂ := by
    ext g
    by_cases hgQ : g ∈ Q
    · dsimp only [Q] at hgQ
      rw [hypercube_mul_eq_biUnion_subcube 0 k M] at hgQ
      rcases Finset.mem_biUnion.mp hgQ with ⟨c, _, hc⟩
      let z : Fin d → ℤ := g - tileOrigin M c
      have hz_mem : z ∈ hypercube 0 M :=
        mem_hypercube_sub_origin (mem_hypercubeSubcube_zero_iff.mp hc)
      have h1 : (Φ f₁ c).1 ⟨z, hz_mem⟩ = (Φ f₂ c).1 ⟨z, hz_mem⟩ :=
        congrFun (congrArg Subtype.val (congrFun hΦ_eq c)) ⟨z, hz_mem⟩
      have hadd : tileOrigin M c + z = g := add_sub_cancel _ _
      simpa [Φ, x₁, x₂, hadd] using h1
    · refine slidingBlockCode_eqOn_exterior W μ hWR (by omega : 2 * R ≤ k * M)
        (fun z hz ↦ ?_) g hgQ
      change z ∉ Q_in at hz
      simp [x₁, x₂, extInner, hz]
  exact hx_ne (hpre x₁ x₂ hasym hFx_eq)

/-- **Myhill's Theorem**: every pre-injective sliding-block code on `Fin d → ℤ` over a finite
alphabet is surjective. -/
theorem myhill_preInjective_imp_surjective
    {d : ℕ} {A : Type*} [Finite A] (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hpre : IsPreInjective (slidingBlockCode W μ)) :
    Function.Surjective (slidingBlockCode W μ) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  by_contra hnot_surj
  by_cases hcard : Fintype.card A < 2
  · have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hnot_surj fun y ↦ ⟨y, Subsingleton.elim _ _⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · have hinj : Function.Injective (slidingBlockCode W μ) :=
        fun x y h ↦ hpre x y (Set.toFinite _) h
      exact hnot_surj (Finite.injective_iff_surjective.mp hinj)
    · exact myhill_main_case (by omega) hd W μ hpre hnot_surj

/-- **Moore–Myhill Garden-of-Eden Theorem**: a sliding-block code on `Fin d → ℤ` over a finite
alphabet `A` is surjective if and only if it is pre-injective. -/
theorem mooreMyhill_surjective_iff_preInjective
    {d : ℕ} {A : Type*} [Finite A] (W : Finset (Fin d → ℤ)) (μ : (W → A) → A) :
    Function.Surjective (slidingBlockCode W μ) ↔ IsPreInjective (slidingBlockCode W μ) :=
  ⟨moore_surjective_imp_preInjective W μ, myhill_preInjective_imp_surjective W μ⟩

/-- Every injective sliding-block code on `Fin d → ℤ` over a finite discrete alphabet is
bijective and admits a sliding-block code inverse. -/
theorem injective_imp_bijective_and_reversible
    {d : ℕ} {A : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (W : Finset (Fin d → ℤ)) (μ : (W → A) → A)
    (hinj : Function.Injective (slidingBlockCode W μ)) :
    Function.Bijective (slidingBlockCode W μ) ∧
      ∃ (V : Finset (Fin d → ℤ)) (ν : (V → A) → A),
        Function.LeftInverse (slidingBlockCode V ν) (slidingBlockCode W μ) ∧
          Function.RightInverse (slidingBlockCode V ν) (slidingBlockCode W μ) := by
  have hsurj : Function.Surjective (slidingBlockCode W μ) :=
    (mooreMyhill_surjective_iff_preInjective W μ).mpr (IsPreInjective.of_injective hinj)
  have hbij : Function.Bijective (slidingBlockCode W μ) := ⟨hinj, hsurj⟩
  exact ⟨hbij, exists_inv_slidingBlockCode_of_bijective hbij⟩

end MooreMyhill

end Dynamics

/-! ### Non-Vacuity and Sharpness Examples on Integer Lattices -/

section Examples

open _root_.SymbolicDynamics.FullShift
open PaperLib.SymbolicDynamics.FullShift
open PaperLib.Dynamics

private def parityLatticeCA (x : (Fin 1 → ℤ) → Bool) : (Fin 1 → ℤ) → Bool :=
  fun v ↦ xor (x v) (x (v + fun _ ↦ 1))

private lemma exists_slidingBlockCode_parityLatticeCA :
    ∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
      parityLatticeCA = slidingBlockCode W μ := by
  classical
  let W : Finset (Fin 1 → ℤ) := {0, fun _ ↦ 1}
  let μ : (W → Bool) → Bool := fun p ↦
    xor (p ⟨0, Finset.mem_insert_self _ _⟩)
      (p ⟨fun _ ↦ 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  refine ⟨W, μ, ?_⟩
  ext x v
  simp [parityLatticeCA, μ]

private def paritySolvePos (y : (Fin 1 → ℤ) → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (paritySolvePos y n) (y (fun _ ↦ (n : ℤ)))

private def paritySolveNeg (y : (Fin 1 → ℤ) → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (paritySolveNeg y n) (y (fun _ ↦ -((n + 1 : ℕ) : ℤ)))

private def paritySolveInt (y : (Fin 1 → ℤ) → Bool) : ℤ → Bool
  | Int.ofNat n => paritySolvePos y n
  | Int.negSucc n => paritySolveNeg y (n + 1)

private lemma xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private lemma xor_xor_cancel_left (a b : Bool) : xor (xor a b) a = b := by
  cases a <;> cases b <;> rfl

private lemma xor_paritySolveInt (y : (Fin 1 → ℤ) → Bool) (k : ℤ) :
    xor (paritySolveInt y k) (paritySolveInt y (k + 1)) = y (fun _ ↦ k) := by
  cases k with
  | ofNat n =>
    change xor (paritySolvePos y n) (paritySolvePos y (n + 1)) = y (fun _ ↦ (n : ℤ))
    rw [paritySolvePos.eq_2]; exact xor_cancel_left _ _
  | negSucc n =>
    cases n with
    | zero =>
      change xor (paritySolveNeg y 1) (paritySolvePos y 0) = y (fun _ ↦ (-1 : ℤ))
      rw [paritySolveNeg.eq_2, paritySolvePos.eq_1]; exact xor_xor_cancel_left false _
    | succ m =>
      have hk1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [hk1]
      change xor (paritySolveNeg y (m + 2)) (paritySolveNeg y (m + 1)) =
        y (fun _ ↦ Int.negSucc (m + 1))
      rw [paritySolveNeg.eq_2]; exact xor_xor_cancel_left (paritySolveNeg y (m + 1)) _

private lemma surjective_parityLatticeCA : Function.Surjective parityLatticeCA := by
  intro y
  refine ⟨fun v ↦ paritySolveInt y (v 0), ?_⟩
  ext v
  have hv : (fun _ : Fin 1 ↦ v 0) = v :=
    funext fun ⟨i, hi⟩ ↦ by obtain rfl : i = 0 := (by omega); rfl
  simp only [parityLatticeCA, Pi.add_apply]
  rw [xor_paritySolveInt y (v 0), hv]

-- Non-vacuity and sharpness: 1D XOR parity CA is surjective and pre-injective, yet not injective.
example :
    (∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
      parityLatticeCA = slidingBlockCode W μ) ∧
      Function.Surjective parityLatticeCA ∧
      IsPreInjective parityLatticeCA ∧
      ¬ Function.Injective parityLatticeCA := by
  refine ⟨exists_slidingBlockCode_parityLatticeCA, surjective_parityLatticeCA, ?_, ?_⟩
  · obtain ⟨W, μ, hW⟩ := exists_slidingBlockCode_parityLatticeCA
    rw [hW]
    exact (mooreMyhill_surjective_iff_preInjective W μ).mp (hW ▸ surjective_parityLatticeCA)
  · intro hinj
    have heq : parityLatticeCA (fun _ ↦ false) = parityLatticeCA (fun _ ↦ true) := by
      ext v; simp [parityLatticeCA]
    exact Bool.false_ne_true (congrFun (hinj heq) 0)

private def constFalseLatticeCA (_ : (Fin 1 → ℤ) → Bool) : (Fin 1 → ℤ) → Bool := fun _ ↦ false

-- Non-vacuity: constant-`false` CA is a sliding-block code neither surjective nor pre-injective.
example :
    (∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
      constFalseLatticeCA = slidingBlockCode W μ) ∧
      ¬ Function.Surjective constFalseLatticeCA ∧
      ¬ IsPreInjective constFalseLatticeCA := by
  refine ⟨⟨∅, fun _ ↦ false, rfl⟩, ?_, ?_⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj (fun _ ↦ true)
    exact Bool.false_ne_true (congrFun hx 0)
  · intro hpre
    let x₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
    let x₁ : (Fin 1 → ℤ) → Bool := fun v ↦ decide (v 0 = 0)
    have hasym : AreAsymptotic x₀ x₁ := by
      rw [areAsymptotic_iff]
      refine (Set.finite_singleton (0 : Fin 1 → ℤ)).subset fun v hv ↦ ?_
      simp only [Set.mem_ofPred_eq] at hv
      have hv0 : v 0 = 0 := by by_contra hne; exact hv (by simp [x₀, x₁, hne])
      ext ⟨i, hi⟩; obtain rfl : i = 0 := (by omega); exact hv0
    have heq : x₀ = x₁ := hpre x₀ x₁ hasym rfl
    exact Bool.false_ne_true (by simpa [x₀, x₁] using congrFun heq 0)

private def broadcastOriginLatticeMap (x : (Fin 1 → ℤ) → Bool) : (Fin 1 → ℤ) → Bool :=
  fun _ ↦ x 0

-- Sharpness for Curtis–Hedlund–Lyndon: continuous origin broadcast fails shift-equivariance.
example :
    Continuous broadcastOriginLatticeMap ∧
      (¬ ∀ (g : Fin 1 → ℤ) (x : (Fin 1 → ℤ) → Bool),
        broadcastOriginLatticeMap (shift g x) = shift g (broadcastOriginLatticeMap x)) ∧
      (¬ ∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
        broadcastOriginLatticeMap = slidingBlockCode W μ) := by
  have hcont : Continuous broadcastOriginLatticeMap := by
    rw [show broadcastOriginLatticeMap =
      fun (x : (Fin 1 → ℤ) → Bool) (_ : Fin 1 → ℤ) ↦ x 0 from rfl]
    exact continuous_pi fun _ ↦ continuous_apply 0
  have hnot_eq : ¬ ∀ (g : Fin 1 → ℤ) (x : (Fin 1 → ℤ) → Bool),
      broadcastOriginLatticeMap (shift g x) = shift g (broadcastOriginLatticeMap x) := by
    intro h
    let g : Fin 1 → ℤ := fun _ ↦ 1
    let x : (Fin 1 → ℤ) → Bool := fun v ↦ decide (v 0 = 0)
    have h0 := congrFun (h g x) 0
    simp [broadcastOriginLatticeMap, g, x, shift_apply] at h0
  refine ⟨hcont, hnot_eq, ?_⟩
  rintro ⟨W, μ, hW⟩
  exact hnot_eq fun g x ↦ by rw [hW]; exact slidingBlockCode_shift W μ g x

private noncomputable def eventuallyFalseLatticeDetector (x : (Fin 1 → ℤ) → Bool) :
    (Fin 1 → ℤ) → Bool :=
  let _ := Classical.propDecidable
  fun v ↦ decide (∃ N : ℕ, ∀ n : ℕ, N ≤ n → x (v + fun _ ↦ (n : ℤ)) = false)

-- Sharpness for Curtis–Hedlund–Lyndon: shift-equivariant detector is discontinuous.
example :
    (∀ (g : Fin 1 → ℤ) (x : (Fin 1 → ℤ) → Bool),
      eventuallyFalseLatticeDetector (shift g x) = shift g (eventuallyFalseLatticeDetector x)) ∧
      (¬ ∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
        eventuallyFalseLatticeDetector = slidingBlockCode W μ) ∧
      ¬ Continuous eventuallyFalseLatticeDetector := by
  classical
  have heq : ∀ (g : Fin 1 → ℤ) (x : (Fin 1 → ℤ) → Bool),
      eventuallyFalseLatticeDetector (shift g x) = shift g (eventuallyFalseLatticeDetector x) := by
    intro g x; ext v; simp only [eventuallyFalseLatticeDetector, shift_apply]; congr 1
    simp only [add_assoc]
  have hnot_sbc : ¬ ∃ (W : Finset (Fin 1 → ℤ)) (μ : (W → Bool) → Bool),
      eventuallyFalseLatticeDetector = slidingBlockCode W μ := by
    rintro ⟨W, μ, hW⟩
    let M : ℕ := W.sup (fun w ↦ (w 0).natAbs) + 1
    let x₀ : (Fin 1 → ℤ) → Bool := fun _ ↦ false
    let x₁ : (Fin 1 → ℤ) → Bool := fun v ↦ decide ((M : ℤ) ≤ v 0)
    have hrule : slidingBlockCode W μ x₀ 0 = slidingBlockCode W μ x₁ 0 := by
      simp only [slidingBlockCode_apply]; congr 1; ext w
      have hnat : (w.1 0).natAbs < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun u : Fin 1 → ℤ ↦ (u 0).natAbs) w.2)
      have hlt : (0 + w.1) 0 < (M : ℤ) := by
        simp only [Pi.add_apply, Pi.zero_apply, zero_add]
        exact lt_of_le_of_lt Int.le_natAbs (Int.ofNat_lt.mpr hnat)
      dsimp only [x₀, x₁]; rw [decide_eq_false (not_le.mpr hlt)]
    have hx₀_true : eventuallyFalseLatticeDetector x₀ 0 = true := by
      simp only [eventuallyFalseLatticeDetector]
      exact decide_eq_true ⟨0, fun _ _ ↦ rfl⟩
    have hx₁_false : eventuallyFalseLatticeDetector x₁ 0 = false := by
      simp only [eventuallyFalseLatticeDetector]
      refine decide_eq_false ?_; rintro ⟨N, hN⟩
      have hmem := hN (max N M) (le_max_left N M)
      have hge : (M : ℤ) ≤ (0 + fun _ : Fin 1 ↦ ((max N M : ℕ) : ℤ)) 0 := by
        simp only [Pi.add_apply, Pi.zero_apply, zero_add]
        exact Int.ofNat_le.mpr (le_max_right N M)
      dsimp only [x₁] at hmem; rw [decide_eq_true hge] at hmem; exact absurd hmem (by decide)
    have h0 : eventuallyFalseLatticeDetector x₀ 0 = eventuallyFalseLatticeDetector x₁ 0 := by
      rw [hW]; exact hrule
    rw [hx₀_true, hx₁_false] at h0; exact absurd h0 (by decide)
  refine ⟨heq, hnot_sbc, fun hcont ↦ hnot_sbc ?_⟩
  exact (continuous_and_shift_comm_iff_exists_slidingBlockCode
    eventuallyFalseLatticeDetector).mp ⟨hcont, heq⟩

end Examples

end PaperLib
