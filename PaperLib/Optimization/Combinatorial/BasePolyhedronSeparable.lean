module

public import PaperLib.Analysis.Convex.AbsoluteMajorization
public import PaperLib.Optimization.Combinatorial.SupermodularExt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Separable Convex Optimization over Base Polyhedra and Least `(a, b)`-Majorized Elements

Submodular dependence sets `Optimization.depSet`, an elementary layer-cake subgradient lemma on
base polyhedra, Fujishige's Theorem 8.1 characterizing optimality of separable convex objectives
over real and integral base polyhedra, and existence (and continuous uniqueness) of least
`(a, b)`-majorized base vectors in the continuous and discrete regimes (Fujishige 1980, 2005;
Groenevelt 1991; Veinott 1971; Dutta–Ray 1989) under standard Lean axioms.

## Main declarations

* `Optimization.depSet`, `Optimization.mem_depSet_iff`, `Optimization.coe_depSet`,
  `Optimization.mem_depSet_self`, `Optimization.depSet_subset_of_isTightSet`,
  `Optimization.isTightSet_depSet`,
  `Optimization.exists_pos_smul_single_sub_mem_basePolyhedron_iff`,
  `Optimization.add_single_sub_mem_basePolyhedron_iff_int`,
  `Optimization.add_single_sub_mem_basePolyhedron_iff_of_mem_intVectors`:
  submodular dependence sets and elementary exchange directions in real and integral base
  polyhedra.
* `Optimization.exists_subgradient_basePolyhedron`:
  elementary layer-cake subgradient selection separating interval bounds consistent on
  `depSet`.
* `Optimization.basePolyhedronSeparable_iff_depSet`, `Optimization.basePolyhedronSeparable_iff`,
  `Optimization.basePolyhedronSeparable_int_iff`,
  `Optimization.basePolyhedronSeparable_inter_intVectors_iff`:
  Fujishige's separable convex optimization optimality criteria over real and integral base
  polyhedra.
* `Optimization.isLeastABMajorized_basePolyhedron_of_isMinOn_quad`,
  `Optimization.exists_isLeastABMajorized_basePolyhedron`,
  `Optimization.existsUnique_isLeastABMajorized_basePolyhedron`,
  `Optimization.finite_basePolyhedron_int`,
  `Optimization.isLeastABMajorized_basePolyhedron_int_of_isMinOn_quad`,
  `Optimization.exists_isLeastABMajorized_basePolyhedron_int`,
  `Optimization.isLeastABMajorized_basePolyhedron_inter_intVectors_of_isMinOn_quad`,
  `Optimization.exists_isLeastABMajorized_basePolyhedron_inter_intVectors`:
  continuous and discrete least `(a, b)`-majorized base elements via quadratic minimization.
* Concrete `Fin 2` non-vacuity and separation witnesses on `uniformCapOneFinTwo` and
  `uniformCapOneFinTwoReal`.
-/

public section

namespace Optimization

open scoped Topology

/-! ### 1. Submodular dependence sets and exchange directions -/

section DepSet

variable {E K : Type*}

/-- The *dependence set* `dep(x, k)` of an element `k : E` at `x : E → K` with respect to
`f : Finset E → K`, consisting of all `i : E` contained in every `x`-tight set containing `k`. -/
noncomputable def depSet [Fintype E] [AddCommMonoid K] (f : Finset E → K) (x : E → K)
    (k : E) : Finset E := by
  classical
  exact Finset.univ.filter (fun i ↦ ∀ S : Finset E, IsTightSet f x S → k ∈ S → i ∈ S)

/-- Membership characterization of `Optimization.depSet`. -/
@[simp, grind =]
theorem mem_depSet_iff [Fintype E] [AddCommMonoid K] {f : Finset E → K} {x : E → K}
    {k i : E} : i ∈ depSet f x k ↔ ∀ S : Finset E, IsTightSet f x S → k ∈ S → i ∈ S := by
  classical
  simp [depSet]

/-- Set coercion characterization of `Optimization.depSet`. -/
theorem coe_depSet [Fintype E] [AddCommMonoid K] (f : Finset E → K) (x : E → K) (k : E) :
    (depSet f x k : Set E) = {i | ∀ S : Finset E, IsTightSet f x S → k ∈ S → i ∈ S} := by
  ext i
  exact mem_depSet_iff

/-- Every element `k` belongs to its own dependence set `depSet f x k`. -/
theorem mem_depSet_self [Fintype E] [AddCommMonoid K] (f : Finset E → K) (x : E → K) (k : E) :
    k ∈ depSet f x k :=
  mem_depSet_iff.mpr fun _ _ hk ↦ hk

/-- Every `x`-tight set containing `k` contains `depSet f x k`. -/
theorem depSet_subset_of_isTightSet [Fintype E] [AddCommMonoid K] {f : Finset E → K} {x : E → K}
    {k : E} {S : Finset E} (hS : IsTightSet f x S) (hk : k ∈ S) : depSet f x k ⊆ S :=
  fun _ hi ↦ mem_depSet_iff.mp hi S hS hk

private lemma exists_inter_tight_of_nonempty [DecidableEq E] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {x : E → K} (hx : x ∈ extendedPolymatroid f) :
    ∀ 𝒜 : Finset (Finset E), 𝒜.Nonempty → (∀ S ∈ 𝒜, IsTightSet f x S) →
      ∃ T : Finset E, IsTightSet f x T ∧ ∀ i : E, i ∈ T ↔ ∀ S ∈ 𝒜, i ∈ S := by
  intro 𝒜 h𝒜 hS
  induction 𝒜 using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty h𝒜)
  | @insert S 𝒜' hS𝒜' ih =>
    rcases 𝒜'.eq_empty_or_nonempty with rfl | h𝒜'
    · refine ⟨S, hS S (Finset.mem_singleton_self S), fun i ↦ by simp⟩
    · obtain ⟨T', hT't, hT'mem⟩ := ih h𝒜' fun U hU ↦ hS U (Finset.mem_insert_of_mem hU)
      refine ⟨S ∩ T', (hS S (Finset.mem_insert_self S 𝒜')).inter hf hx hT't, fun i ↦ ?_⟩
      simp [Finset.mem_inter, hT'mem]

/-- For submodular `f` and `x ∈ basePolyhedron f`, `depSet f x k` is itself `x`-tight
(without requiring `f ∅ = 0`, because `Finset.univ` is `x`-tight). -/
theorem isTightSet_depSet [Fintype E] [DecidableEq E] [AddCommMonoid K] [PartialOrder K]
    [IsOrderedCancelAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f) {x : E → K}
    (hx : x ∈ basePolyhedron f) (k : E) : IsTightSet f x (depSet f x k) := by
  classical
  let 𝒜 : Finset (Finset E) := Finset.univ.filter (fun S : Finset E ↦ IsTightSet f x S ∧ k ∈ S)
  have h𝒜 : 𝒜.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, isTightSet_univ_of_mem_basePolyhedron hx, Finset.mem_univ k⟩⟩
  obtain ⟨T, hTt, hTmem⟩ := exists_inter_tight_of_nonempty hf hx.1 𝒜 h𝒜
    fun S hS ↦ (Finset.mem_filter.mp hS).2.1
  have hTeq : T = depSet f x k := by
    ext i
    rw [hTmem i, mem_depSet_iff]
    simp [𝒜]
  exact hTeq ▸ hTt

private lemma sum_add_smul_single_sub [DecidableEq E] [CommRing K] (x : E → K) (α : K)
    (k i : E) (S : Finset E) :
    ∑ e ∈ S, (x + α • (Pi.single k (1 : K) - Pi.single i (1 : K)) : E → K) e =
      (∑ e ∈ S, x e) + α * ((if k ∈ S then 1 else 0) - (if i ∈ S then 1 else 0)) := by
  classical
  have hsum_single (a : E) :
      ∑ e ∈ S, (Pi.single a (1 : K) : E → K) e = if a ∈ S then 1 else 0 := by
    by_cases ha : a ∈ S <;> simp [ha, Pi.single_apply]
  simp_rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, hsum_single]

private lemma sum_add_single_sub [DecidableEq E] [AddCommGroup K] [One K] (x : E → K)
    (k i : E) (S : Finset E) :
    ∑ e ∈ S, (x + Pi.single k (1 : K) - Pi.single i (1 : K) : E → K) e =
      (∑ e ∈ S, x e) + (if k ∈ S then 1 else 0) - (if i ∈ S then 1 else 0) := by
  classical
  have hsum_single (a : E) :
      ∑ e ∈ S, (Pi.single a (1 : K) : E → K) e = if a ∈ S then 1 else 0 := by
    by_cases ha : a ∈ S <;> simp [ha, Pi.single_apply]
  simp_rw [Pi.sub_apply, Pi.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hsum_single]

/-- **Continuous Dependence-Set Exchange Equivalence**: for `x ∈ basePolyhedron f` over `ℝ`,
`x + α • (e_k - e_i) ∈ basePolyhedron f` for some `α > 0` iff `i ∈ depSet f x k`. -/
theorem exists_pos_smul_single_sub_mem_basePolyhedron_iff [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} {x : E → ℝ} (hx : x ∈ basePolyhedron f) (i k : E) :
    (∃ α : ℝ, 0 < α ∧ x + α • (Pi.single k 1 - Pi.single i 1) ∈ basePolyhedron f) ↔
      i ∈ depSet f x k := by
  classical
  refine ⟨?_, fun hi ↦ ?_⟩
  · rintro ⟨α, hα, hy⟩
    rw [mem_depSet_iff]
    intro S hS hkS
    by_contra hiS
    have hle := hy.1 S
    rw [sum_add_smul_single_sub, isTightSet_iff.mp hS] at hle
    simp only [hkS, ↓reduceIte, hiS] at hle
    linarith
  · by_cases hik : i = k
    · subst hik
      refine ⟨1, zero_lt_one, ?_⟩
      simpa using hx
    · let ℱ : Finset (Finset E) := Finset.univ.filter (fun S : Finset E ↦ k ∈ S ∧ i ∉ S)
      have hℱ : ℱ.Nonempty := ⟨{k}, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_singleton_self k, by simpa [Finset.mem_singleton] using hik⟩⟩
      let α : ℝ := ℱ.inf' hℱ (fun S ↦ f S - ∑ e ∈ S, x e)
      have hα : 0 < α := (Finset.lt_inf'_iff hℱ).mpr fun S hS ↦ by
        obtain ⟨_, hkS, hiS⟩ := Finset.mem_filter.mp hS
        have hnt : ¬ IsTightSet f x S := fun ht ↦ hiS (mem_depSet_iff.mp hi S ht hkS)
        exact sub_pos.mpr ((hx.1 S).lt_of_ne (by simpa [isTightSet_iff] using hnt))
      refine ⟨α, hα, ?_, ?_⟩
      · intro S
        rw [sum_add_smul_single_sub]
        by_cases hkS : k ∈ S <;> by_cases hiS : i ∈ S
        · simp [hkS, hiS, hx.1 S]
        · have hSmem : S ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkS, hiS⟩
          have hαS : α ≤ f S - ∑ e ∈ S, x e := Finset.inf'_le _ hSmem
          simp [hkS, hiS]; linarith
        · simp [hkS, hiS]; linarith [hx.1 S]
        · simp [hkS, hiS, hx.1 S]
      · rw [sum_add_smul_single_sub]
        simp [hx.2]

/-- **Integer Dependence-Set Exchange Equivalence**: for `f : Finset E → ℤ` and
`x ∈ basePolyhedron f`, `x + e_k - e_i ∈ basePolyhedron f` iff `i ∈ depSet f x k`. -/
theorem add_single_sub_mem_basePolyhedron_iff_int [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} {x : E → ℤ} (hx : x ∈ basePolyhedron f) (i k : E) :
    x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f ↔ i ∈ depSet f x k := by
  classical
  refine ⟨fun hy ↦ mem_depSet_iff.mpr fun S hS hkS ↦ ?_, fun hi ↦ ⟨fun S ↦ ?_, ?_⟩⟩
  · by_contra hiS
    have hle := hy.1 S
    rw [sum_add_single_sub, isTightSet_iff.mp hS] at hle
    simp only [hkS, ↓reduceIte, hiS] at hle
    omega
  · rw [sum_add_single_sub]
    by_cases hkS : k ∈ S <;> by_cases hiS : i ∈ S
    · simp [hkS, hiS, hx.1 S]
    · have hnt : ¬ IsTightSet f x S := fun ht ↦ hiS (mem_depSet_iff.mp hi S ht hkS)
      have hlt : ∑ e ∈ S, x e < f S := (hx.1 S).lt_of_ne (by simpa [isTightSet_iff] using hnt)
      simp only [hkS, ↓reduceIte, hiS, sub_zero]
      omega
    · simp only [hkS, ↓reduceIte, hiS]
      have := hx.1 S
      omega
    · simp [hkS, hiS, hx.1 S]
  · rw [sum_add_single_sub]
    simp [hx.2]

private lemma isSubmodular_int_iff_cast [DecidableEq E] {f : Finset E → ℤ} :
    TauCeti.IsSubmodular (fun S ↦ (f S : ℝ)) ↔ TauCeti.IsSubmodular f := by
  simp only [TauCeti.isSubmodular_def]
  constructor <;> intro h A B
  · exact Int.cast_le.mp (by simpa only [← Int.cast_add] using h A B)
  · simpa only [← Int.cast_add] using Int.cast_le.mpr (h A B)

private lemma mem_basePolyhedron_int_iff_cast [Fintype E] {f : Finset E → ℤ} {x : E → ℤ} :
    (fun e ↦ (x e : ℝ)) ∈ basePolyhedron (fun S ↦ (f S : ℝ)) ↔ x ∈ basePolyhedron f := by
  constructor <;> intro h <;> refine ⟨fun S ↦ ?_, ?_⟩
  · exact Int.cast_le.mp (by simpa only [← Int.cast_sum] using h.1 S)
  · exact Int.cast_injective (by simpa only [← Int.cast_sum] using h.2)
  · simpa only [← Int.cast_sum] using Int.cast_le.mpr (h.1 S)
  · simpa only [← Int.cast_sum] using congrArg (Int.cast : ℤ → ℝ) h.2

private lemma isTightSet_int_iff_cast {f : Finset E → ℤ} {x : E → ℤ} {S : Finset E} :
    IsTightSet (fun T ↦ (f T : ℝ)) (fun e ↦ (x e : ℝ)) S ↔ IsTightSet f x S := by
  rw [isTightSet_iff, isTightSet_iff]
  constructor <;> intro h
  · exact Int.cast_injective (by simpa only [← Int.cast_sum] using h)
  · simpa only [← Int.cast_sum] using congrArg (Int.cast : ℤ → ℝ) h

/-- **Integral Real Dependence-Set Exchange Equivalence**: for integer-valued `f : Finset E → ℝ`
and `x ∈ basePolyhedron f ∩ intVectors E`, `x + e_k - e_i ∈ basePolyhedron f` iff
`i ∈ depSet f x k`. -/
theorem add_single_sub_mem_basePolyhedron_iff_of_mem_intVectors [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf_int : f ∈ intVectors (Finset E)) {x : E → ℝ}
    (hx : x ∈ basePolyhedron f) (hx_int : x ∈ intVectors E) (i k : E) :
    x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f ↔ i ∈ depSet f x k := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨xZ, hxZ⟩ := exists_int_eq_of_mem_intVectors hx_int
  have hxZ_mem : xZ ∈ basePolyhedron fZ :=
    mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hxZ] using hx)
  have hcast_eq : x + Pi.single k (1 : ℝ) - Pi.single i 1 =
      fun e ↦ ((xZ + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) e : ℝ) := by
    rw [← hxZ]
    ext e
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Int.cast_sub, Int.cast_add,
      Int.cast_ite, Int.cast_one, Int.cast_zero]
  have hmem_iff : x + Pi.single k (1 : ℝ) - Pi.single i 1 ∈ basePolyhedron f ↔
      xZ + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) ∈ basePolyhedron fZ := by
    rw [hcast_eq, ← hfZ]
    exact mem_basePolyhedron_int_iff_cast
  have hdep_iff : i ∈ depSet f x k ↔ i ∈ depSet fZ xZ k := by
    rw [← hfZ, ← hxZ]
    simp only [mem_depSet_iff, isTightSet_int_iff_cast]
  rw [hmem_iff, hdep_iff]
  exact add_single_sub_mem_basePolyhedron_iff_int hxZ_mem i k

end DepSet

/-! ### 2. Elementary base-polyhedron layer-cake subgradient lemma -/

section Subgradient

private lemma isTightSet_biUnion_nonempty {E K ι : Type*} [DecidableEq E] [AddCommMonoid K]
    [PartialOrder K] [IsOrderedCancelAddMonoid K] {f : Finset E → K} (hf : TauCeti.IsSubmodular f)
    {x : E → K} (hx : x ∈ extendedPolymatroid f) {I : Finset ι} (hI : I.Nonempty)
    {S : ι → Finset E} (hS : ∀ i ∈ I, IsTightSet f x (S i)) :
    IsTightSet f x (I.biUnion S) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hI)
  | @insert a I' _ ih =>
    rw [Finset.biUnion_insert]
    rcases I'.eq_empty_or_nonempty with rfl | hI'
    · simpa using hS a (Finset.mem_singleton_self a)
    · exact (hS a (Finset.mem_insert_self a I')).union hf hx
        (ih hI' fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))

private lemma sum_fin_indicator_sub_succ (m : ℕ) (p : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    ∑ j : Fin m, (p j.succ - p j.castSucc) * (if a.val ≤ j.val then 1 else 0) =
      p (Fin.last m) - p a := by
  induction m with
  | zero =>
    have ha : a = 0 := Fin.ext (by omega)
    subst ha
    simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun a' ↦ ?_) a
    · simp only [Fin.val_zero, zero_le, ↓reduceIte, mul_one, Fin.castSucc_zero,
        Fin.succ_zero_eq_one, Fin.val_succ]
      have htail : ∑ x : Fin m, (p x.succ.succ - p x.succ.castSucc) =
          p (Fin.last (m + 1)) - p 1 := by
        simpa [Fin.succ_last, Fin.succ_zero_eq_one] using ih (fun r ↦ p r.succ) 0
      rw [htail]
      ring
    · have hhead : (if (a'.succ.val : ℕ) ≤ (0 : Fin (m + 1)).val then (1 : ℝ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ absurd h (by simp)
      rw [hhead, mul_zero, zero_add]
      simp only [Fin.val_succ]
      simpa [Nat.add_le_add_iff_right, Fin.succ_last] using ih (fun r ↦ p r.succ) a'

/-- **Elementary Base-Polyhedron Layer-Cake Subgradient Lemma**: for submodular `f`,
`x ∈ basePolyhedron f`, and bounds `l, u : E → ℝ` satisfying `l i ≤ u k` whenever
`i ∈ depSet f x k` (in particular `l e ≤ u e`), there exists a separating subgradient `c : E → ℝ`
with `l e ≤ c e ≤ u e` minimizing `y ↦ ∑ e, c e * y e` at `x` over `basePolyhedron f`. -/
theorem exists_subgradient_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {x : E → ℝ} (hx : x ∈ basePolyhedron f)
    (l u : E → ℝ) (hexch : ∀ i k, i ∈ depSet f x k → l i ≤ u k) :
    ∃ c : E → ℝ, (∀ e, l e ≤ c e ∧ c e ≤ u e) ∧
      ∀ y ∈ basePolyhedron f, ∑ e, c e * x e ≤ ∑ e, c e * y e := by
  classical
  rcases isEmpty_or_nonempty E with hE | hne
  · exact ⟨l, fun e ↦ isEmptyElim e, fun y _ ↦ by simp⟩
  · obtain ⟨e₀⟩ := hne
    let P : Finset ℝ := Finset.univ.image l ∪ Finset.univ.image u
    have hl_mem (e : E) : l e ∈ P :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem l (Finset.mem_univ e))
    have hu_mem (e : E) : u e ∈ P :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ e))
    have hP_pos : 0 < P.card := Finset.card_pos.mpr ⟨l e₀, hl_mem e₀⟩
    let m : ℕ := P.card - 1
    have hcard : P.card = m + 1 := (Nat.sub_add_cancel hP_pos).symm
    let p : Fin (m + 1) → ℝ := P.orderEmbOfFin hcard
    have hp_strict : StrictMono p := (P.orderEmbOfFin hcard).strictMono
    have hp_mono : Monotone p := hp_strict.monotone
    have hp_mem (r : ℝ) (hr : r ∈ P) : ∃ a : Fin (m + 1), p a = r := by
      have hrg : r ∈ Set.range p := by
        rw [Finset.range_orderEmbOfFin P hcard]
        exact Finset.mem_coe.mpr hr
      exact hrg
    let θ : Fin m → ℝ := fun j ↦ (p j.castSucc + p j.succ) / 2
    have hθ_lt (j : Fin m) : p j.castSucc < θ j ∧ θ j < p j.succ := by
      have hlt : p j.castSucc < p j.succ := hp_strict (Fin.castSucc_lt_succ (i := j))
      exact ⟨by dsimp only [θ]; linarith, by dsimp only [θ]; linarith⟩
    let I : Fin m → Finset E := fun j ↦ Finset.univ.filter (fun k ↦ u k < θ j)
    let T : Fin m → Finset E := fun j ↦ (I j).biUnion (depSet f x)
    let c : E → ℝ := fun e ↦
      p (Fin.last m) - ∑ j : Fin m, (p j.succ - p j.castSucc) * (if e ∈ T j then 1 else 0)
    refine ⟨c, fun e ↦ ⟨?_, ?_⟩, fun y hy ↦ ?_⟩
    · obtain ⟨al, hal⟩ := hp_mem (l e) (hl_mem e)
      have hle_ind (j : Fin m) :
          (if e ∈ T j then (1 : ℝ) else 0) ≤ (if al.val ≤ j.val then 1 else 0) := by
        by_cases halj : al.val ≤ j.val
        · simp [halj]; split_ifs <;> norm_num
        · have hj_lt : j.succ ≤ al := Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
          have hle_le : θ j < l e := (hθ_lt j).2.trans_le (hal ▸ hp_mono hj_lt)
          have heTj : e ∉ T j := by
            intro heT
            rw [Finset.mem_biUnion] at heT
            obtain ⟨k, hkI, hek⟩ := heT
            have huk : u k < θ j := (Finset.mem_filter.mp hkI).2
            exact absurd ((hexch e k hek).trans_lt huk) hle_le.asymm
          simp [halj, heTj]
      have hsum_le : ∑ j : Fin m, (p j.succ - p j.castSucc) * (if e ∈ T j then 1 else 0) ≤
          p (Fin.last m) - l e := by
        rw [← hal, ← sum_fin_indicator_sub_succ m p al]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_ind j) ?_
        exact sub_nonneg.mpr (hp_strict (Fin.castSucc_lt_succ (i := j))).le
      dsimp only [c]; linarith
    · obtain ⟨au, hau⟩ := hp_mem (u e) (hu_mem e)
      have hle_ind (j : Fin m) :
          (if au.val ≤ j.val then (1 : ℝ) else 0) ≤ (if e ∈ T j then 1 else 0) := by
        by_cases hauj : au.val ≤ j.val
        · have hau_cast : au ≤ j.castSucc := Fin.le_def.mpr hauj
          have hue_lt : u e < θ j := (hau ▸ hp_mono hau_cast).trans_lt (hθ_lt j).1
          have heTj : e ∈ T j := Finset.mem_biUnion.mpr
            ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hue_lt⟩, mem_depSet_self f x e⟩
          simp [hauj, heTj]
        · simp [hauj]; split_ifs <;> norm_num
      have hsum_ge : p (Fin.last m) - u e ≤
          ∑ j : Fin m, (p j.succ - p j.castSucc) * (if e ∈ T j then 1 else 0) := by
        rw [← hau, ← sum_fin_indicator_sub_succ m p au]
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hle_ind j) ?_
        exact sub_nonneg.mpr (hp_strict (Fin.castSucc_lt_succ (i := j))).le
      dsimp only [c]; linarith
    · have hsum_eval (z : E → ℝ) : ∑ e, c e * z e =
          p (Fin.last m) * (∑ e, z e) -
            ∑ j : Fin m, (p j.succ - p j.castSucc) * ∑ e ∈ T j, z e := by
        have hstep1 : ∑ e, c e * z e =
            ∑ e, (p (Fin.last m) * z e -
              ∑ j : Fin m, (p j.succ - p j.castSucc) * ((if e ∈ T j then 1 else 0) * z e)) := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [c, sub_mul, Finset.sum_mul, mul_assoc]
        rw [hstep1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hT_le (j : Fin m) : ∑ e ∈ T j, y e ≤ ∑ e ∈ T j, x e := by
        rcases (I j).eq_empty_or_nonempty with hI_empty | hI_ne
        · have hT_empty : T j = ∅ := by simp [T, hI_empty]
          simp [hT_empty]
        · have hT_tight : IsTightSet f x (T j) :=
            isTightSet_biUnion_nonempty hf hx.1 hI_ne fun k _ ↦ isTightSet_depSet hf hx k
          rw [isTightSet_iff.mp hT_tight]
          exact hy.1 (T j)
      have htot : ∑ e, y e = ∑ e, x e := by rw [hy.2, hx.2]
      rw [hsum_eval x, hsum_eval y, htot]
      refine sub_le_sub_left (Finset.sum_le_sum fun j _ ↦ ?_) _
      exact mul_le_mul_of_nonneg_left (hT_le j)
        (sub_nonneg.mpr (hp_strict (Fin.castSucc_lt_succ (i := j))).le)

end Subgradient

/-! ### 3. Fujishige Theorem 8.1: Separable convex optimization over base polyhedra -/

section SeparableConvex

private lemma convex_line_step_mem {E : Type*} [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    {x y : E → ℝ} (hx : x ∈ basePolyhedron f) (hy : y ∈ basePolyhedron f) {i k : E} {α t : ℝ}
    (hα : 0 < α) (ht0 : 0 ≤ t) (htα : t ≤ α)
    (hy_eq : y = x + α • (Pi.single k 1 - Pi.single i 1)) :
    x + t • (Pi.single k 1 - Pi.single i 1) ∈ basePolyhedron f := by
  have h1 : 0 ≤ 1 - t / α := sub_nonneg.mpr ((div_le_one hα).mpr htα)
  have h2 : 0 ≤ t / α := div_nonneg ht0 hα.le
  have h12 : (1 - t / α) + t / α = 1 := sub_add_cancel 1 (t / α)
  have hcomb : (1 - t / α) • x + (t / α) • y = x + t • (Pi.single k 1 - Pi.single i 1) := by
    rw [hy_eq]
    ext e
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hα.ne']
    ring
  rw [← hcomb]
  exact (convex_basePolyhedron f) hx hy h1 h2 h12

private lemma sum_sub_add_single_sub_ne {E : Type*} [Fintype E] [DecidableEq E]
    (φ : E → ℝ → ℝ) (x : E → ℝ) {i k : E} (hik : i ≠ k) (t : ℝ) :
    ∑ e, φ e ((x + t • (Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ)) : E → ℝ) e) -
        ∑ e, φ e (x e) =
      (φ i (x i - t) - φ i (x i)) + (φ k (x k + t) - φ k (x k)) := by
  rw [← Finset.sum_sub_distrib]
  have hterm (e : E) (he : e ∉ ({i, k} : Finset E)) :
      φ e ((x + t • (Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ)) : E → ℝ) e) - φ e (x e) = 0 := by
    have hei : e ≠ i := fun h ↦ he (by simp [h])
    have hek : e ≠ k := fun h ↦ he (by simp [h])
    simp [hei, hek]
  rw [← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset E)) fun e _ he ↦ hterm e he,
    Finset.sum_pair hik]
  have hi_val : (x + t • (Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ)) : E → ℝ) i = x i - t := by
    simp [hik]; ring
  have hk_val : (x + t • (Pi.single k (1 : ℝ) - Pi.single i (1 : ℝ)) : E → ℝ) k = x k + t := by
    simp [Ne.symm hik]
  rw [hi_val, hk_val]

private lemma linear_bound_of_subgradient {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {x₀ c : ℝ}
    (hcl : derivWithin ψ (Set.Iio x₀) x₀ ≤ c) (hcu : c ≤ derivWithin ψ (Set.Ioi x₀) x₀)
    (y : ℝ) : c * (y - x₀) ≤ ψ y - ψ x₀ := by
  have hx₀ : x₀ ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy y x₀ with hyx | rfl | hxy
  · have hslope := hψ.slope_le_leftDeriv_of_mem_interior (Set.mem_univ y) hx₀ hyx
    have hpos : 0 < x₀ - y := sub_pos.mpr hyx
    have hle : (ψ x₀ - ψ y) / (x₀ - y) ≤ c := by
      simpa [slope_def_field] using hslope.trans hcl
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith
  · simp
  · have hslope := hψ.rightDeriv_le_slope_of_mem_interior hx₀ (Set.mem_univ y) hxy
    have hpos : 0 < y - x₀ := sub_pos.mpr hxy
    have hle : c ≤ (ψ y - ψ x₀) / (y - x₀) := by
      simpa [slope_def_field] using hcu.trans hslope
    exact (le_div_iff₀ hpos).mp hle

/-- **Fujishige Theorem 8.1 (Dependence-Set Form)**: for submodular `f : Finset E → ℝ`,
`x ∈ basePolyhedron f`, and convex functions `φ e : ℝ → ℝ`, `x` minimizes `∑ e, φ e (y e)`
over `basePolyhedron f` iff `derivWithin (φ i) (Set.Iio (x i)) (x i) ≤
derivWithin (φ k) (Set.Ioi (x k)) (x k)` whenever `i ∈ depSet f x k`. -/
theorem basePolyhedronSeparable_iff_depSet {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {x : E → ℝ} (hx : x ∈ basePolyhedron f)
    {φ : E → ℝ → ℝ} (hφ : ∀ e, ConvexOn ℝ Set.univ (φ e)) :
    (∀ y ∈ basePolyhedron f, ∑ e, φ e (x e) ≤ ∑ e, φ e (y e)) ↔
      ∀ i k, i ∈ depSet f x k →
        derivWithin (φ i) (Set.Iio (x i)) (x i) ≤ derivWithin (φ k) (Set.Ioi (x k)) (x k) := by
  refine ⟨fun hmin i k hik ↦ ?_, fun hexch y hy ↦ ?_⟩
  · by_cases hik_eq : i = k
    · subst hik_eq
      exact (hφ i).leftDeriv_le_rightDeriv_of_mem_interior (by simp)
    · obtain ⟨α, hα, hy₀⟩ :=
        (exists_pos_smul_single_sub_mem_basePolyhedron_iff hx i k).mpr hik
      let g : ℝ → ℝ := fun t ↦ φ i (x i - t) + φ k (x k + t)
      have hderiv_i : HasDerivWithinAt (fun t : ℝ ↦ φ i (x i - t))
          (-derivWithin (φ i) (Set.Iio (x i)) (x i)) (Set.Ioi 0) 0 := by
        have h1 : HasDerivWithinAt (φ i) (derivWithin (φ i) (Set.Iio (x i)) (x i))
            (Set.Iio (x i)) (x i - 0) := by
          simpa only [sub_zero] using (hφ i).hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
        have h2 : HasDerivWithinAt (fun t : ℝ ↦ x i - t) (-1) (Set.Ioi 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_sub (x i)).hasDerivWithinAt
        have hmaps : Set.MapsTo (fun t : ℝ ↦ x i - t) (Set.Ioi 0) (Set.Iio (x i)) :=
          fun t ht ↦ sub_lt_self (x i) ht
        simpa [Function.comp_def, mul_neg_one] using HasDerivWithinAt.comp 0 h1 h2 hmaps
      have hderiv_k : HasDerivWithinAt (fun t : ℝ ↦ φ k (x k + t))
          (derivWithin (φ k) (Set.Ioi (x k)) (x k)) (Set.Ioi 0) 0 := by
        have h1 : HasDerivWithinAt (φ k) (derivWithin (φ k) (Set.Ioi (x k)) (x k))
            (Set.Ioi (x k)) (x k + 0) := by
          simpa only [add_zero] using (hφ k).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
        have h2 : HasDerivWithinAt (fun t : ℝ ↦ x k + t) 1 (Set.Ioi 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).const_add (x k)).hasDerivWithinAt
        have hmaps : Set.MapsTo (fun t : ℝ ↦ x k + t) (Set.Ioi 0) (Set.Ioi (x k)) :=
          fun t ht ↦ lt_add_of_pos_right (x k) ht
        simpa [Function.comp_def, mul_one] using HasDerivWithinAt.comp 0 h1 h2 hmaps
      have hderiv_g : HasDerivWithinAt g
          (-derivWithin (φ i) (Set.Iio (x i)) (x i) +
            derivWithin (φ k) (Set.Ioi (x k)) (x k)) (Set.Ioi 0) 0 := hderiv_i.add hderiv_k
      have htend : Filter.Tendsto (slope g 0) (𝓝[>] 0)
          (𝓝 (-derivWithin (φ i) (Set.Iio (x i)) (x i) +
            derivWithin (φ k) (Set.Ioi (x k)) (x k))) :=
        (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hderiv_g
      have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ slope g 0 t := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [eventually_lt_nhds hα] with t htα ht0
        have hmem : x + t • (Pi.single k 1 - Pi.single i 1) ∈ basePolyhedron f :=
          convex_line_step_mem hx hy₀ hα ht0.le htα.le rfl
        have hmin_t := hmin _ hmem
        have hdiff : 0 ≤ (φ i (x i - t) - φ i (x i)) + (φ k (x k + t) - φ k (x k)) := by
          rw [← sum_sub_add_single_sub_ne φ x hik_eq t]
          exact sub_nonneg.mpr hmin_t
        have hg_diff : 0 ≤ g t - g 0 := by
          dsimp only [g]
          rw [sub_zero, add_zero]
          linarith [hdiff]
        rw [slope_def_field, sub_zero]
        exact div_nonneg hg_diff ht0.le
      have hlim : 0 ≤ -derivWithin (φ i) (Set.Iio (x i)) (x i) +
          derivWithin (φ k) (Set.Ioi (x k)) (x k) := ge_of_tendsto htend hnonneg
      linarith
  · let l : E → ℝ := fun e ↦ derivWithin (φ e) (Set.Iio (x e)) (x e)
    let u : E → ℝ := fun e ↦ derivWithin (φ e) (Set.Ioi (x e)) (x e)
    obtain ⟨c, hc_bounds, hc_min⟩ := exists_subgradient_basePolyhedron hf hx l u hexch
    have hpoint (e : E) : c e * (y e - x e) ≤ φ e (y e) - φ e (x e) :=
      linear_bound_of_subgradient (hφ e) (hc_bounds e).1 (hc_bounds e).2 (y e)
    have hsum_c : 0 ≤ ∑ e, c e * (y e - x e) := by
      have hid : ∑ e, c e * (y e - x e) = ∑ e, c e * y e - ∑ e, c e * x e := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hid]
      exact sub_nonneg.mpr (hc_min y hy)
    have hsum_φ : 0 ≤ ∑ e, (φ e (y e) - φ e (x e)) :=
      hsum_c.trans (Finset.sum_le_sum fun e _ ↦ hpoint e)
    rw [Finset.sum_sub_distrib, sub_nonneg] at hsum_φ
    exact hsum_φ

/-- **Fujishige Theorem 8.1 (Separable Convex Optimization over `B(f)`)**: for submodular
`f : Finset E → ℝ`, `x ∈ basePolyhedron f`, and convex functions `φ e : ℝ → ℝ`, `x` minimizes
`∑ e, φ e (y e)` over `basePolyhedron f` iff `derivWithin (φ i) (Set.Iio (x i)) (x i) ≤
derivWithin (φ k) (Set.Ioi (x k)) (x k)` whenever `x + α • (e_k - e_i) ∈ basePolyhedron f` for
some `α > 0`. -/
theorem basePolyhedronSeparable_iff {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {x : E → ℝ} (hx : x ∈ basePolyhedron f)
    {φ : E → ℝ → ℝ} (hφ : ∀ e, ConvexOn ℝ Set.univ (φ e)) :
    (∀ y ∈ basePolyhedron f, ∑ e, φ e (x e) ≤ ∑ e, φ e (y e)) ↔
      ∀ i k, (∃ α : ℝ, 0 < α ∧ x + α • (Pi.single k 1 - Pi.single i 1) ∈ basePolyhedron f) →
        derivWithin (φ i) (Set.Iio (x i)) (x i) ≤ derivWithin (φ k) (Set.Ioi (x k)) (x k) := by
  rw [basePolyhedronSeparable_iff_depSet hf hx hφ]
  exact forall₂_congr fun i k ↦
    ⟨fun h hex ↦ h ((exists_pos_smul_single_sub_mem_basePolyhedron_iff hx i k).mp hex),
      fun h hik ↦ h ((exists_pos_smul_single_sub_mem_basePolyhedron_iff hx i k).mpr hik)⟩

private lemma linear_bound_int_of_diff {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {n : ℤ} {c : ℝ}
    (hcl : ψ (n : ℝ) - ψ ((n : ℝ) - 1) ≤ c)
    (hcu : c ≤ ψ ((n : ℝ) + 1) - ψ (n : ℝ)) (m : ℤ) :
    c * ((m : ℝ) - (n : ℝ)) ≤ ψ (m : ℝ) - ψ (n : ℝ) := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · have hm_le : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hmn
    have hpos : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hmn)
    have hmono : slope ψ (n : ℝ) (m : ℝ) ≤ slope ψ (n : ℝ) ((n : ℝ) - 1) :=
      hψ.monotoneOn_slope_lt (Set.mem_univ (n : ℝ))
        ⟨Set.mem_univ _, Int.cast_lt.mpr hmn⟩ ⟨Set.mem_univ _, by linarith⟩ hm_le
    rw [slope_comm ψ (n : ℝ) (m : ℝ), slope_comm ψ (n : ℝ) ((n : ℝ) - 1)] at hmono
    have hsl_r : slope ψ ((n : ℝ) - 1) (n : ℝ) = ψ (n : ℝ) - ψ ((n : ℝ) - 1) := by
      rw [slope_def_field]; ring
    have hsl_l : slope ψ (m : ℝ) (n : ℝ) = (ψ (n : ℝ) - ψ (m : ℝ)) / ((n : ℝ) - (m : ℝ)) := by
      rw [slope_def_field]
    rw [hsl_r, hsl_l] at hmono
    have hmul := (div_le_iff₀ hpos).mp (hmono.trans hcl)
    linarith
  · simp
  · have hm_ge : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hnm
    have hpos : 0 < (m : ℝ) - (n : ℝ) := sub_pos.mpr (Int.cast_lt.mpr hnm)
    have hmono : slope ψ (n : ℝ) ((n : ℝ) + 1) ≤ slope ψ (n : ℝ) (m : ℝ) :=
      hψ.monotoneOn_slope_gt (Set.mem_univ (n : ℝ))
        ⟨Set.mem_univ _, by linarith⟩ ⟨Set.mem_univ _, Int.cast_lt.mpr hnm⟩ hm_ge
    have hsl_l : slope ψ (n : ℝ) ((n : ℝ) + 1) = ψ ((n : ℝ) + 1) - ψ (n : ℝ) := by
      rw [slope_def_field]; ring
    have hsl_r : slope ψ (n : ℝ) (m : ℝ) = (ψ (m : ℝ) - ψ (n : ℝ)) / ((m : ℝ) - (n : ℝ)) := by
      rw [slope_def_field]
    rw [hsl_l, hsl_r] at hmono
    exact (le_div_iff₀ hpos).mp (hcu.trans hmono)

private lemma convex_sub_sub_one_le_add_one_sub {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) (t : ℝ) :
    ψ t - ψ (t - 1) ≤ ψ (t + 1) - ψ t := by
  have h := hψ.2 (Set.mem_univ (t - 1)) (Set.mem_univ (t + 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (1 / 2 : ℝ) * (t - 1) + (1 / 2 : ℝ) * (t + 1) = t by ring] at h
  linarith

/-- **Discrete Fujishige Theorem 8.1 (`ℤ`-valued)**: for submodular `f : Finset E → ℤ`,
`x ∈ basePolyhedron f`, and convex `φ e : ℝ → ℝ`, `x` minimizes `∑ e, φ e (y e : ℝ)` over
`basePolyhedron f` iff `φ i (x i) - φ i (x i - 1) ≤ φ k (x k + 1) - φ k (x k)` whenever
`x + e_k - e_i ∈ basePolyhedron f`. -/
theorem basePolyhedronSeparable_int_iff {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f) {x : E → ℤ} (hx : x ∈ basePolyhedron f)
    {φ : E → ℝ → ℝ} (hφ : ∀ e, ConvexOn ℝ Set.univ (φ e)) :
    (∀ y ∈ basePolyhedron f, ∑ e, φ e (x e : ℝ) ≤ ∑ e, φ e (y e : ℝ)) ↔
      ∀ i k, x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f →
        φ i (x i : ℝ) - φ i ((x i : ℝ) - 1) ≤ φ k ((x k : ℝ) + 1) - φ k (x k : ℝ) := by
  refine ⟨fun hmin i k hy ↦ ?_, fun hexch y hy ↦ ?_⟩
  · by_cases hik : i = k
    · subst hik
      exact convex_sub_sub_one_le_add_one_sub (hφ i) (x i : ℝ)
    · have hle := hmin _ hy
      have hterm (e : E) (he : e ∉ ({i, k} : Finset E)) :
          φ e ((x + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) e : ℝ) -
            φ e (x e : ℝ) = 0 := by
        have hei : e ≠ i := fun h ↦ he (by simp [h])
        have hek : e ≠ k := fun h ↦ he (by simp [h])
        simp [hei, hek]
      have hdiff : 0 ≤ ∑ e,
          (φ e ((x + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) e : ℝ) -
            φ e (x e : ℝ)) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]; exact hle
      rw [← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset E)) fun e _ he ↦ hterm e he,
        Finset.sum_pair hik] at hdiff
      have hi_val :
          ((x + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) i : ℝ) = (x i : ℝ) - 1 := by
        simp [hik]
      have hk_val :
          ((x + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) k : ℝ) = (x k : ℝ) + 1 := by
        simp [Ne.symm hik]
      rw [hi_val, hk_val] at hdiff
      linarith
  · let fR : Finset E → ℝ := fun S ↦ (f S : ℝ)
    let xR : E → ℝ := fun e ↦ (x e : ℝ)
    have hfR : TauCeti.IsSubmodular fR := isSubmodular_int_iff_cast.mpr hf
    have hxR : xR ∈ basePolyhedron fR := mem_basePolyhedron_int_iff_cast.mpr hx
    let l : E → ℝ := fun e ↦ φ e (x e : ℝ) - φ e ((x e : ℝ) - 1)
    let u : E → ℝ := fun e ↦ φ e ((x e : ℝ) + 1) - φ e (x e : ℝ)
    have hexchR : ∀ i k, i ∈ depSet fR xR k → l i ≤ u k := by
      intro i k hik
      have hikZ : i ∈ depSet f x k := by
        rw [mem_depSet_iff] at hik ⊢
        intro S hS hkS
        exact hik S (isTightSet_int_iff_cast.mpr hS) hkS
      exact hexch i k ((add_single_sub_mem_basePolyhedron_iff_int hx i k).mpr hikZ)
    obtain ⟨c, hc_bounds, hc_min⟩ := exists_subgradient_basePolyhedron hfR hxR l u hexchR
    let yR : E → ℝ := fun e ↦ (y e : ℝ)
    have hyR : yR ∈ basePolyhedron fR := mem_basePolyhedron_int_iff_cast.mpr hy
    have hpoint (e : E) : c e * (yR e - xR e) ≤ φ e (yR e) - φ e (xR e) :=
      linear_bound_int_of_diff (hφ e) (hc_bounds e).1 (hc_bounds e).2 (y e)
    have hsum_c : 0 ≤ ∑ e, c e * (yR e - xR e) := by
      have hid : ∑ e, c e * (yR e - xR e) = ∑ e, c e * yR e - ∑ e, c e * xR e := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hid]
      exact sub_nonneg.mpr (hc_min yR hyR)
    have hsum_φ : 0 ≤ ∑ e, (φ e (yR e) - φ e (xR e)) :=
      hsum_c.trans (Finset.sum_le_sum fun e _ ↦ hpoint e)
    rw [Finset.sum_sub_distrib, sub_nonneg] at hsum_φ
    exact hsum_φ

/-- **Integral Real Fujishige Theorem 8.1**: for submodular `f ∈ intVectors (Finset E)`,
`x ∈ basePolyhedron f ∩ intVectors E`, and convex `φ e : ℝ → ℝ`, `x` minimizes
`∑ e, φ e (y e)` over `basePolyhedron f ∩ intVectors E` iff
`φ i (x i) - φ i (x i - 1) ≤ φ k (x k + 1) - φ k (x k)` whenever
`x + e_k - e_i ∈ basePolyhedron f`. -/
theorem basePolyhedronSeparable_inter_intVectors_iff {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) (hf_int : f ∈ intVectors (Finset E))
    {x : E → ℝ} (hx : x ∈ basePolyhedron f) (hx_int : x ∈ intVectors E)
    {φ : E → ℝ → ℝ} (hφ : ∀ e, ConvexOn ℝ Set.univ (φ e)) :
    (∀ y ∈ basePolyhedron f ∩ intVectors E, ∑ e, φ e (x e) ≤ ∑ e, φ e (y e)) ↔
      ∀ i k, x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f →
        φ i (x i) - φ i (x i - 1) ≤ φ k (x k + 1) - φ k (x k) := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨xZ, hxZ⟩ := exists_int_eq_of_mem_intVectors hx_int
  have hfZ_sub : TauCeti.IsSubmodular fZ :=
    isSubmodular_int_iff_cast.mp (by simpa only [hfZ] using hf)
  have hxZ_mem : xZ ∈ basePolyhedron fZ :=
    mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hxZ] using hx)
  have hL : (∀ y ∈ basePolyhedron f ∩ intVectors E, ∑ e, φ e (x e) ≤ ∑ e, φ e (y e)) ↔
      ∀ yZ ∈ basePolyhedron fZ, ∑ e, φ e (xZ e : ℝ) ≤ ∑ e, φ e (yZ e : ℝ) := by
    constructor
    · intro h yZ hyZ
      have hyR : (fun e ↦ (yZ e : ℝ)) ∈ basePolyhedron f ∩ intVectors E :=
        ⟨by rw [← hfZ]; exact mem_basePolyhedron_int_iff_cast.mpr hyZ, mem_intVectors_of_int yZ⟩
      simpa only [← congrFun hxZ] using h _ hyR
    · rintro h y ⟨hyB, hy_int⟩
      obtain ⟨yZ, hyZ⟩ := exists_int_eq_of_mem_intVectors hy_int
      have hyZ_mem : yZ ∈ basePolyhedron fZ :=
        mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hyZ] using hyB)
      simpa only [← congrFun hxZ, ← congrFun hyZ] using h yZ hyZ_mem
  have hR : (∀ i k, x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f →
        φ i (x i) - φ i (x i - 1) ≤ φ k (x k + 1) - φ k (x k)) ↔
      ∀ i k, xZ + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron fZ →
        φ i (xZ i : ℝ) - φ i ((xZ i : ℝ) - 1) ≤ φ k ((xZ k : ℝ) + 1) - φ k (xZ k : ℝ) := by
    refine forall₂_congr fun i k ↦ ?_
    have heq_mem : x + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f ↔
        i ∈ depSet f x k :=
      add_single_sub_mem_basePolyhedron_iff_of_mem_intVectors hf_int hx hx_int i k
    have hdep_iff : i ∈ depSet f x k ↔ i ∈ depSet fZ xZ k := by
      rw [← hfZ, ← hxZ]
      simp only [mem_depSet_iff, isTightSet_int_iff_cast]
    rw [heq_mem, hdep_iff, ← add_single_sub_mem_basePolyhedron_iff_int hxZ_mem i k,
      ← congrFun hxZ i, ← congrFun hxZ k]
  rw [hL, hR]
  exact basePolyhedronSeparable_int_iff hfZ_sub hxZ_mem hφ

end SeparableConvex

/-! ### 4. Least `(a, b)`-majorized elements in base polyhedra -/

section LeastABMajorized

private lemma convexOn_quad_weighted {a b : ℝ} (ha : 0 < a) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2 / (2 * a) + b * t) := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid : (u ^ 2 / (2 * a) + b * u) * p + (v ^ 2 / (2 * a) + b * v) * q -
      ((p * u + q * v) ^ 2 / (2 * a) + b * (p * u + q * v)) =
      p * q * (u - v) ^ 2 / (2 * a) := by
    rw [show p = 1 - q by linarith]
    field_simp [(by positivity : (2 * a) ≠ 0)]
    ring
  have hnn : 0 ≤ p * q * (u - v) ^ 2 / (2 * a) := by positivity
  linarith

private lemma convexOn_rescale {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {a b : ℝ} (ha : 0 < a) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ a * ψ (t / a + b)) := by
  refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
  simp only [smul_eq_mul]
  have harg : (p * u + q * v) / a + b = p * (u / a + b) + q * (v / a + b) := by
    linear_combination -b * hpq
  rw [harg]
  have hle := hψ.2 (Set.mem_univ (u / a + b)) (Set.mem_univ (v / a + b)) hp hq hpq
  simp only [smul_eq_mul] at hle
  nlinarith

private lemma derivWithin_Iio_rescale {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {a b x₀ : ℝ}
    (ha : 0 < a) :
    derivWithin (fun t : ℝ ↦ a * ψ (t / a + b)) (Set.Iio x₀) x₀ =
      derivWithin ψ (Set.Iio (x₀ / a + b)) (x₀ / a + b) := by
  let u₀ : ℝ := x₀ / a + b
  have h1 : HasDerivWithinAt ψ (derivWithin ψ (Set.Iio u₀) u₀) (Set.Iio u₀) u₀ :=
    hψ.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp)
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ t / a + b) a⁻¹ (Set.Iio x₀) x₀ := by
    have h := ((hasDerivAt_id x₀).div_const a).add_const b
    simpa [one_div] using h.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t / a + b) (Set.Iio x₀) (Set.Iio u₀) := fun t ht ↦ by
    change t / a + b < x₀ / a + b
    linarith [div_lt_div_of_pos_right (Set.mem_Iio.mp ht) ha]
  have hcomp := (HasDerivWithinAt.comp x₀ h1 h2 hmaps).const_mul a
  have hd_eq : a * (derivWithin ψ (Set.Iio u₀) u₀ * a⁻¹) = derivWithin ψ (Set.Iio u₀) u₀ := by
    field_simp [ha.ne']
  rw [hd_eq] at hcomp
  exact hcomp.derivWithin (uniqueDiffWithinAt_Iio x₀)

private lemma derivWithin_Ioi_rescale {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {a b x₀ : ℝ}
    (ha : 0 < a) :
    derivWithin (fun t : ℝ ↦ a * ψ (t / a + b)) (Set.Ioi x₀) x₀ =
      derivWithin ψ (Set.Ioi (x₀ / a + b)) (x₀ / a + b) := by
  let u₀ : ℝ := x₀ / a + b
  have h1 : HasDerivWithinAt ψ (derivWithin ψ (Set.Ioi u₀) u₀) (Set.Ioi u₀) u₀ :=
    hψ.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  have h2 : HasDerivWithinAt (fun t : ℝ ↦ t / a + b) a⁻¹ (Set.Ioi x₀) x₀ := by
    have h := ((hasDerivAt_id x₀).div_const a).add_const b
    simpa [one_div] using h.hasDerivWithinAt
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t / a + b) (Set.Ioi x₀) (Set.Ioi u₀) := fun t ht ↦ by
    change x₀ / a + b < t / a + b
    linarith [div_lt_div_of_pos_right (Set.mem_Ioi.mp ht) ha]
  have hcomp := (HasDerivWithinAt.comp x₀ h1 h2 hmaps).const_mul a
  have hd_eq : a * (derivWithin ψ (Set.Ioi u₀) u₀ * a⁻¹) = derivWithin ψ (Set.Ioi u₀) u₀ := by
    field_simp [ha.ne']
  rw [hd_eq] at hcomp
  exact hcomp.derivWithin (uniqueDiffWithinAt_Ioi x₀)

/-- **Continuous Least `(a, b)`-Majorized Element via Quadratic Minimization**: for submodular
`f : Finset E → ℝ`, positive weights `a e > 0`, and `b : E → ℝ`, any minimizer `xstar` of
`x ↦ ∑ e, ((x e) ^ 2 / (2 * a e) + b e * x e)` over `basePolyhedron f` is a least
`(a, b)`-majorized element of `basePolyhedron f`. -/
theorem isLeastABMajorized_basePolyhedron_of_isMinOn_quad {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f) {a b : E → ℝ} (ha : ∀ e, 0 < a e)
    {xstar : E → ℝ} (hxstar : xstar ∈ basePolyhedron f)
    (hmin : IsMinOn (fun x : E → ℝ ↦ ∑ e, ((x e) ^ 2 / (2 * a e) + b e * x e))
      (basePolyhedron f) xstar) :
    Analysis.IsLeastABMajorized a b (basePolyhedron f) xstar := by
  let q : E → ℝ → ℝ := fun e t ↦ t ^ 2 / (2 * a e) + b e * t
  have hq (e : E) : ConvexOn ℝ Set.univ (q e) := convexOn_quad_weighted (ha e)
  have hexch_u : ∀ i k, i ∈ depSet f xstar k → xstar i / a i + b i ≤ xstar k / a k + b k := by
    have hopt := (basePolyhedronSeparable_iff_depSet hf hxstar hq).mp fun y hy ↦ hmin hy
    intro i k hik
    have hle := hopt i k hik
    have hderiv (e : E) : HasDerivAt (q e) (xstar e / a e + b e) (xstar e) := by
      have hd := ((hasDerivAt_pow 2 (xstar e)).div_const (2 * a e)).add
        ((hasDerivAt_id (xstar e)).const_mul (b e))
      exact hd.congr_deriv (by field_simp [(ha e).ne']; ring)
    rw [(hderiv i).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio (xstar i)),
      (hderiv k).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (xstar k))] at hle
    exact hle
  rw [Analysis.isLeastABMajorized_iff]
  refine ⟨hxstar, fun y hy ↦ Analysis.abMajorizedBy_iff.mpr ⟨by rw [hxstar.2, hy.2], ?_⟩⟩
  intro ψ _ hψ
  let φ : E → ℝ → ℝ := fun e t ↦ a e * ψ (t / a e + b e)
  have hφ (e : E) : ConvexOn ℝ Set.univ (φ e) := convexOn_rescale hψ (ha e)
  refine (basePolyhedronSeparable_iff_depSet hf hxstar hφ).mpr (fun i k hik ↦ ?_) y hy
  rw [derivWithin_Iio_rescale hψ (ha i), derivWithin_Ioi_rescale hψ (ha k)]
  have hle_u := hexch_u i k hik
  have hmono : derivWithin ψ (Set.Iio (xstar i / a i + b i)) (xstar i / a i + b i) ≤
      derivWithin ψ (Set.Iio (xstar k / a k + b k)) (xstar k / a k + b k) :=
    hψ.monotoneOn_leftDeriv (by simp) (by simp) hle_u
  exact hmono.trans (hψ.leftDeriv_le_rightDeriv_of_mem_interior (by simp))

/-- **Existence of Least `(a, b)`-Majorized Base Elements**: for normalized submodular
`f : Finset E → ℝ`, positive weights `a e > 0`, and `b : E → ℝ`, `basePolyhedron f` admits a least
`(a, b)`-majorized element. -/
theorem exists_isLeastABMajorized_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {a : E → ℝ}
    (ha : ∀ e, 0 < a e) (b : E → ℝ) :
    ∃ xstar, Analysis.IsLeastABMajorized a b (basePolyhedron f) xstar := by
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  have hne : (basePolyhedron f).Nonempty := ⟨greedyVec f σ, greedyVec_mem_basePolyhedron h0 hf σ⟩
  let Q : (E → ℝ) → ℝ := fun x ↦ ∑ e, ((x e) ^ 2 / (2 * a e) + b e * x e)
  have hcont : Continuous Q := by fun_prop
  obtain ⟨xstar, hxstar, hmin⟩ :=
    (isCompact_basePolyhedron f).exists_isMinOn hne hcont.continuousOn
  exact ⟨xstar, isLeastABMajorized_basePolyhedron_of_isMinOn_quad hf ha hxstar hmin⟩

/-- **Existence and Uniqueness of Least `(a, b)`-Majorized Base Elements**: for normalized
submodular `f : Finset E → ℝ`, `a > 0`, and `b : E → ℝ`, `basePolyhedron f` admits a unique least
`(a, b)`-majorized element. -/
theorem existsUnique_isLeastABMajorized_basePolyhedron {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {a : E → ℝ}
    (ha : ∀ e, 0 < a e) (b : E → ℝ) :
    ∃! xstar, Analysis.IsLeastABMajorized a b (basePolyhedron f) xstar := by
  obtain ⟨xstar, hxstar⟩ := exists_isLeastABMajorized_basePolyhedron h0 hf ha b
  exact ⟨xstar, hxstar, fun y hy ↦ hy.unique_of_convex ha (convex_basePolyhedron f) hxstar⟩

/-- For any `f : Finset E → ℤ` on a finite ground set `E`, `basePolyhedron f` is finite. -/
theorem finite_basePolyhedron_int {E : Type*} [Fintype E] (f : Finset E → ℤ) :
    (basePolyhedron f).Finite := by
  classical
  have hsub : basePolyhedron f ⊆
      Set.univ.pi (fun e : E ↦ Set.Icc (f Finset.univ - f (Finset.univ \ {e})) (f {e})) := by
    intro z hz e _
    obtain ⟨hzEP, hzTot⟩ := mem_basePolyhedron_iff.mp hz
    have hpart : (∑ y ∈ Finset.univ \ {e}, z y) + z e = f Finset.univ := by
      rw [← hzTot, Finset.sdiff_singleton_eq_erase]
      exact Finset.sum_erase_add Finset.univ z (Finset.mem_univ e)
    have h1 := hzEP (Finset.univ \ {e})
    have h2 := apply_le_singleton_of_mem_extendedPolymatroid hzEP e
    exact ⟨by omega, h2⟩
  exact (Set.Finite.pi fun _ ↦ Set.finite_Icc _ _).subset hsub

private lemma convex_unit_slope_le_of_le_add_one {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {p q : ℝ} (hpq : p - 1 ≤ q) : φ p - φ (p - 1) ≤ φ (q + 1) - φ q := by
  rcases hpq.eq_or_lt with heq | hlt
  · have hp : p = q + 1 := by linarith
    rw [heq, hp]
  · have hp_lt : p < q + 1 := by linarith
    have h1 : slope φ (p - 1) p ≤ slope φ (p - 1) (q + 1) :=
      hφ.monotoneOn_slope_gt (Set.mem_univ (p - 1))
        ⟨Set.mem_univ _, by linarith⟩ ⟨Set.mem_univ _, by linarith⟩ hp_lt.le
    have h2 : slope φ (q + 1) (p - 1) ≤ slope φ (q + 1) q :=
      hφ.monotoneOn_slope_lt (Set.mem_univ (q + 1))
        ⟨Set.mem_univ _, by linarith⟩ ⟨Set.mem_univ _, by linarith⟩ hlt.le
    rw [slope_comm φ (q + 1) (p - 1), slope_comm φ (q + 1) q] at h2
    have hsl1 : slope φ (p - 1) p = φ p - φ (p - 1) := by rw [slope_def_field]; ring
    have hsl2 : slope φ q (q + 1) = φ (q + 1) - φ q := by rw [slope_def_field]; ring
    exact hsl1 ▸ hsl2 ▸ h1.trans h2

/-- **Discrete Least `(1, b)`-Majorized Element via Quadratic Minimization (`ℤ`)**: for
submodular `f : Finset E → ℤ` and `b : E → ℤ`, any minimizer `xstar` of
`x ↦ ∑ e, (x e + b e) ^ 2` over `basePolyhedron f` minimizes `∑ e, φ (y e + b e : ℝ)` for every
convex `φ : ℝ → ℝ`, and casts to a least `(1, b)`-majorized element of the cast image of
`basePolyhedron f`. -/
theorem isLeastABMajorized_basePolyhedron_int_of_isMinOn_quad {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℤ} (hf : TauCeti.IsSubmodular f) (b : E → ℤ)
    {xstar : E → ℤ} (hxstar : xstar ∈ basePolyhedron f)
    (hmin : IsMinOn (fun x : E → ℤ ↦ ∑ e, (x e + b e) ^ 2) (basePolyhedron f) xstar) :
    (∀ y ∈ basePolyhedron f, ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
        ∑ e, φ (xstar e + b e : ℝ) ≤ ∑ e, φ (y e + b e : ℝ)) ∧
      Analysis.IsLeastABMajorized (fun _ ↦ 1) (fun e ↦ (b e : ℝ))
        ((fun (z : E → ℤ) (e : E) ↦ (z e : ℝ)) '' basePolyhedron f)
        (fun e ↦ (xstar e : ℝ)) := by
  have hexch : ∀ i k, xstar + Pi.single k 1 - Pi.single i 1 ∈ basePolyhedron f →
      xstar i + b i ≤ xstar k + b k + 1 := by
    intro i k hy
    by_cases hik : i = k
    · subst hik; omega
    · have hle := hmin hy
      have hterm (e : E) (he : e ∉ ({i, k} : Finset E)) :
          ((xstar + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) e + b e) ^ 2 -
            (xstar e + b e) ^ 2 = 0 := by
        have hei : e ≠ i := fun h ↦ he (by simp [h])
        have hek : e ≠ k := fun h ↦ he (by simp [h])
        simp [hei, hek]
      have hdiff : 0 ≤ ∑ e,
          (((xstar + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) e + b e) ^ 2 -
            (xstar e + b e) ^ 2) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]; exact hle
      rw [← Finset.sum_subset (Finset.subset_univ ({i, k} : Finset E)) fun e _ he ↦ hterm e he,
        Finset.sum_pair hik] at hdiff
      have hi_val :
          (xstar + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) i = xstar i - 1 := by
        simp [hik]
      have hk_val :
          (xstar + Pi.single k (1 : ℤ) - Pi.single i (1 : ℤ) : E → ℤ) k = xstar k + 1 := by
        simp [Ne.symm hik]
      rw [hi_val, hk_val] at hdiff
      linarith
  have hconv_min : ∀ y ∈ basePolyhedron f, ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
      ∑ e, φ (xstar e + b e : ℝ) ≤ ∑ e, φ (y e + b e : ℝ) := by
    intro y hy φ hφ
    let φs : E → ℝ → ℝ := fun e t ↦ φ (t + (b e : ℝ))
    have hφs (e : E) : ConvexOn ℝ Set.univ (φs e) := by
      refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
      simp only [φs, smul_eq_mul]
      rw [show (p * u + q * v) + (b e : ℝ) = p * (u + b e) + q * (v + b e) by
        linear_combination -(b e : ℝ) * hpq]
      exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hpq
    have hsep := (basePolyhedronSeparable_int_iff hf hxstar hφs).mpr fun i k hy_ex ↦ by
      have hle_z := hexch i k hy_ex
      have hpq : ((xstar i + b i : ℤ) : ℝ) - 1 ≤ ((xstar k + b k : ℤ) : ℝ) := by
        have h : ((xstar i + b i : ℤ) : ℝ) ≤ ((xstar k + b k : ℤ) : ℝ) + 1 := by
          exact_mod_cast hle_z
        linarith
      have hunit := convex_unit_slope_le_of_le_add_one hφ hpq
      dsimp only [φs]
      push_cast at hunit
      convert hunit using 2 <;> ring
    simpa only [φs, Int.cast_add] using hsep y hy
  refine ⟨hconv_min, Analysis.isLeastABMajorized_iff.mpr ⟨⟨xstar, hxstar, rfl⟩, ?_⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  refine Analysis.abMajorizedBy_iff.mpr ⟨?_, fun φ _ hφ ↦ ?_⟩
  · simpa only [← Int.cast_sum] using congrArg (Int.cast : ℤ → ℝ) (hxstar.2.trans hy.2.symm)
  · simpa only [one_mul, div_one, Int.cast_add] using hconv_min y hy φ hφ

/-- **Existence of Discrete Least `(1, b)`-Majorized Elements (`ℤ`)**: for normalized submodular
`f : Finset E → ℤ` and `b : E → ℤ`, `basePolyhedron f` contains an element minimizing
`∑ e, φ (y e + b e : ℝ)` for every convex `φ : ℝ → ℝ` and yielding a least `(1, b)`-majorized
element in the real embedding of `basePolyhedron f`. -/
theorem exists_isLeastABMajorized_basePolyhedron_int {E : Type*} [Fintype E] [DecidableEq E]
    {f : Finset E → ℤ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) (b : E → ℤ) :
    ∃ xstar ∈ basePolyhedron f,
      (∀ y ∈ basePolyhedron f, ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
          ∑ e, φ (xstar e + b e : ℝ) ≤ ∑ e, φ (y e + b e : ℝ)) ∧
        Analysis.IsLeastABMajorized (fun _ ↦ 1) (fun e ↦ (b e : ℝ))
          ((fun (z : E → ℤ) (e : E) ↦ (z e : ℝ)) '' basePolyhedron f)
          (fun e ↦ (xstar e : ℝ)) := by
  let σ : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  have hne : (basePolyhedron f).Nonempty := ⟨greedyVec f σ, greedyVec_mem_basePolyhedron h0 hf σ⟩
  obtain ⟨xstar, hxstar, hmin⟩ := Set.exists_min_image (basePolyhedron f)
    (fun x : E → ℤ ↦ ∑ e, (x e + b e) ^ 2) (finite_basePolyhedron_int f) hne
  exact ⟨xstar, hxstar,
    isLeastABMajorized_basePolyhedron_int_of_isMinOn_quad hf b hxstar fun y hy ↦ hmin y hy⟩

/-- **Integral Real Least `(1, b)`-Majorized Element via Quadratic Minimization**: for submodular
`f ∈ intVectors (Finset E)` and `b ∈ intVectors E`, any minimizer `xstar` of
`x ↦ ∑ e, ((x e) ^ 2 / 2 + b e * x e)` over `basePolyhedron f ∩ intVectors E` is a least
`(1, b)`-majorized element of `basePolyhedron f ∩ intVectors E`. -/
theorem isLeastABMajorized_basePolyhedron_inter_intVectors_of_isMinOn_quad {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    (hf_int : f ∈ intVectors (Finset E)) {b : E → ℝ} (hb_int : b ∈ intVectors E)
    {xstar : E → ℝ} (hxstar : xstar ∈ basePolyhedron f) (hxstar_int : xstar ∈ intVectors E)
    (hmin : IsMinOn (fun x : E → ℝ ↦ ∑ e, ((x e) ^ 2 / 2 + b e * x e))
      (basePolyhedron f ∩ intVectors E) xstar) :
    Analysis.IsLeastABMajorized (fun _ ↦ 1) b (basePolyhedron f ∩ intVectors E) xstar := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨bZ, hbZ⟩ := exists_int_eq_of_mem_intVectors hb_int
  obtain ⟨xZ, hxZ⟩ := exists_int_eq_of_mem_intVectors hxstar_int
  have hfZ_sub : TauCeti.IsSubmodular fZ :=
    isSubmodular_int_iff_cast.mp (by simpa only [hfZ] using hf)
  have hxZ_mem : xZ ∈ basePolyhedron fZ :=
    mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hxZ] using hxstar)
  have himg : ((fun (z : E → ℤ) (e : E) ↦ (z e : ℝ)) '' basePolyhedron fZ) =
      basePolyhedron f ∩ intVectors E := by
    ext y
    refine ⟨?_, fun ⟨hyB, hy_int⟩ ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [← hfZ]; exact mem_basePolyhedron_int_iff_cast.mpr hz, mem_intVectors_of_int z⟩
    · obtain ⟨yZ, hyZ⟩ := exists_int_eq_of_mem_intVectors hy_int
      exact ⟨yZ, mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hyZ] using hyB), hyZ⟩
  have hminZ : IsMinOn (fun z : E → ℤ ↦ ∑ e, (z e + bZ e) ^ 2) (basePolyhedron fZ) xZ := by
    intro z hz
    have hzR : (fun e ↦ (z e : ℝ)) ∈ basePolyhedron f ∩ intVectors E :=
      himg ▸ ⟨z, hz, rfl⟩
    have hle : ∑ e, ((xZ e : ℝ) ^ 2 / 2 + (bZ e : ℝ) * (xZ e : ℝ)) ≤
        ∑ e, ((z e : ℝ) ^ 2 / 2 + (bZ e : ℝ) * (z e : ℝ)) := by
      have hle' : ∑ e, (xstar e ^ 2 / 2 + b e * xstar e) ≤
          ∑ e, ((z e : ℝ) ^ 2 / 2 + b e * (z e : ℝ)) := hmin hzR
      simpa only [← hxZ, ← hbZ] using hle'
    have hid (w : E → ℤ) : ∑ e, ((w e : ℝ) + (bZ e : ℝ)) ^ 2 =
        2 * (∑ e, ((w e : ℝ) ^ 2 / 2 + (bZ e : ℝ) * (w e : ℝ))) + ∑ e, (bZ e : ℝ) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    have hsq : ∑ e, ((xZ e : ℝ) + (bZ e : ℝ)) ^ 2 ≤ ∑ e, ((z e : ℝ) + (bZ e : ℝ)) ^ 2 := by
      rw [hid xZ, hid z]
      linarith
    have hcast : ((∑ e, (xZ e + bZ e) ^ 2 : ℤ) : ℝ) ≤ ((∑ e, (z e + bZ e) ^ 2 : ℤ) : ℝ) := by
      simpa [Int.cast_sum] using hsq
    exact Int.cast_le.mp hcast
  have hres := (isLeastABMajorized_basePolyhedron_int_of_isMinOn_quad hfZ_sub bZ hxZ_mem hminZ).2
  rwa [himg, hbZ, hxZ] at hres

/-- **Existence of Integral Real Least `(1, b)`-Majorized Elements**: for normalized submodular
`f ∈ intVectors (Finset E)` and `b ∈ intVectors E`, `basePolyhedron f ∩ intVectors E` contains a
least `(1, b)`-majorized element. -/
theorem exists_isLeastABMajorized_basePolyhedron_inter_intVectors {E : Type*} [Fintype E]
    [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f)
    (hf_int : f ∈ intVectors (Finset E)) {b : E → ℝ} (hb_int : b ∈ intVectors E) :
    ∃ xstar ∈ basePolyhedron f ∩ intVectors E,
      Analysis.IsLeastABMajorized (fun _ ↦ 1) b (basePolyhedron f ∩ intVectors E) xstar := by
  obtain ⟨fZ, hfZ⟩ := exists_int_eq_of_mem_intVectors hf_int
  obtain ⟨bZ, hbZ⟩ := exists_int_eq_of_mem_intVectors hb_int
  have h0Z : fZ ∅ = 0 := Int.cast_injective (by rw [congrFun hfZ ∅, h0, Int.cast_zero])
  have hfZ_sub : TauCeti.IsSubmodular fZ :=
    isSubmodular_int_iff_cast.mp (by simpa only [hfZ] using hf)
  obtain ⟨xZ, hxZ_mem, -, hxZ_least⟩ := exists_isLeastABMajorized_basePolyhedron_int h0Z hfZ_sub bZ
  have himg : ((fun (z : E → ℤ) (e : E) ↦ (z e : ℝ)) '' basePolyhedron fZ) =
      basePolyhedron f ∩ intVectors E := by
    ext y
    refine ⟨?_, fun ⟨hyB, hy_int⟩ ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨by rw [← hfZ]; exact mem_basePolyhedron_int_iff_cast.mpr hz, mem_intVectors_of_int z⟩
    · obtain ⟨yZ, hyZ⟩ := exists_int_eq_of_mem_intVectors hy_int
      exact ⟨yZ, mem_basePolyhedron_int_iff_cast.mp (by simpa only [hfZ, hyZ] using hyB), hyZ⟩
  rw [himg, hbZ] at hxZ_least
  exact ⟨fun e ↦ (xZ e : ℝ), himg ▸ ⟨xZ, hxZ_mem, rfl⟩, hxZ_least⟩

end LeastABMajorized

/-! ### 5. Concrete `Fin 2` non-vacuity and separation witnesses -/

section Witnesses

/-- Dependence-set witnesses on `Fin 2` for `uniformCapOneFinTwo` at `![1, 0]` and for
`uniformCapOneFinTwoReal` at `![1 / 2, 1 / 2]`. -/
theorem depSet_uniformCapOneFinTwo_witnesses :
    depSet uniformCapOneFinTwo unitFirstVecFinTwo 0 = {0} ∧
      depSet uniformCapOneFinTwo unitFirstVecFinTwo 1 = Finset.univ ∧
      (![0, 1] : Fin 2 → ℤ) ∈ basePolyhedron uniformCapOneFinTwo ∧
      (![2, -1] : Fin 2 → ℤ) ∉ basePolyhedron uniformCapOneFinTwo ∧
      depSet uniformCapOneFinTwoReal (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = Finset.univ ∧
      depSet uniformCapOneFinTwoReal (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = Finset.univ := by
  have h10_mem : unitFirstVecFinTwo ∈ basePolyhedron uniformCapOneFinTwo :=
    unitFirstVecFinTwo_mem_basePolyhedron
  have hhalf_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal :=
    extremePoints_uniformCapOneFinTwoReal_witnesses.2.2.1
  have h0_eq : depSet uniformCapOneFinTwo unitFirstVecFinTwo 0 = {0} := by
    ext i
    rw [mem_depSet_iff, Finset.mem_singleton]
    constructor
    · intro h
      exact Finset.mem_singleton.mp
        (h {0} isTightSet_singleton_zero_uniformCapOneFinTwo (Finset.mem_singleton_self 0))
    · intro hi S _ hkS
      simpa [hi] using hkS
  have h1_eq : depSet uniformCapOneFinTwo unitFirstVecFinTwo 1 = Finset.univ := by
    ext i
    simp only [mem_depSet_iff, Finset.mem_univ, iff_true]
    intro S hS hkS
    by_contra hiS
    have h01 : i = 0 := by fin_cases i <;> simp_all
    subst h01
    have hS1 : S = {1} := by
      ext j; fin_cases j <;> simp_all
    exact not_isTightSet_singleton_one_uniformCapOneFinTwo (hS1 ▸ hS)
  have hhalf0 : depSet uniformCapOneFinTwoReal (![1 / 2, 1 / 2] : Fin 2 → ℝ) 0 = Finset.univ := by
    ext i
    simp only [mem_depSet_iff, Finset.mem_univ, iff_true]
    intro S hS hkS
    by_contra hiS
    have h1 : i = 1 := by fin_cases i <;> simp_all
    subst h1
    have hS0 : S = {0} := by ext j; fin_cases j <;> simp_all
    rw [hS0, isTightSet_iff, Finset.sum_singleton, uniformCapOneFinTwoReal_apply,
      uniformCapOneFinTwo_apply] at hS
    norm_num at hS
  have hhalf1 : depSet uniformCapOneFinTwoReal (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 = Finset.univ := by
    ext i
    simp only [mem_depSet_iff, Finset.mem_univ, iff_true]
    intro S hS hkS
    by_contra hiS
    have h0 : i = 0 := by fin_cases i <;> simp_all
    subst h0
    have hS1 : S = {1} := by ext j; fin_cases j <;> simp_all
    rw [hS1, isTightSet_iff, Finset.sum_singleton, uniformCapOneFinTwoReal_apply,
      uniformCapOneFinTwo_apply] at hS
    norm_num at hS
  have h01 : (![0, 1] : Fin 2 → ℤ) ∈ basePolyhedron uniformCapOneFinTwo := by
    have heq : (![0, 1] : Fin 2 → ℤ) = unitFirstVecFinTwo + Pi.single 1 1 - Pi.single 0 1 := by
      ext j; fin_cases j <;> decide
    rw [heq, add_single_sub_mem_basePolyhedron_iff_int h10_mem 0 1, h1_eq]
    exact Finset.mem_univ 0
  have h2n1 : (![2, -1] : Fin 2 → ℤ) ∉ basePolyhedron uniformCapOneFinTwo := by
    have heq : (![2, -1] : Fin 2 → ℤ) = unitFirstVecFinTwo + Pi.single 0 1 - Pi.single 1 1 := by
      ext j; fin_cases j <;> decide
    rw [heq, add_single_sub_mem_basePolyhedron_iff_int h10_mem 1 0, h0_eq]
    decide
  exact ⟨h0_eq, h1_eq, h01, h2n1, hhalf0, hhalf1⟩

/-- Continuous weighted least `(a, b)`-majorized separation witnesses on `Fin 2` for
`uniformCapOneFinTwoReal`: with `a = ![1, 2]` and `b = ![0, 0]`, `![1 / 3, 2 / 3]` is the unique
least `(a, b)`-majorized base vector, strictly dominating `![1 / 2, 1 / 2]`, while `![1 / 2, 1 / 2]`
is the unique least `(![1, 1], ![0, 0])`-majorized base vector. -/
theorem isLeastABMajorized_uniformCapOneFinTwoReal_witnesses :
    Analysis.IsLeastABMajorized (![1, 2] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ)
        (basePolyhedron uniformCapOneFinTwoReal) ![1 / 3, 2 / 3] ∧
      ¬ Analysis.ABMajorizedBy (![1, 2] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ)
        ![1 / 2, 1 / 2] ![1 / 3, 2 / 3] ∧
      Analysis.IsLeastABMajorized (![1, 1] : Fin 2 → ℝ) (![0, 0] : Fin 2 → ℝ)
        (basePolyhedron uniformCapOneFinTwoReal) ![1 / 2, 1 / 2] := by
  have hsub := isSubmodular_uniformCapOneFinTwoReal.2.1
  have h13_mem : (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, by norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]⟩
    fin_cases S <;> norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]
  have hhalf_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal :=
    extremePoints_uniformCapOneFinTwoReal_witnesses.2.2.1
  have hmin12 : IsMinOn (fun x : Fin 2 → ℝ ↦
      ∑ e, ((x e) ^ 2 / (2 * (![1, 2] : Fin 2 → ℝ) e) + (![0, 0] : Fin 2 → ℝ) e * x e))
      (basePolyhedron uniformCapOneFinTwoReal) ![1 / 3, 2 / 3] := by
    intro y hy
    have hy01 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two, uniformCapOneFinTwo_apply] using hy.2
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    have hsq : 0 ≤ (y 0 - 1 / 3) ^ 2 := sq_nonneg _
    have hy1 : y 1 = 1 - y 0 := by linarith
    rw [hy1]
    linarith
  have hmin11 : IsMinOn (fun x : Fin 2 → ℝ ↦
      ∑ e, ((x e) ^ 2 / (2 * (![1, 1] : Fin 2 → ℝ) e) + (![0, 0] : Fin 2 → ℝ) e * x e))
      (basePolyhedron uniformCapOneFinTwoReal) ![1 / 2, 1 / 2] := by
    intro y hy
    have hy01 : y 0 + y 1 = 1 := by simpa [Fin.sum_univ_two, uniformCapOneFinTwo_apply] using hy.2
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero]
    have hsq : 0 ≤ (y 0 - 1 / 2) ^ 2 := sq_nonneg _
    have hy1 : y 1 = 1 - y 0 := by linarith
    rw [hy1]
    linarith
  have hleast12 := isLeastABMajorized_basePolyhedron_of_isMinOn_quad hsub
    (fun i ↦ by fin_cases i <;> norm_num) h13_mem hmin12
  have hleast11 := isLeastABMajorized_basePolyhedron_of_isMinOn_quad hsub
    (fun i ↦ by fin_cases i <;> norm_num) hhalf_mem hmin11
  refine ⟨hleast12, fun hbad ↦ ?_, hleast11⟩
  have hsq := (Analysis.abMajorizedBy_iff.mp hbad).2 (fun z : ℝ ↦ z ^ 2)
    (continuous_pow 2) (by
      refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : (p + q) * (p * u ^ 2 + q * v ^ 2) - (p * u + q * v) ^ 2 = p * q * (u - v) ^ 2 := by
        ring
      rw [hpq, one_mul] at hid
      linarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u - v))])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  norm_num at hsq

/-- Discrete least `(1, b)`-majorized separation witnesses on `Fin 2` for `uniformCapOneFinTwo`
and `uniformCapOneFinTwoReal`: with `b = 0`, both `![1, 0]` and `![0, 1]` are discrete least
elements (showing non-uniqueness in the integer regime), whereas with `b = ![0, 1]`, `![1, 0]` is
least while `![0, 1]` fails `(1, b)`-majorization. -/
theorem isLeastABMajorized_uniformCapOneFinTwo_int_witnesses :
    Analysis.IsLeastABMajorized (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
        (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![1, 0] ∧
      Analysis.IsLeastABMajorized (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
        (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![0, 1] ∧
      Analysis.IsLeastABMajorized (fun _ ↦ (1 : ℝ)) (![0, 1] : Fin 2 → ℝ)
        (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![1, 0] ∧
      ¬ Analysis.ABMajorizedBy (fun _ ↦ (1 : ℝ)) (![0, 1] : Fin 2 → ℝ) ![0, 1] ![1, 0] := by
  obtain ⟨_, hsub, hint⟩ := isSubmodular_uniformCapOneFinTwoReal
  have h10_mem : (![1, 0] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, by norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]⟩
    fin_cases S <;> norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]
  have h01_mem : (![0, 1] : Fin 2 → ℝ) ∈ basePolyhedron uniformCapOneFinTwoReal := by
    rw [mem_basePolyhedron_iff, mem_extendedPolymatroid_iff]
    refine ⟨fun S ↦ ?_, by norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]⟩
    fin_cases S <;> norm_num [Fin.sum_univ_two, uniformCapOneFinTwo_apply]
  have h10_int : (![1, 0] : Fin 2 → ℝ) ∈ intVectors (Fin 2) := fun i ↦ by
    fin_cases i
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  have h01_int : (![0, 1] : Fin 2 → ℝ) ∈ intVectors (Fin 2) := fun i ↦ by
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have h0_int : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈ intVectors (Fin 2) := fun _ ↦ ⟨0, by simp⟩
  have hb_int : (![0, 1] : Fin 2 → ℝ) ∈ intVectors (Fin 2) := h01_int
  have hbox (y : Fin 2 → ℝ) (hyB : y ∈ basePolyhedron uniformCapOneFinTwoReal)
      (hy_int : y ∈ intVectors (Fin 2)) : y = ![1, 0] ∨ y = ![0, 1] := by
    obtain ⟨yZ, hyZ⟩ := exists_int_eq_of_mem_intVectors hy_int
    have h0le : yZ 0 ≤ 1 := Int.cast_le.mp (by
      have := hyB.1 {0}
      rw [← hyZ] at this
      simpa [uniformCapOneFinTwo_apply] using this)
    have h1le : yZ 1 ≤ 1 := Int.cast_le.mp (by
      have := hyB.1 {1}
      rw [← hyZ] at this
      simpa [uniformCapOneFinTwo_apply] using this)
    have hsum : yZ 0 + yZ 1 = 1 := Int.cast_injective (by
      have := hyB.2
      rw [← hyZ] at this
      simpa [Fin.sum_univ_two, uniformCapOneFinTwo_apply] using this)
    have hcases : (yZ 0 = 1 ∧ yZ 1 = 0) ∨ (yZ 0 = 0 ∧ yZ 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; rw [← congrFun hyZ i]; fin_cases i <;> simp [h0, h1]
    · right; ext i; rw [← congrFun hyZ i]; fin_cases i <;> simp [h0, h1]
  have hmin10_0 : IsMinOn (fun x : Fin 2 → ℝ ↦ ∑ e, ((x e) ^ 2 / 2 + (0 : ℝ) * x e))
      (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![1, 0] := by
    rintro y ⟨hyB, hy_int⟩
    rcases hbox y hyB hy_int with rfl | rfl <;>
      simp [Fin.sum_univ_two]
  have hmin01_0 : IsMinOn (fun x : Fin 2 → ℝ ↦ ∑ e, ((x e) ^ 2 / 2 + (0 : ℝ) * x e))
      (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![0, 1] := by
    rintro y ⟨hyB, hy_int⟩
    rcases hbox y hyB hy_int with rfl | rfl <;>
      simp [Fin.sum_univ_two]
  have hmin10_b : IsMinOn (fun x : Fin 2 → ℝ ↦ ∑ e, ((x e) ^ 2 / 2 + ![0, 1] e * x e))
      (basePolyhedron uniformCapOneFinTwoReal ∩ intVectors (Fin 2)) ![1, 0] := by
    rintro y ⟨hyB, hy_int⟩
    rcases hbox y hyB hy_int with rfl | rfl <;>
      simp [Fin.sum_univ_two]
  refine ⟨isLeastABMajorized_basePolyhedron_inter_intVectors_of_isMinOn_quad hsub hint h0_int
      h10_mem h10_int hmin10_0,
    isLeastABMajorized_basePolyhedron_inter_intVectors_of_isMinOn_quad hsub hint h0_int
      h01_mem h01_int hmin01_0,
    isLeastABMajorized_basePolyhedron_inter_intVectors_of_isMinOn_quad hsub hint hb_int
      h10_mem h10_int hmin10_b,
    fun hbad ↦ ?_⟩
  have hsq := (Analysis.abMajorizedBy_iff.mp hbad).2 (fun z : ℝ ↦ z ^ 2)
    (continuous_pow 2) (by
      refine ⟨convex_univ, fun u _ v _ p q hp hq hpq ↦ ?_⟩
      simp only [smul_eq_mul]
      have hid : (p + q) * (p * u ^ 2 + q * v ^ 2) - (p * u + q * v) ^ 2 = p * q * (u - v) ^ 2 := by
        ring
      rw [hpq, one_mul] at hid
      linarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (u - v))])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
  norm_num at hsq

end Witnesses

end Optimization
