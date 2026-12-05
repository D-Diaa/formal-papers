module

public import PaperLib.Order.Lattice.InvolutionLattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Belief, Plausibility, Mass, and Modular Valuations on Lattices

This module develops the foundational definitions, order-dual and involution-lattice dualities,
distributive inclusion–exclusion formulas, and alternating-sum inequalities for belief functions,
plausibility functions, mass functions, and modular valuations on lattices:

1. **Alternating inclusion–exclusion sums (`Order.altInfSum`, `Order.altSupSum`)**:
   base cases ($n = 0, 1, 2$), permutation invariance, snoc recursion formulas, and dual
   complementation identities on $L^{\mathrm{op}}$.
2. **$k$-monotonicity and $k$-alternation (`Order.IsKMonotone`, `Order.IsKAlternating`)**:
   the $k$-th order inequalities, $k = 0, 1, 2$ characterizations (linking $2$-alternation to
   `TauCeti.IsSubmodular`), order-isomorphism transport, and `OrderDual` complementation bridges.
3. **Belief, plausibility, mass, and modular valuation predicates**:
   `Order.IsGeneralBelief`, `Order.IsBelief`, `Order.IsGeneralPlausibility`,
   `Order.IsPlausibility`, `Order.IsGeneralMass`, `Order.IsMass`, `Order.IsNormalizedMass`, and
   `Order.IsModularValuation`, each equipped with `_def`, `_iff`, projection, and
   equivalence-transfer APIs.
4. **Duality and distributive alternating-sum bounds**:
   involution-lattice and De Morgan duality between (general) belief and (general) plausibility
   functions via $x \mapsto 1 - f(x')$, exact inclusion–exclusion for modular valuations on
   distributive lattices (`Order.IsModularValuation.inclExcl_eq`), and nonnegativity, unit-interval
   boundedness, and meet/join monotonicity of `Order.altInfSum` and `Order.altSupSum`.
5. **Non-vacuity and separating witnesses**:
   concrete witnesses on `Bool`, `Fin 3`, `DeMorganDiamond`, and `Finset (Fin 3)` separating
   belief functions from modular valuations, monotonicity from $2$-monotonicity, $k$-monotonicity
   from order preservation, and $2$-monotonicity from $3$-monotonicity.

## Main declarations

- `Order.altInfSum`, `Order.altSupSum`, `Order.altInfSum_snoc`, `Order.altSupSum_snoc`:
  alternating meet/join sums and snoc recursion identities.
- `Order.IsKMonotone`, `Order.IsKAlternating`, `Order.isKMonotone_iff`, `Order.IsKMonotone.one`,
  `Order.isKMonotone_two_iff`, `Order.isKAlternating_iff`, `Order.IsKAlternating.one`,
  `Order.isKAlternating_two_iff`, `Order.isKAlternating_two_iff_isSubmodular`:
  $k$-monotonicity and $k$-alternation predicates and low-arity characterizations.
- `Order.IsGeneralBelief`, `Order.IsBelief`, `Order.IsGeneralPlausibility`,
  `Order.IsPlausibility`, `Order.IsGeneralMass`, `Order.IsMass`, `Order.IsNormalizedMass`,
  `Order.IsModularValuation`: normalized and unnormalized uncertainty measures on lattices and
  finite carrier types.
- `Order.IsGeneralBelief.dual_plausibility`, `Order.IsGeneralPlausibility.dual_belief`,
  `Order.IsBelief.dual_plausibility`, `Order.IsPlausibility.dual_belief`:
  involution-lattice and De Morgan dualities between belief and plausibility.
- `Order.IsModularValuation.inclExcl_eq`, `Order.IsModularValuation.isGeneralBelief`,
  `Order.IsModularValuation.isGeneralPlausibility`, `Order.altInfSum_bounds_and_inf_le`,
  `Order.altSupSum_bounds_and_le_sup`: distributive inclusion–exclusion and truncated alternating
  sums in $[0, 1]$.
-/

@[expose] public section

namespace Order

section AlternatingSums

open Finset

/-- Alternating sum over nonempty subsets of `Fin n`:
`∑ J ≠ ∅, (-1)^(|J| + 1) * f (⋀_{j ∈ J} a_j)`. -/
def altInfSum {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) : ℝ :=
  ∑ J : {J : Finset (Fin n) // J.Nonempty}, (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a)

lemma altInfSum_def {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) :
    altInfSum f a = ∑ J : {J : Finset (Fin n) // J.Nonempty},
      (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a) := rfl

/-- Alternating sum over nonempty subsets of `Fin n`:
`∑ J ≠ ∅, (-1)^(|J| + 1) * f (⋁_{j ∈ J} a_j)`. -/
def altSupSum {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) : ℝ :=
  ∑ J : {J : Finset (Fin n) // J.Nonempty}, (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.sup' J.2 a)

lemma altSupSum_def {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) :
    altSupSum f a = ∑ J : {J : Finset (Fin n) // J.Nonempty},
      (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.sup' J.2 a) := rfl

@[simp, grind =]
lemma altInfSum_zero {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 0 → L) :
    altInfSum f a = 0 := by
  let _ : IsEmpty {J : Finset (Fin 0) // J.Nonempty} := ⟨fun ⟨_, i, _⟩ ↦ Fin.elim0 i⟩
  rw [altInfSum_def, Fintype.sum_empty]

@[simp, grind =]
lemma altSupSum_zero {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 0 → L) :
    altSupSum f a = 0 := by
  let _ : IsEmpty {J : Finset (Fin 0) // J.Nonempty} := ⟨fun ⟨_, i, _⟩ ↦ Fin.elim0 i⟩
  rw [altSupSum_def, Fintype.sum_empty]

@[simp, grind =]
lemma altInfSum_one {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 1 → L) :
    altInfSum f a = f (a 0) := by
  classical
  have hu : (Finset.univ : Finset {J : Finset (Fin 1) // J.Nonempty}) =
      {⟨{0}, Finset.singleton_nonempty 0⟩} := by
    ext ⟨J, i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    refine Subtype.ext ?_
    ext x; fin_cases x
    exact ⟨fun _ ↦ Finset.mem_singleton_self 0, fun _ ↦ Fin.eq_zero i ▸ hi⟩
  rw [altInfSum_def, hu, Finset.sum_singleton]
  simp

@[simp, grind =]
lemma altSupSum_one {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 1 → L) :
    altSupSum f a = f (a 0) :=
  altInfSum_one (fun x : Lᵒᵈ ↦ f (OrderDual.ofDual x)) (fun i ↦ OrderDual.toDual (a i))

lemma altInfSum_two {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 2 → L) :
    altInfSum f a = f (a 0) + f (a 1) - f (a 0 ⊓ a 1) := by
  classical
  rw [altInfSum_def]
  let e : {J : Finset (Fin 2) // J.Nonempty} ≃ Fin 3 :=
    { toFun := fun ⟨J, _⟩ ↦ if 0 ∈ J then (if 1 ∈ J then 2 else 0) else 1
      invFun := fun
        | 0 => ⟨{0}, Finset.singleton_nonempty 0⟩
        | 1 => ⟨{1}, Finset.singleton_nonempty 1⟩
        | 2 => ⟨{0, 1}, by simp⟩
      left_inv := fun ⟨J, hJ⟩ ↦ by
        by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
        · have : J = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
          simp [this]
        · have : J = {0} := by ext i; fin_cases i <;> simp [h0, h1]
          simp [this]
        · have : J = {1} := by ext i; fin_cases i <;> simp [h0, h1]
          simp [this]
        · obtain ⟨i, hi⟩ := hJ; fin_cases i <;> contradiction
      right_inv := fun k ↦ by fin_cases k <;> decide }
  rw [Fintype.sum_equiv e _ (fun | 0 => f (a 0) | 1 => f (a 1) | 2 => -f (a 0 ⊓ a 1)) ?_]
  · rw [Fin.sum_univ_three]; ring
  · rintro ⟨J, hJ⟩
    by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
    · have hJeq : J = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hJeq; simp [e]; ring
    · have hJeq : J = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hJeq; simp [e]
    · have hJeq : J = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hJeq; simp [e]
    · obtain ⟨i, hi⟩ := hJ; fin_cases i <;> contradiction

lemma altSupSum_two {L : Type*} [Lattice L] (f : L → ℝ) (a : Fin 2 → L) :
    altSupSum f a = f (a 0) + f (a 1) - f (a 0 ⊔ a 1) :=
  altInfSum_two (fun x : Lᵒᵈ ↦ f (OrderDual.ofDual x)) (fun i ↦ OrderDual.toDual (a i))

lemma altInfSum_dual {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) :
    altInfSum (fun x : Lᵒᵈ ↦ f (OrderDual.ofDual x)) (fun i ↦ OrderDual.toDual (a i)) =
      altSupSum f a := rfl

lemma altSupSum_dual {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) :
    altSupSum (fun x : Lᵒᵈ ↦ f (OrderDual.ofDual x)) (fun i ↦ OrderDual.toDual (a i)) =
      altInfSum f a := rfl

private lemma sum_neg_one_pow_add_one_powerset_filter {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) :
    ∑ J ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1) = 1 := by
  classical
  have hprod : ∑ J ∈ s.powerset, (-1 : ℝ) ^ J.card = 0 := by
    have h := (Finset.prod_one_add s (f := fun _ ↦ (-1 : ℝ))).symm
    simp only [add_neg_cancel, Finset.prod_const, zero_pow hs.card_pos.ne'] at h
    simpa [Finset.prod_const] using h
  have hsplit : ∑ J ∈ s.powerset, (-1 : ℝ) ^ J.card =
      (∑ J ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ J.card) +
      (∑ J ∈ s.powerset.filter (fun J ↦ ¬ J.Nonempty), (-1 : ℝ) ^ J.card) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hempty : s.powerset.filter (fun J ↦ ¬ J.Nonempty) = {∅} := by
    ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
      Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset s, h⟩⟩
  rw [hempty, Finset.sum_singleton, Finset.card_empty, pow_zero] at hsplit
  have hsub : ∑ J ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ J.card = -1 := by linarith
  have hpow : ∑ J ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1) =
      - ∑ J ∈ s.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ J.card := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ]; ring
  rw [hpow, hsub, neg_neg]

/-- On `Fin n` (`0 < n`), the alternating sign sum `∑ J ≠ ∅, (-1)^(|J| + 1)` equals `1`. -/
lemma sum_neg_one_pow_add_one_nonempty_finset {n : ℕ} (hn : 0 < n) :
    ∑ J : {J : Finset (Fin n) // J.Nonempty}, (-1 : ℝ) ^ (J.1.card + 1) = 1 := by
  classical
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum : ∑ J : {J : Finset (Fin n) // J.Nonempty}, (-1 : ℝ) ^ (J.1.card + 1) =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card + 1) := by
    refine Finset.sum_bij (fun J _ ↦ J.1) (fun J _ ↦ by simp [J.2])
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun K hK ↦ ⟨⟨K, (Finset.mem_filter.mp hK).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum]
  exact sum_neg_one_pow_add_one_powerset_filter Finset.univ_nonempty

lemma altInfSum_one_sub_dual {L : Type*} [Lattice L] {n : ℕ} (hn : 0 < n) (f : L → ℝ)
    (a : Fin n → Lᵒᵈ) :
    altInfSum (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) a =
      1 - altSupSum f (fun i ↦ OrderDual.ofDual (a i)) := by
  rw [altInfSum_def, altSupSum_def]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_neg_one_pow_add_one_nonempty_finset hn]
  rfl

lemma altSupSum_one_sub_dual {L : Type*} [Lattice L] {n : ℕ} (hn : 0 < n) (f : L → ℝ)
    (a : Fin n → Lᵒᵈ) :
    altSupSum (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) a =
      1 - altInfSum f (fun i ↦ OrderDual.ofDual (a i)) := by
  rw [altSupSum_def, altInfSum_def]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_neg_one_pow_add_one_nonempty_finset hn]
  rfl

lemma altInfSum_comp_equiv {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L)
    (e : Fin n ≃ Fin n) :
    altInfSum f (a ∘ e) = altInfSum f a := by
  classical
  rw [altInfSum_def, altInfSum_def]
  let eJ : {J : Finset (Fin n) // J.Nonempty} ≃ {J : Finset (Fin n) // J.Nonempty} :=
    { toFun := fun J ↦ ⟨J.1.map e.toEmbedding, J.2.map⟩
      invFun := fun J ↦ ⟨J.1.map e.symm.toEmbedding, J.2.map⟩
      left_inv := fun _ ↦ Subtype.ext (by ext i; simp)
      right_inv := fun _ ↦ Subtype.ext (by ext i; simp) }
  refine Fintype.sum_equiv eJ _ _ fun J ↦ ?_
  simp [eJ, Finset.inf'_map]

lemma altSupSum_comp_equiv {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L)
    (e : Fin n ≃ Fin n) :
    altSupSum f (a ∘ e) = altSupSum f a :=
  altInfSum_comp_equiv (fun x : Lᵒᵈ ↦ f (OrderDual.ofDual x))
    (fun i ↦ OrderDual.toDual (a i)) e

private lemma inf'_inf_right {L : Type*} [Lattice L] {ι : Type*} (J : Finset ι)
    (hJ : J.Nonempty) (a : ι → L) (r : L) :
    J.inf' hJ a ⊓ r = J.inf' hJ (fun i ↦ a i ⊓ r) := by
  refine le_antisymm (Finset.le_inf' hJ _ fun i hi ↦ inf_le_inf_right r (Finset.inf'_le a hi))
    (le_inf (Finset.le_inf' hJ _ fun i hi ↦ (Finset.inf'_le _ hi).trans inf_le_left) ?_)
  obtain ⟨i₀, hi₀⟩ := hJ
  exact (Finset.inf'_le (fun j ↦ a j ⊓ r) hi₀).trans inf_le_right

private lemma snoc_castSucc_fun {L : Type*} {n : ℕ} (a : Fin n → L) (r : L) :
    (fun i : Fin n ↦ Fin.snoc (α := fun _ ↦ L) a r i.castSucc) = a := by
  ext i; simp

/-- Snoc recursion identity for `Order.altInfSum`:
`altInfSum f (Fin.snoc a r) = altInfSum f a + (f r - altInfSum f (fun i ↦ a i ⊓ r))`. -/
theorem altInfSum_snoc {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) (r : L) :
    altInfSum f (Fin.snoc a r) =
      altInfSum f a + (f r - altInfSum f (fun i ↦ a i ⊓ r)) := by
  classical
  let g : Finset (Fin (n + 1)) → ℝ := fun J ↦
    if hJ : J.Nonempty then (-1 : ℝ) ^ (J.card + 1) * f (J.inf' hJ (Fin.snoc a r)) else 0
  have halt_eq : ∀ {m : ℕ} (b : Fin m → L),
      altInfSum f b = ∑ J : Finset (Fin m),
        if hJ : J.Nonempty then (-1 : ℝ) ^ (J.card + 1) * f (J.inf' hJ b) else 0 := by
    intro m b
    let hb : Finset (Fin m) → ℝ := fun J ↦
      if hJ : J.Nonempty then (-1 : ℝ) ^ (J.card + 1) * f (J.inf' hJ b) else 0
    have hs : ∑ J : Finset (Fin m), hb J =
        (∑ J with J.Nonempty, hb J) + ∑ J with ¬ J.Nonempty, hb J :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hrest0 : ∑ J with ¬ J.Nonempty, hb J = 0 :=
      Finset.sum_eq_zero fun J hJ ↦ dite_eq_right_iff.mpr fun h ↦
        ((Finset.mem_filter.mp hJ).2 h).elim
    rw [hs, hrest0, add_zero, altInfSum_def]
    refine Finset.sum_bij (fun J _ ↦ J.1)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun K hK ↦ ⟨⟨K, (Finset.mem_filter.mp hK).2⟩, Finset.mem_univ _, rfl⟩)
      (fun J _ ↦ ?_)
    simp [hb, J.2]
  have hlhs : altInfSum f (Fin.snoc a r) = ∑ J : Finset (Fin (n + 1)), g J := halt_eq _
  have hsplit : ∑ J : Finset (Fin (n + 1)), g J =
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) ↦ Fin.last n ∉ J), g J) +
      (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) ↦ Fin.last n ∈ J), g J) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun J : Finset (Fin (n + 1)) ↦ Fin.last n ∉ J) g]
    simp only [not_not]
  let drop : Finset (Fin (n + 1)) → Finset (Fin n) :=
    fun K ↦ Finset.univ.filter (fun i ↦ Fin.castSucc i ∈ K)
  let SNo := Finset.univ.filter (fun K : Finset (Fin (n + 1)) ↦ Fin.last n ∉ K)
  let SYes := Finset.univ.filter (fun K : Finset (Fin (n + 1)) ↦ Fin.last n ∈ K)
  let liftNo : Finset (Fin n) ≃ {K : Finset (Fin (n + 1)) // K ∈ SNo} :=
    { toFun := fun J ↦ ⟨J.map Fin.castSuccEmb, by
        simp only [SNo, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castSuccEmb]
        rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi⟩
      invFun := fun K ↦ drop K.1
      left_inv := fun J ↦ by ext i; simp [drop]
      right_inv := fun K ↦ Subtype.ext (by
        ext k; simp only [drop, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.coe_castSuccEmb]
        refine ⟨fun ⟨i, hi, e⟩ ↦ e ▸ hi, fun hk ↦ ?_⟩
        have hkne : k ≠ Fin.last n := fun h ↦
          (Finset.mem_filter.mp K.2).2 (h ▸ hk)
        rcases Fin.exists_castSucc_eq.mpr hkne with ⟨i, rfl⟩
        exact ⟨i, hk, rfl⟩) }
  let liftYes : Finset (Fin n) ≃ {K : Finset (Fin (n + 1)) // K ∈ SYes} :=
    { toFun := fun J ↦ ⟨insert (Fin.last n) (J.map Fin.castSuccEmb),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩
      invFun := fun K ↦ drop K.1
      left_inv := fun J ↦ by
        ext i; simp only [drop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.coe_castSuccEmb, Fin.castSucc_inj, exists_eq_right]
        exact or_iff_right (Fin.castSucc_lt_last i).ne
      right_inv := fun K ↦ Subtype.ext (by
        have hKmem : Fin.last n ∈ K.1 := (Finset.mem_filter.mp K.2).2
        ext k; simp only [drop, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Fin.coe_castSuccEmb]
        refine ⟨fun h ↦ h.elim (· ▸ hKmem) (fun ⟨i, hi, e⟩ ↦ e ▸ hi), fun hk ↦ ?_⟩
        by_cases hkn : k = Fin.last n
        · exact Or.inl hkn
        · rcases Fin.exists_castSucc_eq.mpr hkn with ⟨i, rfl⟩; exact Or.inr ⟨i, hk, rfl⟩) }
  have hno : (∑ J ∈ SNo, g J) = altInfSum f a := by
    rw [← Finset.sum_coe_sort,
      ← Fintype.sum_equiv liftNo (fun J ↦ g (liftNo J).1) (fun K ↦ g K.1) (fun _ ↦ rfl),
      halt_eq a]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hJ : J.Nonempty
    · have hinf : (J.map Fin.castSuccEmb).inf' hJ.map (Fin.snoc a r) = J.inf' hJ a := by
        rw [Finset.inf'_map]; exact congrArg (J.inf' hJ) (snoc_castSucc_fun a r)
      simp [g, liftNo, hJ, hinf]
    · simp [g, liftNo, Finset.map_nonempty, hJ]
  have hyes : (∑ J ∈ SYes, g J) = f r - altInfSum f (fun i ↦ a i ⊓ r) := by
    rw [← Finset.sum_coe_sort,
      ← Fintype.sum_equiv liftYes (fun J ↦ g (liftYes J).1) (fun K ↦ g K.1) (fun _ ↦ rfl),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)]
    have hempty : g (liftYes ∅).1 = f r := by simp [g, liftYes]
    have hnonempty : (∑ J ∈ Finset.univ.erase (∅ : Finset (Fin n)), g (liftYes J).1) =
        - altInfSum f (fun i ↦ a i ⊓ r) := by
      rw [halt_eq (fun i ↦ a i ⊓ r), ← Finset.sum_neg_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
        dite_eq_right_iff.mpr (fun h ↦ (Finset.not_nonempty_empty h).elim), neg_zero, zero_add]
      refine Finset.sum_congr rfl fun J hJmem ↦ ?_
      have hJ : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJmem).1
      have hnotmem : Fin.last n ∉ J.map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.coe_castSuccEmb]
        rintro ⟨i, _, hi⟩; exact (Fin.castSucc_lt_last i).ne hi
      have hcard : (insert (Fin.last n) (J.map Fin.castSuccEmb)).card = J.card + 1 := by
        rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
      have hinf : (insert (Fin.last n) (J.map Fin.castSuccEmb)).inf'
          (Finset.insert_nonempty _ _) (Fin.snoc a r) = J.inf' hJ (fun i ↦ a i ⊓ r) := by
        rw [Finset.inf'_insert (H := hJ.map), Finset.inf'_map, Fin.snoc_last]
        rw [show Fin.snoc a r ∘ ⇑Fin.castSuccEmb = a from snoc_castSucc_fun a r,
          inf_comm, inf'_inf_right]
      have hitem : g (liftYes J).1 =
          (-1 : ℝ) ^ (J.card + 1 + 1) * f (J.inf' hJ (fun i ↦ a i ⊓ r)) := by
        change (if h : (insert (Fin.last n) (J.map Fin.castSuccEmb)).Nonempty then
            (-1 : ℝ) ^ ((insert (Fin.last n) (J.map Fin.castSuccEmb)).card + 1) *
              f ((insert (Fin.last n) (J.map Fin.castSuccEmb)).inf' h (Fin.snoc a r))
            else 0) = _
        split_ifs with h1
        · rw [hcard, hinf]
        · exact (h1 (Finset.insert_nonempty _ _)).elim
      have hrhs_item : - (if h : J.Nonempty then
          (-1 : ℝ) ^ (J.card + 1) * f (J.inf' h (fun i ↦ a i ⊓ r)) else 0) =
          - ((-1 : ℝ) ^ (J.card + 1) * f (J.inf' hJ (fun i ↦ a i ⊓ r))) := by
        simp [hJ]
      rw [hitem, hrhs_item, pow_succ]; ring
    rw [hempty, hnonempty]; ring
  rw [hlhs, hsplit]
  exact congrArg₂ (· + ·) hno hyes |>.trans (by ring)

/-- Snoc recursion identity for `Order.altSupSum`:
`altSupSum f (Fin.snoc a r) = altSupSum f a + (f r - altSupSum f (fun i ↦ a i ⊔ r))`. -/
theorem altSupSum_snoc {L : Type*} [Lattice L] {n : ℕ} (f : L → ℝ) (a : Fin n → L) (r : L) :
    altSupSum f (Fin.snoc a r) =
      altSupSum f a + (f r - altSupSum f (fun i ↦ a i ⊔ r)) := by
  let a' : Fin n → Lᵒᵈ := fun i ↦ OrderDual.toDual (a i)
  have hsnoc : (fun i ↦ OrderDual.toDual (@Fin.snoc n (fun _ ↦ L) a r i)) =
      @Fin.snoc n (fun _ ↦ Lᵒᵈ) a' (OrderDual.toDual r) := by
    ext i; refine Fin.lastCases (by simp) (fun j ↦ by simp [a']) i
  rw [← altInfSum_dual, hsnoc, altInfSum_snoc]
  rfl

end AlternatingSums

section KMonotoneAndAlternating

open Finset

/-- A real-valued function `f : L → ℝ` on a lattice `L` is **$k$-monotone** (`IsKMonotone k f`) if
for `0 < k` and every `a : Fin k → L`,
`∑ J ≠ ∅, (-1)^(|J| + 1) * f (⋀_{j ∈ J} a_j) ≤ f (⋁_{i} a_i)`. -/
def IsKMonotone {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) : Prop :=
  ∀ (hk : 0 < k) (a : Fin k → L),
    (∑ J : {J : Finset (Fin k) // J.Nonempty},
      (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a)) ≤
      f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a)

lemma isKMonotone_def {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKMonotone k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        (∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a)) ≤
          f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) :=
  Iff.rfl

lemma isKMonotone_iff {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKMonotone k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        (∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a)) ≤
          f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) :=
  Iff.rfl

lemma isKMonotone_iff_altInfSum {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKMonotone k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        altInfSum f a ≤
          f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) :=
  Iff.rfl

lemma IsKMonotone.zero {L : Type*} [Lattice L] (f : L → ℝ) : IsKMonotone 0 f := fun hk ↦
  absurd hk (Nat.lt_irrefl 0)

lemma IsKMonotone.one {L : Type*} [Lattice L] (f : L → ℝ) : IsKMonotone 1 f := by
  intro _ a; change altInfSum f a ≤ f (Finset.univ.sup' _ a); rw [altInfSum_one]; simp

/-- A function `f : L → ℝ` is `2`-monotone if and only if it is supermodular:
`f x + f y ≤ f (x ⊔ y) + f (x ⊓ y)` for all `x, y : L`. -/
theorem isKMonotone_two_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsKMonotone 2 f ↔ ∀ x y : L, f x + f y ≤ f (x ⊔ y) + f (x ⊓ y) := by
  have hsup2 : ∀ (b : Fin 2 → L),
      Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 2))) b =
        b 0 ⊔ b 1 := fun b ↦
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
      (sup_le (Finset.le_sup' b (Finset.mem_univ 0)) (Finset.le_sup' b (Finset.mem_univ 1)))
  constructor
  · intro h x y
    have h2 := h (by decide : 0 < 2) ![x, y]
    change altInfSum f ![x, y] ≤ f (Finset.univ.sup' _ ![x, y]) at h2
    rw [altInfSum_two, hsup2] at h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    linarith
  · intro h _ a
    change altInfSum f a ≤ f (Finset.univ.sup' _ a)
    rw [altInfSum_two, hsup2]
    linarith [h (a 0) (a 1)]

lemma isKMonotone_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (k : ℕ) (f : L₂ → ℝ) :
    IsKMonotone k (f ∘ e) ↔ IsKMonotone k f := by
  constructor
  · intro h hk a
    have h1 := h hk (fun i ↦ e.symm (a i))
    have hsup : e (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
          (fun i ↦ e.symm (a i))) =
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a := by
      rw [map_finset_sup']; congr 1; ext i; exact e.apply_symm_apply (a i)
    have hsum : (∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (e (J.1.inf' J.2 (fun i ↦ e.symm (a i))))) =
        ∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 a) :=
      Finset.sum_congr rfl fun J _ ↦ by
        have hinf : e (J.1.inf' J.2 (fun i ↦ e.symm (a i))) = J.1.inf' J.2 a := by
          rw [map_finset_inf']; congr 1; ext i; exact e.apply_symm_apply (a i)
        rw [hinf]
    simp only [Function.comp_apply] at h1
    rw [hsup, hsum] at h1
    exact h1
  · intro h hk a
    have h1 := h hk (fun i ↦ e (a i))
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
          (fun i ↦ e (a i)) =
        e (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) :=
      (map_finset_sup' e _ a).symm
    have hsum : (∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.inf' J.2 (fun i ↦ e (a i)))) =
        ∑ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * f (e (J.1.inf' J.2 a)) :=
      Finset.sum_congr rfl fun J _ ↦ by
        have hinf : J.1.inf' J.2 (fun i ↦ e (a i)) = e (J.1.inf' J.2 a) :=
          (map_finset_inf' e J.2 a).symm
        rw [hinf]
    simp only [Function.comp_apply]
    rw [← hsum, ← hsup]
    exact h1

/-- A real-valued function `f : L → ℝ` on a lattice `L` is **$k$-alternating**
(`IsKAlternating k f`) if for `0 < k` and every `a : Fin k → L`,
`f (⋀_{i} a_i) ≤ ∑ J ≠ ∅, (-1)^(|J| + 1) * f (⋁_{j ∈ J} a_j)`. -/
def IsKAlternating {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) : Prop :=
  ∀ (hk : 0 < k) (a : Fin k → L),
    f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) ≤
      ∑ J : {J : Finset (Fin k) // J.Nonempty}, (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.sup' J.2 a)

lemma isKAlternating_def {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKAlternating k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) ≤
          ∑ J : {J : Finset (Fin k) // J.Nonempty},
            (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.sup' J.2 a) :=
  Iff.rfl

lemma isKAlternating_iff {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKAlternating k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) ≤
          ∑ J : {J : Finset (Fin k) // J.Nonempty},
            (-1 : ℝ) ^ (J.1.card + 1) * f (J.1.sup' J.2 a) :=
  Iff.rfl

lemma isKAlternating_iff_altSupSum {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKAlternating k f ↔
      ∀ (hk : 0 < k) (a : Fin k → L),
        f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) ≤
          altSupSum f a :=
  Iff.rfl

/-- `OrderDual` complementation equivalence between `Order.IsKMonotone` and
`Order.IsKAlternating`. -/
theorem isKMonotone_dualCompl_iff {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKMonotone k (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsKAlternating k f := by
  rw [isKMonotone_iff_altInfSum, isKAlternating_iff_altSupSum]
  constructor
  · intro h hk a
    have h1 := h hk (fun i ↦ OrderDual.toDual (a i))
    rw [altInfSum_one_sub_dual hk] at h1
    change 1 - altSupSum f a ≤
      1 - f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) at h1
    linarith
  · intro h hk a
    rw [altInfSum_one_sub_dual hk]
    have h1 := h hk (fun i ↦ OrderDual.ofDual (a i))
    change 1 - altSupSum f (fun i ↦ OrderDual.ofDual (a i)) ≤
      1 - f (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun i ↦ OrderDual.ofDual (a i)))
    linarith

/-- Dual `OrderDual` complementation equivalence between `Order.IsKAlternating` and
`Order.IsKMonotone`. -/
theorem isKAlternating_dualCompl_iff {L : Type*} [Lattice L] (k : ℕ) (f : L → ℝ) :
    IsKAlternating k (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsKMonotone k f := by
  rw [isKAlternating_iff_altSupSum, isKMonotone_iff_altInfSum]
  constructor
  · intro h hk a
    have h1 := h hk (fun i ↦ OrderDual.toDual (a i))
    rw [altSupSum_one_sub_dual hk] at h1
    change 1 - f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a) ≤
      1 - altInfSum f a at h1
    linarith
  · intro h hk a
    rw [altSupSum_one_sub_dual hk]
    have h1 := h hk (fun i ↦ OrderDual.ofDual (a i))
    change 1 - f (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun i ↦ OrderDual.ofDual (a i))) ≤
      1 - altInfSum f (fun i ↦ OrderDual.ofDual (a i))
    linarith

lemma IsKAlternating.zero {L : Type*} [Lattice L] (f : L → ℝ) : IsKAlternating 0 f :=
  (isKMonotone_dualCompl_iff 0 f).mp (IsKMonotone.zero _)

lemma IsKAlternating.one {L : Type*} [Lattice L] (f : L → ℝ) : IsKAlternating 1 f :=
  (isKMonotone_dualCompl_iff 1 f).mp (IsKMonotone.one _)

/-- A function `f : L → ℝ` is `2`-alternating if and only if it is submodular:
`f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y` for all `x, y : L`. -/
theorem isKAlternating_two_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsKAlternating 2 f ↔ ∀ x y : L, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y := by
  rw [← isKMonotone_dualCompl_iff, isKMonotone_two_iff]
  constructor
  · intro h x y
    have h1 := h (OrderDual.toDual x) (OrderDual.toDual y)
    change (1 - f x) + (1 - f y) ≤ (1 - f (x ⊓ y)) + (1 - f (x ⊔ y)) at h1
    linarith
  · intro h x y
    have hsup : OrderDual.ofDual (x ⊔ y) = OrderDual.ofDual x ⊓ OrderDual.ofDual y := rfl
    have hinf : OrderDual.ofDual (x ⊓ y) = OrderDual.ofDual x ⊔ OrderDual.ofDual y := rfl
    change (1 - f (OrderDual.ofDual x)) + (1 - f (OrderDual.ofDual y)) ≤
      (1 - f (OrderDual.ofDual (x ⊔ y))) + (1 - f (OrderDual.ofDual (x ⊓ y)))
    rw [hsup, hinf]
    linarith [h (OrderDual.ofDual x) (OrderDual.ofDual y)]

/-- `Order.IsKAlternating 2 f` is equivalent to `TauCeti.IsSubmodular f`. -/
theorem isKAlternating_two_iff_isSubmodular {L : Type*} [Lattice L] (f : L → ℝ) :
    IsKAlternating 2 f ↔ TauCeti.IsSubmodular f := by
  rw [isKAlternating_two_iff, TauCeti.isSubmodular_def]

lemma isKAlternating_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (k : ℕ) (f : L₂ → ℝ) :
    IsKAlternating k (f ∘ e) ↔ IsKAlternating k f := by
  rw [← isKMonotone_dualCompl_iff, ← isKMonotone_dualCompl_iff (f := f)]
  exact isKMonotone_comp_orderIso_iff e.dual k (fun x : L₂ᵒᵈ ↦ 1 - f (OrderDual.ofDual x))

end KMonotoneAndAlternating

section Predicates

private lemma monotone_comp_orderIso_iff {L₁ L₂ : Type*} [Preorder L₁] [Preorder L₂]
    (e : L₁ ≃o L₂) (f : L₂ → ℝ) : Monotone (f ∘ e) ↔ Monotone f :=
  ⟨fun h _ _ hxy ↦ by simpa using h (e.symm.monotone hxy), fun h _ _ hxy ↦ h (e.monotone hxy)⟩

private lemma range_Icc_comp_equiv_iff {S₁ S₂ : Type*} (e : S₁ ≃ S₂) (f : S₂ → ℝ) :
    (∀ x, f (e x) ∈ Set.Icc (0 : ℝ) 1) ↔ (∀ y, f y ∈ Set.Icc (0 : ℝ) 1) :=
  ⟨fun h y ↦ e.apply_symm_apply y ▸ h (e.symm y), fun h x ↦ h (e x)⟩

/-- A **general belief function** on a lattice `L` is a monotone `[0, 1]`-valued function satisfying
`Order.IsKMonotone k f` for all `k ≥ 1`. -/
def IsGeneralBelief {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKMonotone k f

lemma isGeneralBelief_def {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralBelief f ↔
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKMonotone k f := Iff.rfl

lemma isGeneralBelief_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralBelief f ↔
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKMonotone k f := Iff.rfl

namespace IsGeneralBelief
variable {L : Type*} [Lattice L] {f : L → ℝ}
lemma mem_Icc (hf : IsGeneralBelief f) (x : L) : f x ∈ Set.Icc (0 : ℝ) 1 := hf.1 x

lemma nonneg (hf : IsGeneralBelief f) (x : L) : 0 ≤ f x := (hf.1 x).1

lemma le_one (hf : IsGeneralBelief f) (x : L) : f x ≤ 1 := (hf.1 x).2

lemma monotone (hf : IsGeneralBelief f) : Monotone f := hf.2.1

lemma isKMonotone (hf : IsGeneralBelief f) {k : ℕ} (hk : 1 ≤ k) : IsKMonotone k f := hf.2.2 k hk
end IsGeneralBelief

lemma isGeneralBelief_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (f : L₂ → ℝ) : IsGeneralBelief (f ∘ e) ↔ IsGeneralBelief f := by
  simp only [isGeneralBelief_iff]
  exact and_congr (range_Icc_comp_equiv_iff e.toEquiv f) (and_congr
    (monotone_comp_orderIso_iff e f) (forall₂_congr fun k _ ↦ isKMonotone_comp_orderIso_iff e k f))

/-- A **belief function** on a bounded lattice `L` is a general belief function satisfying
`f ⊥ = 0` and `f ⊤ = 1`. -/
def IsBelief {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) : Prop :=
  IsGeneralBelief f ∧ f ⊥ = 0 ∧ f ⊤ = 1

lemma isBelief_def {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsBelief f ↔ IsGeneralBelief f ∧ f ⊥ = 0 ∧ f ⊤ = 1 := Iff.rfl

lemma isBelief_iff {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsBelief f ↔ IsGeneralBelief f ∧ f ⊥ = 0 ∧ f ⊤ = 1 := Iff.rfl

namespace IsBelief
variable {L : Type*} [Lattice L] [BoundedOrder L] {f : L → ℝ}
lemma isGeneralBelief (hf : IsBelief f) : IsGeneralBelief f := hf.1

lemma map_bot (hf : IsBelief f) : f ⊥ = 0 := hf.2.1

lemma map_top (hf : IsBelief f) : f ⊤ = 1 := hf.2.2
end IsBelief

lemma isBelief_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) (f : L₂ → ℝ) :
    IsBelief (f ∘ e) ↔ IsBelief f := by
  rw [isBelief_iff, isBelief_iff, isGeneralBelief_comp_orderIso_iff]
  simp only [Function.comp_apply, OrderIso.map_bot, OrderIso.map_top]

/-- A **general plausibility function** on a lattice `L` is a monotone `[0, 1]`-valued function
satisfying `Order.IsKAlternating k f` for all `k ≥ 1`. -/
def IsGeneralPlausibility {L : Type*} [Lattice L] (f : L → ℝ) : Prop :=
  (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKAlternating k f

lemma isGeneralPlausibility_def {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralPlausibility f ↔
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKAlternating k f := Iff.rfl

lemma isGeneralPlausibility_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralPlausibility f ↔
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ∀ k, 1 ≤ k → IsKAlternating k f := Iff.rfl

namespace IsGeneralPlausibility
variable {L : Type*} [Lattice L] {f : L → ℝ}
lemma mem_Icc (hf : IsGeneralPlausibility f) (x : L) : f x ∈ Set.Icc (0 : ℝ) 1 := hf.1 x

lemma nonneg (hf : IsGeneralPlausibility f) (x : L) : 0 ≤ f x := (hf.1 x).1

lemma le_one (hf : IsGeneralPlausibility f) (x : L) : f x ≤ 1 := (hf.1 x).2

lemma monotone (hf : IsGeneralPlausibility f) : Monotone f := hf.2.1

lemma isKAlternating (hf : IsGeneralPlausibility f) {k : ℕ} (hk : 1 ≤ k) :
    IsKAlternating k f := hf.2.2 k hk
end IsGeneralPlausibility

lemma isGeneralPlausibility_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (f : L₂ → ℝ) : IsGeneralPlausibility (f ∘ e) ↔ IsGeneralPlausibility f := by
  simp only [isGeneralPlausibility_iff]
  exact and_congr (range_Icc_comp_equiv_iff e.toEquiv f) (and_congr
    (monotone_comp_orderIso_iff e f)
    (forall₂_congr fun k _ ↦ isKAlternating_comp_orderIso_iff e k f))

/-- A **plausibility function** on a bounded lattice `L` is a general plausibility function
satisfying `f ⊥ = 0` and `f ⊤ = 1`. -/
def IsPlausibility {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) : Prop :=
  IsGeneralPlausibility f ∧ f ⊥ = 0 ∧ f ⊤ = 1

lemma isPlausibility_def {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsPlausibility f ↔ IsGeneralPlausibility f ∧ f ⊥ = 0 ∧ f ⊤ = 1 := Iff.rfl

lemma isPlausibility_iff {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsPlausibility f ↔ IsGeneralPlausibility f ∧ f ⊥ = 0 ∧ f ⊤ = 1 := Iff.rfl

namespace IsPlausibility
variable {L : Type*} [Lattice L] [BoundedOrder L] {f : L → ℝ}
lemma isGeneralPlausibility (hf : IsPlausibility f) : IsGeneralPlausibility f := hf.1

lemma map_bot (hf : IsPlausibility f) : f ⊥ = 0 := hf.2.1

lemma map_top (hf : IsPlausibility f) : f ⊤ = 1 := hf.2.2
end IsPlausibility

lemma isPlausibility_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁]
    [Lattice L₂] [BoundedOrder L₂] (e : L₁ ≃o L₂) (f : L₂ → ℝ) :
    IsPlausibility (f ∘ e) ↔ IsPlausibility f := by
  rw [isPlausibility_iff, isPlausibility_iff, isGeneralPlausibility_comp_orderIso_iff]
  simp only [Function.comp_apply, OrderIso.map_bot, OrderIso.map_top]

/-- A **general mass function** on a finite type `S` is a nonnegative function `m : S → ℝ` whose
total sum is at most `1`. -/
def IsGeneralMass {S : Type*} [Fintype S] (m : S → ℝ) : Prop :=
  (∀ x, 0 ≤ m x) ∧ ∑ x, m x ≤ 1

lemma isGeneralMass_def {S : Type*} [Fintype S] (m : S → ℝ) :
    IsGeneralMass m ↔ (∀ x, 0 ≤ m x) ∧ ∑ x, m x ≤ 1 := Iff.rfl

lemma isGeneralMass_iff {S : Type*} [Fintype S] (m : S → ℝ) :
    IsGeneralMass m ↔ (∀ x, 0 ≤ m x) ∧ ∑ x, m x ≤ 1 := Iff.rfl

namespace IsGeneralMass
variable {S : Type*} [Fintype S] {m : S → ℝ}
lemma nonneg (hm : IsGeneralMass m) (x : S) : 0 ≤ m x := hm.1 x

lemma sum_le_one (hm : IsGeneralMass m) : ∑ x, m x ≤ 1 := hm.2

lemma le_one (hm : IsGeneralMass m) (x : S) : m x ≤ 1 :=
  (Finset.single_le_sum (fun y _ ↦ hm.nonneg y) (Finset.mem_univ x)).trans hm.sum_le_one

lemma mem_Icc (hm : IsGeneralMass m) (x : S) : m x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hm.nonneg x, hm.le_one x⟩
end IsGeneralMass

lemma isGeneralMass_comp_equiv_iff {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (e : S₁ ≃ S₂) (m : S₂ → ℝ) : IsGeneralMass (m ∘ e) ↔ IsGeneralMass m := by
  simp only [isGeneralMass_iff, Function.comp_apply, Fintype.sum_equiv e _ m (fun _ ↦ rfl)]
  exact and_congr ⟨fun h y ↦ e.apply_symm_apply y ▸ h (e.symm y), fun h x ↦ h (e x)⟩ Iff.rfl

/-- A **mass function** on a finite type `S` is a nonnegative function `m : S → ℝ` whose total
sum equals `1`. -/
def IsMass {S : Type*} [Fintype S] (m : S → ℝ) : Prop :=
  (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1

lemma isMass_def {S : Type*} [Fintype S] (m : S → ℝ) :
    IsMass m ↔ (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1 := Iff.rfl

lemma isMass_iff {S : Type*} [Fintype S] (m : S → ℝ) :
    IsMass m ↔ (∀ x, 0 ≤ m x) ∧ ∑ x, m x = 1 := Iff.rfl

namespace IsMass
variable {S : Type*} [Fintype S] {m : S → ℝ}
lemma isGeneralMass (hm : IsMass m) : IsGeneralMass m := ⟨hm.1, hm.2.le⟩

lemma nonneg (hm : IsMass m) (x : S) : 0 ≤ m x := hm.1 x

lemma sum_eq_one (hm : IsMass m) : ∑ x, m x = 1 := hm.2

lemma le_one (hm : IsMass m) (x : S) : m x ≤ 1 := hm.isGeneralMass.le_one x

lemma mem_Icc (hm : IsMass m) (x : S) : m x ∈ Set.Icc (0 : ℝ) 1 := hm.isGeneralMass.mem_Icc x

lemma nonempty (hm : IsMass m) : Nonempty S := by
  by_contra h; rw [not_nonempty_iff] at h; have h0 := hm.2; simp at h0
end IsMass

lemma isMass_comp_equiv_iff {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]
    (e : S₁ ≃ S₂) (m : S₂ → ℝ) : IsMass (m ∘ e) ↔ IsMass m := by
  simp only [isMass_iff, Function.comp_apply, Fintype.sum_equiv e _ m (fun _ ↦ rfl)]
  exact and_congr ⟨fun h y ↦ e.apply_symm_apply y ▸ h (e.symm y), fun h x ↦ h (e x)⟩ Iff.rfl

/-- A **normalized mass function** on a finite type `L` with bottom `⊥` is a mass function
vanishing at `⊥`. -/
def IsNormalizedMass {L : Type*} [Fintype L] [Bot L] (m : L → ℝ) : Prop :=
  IsMass m ∧ m ⊥ = 0

lemma isNormalizedMass_def {L : Type*} [Fintype L] [Bot L] (m : L → ℝ) :
    IsNormalizedMass m ↔ IsMass m ∧ m ⊥ = 0 := Iff.rfl

lemma isNormalizedMass_iff {L : Type*} [Fintype L] [Bot L] (m : L → ℝ) :
    IsNormalizedMass m ↔ IsMass m ∧ m ⊥ = 0 := Iff.rfl

namespace IsNormalizedMass
variable {L : Type*} [Fintype L] [Bot L] {m : L → ℝ}
lemma isMass (hm : IsNormalizedMass m) : IsMass m := hm.1

lemma map_bot (hm : IsNormalizedMass m) : m ⊥ = 0 := hm.2
end IsNormalizedMass

lemma isNormalizedMass_comp_equiv_iff {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]
    [Bot L₁] [Bot L₂] (e : L₁ ≃ L₂) (he : e ⊥ = ⊥) (m : L₂ → ℝ) :
    IsNormalizedMass (m ∘ e) ↔ IsNormalizedMass m := by
  rw [isNormalizedMass_iff, isNormalizedMass_iff, isMass_comp_equiv_iff, Function.comp_apply, he]

/-- A **modular valuation** (non-standard probability) on a lattice `L` is a monotone
`[0, 1]`-valued function satisfying `p (x ⊔ y) + p (x ⊓ y) = p x + p y`. -/
def IsModularValuation {L : Type*} [Lattice L] (p : L → ℝ) : Prop :=
  (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone p ∧ ∀ x y, p (x ⊔ y) + p (x ⊓ y) = p x + p y

lemma isModularValuation_def {L : Type*} [Lattice L] (p : L → ℝ) :
    IsModularValuation p ↔
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone p ∧
        ∀ x y, p (x ⊔ y) + p (x ⊓ y) = p x + p y := Iff.rfl

lemma isModularValuation_iff {L : Type*} [Lattice L] (p : L → ℝ) :
    IsModularValuation p ↔
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone p ∧
        ∀ x y, p (x ⊔ y) + p (x ⊓ y) = p x + p y := Iff.rfl

namespace IsModularValuation
variable {L : Type*} [Lattice L] {p : L → ℝ}
lemma mem_Icc (hp : IsModularValuation p) (x : L) : p x ∈ Set.Icc (0 : ℝ) 1 := hp.1 x

lemma nonneg (hp : IsModularValuation p) (x : L) : 0 ≤ p x := (hp.1 x).1

lemma le_one (hp : IsModularValuation p) (x : L) : p x ≤ 1 := (hp.1 x).2

lemma monotone (hp : IsModularValuation p) : Monotone p := hp.2.1

lemma map_sup_add_map_inf (hp : IsModularValuation p) (x y : L) :
    p (x ⊔ y) + p (x ⊓ y) = p x + p y := hp.2.2 x y
end IsModularValuation

lemma isModularValuation_comp_orderIso_iff {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) (p : L₂ → ℝ) : IsModularValuation (p ∘ e) ↔ IsModularValuation p := by
  simp only [isModularValuation_iff]
  refine and_congr (range_Icc_comp_equiv_iff e.toEquiv p)
    (and_congr (monotone_comp_orderIso_iff e p) ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩)
  · simpa [map_sup, map_inf] using h (e.symm x) (e.symm y)
  · simpa [map_sup, map_inf] using h (e x) (e y)

private lemma range_Icc_dualCompl_iff {L : Type*} (f : L → ℝ) :
    (∀ x : Lᵒᵈ, 1 - f (OrderDual.ofDual x) ∈ Set.Icc (0 : ℝ) 1) ↔
      ∀ x : L, f x ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [Set.mem_Icc]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := h (OrderDual.toDual x); simp only [OrderDual.ofDual_toDual] at hx
    exact ⟨by linarith, by linarith⟩
  · have hx := h (OrderDual.ofDual x); exact ⟨by linarith, by linarith⟩

private lemma monotone_dualCompl_iff {L : Type*} [Preorder L] (f : L → ℝ) :
    Monotone (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ Monotone f :=
  ⟨fun h x y hxy ↦ by
    have h1 := h (OrderDual.toDual_le_toDual.mpr hxy)
    change 1 - f y ≤ 1 - f x at h1; linarith,
   fun h x y hxy ↦ by
    have h1 := h (OrderDual.ofDual_le_ofDual.mpr hxy)
    change 1 - f (OrderDual.ofDual x) ≤ 1 - f (OrderDual.ofDual y); linarith⟩

/-- `OrderDual` complementation preserves and reflects `Order.IsModularValuation`. -/
theorem isModularValuation_dualCompl_iff {L : Type*} [Lattice L] (p : L → ℝ) :
    IsModularValuation (fun x : Lᵒᵈ ↦ 1 - p (OrderDual.ofDual x)) ↔ IsModularValuation p := by
  simp only [isModularValuation_iff]
  refine and_congr (range_Icc_dualCompl_iff p) (and_congr (monotone_dualCompl_iff p) ⟨?_, ?_⟩)
  · intro h x y
    have h1 := h (OrderDual.toDual x) (OrderDual.toDual y)
    have hsup : OrderDual.ofDual (OrderDual.toDual x ⊔ OrderDual.toDual y) = x ⊓ y := rfl
    have hinf : OrderDual.ofDual (OrderDual.toDual x ⊓ OrderDual.toDual y) = x ⊔ y := rfl
    change (1 - p (OrderDual.ofDual (OrderDual.toDual x ⊔ OrderDual.toDual y))) +
      (1 - p (OrderDual.ofDual (OrderDual.toDual x ⊓ OrderDual.toDual y))) =
      (1 - p x) + (1 - p y) at h1
    rw [hsup, hinf] at h1; linarith
  · intro h x y
    have hsup : OrderDual.ofDual (x ⊔ y) = OrderDual.ofDual x ⊓ OrderDual.ofDual y := rfl
    have hinf : OrderDual.ofDual (x ⊓ y) = OrderDual.ofDual x ⊔ OrderDual.ofDual y := rfl
    change (1 - p (OrderDual.ofDual (x ⊔ y))) + (1 - p (OrderDual.ofDual (x ⊓ y))) =
      (1 - p (OrderDual.ofDual x)) + (1 - p (OrderDual.ofDual y))
    rw [hsup, hinf]
    linarith [h (OrderDual.ofDual x) (OrderDual.ofDual y)]

end Predicates

section Duality

/-- `OrderDual` complementation equivalence between `Order.IsGeneralBelief` and
`Order.IsGeneralPlausibility`. -/
theorem isGeneralBelief_dualCompl_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralBelief (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsGeneralPlausibility f := by
  simp only [isGeneralBelief_iff, isGeneralPlausibility_iff, isKMonotone_dualCompl_iff]
  exact and_congr (range_Icc_dualCompl_iff f) (and_congr (monotone_dualCompl_iff f) Iff.rfl)

/-- Dual `OrderDual` complementation equivalence between `Order.IsGeneralPlausibility` and
`Order.IsGeneralBelief`. -/
theorem isGeneralPlausibility_dualCompl_iff {L : Type*} [Lattice L] (f : L → ℝ) :
    IsGeneralPlausibility (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsGeneralBelief f := by
  simp only [isGeneralPlausibility_iff, isGeneralBelief_iff, isKAlternating_dualCompl_iff]
  exact and_congr (range_Icc_dualCompl_iff f) (and_congr (monotone_dualCompl_iff f) Iff.rfl)

/-- Bounded `OrderDual` complementation equivalence between `Order.IsBelief` and
`Order.IsPlausibility`. -/
theorem isBelief_dualCompl_iff {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsBelief (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsPlausibility f := by
  rw [isBelief_iff, isPlausibility_iff, isGeneralBelief_dualCompl_iff]
  have hbot : (OrderDual.ofDual (⊥ : Lᵒᵈ) : L) = ⊤ := rfl
  have htop : (OrderDual.ofDual (⊤ : Lᵒᵈ) : L) = ⊥ := rfl
  simp only [hbot, htop]
  exact ⟨fun ⟨hf, h1, h0⟩ ↦ ⟨hf, by linarith, by linarith⟩,
    fun ⟨hf, h0, h1⟩ ↦ ⟨hf, by linarith, by linarith⟩⟩

/-- Bounded `OrderDual` complementation equivalence between `Order.IsPlausibility` and
`Order.IsBelief`. -/
theorem isPlausibility_dualCompl_iff {L : Type*} [Lattice L] [BoundedOrder L] (f : L → ℝ) :
    IsPlausibility (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) ↔ IsBelief f := by
  rw [isPlausibility_iff, isBelief_iff, isGeneralPlausibility_dualCompl_iff]
  have hbot : (OrderDual.ofDual (⊥ : Lᵒᵈ) : L) = ⊤ := rfl
  have htop : (OrderDual.ofDual (⊤ : Lᵒᵈ) : L) = ⊥ := rfl
  simp only [hbot, htop]
  exact ⟨fun ⟨hf, h1, h0⟩ ↦ ⟨hf, by linarith, by linarith⟩,
    fun ⟨hf, h0, h1⟩ ↦ ⟨hf, by linarith, by linarith⟩⟩

/-- On any involution lattice (in particular any distributive involution lattice), the dual
`x ↦ 1 - f (inv x)` of a general belief function is a general plausibility function. -/
theorem IsGeneralBelief.dual_plausibility {L : Type*} [InvolutionLattice L] {f : L → ℝ}
    (hf : IsGeneralBelief f) :
    IsGeneralPlausibility (fun x ↦ 1 - f (InvolutionLattice.inv x)) := by
  have heq : (fun x : L ↦ 1 - f (InvolutionLattice.inv x)) =
      (fun y : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual y)) ∘ InvolutionLattice.selfDualOrderIso L := rfl
  rw [heq, isGeneralPlausibility_comp_orderIso_iff, isGeneralPlausibility_dualCompl_iff]
  exact hf

/-- On any involution lattice (in particular any distributive involution lattice), the dual
`x ↦ 1 - pl (inv x)` of a general plausibility function is a general belief function. -/
theorem IsGeneralPlausibility.dual_belief {L : Type*} [InvolutionLattice L] {pl : L → ℝ}
    (hpl : IsGeneralPlausibility pl) :
    IsGeneralBelief (fun x ↦ 1 - pl (InvolutionLattice.inv x)) := by
  have heq : (fun x : L ↦ 1 - pl (InvolutionLattice.inv x)) =
      (fun y : Lᵒᵈ ↦ 1 - pl (OrderDual.ofDual y)) ∘ InvolutionLattice.selfDualOrderIso L := rfl
  rw [heq, isGeneralBelief_comp_orderIso_iff, isGeneralBelief_dualCompl_iff]
  exact hpl

/-- On any involution lattice, `x ↦ 1 - f (inv x)` is a general plausibility function if and only
if `f` is a general belief function. -/
theorem isGeneralPlausibility_one_sub_inv_iff {L : Type*} [InvolutionLattice L] (f : L → ℝ) :
    IsGeneralPlausibility (fun x ↦ 1 - f (InvolutionLattice.inv x)) ↔ IsGeneralBelief f :=
  ⟨fun h ↦ by simpa [InvolutionLattice.inv_inv] using h.dual_belief, fun h ↦ h.dual_plausibility⟩

/-- On any involution lattice, `x ↦ 1 - pl (inv x)` is a general belief function if and only if
`pl` is a general plausibility function. -/
theorem isGeneralBelief_one_sub_inv_iff {L : Type*} [InvolutionLattice L] (pl : L → ℝ) :
    IsGeneralBelief (fun x ↦ 1 - pl (InvolutionLattice.inv x)) ↔ IsGeneralPlausibility pl :=
  ⟨fun h ↦ by simpa [InvolutionLattice.inv_inv] using h.dual_plausibility, fun h ↦ h.dual_belief⟩

/-- On any bounded involution lattice (in particular any `InvolutionLattice.DeMorganAlgebra`),
the dual `x ↦ 1 - f (inv x)` of a belief function is a plausibility function. -/
theorem IsBelief.dual_plausibility {L : Type*} [BoundedInvolutionLattice L] {f : L → ℝ}
    (hf : IsBelief f) :
    IsPlausibility (fun x ↦ 1 - f (InvolutionLattice.inv x)) :=
  ⟨hf.isGeneralBelief.dual_plausibility, by simp [hf.map_top], by simp [hf.map_bot]⟩

/-- On any bounded involution lattice (in particular any `InvolutionLattice.DeMorganAlgebra`),
the dual `x ↦ 1 - pl (inv x)` of a plausibility function is a belief function. -/
theorem IsPlausibility.dual_belief {L : Type*} [BoundedInvolutionLattice L] {pl : L → ℝ}
    (hpl : IsPlausibility pl) :
    IsBelief (fun x ↦ 1 - pl (InvolutionLattice.inv x)) :=
  ⟨hpl.isGeneralPlausibility.dual_belief, by simp [hpl.map_top], by simp [hpl.map_bot]⟩

/-- On any bounded involution lattice (including `InvolutionLattice.DeMorganAlgebra`),
`x ↦ 1 - f (inv x)` is a plausibility function if and only if `f` is a belief function. -/
theorem isPlausibility_one_sub_inv_iff {L : Type*} [BoundedInvolutionLattice L] (f : L → ℝ) :
    IsPlausibility (fun x ↦ 1 - f (InvolutionLattice.inv x)) ↔ IsBelief f :=
  ⟨fun h ↦ by simpa [InvolutionLattice.inv_inv] using h.dual_belief, fun h ↦ h.dual_plausibility⟩

/-- On any bounded involution lattice (including `InvolutionLattice.DeMorganAlgebra`),
`x ↦ 1 - pl (inv x)` is a belief function if and only if `pl` is a plausibility function. -/
theorem isBelief_one_sub_inv_iff {L : Type*} [BoundedInvolutionLattice L] (pl : L → ℝ) :
    IsBelief (fun x ↦ 1 - pl (InvolutionLattice.inv x)) ↔ IsPlausibility pl :=
  ⟨fun h ↦ by simpa [InvolutionLattice.inv_inv] using h.dual_plausibility, fun h ↦ h.dual_belief⟩

end Duality

section DistributivityAndAlternatingBounds

open Finset

private lemma sup'_inf_right {L : Type*} [DistribLattice L] {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (a : ι → L) (r : L) :
    s.sup' hs a ⊓ r = s.sup' hs (fun i ↦ a i ⊓ r) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s' hi hs' ih => rw [Finset.sup'_cons hs', Finset.sup'_cons hs', inf_sup_right, ih]

private lemma finset_univ_sup'_snoc {L : Type*} [Lattice L] {n : ℕ} (hn : 0 < n)
    (a : Fin n → L) (r : L) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.succ_pos n)))
        (Fin.snoc a r) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a ⊔ r := by
  refine le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ Fin.lastCases (by simp)
      (fun j ↦ by simpa using le_sup_of_le_left (Finset.le_sup' a (Finset.mem_univ j))) i)
    (sup_le (Finset.sup'_le _ _ fun j _ ↦ by
        simpa using Finset.le_sup' (Fin.snoc a r) (Finset.mem_univ j.castSucc))
      (by simpa using Finset.le_sup' (Fin.snoc a r) (Finset.mem_univ (Fin.last n))))

/-- Algebraic inclusion–exclusion equality for `Order.altInfSum` of a modular function on a
distributive lattice. -/
theorem altInfSum_eq_sup'_of_modular {L : Type*} [DistribLattice L] {p : L → ℝ}
    (hmod : ∀ x y : L, p (x ⊔ y) + p (x ⊓ y) = p x + p y) :
    ∀ {n : ℕ} (hn : 0 < n) (a : Fin n → L),
      altInfSum p a =
        p (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a)
  | 0, hn, _ => absurd hn (Nat.lt_irrefl 0)
  | 1, _, a => by rw [altInfSum_one]; simp
  | n + 2, _, a => by
    let a' : Fin (n + 1) → L := fun i ↦ a i.castSucc
    let r : L := a (Fin.last (n + 1))
    have ha : a = Fin.snoc a' r := by
      ext i; exact Fin.lastCases (by simp [r]) (fun j ↦ by simp [a']) i
    rw [ha, altInfSum_snoc,
      altInfSum_eq_sup'_of_modular hmod (Nat.succ_pos n) a',
      altInfSum_eq_sup'_of_modular hmod (Nat.succ_pos n) (fun i ↦ a' i ⊓ r),
      finset_univ_sup'_snoc (Nat.succ_pos n) a' r,
      ← sup'_inf_right Finset.univ
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.succ_pos n))) a' r]
    linarith [hmod (Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.succ_pos n))) a') r]

/-- Algebraic inclusion–exclusion equality for `Order.altSupSum` of a modular function on a
distributive lattice. -/
theorem altSupSum_eq_inf'_of_modular {L : Type*} [DistribLattice L] {p : L → ℝ}
    (hmod : ∀ x y : L, p (x ⊔ y) + p (x ⊓ y) = p x + p y) {n : ℕ} (hn : 0 < n)
    (a : Fin n → L) :
    altSupSum p a =
      p (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a) := by
  have hmodDual : ∀ x y : Lᵒᵈ,
      p (OrderDual.ofDual (x ⊔ y)) + p (OrderDual.ofDual (x ⊓ y)) =
        p (OrderDual.ofDual x) + p (OrderDual.ofDual y) := fun x y ↦ by
    have hsup : OrderDual.ofDual (x ⊔ y) = OrderDual.ofDual x ⊓ OrderDual.ofDual y := rfl
    have hinf : OrderDual.ofDual (x ⊓ y) = OrderDual.ofDual x ⊔ OrderDual.ofDual y := rfl
    rw [hsup, hinf]; linarith [hmod (OrderDual.ofDual x) (OrderDual.ofDual y)]
  exact altInfSum_eq_sup'_of_modular hmodDual hn (fun i ↦ OrderDual.toDual (a i))

/-- On a distributive lattice, every modular valuation satisfies exact inclusion–exclusion for both
`Order.altInfSum` and `Order.altSupSum`. -/
theorem IsModularValuation.inclExcl_eq {L : Type*} [DistribLattice L] {p : L → ℝ}
    (hp : IsModularValuation p) {n : ℕ} (hn : 0 < n) (a : Fin n → L) :
    altInfSum p a =
        p (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a) ∧
      altSupSum p a =
        p (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a) :=
  ⟨altInfSum_eq_sup'_of_modular hp.map_sup_add_map_inf hn a,
    altSupSum_eq_inf'_of_modular hp.map_sup_add_map_inf hn a⟩

/-- On a distributive lattice, every modular valuation is a general belief function. -/
theorem IsModularValuation.isGeneralBelief {L : Type*} [DistribLattice L] {p : L → ℝ}
    (hp : IsModularValuation p) : IsGeneralBelief p :=
  ⟨hp.1, hp.monotone, fun _ hk _ a ↦ le_of_eq (hp.inclExcl_eq hk a).1⟩

/-- On a distributive lattice, every modular valuation is a general plausibility function. -/
theorem IsModularValuation.isGeneralPlausibility {L : Type*} [DistribLattice L] {p : L → ℝ}
    (hp : IsModularValuation p) : IsGeneralPlausibility p :=
  ⟨hp.1, hp.monotone, fun _ hk _ a ↦ le_of_eq (hp.inclExcl_eq hk a).2.symm⟩

/-- On a bounded distributive lattice, every modular valuation vanishing at `⊥` and equal to `1` at
`⊤` is a belief function. -/
theorem IsModularValuation.isBelief {L : Type*} [DistribLattice L] [BoundedOrder L] {p : L → ℝ}
    (hp : IsModularValuation p) (hp0 : p ⊥ = 0) (hp1 : p ⊤ = 1) : IsBelief p :=
  ⟨hp.isGeneralBelief, hp0, hp1⟩

/-- On a bounded distributive lattice, every modular valuation vanishing at `⊥` and equal to `1` at
`⊤` is a plausibility function. -/
theorem IsModularValuation.isPlausibility {L : Type*} [DistribLattice L] [BoundedOrder L]
    {p : L → ℝ} (hp : IsModularValuation p) (hp0 : p ⊥ = 0) (hp1 : p ⊤ = 1) :
    IsPlausibility p :=
  ⟨hp.isGeneralPlausibility, hp0, hp1⟩

/-- Updating a single coordinate of `a : Fin n → L` upwards increases `Order.altInfSum f`, under
`Monotone f` and `Order.IsKMonotone n f`. -/
theorem altInfSum_mono_coord {L : Type*} [Lattice L] {n : ℕ} {f : L → ℝ}
    (hf_mono : Monotone f) (hf_k : IsKMonotone n f) (a : Fin n → L) (j : Fin n) {y : L}
    (hy : a j ≤ y) :
    altInfSum f a ≤ altInfSum f (Function.update a j y) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    cases m with
    | zero => fin_cases j; rw [altInfSum_one, altInfSum_one]; simpa using hf_mono hy
    | succ m' =>
      let e : Fin (m' + 2) ≃ Fin (m' + 2) := Equiv.swap j (Fin.last (m' + 1))
      have he_last : e (Fin.last (m' + 1)) = j := Equiv.swap_apply_right _ _
      rw [← altInfSum_comp_equiv f a e, ← altInfSum_comp_equiv f (Function.update a j y) e]
      let c : Fin (m' + 1) → L := fun i ↦ (a ∘ e) i.castSucc
      have h1 : a ∘ e = Fin.snoc c (a j) := by
        ext i; refine Fin.lastCases (by simp [he_last]) (fun k ↦ by simp [c]) i
      have h2 : Function.update a j y ∘ e = Fin.snoc c y := by
        ext i; refine Fin.lastCases (by simp [he_last]) (fun k ↦ ?_) i
        have hne : e k.castSucc ≠ j := by
          intro h
          have hk : k.castSucc = e.symm j := (Equiv.eq_symm_apply e).mpr h
          have hsym : e.symm j = Fin.last (m' + 1) := by
            rw [Equiv.symm_swap]; exact Equiv.swap_apply_left _ _
          rw [hsym] at hk; exact (Fin.castSucc_lt_last k).ne hk
        simp [c, Function.update_of_ne hne]
      rw [h1, h2, altInfSum_snoc, altInfSum_snoc]
      have hinf_eq : (fun i ↦ c i ⊓ a j) = (fun i ↦ (c i ⊓ y) ⊓ a j) := by
        ext i; rw [inf_assoc, inf_eq_right.mpr hy]
      have hsnoc_le : altInfSum f (Fin.snoc (fun i ↦ c i ⊓ y) (a j)) ≤ f y := by
        refine (hf_k (Nat.succ_pos (m' + 1)) _).trans (hf_mono (Finset.sup'_le _ _ fun i _ ↦ ?_))
        exact Fin.lastCases (by simpa using hy) (fun _ ↦ by simp) i
      rw [altInfSum_snoc, ← hinf_eq] at hsnoc_le
      linarith

/-- Pointwise monotonicity of `Order.altInfSum f` under `Monotone f` and `Order.IsKMonotone n f`.
-/
theorem altInfSum_mono {L : Type*} [Lattice L] {n : ℕ} {f : L → ℝ}
    (hf_mono : Monotone f) (hf_k : IsKMonotone n f) {a b : Fin n → L} (hab : ∀ i, a i ≤ b i) :
    altInfSum f a ≤ altInfSum f b := by
  let mix : ℕ → Fin n → L := fun m i ↦ if (i : ℕ) < m then b i else a i
  have hstep : ∀ m < n, altInfSum f (mix m) ≤ altInfSum f (mix (m + 1)) := fun m hm ↦ by
    let j : Fin n := ⟨m, hm⟩
    have hupd : mix (m + 1) = Function.update (mix m) j (b j) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [mix, j]
      · have hne : (i : ℕ) ≠ m := fun h ↦ hij (Fin.ext h)
        have hlt : ((i : ℕ) < m + 1) ↔ ((i : ℕ) < m) := by omega
        simp [mix, Function.update_of_ne hij, hlt]
    rw [hupd]
    exact altInfSum_mono_coord hf_mono hf_k (mix m) j (by simpa [mix, j] using hab j)
  have hchain : ∀ m ≤ n, altInfSum f (mix 0) ≤ altInfSum f (mix m) := fun m hm ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m' ih => exact (ih (Nat.le_of_succ_le hm)).trans (hstep m' hm)
  have h0 : mix 0 = a := by ext i; simp [mix]
  have hn : mix n = b := by ext i; simp [mix, i.isLt]
  simpa [h0, hn] using hchain n le_rfl

/-- Nonnegativity of `Order.altInfSum f` for nonnegative monotone functions satisfying
`Order.IsKMonotone k f` for all `1 ≤ k < n`. -/
theorem altInfSum_nonneg {L : Type*} [Lattice L] {f : L → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_mono : Monotone f) :
    ∀ {n : ℕ}, (∀ k, 1 ≤ k → k < n → IsKMonotone k f) → ∀ a : Fin n → L,
      0 ≤ altInfSum f a
  | 0, _, a => by simp
  | 1, _, a => by rw [altInfSum_one]; exact hf_nonneg (a 0)
  | n + 2, hf_k, a => by
    let a' : Fin (n + 1) → L := fun i ↦ a i.castSucc
    let r : L := a (Fin.last (n + 1))
    have ha : a = Fin.snoc a' r := by
      ext i; exact Fin.lastCases (by simp [r]) (fun j ↦ by simp [a']) i
    have h1 : 0 ≤ altInfSum f a' :=
      altInfSum_nonneg hf_nonneg hf_mono (fun k hk1 hkn ↦ hf_k k hk1 (Nat.lt_succ_of_lt hkn)) a'
    have h2 : altInfSum f (fun i ↦ a' i ⊓ r) ≤ f r :=
      (hf_k (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) (Nat.lt_succ_self (n + 1))
        (Nat.succ_pos n) (fun i ↦ a' i ⊓ r)).trans
        (hf_mono (Finset.sup'_le _ _ fun _ _ ↦ inf_le_right))
    rw [ha, altInfSum_snoc]
    linarith

lemma altInfSum_le_one {L : Type*} [Lattice L] {n : ℕ} (hn : 1 ≤ n) {f : L → ℝ}
    (hf_le_one : ∀ x, f x ≤ 1) (hf_k : IsKMonotone n f) (a : Fin n → L) :
    altInfSum f a ≤ 1 := (hf_k hn a).trans (hf_le_one _)

lemma altInfSum_inf_le {L : Type*} [Lattice L] {n : ℕ} {f : L → ℝ}
    (hf_mono : Monotone f) (hf_k : IsKMonotone n f) (a : Fin n → L) (q : L) :
    altInfSum f (fun i ↦ a i ⊓ q) ≤ altInfSum f a :=
  altInfSum_mono hf_mono hf_k fun _ ↦ inf_le_left

/-- Combined unit-interval bounds and meet-relativization inequality for `Order.altInfSum` on any
lattice (in particular any distributive lattice) when `1 ≤ n` and `f` is `k`-monotone for
`1 ≤ k ≤ n`. -/
theorem altInfSum_bounds_and_inf_le {L : Type*} [Lattice L] {n : ℕ} (hn : 1 ≤ n)
    {f : L → ℝ} (hf_icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k ≤ n → IsKMonotone k f) (a : Fin n → L) (q : L) :
    0 ≤ altInfSum f a ∧ altInfSum f a ≤ 1 ∧
      altInfSum f (fun i ↦ a i ⊓ q) ≤ altInfSum f a :=
  ⟨altInfSum_nonneg (fun x ↦ (hf_icc x).1) hf_mono (fun k hk1 hkn ↦ hf_k k hk1 hkn.le) a,
    altInfSum_le_one hn (fun x ↦ (hf_icc x).2) (hf_k n hn le_rfl) a,
    altInfSum_inf_le hf_mono (hf_k n hn le_rfl) a q⟩

lemma altSupSum_mono {L : Type*} [Lattice L] {n : ℕ} {f : L → ℝ}
    (hf_mono : Monotone f) (hf_k : IsKAlternating n f) {a b : Fin n → L} (hab : ∀ i, a i ≤ b i) :
    altSupSum f a ≤ altSupSum f b := by
  cases n with
  | zero => simp
  | succ m =>
    have hf_mono' : Monotone (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x)) :=
      (monotone_dualCompl_iff f).mpr hf_mono
    have h := altInfSum_mono hf_mono' ((isKMonotone_dualCompl_iff (m + 1) f).mpr hf_k)
      (a := fun i ↦ OrderDual.toDual (b i)) (b := fun i ↦ OrderDual.toDual (a i))
      (fun i ↦ hab i)
    rw [altInfSum_one_sub_dual (Nat.succ_pos m), altInfSum_one_sub_dual (Nat.succ_pos m)] at h
    change 1 - altSupSum f b ≤ 1 - altSupSum f a at h
    linarith

lemma altSupSum_nonneg {L : Type*} [Lattice L] {n : ℕ} (hn : 1 ≤ n) {f : L → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_k : IsKAlternating n f) (a : Fin n → L) :
    0 ≤ altSupSum f a := (hf_nonneg _).trans (hf_k hn a)

lemma altSupSum_le_one {L : Type*} [Lattice L] {n : ℕ} (hn : 1 ≤ n) {f : L → ℝ}
    (hf_le_one : ∀ x, f x ≤ 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k < n → IsKAlternating k f) (a : Fin n → L) :
    altSupSum f a ≤ 1 := by
  have h1 : 0 ≤ altInfSum (fun x : Lᵒᵈ ↦ 1 - f (OrderDual.ofDual x))
      (fun i ↦ OrderDual.toDual (a i)) := by
    refine altInfSum_nonneg (fun x ↦ by linarith [hf_le_one (OrderDual.ofDual x)])
      ((monotone_dualCompl_iff f).mpr hf_mono)
      (fun k hk1 hkn ↦ (isKMonotone_dualCompl_iff k f).mpr (hf_k k hk1 hkn)) _
  rw [altInfSum_one_sub_dual hn] at h1
  change 0 ≤ 1 - altSupSum f a at h1
  linarith

lemma altSupSum_le_sup {L : Type*} [Lattice L] {n : ℕ} {f : L → ℝ}
    (hf_mono : Monotone f) (hf_k : IsKAlternating n f) (a : Fin n → L) (q : L) :
    altSupSum f a ≤ altSupSum f (fun i ↦ a i ⊔ q) :=
  altSupSum_mono hf_mono hf_k fun _ ↦ le_sup_left

/-- Combined unit-interval bounds and join-relativization inequality for `Order.altSupSum` on any
lattice (in particular any distributive lattice) when `1 ≤ n` and `f` is `k`-alternating for
`1 ≤ k ≤ n`. -/
theorem altSupSum_bounds_and_le_sup {L : Type*} [Lattice L] {n : ℕ} (hn : 1 ≤ n)
    {f : L → ℝ} (hf_icc : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_mono : Monotone f)
    (hf_k : ∀ k, 1 ≤ k → k ≤ n → IsKAlternating k f) (a : Fin n → L) (q : L) :
    0 ≤ altSupSum f a ∧ altSupSum f a ≤ 1 ∧
      altSupSum f a ≤ altSupSum f (fun i ↦ a i ⊔ q) :=
  ⟨altSupSum_nonneg hn (fun x ↦ (hf_icc x).1) (hf_k n hn le_rfl) a,
    altSupSum_le_one hn (fun x ↦ (hf_icc x).2) hf_mono (fun k hk1 hkn ↦ hf_k k hk1 hkn.le) a,
    altSupSum_le_sup hf_mono (hf_k n hn le_rfl) a q⟩

end DistributivityAndAlternatingBounds

section SeparatingWitnesses

open Finset

private def diamondVacuousBel : DeMorganDiamond → ℝ
  | ⟨true, true⟩ => 1
  | _ => 0

private lemma diamondVacuousBel_eq_one_iff (x : DeMorganDiamond) :
    diamondVacuousBel x = 1 ↔ x = ⟨true, true⟩ := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> norm_num [diamondVacuousBel]

private lemma diamondVacuousBel_eq_zero_iff (x : DeMorganDiamond) :
    diamondVacuousBel x = 0 ↔ x ≠ ⟨true, true⟩ := by
  rcases x with ⟨a, b⟩; cases a <;> cases b <;> norm_num [diamondVacuousBel]

private lemma diamondVacuousBel_isBelief : IsBelief diamondVacuousBel := by
  refine ⟨⟨fun x ↦ ?_, fun x y hxy ↦ ?_, fun k _ hk a ↦ ?_⟩, rfl, rfl⟩
  · rcases x with ⟨a, b⟩; cases a <;> cases b <;> norm_num [diamondVacuousBel]
  · rcases x with ⟨x₁, y₁⟩; rcases y with ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
      first | exact absurd hxy (by decide) | norm_num [diamondVacuousBel]
  · classical
    change altInfSum diamondVacuousBel a ≤
      diamondVacuousBel (Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a)
    let S := Finset.univ.filter (fun i : Fin k ↦ a i = ⟨true, true⟩)
    rcases S.eq_empty_or_nonempty with hS | ⟨i₀, hi₀⟩
    · have hzero : altInfSum diamondVacuousBel a = 0 := by
        rw [altInfSum_def]
        refine Finset.sum_eq_zero fun J _ ↦ ?_
        have hne : J.1.inf' J.2 a ≠ ⟨true, true⟩ := by
          obtain ⟨j, hj⟩ := J.2; intro htop
          have htopj : a j = ⟨true, true⟩ := le_antisymm le_top (htop ▸ Finset.inf'_le a hj)
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, htopj⟩
          rw [hS] at hjS; simp at hjS
        rw [(diamondVacuousBel_eq_zero_iff _).mpr hne, mul_zero]
      rw [hzero]
      rcases Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a
        with ⟨x, y⟩
      cases x <;> cases y <;> norm_num [diamondVacuousBel]
    · have hS : S.Nonempty := ⟨i₀, hi₀⟩
      have ha₀ : a i₀ = ⟨true, true⟩ := (Finset.mem_filter.mp hi₀).2
      have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)) a =
          ⟨true, true⟩ := le_antisymm le_top (ha₀ ▸ Finset.le_sup' a (Finset.mem_univ i₀))
      rw [hsup, (diamondVacuousBel_eq_one_iff _).mpr rfl, altInfSum_def]
      have hsub_eq : ∀ J : {J : Finset (Fin k) // J.Nonempty},
          (-1 : ℝ) ^ (J.1.card + 1) * diamondVacuousBel (J.1.inf' J.2 a) =
            if J.1 ⊆ S then (-1 : ℝ) ^ (J.1.card + 1) else 0 := fun J ↦ by
        by_cases hJS : J.1 ⊆ S
        · have hinf : J.1.inf' J.2 a = ⟨true, true⟩ :=
            le_antisymm le_top (Finset.le_inf' J.2 _ fun j hj ↦ by
              rw [(Finset.mem_filter.mp (hJS hj)).2])
          simp [hJS, (diamondVacuousBel_eq_one_iff _).mpr hinf]
        · have hne : J.1.inf' J.2 a ≠ ⟨true, true⟩ := by
            rw [Finset.subset_iff] at hJS; push Not at hJS
            obtain ⟨j, hj, hjS⟩ := hJS; intro htop
            have htopj : a j = ⟨true, true⟩ := le_antisymm le_top (htop ▸ Finset.inf'_le a hj)
            exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, htopj⟩)
          simp [hJS, (diamondVacuousBel_eq_zero_iff _).mpr hne]
      simp_rw [hsub_eq]
      have hsum : (∑ J : {J : Finset (Fin k) // J.Nonempty},
            if J.1 ⊆ S then (-1 : ℝ) ^ (J.1.card + 1) else 0) =
          ∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun J _ ↦ J.1)
          (fun J hJ ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.mem_filter.mp hJ).2, J.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun K hK ↦ ⟨⟨K, (Finset.mem_filter.mp hK).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, sum_neg_one_pow_add_one_powerset_filter hS]

/-- Separating witness on `DeMorganDiamond`: there exists a belief function that is not a
modular valuation, and whose De Morgan dual plausibility function strictly exceeds it at an atom. -/
theorem exists_isBelief_not_isModularValuation_deMorganDiamond :
    ∃ bel : DeMorganDiamond → ℝ,
      IsBelief bel ∧ ¬ IsModularValuation bel ∧
        IsPlausibility (fun x ↦ 1 - bel (InvolutionLattice.inv x)) ∧
        bel ⟨true, false⟩ < 1 - bel (InvolutionLattice.inv ⟨true, false⟩) := by
  refine ⟨diamondVacuousBel, diamondVacuousBel_isBelief, ?_,
    diamondVacuousBel_isBelief.dual_plausibility, ?_⟩
  · intro hmod
    have h := hmod.map_sup_add_map_inf ⟨true, false⟩ ⟨false, true⟩
    have hsup : (⟨true, false⟩ : DeMorganDiamond) ⊔ ⟨false, true⟩ = ⟨true, true⟩ := rfl
    have hinf : (⟨true, false⟩ : DeMorganDiamond) ⊓ ⟨false, true⟩ = ⟨false, false⟩ := rfl
    rw [hsup, hinf] at h; norm_num [diamondVacuousBel] at h
  · have hinv : InvolutionLattice.inv (⟨true, false⟩ : DeMorganDiamond) = ⟨true, false⟩ := rfl
    rw [hinv]; norm_num [diamondVacuousBel]

/-- Separating witness on `Bool`: a general belief function that fails to be a belief function
because it is nonzero at `⊥`. -/
theorem exists_isGeneralBelief_not_isBelief_bool :
    ∃ bel : Bool → ℝ, IsGeneralBelief bel ∧ ¬ IsBelief bel := by
  let f : Bool → ℝ := fun b ↦ if b then 1 else 1 / 2
  refine ⟨f, ⟨fun b ↦ ?_, fun a b hab ↦ ?_, fun k _ hk a ↦ ?_⟩, ?_⟩
  · cases b <;> norm_num [f]
  · cases a <;> cases b <;> first | exact absurd hab (by decide) | norm_num [f]
  · exact le_of_eq (altInfSum_eq_sup'_of_modular (fun x y : Bool ↦ by
      rcases le_total x y with h | h
      · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
      · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]) hk a)
  · intro hbel; have h0 := hbel.map_bot; norm_num [f] at h0

/-- Separating witness on `DeMorganDiamond`: monotonicity into `[0, 1]` does not imply
`2`-monotonicity (or being a general belief function). -/
theorem exists_monotone_not_isKMonotone_two_deMorganDiamond :
    ∃ f : DeMorganDiamond → ℝ,
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ ¬ IsKMonotone 2 f ∧ ¬ IsGeneralBelief f := by
  let f : DeMorganDiamond → ℝ := fun
    | ⟨false, false⟩ => 0
    | ⟨true, false⟩ => 2 / 3
    | ⟨false, true⟩ => 2 / 3
    | ⟨true, true⟩ => 1
  have h2 : ¬ IsKMonotone 2 f := by
    rw [isKMonotone_two_iff]; push Not
    refine ⟨⟨true, false⟩, ⟨false, true⟩, ?_⟩
    have hsup : (⟨true, false⟩ : DeMorganDiamond) ⊔ ⟨false, true⟩ = ⟨true, true⟩ := rfl
    have hinf : (⟨true, false⟩ : DeMorganDiamond) ⊓ ⟨false, true⟩ = ⟨false, false⟩ := rfl
    rw [hsup, hinf]; norm_num [f]
  refine ⟨f, fun x ↦ ?_, fun x y hxy ↦ ?_, h2, fun hg ↦ h2 (hg.isKMonotone (by decide))⟩
  · rcases x with ⟨a, b⟩; cases a <;> cases b <;> norm_num [f]
  · rcases x with ⟨x₁, y₁⟩; rcases y with ⟨x₂, y₂⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;>
      first | exact absurd hxy (by decide) | norm_num [f]

/-- Separating witness on `Fin 3`: `k`-monotonicity for all `k` does not imply monotonicity. -/
theorem exists_forall_isKMonotone_not_monotone_fin3 :
    ∃ f : Fin 3 → ℝ,
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ k, IsKMonotone k f) ∧
        ¬ Monotone f ∧ ¬ IsGeneralBelief f := by
  let f : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hnot : ¬ Monotone f := by
    intro hm; have h01 := hm (by decide : (0 : Fin 3) ≤ 1); norm_num [f] at h01
  refine ⟨f, fun x ↦ ?_, fun k hk a ↦ ?_, hnot, fun hg ↦ hnot hg.monotone⟩
  · fin_cases x <;> norm_num [f]
  · exact le_of_eq (altInfSum_eq_sup'_of_modular (fun x y : Fin 3 ↦ by
      rcases le_total x y with h | h
      · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
      · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]) hk a)

/-- Separating witness on `Finset (Fin 3)`: `2`-monotonicity does not imply `3`-monotonicity. -/
theorem exists_isKMonotone_two_not_isKMonotone_three_finsetFin3 :
    ∃ f : Finset (Fin 3) → ℝ,
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧ Monotone f ∧ IsKMonotone 2 f ∧ ¬ IsKMonotone 3 f := by
  let f : Finset (Fin 3) → ℝ := fun s ↦ if s.card ≤ 1 then 0 else if s.card = 2 then 1 / 2 else 1
  refine ⟨f, fun s ↦ ?_, fun s t hst ↦ ?_, ?_, ?_⟩
  · have hc : s.card ≤ 3 := (Finset.card_le_univ s).trans_eq (Fintype.card_fin 3)
    dsimp [f]; split_ifs <;> norm_num
  · have hcard : s.card ≤ t.card := Finset.card_le_card hst
    have htc : t.card ≤ 3 := (Finset.card_le_univ t).trans_eq (Fintype.card_fin 3)
    dsimp [f]; split_ifs <;> norm_num <;> omega
  · rw [isKMonotone_two_iff]
    intro s t
    have hcard : (s ∪ t).card + (s ∩ t).card = s.card + t.card :=
      Finset.card_union_add_card_inter s t
    have hsu : (s ∪ t).card ≤ 3 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    have hsi : (s ∩ t).card ≤ s.card := Finset.card_le_card Finset.inter_subset_left
    have hti : (s ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
    have hsle : s.card ≤ (s ∪ t).card := Finset.card_le_card Finset.subset_union_left
    have htle : t.card ≤ (s ∪ t).card := Finset.card_le_card Finset.subset_union_right
    dsimp [f]; split_ifs <;> norm_num <;> omega
  · intro h3
    let a : Fin 3 → Finset (Fin 3) := ![{0, 1}, {1, 2}, {0, 2}]
    have hineq := h3 (by decide : 0 < 3) a
    change altInfSum f a ≤ f (Finset.univ.sup' _ a) at hineq
    have hsup : Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by decide : 0 < 3))) a =
        {0, 1, 2} := by decide
    have halt : altInfSum f a = 3 / 2 := by
      have ha : a = Fin.snoc ![{0, 1}, {1, 2}] {0, 2} := by ext i; fin_cases i <;> rfl
      rw [ha, altInfSum_snoc, altInfSum_two]
      have hsub : altInfSum f (fun i : Fin 2 ↦ ![{0, 1}, {1, 2}] i ⊓ {0, 2}) = 0 := by
        rw [altInfSum_two]
        have h0 : (({0, 1} : Finset (Fin 3)) ⊓ {0, 2}).card = 1 := by decide
        have h1 : (({1, 2} : Finset (Fin 3)) ⊓ {0, 2}).card = 1 := by decide
        have h01 : ((({0, 1} : Finset (Fin 3)) ⊓ {0, 2}) ⊓
            (({1, 2} : Finset (Fin 3)) ⊓ {0, 2})).card = 0 := by decide
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f, h0, h1, h01]; norm_num
      have h01 : (({0, 1} : Finset (Fin 3)) ⊓ {1, 2}).card = 1 := by decide
      have hc0 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
      have hc1 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
      have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
      rw [hsub]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, f, h01, hc0, hc1, hc2]
      norm_num
    have hc3 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
    rw [halt, hsup] at hineq
    simp only [f, hc3] at hineq
    norm_num at hineq

end SeparatingWitnesses

end Order
