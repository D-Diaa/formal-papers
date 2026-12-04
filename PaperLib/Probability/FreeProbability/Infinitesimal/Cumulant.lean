module

public import PaperLib.Probability.FreeProbability.Even
public import PaperLib.Probability.FreeProbability.Infinitesimal.Basic
public import TauCeti.Probability.FreeProbability.Cumulant.Star
import TauCeti.Algebra.Star.BigOperators

/-!
# Infinitesimal Free Cumulants, Février–Nica Characterization, and Infinitesimal Series

The theory of infinitesimal free cumulants following Février–Nica (2010), Belinschi–Shlyakhtenko
(2012), and Tseng's dual-number bridge (2022).

Given a pair of functionals `(φ, φ')` on a monoid or algebra `A` taking values in a commutative
ring `R`, we develop:

1. **Differential / Leibniz partition evaluation (`∂ f_π`)**: `infPartitionEval f f' π` evaluates
   the discrete derivation `∑ V ∈ π.parts, f' V * ∏ B ∈ π.parts.erase V, f B`, identified via
   `infPartitionEval_eq_snd_prod` with the infinitesimal (`snd`) component of a product of
   `DualNumber R` values, together with the infinitesimal block moment `infPartitionMoment`.
2. **Infinitesimal free cumulants (`κ'_s`) and `∂ κ_π`**: `infFreeCumulant φ φ' a s` defined by
   Möbius inversion on `NC(s)` and `infPartitionCumulant φ φ' a π = ∂ κ_π(a)`, bridged to ordinary
   `TauCeti.freeCumulant` and `TauCeti.partitionCumulant` via `dualFunctionalPair` and
   `dualMatrixFunctional`. This immediately yields low-order formulas, multilinearity, scalar
   invariance, increasing relabelling, the infinitesimal moment–cumulant formula, and uniqueness.
3. **Products as arguments, adjoint reversal, and Février–Nica characterization**:
   `infFreeCumulant_fiberProd` and `infFreeCumulant_mul_pair_eq_sum` for products as arguments,
   `infFreeCumulant_star_comp_rev` and `isSelfAdjoint_infFreeCumulant_const` for adjoints, the
   Février–Nica equivalence `isInfinitesimalFree_iff_freeCumulant_eq_zero` characterizing
   infinitesimal free independence by the simultaneous vanishing of mixed ordinary and infinitesimal
   free cumulants, and additivity on infinitesimally free families.
4. **Infinitesimal formal series and infinitesimal elements**: the infinitesimal `R`-series
   `infRSeries` and reciprocal Cauchy series `infCauchyRecipSeries`, the identity
   `infFreeCumulant_const_eq_apply_pow` (`κ'_s(a, …, a) = φ' (a ^ #s)`) and
   `infCauchyRecipSeries_eq` (`g(z) = z ^ 2 * r(z)`) for infinitesimal elements, vanishing of mixed
   infinitesimal moments along non-unital subalgebras in `ker φ` and along infinitesimally free
   infinitesimal elements, and non-vacuity witnesses on `DualNumber ℚ` and `Polynomial ℚ`.

## Main declarations

* `PaperLib.ProbabilityTheory.infPartitionEval`,
  `PaperLib.ProbabilityTheory.infPartitionEval_eq_snd_prod`,
  `PaperLib.ProbabilityTheory.infPartitionMoment`,
  `PaperLib.ProbabilityTheory.snd_partitionMoment_dualFunctionalPair`: Leibniz partition evaluation
  and infinitesimal block moments.
* `PaperLib.ProbabilityTheory.infFreeCumulant`, `PaperLib.ProbabilityTheory.infPartitionCumulant`,
  `PaperLib.ProbabilityTheory.fst_freeCumulant_dualFunctionalPair`,
  `PaperLib.ProbabilityTheory.snd_freeCumulant_dualFunctionalPair`,
  `PaperLib.ProbabilityTheory.snd_partitionCumulant_dualFunctionalPair`: infinitesimal free
  cumulants and their dual-number bridge to `TauCeti.freeCumulant`.
* `PaperLib.ProbabilityTheory.apply'_prod_eq_sum_infPartitionCumulant`,
  `PaperLib.ProbabilityTheory.apply'_pow_card_eq_sum_infPartitionCumulant`,
  `PaperLib.ProbabilityTheory.infFreeCumulant_eq_of_forall_apply'_prod_eq_sum`: infinitesimal
  moment–cumulant formula and uniqueness.
* `PaperLib.ProbabilityTheory.infFreeCumulant_fiberProd`,
  `PaperLib.ProbabilityTheory.infFreeCumulant_mul_pair_eq_sum`,
  `PaperLib.ProbabilityTheory.infFreeCumulant_star_comp_rev`,
  `PaperLib.ProbabilityTheory.isSelfAdjoint_infFreeCumulant_const`: products as arguments and
  adjoint reversal.
* `PaperLib.ProbabilityTheory.IsInfinitesimalFree.infFreeCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isInfinitesimalFree_of_freeCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.isInfinitesimalFree_iff_freeCumulant_eq_zero`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFree.infFreeCumulant_sum`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFree.infFreeCumulant_add`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFreeElements.infFreeCumulant_sum`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFreeElements.infFreeCumulant_add`: Février–Nica
  characterization and additivity of infinitesimal free cumulants.
* `PaperLib.ProbabilityTheory.infRSeries`, `PaperLib.ProbabilityTheory.infCauchyRecipSeries`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.infFreeCumulant_const_eq_apply_pow`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalElement.infCauchyRecipSeries_eq`,
  `PaperLib.ProbabilityTheory.IsInfinitesimalFree.apply'_prod_eq_zero_of_nonUnitalSubalgebra`,
  `IsInfinitesimalFree.apply'_prod_comp_eq_zero_of_isInfinitesimalElement`,
  `IsInfinitesimalFreeElements.apply'_prod_eq_zero_of_isInfinitesimalElement`:
  infinitesimal formal series and infinitesimal-element properties (all in
  `PaperLib.ProbabilityTheory`).
* `PaperLib.ProbabilityTheory.exists_infFreeCumulant_witness_dualNumber`,
  `PaperLib.ProbabilityTheory.exists_infFreeCumulant_const_ne_zero_polynomial`: non-vacuity
  witnesses.

## Source correspondence

* Février, Nica (2010), *Infinitesimal non-crossing cumulants and free probability of type B*
  (Theorem 1.2, Proposition 3.15); Belinschi, Shlyakhtenko (2012), *Free probability of type B:
  analytic interpretation and applications*; Tseng (2022), *Infinitesimal free probability and
  upper-triangular Toeplitz matrices*.
-/

public section

open Finset IncidenceAlgebra PowerSeries TauCeti

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Private dual-number and Möbius helpers -/

private theorem fst_prod_dualNumber {R β : Type*} [CommSemiring R] (t : Finset β)
    (g g' : β → R) :
    (∏ x ∈ t, (TrivSqZeroExt.inl (g x) + TrivSqZeroExt.inr (g' x) : DualNumber R)).fst =
      ∏ x ∈ t, g x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, TrivSqZeroExt.fst_mul, ih]
    simp

private theorem snd_prod_dualNumber {R β : Type*} [CommSemiring R] [DecidableEq β] (t : Finset β)
    (g g' : β → R) :
    (∏ x ∈ t, (TrivSqZeroExt.inl (g x) + TrivSqZeroExt.inr (g' x) : DualNumber R)).snd =
      ∑ x ∈ t, g' x * ∏ y ∈ t.erase x, g y := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, DualNumber.snd_mul, ih, fst_prod_dualNumber, sum_insert ha,
      erase_insert ha, mul_sum]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun x hx ↦ ?_
    have hxa : a ≠ x := fun h ↦ ha (h ▸ hx)
    rw [erase_insert_of_ne hxa, prod_insert (fun h ↦ ha (mem_of_mem_erase h)), mul_left_comm]

private theorem mu_dualNumber {R α : Type*} [CommRing R] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] (a b : α) :
    mu (DualNumber R) a b = TrivSqZeroExt.inl (mu R a b) := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst hab
      simp [TrivSqZeroExt.inl_one]
    · rw [mu_eq_neg_sum_Ico_of_ne hab, mu_eq_neg_sum_Ico_of_ne hab, TrivSqZeroExt.inl_neg]
      have hsum : (TrivSqZeroExt.inl (∑ x ∈ Ico a b, mu R a x) : DualNumber R) =
          ∑ x ∈ Ico a b, TrivSqZeroExt.inl (mu R a x) :=
        map_sum (TrivSqZeroExt.inlHom R R) (fun x ↦ mu R a x) (Ico a b)
      rw [hsum]
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      have h := mem_Ico.1 hx
      have hlt : #(Icc a x) < #(Icc a b) :=
        card_lt_card (Icc_ssubset_Icc_right (h.1.trans h.2.le) le_rfl h.2)
      exact ih #(Icc a x) (hn ▸ hlt) x rfl

private theorem star_mu {R α : Type*} [Ring R] [StarRing R] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] (a b : α) :
    star (mu R a b) = mu R a b := by
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
  | _ n ih =>
    by_cases hab : a = b
    · subst hab
      simp
    · rw [mu_eq_neg_sum_Ico_of_ne hab, star_neg, star_sum]
      congr 1
      refine sum_congr rfl fun x hx ↦ ?_
      have h := mem_Ico.1 hx
      have hlt : #(Icc a x) < #(Icc a b) :=
        card_lt_card (Icc_ssubset_Icc_right (h.1.trans h.2.le) le_rfl h.2)
      exact ih #(Icc a x) (hn ▸ hlt) x rfl

private theorem exists_mem_parts_erase_of_ne_top {α : Type*} [LinearOrder α] {s : Finset α}
    {π : NoncrossingPartition s} (hπ : π ≠ ⊤) {V : Finset α} (hV : V ∈ π.1.parts) :
    (π.1.parts.erase V).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : π.1.parts = {V} := by
    ext B
    simp only [mem_singleton]
    exact ⟨fun hB ↦ by_contra fun hBV ↦ by
      have : B ∈ π.1.parts.erase V := mem_erase.2 ⟨hBV, hB⟩
      rw [hemp] at this
      exact notMem_empty B this, fun hB ↦ hB ▸ hV⟩
  have hVs : V = s := by
    have hsup := π.1.sup_parts
    rw [hsub, sup_singleton] at hsup
    exact hsup
  exact hπ (Subtype.ext <| (Finpartition.eq_top_of_mem_parts (hVs ▸ hV)).trans
    NoncrossingPartition.coe_top.symm)

/-! ### Differential / Leibniz partition evaluation and infinitesimal block moments -/

section InfPartitionEval

variable {R α : Type*} [CommSemiring R] [DecidableEq α] {s : Finset α}

/-- Discrete Leibniz evaluation `∂ f_π = ∑_{V ∈ π} f'(V) ∏_{B ∈ π \ {V}} f(B)` of a pair of
block functions `(f, f')` along a finite partition `π` of `s`. -/
def infPartitionEval (f f' : Finset α → R) (π : Finpartition s) : R :=
  ∑ V ∈ π.parts, f' V * ∏ B ∈ π.parts.erase V, f B

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infPartitionEval`. -/
theorem infPartitionEval_def (f f' : Finset α → R) (π : Finpartition s) :
    infPartitionEval f f' π = ∑ V ∈ π.parts, f' V * ∏ B ∈ π.parts.erase V, f B := by
  rfl

@[simp]
theorem infPartitionEval_bot (f f' : Finset α → R) :
    infPartitionEval f f' (⊥ : Finpartition s) =
      ∑ i ∈ s, f' {i} * ∏ j ∈ s.erase i, f {j} := by
  rw [infPartitionEval_def, Finpartition.parts_bot, sum_map]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  congr 1
  have herase :
      (s.map ⟨singleton, singleton_injective⟩).erase {i} =
        (s.erase i).map ⟨singleton, singleton_injective⟩ := by
    ext B
    simp only [mem_erase, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hne, j, hj, rfl⟩
      exact ⟨j, ⟨fun h ↦ hne (h ▸ rfl), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hne, hj⟩, rfl⟩
      exact ⟨fun h ↦ hne (singleton_injective h), j, hj, rfl⟩
  rw [herase, prod_map]
  rfl

@[simp]
theorem infPartitionEval_top (f f' : Finset α → R) (hs : s.Nonempty) :
    infPartitionEval f f' (⊤ : Finpartition s) = f' s := by
  rw [infPartitionEval_def, Finpartition.parts_top hs.ne_empty, sum_singleton, erase_singleton,
    prod_empty, mul_one]

/-- The Leibniz partition evaluation `infPartitionEval f f' π` is the infinitesimal (`snd`)
component of the dual-number product `∏ B ∈ π.parts, (f B + f' B * ε)`. -/
theorem infPartitionEval_eq_snd_prod (f f' : Finset α → R) (π : Finpartition s) :
    (∏ B ∈ π.parts, (TrivSqZeroExt.inl (f B) + TrivSqZeroExt.inr (f' B) : DualNumber R)).snd =
      infPartitionEval f f' π :=
  snd_prod_dualNumber π.parts f f'

end InfPartitionEval

section InfPartitionMoment

variable {R A α : Type*} [CommSemiring R] [Monoid A] [LinearOrder α] {s : Finset α}

/-- The *infinitesimal block moment* `∂ φ_π(a)` of a finite partition `π` of `s` with respect to
`(φ, φ')`, obtained by applying the Leibniz rule across the parts of `π`. -/
def infPartitionMoment (φ φ' : A → R) (a : α → A) (π : Finpartition s) : R :=
  infPartitionEval (fun B ↦ φ (B.sort.map a).prod) (fun B ↦ φ' (B.sort.map a).prod) π

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infPartitionMoment`. -/
theorem infPartitionMoment_def (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    infPartitionMoment φ φ' a π =
      infPartitionEval (fun B ↦ φ (B.sort.map a).prod) (fun B ↦ φ' (B.sort.map a).prod) π := by
  rfl

/-- The infinitesimal block moment depends only on the letters of `a` at the positions of `s`. -/
theorem infPartitionMoment_congr (φ φ' : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : Finpartition s) : infPartitionMoment φ φ' a π = infPartitionMoment φ φ' b π := by
  rw [infPartitionMoment_def, infPartitionMoment_def, infPartitionEval_def, infPartitionEval_def]
  refine sum_congr rfl fun V hV ↦ ?_
  have hV' : (V.sort.map a).prod = (V.sort.map b).prod :=
    congrArg List.prod (List.map_congr_left fun x hx ↦ h (π.le hV ((mem_sort _).1 hx)))
  rw [hV']
  congr 1
  refine prod_congr rfl fun B hB ↦ ?_
  have hB' : (B.sort.map a).prod = (B.sort.map b).prod :=
    congrArg List.prod
      (List.map_congr_left fun x hx ↦ h (π.le (mem_of_mem_erase hB) ((mem_sort _).1 hx)))
  rw [hB']

@[simp]
theorem infPartitionMoment_const (φ φ' : A → R) (x : A) (π : Finpartition s) :
    infPartitionMoment φ φ' (fun _ ↦ x) π =
      infPartitionEval (fun B ↦ φ (x ^ #B)) (fun B ↦ φ' (x ^ #B)) π := by
  simp [infPartitionMoment_def, infPartitionEval_def, List.map_const', List.prod_replicate]

@[simp]
theorem infPartitionMoment_bot (φ φ' : A → R) (a : α → A) :
    infPartitionMoment φ φ' a (⊥ : Finpartition s) =
      ∑ i ∈ s, φ' (a i) * ∏ j ∈ s.erase i, φ (a j) := by
  simp [infPartitionMoment_def]

@[simp]
theorem infPartitionMoment_top (φ φ' : A → R) (a : α → A) (hs : s.Nonempty) :
    infPartitionMoment φ φ' a (⊤ : Finpartition s) = φ' (s.sort.map a).prod := by
  simp [infPartitionMoment_def, hs]

private def dualPairFun (φ φ' : A → R) (x : A) : DualNumber R :=
  TrivSqZeroExt.inl (φ x) + TrivSqZeroExt.inr (φ' x)

private theorem fst_partitionMoment_dualPairFun (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    (partitionMoment (dualPairFun φ φ') a π).fst = partitionMoment φ a π := by
  rw [partitionMoment_def, partitionMoment_def]
  exact fst_prod_dualNumber π.parts _ _

private theorem snd_partitionMoment_dualPairFun (φ φ' : A → R) (a : α → A) (π : Finpartition s) :
    (partitionMoment (dualPairFun φ φ') a π).snd = infPartitionMoment φ φ' a π := by
  rw [partitionMoment_def, infPartitionMoment_def]
  exact infPartitionEval_eq_snd_prod _ _ π

end InfPartitionMoment

section DualFunctionalPairMoment

variable {R A α : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [LinearOrder α]
  {s : Finset α}

private theorem coe_dualFunctionalPair (φ φ' : A →ₗ[R] R) :
    (dualFunctionalPair φ φ' : A → DualNumber R) = dualPairFun φ φ' :=
  funext fun a ↦ dualFunctionalPair_apply φ φ' a

/-- The primary (`fst`) component of the block moment for `dualFunctionalPair φ φ'` recovers the
ordinary block moment for `φ`. -/
theorem fst_partitionMoment_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : Finpartition s) :
    (partitionMoment (dualFunctionalPair φ φ') a π).fst = partitionMoment φ a π := by
  rw [coe_dualFunctionalPair]
  exact fst_partitionMoment_dualPairFun φ φ' a π

/-- The infinitesimal (`snd`) component of the block moment for `dualFunctionalPair φ φ'` is the
infinitesimal block moment `infPartitionMoment φ φ' a π`. -/
theorem snd_partitionMoment_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : Finpartition s) :
    (partitionMoment (dualFunctionalPair φ φ') a π).snd = infPartitionMoment φ φ' a π := by
  rw [coe_dualFunctionalPair]
  exact snd_partitionMoment_dualPairFun φ φ' a π

end DualFunctionalPairMoment

/-! ### Infinitesimal free cumulants and dual-number bridge -/

section InfFreeCumulant

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α] {s : Finset α}

/-- The *infinitesimal free cumulant* `κ'_s(a)` of a word `(a_i)_{i ∈ s}` with respect to `(φ, φ')`,
defined by Möbius inversion of the infinitesimal block moments on `NC(s)`:
`κ'_s(a) = ∑_{π ∈ NC(s)} μ(π, 1_s) ∂ φ_π(a)`. -/
def infFreeCumulant (φ φ' : A → R) (a : α → A) (s : Finset α) : R :=
  ∑ π : NoncrossingPartition s, mu R π ⊤ * infPartitionMoment φ φ' a π.1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infFreeCumulant`. -/
theorem infFreeCumulant_def (φ φ' : A → R) (a : α → A) (s : Finset α) :
    infFreeCumulant φ φ' a s =
      ∑ π : NoncrossingPartition s, mu R π ⊤ * infPartitionMoment φ φ' a π.1 := by
  rfl

/-- The *infinitesimal partition cumulant* `∂ κ_π(a)` of a noncrossing partition `π ∈ NC(s)`,
obtained by applying the Leibniz evaluation to `(κ_B(a), κ'_B(a))` over the blocks `B ∈ π`. -/
def infPartitionCumulant (φ φ' : A → R) (a : α → A) (π : NoncrossingPartition s) : R :=
  infPartitionEval (fun B ↦ freeCumulant φ a B) (fun B ↦ infFreeCumulant φ φ' a B) π.1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infPartitionCumulant`. -/
theorem infPartitionCumulant_def (φ φ' : A → R) (a : α → A) (π : NoncrossingPartition s) :
    infPartitionCumulant φ φ' a π =
      infPartitionEval (fun B ↦ freeCumulant φ a B) (fun B ↦ infFreeCumulant φ φ' a B) π.1 := by
  rfl

private theorem fst_freeCumulant_dualPairFun (φ φ' : A → R) (a : α → A) (s : Finset α) :
    (freeCumulant (dualPairFun φ φ') a s).fst = freeCumulant φ a s := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment, freeCumulant_eq_sum_mu_mul_partitionMoment,
    TrivSqZeroExt.fst_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [mu_dualNumber, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl,
    fst_partitionMoment_dualPairFun]

private theorem snd_freeCumulant_dualPairFun (φ φ' : A → R) (a : α → A) (s : Finset α) :
    (freeCumulant (dualPairFun φ φ') a s).snd = infFreeCumulant φ φ' a s := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment, infFreeCumulant_def, TrivSqZeroExt.snd_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [mu_dualNumber, DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul,
    add_zero, snd_partitionMoment_dualPairFun]

private theorem freeCumulant_dualPairFun_eq (φ φ' : A → R) (a : α → A) (s : Finset α) :
    freeCumulant (dualPairFun φ φ') a s =
      TrivSqZeroExt.inl (freeCumulant φ a s) + TrivSqZeroExt.inr (infFreeCumulant φ φ' a s) := by
  ext
  · simp [fst_freeCumulant_dualPairFun]
  · simp [snd_freeCumulant_dualPairFun]

private theorem fst_partitionCumulant_dualPairFun (φ φ' : A → R) (a : α → A)
    (π : NoncrossingPartition s) :
    (partitionCumulant (dualPairFun φ φ') a π).fst = partitionCumulant φ a π := by
  rw [partitionCumulant_eq_prod_freeCumulant, partitionCumulant_eq_prod_freeCumulant]
  simp_rw [freeCumulant_dualPairFun_eq]
  exact fst_prod_dualNumber π.1.parts _ _

private theorem snd_partitionCumulant_dualPairFun (φ φ' : A → R) (a : α → A)
    (π : NoncrossingPartition s) :
    (partitionCumulant (dualPairFun φ φ') a π).snd = infPartitionCumulant φ φ' a π := by
  rw [partitionCumulant_eq_prod_freeCumulant, infPartitionCumulant_def]
  simp_rw [freeCumulant_dualPairFun_eq]
  exact infPartitionEval_eq_snd_prod _ _ π.1

/-- The infinitesimal free cumulant `κ'_s(a)` depends only on the letters of `a` on `s`. -/
theorem infFreeCumulant_congr (φ φ' : A → R) {a b : α → A} (h : Set.EqOn a b s) :
    infFreeCumulant φ φ' a s = infFreeCumulant φ φ' b s := by
  rw [← snd_freeCumulant_dualPairFun, ← snd_freeCumulant_dualPairFun,
    freeCumulant_congr (dualPairFun φ φ') h]

/-- The infinitesimal partition cumulant `∂ κ_π(a)` depends only on the letters of `a` on `s`. -/
theorem infPartitionCumulant_congr (φ φ' : A → R) {a b : α → A} (h : Set.EqOn a b s)
    (π : NoncrossingPartition s) :
    infPartitionCumulant φ φ' a π = infPartitionCumulant φ φ' b π := by
  rw [← snd_partitionCumulant_dualPairFun, ← snd_partitionCumulant_dualPairFun,
    partitionCumulant_congr (dualPairFun φ φ') h]

@[simp]
theorem infFreeCumulant_empty (φ φ' : A → R) (a : α → A) :
    infFreeCumulant φ φ' a ∅ = 0 := by
  rw [← snd_freeCumulant_dualPairFun, freeCumulant_empty, TrivSqZeroExt.snd_one]

@[simp]
theorem infFreeCumulant_singleton (φ φ' : A → R) (a : α → A) (i : α) :
    infFreeCumulant φ φ' a {i} = φ' (a i) := by
  rw [← snd_freeCumulant_dualPairFun, freeCumulant_singleton]
  simp [dualPairFun]

/-- The second infinitesimal free cumulant for `i < j` is
`κ'₂(a_i, a_j) = φ'(a_i * a_j) - φ'(a_i) * φ(a_j) - φ(a_i) * φ'(a_j)`. -/
theorem infFreeCumulant_pair (φ φ' : A → R) (a : α → A) {i j : α} (hij : i < j) :
    infFreeCumulant φ φ' a {i, j} =
      φ' (a i * a j) - φ' (a i) * φ (a j) - φ (a i) * φ' (a j) := by
  rw [← snd_freeCumulant_dualPairFun, freeCumulant_pair (dualPairFun φ φ') a hij]
  simp [dualPairFun, sub_sub, add_comm]

/-- *Infinitesimal moment–cumulant formula*: for nonempty `s`,
`φ' (a_{i₁} * ⋯ * a_{iₙ}) = ∑_{π ∈ NC(s)} ∂ κ_π(a)`. -/
theorem apply'_prod_eq_sum_infPartitionCumulant (φ φ' : A → R) (a : α → A) (hs : s.Nonempty) :
    φ' (s.sort.map a).prod =
      ∑ π : NoncrossingPartition s, infPartitionCumulant φ φ' a π := by
  have h := congrArg TrivSqZeroExt.snd
    (apply_prod_eq_sum_partitionCumulant (dualPairFun φ φ') a hs)
  rw [TrivSqZeroExt.snd_sum] at h
  simpa [dualPairFun, snd_partitionCumulant_dualPairFun] using h

/-- *Infinitesimal moment–cumulant formula for `Fin n`* (`n ≠ 0`):
`φ' (a₁ * ⋯ * aₙ) = ∑_{π ∈ NC(n)} ∂ κ_π(a)`. -/
theorem apply'_prod_ofFn_eq_sum_infPartitionCumulant (φ φ' : A → R) {n : ℕ} (hn : n ≠ 0)
    (a : Fin n → A) :
    φ' (List.ofFn a).prod =
      ∑ π : NoncrossingPartition (univ : Finset (Fin n)), infPartitionCumulant φ φ' a π := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [← apply'_prod_eq_sum_infPartitionCumulant φ φ' a univ_nonempty, Fin.sort_univ,
    List.ofFn_eq_map]

/-- *Infinitesimal moment–cumulant formula for powers of a single element*: for nonempty `s`,
`φ' (x ^ #s) = ∑_{π ∈ NC(s)} ∂ κ_π(x, …, x)`. -/
theorem apply'_pow_card_eq_sum_infPartitionCumulant (φ φ' : A → R) (x : A) (hs : s.Nonempty) :
    φ' (x ^ #s) =
      ∑ π : NoncrossingPartition s, infPartitionCumulant φ φ' (fun _ ↦ x) π := by
  simpa [List.map_const', List.prod_replicate] using
    apply'_prod_eq_sum_infPartitionCumulant φ φ' (fun _ ↦ x) hs

/-- *Uniqueness of infinitesimal free cumulants*: if `g' : Finset α → R` satisfies the
infinitesimal moment–cumulant formula for every nonempty `X ⊆ s`, then `κ'_s(a) = g' s` for
nonempty `s`. -/
theorem infFreeCumulant_eq_of_forall_apply'_prod_eq_sum (φ φ' : A → R) (a : α → A)
    (g' : Finset α → R)
    (hg' : ∀ X ⊆ s, X.Nonempty →
      φ' ((X.sort.map a).prod) =
        ∑ π : NoncrossingPartition X,
          infPartitionEval (fun B ↦ freeCumulant φ a B) g' π.1)
    (hs : s.Nonempty) : infFreeCumulant φ φ' a s = g' s := by
  let F : Finset α → DualNumber R :=
    fun B ↦ TrivSqZeroExt.inl (freeCumulant φ a B) + TrivSqZeroExt.inr (g' B)
  have hF : ∀ X ⊆ s, X.Nonempty →
      dualPairFun φ φ' ((X.sort.map a).prod) =
        ∑ π : NoncrossingPartition X, ∏ C ∈ π.1.parts, F C := by
    intro X hXs hX
    ext
    · simp only [dualPairFun, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, TrivSqZeroExt.fst_sum]
      rw [apply_prod_eq_sum_prod_freeCumulant φ a hX]
      exact sum_congr rfl fun π _ ↦ (fst_prod_dualNumber π.1.parts _ _).symm
    · simp only [dualPairFun, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, TrivSqZeroExt.snd_sum]
      rw [hg' X hXs hX]
      exact sum_congr rfl fun π _ ↦ (infPartitionEval_eq_snd_prod _ _ π.1).symm
  have huniq := congrArg TrivSqZeroExt.snd
    (freeCumulant_eq_of_forall_apply_prod_eq_sum_prod (dualPairFun φ φ') a F hF hs)
  simpa [F, snd_freeCumulant_dualPairFun] using huniq

/-- *Increasing relabelling*: for `e` strictly monotone on `s`, `κ'_s(b ∘ e) = κ'_{e '' s}(b)`. -/
theorem infFreeCumulant_comp_of_strictMonoOn {β : Type*} [LinearOrder β] (φ φ' : A → R)
    {e : α → β} (he : StrictMonoOn e s) (b : β → A) :
    infFreeCumulant φ φ' (b ∘ e) s = infFreeCumulant φ φ' b (s.image e) := by
  rw [← snd_freeCumulant_dualPairFun, ← snd_freeCumulant_dualPairFun,
    freeCumulant_comp_of_strictMonoOn (dualPairFun φ φ') he b]

/-- Relabelling `s` increasingly by `Fin #s`:
`κ'_s(b) = κ'_{#s}(b ∘ s.orderEmbOfFin)`. -/
theorem infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin (φ φ' : A → R) (b : α → A)
    (s : Finset α) :
    infFreeCumulant φ φ' b s = infFreeCumulant φ φ' (b ∘ s.orderEmbOfFin rfl) univ := by
  rw [← snd_freeCumulant_dualPairFun, ← snd_freeCumulant_dualPairFun,
    freeCumulant_eq_freeCumulant_comp_orderEmbOfFin (dualPairFun φ φ') b s]

end InfFreeCumulant

/-! ### Dual-number bridge for linear functionals and multilinearity -/

section DualFunctionalPairCumulant

open scoped PaperLib.ProbabilityTheory.DualToeplitz

variable {R A α : Type*} [CommRing R] [Semiring A] [Algebra R A] [LinearOrder α] {s : Finset α}

@[simp]
theorem fst_freeCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A) (s : Finset α) :
    (freeCumulant (dualFunctionalPair φ φ') a s).fst = freeCumulant φ a s := by
  rw [coe_dualFunctionalPair]
  exact fst_freeCumulant_dualPairFun φ φ' a s

@[simp]
theorem snd_freeCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A) (s : Finset α) :
    (freeCumulant (dualFunctionalPair φ φ') a s).snd = infFreeCumulant φ φ' a s := by
  rw [coe_dualFunctionalPair]
  exact snd_freeCumulant_dualPairFun φ φ' a s

/-- The primary (`fst`) component of `partitionCumulant (dualFunctionalPair φ φ') a π` is the
ordinary partition cumulant `partitionCumulant φ a π`. -/
theorem fst_partitionCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : NoncrossingPartition s) :
    (partitionCumulant (dualFunctionalPair φ φ') a π).fst = partitionCumulant φ a π := by
  rw [coe_dualFunctionalPair]
  exact fst_partitionCumulant_dualPairFun φ φ' a π

/-- The infinitesimal (`snd`) component of `partitionCumulant (dualFunctionalPair φ φ') a π` is
the infinitesimal partition cumulant `infPartitionCumulant φ φ' a π`. -/
theorem snd_partitionCumulant_dualFunctionalPair (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : NoncrossingPartition s) :
    (partitionCumulant (dualFunctionalPair φ φ') a π).snd = infPartitionCumulant φ φ' a π := by
  rw [coe_dualFunctionalPair]
  exact snd_partitionCumulant_dualPairFun φ φ' a π

private theorem partitionMoment_dualMatrixFunctional_inl (φ φ' : A →ₗ[R] R) (a : α → A)
    (π : Finpartition s) :
    partitionMoment (dualMatrixFunctional φ φ') ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) π =
      partitionMoment (dualFunctionalPair φ φ') a π := by
  rw [partitionMoment_def, partitionMoment_def]
  refine prod_congr rfl fun B _ ↦ ?_
  have hprod : (B.sort.map ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a)).prod =
      (TrivSqZeroExt.inl (B.sort.map a).prod : DualNumber A) := by
    rw [← List.map_map]
    exact (map_list_prod (TrivSqZeroExt.inlHom A A) (B.sort.map a)).symm
  rw [hprod, dualMatrixFunctional_inl]

private theorem freeCumulant_dualMatrixFunctional_inl (φ φ' : A →ₗ[R] R) (a : α → A)
    (s : Finset α) :
    freeCumulant (dualMatrixFunctional φ φ') ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) s =
      freeCumulant (dualFunctionalPair φ φ') a s := by
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment, freeCumulant_eq_sum_mu_mul_partitionMoment]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [partitionMoment_dualMatrixFunctional_inl]

@[simp]
theorem infFreeCumulant_update_add (φ φ' : A →ₗ[R] R) (a : α → A) {i : α} (hi : i ∈ s) (x y : A) :
    infFreeCumulant φ φ' (Function.update a i (x + y)) s =
      infFreeCumulant φ φ' (Function.update a i x) s +
        infFreeCumulant φ φ' (Function.update a i y) s := by
  rw [← snd_freeCumulant_dualFunctionalPair, ← snd_freeCumulant_dualFunctionalPair,
    ← snd_freeCumulant_dualFunctionalPair,
    freeCumulant_update_add (dualFunctionalPair φ φ') a hi x y, TrivSqZeroExt.snd_add]

@[simp]
theorem infFreeCumulant_update_smul (φ φ' : A →ₗ[R] R) (a : α → A) {i : α} (hi : i ∈ s) (c : R)
    (x : A) :
    infFreeCumulant φ φ' (Function.update a i (c • x)) s =
      c * infFreeCumulant φ φ' (Function.update a i x) s := by
  have hupd (z : A) :
      (TrivSqZeroExt.inl : A → DualNumber A) ∘ Function.update a i z =
        Function.update ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) i
          (TrivSqZeroExt.inl z : DualNumber A) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have hsmul : (TrivSqZeroExt.inl (c • x) : DualNumber A) =
      (TrivSqZeroExt.inl c : DualNumber R) • (TrivSqZeroExt.inl x : DualNumber A) := by
    ext <;> simp
  have h := congrArg TrivSqZeroExt.snd
    (freeCumulant_update_smul (dualMatrixFunctional φ φ')
      ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) hi
      (TrivSqZeroExt.inl c : DualNumber R) (TrivSqZeroExt.inl x : DualNumber A))
  rw [← hsmul, ← hupd, ← hupd, freeCumulant_dualMatrixFunctional_inl,
    freeCumulant_dualMatrixFunctional_inl, snd_freeCumulant_dualFunctionalPair,
    DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero,
    snd_freeCumulant_dualFunctionalPair] at h
  exact h

@[simp]
theorem infFreeCumulant_smul (φ φ' : A →ₗ[R] R) (c : α → R) (a : α → A) (s : Finset α) :
    infFreeCumulant φ φ' (fun i ↦ c i • a i) s = (∏ i ∈ s, c i) * infFreeCumulant φ φ' a s := by
  have hfn : ((TrivSqZeroExt.inl : A → DualNumber A) ∘ fun i ↦ c i • a i) =
      fun i ↦ (TrivSqZeroExt.inl (c i) : DualNumber R) •
        (((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) i) := by
    ext i <;> simp
  have h := congrArg TrivSqZeroExt.snd
    (freeCumulant_smul (dualMatrixFunctional φ φ')
      (fun i ↦ (TrivSqZeroExt.inl (c i) : DualNumber R))
      ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) s)
  have hprod : ∏ i ∈ s, (TrivSqZeroExt.inl (c i) : DualNumber R) =
      TrivSqZeroExt.inl (∏ i ∈ s, c i) :=
    (map_prod (TrivSqZeroExt.inlHom R R) c s).symm
  rw [← hfn, freeCumulant_dualMatrixFunctional_inl, freeCumulant_dualMatrixFunctional_inl,
    snd_freeCumulant_dualFunctionalPair, hprod, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
    TrivSqZeroExt.snd_inl, zero_mul, add_zero, snd_freeCumulant_dualFunctionalPair] at h
  exact h

/-- An infinitesimal free cumulant for linear functionals vanishes if one of its arguments is
zero. -/
theorem infFreeCumulant_eq_zero_of_apply_eq_zero (φ φ' : A →ₗ[R] R) (a : α → A) {i : α}
    (hai : a i = 0) (hi : i ∈ s) : infFreeCumulant φ φ' a s = 0 := by
  rw [← snd_freeCumulant_dualFunctionalPair,
    freeCumulant_eq_zero_of_apply_eq_zero (dualFunctionalPair φ φ') a hai hi,
    TrivSqZeroExt.snd_zero]

/-- If `φ 1 = 1` and `φ' 1 = 0`, an infinitesimal free cumulant of order at least two vanishes as
soon as one of its arguments is `1`. -/
theorem infFreeCumulant_eq_zero_of_apply_eq_one {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) (a : α → A) {i : α} (hai : a i = 1) (hi : i ∈ s) (hs : 1 < #s) :
    infFreeCumulant φ φ' a s = 0 := by
  rw [← snd_freeCumulant_dualFunctionalPair,
    freeCumulant_eq_zero_of_apply_eq_one (dualFunctionalPair φ φ') a
      (dualFunctionalPair_one hφ hφ') hai hi hs,
    TrivSqZeroExt.snd_zero]

/-- If `φ 1 = 1` and `φ' 1 = 0`, an infinitesimal free cumulant of order at least two is unchanged
by shifting its arguments by scalar multiples of `1`. -/
theorem infFreeCumulant_add_algebraMap {φ φ' : A →ₗ[R] R} (hφ : φ 1 = 1) (hφ' : φ' 1 = 0)
    (a : α → A) (c : α → R) (hs : 1 < #s) :
    infFreeCumulant φ φ' (fun x ↦ a x + algebraMap R A (c x)) s = infFreeCumulant φ φ' a s := by
  have hfn : ((TrivSqZeroExt.inl : A → DualNumber A) ∘ fun x ↦ a x + algebraMap R A (c x)) =
      fun x ↦ ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a) x +
        algebraMap (DualNumber R) (DualNumber A) (TrivSqZeroExt.inl (c x)) := by
    ext x <;> simp
  have h := congrArg TrivSqZeroExt.snd
    (freeCumulant_add_algebraMap (dualMatrixFunctional φ φ')
      ((TrivSqZeroExt.inl : A → DualNumber A) ∘ a)
      (dualMatrixFunctional_one hφ hφ') (fun x ↦ TrivSqZeroExt.inl (c x)) hs)
  rw [← hfn, freeCumulant_dualMatrixFunctional_inl, freeCumulant_dualMatrixFunctional_inl,
    snd_freeCumulant_dualFunctionalPair, snd_freeCumulant_dualFunctionalPair] at h
  exact h

end DualFunctionalPairCumulant

/-! ### Products as arguments and adjoint reversal -/

section ProductsAndStar

/-- *Infinitesimal free cumulants with products as arguments*: for `f` monotone on `s`,
`κ'(fiberProd a s f) = ∑_{π ⊔ σ_f = ⊤} ∂ κ_π(a)`. -/
theorem infFreeCumulant_fiberProd {R A α β : Type*} [CommRing R] [Monoid A] [LinearOrder α]
    [LinearOrder β] (φ φ' : A → R) (a : α → A) {s : Finset α} {f : α → β} (hf : MonotoneOn f s) :
    infFreeCumulant φ φ' (fiberProd a s f) (s.image f) =
      ∑ π : NoncrossingPartition s with π ⊔ NoncrossingPartition.comap hf ⊥ = ⊤,
        infPartitionCumulant φ φ' a π := by
  have h := congrArg TrivSqZeroExt.snd (freeCumulant_fiberProd (dualPairFun φ φ') a hf)
  rw [snd_freeCumulant_dualPairFun, TrivSqZeroExt.snd_sum] at h
  exact h.trans (sum_congr rfl fun π _ ↦ snd_partitionCumulant_dualPairFun φ φ' a π)

/-- *Infinitesimal product-of-pairs cumulant formula*: expanding `κ'_n(w_{2k} * w_{2k + 1})` over
all `σ ∈ NC(2 * n)` complementary to the adjacent-pair partition `pairComap n ⊥`. -/
theorem infFreeCumulant_mul_pair_eq_sum {R A : Type*} [CommRing R] [Monoid A] (φ φ' : A → R)
    {n : ℕ} (w : Fin (2 * n) → A) :
    infFreeCumulant φ φ' (fun k : Fin n ↦ w ⟨2 * k.1, by omega⟩ * w ⟨2 * k.1 + 1, by omega⟩)
        univ =
      ∑ σ : NoncrossingPartition (univ : Finset (Fin (2 * n)))
        with σ ⊔ NoncrossingPartition.pairComap n ⊥ = ⊤,
        infPartitionCumulant φ φ' w σ := by
  have h := congrArg TrivSqZeroExt.snd (freeCumulant_mul_pair_eq_sum (dualPairFun φ φ') w)
  rw [snd_freeCumulant_dualPairFun, TrivSqZeroExt.snd_sum] at h
  refine h.trans (sum_congr rfl fun σ _ ↦ ?_)
  rw [← partitionCumulant_eq_prod_freeCumulant, snd_partitionCumulant_dualPairFun]

/-- Passing to the reversed word of adjoints conjugates the infinitesimal block moment and
reverses the noncrossing partition. -/
theorem infPartitionMoment_star_comp_rev {R A : Type*} [CommSemiring R] [StarRing R] [Monoid A]
    [StarMul A] {φ φ' : A → R} (hφ : ∀ x, φ (star x) = star (φ x))
    (hφ' : ∀ x, φ' (star x) = star (φ' x)) {n : ℕ} (a : Fin n → A)
    (π : NoncrossingPartition (univ : Finset (Fin n))) :
    infPartitionMoment φ φ' (star (a ∘ Fin.rev)) (NoncrossingPartition.reverse n π).1 =
      star (infPartitionMoment φ φ' a π.1) := by
  have hblock (B : Finset (Fin n)) :
      ((B.map Fin.revPerm.toEmbedding).sort.map (star (a ∘ Fin.rev))).prod =
        star (B.sort.map a).prod := by
    rw [sort_map_revPerm, star_list_prod]
    simp [List.map_reverse, Function.comp_def]
  rw [infPartitionMoment_def, infPartitionMoment_def, infPartitionEval_def, infPartitionEval_def,
    star_sum, NoncrossingPartition.parts_reverse,
    sum_image (fun _ _ _ _ h ↦ map_injective Fin.revPerm.toEmbedding h)]
  refine sum_congr rfl fun V _ ↦ ?_
  rw [star_mul, mul_comm, star_prod, hblock, hφ']
  congr 1
  have herase :
      (π.1.parts.image (map Fin.revPerm.toEmbedding)).erase (V.map Fin.revPerm.toEmbedding) =
        (π.1.parts.erase V).image (map Fin.revPerm.toEmbedding) := by
    ext B
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hne, C, hC, rfl⟩
      exact ⟨C, ⟨fun h ↦ hne (h ▸ rfl), hC⟩, rfl⟩
    · rintro ⟨C, ⟨hne, hC⟩, rfl⟩
      exact ⟨fun h ↦ hne (map_injective Fin.revPerm.toEmbedding h), C, hC, rfl⟩
  rw [herase, prod_image (fun _ _ _ _ h ↦ map_injective Fin.revPerm.toEmbedding h)]
  refine prod_congr rfl fun B _ ↦ ?_
  rw [hblock, hφ]

/-- **Infinitesimal free cumulants of adjoints.** If `φ` and `φ'` commute with `star`, then
`κ'_n(star aₙ, …, star a₁) = star κ'_n(a₁, …, aₙ)`. -/
theorem infFreeCumulant_star_comp_rev {R A : Type*} [CommRing R] [StarRing R] [Monoid A]
    [StarMul A] {φ φ' : A → R} (hφ : ∀ x, φ (star x) = star (φ x))
    (hφ' : ∀ x, φ' (star x) = star (φ' x)) {n : ℕ} (a : Fin n → A) :
    infFreeCumulant φ φ' (star (a ∘ Fin.rev)) univ = star (infFreeCumulant φ φ' a univ) := by
  rw [infFreeCumulant_def, infFreeCumulant_def, star_sum]
  refine (Fintype.sum_equiv (NoncrossingPartition.reverse n).toEquiv _ _ fun π ↦ ?_).symm
  dsimp only [OrderIso.coe_toEquiv]
  have hmu : mu R (NoncrossingPartition.reverse n π) ⊤ = mu R π ⊤ := by
    conv_lhs => rw [← (NoncrossingPartition.reverse n).map_top]
    exact OrderIso.mu_map (NoncrossingPartition.reverse n) π ⊤
  rw [hmu, infPartitionMoment_star_comp_rev hφ hφ', star_mul, mul_comm, star_mu]

/-- If `φ` and `φ'` commute with `star`, the infinitesimal free cumulant of a word equal to its
reversed adjoint is selfadjoint. -/
theorem isSelfAdjoint_infFreeCumulant {R A : Type*} [CommRing R] [StarRing R] [Monoid A]
    [StarMul A] {φ φ' : A → R} (hφ : ∀ x, φ (star x) = star (φ x))
    (hφ' : ∀ x, φ' (star x) = star (φ' x)) {n : ℕ} {a : Fin n → A}
    (ha : star (a ∘ Fin.rev) = a) : IsSelfAdjoint (infFreeCumulant φ φ' a univ) := by
  rw [IsSelfAdjoint, ← infFreeCumulant_star_comp_rev hφ hφ', ha]

/-- If `φ` and `φ'` commute with `star`, the infinitesimal free cumulants `κ'_n(x, …, x)` of a
selfadjoint element `x` are selfadjoint. -/
theorem isSelfAdjoint_infFreeCumulant_const {R A : Type*} [CommRing R] [StarRing R] [Monoid A]
    [StarMul A] {φ φ' : A → R} (hφ : ∀ x, φ (star x) = star (φ x))
    (hφ' : ∀ x, φ' (star x) = star (φ' x)) {n : ℕ} {x : A} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint (infFreeCumulant φ φ' (fun _ : Fin n ↦ x) univ) :=
  isSelfAdjoint_infFreeCumulant hφ hφ' (funext fun _ ↦ hx.star_eq)

end ProductsAndStar

/-! ### Février–Nica characterization and additivity -/

private theorem sort_erase_fin_map_eq {A ι : Type*} (w : List (ι × A)) (k : Fin w.length) :
    ((univ : Finset (Fin w.length)).erase k).sort.map (fun j : Fin w.length ↦ w[(j : ℕ)].2) =
      (w.take k ++ w.drop (k + 1)).map Prod.snd := by
  have hsplit : List.finRange w.length =
      (List.finRange w.length).take k.1 ++ k :: (List.finRange w.length).drop (k.1 + 1) := by
    have hdrop : (List.finRange w.length).drop k.1 =
        k :: (List.finRange w.length).drop (k.1 + 1) := by
      have hk : k.1 < (List.finRange w.length).length := by simp
      simpa using List.drop_eq_getElem_cons hk
    rw [← hdrop, List.take_append_drop]
  have hk_notMem : k ∉ (List.finRange w.length).take k.1 := by
    intro hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hmem
    rw [List.length_take, lt_min_iff] at hi
    rw [List.getElem_take, List.getElem_finRange] at hget
    have := congrArg Fin.val hget
    dsimp at this
    omega
  have herase : (List.finRange w.length).erase k =
      (List.finRange w.length).take k.1 ++ (List.finRange w.length).drop (k.1 + 1) := by
    conv_lhs => rw [hsplit]
    rw [List.erase_append_right _ hk_notMem, List.erase_cons_head]
  have hmap : (List.finRange w.length).map (fun j : Fin w.length ↦ w[(j : ℕ)].2) =
      w.map Prod.snd := by
    rw [← List.ofFn_eq_map]
    exact List.ofFn_getElem_eq_map w Prod.snd
  rw [sort_erase, Fin.sort_univ, herase, List.map_append, List.map_append,
    List.map_take, List.map_drop, hmap, List.map_take, List.map_drop]

section FevrierNicaConverse

variable {R A ι : Type*} [CommRing R] [Semiring A] [Algebra R A] {φ φ' : A →ₗ[R] R}
  {B : ι → Subalgebra R A}

/-- *Février–Nica characterization (converse direction)*: for a normalized `φ` (`φ 1 = 1`), if
every mixed ordinary and infinitesimal free cumulant with letters in `B (ℓ k)` vanishes, then the
subalgebras `B i` are infinitesimally freely independent. -/
theorem isInfinitesimalFree_of_freeCumulant_eq_zero (hφ : φ 1 = 1)
    (h : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
      freeCumulant φ a univ = 0 ∧ infFreeCumulant φ φ' a univ = 0) :
    IsInfinitesimalFree φ φ' B := by
  refine isInfinitesimalFree_iff.mpr ⟨isFreelyIndependent_of_freeCumulant_eq_zero
    fun n a ℓ ha k k' hkk' ↦ (h n a ℓ ha k k' hkk').1, ?_⟩
  intro w hne halt hw hc
  set a : Fin w.length → A := fun k ↦ w[(k : ℕ)].2
  set ℓ : Fin w.length → ι := fun k ↦ w[(k : ℕ)].1
  have hlen : w.length ≠ 0 := by simpa using hne
  have huniv : (univ : Finset (Fin w.length)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hlen⟩⟩
  have halt' : ((univ : Finset (Fin w.length)).sort.map ℓ).IsChain (· ≠ ·) := by
    rwa [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_getElem_eq_map]
  have hmix : ∀ (X : Finset (Fin w.length)), (∃ u ∈ X, ∃ v ∈ X, ℓ u ≠ ℓ v) →
      freeCumulant φ a X = 0 ∧ infFreeCumulant φ φ' a X = 0 := by
    rintro X ⟨u, hu, v, hv, huv⟩
    set e := X.orderEmbOfFin rfl
    obtain ⟨k, hk⟩ : u ∈ Set.range e := by rwa [range_orderEmbOfFin]
    obtain ⟨k', hk'⟩ : v ∈ Set.range e := by rwa [range_orderEmbOfFin]
    rw [freeCumulant_eq_freeCumulant_comp_orderEmbOfFin φ a X,
      infFreeCumulant_eq_infFreeCumulant_comp_orderEmbOfFin φ φ' a X]
    refine h _ (a ∘ e) (ℓ ∘ e) (fun j ↦ hw _ (List.getElem_mem _)) k k' ?_
    simp only [Function.comp_apply, hk, hk']
    exact huv
  rw [← List.ofFn_getElem_eq_map, apply'_prod_ofFn_eq_sum_infPartitionCumulant φ φ' hlen]
  -- Only singleton blocks `{k}` contribute to `∂ κ_π(a)` on a centered alternating word.
  have hterm (π : NoncrossingPartition (univ : Finset (Fin w.length))) :
      infPartitionCumulant φ φ' a π =
        ∑ k : Fin w.length,
          if {k} ∈ π.1.parts then
            φ' (a k) * ∏ C ∈ π.1.parts.erase {k}, freeCumulant φ a C
          else 0 := by
    rw [infPartitionCumulant_def, infPartitionEval_def]
    have hnon_sing : ∀ V ∈ π.1.parts, (∀ k : Fin w.length, V ≠ {k}) →
        infFreeCumulant φ φ' a V * ∏ C ∈ π.1.parts.erase V, freeCumulant φ a C = 0 := by
      intro V hV hVns
      obtain ⟨X, hX, hX1 | ⟨u, hu, v, hv, huv, hadj⟩⟩ :=
        π.2.exists_mem_parts_card_eq_one_or_adjacent huniv
      · obtain ⟨k, rfl⟩ := card_eq_one.1 hX1
        have hneV : ({k} : Finset (Fin w.length)) ≠ V := fun he ↦ hVns k he.symm
        rw [prod_eq_zero (mem_erase.2 ⟨hneV, hX⟩)
            (by rw [freeCumulant_singleton]; exact hc _ (List.getElem_mem _)), mul_zero]
      · have hℓuv : ℓ u ≠ ℓ v :=
          isChain_map_sort_iff.1 halt' u (mem_univ u) v (mem_univ v) huv hadj
        have hXmix := hmix X ⟨u, hu, v, hv, hℓuv⟩
        by_cases hXV : X = V
        · subst hXV
          rw [hXmix.2, zero_mul]
        · rw [prod_eq_zero (mem_erase.2 ⟨hXV, hX⟩) hXmix.1, mul_zero]
    rw [← sum_filter_add_sum_filter_not π.1.parts (fun V ↦ ∃ k : Fin w.length, V = {k})]
    have hzero : ∑ V ∈ π.1.parts.filter (fun V ↦ ¬∃ k : Fin w.length, V = {k}),
        infFreeCumulant φ φ' a V * ∏ C ∈ π.1.parts.erase V, freeCumulant φ a C = 0 :=
      sum_eq_zero fun V hV ↦ hnon_sing V (mem_filter.1 hV).1 (not_exists.1 (mem_filter.1 hV).2)
    rw [hzero, add_zero, ← sum_filter]
    refine sum_bij (fun V hV ↦ (mem_filter.1 hV).2.choose)
      (fun V hV ↦ ?_) (fun V₁ hV₁ V₂ hV₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun V hV ↦ ?_)
    · have hk := (mem_filter.1 hV).2.choose_spec
      exact mem_filter.2 ⟨mem_univ _, hk ▸ (mem_filter.1 hV).1⟩
    · rw [(mem_filter.1 hV₁).2.choose_spec, (mem_filter.1 hV₂).2.choose_spec, heq]
    · exact ⟨{k}, mem_filter.2 ⟨(mem_filter.1 hk).2, ⟨k, rfl⟩⟩,
        singleton_injective (Exists.choose_spec (p := fun j : Fin w.length ↦ ({k} : Finset _) = {j})
          ⟨k, rfl⟩).symm⟩
    · set k := (mem_filter.1 hV).2.choose
      have hk : V = {k} := (mem_filter.1 hV).2.choose_spec
      rw [hk, infFreeCumulant_singleton]
  refine (sum_congr rfl fun π _ ↦ hterm π).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_filter, ← mul_sum]
  refine congrArg (φ' w[k].2 * ·) ?_
  trans ∑ τ : NoncrossingPartition ((univ : Finset (Fin w.length)).erase k),
      ∏ C ∈ τ.1.parts, freeCumulant φ a C
  · rw [sum_subtype _ fun π ↦ by rw [mem_filter, and_iff_right (mem_univ π)]]
    exact Fintype.sum_equiv (NoncrossingPartition.singletonPartEquiv (mem_univ k)) _ _ fun π ↦ by
      rw [NoncrossingPartition.parts_singletonPartEquiv_apply]
  obtain hempty | hne_er := ((univ : Finset (Fin w.length)).erase k).eq_empty_or_nonempty
  · have huniq : ∀ τ : NoncrossingPartition ((univ : Finset (Fin w.length)).erase k), τ = ⊥ := by
      intro τ
      refine Subtype.ext <| Finpartition.ext ?_
      rw [Finpartition.parts_eq_empty_iff.2 hempty, Finpartition.parts_eq_empty_iff.2 hempty]
    rw [sum_eq_single_of_mem (⊥ : NoncrossingPartition _) (mem_univ _)
      (fun τ _ hτ ↦ (hτ (huniq τ)).elim), Finpartition.parts_eq_empty_iff.2 hempty, prod_empty]
    have hw_nil : (w.take k ++ w.drop (k + 1)).map Prod.snd = [] := by
      rw [← sort_erase_fin_map_eq w k, hempty, sort_empty, List.map_nil]
    rw [hw_nil, List.prod_nil, hφ]
  · rw [← apply_prod_eq_sum_prod_freeCumulant φ a hne_er, sort_erase_fin_map_eq w k]

end FevrierNicaConverse

section FevrierNicaRing

open scoped PaperLib.ProbabilityTheory.DualToeplitz

variable {R A ι α : Type*} [CommRing R] [Ring A] [Algebra R A] [LinearOrder α]
  {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A} {s : Finset α}

/-- *Février–Nica characterization (vanishing direction)*: if the subalgebras `B i` are
infinitesimally freely independent for `(φ, φ')` with `φ 1 = 1` and `φ' 1 = 0`, then every mixed
infinitesimal free cumulant vanishes. -/
theorem IsInfinitesimalFree.infFreeCumulant_eq_zero (h : IsInfinitesimalFree φ φ' B)
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {a : α → A} {ℓ : α → ι} (ha : ∀ x ∈ s, a x ∈ B (ℓ x))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : ℓ x ≠ ℓ y) :
    infFreeCumulant φ φ' a s = 0 := by
  have hΦ := (isInfinitesimalFree_iff_dualMatrix hφ).mp h
  have hzero := hΦ.freeCumulant_eq_zero (dualMatrixFunctional_one hφ hφ') (ℓ := ℓ)
    (a := TrivSqZeroExt.inl ∘ a) (fun z hz ↦ inl_mem_dualSubalgebra.mpr (ha z hz)) hx hy hxy
  rw [freeCumulant_dualMatrixFunctional_inl] at hzero
  simpa using congrArg TrivSqZeroExt.snd hzero

/-- **Février–Nica characterization of infinitesimal free independence.** Over a commutative ring
`R` with `φ 1 = 1` and `φ' 1 = 0`, a family of unital subalgebras `B : ι → Subalgebra R A` is
infinitesimally freely independent for `(φ, φ')` if and only if every mixed ordinary and
infinitesimal free cumulant vanishes. -/
theorem isInfinitesimalFree_iff_freeCumulant_eq_zero (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) :
    IsInfinitesimalFree φ φ' B ↔
      ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ B (ℓ k)) → ∀ k k', ℓ k ≠ ℓ k' →
        freeCumulant φ a univ = 0 ∧ infFreeCumulant φ φ' a univ = 0 :=
  ⟨fun h _ _ _ ha k k' hk ↦
      ⟨h.isFreelyIndependent.freeCumulant_eq_zero hφ (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk,
        h.infFreeCumulant_eq_zero hφ hφ' (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk⟩,
    isInfinitesimalFree_of_freeCumulant_eq_zero hφ⟩

/-- *Additivity of infinitesimal free cumulants on infinitesimally free subalgebras*:
`κ'_s(∑ k ∈ T, a k) = ∑ k ∈ T, κ'_s(a k)` for nonempty `s`. -/
theorem IsInfinitesimalFree.infFreeCumulant_sum (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) {T : Finset ι} {a : ι → α → A} (ha : ∀ k ∈ T, ∀ x ∈ s, a k x ∈ B k)
    (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, infFreeCumulant φ φ' (a k) s := by
  have hΦ := (isInfinitesimalFree_iff_dualMatrix hφ).mp h
  have hsum := hΦ.freeCumulant_sum (dualMatrixFunctional_one hφ hφ') (T := T)
    (a := fun k x ↦ (TrivSqZeroExt.inl (a k x) : DualNumber A))
    (fun k hk x hx ↦ inl_mem_dualSubalgebra.mpr (ha k hk x hx)) hs
  have hfn : (fun x ↦ ∑ k ∈ T, (TrivSqZeroExt.inl (a k x) : DualNumber A)) =
      TrivSqZeroExt.inl ∘ fun x ↦ ∑ k ∈ T, a k x := by
    ext x <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum]
  rw [hfn, freeCumulant_dualMatrixFunctional_inl] at hsum
  have hsnd := congrArg TrivSqZeroExt.snd hsum
  rw [snd_freeCumulant_dualFunctionalPair, TrivSqZeroExt.snd_sum] at hsnd
  refine hsnd.trans (sum_congr rfl fun k _ ↦ ?_)
  change (freeCumulant (dualMatrixFunctional φ φ') (TrivSqZeroExt.inl ∘ a k) s).snd = _
  rw [freeCumulant_dualMatrixFunctional_inl, snd_freeCumulant_dualFunctionalPair]

/-- *Additivity of infinitesimal free cumulants on two infinitesimally free subalgebras*:
`κ'_s(a + b) = κ'_s(a) + κ'_s(b)` for nonempty `s`. -/
theorem IsInfinitesimalFree.infFreeCumulant_add (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) {i j : ι} (hij : i ≠ j) {a b : α → A} (ha : ∀ x ∈ s, a x ∈ B i)
    (hb : ∀ x ∈ s, b x ∈ B j) (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun x ↦ a x + b x) s =
      infFreeCumulant φ φ' a s + infFreeCumulant φ φ' b s := by
  classical
  have hsum := h.infFreeCumulant_sum hφ hφ' (T := {i, j}) (a := fun k ↦ if k = i then a else b)
    (by simpa [hij.symm] using ⟨ha, hb⟩) hs
  simpa [sum_pair hij, hij.symm] using hsum

/-- *Additivity of infinitesimal free cumulants on infinitesimally free elements*:
`κ'_s(∑ k ∈ T, c k) = ∑ k ∈ T, κ'_s(c k)` for nonempty `s`. -/
theorem IsInfinitesimalFreeElements.infFreeCumulant_sum {c : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' c) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) (T : Finset ι)
    (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun _ ↦ ∑ k ∈ T, c k) s =
      ∑ k ∈ T, infFreeCumulant φ φ' (fun _ ↦ c k) s :=
  (isInfinitesimalFreeElements_iff.mp h).infFreeCumulant_sum hφ hφ'
    (fun k _ _ _ ↦ Algebra.self_mem_adjoin_singleton R (c k)) hs

/-- *Additivity of infinitesimal free cumulants on two infinitesimally free elements*:
`κ'_s(c i + c j) = κ'_s(c i) + κ'_s(c j)` for nonempty `s`. -/
theorem IsInfinitesimalFreeElements.infFreeCumulant_add {c : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' c) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {i j : ι}
    (hij : i ≠ j) (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun _ ↦ c i + c j) s =
      infFreeCumulant φ φ' (fun _ ↦ c i) s + infFreeCumulant φ φ' (fun _ ↦ c j) s :=
  (isInfinitesimalFreeElements_iff.mp h).infFreeCumulant_add hφ hφ' hij
    (fun _ _ ↦ Algebra.self_mem_adjoin_singleton R (c i))
    (fun _ _ ↦ Algebra.self_mem_adjoin_singleton R (c j)) hs

end FevrierNicaRing

/-! ### Infinitesimal `r`/Cauchy series and infinitesimal elements -/

section InfSeries

/-- The *infinitesimal `R`-series* `r_a(z) = ∑_{n ≥ 0} κ'_{n+1}(a, …, a) z ^ n` of `a` with
respect to `(φ, φ')`. -/
def infRSeries {R A : Type*} [CommRing R] [Monoid A] (φ φ' : A → R) (a : A) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ infFreeCumulant φ φ' (fun _ : Fin (n + 1) ↦ a) univ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infRSeries`. -/
theorem infRSeries_def {R A : Type*} [CommRing R] [Monoid A] (φ φ' : A → R) (a : A) :
    infRSeries φ φ' a =
      PowerSeries.mk fun n ↦ infFreeCumulant φ φ' (fun _ : Fin (n + 1) ↦ a) univ := by
  rfl

@[simp]
theorem coeff_infRSeries {R A : Type*} [CommRing R] [Monoid A] (φ φ' : A → R) (a : A) (n : ℕ) :
    coeff n (infRSeries φ φ' a) = infFreeCumulant φ φ' (fun _ : Fin (n + 1) ↦ a) univ := by
  rw [infRSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_infRSeries {R A : Type*} [CommRing R] [Monoid A] (φ φ' : A → R) (a : A) :
    constantCoeff (infRSeries φ φ' a) = φ' a := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_infRSeries, Nat.zero_add, univ_unique,
    infFreeCumulant_singleton]

/-- The *infinitesimal reciprocal Cauchy series* `∑_{n ≥ 2} φ' (a ^ (n - 1)) z ^ n` of `a` with
respect to `φ'`, corresponding to the expansion of the infinitesimal Cauchy transform in
`z = 1 / ζ`. -/
def infCauchyRecipSeries {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R) (a : A) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n ≤ 1 then 0 else φ' (a ^ (n - 1))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.infCauchyRecipSeries`. -/
theorem infCauchyRecipSeries_def {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R) (a : A) :
    infCauchyRecipSeries φ' a = PowerSeries.mk fun n ↦ if n ≤ 1 then 0 else φ' (a ^ (n - 1)) := by
  rfl

/-- Coefficient formula for `PaperLib.ProbabilityTheory.infCauchyRecipSeries`. -/
theorem coeff_infCauchyRecipSeries {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R) (a : A)
    (n : ℕ) :
    coeff n (infCauchyRecipSeries φ' a) = if n ≤ 1 then 0 else φ' (a ^ (n - 1)) := by
  rw [infCauchyRecipSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_infCauchyRecipSeries {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R)
    (a : A) : constantCoeff (infCauchyRecipSeries φ' a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_infCauchyRecipSeries]
  simp

@[simp]
theorem coeff_one_infCauchyRecipSeries {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R)
    (a : A) : coeff 1 (infCauchyRecipSeries φ' a) = 0 := by
  rw [coeff_infCauchyRecipSeries]
  simp

@[simp]
theorem coeff_infCauchyRecipSeries_succ_succ {R A : Type*} [Semiring R] [Monoid A] (φ' : A → R)
    (a : A) (n : ℕ) :
    coeff (n + 2) (infCauchyRecipSeries φ' a) = φ' (a ^ (n + 1)) := by
  rw [coeff_infCauchyRecipSeries]
  have h : ¬(n + 2 ≤ 1) := by omega
  simp [h]

/-- *Additivity of the infinitesimal `R`-series on infinitesimally free subalgebras*. -/
theorem IsInfinitesimalFree.infRSeries_sum {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A} (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) {T : Finset ι} {a : ι → A} (ha : ∀ k ∈ T, a k ∈ B k) :
    infRSeries φ φ' (∑ k ∈ T, a k) = ∑ k ∈ T, infRSeries φ φ' (a k) := by
  ext n
  rw [coeff_infRSeries, map_sum,
    h.infFreeCumulant_sum hφ hφ' (fun k hk _ _ ↦ ha k hk) univ_nonempty]
  simp

/-- *Additivity of the infinitesimal `R`-series on two infinitesimally free subalgebras*. -/
theorem IsInfinitesimalFree.infRSeries_add {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]
    {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A} (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1)
    (hφ' : φ' 1 = 0) {i j : ι} (hij : i ≠ j) {a b : A} (ha : a ∈ B i) (hb : b ∈ B j) :
    infRSeries φ φ' (a + b) = infRSeries φ φ' a + infRSeries φ φ' b := by
  ext n
  rw [coeff_infRSeries, map_add,
    h.infFreeCumulant_add hφ hφ' hij (fun _ _ ↦ ha) (fun _ _ ↦ hb) univ_nonempty,
    coeff_infRSeries, coeff_infRSeries]

/-- *Additivity of the infinitesimal `R`-series on infinitesimally free elements*. -/
theorem IsInfinitesimalFreeElements.infRSeries_sum {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] {φ φ' : A →ₗ[R] R} {c : ι → A} (h : IsInfinitesimalFreeElements φ φ' c)
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) (T : Finset ι) :
    infRSeries φ φ' (∑ k ∈ T, c k) = ∑ k ∈ T, infRSeries φ φ' (c k) :=
  (isInfinitesimalFreeElements_iff.mp h).infRSeries_sum hφ hφ' fun k _ ↦
    Algebra.self_mem_adjoin_singleton R (c k)

/-- *Additivity of the infinitesimal `R`-series on two infinitesimally free elements*. -/
theorem IsInfinitesimalFreeElements.infRSeries_add {R A ι : Type*} [CommRing R] [Ring A]
    [Algebra R A] {φ φ' : A →ₗ[R] R} {c : ι → A} (h : IsInfinitesimalFreeElements φ φ' c)
    (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {i j : ι} (hij : i ≠ j) :
    infRSeries φ φ' (c i + c j) = infRSeries φ φ' (c i) + infRSeries φ φ' (c j) :=
  (isInfinitesimalFreeElements_iff.mp h).infRSeries_add hφ hφ' hij
    (Algebra.self_mem_adjoin_singleton R _) (Algebra.self_mem_adjoin_singleton R _)

end InfSeries

section InfinitesimalElementCumulants

/-- Every nonempty constant-tuple infinitesimal free cumulant of an infinitesimal element equals
its infinitesimal moment: `κ'_s(a, …, a) = φ' (a ^ #s)`. -/
theorem IsInfinitesimalElement.infFreeCumulant_const_eq_apply_pow {R A α : Type*} [CommRing R]
    [Monoid A] [LinearOrder α] {φ : A → R} (φ' : A → R) {a : A}
    (h : IsInfinitesimalElement φ a) {s : Finset α} (hs : s.Nonempty) :
    infFreeCumulant φ φ' (fun _ ↦ a) s = φ' (a ^ #s) := by
  rw [apply'_pow_card_eq_sum_infPartitionCumulant φ φ' a hs]
  symm
  refine (sum_eq_single_of_mem (⊤ : NoncrossingPartition s) (mem_univ _) fun π _ hπ ↦ ?_).trans ?_
  · rw [infPartitionCumulant_def, infPartitionEval_def]
    refine sum_eq_zero fun V hV ↦ ?_
    obtain ⟨B, hB⟩ := exists_mem_parts_erase_of_ne_top hπ hV
    rw [prod_eq_zero hB
      (h.freeCumulant_const_eq_zero (π.1.nonempty_of_mem_parts (mem_of_mem_erase hB))), mul_zero]
  · rw [infPartitionCumulant_def, NoncrossingPartition.coe_top, infPartitionEval_top _ _ hs]

/-- For an infinitesimal element `a`, the infinitesimal reciprocal Cauchy series satisfies
`infCauchyRecipSeries φ' a = X ^ 2 * infRSeries φ φ' a`. -/
theorem IsInfinitesimalElement.infCauchyRecipSeries_eq {R A : Type*} [CommRing R] [Monoid A]
    {φ : A → R} (φ' : A → R) {a : A} (h : IsInfinitesimalElement φ a) :
    infCauchyRecipSeries φ' a = PowerSeries.X ^ 2 * infRSeries φ φ' a := by
  ext n
  match n with
  | 0 => simp [pow_two, mul_assoc]
  | 1 => simp [pow_two, mul_assoc, coeff_succ_X_mul]
  | k + 2 =>
    rw [coeff_infCauchyRecipSeries_succ_succ, pow_two, mul_assoc, coeff_succ_X_mul,
      coeff_succ_X_mul, coeff_infRSeries]
    simpa using (h.infFreeCumulant_const_eq_apply_pow φ'
      (s := (univ : Finset (Fin (k + 1)))) univ_nonempty).symm

private theorem list_prod_mem_nonUnitalSubalgebra {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] (I : NonUnitalSubalgebra R A) :
    ∀ l : List A, l ≠ [] → (∀ x ∈ l, x ∈ I) → l.prod ∈ I
  | [], hne, _ => (hne rfl).elim
  | [x], _, hx => by simpa using hx x (by simp)
  | x :: y :: tl, _, hx => by
    rw [List.prod_cons]
    exact mul_mem (hx x (by simp))
      (list_prod_mem_nonUnitalSubalgebra I (y :: tl) (by simp) (fun z hz ↦ hx z (by simp [hz])))

private theorem apply'_prod_ofFn_eq_zero_of_mono_cumulant_eq_zero {R A ι : Type*} [CommRing R]
    [Ring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {n : ℕ} (a : Fin n → A)
    (ℓ : Fin n → ι) (ha : ∀ k, a k ∈ B (ℓ k)) (hmix : ∃ k k', ℓ k ≠ ℓ k')
    (hmono : ∀ C : Finset (Fin n), C.Nonempty → (∀ u ∈ C, ∀ v ∈ C, ℓ u = ℓ v) →
      freeCumulant φ a C = 0) :
    φ' (List.ofFn a).prod = 0 := by
  obtain ⟨k₀, k₁, hk₀₁⟩ := hmix
  have hn : n ≠ 0 := by
    rintro rfl
    exact k₀.elim0
  rw [apply'_prod_ofFn_eq_sum_infPartitionCumulant φ φ' hn a]
  refine sum_eq_zero fun π _ ↦ ?_
  by_cases hπ : π = ⊤
  · subst hπ
    rw [infPartitionCumulant_def, NoncrossingPartition.coe_top,
      infPartitionEval_top _ _ (univ_nonempty_iff.2 ⟨k₀⟩)]
    exact h.infFreeCumulant_eq_zero hφ hφ' (fun x _ ↦ ha x) (mem_univ k₀) (mem_univ k₁) hk₀₁
  · rw [infPartitionCumulant_def, infPartitionEval_def]
    refine sum_eq_zero fun V hV ↦ ?_
    obtain ⟨C, hC⟩ := exists_mem_parts_erase_of_ne_top hπ hV
    have hCzero : freeCumulant φ a C = 0 := by
      by_cases hCmix : ∃ u ∈ C, ∃ v ∈ C, ℓ u ≠ ℓ v
      · obtain ⟨u, hu, v, hv, huv⟩ := hCmix
        exact h.isFreelyIndependent.freeCumulant_eq_zero hφ (fun x _ ↦ ha x) hu hv huv
      · push Not at hCmix
        exact hmono C (π.1.nonempty_of_mem_parts (mem_of_mem_erase hC)) hCmix
    rw [prod_eq_zero hC hCzero, mul_zero]

/-- Vanishing of mixed infinitesimal moments for non-unital subalgebras contained in `ker φ`
inside infinitesimally free unital subalgebras `B`: if `I i ≤ B i` are non-unital subalgebras on
which `φ` vanishes, `a k ∈ I (ℓ k)`, and not all labels `ℓ k` agree, then
`φ' (List.ofFn a).prod = 0`. -/
theorem IsInfinitesimalFree.apply'_prod_eq_zero_of_nonUnitalSubalgebra {R A ι : Type*}
    [CommRing R] [Ring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0)
    (I : ι → NonUnitalSubalgebra R A) (hIB : ∀ i, ∀ x ∈ I i, x ∈ B i)
    (hIφ : ∀ i, ∀ x ∈ I i, φ x = 0) {n : ℕ} (a : Fin n → A) (ℓ : Fin n → ι)
    (ha : ∀ k, a k ∈ I (ℓ k)) (hmix : ∃ k k', ℓ k ≠ ℓ k') :
    φ' (List.ofFn a).prod = 0 := by
  refine apply'_prod_ofFn_eq_zero_of_mono_cumulant_eq_zero h hφ hφ' a ℓ
    (fun k ↦ hIB (ℓ k) (a k) (ha k)) hmix fun C hC hmono ↦ ?_
  obtain ⟨u₀, hu₀⟩ := hC
  rw [freeCumulant_eq_sum_mu_mul_partitionMoment]
  refine sum_eq_zero fun σ _ ↦ ?_
  have hD := σ.1.part_mem.2 hu₀
  have hDne : (σ.1.part u₀).Nonempty := σ.1.nonempty_of_mem_parts hD
  have hDmem : ((σ.1.part u₀).sort.map a).prod ∈ I (ℓ u₀) := by
    refine list_prod_mem_nonUnitalSubalgebra (I (ℓ u₀)) _ ?_ ?_
    · obtain ⟨u, hu⟩ := hDne
      exact List.ne_nil_of_mem (List.mem_map_of_mem ((mem_sort _).2 hu))
    · simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      have huC : u ∈ C := σ.1.le hD ((mem_sort _).1 hu)
      rw [← hmono u huC u₀ hu₀]
      exact ha u
  rw [partitionMoment_def, prod_eq_zero hD (hIφ (ℓ u₀) _ hDmem), mul_zero]

/-- Vanishing of mixed infinitesimal moments for infinitesimal elements chosen from infinitesimally
free unital subalgebras: if `c i ∈ B i` is infinitesimal for `φ` for each `i`, and `ℓ : Fin n → ι`
is non-constant, then `φ' (List.ofFn (c ∘ ℓ)).prod = 0`. -/
theorem IsInfinitesimalFree.apply'_prod_comp_eq_zero_of_isInfinitesimalElement {R A ι : Type*}
    [CommRing R] [Ring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {B : ι → Subalgebra R A}
    (h : IsInfinitesimalFree φ φ' B) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0) {c : ι → A}
    (hcB : ∀ i, c i ∈ B i) (hc : ∀ i, IsInfinitesimalElement φ (c i)) {n : ℕ} (ℓ : Fin n → ι)
    (hmix : ∃ k k', ℓ k ≠ ℓ k') :
    φ' (List.ofFn (c ∘ ℓ)).prod = 0 := by
  refine apply'_prod_ofFn_eq_zero_of_mono_cumulant_eq_zero h hφ hφ' (c ∘ ℓ) ℓ
    (fun k ↦ hcB (ℓ k)) hmix fun C hC hmono ↦ ?_
  obtain ⟨u₀, hu₀⟩ := hC
  have heq : Set.EqOn (c ∘ ℓ) (fun _ ↦ c (ℓ u₀)) C := fun u hu ↦ by
    simp [Function.comp_apply, hmono u hu u₀ hu₀]
  rw [freeCumulant_congr φ heq]
  exact (hc (ℓ u₀)).freeCumulant_const_eq_zero ⟨u₀, hu₀⟩

/-- Vanishing of mixed infinitesimal moments for infinitesimally free infinitesimal elements: if
`c : ι → A` are infinitesimally freely independent with `φ 1 = 1`, `φ' 1 = 0`, each `c i` is
infinitesimal for `φ`, and `ℓ : Fin n → ι` is non-constant, then
`φ' (List.ofFn (c ∘ ℓ)).prod = 0`. -/
theorem IsInfinitesimalFreeElements.apply'_prod_eq_zero_of_isInfinitesimalElement {R A ι : Type*}
    [CommRing R] [Ring A] [Algebra R A] {φ φ' : A →ₗ[R] R} {c : ι → A}
    (h : IsInfinitesimalFreeElements φ φ' c) (hφ : φ 1 = 1) (hφ' : φ' 1 = 0)
    (hc : ∀ i, IsInfinitesimalElement φ (c i)) {n : ℕ} (ℓ : Fin n → ι)
    (hmix : ∃ k k', ℓ k ≠ ℓ k') :
    φ' (List.ofFn (c ∘ ℓ)).prod = 0 :=
  (isInfinitesimalFreeElements_iff.mp h).apply'_prod_comp_eq_zero_of_isInfinitesimalElement
    hφ hφ' (fun i ↦ Algebra.self_mem_adjoin_singleton R (c i)) hc ℓ hmix

end InfinitesimalElementCumulants

/-! ### Non-vacuity witnesses -/

section Witnesses

open DualNumber

/-- Non-vacuity witness on `DualNumber ℚ`: `(fstHom, sndHom)` and `ε` give a normalized
infinitesimal probability space where `ε` is an infinitesimal element with nonzero
`infFreeCumulant`, nonzero `infRSeries`, `κ'_2(ε, ε) = φ' (ε ^ 2)`, and vanishing mixed
`infFreeCumulant` for infinitesimally free `(ε, ε)`. -/
theorem exists_infFreeCumulant_witness_dualNumber :
    ∃ (φ φ' : DualNumber ℚ →ₗ[ℚ] ℚ) (a : DualNumber ℚ),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ IsInfinitesimalElement φ a ∧
      infFreeCumulant φ φ' (fun _ : Fin 1 ↦ a) univ ≠ 0 ∧
      infRSeries φ φ' a ≠ 0 ∧
      infFreeCumulant φ φ' (fun _ : Fin 2 ↦ a) univ = φ' (a ^ 2) ∧
      IsInfinitesimalFreeElements φ φ' (fun _ : Fin 2 ↦ a) ∧
      infFreeCumulant φ φ' (fun _ : Fin 2 ↦ a) univ = 0 := by
  let φ : DualNumber ℚ →ₗ[ℚ] ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap
  let φ' : DualNumber ℚ →ₗ[ℚ] ℚ := TrivSqZeroExt.sndHom ℚ ℚ
  have hφ : φ 1 = 1 := rfl
  have hφ' : φ' 1 = 0 := rfl
  have hinf : IsInfinitesimalElement φ (ε : DualNumber ℚ) :=
    isInfinitesimalElement_iff.mpr fun n hn ↦ by
      change ((ε : DualNumber ℚ) ^ n).fst = 0
      rw [TrivSqZeroExt.fst_pow, DualNumber.fst_eps, zero_pow (by omega)]
  have hinr_prod : ∀ l : List (DualNumber ℚ), 2 ≤ l.length → (∀ x ∈ l, x.fst = 0) →
      l.prod = 0 := by
    intro l hlen h0
    rcases l with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · simp at hlen
    · simp at hlen
    · have hxy : x * y = 0 := by ext <;> simp [h0 x (by simp), h0 y (by simp)]
      rw [List.prod_cons, List.prod_cons, ← mul_assoc, hxy, zero_mul]
  have hfree : IsInfinitesimalFree φ φ' (fun _ : Fin 2 ↦ ⊤) := by
    refine isInfinitesimalFree_of_freeCumulant_eq_zero hφ fun n b ℓ _ k k' hkk' ↦ ?_
    have hn : 1 < #(univ : Finset (Fin n)) :=
      one_lt_card.2 ⟨k, mem_univ k, k', mem_univ k', ne_of_apply_ne ℓ hkk'⟩
    let b' : Fin n → DualNumber ℚ := fun i ↦ b i + algebraMap ℚ (DualNumber ℚ) (-φ (b i))
    have hb'_fst : ∀ i, (b' i).fst = 0 := fun i ↦ by
      simp [b', φ, Algebra.algebraMap_eq_smul_one]
    have hshift1 : freeCumulant φ b univ = freeCumulant φ b' univ :=
      (freeCumulant_add_algebraMap φ b hφ (fun i ↦ -φ (b i)) hn).symm
    have hshift2 : infFreeCumulant φ φ' b univ = infFreeCumulant φ φ' b' univ :=
      (infFreeCumulant_add_algebraMap hφ hφ' b (fun i ↦ -φ (b i)) hn).symm
    have hblock_φ : ∀ B : Finset (Fin n), B.Nonempty → φ (B.sort.map b').prod = 0 := by
      intro B hB
      rcases (Finset.one_le_card.2 hB).eq_or_lt with h1 | h2
      · obtain ⟨i, rfl⟩ := card_eq_one.1 h1.symm
        simpa [φ] using hb'_fst i
      · rw [hinr_prod _ (by simpa using Nat.succ_le_of_lt h2) (by
            simp only [List.mem_map]
            rintro _ ⟨i, _, rfl⟩
            exact hb'_fst i), map_zero]
    have hpm1 : ∀ π : NoncrossingPartition (univ : Finset (Fin n)),
        partitionMoment φ b' π.1 = 0 := fun π ↦ by
      rw [partitionMoment_def]
      obtain ⟨B, hB⟩ : π.1.parts.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finpartition.parts_eq_empty_iff.1 hemp
        rw [this] at hn
        simp at hn
      exact prod_eq_zero hB (hblock_φ B (π.1.nonempty_of_mem_parts hB))
    have hpm2 : ∀ π : NoncrossingPartition (univ : Finset (Fin n)),
        infPartitionMoment φ φ' b' π.1 = 0 := fun π ↦ by
      rw [infPartitionMoment_def, infPartitionEval_def]
      refine sum_eq_zero fun V hV ↦ ?_
      by_cases hV1 : #V = 1
      · have hπne : π ≠ ⊤ := by
          rintro rfl
          rw [NoncrossingPartition.coe_top,
            Finpartition.parts_top (card_pos.1 (by omega)).ne_empty, mem_singleton] at hV
          rw [hV] at hV1
          omega
        obtain ⟨B, hB⟩ := exists_mem_parts_erase_of_ne_top hπne hV
        rw [prod_eq_zero hB (hblock_φ B (π.1.nonempty_of_mem_parts (mem_of_mem_erase hB))),
          mul_zero]
      · have hV2 : 2 ≤ #V := by
          have := Finset.one_le_card.2 (π.1.nonempty_of_mem_parts hV)
          omega
        rw [hinr_prod _ (by simpa using hV2) (by
            simp only [List.mem_map]
            rintro _ ⟨i, _, rfl⟩
            exact hb'_fst i), map_zero, zero_mul]
    rw [hshift1, hshift2, freeCumulant_eq_sum_mu_mul_partitionMoment, infFreeCumulant_def]
    exact ⟨sum_eq_zero fun π _ ↦ by rw [hpm1 π, mul_zero],
      sum_eq_zero fun π _ ↦ by rw [hpm2 π, mul_zero]⟩
  have hfree_el : IsInfinitesimalFreeElements φ φ' (fun _ : Fin 2 ↦ (ε : DualNumber ℚ)) :=
    isInfinitesimalFreeElements_iff.mpr (hfree.mono fun _ ↦ le_top)
  refine ⟨φ, φ', (ε : DualNumber ℚ), hφ, hφ', hinf, ?_, ?_, ?_, hfree_el, ?_⟩
  · rw [univ_unique, infFreeCumulant_singleton]
    simp [φ']
  · intro h0
    have h := congrArg constantCoeff h0
    rw [constantCoeff_infRSeries, map_zero] at h
    simp [φ'] at h
  · simpa using hinf.infFreeCumulant_const_eq_apply_pow φ' (s := (univ : Finset (Fin 2)))
      univ_nonempty
  · exact hfree.infFreeCumulant_eq_zero hφ hφ' (ℓ := id) (fun _ _ ↦ trivial)
      (mem_univ (0 : Fin 2)) (mem_univ (1 : Fin 2)) (by decide)

/-- Non-vacuity witness on `Polynomial ℚ`: `φ = lcoeff 0`, `φ' = lcoeff 2`, and `Polynomial.X`
give an infinitesimal element whose second infinitesimal free cumulant `κ'_2(X, X) = 1 ≠ 0` and
whose degree-1 coefficient of `infRSeries` is nonzero. -/
theorem exists_infFreeCumulant_const_ne_zero_polynomial :
    ∃ (φ φ' : Polynomial ℚ →ₗ[ℚ] ℚ) (a : Polynomial ℚ),
      φ 1 = 1 ∧ φ' 1 = 0 ∧ IsInfinitesimalElement φ a ∧
      infFreeCumulant φ φ' (fun _ : Fin 2 ↦ a) univ = 1 ∧
      coeff 1 (infRSeries φ φ' a) = 1 := by
  let φ : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 0
  let φ' : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lcoeff ℚ 2
  have hinf : IsInfinitesimalElement φ (Polynomial.X : Polynomial ℚ) :=
    isInfinitesimalElement_iff.mpr fun n hn ↦ by
      have hne : (0 : ℕ) ≠ n := by omega
      simp [φ, Polynomial.coeff_X_pow, hne]
  have hk2 : infFreeCumulant φ φ' (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial ℚ)) univ = 1 := by
    rw [hinf.infFreeCumulant_const_eq_apply_pow φ' univ_nonempty]
    simp [φ', Polynomial.coeff_X_pow]
  refine ⟨φ, φ', Polynomial.X, by simp [φ], by simp [φ', Polynomial.coeff_one], hinf, hk2, ?_⟩
  rw [coeff_infRSeries]
  exact hk2

end Witnesses

end PaperLib.ProbabilityTheory
