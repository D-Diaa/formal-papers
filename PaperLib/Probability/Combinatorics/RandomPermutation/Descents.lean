/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Moments.Variance
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

/-!
# Relative-Order Marginals, Inverse Descents, and Descent Moments of Uniform Permutations

Relative-order marginal probabilities, inverse-descent equidistribution, modular Eulerian
residue laws, and exact first and second central moments of the descent and inverse-descent
statistics under `Equiv.Perm.uniformMeasure`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Relative-order marginals on finite linearly ordered types**: Explicit subgroup-factorization
   bijection counting permutations strictly increasing on disjoint subsets $s, t \subseteq \alpha$,
   yielding exact inverse-factorial probabilities for `StrictMonoOn` and `StrictAntiOn` on one or
   two disjoint subsets (for both $\sigma$ and $\sigma^{-1}$), together with concrete tuple
   specializations for $2$-, $3$-, $4$-, and $5$-element chains and disjoint pairs of chains.
2. **Inverse descent count and Eulerian residue laws**: Definition
   `PaperLib.Equiv.Perm.invDescentCount` with its basic API, equality of pushforward laws of
   `invDescentCount` and `descentCount` under `uniformMeasure (Fin n)`, exact Eulerian point-mass
   probabilities, and modular residue laws for $\mathrm{des}(\sigma) \equiv k \pmod b$ and
   $\mathrm{des}(\sigma^{-1}) \equiv k \pmod b$.
3. **Exact mean and variance of descents and inverse descents**: Linearity of expectation on
   adjacent descent indicators giving $\mathbb{E}[\mathrm{des}] = (n - 1) / 2$ ($n \ge 1$) and
   exact $1$-dependent indicator covariance calculation giving
   $\mathrm{Var}(\mathrm{des}) = (n + 1) / 12$ ($n \ge 2$), together with the identical mean and
   variance for `invDescentCount`.

## Main definitions

- `PaperLib.Equiv.Perm.invDescentCount`: inverse descent count $\mathrm{des}(\sigma^{-1})$ of a
  permutation on `Fin n`.

## Main results

- `PaperLib.Equiv.Perm.card_filter_strictMonoOn_two_disjoint`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_strictMonoOn_two_disjoint`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_strictMonoOn`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_strictAntiOn_two_disjoint`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_strictAntiOn`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_inv_strictMonoOn_two_disjoint`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_inv_strictMonoOn`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_inv_strictAntiOn_two_disjoint`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_inv_strictAntiOn`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_two`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_three`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_four`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_five`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_two_and_two`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_two_and_three`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_lt_three_and_three`.
- `PaperLib.Equiv.Perm.invDescentCount_def`,
  `PaperLib.Equiv.Perm.invDescentCount_inv`,
  `PaperLib.Equiv.Perm.invDescentCount_le_pred`,
  `PaperLib.Equiv.Perm.invDescentCount_succ_eq_card_filter`,
  `PaperLib.Equiv.Perm.map_invDescentCount_uniformMeasure`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_descentCount_eq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_invDescentCount_eq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_descentCount_modEq`,
  `PaperLib.Equiv.Perm.uniformMeasure_real_invDescentCount_modEq`.
- `PaperLib.Equiv.Perm.integral_descentCount_uniformMeasure`,
  `PaperLib.Equiv.Perm.variance_descentCount_uniformMeasure`,
  `PaperLib.Equiv.Perm.integral_invDescentCount_uniformMeasure`,
  `PaperLib.Equiv.Perm.variance_invDescentCount_uniformMeasure`.

## References

- M. Bóna, *Combinatorics of Permutations*, 3rd ed., Chapman and Hall/CRC, 2022,
  `doi:10.1201/9780429274107`.
- D. Chebikin, *Variations on Descents and Inversions in Permutations*, Electron. J. Combin. **15**
  (2008), no. 1, `doi:10.37236/856`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  `doi:10.1017/cbo9780511801655`.
- S. Park, *Inverse descents of $r$-multipermutations*, Discrete Math. **132** (1994), no. 1–3,
  215–229, `doi:10.1016/0012-365x(94)90239-9`.
- S. Tanny, *A probabilistic interpretation of Eulerian numbers*, Duke Math. J. **40** (1973),
  no. 4, 717–722, `doi:10.1215/s0012-7094-73-04065-9`.
-/

public section

open Equiv Equiv.Perm MeasureTheory ProbabilityTheory Set
open scoped ENNReal Finset Nat

namespace PaperLib.Equiv.Perm

section RelativeOrderMarginals

section ExtendDisjoint

variable {α : Type*}

/-- Extend permutations on disjoint finsets `s` and `t` by the identity outside `s ∪ t` using
`Equiv.Perm.extendDomain`. -/
private def extendDisjointPerm [DecidableEq α] {s t : Finset α}
    (πs : Perm {x // x ∈ s}) (πt : Perm {x // x ∈ t}) : Perm α :=
  πs.extendDomain (Equiv.refl {x // x ∈ s}) * πt.extendDomain (Equiv.refl {x // x ∈ t})

private lemma extendDisjointPerm_apply_left [DecidableEq α] {s t : Finset α}
    (hst : _root_.Disjoint s t) (πs : Perm {x // x ∈ s}) (πt : Perm {x // x ∈ t})
    {x : α} (hx : x ∈ s) :
    extendDisjointPerm πs πt x = (πs ⟨x, hx⟩).1 := by
  have hnt : x ∉ t := Finset.disjoint_left.mp hst hx
  simp [extendDisjointPerm, Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ hnt,
    Equiv.Perm.extendDomain_apply_subtype _ _ hx]

private lemma extendDisjointPerm_apply_right [DecidableEq α] {s t : Finset α}
    (hst : _root_.Disjoint s t) (πs : Perm {x // x ∈ s}) (πt : Perm {x // x ∈ t})
    {x : α} (hx : x ∈ t) :
    extendDisjointPerm πs πt x = (πt ⟨x, hx⟩).1 := by
  have hns : (πt ⟨x, hx⟩).1 ∉ s := Finset.disjoint_right.mp hst (πt ⟨x, hx⟩).2
  simp [extendDisjointPerm, Perm.mul_apply, Equiv.Perm.extendDomain_apply_subtype _ _ hx,
    Equiv.Perm.extendDomain_apply_not_subtype _ _ hns]

private lemma extendDisjointPerm_apply_notMem [DecidableEq α] {s t : Finset α}
    (πs : Perm {x // x ∈ s}) (πt : Perm {x // x ∈ t}) {x : α} (hs : x ∉ s) (ht : x ∉ t) :
    extendDisjointPerm πs πt x = x := by
  simp [extendDisjointPerm, Perm.mul_apply, Equiv.Perm.extendDomain_apply_not_subtype _ _ ht,
    Equiv.Perm.extendDomain_apply_not_subtype _ _ hs]

end ExtendDisjoint

variable {α : Type*} [LinearOrder α]

/-- The unique permutation `π` of `{x // x ∈ s}` making `σ ∘ π` strictly increasing on `s`. -/
private noncomputable def sortSubPerm [DecidableEq α] (σ : Perm α) (s : Finset α) :
    Perm {x // x ∈ s} :=
  let e1 : Fin #s ≃o {x // x ∈ s} := Finset.orderIsoOfFin s rfl
  let e2 : Fin #s ≃o {y // y ∈ s.image σ} :=
    Finset.orderIsoOfFin (s.image σ) (Finset.card_image_of_injective s σ.injective)
  let eσ : {x // x ∈ s} ≃ {y // y ∈ s.image σ} :=
    { toFun := fun x ↦ ⟨σ x.1, Finset.mem_image_of_mem σ x.2⟩
      invFun := fun y ↦ ⟨σ.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2; simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1) }
  (e1.toEquiv.symm.trans e2.toEquiv).trans eσ.symm

private lemma sortSubPerm_strictMono [DecidableEq α] (σ : Perm α) (s : Finset α) :
    StrictMono (fun x : {x // x ∈ s} ↦ σ (sortSubPerm σ s x).1) := by
  intro a b hab
  simp only [sortSubPerm, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  have h1 : (Finset.orderIsoOfFin s rfl).symm a < (Finset.orderIsoOfFin s rfl).symm b :=
    (Finset.orderIsoOfFin s rfl).symm.strictMono hab
  have h2 := (Finset.orderIsoOfFin (s.image σ)
    (Finset.card_image_of_injective s σ.injective)).strictMono h1
  simpa [Subtype.mk_lt_mk] using h2

private lemma strictMono_comp_perm_unique {β : Type*} [LinearOrder β] [Finite β]
    {f : β → α} (hf : StrictMono f) {π : Perm β} (hπ : StrictMono (f ∘ π)) : π = 1 := by
  have hπ_mono : StrictMono π := fun _ _ hab ↦ hf.lt_iff_lt.mp (hπ hab)
  let e : β ≃o β := { toEquiv := π, map_rel_iff' := fun {a b} ↦ hπ_mono.le_iff_le }
  have hid : e = OrderIso.refl β := Subsingleton.elim _ _
  ext x; exact congrArg (fun g : β ≃o β ↦ g x) hid

private lemma perm_mul_sortSubPerm_eq_one [DecidableEq α] {s : Finset α}
    {σ τ : Perm α} {π : Perm {x // x ∈ s}} (hσs : StrictMonoOn σ s)
    (hτ : ∀ x : {x // x ∈ s}, τ (sortSubPerm τ s x).1 = σ ((π * sortSubPerm τ s) x).1) :
    π * sortSubPerm τ s = 1 := by
  refine strictMono_comp_perm_unique (fun (a b : {x // x ∈ s}) hab ↦ hσs a.2 b.2 hab)
    (fun a b hab ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← hτ a, ← hτ b]
  exact sortSubPerm_strictMono τ s hab

/-- Canonical bijection factoring `Perm α` into permutations strictly increasing on two disjoint
finsets `s` and `t`, times internal reorderings of `s` and `t`. -/
private noncomputable def strictMonoOnTwoDisjointEquiv [DecidableEq α] {s t : Finset α}
    (hst : _root_.Disjoint s t) :
    {σ : Perm α // StrictMonoOn σ s ∧ StrictMonoOn σ t} ×
      (Perm {x // x ∈ s} × Perm {x // x ∈ t}) ≃ Perm α where
  toFun p := p.1.1 * extendDisjointPerm p.2.1 p.2.2
  invFun τ :=
    let πs := sortSubPerm τ s
    let πt := sortSubPerm τ t
    let σ := τ * extendDisjointPerm πs πt
    ⟨⟨σ,
      fun a ha b hb hab ↦ by
        simp only [σ, Perm.mul_apply, extendDisjointPerm_apply_left hst πs πt ha,
          extendDisjointPerm_apply_left hst πs πt hb]
        exact sortSubPerm_strictMono τ s (Subtype.mk_lt_mk.mpr hab),
      fun a ha b hb hab ↦ by
        simp only [σ, Perm.mul_apply, extendDisjointPerm_apply_right hst πs πt ha,
          extendDisjointPerm_apply_right hst πs πt hb]
        exact sortSubPerm_strictMono τ t (Subtype.mk_lt_mk.mpr hab)⟩,
      (πs.symm, πt.symm)⟩
  left_inv p := by
    rcases p with ⟨⟨σ, hσs, hσt⟩, ⟨πs, πt⟩⟩
    set τ := σ * extendDisjointPerm πs πt
    -- Step 1: By order-automorphism rigidity on `s` and `t`, `πs * sortSubPerm τ s = 1`
    -- and `πt * sortSubPerm τ t = 1`.
    have hs1 : πs * sortSubPerm τ s = 1 := perm_mul_sortSubPerm_eq_one hσs fun x ↦ by
      simp [τ, Perm.mul_apply, extendDisjointPerm_apply_left hst πs πt (sortSubPerm τ s x).2]
    have ht1 : πt * sortSubPerm τ t = 1 := perm_mul_sortSubPerm_eq_one hσt fun x ↦ by
      simp [τ, Perm.mul_apply, extendDisjointPerm_apply_right hst πs πt (sortSubPerm τ t x).2]
    have hps_eq : (sortSubPerm τ s).symm = πs := inv_eq_of_mul_eq_one_left hs1
    have hpt_eq : (sortSubPerm τ t).symm = πt := inv_eq_of_mul_eq_one_left ht1
    -- Step 2: Recompose `τ * extendDisjointPerm (sortSubPerm τ s) (sortSubPerm τ t) = σ`
    -- pointwise on `s`, `t`, and `α \ (s ∪ t)`.
    have hσ_eq : τ * extendDisjointPerm (sortSubPerm τ s) (sortSubPerm τ t) = σ := by
      ext x; simp only [τ, Perm.mul_apply]
      by_cases hs : x ∈ s
      · rw [extendDisjointPerm_apply_left hst _ _ hs,
          extendDisjointPerm_apply_left hst _ _ (sortSubPerm τ s ⟨x, hs⟩).2]
        exact congrArg (fun y : {z // z ∈ s} ↦ σ y.1)
          (show (πs * sortSubPerm τ s) ⟨x, hs⟩ = ⟨x, hs⟩ by rw [hs1]; rfl)
      · by_cases ht : x ∈ t
        · rw [extendDisjointPerm_apply_right hst _ _ ht,
            extendDisjointPerm_apply_right hst _ _ (sortSubPerm τ t ⟨x, ht⟩).2]
          exact congrArg (fun y : {z // z ∈ t} ↦ σ y.1)
            (show (πt * sortSubPerm τ t) ⟨x, ht⟩ = ⟨x, ht⟩ by rw [ht1]; rfl)
        · rw [extendDisjointPerm_apply_notMem _ _ hs ht,
            extendDisjointPerm_apply_notMem _ _ hs ht]
    exact Prod.ext (Subtype.ext hσ_eq) (Prod.ext hps_eq hpt_eq)
  right_inv τ := by
    ext x; simp only [Perm.mul_apply]
    by_cases hs : x ∈ s
    · rw [extendDisjointPerm_apply_left hst _ _ hs,
        extendDisjointPerm_apply_left hst _ _ ((sortSubPerm τ s).symm ⟨x, hs⟩).2]; simp
    · by_cases ht : x ∈ t
      · rw [extendDisjointPerm_apply_right hst _ _ ht,
          extendDisjointPerm_apply_right hst _ _ ((sortSubPerm τ t).symm ⟨x, ht⟩).2]; simp
      · rw [extendDisjointPerm_apply_notMem _ _ hs ht,
          extendDisjointPerm_apply_notMem _ _ hs ht]

/-- On a finite linearly ordered type $\alpha$, for disjoint finsets $s, t \subseteq \alpha$,
the number of permutations strictly increasing on both $s$ and $t$ satisfies
$|\{\sigma \in \mathrm{Perm}(\alpha) \mid \mathrm{StrictMonoOn}\ \sigma\ s \wedge
\mathrm{StrictMonoOn}\ \sigma\ t\}| \cdot (|s|! \cdot |t|!) = |\alpha|!$. -/
theorem card_filter_strictMonoOn_two_disjoint [Fintype α] {s t : Finset α}
    (hst : _root_.Disjoint s t) :
    #{σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ t} * ((#s)! * (#t)!) =
      (Fintype.card α)! := by
  classical
  have hcard : Nat.card
      ({σ : Perm α // StrictMonoOn σ s ∧ StrictMonoOn σ t} ×
        (Perm {x // x ∈ s} × Perm {x // x ∈ t})) =
      Nat.card (Perm α) := Nat.card_congr (strictMonoOnTwoDisjointEquiv hst)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_perm,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe, Fintype.card_subtype] at hcard
  exact hcard

/-- The order-reversing bijection on `α`. -/
private noncomputable def revOrderPerm [Fintype α] : Perm α :=
  let e : Fin (Fintype.card α) ≃o α := Fintype.orderIsoFinOfCardEq (α := α) rfl
  e.toEquiv.symm.trans (Fin.revPerm.trans e.toEquiv)

private lemma revOrderPerm_strictAnti [Fintype α] : StrictAnti (revOrderPerm (α := α)) :=
    fun _ _ hab ↦ by
  simp only [revOrderPerm, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  exact (Fintype.orderIsoFinOfCardEq (α := α) rfl).strictMono <|
    Fin.rev_lt_rev.mpr ((Fintype.orderIsoFinOfCardEq (α := α) rfl).symm.strictMono hab)

private lemma strictAntiOn_iff_strictMonoOn_revOrderPerm [Fintype α] (σ : Perm α)
    (s : Finset α) :
    StrictAntiOn σ s ↔ StrictMonoOn (revOrderPerm * σ : Perm α) s := by
  constructor
  · intro h a ha b hb hab
    change revOrderPerm (σ a) < revOrderPerm (σ b)
    exact revOrderPerm_strictAnti (h ha hb hab)
  · intro h a ha b hb hab
    have hlt : revOrderPerm (σ a) < revOrderPerm (σ b) := h ha hb hab
    exact revOrderPerm_strictAnti.lt_iff_gt.mp hlt

section WithMeasure

variable [Finite α]

/-- Relative-order marginal for two disjoint finsets: for disjoint $s, t \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictMonoOn}\ \sigma\ s \wedge \mathrm{StrictMonoOn}\ \sigma\ t) =
(|s|! \cdot |t|!)^{-1}$. -/
theorem uniformMeasure_real_strictMonoOn_two_disjoint {s t : Finset α} (hst : _root_.Disjoint s t)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ t} =
      (((#s)! : ℝ) * ((#t)! : ℝ))⁻¹ := by
  classical
  let _instF : Fintype α := Fintype.ofFinite α
  rw [uniformMeasure_real_setOf]
  have hcount : (#{σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ t} : ℝ) *
      (((#s)! : ℝ) * ((#t)! : ℝ)) = ((Fintype.card α)! : ℝ) := by
    exact_mod_cast card_filter_strictMonoOn_two_disjoint hst
  have hfac : ((Fintype.card α)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hst0 : ((#s)! : ℝ) * ((#t)! : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [div_eq_iff hfac, eq_inv_mul_iff_mul_eq₀ hst0, mul_comm, hcount]

/-- Relative-order marginal for a single finset: for any $s \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictMonoOn}\ \sigma\ s) = (|s|!)^{-1}$. -/
theorem uniformMeasure_real_strictMonoOn (s : Finset α)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMonoOn σ s} = ((#s)! : ℝ)⁻¹ := by
  have heq : {σ : Perm α | StrictMonoOn σ s} =
      {σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ (∅ : Finset α)} := by
    ext σ; simp [StrictMonoOn]
  rw [heq, uniformMeasure_real_strictMonoOn_two_disjoint (Finset.disjoint_empty_right s)]; simp

/-- Decreasing relative-order marginal for disjoint finsets: for disjoint $s, t \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictAntiOn}\ \sigma\ s \wedge \mathrm{StrictAntiOn}\ \sigma\ t) =
(|s|! \cdot |t|!)^{-1}$. -/
theorem uniformMeasure_real_strictAntiOn_two_disjoint {s t : Finset α} (hst : _root_.Disjoint s t)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictAntiOn σ s ∧ StrictAntiOn σ t} =
      (((#s)! : ℝ) * ((#t)! : ℝ))⁻¹ := by
  let _instF : Fintype α := Fintype.ofFinite α
  let A : Set (Perm α) := {σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ t}
  have hpre : (revOrderPerm * ·) ⁻¹' A =
      {σ : Perm α | StrictAntiOn σ s ∧ StrictAntiOn σ t} := by
    ext σ; simp only [mem_preimage, mem_ofPred_eq, A,
      strictAntiOn_iff_strictMonoOn_revOrderPerm]
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hf : Measurable (revOrderPerm * · : Perm α → Perm α) := measurable_of_finite _
  rw [← hpre, measureReal_def, ← Measure.map_apply hf hmeas, map_mulLeft_uniformMeasure,
    ← measureReal_def]
  exact uniformMeasure_real_strictMonoOn_two_disjoint hst

/-- Decreasing relative-order marginal for a single finset: for any $s \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictAntiOn}\ \sigma\ s) = (|s|!)^{-1}$. -/
theorem uniformMeasure_real_strictAntiOn (s : Finset α)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictAntiOn σ s} = ((#s)! : ℝ)⁻¹ := by
  have heq : {σ : Perm α | StrictAntiOn σ s} =
      {σ : Perm α | StrictAntiOn σ s ∧ StrictAntiOn σ (∅ : Finset α)} := by
    ext σ; simp [StrictAntiOn]
  rw [heq, uniformMeasure_real_strictAntiOn_two_disjoint (Finset.disjoint_empty_right s)]; simp

omit [LinearOrder α] in
private lemma uniformMeasure_real_preimage_inv (A : Set (Perm α))
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real ((·⁻¹) ⁻¹' A) = (uniformMeasure α).real A := by
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hf : Measurable (·⁻¹ : Perm α → Perm α) := measurable_of_finite _
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf hmeas, map_inv_uniformMeasure]

/-- Inverse-permutation relative-order marginal for two disjoint finsets: for disjoint
$s, t \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictMonoOn}\ \sigma^{-1}\ s \wedge \mathrm{StrictMonoOn}\ \sigma^{-1}\ t)
= (|s|! \cdot |t|!)^{-1}$. -/
theorem uniformMeasure_real_inv_strictMonoOn_two_disjoint {s t : Finset α}
    (hst : _root_.Disjoint s t) [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMonoOn (σ⁻¹ : Perm α) s ∧
        StrictMonoOn (σ⁻¹ : Perm α) t} =
      (((#s)! : ℝ) * ((#t)! : ℝ))⁻¹ := by
  change (uniformMeasure α).real
      ((·⁻¹) ⁻¹' {σ : Perm α | StrictMonoOn σ s ∧ StrictMonoOn σ t}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_strictMonoOn_two_disjoint hst

/-- Inverse-permutation relative-order marginal for a single finset: for any $s \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictMonoOn}\ \sigma^{-1}\ s) = (|s|!)^{-1}$. -/
theorem uniformMeasure_real_inv_strictMonoOn (s : Finset α)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMonoOn (σ⁻¹ : Perm α) s} = ((#s)! : ℝ)⁻¹ := by
  change (uniformMeasure α).real ((·⁻¹) ⁻¹' {σ : Perm α | StrictMonoOn σ s}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_strictMonoOn s

/-- Inverse-permutation decreasing relative-order marginal for two disjoint finsets: for disjoint
$s, t \subseteq \alpha$,
$\mathbb{P}(\mathrm{StrictAntiOn}\ \sigma^{-1}\ s \wedge \mathrm{StrictAntiOn}\ \sigma^{-1}\ t)
= (|s|! \cdot |t|!)^{-1}$. -/
theorem uniformMeasure_real_inv_strictAntiOn_two_disjoint {s t : Finset α}
    (hst : _root_.Disjoint s t) [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictAntiOn (σ⁻¹ : Perm α) s ∧
        StrictAntiOn (σ⁻¹ : Perm α) t} =
      (((#s)! : ℝ) * ((#t)! : ℝ))⁻¹ := by
  change (uniformMeasure α).real
      ((·⁻¹) ⁻¹' {σ : Perm α | StrictAntiOn σ s ∧ StrictAntiOn σ t}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_strictAntiOn_two_disjoint hst

/-- Inverse-permutation decreasing relative-order marginal for a single finset: for any
$s \subseteq \alpha$, $\mathbb{P}(\mathrm{StrictAntiOn}\ \sigma^{-1}\ s) = (|s|!)^{-1}$. -/
theorem uniformMeasure_real_inv_strictAntiOn (s : Finset α)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictAntiOn (σ⁻¹ : Perm α) s} = ((#s)! : ℝ)⁻¹ := by
  change (uniformMeasure α).real ((·⁻¹) ⁻¹' {σ : Perm α | StrictAntiOn σ s}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_strictAntiOn s

omit [LinearOrder α] in
/-- Helper: transport a strict-chain probability along an arbitrary permutation on the domain. -/
private lemma uniformMeasure_real_comp_right (τ : Perm α) (A : Set (Perm α))
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ * τ ∈ A} = (uniformMeasure α).real A := by
  have hmeas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hf : Measurable (· * τ : Perm α → Perm α) := measurable_of_finite _
  change (uniformMeasure α).real ((· * τ) ⁻¹' A) = (uniformMeasure α).real A
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hf hmeas, map_mulRight_uniformMeasure]

omit [Finite α] in
/-- Equivalence between `{x // x ∈ Finset.univ.image f}` and itself mapping the sorted order
to the tuple order of an injective `f : Fin k → α`. -/
private noncomputable def finImageEquiv [DecidableEq α] {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) :
    Perm {x // x ∈ Finset.univ.image f} :=
  let s : Finset α := Finset.univ.image f
  have hs : #s = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  (Finset.orderIsoOfFin s hs).toEquiv.symm.trans
    { toFun := fun i ↦ ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.2).choose
      left_inv := fun i ↦ hf (Finset.mem_image.mp
        (Finset.mem_image_of_mem f (Finset.mem_univ i))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2 }

omit [Finite α] in
private lemma finImageEquiv_apply [DecidableEq α] {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) (hs : #(Finset.univ.image f) = k) (i : Fin k) :
    (finImageEquiv f hf ((Finset.univ.image f).orderIsoOfFin hs i)).1 = f i := by
  simp [finImageEquiv]

omit [Finite α] in
private lemma strictMonoOn_comp_fin_iff [DecidableEq α] {k : ℕ} (f : Fin k → α)
    {τ : Perm α} (hs : #(Finset.univ.image f) = k)
    (hτ : ∀ i : Fin k, τ ((Finset.univ.image f).orderIsoOfFin hs i).1 = f i)
    (σ : Perm α) :
    StrictMonoOn (σ * τ : Perm α) (Finset.univ.image f) ↔ StrictMono (σ ∘ f) := by
  let s : Finset α := Finset.univ.image f
  let e : Fin k ≃o {x // x ∈ s} := Finset.orderIsoOfFin s hs
  constructor
  · intro h i j hij
    have hmem := h (e i).2 (e j).2 (e.strictMono hij)
    change σ (τ (e i).1) < σ (τ (e j).1) at hmem
    rwa [hτ i, hτ j] at hmem
  · intro h a ha b hb hab
    set i : Fin k := e.symm ⟨a, ha⟩
    set j : Fin k := e.symm ⟨b, hb⟩
    have ha_eq : (e i).1 = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
    have hb_eq : (e j).1 = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
    change σ (τ a) < σ (τ b)
    rw [← ha_eq, ← hb_eq, hτ i, hτ j]
    exact h (e.symm.strictMono (Subtype.mk_lt_mk.mpr hab))

omit [Finite α] in
private lemma exists_perm_map_fin_injective {k : ℕ} (f : Fin k → α) (hf : Function.Injective f) :
    ∃ (s : Finset α) (τ : Perm α), #s = k ∧
      ∀ (σ : Perm α), StrictMonoOn (σ * τ : Perm α) s ↔ StrictMono (σ ∘ f) := by
  classical
  let s : Finset α := Finset.univ.image f
  have hs : #s = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let τ : Perm α := extendDisjointPerm (finImageEquiv f hf) (1 : Perm {x // x ∈ (∅ : Finset α)})
  refine ⟨s, τ, hs, fun σ ↦ strictMonoOn_comp_fin_iff f hs (fun i ↦ ?_) σ⟩
  rw [extendDisjointPerm_apply_left (Finset.disjoint_empty_right s) (finImageEquiv f hf) _
    (Finset.orderIsoOfFin s hs i).2]
  exact finImageEquiv_apply f hf hs i

omit [Finite α] in
private lemma exists_perm_map_two_fin_injective {k m : ℕ} (f : Fin k → α) (g : Fin m → α)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ i j, f i ≠ g j) :
    ∃ (s t : Finset α) (τ : Perm α), _root_.Disjoint s t ∧ #s = k ∧ #t = m ∧
      ∀ (σ : Perm α),
        (StrictMonoOn (σ * τ : Perm α) s ∧ StrictMonoOn (σ * τ : Perm α) t) ↔
          (StrictMono (σ ∘ f) ∧ StrictMono (σ ∘ g)) := by
  classical
  let s : Finset α := Finset.univ.image f
  let t : Finset α := Finset.univ.image g
  have hst : _root_.Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxs
    obtain ⟨j, -, hji⟩ := Finset.mem_image.mp hxt
    exact hdisj i j hji.symm
  have hs : #s = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have ht : #t = m := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  let τ : Perm α := extendDisjointPerm (finImageEquiv f hf) (finImageEquiv g hg)
  refine ⟨s, t, τ, hst, hs, ht, fun σ ↦ and_congr ?_ ?_⟩
  · refine strictMonoOn_comp_fin_iff f hs (fun i ↦ ?_) σ
    rw [extendDisjointPerm_apply_left hst (finImageEquiv f hf) (finImageEquiv g hg)
      (Finset.orderIsoOfFin s hs i).2]
    exact finImageEquiv_apply f hf hs i
  · refine strictMonoOn_comp_fin_iff g ht (fun j ↦ ?_) σ
    rw [extendDisjointPerm_apply_right hst (finImageEquiv f hf) (finImageEquiv g hg)
      (Finset.orderIsoOfFin t ht j).2]
    exact finImageEquiv_apply g hg ht j

private lemma uniformMeasure_real_strictMono_fin {k : ℕ} (f : Fin k → α)
    (hf : Function.Injective f) [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMono (σ ∘ f)} = (k ! : ℝ)⁻¹ := by
  obtain ⟨s, τ, hs, hiff⟩ := exists_perm_map_fin_injective f hf
  have heq : {σ : Perm α | StrictMono (σ ∘ f)} =
      {σ : Perm α | σ * τ ∈ {ρ : Perm α | StrictMonoOn ρ s}} := by
    ext σ; exact (hiff σ).symm
  rw [heq, uniformMeasure_real_comp_right, uniformMeasure_real_strictMonoOn, hs]

private lemma uniformMeasure_real_strictMono_two_fin {k m : ℕ} (f : Fin k → α) (g : Fin m → α)
    (hf : Function.Injective f) (hg : Function.Injective g) (hdisj : ∀ i j, f i ≠ g j)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | StrictMono (σ ∘ f) ∧ StrictMono (σ ∘ g)} =
      ((k ! : ℝ) * (m ! : ℝ))⁻¹ := by
  obtain ⟨s, t, τ, hst, hs, ht, hiff⟩ := exists_perm_map_two_fin_injective f g hf hg hdisj
  have heq : {σ : Perm α | StrictMono (σ ∘ f) ∧ StrictMono (σ ∘ g)} =
      {σ : Perm α | σ * τ ∈ {ρ : Perm α | StrictMonoOn ρ s ∧ StrictMonoOn ρ t}} := by
    ext σ; exact (hiff σ).symm
  rw [heq, uniformMeasure_real_comp_right, uniformMeasure_real_strictMonoOn_two_disjoint hst,
    hs, ht]

omit [LinearOrder α] [Finite α] in
private lemma fin_pair_inj {a b : α} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → α) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [hab, hab.symm] at hij ⊢

omit [LinearOrder α] [Finite α] in
private lemma fin_triple_inj {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a, b, c] : Fin 3 → α) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm] at hij ⊢

omit [LinearOrder α] [Finite α] in
private lemma fin_four_inj {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a, b, c, d] : Fin 4 → α) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [hab, hab.symm, hac, hac.symm, had, had.symm,
    hbc, hbc.symm, hbd, hbd.symm, hcd, hcd.symm] at hij ⊢

omit [LinearOrder α] [Finite α] in
private lemma fin_five_inj {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) :
    Function.Injective (![a, b, c, d, e] : Fin 5 → α) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp [hab, hab.symm, hac, hac.symm, had, had.symm,
    hae, hae.symm, hbc, hbc.symm, hbd, hbd.symm, hbe, hbe.symm, hcd, hcd.symm, hce, hce.symm,
    hde, hde.symm] at hij ⊢

omit [Finite α] in
private lemma strictMono_comp_two_iff (a b : α) :
    ∀ σ : Perm α, StrictMono (σ ∘ ![a, b]) ↔ σ a < σ b := by
  intro σ; refine ⟨fun h ↦ h (by decide : (0 : Fin 2) < 1), fun h i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all

omit [Finite α] in
private lemma strictMono_comp_three_iff (a b c : α) :
    ∀ σ : Perm α, StrictMono (σ ∘ ![a, b, c]) ↔ σ a < σ b ∧ σ b < σ c := by
  intro σ; refine ⟨fun h ↦ ⟨h (by decide : (0 : Fin 3) < 1), h (by decide : (1 : Fin 3) < 2)⟩,
    fun ⟨h1, h2⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [lt_trans h1 h2]

omit [Finite α] in
private lemma strictMono_comp_four_iff (a b c d : α) :
    ∀ σ : Perm α, StrictMono (σ ∘ ![a, b, c, d]) ↔ σ a < σ b ∧ σ b < σ c ∧ σ c < σ d := by
  intro σ; refine ⟨fun h ↦ ⟨h (by decide : (0 : Fin 4) < 1), h (by decide : (1 : Fin 4) < 2),
      h (by decide : (2 : Fin 4) < 3)⟩, fun ⟨h1, h2, h3⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp_all [lt_trans h1 h2, lt_trans h2 h3, lt_trans (lt_trans h1 h2) h3]

omit [Finite α] in
private lemma strictMono_comp_five_iff (a b c d e : α) :
    ∀ σ : Perm α, StrictMono (σ ∘ ![a, b, c, d, e]) ↔
      σ a < σ b ∧ σ b < σ c ∧ σ c < σ d ∧ σ d < σ e := by
  intro σ; refine ⟨fun h ↦ ⟨h (by decide : (0 : Fin 5) < 1), h (by decide : (1 : Fin 5) < 2),
      h (by decide : (2 : Fin 5) < 3), h (by decide : (3 : Fin 5) < 4)⟩,
    fun ⟨h1, h2, h3, h4⟩ i j hij ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [lt_trans h1 h2, lt_trans h2 h3, lt_trans h3 h4,
    lt_trans (lt_trans h1 h2) h3, lt_trans (lt_trans h2 h3) h4,
    lt_trans (lt_trans (lt_trans h1 h2) h3) h4]

/-- Two-element relative-order marginal: for $a \ne b$ in $\alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b)) = 1 / 2$. -/
theorem uniformMeasure_real_lt_two {a b : α} (hab : a ≠ b)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ a < σ b} = 1 / 2 := by
  simp_rw [← strictMono_comp_two_iff a b]
  rw [uniformMeasure_real_strictMono_fin _ (fin_pair_inj hab)]
  norm_num

/-- Three-element relative-order marginal: for pairwise distinct $a, b, c \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) < \sigma(c)) = 1 / 6$. -/
theorem uniformMeasure_real_lt_three {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ a < σ b ∧ σ b < σ c} = 1 / 6 := by
  simp_rw [← strictMono_comp_three_iff a b c]
  rw [uniformMeasure_real_strictMono_fin _ (fin_triple_inj hab hac hbc)]
  norm_num [Nat.factorial]

/-- Four-element relative-order marginal: for pairwise distinct $a, b, c, d \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) < \sigma(c) < \sigma(d)) = 1 / 24$. -/
theorem uniformMeasure_real_lt_four {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ a < σ b ∧ σ b < σ c ∧ σ c < σ d} = 1 / 24 := by
  simp_rw [← strictMono_comp_four_iff a b c d]
  rw [uniformMeasure_real_strictMono_fin _ (fin_four_inj hab hac had hbc hbd hcd)]
  norm_num [Nat.factorial]

/-- Five-element relative-order marginal: for pairwise distinct $a, b, c, d, e \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) < \sigma(c) < \sigma(d) < \sigma(e)) = 1 / 120$. -/
theorem uniformMeasure_real_lt_five {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real
        {σ : Perm α | σ a < σ b ∧ σ b < σ c ∧ σ c < σ d ∧ σ d < σ e} = 1 / 120 := by
  simp_rw [← strictMono_comp_five_iff a b c d e]
  rw [uniformMeasure_real_strictMono_fin _
    (fin_five_inj hab hac had hae hbc hbd hbe hcd hce hde)]
  norm_num [Nat.factorial]

/-- Disjoint $(2, 2)$ relative-order marginal: for pairwise distinct $a, b, c, d \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) \wedge \sigma(c) < \sigma(d)) = 1 / 4$. -/
theorem uniformMeasure_real_lt_two_and_two {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ a < σ b ∧ σ c < σ d} = 1 / 4 := by
  have hdisj : ∀ i j, (![a, b] : Fin 2 → α) i ≠ (![c, d] : Fin 2 → α) j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hac, had, hbc, hbd]
  simp_rw [← strictMono_comp_two_iff a b, ← strictMono_comp_two_iff c d]
  rw [uniformMeasure_real_strictMono_two_fin _ _ (fin_pair_inj hab) (fin_pair_inj hcd) hdisj]
  norm_num [Nat.factorial]

/-- Disjoint $(2, 3)$ relative-order marginal: for pairwise distinct $a, b, c, d, e \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) \wedge \sigma(c) < \sigma(d) < \sigma(e)) = 1 / 12$. -/
theorem uniformMeasure_real_lt_two_and_three {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e)
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real {σ : Perm α | σ a < σ b ∧ σ c < σ d ∧ σ d < σ e} = 1 / 12 := by
  have hdisj : ∀ i j, (![a, b] : Fin 2 → α) i ≠ (![c, d, e] : Fin 3 → α) j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hac, had, hae, hbc, hbd, hbe]
  simp_rw [← strictMono_comp_two_iff a b, ← strictMono_comp_three_iff c d e]
  rw [uniformMeasure_real_strictMono_two_fin _ _ (fin_pair_inj hab)
    (fin_triple_inj hcd hce hde) hdisj]
  norm_num [Nat.factorial]

/-- Disjoint $(3, 3)$ relative-order marginal: for pairwise distinct
$a, b, c, d, e, f_0 \in \alpha$,
$\mathbb{P}(\sigma(a) < \sigma(b) < \sigma(c) \wedge \sigma(d) < \sigma(e) < \sigma(f_0)) = 1 / 36$.
-/
theorem uniformMeasure_real_lt_three_and_three {a b c d e f₀ : α} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f₀) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hbf : b ≠ f₀) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f₀) (hde : d ≠ e) (hdf : d ≠ f₀)
    (hef : e ≠ f₀) [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] :
    (uniformMeasure α).real
        {σ : Perm α | (σ a < σ b ∧ σ b < σ c) ∧ (σ d < σ e ∧ σ e < σ f₀)} = 1 / 36 := by
  have hdisj : ∀ i j, (![a, b, c] : Fin 3 → α) i ≠ (![d, e, f₀] : Fin 3 → α) j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [had, hae, haf, hbd, hbe, hbf, hcd, hce, hcf]
  simp_rw [← strictMono_comp_three_iff a b c, ← strictMono_comp_three_iff d e f₀]
  rw [uniformMeasure_real_strictMono_two_fin _ _ (fin_triple_inj hab hac hbc)
    (fin_triple_inj hde hdf hef) hdisj]
  norm_num [Nat.factorial]

end WithMeasure

end RelativeOrderMarginals

section InverseDescentAndEulerianLaw

/-- The inverse descent count $\mathrm{ides}(\sigma) = \mathrm{des}(\sigma^{-1})$ of a permutation
$\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$. -/
@[expose] def invDescentCount {n : ℕ} (σ : Perm (Fin n)) : ℕ := σ⁻¹.descentCount

/-- Definitional unfolding of `PaperLib.Equiv.Perm.invDescentCount`. -/
theorem invDescentCount_def {n : ℕ} (σ : Perm (Fin n)) :
    invDescentCount σ = σ⁻¹.descentCount := rfl

/-- Taking the inverse descent count of $\sigma^{-1}$ recovers $\mathrm{des}(\sigma)$. -/
@[simp, grind =]
theorem invDescentCount_inv {n : ℕ} (σ : Perm (Fin n)) :
    invDescentCount σ⁻¹ = σ.descentCount := by
  simp [invDescentCount_def]

/-- Every permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\ n)$ has at most $n - 1$ inverse
descents. -/
theorem invDescentCount_le_pred {n : ℕ} (σ : Perm (Fin n)) : invDescentCount σ ≤ n - 1 :=
  σ⁻¹.descentCount_le_pred

/-- On `Fin (n + 1)`, `invDescentCount σ` equals the cardinality of
`{j : Fin n | σ⁻¹ j.succ < σ⁻¹ j.castSucc}`. -/
theorem invDescentCount_succ_eq_card_filter {n : ℕ} (σ : Perm (Fin (n + 1))) :
    invDescentCount σ = (Finset.univ.filter fun j : Fin n ↦ σ⁻¹ j.succ < σ⁻¹ j.castSucc).card :=
  σ⁻¹.descentCount_succ_eq_card_filter

/-- Under `uniformMeasure (Fin n)`, the inverse descent count `invDescentCount` and the descent
count `descentCount` have the same pushforward law. -/
theorem map_invDescentCount_uniformMeasure (n : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).map (fun σ ↦ invDescentCount σ) =
      (uniformMeasure (Fin n)).map (fun σ ↦ σ.descentCount) := by
  have hdes : Measurable (fun σ : Perm (Fin n) ↦ σ.descentCount) := measurable_of_finite _
  have hinv : Measurable (·⁻¹ : Perm (Fin n) → Perm (Fin n)) := measurable_of_finite _
  change (uniformMeasure (Fin n)).map ((fun σ : Perm (Fin n) ↦ σ.descentCount) ∘ (·⁻¹)) = _
  rw [← Measure.map_map hdes hinv, map_inv_uniformMeasure]

/-- Exact Eulerian point mass for `descentCount`: for all $n, k \in \mathbb{N}$,
$\mathbb{P}(\mathrm{des}(\sigma) = k) = E(n, k) / n!$. -/
theorem uniformMeasure_real_descentCount_eq (n k : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.descentCount = k} =
      (n.eulerianNumber k : ℝ) / (n ! : ℝ) := by
  rw [uniformMeasure_real_setOf, card_filter_descentCount_eq_eulerianNumber, Fintype.card_fin]

/-- Exact Eulerian point mass for `invDescentCount`: for all $n, k \in \mathbb{N}$,
$\mathbb{P}(\mathrm{des}(\sigma^{-1}) = k) = E(n, k) / n!$. -/
theorem uniformMeasure_real_invDescentCount_eq (n k : ℕ) [MeasurableSpace (Perm (Fin n))]
    [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | invDescentCount σ = k} =
      (n.eulerianNumber k : ℝ) / (n ! : ℝ) := by
  change (uniformMeasure (Fin n)).real ((·⁻¹) ⁻¹' {σ : Perm (Fin n) | σ.descentCount = k}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_descentCount_eq n k

/-- Modular residue law for `descentCount`: for $n \ge 1$ and $b, k \in \mathbb{N}$,
$\mathbb{P}(\mathrm{des}(\sigma) \equiv k \pmod b) =
\frac{1}{n!} \sum_{0 \le r < n,\, r \equiv k \pmod b} E(n, r)$. -/
theorem uniformMeasure_real_descentCount_modEq {n : ℕ} (hn : 1 ≤ n) (b k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | σ.descentCount ≡ k [MOD b]} =
      (1 / (n ! : ℝ)) *
        ∑ r ∈ (Finset.range n).filter (fun r ↦ r ≡ k [MOD b]), (n.eulerianNumber r : ℝ) := by
  rw [uniformMeasure_real_setOf, Fintype.card_fin]
  have hmaps : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.descentCount ≡ k [MOD b]),
      σ.descentCount ∈ (Finset.range n).filter (fun r ↦ r ≡ k [MOD b]) := fun σ hσ ↦ by
    have hle := σ.descentCount_le_pred
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hσ).2⟩
  have hcard : #(Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.descentCount ≡ k [MOD b])) =
      ∑ r ∈ (Finset.range n).filter (fun r ↦ r ≡ k [MOD b]), n.eulerianNumber r := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_mod : r ≡ k [MOD b] := (Finset.mem_filter.mp hr).2
    have hfilt : (Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.descentCount ≡ k [MOD b])).filter
        (fun σ ↦ σ.descentCount = r) =
        Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.descentCount = r) := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr_mod, h⟩⟩
    rw [hfilt, ← Finset.card_eq_sum_ones, card_filter_descentCount_eq_eulerianNumber]
  rw [hcard, Nat.cast_sum, div_eq_inv_mul, one_div]

/-- Modular residue law for `invDescentCount`: for $n \ge 1$ and $b, k \in \mathbb{N}$,
$\mathbb{P}(\mathrm{des}(\sigma^{-1}) \equiv k \pmod b) =
\frac{1}{n!} \sum_{0 \le r < n,\, r \equiv k \pmod b} E(n, r)$. -/
theorem uniformMeasure_real_invDescentCount_modEq {n : ℕ} (hn : 1 ≤ n) (b k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | invDescentCount σ ≡ k [MOD b]} =
      (1 / (n ! : ℝ)) *
        ∑ r ∈ (Finset.range n).filter (fun r ↦ r ≡ k [MOD b]), (n.eulerianNumber r : ℝ) := by
  change (uniformMeasure (Fin n)).real
      ((·⁻¹) ⁻¹' {σ : Perm (Fin n) | σ.descentCount ≡ k [MOD b]}) = _
  rw [uniformMeasure_real_preimage_inv]
  exact uniformMeasure_real_descentCount_modEq hn b k

end InverseDescentAndEulerianLaw

section DescentMoments

private lemma integral_ite_one_uniformMeasure {β : Type*} [Finite β]
    [MeasurableSpace (Perm β)] [MeasurableSingletonClass (Perm β)] (P : Perm β → Prop)
    [DecidablePred P] :
    ∫ σ, (if P σ then (1 : ℝ) else 0) ∂uniformMeasure β =
      (uniformMeasure β).real {σ : Perm β | P σ} := by
  have heq : (fun σ : Perm β ↦ if P σ then (1 : ℝ) else 0) =
      {σ : Perm β | P σ}.indicator (1 : Perm β → ℝ) := by
    ext σ; by_cases h : P σ <;> simp [h]
  rw [heq, integral_indicator_one (Set.toFinite _).measurableSet]

private lemma descentCount_succ_cast_eq_sum_ite {m : ℕ} (σ : Perm (Fin (m + 1))) :
    (σ.descentCount : ℝ) =
      ∑ j : Fin m, if σ j.succ < σ j.castSucc then (1 : ℝ) else 0 := by
  rw [descentCount_succ_eq_card_filter, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp

/-- Expected descent count: for $n \ge 1$,
$\mathbb{E}[\mathrm{des}(\sigma)] = (n - 1) / 2$ under `uniformMeasure (Fin n)`. -/
theorem integral_descentCount_uniformMeasure {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    ∫ σ, (σ.descentCount : ℝ) ∂uniformMeasure (Fin n) = ((n : ℝ) - 1) / 2 := by
  rcases n with _ | m
  · omega
  · simp_rw [descentCount_succ_cast_eq_sum_ite]
    rw [integral_finsetSum _ (fun _ _ ↦ integrable_uniformMeasure _)]
    have hterm (j : Fin m) :
        ∫ σ, (if σ j.succ < σ j.castSucc then (1 : ℝ) else 0) ∂uniformMeasure (Fin (m + 1)) =
          1 / 2 := by
      rw [integral_ite_one_uniformMeasure]
      exact uniformMeasure_real_lt_two (Fin.castSucc_lt_succ (i := j)).ne'
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring

private lemma uniformMeasure_real_descent_adj {m : ℕ} [MeasurableSpace (Perm (Fin (m + 1)))]
    [MeasurableSingletonClass (Perm (Fin (m + 1)))] {i j : Fin m}
    (h1 : (i : ℕ) + 1 = (j : ℕ)) :
    (uniformMeasure (Fin (m + 1))).real
        {σ : Perm (Fin (m + 1)) | σ i.succ < σ i.castSucc ∧ σ j.succ < σ j.castSucc} =
      1 / 6 := by
  have hlink : i.succ = j.castSucc := Fin.ext (by simp [h1])
  have hset : {σ : Perm (Fin (m + 1)) | σ i.succ < σ i.castSucc ∧ σ j.succ < σ j.castSucc} =
      {σ : Perm (Fin (m + 1)) | σ j.succ < σ j.castSucc ∧ σ j.castSucc < σ i.castSucc} := by
    ext σ; simp only [mem_ofPred_eq, hlink, and_comm]
  rw [hset]
  exact uniformMeasure_real_lt_three (Fin.castSucc_lt_succ (i := j)).ne'
    (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))

/-- Pairwise integral of adjacent descent indicators on `Fin (m + 1)`. -/
private lemma integral_descent_pair_indicator {m : ℕ} [MeasurableSpace (Perm (Fin (m + 1)))]
    [MeasurableSingletonClass (Perm (Fin (m + 1)))] (i j : Fin m) :
    ∫ σ, ((if σ i.succ < σ i.castSucc then (1 : ℝ) else 0) *
        (if σ j.succ < σ j.castSucc then (1 : ℝ) else 0)) ∂uniformMeasure (Fin (m + 1)) =
      if i = j then (1 / 2 : ℝ)
      else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 / 6 : ℝ)
      else (1 / 4 : ℝ) := by
  have hmul : (fun σ : Perm (Fin (m + 1)) ↦
      (if σ i.succ < σ i.castSucc then (1 : ℝ) else 0) *
        (if σ j.succ < σ j.castSucc then (1 : ℝ) else 0)) =
      (fun σ : Perm (Fin (m + 1)) ↦
        if σ i.succ < σ i.castSucc ∧ σ j.succ < σ j.castSucc then (1 : ℝ) else 0) := by
    ext σ; by_cases h1 : σ i.succ < σ i.castSucc <;> by_cases h2 : σ j.succ < σ j.castSucc <;>
      simp [h1, h2]
  rw [hmul, integral_ite_one_uniformMeasure]
  by_cases hij : i = j
  · subst hij; simp only [and_self, ↓reduceIte]
    exact uniformMeasure_real_lt_two (Fin.castSucc_lt_succ (i := i)).ne'
  · rw [ite_eq_right hij]
    by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · rw [ite_eq_left hadj]
      rcases hadj with h1 | h2
      · exact uniformMeasure_real_descent_adj h1
      · have hcomm : {σ : Perm (Fin (m + 1)) | σ i.succ < σ i.castSucc ∧ σ j.succ < σ j.castSucc} =
            {σ : Perm (Fin (m + 1)) | σ j.succ < σ j.castSucc ∧ σ i.succ < σ i.castSucc} := by
          ext σ; simp only [mem_ofPred_eq, and_comm]
        rw [hcomm]
        exact uniformMeasure_real_descent_adj h2
    · rw [ite_eq_right hadj]; push Not at hadj
      have hne_val : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      exact uniformMeasure_real_lt_two_and_two (Fin.castSucc_lt_succ (i := i)).ne'
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.ne_of_val_ne (by simp; omega)) (Fin.ne_of_val_ne (by simp; omega))
        (Fin.castSucc_lt_succ (i := j)).ne'

/-- Counting pairs `(i, j) : Fin m × Fin m` with `|i - j| = 1`. -/
private lemma sum_adj_pairs_fin (m : ℕ) (hm : 1 ≤ m) :
    ∑ i : Fin m, ∑ j : Fin m,
        (if i = j then (1 / 2 : ℝ)
         else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 / 6 : ℝ)
         else (1 / 4 : ℝ)) =
      (m : ℝ) ^ 2 / 4 + ((m : ℝ) + 2) / 12 := by
  -- Step 1: Decompose each summand into `1 / 4` plus diagonal and adjacent-pair corrections.
  have hsplit : ∀ i j : Fin m,
      (if i = j then (1 / 2 : ℝ)
       else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 / 6 : ℝ)
       else (1 / 4 : ℝ)) =
      (1 / 4 : ℝ) + (if i = j then (1 / 4 : ℝ) else 0) +
        (if (i : ℕ) + 1 = (j : ℕ) then (-1 / 12 : ℝ) else 0) +
        (if (j : ℕ) + 1 = (i : ℕ) then (-1 / 12 : ℝ) else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, show ¬ ((i : ℕ) + 1 = i) by omega]; ring
    · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · simp only [hij, ↓reduceIte, h1, true_or, show ¬ ((j : ℕ) + 1 = i) by omega]; ring
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · simp only [hij, ↓reduceIte, h1, h2, or_true]; ring
        · simp only [hij, ↓reduceIte, h1, h2, or_self]; ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Step 2: Evaluate the constant, diagonal, and two adjacent-off-diagonal double sums.
  have hconst : ∑ _i : Fin m, ∑ _j : Fin m, (1 / 4 : ℝ) = (m : ℝ) ^ 2 / 4 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then (1 / 4 : ℝ) else 0) = (m : ℝ) / 4 := by
    simp [Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul]; ring
  have hadj1 : ∑ i : Fin m, ∑ j : Fin m, (if (i : ℕ) + 1 = (j : ℕ) then (-1 / 12 : ℝ) else 0) =
      -((m : ℝ) - 1) / 12 := by
    rcases m with _ | k
    · omega
    · have hinner (i : Fin (k + 1)) :
          ∑ j : Fin (k + 1), (if (i : ℕ) + 1 = (j : ℕ) then (-1 / 12 : ℝ) else 0) =
            if (i : ℕ) < k then (-1 / 12 : ℝ) else 0 := by
        by_cases hik : (i : ℕ) < k
        · let j₀ : Fin (k + 1) := ⟨(i : ℕ) + 1, by omega⟩
          rw [ite_eq_left hik, Finset.sum_eq_single j₀]
          · simp [j₀]
          · intro j _ hjne; rw [ite_eq_right (fun h ↦ hjne (Fin.ext h.symm))]
          · intro h; exact absurd (Finset.mem_univ j₀) h
        · rw [ite_eq_right hik]
          exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)
      simp_rw [hinner]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : #(Finset.univ.filter (fun i : Fin (k + 1) ↦ (i : ℕ) < k)) = k := by
        have heq : Finset.univ.filter (fun i : Fin (k + 1) ↦ (i : ℕ) < k) =
            Finset.univ.map Fin.castSuccEmb := by
          ext i; refine Fin.lastCases (by simp) (fun r ↦ by simp [Fin.val_castSucc]) i
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard, Nat.cast_add, Nat.cast_one]; ring
  have hadj2 : ∑ i : Fin m, ∑ j : Fin m, (if (j : ℕ) + 1 = (i : ℕ) then (-1 / 12 : ℝ) else 0) =
      -((m : ℝ) - 1) / 12 := by
    rw [Finset.sum_comm]; exact hadj1
  rw [hconst, hdiag, hadj1, hadj2]; ring

/-- Exact variance of `descentCount`: for $n \ge 2$,
$\mathrm{Var}(\mathrm{des}(\sigma)) = (n + 1) / 12$ under `uniformMeasure (Fin n)`. -/
theorem variance_descentCount_uniformMeasure {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    variance (fun σ : Perm (Fin n) ↦ (σ.descentCount : ℝ)) (uniformMeasure (Fin n)) =
      ((n : ℝ) + 1) / 12 := by
  rcases n with _ | m
  · omega
  · have hm : 1 ≤ m := by omega
    -- Step 1: Rewrite variance as `E[des^2] - (E[des])^2` and substitute the mean `(m / 2)`.
    have hmem : MemLp (fun σ : Perm (Fin (m + 1)) ↦ (σ.descentCount : ℝ)) 2
        (uniformMeasure (Fin (m + 1))) :=
      MemLp.of_discrete
    rw [variance_eq_sub hmem, integral_descentCount_uniformMeasure (by omega)]
    -- Step 2: Expand `des^2` as a double sum of adjacent descent indicator products and sum.
    have hsq : ∫ σ, ((fun σ : Perm (Fin (m + 1)) ↦ (σ.descentCount : ℝ)) ^ 2) σ
        ∂uniformMeasure (Fin (m + 1)) =
        (m : ℝ) ^ 2 / 4 + ((m : ℝ) + 2) / 12 := by
      have hfun : ((fun σ : Perm (Fin (m + 1)) ↦ (σ.descentCount : ℝ)) ^ 2) =
          fun σ ↦ ∑ i : Fin m, ∑ j : Fin m,
            (if σ i.succ < σ i.castSucc then (1 : ℝ) else 0) *
              (if σ j.succ < σ j.castSucc then (1 : ℝ) else 0) := by
        ext σ; simp only [Pi.pow_apply, sq, descentCount_succ_cast_eq_sum_ite, Finset.sum_mul_sum]
      rw [hfun, integral_finsetSum _ (fun _ _ ↦ integrable_uniformMeasure _)]
      have hinner (i : Fin m) :
          ∫ σ, ∑ j : Fin m,
              (if σ i.succ < σ i.castSucc then (1 : ℝ) else 0) *
                (if σ j.succ < σ j.castSucc then (1 : ℝ) else 0)
            ∂uniformMeasure (Fin (m + 1)) =
            ∑ j : Fin m,
              (if i = j then (1 / 2 : ℝ)
               else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then (1 / 6 : ℝ)
               else (1 / 4 : ℝ)) := by
        rw [integral_finsetSum _ (fun _ _ ↦ integrable_uniformMeasure _)]
        exact Finset.sum_congr rfl fun j _ ↦ integral_descent_pair_indicator i j
      simp_rw [hinner]; exact sum_adj_pairs_fin m hm
    rw [hsq, Nat.cast_add, Nat.cast_one]; ring

/-- Expected inverse descent count: for $n \ge 1$,
$\mathbb{E}[\mathrm{des}(\sigma^{-1})] = (n - 1) / 2$ under `uniformMeasure (Fin n)`. -/
theorem integral_invDescentCount_uniformMeasure {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    ∫ σ, (invDescentCount σ : ℝ) ∂uniformMeasure (Fin n) = ((n : ℝ) - 1) / 2 := by
  have hf : Measurable (·⁻¹ : Perm (Fin n) → Perm (Fin n)) := measurable_of_finite _
  have hg : AEStronglyMeasurable (fun σ : Perm (Fin n) ↦ (σ.descentCount : ℝ))
      ((uniformMeasure (Fin n)).map (·⁻¹)) := (measurable_of_finite _).aestronglyMeasurable
  have heq : ∫ σ, (invDescentCount σ : ℝ) ∂uniformMeasure (Fin n) =
      ∫ σ, (σ.descentCount : ℝ) ∂(uniformMeasure (Fin n)).map (·⁻¹) :=
    (integral_map hf.aemeasurable hg).symm
  rw [heq, map_inv_uniformMeasure]; exact integral_descentCount_uniformMeasure hn

/-- Exact variance of `invDescentCount`: for $n \ge 2$,
$\mathrm{Var}(\mathrm{des}(\sigma^{-1})) = (n + 1) / 12$ under `uniformMeasure (Fin n)`. -/
theorem variance_invDescentCount_uniformMeasure {n : ℕ} (hn : 2 ≤ n)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))] :
    variance (fun σ : Perm (Fin n) ↦ (invDescentCount σ : ℝ)) (uniformMeasure (Fin n)) =
      ((n : ℝ) + 1) / 12 := by
  have hf : Measurable (·⁻¹ : Perm (Fin n) → Perm (Fin n)) := measurable_of_finite _
  have hg : AEMeasurable (fun σ : Perm (Fin n) ↦ (σ.descentCount : ℝ))
      ((uniformMeasure (Fin n)).map (·⁻¹)) := (measurable_of_finite _).aemeasurable
  have heq : variance (fun σ : Perm (Fin n) ↦ (invDescentCount σ : ℝ)) (uniformMeasure (Fin n)) =
      variance (fun σ : Perm (Fin n) ↦ (σ.descentCount : ℝ))
        ((uniformMeasure (Fin n)).map (·⁻¹)) :=
    (variance_map hg hf.aemeasurable).symm
  rw [heq, map_inv_uniformMeasure]; exact variance_descentCount_uniformMeasure hn

end DescentMoments

section FinThreeWitness

private theorem exists_measurableSpace_perm_fin_three_descent_moments :
    ∃ (m : MeasurableSpace (Perm (Fin 3))),
      @IsProbabilityMeasure (Perm (Fin 3)) m (@uniformMeasure (Fin 3) m) ∧
      (∫ σ, (σ.descentCount : ℝ) ∂@uniformMeasure (Fin 3) m) = 1 ∧
      @ProbabilityTheory.variance (Perm (Fin 3)) m
        (fun σ : Perm (Fin 3) ↦ (σ.descentCount : ℝ)) (@uniformMeasure (Fin 3) m) = 1 / 3 ∧
      (@uniformMeasure (Fin 3) m).real {σ : Perm (Fin 3) | σ.descentCount = 1} = 2 / 3 := by
  let _instM : MeasurableSpace (Perm (Fin 3)) := ⊤
  have instMS : MeasurableSingletonClass (Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_, ?_⟩
  · rw [integral_descentCount_uniformMeasure (by decide : 1 ≤ 3)]; norm_num
  · rw [variance_descentCount_uniformMeasure (by decide : 2 ≤ 3)]; norm_num
  · rw [uniformMeasure_real_descentCount_eq, show Nat.eulerianNumber 3 1 = 4 by decide]
    norm_num [Nat.factorial]

end FinThreeWitness

end PaperLib.Equiv.Perm
