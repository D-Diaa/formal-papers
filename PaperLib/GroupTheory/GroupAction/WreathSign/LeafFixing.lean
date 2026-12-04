module

public import PaperLib.GroupTheory.GroupAction.WreathSign.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Leaf-Fixing Proportions, Wreath Fiber Counting, and Convergence to Zero

This module develops leaf-fixing predicates, subgroup leaf-fixing proportions, exact and Bonferroni
wreath-fiber counting, the polynomial recurrence $\phi_d(x)$, and asymptotic convergence to $0$
for the iterated even subgroups $E_{d,n}$ ($d \ge 2$) and iterated alternating subgroups $[A_d]^n$
($d \ge 3$) inside `TruncatedTreeAut (Fin d) n`:

1. **Leaf-fixing predicate and subgroup leaf-fixing ratio**:
   - `TruncatedTreeAut.FixesLeaf`: existence of a bottom-level leaf fixed by `bottomHom g`, with
     recursive characterization `fixesLeaf_succ_iff`, conjugacy invariance `fixesLeaf_conj`, and
     non-vacuity witnesses (`fixesLeaf_one`, `not_fixesLeaf_swap_fin2`).
   - `TruncatedTreeAut.leafFixingRatio`: proportion $|H_{\mathrm{fix}}| / |H|$ for any subgroup
     $H \le \mathrm{Aut}(X^{[n]})$.
2. **Wreath fiber counting for $E_{d,n}$ and the $d = 3, n = 1$ counterexample**:
   - `TruncatedTreeAut.countEnFix`, `TruncatedTreeAut.countEnId`, `TruncatedTreeAut.countEnFixId`,
     `TruncatedTreeAut.countEnSupport`, `TruncatedTreeAut.countEnFixSupport`, and
     `TruncatedTreeAut.countWnFixId`.
   - Exact factor-$1/2$ identity `two_mul_countEnFixFiber_succ_eq` and
     `two_mul_countEnFixSupport_succ_eq` for fibers with $1 \le |\mathrm{supp}(\tau)|$.
   - Exact full-wreath identity `countWnFixId_eq` / `countWnFixId_cast_eq_alternating_sum` at
     $\tau = 1$, machine-checked counterexample `two_mul_countEnFixId_three_two_ne_countWnFixId`
     ($2 A'_{3,2,\mathrm{id}} = 200 \neq 208$), and unconditional Bonferroni upper bound
     `two_mul_countEnFixId_succ_add_le`.
3. **Polynomial recurrence $\phi_d(x)$ and unconditional convergence to $0$**:
   - `TruncatedTreeAut.leafFixRecurrencePoly` ($\phi_d(x)$), its monotonicity and quadratic
     contraction bound `leafFixRecurrencePoly_le_sub_sq`, and iterate convergence
     `tendsto_iterate_leafFixRecurrencePoly_atTop`.
   - Unconditional proofs of `tendsto_leafFixingRatio_iteratedEvenSubgroup_atTop` ($d \ge 2$) and
     `tendsto_leafFixingRatio_iteratedAltSubgroup_atTop` ($d \ge 3$), together with the sharpness
     witness `leafFixingRatio_iteratedAltSubgroup_two` ($d = 2$, constant ratio $1$).

## Main declarations

- `TruncatedTreeAut.FixesLeaf`, `TruncatedTreeAut.fixesLeaf_def`, `TruncatedTreeAut.fixesLeaf_iff`,
  `TruncatedTreeAut.fixesLeaf_succ_iff`, `TruncatedTreeAut.fixesLeaf_conj`,
  `TruncatedTreeAut.not_fixesLeaf_swap_fin2`, `TruncatedTreeAut.leafFixingRatio`,
  `TruncatedTreeAut.leafFixingRatio_mem_Icc`
- `TruncatedTreeAut.countEnFix`, `TruncatedTreeAut.countEnId`, `TruncatedTreeAut.countEnFixId`,
  `TruncatedTreeAut.countEnSupport`, `TruncatedTreeAut.countEnFixSupport`,
  `TruncatedTreeAut.countWnFixId`, `TruncatedTreeAut.countWnFixId_eq`,
  `TruncatedTreeAut.countWnFixId_cast_eq_alternating_sum`,
  `TruncatedTreeAut.two_mul_countEnFiber_succ_eq`,
  `TruncatedTreeAut.two_mul_countEnFixFiber_succ_eq`,
  `TruncatedTreeAut.two_mul_countEnFixSupport_succ_eq`,
  `TruncatedTreeAut.countEnFixId_three_two`, `TruncatedTreeAut.countWnFixId_three_one`,
  `TruncatedTreeAut.two_mul_countEnFixId_three_two_ne_countWnFixId`,
  `TruncatedTreeAut.two_mul_countEnFixId_succ_add_le`
- `TruncatedTreeAut.leafFixRecurrencePoly`, `TruncatedTreeAut.leafFixRecurrencePoly_monotoneOn`,
  `TruncatedTreeAut.leafFixRecurrencePoly_le_sub_sq`,
  `TruncatedTreeAut.tendsto_iterate_leafFixRecurrencePoly_atTop`,
  `TruncatedTreeAut.leafFixingRatio_iteratedEvenSubgroup_succ_le_leafFixRecurrencePoly_of_le`,
  `TruncatedTreeAut.tendsto_leafFixingRatio_iteratedEvenSubgroup_atTop`,
  `TruncatedTreeAut.leafFixingRatio_iteratedAltSubgroup_succ_eq`,
  `TruncatedTreeAut.tendsto_leafFixingRatio_iteratedAltSubgroup_atTop`,
  `TruncatedTreeAut.leafFixingRatio_iteratedAltSubgroup_two`
-/

@[expose] public section

namespace TruncatedTreeAut

/-! ### 1. Leaf-Fixing Predicate and Subgroup Leaf-Fixing Ratio -/

section LeafFixingBasics

/-- A depth-$n$ truncated tree automorphism $g \in \mathrm{Aut}(X^{[n]})$ fixes a leaf if
`bottomHom g` has a fixed point in $X^n$. -/
def FixesLeaf {X : Type*} {n : ℕ} (g : TruncatedTreeAut X n) : Prop :=
  ∃ v : List.Vector X n, bottomHom g v = v

/-- Definitional unfolding of `FixesLeaf`. -/
theorem fixesLeaf_def {X : Type*} {n : ℕ} (g : TruncatedTreeAut X n) :
    FixesLeaf g = ∃ v : List.Vector X n, bottomHom g v = v := rfl

/-- Characterization of `FixesLeaf g`. -/
@[grind =]
theorem fixesLeaf_iff {X : Type*} {n : ℕ} {g : TruncatedTreeAut X n} :
    FixesLeaf g ↔ ∃ v : List.Vector X n, bottomHom g v = v := Iff.rfl

/-- At depth $0$, every truncated tree automorphism fixes the unique root leaf `.nil`. -/
@[simp]
theorem fixesLeaf_zero {X : Type*} (g : TruncatedTreeAut X 0) : FixesLeaf g :=
  ⟨.nil, Subsingleton.elim _ _⟩

/-- Over a nonempty alphabet, the identity automorphism fixes a leaf at every depth $n$. -/
theorem fixesLeaf_one {X : Type*} [Nonempty X] {n : ℕ} :
    FixesLeaf (1 : TruncatedTreeAut X n) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨List.Vector.replicate n x, by simp⟩

/-- At depth $n + 1$, $g$ fixes a leaf iff there exists $x \in X$ fixed by `g.firstLevelPerm`
whose section `g.restrictLetter x` fixes a leaf at depth $n$. -/
@[simp, grind =]
theorem fixesLeaf_succ_iff {X : Type*} {n : ℕ} (g : TruncatedTreeAut X (n + 1)) :
    FixesLeaf g ↔ ∃ x : X, g.firstLevelPerm x = x ∧ FixesLeaf (g.restrictLetter x) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨x, w, rfl⟩ := List.Vector.exists_eq_cons v
    rw [bottomHom_cons] at hv
    exact ⟨x, by simpa using congrArg List.Vector.head hv, w,
      by simpa using congrArg List.Vector.tail hv⟩
  · rintro ⟨x, hx, w, hw⟩
    exact ⟨x ::ᵥ w, by rw [bottomHom_cons, hx, hw]⟩

/-- At depth $1$, $g$ fixes a leaf iff `g.firstLevelPerm` fixes some letter $x \in X$. -/
@[grind =]
theorem fixesLeaf_one_level_iff {X : Type*} (g : TruncatedTreeAut X 1) :
    FixesLeaf g ↔ ∃ x : X, g.firstLevelPerm x = x := by
  simp [fixesLeaf_succ_iff]

/-- Conjugacy invariance of `FixesLeaf`. -/
@[simp, grind =]
theorem fixesLeaf_conj {X : Type*} {n : ℕ} (h g : TruncatedTreeAut X n) :
    FixesLeaf (h * g * h⁻¹) ↔ FixesLeaf g := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨bottomHom h⁻¹ v, ?_⟩
    have h1 : bottomHom h (bottomHom g (bottomHom h⁻¹ v)) = v := by
      simpa [map_mul, Equiv.Perm.mul_apply] using hv
    have hinv : bottomHom h⁻¹ (bottomHom h (bottomHom g (bottomHom h⁻¹ v))) =
        bottomHom g (bottomHom h⁻¹ v) := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [← hinv, h1]
  · rintro ⟨v, hv⟩
    refine ⟨bottomHom h v, ?_⟩
    simp [map_mul, map_inv, Equiv.Perm.mul_apply, hv]

/-- Negative non-vacuity witness for `FixesLeaf`: swapping $0$ and $1$ on `Fin 2` fixes no leaf. -/
theorem not_fixesLeaf_swap_fin2 :
    ¬ FixesLeaf (depthOneMulEquiv.symm (Equiv.swap (0 : Fin 2) 1)) := by
  rw [fixesLeaf_one_level_iff, firstLevelPerm_depthOneMulEquiv_symm]
  rintro ⟨x, hx⟩
  fin_cases x <;> simp at hx

/-- Leaf-fixing proportion $|H_{\mathrm{fix}}| / |H|$ of a subgroup
$H \le \mathrm{Aut}(X^{[n]})$. -/
noncomputable def leafFixingRatio {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n)) : ℝ :=
  (Nat.card {g : H // FixesLeaf g.1} : ℝ) / (Nat.card H : ℝ)

/-- Definitional unfolding of `leafFixingRatio H`. -/
theorem leafFixingRatio_def {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n)) :
    leafFixingRatio H = (Nat.card {g : H // FixesLeaf g.1} : ℝ) / (Nat.card H : ℝ) := rfl

/-- `leafFixingRatio H` is always non-negative. -/
theorem leafFixingRatio_nonneg {X : Type*} {n : ℕ} (H : Subgroup (TruncatedTreeAut X n)) :
    0 ≤ leafFixingRatio H := by unfold leafFixingRatio; positivity

/-- Over a finite alphabet $X$, `leafFixingRatio H ≤ 1`. -/
theorem leafFixingRatio_le_one {X : Type*} [Finite X] {n : ℕ}
    (H : Subgroup (TruncatedTreeAut X n)) :
    leafFixingRatio H ≤ 1 := by
  rw [leafFixingRatio_def, div_le_one (Nat.cast_pos.mpr Nat.card_pos)]
  exact_mod_cast Finite.card_subtype_le (fun g : H ↦ FixesLeaf g.1)

/-- Over a finite alphabet $X$, `leafFixingRatio H ∈ [0, 1]`. -/
theorem leafFixingRatio_mem_Icc {X : Type*} [Finite X] {n : ℕ}
    (H : Subgroup (TruncatedTreeAut X n)) :
    leafFixingRatio H ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨leafFixingRatio_nonneg H, leafFixingRatio_le_one H⟩

/-- Congruence of `leafFixingRatio` under subgroup equality. -/
theorem leafFixingRatio_eq_of_eq {X : Type*} {n : ℕ}
    {H₁ H₂ : Subgroup (TruncatedTreeAut X n)} (h : H₁ = H₂) :
    leafFixingRatio H₁ = leafFixingRatio H₂ := by subst h; rfl

/-- At depth $0$, every subgroup has leaf-fixing ratio $1$. -/
@[simp, grind =]
theorem leafFixingRatio_zero {X : Type*} (H : Subgroup (TruncatedTreeAut X 0)) :
    leafFixingRatio H = 1 := by
  have : Unique {g : H // FixesLeaf g.1} :=
    ⟨⟨⟨1, H.one_mem⟩, fixesLeaf_zero 1⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  rw [leafFixingRatio_def, Nat.card_unique, Nat.card_unique]; norm_num

end LeafFixingBasics

/-! ### 2. Wreath Fiber Counting for $E_{d,n}$ and Counterexample at $d = 3, n = 1$ -/

section WreathFiberCounting

/-- Number of leaf-fixing elements in $E_{d,n}$. -/
noncomputable def countEnFix (d n : ℕ) : ℕ :=
  Nat.card {g : iteratedEvenSubgroup d n // FixesLeaf g.1}

/-- Number of elements in $E_{d,n}$ acting trivially on level $1$ ($A_{d,n,\mathrm{id}}$). -/
noncomputable def countEnId (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.card {g : iteratedEvenSubgroup d (n + 1) // g.1.firstLevelPerm = 1}

/-- Number of leaf-fixing elements in $E_{d,n}$ acting trivially on level $1$
($A'_{d,n,\mathrm{id}}$). -/
noncomputable def countEnFixId (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.card {g : iteratedEvenSubgroup d (n + 1) //
      FixesLeaf g.1 ∧ g.1.firstLevelPerm = 1}

/-- Number of elements in $E_{d,n}$ whose level-$1$ permutation has support size $k$
($A_{d,n,k}$). -/
noncomputable def countEnSupport (d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => Nat.card {g : iteratedEvenSubgroup d (n + 1) // g.1.firstLevelPerm.support.card = k}

/-- Number of leaf-fixing elements in $E_{d,n}$ whose level-$1$ permutation has support size $k$
($A'_{d,n,k}$). -/
noncomputable def countEnFixSupport (d : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => Nat.card {g : iteratedEvenSubgroup d (n + 1) //
      FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = k}

/-- Number of leaf-fixing elements in the full top-wreath product $E_{d,n} \wr S_d$ acting
trivially on level $1$. -/
noncomputable def countWnFixId (d n : ℕ) : ℕ :=
  Nat.card {f : Fin d → iteratedEvenSubgroup d n // ∃ x : Fin d, FixesLeaf (f x).1}

/-- Definitional unfolding of `countEnFix`. -/
theorem countEnFix_def (d n : ℕ) :
    countEnFix d n = Nat.card {g : iteratedEvenSubgroup d n // FixesLeaf g.1} := rfl

/-- `countEnFix d n ≤ Nat.card (iteratedEvenSubgroup d n)`. -/
theorem countEnFix_le_card (d n : ℕ) :
    countEnFix d n ≤ Nat.card (iteratedEvenSubgroup d n) :=
  Finite.card_subtype_le _

/-- `countEnSupport d n 0 = countEnId d n`. -/
@[simp, grind =]
theorem countEnSupport_zero (d : ℕ) : ∀ n : ℕ, countEnSupport d n 0 = countEnId d n
  | 0 => rfl
  | n + 1 => Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
      simp [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff])

/-- `countEnFixSupport d n 0 = countEnFixId d n`. -/
@[simp, grind =]
theorem countEnFixSupport_zero (d : ℕ) : ∀ n : ℕ, countEnFixSupport d n 0 = countEnFixId d n
  | 0 => rfl
  | n + 1 => Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
      simp [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff])

private theorem card_support_perm_ne_one {α : Type*} [Fintype α] [DecidableEq α]
    (τ : Equiv.Perm α) : τ.support.card ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have ha_mem : a ∈ τ.support := by rw [ha]; exact Finset.mem_singleton_self a
  have hτa_mem : τ a ∈ τ.support := by
    rw [Equiv.Perm.mem_support] at ha_mem ⊢
    exact fun eq ↦ ha_mem (τ.injective eq)
  rw [ha, Finset.mem_singleton] at hτa_mem
  exact (Equiv.Perm.mem_support.mp ha_mem) hτa_mem

/-- No permutation has support of size $1$, so `countEnSupport d n 1 = 0`. -/
@[simp, grind =]
theorem countEnSupport_one_eq_zero (d : ℕ) : ∀ n : ℕ, countEnSupport d n 1 = 0
  | 0 => rfl
  | n + 1 => by
    have : IsEmpty {g : iteratedEvenSubgroup d (n + 1) // g.1.firstLevelPerm.support.card = 1} :=
      ⟨fun g ↦ card_support_perm_ne_one g.1.1.firstLevelPerm g.2⟩
    exact Nat.card_of_isEmpty

/-- No leaf-fixing automorphism has level-$1$ support of size $1$: `countEnFixSupport d n 1 = 0`. -/
@[simp, grind =]
theorem countEnFixSupport_one_eq_zero (d : ℕ) : ∀ n : ℕ, countEnFixSupport d n 1 = 0
  | 0 => rfl
  | n + 1 => by
    have : IsEmpty {g : iteratedEvenSubgroup d (n + 1) //
        FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = 1} :=
      ⟨fun g ↦ card_support_perm_ne_one g.1.1.firstLevelPerm g.2.2⟩
    exact Nat.card_of_isEmpty

/-- For $n \ge 1$, no leaf-fixing automorphism in $E_{d,n}$ acts on level $1$ as a derangement
(support size $d$): `countEnFixSupport d n d = 0`. -/
@[simp, grind =]
theorem countEnFixSupport_self_eq_zero {d n : ℕ} (hn : 1 ≤ n) :
    countEnFixSupport d n d = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : IsEmpty {g : iteratedEvenSubgroup d (m + 1) //
      FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = d} := by
    refine ⟨fun ⟨g, hfix, hcard⟩ ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := (fixesLeaf_succ_iff g.1).mp hfix
    have huniv : g.1.firstLevelPerm.support = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hcard)
    have hmem : x ∈ g.1.firstLevelPerm.support := by rw [huniv]; exact Finset.mem_univ x
    exact (Equiv.Perm.mem_support.mp hmem) hx
  exact Nat.card_of_isEmpty

private theorem natCard_eq_sum_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)

private theorem natCard_eq_sum_range_fibers {α : Type*} [Finite α] {m : ℕ} (f : α → ℕ)
    (hf : ∀ a : α, f a < m) :
    Nat.card α = ∑ k ∈ Finset.range m, Nat.card {a : α // f a = k} := by
  rw [natCard_eq_sum_fibers (fun a : α ↦ (⟨f a, hf a⟩ : Fin m))]
  have hcongr : (∑ b : Fin m, Nat.card {a : α // (⟨f a, hf a⟩ : Fin m) = b}) =
      ∑ b : Fin m, Nat.card {a : α // f a = b.1} :=
    Finset.sum_congr rfl fun _ _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Fin.ext_iff)
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card {a : α // f a = k})]

/-- Support-size decomposition of $|E_{d,n+1}|$. -/
theorem card_iteratedEvenSubgroup_eq_sum_countEnSupport (d n : ℕ) :
    Nat.card (iteratedEvenSubgroup d (n + 1)) =
      ∑ k ∈ Finset.range (d + 1), countEnSupport d (n + 1) k :=
  natCard_eq_sum_range_fibers
    (fun g : iteratedEvenSubgroup d (n + 1) ↦ g.1.firstLevelPerm.support.card)
    (fun g ↦ Nat.lt_succ_of_le (by simpa using Finset.card_le_univ g.1.firstLevelPerm.support))

/-- Support-size decomposition of $|E_{d,n+1,\mathrm{fix}}|$. -/
theorem countEnFix_eq_sum_countEnFixSupport (d n : ℕ) :
    countEnFix d (n + 1) = ∑ k ∈ Finset.range (d + 1), countEnFixSupport d (n + 1) k := by
  rw [countEnFix_def, natCard_eq_sum_range_fibers
    (fun g : {g : iteratedEvenSubgroup d (n + 1) // FixesLeaf g.1} ↦
      g.1.1.firstLevelPerm.support.card)
    (fun g ↦ Nat.lt_succ_of_le (by simpa using Finset.card_le_univ g.1.1.firstLevelPerm.support))]
  refine Finset.sum_congr rfl fun _ _ ↦ Nat.card_congr
    { toFun := fun ⟨⟨g, h1⟩, h2⟩ ↦ ⟨g, h1, h2⟩
      invFun := fun ⟨g, h1, h2⟩ ↦ ⟨⟨g, h1⟩, h2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

private theorem natCard_exists_mem_finset {α H : Type*} [Fintype α] [Finite H]
    (s : Finset α) (P : H → Prop) :
    Nat.card {f : α → H // ∃ x ∈ s, P (f x)} =
      Nat.card H ^ (Fintype.card α - s.card) *
        (Nat.card H ^ s.card - (Nat.card H - Nat.card {h : H // P h}) ^ s.card) := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hcompl : Nat.card {f : α → H // ∃ x ∈ s, P (f x)} +
      Nat.card {f : α → H // ¬ ∃ x ∈ s, P (f x)} = Nat.card (α → H) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  have hneg_equiv : {f : α → H // ¬ ∃ x ∈ s, P (f x)} ≃
      (↥s → {h : H // ¬ P h}) × ({a : α // a ∉ s} → H) :=
    { toFun := fun ⟨f, hf⟩ ↦
        (fun x ↦ ⟨f x.1, fun hp ↦ hf ⟨x.1, x.2, hp⟩⟩, fun x ↦ f x.1)
      invFun := fun ⟨f₁, f₂⟩ ↦
        ⟨fun a ↦ if h : a ∈ s then (f₁ ⟨a, h⟩).1 else f₂ ⟨a, h⟩, by
          rintro ⟨x, hx, hp⟩
          simp only [hx, ↓reduceDIte] at hp
          exact (f₁ ⟨x, hx⟩).2 hp⟩
      left_inv := fun ⟨_, _⟩ ↦ by
        apply Subtype.ext; funext a; by_cases h : a ∈ s <;> simp [h]
      right_inv := fun ⟨_, _⟩ ↦ by
        refine Prod.ext (funext fun ⟨_, ha⟩ ↦ Subtype.ext (by simp [ha]))
          (funext fun ⟨_, ha⟩ ↦ by simp [ha]) }
  have hneg_card : Nat.card {f : α → H // ¬ ∃ x ∈ s, P (f x)} =
      (Nat.card H - Nat.card {h : H // P h}) ^ s.card *
        Nat.card H ^ (Fintype.card α - s.card) := by
    rw [Nat.card_congr hneg_equiv, Nat.card_prod, Nat.card_fun, Nat.card_fun]
    have hsub_compl : Nat.card {h : H // ¬ P h} = Nat.card H - Nat.card {h : H // P h} := by
      have hadd : Nat.card {h : H // P h} + Nat.card {h : H // ¬ P h} = Nat.card H := by
        simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_filter_add_card_filter_not _
      omega
    have hcard_s : Nat.card ↥s = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    have hcard_ns : Nat.card {a : α // a ∉ s} = Fintype.card α - s.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hsub_compl, hcard_s, hcard_ns]
  have htot : Nat.card (α → H) = Nat.card H ^ (Fintype.card α - s.card) * Nat.card H ^ s.card := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := α), ← pow_add,
      Nat.sub_add_cancel (Finset.card_le_univ s)]
  rw [htot, hneg_card, mul_comm ((Nat.card H - Nat.card {h : H // P h}) ^ s.card)] at hcompl
  rw [Nat.mul_sub]
  omega

/-- Exact full-wreath leaf-fixing count at $\tau = 1$:
$\mathrm{countWnFixId}(d, n) = |E_{d,n}|^d - (|E_{d,n}| - |E_{d,n,\mathrm{fix}}|)^d$. -/
theorem countWnFixId_eq (d n : ℕ) :
    countWnFixId d n =
      Nat.card (iteratedEvenSubgroup d n) ^ d -
        (Nat.card (iteratedEvenSubgroup d n) - countEnFix d n) ^ d := by
  have heq : Nat.card {f : Fin d → iteratedEvenSubgroup d n // ∃ x : Fin d, FixesLeaf (f x).1} =
      Nat.card {f : Fin d → iteratedEvenSubgroup d n //
        ∃ x ∈ (Finset.univ : Finset (Fin d)), FixesLeaf (f x).1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  rw [countWnFixId, heq,
    natCard_exists_mem_finset (Finset.univ : Finset (Fin d))
      (fun h : iteratedEvenSubgroup d n ↦ FixesLeaf h.1)]
  simp [countEnFix_def]

private theorem pow_sub_pow_eq_alternating_sum {a b : ℕ} (hba : b ≤ a) (m : ℕ) :
    ((a ^ m - (a - b) ^ m : ℕ) : ℤ) =
      ∑ j ∈ Finset.Icc 1 m,
        (-1 : ℤ) ^ (j - 1) * (m.choose j : ℤ) * (b : ℤ) ^ j * (a : ℤ) ^ (m - j) := by
  have hle : (a - b) ^ m ≤ a ^ m := Nat.pow_le_pow_left (Nat.sub_le a b) m
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hba]
  have hbin : ((a : ℤ) - (b : ℤ)) ^ m =
      ∑ j ∈ Finset.range (m + 1), (-(b : ℤ)) ^ j * (a : ℤ) ^ (m - j) * (m.choose j : ℤ) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [hbin, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    sub_add_cancel_right]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
      by have := Finset.mem_Icc.mp hj; omega⟩)
    (fun k _ ↦ ?_)
  rw [Nat.add_sub_cancel, neg_pow, pow_succ']
  ring

/-- Alternating binomial inclusion-exclusion expansion of `countWnFixId d n`. -/
theorem countWnFixId_cast_eq_alternating_sum (d n : ℕ) :
    (countWnFixId d n : ℤ) =
      ∑ j ∈ Finset.Icc 1 d,
        (-1 : ℤ) ^ (j - 1) * (d.choose j : ℤ) *
          (countEnFix d n : ℤ) ^ j * (Nat.card (iteratedEvenSubgroup d n) : ℤ) ^ (d - j) := by
  rw [countWnFixId_eq, pow_sub_pow_eq_alternating_sum (countEnFix_le_card d n)]

private theorem two_mul_card_sign_fiber {d m : ℕ} (hd : 2 ≤ d)
    (ε : ℤˣ) (P : (Fin d → iteratedEvenSubgroup d (m + 1)) → Prop) (x₀ : Fin d)
    (hP : ∀ (f : Fin d → iteratedEvenSubgroup d (m + 1)) (u : iteratedEvenSubgroup d (m + 1)),
      P (Function.update f x₀ u) ↔ P f) :
    2 * Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) = ε} =
      Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) // P f} := by
  classical
  let u₀ : iteratedEvenSubgroup d (m + 1) :=
    ⟨oddSwapLift d hd m, oddSwapLift_mem_iteratedEvenSubgroup hd m⟩
  have hu₀ : firstLevelSign u₀.1 = -1 := firstLevelSign_oddSwapLift hd m
  have hprod_upd : ∀ (f : Fin d → iteratedEvenSubgroup d (m + 1))
      (v : iteratedEvenSubgroup d (m + 1)),
      (∏ x : Fin d, firstLevelSign (Function.update f x₀ (v * f x₀) x).1) =
        firstLevelSign v.1 * ∏ x : Fin d, firstLevelSign (f x).1 := by
    intro f v
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x₀)]
    have hrest : (∏ x ∈ Finset.univ.erase x₀,
        firstLevelSign (Function.update f x₀ (v * f x₀) x).1) =
        ∏ x ∈ Finset.univ.erase x₀, firstLevelSign (f x).1 :=
      Finset.prod_congr rfl fun _ hx ↦ by simp [(Finset.mem_erase.mp hx).1]
    rw [hrest, Function.update_self, Subgroup.coe_mul, map_mul, mul_assoc]
  have hbij : {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) = ε} ≃
      {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) ≠ ε} :=
    { toFun := fun ⟨f, hPf, hsign⟩ ↦
        ⟨Function.update f x₀ (u₀ * f x₀), (hP f _).mpr hPf, by
          rw [hprod_upd, hu₀, hsign]; rcases Int.units_eq_one_or ε with rfl | rfl <;> decide⟩
      invFun := fun ⟨f, hPf, hsign⟩ ↦
        ⟨Function.update f x₀ (u₀⁻¹ * f x₀), (hP f _).mpr hPf, by
          have hne_neg : (∏ x : Fin d, firstLevelSign (f x).1) = -ε := by
            rcases Int.units_eq_one_or (∏ x : Fin d, firstLevelSign (f x).1) with h1 | h1 <;>
            rcases Int.units_eq_one_or ε with rfl | rfl <;> simp_all
          rw [hprod_upd, Subgroup.coe_inv, map_inv, hu₀, hne_neg]
          rcases Int.units_eq_one_or ε with rfl | rfl <;> decide⟩
      left_inv := fun ⟨_, _, _⟩ ↦ by
        apply Subtype.ext; funext x
        by_cases hx : x = x₀
        · subst hx; simp [Function.update_self, ← mul_assoc]
        · simp [hx]
      right_inv := fun ⟨_, _, _⟩ ↦ by
        apply Subtype.ext; funext x
        by_cases hx : x = x₀
        · subst hx; simp [Function.update_self, ← mul_assoc]
        · simp [hx] }
  have hsplit : Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) = ε} +
      Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) ≠ ε} =
      Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) // P f} := by
    have : Fintype {f : Fin d → iteratedEvenSubgroup d (m + 1) // P f} := Fintype.ofFinite _
    let e1 : {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) = ε} ≃
      {f : {f : Fin d → iteratedEvenSubgroup d (m + 1) // P f} //
        (∏ x : Fin d, firstLevelSign (f.1 x).1) = ε} :=
      ⟨fun ⟨f, h1, h2⟩ ↦ ⟨⟨f, h1⟩, h2⟩, fun ⟨⟨f, h1⟩, h2⟩ ↦ ⟨f, h1, h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e2 : {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        P f ∧ (∏ x : Fin d, firstLevelSign (f x).1) ≠ ε} ≃
      {f : {f : Fin d → iteratedEvenSubgroup d (m + 1) // P f} //
        ¬ (∏ x : Fin d, firstLevelSign (f.1 x).1) = ε} :=
      ⟨fun ⟨f, h1, h2⟩ ↦ ⟨⟨f, h1⟩, h2⟩, fun ⟨⟨f, h1⟩, h2⟩ ↦ ⟨f, h1, h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e1, Nat.card_congr e2]
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  rw [← Nat.card_congr hbij] at hsplit
  omega

private def enFiberEquiv (d m : ℕ) (τ : Equiv.Perm (Fin d)) :
    {g : iteratedEvenSubgroup d (m + 2) // g.1.firstLevelPerm = τ} ≃
      {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        (∏ x : Fin d, firstLevelSign (f x).1) = Equiv.Perm.sign τ} where
  toFun g :=
    ⟨fun x ↦ ⟨g.1.1.restrictLetter x, (mem_iteratedEvenSubgroup_succ_succ_iff.mp g.1.2).1 x⟩, by
      have hsign := (mem_iteratedEvenSubgroup_succ_succ_iff.mp g.1.2).2
      rw [wreathSign_apply, firstLevelSign_apply, g.2] at hsign
      have hsq : Equiv.Perm.sign τ * Equiv.Perm.sign τ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
      calc
        ∏ x : Fin d, firstLevelSign (g.1.1.restrictLetter x)
            = Equiv.Perm.sign τ * (Equiv.Perm.sign τ *
                ∏ x : Fin d, firstLevelSign (g.1.1.restrictLetter x)) := by
                  rw [← mul_assoc, hsq, one_mul]
        _ = Equiv.Perm.sign τ := by rw [hsign, mul_one]⟩
  invFun f :=
    ⟨⟨wreathMk τ (fun x ↦ (f.1 x).1), by
      rw [mem_iteratedEvenSubgroup_succ_succ_iff]
      refine ⟨fun x ↦ by simp [(f.1 x).2], ?_⟩
      rw [wreathSign_apply, firstLevelSign_wreathMk]
      have hprod :
          (∏ x : Fin d, firstLevelSign ((wreathMk τ (fun y ↦ (f.1 y).1)).restrictLetter x)) =
            Equiv.Perm.sign τ := by simpa using f.2
      rw [hprod]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]⟩,
      firstLevelPerm_wreathMk _ _⟩
  left_inv g := by
    apply Subtype.ext; apply Subtype.ext
    simpa [g.2] using wreathMk_firstLevelPerm_restrictLetter g.1.1
  right_inv _ := by
    apply Subtype.ext; funext _; apply Subtype.ext; simp

private def enFixFiberEquiv (d m : ℕ) (τ : Equiv.Perm (Fin d)) :
    {g : iteratedEvenSubgroup d (m + 2) // FixesLeaf g.1 ∧ g.1.firstLevelPerm = τ} ≃
      {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        (∃ x ∈ τ.supportᶜ, FixesLeaf (f x).1) ∧
          (∏ x : Fin d, firstLevelSign (f x).1) = Equiv.Perm.sign τ} where
  toFun g :=
    let p := enFiberEquiv d m τ ⟨g.1, g.2.2⟩
    ⟨p.1, ⟨by
      obtain ⟨x, hx, hfix⟩ := (fixesLeaf_succ_iff g.1.1).mp g.2.1
      rw [g.2.2] at hx
      exact ⟨x, Finset.mem_compl.mpr (by simp [Equiv.Perm.mem_support, hx]), hfix⟩, p.2⟩⟩
  invFun f :=
    let g := (enFiberEquiv d m τ).symm ⟨f.1, f.2.2⟩
    ⟨g.1, ⟨by
      rw [fixesLeaf_succ_iff]
      obtain ⟨x, hx, hfix⟩ := f.2.1
      have hτx : τ x = x := by simpa [Equiv.Perm.mem_support] using Finset.mem_compl.mp hx
      have hg : g.1.1 = wreathMk τ (fun y ↦ (f.1 y).1) := rfl
      exact ⟨x, by rw [hg, firstLevelPerm_wreathMk]; exact hτx,
        by rw [hg, restrictLetter_wreathMk]; exact hfix⟩, g.2⟩⟩
  left_inv g := Subtype.ext (congrArg
    (fun x : {g : iteratedEvenSubgroup d (m + 2) // g.1.firstLevelPerm = τ} ↦ x.1)
    ((enFiberEquiv d m τ).left_inv ⟨g.1, g.2.2⟩))
  right_inv f := Subtype.ext (congrArg
    (fun x : {f : Fin d → iteratedEvenSubgroup d (m + 1) //
      (∏ x : Fin d, firstLevelSign (f x).1) = Equiv.Perm.sign τ} ↦ x.1)
    ((enFiberEquiv d m τ).right_inv ⟨f.1, f.2.2⟩))

/-- For $d \ge 2$ and $n \ge 1$, every level-$1$ fiber of $E_{d,n+1}$ over $\tau \in S_d$ has
exact size $|E_{d,n}|^d / 2$. -/
theorem two_mul_countEnFiber_succ_eq {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (τ : Equiv.Perm (Fin d)) :
    2 * Nat.card {g : iteratedEvenSubgroup d (n + 1) // g.1.firstLevelPerm = τ} =
      Nat.card (iteratedEvenSubgroup d n) ^ d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heq : Nat.card {g : iteratedEvenSubgroup d (m + 2) // g.1.firstLevelPerm = τ} =
      Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        True ∧ (∏ x : Fin d, firstLevelSign (f x).1) = Equiv.Perm.sign τ} :=
    (Nat.card_congr (enFiberEquiv d m τ)).trans
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp))
  rw [heq, two_mul_card_sign_fiber hd (Equiv.Perm.sign τ) (fun _ ↦ True)
    ⟨0, by omega⟩ (fun _ _ ↦ Iff.rfl)]
  have htrue : Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) // True} =
      Nat.card (Fin d → iteratedEvenSubgroup d (m + 1)) :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial)
  rw [htrue, Nat.card_fun, Nat.card_fin]

/-- Exact factor-$1/2$ leaf-fixing fiber identity for any $\tau \in S_d$ with
$1 \le |\mathrm{supp}(\tau)|$: for $d \ge 2$ and $n \ge 1$,
$2 |\{g \in E_{d,n+1,\mathrm{fix}} \mid \sigma_g = \tau\}| =
|E_{d,n}|^{|\mathrm{supp}(\tau)|} (|E_{d,n}|^{d - |\mathrm{supp}(\tau)|} -
(|E_{d,n}| - |E_{d,n,\mathrm{fix}}|)^{d - |\mathrm{supp}(\tau)|})$. -/
theorem two_mul_countEnFixFiber_succ_eq {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    {τ : Equiv.Perm (Fin d)} (hτ : 1 ≤ τ.support.card) :
    2 * Nat.card {g : iteratedEvenSubgroup d (n + 1) //
        FixesLeaf g.1 ∧ g.1.firstLevelPerm = τ} =
      Nat.card (iteratedEvenSubgroup d n) ^ τ.support.card *
        (Nat.card (iteratedEvenSubgroup d n) ^ (d - τ.support.card) -
          (Nat.card (iteratedEvenSubgroup d n) - countEnFix d n) ^ (d - τ.support.card)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < τ.support.card)
  rw [Nat.card_congr (enFixFiberEquiv d m τ)]
  have hinv : ∀ (f : Fin d → iteratedEvenSubgroup d (m + 1)) (u : iteratedEvenSubgroup d (m + 1)),
      (∃ x ∈ τ.supportᶜ, FixesLeaf (Function.update f x₀ u x).1) ↔
        (∃ x ∈ τ.supportᶜ, FixesLeaf (f x).1) := by
    intro f u
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    have hne : x ≠ x₀ := fun h ↦ (Finset.mem_compl.mp hx) (h ▸ hx₀)
    simp [hne]
  rw [two_mul_card_sign_fiber hd (Equiv.Perm.sign τ) _ x₀ hinv,
    natCard_exists_mem_finset τ.supportᶜ (fun h : iteratedEvenSubgroup d (m + 1) ↦ FixesLeaf h.1)]
  have hcompl : τ.supportᶜ.card = d - τ.support.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsub : Fintype.card (Fin d) - τ.supportᶜ.card = τ.support.card := by
    rw [Fintype.card_fin, hcompl]
    exact Nat.sub_sub_self (by simpa using Finset.card_le_univ τ.support)
  rw [hsub, hcompl, countEnFix_def]

/-- Exact support-size leaf-fixing fiber identity for $1 \le k \le d$ ($d \ge 2, n \ge 1$). -/
theorem two_mul_countEnFixSupport_succ_eq {d n k : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hk1 : 1 ≤ k) :
    2 * countEnFixSupport d (n + 1) k =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k)).card *
        (Nat.card (iteratedEvenSubgroup d n) ^ k *
          (Nat.card (iteratedEvenSubgroup d n) ^ (d - k) -
            (Nat.card (iteratedEvenSubgroup d n) - countEnFix d n) ^ (d - k))) := by
  let S := Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k)
  have hdecomp : countEnFixSupport d (n + 1) k =
      ∑ τ ∈ S, Nat.card {g : iteratedEvenSubgroup d (n + 1) //
        FixesLeaf g.1 ∧ g.1.firstLevelPerm = τ} := by
    have h1 := natCard_eq_sum_fibers
      (f := fun g : {g : iteratedEvenSubgroup d (n + 1) //
          FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = k} ↦ g.1.1.firstLevelPerm)
    change Nat.card {g : iteratedEvenSubgroup d (n + 1) //
      FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = k} = _
    rw [h1, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun τ hτ ↦ Nat.card_congr
        ⟨fun ⟨⟨g, hfix, _⟩, hp⟩ ↦ ⟨g, hfix, hp⟩,
          fun ⟨g, hfix, hp⟩ ↦ ⟨⟨g, hfix, hp ▸ (Finset.mem_filter.mp hτ).2⟩, hp⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    · intro τ _ hτ
      have hne : τ.support.card ≠ k := fun hk ↦ hτ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have : IsEmpty {a : {g : iteratedEvenSubgroup d (n + 1) //
          FixesLeaf g.1 ∧ g.1.firstLevelPerm.support.card = k} // a.1.1.firstLevelPerm = τ} :=
        ⟨fun ⟨⟨_, _, hcard⟩, hperm⟩ ↦ hne (hperm ▸ hcard)⟩
      exact Nat.card_of_isEmpty
  rw [hdecomp, Finset.mul_sum]
  have hconst : ∀ τ ∈ S,
      2 * Nat.card {g : iteratedEvenSubgroup d (n + 1) //
        FixesLeaf g.1 ∧ g.1.firstLevelPerm = τ} =
      Nat.card (iteratedEvenSubgroup d n) ^ k *
        (Nat.card (iteratedEvenSubgroup d n) ^ (d - k) -
          (Nat.card (iteratedEvenSubgroup d n) - countEnFix d n) ^ (d - k)) := fun τ hτ ↦ by
    have hτk : τ.support.card = k := (Finset.mem_filter.mp hτ).2
    rw [two_mul_countEnFixFiber_succ_eq hd hn (hτk ▸ hk1), hτk]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

/-- At $d = 3$ and $n = 1$, $|E_{3,1}| = 6$. -/
theorem card_iteratedEvenSubgroup_three_one : Nat.card (iteratedEvenSubgroup 3 1) = 6 := by
  rw [iteratedEvenSubgroup_one, Subgroup.card_top, card_one, Nat.card_fin]; decide

/-- At $d = 3$ and $n = 1$, $|E_{3,1,\mathrm{fix}}| = 4$. -/
theorem countEnFix_three_one : countEnFix 3 1 = 4 := by
  have heq : {g : iteratedEvenSubgroup 3 1 // FixesLeaf g.1} ≃
      {τ : Equiv.Perm (Fin 3) // ∃ x : Fin 3, τ x = x} :=
    ⟨fun g ↦ ⟨g.1.1.firstLevelPerm, (fixesLeaf_one_level_iff g.1.1).mp g.2⟩,
      fun τ ↦ ⟨⟨depthOneMulEquiv.symm τ.1, trivial⟩,
        (fixesLeaf_one_level_iff _).mpr (by simpa using τ.2)⟩,
      fun g ↦ Subtype.ext (Subtype.ext (depthOneMulEquiv.symm_apply_apply g.1.1)),
      fun _ ↦ Subtype.ext (by simp)⟩
  rw [countEnFix_def, Nat.card_congr heq, Nat.card_eq_fintype_card]; decide

/-- At $d = 3$ and $n = 1$, `countWnFixId 3 1 = 208`. -/
theorem countWnFixId_three_one : countWnFixId 3 1 = 208 := by
  rw [countWnFixId_eq, card_iteratedEvenSubgroup_three_one, countEnFix_three_one]; decide

/-- At $d = 3$ and $n = 2$, `countEnId 3 2 = 108`. -/
theorem countEnId_three_two : countEnId 3 2 = 108 := by
  have h := two_mul_countEnFiber_succ_eq (d := 3) (n := 1) (by omega) le_rfl 1
  rw [card_iteratedEvenSubgroup_three_one] at h
  change 2 * countEnId 3 2 = 6 ^ 3 at h
  norm_num at h
  omega

/-- At $d = 3$ and $n = 2$, `countEnFixId 3 2 = 100`. -/
theorem countEnFixId_three_two : countEnFixId 3 2 = 100 := by
  classical
  have : Fintype (iteratedEvenSubgroup 3 1) := Fintype.ofFinite _
  have hder : ∀ τ : Equiv.Perm (Fin 3), (¬ ∃ x : Fin 3, τ x = x) → Equiv.Perm.sign τ = 1 :=
    fun τ hτ ↦ ((by decide : ∀ σ : Equiv.Perm (Fin 3),
      (∃ x : Fin 3, σ x = x) ∨ Equiv.Perm.sign σ = 1) τ).resolve_left hτ
  have heq_fix : countEnFixId 3 2 =
      Nat.card {f : Fin 3 → iteratedEvenSubgroup 3 1 //
        (∃ x : Fin 3, FixesLeaf (f x).1) ∧ (∏ x : Fin 3, firstLevelSign (f x).1) = 1} := by
    change Nat.card {g : iteratedEvenSubgroup 3 2 // FixesLeaf g.1 ∧ g.1.firstLevelPerm = 1} = _
    rw [Nat.card_congr (enFixFiberEquiv 3 0 1)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  have heq_id : countEnId 3 2 =
      Nat.card {f : Fin 3 → iteratedEvenSubgroup 3 1 //
        (∏ x : Fin 3, firstLevelSign (f x).1) = 1} := by
    change Nat.card {g : iteratedEvenSubgroup 3 2 // g.1.firstLevelPerm = 1} = _
    simpa using Nat.card_congr (enFiberEquiv 3 0 1)
  let U := Finset.univ.filter (fun f : Fin 3 → iteratedEvenSubgroup 3 1 ↦
    (∏ x : Fin 3, firstLevelSign (f x).1) = 1)
  have hpart := Finset.card_filter_add_card_filter_not (s := U)
    (p := fun f : Fin 3 → iteratedEvenSubgroup 3 1 ↦ ∃ x : Fin 3, FixesLeaf (f x).1)
  have hcompl : U.filter (fun f ↦ ¬ ∃ x : Fin 3, FixesLeaf (f x).1) =
      Finset.univ.filter (fun f ↦ ¬ ∃ x : Fin 3, FixesLeaf (f x).1) := by
    ext f
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hnot; push Not at hnot
    exact Finset.prod_eq_one fun x _ ↦ hder _ ((fixesLeaf_one_level_iff (f x).1).not.mp (hnot x))
  have hpart_univ := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 3 → iteratedEvenSubgroup 3 1)))
    (p := fun f : Fin 3 → iteratedEvenSubgroup 3 1 ↦ ∃ x : Fin 3, FixesLeaf (f x).1)
  have hcard_u : U.card = 108 := by
    have h := countEnId_three_two
    rwa [heq_id, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hcard_fix : (U.filter (fun f ↦ ∃ x : Fin 3, FixesLeaf (f x).1)).card = countEnFixId 3 2 := by
    rw [heq_fix, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext f; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  have hcard_w : (Finset.univ.filter (fun f : Fin 3 → iteratedEvenSubgroup 3 1 ↦
      ∃ x : Fin 3, FixesLeaf (f x).1)).card = 208 := by
    have h := countWnFixId_three_one
    rwa [countWnFixId, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hcard_all : (Finset.univ : Finset (Fin 3 → iteratedEvenSubgroup 3 1)).card = 216 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_fin,
      card_iteratedEvenSubgroup_three_one]
    decide
  rw [hcard_fix, hcompl, hcard_u] at hpart
  rw [hcard_w, hcard_all] at hpart_univ
  omega

/-- Machine-checked counterexample to the literal equality $2 A'_{3,2,\mathrm{id}} =
\mathrm{countWnFixId}(3, 1)$ at $d = 3, n = 1$ ($200 \neq 208$). -/
theorem two_mul_countEnFixId_three_two_ne_countWnFixId :
    2 * countEnFixId 3 2 ≠ countWnFixId 3 1 := by
  rw [countEnFixId_three_two, countWnFixId_three_one]; decide

/-- Unconditional Bonferroni upper bound on the identity fiber of $E_{d,n+1}$ for all $d \ge 2$
and $n \ge 1$:
$2 A'_{d,n+1,\mathrm{id}} + |E_{d,n,\mathrm{fix}}|^2 |E_{d,n}|^{d-2} \le
d |E_{d,n,\mathrm{fix}}| |E_{d,n}|^{d-1}$. -/
theorem two_mul_countEnFixId_succ_add_le {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    2 * countEnFixId d (n + 1) +
        countEnFix d n ^ 2 * Nat.card (iteratedEvenSubgroup d n) ^ (d - 2) ≤
      d * countEnFix d n * Nat.card (iteratedEvenSubgroup d n) ^ (d - 1) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : Fintype (iteratedEvenSubgroup d (m + 1)) := Fintype.ofFinite _
  let U : Finset (Fin d → iteratedEvenSubgroup d (m + 1)) :=
    Finset.univ.filter fun f ↦ (∏ x : Fin d, firstLevelSign (f x).1) = 1
  let F : Fin d → Finset (Fin d → iteratedEvenSubgroup d (m + 1)) :=
    fun i ↦ U.filter fun f ↦ FixesLeaf (f i).1
  have hcount_eq : countEnFixId d (m + 2) = (Finset.univ.biUnion F).card := by
    have h1 : countEnFixId d (m + 2) =
        Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
          (∃ x : Fin d, FixesLeaf (f x).1) ∧ (∏ x : Fin d, firstLevelSign (f x).1) = 1} := by
      change Nat.card {g : iteratedEvenSubgroup d (m + 2) //
        FixesLeaf g.1 ∧ g.1.firstLevelPerm = 1} = _
      rw [Nat.card_congr (enFixFiberEquiv d m 1)]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext f
    simp only [F, U, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨x, hx⟩, hu⟩ ↦ ⟨x, hu, hx⟩, fun ⟨x, hu, hx⟩ ↦ ⟨⟨x, hx⟩, hu⟩⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hbonf : (Finset.univ.biUnion F).card + (F i₀ ∩ F i₁).card ≤ ∑ i : Fin d, (F i).card := by
    let rest := (Finset.univ.erase i₀).erase i₁
    have hsplit : Finset.univ.biUnion F = (F i₀ ∪ F i₁) ∪ rest.biUnion F := by
      ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, rest,
        Finset.mem_erase]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h0 : i = i₀
        · exact Or.inl (Or.inl (h0 ▸ hi))
        · by_cases h1 : i = i₁
          · exact Or.inl (Or.inr (h1 ▸ hi))
          · exact Or.inr ⟨i, ⟨h1, h0, trivial⟩, hi⟩
      · rintro ((h | h) | ⟨i, _, hi⟩)
        · exact ⟨i₀, h⟩
        · exact ⟨i₁, h⟩
        · exact ⟨i, hi⟩
    have hsum : ∑ i : Fin d, (F i).card = (F i₀).card + (F i₁).card + ∑ i ∈ rest, (F i).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hi01, Finset.mem_univ i₁⟩),
        add_assoc]
    calc
      (Finset.univ.biUnion F).card + (F i₀ ∩ F i₁).card
          ≤ ((F i₀ ∪ F i₁).card + (rest.biUnion F).card) + (F i₀ ∩ F i₁).card := by
              rw [hsplit]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = ((F i₀ ∪ F i₁).card + (F i₀ ∩ F i₁).card) + (rest.biUnion F).card := by omega
      _ = (F i₀).card + (F i₁).card + (rest.biUnion F).card := by
            rw [Finset.card_union_add_card_inter]
      _ ≤ (F i₀).card + (F i₁).card + ∑ i ∈ rest, (F i).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
      _ = ∑ i : Fin d, (F i).card := hsum.symm
  have hFi : ∀ i : Fin d, 2 * (F i).card =
      countEnFix d (m + 1) * Nat.card (iteratedEvenSubgroup d (m + 1)) ^ (d - 1) := by
    intro i
    let j : Fin d := if i = i₀ then i₁ else i₀
    have hij : j ≠ i := by
      by_cases h : i = i₀
      · subst h; simp [j, Ne.symm hi01]
      · simp [j, h, Ne.symm h]
    have hcard_Fi : (F i).card = Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
        FixesLeaf (f i).1 ∧ (∏ x : Fin d, firstLevelSign (f x).1) = 1} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext f; simp only [F, U, Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
    rw [hcard_Fi, two_mul_card_sign_fiber hd 1 _ j (fun _ _ ↦ by simp [Ne.symm hij])]
    have heq_s : Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) // FixesLeaf (f i).1} =
        Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
          ∃ x ∈ ({i} : Finset (Fin d)), FixesLeaf (f x).1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    rw [heq_s, natCard_exists_mem_finset ({i} : Finset (Fin d))
        (fun h : iteratedEvenSubgroup d (m + 1) ↦ FixesLeaf h.1),
      Fintype.card_fin, Finset.card_singleton, pow_one, pow_one, ← countEnFix_def,
      Nat.sub_sub_self (countEnFix_le_card d (m + 1)), mul_comm]
  have hinter : countEnFix d (m + 1) ^ 2 * Nat.card (iteratedEvenSubgroup d (m + 1)) ^ (d - 2) ≤
      2 * (F i₀ ∩ F i₁).card := by
    by_cases hd3 : 3 ≤ d
    · let i₂ : Fin d := ⟨2, by omega⟩
      have h02 : i₀ ≠ i₂ := by simp [i₀, i₂]
      have h12 : i₁ ≠ i₂ := by simp [i₁, i₂]
      have hcard_inter : (F i₀ ∩ F i₁).card =
          Nat.card {f : Fin d → iteratedEvenSubgroup d (m + 1) //
            (FixesLeaf (f i₀).1 ∧ FixesLeaf (f i₁).1) ∧
              (∏ x : Fin d, firstLevelSign (f x).1) = 1} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        congr 1; ext f
        simp only [F, U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hcard_inter, two_mul_card_sign_fiber hd 1 _ i₂ (fun _ _ ↦ by simp [h02, h12])]
      let e : {f : Fin d → iteratedEvenSubgroup d (m + 1) //
            FixesLeaf (f i₀).1 ∧ FixesLeaf (f i₁).1} ≃
          {h : iteratedEvenSubgroup d (m + 1) // FixesLeaf h.1} ×
          {h : iteratedEvenSubgroup d (m + 1) // FixesLeaf h.1} ×
          ({x : Fin d // x ∉ ({i₀, i₁} : Finset (Fin d))} → iteratedEvenSubgroup d (m + 1)) :=
        { toFun := fun ⟨f, h0, h1⟩ ↦ (⟨f i₀, h0⟩, ⟨f i₁, h1⟩, fun x ↦ f x.1)
          invFun := fun ⟨a, b, r⟩ ↦
            ⟨fun x ↦ if hx0 : x = i₀ then a.1 else if hx1 : x = i₁ then b.1
                else r ⟨x, by simp [hx0, hx1]⟩,
              ⟨by simp only [↓reduceDIte]; exact a.2,
                by simp only [Ne.symm hi01, ↓reduceDIte]; exact b.2⟩⟩
          left_inv := fun ⟨_, _, _⟩ ↦ by
            apply Subtype.ext; funext x
            by_cases hx0 : x = i₀
            · subst hx0; simp
            · by_cases hx1 : x = i₁
              · subst hx1; simp [hx0]
              · simp [hx0, hx1]
          right_inv := fun ⟨_, _, _⟩ ↦ by
            refine Prod.ext (Subtype.ext (by simp))
              (Prod.ext (Subtype.ext (by simp [Ne.symm hi01])) (funext fun ⟨x, hx⟩ ↦ ?_))
            simp [show x ≠ i₀ from fun h ↦ hx (by simp [h]),
              show x ≠ i₁ from fun h ↦ hx (by simp [h])] }
      have hcard_rest : Nat.card {x : Fin d // x ∉ ({i₀, i₁} : Finset (Fin d))} = d - 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
          Finset.card_pair hi01, Fintype.card_fin]
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, hcard_rest,
        ← countEnFix_def, ← mul_assoc, sq]
    · have hd2 : d = 2 := by omega
      subst hd2
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      let Spos := Finset.univ.filter (fun h : iteratedEvenSubgroup 2 (m + 1) ↦
        FixesLeaf h.1 ∧ firstLevelSign h.1 = 1)
      let Sneg := Finset.univ.filter (fun h : iteratedEvenSubgroup 2 (m + 1) ↦
        FixesLeaf h.1 ∧ firstLevelSign h.1 = -1)
      have hsumB : Spos.card + Sneg.card = countEnFix 2 (m + 1) := by
        have hdisj : Disjoint Spos Sneg := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          have e1 := (Finset.mem_filter.mp h1).2.2; have e2 := (Finset.mem_filter.mp h2).2.2
          rw [e1] at e2; exact absurd e2 (by decide)
        rw [← Finset.card_union_of_disjoint hdisj, countEnFix_def, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
        congr 1; ext h
        simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Int.units_eq_one_or (firstLevelSign h.1) with hs | hs <;> simp [hs]
      have hcard_inter : (F i₀ ∩ F i₁).card = Spos.card ^ 2 + Sneg.card ^ 2 := by
        let e : ↥(F i₀ ∩ F i₁) ≃ (↥Spos × ↥Spos) ⊕ (↥Sneg × ↥Sneg) :=
          { toFun := fun ⟨f, hf⟩ ↦
              have hf' := Finset.mem_inter.mp hf
              have h0 : FixesLeaf (f 0).1 := (Finset.mem_filter.mp hf'.1).2
              have h1 : FixesLeaf (f 1).1 := (Finset.mem_filter.mp hf'.2).2
              have hs : firstLevelSign (f 0).1 * firstLevelSign (f 1).1 = 1 := by
                simpa [Fin.prod_univ_two] using
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hf'.1).1).2
              if hpos : firstLevelSign (f 0).1 = 1 then
                Sum.inl (⟨f 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hpos⟩⟩,
                  ⟨f 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by simpa [hpos] using hs⟩⟩)
              else
                have hneg : firstLevelSign (f 0).1 = -1 :=
                  (Int.units_eq_one_or _).resolve_left hpos
                Sum.inr (⟨f 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hneg⟩⟩,
                  ⟨f 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, by
                    rcases Int.units_eq_one_or (firstLevelSign (f 1).1) with h' | h'
                    · rw [hneg, h'] at hs; exact absurd hs (by decide)
                    · exact h'⟩⟩)
            invFun := fun s ↦ match s with
              | Sum.inl (a, b) =>
                ⟨fun i ↦ if i = 0 then a.1 else b.1, by
                  have ha := (Finset.mem_filter.mp a.2).2; have hb := (Finset.mem_filter.mp b.2).2
                  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simpa [i₀] using ha.1⟩,
                    Finset.mem_filter.mpr ⟨?_, by simpa [i₁] using hb.1⟩⟩ <;>
                  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [Fin.prod_univ_two, ↓reduceIte, h10, ha.2, hb.2, mul_one]⟩
              | Sum.inr (a, b) =>
                ⟨fun i ↦ if i = 0 then a.1 else b.1, by
                  have ha := (Finset.mem_filter.mp a.2).2; have hb := (Finset.mem_filter.mp b.2).2
                  refine Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simpa [i₀] using ha.1⟩,
                    Finset.mem_filter.mpr ⟨?_, by simpa [i₁] using hb.1⟩⟩ <;>
                  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    simp only [Fin.prod_univ_two, ↓reduceIte, h10, ha.2, hb.2]; decide⟩
            left_inv := fun ⟨f, _⟩ ↦ by
              apply Subtype.ext; funext i
              by_cases hpos : firstLevelSign (f 0).1 = 1 <;>
              · simp only [hpos, ↓reduceDIte]; fin_cases i <;> simp
            right_inv := fun s ↦ by
              rcases s with ⟨a, _⟩ | ⟨a, _⟩
              · have ha : firstLevelSign a.1.1 = 1 := (Finset.mem_filter.mp a.2).2.2
                simp only [↓reduceIte, ha, ↓reduceDIte, h10]
              · have hne : firstLevelSign a.1.1 ≠ 1 := by
                  rw [(Finset.mem_filter.mp a.2).2.2]; decide
                simp only [↓reduceIte, hne, ↓reduceDIte, h10] }
        have h := Fintype.card_congr e
        rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_coe, Fintype.card_coe, ← sq, ← sq] at h
        exact h
      rw [hcard_inter, Nat.sub_self, pow_zero, mul_one, ← hsumB]
      zify; nlinarith [sq_nonneg ((Spos.card : ℤ) - Sneg.card)]
  have hsum_F : 2 * ∑ i : Fin d, (F i).card =
      d * countEnFix d (m + 1) * Nat.card (iteratedEvenSubgroup d (m + 1)) ^ (d - 1) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hFi i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_assoc]
  rw [hcount_eq]; omega

end WreathFiberCounting

/-! ### 3. Polynomial Recurrence $\phi_d(x)$ and Convergence to Zero -/

section RecurrenceAndConvergence

/-- Polynomial recurrence $\phi_d(x) = \frac{1}{d!} \sum_{i=0}^d
|\{\tau \in S_d : |\mathrm{supp}(\tau)| = i\}| \cdot (1 - (1 - x)^{d - i})$. -/
noncomputable def leafFixRecurrencePoly (d : ℕ) (x : ℝ) : ℝ :=
  (1 / (d.factorial : ℝ)) *
    ∑ i ∈ Finset.range (d + 1),
      ((Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = i)).card : ℝ) *
        (1 - (1 - x) ^ (d - i))

/-- Definitional unfolding of `leafFixRecurrencePoly`. -/
theorem leafFixRecurrencePoly_def (d : ℕ) (x : ℝ) :
    leafFixRecurrencePoly d x =
      (1 / (d.factorial : ℝ)) *
        ∑ i ∈ Finset.range (d + 1),
          ((Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = i)).card : ℝ) *
            (1 - (1 - x) ^ (d - i)) := rfl

/-- Expression of `leafFixRecurrencePoly d x` as an average over all
$\tau \in \mathrm{Sym}(\mathrm{Fin}\,d)$. -/
theorem leafFixRecurrencePoly_eq_sum_perm (d : ℕ) (x : ℝ) :
    leafFixRecurrencePoly d x =
      (1 / (d.factorial : ℝ)) *
        ∑ τ : Equiv.Perm (Fin d), (1 - (1 - x) ^ (d - τ.support.card)) := by
  rw [leafFixRecurrencePoly_def]
  congr 1
  have hpart : (∑ τ : Equiv.Perm (Fin d), (1 - (1 - x) ^ (d - τ.support.card))) =
      ∑ i ∈ Finset.range (d + 1),
        ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = i),
          (1 - (1 - x) ^ (d - τ.support.card)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (d + 1))
      (g := fun τ : Equiv.Perm (Fin d) ↦ τ.support.card)]
    intro τ _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ τ.support))
  rw [hpart]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]), Finset.sum_const,
    nsmul_eq_mul]

private theorem real_pow_mul_one_sub_pow {a b d k : ℕ} (ha : 0 < a) (hba : b ≤ a) (hkd : k ≤ d) :
    ((a ^ k * (a ^ (d - k) - (a - b) ^ (d - k)) : ℕ) : ℝ) =
      (a : ℝ) ^ d * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - k)) := by
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hle_pow : (a - b) ^ (d - k) ≤ a ^ (d - k) := Nat.pow_le_pow_left (Nat.sub_le a b) _
  push_cast [hle_pow, hba]
  have hpow_split : (a : ℝ) ^ d = (a : ℝ) ^ k * (a : ℝ) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkd]
  have hdiv : (a : ℝ) ^ (d - k) * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - k)) =
      (a : ℝ) ^ (d - k) - ((a : ℝ) - (b : ℝ)) ^ (d - k) := by
    have h1 : 1 - (b : ℝ) / (a : ℝ) = ((a : ℝ) - (b : ℝ)) / (a : ℝ) := by
      rw [sub_div, div_self ha_ne]
    rw [h1, div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero _ ha_ne)]
  rw [hpow_split, mul_assoc ((a : ℝ) ^ k), hdiv]

private theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (1 - x) ^ k ≤ (k : ℝ) * x
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_le_mul hx0 hx1 k
    have hpow : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast
    nlinarith [pow_succ (1 - x) k]

private theorem one_sub_pow_le_mul_sub_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ {k : ℕ}, 2 ≤ k → 1 - (1 - x) ^ k ≤ (k : ℝ) * x - x ^ 2
  | 2, _ => by ring_nf; linarith
  | k + 3, _ => by
    have ih := one_sub_pow_le_mul_sub_sq hx0 hx1 (k := k + 2) (by omega)
    have hpow : (1 - x) ^ (k + 2) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : 1 - (1 - x) ^ (k + 3) = (1 - (1 - x) ^ (k + 2)) + x * (1 - x) ^ (k + 2) := by
      rw [pow_succ]; ring
    rw [hstep]
    push_cast at ih ⊢
    nlinarith

private theorem sum_fixed_eq_card_of_transitive {d : ℕ} (hd : 1 ≤ d)
    (Q : Subgroup (Equiv.Perm (Fin d))) [Fintype Q] [MulAction.IsPretransitive Q (Fin d)] :
    ∑ τ : Q, (d - τ.1.support.card) = Nat.card Q := by
  classical
  let x₀ : Fin d := ⟨0, by omega⟩
  have : Nonempty (Fin d) := ⟨x₀⟩
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Q (Fin d)
  have horb : Fintype.card (MulAction.orbitRel.Quotient Q (Fin d)) = 1 := by
    have : Unique (MulAction.orbitRel.Quotient Q (Fin d)) :=
      ⟨⟨Quotient.mk'' x₀⟩, fun q ↦ Quotient.inductionOn' q fun x ↦
        Quotient.sound' (MulAction.orbitRel_apply.mpr (MulAction.exists_smul_eq Q x₀ x))⟩
    exact Fintype.card_unique
  rw [horb, one_mul, ← Nat.card_eq_fintype_card] at hburn
  rw [← hburn]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have heq : Fintype.card (MulAction.fixedBy (Fin d) τ) = τ.1.supportᶜ.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    simp [MulAction.mem_fixedBy, Subgroup.smul_def, Equiv.Perm.smul_def, Equiv.Perm.mem_support]
  rw [heq, Finset.card_compl, Fintype.card_fin]

private theorem sum_fixed_perm_eq_factorial {d : ℕ} (hd : 1 ≤ d) :
    ∑ τ : Equiv.Perm (Fin d), (d - τ.support.card) = d.factorial := by
  have : Fintype (⊤ : Subgroup (Equiv.Perm (Fin d))) := Fintype.ofFinite _
  have : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin d))) (Fin d) :=
    ⟨fun x y ↦ ⟨⟨Equiv.swap x y, trivial⟩, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩⟩
  have h := sum_fixed_eq_card_of_transitive hd (⊤ : Subgroup (Equiv.Perm (Fin d)))
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin] at h
  rw [← h]
  exact (Fintype.sum_equiv (Subgroup.topEquiv.toEquiv) _ _ (fun _ ↦ rfl)).symm

private theorem sum_one_sub_pow_le_of_transitive {d : ℕ} (hd : 2 ≤ d)
    (Q : Subgroup (Equiv.Perm (Fin d))) [Fintype Q] [MulAction.IsPretransitive Q (Fin d)]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (∑ τ : Q, (1 - (1 - x) ^ (d - τ.1.support.card))) ≤ (Nat.card Q : ℝ) * x - x ^ 2 := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q))]
  have h1 : 1 - (1 - x) ^ (d - (1 : Q).1.support.card) ≤ (d : ℝ) * x - x ^ 2 := by
    simp only [Subgroup.coe_one, Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero]
    exact one_sub_pow_le_mul_sub_sq hx0 hx1 hd
  have hrest : ∑ τ ∈ Finset.univ.erase (1 : Q), (1 - (1 - x) ^ (d - τ.1.support.card)) ≤
      ∑ τ ∈ Finset.univ.erase (1 : Q), ((d - τ.1.support.card : ℕ) : ℝ) * x :=
    Finset.sum_le_sum fun _ _ ↦ one_sub_pow_le_mul hx0 hx1 _
  have hburn : ((d : ℝ) * x) +
      ∑ τ ∈ Finset.univ.erase (1 : Q), ((d - τ.1.support.card : ℕ) : ℝ) * x =
      (Nat.card Q : ℝ) * x := by
    have hcast : (∑ τ : Q, ((d - τ.1.support.card : ℕ) : ℝ)) = (Nat.card Q : ℝ) := by
      exact_mod_cast sum_fixed_eq_card_of_transitive (by omega : 1 ≤ d) Q
    rw [← Finset.sum_mul, ← hcast, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Q))]
    simp only [Subgroup.coe_one, Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero]; ring
  linarith

/-- `leafFixRecurrencePoly d` is monotone on $[0, 1]$. -/
theorem leafFixRecurrencePoly_monotoneOn (d : ℕ) :
    MonotoneOn (leafFixRecurrencePoly d) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [leafFixRecurrencePoly_eq_sum_perm, leafFixRecurrencePoly_eq_sum_perm]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ _ ↦ ?_) (by positivity)
  have hpow : (1 - y) ^ (d - τ.support.card) ≤ (1 - x) ^ (d - τ.support.card) :=
    pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) _
  linarith

/-- `leafFixRecurrencePoly d` maps $[0, 1]$ into $[0, 1]$. -/
theorem leafFixRecurrencePoly_mem_Icc (d : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    leafFixRecurrencePoly d x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [leafFixRecurrencePoly_eq_sum_perm]
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  constructor
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun τ _ ↦ ?_)
    have hle : (1 - x) ^ (d - τ.support.card) ≤ 1 :=
      pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
    linarith
  · rw [one_div, inv_mul_le_iff₀ hfac_pos, mul_one]
    calc
      ∑ τ : Equiv.Perm (Fin d), (1 - (1 - x) ^ (d - τ.support.card))
          ≤ ∑ _τ : Equiv.Perm (Fin d), (1 : ℝ) := Finset.sum_le_sum fun τ _ ↦ by
              have hnn : 0 ≤ (1 - x) ^ (d - τ.support.card) := pow_nonneg (by linarith [hx.2]) _
              linarith
      _ = (d.factorial : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_one]

/-- Quadratic contraction bound for $\phi_d$: for $d \ge 2$ and $x \in [0, 1]$,
$\phi_d(x) \le x - x^2 / d!$. -/
theorem leafFixRecurrencePoly_le_sub_sq {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    leafFixRecurrencePoly d x ≤ x - x ^ 2 / (d.factorial : ℝ) := by
  rw [leafFixRecurrencePoly_eq_sum_perm]
  have : Fintype (⊤ : Subgroup (Equiv.Perm (Fin d))) := Fintype.ofFinite _
  have : MulAction.IsPretransitive (⊤ : Subgroup (Equiv.Perm (Fin d))) (Fin d) :=
    ⟨fun a b ↦ ⟨⟨Equiv.swap a b, trivial⟩, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩⟩
  have hsum_top := sum_one_sub_pow_le_of_transitive hd (⊤ : Subgroup (Equiv.Perm (Fin d))) hx0 hx1
  rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin] at hsum_top
  rw [(Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ (fun _ ↦ rfl)).symm]
  have hne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  calc
    (1 / (d.factorial : ℝ)) *
        ∑ τ : (⊤ : Subgroup (Equiv.Perm (Fin d))), (1 - (1 - x) ^ (d - τ.1.support.card))
        ≤ (1 / (d.factorial : ℝ)) * ((d.factorial : ℝ) * x - x ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_top (by positivity)
    _ = x - x ^ 2 / (d.factorial : ℝ) := by field_simp

private theorem tendsto_zero_of_succ_le_sub_mul_sq {x : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : ∀ n, 0 ≤ x n) (hstep : ∀ n, x (n + 1) ≤ x n - c * (x n) ^ 2) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  have hanti : Antitone x := antitone_nat_of_succ_le fun n ↦ by
    have hsq : 0 ≤ c * (x n) ^ 2 := by positivity
    linarith [hstep n]
  have htend := tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  let L := ⨅ n, x n
  have hle : L ≤ L - c * L ^ 2 := le_of_tendsto_of_tendsto
    ((Filter.tendsto_add_atTop_iff_nat 1).mpr htend) (htend.sub ((htend.pow 2).const_mul c))
    (Filter.Eventually.of_forall hstep)
  have hL : L = 0 := sq_eq_zero_iff.mp
    ((mul_eq_zero.mp (le_antisymm (by linarith) (by positivity))).resolve_left (ne_of_gt hc))
  rwa [← hL]

/-- For $d \ge 2$ and every $x \in [0, 1]$, the iterates $\phi_d^{[n]}(x)$ converge to $0$. -/
theorem tendsto_iterate_leafFixRecurrencePoly_atTop {d : ℕ} (hd : 2 ≤ d)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n ↦ (leafFixRecurrencePoly d)^[n] x) Filter.atTop (nhds 0) := by
  have hmem : ∀ n, (leafFixRecurrencePoly d)^[n] x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact leafFixRecurrencePoly_mem_Icc d ih
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  refine tendsto_zero_of_succ_le_sub_mul_sq (c := 1 / (d.factorial : ℝ)) (by positivity)
    (fun n ↦ (hmem n).1) (fun n ↦ ?_)
  rw [Function.iterate_succ_apply', one_div_mul_eq_div]
  exact leafFixRecurrencePoly_le_sub_sq hd (hmem n).1 (hmem n).2

/-- In particular, $\phi_d^{[n]}(1) \to 0$ as $n \to \infty$ for every $d \ge 2$. -/
theorem tendsto_iterate_leafFixRecurrencePoly_one_atTop {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun n ↦ (leafFixRecurrencePoly d)^[n] 1) Filter.atTop (nhds 0) :=
  tendsto_iterate_leafFixRecurrencePoly_atTop hd ⟨zero_le_one, le_rfl⟩

/-- Whenever $2 A'_{d,n+1,\mathrm{id}} \le \mathrm{countWnFixId}(d, n)$, the leaf-fixing ratio
of $E_{d,n+1}$ is bounded above by $\phi_d(\mathrm{leafFixingRatio}(E_{d,n}))$. -/
theorem leafFixingRatio_iteratedEvenSubgroup_succ_le_leafFixRecurrencePoly_of_le
    {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hid : 2 * countEnFixId d (n + 1) ≤ countWnFixId d n) :
    leafFixingRatio (iteratedEvenSubgroup d (n + 1)) ≤
      leafFixRecurrencePoly d (leafFixingRatio (iteratedEvenSubgroup d n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let a := Nat.card (iteratedEvenSubgroup d (m + 1))
  let b := countEnFix d (m + 1)
  let c (k : ℕ) := (Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k)).card
  have hsum_nat : 2 * countEnFix d (m + 2) ≤
      ∑ k ∈ Finset.range (d + 1), c k * (a ^ k * (a ^ (d - k) - (a - b) ^ (d - k))) := by
    rw [countEnFix_eq_sum_countEnFixSupport d (m + 1), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · have hc0 : c 0 = 1 := by
        have hfilt :
            Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = 0) = {1} := by
          ext τ; simp [Finset.card_eq_zero, Equiv.Perm.support_eq_empty_iff]
        change (Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = 0)).card = 1
        rw [hfilt, Finset.card_singleton]
      rw [countEnFixSupport_zero, hc0, one_mul, pow_zero, one_mul, Nat.sub_zero]
      simpa [countWnFixId_eq, a, b] using hid
    · exact le_of_eq (two_mul_countEnFixSupport_succ_eq hd (Nat.succ_pos m) (by omega))
  let S : ℝ := ∑ k ∈ Finset.range (d + 1), (c k : ℝ) * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - k))
  have hsum_real : 2 * (countEnFix d (m + 2) : ℝ) ≤ (a : ℝ) ^ d * S := by
    have hcast : ((2 * countEnFix d (m + 2) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range (d + 1),
          (c k : ℝ) * ((a : ℝ) ^ d * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - k))) := by
      refine le_trans (Nat.cast_le.mpr hsum_nat) ?_
      rw [Nat.cast_sum]
      refine le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Nat.cast_mul, real_pow_mul_one_sub_pow Nat.card_pos (countEnFix_le_card d (m + 1))
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    rw [show (a : ℝ) ^ d * S = _ from Finset.mul_sum _ _ _]
    rw [Finset.sum_congr rfl (fun _ _ ↦ mul_left_comm _ _ _)]
    simpa [Nat.cast_mul] using hcast
  have hcard_succ : 2 * (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ) =
      (a : ℝ) ^ d * (d.factorial : ℝ) := by
    exact_mod_cast two_mul_card_iteratedEvenSubgroup_succ_succ hd m
  have hne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [leafFixingRatio_def, leafFixingRatio_def, leafFixRecurrencePoly_def,
    div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  change (countEnFix d (m + 2) : ℝ) ≤
    (1 / (d.factorial : ℝ) * S) * (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)
  have hmul2 : 2 * ((1 / (d.factorial : ℝ) * S) *
      (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)) = (a : ℝ) ^ d * S := by
    calc
      _ = (1 / (d.factorial : ℝ) * S) * (2 * (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)) := by
            ring
      _ = (1 / (d.factorial : ℝ) * S) * ((a : ℝ) ^ d * (d.factorial : ℝ)) := by rw [hcard_succ]
      _ = _ := by field_simp
  linarith

/-- Unconditional quadratic contraction bound for $E_{d,n}$ ($d \ge 2, n \ge 1$):
$x_{n+1} \le x_n - x_n^2 / d!$. -/
theorem leafFixingRatio_iteratedEvenSubgroup_succ_le_sub_sq {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    leafFixingRatio (iteratedEvenSubgroup d (n + 1)) ≤
      leafFixingRatio (iteratedEvenSubgroup d n) -
        (leafFixingRatio (iteratedEvenSubgroup d n)) ^ 2 / (d.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let a := Nat.card (iteratedEvenSubgroup d (m + 1))
  let b := countEnFix d (m + 1)
  let x := (b : ℝ) / (a : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr Nat.card_pos)]
    exact_mod_cast countEnFix_le_card d (m + 1)
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have hne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have hid_real : 2 * (countEnFixId d (m + 2) : ℝ) ≤ (a : ℝ) ^ d * ((d : ℝ) * x - x ^ 2) := by
    have hbonf : ((2 * countEnFixId d (m + 2) + b ^ 2 * a ^ (d - 2) : ℕ) : ℝ) ≤
        ((d * b * a ^ (d - 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (two_mul_countEnFixId_succ_add_le hd (Nat.succ_pos m))
    push_cast at hbonf
    have hpow1 : (a : ℝ) ^ d * x = (b : ℝ) * (a : ℝ) ^ (d - 1) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1, pow_succ]
      simp only [x]; field_simp
    have hpow2 : (a : ℝ) ^ d * x ^ 2 = (b : ℝ) ^ 2 * (a : ℝ) ^ (d - 2) := by
      have hd2 : d = (d - 2) + 2 := by omega
      conv_lhs => rw [hd2, pow_add]
      simp only [x]; field_simp
    nlinarith
  have hsum_real : 2 * (countEnFix d (m + 2) : ℝ) ≤
      (a : ℝ) ^ d * ((d.factorial : ℝ) * x - x ^ 2) := by
    have hsplit : 2 * (countEnFix d (m + 2) : ℝ) =
        2 * (countEnFixId d (m + 2) : ℝ) +
        ∑ k ∈ (Finset.range (d + 1)).erase 0, 2 * (countEnFixSupport d (m + 2) k : ℝ) := by
      have hnat : 2 * countEnFix d (m + 2) =
          2 * countEnFixId d (m + 2) +
          ∑ k ∈ (Finset.range (d + 1)).erase 0, 2 * countEnFixSupport d (m + 2) k := by
        rw [countEnFix_eq_sum_countEnFixSupport, Finset.mul_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d)),
          countEnFixSupport_zero]
      exact_mod_cast hnat
    have hrest : ∑ k ∈ (Finset.range (d + 1)).erase 0, 2 * (countEnFixSupport d (m + 2) k : ℝ) ≤
        (a : ℝ) ^ d * ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
          ((d - τ.support.card : ℕ) : ℝ) * x := by
      have hterm : ∀ k ∈ (Finset.range (d + 1)).erase 0,
          2 * (countEnFixSupport d (m + 2) k : ℝ) ≤
          ((Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k)).card : ℝ) *
            ((a : ℝ) ^ d * (((d - k : ℕ) : ℝ) * x)) := by
        intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkd : k ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
        have hcast : ((2 * countEnFixSupport d (m + 2) k : ℕ) : ℝ) = _ :=
          congrArg (Nat.cast (R := ℝ))
            (two_mul_countEnFixSupport_succ_eq hd (Nat.succ_pos m) (by omega : 1 ≤ k))
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        rw [hcast, Nat.cast_mul,
          real_pow_mul_one_sub_pow Nat.card_pos (countEnFix_le_card d (m + 1)) hkd]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (one_sub_pow_le_mul hx0 hx1 (d - k)) (by positivity)) (by positivity)
      calc
        ∑ k ∈ (Finset.range (d + 1)).erase 0, 2 * (countEnFixSupport d (m + 2) k : ℝ)
            ≤ ∑ k ∈ (Finset.range (d + 1)).erase 0,
                ((Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k)).card : ℝ) *
                  ((a : ℝ) ^ d * (((d - k : ℕ) : ℝ) * x)) := Finset.sum_le_sum hterm
        _ = (a : ℝ) ^ d * ∑ k ∈ (Finset.range (d + 1)).erase 0,
              ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin d) ↦ τ.support.card = k),
                ((d - τ.support.card : ℕ) : ℝ) * x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun _ _ ↦ ?_
              rw [Finset.sum_congr rfl (fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2]),
                Finset.sum_const, nsmul_eq_mul]; ring
        _ = (a : ℝ) ^ d * ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
              ((d - τ.support.card : ℕ) : ℝ) * x := by
              congr 1
              rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.range (d + 1)).erase 0)
                (g := fun τ : Equiv.Perm (Fin d) ↦ τ.support.card)]
              · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
                ext τ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
                exact ⟨fun h ↦ ⟨⟨fun h1 ↦ hk0 (by
                  rw [h1, Equiv.Perm.support_one, Finset.card_empty] at h; exact h.symm),
                  trivial⟩, h⟩, fun h ↦ h.2⟩
              · intro τ hτ
                exact Finset.mem_erase.mpr ⟨fun h0 ↦ (Finset.mem_erase.mp hτ).1
                  (Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)),
                  Finset.mem_range.mpr
                    (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ τ.support))⟩
    have hburn : ((d : ℝ) * x) +
        ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)), ((d - τ.support.card : ℕ) : ℝ) * x =
        (d.factorial : ℝ) * x := by
      have hcast : (∑ τ : Equiv.Perm (Fin d), ((d - τ.support.card : ℕ) : ℝ)) =
          (d.factorial : ℝ) := by
        exact_mod_cast sum_fixed_perm_eq_factorial (by omega : 1 ≤ d)
      rw [← Finset.sum_mul, ← hcast,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin d)))]
      simp only [Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero]; ring
    calc
      2 * (countEnFix d (m + 2) : ℝ)
          ≤ (a : ℝ) ^ d * ((d : ℝ) * x - x ^ 2) +
              (a : ℝ) ^ d * ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
                ((d - τ.support.card : ℕ) : ℝ) * x := by linarith
      _ = (a : ℝ) ^ d * (((d : ℝ) * x +
            ∑ τ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
              ((d - τ.support.card : ℕ) : ℝ) * x) - x ^ 2) := by ring
      _ = (a : ℝ) ^ d * ((d.factorial : ℝ) * x - x ^ 2) := by rw [hburn]
  have hcard_succ : 2 * (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ) =
      (a : ℝ) ^ d * (d.factorial : ℝ) := by
    exact_mod_cast two_mul_card_iteratedEvenSubgroup_succ_succ hd m
  rw [leafFixingRatio_def, leafFixingRatio_def, div_le_iff₀ (Nat.cast_pos.mpr Nat.card_pos)]
  change (countEnFix d (m + 2) : ℝ) ≤ (x - x ^ 2 / (d.factorial : ℝ)) *
    (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)
  have hmul2 : 2 * ((x - x ^ 2 / (d.factorial : ℝ)) *
      (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)) =
      (a : ℝ) ^ d * ((d.factorial : ℝ) * x - x ^ 2) := by
    calc
      _ = (x - x ^ 2 / (d.factorial : ℝ)) *
            (2 * (Nat.card (iteratedEvenSubgroup d (m + 2)) : ℝ)) := by ring
      _ = (x - x ^ 2 / (d.factorial : ℝ)) * ((a : ℝ) ^ d * (d.factorial : ℝ)) := by rw [hcard_succ]
      _ = (a : ℝ) ^ d * ((d.factorial : ℝ) * x - x ^ 2) := by field_simp
  linarith

/-- Unconditional convergence of leaf-fixing proportions for $E_{d,n}$: for every $d \ge 2$,
$\lim_{n \to \infty} |E_{d,n,\mathrm{fix}}| / |E_{d,n}| = 0$. -/
theorem tendsto_leafFixingRatio_iteratedEvenSubgroup_atTop {d : ℕ} (hd : 2 ≤ d) :
    Filter.Tendsto (fun n ↦ leafFixingRatio (iteratedEvenSubgroup d n)) Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  refine tendsto_zero_of_succ_le_sub_mul_sq (c := 1 / (d.factorial : ℝ)) (by positivity)
    (fun _ ↦ leafFixingRatio_nonneg _) (fun n ↦ ?_)
  rw [one_div_mul_eq_div]
  exact leafFixingRatio_iteratedEvenSubgroup_succ_le_sub_sq hd (Nat.succ_pos n)

/-- Exact leaf-fixing ratio recurrence for the iterated alternating subgroup $[A_d]^n$:
$x_{n+1} = \frac{1}{|A_d|} \sum_{\tau \in A_d} (1 - (1 - x_n)^{d - |\mathrm{supp}(\tau)|})$. -/
theorem leafFixingRatio_iteratedAltSubgroup_succ_eq (d n : ℕ) :
    leafFixingRatio (iteratedAltSubgroup d (n + 1)) =
      (1 / (Nat.card (alternatingGroup (Fin d)) : ℝ)) *
        ∑ τ : alternatingGroup (Fin d),
          (1 - (1 - leafFixingRatio (iteratedAltSubgroup d n)) ^ (d - τ.1.support.card)) := by
  let a := Nat.card (iteratedAltSubgroup d n)
  let b := Nat.card {g : iteratedAltSubgroup d n // FixesLeaf g.1}
  have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have hfib_nat : Nat.card {g : iteratedAltSubgroup d (n + 1) // FixesLeaf g.1} =
      ∑ τ : alternatingGroup (Fin d),
        a ^ τ.1.support.card * (a ^ (d - τ.1.support.card) - (a - b) ^ (d - τ.1.support.card)) := by
    rw [natCard_eq_sum_fibers (f := fun g : {g : iteratedAltSubgroup d (n + 1) // FixesLeaf g.1} ↦
      (⟨g.1.1.firstLevelPerm, (mem_iteratedAltSubgroup_succ_iff.mp g.1.2).1⟩ :
        alternatingGroup (Fin d)))]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    let e : {g : {g : iteratedAltSubgroup d (n + 1) // FixesLeaf g.1} //
        (⟨g.1.1.firstLevelPerm, (mem_iteratedAltSubgroup_succ_iff.mp g.1.2).1⟩ :
          alternatingGroup (Fin d)) = τ} ≃
        {f : Fin d → iteratedAltSubgroup d n // ∃ x ∈ τ.1.supportᶜ, FixesLeaf (f x).1} :=
      { toFun := fun ⟨⟨g, hfix⟩, hτ⟩ ↦
          ⟨fun x ↦ ⟨g.1.restrictLetter x, (mem_iteratedAltSubgroup_succ_iff.mp g.2).2 x⟩, by
            obtain ⟨x, hx, hfx⟩ := (fixesLeaf_succ_iff g.1).mp hfix
            have hperm : g.1.firstLevelPerm = τ.1 := congrArg Subtype.val hτ
            rw [hperm] at hx
            exact ⟨x, Finset.mem_compl.mpr (by simp [Equiv.Perm.mem_support, hx]), hfx⟩⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨⟨⟨wreathMk τ.1 (fun x ↦ (f x).1),
            mem_iteratedAltSubgroup_succ_iff.mpr ⟨by simp [τ.2], fun x ↦ by simp [(f x).2]⟩⟩, by
            rw [fixesLeaf_succ_iff]
            obtain ⟨x, hx, hfx⟩ := hf
            have hτx : τ.1 x = x := by
              simpa [Equiv.Perm.mem_support] using Finset.mem_compl.mp hx
            exact ⟨x, by rw [firstLevelPerm_wreathMk]; exact hτx,
              by rw [restrictLetter_wreathMk]; exact hfx⟩⟩, by apply Subtype.ext; simp⟩
        left_inv := fun ⟨⟨g, _⟩, hτ⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          dsimp only
          have hperm : g.1.firstLevelPerm = τ.1 := congrArg Subtype.val hτ
          rw [← hperm]; exact wreathMk_firstLevelPerm_restrictLetter g.1
        right_inv := fun ⟨_, _⟩ ↦ by apply Subtype.ext; funext _; apply Subtype.ext; simp }
    rw [Nat.card_congr e,
      natCard_exists_mem_finset τ.1.supportᶜ (fun h : iteratedAltSubgroup d n ↦ FixesLeaf h.1)]
    have hcompl : τ.1.supportᶜ.card = d - τ.1.support.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hsub : Fintype.card (Fin d) - τ.1.supportᶜ.card = τ.1.support.card := by
      rw [Fintype.card_fin, hcompl]
      exact Nat.sub_sub_self (by simpa using Finset.card_le_univ τ.1.support)
    rw [hsub, hcompl]
  rw [leafFixingRatio_def, leafFixingRatio_def, hfib_nat, card_iteratedAltSubgroup_succ,
    Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  have hterm : ∀ τ ∈ (Finset.univ : Finset (alternatingGroup (Fin d))),
      ((a ^ τ.1.support.card *
          (a ^ (d - τ.1.support.card) - (a - b) ^ (d - τ.1.support.card)) : ℕ) : ℝ) =
      (a : ℝ) ^ d * (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - τ.1.support.card)) := fun τ _ ↦
    real_pow_mul_one_sub_pow Nat.card_pos (Finite.card_subtype_le _)
      (by simpa using Finset.card_le_univ τ.1.support)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have ha_pow_ne : (a : ℝ) ^ d ≠ 0 := pow_ne_zero d ha_ne
  change ((a : ℝ) ^ d * ∑ τ : alternatingGroup (Fin d),
      (1 - (1 - (b : ℝ) / (a : ℝ)) ^ (d - τ.1.support.card))) /
      ((a : ℝ) ^ d * (Nat.card (alternatingGroup (Fin d)) : ℝ)) = _
  rw [mul_div_mul_left _ _ ha_pow_ne, one_div_mul_eq_div]

/-- Quadratic contraction bound for $[A_d]^n$ ($d \ge 3$):
$x_{n+1} \le x_n - x_n^2 / |A_d|$. -/
theorem leafFixingRatio_iteratedAltSubgroup_succ_le_sub_sq {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    leafFixingRatio (iteratedAltSubgroup d (n + 1)) ≤
      leafFixingRatio (iteratedAltSubgroup d n) -
        (leafFixingRatio (iteratedAltSubgroup d n)) ^ 2 /
          (Nat.card (alternatingGroup (Fin d)) : ℝ) := by
  have : MulAction.IsPretransitive (alternatingGroup (Fin d)) (Fin d) := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · exact ⟨1, by simp [hxy]⟩
    · have hlt : ({x, y} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
        rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hzx : z ≠ x := fun h ↦ hz (by simp [h])
      have hzy : z ≠ y := fun h ↦ hz (by simp [h])
      refine ⟨⟨Equiv.swap y z * Equiv.swap x z, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
        ⟨y, z, Ne.symm hzy, rfl⟩ ⟨x, z, Ne.symm hzx, rfl⟩⟩, ?_⟩
      change (Equiv.swap y z * Equiv.swap x z) x = y
      simp [Equiv.Perm.mul_apply]
  rw [leafFixingRatio_iteratedAltSubgroup_succ_eq]
  let x := leafFixingRatio (iteratedAltSubgroup d n)
  have hx := leafFixingRatio_mem_Icc (iteratedAltSubgroup d n)
  have hAne : (Nat.card (alternatingGroup (Fin d)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have hsum := sum_one_sub_pow_le_of_transitive (by omega : 2 ≤ d) (alternatingGroup (Fin d))
    hx.1 hx.2
  calc
    (1 / (Nat.card (alternatingGroup (Fin d)) : ℝ)) *
        ∑ τ : alternatingGroup (Fin d), (1 - (1 - x) ^ (d - τ.1.support.card))
        ≤ (1 / (Nat.card (alternatingGroup (Fin d)) : ℝ)) *
            ((Nat.card (alternatingGroup (Fin d)) : ℝ) * x - x ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = x - x ^ 2 / (Nat.card (alternatingGroup (Fin d)) : ℝ) := by field_simp

/-- Unconditional convergence of leaf-fixing proportions for $[A_d]^n$: for every $d \ge 3$,
$\lim_{n \to \infty} |[A_d]^n_{\mathrm{fix}}| / |[A_d]^n| = 0$. -/
theorem tendsto_leafFixingRatio_iteratedAltSubgroup_atTop {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (fun n ↦ leafFixingRatio (iteratedAltSubgroup d n)) Filter.atTop (nhds 0) := by
  have hA_pos : (0 : ℝ) < Nat.card (alternatingGroup (Fin d)) := Nat.cast_pos.mpr Nat.card_pos
  refine tendsto_zero_of_succ_le_sub_mul_sq
    (c := 1 / (Nat.card (alternatingGroup (Fin d)) : ℝ)) (by positivity)
    (fun _ ↦ leafFixingRatio_nonneg _) (fun n ↦ ?_)
  rw [one_div_mul_eq_div]
  exact leafFixingRatio_iteratedAltSubgroup_succ_le_sub_sq hd n

/-- Sharpness witness for $d \ge 3$ in `tendsto_leafFixingRatio_iteratedAltSubgroup_atTop`:
at $d = 2$, $A_2 = \{1\}$, so $[A_2]^n = \{1\}$ has leaf-fixing ratio $1$ for every $n$. -/
theorem leafFixingRatio_iteratedAltSubgroup_two (n : ℕ) :
    leafFixingRatio (iteratedAltSubgroup 2 n) = 1 := by
  have htriv : ∀ m : ℕ, ∀ g ∈ iteratedAltSubgroup 2 m, g = 1 := fun m ↦ by
    induction m with
    | zero => intro g _; exact Subsingleton.elim g 1
    | succ m ih =>
      intro g hg
      rw [mem_iteratedAltSubgroup_succ_iff] at hg
      have : ∀ σ : Equiv.Perm (Fin 2), Equiv.Perm.sign σ = 1 → σ = 1 := by decide
      have h1 : g.firstLevelPerm = 1 := this _ (Equiv.Perm.mem_alternatingGroup.mp hg.1)
      exact ext_succ (by simp [h1]) (fun x ↦ by simp [ih _ (hg.2 x)])
  have : Unique (iteratedAltSubgroup 2 n) := ⟨⟨1⟩, fun g ↦ Subtype.ext (htriv n g.1 g.2)⟩
  have : Unique {g : iteratedAltSubgroup 2 n // FixesLeaf g.1} :=
    ⟨⟨⟨1, Subgroup.one_mem _⟩, fixesLeaf_one⟩, fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  rw [leafFixingRatio_def, Nat.card_unique, Nat.card_unique]
  norm_num

end RecurrenceAndConvergence

end TruncatedTreeAut
