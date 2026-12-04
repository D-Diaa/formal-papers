module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Brauer Virtual Character Decompositions and Virtual Automorphic Ratios

This module formalizes finite-group Frobenius character induction, Brauer virtual solvable
character decompositions, and virtual automorphic $L$-function ratios following R. Brauer
(*Ann. of Math.* (2) **48** (1947), 502–514), M. Harris, N. Shepherd-Barron, and R. Taylor
(*Ann. of Math.* (2) **171** (2010), 779–813, Corollary 3.4), and T. Barnet-Lamb, T. Gee,
D. Geraghty, and R. Taylor (*Ann. of Math.* (2) **179** (2014), 501–609, Theorem A and
Theorem 4.5.1).

## Main declarations

* `IsClassFunc`, `restrictFunc`, `induceSum`, `induceChar`: class functions, subgroup
  restriction, and Frobenius character induction normalized via `ℂˣ`.
* `charSum`, `charPairing`, `charPairing_induceChar`, `IsLinearChar`: Hermitian character
  inner product, exact Frobenius reciprocity, and linear character orthogonality.
* `BrauerExpansion`, `brauerCharSum`, `brauer_index_sum_eq_one`, `brauer_twist_classFunc`,
  `brauer_frob_trace_decomp`, `exists_neg_coeff_of_proper_brauer`: virtual character expansions,
  identity index relation, twist projection, Frobenius trace identity, and mandatory negative
  coefficients across proper subgroups.
* `virtualUnitProd`, `virtualLRatio`, `CompletedFactor`, `virtualCompleted_functional_eq`,
  `virtualUnitProd_laurent_factor`, `brauer_hecke_pole_order`: unit-group virtual $L$-ratios,
  functional equation inheritance, and local pole/zero order linearity.
* `symmThreeBrauer`, `cyclicTwoBrauer`, `symmThree_proper_nat_obstruction`,
  `meromorphic_ratio_simple_pole`, `symmThree_reciprocity_needs_classFunc`: concrete ground
  realizations on `Equiv.Perm (Fin 3)` and `Equiv.Perm (Fin 2)` and sharpness theorems.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.BrauerVirtualSum

section ClassFunctionsAndReciprocity

/-- Conjugation-invariant complex-valued function on a group `G`. -/
def IsClassFunc {G : Type*} [Group G] (φ : G → ℂ) : Prop :=
  ∀ x g : G, φ (x * g * x⁻¹) = φ g

/-- Every constant complex-valued function on `G` is a class function. -/
@[scoped simp]
theorem isClassFunc_const {G : Type*} [Group G] (c : ℂ) :
    IsClassFunc (fun _ : G ↦ c) := fun _ _ ↦ rfl

/-- Scalar multiple of a class function is a class function. -/
theorem IsClassFunc.smul {G : Type*} [Group G] (c : ℂ) {φ : G → ℂ}
    (hφ : IsClassFunc φ) : IsClassFunc (fun g ↦ c * φ g) := by
  intro x g
  dsimp only
  rw [hφ x g]

/-- Finite sum of class functions is a class function. -/
theorem IsClassFunc.finset_sum {G : Type*} [Group G] {ι : Type*} (s : Finset ι)
    {f : ι → G → ℂ} (hf : ∀ i ∈ s, IsClassFunc (f i)) :
    IsClassFunc (fun g ↦ ∑ i ∈ s, f i g) := by
  intro x g
  dsimp only
  exact Finset.sum_congr rfl (fun i hi ↦ hf i hi x g)

/-- Restriction of a complex-valued function on `G` to a subgroup `H`. -/
def restrictFunc {G : Type*} [Group G] (H : Subgroup G) (φ : G → ℂ) : H → ℂ :=
  fun h ↦ φ h.1

/-- Pointwise evaluation of `restrictFunc`. -/
@[scoped simp]
theorem restrictFunc_apply {G : Type*} [Group G] (H : Subgroup G) (φ : G → ℂ) (h : H) :
    restrictFunc H φ h = φ h.1 := rfl

/-- Restricting a class function on `G` to any subgroup `H` yields a class function on `H`. -/
theorem isClassFunc_restrictFunc {G : Type*} [Group G] (H : Subgroup G) {φ : G → ℂ}
    (hφ : IsClassFunc φ) : IsClassFunc (restrictFunc H φ) := fun x g ↦ hφ x.1 g.1

/-- Unscaled Frobenius conjugation sum over `G` extending `ψ : H → ℂ` by zero outside `H`. -/
noncomputable def induceSum {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) : ℂ := by
  classical
  exact ∑ x : G, if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0

/-- Explicit finite-sum formula for `induceSum` under any `DecidablePred (· ∈ H)` instance. -/
theorem induceSum_eq_sum {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (ψ : H → ℂ) (g : G) :
    induceSum H ψ g = ∑ x : G, if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0 := by
  unfold induceSum
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : x * g * x⁻¹ ∈ H
  · simp [hx]
  · simp [hx]

/-- Normalized Frobenius induced class function `Ind_H^G ψ`, dividing by `Nat.card H` in `ℂˣ`. -/
noncomputable def induceChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) : ℂ :=
  (((Units.mk0 (Nat.card H : ℂ)
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos))) ^ (-1 : ℤ) : ℂˣ) : ℂ) *
    induceSum H ψ g

/-- Clearing the subgroup-order denominator in `induceChar` via `Nat.card H`. -/
theorem natCard_mul_induceChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) (g : G) :
    (Nat.card H : ℂ) * induceChar H ψ g = induceSum H ψ g := by
  unfold induceChar
  rw [← mul_assoc, zpow_neg_one]
  have hne : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  rw [show (Nat.card H : ℂ) * ((Units.mk0 (Nat.card H : ℂ) hne)⁻¹ : ℂˣ) = 1 from
    Units.mul_inv (Units.mk0 (Nat.card H : ℂ) hne), one_mul]

/-- Unscaled Frobenius induction produces a conjugation-invariant class function on `G`. -/
theorem isClassFunc_induceSum {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) : IsClassFunc (induceSum H ψ) := by
  classical
  intro y g
  rw [induceSum_eq_sum, induceSum_eq_sum]
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ ?_
  intro x
  have hconj : x * (y * g * y⁻¹) * x⁻¹ = (x * y) * g * (x * y)⁻¹ := by group
  change
    (if hx : x * (y * g * y⁻¹) * x⁻¹ ∈ H then ψ ⟨x * (y * g * y⁻¹) * x⁻¹, hx⟩ else 0) =
      if hx : (x * y) * g * (x * y)⁻¹ ∈ H then ψ ⟨(x * y) * g * (x * y)⁻¹, hx⟩ else 0
  rw [hconj]

/-- Normalized Frobenius character induction produces a class function on `G`. -/
theorem isClassFunc_induceChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ : H → ℂ) : IsClassFunc (induceChar H ψ) :=
  IsClassFunc.smul _ (isClassFunc_induceSum H ψ)

/-- Inducing the zero function yields zero in `induceChar`. -/
@[scoped simp]
theorem induceChar_zero {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) :
    induceChar H (fun _ ↦ 0) g = 0 := by
  classical
  unfold induceChar
  rw [induceSum_eq_sum]
  simp

/-- Evaluating `induceSum H ψ` at the group identity `1` gives `|G| * ψ 1`. -/
theorem induceSum_one_elem {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ) :
    induceSum H ψ 1 = (Fintype.card G : ℂ) * ψ 1 := by
  classical
  rw [induceSum_eq_sum]
  have hterm : ∀ x : G,
      (if hx : x * 1 * x⁻¹ ∈ H then ψ ⟨x * 1 * x⁻¹, hx⟩ else 0) = ψ 1 := by
    intro x
    have hmul : x * 1 * x⁻¹ = 1 := by group
    split_ifs with hmem
    · congr 1
      ext
      exact hmul
    · exact absurd (hmul.symm ▸ H.one_mem) hmem
  rw [Finset.sum_congr rfl (fun x _ ↦ hterm x)]
  simp

/-- Evaluating `induceChar H ψ` at `1` multiplies `ψ 1` by the subgroup index `[G : H]`. -/
theorem induceChar_one_elem {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (ψ : H → ℂ) :
    induceChar H ψ 1 = (H.index : ℂ) * ψ 1 := by
  have hlag : (Nat.card H : ℂ) * ((H.index : ℂ) * ψ 1) = induceSum H ψ 1 := by
    rw [induceSum_one_elem, ← mul_assoc]
    congr 1
    have hcard : Nat.card H * H.index = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card (α := G)]
      exact H.card_mul_index
    exact_mod_cast hcard
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.card_pos (α := H))))
  rw [natCard_mul_induceChar, hlag]

/-- Additivity of `induceChar` in the subgroup function. -/
theorem induceChar_add {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (ψ₁ ψ₂ : H → ℂ) (g : G) :
    induceChar H (fun h ↦ ψ₁ h + ψ₂ h) g = induceChar H ψ₁ g + induceChar H ψ₂ g := by
  classical
  unfold induceChar
  rw [induceSum_eq_sum, induceSum_eq_sum, induceSum_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  split_ifs
  · rfl
  · simp

/-- Scalar linearity of `induceChar` over `ℂ`. -/
theorem induceChar_smul {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (c : ℂ) (ψ : H → ℂ) (g : G) :
    induceChar H (fun h ↦ c * ψ h) g = c * induceChar H ψ g := by
  classical
  unfold induceChar
  rw [induceSum_eq_sum, induceSum_eq_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  split_ifs
  · rfl
  · simp

/-- Compatibility of `induceChar` with `ℤ`-linear combinations over a finite index set. -/
theorem induceChar_finset_zlinear {G : Type*} [Group G] [Fintype G] {ι : Type*}
    (s : Finset ι) (H : Subgroup G) (c : ι → ℤ) (ψ : ι → H → ℂ) (g : G) :
    induceChar H (fun h ↦ ∑ i ∈ s, (c i : ℂ) * ψ i h) g =
      ∑ i ∈ s, (c i : ℂ) * induceChar H (ψ i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [show (fun h : H ↦ ∑ i ∈ (∅ : Finset ι), (c i : ℂ) * ψ i h) = fun _ ↦ 0 from
        funext (fun _ ↦ by simp), induceChar_zero]
      simp
  | @insert a t ha ih =>
      rw [show (fun h : H ↦ ∑ i ∈ insert a t, (c i : ℂ) * ψ i h) =
        fun h ↦ (c a : ℂ) * ψ a h + ∑ i ∈ t, (c i : ℂ) * ψ i h from
          funext (fun _ ↦ Finset.sum_insert ha)]
      rw [Finset.sum_insert ha, induceChar_add, induceChar_smul, ih]

/-- Projection (twist) formula `Ind_H^G (Res_H(ρ) * ψ) = ρ * Ind_H^G ψ` for class functions `ρ`. -/
theorem induceChar_twist_classFunc {G : Type*} [Group G] [Fintype G]
    {ρ : G → ℂ} (hρ : IsClassFunc ρ) (H : Subgroup G) (ψ : H → ℂ) (g : G) :
    induceChar H (fun h ↦ restrictFunc H ρ h * ψ h) g = ρ g * induceChar H ψ g := by
  classical
  unfold induceChar
  rw [induceSum_eq_sum, induceSum_eq_sum, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : x * g * x⁻¹ ∈ H
  · simp [hx, restrictFunc_apply, hρ x g]
  · simp [hx]

/-- Outside a normal subgroup `H`, any induced character `induceChar H ψ` vanishes identically. -/
theorem induceChar_eq_zero_of_normal_not_mem {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [hN : H.Normal] (ψ : H → ℂ) {g : G} (hg : g ∉ H) :
    induceChar H ψ g = 0 := by
  classical
  unfold induceChar
  rw [induceSum_eq_sum]
  have hzero : ∀ x : G,
      (if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) = 0 := by
    intro x
    split_ifs with hmem
    · exfalso
      have hback := hN.conj_mem (x * g * x⁻¹) hmem x⁻¹
      have heq : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g := by group
      rw [heq] at hback
      exact hg hback
    · rfl
  rw [Finset.sum_eq_zero (fun x _ ↦ hzero x), mul_zero]

/-- Unscaled Hermitian inner product sum `∑ g : G, φ₁ g * star (φ₂ g)` on a finite carrier. -/
def charSum (G : Type*) [Fintype G] (φ₁ φ₂ : G → ℂ) : ℂ :=
  ∑ g : G, φ₁ g * star (φ₂ g)

/-- Normalized Hermitian inner product `(1 / |G|) ∑ g : G, φ₁ g * star (φ₂ g)` via `ℂˣ`. -/
noncomputable def charPairing (G : Type*) [Group G] [Fintype G] (φ₁ φ₂ : G → ℂ) : ℂ :=
  (((Units.mk0 (Fintype.card G : ℂ) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) ^ (-1 : ℤ) :
    ℂˣ) : ℂ) * charSum G φ₁ φ₂

/-- Clearing the group-order denominator in `charPairing G`. -/
theorem card_mul_charPairing (G : Type*) [Group G] [Fintype G] (φ₁ φ₂ : G → ℂ) :
    (Fintype.card G : ℂ) * charPairing G φ₁ φ₂ = charSum G φ₁ φ₂ := by
  unfold charPairing
  rw [← mul_assoc, zpow_neg_one]
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [show (Fintype.card G : ℂ) * ((Units.mk0 (Fintype.card G : ℂ) hne)⁻¹ : ℂˣ) = 1 from
    Units.mul_inv (Units.mk0 (Fintype.card G : ℂ) hne), one_mul]

private theorem charPairing_add_left (G : Type*) [Group G] [Fintype G] (φ₁ φ₂ ψ : G → ℂ) :
    charPairing G (fun g ↦ φ₁ g + φ₂ g) ψ = charPairing G φ₁ ψ + charPairing G φ₂ ψ := by
  unfold charPairing charSum
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun g _ ↦ add_mul (φ₁ g) (φ₂ g) (star (ψ g)))

private theorem charPairing_smul_left (G : Type*) [Group G] [Fintype G] (c : ℂ) (φ ψ : G → ℂ) :
    charPairing G (fun g ↦ c * φ g) ψ = c * charPairing G φ ψ := by
  unfold charPairing charSum
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun g _ ↦ mul_assoc c (φ g) (star (ψ g)))

private theorem charPairing_finset_sum_left {ι : Type*} (G : Type*) [Group G] [Fintype G]
    (s : Finset ι) (f : ι → G → ℂ) (ψ : G → ℂ) :
    charPairing G (fun g ↦ ∑ i ∈ s, f i g) ψ = ∑ i ∈ s, charPairing G (f i) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [show (fun g : G ↦ ∑ i ∈ (∅ : Finset ι), f i g) = fun _ : G ↦ (0 : ℂ) from
        funext (fun _ ↦ by simp)]
      unfold charPairing charSum
      simp
  | @insert a t ha ih =>
      rw [show (fun g : G ↦ ∑ i ∈ insert a t, f i g) = fun g ↦ f a g + ∑ i ∈ t, f i g from
        funext (fun _ ↦ Finset.sum_insert ha), Finset.sum_insert ha, charPairing_add_left, ih]

/-- The trivial character `1` has unit inner product with itself on every finite group. -/
@[scoped simp]
theorem charPairing_const_one (G : Type*) [Group G] [Fintype G] :
    charPairing G (fun _ ↦ 1) (fun _ ↦ 1) = 1 := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  rw [card_mul_charPairing]
  unfold charSum
  simp

private theorem sum_dite_subgroup {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)] (f : H → ℂ) :
    (∑ g : G, if hg : g ∈ H then f ⟨g, hg⟩ else 0) = ∑ h : H, f h := by
  classical
  let fExt : G → ℂ := fun g ↦ if hg : g ∈ H then f ⟨g, hg⟩ else 0
  have hfilter : (∑ g : G, fExt g) = ∑ g ∈ Finset.univ.filter (· ∈ H), fExt g := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) (fun g _ hnot ↦ ?_)).symm
    have hg : g ∉ H := fun hm ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hm⟩)
    exact dite_eq_right_of_eq_false (eq_false hg)
  change (∑ g : G, fExt g) = ∑ h : H, f h
  rw [hfilter]
  refine (Finset.sum_bij (fun (h : H) _ ↦ h.1) (fun h _ ↦ by simp [h.2])
    (fun _ _ _ _ heq ↦ Subtype.ext heq)
    (fun g hg ↦ ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
    (fun h _ ↦ by
      change f h = if hh : h.1 ∈ H then f ⟨h.1, hh⟩ else 0
      rw [dite_eq_left_of_eq_true (eq_true h.2)])).symm

/-- Unscaled Frobenius reciprocity: pairing `induceSum H ψ` with a class function `φ` on `G`
equals `|G|` times the subgroup sum of `ψ` against `restrictFunc H φ`. -/
theorem charSum_induceSum {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (ψ : H → ℂ) {φ : G → ℂ} (hφ : IsClassFunc φ) :
    charSum G (induceSum H ψ) φ =
      (Fintype.card G : ℂ) * charSum H ψ (restrictFunc H φ) := by
  classical
  unfold charSum
  have hstep1 : (∑ g : G, induceSum H ψ g * star (φ g)) =
      ∑ x : G, ∑ g : G,
        (if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) * star (φ (x * g * x⁻¹)) := by
    rw [Finset.sum_congr rfl (fun g _ ↦ by rw [induceSum_eq_sum, Finset.sum_mul]), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ ↦ Finset.sum_congr rfl (fun g _ ↦ by rw [hφ x g]))
  rw [hstep1]
  have hinner : ∀ x : G,
      (∑ g : G, (if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) *
        star (φ (x * g * x⁻¹))) = ∑ h : H, ψ h * star (restrictFunc H φ h) := by
    intro x
    have hbij : (∑ g : G, (if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) *
        star (φ (x * g * x⁻¹))) = ∑ u : G, (if hu : u ∈ H then ψ ⟨u, hu⟩ * star (φ u) else 0) := by
      refine Fintype.sum_equiv (MulAut.conj x).toEquiv _ _ (fun g ↦ ?_)
      change (if hx : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hx⟩ else 0) * star (φ (x * g * x⁻¹)) =
        if hu : x * g * x⁻¹ ∈ H then ψ ⟨x * g * x⁻¹, hu⟩ * star (φ (x * g * x⁻¹)) else 0
      split_ifs
      · rfl
      · simp
    rw [hbij]
    exact sum_dite_subgroup H (fun h ↦ ψ h * star (restrictFunc H φ h))
  rw [Finset.sum_congr rfl (fun x _ ↦ hinner x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Exact Frobenius reciprocity for normalized characters: `⟨Ind_H^G ψ, φ⟩_G = ⟨ψ, Res_H φ⟩_H`
for every conjugation-invariant function `φ : G → ℂ`. -/
theorem charPairing_induceChar {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [Fintype H] (ψ : H → ℂ) {φ : G → ℂ} (hφ : IsClassFunc φ) :
    charPairing G (induceChar H ψ) φ = charPairing H ψ (restrictFunc H φ) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := H)))
  rw [card_mul_charPairing]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  have hlhs : (Fintype.card G : ℂ) * ((Fintype.card H : ℂ) * charPairing G (induceChar H ψ) φ) =
      charSum G (induceSum H ψ) φ := by
    rw [← charPairing_smul_left, card_mul_charPairing]
    congr 1
    funext g
    rw [← Nat.card_eq_fintype_card]
    exact natCard_mul_induceChar H ψ g
  rw [hlhs]
  exact charSum_induceSum H ψ hφ

/-- One-dimensional multiplicative character `χ : H → ℂ` sending `1 ↦ 1` and `x * y ↦ χ x * χ y`. -/
def IsLinearChar {H : Type*} [Group H] (χ : H → ℂ) : Prop :=
  χ 1 = 1 ∧ ∀ x y : H, χ (x * y) = χ x * χ y

/-- The trivial constant-`1` function on any group `H` is a linear character. -/
theorem isLinearChar_trivial (H : Type*) [Group H] :
    IsLinearChar (fun _ : H ↦ (1 : ℂ)) :=
  ⟨rfl, fun _ _ ↦ (mul_one 1).symm⟩

/-- Orthogonality of a nontrivial linear character on a finite group `H` to `1`. -/
theorem IsLinearChar.charPairing_one_eq_zero {H : Type*} [Group H] [Fintype H]
    {χ : H → ℂ} (hχ : IsLinearChar χ) (hne : ∃ h : H, χ h ≠ 1) :
    charPairing H χ (fun _ ↦ 1) = 0 := by
  rcases hne with ⟨h₀, hh₀⟩
  have hsum_zero : ∑ h : H, χ h = 0 := by
    have hshift : χ h₀ * (∑ h : H, χ h) = ∑ h : H, χ h := by
      rw [Finset.mul_sum]
      calc
        (∑ h : H, χ h₀ * χ h) = ∑ h : H, χ (h₀ * h) :=
          Finset.sum_congr rfl (fun h _ ↦ (hχ.2 h₀ h).symm)
        _ = ∑ h : H, χ h := Fintype.sum_equiv (Equiv.mulLeft h₀) _ _ (fun _ ↦ rfl)
    have hdiff : (χ h₀ - 1) * (∑ h : H, χ h) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hh₀)
  unfold charPairing charSum
  simp [hsum_zero]

end ClassFunctionsAndReciprocity

section BrauerVirtualDecomposition

/-- Pure-data virtual induced-character expansion on `G` indexed by `Fin k`, bundling subgroups
`H_j ≤ G`, virtual integer multiplicities `c_j ∈ ℤ`, and complex functions `ψ_j : H_j → ℂ`. -/
@[scoped ext]
structure BrauerExpansion (G : Type*) [Group G] (k : ℕ) where
  /-- Family of subgroups from which functions are induced to `G`. -/
  subgroups : Fin k → Subgroup G
  /-- Virtual integer coefficients attached to the induced summands. -/
  coeffs : Fin k → ℤ
  /-- Subgroup function attached to each summand index `j : Fin k`. -/
  chars : ∀ j : Fin k, subgroups j → ℂ

/-- Pointwise evaluation of the virtual induced character sum `∑ j, c_j Ind_{H_j}^G ψ_j`. -/
noncomputable def brauerCharSum {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (E : BrauerExpansion G k) (g : G) : ℂ :=
  ∑ j : Fin k, (E.coeffs j : ℂ) * induceChar (E.subgroups j) (E.chars j) g

/-- Every virtual induced sum `brauerCharSum E` is a conjugation-invariant class function. -/
theorem isClassFunc_brauerCharSum {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (E : BrauerExpansion G k) : IsClassFunc (brauerCharSum E) :=
  IsClassFunc.finset_sum Finset.univ (fun j _ ↦
    IsClassFunc.smul (E.coeffs j : ℂ) (isClassFunc_induceChar (E.subgroups j) (E.chars j)))

/-- Predicate asserting that every subgroup in `E` is a solvable group. -/
def IsSolvableFamily {G : Type*} [Group G] {k : ℕ} (E : BrauerExpansion G k) : Prop :=
  ∀ j : Fin k, Group.IsSolvable (E.subgroups j)

/-- Predicate asserting that every subgroup function in `E` is a one-dimensional character. -/
def IsLinearCharFamily {G : Type*} [Group G] {k : ℕ} (E : BrauerExpansion G k) : Prop :=
  ∀ j : Fin k, IsLinearChar (E.chars j)

/-- Predicate asserting that every subgroup in `E` is proper of finite index `≥ 2`. -/
def IsProperSubgroupFamily {G : Type*} [Group G] {k : ℕ} (E : BrauerExpansion G k) : Prop :=
  ∀ j : Fin k, 2 ≤ (E.subgroups j).index

/-- Predicate asserting that `brauerCharSum E` equals `1_G` at every element of `G`. -/
def DecomposesTrivialChar {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (E : BrauerExpansion G k) : Prop :=
  ∀ g : G, brauerCharSum E g = 1

/-- Combined predicate for a Brauer virtual solvable linear-character decomposition of `1_G`. -/
def IsBrauerDecomposition {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (E : BrauerExpansion G k) : Prop :=
  IsSolvableFamily E ∧ IsLinearCharFamily E ∧ DecomposesTrivialChar E

/-- Evaluating a Brauer decomposition of `1_G` at `1` gives `∑ j, c_j [G : H_j] = 1`. -/
theorem brauer_index_sum_eq_one {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k} (hlin : IsLinearCharFamily E)
    (hdec : DecomposesTrivialChar E) :
    (∑ j : Fin k, E.coeffs j * ((E.subgroups j).index : ℤ)) = 1 := by
  have heval : brauerCharSum E 1 = 1 := hdec 1
  unfold brauerCharSum at heval
  have hcast :
      ((∑ j : Fin k, E.coeffs j * ((E.subgroups j).index : ℤ) : ℤ) : ℂ) = (1 : ℂ) := by
    push_cast
    rw [← heval]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [induceChar_one_elem, (hlin j).1, mul_one]
  exact_mod_cast hcast

/-- Any common natural divisor `d` of all subgroup indices `[G : H_j]` in a linear-character
decomposition of `1_G` must equal `1`. -/
theorem brauer_index_common_divisor_eq_one {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k} (hlin : IsLinearCharFamily E)
    (hdec : DecomposesTrivialChar E) {d : ℕ}
    (hdvd : ∀ j : Fin k, d ∣ (E.subgroups j).index) : d = 1 := by
  have hdvd_sum : (d : ℤ) ∣ ∑ j : Fin k, E.coeffs j * ((E.subgroups j).index : ℤ) :=
    Finset.dvd_sum (fun j _ ↦
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hdvd j)) (E.coeffs j))
  rw [brauer_index_sum_eq_one hlin hdec] at hdvd_sum
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hdvd_sum)

/-- Brauer twist decomposition for an arbitrary class function `ρ : G → ℂ`: multiplying
`1_G = ∑ j, c_j Ind_{H_j}^G ψ_j` by `ρ` gives `∑ j, c_j Ind_{H_j}^G (Res_{H_j} ρ * ψ_j)`. -/
theorem brauer_twist_classFunc {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k} (hdec : DecomposesTrivialChar E)
    {ρ : G → ℂ} (hρ : IsClassFunc ρ) (g : G) :
    ρ g = ∑ j : Fin k, (E.coeffs j : ℂ) *
      induceChar (E.subgroups j) (fun h ↦ restrictFunc (E.subgroups j) ρ h * E.chars j h) g := by
  have hpull : (∑ j : Fin k, (E.coeffs j : ℂ) *
      induceChar (E.subgroups j)
        (fun h ↦ restrictFunc (E.subgroups j) ρ h * E.chars j h) g) =
      ρ g * brauerCharSum E g := by
    unfold brauerCharSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [induceChar_twist_classFunc hρ]
    ring
  rw [hpull, hdec g, mul_one]

/-- Brauer inner-product descent for class functions `ρ, φ : G → ℂ`. -/
theorem brauer_charPairing_decomp {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k} [∀ j : Fin k, Fintype (E.subgroups j)]
    (hdec : DecomposesTrivialChar E) {ρ φ : G → ℂ}
    (hρ : IsClassFunc ρ) (hφ : IsClassFunc φ) :
    charPairing G ρ φ =
      ∑ j : Fin k, (E.coeffs j : ℂ) * charPairing (E.subgroups j)
        (fun h ↦ restrictFunc (E.subgroups j) ρ h * E.chars j h)
        (restrictFunc (E.subgroups j) φ) := by
  conv_lhs => rw [funext (brauer_twist_classFunc hdec hρ)]
  rw [charPairing_finset_sum_left]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [charPairing_smul_left, charPairing_induceChar _ _ hφ]

/-- For any finite-dimensional complex matrix representation `r : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ`
and any power `m : ℕ`, the Frobenius power trace `g ↦ Tr(r(g)^m)` is a class function on `G`. -/
theorem isClassFunc_frob_trace {G : Type*} [Group G] {n : ℕ}
    (r : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (m : ℕ) :
    IsClassFunc (fun g ↦ Matrix.trace (((r g ^ m : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ))) := by
  intro x g
  dsimp only
  have hpow : r (x * g * x⁻¹) ^ m = r x * r g ^ m * (r x)⁻¹ := by
    rw [← map_pow, conj_pow, map_mul, map_mul, map_pow, map_inv]
  rw [hpow]
  have hval : (((r x * r g ^ m * (r x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ)) =
      (r x : Matrix (Fin n) (Fin n) ℂ) * (((r g ^ m : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) * ((r x)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) := by
    simp [mul_assoc]
  rw [hval, Matrix.trace_mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- Unramified local Euler-factor trace compatibility: under `DecomposesTrivialChar E`, every
Frobenius power trace `Tr(r(g)^m)` decomposes additively along the induced solvable twists. -/
theorem brauer_frob_trace_decomp {G : Type*} [Group G] [Fintype G] {k n : ℕ}
    {E : BrauerExpansion G k} (hdec : DecomposesTrivialChar E)
    (r : G →* (Matrix (Fin n) (Fin n) ℂ)ˣ) (m : ℕ) (g : G) :
    Matrix.trace (((r g ^ m : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) =
      ∑ j : Fin k, (E.coeffs j : ℂ) * induceChar (E.subgroups j)
        (fun h ↦ Matrix.trace (((r h.1 ^ m : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
          Matrix (Fin n) (Fin n) ℂ)) * E.chars j h) g :=
  brauer_twist_classFunc hdec (isClassFunc_frob_trace r m) g

/-- By Frobenius reciprocity and linear-character orthogonality, the integer sum of `E.coeffs j`
restricted to summands carrying the trivial character `ψ_j = 1` equals `1`. -/
theorem brauer_trivial_coeff_sum_eq_one {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k}
    [DecidablePred (fun j : Fin k ↦ ∀ h : E.subgroups j, E.chars j h = 1)]
    (hlin : IsLinearCharFamily E) (hdec : DecomposesTrivialChar E) :
    (∑ j : Fin k, if ∀ h : E.subgroups j, E.chars j h = 1 then E.coeffs j else 0) = 1 := by
  classical
  have hpair :=
    brauer_charPairing_decomp hdec (isClassFunc_const (G := G) 1) (isClassFunc_const (G := G) 1)
  rw [charPairing_const_one] at hpair
  have hcast : ((∑ j : Fin k,
      if ∀ h : E.subgroups j, E.chars j h = 1 then E.coeffs j else 0 : ℤ) : ℂ) = 1 := by
    push_cast
    conv_rhs => rw [hpair]
    refine Finset.sum_congr rfl (fun j _ ↦ ?_)
    rw [show (fun h : E.subgroups j ↦
        restrictFunc (E.subgroups j) (fun _ : G ↦ (1 : ℂ)) h * E.chars j h) = E.chars j from
      funext (fun _ ↦ by simp [restrictFunc]),
      show restrictFunc (E.subgroups j) (fun _ : G ↦ (1 : ℂ)) = fun _ ↦ 1 from rfl]
    split_ifs with htriv
    · rw [funext htriv, charPairing_const_one, mul_one]
    · push Not at htriv
      rw [(hlin j).charPairing_one_eq_zero htriv, mul_zero]
  exact_mod_cast hcast

/-- Arithmetic proper-index obstruction: when every index satisfies `2 ≤ idx j`, no non-negative
integer combination `∑ j, c_j * idx_j` (`c : Fin k → ℕ`) can equal `1`. -/
theorem proper_nat_index_sum_ne_one {k : ℕ} (idx : Fin k → ℕ)
    (hproper : ∀ j : Fin k, 2 ≤ idx j) (c : Fin k → ℕ) :
    (∑ j : Fin k, (c j : ℤ) * (idx j : ℤ)) ≠ 1 := by
  by_cases hall : ∀ j : Fin k, c j = 0
  · rw [Finset.sum_eq_zero (fun j _ ↦ by simp [hall j])]
    decide
  · push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    have hpos : 1 ≤ (c j₀ : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj₀
    have hidx : 2 ≤ (idx j₀ : ℤ) := by exact_mod_cast hproper j₀
    have hterm : 2 ≤ (c j₀ : ℤ) * (idx j₀ : ℤ) := by nlinarith
    have hle : (c j₀ : ℤ) * (idx j₀ : ℤ) ≤ ∑ j : Fin k, (c j : ℤ) * (idx j : ℤ) :=
      Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg (c j)) (Nat.cast_nonneg (idx j)))
        (Finset.mem_univ j₀)
    omega

/-- Mandatory negative virtual coefficients: in any Brauer decomposition of `1_G` from proper
subgroups (`∀ j, 2 ≤ [G : H_j]`), at least one virtual multiplicity satisfies `c_j < 0`. -/
theorem exists_neg_coeff_of_proper_brauer {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k} (hproper : IsProperSubgroupFamily E)
    (hlin : IsLinearCharFamily E) (hdec : DecomposesTrivialChar E) :
    ∃ j : Fin k, E.coeffs j < 0 := by
  by_contra hnoneg
  push Not at hnoneg
  have hsum := brauer_index_sum_eq_one hlin hdec
  have heq : (∑ j : Fin k, ((E.coeffs j).natAbs : ℤ) * ((E.subgroups j).index : ℤ)) = 1 := by
    rw [← hsum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Int.natAbs_of_nonneg (hnoneg j)]
  exact proper_nat_index_sum_ne_one (fun j ↦ (E.subgroups j).index) hproper
    (fun j ↦ (E.coeffs j).natAbs) heq

end BrauerVirtualDecomposition

section VirtualAutomorphicRatios

/-- Multiplicative virtual unit product `∏ j : Fin k, (u j) ^ (c j)` in `ℂˣ`. -/
def virtualUnitProd {k : ℕ} (c : Fin k → ℤ) (u : Fin k → ℂˣ) : ℂˣ :=
  ∏ j : Fin k, u j ^ c j

/-- With zero virtual exponents, `virtualUnitProd` evaluates to `1`. -/
@[scoped simp]
theorem virtualUnitProd_zero_coeffs {k : ℕ} (u : Fin k → ℂˣ) :
    virtualUnitProd 0 u = 1 := by
  unfold virtualUnitProd
  simp

/-- Additivity in the virtual integer exponent vector `c : Fin k → ℤ`. -/
theorem virtualUnitProd_add {k : ℕ} (c₁ c₂ : Fin k → ℤ) (u : Fin k → ℂˣ) :
    virtualUnitProd (c₁ + c₂) u = virtualUnitProd c₁ u * virtualUnitProd c₂ u := by
  unfold virtualUnitProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ ↦ zpow_add (u j) (c₁ j) (c₂ j))

/-- Negating the virtual exponent vector inverts `virtualUnitProd` in `ℂˣ`. -/
theorem virtualUnitProd_neg {k : ℕ} (c : Fin k → ℤ) (u : Fin k → ℂˣ) :
    virtualUnitProd (-c) u = virtualUnitProd c u ^ (-1 : ℤ) := by
  rw [zpow_neg_one]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← virtualUnitProd_add, neg_add_cancel, virtualUnitProd_zero_coeffs]

/-- Factorwise multiplicativity of `virtualUnitProd` in the unit-group arguments. -/
theorem virtualUnitProd_mul_factors {k : ℕ} (c : Fin k → ℤ) (u₁ u₂ : Fin k → ℂˣ) :
    virtualUnitProd c (fun j ↦ u₁ j * u₂ j) = virtualUnitProd c u₁ * virtualUnitProd c u₂ := by
  unfold virtualUnitProd
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ ↦ mul_zpow (u₁ j) (u₂ j) (c j))

/-- Unconditional nonvanishing of any coerced `virtualUnitProd` in `ℂ`. -/
theorem virtualUnitProd_val_ne_zero {k : ℕ} (c : Fin k → ℤ) (u : Fin k → ℂˣ) :
    ((virtualUnitProd c u : ℂˣ) : ℂ) ≠ 0 :=
  Units.ne_zero (virtualUnitProd c u)

/-- If every constituent unit has complex modulus `1`, then `virtualUnitProd c u` also has
complex modulus `1` for arbitrary signed integer exponents `c : Fin k → ℤ`. -/
theorem norm_virtualUnitProd_eq_one {k : ℕ} (c : Fin k → ℤ) (u : Fin k → ℂˣ)
    (hu : ∀ j : Fin k, ‖((u j : ℂˣ) : ℂ)‖ = 1) :
    ‖((virtualUnitProd c u : ℂˣ) : ℂ)‖ = 1 := by
  unfold virtualUnitProd
  rw [← Units.coeHom_apply, map_prod, norm_prod]
  refine Finset.prod_eq_one ?_
  intro j _
  rw [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hu j, one_zpow]

/-- Complex value of the virtual automorphic $L$-function ratio `∏ j, L_j(s)^{c_j}` at any point
`s ∈ ℂ` where all constituent factors `L_j(s)` are nonvanishing. -/
noncomputable def virtualLRatio {k : ℕ} (c : Fin k → ℤ) (L : Fin k → ℂ → ℂ)
    (s : ℂ) (hL : ∀ j : Fin k, L j s ≠ 0) : ℂ :=
  ((virtualUnitProd c (fun j ↦ Units.mk0 (L j s) (hL j)) : ℂˣ) : ℂ)

/-- Coefficient additivity for `virtualLRatio` at a common nonvanishing point `s`. -/
theorem virtualLRatio_add {k : ℕ} (c₁ c₂ : Fin k → ℤ) (L : Fin k → ℂ → ℂ)
    (s : ℂ) (hL : ∀ j : Fin k, L j s ≠ 0) :
    virtualLRatio (c₁ + c₂) L s hL = virtualLRatio c₁ L s hL * virtualLRatio c₂ L s hL := by
  unfold virtualLRatio
  rw [virtualUnitProd_add, Units.val_mul]

/-- Unconditional nonvanishing of `virtualLRatio` whenever all constituents are nonzero at `s`. -/
theorem virtualLRatio_ne_zero {k : ℕ} (c : Fin k → ℤ) (L : Fin k → ℂ → ℂ)
    (s : ℂ) (hL : ∀ j : Fin k, L j s ≠ 0) : virtualLRatio c L s hL ≠ 0 :=
  virtualUnitProd_val_ne_zero c (fun j ↦ Units.mk0 (L j s) (hL j))

/-- Vertical-line `Re(s) = 1` nonvanishing descent: if every constituent automorphic $L$-factor
is nonzero along `Re(s) = 1`, then `virtualLRatio` is nonzero at every `s` with `s.re = 1`. -/
theorem virtualLRatio_re_one_ne_zero {k : ℕ} (c : Fin k → ℤ) (L : Fin k → ℂ → ℂ)
    (hJS : ∀ j : Fin k, ∀ z : ℂ, z.re = 1 → L j z ≠ 0) {s : ℂ} (hs : s.re = 1) :
    virtualLRatio c L s (fun j ↦ hJS j s hs) ≠ 0 :=
  virtualLRatio_ne_zero c L s (fun j ↦ hJS j s hs)

/-- Pure-data family of unit-valued completed $L$-factors, dual completed $L$-factors, and
epsilon root-number factors indexed by `Fin k` with virtual multiplicities `coeffs : Fin k → ℤ`. -/
@[scoped ext]
structure CompletedFactor (k : ℕ) where
  /-- Virtual integer multiplicities attached to the constituent completed factors. -/
  coeffs : Fin k → ℤ
  /-- Unit-valued completed factor family `Λ_j(s)`. -/
  completed : Fin k → ℂ → ℂˣ
  /-- Unit-valued dual completed factor family `Λ_j^∨(s)` appearing at `1 - s`. -/
  dualCompleted : Fin k → ℂ → ℂˣ
  /-- Unit-valued root-number epsilon factor family `ε_j(s)`. -/
  rootNumber : Fin k → ℂ → ℂˣ

/-- Virtual completed ratio `∏ j, Λ_j(s)^{c_j}` in `ℂˣ`. -/
def virtualCompleted {k : ℕ} (F : CompletedFactor k) (s : ℂ) : ℂˣ :=
  virtualUnitProd F.coeffs (fun j ↦ F.completed j s)

/-- Virtual dual completed ratio `∏ j, Λ_j^∨(s)^{c_j}` in `ℂˣ`. -/
def virtualDualCompleted {k : ℕ} (F : CompletedFactor k) (s : ℂ) : ℂˣ :=
  virtualUnitProd F.coeffs (fun j ↦ F.dualCompleted j s)

/-- Virtual epsilon root-number factor `∏ j, ε_j(s)^{c_j}` in `ℂˣ`. -/
def virtualRootNumber {k : ℕ} (F : CompletedFactor k) (s : ℂ) : ℂˣ :=
  virtualUnitProd F.coeffs (fun j ↦ F.rootNumber j s)

/-- Constituent functional equation predicate `Λ_j(s) = ε_j(s) * Λ_j^∨(1 - s)` for all `j, s`. -/
def HasFunctionalEq {k : ℕ} (F : CompletedFactor k) : Prop :=
  ∀ j : Fin k, ∀ s : ℂ, F.completed j s = F.rootNumber j s * F.dualCompleted j (1 - s)

/-- Critical-line unit-norm predicate asserting `‖ε_j(s)‖ = 1` whenever `2 * s.re = 1`. -/
def HasCriticalUnitNorm {k : ℕ} (F : CompletedFactor k) : Prop :=
  ∀ j : Fin k, ∀ s : ℂ, 2 * s.re = 1 → ‖((F.rootNumber j s : ℂˣ) : ℂ)‖ = 1

/-- Exact inheritance of `Λ_virt(s) = ε_virt(s) * Λ_virt^∨(1 - s)` across signed exponents. -/
theorem virtualCompleted_functional_eq {k : ℕ} {F : CompletedFactor k}
    (hfe : HasFunctionalEq F) (s : ℂ) :
    virtualCompleted F s = virtualRootNumber F s * virtualDualCompleted F (1 - s) := by
  unfold virtualCompleted virtualRootNumber virtualDualCompleted
  rw [show (fun j : Fin k ↦ F.completed j s) =
    fun j ↦ F.rootNumber j s * F.dualCompleted j (1 - s) from funext (fun j ↦ hfe j s)]
  exact virtualUnitProd_mul_factors F.coeffs _ _

/-- On `2 * s.re = 1`, the virtual epsilon factor `virtualRootNumber F s` has modulus `1`. -/
theorem norm_virtualRootNumber_eq_one {k : ℕ} {F : CompletedFactor k}
    (hcrit : HasCriticalUnitNorm F) {s : ℂ} (hs : 2 * s.re = 1) :
    ‖((virtualRootNumber F s : ℂˣ) : ℂ)‖ = 1 :=
  norm_virtualUnitProd_eq_one F.coeffs (fun j ↦ F.rootNumber j s) (fun j ↦ hcrit j s hs)

/-- Exponential unit `exp(z) ∈ ℂˣ`, unconditionally nonzero for every `z ∈ ℂ`. -/
noncomputable def expUnit (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)

/-- On `2 * s.re = 1`, any real-conductor exponential factor `exp(θ * (2 * s - 1))` has norm `1`. -/
theorem norm_expUnit_crit (θ : ℝ) {s : ℂ} (hs : 2 * s.re = 1) :
    ‖((expUnit ((θ : ℂ) * (2 * s - 1)) : ℂˣ) : ℂ)‖ = 1 := by
  change ‖Complex.exp ((θ : ℂ) * (2 * s - 1))‖ = 1
  rw [Complex.norm_exp, show ((θ : ℂ) * (2 * s - 1)).re = θ * (2 * s.re - 1) by simp]
  rw [hs]
  norm_num

private theorem expUnit_mul (z₁ z₂ : ℂ) : expUnit z₁ * expUnit z₂ = expUnit (z₁ + z₂) :=
  Units.ext (Complex.exp_add z₁ z₂).symm

/-- Closed ground realization 1 of `CompletedFactor` with virtual exponents `![1, -1]` and
self-dual archimedean-conductor exponential factors. -/
noncomputable def symmExpCompleted : CompletedFactor 2 where
  coeffs := ![1, -1]
  completed j s := expUnit (((j.1 + 1 : ℕ) : ℂ) * s * (1 - s) + ((j.1 + 2 : ℕ) : ℂ) * s)
  dualCompleted j s := expUnit (((j.1 + 1 : ℕ) : ℂ) * s * (1 - s) + ((j.1 + 2 : ℕ) : ℂ) * s)
  rootNumber j s := expUnit (((j.1 + 2 : ℕ) : ℂ) * (2 * s - 1))

/-- `symmExpCompleted` satisfies both `HasFunctionalEq` and `HasCriticalUnitNorm`. -/
theorem symmExpCompleted_properties :
    HasFunctionalEq symmExpCompleted ∧ HasCriticalUnitNorm symmExpCompleted := by
  refine ⟨fun j s ↦ ?_, fun j s hs ↦ ?_⟩
  · dsimp only [symmExpCompleted]
    rw [expUnit_mul]
    congr 1
    ring
  · dsimp only [symmExpCompleted]
    rw [(Complex.ofReal_natCast (j.1 + 2)).symm]
    exact norm_expUnit_crit ((j.1 + 2 : ℕ) : ℝ) hs

/-- Closed ground realization 2 of `CompletedFactor` with three summands `![1, 1, -1]` and sign
phase `-1` distinguishing `completed` from `dualCompleted`. -/
noncomputable def phasedExpCompleted : CompletedFactor 3 where
  coeffs := ![1, 1, -1]
  completed j s :=
    (-1 : ℂˣ) * expUnit (((j.1 + 2 : ℕ) : ℂ) * s * (1 - s) + ((j.1 + 3 : ℕ) : ℂ) * s)
  dualCompleted j s :=
    expUnit (((j.1 + 2 : ℕ) : ℂ) * s * (1 - s) + ((j.1 + 3 : ℕ) : ℂ) * s)
  rootNumber j s := (-1 : ℂˣ) * expUnit (((j.1 + 3 : ℕ) : ℂ) * (2 * s - 1))

/-- `phasedExpCompleted` satisfies `HasFunctionalEq`, `HasCriticalUnitNorm`, and `Λ ≠ Λ^∨`. -/
theorem phasedExpCompleted_properties :
    HasFunctionalEq phasedExpCompleted ∧ HasCriticalUnitNorm phasedExpCompleted ∧
      phasedExpCompleted.completed 0 0 ≠ phasedExpCompleted.dualCompleted 0 0 := by
  refine ⟨fun j s ↦ ?_, fun j s hs ↦ ?_, fun heq ↦ ?_⟩
  · dsimp only [phasedExpCompleted]
    rw [mul_assoc (-1 : ℂˣ), expUnit_mul]
    congr 2
    ring
  · dsimp only [phasedExpCompleted]
    rw [Units.val_mul, norm_mul, show ‖((-1 : ℂˣ) : ℂ)‖ = 1 by simp, one_mul,
      (Complex.ofReal_natCast (j.1 + 3)).symm]
    exact norm_expUnit_crit ((j.1 + 3 : ℕ) : ℝ) hs
  · have hval := congrArg Units.val heq
    simp [phasedExpCompleted, expUnit] at hval
    norm_num at hval

/-- Virtual vanishing or pole order `∑ j, c_j * m_j` of a virtual product of factors. -/
def virtualOrder {k : ℕ} (c m : Fin k → ℤ) : ℤ :=
  ∑ j : Fin k, c j * m j

/-- Additivity of `virtualOrder` in the virtual multiplicity vector `c`. -/
theorem virtualOrder_add_left {k : ℕ} (c₁ c₂ m : Fin k → ℤ) :
    virtualOrder (c₁ + c₂) m = virtualOrder c₁ m + virtualOrder c₂ m := by
  unfold virtualOrder
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ ↦ add_mul (c₁ j) (c₂ j) (m j))

private theorem prod_const_zpow {ι : Type*} (t : Finset ι) (u : ℂˣ) (d : ι → ℤ) :
    (∏ j ∈ t, u ^ d j) = u ^ (∑ j ∈ t, d j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a r ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ih]

/-- Local Laurent order linearity on punctured neighborhoods `s ≠ s₀`: if each constituent
satisfies `L_j(s) = (s - s₀)^{m_j} G_j(s)` in `ℂˣ`, then the virtual ratio satisfies
`∏ j, L_j(s)^{c_j} = (s - s₀)^{∑ j, c_j m_j} * ∏ j, G_j(s)^{c_j}`. -/
theorem virtualUnitProd_laurent_factor {k : ℕ} (c m : Fin k → ℤ) (s₀ : ℂ)
    (L : Fin k → (s : ℂ) → s ≠ s₀ → ℂˣ) (G : Fin k → ℂ → ℂˣ)
    (hloc : ∀ j : Fin k, ∀ (s : ℂ) (hs : s ≠ s₀),
      L j s hs = Units.mk0 (s - s₀) (sub_ne_zero.mpr hs) ^ m j * G j s)
    {s : ℂ} (hs : s ≠ s₀) :
    virtualUnitProd c (fun j ↦ L j s hs) =
      Units.mk0 (s - s₀) (sub_ne_zero.mpr hs) ^ virtualOrder c m *
        virtualUnitProd c (fun j ↦ G j s) := by
  set u := Units.mk0 (s - s₀) (sub_ne_zero.mpr hs)
  rw [show (fun j : Fin k ↦ L j s hs) = fun j ↦ u ^ m j * G j s from
    funext (fun j ↦ hloc j s hs), virtualUnitProd_mul_factors]
  congr 1
  unfold virtualUnitProd virtualOrder
  rw [show (∏ j : Fin k, (u ^ m j) ^ c j) = ∏ j : Fin k, u ^ (c j * m j) from
    Finset.prod_congr rfl (fun j _ ↦ by rw [← zpow_mul, mul_comm (m j) (c j)])]
  exact prod_const_zpow Finset.univ u (fun j ↦ c j * m j)

/-- Brauer–Hecke simple-pole inheritance at `s = 1`: if each constituent factor has order `-1`
when `ψ_j = 1` and order `0` when `ψ_j ≠ 1`, then `virtualOrder E.coeffs m = -1`. -/
theorem brauer_hecke_pole_order {G : Type*} [Group G] [Fintype G] {k : ℕ}
    {E : BrauerExpansion G k}
    [DecidablePred (fun j : Fin k ↦ ∀ h : E.subgroups j, E.chars j h = 1)]
    (hlin : IsLinearCharFamily E) (hdec : DecomposesTrivialChar E) {m : Fin k → ℤ}
    (hm : ∀ j : Fin k, m j = if ∀ h : E.subgroups j, E.chars j h = 1 then -1 else 0) :
    virtualOrder E.coeffs m = -1 := by
  unfold virtualOrder
  have hterm : (∑ j : Fin k, E.coeffs j * m j) =
      -(∑ j : Fin k, if ∀ h : E.subgroups j, E.chars j h = 1 then E.coeffs j else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hm j]
    split_ifs
    · ring
    · ring
  rw [hterm, brauer_trivial_coeff_sum_eq_one hlin hdec]

end VirtualAutomorphicRatios

section ConcreteRealizationsAndSharpness

/-- Cyclic order-2 subgroup `⟨swap 0 1⟩` of `Equiv.Perm (Fin 3)`. -/
def symmThreeSwapSub : Subgroup (Equiv.Perm (Fin 3)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)

/-- Explicit 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` in `Equiv.Perm (Fin 3)`. -/
def symmThreeCycle : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1

/-- `symmThreeCycle` satisfies `symmThreeCycle ^ 3 = 1`. -/
theorem symmThreeCycle_pow_three : symmThreeCycle ^ 3 = 1 := by decide

/-- Membership characterization `σ ∈ symmThreeSwapSub ↔ σ = 1 ∨ σ = swap 0 1`. -/
theorem mem_symmThreeSwapSub_iff (σ : Equiv.Perm (Fin 3)) :
    σ ∈ symmThreeSwapSub ↔ σ = 1 ∨ σ = Equiv.swap 0 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    dsimp only
    have hsq : Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 := Equiv.swap_mul_self 0 1
    rcases Int.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · left
      rw [show q + q = 2 * q by ring, zpow_mul, hsq, one_zpow]
    · right
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact symmThreeSwapSub.one_mem
    · exact Subgroup.mem_zpowers (Equiv.swap 0 1)

/-- Scoped decidability instance for membership in `symmThreeSwapSub`. -/
scoped instance instDecidableMemSymmThreeSwapSub (σ : Equiv.Perm (Fin 3)) :
    Decidable (σ ∈ symmThreeSwapSub) :=
  decidable_of_iff (σ = 1 ∨ σ = Equiv.swap 0 1) (mem_symmThreeSwapSub_iff σ).symm

/-- Cardinality (`2`) and index (`3`) of `symmThreeSwapSub ≤ Equiv.Perm (Fin 3)`. -/
theorem index_symmThreeSwapSub :
    Nat.card symmThreeSwapSub = 2 ∧ symmThreeSwapSub.index = 3 := by
  have hne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := fun h ↦ nomatch congrArg (· 0) h
  have hsq : Equiv.swap (0 : Fin 3) 1 ^ 2 = 1 := by
    rw [sq]
    exact Equiv.swap_mul_self 0 1
  have hcard : Nat.card symmThreeSwapSub = 2 := by
    unfold symmThreeSwapSub
    rw [Nat.card_zpowers, orderOf_eq_prime hsq hne]
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have hmul := symmThreeSwapSub.card_mul_index
  rw [hcard, hperm] at hmul
  exact ⟨hcard, by omega⟩

/-- Cardinality (`3`) and index (`2`) of `alternatingGroup (Fin 3) ≤ Equiv.Perm (Fin 3)`. -/
theorem index_altThree :
    Nat.card (alternatingGroup (Fin 3)) = 3 ∧ (alternatingGroup (Fin 3)).index = 2 := by
  have hcard : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card]
    rfl
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have hmul := (alternatingGroup (Fin 3)).card_mul_index
  rw [hcard, hperm] at hmul
  exact ⟨hcard, by omega⟩

private theorem perm_fin3_univ :
    ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
      List (Equiv.Perm (Fin 3))).Nodup ∧
    ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
      List (Equiv.Perm (Fin 3))).toFinset = Finset.univ := by
  have hnodup : ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
      List (Equiv.Perm (Fin 3))).Nodup := by decide
  refine ⟨hnodup, Finset.eq_univ_of_card _ ?_⟩
  rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm]
  rfl

private theorem perm_fin3_sum (F : Equiv.Perm (Fin 3) → ℂ) :
    (∑ x : Equiv.Perm (Fin 3), F x) =
      F 1 + F symmThreeCycle + F (symmThreeCycle ^ 2) +
        F (Equiv.swap 0 1) + F (Equiv.swap 0 1 * symmThreeCycle) +
        F (Equiv.swap 0 1 * symmThreeCycle ^ 2) := by
  rw [← perm_fin3_univ.2, List.sum_toFinset _ perm_fin3_univ.1]
  simp [add_assoc]

private theorem perm_fin3_mem_list (σ : Equiv.Perm (Fin 3)) :
    σ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
      List (Equiv.Perm (Fin 3))) :=
  List.mem_toFinset.mp (perm_fin3_univ.2 ▸ Finset.mem_univ σ)

/-- Primitive complex cube root of unity `ω = (-1 + i √3) / 2`. -/
noncomputable def cubicOmega : ℂ :=
  (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Cyclotomic vanishing `1 + ω + ω² = 0` and cubic identity `ω³ = 1` for `cubicOmega`. -/
theorem cubicOmega_identities :
    1 + cubicOmega + cubicOmega ^ 2 = 0 ∧ cubicOmega ^ 3 = 1 := by
  have hsq : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  have hcycl : 1 + cubicOmega + cubicOmega ^ 2 = 0 := by
    unfold cubicOmega
    calc
      1 + (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 +
          ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
          = (3 + Complex.I ^ 2 * ((Real.sqrt 3 : ℂ) ^ 2)) / 4 := by ring
      _ = (3 + (-1) * 3) / 4 := by rw [Complex.I_sq, hsq]
      _ = 0 := by norm_num
  exact ⟨hcycl, by linear_combination (cubicOmega - 1) * hcycl⟩

/-- Non-trivial one-dimensional cubic character `ω^{h(0)}` on `alternatingGroup (Fin 3)`. -/
noncomputable def altThreeCubicChar (h : alternatingGroup (Fin 3)) : ℂ :=
  cubicOmega ^ (h.1 0).val

private theorem altThree_mem_list (h : alternatingGroup (Fin 3)) :
    h.1 ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))) := by
  have hsign : Equiv.Perm.sign h.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp h.2
  have himp : ∀ σ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
      Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
      List (Equiv.Perm (Fin 3))),
      Equiv.Perm.sign σ = 1 →
        σ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))) := by decide
  exact himp h.1 (perm_fin3_mem_list h.1) hsign

/-- `altThreeCubicChar` is a one-dimensional multiplicative character on `A_3`. -/
theorem isLinearChar_altThreeCubicChar : IsLinearChar altThreeCubicChar := by
  refine ⟨rfl, ?_⟩
  intro x y
  unfold altThreeCubicChar
  have hval : ((x * y).1 0).val = ((x.1 0).val + (y.1 0).val) % 3 := by
    have hdec : ∀ σ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))),
        ∀ τ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))),
        ((σ * τ) 0).val = ((σ 0).val + (τ 0).val) % 3 := by decide
    exact hdec x.1 (altThree_mem_list x) y.1 (altThree_mem_list y)
  have hmod : ∀ n : ℕ, cubicOmega ^ (n % 3) = cubicOmega ^ n := by
    intro n
    conv_rhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, cubicOmega_identities.2, one_pow, one_mul]
  rw [hval, hmod, pow_add]

/-- Closed ground realization 1 of `BrauerExpansion` on `Equiv.Perm (Fin 3)` (`S_3`),
decomposing `1_{S_3} = Ind_{C_2}^{S_3}(1) - Ind_{A_3}^{S_3}(ω)` with solvable proper subgroups
of indices `3` and `2` and virtual coefficients `![1, -1]`. -/
noncomputable def symmThreeBrauer : BrauerExpansion (Equiv.Perm (Fin 3)) 2 where
  subgroups := ![symmThreeSwapSub, alternatingGroup (Fin 3)]
  coeffs := ![1, -1]
  chars j :=
    match j with
    | ⟨0, _⟩ => fun _ ↦ (1 : ℂ)
    | ⟨1, _⟩ => altThreeCubicChar

private theorem induce_swap_on_swap :
    induceChar symmThreeSwapSub (fun _ ↦ (1 : ℂ)) (Equiv.swap 0 1) = 1 := by
  apply mul_left_cancel₀ (show (Nat.card symmThreeSwapSub : ℂ) ≠ 0 by
    rw [index_symmThreeSwapSub.1]
    norm_num)
  rw [natCard_mul_induceChar, index_symmThreeSwapSub.1, induceSum_eq_sum, perm_fin3_sum]
  rw [dite_eq_left_of_eq_true (eq_true (by decide)),
    dite_eq_right_of_eq_false (eq_false (by decide)),
    dite_eq_right_of_eq_false (eq_false (by decide)),
    dite_eq_left_of_eq_true (eq_true (by decide)),
    dite_eq_right_of_eq_false (eq_false (by decide)),
    dite_eq_right_of_eq_false (eq_false (by decide))]
  norm_num

private theorem induce_cyc_values :
    induceChar symmThreeSwapSub (fun _ ↦ (1 : ℂ)) symmThreeCycle = 0 ∧
      induceChar (alternatingGroup (Fin 3)) altThreeCubicChar symmThreeCycle = -1 := by
  refine ⟨?_, ?_⟩
  · unfold induceChar
    rw [induceSum_eq_sum]
    have hnot : ∀ x ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
        Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
        List (Equiv.Perm (Fin 3))), x * symmThreeCycle * x⁻¹ ∉ symmThreeSwapSub := by decide
    rw [Finset.sum_eq_zero (fun x _ ↦
      dite_eq_right_of_eq_false (eq_false (hnot x (perm_fin3_mem_list x)))), mul_zero]
  · classical
    apply mul_left_cancel₀ (show (Nat.card (alternatingGroup (Fin 3)) : ℂ) ≠ 0 by
      rw [index_altThree.1]
      norm_num)
    have hconj_mem : ∀ x : Equiv.Perm (Fin 3),
        x * symmThreeCycle * x⁻¹ ∈ alternatingGroup (Fin 3) := fun x ↦ by
      have hmem : ∀ u ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2, Equiv.swap 0 1,
          Equiv.swap 0 1 * symmThreeCycle, Equiv.swap 0 1 * symmThreeCycle ^ 2] :
          List (Equiv.Perm (Fin 3))), Equiv.Perm.sign (u * symmThreeCycle * u⁻¹) = 1 := by decide
      exact Equiv.Perm.mem_alternatingGroup.mpr (hmem x (perm_fin3_mem_list x))
    rw [natCard_mul_induceChar, index_altThree.1, induceSum_eq_sum,
      Finset.sum_congr rfl (fun x _ ↦ dite_eq_left_of_eq_true (eq_true (hconj_mem x))),
      perm_fin3_sum]
    change cubicOmega ^ 1 + cubicOmega ^ 1 + cubicOmega ^ 1 +
      cubicOmega ^ 2 + cubicOmega ^ 2 + cubicOmega ^ 2 = ((3 : ℕ) : ℂ) * (-1)
    push_cast
    linear_combination 3 * cubicOmega_identities.1

/-- `symmThreeBrauer` is an exact Brauer solvable linear-character decomposition of `1_{S_3}`
supported strictly on proper subgroups (`index ≥ 2`). -/
theorem isBrauerDecomposition_symmThree :
    IsBrauerDecomposition symmThreeBrauer ∧ IsProperSubgroupFamily symmThreeBrauer := by
  have hproper : IsProperSubgroupFamily symmThreeBrauer := fun j ↦ by
    fin_cases j
    · change 2 ≤ symmThreeSwapSub.index
      rw [index_symmThreeSwapSub.2]
      decide
    · change 2 ≤ (alternatingGroup (Fin 3)).index
      rw [index_altThree.2]
  have hsolv : IsSolvableFamily symmThreeBrauer := fun j ↦ by
    fin_cases j
    · have hc2 : ∀ σ ∈ ([1, Equiv.swap 0 1] : List (Equiv.Perm (Fin 3))),
          ∀ τ ∈ ([1, Equiv.swap 0 1] : List (Equiv.Perm (Fin 3))), σ * τ = τ * σ := by decide
      exact Group.isSolvable_of_comm (fun a b ↦ Subtype.ext
        (hc2 a.1 (by simpa using (mem_symmThreeSwapSub_iff a.1).mp a.2)
          b.1 (by simpa using (mem_symmThreeSwapSub_iff b.1).mp b.2)))
    · have hc3 : ∀ σ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))),
          ∀ τ ∈ ([1, symmThreeCycle, symmThreeCycle ^ 2] : List (Equiv.Perm (Fin 3))),
          σ * τ = τ * σ := by decide
      exact Group.isSolvable_of_comm (fun a b ↦
        Subtype.ext (hc3 a.1 (altThree_mem_list a) b.1 (altThree_mem_list b)))
  have hlin : IsLinearCharFamily symmThreeBrauer := fun j ↦ by
    fin_cases j
    · exact isLinearChar_trivial symmThreeSwapSub
    · exact isLinearChar_altThreeCubicChar
  have hdec : DecomposesTrivialChar symmThreeBrauer := by
    have heval1 : brauerCharSum symmThreeBrauer 1 = 1 := by
      unfold brauerCharSum
      rw [Fin.sum_univ_two]
      dsimp [symmThreeBrauer]
      rw [induceChar_one_elem, induceChar_one_elem, index_symmThreeSwapSub.2, index_altThree.2,
        show altThreeCubicChar 1 = 1 from rfl]
      norm_num
    have heval_swap : brauerCharSum symmThreeBrauer (Equiv.swap 0 1) = 1 := by
      unfold brauerCharSum
      rw [Fin.sum_univ_two]
      dsimp [symmThreeBrauer]
      have hnotA3 : Equiv.swap (0 : Fin 3) 1 ∉ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        decide
      rw [induce_swap_on_swap, induceChar_eq_zero_of_normal_not_mem (alternatingGroup (Fin 3))
        altThreeCubicChar hnotA3]
      norm_num
    have heval_cyc : brauerCharSum symmThreeBrauer symmThreeCycle = 1 := by
      unfold brauerCharSum
      rw [Fin.sum_univ_two]
      dsimp [symmThreeBrauer]
      rw [induce_cyc_values.1, induce_cyc_values.2]
      norm_num
    have hcf := isClassFunc_brauerCharSum symmThreeBrauer
    intro σ
    have hmem := perm_fin3_mem_list σ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact heval1
    · exact heval_cyc
    · rw [← show Equiv.swap 0 1 * symmThreeCycle * (Equiv.swap 0 1)⁻¹ = symmThreeCycle ^ 2 by
        decide, hcf (Equiv.swap 0 1) symmThreeCycle, heval_cyc]
    · exact heval_swap
    · rw [← show symmThreeCycle * Equiv.swap 0 1 * symmThreeCycle⁻¹ =
        Equiv.swap 0 1 * symmThreeCycle by decide, hcf symmThreeCycle (Equiv.swap 0 1), heval_swap]
    · rw [← show (symmThreeCycle ^ 2) * Equiv.swap 0 1 * (symmThreeCycle ^ 2)⁻¹ =
        Equiv.swap 0 1 * symmThreeCycle ^ 2 by decide,
        hcf (symmThreeCycle ^ 2) (Equiv.swap 0 1), heval_swap]
  exact ⟨⟨hsolv, hlin, hdec⟩, hproper⟩

/-- Constituent solvability, linear-character, and trivial-character decomposition invariants
of `symmThreeBrauer` on `Equiv.Perm (Fin 3)`. -/
theorem symmThreeBrauer_invariants :
    IsSolvableFamily symmThreeBrauer ∧ IsLinearCharFamily symmThreeBrauer ∧
      DecomposesTrivialChar symmThreeBrauer :=
  isBrauerDecomposition_symmThree.1

/-- Non-trivial sign character on the full subgroup `⊤ ≤ Equiv.Perm (Fin 2)`. -/
def cyclicTwoSignChar (h : (⊤ : Subgroup (Equiv.Perm (Fin 2)))) : ℂ :=
  (((Equiv.Perm.sign h.1 : ℤˣ) : ℤ) : ℂ)

/-- `cyclicTwoSignChar` is a one-dimensional multiplicative character on `⊤ ≤ Perm (Fin 2)`. -/
theorem isLinearChar_cyclicTwoSignChar : IsLinearChar cyclicTwoSignChar := by
  refine ⟨by simp [cyclicTwoSignChar], ?_⟩
  intro x y
  unfold cyclicTwoSignChar
  change (((Equiv.Perm.sign (x.1 * y.1) : ℤˣ) : ℤ) : ℂ) = _
  rw [map_mul, Units.val_mul, Int.cast_mul]

/-- Closed ground realization 2 of `BrauerExpansion` on the cyclic group `Equiv.Perm (Fin 2)`
(`C_2`), decomposing `1_{C_2} = Ind_{⊥}^{C_2}(1) - Ind_{⊤}^{C_2}(sign)` with `![1, -1]`. -/
noncomputable def cyclicTwoBrauer : BrauerExpansion (Equiv.Perm (Fin 2)) 2 where
  subgroups := ![(⊥ : Subgroup (Equiv.Perm (Fin 2))), (⊤ : Subgroup (Equiv.Perm (Fin 2)))]
  coeffs := ![1, -1]
  chars j :=
    match j with
    | ⟨0, _⟩ => fun _ ↦ (1 : ℂ)
    | ⟨1, _⟩ => cyclicTwoSignChar

private theorem perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  let L : List (Equiv.Perm (Fin 2)) := [1, Equiv.swap 0 1]
  have hnodup : L.Nodup := by decide
  have huniv : L.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [List.toFinset_card_of_nodup hnodup, Fintype.card_perm]
    rfl)
  have hmem : σ ∈ L.toFinset := huniv.symm ▸ Finset.mem_univ σ
  simpa [L] using List.mem_toFinset.mp hmem

/-- `cyclicTwoBrauer` is an exact Brauer solvable linear-character decomposition on `C_2`. -/
theorem isBrauerDecomposition_cyclicTwo : IsBrauerDecomposition cyclicTwoBrauer := by
  have hcomm : ∀ a b : Equiv.Perm (Fin 2), a * b = b * a := by decide
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun σ ↦ ?_⟩
  · fin_cases j
    · exact Group.isSolvable_of_comm (fun a b ↦ Subtype.ext (hcomm a.1 b.1))
    · exact Group.isSolvable_of_comm (fun a b ↦ Subtype.ext (hcomm a.1 b.1))
  · fin_cases j
    · exact isLinearChar_trivial _
    · exact isLinearChar_cyclicTwoSignChar
  · rcases perm_fin2_cases σ with rfl | rfl
    · unfold brauerCharSum
      rw [Fin.sum_univ_two]
      dsimp [cyclicTwoBrauer]
      rw [induceChar_one_elem, induceChar_one_elem, Subgroup.index_bot, Subgroup.index_top]
      have hcard : Nat.card (Equiv.Perm (Fin 2)) = 2 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm]
        rfl
      rw [hcard, show cyclicTwoSignChar 1 = 1 by simp [cyclicTwoSignChar]]
      norm_num
    · unfold brauerCharSum
      rw [Fin.sum_univ_two]
      dsimp [cyclicTwoBrauer]
      have hnot_bot : Equiv.swap (0 : Fin 2) 1 ∉ (⊥ : Subgroup (Equiv.Perm (Fin 2))) := by
        rw [Subgroup.mem_bot]
        decide
      rw [induceChar_eq_zero_of_normal_not_mem ⊥ _ hnot_bot]
      have hind_top : induceChar (⊤ : Subgroup (Equiv.Perm (Fin 2)))
          cyclicTwoSignChar (Equiv.swap 0 1) = -1 := by
        classical
        have htop_card : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 := by
          rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm]
          rfl
        apply mul_left_cancel₀ (show (Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 2))) : ℂ) ≠ 0 by
          rw [htop_card]
          norm_num)
        have hconj : ∀ x : Equiv.Perm (Fin 2), x * Equiv.swap 0 1 * x⁻¹ = Equiv.swap 0 1 := by
          decide
        have hterm : ∀ x : Equiv.Perm (Fin 2),
            (if hx : x * Equiv.swap 0 1 * x⁻¹ ∈ (⊤ : Subgroup (Equiv.Perm (Fin 2))) then
              cyclicTwoSignChar ⟨x * Equiv.swap 0 1 * x⁻¹, hx⟩ else 0) = -1 := fun x ↦ by
          rw [dite_eq_left_of_eq_true (eq_true (Subgroup.mem_top _))]
          change (((Equiv.Perm.sign (x * Equiv.swap 0 1 * x⁻¹) : ℤˣ) : ℤ) : ℂ) = -1
          rw [hconj x, Equiv.Perm.sign_swap (by decide)]
          norm_num
        rw [natCard_mul_induceChar, htop_card, induceSum_eq_sum,
          Finset.sum_congr rfl (fun x _ ↦ hterm x), Finset.sum_const, Finset.card_univ,
          Fintype.card_perm]
        norm_num
      rw [hind_top]
      norm_num

/-- Constituent solvability, linear-character, and trivial-character decomposition invariants
of `cyclicTwoBrauer` on `Equiv.Perm (Fin 2)`. -/
theorem cyclicTwoBrauer_invariants :
    IsSolvableFamily cyclicTwoBrauer ∧ IsLinearCharFamily cyclicTwoBrauer ∧
      DecomposesTrivialChar cyclicTwoBrauer :=
  isBrauerDecomposition_cyclicTwo

/-- Sharpness 1 (Proper-subgroup non-negativity impossibility on `S_3`): for any family of proper
subgroups `H_j < Equiv.Perm (Fin 3)` (`H_j ≠ ⊤`) and functions `ψ_j` normalized by `ψ_j(1) = 1`,
no non-negative multiplicity vector `c : Fin k → ℕ` can evaluate to `1` at the identity. -/
theorem symmThree_proper_nat_obstruction {k : ℕ}
    (H : Fin k → Subgroup (Equiv.Perm (Fin 3))) (hproper : ∀ j : Fin k, H j ≠ ⊤)
    (ψ : ∀ j : Fin k, H j → ℂ) (hnorm : ∀ j : Fin k, ψ j 1 = 1) (c : Fin k → ℕ) :
    (∑ j : Fin k, (c j : ℂ) * induceChar (H j) (ψ j) 1) ≠ 1 := by
  have hidx : ∀ j : Fin k, 2 ≤ (H j).index := by
    intro j
    have hne1 : (H j).index ≠ 1 := mt Subgroup.index_eq_one.mp (hproper j)
    have hpos : 0 < (H j).index := Subgroup.index_pos
    omega
  intro heq
  have hint : (∑ j : Fin k, (c j : ℤ) * ((H j).index : ℤ)) = 1 := by
    have hcast : ((∑ j : Fin k, (c j : ℤ) * ((H j).index : ℤ) : ℤ) : ℂ) = 1 := by
      push_cast
      rw [← heq]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [induceChar_one_elem, hnorm j, mul_one]
    exact_mod_cast hcast
  exact proper_nat_index_sum_ne_one (fun j ↦ (H j).index) hidx c hint

/-- Sharpness 2 (Pole-versus-entirety sharpness under negative Brauer multiplicities): for two
entire functions `L_0(s) = 1` and `L_1(s) = s - s₀` (`m = ![0, 1]`) and virtual exponents
`c = ![1, -1]`, the virtual ratio has negative local order `virtualOrder c m = -1` and satisfies
`(s - s₀) * virtualLRatio c L s _ = 1` on `s ≠ s₀`, exhibiting a genuine simple pole at `s₀`. -/
theorem meromorphic_ratio_simple_pole (s₀ : ℂ) {s : ℂ} (hs : s ≠ s₀) :
    virtualOrder ![1, -1] ![0, 1] = -1 ∧
      (s - s₀) * virtualLRatio ![1, -1] ![fun _ ↦ 1, fun z ↦ z - s₀] s
        (fun j ↦ by
          fin_cases j
          · exact one_ne_zero
          · exact sub_ne_zero.mpr hs) = 1 := by
  refine ⟨by decide, ?_⟩
  unfold virtualLRatio virtualUnitProd
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one, Units.val_mul]
  change (s - s₀) * ((1 : ℂ) * ((Units.mk0 (s - s₀) (sub_ne_zero.mpr hs))⁻¹ : ℂˣ)) = 1
  rw [one_mul]
  exact Units.mul_inv (Units.mk0 (s - s₀) (sub_ne_zero.mpr hs))

/-- Non-conjugation-invariant indicator function of the single transposition `swap 0 1` on `S_3`. -/
def swapIndicator (σ : Equiv.Perm (Fin 3)) : ℂ :=
  if σ = Equiv.swap 0 1 then 1 else 0

/-- Pairing `induceChar symmThreeSwapSub 1` with `swapIndicator` via `charSum` evaluates to `1`. -/
theorem charSum_induceChar_swapIndicator :
    charSum (Equiv.Perm (Fin 3))
      (induceChar symmThreeSwapSub (fun _ ↦ (1 : ℂ))) swapIndicator = 1 := by
  have hs_ne : ∀ {σ : Equiv.Perm (Fin 3)}, σ ≠ Equiv.swap 0 1 → swapIndicator σ = 0 :=
    fun hne ↦ by simp [swapIndicator, hne]
  have hs_eq : swapIndicator (Equiv.swap 0 1) = 1 := by simp [swapIndicator]
  unfold charSum
  rw [perm_fin3_sum, hs_ne (by decide), hs_ne (by decide), hs_ne (by decide), hs_eq,
    hs_ne (by decide), hs_ne (by decide)]
  simp only [star_zero, mul_zero, add_zero, zero_add, star_one, mul_one]
  exact induce_swap_on_swap

/-- Sharpness 3 (Failure of Frobenius reciprocity without `IsClassFunc φ` on `S_3`):
`swapIndicator` is not conjugation-invariant, and Frobenius reciprocity fails strictly between
`Equiv.Perm (Fin 3)` (pairing `1/6`) and `symmThreeSwapSub` (pairing `1/2`). -/
theorem symmThree_reciprocity_needs_classFunc :
    ¬ IsClassFunc swapIndicator ∧
      charPairing (Equiv.Perm (Fin 3))
          (induceChar symmThreeSwapSub (fun _ ↦ (1 : ℂ))) swapIndicator ≠
        charPairing symmThreeSwapSub (fun _ ↦ (1 : ℂ))
          (restrictFunc symmThreeSwapSub swapIndicator) := by
  refine ⟨fun hcf ↦ ?_, fun heq ↦ ?_⟩
  · have hval := hcf symmThreeCycle (Equiv.swap 0 1)
    have hconj : symmThreeCycle * Equiv.swap 0 1 * symmThreeCycle⁻¹ ≠ Equiv.swap 0 1 := by decide
    simp [swapIndicator, hconj] at hval
  · have hcardG : (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) = 6 := by
      rw [Fintype.card_perm]
      norm_num
    have hcardH : (Fintype.card symmThreeSwapSub : ℂ) = 2 := by
      rw [← Nat.card_eq_fintype_card, index_symmThreeSwapSub.1]
      norm_num
    have hlhs : (6 : ℂ) * charPairing (Equiv.Perm (Fin 3))
        (induceChar symmThreeSwapSub (fun _ ↦ (1 : ℂ))) swapIndicator = 1 := by
      rw [← hcardG, card_mul_charPairing, charSum_induceChar_swapIndicator]
    have hneq : (1 : symmThreeSwapSub) ≠ ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩ :=
      fun hsame ↦ nomatch congrArg (fun u : symmThreeSwapSub ↦ u.1 0) hsame
    have htwo : (Finset.univ : Finset symmThreeSwapSub) =
        {1, ⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩} :=
      (Finset.eq_univ_of_card _ (by
        rw [← Nat.card_eq_fintype_card, index_symmThreeSwapSub.1, Finset.card_pair hneq])).symm
    have hsub_sum : charSum symmThreeSwapSub (fun _ ↦ (1 : ℂ))
        (restrictFunc symmThreeSwapSub swapIndicator) = 1 := by
      unfold charSum
      rw [htwo, Finset.sum_pair hneq]
      have hs1 : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
      simp [swapIndicator, hs1]
    have hrhs : (2 : ℂ) * charPairing symmThreeSwapSub (fun _ ↦ (1 : ℂ))
        (restrictFunc symmThreeSwapSub swapIndicator) = 1 := by
      rw [← hcardH, card_mul_charPairing, hsub_sum]
    rw [heq] at hlhs
    have hbad : (0 : ℂ) = -2 := by linear_combination hlhs - 3 * hrhs
    norm_num at hbad

end ConcreteRealizationsAndSharpness

end NumberTheory.GaloisRepresentations.BrauerVirtualSum

end
