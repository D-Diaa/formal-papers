/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rank Lower Bounds for Iterated Upper-Triangular Cartier–Manin Polynomial Matrices

This module proves a general, field-independent rank lower bound for `r`-fold products of
upper-triangular `p`-section polynomial matrices on triangular degree domains
`triIdxFinset B n = { (i, j) | j < n ∧ i < (n - j) * B }`, together with the matching monomial
upper bound and zero-vanishing criterion.

The proof proceeds by induction on `r` using four elementary ingredients:
1. A finite-basis leading-monomial cardinality identity (`card_leadSet_eq_finrank`) and
   pivot-intersection lower bound (`card_sdiff_leadSet_le_finrank_map`) for linear maps.
2. One-step pole-weight triangularity (`stepMatrix_lead_mem`) showing that `M_0` produces every
   leading monomial in the monomial image `S_1`.
3. Downward `p ^ (r - 1)`-shift closure of the non-kernel-leading set `P` (`pivots_shift_closed`)
   coming from `X ^ p`-equivariance of `p`-section operators.
4. Chebyshev's inequality for antitone block counts (`mul_sum_le_of_antitone`), Abel summation
   (`sum_sub_mul_eq_sum_range_sum`), and the hockey-stick identity (`sum_choose_hockeyStick`),
   combining step (3) with the inductive rank lower bounds on the smaller triangular domains
   `triIdxFinset B m` (`1 ≤ m ≤ n`).
-/

open scoped Polynomial BigOperators

public section

namespace PaperLib.FunctionField.GroenMatrix

/-! ### 1. Combinatorial identities: hockey-stick, Chebyshev, and Abel summation -/

/-- Hockey-stick identity: `∑ m ∈ range n, choose (m + r + 1) (r + 1) = choose (n + r + 1) (r + 2)`.
-/
theorem sum_choose_hockeyStick (n r : ℕ) :
    ∑ m ∈ Finset.range n, Nat.choose (m + r + 1) (r + 1) = Nat.choose (n + r + 1) (r + 2) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, add_comm]
    have h : n + 1 + r + 1 = (n + r + 1) + 1 := by omega
    rw [h]
    exact (Nat.choose_succ_succ (n + r + 1) (r + 1)).symm

/-- Discrete Chebyshev inequality in `ℕ`: if `f : ℕ → ℕ` is antitone on `[0, M)` and `c ≤ M`, then
`c * ∑ t ∈ range M, f t ≤ M * ∑ t ∈ range c, f t`. -/
theorem mul_sum_le_of_antitone {M c : ℕ} (hc : c ≤ M) {f : ℕ → ℕ}
    (hf : ∀ ⦃a b : ℕ⦄, a ≤ b → b < M → f b ≤ f a) :
    c * ∑ t ∈ Finset.range M, f t ≤ M * ∑ s ∈ Finset.range c, f s := by
  have hsplit : ∑ t ∈ Finset.range M, f t =
      ∑ t ∈ Finset.range c, f t + ∑ t ∈ Finset.Ico c M, f t := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
    congr 1
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hMsplit : M = c + (M - c) := by omega
  rw [hsplit, mul_add]
  conv_rhs => rw [hMsplit, add_mul]
  refine Nat.add_le_add_left ?_ _
  have hcross : c * ∑ t ∈ Finset.Ico c M, f t ≤ (M - c) * ∑ s ∈ Finset.range c, f s := by
    have hlhs : c * ∑ t ∈ Finset.Ico c M, f t =
        ∑ _s ∈ Finset.range c, ∑ t ∈ Finset.Ico c M, f t := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hrhs : (M - c) * ∑ s ∈ Finset.range c, f s =
        ∑ s ∈ Finset.range c, ∑ _t ∈ Finset.Ico c M, f s := by
      rw [Finset.sum_comm, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun s hs ↦ Finset.sum_le_sum fun t ht ↦ ?_
    simp only [Finset.mem_range] at hs
    simp only [Finset.mem_Ico] at ht
    exact hf (by omega) ht.2
  exact hcross

/-- Abel summation identity in `ℕ`:
`∑ j ∈ range n, (n - j) * T j = ∑ m ∈ range n, ∑ j ∈ range (m + 1), T j`. -/
theorem sum_sub_mul_eq_sum_range_sum (n : ℕ) (T : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, (n - j) * T j =
      ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1), T j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have h1 : ∑ j ∈ Finset.range n, (n + 1 - j) * T j =
        ∑ j ∈ Finset.range n, (n - j) * T j + ∑ j ∈ Finset.range n, T j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, add_mul, one_mul]
    rw [h1, Finset.sum_range_succ, Nat.add_sub_cancel_left, one_mul]
    ring

/-! ### 2. Leading-monomial cardinality and pivot-intersection lower bound -/

section LeadingMonomial

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι]

/-- The set of `w`-leading indices of nonzero vectors in a subspace `U ≤ (ι → k)`, where
`w : ι → ℕ` is an injective weight function. -/
noncomputable def leadSet (w : ι → ℕ) (U : Submodule k (ι → k)) : Finset ι := by
  classical
  exact Finset.univ.filter fun i ↦
    ∃ v ∈ U, v i ≠ 0 ∧ ∀ j, w i < w j → v j = 0

lemma mem_leadSet_iff (w : ι → ℕ) (U : Submodule k (ι → k)) (i : ι) :
    i ∈ leadSet w U ↔ ∃ v ∈ U, v i ≠ 0 ∧ ∀ j, w i < w j → v j = 0 := by
  classical
  simp [leadSet]

lemma leadSet_mono (w : ι → ℕ) {U V : Submodule k (ι → k)} (hUV : U ≤ V) :
    leadSet w U ⊆ leadSet w V := by
  intro i hi
  rw [mem_leadSet_iff] at hi ⊢
  obtain ⟨v, hv, hne, hmax⟩ := hi
  exact ⟨v, hUV hv, hne, hmax⟩

/-- For any injective weight `w : ι → ℕ`, the number of `w`-leading indices of a subspace
`U ≤ (ι → k)` equals `Module.finrank k U`. -/
theorem card_leadSet_eq_finrank {w : ι → ℕ} (hw : Function.Injective w)
    (U : Submodule k (ι → k)) :
    (leadSet w U).card = Module.finrank k U := by
  classical
  let S := leadSet w U
  have hex : ∀ x : S, ∃ v ∈ U, v x.1 ≠ 0 ∧ ∀ j, w x.1 < w j → v j = 0 :=
    fun x ↦ (mem_leadSet_iff w U x.1).mp x.2
  choose vec hvec_mem hvec_ne hvec_max using hex
  let u : S → U := fun x ↦ ⟨vec x, hvec_mem x⟩
  have hu_li : LinearIndependent k u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hnot
    obtain ⟨x₀, hx₀⟩ := hnot
    let supp : Finset S := Finset.univ.filter fun x ↦ c x ≠ 0
    have hsupp_ne : supp.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    obtain ⟨xmax, hxmax_mem, hxmax_le⟩ := supp.exists_max_image (fun x : S ↦ w x.1) hsupp_ne
    have hval : (∑ x : S, c x • vec x) xmax.1 = 0 := by
      have h0 : (∑ x : S, c x • u x).1 xmax.1 = 0 := by rw [hc]; rfl
      simpa [u, Submodule.coe_sum, Submodule.coe_smul] using h0
    rw [Finset.sum_apply, Finset.sum_eq_single xmax] at hval
    · rw [Pi.smul_apply, smul_eq_mul] at hval
      exact (Finset.mem_filter.mp hxmax_mem).2
        ((mul_eq_zero.mp hval).resolve_right (hvec_ne xmax))
    · intro x _ hne
      rw [Pi.smul_apply, smul_eq_mul]
      by_cases hcx : c x = 0
      · rw [hcx, zero_mul]
      · have hx_mem : x ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩
        have hle : w x.1 ≤ w xmax.1 := hxmax_le x hx_mem
        have hne_w : w x.1 ≠ w xmax.1 := fun heq ↦ hne (Subtype.ext (hw heq))
        rw [hvec_max x xmax.1 (lt_of_le_of_ne hle hne_w), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ xmax)).elim
  have hu_span : Submodule.span k (Set.range u) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    -- Strong induction on the maximum `w`-weight of nonzero coordinates of `v.1`
    have hmain : ∀ m : ℕ, ∀ v : U, (∀ j, m ≤ w j → v.1 j = 0) →
        v ∈ Submodule.span k (Set.range u) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hv
        by_cases hv0 : v = 0
        · rw [hv0]; exact Submodule.zero_mem _
        · have hsupp_ne : (Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0).Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hv0
            ext j
            by_contra hj
            have : j ∈ Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [hempty] at this
            exact Finset.notMem_empty j this
          obtain ⟨jmax, hjmax_mem, hjmax_le⟩ :=
            (Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0).exists_max_image w hsupp_ne
          have hjmax_ne : v.1 jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
          have hjmax_lt : w jmax < m := by
            by_contra hge
            push Not at hge
            exact hjmax_ne (hv jmax hge)
          have hjmax_max : ∀ j, w jmax < w j → v.1 j = 0 := by
            intro j hlt
            by_contra hjne
            have hj_mem : j ∈ Finset.univ.filter fun j : ι ↦ v.1 j ≠ 0 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne⟩
            exact absurd hlt (not_lt.mpr (hjmax_le j hj_mem))
          have hjmax_lead : jmax ∈ S :=
            (mem_leadSet_iff w U jmax).mpr ⟨v.1, v.2, hjmax_ne, hjmax_max⟩
          let x : S := ⟨jmax, hjmax_lead⟩
          let c : k := v.1 jmax / vec x jmax
          let v' : U := v - c • u x
          have hv'_bound : ∀ j, w jmax ≤ w j → v'.1 j = 0 := by
            intro j hge
            change v.1 j - c * vec x j = 0
            by_cases heq : j = jmax
            · subst heq
              dsimp only [c]
              rw [div_mul_cancel₀ _ (hvec_ne x), sub_self]
            · have hlt : w jmax < w j := lt_of_le_of_ne hge (fun h ↦ heq (hw h).symm)
              rw [hjmax_max j hlt, hvec_max x j hlt, mul_zero, sub_zero]
          have hv'_mem : v' ∈ Submodule.span k (Set.range u) := ih (w jmax) hjmax_lt v' hv'_bound
          have hv_eq : v = v' + c • u x := by simp [v']
          rw [hv_eq]
          exact Submodule.add_mem _ hv'_mem
            (Submodule.smul_mem _ c (Submodule.subset_span ⟨x, rfl⟩))
    let M := (Finset.univ.sup w) + 1
    exact hmain M v (fun j hge ↦ by
      have hle : w j ≤ Finset.univ.sup w := Finset.le_sup (Finset.mem_univ j)
      omega)
  let b : Module.Basis S k U := Module.Basis.mk hu_li (le_of_eq hu_span.symm)
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

/-- **Pivot-Intersection Lower Bound**: for any linear map `f : (ι → k) →ₗ[k] W`, any subspace
`V₁ ≤ (ι → k)`, and any injective weight `w : ι → ℕ`,
`(leadSet w V₁ \ leadSet w (LinearMap.ker f)).card ≤ Module.finrank k (V₁.map f)`. -/
theorem card_sdiff_leadSet_le_finrank_map [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module k W]
    {w : ι → ℕ} (hw : Function.Injective w) (f : (ι → k) →ₗ[k] W) (V₁ : Submodule k (ι → k)) :
    (leadSet w V₁ \ leadSet w (LinearMap.ker f)).card ≤ Module.finrank k (V₁.map f) := by
  have h1 : (leadSet w V₁ \ leadSet w (LinearMap.ker f)).card +
      (leadSet w V₁ ∩ leadSet w (LinearMap.ker f)).card = (leadSet w V₁).card :=
    Finset.card_sdiff_add_card_inter _ _
  have hsub : leadSet w (V₁ ⊓ LinearMap.ker f) ⊆ leadSet w V₁ ∩ leadSet w (LinearMap.ker f) :=
    Finset.subset_inter (leadSet_mono w inf_le_left) (leadSet_mono w inf_le_right)
  have hcard_inter : (leadSet w (V₁ ⊓ LinearMap.ker f)).card ≤
      (leadSet w V₁ ∩ leadSet w (LinearMap.ker f)).card := Finset.card_le_card hsub
  rw [card_leadSet_eq_finrank hw V₁] at h1
  rw [card_leadSet_eq_finrank hw (V₁ ⊓ LinearMap.ker f)] at hcard_inter
  have hrn := LinearMap.finrank_range_add_finrank_ker (f.domRestrict V₁)
  have hrange_eq : LinearMap.range (f.domRestrict V₁) = V₁.map f := by
    ext y
    simp [Submodule.mem_map]
  have hrange : Module.finrank k (LinearMap.range (f.domRestrict V₁)) =
      Module.finrank k (V₁.map f) := by
    rw [hrange_eq]
  have hker : Module.finrank k (LinearMap.ker (f.domRestrict V₁)) =
      Module.finrank k ↥(V₁ ⊓ LinearMap.ker f) := by
    let e : ↥(LinearMap.ker (f.domRestrict V₁)) ≃ₗ[k] ↥(V₁ ⊓ LinearMap.ker f) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  rw [hrange, hker] at hrn
  omega

end LeadingMonomial

/-! ### 3. Triangular index sets and polynomial `p`-section step matrices -/

/-- Triangular degree index set `{ (i, j) | j < n ∧ i < (n - j) * B }`. -/
def triIdxFinset (B n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n * B) ×ˢ Finset.range n).filter fun ij ↦ ij.1 < (n - ij.2) * B

lemma mem_triIdxFinset_iff {B n : ℕ} {ij : ℕ × ℕ} :
    ij ∈ triIdxFinset B n ↔ ij.2 < n ∧ ij.1 < (n - ij.2) * B := by
  simp only [triIdxFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hj⟩, hlt⟩; exact ⟨hj, hlt⟩
  · rintro ⟨hj, hlt⟩
    refine ⟨⟨lt_of_lt_of_le hlt (Nat.mul_le_mul_right B (Nat.sub_le n ij.2)), hj⟩, hlt⟩

lemma triIdxFinset_mono {B m n : ℕ} (hmn : m ≤ n) : triIdxFinset B m ⊆ triIdxFinset B n := by
  intro ij hij
  rw [mem_triIdxFinset_iff] at hij ⊢
  refine ⟨lt_of_lt_of_le hij.1 hmn, lt_of_lt_of_le hij.2 ?_⟩
  exact Nat.mul_le_mul_right B (Nat.sub_le_sub_right hmn ij.2)

/-- Pole weight `p * i + j * (p * B + 1) = p * (i + j * B) + j` on `triIdxFinset B n`. -/
def triWeight (p B : ℕ) (ij : ℕ × ℕ) : ℕ :=
  p * ij.1 + ij.2 * (p * B + 1)

lemma triWeight_eq (p B : ℕ) (ij : ℕ × ℕ) :
    triWeight p B ij = p * (ij.1 + ij.2 * B) + ij.2 := by
  unfold triWeight; ring

lemma triWeight_injective {p B n : ℕ} (hnp : n ≤ p) :
    Function.Injective (fun x : triIdxFinset B n ↦ triWeight p B x.1) := by
  intro x y hxy
  dsimp only at hxy
  have hx : x.1.2 < p := lt_of_lt_of_le (mem_triIdxFinset_iff.mp x.2).1 hnp
  have hy : y.1.2 < p := lt_of_lt_of_le (mem_triIdxFinset_iff.mp y.2).1 hnp
  rw [triWeight_eq, triWeight_eq] at hxy
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hx
  have hmod : x.1.2 = y.1.2 := by
    have h1 := congr_arg (· % p) hxy
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1
    exact h1
  have hdiv : x.1.1 + x.1.2 * B = y.1.1 + y.1.2 * B := by
    have h1 := congr_arg (· / p) hxy
    simp only [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, add_zero] at h1
    exact h1
  have hi : x.1.1 = y.1.1 := by rw [hmod] at hdiv; omega
  exact Subtype.ext (Prod.ext hi hmod)

lemma add_mul_le_of_triWeight_le {p B n : ℕ} (hnp : n ≤ p)
    {x y : triIdxFinset B n} (hle : triWeight p B x.1 ≤ triWeight p B y.1) :
    x.1.1 + x.1.2 * B ≤ y.1.1 + y.1.2 * B := by
  have hx : x.1.2 < p := lt_of_lt_of_le (mem_triIdxFinset_iff.mp x.2).1 hnp
  have hy : y.1.2 < p := lt_of_lt_of_le (mem_triIdxFinset_iff.mp y.2).1 hnp
  rw [triWeight_eq, triWeight_eq] at hle
  have hp_pos : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hx
  have hdiv := Nat.div_le_div_right (c := p) hle
  simp only [Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, add_zero] at hdiv
  exact hdiv

/-- Predicate for a valid upper-triangular polynomial matrix family `A : ℕ → ℕ → k[X]` of step
degree `D`: for `τ ≤ j < n`, `A τ j` has degree exactly `(j - τ) * D` with nonzero leading
coefficient. -/
def HasStepPolyDegree {k : Type*} [Semiring k] (D n : ℕ) (A : ℕ → ℕ → k[X]) : Prop :=
  ∀ τ j, τ ≤ j → j < n →
    (A τ j).coeff ((j - τ) * D) ≠ 0 ∧ ∀ m, (j - τ) * D < m → (A τ j).coeff m = 0

lemma hasStepPolyDegree_iff {k : Type*} [Semiring k] {D n : ℕ} {A : ℕ → ℕ → k[X]} :
    HasStepPolyDegree D n A ↔
      ∀ τ j, τ ≤ j → j < n →
        (A τ j).coeff ((j - τ) * D) ≠ 0 ∧ ∀ m, (j - τ) * D < m → (A τ j).coeff m = 0 := by
  rfl

lemma HasStepPolyDegree.mono {k : Type*} [Semiring k] {D m n : ℕ} (hmn : m ≤ n)
    {A : ℕ → ℕ → k[X]} (hA : HasStepPolyDegree D n A) : HasStepPolyDegree D m A :=
  fun τ j hτj hjm ↦ hA τ j hτj (lt_of_lt_of_le hjm hmn)

/-- Single-step `p`-section matrix on `triIdxFinset B n` induced by `A : ℕ → ℕ → k[X]`. -/
def stepMatrix {k : Type*} [Semiring k] (p B n : ℕ) (A : ℕ → ℕ → k[X]) :
    Matrix (triIdxFinset B n) (triIdxFinset B n) k :=
  Matrix.of fun uτ ij ↦
    if uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1) then
      (A uτ.1.2 ij.1.2).coeff (p * (uτ.1.1 + 1) - 1 - ij.1.1)
    else 0

lemma stepMatrix_apply {k : Type*} [Semiring k] (p B n : ℕ) (A : ℕ → ℕ → k[X])
    (uτ ij : triIdxFinset B n) :
    stepMatrix p B n A uτ ij =
      if uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1) then
        (A uτ.1.2 ij.1.2).coeff (p * (uτ.1.1 + 1) - 1 - ij.1.1)
      else 0 := by rfl

/-- Product of `r` step matrices `stepMatrix p B n (As 0) * ... * stepMatrix p B n (As (r - 1))`.
Note that `As (r - 1)` acts first (on the right) and `As 0` acts last (on the left). -/
def prodStepMatrix {k : Type*} [Semiring k] (p B n : ℕ) :
    ∀ r : ℕ, (Fin r → ℕ → ℕ → k[X]) → Matrix (triIdxFinset B n) (triIdxFinset B n) k
  | 0, _ => 1
  | r + 1, As => stepMatrix p B n (As 0) * prodStepMatrix p B n r (fun s ↦ As s.succ)

@[simp]
lemma prodStepMatrix_zero {k : Type*} [Semiring k] (p B n : ℕ)
    (As : Fin 0 → ℕ → ℕ → k[X]) :
    prodStepMatrix p B n 0 As = 1 := by rfl

lemma prodStepMatrix_succ {k : Type*} [Semiring k] (p B n : ℕ)
    (r : ℕ) (As : Fin (r + 1) → ℕ → ℕ → k[X]) :
    prodStepMatrix p B n (r + 1) As =
      stepMatrix p B n (As 0) * prodStepMatrix p B n r (fun s ↦ As s.succ) := by rfl

lemma prodStepMatrix_succ_right {k : Type*} [Semiring k] (p B n : ℕ) :
    ∀ (r : ℕ) (As : Fin (r + 1) → ℕ → ℕ → k[X]),
      prodStepMatrix p B n (r + 1) As =
        prodStepMatrix p B n r (fun s ↦ As s.castSucc) * stepMatrix p B n (As (Fin.last r))
  | 0, As => by simp [prodStepMatrix]
  | r + 1, As => by
    change stepMatrix p B n (As 0) * prodStepMatrix p B n (r + 1) (fun s ↦ As s.succ) =
      (stepMatrix p B n (As 0) * prodStepMatrix p B n r (fun s ↦ As s.succ.castSucc)) *
        stepMatrix p B n (As (Fin.last (r + 1)))
    rw [prodStepMatrix_succ_right p B n r (fun s ↦ As s.succ), Matrix.mul_assoc]
    rfl

/-! ### 4. Support preservation, restriction to smaller triangles, and shift equivariance -/

/-- Support-extension / restriction for `m ≤ n`: embedding `(triIdxFinset B m → k)` into
`(triIdxFinset B n → k)` by zero-padding. -/
def padTriVec {k : Type*} [Zero k] {B m n : ℕ}
    (v : triIdxFinset B m → k) : triIdxFinset B n → k :=
  fun x ↦ if hx : x.1 ∈ triIdxFinset B m then v ⟨x.1, hx⟩ else 0

/-- Restriction of a vector on `triIdxFinset B n` to `triIdxFinset B m`. -/
def restrictTriVec {k : Type*} {B m n : ℕ} (hmn : m ≤ n)
    (v : triIdxFinset B n → k) : triIdxFinset B m → k :=
  fun x ↦ v ⟨x.1, triIdxFinset_mono hmn x.2⟩

private lemma stepMatrix_entry_zero_of_outside_sub {k : Type*} [Semiring k]
    {p B m n : ℕ} (hp2 : 2 ≤ p) (hB1 : 1 ≤ B) (hmn : m ≤ n) (hnp : n ≤ p)
    {A : ℕ → ℕ → k[X]} (hA : HasStepPolyDegree (p * B + 1) n A)
    {uτ ij : triIdxFinset B n} (hij : ij.1 ∈ triIdxFinset B m)
    (huτ : uτ.1 ∉ triIdxFinset B m) :
    stepMatrix p B n A uτ ij = 0 := by
  simp only [stepMatrix, Matrix.of_apply]
  split_ifs with hcond
  · obtain ⟨hτ_le, hi_le⟩ := hcond
    have hij_m := mem_triIdxFinset_iff.mp hij
    have hτ_lt_m : uτ.1.2 < m := lt_of_le_of_lt hτ_le hij_m.1
    have hu_ge : (m - uτ.1.2) * B ≤ uτ.1.1 := by
      by_contra hlt
      push Not at hlt
      exact huτ (mem_triIdxFinset_iff.mpr ⟨hτ_lt_m, hlt⟩)
    refine (hA uτ.1.2 ij.1.2 hτ_le (lt_of_lt_of_le hij_m.1 hmn)).2 _ ?_
    have h1 : (ij.1.2 - uτ.1.2) * B + (m - ij.1.2) * B = (m - uτ.1.2) * B := by
      rw [← add_mul]; congr 1; omega
    have hjt_lt : ij.1.2 - uτ.1.2 < p := by omega
    have hmul2 : p * ((m - uτ.1.2) * B) =
        (ij.1.2 - uτ.1.2) * (p * B) + p * ((m - ij.1.2) * B) := by
      rw [← h1, mul_add]; ring
    have hmul3 : p * ((m - uτ.1.2) * B) ≤ p * uτ.1.1 := Nat.mul_le_mul_left p hu_ge
    have hmul4 : (ij.1.2 - uτ.1.2) * (p * B + 1) =
        (ij.1.2 - uτ.1.2) * (p * B) + (ij.1.2 - uτ.1.2) := by ring
    have hp_mul : p * (uτ.1.1 + 1) = p * uτ.1.1 + p := by ring
    have hpm : (m - ij.1.2) * B ≤ p * ((m - ij.1.2) * B) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have hB_pos : 0 < B := hB1
    omega
  · rfl

private lemma stepMatrix_mulVec_pad {k : Type*} [Semiring k]
    {p B m n : ℕ} (hp2 : 2 ≤ p) (hB1 : 1 ≤ B) (hmn : m ≤ n) (hnp : n ≤ p)
    {A : ℕ → ℕ → k[X]} (hA : HasStepPolyDegree (p * B + 1) n A)
    (v : triIdxFinset B m → k) :
    (stepMatrix p B n A).mulVec (padTriVec v) =
      padTriVec ((stepMatrix p B m A).mulVec v) := by
  ext uτ
  simp only [Matrix.mulVec, dotProduct, padTriVec]
  by_cases huτ : uτ.1 ∈ triIdxFinset B m
  · simp only [huτ, ↓reduceDIte]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij : triIdxFinset B n ↦
      ij.1 ∈ triIdxFinset B m)]
    have hzero : ∑ ij ∈ Finset.univ.filter (fun ij : triIdxFinset B n ↦
        ¬ ij.1 ∈ triIdxFinset B m),
        stepMatrix p B n A uτ ij *
          (if h : ij.1 ∈ triIdxFinset B m then v ⟨ij.1, h⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun ij hij ↦ by
        have hnot : ij.1 ∉ triIdxFinset B m := (Finset.mem_filter.mp hij).2
        simp [hnot]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun ij hij ↦ ⟨ij.1, (Finset.mem_filter.mp hij).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Subtype.ext (congr_arg (fun x : triIdxFinset B m ↦ x.1) h))
      (fun y _ ↦ ⟨⟨y.1, triIdxFinset_mono hmn y.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun ij hij ↦ by
        have hmem : ij.1 ∈ triIdxFinset B m := (Finset.mem_filter.mp hij).2
        simp only [hmem, ↓reduceDIte, stepMatrix, Matrix.of_apply])
  · simp only [huτ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    by_cases hij : ij.1 ∈ triIdxFinset B m
    · rw [stepMatrix_entry_zero_of_outside_sub hp2 hB1 hmn hnp hA hij huτ, zero_mul]
    · simp [hij]

private lemma prodStepMatrix_mulVec_pad {k : Type*} [Semiring k]
    {p B m n : ℕ} (hp2 : 2 ≤ p) (hB1 : 1 ≤ B) (hmn : m ≤ n) (hnp : n ≤ p) :
    ∀ (r : ℕ) (As : Fin r → ℕ → ℕ → k[X]),
      (∀ s, HasStepPolyDegree (p * B + 1) n (As s)) →
      ∀ v : triIdxFinset B m → k,
        (prodStepMatrix p B n r As).mulVec (padTriVec v) =
          padTriVec ((prodStepMatrix p B m r As).mulVec v)
  | 0, _, _, v => by simp [prodStepMatrix]
  | r + 1, As, hAs, v => by
    simp only [prodStepMatrix]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [prodStepMatrix_mulVec_pad hp2 hB1 hmn hnp r (fun s ↦ As s.succ) (fun s ↦ hAs s.succ) v,
      stepMatrix_mulVec_pad hp2 hB1 hmn hnp (hAs 0)]

/-- Upward coordinate shift by `q` on `triIdxFinset B n`: `(shiftTriVec q v)(i, j) = v(i - q, j)`
for `q ≤ i`, and `0` for `i < q`. -/
def shiftTriVec {k : Type*} [Zero k] {B n : ℕ} (q : ℕ)
    (v : triIdxFinset B n → k) : triIdxFinset B n → k :=
  fun x ↦ if h : q ≤ x.1.1 then
    v ⟨(x.1.1 - q, x.1.2), by
      rw [mem_triIdxFinset_iff]
      have hx := mem_triIdxFinset_iff.mp x.2
      exact ⟨hx.1, lt_of_le_of_lt (Nat.sub_le _ _) hx.2⟩⟩
  else 0

private lemma stepMatrix_mulVec_shift {k : Type*} [Semiring k]
    {p B n q : ℕ} {A : ℕ → ℕ → k[X]} {v : triIdxFinset B n → k}
    (hv : ∀ ij : triIdxFinset B n, v ij ≠ 0 → ij.1.1 + p * q < (n - ij.1.2) * B) :
    (stepMatrix p B n A).mulVec (shiftTriVec (p * q) v) =
      shiftTriVec q ((stepMatrix p B n A).mulVec v) := by
  ext uτ
  simp only [Matrix.mulVec, dotProduct]
  by_cases hu : q ≤ uτ.1.1
  · have hrhs : shiftTriVec q ((stepMatrix p B n A).mulVec v) uτ =
        ∑ ij, stepMatrix p B n A ⟨(uτ.1.1 - q, uτ.1.2), by
          rw [mem_triIdxFinset_iff]
          have h := mem_triIdxFinset_iff.mp uτ.2
          exact ⟨h.1, lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩⟩ ij * v ij := by
      simp only [shiftTriVec, hu, ↓reduceDIte, Matrix.mulVec, dotProduct]
    rw [hrhs]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ij : triIdxFinset B n ↦ p * q ≤ ij.1.1)]
    have hzero_l : ∑ ij ∈ Finset.univ.filter (fun ij : triIdxFinset B n ↦ ¬ p * q ≤ ij.1.1),
        stepMatrix p B n A uτ ij * shiftTriVec (p * q) v ij = 0 :=
      Finset.sum_eq_zero fun ij hij ↦ by
        have hnot : ¬ p * q ≤ ij.1.1 := (Finset.mem_filter.mp hij).2
        simp [shiftTriVec, hnot]
    rw [hzero_l, add_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ij : triIdxFinset B n ↦ ij.1.1 + p * q < (n - ij.1.2) * B)]
    have hzero_r : ∑ ij ∈ Finset.univ.filter
        (fun ij : triIdxFinset B n ↦ ¬ ij.1.1 + p * q < (n - ij.1.2) * B),
        stepMatrix p B n A ⟨(uτ.1.1 - q, uτ.1.2), by
          rw [mem_triIdxFinset_iff]
          have h := mem_triIdxFinset_iff.mp uτ.2
          exact ⟨h.1, lt_of_le_of_lt (Nat.sub_le _ _) h.2⟩⟩ ij * v ij = 0 :=
      Finset.sum_eq_zero fun ij hij ↦ by
        have hnot : ¬ ij.1.1 + p * q < (n - ij.1.2) * B := (Finset.mem_filter.mp hij).2
        have hv0 : v ij = 0 := by_contra fun hne ↦ hnot (hv ij hne)
        rw [hv0, mul_zero]
    rw [hzero_r, add_zero]
    refine Finset.sum_bij
      (fun ij hij ↦ ⟨(ij.1.1 - p * q, ij.1.2), by
        have hmem := mem_triIdxFinset_iff.mp ij.2
        exact mem_triIdxFinset_iff.mpr ⟨hmem.1, lt_of_le_of_lt (Nat.sub_le _ _) hmem.2⟩⟩)
      (fun ij hij ↦ by
        have hge : p * q ≤ ij.1.1 := (Finset.mem_filter.mp hij).2
        have hmem := mem_triIdxFinset_iff.mp ij.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        omega)
      (fun ij1 hij1 ij2 hij2 heq ↦ by
        have hge1 : p * q ≤ ij1.1.1 := (Finset.mem_filter.mp hij1).2
        have hge2 : p * q ≤ ij2.1.1 := (Finset.mem_filter.mp hij2).2
        have h1 : ij1.1.1 - p * q = ij2.1.1 - p * q := congr_arg (fun x ↦ x.1.1) heq
        have h2 : ij1.1.2 = ij2.1.2 := congr_arg (fun x ↦ x.1.2) heq
        exact Subtype.ext (Prod.ext (by omega) h2))
      (fun y hy ↦ by
        have hlt : y.1.1 + p * q < (n - y.1.2) * B := (Finset.mem_filter.mp hy).2
        have hym := mem_triIdxFinset_iff.mp y.2
        refine ⟨⟨(y.1.1 + p * q, y.1.2), mem_triIdxFinset_iff.mpr ⟨hym.1, hlt⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left _ _⟩, ?_⟩
        exact Subtype.ext (Prod.ext (Nat.add_sub_cancel _ _) rfl))
      (fun ij hij ↦ by
        have hge : p * q ≤ ij.1.1 := (Finset.mem_filter.mp hij).2
        simp only [shiftTriVec, hge, ↓reduceDIte, stepMatrix, Matrix.of_apply]
        congr 1
        have hiff : (uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1)) ↔
            (uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 - p * q + 1 ≤ p * (uτ.1.1 - q + 1)) := by
          have h1 : p * (uτ.1.1 - q + 1) + p * q = p * (uτ.1.1 + 1) := by
            rw [← mul_add]; congr 1; omega
          omega
        by_cases hcond : uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1)
        · have hcond' : uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 - p * q + 1 ≤ p * (uτ.1.1 - q + 1) :=
            hiff.mp hcond
          rw [ite_eq_left hcond, ite_eq_left hcond']
          congr 1
          have h1 : p * (uτ.1.1 - q + 1) + p * q = p * (uτ.1.1 + 1) := by
            rw [← mul_add]; congr 1; omega
          omega
        · have hcond' : ¬ (uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 - p * q + 1 ≤ p * (uτ.1.1 - q + 1)) :=
            mt hiff.mpr hcond
          rw [ite_eq_right hcond, ite_eq_right hcond'])
  · simp only [shiftTriVec, hu, ↓reduceDIte]
    refine Finset.sum_eq_zero fun ij _ ↦ ?_
    by_cases hge : p * q ≤ ij.1.1
    · simp only [hge, ↓reduceDIte, stepMatrix, Matrix.of_apply]
      have hnot : ¬ (uτ.1.2 ≤ ij.1.2 ∧ ij.1.1 + 1 ≤ p * (uτ.1.1 + 1)) := by
        intro ⟨_, hle⟩
        have : uτ.1.1 + 1 ≤ q := by omega
        have : p * (uτ.1.1 + 1) ≤ p * q := Nat.mul_le_mul_left p this
        omega
      rw [ite_eq_right hnot, zero_mul]
    · simp [hge]

private lemma stepMatrix_mulVec_support_shift {k : Type*} [Semiring k]
    {p B n q : ℕ} (hp2 : 2 ≤ p) (hB2 : 2 ≤ B) (hnp : n ≤ p)
    {A : ℕ → ℕ → k[X]} (hA : HasStepPolyDegree (p * B + 1) n A)
    {v : triIdxFinset B n → k}
    (hv : ∀ ij : triIdxFinset B n, v ij ≠ 0 → ij.1.1 + p * q < (n - ij.1.2) * B)
    (uτ : triIdxFinset B n) (hne : (stepMatrix p B n A).mulVec v uτ ≠ 0) :
    uτ.1.1 + q < (n - uτ.1.2) * B := by
  simp only [Matrix.mulVec, dotProduct] at hne
  obtain ⟨ij, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hMne : stepMatrix p B n A uτ ij ≠ 0 := left_ne_zero_of_mul hterm
  have hvne : v ij ≠ 0 := right_ne_zero_of_mul hterm
  have hij_lt := hv ij hvne
  simp only [stepMatrix, Matrix.of_apply] at hMne
  split_ifs at hMne with hcond
  · obtain ⟨hτ_le, hi_le⟩ := hcond
    have hij_m := mem_triIdxFinset_iff.mp ij.2
    have hdeg_le : p * (uτ.1.1 + 1) - 1 - ij.1.1 ≤ (ij.1.2 - uτ.1.2) * (p * B + 1) := by
      by_contra hgt
      push Not at hgt
      exact hMne ((hA uτ.1.2 ij.1.2 hτ_le hij_m.1).2 _ hgt)
    have h1 : (ij.1.2 - uτ.1.2) * B + (n - ij.1.2) * B = (n - uτ.1.2) * B := by
      rw [← add_mul]; congr 1; omega
    have hnj_pos : 1 ≤ n - ij.1.2 := by omega
    have hjt_lt : ij.1.2 - uτ.1.2 < p := by omega
    have hmul : (ij.1.2 - uτ.1.2) * (p * B + 1) =
        (ij.1.2 - uτ.1.2) * (p * B) + (ij.1.2 - uτ.1.2) := by ring
    have hmul2 : p * ((n - uτ.1.2) * B) =
        (ij.1.2 - uτ.1.2) * (p * B) + p * ((n - ij.1.2) * B) := by
      rw [← h1, mul_add]; ring
    have hgap : (n - ij.1.2) * B + (ij.1.2 - uτ.1.2) < p * ((n - ij.1.2) * B) := by
      have hB_le : (n - ij.1.2) * B ≥ B := Nat.le_mul_of_pos_left B hnj_pos
      have hmul_p : (p - 1) * ((n - ij.1.2) * B) + 1 * ((n - ij.1.2) * B) =
          p * ((n - ij.1.2) * B) := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hge1 : (p - 1) * ((n - ij.1.2) * B) ≥ (p - 1) * B :=
        Nat.mul_le_mul_left (p - 1) hB_le
      have hge2 : (p - 1) * B ≥ (p - 1) * 2 := Nat.mul_le_mul_left (p - 1) hB2
      omega
    have hpuq : p * (uτ.1.1 + q + 1) = p * (uτ.1.1 + 1) + p * q := by ring
    have hbound : p * (uτ.1.1 + q + 1) ≤ p * ((n - uτ.1.2) * B) := by omega
    have hp_pos : 0 < p := by omega
    have := Nat.le_of_mul_le_mul_left hbound hp_pos
    omega
  · exact absurd rfl hMne

private lemma prodStepMatrix_mulVec_shift {k : Type*} [Semiring k]
    {p B n : ℕ} (hp2 : 2 ≤ p) (hB2 : 2 ≤ B) (hnp : n ≤ p) :
    ∀ (s : ℕ) (As : Fin s → ℕ → ℕ → k[X]),
      (∀ t, HasStepPolyDegree (p * B + 1) n (As t)) →
      ∀ v : triIdxFinset B n → k,
        (∀ ij : triIdxFinset B n, v ij ≠ 0 → ij.1.1 + p ^ s < (n - ij.1.2) * B) →
        (prodStepMatrix p B n s As).mulVec (shiftTriVec (p ^ s) v) =
          shiftTriVec 1 ((prodStepMatrix p B n s As).mulVec v)
  | 0, _, _, v, _ => by simp [prodStepMatrix]
  | s + 1, As, hAs, v, hv => by
    rw [prodStepMatrix_succ_right, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hpow : p ^ (s + 1) = p * p ^ s := by rw [pow_succ']
    rw [hpow] at hv ⊢
    rw [stepMatrix_mulVec_shift hv]
    exact prodStepMatrix_mulVec_shift hp2 hB2 hnp s (fun t ↦ As t.castSucc)
      (fun t ↦ hAs t.castSucc) _ (stepMatrix_mulVec_support_shift hp2 hB2 hnp (hAs (Fin.last s)) hv)

/-! ### 5. One-step pole-weight leading-monomial image -/

private lemma stepMatrix_lead_mem {k : Type*} [Field k]
    {p B n k0 q' : ℕ} (_hp2 : 2 ≤ p) (hnp : n ≤ p) (_hq' : 0 < q')
    (hB : B = p * k0 * q')
    {A : ℕ → ℕ → k[X]} (hA : HasStepPolyDegree (p * B + 1) n A)
    {τ a0 t a : ℕ} (ha0 : a0 < n - τ) (ht : t < (n - (τ + a0)) * k0) (ha : a < q') :
    let u := a0 * B + t * q' + a
    have huτ : (u, τ) ∈ triIdxFinset B n := by
      rw [mem_triIdxFinset_iff]
      refine ⟨by omega, ?_⟩
      have h1 : t * q' + a < (n - (τ + a0)) * k0 * q' := by
        have hle : t + 1 ≤ (n - (τ + a0)) * k0 := ht
        have := Nat.mul_le_mul_right q' hle
        rw [add_mul, one_mul] at this
        omega
      have h2 : (n - (τ + a0)) * k0 * q' ≤ B := by
        rw [hB]
        exact Nat.mul_le_mul_right q' (Nat.mul_le_mul_right k0 (by omega))
      have h4 : (a0 + 1) * B ≤ (n - τ) * B := Nat.mul_le_mul_right B (by omega)
      have hu_lt : u < (a0 + 1) * B := by dsimp only [u]; linarith
      exact lt_of_lt_of_le hu_lt h4
    (⟨(u, τ), huτ⟩ : triIdxFinset B n) ∈
      leadSet (fun x : triIdxFinset B n ↦ triWeight p B x.1)
        (LinearMap.range (stepMatrix p B n A).mulVecLin) := by
  intro u huτ
  rw [mem_leadSet_iff]
  set j := τ + a0
  set m' := t * q' + a
  set i := p * m' + (p - 1 - a0)
  have hj_lt : j < n := by omega
  have ha0_lt_p : a0 < p := by omega
  have hm'_lt : m' < (n - j) * k0 * q' := by
    have hle : t + 1 ≤ (n - j) * k0 := ht
    have := Nat.mul_le_mul_right q' hle
    rw [add_mul, one_mul] at this
    omega
  have hi_lt : i < (n - j) * B := by
    have h1 : (n - j) * B = p * ((n - j) * k0 * q') := by rw [hB]; ring
    rw [h1]
    have hle : m' + 1 ≤ (n - j) * k0 * q' := hm'_lt
    have := Nat.mul_le_mul_left p hle
    rw [mul_add, mul_one] at this
    omega
  have hexp : p * (u + 1) = i + 1 + a0 * (p * B + 1) := by
    have h1 : p * (u + 1) = p * (a0 * B) + p * m' + p := by dsimp only [u, m']; ring
    have h2 : i + 1 + a0 * (p * B + 1) = p * m' + (p - 1 - a0 + 1 + a0) + p * (a0 * B) := by
      dsimp only [i]; ring
    omega
  let ij : triIdxFinset B n := ⟨(i, j), mem_triIdxFinset_iff.mpr ⟨hj_lt, hi_lt⟩⟩
  refine ⟨(stepMatrix p B n A).mulVec (Pi.single ij 1), ⟨Pi.single ij 1, rfl⟩, ?_, ?_⟩
  · -- Nonzero entry at `(u, τ)`
    have hcol : (stepMatrix p B n A).mulVec (Pi.single ij 1) ⟨(u, τ), huτ⟩ =
        stepMatrix p B n A ⟨(u, τ), huτ⟩ ij := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    simp only [stepMatrix, Matrix.of_apply]
    have hτ_le : τ ≤ j := Nat.le_add_right τ a0
    have hi_le : i + 1 ≤ p * (u + 1) := by omega
    rw [ite_eq_left ⟨hτ_le, hi_le⟩]
    have hsub : p * (u + 1) - 1 - i = (j - τ) * (p * B + 1) := by
      have : j - τ = a0 := by omega
      rw [this]; omega
    rw [hsub]
    exact (hA τ j hτ_le hj_lt).1
  · -- Vanishing at strictly larger `triWeight`
    intro uτ' hlt
    have hcol : (stepMatrix p B n A).mulVec (Pi.single ij 1) uτ' =
        stepMatrix p B n A uτ' ij := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol]
    simp only [stepMatrix, Matrix.of_apply]
    split_ifs with hcond
    · obtain ⟨hτ'_le, hi'_le⟩ := hcond
      refine (hA uτ'.1.2 j hτ'_le hj_lt).2 _ ?_
      change (j - uτ'.1.2) * (p * B + 1) < p * (uτ'.1.1 + 1) - 1 - i
      have hwt_sum : triWeight p B (u, τ) + p = i + 1 + j * (p * B + 1) := by
        have h1 : triWeight p B (u, τ) + p = p * (u + 1) + τ * (p * B + 1) := by
          unfold triWeight; ring
        have h2 : j * (p * B + 1) = τ * (p * B + 1) + a0 * (p * B + 1) := by
          dsimp only [j]; ring
        omega
      have hwt_uτ'_p : triWeight p B uτ'.1 + p =
          p * (uτ'.1.1 + 1) + uτ'.1.2 * (p * B + 1) := by
        unfold triWeight; ring
      have hjt : (j - uτ'.1.2) * (p * B + 1) + uτ'.1.2 * (p * B + 1) = j * (p * B + 1) := by
        rw [← add_mul, Nat.sub_add_cancel hτ'_le]
      dsimp only at hlt
      omega
    · rfl

/-! ### 6. Main Theorem: General Polynomial-Matrix Rank Lower Bound -/

/-- Downward `p ^ r`-shift closure of the non-kernel-leading set `P = univ \ leadSet w (ker Ψ)`. -/
private lemma pivots_shift_closed {k : Type*} [Field k] {p B n r : ℕ}
    (hp2 : 2 ≤ p) (hB2 : 2 ≤ B) (hnp : n ≤ p)
    (As : Fin r → ℕ → ℕ → k[X]) (hAs : ∀ s, HasStepPolyDegree (p * B + 1) n (As s))
    {x y : triIdxFinset B n} (hτ_eq : x.1.2 = y.1.2) (hi_eq : x.1.1 = y.1.1 + p ^ r)
    (hxP : x ∈ Finset.univ \ leadSet (fun z : triIdxFinset B n ↦ triWeight p B z.1)
      (LinearMap.ker (prodStepMatrix p B n r As).mulVecLin)) :
    y ∈ Finset.univ \ leadSet (fun z : triIdxFinset B n ↦ triWeight p B z.1)
      (LinearMap.ker (prodStepMatrix p B n r As).mulVecLin) := by
  classical
  set Ψ := prodStepMatrix p B n r As
  set w : triIdxFinset B n → ℕ := fun z ↦ triWeight p B z.1
  set K : Submodule k (triIdxFinset B n → k) := LinearMap.ker Ψ.mulVecLin
  by_contra hy_not
  have hy_lead : y ∈ leadSet w K := by
    by_contra hnot
    exact hy_not (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
  have hx_not_lead : x ∉ leadSet w K := (Finset.mem_sdiff.mp hxP).2
  apply hx_not_lead
  rw [mem_leadSet_iff] at hy_lead ⊢
  obtain ⟨v, hvK, hvy_ne, hvy_max⟩ := hy_lead
  have hv_supp : ∀ ij : triIdxFinset B n, v ij ≠ 0 → ij.1.1 + p ^ r < (n - ij.1.2) * B := by
    intro ij hij_ne
    have hle_w : w ij ≤ w y := by
      by_contra hgt
      push Not at hgt
      exact hij_ne (hvy_max ij hgt)
    have hle_add := add_mul_le_of_triWeight_le hnp hle_w
    have hx_m := mem_triIdxFinset_iff.mp x.2
    have h1 : x.1.1 + x.1.2 * B < n * B := by
      have : (n - x.1.2) * B + x.1.2 * B = n * B := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hx_m.1)]
      omega
    rw [hi_eq, hτ_eq] at h1
    have h2 : ij.1.1 + p ^ r + ij.1.2 * B < n * B := by omega
    have hij_m := mem_triIdxFinset_iff.mp ij.2
    have h3 : (n - ij.1.2) * B + ij.1.2 * B = n * B := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hij_m.1)]
    omega
  refine ⟨shiftTriVec (p ^ r) v, ?_, ?_, ?_⟩
  · change Ψ.mulVec (shiftTriVec (p ^ r) v) = 0
    rw [prodStepMatrix_mulVec_shift hp2 hB2 hnp r As hAs v hv_supp]
    have hv0 : Ψ.mulVec v = 0 := hvK
    rw [hv0]
    ext z; simp [shiftTriVec]
  · simp only [shiftTriVec]
    have hge : p ^ r ≤ x.1.1 := by omega
    rw [dite_eq_left hge]
    have heq_y : (⟨(x.1.1 - p ^ r, x.1.2), by
        rw [mem_triIdxFinset_iff]
        have hx := mem_triIdxFinset_iff.mp x.2
        exact ⟨hx.1, lt_of_le_of_lt (Nat.sub_le _ _) hx.2⟩⟩ : triIdxFinset B n) = y :=
      Subtype.ext (Prod.ext (by dsimp only; omega) hτ_eq)
    rw [heq_y]
    exact hvy_ne
  · intro z hlt
    simp only [shiftTriVec]
    split_ifs with hz_ge
    · refine hvy_max _ ?_
      have hwx : w x = w y + p * p ^ r := by
        dsimp only [w]
        rw [triWeight_eq, triWeight_eq, hi_eq, hτ_eq]; ring
      have hwz : w z = w ⟨(z.1.1 - p ^ r, z.1.2), by
          rw [mem_triIdxFinset_iff]
          have hz := mem_triIdxFinset_iff.mp z.2
          exact ⟨hz.1, lt_of_le_of_lt (Nat.sub_le _ _) hz.2⟩⟩ + p * p ^ r := by
        dsimp only [w]
        rw [triWeight_eq, triWeight_eq]
        dsimp only
        have hsub : z.1.1 - p ^ r + z.1.2 * B + p ^ r = z.1.1 + z.1.2 * B := by omega
        have hmul : p * (z.1.1 - p ^ r + z.1.2 * B) + p * p ^ r =
            p * (z.1.1 - p ^ r + z.1.2 * B + p ^ r) := by ring
        rw [hsub] at hmul
        omega
      omega
    · rfl

/-- Restriction of the non-kernel-leading set `P` to a smaller triangular domain `triIdxFinset B m`
(`m ≤ n`) has cardinality equal to `(prodStepMatrix p B m r As).rank`. -/
private lemma card_pivots_filter_triIdx_eq_rank {k : Type*} [Field k] {p B m n r : ℕ}
    (hp2 : 2 ≤ p) (hB1 : 1 ≤ B) (hmn : m ≤ n) (hnp : n ≤ p)
    (As : Fin r → ℕ → ℕ → k[X]) (hAs : ∀ s, HasStepPolyDegree (p * B + 1) n (As s)) :
    ((Finset.univ \ leadSet (fun x : triIdxFinset B n ↦ triWeight p B x.1)
        (LinearMap.ker (prodStepMatrix p B n r As).mulVecLin)).filter
      fun x : triIdxFinset B n ↦ x.1 ∈ triIdxFinset B m).card =
      (prodStepMatrix p B m r As).rank := by
  classical
  set Ψ := prodStepMatrix p B n r As
  set Ψm := prodStepMatrix p B m r As
  set w : triIdxFinset B n → ℕ := fun x ↦ triWeight p B x.1
  have hw : Function.Injective w := triWeight_injective hnp
  set K : Submodule k (triIdxFinset B n → k) := LinearMap.ker Ψ.mulVecLin
  let Bm : Finset (triIdxFinset B n) :=
    Finset.univ.filter fun x : triIdxFinset B n ↦ x.1 ∈ triIdxFinset B m
  let padLin : (triIdxFinset B m → k) →ₗ[k] (triIdxFinset B n → k) :=
    { toFun := padTriVec
      map_add' := fun u v ↦ by ext x; simp only [padTriVec, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v ↦ by
        ext x; simp only [padTriVec, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have hpad_inj : Function.Injective padLin := by
    intro u v huv
    ext x
    have hx := congr_fun huv ⟨x.1, triIdxFinset_mono hmn x.2⟩
    simpa [padLin, padTriVec, x.2] using hx
  have hUm_card : (Bm \ leadSet w K).card =
      ((Finset.univ \ leadSet w K).filter
        fun x : triIdxFinset B n ↦ x.1 ∈ triIdxFinset B m).card := by
    congr 1; ext x; simp [Bm, and_comm]
  rw [← hUm_card]
  have hlead_pad : leadSet w (LinearMap.range padLin) = Bm := by
    ext x
    simp only [mem_leadSet_iff, Bm, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, ⟨u, rfl⟩, hne, _⟩
      by_contra hnot
      exact hne (by simp [padLin, padTriVec, hnot])
    · intro hx
      refine ⟨padLin (Pi.single ⟨x.1, hx⟩ 1), ⟨Pi.single ⟨x.1, hx⟩ 1, rfl⟩, ?_, ?_⟩
      · simp [padLin, padTriVec, hx]
      · intro j hlt
        simp only [padLin, LinearMap.coe_mk, AddHom.coe_mk, padTriVec]
        split_ifs with hj
        · have hne : (⟨j.1, hj⟩ : triIdxFinset B m) ≠ ⟨x.1, hx⟩ := by
            intro heq
            have : j = x := Subtype.ext (congr_arg (fun a : triIdxFinset B m ↦ a.1) heq)
            subst this; exact lt_irrefl _ hlt
          simp [Pi.single_eq_of_ne hne]
        · rfl
  have hlead_inter : leadSet w (LinearMap.range padLin ⊓ K) = Bm ∩ leadSet w K := by
    ext x
    rw [Finset.mem_inter, ← hlead_pad]
    constructor
    · intro hx
      exact ⟨leadSet_mono w inf_le_left hx, leadSet_mono w inf_le_right hx⟩
    · rintro ⟨hxBm, hxK⟩
      rw [hlead_pad] at hxBm
      have hxm : x.1 ∈ triIdxFinset B m := (Finset.mem_filter.mp hxBm).2
      rw [mem_leadSet_iff] at hxK ⊢
      obtain ⟨v, hvK, hvx_ne, hvx_max⟩ := hxK
      refine ⟨v, ⟨?_, hvK⟩, hvx_ne, hvx_max⟩
      refine ⟨restrictTriVec hmn v, ?_⟩
      ext y
      simp only [padLin, LinearMap.coe_mk, AddHom.coe_mk, padTriVec, restrictTriVec]
      split_ifs with hy
      · rfl
      · symm
        by_contra hvy_ne
        have hle_w : w y ≤ w x := by
          by_contra hgt; push Not at hgt; exact hvy_ne (hvx_max y hgt)
        have hle_add := add_mul_le_of_triWeight_le hnp hle_w
        have hx_m := mem_triIdxFinset_iff.mp hxm
        have hx_sum : x.1.1 + x.1.2 * B < m * B := by
          have : (m - x.1.2) * B + x.1.2 * B = m * B := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hx_m.1)]
          omega
        have hy_sum : y.1.1 + y.1.2 * B < m * B := lt_of_le_of_lt hle_add hx_sum
        have hy_j : y.1.2 < m := by
          by_contra hge; push Not at hge
          have : m * B ≤ y.1.2 * B := Nat.mul_le_mul_right B hge
          omega
        have hy_i : y.1.1 < (m - y.1.2) * B := by
          have : (m - y.1.2) * B + y.1.2 * B = m * B := by
            rw [← add_mul, Nat.sub_add_cancel (le_of_lt hy_j)]
          omega
        exact hy (mem_triIdxFinset_iff.mpr ⟨hy_j, hy_i⟩)
  have h1 : (Bm \ leadSet w K).card + Module.finrank k ↥(LinearMap.range padLin ⊓ K) =
      Module.finrank k ↥(LinearMap.range padLin) := by
    have h := Finset.card_sdiff_add_card_inter Bm (leadSet w K)
    rw [← hlead_inter, card_leadSet_eq_finrank hw] at h
    have hBm : Bm.card = Module.finrank k ↥(LinearMap.range padLin) := by
      rw [← hlead_pad, card_leadSet_eq_finrank hw]
    rw [hBm] at h
    exact h
  have hrn := LinearMap.finrank_range_add_finrank_ker
    (Ψ.mulVecLin.domRestrict (LinearMap.range padLin))
  have hker : Module.finrank k (LinearMap.ker (Ψ.mulVecLin.domRestrict
      (LinearMap.range padLin))) = Module.finrank k ↥(LinearMap.range padLin ⊓ K) := by
    let e : ↥(LinearMap.ker (Ψ.mulVecLin.domRestrict (LinearMap.range padLin))) ≃ₗ[k]
        ↥(LinearMap.range padLin ⊓ K) :=
      { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact e.finrank_eq
  have hrg : Module.finrank k (LinearMap.range (Ψ.mulVecLin.domRestrict
      (LinearMap.range padLin))) = Ψm.rank := by
    have hcomp : LinearMap.range (Ψ.mulVecLin.domRestrict (LinearMap.range padLin)) =
        (LinearMap.range Ψm.mulVecLin).map padLin := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨_, u, rfl⟩, rfl⟩
        refine ⟨Ψm.mulVec u, ⟨u, rfl⟩, ?_⟩
        exact (prodStepMatrix_mulVec_pad hp2 hB1 hmn hnp r As hAs u).symm
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
        refine ⟨⟨padLin u, u, rfl⟩, ?_⟩
        exact prodStepMatrix_mulVec_pad hp2 hB1 hmn hnp r As hAs u
    rw [hcomp]
    let e : ↥(LinearMap.range Ψm.mulVecLin) ≃ₗ[k]
        ↥((LinearMap.range Ψm.mulVecLin).map padLin) :=
      LinearEquiv.ofBijective
        (padLin.restrict fun _ hx ↦ Submodule.mem_map_of_mem hx)
        ⟨fun a b hab ↦ Subtype.ext (hpad_inj (congr_arg Subtype.val hab)),
         fun ⟨y, hy⟩ ↦ by
           obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
           exact ⟨⟨x, hx⟩, rfl⟩⟩
    exact e.symm.finrank_eq
  rw [hker, hrg] at hrn
  omega

/-- **General Iterated `p`-Section Rank Lower Bound**:
Let `k` be any field, `p ≥ 2`, `n ≤ p`, `k0 ≥ 1`, `r ≥ 0`, `B = k0 * p ^ r`, and `D = p * B + 1`.
For any `r` valid upper-triangular polynomial matrices `As : Fin r → ℕ → ℕ → k[X]` of step degree
`D`, the product matrix `prodStepMatrix p B n r As` on `triIdxFinset B n` has rank at least
`k0 * Nat.choose (n + r + 1) (r + 2)`. -/
theorem rank_prodStepMatrix_ge {k : Type*} [Field k] {p : ℕ} (hp2 : 2 ≤ p) :
    ∀ (r : ℕ) {n k0 : ℕ} (_hnp : n ≤ p) (_hk0 : 1 ≤ k0)
      (As : Fin r → ℕ → ℕ → k[X]),
      (∀ s, HasStepPolyDegree (p * (k0 * p ^ r) + 1) n (As s)) →
      k0 * Nat.choose (n + r + 1) (r + 2) ≤ (prodStepMatrix p (k0 * p ^ r) n r As).rank
  | 0, n, k0, _, _, _, _ => by
    simp only [pow_zero, mul_one, prodStepMatrix, Matrix.rank_one, Fintype.card_coe, add_zero]
    have hsplit : (triIdxFinset k0 n).card = ∑ j ∈ Finset.range n, (n - j) * k0 := by
      have : triIdxFinset k0 n =
          (Finset.range n).biUnion
            (fun j ↦ (Finset.range ((n - j) * k0)).image (fun i ↦ (i, j))) := by
        ext ⟨i, j⟩
        simp [mem_triIdxFinset_iff]
      rw [this, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
      · intro j1 _ j2 _ hne
        refine Finset.disjoint_left.mpr ?_
        rintro ⟨i, j⟩ h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').2.trans (Prod.mk.inj h2').2.symm)
    rw [hsplit]
    have hsum : ∑ j ∈ Finset.range n, (n - j) * k0 = k0 * ∑ j ∈ Finset.range n, (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hsum]
    have h2 : ∑ j ∈ Finset.range n, (n - j) = ∑ m ∈ Finset.range n, (m + 1) := by
      rw [← Finset.sum_range_reflect (fun j ↦ j + 1) n]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      omega
    rw [h2]
    have h3 : ∑ m ∈ Finset.range n, (m + 1) = Nat.choose (n + 1) 2 := by
      simpa [Nat.choose_one_right] using sum_choose_hockeyStick n 0
    rw [h3]
  | r + 1, n, k0, hnp, hk0, As, hAs => by
    classical
    by_cases hn0 : n = 0
    · subst hn0
      simp
    set q' := p ^ r
    set B := k0 * p ^ (r + 1)
    set M := p * k0
    have hq'_pos : 0 < q' := pow_pos (by omega) r
    have hB_eq : B = M * q' := by
      dsimp only [B, M, q']
      rw [pow_succ']; ring
    have hB_M : B = M * p ^ r := hB_eq
    have hB2 : 2 ≤ B := by
      have : 1 * 2 ^ 1 ≤ k0 * p ^ (r + 1) :=
        Nat.mul_le_mul hk0 (le_trans (Nat.pow_le_pow_left hp2 1)
          (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le r))))
      omega
    have hM_pos : 0 < M := Nat.mul_pos (by omega) hk0
    set Ψ := prodStepMatrix p B n r (fun s ↦ As s.castSucc)
    set M₀ := stepMatrix p B n (As (Fin.last r))
    have hprod : prodStepMatrix p B n (r + 1) As = Ψ * M₀ :=
      prodStepMatrix_succ_right p B n r As
    set w : triIdxFinset B n → ℕ := fun x ↦ triWeight p B x.1
    have hw : Function.Injective w := triWeight_injective hnp
    set V₁ : Submodule k (triIdxFinset B n → k) := LinearMap.range M₀.mulVecLin
    set K : Submodule k (triIdxFinset B n → k) := LinearMap.ker Ψ.mulVecLin
    set P : Finset (triIdxFinset B n) := Finset.univ \ leadSet w K
    have hrank_eq : (prodStepMatrix p B n (r + 1) As).rank =
        Module.finrank k (V₁.map Ψ.mulVecLin) := by
      have hrg : LinearMap.range (Ψ.mulVecLin.comp M₀.mulVecLin) = V₁.map Ψ.mulVecLin :=
        LinearMap.range_comp M₀.mulVecLin Ψ.mulVecLin
      rw [hprod, Matrix.rank, Matrix.mulVecLin_mul, hrg]
    have hpiv_bound : (leadSet w V₁ \ leadSet w K).card ≤ Module.finrank k (V₁.map Ψ.mulVecLin) :=
      card_sdiff_leadSet_le_finrank_map hw Ψ.mulVecLin V₁
    have hP_shift : ∀ (x y : triIdxFinset B n),
        x.1.2 = y.1.2 → x.1.1 = y.1.1 + q' → x ∈ P → y ∈ P :=
      fun _ _ hτ hi hxP ↦ pivots_shift_closed hp2 hB2 hnp (fun s ↦ As s.castSucc)
        (fun s ↦ hAs s.castSucc) hτ hi hxP
    have hP_prefix : ∀ m : ℕ, m ≤ n →
        M * Nat.choose (m + r + 1) (r + 2) ≤
          (P.filter fun x : triIdxFinset B n ↦ x.1 ∈ triIdxFinset B m).card := by
      intro m hmn
      rw [card_pivots_filter_triIdx_eq_rank hp2 (by omega) hmn hnp (fun s ↦ As s.castSucc)
        (fun s ↦ hAs s.castSucc)]
      have h := rank_prodStepMatrix_ge hp2 r (n := m) (k0 := M)
        (le_trans hmn hnp) (by omega) (fun s ↦ As s.castSucc)
        (fun s ↦ by
          have := (hAs s.castSucc).mono hmn
          rwa [← hB_M])
      rwa [← hB_M] at h
    let D : ℕ → ℕ → ℕ := fun j t ↦
      (P.filter fun x : triIdxFinset B n ↦
        x.1.2 ≤ j ∧ (j - x.1.2) * B + t * q' ≤ x.1.1 ∧
          x.1.1 < (j - x.1.2) * B + (t + 1) * q').card
    let T : ℕ → ℕ := fun j ↦ ∑ t ∈ Finset.range M, D j t
    have hD_anti : ∀ j < n, ∀ ⦃t₁ t₂ : ℕ⦄, t₁ ≤ t₂ → t₂ < M → D j t₂ ≤ D j t₁ := by
      intro j _ t₁ t₂ hle ht₂
      have hstep : ∀ t, t + 1 < M → D j (t + 1) ≤ D j t := by
        intro t _
        let f : triIdxFinset B n → triIdxFinset B n := fun x ↦
          ⟨(x.1.1 - q', x.1.2), by
            rw [mem_triIdxFinset_iff]
            have hx := mem_triIdxFinset_iff.mp x.2
            exact ⟨hx.1, lt_of_le_of_lt (Nat.sub_le _ _) hx.2⟩⟩
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro x hx
          simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
          obtain ⟨hxP, hτ_le, hlo, hhi⟩ := hx
          have hge : q' ≤ x.1.1 := by
            have : (t + 1) * q' = t * q' + q' := by ring
            omega
          refine ⟨hP_shift x (f x) rfl (by dsimp only [f]; omega) hxP, hτ_le, ?_, ?_⟩
          · dsimp only [f]
            have : (t + 1) * q' = t * q' + q' := by ring
            omega
          · dsimp only [f]
            have : (t + 1 + 1) * q' = (t + 1) * q' + q' := by ring
            omega
        · intro x1 hx1 x2 hx2 hfeq
          simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : q' ≤ x1.1.1 := by
            have : (t + 1) * q' = t * q' + q' := by ring
            omega
          have h2 : q' ≤ x2.1.1 := by
            have : (t + 1) * q' = t * q' + q' := by ring
            omega
          have hi : x1.1.1 - q' = x2.1.1 - q' := congr_arg (fun z ↦ z.1.1) hfeq
          have hj' : x1.1.2 = x2.1.2 := congr_arg (fun z ↦ z.1.2) hfeq
          exact Subtype.ext (Prod.ext (by omega) hj')
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simp
      | succ d ih =>
        exact le_trans (hstep (t₁ + d) (by omega)) (ih (by omega) (by omega))
    have hT_sum : ∀ m ≤ n, ∑ j ∈ Finset.range m, T j =
        (P.filter fun x : triIdxFinset B n ↦ x.1 ∈ triIdxFinset B m).card := by
      intro m _
      have hDj : ∀ j < m, T j =
          (P.filter fun x : triIdxFinset B n ↦
            x.1.2 ≤ j ∧ (j - x.1.2) * B ≤ x.1.1 ∧ x.1.1 < (j - x.1.2 + 1) * B).card := by
        intro j _
        dsimp only [T, D]
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨t, ht, hxP, hτ_le, hlo, hhi⟩
            refine ⟨hxP, hτ_le, le_trans (Nat.le_add_right _ _) hlo, ?_⟩
            have hle : (t + 1) * q' ≤ M * q' := Nat.mul_le_mul_right q' ht
            rw [← hB_eq] at hle
            have : (j - x.1.2 + 1) * B = (j - x.1.2) * B + B := by ring
            omega
          · rintro ⟨hxP, hτ_le, hlo, hhi⟩
            set rem := x.1.1 - (j - x.1.2) * B
            have hrem_lt : rem < M * q' := by
              rw [← hB_eq]
              have : (j - x.1.2 + 1) * B = (j - x.1.2) * B + B := by ring
              omega
            refine ⟨rem / q', (Nat.div_lt_iff_lt_mul hq'_pos).mpr hrem_lt, hxP, hτ_le, ?_, ?_⟩
            · have := Nat.div_mul_le_self rem q'
              omega
            · have := Nat.lt_mul_div_succ rem hq'_pos
              rw [mul_comm] at this
              have : (rem / q' + 1) * q' = rem / q' * q' + q' := by ring
              omega
        · intro t1 _ t2 _ hne
          refine Finset.disjoint_left.mpr ?_
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (t1 + 1) * q' ≤ t2 * q' := Nat.mul_le_mul_right q' hlt
            omega
          · have : (t2 + 1) * q' ≤ t1 * q' := Nat.mul_le_mul_right q' hgt
            omega
      rw [Finset.sum_congr rfl fun j hj ↦ hDj j (Finset.mem_range.mp hj), ← Finset.card_biUnion]
      · congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_triIdxFinset_iff]
        constructor
        · rintro ⟨j, hjm, hxP, hτ_le, _, hhi⟩
          refine ⟨hxP, lt_of_le_of_lt hτ_le hjm, ?_⟩
          have : (j - x.1.2 + 1) * B ≤ (m - x.1.2) * B :=
            Nat.mul_le_mul_right B (by omega)
          omega
        · rintro ⟨hxP, hτ_m, hi_lt⟩
          have hB_pos : 0 < B := by omega
          set a0 := x.1.1 / B
          have ha0_lt : a0 < m - x.1.2 := (Nat.div_lt_iff_lt_mul hB_pos).mpr hi_lt
          refine ⟨x.1.2 + a0, by omega, hxP, Nat.le_add_right _ _, ?_, ?_⟩
          · rw [Nat.add_sub_cancel_left]
            exact Nat.div_mul_le_self x.1.1 B
          · rw [Nat.add_sub_cancel_left]
            have := Nat.lt_mul_div_succ x.1.1 hB_pos
            rw [mul_comm] at this
            have : (a0 + 1) * B = a0 * B + B := by ring
            omega
      · intro j1 _ j2 _ hne
        refine Finset.disjoint_left.mpr ?_
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j1 - x.1.2 + 1) * B ≤ (j2 - x.1.2) * B :=
            Nat.mul_le_mul_right B (by omega)
          omega
        · have : (j2 - x.1.2 + 1) * B ≤ (j1 - x.1.2) * B :=
            Nat.mul_le_mul_right B (by omega)
          omega
    have hS1_le : ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range ((n - j) * k0), D j t ≤
        (leadSet w V₁ \ leadSet w K).card := by
      have hdisj : ∀ j ∈ Finset.range n,
          ∑ t ∈ Finset.range ((n - j) * k0), D j t =
            (P.filter fun x : triIdxFinset B n ↦
              x.1.2 ≤ j ∧ (j - x.1.2) * B ≤ x.1.1 ∧
                x.1.1 < (j - x.1.2) * B + ((n - j) * k0) * q').card := by
        intro j _
        dsimp only [D]
        rw [← Finset.card_biUnion]
        · congr 1
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨t, ht, hxP, hτ_le, hlo, hhi⟩
            refine ⟨hxP, hτ_le, le_trans (Nat.le_add_right _ _) hlo, ?_⟩
            have hle : (t + 1) * q' ≤ ((n - j) * k0) * q' := Nat.mul_le_mul_right q' ht
            omega
          · rintro ⟨hxP, hτ_le, hlo, hhi⟩
            set rem := x.1.1 - (j - x.1.2) * B
            have hrem_lt : rem < ((n - j) * k0) * q' := by omega
            refine ⟨rem / q', (Nat.div_lt_iff_lt_mul hq'_pos).mpr hrem_lt, hxP, hτ_le, ?_, ?_⟩
            · have := Nat.div_mul_le_self rem q'
              omega
            · have := Nat.lt_mul_div_succ rem hq'_pos
              rw [mul_comm] at this
              have : (rem / q' + 1) * q' = rem / q' * q' + q' := by ring
              omega
        · intro t1 _ t2 _ hne
          refine Finset.disjoint_left.mpr ?_
          intro x hx1 hx2
          simp only [Finset.mem_filter] at hx1 hx2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (t1 + 1) * q' ≤ t2 * q' := Nat.mul_le_mul_right q' hlt; omega
          · have : (t2 + 1) * q' ≤ t1 * q' := Nat.mul_le_mul_right q' hgt; omega
      rw [Finset.sum_congr rfl hdisj, ← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro x hx
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter] at hx
        obtain ⟨j, hjn, hxP, hτ_le, hlo, hhi⟩ := hx
        refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hxP).2⟩
        set a0 := j - x.1.2
        set rem := x.1.1 - a0 * B
        set t := rem / q'
        set a := rem % q'
        have ha0_lt : a0 < n - x.1.2 := by omega
        have ht_lt : t < (n - (x.1.2 + a0)) * k0 := by
          have : x.1.2 + a0 = j := by omega
          rw [this]
          exact (Nat.div_lt_iff_lt_mul hq'_pos).mpr (by omega)
        have ha_lt : a < q' := Nat.mod_lt rem hq'_pos
        have hmem := stepMatrix_lead_mem hp2 hnp hq'_pos hB_eq (hAs (Fin.last r))
          ha0_lt ht_lt ha_lt
        have heq_u : a0 * B + t * q' + a = x.1.1 := by
          have hdiv : t * q' + a = rem := by
            dsimp only [t, a]; rw [mul_comm]; exact Nat.div_add_mod rem q'
          omega
        have hu_mem : (a0 * B + t * q' + a, x.1.2) ∈ triIdxFinset B n := by
          rw [heq_u]; exact x.2
        have heq_x : (⟨(a0 * B + t * q' + a, x.1.2), hu_mem⟩ : triIdxFinset B n) = x :=
          Subtype.ext (Prod.ext heq_u rfl)
        dsimp only at hmem
        rwa [heq_x] at hmem
      · intro j1 hj1 j2 hj2 hne
        simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
        refine Finset.disjoint_left.mpr ?_
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        have hcap1 : ((n - j1) * k0) * q' ≤ B := by
          rw [hB_eq]
          exact Nat.mul_le_mul_right q' (Nat.mul_le_mul_right k0 (by omega))
        have hcap2 : ((n - j2) * k0) * q' ≤ B := by
          rw [hB_eq]
          exact Nat.mul_le_mul_right q' (Nat.mul_le_mul_right k0 (by omega))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (j1 - x.1.2) * B + B ≤ (j2 - x.1.2) * B := by
            have : (j1 - x.1.2 + 1) * B ≤ (j2 - x.1.2) * B :=
              Nat.mul_le_mul_right B (by omega)
            linarith
          omega
        · have : (j2 - x.1.2) * B + B ≤ (j1 - x.1.2) * B := by
            have : (j2 - x.1.2 + 1) * B ≤ (j1 - x.1.2) * B :=
              Nat.mul_le_mul_right B (by omega)
            linarith
          omega
    have hfinal_mul : M * (k0 * Nat.choose (n + (r + 1) + 1) ((r + 1) + 2)) ≤
        M * (prodStepMatrix p B n (r + 1) As).rank := by
      calc M * (k0 * Nat.choose (n + (r + 1) + 1) ((r + 1) + 2))
          = k0 * (M * Nat.choose (n + (r + 1) + 1) ((r + 1) + 2)) := by ring
        _ = k0 * (M * ∑ m ∈ Finset.range n, Nat.choose (m + (r + 1) + 1) ((r + 1) + 1)) := by
            rw [sum_choose_hockeyStick n (r + 1)]
        _ = k0 * ∑ m ∈ Finset.range n, (M * Nat.choose ((m + 1) + r + 1) (r + 2)) := by
            rw [Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            have h1 : m + (r + 1) + 1 = (m + 1) + r + 1 := by omega
            have h2 : (r + 1) + 1 = r + 2 := by omega
            rw [h1, h2]
        _ ≤ k0 * ∑ m ∈ Finset.range n, ∑ j ∈ Finset.range (m + 1), T j := by
            refine Nat.mul_le_mul_left k0 (Finset.sum_le_sum fun m hm ↦ ?_)
            rw [Finset.mem_range] at hm
            rw [hT_sum (m + 1) hm]
            exact hP_prefix (m + 1) hm
        _ = k0 * ∑ j ∈ Finset.range n, (n - j) * T j := by
            rw [sum_sub_mul_eq_sum_range_sum]
        _ = ∑ j ∈ Finset.range n, ((n - j) * k0) * T j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ∑ j ∈ Finset.range n, M * ∑ t ∈ Finset.range ((n - j) * k0), D j t := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            have hc_le : (n - j) * k0 ≤ M := Nat.mul_le_mul_right k0 (by omega)
            exact mul_sum_le_of_antitone hc_le (hD_anti j hj)
        _ = M * ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range ((n - j) * k0), D j t := by
            rw [← Finset.mul_sum]
        _ ≤ M * (leadSet w V₁ \ leadSet w K).card := Nat.mul_le_mul_left M hS1_le
        _ ≤ M * Module.finrank k (V₁.map Ψ.mulVecLin) := Nat.mul_le_mul_left M hpiv_bound
        _ = M * (prodStepMatrix p B n (r + 1) As).rank := by rw [hrank_eq]
    exact Nat.le_of_mul_le_mul_left hfinal_mul hM_pos

end PaperLib.FunctionField.GroenMatrix
