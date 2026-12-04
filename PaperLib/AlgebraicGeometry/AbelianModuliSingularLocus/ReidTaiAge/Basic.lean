module

public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Card

/-!
# Basic Theory and Strata Formulas for Reid–Tai Ages

This module defines the linear Reid–Tai age $\mathrm{age}(\theta)$ and the symmetric-square
deformation age $\mathrm{age}_{\mathrm{Sym}^2}(\theta)$ of a rational phase family
$\theta : I \to \mathbb{Q}$, proves the ordered-plus-diagonal doubling identity, invariance and
monotonicity properties, central-inversion shift invariance, and the zero-age characterization, and
establishes closed-form moduli strata formulas and sharp genus thresholds for half-integral,
Gaussian ($j = 1728$), and Eisenstein ($j = 0$) elliptic-factor phases.

## Main declarations
- `Sym.instFintypeTwo`: scoped computable `Fintype` instance on `Sym α 2` transported from `Sym2 α`
  without requiring `DecidableEq α`.
- `TauCeti.AlgebraicGeometry.AbelianVariety.reidTaiAge`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.two_mul_sym2Age`: linear Reid–Tai age, symmetric-square
  deformation age, and the ordered-plus-diagonal doubling identity.
- `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_nonneg`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_comp_equiv`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_le_of_injective`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_add_half`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_eq_zero_iff`: nonnegativity, bijection
  invariance, injective monotonicity, central-inversion shift invariance, and zero-age
  characterization.
- `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_of_fract_mem_zero_half`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.one_le_sym2Age_of_fract_mem_zero_half`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_fin_cases_const`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.gaussianPhase`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_gaussianPhase`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.one_le_sym2Age_gaussianPhase_iff`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.eisensteinPhase`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.sym2Age_eisensteinPhase`,
  `TauCeti.AlgebraicGeometry.AbelianVariety.one_le_sym2Age_eisensteinPhase_iff`: closed-form moduli
  strata formulas and sharp genus thresholds for half-integral, single-nonzero-phase, Gaussian, and
  Eisenstein phases.
-/

public section

namespace Sym

/-- Computable `Fintype` instance on `Sym α 2` transported from `Sym2 α` without `DecidableEq α`. -/
scoped instance instFintypeTwo {α : Type*} [Fintype α] : Fintype (Sym α 2) :=
  Fintype.ofEquiv (Sym2 α) (Sym2.equivSym α)

end Sym

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Sym

section Basic

variable {I : Type*} [Fintype I]

/-- The linear Reid–Tai age $\mathrm{age}(\theta) = \sum_{i \in I} \{\theta(i)\}$ of a rational
phase family $\theta : I \to \mathbb{Q}$. -/
def reidTaiAge (θ : I → ℚ) : ℚ :=
  ∑ i : I, Int.fract (θ i)

/-- Definitional unfolding of `reidTaiAge` as the sum of fractional parts. -/
theorem reidTaiAge_def (θ : I → ℚ) : reidTaiAge θ = ∑ i : I, Int.fract (θ i) := by
  rfl

@[simp]
theorem reidTaiAge_zero : reidTaiAge (0 : I → ℚ) = 0 := by
  simp [reidTaiAge_def]

/-- Linear Reid–Tai age is nonnegative for every rational phase family. -/
theorem reidTaiAge_nonneg (θ : I → ℚ) : 0 ≤ reidTaiAge θ :=
  Finset.sum_nonneg fun i _ ↦ Int.fract_nonneg (θ i)

/-- The symmetric-square deformation age
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) =
\sum_{s \in \mathrm{Sym}^2(I)} \{\sum_{i \in s} \theta(i)\}$
of a rational phase family $\theta : I \to \mathbb{Q}$. -/
def sym2Age (θ : I → ℚ) : ℚ :=
  ∑ s : Sym I 2, Int.fract ((s : Multiset I).map θ).sum

/-- Definitional unfolding of `sym2Age` over `Sym I 2`. -/
theorem sym2Age_def (θ : I → ℚ) :
    sym2Age θ = ∑ s : Sym I 2, Int.fract ((s : Multiset I).map θ).sum := by
  rfl

@[simp]
theorem sym2Age_zero : sym2Age (0 : I → ℚ) = 0 := by
  rw [sym2Age_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  have hz : ((s : Multiset I).map (0 : I → ℚ)).sum = 0 := by simp
  rw [hz, Int.fract_zero]

@[simp]
theorem sym2Age_isEmpty [IsEmpty I] (θ : I → ℚ) : sym2Age θ = 0 := by
  rw [sym2Age_def]
  exact Finset.sum_eq_zero fun s _ ↦ isEmptyElim s

private lemma sym2Age_eq_sum_sym2 (θ : I → ℚ) :
    sym2Age θ =
      ∑ z : Sym2 I, Int.fract (Sym2.lift ⟨fun i j ↦ θ i + θ j, fun _ _ ↦ add_comm _ _⟩ z) := by
  rw [sym2Age_def]
  refine (Fintype.sum_equiv (Sym2.equivSym I) _ _ fun z ↦ ?_).symm
  induction z using Sym2.ind with
  | h a b =>
    change Int.fract (θ a + θ b) = Int.fract ((Multiset.ofList [a, b]).map θ).sum
    simp

/-- Doubling $\mathrm{age}_{\mathrm{Sym}^2}(\theta)$ separates unordered pairs into all ordered
pairs plus diagonal pairs. -/
theorem two_mul_sym2Age (θ : I → ℚ) :
    2 * sym2Age θ =
      (∑ i : I, ∑ j : I, Int.fract (θ i + θ j)) + ∑ i : I, Int.fract (θ i + θ i) := by
  classical
  let f : Sym2 I → ℚ :=
    fun z ↦ Int.fract (Sym2.lift ⟨fun i j ↦ θ i + θ j, fun _ _ ↦ add_comm _ _⟩ z)
  have h1 : sym2Age θ = ∑ z ∈ (Finset.univ : Finset I).sym2, f z := by
    rw [sym2Age_eq_sum_sym2, Finset.sym2_univ]
  rw [h1, ← Finset.image_diag_union_image_offDiag]
  have hdisj : Disjoint ((Finset.univ : Finset I).diag.image Sym2.mk.uncurry)
      ((Finset.univ : Finset I).offDiag.image Sym2.mk.uncurry) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨⟨q1, q2⟩, hq, hpq⟩ := Finset.mem_image.mp hz2
    change s(q1, q2) = s(p1, p2) at hpq
    exact Finset.not_isDiag_mk_of_mem_offDiag hq (hpq ▸ Finset.isDiag_mk_of_mem_diag hp)
  rw [Finset.sum_union hdisj]
  have hdiag_univ : ∑ p ∈ (Finset.univ : Finset I).diag, Int.fract (θ p.1 + θ p.2) =
      ∑ i : I, Int.fract (θ i + θ i) := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p hp q hq h
      rw [Finset.mem_diag] at hp hq
      exact Prod.ext h (hp.2.symm.trans (h.trans hq.2))
    · intro i _
      exact ⟨(i, i), Finset.mem_diag.mpr ⟨Finset.mem_univ i, rfl⟩, rfl⟩
    · intro p hp
      rw [(Finset.mem_diag.mp hp).2]
  have hdiag : ∑ z ∈ (Finset.univ : Finset I).diag.image Sym2.mk.uncurry, f z =
      ∑ i : I, Int.fract (θ i + θ i) := by
    rw [Finset.sum_image]
    · exact hdiag_univ
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_diag] at hx hy
      have hx' : x = (x.1, x.1) := Prod.ext rfl hx.2.symm
      have hy' : y = (y.1, y.1) := Prod.ext rfl hy.2.symm
      rw [hx', hy'] at hxy ⊢
      rw [Sym2.diag_injective hxy]
  have hoff : 2 * ∑ z ∈ (Finset.univ : Finset I).offDiag.image Sym2.mk.uncurry, f z =
      ∑ p ∈ (Finset.univ : Finset I).offDiag, Int.fract (θ p.1 + θ p.2) := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ Finset.mem_image_of_mem Sym2.mk.uncurry hp)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    have hset : {p ∈ (Finset.univ : Finset I).offDiag | Sym2.mk.uncurry p = s(a, b)} =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Function.uncurry_apply_pair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp,
        by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨hne, .inl ⟨rfl, rfl⟩⟩,
          ⟨hne.symm, .inr ⟨rfl, rfl⟩⟩]⟩
    change 2 * f s(a, b) =
      ∑ p ∈ {p ∈ (Finset.univ : Finset I).offDiag | Sym2.mk.uncurry p = s(a, b)},
        Int.fract (θ p.1 + θ p.2)
    rw [hset, Finset.sum_pair fun h ↦ hne (Prod.mk.inj h).1]
    change 2 * Int.fract (θ a + θ b) = Int.fract (θ a + θ b) + Int.fract (θ b + θ a)
    rw [add_comm (θ b) (θ a)]
    ring
  have hprod : ∑ i : I, ∑ j : I, Int.fract (θ i + θ j) =
      (∑ i : I, Int.fract (θ i + θ i)) +
        ∑ p ∈ (Finset.univ : Finset I).offDiag, Int.fract (θ p.1 + θ p.2) := by
    rw [← Fintype.sum_prod_type']
    change ∑ p ∈ (Finset.univ : Finset (I × I)), Int.fract (θ p.1 + θ p.2) = _
    rw [← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), hdiag_univ]
  linarith

/-- Symmetric-square deformation age is nonnegative for every rational phase family. -/
theorem sym2Age_nonneg (θ : I → ℚ) : 0 ≤ sym2Age θ := by
  rw [sym2Age_def]
  exact Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _

/-- Symmetric-square deformation age is invariant under reindexing by a bijection. -/
theorem sym2Age_comp_equiv {J : Type*} [Fintype J] (e : J ≃ I) (θ : I → ℚ) :
    sym2Age (θ ∘ e) = sym2Age θ := by
  rw [sym2Age_def, sym2Age_def]
  exact Fintype.sum_equiv (Sym.equivCongr e) _ _ fun s ↦ by simp [Multiset.map_map]

/-- Symmetric-square deformation age is monotone with respect to injective reindexing. -/
theorem sym2Age_le_of_injective {J : Type*} [Fintype J] (f : J → I) (hf : Function.Injective f)
    (θ : I → ℚ) : sym2Age (θ ∘ f) ≤ sym2Age θ := by
  rw [sym2Age_eq_sum_sym2, sym2Age_eq_sum_sym2]
  let g : Sym2 J ↪ Sym2 I := ⟨Sym2.map f, Sym2.map.injective hf⟩
  let F : Sym2 I → ℚ :=
    fun w ↦ Int.fract (Sym2.lift ⟨fun i j ↦ θ i + θ j, fun _ _ ↦ add_comm _ _⟩ w)
  calc ∑ z : Sym2 J, Int.fract (Sym2.lift ⟨fun i j ↦ θ (f i) + θ (f j), fun _ _ ↦ add_comm _ _⟩ z)
      = ∑ z ∈ (Finset.univ : Finset (Sym2 J)), F (g z) :=
        Finset.sum_congr rfl fun z _ ↦ by induction z using Sym2.ind; rfl
    _ = ∑ w ∈ (Finset.univ : Finset (Sym2 J)).map g, F w :=
        (Finset.sum_map (Finset.univ : Finset (Sym2 J)) g F).symm
    _ ≤ ∑ w : Sym2 I, F w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Int.fract_nonneg _

/-- Shifting every phase by $2^{-1} = \frac{1}{2}$ preserves the symmetric-square deformation
age. -/
@[simp]
theorem sym2Age_add_inv_two (θ : I → ℚ) : sym2Age (fun i ↦ θ i + 2⁻¹) = sym2Age θ := by
  rw [sym2Age_eq_sum_sym2, sym2Age_eq_sum_sym2]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  induction z using Sym2.ind with
  | h a b =>
    change Int.fract ((θ a + 2⁻¹) + (θ b + 2⁻¹)) = Int.fract (θ a + θ b)
    have hring : (θ a + 2⁻¹) + (θ b + 2⁻¹) = (θ a + θ b) + 1 := by ring
    rw [hring, Int.fract_add_one]

/-- Shifting every phase by $\frac{1}{2}$ preserves the symmetric-square deformation age. -/
theorem sym2Age_add_half (θ : I → ℚ) : sym2Age (fun i ↦ θ i + 1 / 2) = sym2Age θ := by
  rw [sym2Age_eq_sum_sym2, sym2Age_eq_sum_sym2]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  induction z using Sym2.ind with
  | h a b =>
    change Int.fract ((θ a + 1 / 2) + (θ b + 1 / 2)) = Int.fract (θ a + θ b)
    have hring : (θ a + 1 / 2) + (θ b + 1 / 2) = (θ a + θ b) + 1 := by ring
    rw [hring, Int.fract_add_one]

/-- Symmetric-square deformation age depends only on the fractional parts of the phases. -/
theorem sym2Age_congr_fract {θ₁ θ₂ : I → ℚ} (h : ∀ i, Int.fract (θ₁ i) = Int.fract (θ₂ i)) :
    sym2Age θ₁ = sym2Age θ₂ := by
  rw [sym2Age_eq_sum_sym2, sym2Age_eq_sum_sym2]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  induction z using Sym2.ind with
  | h a b =>
    change Int.fract (θ₁ a + θ₁ b) = Int.fract (θ₂ a + θ₂ b)
    rw [← Int.fract_fract_add_fract (θ₁ a) (θ₁ b), ← Int.fract_fract_add_fract (θ₂ a) (θ₂ b),
      h a, h b]

/-- The symmetric-square deformation age vanishes if and only if either all fractional parts equal
$0$ or all fractional parts equal $\frac{1}{2}$. -/
theorem sym2Age_eq_zero_iff (θ : I → ℚ) :
    sym2Age θ = 0 ↔ (∀ i : I, Int.fract (θ i) = 0) ∨ (∀ i : I, Int.fract (θ i) = 1 / 2) := by
  constructor
  · intro h0
    have h2 : (∑ i : I, ∑ j : I, Int.fract (θ i + θ j)) + ∑ i : I, Int.fract (θ i + θ i) = 0 := by
      linarith [two_mul_sym2Age θ]
    have hsum1 : ∑ i : I, ∑ j : I, Int.fract (θ i + θ j) = 0 := by
      have hs1 : 0 ≤ ∑ i : I, ∑ j : I, Int.fract (θ i + θ j) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
      have hs2 : 0 ≤ ∑ i : I, Int.fract (θ i + θ i) :=
        Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _
      linarith
    have hpair : ∀ i j : I, Int.fract (θ i + θ j) = 0 := fun i j ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Int.fract_nonneg _).mp hsum1 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Int.fract_nonneg _).mp hi j
        (Finset.mem_univ j)
    have hself : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2 := fun i ↦ by
      have hff : Int.fract (Int.fract (θ i) + Int.fract (θ i)) = 0 := by
        rw [Int.fract_fract_add_fract]; exact hpair i i
      rcases Int.fract_add_eq_or (Int.fract (θ i)) (Int.fract (θ i)) with hlt | hge
      · rw [Int.fract_fract] at hlt; left; linarith [Int.fract_nonneg (θ i)]
      · rw [Int.fract_fract] at hge; right; linarith [Int.fract_lt_one (θ i)]
    by_cases hall0 : ∀ i : I, Int.fract (θ i) = 0
    · exact Or.inl hall0
    · push Not at hall0
      obtain ⟨i₀, hi₀⟩ := hall0
      have hi₀_half : Int.fract (θ i₀) = 1 / 2 := (hself i₀).resolve_left hi₀
      refine Or.inr fun j ↦ (hself j).resolve_left fun hj0 ↦ ?_
      have hij := hpair i₀ j
      rw [← Int.fract_fract_add_fract, hi₀_half, hj0] at hij
      norm_num at hij
  · rintro (h0 | hhalf)
    · rw [sym2Age_congr_fract (θ₂ := 0) fun i ↦ by rw [h0 i, Pi.zero_apply, Int.fract_zero],
        sym2Age_zero]
    · rw [sym2Age_congr_fract (θ₂ := fun _ ↦ (0 : ℚ) + 1 / 2) fun i ↦ by rw [hhalf i]; norm_num,
        sym2Age_add_half]
      exact sym2Age_zero

end Basic

section Strata

/-- When every fractional part of $\theta : I \to \mathbb{Q}$ lies in $\{0, \frac{1}{2}\}$ and $k$
counts the indices with $\{\theta(i)\} = \frac{1}{2}$, one has
$\mathrm{age}_{\mathrm{Sym}^2}(\theta) = \frac{k(\lvert I \rvert - k)}{2}$. -/
theorem sym2Age_of_fract_mem_zero_half {I : Type*} [Fintype I] {θ : I → ℚ}
    (hθ : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2) :
    sym2Age θ =
      ((Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2).card *
        (Fintype.card I - (Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2).card) : ℚ) /
        2 := by
  classical
  let S₁ : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2
  let S₀ : Finset I := Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 0
  have hdisj : Disjoint S₁ S₀ := Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by linarith
  have hunion : S₁ ∪ S₀ = Finset.univ := by
    ext i; simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ (hθ i).symm⟩
  have hcard : S₁.card + S₀.card = Fintype.card I := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hdiag_sum : ∑ i : I, Int.fract (θ i + θ i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [← Int.fract_fract_add_fract]
    rcases hθ i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hinner_S1 : ∀ i ∈ S₁, ∑ j : I, Int.fract (θ i + θ j) = (S₀.card : ℚ) * (1 / 2) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ j ∈ S₁, Int.fract (θ i + θ j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [← Int.fract_fract_add_fract, hi', (Finset.mem_filter.mp hj).2]; norm_num
    have hs0 : ∑ j ∈ S₀, Int.fract (θ i + θ j) = (S₀.card : ℚ) * (1 / 2) := by
      calc ∑ j ∈ S₀, Int.fract (θ i + θ j) = ∑ _j ∈ S₀, (1 / 2 : ℚ) := Finset.sum_congr rfl
            fun j hj ↦ by
              rw [← Int.fract_fract_add_fract, hi', (Finset.mem_filter.mp hj).2]; norm_num
        _ = (S₀.card : ℚ) * (1 / 2) := by simp
    linarith
  have hinner_S0 : ∀ i ∈ S₀, ∑ j : I, Int.fract (θ i + θ j) = (S₁.card : ℚ) * (1 / 2) := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ j ∈ S₁, Int.fract (θ i + θ j) = (S₁.card : ℚ) * (1 / 2) := by
      calc ∑ j ∈ S₁, Int.fract (θ i + θ j) = ∑ _j ∈ S₁, (1 / 2 : ℚ) := Finset.sum_congr rfl
            fun j hj ↦ by
              rw [← Int.fract_fract_add_fract, hi', (Finset.mem_filter.mp hj).2]; norm_num
        _ = (S₁.card : ℚ) * (1 / 2) := by simp
    have hs0 : ∑ j ∈ S₀, Int.fract (θ i + θ j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [← Int.fract_fract_add_fract, hi', (Finset.mem_filter.mp hj).2]; norm_num
    linarith
  have hdbl : ∑ i : I, ∑ j : I, Int.fract (θ i + θ j) = (S₁.card : ℚ) * (S₀.card : ℚ) := by
    have hsplit : ∑ i ∈ (Finset.univ : Finset I), ∑ j : I, Int.fract (θ i + θ j) =
        (∑ i ∈ S₁, ∑ j : I, Int.fract (θ i + θ j)) + ∑ i ∈ S₀, ∑ j : I, Int.fract (θ i + θ j) := by
      rw [← hunion, Finset.sum_union hdisj]
    rw [hsplit, Finset.sum_congr rfl hinner_S1, Finset.sum_congr rfl hinner_S0]
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 := two_mul_sym2Age θ
  rw [hdbl, hdiag_sum, add_zero] at h2
  have hsub : (Fintype.card I : ℚ) - (S₁.card : ℚ) = (S₀.card : ℚ) := by
    have hc : (S₁.card : ℚ) + (S₀.card : ℚ) = (Fintype.card I : ℚ) := by exact_mod_cast hcard
    linarith
  have hgoal : sym2Age θ = (S₁.card : ℚ) * ((Fintype.card I : ℚ) - (S₁.card : ℚ)) / 2 := by
    rw [hsub]; linarith
  exact hgoal

/-- If every fractional part of $\theta : I \to \mathbb{Q}$ lies in $\{0, \frac{1}{2}\}$,
$\lvert I \rvert \ge 3$, and $1 \le k < \lvert I \rvert$ indices have fractional part
$\frac{1}{2}$, then $\mathrm{age}_{\mathrm{Sym}^2}(\theta) \ge 1$. -/
theorem one_le_sym2Age_of_fract_mem_zero_half {I : Type*} [Fintype I] {θ : I → ℚ}
    (hθ : ∀ i : I, Int.fract (θ i) = 0 ∨ Int.fract (θ i) = 1 / 2)
    (hg : 3 ≤ Fintype.card I)
    (hk1 : 1 ≤ (Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2).card)
    (hk2 : (Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2).card < Fintype.card I) :
    1 ≤ sym2Age θ := by
  rw [sym2Age_of_fract_mem_zero_half hθ]
  set k := (Finset.univ.filter fun i : I ↦ Int.fract (θ i) = 1 / 2).card
  set g := Fintype.card I
  have hkq : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
  have hgkq : (1 : ℚ) ≤ (g : ℚ) - (k : ℚ) := by
    have hq : (k : ℚ) + 1 ≤ (g : ℚ) := by exact_mod_cast (hk2 : k + 1 ≤ g)
    linarith
  have hgq : (3 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg
  have hprod : 0 ≤ ((k : ℚ) - 1) * ((g : ℚ) - (k : ℚ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Closed-form symmetric-square deformation age
$\mathrm{age}_{\mathrm{Sym}^2}(c, 0, \dots, 0) = (n + 2) c$ on `Fin (n + 1)` for any rational
phase $c$ with $0 \le c$ and $2 c < 1$. -/
theorem sym2Age_fin_cases_const {n : ℕ} {c : ℚ} (hc0 : 0 ≤ c) (hc2 : 2 * c < 1) :
    sym2Age (Fin.cases c (fun _ : Fin n ↦ (0 : ℚ))) = ((n : ℚ) + 2) * c := by
  let θ : Fin (n + 1) → ℚ := Fin.cases c (fun _ ↦ 0)
  have hfc : Int.fract c = c := Int.fract_eq_self.mpr ⟨hc0, by linarith⟩
  have hf2c : Int.fract (c + c) = 2 * c := by
    have h := Int.fract_eq_self.mpr ⟨(by linarith : 0 ≤ c + c), (by linarith : c + c < 1)⟩
    linarith
  have hdiag : ∑ i : Fin (n + 1), Int.fract (θ i + θ i) = 2 * c := by
    rw [Fin.sum_univ_succ]; simp [θ, hf2c]
  have hpair : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), Int.fract (θ i + θ j) =
      2 * c + 2 * (n : ℚ) * c := by
    rw [Fin.sum_univ_succ]
    have h0 : ∑ j : Fin (n + 1), Int.fract (θ 0 + θ j) = 2 * c + (n : ℚ) * c := by
      rw [Fin.sum_univ_succ]; simp [θ, hf2c, hfc]
    have hsucc : ∑ i : Fin n, ∑ j : Fin (n + 1), Int.fract (θ i.succ + θ j) = (n : ℚ) * c := by
      have hi : ∀ i : Fin n, ∑ j : Fin (n + 1), Int.fract (θ i.succ + θ j) = c := fun i ↦ by
        rw [Fin.sum_univ_succ]; simp [θ, hfc]
      simp [hi]
    linarith
  have h2 := two_mul_sym2Age θ
  rw [hpair, hdiag] at h2
  linarith

/-- The Gaussian order-$4$ elliptic-factor phase family
$\theta_{\mathrm{Gauss}} = (\frac{1}{4}, 0, \dots, 0)$ on `Fin (n + 1)`. -/
def gaussianPhase (n : ℕ) : Fin (n + 1) → ℚ :=
  Fin.cases (1 / 4) (fun _ ↦ 0)

/-- Definitional unfolding of `gaussianPhase`. -/
theorem gaussianPhase_def (n : ℕ) : gaussianPhase n = Fin.cases (1 / 4) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem gaussianPhase_zero (n : ℕ) : gaussianPhase n 0 = 1 / 4 := by
  rfl

@[simp]
theorem gaussianPhase_succ (n : ℕ) (i : Fin n) : gaussianPhase n i.succ = 0 := by
  rfl

/-- Closed-form symmetric-square age $\mathrm{age}_{\mathrm{Sym}^2}(\theta_{\mathrm{Gauss}}) =
\frac{n + 2}{4}$ of `gaussianPhase n`. -/
@[simp]
theorem sym2Age_gaussianPhase (n : ℕ) : sym2Age (gaussianPhase n) = (n + 2 : ℚ) / 4 := by
  rw [gaussianPhase_def, sym2Age_fin_cases_const (by norm_num) (by norm_num)]; ring

/-- Canonicity threshold $\mathrm{age}_{\mathrm{Sym}^2}(\theta_{\mathrm{Gauss}}) \ge 1 \iff n \ge 2$
(genus $g = n + 1 \ge 3$) for `gaussianPhase n`. -/
theorem one_le_sym2Age_gaussianPhase_iff (n : ℕ) :
    1 ≤ sym2Age (gaussianPhase n) ↔ 2 ≤ n := by
  rw [sym2Age_gaussianPhase]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : (2 : ℚ) ≤ (n : ℚ)), fun h ↦ ?_⟩
  have hq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
  linarith

/-- The Eisenstein order-$6$ elliptic-factor phase family
$\theta_{\mathrm{Eis}} = (\frac{1}{6}, 0, \dots, 0)$ on `Fin (n + 1)`. -/
def eisensteinPhase (n : ℕ) : Fin (n + 1) → ℚ :=
  Fin.cases (1 / 6) (fun _ ↦ 0)

/-- Definitional unfolding of `eisensteinPhase`. -/
theorem eisensteinPhase_def (n : ℕ) : eisensteinPhase n = Fin.cases (1 / 6) (fun _ ↦ 0) := by
  rfl

@[simp]
theorem eisensteinPhase_zero (n : ℕ) : eisensteinPhase n 0 = 1 / 6 := by
  rfl

@[simp]
theorem eisensteinPhase_succ (n : ℕ) (i : Fin n) : eisensteinPhase n i.succ = 0 := by
  rfl

/-- Closed-form symmetric-square age $\mathrm{age}_{\mathrm{Sym}^2}(\theta_{\mathrm{Eis}}) =
\frac{n + 2}{6}$ of `eisensteinPhase n`. -/
@[simp]
theorem sym2Age_eisensteinPhase (n : ℕ) : sym2Age (eisensteinPhase n) = (n + 2 : ℚ) / 6 := by
  rw [eisensteinPhase_def, sym2Age_fin_cases_const (by norm_num) (by norm_num)]; ring

/-- Canonicity threshold $\mathrm{age}_{\mathrm{Sym}^2}(\theta_{\mathrm{Eis}}) \ge 1 \iff n \ge 4$
(genus $g = n + 1 \ge 5$) for `eisensteinPhase n`. -/
theorem one_le_sym2Age_eisensteinPhase_iff (n : ℕ) :
    1 ≤ sym2Age (eisensteinPhase n) ↔ 4 ≤ n := by
  rw [sym2Age_eisensteinPhase]
  refine ⟨fun h ↦ by exact_mod_cast (by linarith : (4 : ℚ) ≤ (n : ℚ)), fun h ↦ ?_⟩
  have hq : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast h
  linarith

end Strata

end TauCeti.AlgebraicGeometry.AbelianVariety
