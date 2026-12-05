module

public import PaperLib.NumberTheory.Cyclotomic.QuadraticResidue
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Cyclotomic Numbers of Order Two, Quadratic Period Equations, and Frobenius Descent

For primes $p \equiv 3 \pmod 4$, this module establishes the exact translation-intersection
cardinalities (cyclotomic numbers of order two) among unit quadratic residues $R_{p^s}$ and
nonresidues $N_{p^s}$ in $\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}/p^s\mathbb{Z}$ ($s \ge 1$), the
quadratic polynomial equations and discriminant formulas satisfied by the Gaussian quadratic periods
$\mathscr{R}_p(\beta)$ and $\mathscr{N}_p(\beta)$ over any integral domain, and the
positive-characteristic Frobenius action and quadratic-reciprocity descent over extensions of
$\mathbb{F}_\ell = \mathbb{Z}/\ell\mathbb{Z}$ (both at $\ell = 2$ and at odd primes $\ell \ne 2$).

## Main declarations

- `ZMod.card_vadd_quadResidues_inter_quadResidues_prime`,
  `ZMod.card_vadd_quadResidues_inter_quadNonresidues_prime`,
  `ZMod.card_vadd_quadResidues_inter_quadResidues_prime_pow`,
  `ZMod.card_vadd_quadResidues_inter_quadNonresidues_prime_pow`,
  `ZMod.card_vadd_quadNonresidues_inter_quadResidues_of_mem_quadNonresidues_prime_pow`:
  all eight cyclotomic numbers of order two in $\mathbb{Z}/p\mathbb{Z}$ and
  $\mathbb{Z}/p^s\mathbb{Z}$ for primes $p \equiv 3 \pmod 4$.
- `ZMod.quadPeriodRes_mul_quadPeriodNonres`, `ZMod.quadPeriodRes_sq_add_self_add`,
  `ZMod.quadPeriodNonres_sq_add_self_add`, `ZMod.quadPeriodRes_sub_quadPeriodNonres_sq`,
  `ZMod.two_mul_quadPeriodRes_add_one_sq`: quadratic equation $X^2 + X + (p + 1)/4 = 0$ and
  discriminant $(\mathscr{R}_p(\beta) - \mathscr{N}_p(\beta))^2 = -p$ over integral domains.
- `ZMod.quadPeriodRes_pow_char_of_isQuadResidue`,
  `ZMod.quadPeriodRes_mem_range_algebraMap_of_isQuadResidue`,
  `ZMod.quadPeriodRes_pow_char_of_isQuadNonresidue`,
  `ZMod.quadPeriodRes_sub_quadPeriodNonres_pow_char_of_isQuadNonresidue`:
  characteristic-$\ell$ Frobenius invariance, $\mathbb{F}_\ell$-rationality, and transposition.
- `ZMod.mod_eight_eq_seven_of_mod_four_eq_three_of_isQuadResidue_two`,
  `ZMod.pair_quadPeriodRes_quadPeriodNonres_eq_zero_one`,
  `ZMod.exists_isPrimitiveRoot_quadPeriodRes_eq_one_and_quadPeriodNonres_eq_zero`,
  `ZMod.mod_eight_eq_three_of_mod_four_eq_three_of_isQuadNonresidue_two`,
  `ZMod.quadPeriodRes_sq_add_self_add_one_eq_zero`: characteristic-$2$ period dichotomy.
- `ZMod.legendreSym_neg_prime_eq_of_mod_four_eq_three`,
  `ZMod.existsUnique_algebraMap_eq_quadPeriodRes_sub_quadPeriodNonres`,
  `ZMod.quadPeriodDiff_sq_eq_neg_prime_and_formulas`: odd-characteristic reciprocity and explicit
  $\mathbb{F}_\ell$ formulas for $\mathscr{R}_p(\beta)$ and $\mathscr{N}_p(\beta)$.
-/

public section

open scoped Finset Pointwise
open Polynomial

namespace ZMod

section CyclotomicNumbersOrderTwo

private lemma card_vadd_finset_eq {G : Type*} [AddGroup G] [DecidableEq G] (a : G)
    (S : Finset G) : #(a +ᵥ S) = #S := by
  rw [Finset.vadd_finset_def]
  exact Finset.card_image_of_injective S fun _ _ h ↦
    add_left_cancel ((vadd_eq_add a _).symm.trans (h.trans (vadd_eq_add a _)))

private lemma card_vadd_inter_eq_card_filter {G : Type*} [AddGroup G] [DecidableEq G] (a : G)
    (A B : Finset G) : #((a +ᵥ A) ∩ B) = #(A.filter fun x ↦ a + x ∈ B) := by
  rw [Finset.vadd_finset_def]
  refine (Finset.card_bij (fun x _ ↦ a + x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ add_left_cancel h) (fun y hy ↦ ?_)).symm
  · rcases Finset.mem_filter.mp hx with ⟨hxA, haxB⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hxA, rfl⟩, haxB⟩
  · rcases Finset.mem_inter.mp hy with ⟨hyA, hyB⟩
    rcases Finset.mem_image.mp hyA with ⟨x, hxA, rfl⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxA, hyB⟩, rfl⟩

private lemma card_vadd_inter_of_mul {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {A₁ A₂ B₁ B₂ : Finset (ZMod p)}
    (hA : ∀ x, x ∈ A₁ ↔ u * x ∈ A₂) (hB : ∀ y, y ∈ B₁ ↔ u * y ∈ B₂) (a : ZMod p) :
    #((a +ᵥ A₁) ∩ B₁) = #(((u * a) +ᵥ A₂) ∩ B₂) := by
  rw [card_vadd_inter_eq_card_filter, card_vadd_inter_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ u * x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hu h) (fun y hy ↦ ?_)
  · rcases Finset.mem_filter.mp hx with ⟨hxA, haxB⟩
    exact Finset.mem_filter.mpr ⟨(hA x).mp hxA, mul_add u a x ▸ (hB (a + x)).mp haxB⟩
  · rcases Finset.mem_filter.mp hy with ⟨hyA, huyB⟩
    refine ⟨u⁻¹ * y, Finset.mem_filter.mpr ⟨?_, ?_⟩,
      by rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]⟩
    · exact (hA (u⁻¹ * y)).mpr (by rwa [← mul_assoc, mul_inv_cancel₀ hu, one_mul])
    · refine (hB (a + u⁻¹ * y)).mpr ?_
      rwa [mul_add, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

private lemma card_one_vadd_quadNonresidues_inter_eq {p : ℕ} [Fact p.Prime] :
    #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p) =
      #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadNonresidues p) := by
  rw [card_vadd_inter_eq_card_filter, card_vadd_inter_eq_card_filter]
  refine Finset.card_bij (fun x _ ↦ x⁻¹) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ inv_injective h) (fun y hy ↦ ?_)
  · rcases Finset.mem_filter.mp hx with ⟨hxN, h1xR⟩
    have hxN' := mem_quadNonresidues.mp hxN
    have heq : 1 + x⁻¹ = x⁻¹ * (1 + x) := by
      calc 1 + x⁻¹ = x⁻¹ * x + x⁻¹ * 1 := by rw [inv_mul_cancel₀ hxN'.isUnit.ne_zero, mul_one]
        _ = x⁻¹ * (1 + x) := by ring
    exact Finset.mem_filter.mpr ⟨mem_quadNonresidues.mpr hxN'.inv,
      mem_quadNonresidues.mpr (heq ▸ hxN'.inv.mul_isQuadResidue (mem_quadResidues.mp h1xR))⟩
  · rcases Finset.mem_filter.mp hy with ⟨hyN, h1yN⟩
    have hyN' := mem_quadNonresidues.mp hyN
    have heq : 1 + y⁻¹ = y⁻¹ * (1 + y) := by
      calc 1 + y⁻¹ = y⁻¹ * y + y⁻¹ * 1 := by rw [inv_mul_cancel₀ hyN'.isUnit.ne_zero, mul_one]
        _ = y⁻¹ * (1 + y) := by ring
    exact ⟨y⁻¹, Finset.mem_filter.mpr ⟨mem_quadNonresidues.mpr hyN'.inv,
      mem_quadResidues.mpr (heq ▸ hyN'.inv.mul_isQuadNonresidue (mem_quadNonresidues.mp h1yN))⟩,
      inv_inv y⟩

private lemma card_one_vadd_quadNonresidues_inter_add {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p) +
      #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadNonresidues p) = (p - 3) / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hm1 : (-1 : ZMod p) ∈ quadNonresidues p :=
    mem_quadNonresidues.mpr (isQuadNonresidue_neg_one_of_mod_four_eq_three hp4)
  have hdisj : Disjoint (((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p)
      (((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadNonresidues p) :=
    (disjoint_quadResidues_quadNonresidues p).mono Finset.inter_subset_right
      Finset.inter_subset_right
  rw [← Finset.card_union_of_disjoint hdisj,
    ← Finset.inter_union_distrib_left, quadResidues_union_quadNonresidues]
  have hfilter : (((1 : ZMod p) +ᵥ quadNonresidues p) ∩ unitFinset p) =
      ((1 : ZMod p) +ᵥ (quadNonresidues p).erase (-1)) := by
    ext y
    simp only [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image, Finset.mem_erase,
      mem_unitFinset, isUnit_iff_ne_zero, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxN, rfl⟩, hy0⟩
      exact ⟨x, ⟨fun hxm1 ↦ hy0 (by rw [hxm1, add_neg_cancel]), hxN⟩, rfl⟩
    · rintro ⟨x, ⟨hxm1, hxN⟩, rfl⟩
      exact ⟨⟨x, hxN, rfl⟩, fun h0 ↦ hxm1 (by linear_combination h0)⟩
  rw [hfilter, card_vadd_finset_eq, Finset.card_erase_of_mem hm1, card_quadNonresidues_prime hp2]
  omega

private lemma card_one_vadd_quadNonresidues_inter_quadResidues {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p) = (p - 3) / 4 := by
  have h := card_one_vadd_quadNonresidues_inter_eq (p := p)
  have hsum := card_one_vadd_quadNonresidues_inter_add hp4
  omega

private lemma card_one_vadd_quadNonresidues_inter_quadNonresidues {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    #(((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadNonresidues p) = (p - 3) / 4 :=
  card_one_vadd_quadNonresidues_inter_eq.symm.trans
    (card_one_vadd_quadNonresidues_inter_quadResidues hp4)

private lemma card_one_vadd_quadResidues_inter_quadResidues {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    #(((1 : ZMod p) +ᵥ quadResidues p) ∩ quadResidues p) = (p - 3) / 4 := by
  have hp2 : p ≠ 2 := by omega
  have h1R : (1 : ZMod p) ∈ quadResidues p := mem_quadResidues.mpr (isQuadResidue_one p)
  have hunion :
      (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadResidues p) ∪
        (((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p) =
          (quadResidues p).erase 1 := by
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image,
      Finset.mem_erase, vadd_eq_add]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨x, hxR, rfl⟩, hyR⟩ | ⟨⟨x, hxN, rfl⟩, hyR⟩)
      · exact ⟨fun h1 ↦ not_isQuadResidue_zero
          ((by linear_combination h1 : x = 0) ▸ mem_quadResidues.mp hxR), hyR⟩
      · exact ⟨fun h1 ↦ not_isQuadNonresidue_zero
          ((by linear_combination h1 : x = 0) ▸ mem_quadNonresidues.mp hxN), hyR⟩
    · rintro ⟨hy1, hyR⟩
      rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hy1)) with hxR | hxN
      · exact Or.inl ⟨⟨y - 1, mem_quadResidues.mpr hxR, add_sub_cancel 1 y⟩, hyR⟩
      · exact Or.inr ⟨⟨y - 1, mem_quadNonresidues.mpr hxN, add_sub_cancel 1 y⟩, hyR⟩
  have hdisj : Disjoint (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadResidues p)
      (((1 : ZMod p) +ᵥ quadNonresidues p) ∩ quadResidues p) := by
    refine Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_
    have hy1' := (Finset.mem_inter.mp hy1).1
    have hy2' := (Finset.mem_inter.mp hy2).1
    rw [Finset.vadd_finset_def, Finset.mem_image] at hy1' hy2'
    rcases hy1' with ⟨x₁, hx₁, hx₁_eq⟩
    rcases hy2' with ⟨x₂, hx₂, hx₂_eq⟩
    rw [vadd_eq_add] at hx₁_eq hx₂_eq
    have hxeq : x₁ = x₂ := add_left_cancel (hx₁_eq.trans hx₂_eq.symm)
    exact (mem_quadResidues.mp hx₁).not_isQuadNonresidue (hxeq ▸ mem_quadNonresidues.mp hx₂)
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_one_vadd_quadNonresidues_inter_quadResidues hp4,
    Finset.card_erase_of_mem h1R, card_quadResidues_prime hp2] at hcard
  omega

private lemma card_one_vadd_quadResidues_inter_quadNonresidues {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) :
    #(((1 : ZMod p) +ᵥ quadResidues p) ∩ quadNonresidues p) = (p + 1) / 4 := by
  have hp2 : p ≠ 2 := by omega
  have hm1N : (-1 : ZMod p).IsQuadNonresidue := isQuadNonresidue_neg_one_of_mod_four_eq_three hp4
  have hunion :
      (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadResidues p) ∪
        (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadNonresidues p) =
          (1 : ZMod p) +ᵥ quadResidues p := by
    rw [← Finset.inter_union_distrib_left, quadResidues_union_quadNonresidues]
    refine Finset.inter_eq_left.mpr fun y hy ↦ ?_
    rw [Finset.vadd_finset_def, Finset.mem_image] at hy
    rcases hy with ⟨x, hxR, rfl⟩
    rw [vadd_eq_add, mem_unitFinset, isUnit_iff_ne_zero]
    exact fun h0 ↦ (mem_quadResidues.mp hxR).not_isQuadNonresidue
      ((by linear_combination h0 : x = -1) ▸ hm1N)
  have hdisj : Disjoint (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadResidues p)
      (((1 : ZMod p) +ᵥ quadResidues p) ∩ quadNonresidues p) :=
    (disjoint_quadResidues_quadNonresidues p).mono Finset.inter_subset_right
      Finset.inter_subset_right
  have hcard := congr_arg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj,
    card_one_vadd_quadResidues_inter_quadResidues hp4, card_vadd_finset_eq,
    card_quadResidues_prime hp2] at hcard
  have hp_ge : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  omega

private lemma mul_mem_quadResidues_iff_of_isQuadResidue {p : ℕ} {u x : ZMod p} [NeZero p]
    (hu : u.IsQuadResidue) : x ∈ quadResidues p ↔ u * x ∈ quadResidues p := by
  rw [mem_quadResidues, mem_quadResidues, isQuadResidue_mul_iff_right hu]

private lemma mul_mem_quadNonresidues_iff_of_isQuadResidue {p : ℕ} {u x : ZMod p} [NeZero p]
    (hu : u.IsQuadResidue) : x ∈ quadNonresidues p ↔ u * x ∈ quadNonresidues p := by
  rw [mem_quadNonresidues, mem_quadNonresidues, isQuadNonresidue_mul_iff_right hu]

private lemma mul_mem_quadNonresidues_iff_of_isQuadNonresidue {p : ℕ} [Fact p.Prime] {u x : ZMod p}
    (hu : u.IsQuadNonresidue) : x ∈ quadResidues p ↔ u * x ∈ quadNonresidues p := by
  simp only [mem_quadResidues, mem_quadNonresidues]
  refine ⟨hu.mul_isQuadResidue, fun h ↦ ?_⟩
  have h' := hu.inv.mul_isQuadNonresidue h
  rwa [← mul_assoc, inv_mul_cancel₀ hu.isUnit.ne_zero, one_mul] at h'

private lemma mul_mem_quadResidues_iff_of_isQuadNonresidue {p : ℕ} [Fact p.Prime] {u x : ZMod p}
    (hu : u.IsQuadNonresidue) : x ∈ quadNonresidues p ↔ u * x ∈ quadResidues p := by
  simp only [mem_quadResidues, mem_quadNonresidues]
  refine ⟨hu.mul_isQuadNonresidue, fun h ↦ ?_⟩
  have h' := hu.inv.mul_isQuadResidue h
  rwa [← mul_assoc, inv_mul_cancel₀ hu.isUnit.ne_zero, one_mul] at h'

/-- For a prime $p \equiv 3 \pmod 4$ and $r \in R_p$, $|(r + R_p) \cap R_p| = (p - 3)/4$. -/
theorem card_vadd_quadResidues_inter_quadResidues_prime {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {r : ZMod p} (hr : r ∈ quadResidues p) :
    #((r +ᵥ quadResidues p) ∩ quadResidues p) = (p - 3) / 4 := by
  have hrR := mem_quadResidues.mp hr
  have h := card_vadd_inter_of_mul hrR.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadResidue hrR.inv)
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadResidue hrR.inv) r
  rwa [inv_mul_cancel₀ hrR.isUnit.ne_zero, card_one_vadd_quadResidues_inter_quadResidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $r \in R_p$, $|(r + N_p) \cap R_p| = (p - 3)/4$. -/
theorem card_vadd_quadNonresidues_inter_quadResidues_prime {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {r : ZMod p} (hr : r ∈ quadResidues p) :
    #((r +ᵥ quadNonresidues p) ∩ quadResidues p) = (p - 3) / 4 := by
  have hrR := mem_quadResidues.mp hr
  have h := card_vadd_inter_of_mul hrR.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadResidue hrR.inv)
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadResidue hrR.inv) r
  rwa [inv_mul_cancel₀ hrR.isUnit.ne_zero,
    card_one_vadd_quadNonresidues_inter_quadResidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $r \in R_p$, $|(r + N_p) \cap N_p| = (p - 3)/4$. -/
theorem card_vadd_quadNonresidues_inter_quadNonresidues_prime {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) {r : ZMod p} (hr : r ∈ quadResidues p) :
    #((r +ᵥ quadNonresidues p) ∩ quadNonresidues p) = (p - 3) / 4 := by
  have hrR := mem_quadResidues.mp hr
  have h := card_vadd_inter_of_mul hrR.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadResidue hrR.inv)
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadResidue hrR.inv) r
  rwa [inv_mul_cancel₀ hrR.isUnit.ne_zero,
    card_one_vadd_quadNonresidues_inter_quadNonresidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $r \in R_p$, $|(r + R_p) \cap N_p| = (p + 1)/4$. -/
theorem card_vadd_quadResidues_inter_quadNonresidues_prime {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {r : ZMod p} (hr : r ∈ quadResidues p) :
    #((r +ᵥ quadResidues p) ∩ quadNonresidues p) = (p + 1) / 4 := by
  have hrR := mem_quadResidues.mp hr
  have h := card_vadd_inter_of_mul hrR.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadResidue hrR.inv)
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadResidue hrR.inv) r
  rwa [inv_mul_cancel₀ hrR.isUnit.ne_zero,
    card_one_vadd_quadResidues_inter_quadNonresidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $n \in N_p$, $|(n + N_p) \cap N_p| = (p - 3)/4$. -/
theorem card_vadd_quadNonresidues_inter_quadNonresidues_of_mem_quadNonresidues_prime {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {n : ZMod p} (hn : n ∈ quadNonresidues p) :
    #((n +ᵥ quadNonresidues p) ∩ quadNonresidues p) = (p - 3) / 4 := by
  have hnN := mem_quadNonresidues.mp hn
  have h := card_vadd_inter_of_mul hnN.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadNonresidue hnN.inv)
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadNonresidue hnN.inv) n
  rwa [inv_mul_cancel₀ hnN.isUnit.ne_zero, card_one_vadd_quadResidues_inter_quadResidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $n \in N_p$, $|(n + R_p) \cap R_p| = (p - 3)/4$. -/
theorem card_vadd_quadResidues_inter_quadResidues_of_mem_quadNonresidues_prime {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {n : ZMod p} (hn : n ∈ quadNonresidues p) :
    #((n +ᵥ quadResidues p) ∩ quadResidues p) = (p - 3) / 4 := by
  have hnN := mem_quadNonresidues.mp hn
  have h := card_vadd_inter_of_mul hnN.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadNonresidue hnN.inv)
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadNonresidue hnN.inv) n
  rwa [inv_mul_cancel₀ hnN.isUnit.ne_zero,
    card_one_vadd_quadNonresidues_inter_quadNonresidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $n \in N_p$, $|(n + R_p) \cap N_p| = (p - 3)/4$. -/
theorem card_vadd_quadResidues_inter_quadNonresidues_of_mem_quadNonresidues_prime {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {n : ZMod p} (hn : n ∈ quadNonresidues p) :
    #((n +ᵥ quadResidues p) ∩ quadNonresidues p) = (p - 3) / 4 := by
  have hnN := mem_quadNonresidues.mp hn
  have h := card_vadd_inter_of_mul hnN.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadNonresidue hnN.inv)
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadNonresidue hnN.inv) n
  rwa [inv_mul_cancel₀ hnN.isUnit.ne_zero,
    card_one_vadd_quadNonresidues_inter_quadResidues hp4] at h

/-- For a prime $p \equiv 3 \pmod 4$ and $n \in N_p$, $|(n + N_p) \cap R_p| = (p + 1)/4$. -/
theorem card_vadd_quadNonresidues_inter_quadResidues_of_mem_quadNonresidues_prime {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {n : ZMod p} (hn : n ∈ quadNonresidues p) :
    #((n +ᵥ quadNonresidues p) ∩ quadResidues p) = (p + 1) / 4 := by
  have hnN := mem_quadNonresidues.mp hn
  have h := card_vadd_inter_of_mul hnN.inv.isUnit.ne_zero
    (fun _ ↦ mul_mem_quadResidues_iff_of_isQuadNonresidue hnN.inv)
    (fun _ ↦ mul_mem_quadNonresidues_iff_of_isQuadNonresidue hnN.inv) n
  rwa [inv_mul_cancel₀ hnN.isUnit.ne_zero,
    card_one_vadd_quadResidues_inter_quadNonresidues hp4] at h

private lemma card_vadd_inter_prime_pow_of_preimage {p s : ℕ} [Fact p.Prime] (hs : 1 ≤ s)
    {A₀ B₀ : Finset (ZMod p)} {A B : Finset (ZMod (p ^ s))}
    (hA : ∀ z, z ∈ A ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ∈ A₀)
    (hB : ∀ z, z ∈ B ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) z ∈ B₀)
    (a : ZMod (p ^ s)) :
    #((a +ᵥ A) ∩ B) =
      #(((ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a) +ᵥ A₀) ∩ B₀) * p ^ (s - 1) := by
  let π : ZMod (p ^ s) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p)
  have himg : ((a +ᵥ A) ∩ B) = (((π a +ᵥ A₀) ∩ B₀) ×ˢ Finset.range (p ^ (s - 1))).image
      (fun z : ZMod p × ℕ ↦ ((z.1.val + p * z.2 : ℕ) : ZMod (p ^ s))) := by
    ext y
    have hmem : y ∈ (a +ᵥ A) ∩ B ↔ π y ∈ (π a +ᵥ A₀) ∩ B₀ := by
      simp only [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image, vadd_eq_add, hA, hB]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hxA₀, rfl⟩, hyB₀⟩; exact ⟨⟨π x, hxA₀, (map_add π a x).symm⟩, hyB₀⟩
      · rintro ⟨⟨x₀, hxA₀, hx_eq⟩, hyB₀⟩
        exact ⟨⟨y - a, (by rw [map_sub, ← hx_eq, add_sub_cancel_left] : π (y - a) = x₀) ▸ hxA₀,
          add_sub_cancel a y⟩, hyB₀⟩
    rw [hmem]
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    refine ⟨fun hy ↦ ?_, ?_⟩
    · have hlt : y.val / p < p ^ (s - 1) := by
        have hpk : p * p ^ (s - 1) = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
        exact Nat.div_lt_of_lt_mul (hpk.symm ▸ y.val_lt)
      have hπy : (π y).val = y.val % p := by
        have h1 : π y = (y.val : ZMod p) := by
          dsimp only [π]; conv_lhs => rw [← y.natCast_zmod_val, map_natCast]
        rw [h1, val_natCast]
      exact ⟨π y, y.val / p, ⟨hy, hlt⟩, by rw [hπy, Nat.mod_add_div, natCast_zmod_val]⟩
    · rintro ⟨x, lam, ⟨hx, -⟩, rfl⟩
      have hπ : π ((x.val + p * lam : ℕ) : ZMod (p ^ s)) = x := by
        dsimp only [π]; rw [map_natCast, Nat.cast_add, Nat.cast_mul, natCast_self, zero_mul,
          add_zero, natCast_zmod_val]
      rwa [hπ]
  rw [himg, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  exact (injOn_prime_pow_add_lift hs).mono fun _ hz ↦ by
    simp only [Finset.mem_coe, Finset.mem_product] at hz ⊢; exact ⟨Finset.mem_univ _, hz.2⟩

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $r \in R_{p^s}$,
$|(r + R_{p^s}) \cap R_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadResidues_inter_quadResidues_prime_pow {p s : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hs : 1 ≤ s) {r : ZMod (p ^ s)} (hr : r ∈ quadResidues (p ^ s)) :
    #((r +ᵥ quadResidues (p ^ s)) ∩ quadResidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hR hR r,
    card_vadd_quadResidues_inter_quadResidues_prime hp4 ((hR r).mp hr)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $r \in R_{p^s}$,
$|(r + N_{p^s}) \cap R_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadNonresidues_inter_quadResidues_prime_pow {p s : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hs : 1 ≤ s) {r : ZMod (p ^ s)} (hr : r ∈ quadResidues (p ^ s)) :
    #((r +ᵥ quadNonresidues (p ^ s)) ∩ quadResidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hN hR r,
    card_vadd_quadNonresidues_inter_quadResidues_prime hp4 ((hR r).mp hr)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $r \in R_{p^s}$,
$|(r + N_{p^s}) \cap N_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadNonresidues_inter_quadNonresidues_prime_pow {p s : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hs : 1 ≤ s) {r : ZMod (p ^ s)} (hr : r ∈ quadResidues (p ^ s)) :
    #((r +ᵥ quadNonresidues (p ^ s)) ∩ quadNonresidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hN hN r,
    card_vadd_quadNonresidues_inter_quadNonresidues_prime hp4 ((hR r).mp hr)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $r \in R_{p^s}$,
$|(r + R_{p^s}) \cap N_{p^s}| = \frac{p + 1}{4} p^{s - 1}$. -/
theorem card_vadd_quadResidues_inter_quadNonresidues_prime_pow {p s : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hs : 1 ≤ s) {r : ZMod (p ^ s)} (hr : r ∈ quadResidues (p ^ s)) :
    #((r +ᵥ quadResidues (p ^ s)) ∩ quadNonresidues (p ^ s)) = (p + 1) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hR hN r,
    card_vadd_quadResidues_inter_quadNonresidues_prime hp4 ((hR r).mp hr)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $n \in N_{p^s}$,
$|(n + N_{p^s}) \cap N_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadNonresidues_inter_quadNonresidues_of_mem_quadNonresidues_prime_pow {p s : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hs : 1 ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ quadNonresidues (p ^ s)) :
    #((n +ᵥ quadNonresidues (p ^ s)) ∩ quadNonresidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hN hN n,
    card_vadd_quadNonresidues_inter_quadNonresidues_of_mem_quadNonresidues_prime hp4 ((hN n).mp hn)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $n \in N_{p^s}$,
$|(n + R_{p^s}) \cap R_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadResidues_inter_quadResidues_of_mem_quadNonresidues_prime_pow {p s : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hs : 1 ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ quadNonresidues (p ^ s)) :
    #((n +ᵥ quadResidues (p ^ s)) ∩ quadResidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hR hR n,
    card_vadd_quadResidues_inter_quadResidues_of_mem_quadNonresidues_prime hp4 ((hN n).mp hn)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $n \in N_{p^s}$,
$|(n + R_{p^s}) \cap N_{p^s}| = \frac{p - 3}{4} p^{s - 1}$. -/
theorem card_vadd_quadResidues_inter_quadNonresidues_of_mem_quadNonresidues_prime_pow {p s : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hs : 1 ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ quadNonresidues (p ^ s)) :
    #((n +ᵥ quadResidues (p ^ s)) ∩ quadNonresidues (p ^ s)) = (p - 3) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hR hN n,
    card_vadd_quadResidues_inter_quadNonresidues_of_mem_quadNonresidues_prime hp4 ((hN n).mp hn)]

/-- For prime $p \equiv 3 \pmod 4$, $s \ge 1$, and $n \in N_{p^s}$,
$|(n + N_{p^s}) \cap R_{p^s}| = \frac{p + 1}{4} p^{s - 1}$. -/
theorem card_vadd_quadNonresidues_inter_quadResidues_of_mem_quadNonresidues_prime_pow {p s : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) (hs : 1 ≤ s) {n : ZMod (p ^ s)}
    (hn : n ∈ quadNonresidues (p ^ s)) :
    #((n +ᵥ quadNonresidues (p ^ s)) ∩ quadResidues (p ^ s)) = (p + 1) / 4 * p ^ (s - 1) := by
  have hR := mem_quadResidues_iff_castHom_prime_pow (p := p) (by omega) hs
  have hN := mem_quadNonresidues_iff_castHom_prime_pow (p := p) (by omega) hs
  rw [card_vadd_inter_prime_pow_of_preimage hs hN hR n,
    card_vadd_quadNonresidues_inter_quadResidues_of_mem_quadNonresidues_prime hp4 ((hN n).mp hn)]

/-- Rewriting translated intersections from `Finset.image (a + ·)` to pointwise `a +ᵥ S`. -/
theorem image_add_inter_eq_vadd_inter {m : ℕ} (a : ZMod m) (S T : Finset (ZMod m)) :
    S.image (a + ·) ∩ T = (a +ᵥ S) ∩ T := by rw [Finset.vadd_finset_def]; rfl

/-- Concrete witness at $p = 7 \equiv 3 \pmod 4$: $|(1 + R_7) \cap N_7| = 2$. -/
theorem card_vadd_quadResidues_inter_quadNonresidues_seven_witness :
    #(((1 : ZMod 7) +ᵥ quadResidues 7) ∩ quadNonresidues 7) = 2 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h1 : (1 : ZMod 7) ∈ quadResidues 7 := mem_quadResidues.mpr (isQuadResidue_one 7)
  rw [card_vadd_quadResidues_inter_quadNonresidues_prime (by decide) h1]

end CyclotomicNumbersOrderTwo

section QuadraticPeriodEquations

private lemma card_add_fiber_quadResidues_quadNonresidues {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (z : ZMod p) :
    #((quadResidues p ×ˢ quadNonresidues p).filter fun rn ↦ rn.1 + rn.2 = z) =
      if z = 0 then (p - 1) / 2 else (p - 3) / 4 := by
  have hp2 : p ≠ 2 := by omega
  have hbij : #((quadResidues p ×ˢ quadNonresidues p).filter fun rn ↦ rn.1 + rn.2 = z) =
      #((z +ᵥ quadResidues p) ∩ quadResidues p) := by
    refine Finset.card_bij (fun rn _ ↦ rn.1) (fun rn hrn ↦ ?_) (fun a ha b hb h ↦ ?_)
      (fun r hr ↦ ?_)
    · rcases Finset.mem_filter.mp hrn with ⟨hrn_prod, hsum⟩
      rcases Finset.mem_product.mp hrn_prod with ⟨hr, hn⟩
      refine Finset.mem_inter.mpr ⟨?_, hr⟩
      rw [Finset.vadd_finset_def, Finset.mem_image]
      refine ⟨-rn.2, mem_quadResidues.mpr
        ((isQuadResidue_neg_iff_isQuadNonresidue hp4 rn.2).mpr (mem_quadNonresidues.mp hn)), ?_⟩
      rw [vadd_eq_add, ← hsum, add_neg_cancel_right]
    · rcases Finset.mem_filter.mp ha with ⟨_, hsa⟩
      rcases Finset.mem_filter.mp hb with ⟨_, hsb⟩
      ext
      · exact h
      · exact add_left_cancel (h ▸ hsa.trans hsb.symm)
    · rcases Finset.mem_inter.mp hr with ⟨hr_vadd, hrR⟩
      rw [Finset.vadd_finset_def, Finset.mem_image] at hr_vadd
      rcases hr_vadd with ⟨x, hxR, hx_eq⟩
      rw [vadd_eq_add] at hx_eq
      refine ⟨(r, -x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrR, ?_⟩, ?_⟩, rfl⟩
      · exact mem_quadNonresidues.mpr
          ((isQuadNonresidue_neg_iff_isQuadResidue hp4 x).mpr (mem_quadResidues.mp hxR))
      · rw [← hx_eq]
        ring
  rw [hbij]
  split_ifs with hz
  · subst hz
    have h0v : (0 : ZMod p) +ᵥ quadResidues p = quadResidues p := by
      ext x; simp [Finset.vadd_finset_def]
    rw [h0v, Finset.inter_self, card_quadResidues_prime hp2]
  · rcases isUnit_iff_isQuadResidue_or_isQuadNonresidue.mp (isUnit_iff_ne_zero.mpr hz) with
      hzR | hzN
    · exact card_vadd_quadResidues_inter_quadResidues_prime hp4 (mem_quadResidues.mpr hzR)
    · exact card_vadd_quadResidues_inter_quadResidues_of_mem_quadNonresidues_prime hp4
        (mem_quadNonresidues.mpr hzN)

/-- Over any integral domain $K$, for a prime $p \equiv 3 \pmod 4$ and a primitive $p$-th root of
unity $\beta \in K$, $\mathscr{R}_p(\beta)\mathscr{N}_p(\beta) = \frac{p + 1}{4}$. -/
theorem quadPeriodRes_mul_quadPeriodNonres {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodRes p β * quadPeriodNonres p β = (((p + 1) / 4 : ℕ) : K) := by
  have hp : p.Prime := Fact.out
  rw [quadPeriodRes_def, quadPeriodNonres_def, Finset.sum_mul_sum, ← Finset.sum_product']
  have hpow : ∑ rn ∈ quadResidues p ×ˢ quadNonresidues p, β ^ rn.1.val * β ^ rn.2.val =
      ∑ rn ∈ quadResidues p ×ˢ quadNonresidues p, β ^ (rn.1 + rn.2).val :=
    Finset.sum_congr rfl fun rn _ ↦ pow_val_mul_pow_val_eq hβ.pow_eq_one rn.1 rn.2
  rw [hpow, ← Finset.sum_fiberwise_of_maps_to
    (fun (rn : ZMod p × ZMod p) _ ↦ Finset.mem_univ (rn.1 + rn.2))
    (fun rn ↦ β ^ (rn.1 + rn.2).val)]
  have hinner : ∀ z ∈ (Finset.univ : Finset (ZMod p)),
      (∑ rn ∈ (quadResidues p ×ˢ quadNonresidues p).filter (fun rn ↦ rn.1 + rn.2 = z),
        β ^ (rn.1 + rn.2).val) =
        (#((quadResidues p ×ˢ quadNonresidues p).filter (fun rn ↦ rn.1 + rn.2 = z)) : K) *
          β ^ z.val := fun z _ ↦ by
    rw [Finset.sum_congr rfl (fun rn hrn ↦ by rw [(Finset.mem_filter.mp hrn).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hinner,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
    card_add_fiber_quadResidues_quadNonresidues hp4 0, val_zero, pow_zero, mul_one]
  simp only [↓reduceIte]
  have herase :
      ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0,
        (#((quadResidues p ×ˢ quadNonresidues p).filter (fun rn ↦ rn.1 + rn.2 = z)) : K) *
          β ^ z.val =
      (((p - 3) / 4 : ℕ) : K) * ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, β ^ z.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [card_add_fiber_quadResidues_quadNonresidues hp4 z]; simp [(Finset.mem_erase.mp hz).1]
  have hunit_sum : ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, β ^ z.val = -1 := by
    have hunit : (Finset.univ : Finset (ZMod p)).erase 0 = unitFinset p := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, mem_unitFinset, isUnit_iff_ne_zero]
    rw [hunit, ← quadResidues_union_quadNonresidues,
      Finset.sum_union (disjoint_quadResidues_quadNonresidues p), ← quadPeriodRes_def,
      ← quadPeriodNonres_def]
    exact quadPeriodRes_add_quadPeriodNonres hβ
  have hnat : ((p - 1) / 2 : ℕ) = (p - 3) / 4 + (p + 1) / 4 := by have := hp.two_le; omega
  rw [herase, hunit_sum, hnat, Nat.cast_add]
  ring

/-- Over an integral domain $K$, for prime $p \equiv 3 \pmod 4$ and primitive $p$-th root $\beta$,
$\mathscr{R}_p(\beta)^2 + \mathscr{R}_p(\beta) + \frac{p + 1}{4} = 0$. -/
theorem quadPeriodRes_sq_add_self_add {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodRes p β ^ 2 + quadPeriodRes p β + (((p + 1) / 4 : ℕ) : K) = 0 := by
  linear_combination quadPeriodRes p β * quadPeriodRes_add_quadPeriodNonres hβ -
    quadPeriodRes_mul_quadPeriodNonres hp4 hβ

/-- Over an integral domain $K$, for prime $p \equiv 3 \pmod 4$ and primitive $p$-th root $\beta$,
$\mathscr{N}_p(\beta)^2 + \mathscr{N}_p(\beta) + \frac{p + 1}{4} = 0$. -/
theorem quadPeriodNonres_sq_add_self_add {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodNonres p β ^ 2 + quadPeriodNonres p β + (((p + 1) / 4 : ℕ) : K) = 0 := by
  linear_combination quadPeriodNonres p β * quadPeriodRes_add_quadPeriodNonres hβ -
    quadPeriodRes_mul_quadPeriodNonres hp4 hβ

/-- Over an integral domain $K$, for prime $p \equiv 3 \pmod 4$ and primitive $p$-th root $\beta$,
$(\mathscr{R}_p(\beta) - \mathscr{N}_p(\beta))^2 = -p$. -/
theorem quadPeriodRes_sub_quadPeriodNonres_sq {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    (quadPeriodRes p β - quadPeriodNonres p β) ^ 2 = -(p : K) := by
  have hp1 : 4 * ((p + 1) / 4) = p + 1 := by omega
  have hpK : (4 : K) * (((p + 1) / 4 : ℕ) : K) = (p : K) + 1 := by
    have hcast := congr_arg (Nat.cast (R := K)) hp1
    push_cast at hcast
    exact hcast
  linear_combination
    (quadPeriodRes p β + quadPeriodNonres p β - 1) * quadPeriodRes_add_quadPeriodNonres hβ -
      4 * quadPeriodRes_mul_quadPeriodNonres hp4 hβ - hpK

/-- Over an integral domain $K$, for prime $p \equiv 3 \pmod 4$ and primitive $p$-th root $\beta$,
$(2\mathscr{R}_p(\beta) + 1)^2 = -p$. -/
theorem two_mul_quadPeriodRes_add_one_sq {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    (2 * quadPeriodRes p β + 1) ^ 2 = -(p : K) := by
  have hdiff : 2 * quadPeriodRes p β + 1 = quadPeriodRes p β - quadPeriodNonres p β := by
    linear_combination quadPeriodRes_add_quadPeriodNonres hβ
  rw [hdiff, quadPeriodRes_sub_quadPeriodNonres_sq hp4 hβ]

/-- Over an integral domain $K$, for prime $p \equiv 3 \pmod 4$ and primitive $p$-th root $\beta$,
$(2\mathscr{N}_p(\beta) + 1)^2 = -p$. -/
theorem two_mul_quadPeriodNonres_add_one_sq {K : Type*} [CommRing K] [IsDomain K] {p : ℕ}
    [Fact p.Prime] (hp4 : p % 4 = 3) {β : K} (hβ : IsPrimitiveRoot β p) :
    (2 * quadPeriodNonres p β + 1) ^ 2 = -(p : K) := by
  have hdiff : 2 * quadPeriodNonres p β + 1 = -(quadPeriodRes p β - quadPeriodNonres p β) := by
    linear_combination quadPeriodRes_add_quadPeriodNonres hβ
  rw [hdiff, neg_sq, quadPeriodRes_sub_quadPeriodNonres_sq hp4 hβ]

end QuadraticPeriodEquations

section FrobeniusAndReciprocity

/-- In an integral domain $K$ that is a $\mathbb{Z}/\ell\mathbb{Z}$-algebra ($\ell$ prime), an
element $x \in K$ lies in $\mathrm{im}(\mathbb{Z}/\ell\mathbb{Z} \to K)$ if and only if
$x^\ell = x$. -/
theorem mem_range_algebraMap_iff_pow_eq_self {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*}
    [CommRing K] [IsDomain K] [Algebra (ZMod ℓ) K] (x : K) :
    x ∈ (algebraMap (ZMod ℓ) K).range ↔ x ^ ℓ = x := by
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]
  · classical
    have hprime : ℓ.Prime := Fact.out
    have hinj : Function.Injective (algebraMap (ZMod ℓ) K) :=
      RingHom.injective (algebraMap (ZMod ℓ) K)
    let P : K[X] := X ^ ℓ - X
    have hdeg : P.natDegree = ℓ := natDegree_X_pow_sub_X hprime.one_lt
    have hP0 : P ≠ 0 := X_pow_sub_X_ne_zero hprime.one_lt
    let S : Finset K := Finset.univ.image (algebraMap (ZMod ℓ) K)
    have hcardS : #S = ℓ := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    have hsub : S ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨a, -, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]
      simp [P, ← map_pow, ZMod.pow_card]
    have hle : #P.roots.toFinset ≤ ℓ :=
      (Multiset.toFinset_card_le _).trans ((card_roots' P).trans_eq hdeg)
    have hx_mem : x ∈ S := Finset.eq_of_subset_of_card_le hsub (hcardS ▸ hle) ▸ by
      rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def]; simp [P, hx]
    rcases Finset.mem_image.mp hx_mem with ⟨a, -, ha⟩
    exact ⟨a, ha⟩

/-- In characteristic $\ell$, $\mathscr{R}_p(\beta)^\ell =
\mathscr{R}_p(\beta^{\widetilde{\ell \bmod p}})$ whenever $\beta^p = 1$. -/
theorem quadPeriodRes_pow_char {p ℓ : ℕ} [NeZero p] [Fact ℓ.Prime] {K : Type*} [CommRing K]
    [CharP K ℓ] {β : K} (hβ : β ^ p = 1) :
    (quadPeriodRes p β) ^ ℓ = quadPeriodRes p (β ^ (ℓ : ZMod p).val) := by
  change frobenius K ℓ (quadPeriodRes p β) = _
  rw [map_quadPeriodRes, quadPeriodRes_def, quadPeriodRes_def]
  exact Finset.sum_congr rfl fun r _ ↦ by
    change (β ^ ℓ) ^ r.val = _; rw [pow_val_natCast_eq_pow hβ ℓ]

/-- In characteristic $\ell$, $\mathscr{N}_p(\beta)^\ell =
\mathscr{N}_p(\beta^{\widetilde{\ell \bmod p}})$ whenever $\beta^p = 1$. -/
theorem quadPeriodNonres_pow_char {p ℓ : ℕ} [NeZero p] [Fact ℓ.Prime] {K : Type*} [CommRing K]
    [CharP K ℓ] {β : K} (hβ : β ^ p = 1) :
    (quadPeriodNonres p β) ^ ℓ = quadPeriodNonres p (β ^ (ℓ : ZMod p).val) := by
  change frobenius K ℓ (quadPeriodNonres p β) = _
  rw [map_quadPeriodNonres, quadPeriodNonres_def, quadPeriodNonres_def]
  exact Finset.sum_congr rfl fun n _ ↦ by
    change (β ^ ℓ) ^ n.val = _; rw [pow_val_natCast_eq_pow hβ ℓ]

/-- For primes $p, \ell$ with $\ell \bmod p \in R_p$ and a primitive $p$-th root of unity $\beta$
in a characteristic-$\ell$ commutative ring, $\mathscr{R}_p(\beta)^\ell = \mathscr{R}_p(\beta)$. -/
theorem quadPeriodRes_pow_char_of_isQuadResidue {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [CommRing K] [CharP K ℓ] {β : K} (hβ : IsPrimitiveRoot β p)
    (hℓ : (ℓ : ZMod p).IsQuadResidue) :
    (quadPeriodRes p β) ^ ℓ = quadPeriodRes p β := by
  rw [quadPeriodRes_pow_char hβ.pow_eq_one,
    quadPeriodRes_pow_of_mem_quadResidues hβ (mem_quadResidues.mpr hℓ)]

/-- For primes $p, \ell$ with $\ell \bmod p \in R_p$ and a primitive $p$-th root of unity $\beta$
in a characteristic-$\ell$ commutative ring, $\mathscr{N}_p(\beta)^\ell = \mathscr{N}_p(\beta)$. -/
theorem quadPeriodNonres_pow_char_of_isQuadResidue {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [CommRing K] [CharP K ℓ] {β : K} (hβ : IsPrimitiveRoot β p)
    (hℓ : (ℓ : ZMod p).IsQuadResidue) :
    (quadPeriodNonres p β) ^ ℓ = quadPeriodNonres p β := by
  rw [quadPeriodNonres_pow_char hβ.pow_eq_one,
    quadPeriodNonres_pow_of_mem_quadResidues hβ (mem_quadResidues.mpr hℓ)]

/-- In a domain $K$ over $\mathbb{F}_\ell$, if $\ell \bmod p \in R_p$ and $\beta \in K$ is a
primitive $p$-th root of unity, $\mathscr{R}_p(\beta) \in \mathrm{im}(\mathbb{F}_\ell \to K)$. -/
theorem quadPeriodRes_mem_range_algebraMap_of_isQuadResidue {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [CommRing K] [IsDomain K] [Algebra (ZMod ℓ) K] {β : K}
    (hβ : IsPrimitiveRoot β p) (hℓ : (ℓ : ZMod p).IsQuadResidue) :
    quadPeriodRes p β ∈ (algebraMap (ZMod ℓ) K).range := by
  have : CharP K ℓ := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod ℓ) K)) ℓ
  exact (mem_range_algebraMap_iff_pow_eq_self _).mpr
    (quadPeriodRes_pow_char_of_isQuadResidue hβ hℓ)

/-- In a domain $K$ over $\mathbb{F}_\ell$, if $\ell \bmod p \in R_p$ and $\beta \in K$ is a
primitive $p$-th root of unity, $\mathscr{N}_p(\beta) \in \mathrm{im}(\mathbb{F}_\ell \to K)$. -/
theorem quadPeriodNonres_mem_range_algebraMap_of_isQuadResidue {p ℓ : ℕ} [Fact p.Prime]
    [Fact ℓ.Prime] {K : Type*} [CommRing K] [IsDomain K] [Algebra (ZMod ℓ) K] {β : K}
    (hβ : IsPrimitiveRoot β p) (hℓ : (ℓ : ZMod p).IsQuadResidue) :
    quadPeriodNonres p β ∈ (algebraMap (ZMod ℓ) K).range := by
  have : CharP K ℓ := charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod ℓ) K)) ℓ
  exact (mem_range_algebraMap_iff_pow_eq_self _).mpr
    (quadPeriodNonres_pow_char_of_isQuadResidue hβ hℓ)

/-- For primes $p, \ell$ with $\ell \bmod p \in N_p$ and a primitive $p$-th root of unity $\beta$
in a characteristic-$\ell$ commutative ring, $\mathscr{R}_p(\beta)^\ell = \mathscr{N}_p(\beta)$. -/
theorem quadPeriodRes_pow_char_of_isQuadNonresidue {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [CommRing K] [CharP K ℓ] {β : K} (hβ : IsPrimitiveRoot β p)
    (hℓ : (ℓ : ZMod p).IsQuadNonresidue) :
    (quadPeriodRes p β) ^ ℓ = quadPeriodNonres p β := by
  rw [quadPeriodRes_pow_char hβ.pow_eq_one,
    quadPeriodRes_pow_of_mem_quadNonresidues hβ (mem_quadNonresidues.mpr hℓ)]

/-- For primes $p, \ell$ with $\ell \bmod p \in N_p$ and a primitive $p$-th root of unity $\beta$
in a characteristic-$\ell$ commutative ring, $\mathscr{N}_p(\beta)^\ell = \mathscr{R}_p(\beta)$. -/
theorem quadPeriodNonres_pow_char_of_isQuadNonresidue {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    {K : Type*} [CommRing K] [CharP K ℓ] {β : K} (hβ : IsPrimitiveRoot β p)
    (hℓ : (ℓ : ZMod p).IsQuadNonresidue) :
    (quadPeriodNonres p β) ^ ℓ = quadPeriodRes p β := by
  rw [quadPeriodNonres_pow_char hβ.pow_eq_one,
    quadPeriodNonres_pow_of_mem_quadNonresidues hβ (mem_quadNonresidues.mpr hℓ)]

/-- For primes $p, \ell$ with $\ell \bmod p \in N_p$ and a primitive $p$-th root of unity $\beta$
in a characteristic-$\ell$ commutative ring,
$(\mathscr{R}_p(\beta) - \mathscr{N}_p(\beta))^\ell =
-(\mathscr{R}_p(\beta) - \mathscr{N}_p(\beta))$. -/
theorem quadPeriodRes_sub_quadPeriodNonres_pow_char_of_isQuadNonresidue {p ℓ : ℕ} [Fact p.Prime]
    [Fact ℓ.Prime] {K : Type*} [CommRing K] [CharP K ℓ] {β : K} (hβ : IsPrimitiveRoot β p)
    (hℓ : (ℓ : ZMod p).IsQuadNonresidue) :
    (quadPeriodRes p β - quadPeriodNonres p β) ^ ℓ =
      -(quadPeriodRes p β - quadPeriodNonres p β) := by
  change frobenius K ℓ (quadPeriodRes p β - quadPeriodNonres p β) = _
  rw [map_sub]
  change (quadPeriodRes p β) ^ ℓ - (quadPeriodNonres p β) ^ ℓ = _
  rw [quadPeriodRes_pow_char_of_isQuadNonresidue hβ hℓ,
    quadPeriodNonres_pow_char_of_isQuadNonresidue hβ hℓ]
  ring

/-- If a prime $p \equiv 3 \pmod 4$ satisfies $2 \bmod p \in R_p$, then $p \equiv 7 \pmod 8$. -/
theorem mod_eight_eq_seven_of_mod_four_eq_three_of_isQuadResidue_two {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (h2 : (2 : ZMod p).IsQuadResidue) : p % 8 = 7 := by
  have hp2 : p ≠ 2 := by omega
  have hsq : p % 8 = 1 ∨ p % 8 = 7 := (ZMod.exists_sq_eq_two_iff hp2).mp h2.isSquare
  omega

/-- Over a characteristic-$2$ integral domain $K$, if $p$ is prime with $2 \bmod p \in R_p$ and
$\beta \in K$ is a primitive $p$-th root of unity, then either
$(\mathscr{R}_p(\beta), \mathscr{N}_p(\beta)) = (0, 1)$ or
$(\mathscr{R}_p(\beta), \mathscr{N}_p(\beta)) = (1, 0)$. -/
theorem quadPeriodRes_eq_zero_and_quadPeriodNonres_eq_one_or_swap {p : ℕ} [Fact p.Prime]
    (h2 : (2 : ZMod p).IsQuadResidue) {K : Type*} [CommRing K] [IsDomain K] [CharP K 2] {β : K}
    (hβ : IsPrimitiveRoot β p) :
    (quadPeriodRes p β = 0 ∧ quadPeriodNonres p β = 1) ∨
      (quadPeriodRes p β = 1 ∧ quadPeriodNonres p β = 0) := by
  have hpow := quadPeriodRes_pow_char_of_isQuadResidue (ℓ := 2) hβ h2
  have hprod : quadPeriodRes p β * (quadPeriodRes p β - 1) = 0 := by linear_combination hpow
  have hsum := quadPeriodRes_add_quadPeriodNonres hβ
  rw [CharTwo.neg_one_eq_one] at hsum
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact Or.inl ⟨h0, by rw [h0, zero_add] at hsum; exact hsum⟩
  · have hR1 : quadPeriodRes p β = 1 := sub_eq_zero.mp h1
    rw [hR1] at hsum
    exact Or.inr ⟨hR1, add_left_cancel (hsum.trans (add_zero (1 : K)).symm)⟩

/-- Over a characteristic-$2$ integral domain $K$, if $p$ is prime with $2 \bmod p \in R_p$ and
$\beta \in K$ is a primitive $p$-th root of unity, then
$\{\mathscr{R}_p(\beta), \mathscr{N}_p(\beta)\} = \{0, 1\}$. -/
theorem pair_quadPeriodRes_quadPeriodNonres_eq_zero_one {p : ℕ} [Fact p.Prime]
    (h2 : (2 : ZMod p).IsQuadResidue) {K : Type*} [CommRing K] [IsDomain K] [CharP K 2] {β : K}
    (hβ : IsPrimitiveRoot β p) :
    ({quadPeriodRes p β, quadPeriodNonres p β} : Set K) = {0, 1} := by
  rcases quadPeriodRes_eq_zero_and_quadPeriodNonres_eq_one_or_swap h2 hβ with
    ⟨hR, hN⟩ | ⟨hR, hN⟩
  · rw [hR, hN]
  · rw [hR, hN, Set.pair_comm]

/-- Over a characteristic-$2$ integral domain $K$, if $p$ is prime with $2 \bmod p \in R_p$ and
$K$ contains a primitive $p$-th root of unity $\beta$, then some primitive $p$-th root of unity
$\beta' \in K$ satisfies $\mathscr{R}_p(\beta') = 1$ and $\mathscr{N}_p(\beta') = 0$. -/
theorem exists_isPrimitiveRoot_quadPeriodRes_eq_one_and_quadPeriodNonres_eq_zero {p : ℕ}
    [Fact p.Prime] (h2 : (2 : ZMod p).IsQuadResidue) {K : Type*} [CommRing K] [IsDomain K]
    [CharP K 2] {β : K} (hβ : IsPrimitiveRoot β p) :
    ∃ β' : K, IsPrimitiveRoot β' p ∧ quadPeriodRes p β' = 1 ∧ quadPeriodNonres p β' = 0 := by
  rcases quadPeriodRes_eq_zero_and_quadPeriodNonres_eq_one_or_swap h2 hβ with
    ⟨hR, hN⟩ | ⟨hR, hN⟩
  · have hp2 : p ≠ 2 := by
      rintro rfl
      have hz : (2 : ZMod 2) = 0 := natCast_self 2
      exact not_isUnit_zero (hz ▸ h2.isUnit)
    obtain ⟨g, hg⟩ := exists_isQuadNonresidue_prime (p := p) hp2
    have hg_mem : g ∈ quadNonresidues p := mem_quadNonresidues.mpr hg
    have hcop : g.val.Coprime p := by
      have hu : IsUnit (g.val : ZMod p) := by rw [natCast_zmod_val]; exact hg.isUnit
      exact (isUnit_iff_coprime g.val p).mp hu
    refine ⟨β ^ g.val, hβ.pow_of_coprime g.val hcop, ?_, ?_⟩
    · rw [quadPeriodRes_pow_of_mem_quadNonresidues hβ hg_mem, hN]
    · rw [quadPeriodNonres_pow_of_mem_quadNonresidues hβ hg_mem, hR]
  · exact ⟨β, hβ, hR, hN⟩

/-- If a prime $p \equiv 3 \pmod 4$ satisfies $2 \bmod p \in N_p$, then $p \equiv 3 \pmod 8$. -/
theorem mod_eight_eq_three_of_mod_four_eq_three_of_isQuadNonresidue_two {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (h2 : (2 : ZMod p).IsQuadNonresidue) : p % 8 = 3 := by
  have hp2 : p ≠ 2 := by omega
  have hnsq : ¬ (p % 8 = 1 ∨ p % 8 = 7) :=
    mt (ZMod.exists_sq_eq_two_iff hp2).mpr h2.not_isSquare
  omega

private lemma cast_add_one_div_four_eq_one_of_char_two {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (h2 : (2 : ZMod p).IsQuadNonresidue) (K : Type*) [CommRing K] [CharP K 2] :
    (((p + 1) / 4 : ℕ) : K) = 1 := by
  have hp8 := mod_eight_eq_three_of_mod_four_eq_three_of_isQuadNonresidue_two hp4 h2
  have hodd : ((p + 1) / 4) % 2 = 1 := by omega
  rw [← Nat.mod_add_div ((p + 1) / 4) 2, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    CharP.cast_eq_zero K 2, zero_mul, add_zero]

/-- Over a characteristic-$2$ integral domain $K$, if $p \equiv 3 \pmod 4$ is prime with
$2 \bmod p \in N_p$ and $\beta \in K$ is a primitive $p$-th root of unity, then
$\mathscr{R}_p(\beta)^2 + \mathscr{R}_p(\beta) + 1 = 0$. -/
theorem quadPeriodRes_sq_add_self_add_one_eq_zero {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (h2 : (2 : ZMod p).IsQuadNonresidue) {K : Type*} [CommRing K] [IsDomain K]
    [CharP K 2] {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodRes p β ^ 2 + quadPeriodRes p β + 1 = 0 :=
  cast_add_one_div_four_eq_one_of_char_two hp4 h2 K ▸ quadPeriodRes_sq_add_self_add hp4 hβ

/-- Over a characteristic-$2$ integral domain $K$, if $p \equiv 3 \pmod 4$ is prime with
$2 \bmod p \in N_p$ and $\beta \in K$ is a primitive $p$-th root of unity, then
$\mathscr{N}_p(\beta)^2 + \mathscr{N}_p(\beta) + 1 = 0$. -/
theorem quadPeriodNonres_sq_add_self_add_one_eq_zero {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (h2 : (2 : ZMod p).IsQuadNonresidue) {K : Type*} [CommRing K] [IsDomain K]
    [CharP K 2] {β : K} (hβ : IsPrimitiveRoot β p) :
    quadPeriodNonres p β ^ 2 + quadPeriodNonres p β + 1 = 0 :=
  cast_add_one_div_four_eq_one_of_char_two hp4 h2 K ▸ quadPeriodNonres_sq_add_self_add hp4 hβ

/-- **Quadratic reciprocity for $-p$**: for primes $p \equiv 3 \pmod 4$ and $\ell \ne 2$,
$\left(\frac{-p}{\ell}\right) = \left(\frac{\ell}{p}\right)$. -/
theorem legendreSym_neg_prime_eq_of_mod_four_eq_three {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (hp4 : p % 4 = 3) (hℓ2 : ℓ ≠ 2) :
    legendreSym ℓ (-(p : ℤ)) = legendreSym p ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  rcases eq_or_ne p ℓ with rfl | hpℓ
  · have h0 : legendreSym p (p : ℤ) = 0 :=
      (legendreSym.eq_zero_iff p (p : ℤ)).mpr (by norm_cast; exact natCast_self p)
    have h0' : legendreSym p (-(p : ℤ)) = 0 :=
      (legendreSym.eq_zero_iff p (-(p : ℤ))).mpr (by push_cast; rw [natCast_self, neg_zero])
    rw [h0, h0']
  · have hmod4 : ℓ % 4 = 1 ∨ ℓ % 4 = 3 := by
      rcases hℓ.eq_two_or_odd'.resolve_left hℓ2 with ⟨k, rfl⟩
      omega
    have hneg : legendreSym ℓ (-(p : ℤ)) = legendreSym ℓ (-1) * legendreSym ℓ p := by
      rw [← legendreSym.mul, neg_one_mul]
    rw [hneg, legendreSym.at_neg_one hℓ2]
    rcases hmod4 with hℓ1 | hℓ3
    · rw [χ₄_nat_one_mod_four hℓ1, one_mul,
        legendreSym.quadratic_reciprocity_one_mod_four hℓ1 hp2]
    · rw [χ₄_nat_three_mod_four hℓ3,
        legendreSym.quadratic_reciprocity_three_mod_four hp4 hℓ3]
      ring

/-- In an integral domain $K$ over $\mathbb{F}_\ell$, whenever $\ell \bmod p \in R_p$ and
$\beta \in K$ is a primitive $p$-th root of unity, there exists a unique
$\delta \in \mathbb{F}_\ell$ mapping to $\mathscr{R}_p(\beta) - \mathscr{N}_p(\beta)$. -/
theorem existsUnique_algebraMap_eq_quadPeriodRes_sub_quadPeriodNonres {p ℓ : ℕ} [Fact p.Prime]
    [Fact ℓ.Prime] {K : Type*} [CommRing K] [IsDomain K] [Algebra (ZMod ℓ) K] {β : K}
    (hβ : IsPrimitiveRoot β p) (hℓ : (ℓ : ZMod p).IsQuadResidue) :
    ∃! δ : ZMod ℓ, algebraMap (ZMod ℓ) K δ = quadPeriodRes p β - quadPeriodNonres p β := by
  obtain ⟨r, hr⟩ := quadPeriodRes_mem_range_algebraMap_of_isQuadResidue hβ hℓ
  obtain ⟨n, hn⟩ := quadPeriodNonres_mem_range_algebraMap_of_isQuadResidue hβ hℓ
  refine ⟨r - n, by dsimp only; rw [map_sub, hr, hn], fun δ hδ ↦ ?_⟩
  exact RingHom.injective (algebraMap (ZMod ℓ) K) (by rw [hδ, map_sub, hr, hn])

/-- Under the hypotheses of `ZMod.existsUnique_algebraMap_eq_quadPeriodRes_sub_quadPeriodNonres`,
when $p \equiv 3 \pmod 4$ and $\ell \ne 2$, any $\delta \in \mathbb{F}_\ell$ with
$\iota(\delta) = \mathscr{R}_p(\beta) - \mathscr{N}_p(\beta)$ satisfies $\delta^2 = -p$ in
$\mathbb{F}_\ell$, $\mathscr{R}_p(\beta) = \iota((-1 + \delta) \cdot 2^{-1})$, and
$\mathscr{N}_p(\beta) = \iota((-1 - \delta) \cdot 2^{-1})$. -/
theorem quadPeriodDiff_sq_eq_neg_prime_and_formulas {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (hp4 : p % 4 = 3) (hℓ2 : ℓ ≠ 2) {K : Type*} [CommRing K] [IsDomain K] [Algebra (ZMod ℓ) K]
    {β : K} (hβ : IsPrimitiveRoot β p) {δ : ZMod ℓ}
    (hδ : algebraMap (ZMod ℓ) K δ = quadPeriodRes p β - quadPeriodNonres p β) :
    δ ^ 2 = -(p : ZMod ℓ) ∧
      quadPeriodRes p β = algebraMap (ZMod ℓ) K ((-1 + δ) * (2 : ZMod ℓ)⁻¹) ∧
      quadPeriodNonres p β = algebraMap (ZMod ℓ) K ((-1 - δ) * (2 : ZMod ℓ)⁻¹) := by
  have hinj : Function.Injective (algebraMap (ZMod ℓ) K) :=
    RingHom.injective (algebraMap (ZMod ℓ) K)
  have hsq : δ ^ 2 = -(p : ZMod ℓ) := hinj <| by
    rw [map_pow, hδ, quadPeriodRes_sub_quadPeriodNonres_sq hp4 hβ, map_neg, map_natCast]
  have h20 : (2 : ZMod ℓ) ≠ 0 := by
    have hℓ : ℓ.Prime := Fact.out
    intro h0
    exact hℓ2 (((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 ℓ).mp h0)).resolve_left hℓ.ne_one)
  have h2K : (2 : K) ≠ 0 := fun h0 ↦ h20 (hinj (by rw [map_ofNat, h0, map_zero]))
  have hinv2 : algebraMap (ZMod ℓ) K (2 : ZMod ℓ) * algebraMap (ZMod ℓ) K (2 : ZMod ℓ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h20, map_one]
  have hsum := quadPeriodRes_add_quadPeriodNonres hβ
  have hmul2 : ∀ c : ZMod ℓ,
      (2 : K) * algebraMap (ZMod ℓ) K (c * (2 : ZMod ℓ)⁻¹) = algebraMap (ZMod ℓ) K c := fun c ↦ by
    calc (2 : K) * algebraMap (ZMod ℓ) K (c * (2 : ZMod ℓ)⁻¹)
        = algebraMap (ZMod ℓ) K c *
            (algebraMap (ZMod ℓ) K (2 : ZMod ℓ) * algebraMap (ZMod ℓ) K (2 : ZMod ℓ)⁻¹) := by
          rw [map_mul, map_ofNat]; ring
      _ = algebraMap (ZMod ℓ) K c := by rw [hinv2, mul_one]
  refine ⟨hsq, mul_left_cancel₀ h2K ?_, mul_left_cancel₀ h2K ?_⟩
  · rw [hmul2, map_add, map_neg, map_one, hδ]; linear_combination hsum
  · rw [hmul2, map_sub, map_neg, map_one, hδ]; linear_combination hsum

private lemma isQuadResidue_two_zmod_seven : (2 : ZMod 7).IsQuadResidue := by decide

private lemma isPrimitiveRoot_two_zmod_seven : IsPrimitiveRoot (2 : ZMod 7) 3 := by
  refine IsPrimitiveRoot.mk_of_lt (2 : ZMod 7) (by decide) (by decide) fun m hm0 hm3 hm ↦ ?_
  interval_cases m <;> revert hm <;> decide

private lemma exists_isPrimitiveRoot_galoisField_two {n m : ℕ} (hn : n ≠ 0)
    (hm : 2 ^ n - 1 = m) : ∃ β : GaloisField 2 n, IsPrimitiveRoot β m := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 n)ˣ)
  refine ⟨(g : GaloisField 2 n), IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
    GaloisField.card 2 n hn, hm]

/-- Characteristic-$2$ residue-case witness over $\mathbb{F}_8$ (`GaloisField 2 3`) at $p = 7$:
there exists a primitive $7$-th root of unity $\beta' \in \mathbb{F}_8$ with
$\mathscr{R}_7(\beta') = 1$ and $\mathscr{N}_7(\beta') = 0$. -/
theorem exists_galoisField_two_three_quadPeriodRes_seven_witness :
    ∃ β' : GaloisField 2 3,
      IsPrimitiveRoot β' 7 ∧ quadPeriodRes 7 β' = 1 ∧ quadPeriodNonres 7 β' = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_galoisField_two (n := 3) (by decide) rfl
  exact exists_isPrimitiveRoot_quadPeriodRes_eq_one_and_quadPeriodNonres_eq_zero
    isQuadResidue_two_zmod_seven hβ

/-- Characteristic-$2$ nonresidue-case witness over $\mathbb{F}_4$ (`GaloisField 2 2`) at $p = 3$:
there exists a primitive $3$-rd root of unity $\beta \in \mathbb{F}_4$ satisfying
$\mathscr{R}_3(\beta)^2 + \mathscr{R}_3(\beta) + 1 = 0$. -/
theorem exists_galoisField_two_two_quadPeriodRes_three_witness :
    ∃ β : GaloisField 2 2,
      IsPrimitiveRoot β 3 ∧ quadPeriodRes 3 β ^ 2 + quadPeriodRes 3 β + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨β, hβ⟩ := exists_isPrimitiveRoot_galoisField_two (n := 2) (by decide) rfl
  exact ⟨β, hβ, quadPeriodRes_sq_add_self_add_one_eq_zero (by decide)
    isQuadNonresidue_two_zmod_three hβ⟩

/-- Odd-characteristic witness in $\mathbb{Z}/7\mathbb{Z}$ at $p = 3$, $\ell = 7$
($7 \bmod 3 = 1 \in R_3$): $\beta = 2$ is a primitive $3$-rd root of unity with
$\mathscr{R}_3(2) = 2$, $\mathscr{N}_3(2) = 4$, and $(2 - 4)^2 = 4 = -3 \pmod 7$. -/
theorem quadPeriodRes_three_zmod_seven_witness :
    IsPrimitiveRoot (2 : ZMod 7) 3 ∧
      quadPeriodRes 3 (2 : ZMod 7) = 2 ∧
      quadPeriodNonres 3 (2 : ZMod 7) = 4 ∧
      (quadPeriodRes 3 (2 : ZMod 7) - quadPeriodNonres 3 (2 : ZMod 7)) ^ 2 = -(3 : ZMod 7) := by
  have hRval : quadPeriodRes 3 (2 : ZMod 7) = 2 := by
    rw [quadPeriodRes_def, quadResidues_three, Finset.sum_singleton, val_one, pow_one]
  have hNval : quadPeriodNonres 3 (2 : ZMod 7) = 4 := by
    have hv2 : (2 : ZMod 3).val = 2 := rfl
    rw [quadPeriodNonres_def, quadNonresidues_three, Finset.sum_singleton, hv2]; norm_num
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact ⟨isPrimitiveRoot_two_zmod_seven, hRval, hNval,
    quadPeriodRes_sub_quadPeriodNonres_sq (by decide) isPrimitiveRoot_two_zmod_seven⟩

end FrobeniusAndReciprocity

end ZMod
