module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair

import Mathlib.GroupTheory.Sylow
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho

/-!
# Dihedral Symmetries of Square and Equilateral Complex Tori

Dihedral symmetry actions of $D_4$ on $\mathbb{C} / \Lambda(1, i)$ and $D_6$ on
$\mathbb{C} / \Lambda(1, \epsilon)$ ($\epsilon = e^{i\pi/3}$), subgroup rigidity for order $> 4$,
$Z_3$-orbit/fixed-point classifications, invariant pair and two-pair rigidity, and an equilateral
conjugate-period obstruction.

## Main declarations

* `SymmetricTorus.order_three_fixed_of_pair_invariant`,
  `SymmetricTorus.order_three_preserve_of_preserve_or_swap`: order-$3$ pair and two-set rigidity.
* `SymmetricTorus.squareLattice`, `SymmetricTorus.squareFundDomain`, `SymmetricTorus.squareCenter`,
  `SymmetricTorus.squareDihedralAction`, `SymmetricTorus.squareTorusAction`,
  `SymmetricTorus.eq_top_of_four_lt_card_dihedral4`,
  `SymmetricTorus.card_eq_eight_of_four_lt_card_dihedral4`,
  `SymmetricTorus.r_one_mem_of_four_lt_card_dihedral4`,
  `SymmetricTorus.sr_zero_mem_of_four_lt_card_dihedral4`,
  `SymmetricTorus.eq_squareCenter_of_invariant_pair_dihedral4`,
  `SymmetricTorus.eq_squareCenter_of_invariant_pair_quotient_dihedral4`,
  `SymmetricTorus.half_pair_invariant_dihedral4`: square torus $D_4$-action and rigidity.
* `SymmetricTorus.equilateralEpsilon`, `SymmetricTorus.equilateralLattice`,
  `SymmetricTorus.equilateralFundDomain`, `SymmetricTorus.equilateralCenter1`,
  `SymmetricTorus.equilateralCenter2`, `SymmetricTorus.equilateralDihedralAction`,
  `SymmetricTorus.equilateralTorusAction`, `SymmetricTorus.six_dvd_card_of_four_lt_card_dihedral6`,
  `SymmetricTorus.r_two_mem_of_four_lt_card_dihedral6`, `SymmetricTorus.equilateral_z3_fixed_iff`,
  `SymmetricTorus.equilateral_z3_orbit_pairwise_ne`,
  `SymmetricTorus.eq_equilateralCenters_of_invariant_pair_dihedral6`,
  `SymmetricTorus.equilateral_two_pair_z3_rigidity`,
  `SymmetricTorus.equilateral_two_pair_z3_mem_centers`: equilateral torus $D_6$/$Z_3$ theory.
* `SymmetricTorus.equilateral_period_relation`, `SymmetricTorus.equilateral_period_contradiction`,
  `SymmetricTorus.exists_equilateral_period_solution_of_ne_zero`: equilateral conjugate-period
  obstruction and sharpness witness.
-/

@[expose] public section

noncomputable section

namespace SymmetricTorus

open Complex

/-! ### Private arithmetic and root-of-unity dihedral helpers -/

private lemma int_eq_zero_of_lt_one {m : ℤ} (h1 : (-1 : ℝ) < m) (h2 : (m : ℝ) < 1) : m = 0 := by
  have : (-1 : ℤ) < m := by exact_mod_cast h1
  have : m < (1 : ℤ) := by exact_mod_cast h2
  omega

private lemma pow_zmod_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) n, pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma conj_pow_zmod {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1)
    (hunit : ζ * starRingEnd ℂ ζ = 1) (k : ZMod n) :
    starRingEnd ℂ (ζ ^ k.val) = ζ ^ (-k).val := by
  have hmul : ζ ^ k.val * ζ ^ (-k).val = 1 := by
    rw [← pow_zmod_add hζ, add_neg_cancel, ZMod.val_zero, pow_zero]
  have hconj : starRingEnd ℂ (ζ ^ k.val) * ζ ^ k.val = 1 := by
    rw [map_pow, ← mul_pow, mul_comm, hunit, one_pow]
  calc starRingEnd ℂ (ζ ^ k.val)
      = starRingEnd ℂ (ζ ^ k.val) * (ζ ^ k.val * ζ ^ (-k).val) := by rw [hmul, mul_one]
    _ = (starRingEnd ℂ (ζ ^ k.val) * ζ ^ k.val) * ζ ^ (-k).val := by ring
    _ = ζ ^ (-k).val := by rw [hconj, one_mul]

private def rootDihedralAction {n : ℕ} (ζ : ℂ) : DihedralGroup n → ℂ → ℂ
  | .r k, z => ζ ^ k.val * z
  | .sr k, z => starRingEnd ℂ (ζ ^ k.val * z)

private lemma rootDihedralAction_mul {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1)
    (hunit : ζ * starRingEnd ℂ ζ = 1) (g h : DihedralGroup n) (z : ℂ) :
    rootDihedralAction ζ (g * h) z = rootDihedralAction ζ g (rootDihedralAction ζ h z) := by
  cases g with
  | r a => cases h with
    | r b => simp only [DihedralGroup.r_mul_r, rootDihedralAction, pow_zmod_add hζ, mul_assoc]
    | sr b =>
      simp only [DihedralGroup.r_mul_sr, rootDihedralAction, map_mul, conj_pow_zmod hζ hunit]
      rw [← mul_assoc, ← pow_zmod_add hζ, show -(b - a) = a + -b by ring]
  | sr a => cases h with
    | r b => simp only [DihedralGroup.sr_mul_r, rootDihedralAction, pow_zmod_add hζ, mul_assoc]
    | sr b =>
      simp only [DihedralGroup.sr_mul_sr, rootDihedralAction, map_mul, Complex.conj_conj,
        conj_pow_zmod hζ hunit, neg_neg]
      rw [← mul_assoc, ← pow_zmod_add hζ, show b - a = -a + b by ring]

private lemma rootDihedralAction_mem_iff {n : ℕ} {ζ : ℂ} {Λ : AddSubgroup ℂ}
    (hmul : ∀ w : ℂ, ζ * w ∈ Λ ↔ w ∈ Λ) (hconj : ∀ w : ℂ, starRingEnd ℂ w ∈ Λ ↔ w ∈ Λ)
    (g : DihedralGroup n) (z : ℂ) : rootDihedralAction ζ g z ∈ Λ ↔ z ∈ Λ := by
  have hpow : ∀ m : ℕ, ∀ w : ℂ, ζ ^ m * w ∈ Λ ↔ w ∈ Λ := fun m ↦ by
    induction m with
    | zero => intro w; simp
    | succ m ih => intro w; rw [pow_succ', mul_assoc, hmul, ih]
  cases g with
  | r k => exact hpow k.val z
  | sr k => rw [rootDihedralAction, hconj, hpow k.val z]

private lemma quotient_eq_iff_sub_mem {Λ : AddSubgroup ℂ} {u v : ℂ} :
    (u : ℂ ⧸ Λ) = (v : ℂ ⧸ Λ) ↔ u - v ∈ Λ := by
  rw [QuotientAddGroup.eq]
  exact ⟨fun h ↦ by simpa [sub_eq_add_neg, add_comm] using Λ.neg_mem h,
    fun h ↦ by simpa [sub_eq_add_neg, add_comm] using Λ.neg_mem h⟩

/-! ### Order-three self-maps on pairs -/

/-- A map satisfying `f (f (f z)) = z` fixes every element of any invariant pair `{x, y}`. -/
theorem order_three_fixed_of_pair_invariant {α : Type*} {f : α → α}
    (hf : ∀ z, f (f (f z)) = z) {x y : α}
    (hx : f x = x ∨ f x = y) (hy : f y = x ∨ f y = y) : f x = x ∧ f y = y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨hx, by rw [hy, show y = x by rw [← hf y, hy, hx, hx]]⟩
  · exact ⟨hx, hy⟩
  · have h : x = y := by rw [← hf x, hx, hy, hx]
    exact ⟨by rw [hx, h], by rw [hy, h]⟩
  · exact ⟨by rw [hx, show x = y by rw [← hf x, hx, hy, hy]], hy⟩

/-- A map satisfying `f (f (f z)) = z` that preserves or swaps two subsets `A` and `B` must
preserve each of them individually. -/
theorem order_three_preserve_of_preserve_or_swap {α : Type*} {f : α → α}
    (hf : ∀ z, f (f (f z)) = z) {A B : Set α}
    (h : (f '' A = A ∧ f '' B = B) ∨ (f '' A = B ∧ f '' B = A)) :
    f '' A = A ∧ f '' B = B := by
  rcases h with h | ⟨hAB, hBA⟩
  · exact h
  · have h3 : f '' (f '' (f '' A)) = A := by
      ext z; simp only [Set.mem_image]
      exact ⟨by rintro ⟨w, ⟨u, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩; rwa [hf],
        fun hz ↦ ⟨f (f z), ⟨f z, ⟨z, hz, rfl⟩, rfl⟩, hf z⟩⟩
    have hAB_eq : A = B := by rw [← h3, hAB, hBA, hAB]
    exact ⟨hAB.trans hAB_eq.symm, hBA.trans hAB_eq⟩

/-! ### Square lattice $\Lambda(1, i)$ and $D_4$ symmetry action -/

/-- The square period lattice $\Lambda(1, i) = \mathbb{Z} + \mathbb{Z} i \subset \mathbb{C}$,
defined via `UpperHalfPlane.I.periodPair.lattice`. -/
def squareLattice : AddSubgroup ℂ := UpperHalfPlane.I.periodPair.lattice.toAddSubgroup

/-- Definitional unfolding of `squareLattice`. -/
theorem squareLattice_def :
    squareLattice = UpperHalfPlane.I.periodPair.lattice.toAddSubgroup := rfl

/-- Membership in `squareLattice` in integer coordinates `m + n * I`. -/
theorem mem_squareLattice_iff (z : ℂ) :
    z ∈ squareLattice ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * Complex.I := by
  change z ∈ UpperHalfPlane.I.periodPair.lattice ↔ _
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨b, a, by rw [← h]; simp [add_comm]⟩,
    fun ⟨m, n, h⟩ ↦ ⟨n, m, by rw [h]; simp [add_comm]⟩⟩

/-- Membership in `squareLattice` via integrality of real and imaginary parts. -/
theorem mem_squareLattice_iff_re_im (z : ℂ) :
    z ∈ squareLattice ↔ (∃ m : ℤ, z.re = m) ∧ (∃ n : ℤ, z.im = n) := by
  rw [mem_squareLattice_iff]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨⟨m, by simp [h]⟩, ⟨n, by simp [h]⟩⟩,
    fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨m, n, Complex.ext (by simp [hm]) (by simp [hn])⟩⟩

lemma intCast_add_intCast_mul_I_mem_squareLattice (m n : ℤ) :
    (m : ℂ) + (n : ℂ) * Complex.I ∈ squareLattice := (mem_squareLattice_iff _).mpr ⟨m, n, rfl⟩

lemma one_mem_squareLattice : (1 : ℂ) ∈ squareLattice := by
  simpa using intCast_add_intCast_mul_I_mem_squareLattice 1 0

lemma I_mem_squareLattice : Complex.I ∈ squareLattice := by
  simpa using intCast_add_intCast_mul_I_mem_squareLattice 0 1

lemma mul_I_mem_squareLattice_iff (z : ℂ) :
    Complex.I * z ∈ squareLattice ↔ z ∈ squareLattice := by
  rw [mem_squareLattice_iff, mem_squareLattice_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨n, -m, ?_⟩, fun ⟨m, n, h⟩ ↦ ⟨-n, m, ?_⟩⟩
  · rw [show z = -Complex.I * (Complex.I * z) by rw [← mul_assoc]; simp, h]
    push_cast; linear_combination -(n : ℂ) * Complex.I_sq
  · rw [h]; push_cast; linear_combination (n : ℂ) * Complex.I_sq

lemma conj_mem_squareLattice_iff (z : ℂ) :
    starRingEnd ℂ z ∈ squareLattice ↔ z ∈ squareLattice := by
  rw [mem_squareLattice_iff_re_im, mem_squareLattice_iff_re_im]
  exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨m, by simpa using hm⟩,
      ⟨-n, by simp only [Complex.conj_im] at hn; push_cast; linarith⟩⟩,
    fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨⟨m, by simpa using hm⟩, ⟨-n, by simp [hn]⟩⟩⟩

/-- The half-open fundamental square $[0, 1) + i [0, 1)$ for $\Lambda(1, i)$. -/
def squareFundDomain : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < 1}

/-- Definitional unfolding of `squareFundDomain`. -/
theorem squareFundDomain_def :
    squareFundDomain = {z : ℂ | 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < 1} := rfl

@[simp, grind =] lemma mem_squareFundDomain_iff {z : ℂ} :
    z ∈ squareFundDomain ↔ 0 ≤ z.re ∧ z.re < 1 ∧ 0 ≤ z.im ∧ z.im < 1 := Iff.rfl

/-- The center $\frac{1}{2} + \frac{1}{2} i$ of the fundamental square. -/
def squareCenter : ℂ := (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I

/-- Definitional unfolding of `squareCenter`. -/
theorem squareCenter_def : squareCenter = (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I := rfl

@[simp, grind =] lemma squareCenter_re : squareCenter.re = 1 / 2 := by simp [squareCenter]

@[simp, grind =] lemma squareCenter_im : squareCenter.im = 1 / 2 := by simp [squareCenter]

lemma zero_mem_squareFundDomain : (0 : ℂ) ∈ squareFundDomain := by simp

lemma one_notMem_squareFundDomain : (1 : ℂ) ∉ squareFundDomain := by simp

lemma squareCenter_mem_squareFundDomain : squareCenter ∈ squareFundDomain := by
  simp only [mem_squareFundDomain_iff, squareCenter_re, squareCenter_im]; norm_num

lemma squareCenter_ne_zero : squareCenter ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h; simp at this

lemma squareCenter_notMem_squareLattice : squareCenter ∉ squareLattice := by
  rw [mem_squareLattice_iff_re_im]; rintro ⟨⟨m, hm⟩, -⟩; simp only [squareCenter_re] at hm
  have : (2 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
  omega

/-- Distinct points of `squareFundDomain` are incongruent modulo `squareLattice`. -/
theorem eq_of_sub_mem_squareLattice_of_mem_squareFundDomain {z w : ℂ}
    (hz : z ∈ squareFundDomain) (hw : w ∈ squareFundDomain)
    (hzw : z - w ∈ squareLattice) : z = w := by
  rw [mem_squareFundDomain_iff] at hz hw; rw [mem_squareLattice_iff_re_im] at hzw
  rcases hzw with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩; simp only [Complex.sub_re, Complex.sub_im] at hm hn
  have hm0 : m = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
  have hn0 : n = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
  subst hm0; subst hn0; simp only [Int.cast_zero] at hm hn
  exact Complex.ext (by linarith) (by linarith)

/-- The left dihedral action of `DihedralGroup 4` on `ℂ`: `r k` rotates by $i^k$ and `sr k` acts
by $z \mapsto \overline{i^k z} = i^{-k} \bar z$. -/
def squareDihedralAction : DihedralGroup 4 → ℂ → ℂ
  | .r k, z => Complex.I ^ k.val * z
  | .sr k, z => starRingEnd ℂ (Complex.I ^ k.val * z)

private lemma squareDihedralAction_eq_root (g : DihedralGroup 4) (z : ℂ) :
    squareDihedralAction g z = rootDihedralAction Complex.I g z := by cases g <;> rfl

@[simp, grind =] lemma squareDihedralAction_r (k : ZMod 4) (z : ℂ) :
    squareDihedralAction (.r k) z = Complex.I ^ k.val * z := rfl

@[simp, grind =] lemma squareDihedralAction_sr (k : ZMod 4) (z : ℂ) :
    squareDihedralAction (.sr k) z = starRingEnd ℂ (Complex.I ^ k.val * z) := rfl

lemma squareDihedralAction_sr_eq_pow_mul_conj (k : ZMod 4) (z : ℂ) :
    squareDihedralAction (.sr k) z = Complex.I ^ (-k).val * starRingEnd ℂ z := by
  rw [squareDihedralAction_sr, map_mul, conj_pow_zmod Complex.I_pow_four (by simp)]

/-- The identity of `DihedralGroup 4` acts trivially under `squareDihedralAction`. -/
@[simp, grind =] theorem squareDihedralAction_one (z : ℂ) : squareDihedralAction 1 z = z := by
  rw [DihedralGroup.one_def, squareDihedralAction_r, ZMod.val_zero, pow_zero, one_mul]

/-- `squareDihedralAction` is a left group action of `DihedralGroup 4` on `ℂ`. -/
theorem squareDihedralAction_mul (g h : DihedralGroup 4) (z : ℂ) :
    squareDihedralAction (g * h) z = squareDihedralAction g (squareDihedralAction h z) := by
  simpa only [squareDihedralAction_eq_root] using
    rootDihedralAction_mul Complex.I_pow_four (by simp) g h z

@[simp, grind =] lemma squareDihedralAction_zero (g : DihedralGroup 4) :
    squareDihedralAction g 0 = 0 := by cases g <;> simp

lemma squareDihedralAction_add (g : DihedralGroup 4) (z w : ℂ) :
    squareDihedralAction g (z + w) = squareDihedralAction g z + squareDihedralAction g w := by
  cases g <;> simp [mul_add, map_add]

lemma squareDihedralAction_sub (g : DihedralGroup 4) (z w : ℂ) :
    squareDihedralAction g (z - w) = squareDihedralAction g z - squareDihedralAction g w := by
  cases g <;> simp [mul_sub, map_sub]

/-- Every element of `DihedralGroup 4` preserves `squareLattice`. -/
theorem squareDihedralAction_mem_squareLattice_iff (g : DihedralGroup 4) (z : ℂ) :
    squareDihedralAction g z ∈ squareLattice ↔ z ∈ squareLattice := by
  simpa only [squareDihedralAction_eq_root] using
    rootDihedralAction_mem_iff mul_I_mem_squareLattice_iff conj_mem_squareLattice_iff g z

/-- The induced left `DihedralGroup 4` action on the square torus `ℂ ⧸ squareLattice`. -/
def squareTorusAction (g : DihedralGroup 4) (q : ℂ ⧸ squareLattice) : ℂ ⧸ squareLattice :=
  Quotient.liftOn' q (fun z ↦ (squareDihedralAction g z : ℂ ⧸ squareLattice)) fun z w hzw ↦ by
    rw [quotient_eq_iff_sub_mem, ← squareDihedralAction_sub,
      squareDihedralAction_mem_squareLattice_iff]
    exact quotient_eq_iff_sub_mem.mp (QuotientAddGroup.eq.mpr
      ((QuotientAddGroup.leftRel_apply (s := squareLattice)).mp hzw))

@[simp, grind =] lemma squareTorusAction_mk (g : DihedralGroup 4) (z : ℂ) :
    squareTorusAction g (z : ℂ ⧸ squareLattice) = (squareDihedralAction g z : ℂ ⧸ squareLattice) :=
  rfl

@[simp, grind =] lemma squareTorusAction_one (q : ℂ ⧸ squareLattice) :
    squareTorusAction 1 q = q := Quotient.inductionOn' q fun z ↦ by simp

lemma squareTorusAction_mul (g h : DihedralGroup 4) (q : ℂ ⧸ squareLattice) :
    squareTorusAction (g * h) q = squareTorusAction g (squareTorusAction h q) :=
  Quotient.inductionOn' q fun z ↦ by simp [squareDihedralAction_mul]

/-- Any subgroup of `DihedralGroup 4` with cardinality strictly greater than $4$ is the entire
group. -/
theorem eq_top_of_four_lt_card_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) : H = ⊤ := by
  have hdvd : Nat.card H ∣ 8 := by
    simpa [DihedralGroup.card] using Subgroup.card_subgroup_dvd_card H
  rcases hdvd with ⟨k, hk⟩
  have hk1 : k = 1 := by nlinarith
  exact Subgroup.eq_top_of_card_eq H (by rw [show Nat.card H = 8 by nlinarith,
    DihedralGroup.nat_card])

/-- Any subgroup of `DihedralGroup 4` with cardinality strictly greater than $4$ has order $8$. -/
theorem card_eq_eight_of_four_lt_card_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) : Nat.card H = 8 := by
  rw [eq_top_of_four_lt_card_dihedral4 hH, Subgroup.card_top, DihedralGroup.nat_card]

/-- Any subgroup of `DihedralGroup 4` with cardinality strictly greater than $4$ contains `r 1`. -/
theorem r_one_mem_of_four_lt_card_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) : DihedralGroup.r 1 ∈ H := by
  rw [eq_top_of_four_lt_card_dihedral4 hH]; trivial

/-- Any subgroup of `DihedralGroup 4` with cardinality strictly greater than $4$ contains
`sr 0`. -/
theorem sr_zero_mem_of_four_lt_card_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) : DihedralGroup.sr 0 ∈ H := by
  rw [eq_top_of_four_lt_card_dihedral4 hH]; trivial

private lemma eq_squareCenter_of_re_im_sum_sub_int {z : ℂ} (hz : z ∈ squareFundDomain)
    (hz0 : z ≠ 0) (hadd : ∃ m : ℤ, z.re + z.im = m) (hsub : ∃ n : ℤ, z.re - z.im = n) :
    z = squareCenter := by
  rw [mem_squareFundDomain_iff] at hz; rcases hadd with ⟨m, hm⟩; rcases hsub with ⟨n, hn⟩
  have hn0 : n = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
  subst hn0; simp only [Int.cast_zero] at hn
  have hm_bounds : m = 0 ∨ m = 1 := by
    have : (0 : ℤ) ≤ m := by exact_mod_cast (by linarith : (0 : ℝ) ≤ m)
    have : m < (2 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 2)
    omega
  rcases hm_bounds with rfl | rfl
  · simp only [Int.cast_zero] at hm
    exact absurd (Complex.ext (by simp; linarith) (by simp; linarith)) hz0
  · simp only [Int.cast_one] at hm; exact Complex.ext (by simp; linarith) (by simp; linarith)

/-- **Invariant 2-point set rigidity on the punctured square torus**: if `z₁, z₂` lie in
`squareFundDomain` with `z₁ ≠ 0` and `z₁ + z₂ ∈ squareLattice`, and `{[z₁], [z₂]}` is preserved
modulo `squareLattice` by a subgroup `H ≤ DihedralGroup 4` of order $> 4$, then
`z₁ = squareCenter` and `z₂ = squareCenter`. -/
theorem eq_squareCenter_of_invariant_pair_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ squareFundDomain)
    (hz₂ : z₂ ∈ squareFundDomain) (hz₁0 : z₁ ≠ 0) (hsum : z₁ + z₂ ∈ squareLattice)
    (hinv : ∀ g ∈ H,
      squareDihedralAction g z₁ - z₁ ∈ squareLattice ∨
        squareDihedralAction g z₁ - z₂ ∈ squareLattice) :
    z₁ = squareCenter ∧ z₂ = squareCenter := by
  have hact : Complex.I * z₁ - z₁ ∈ squareLattice ∨ Complex.I * z₁ - z₂ ∈ squareLattice := by
    have h := hinv (.r 1) (r_one_mem_of_four_lt_card_dihedral4 hH)
    rwa [squareDihedralAction_r, show (1 : ZMod 4).val = 1 from rfl, pow_one] at h
  have hz1_eq : z₁ = squareCenter := by
    rcases hact with h1 | h2
    · rcases (mem_squareLattice_iff_re_im _).mp h1 with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      simp at hm hn
      exact eq_squareCenter_of_re_im_sum_sub_int hz₁ hz₁0
        ⟨-m, by push_cast; linarith⟩ ⟨n, by linarith⟩
    · have hplus : Complex.I * z₁ + z₁ ∈ squareLattice := by
        convert squareLattice.add_mem h2 hsum using 1; ring
      rcases (mem_squareLattice_iff_re_im _).mp hplus with ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      simp at hm hn
      exact eq_squareCenter_of_re_im_sum_sub_int hz₁ hz₁0 ⟨n, by linarith⟩ ⟨m, by linarith⟩
  refine ⟨hz1_eq, ?_⟩; subst hz1_eq
  have h2c : squareCenter + squareCenter ∈ squareLattice := by
    convert intCast_add_intCast_mul_I_mem_squareLattice 1 1 using 1
    simp only [squareCenter_def, Int.cast_one]; ring
  exact eq_of_sub_mem_squareLattice_of_mem_squareFundDomain hz₂ squareCenter_mem_squareFundDomain
    (by convert squareLattice.sub_mem hsum h2c using 1; ring)

/-- Quotient-set formulation of `eq_squareCenter_of_invariant_pair_dihedral4` on
`ℂ ⧸ squareLattice`. -/
theorem eq_squareCenter_of_invariant_pair_quotient_dihedral4 {H : Subgroup (DihedralGroup 4)}
    (hH : 4 < Nat.card H) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ squareFundDomain)
    (hz₂ : z₂ ∈ squareFundDomain) (hz₁0 : z₁ ≠ 0) (hsum : z₁ + z₂ ∈ squareLattice)
    (hinv : ∀ g ∈ H,
      squareTorusAction g '' ({(z₁ : ℂ ⧸ squareLattice), (z₂ : ℂ ⧸ squareLattice)} : Set _) =
        {(z₁ : ℂ ⧸ squareLattice), (z₂ : ℂ ⧸ squareLattice)}) :
    z₁ = squareCenter ∧ z₂ = squareCenter := by
  refine eq_squareCenter_of_invariant_pair_dihedral4 hH hz₁ hz₂ hz₁0 hsum fun g hg ↦ ?_
  have hmem : squareTorusAction g (z₁ : ℂ ⧸ squareLattice) ∈
      ({(z₁ : ℂ ⧸ squareLattice), (z₂ : ℂ ⧸ squareLattice)} : Set _) := by
    rw [← hinv g hg]; exact ⟨(z₁ : ℂ ⧸ squareLattice), by simp, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, squareTorusAction_mk] at hmem
  exact hmem.imp quotient_eq_iff_sub_mem.mp quotient_eq_iff_sub_mem.mp

/-- Sharpness witness for `eq_squareCenter_of_invariant_pair_dihedral4`: `{1/2, i/2}` in
`squareFundDomain \ {0}` is `DihedralGroup 4`-invariant modulo `squareLattice`, yet does not sum
into `squareLattice` and `1/2 ≠ squareCenter`. -/
theorem half_pair_invariant_dihedral4 :
    (1 / 2 : ℂ) ∈ squareFundDomain ∧ ((1 / 2 : ℂ) * Complex.I) ∈ squareFundDomain ∧
      (1 / 2 : ℂ) ≠ 0 ∧ (1 / 2 : ℂ) ≠ squareCenter ∧
      (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∉ squareLattice ∧
      ∀ g : DihedralGroup 4,
        squareDihedralAction g (1 / 2 : ℂ) - (1 / 2 : ℂ) ∈ squareLattice ∨
          squareDihedralAction g (1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I ∈ squareLattice := by
  have hpow : ∀ n < 4, Complex.I ^ n * (1 / 2 : ℂ) - (1 / 2 : ℂ) ∈ squareLattice ∨
      Complex.I ^ n * (1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I ∈ squareLattice := by
    intro n hn; interval_cases n
    · left; simp
    · right; simp [mul_comm]
    · left; rw [Complex.I_sq]
      convert intCast_add_intCast_mul_I_mem_squareLattice (-1) 0 using 1; push_cast; ring
    · right; rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
      convert intCast_add_intCast_mul_I_mem_squareLattice 0 (-1) using 1; push_cast; ring
  refine ⟨by simp only [mem_squareFundDomain_iff]; norm_num,
    by simp only [mem_squareFundDomain_iff]; norm_num, by norm_num,
    fun h ↦ by have := congrArg Complex.im h; norm_num at this,
    by simpa [squareCenter_def] using squareCenter_notMem_squareLattice, fun g ↦ ?_⟩
  cases g with
  | r k => exact hpow k.val k.val_lt
  | sr k =>
    rw [squareDihedralAction_sr_eq_pow_mul_conj,
      show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [map_ofNat]]
    exact hpow (-k).val (-k).val_lt

/-! ### Equilateral lattice $\Lambda(1, \epsilon)$ and $D_6$ symmetry action -/

/-- The primitive sixth root of unity $\epsilon = e^{i \pi / 3}$. -/
def equilateralEpsilon : ℂ := Complex.exp (Real.pi * Complex.I / 3)

/-- Definitional unfolding of `equilateralEpsilon`. -/
theorem equilateralEpsilon_def : equilateralEpsilon = Complex.exp (Real.pi * Complex.I / 3) := rfl

/-- Explicit rectangular form $\epsilon = \frac{1}{2} + \frac{\sqrt{3}}{2} i$. -/
theorem equilateralEpsilon_eq :
    equilateralEpsilon = (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [equilateralEpsilon_def,
    show (Real.pi : ℂ) * Complex.I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]; simp)
    (by rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]; simp)

@[simp, grind =] lemma equilateralEpsilon_re : equilateralEpsilon.re = 1 / 2 := by
  rw [equilateralEpsilon_eq]; simp

@[simp, grind =] lemma equilateralEpsilon_im : equilateralEpsilon.im = Real.sqrt 3 / 2 := by
  rw [equilateralEpsilon_eq]; simp

/-- Bridge to `TauCeti`'s elliptic corner `UpperHalfPlane.ρ`: $\epsilon = \rho + 1$. -/
theorem equilateralEpsilon_eq_rho_add_one :
    equilateralEpsilon = (UpperHalfPlane.ρ : ℂ) + 1 := by
  rw [UpperHalfPlane.ρ_add_one_eq_exp, equilateralEpsilon_def]; congr 1; push_cast; ring

/-- Minimal polynomial identity $\epsilon^2 = \epsilon - 1$. -/
theorem equilateralEpsilon_sq : equilateralEpsilon ^ 2 = equilateralEpsilon - 1 := by
  rw [equilateralEpsilon_eq_rho_add_one]; linear_combination UpperHalfPlane.ρ_sq

/-- $\epsilon^3 = -1$. -/
theorem equilateralEpsilon_cube : equilateralEpsilon ^ 3 = -1 := by
  linear_combination (equilateralEpsilon + 1) * equilateralEpsilon_sq

/-- $\epsilon^6 = 1$. -/
theorem equilateralEpsilon_pow_six : equilateralEpsilon ^ 6 = 1 := by
  calc equilateralEpsilon ^ 6 = (equilateralEpsilon ^ 3) ^ 2 := by ring
    _ = 1 := by rw [equilateralEpsilon_cube]; norm_num

/-- Complex conjugation identity $\bar\epsilon = 1 - \epsilon$. -/
theorem conj_equilateralEpsilon : starRingEnd ℂ equilateralEpsilon = 1 - equilateralEpsilon := by
  refine Complex.ext (by simp; norm_num) (by simp)

lemma equilateralEpsilon_sq_eq_rho : equilateralEpsilon ^ 2 = (UpperHalfPlane.ρ : ℂ) := by
  rw [equilateralEpsilon_sq, equilateralEpsilon_eq_rho_add_one]; ring

lemma equilateralEpsilon_mul_conj : equilateralEpsilon * starRingEnd ℂ equilateralEpsilon = 1 := by
  rw [conj_equilateralEpsilon]; linear_combination -equilateralEpsilon_sq

lemma one_sub_equilateralEpsilon_ne_zero : 1 - equilateralEpsilon ≠ 0 := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, equilateralEpsilon_im, Complex.zero_im, zero_sub,
    neg_eq_zero] at him
  linarith [show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]

lemma equilateral_coord_inj {a₁ b₁ a₂ b₂ : ℝ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * equilateralEpsilon =
      (a₂ : ℂ) + (b₂ : ℂ) * equilateralEpsilon) : a₁ = a₂ ∧ b₁ = b₂ := by
  have him := congrArg Complex.im h; have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    equilateralEpsilon_im, zero_mul, add_zero, zero_add] at him
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    equilateralEpsilon_re, zero_mul, sub_zero] at hre
  have hb : b₁ = b₂ := mul_right_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0) him
  exact ⟨by linarith, hb⟩

/-- The equilateral (hexagonal) period lattice $\Lambda(1, \epsilon) = \mathbb{Z} + \mathbb{Z}
\epsilon$, defined via `UpperHalfPlane.ρ.periodPair.lattice`. -/
def equilateralLattice : AddSubgroup ℂ := UpperHalfPlane.ρ.periodPair.lattice.toAddSubgroup

/-- Definitional unfolding of `equilateralLattice`. -/
theorem equilateralLattice_def :
    equilateralLattice = UpperHalfPlane.ρ.periodPair.lattice.toAddSubgroup := rfl

/-- Membership in `equilateralLattice` in integer coordinates `m + n * equilateralEpsilon`. -/
theorem mem_equilateralLattice_iff (z : ℂ) :
    z ∈ equilateralLattice ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * equilateralEpsilon := by
  change z ∈ UpperHalfPlane.ρ.periodPair.lattice ↔ _
  rw [PeriodPair.mem_lattice]
  refine ⟨fun ⟨a, b, h⟩ ↦ ⟨b - a, a, ?_⟩, fun ⟨m, n, h⟩ ↦ ⟨n, m + n, ?_⟩⟩
  · rw [← h]; simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      equilateralEpsilon_eq_rho_add_one, Int.cast_sub]; ring
  · rw [h]; simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one,
      equilateralEpsilon_eq_rho_add_one, Int.cast_add]; ring

lemma intCast_add_intCast_mul_epsilon_mem_equilateralLattice (m n : ℤ) :
    (m : ℂ) + (n : ℂ) * equilateralEpsilon ∈ equilateralLattice :=
  (mem_equilateralLattice_iff _).mpr ⟨m, n, rfl⟩

lemma one_mem_equilateralLattice : (1 : ℂ) ∈ equilateralLattice := by
  simpa using intCast_add_intCast_mul_epsilon_mem_equilateralLattice 1 0

lemma equilateralEpsilon_mem_equilateralLattice : equilateralEpsilon ∈ equilateralLattice := by
  simpa using intCast_add_intCast_mul_epsilon_mem_equilateralLattice 0 1

lemma mul_equilateralEpsilon_mem_equilateralLattice_iff (z : ℂ) :
    equilateralEpsilon * z ∈ equilateralLattice ↔ z ∈ equilateralLattice := by
  rw [mem_equilateralLattice_iff, mem_equilateralLattice_iff]
  refine ⟨fun ⟨m, n, h⟩ ↦ ⟨m + n, -m, ?_⟩, fun ⟨m, n, h⟩ ↦ ⟨-n, m + n, ?_⟩⟩
  · have hinv : (1 - equilateralEpsilon) * equilateralEpsilon = 1 := by
      linear_combination -equilateralEpsilon_sq
    rw [show z = (1 - equilateralEpsilon) * (equilateralEpsilon * z) by
      rw [← mul_assoc, hinv, one_mul], h]
    push_cast; linear_combination -(n : ℂ) * equilateralEpsilon_sq
  · rw [h]; push_cast; linear_combination (n : ℂ) * equilateralEpsilon_sq

lemma conj_mem_equilateralLattice_iff (z : ℂ) :
    starRingEnd ℂ z ∈ equilateralLattice ↔ z ∈ equilateralLattice := by
  have fwd (w : ℂ) (hw : w ∈ equilateralLattice) : starRingEnd ℂ w ∈ equilateralLattice := by
    rcases (mem_equilateralLattice_iff w).mp hw with ⟨m, n, rfl⟩
    refine (mem_equilateralLattice_iff _).mpr ⟨m + n, -n, ?_⟩
    simp only [map_add, map_mul, map_intCast, conj_equilateralEpsilon, Int.cast_add, Int.cast_neg]
    ring
  exact ⟨fun h ↦ by simpa using fwd _ h, fwd z⟩

/-- The half-open fundamental rhombus $\{a + b \epsilon \mid 0 \le a < 1,\; 0 \le b < 1\}$ for
$\Lambda(1, \epsilon)$. -/
def equilateralFundDomain : Set ℂ :=
  {z : ℂ | ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧
    z = (a : ℂ) + (b : ℂ) * equilateralEpsilon}

/-- Definitional unfolding of `equilateralFundDomain`. -/
theorem equilateralFundDomain_def :
    equilateralFundDomain = {z : ℂ | ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧
      z = (a : ℂ) + (b : ℂ) * equilateralEpsilon} := rfl

@[simp, grind =] lemma mem_equilateralFundDomain_iff {z : ℂ} :
    z ∈ equilateralFundDomain ↔ ∃ a b : ℝ, 0 ≤ a ∧ a < 1 ∧ 0 ≤ b ∧ b < 1 ∧
      z = (a : ℂ) + (b : ℂ) * equilateralEpsilon := Iff.rfl

/-- First equilateral triangle center $\frac{1}{3} + \frac{1}{3} \epsilon$. -/
def equilateralCenter1 : ℂ := (1 / 3 : ℂ) + (1 / 3 : ℂ) * equilateralEpsilon

/-- Definitional unfolding of `equilateralCenter1`. -/
theorem equilateralCenter1_def :
    equilateralCenter1 = (1 / 3 : ℂ) + (1 / 3 : ℂ) * equilateralEpsilon := rfl

/-- Second equilateral triangle center $\frac{2}{3} + \frac{2}{3} \epsilon$. -/
def equilateralCenter2 : ℂ := (2 / 3 : ℂ) + (2 / 3 : ℂ) * equilateralEpsilon

/-- Definitional unfolding of `equilateralCenter2`. -/
theorem equilateralCenter2_def :
    equilateralCenter2 = (2 / 3 : ℂ) + (2 / 3 : ℂ) * equilateralEpsilon := rfl

lemma zero_mem_equilateralFundDomain : (0 : ℂ) ∈ equilateralFundDomain :=
  ⟨0, 0, le_rfl, zero_lt_one, le_rfl, zero_lt_one, by simp⟩

lemma equilateralCenter1_mem_equilateralFundDomain : equilateralCenter1 ∈ equilateralFundDomain :=
  ⟨1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by simp [equilateralCenter1]⟩

lemma equilateralCenter2_mem_equilateralFundDomain : equilateralCenter2 ∈ equilateralFundDomain :=
  ⟨2 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by simp [equilateralCenter2]⟩

lemma equilateralCenter1_ne_zero : equilateralCenter1 ≠ 0 := fun h ↦ by
  have ⟨h1, _⟩ := equilateral_coord_inj (a₁ := 1 / 3) (b₁ := 1 / 3) (a₂ := 0) (b₂ := 0)
    (by simpa [equilateralCenter1_def] using h); norm_num at h1

lemma equilateralCenter2_ne_zero : equilateralCenter2 ≠ 0 := fun h ↦ by
  have ⟨h1, _⟩ := equilateral_coord_inj (a₁ := 2 / 3) (b₁ := 2 / 3) (a₂ := 0) (b₂ := 0)
    (by simpa [equilateralCenter2_def] using h); norm_num at h1

lemma equilateralCenter1_ne_equilateralCenter2 : equilateralCenter1 ≠ equilateralCenter2 := by
  intro h; have ⟨h1, _⟩ := equilateral_coord_inj (a₁ := 1 / 3) (b₁ := 1 / 3) (a₂ := 2 / 3)
    (b₂ := 2 / 3) (by simpa [equilateralCenter1_def, equilateralCenter2_def] using h)
  norm_num at h1

lemma equilateralCenter1_add_equilateralCenter2_mem :
    equilateralCenter1 + equilateralCenter2 ∈ equilateralLattice := by
  convert intCast_add_intCast_mul_epsilon_mem_equilateralLattice 1 1 using 1
  simp only [equilateralCenter1_def, equilateralCenter2_def, Int.cast_one]; ring

lemma one_notMem_equilateralFundDomain : (1 : ℂ) ∉ equilateralFundDomain := by
  rintro ⟨a, b, _, ha1, _, _, h⟩
  linarith [(equilateral_coord_inj (a₁ := 1) (b₁ := 0) (a₂ := a) (b₂ := b) (by simpa using h)).1]

lemma equilateralCenter1_notMem_equilateralLattice : equilateralCenter1 ∉ equilateralLattice := by
  rw [mem_equilateralLattice_iff]; rintro ⟨m, n, h⟩
  have ⟨hm, _⟩ := equilateral_coord_inj (a₁ := 1 / 3) (b₁ := 1 / 3) (a₂ := m) (b₂ := n)
    (by simpa [equilateralCenter1_def] using h)
  have : (3 : ℤ) * m = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (m : ℝ) = 1)
  omega

/-- Distinct points of `equilateralFundDomain` are incongruent modulo `equilateralLattice`. -/
theorem eq_of_sub_mem_equilateralLattice_of_mem_equilateralFundDomain {z w : ℂ}
    (hz : z ∈ equilateralFundDomain) (hw : w ∈ equilateralFundDomain)
    (hzw : z - w ∈ equilateralLattice) : z = w := by
  rcases hz with ⟨a₁, b₁, ha₁0, ha₁1, hb₁0, hb₁1, rfl⟩
  rcases hw with ⟨a₂, b₂, ha₂0, ha₂1, hb₂0, hb₂1, rfl⟩
  rw [mem_equilateralLattice_iff] at hzw; rcases hzw with ⟨m, n, hmn⟩
  have ⟨hm, hn⟩ := equilateral_coord_inj (a₁ := a₁ - a₂) (b₁ := b₁ - b₂) (a₂ := m) (b₂ := n)
    (by push_cast; linear_combination hmn)
  have hm0 : m = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
  have hn0 : n = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
  subst hm0; subst hn0; simp only [Int.cast_zero] at hm hn
  rw [show a₁ = a₂ by linarith, show b₁ = b₂ by linarith]

/-- The left dihedral action of `DihedralGroup 6` on `ℂ`: `r k` rotates by $\epsilon^k$ and `sr k`
acts by $z \mapsto \overline{\epsilon^k z} = \epsilon^{-k} \bar z$. -/
def equilateralDihedralAction : DihedralGroup 6 → ℂ → ℂ
  | .r k, z => equilateralEpsilon ^ k.val * z
  | .sr k, z => starRingEnd ℂ (equilateralEpsilon ^ k.val * z)

private lemma equilateralDihedralAction_eq_root (g : DihedralGroup 6) (z : ℂ) :
    equilateralDihedralAction g z = rootDihedralAction equilateralEpsilon g z := by cases g <;> rfl

@[simp, grind =] lemma equilateralDihedralAction_r (k : ZMod 6) (z : ℂ) :
    equilateralDihedralAction (.r k) z = equilateralEpsilon ^ k.val * z := rfl

@[simp, grind =] lemma equilateralDihedralAction_sr (k : ZMod 6) (z : ℂ) :
    equilateralDihedralAction (.sr k) z = starRingEnd ℂ (equilateralEpsilon ^ k.val * z) := rfl

lemma equilateralDihedralAction_sr_eq_pow_mul_conj (k : ZMod 6) (z : ℂ) :
    equilateralDihedralAction (.sr k) z = equilateralEpsilon ^ (-k).val * starRingEnd ℂ z := by
  rw [equilateralDihedralAction_sr, map_mul,
    conj_pow_zmod equilateralEpsilon_pow_six equilateralEpsilon_mul_conj]

/-- The identity of `DihedralGroup 6` acts trivially under `equilateralDihedralAction`. -/
@[simp, grind =] theorem equilateralDihedralAction_one (z : ℂ) :
    equilateralDihedralAction 1 z = z := by
  rw [DihedralGroup.one_def, equilateralDihedralAction_r, ZMod.val_zero, pow_zero, one_mul]

/-- `equilateralDihedralAction` is a left group action of `DihedralGroup 6` on `ℂ`. -/
theorem equilateralDihedralAction_mul (g h : DihedralGroup 6) (z : ℂ) :
    equilateralDihedralAction (g * h) z =
      equilateralDihedralAction g (equilateralDihedralAction h z) := by
  simpa only [equilateralDihedralAction_eq_root] using
    rootDihedralAction_mul equilateralEpsilon_pow_six equilateralEpsilon_mul_conj g h z

@[simp, grind =] lemma equilateralDihedralAction_zero (g : DihedralGroup 6) :
    equilateralDihedralAction g 0 = 0 := by cases g <;> simp

lemma equilateralDihedralAction_add (g : DihedralGroup 6) (z w : ℂ) :
    equilateralDihedralAction g (z + w) =
      equilateralDihedralAction g z + equilateralDihedralAction g w := by
  cases g <;> simp [mul_add, map_add]

lemma equilateralDihedralAction_sub (g : DihedralGroup 6) (z w : ℂ) :
    equilateralDihedralAction g (z - w) =
      equilateralDihedralAction g z - equilateralDihedralAction g w := by
  cases g <;> simp [mul_sub, map_sub]

/-- Every element of `DihedralGroup 6` preserves `equilateralLattice`. -/
theorem equilateralDihedralAction_mem_equilateralLattice_iff (g : DihedralGroup 6) (z : ℂ) :
    equilateralDihedralAction g z ∈ equilateralLattice ↔ z ∈ equilateralLattice := by
  simpa only [equilateralDihedralAction_eq_root] using
    rootDihedralAction_mem_iff mul_equilateralEpsilon_mem_equilateralLattice_iff
      conj_mem_equilateralLattice_iff g z

/-- The induced left `DihedralGroup 6` action on the equilateral torus
`ℂ ⧸ equilateralLattice`. -/
def equilateralTorusAction (g : DihedralGroup 6) (q : ℂ ⧸ equilateralLattice) :
    ℂ ⧸ equilateralLattice :=
  Quotient.liftOn' q (fun z ↦ (equilateralDihedralAction g z : ℂ ⧸ equilateralLattice))
    fun z w hzw ↦ by
      rw [quotient_eq_iff_sub_mem, ← equilateralDihedralAction_sub,
        equilateralDihedralAction_mem_equilateralLattice_iff]
      exact quotient_eq_iff_sub_mem.mp (QuotientAddGroup.eq.mpr
        ((QuotientAddGroup.leftRel_apply (s := equilateralLattice)).mp hzw))

@[simp, grind =] lemma equilateralTorusAction_mk (g : DihedralGroup 6) (z : ℂ) :
    equilateralTorusAction g (z : ℂ ⧸ equilateralLattice) =
      (equilateralDihedralAction g z : ℂ ⧸ equilateralLattice) := rfl

@[simp, grind =] lemma equilateralTorusAction_one (q : ℂ ⧸ equilateralLattice) :
    equilateralTorusAction 1 q = q := Quotient.inductionOn' q fun z ↦ by simp

lemma equilateralTorusAction_mul (g h : DihedralGroup 6) (q : ℂ ⧸ equilateralLattice) :
    equilateralTorusAction (g * h) q = equilateralTorusAction g (equilateralTorusAction h q) :=
  Quotient.inductionOn' q fun z ↦ by simp [equilateralDihedralAction_mul]

lemma equilateralTorusAction_r_two_cube (q : ℂ ⧸ equilateralLattice) :
    equilateralTorusAction (.r 2)
      (equilateralTorusAction (.r 2) (equilateralTorusAction (.r 2) q)) = q := by
  rw [← equilateralTorusAction_mul, ← equilateralTorusAction_mul,
    show (DihedralGroup.r (2 : ZMod 6)) * .r 2 * .r 2 = 1 by decide, equilateralTorusAction_one]

/-- Any subgroup of `DihedralGroup 6` with cardinality strictly greater than $4$ has order
divisible by $6$. -/
theorem six_dvd_card_of_four_lt_card_dihedral6 {H : Subgroup (DihedralGroup 6)}
    (hH : 4 < Nat.card H) : 6 ∣ Nat.card H := by
  have hdvd : Nat.card H ∣ 12 := by
    simpa [DihedralGroup.card] using Subgroup.card_subgroup_dvd_card H
  rcases hdvd with ⟨k, hk⟩
  have : k = 1 ∨ k = 2 := by
    have : 1 ≤ k := by nlinarith
    have : k ≤ 2 := by nlinarith
    omega
  rcases this with rfl | rfl <;> [exact ⟨2, by omega⟩; exact ⟨1, by omega⟩]

/-- Any subgroup of `DihedralGroup 6` with cardinality strictly greater than $4$ contains the
order-$3$ rotation `DihedralGroup.r 2`. -/
theorem r_two_mem_of_four_lt_card_dihedral6 {H : Subgroup (DihedralGroup 6)}
    (hH : 4 < Nat.card H) : DihedralGroup.r 2 ∈ H := by
  classical
  have h3 : 3 ∣ Fintype.card H := by
    rw [← Nat.card_eq_fintype_card]
    exact dvd_trans ⟨2, by norm_num⟩ (six_dvd_card_of_four_lt_card_dihedral6 hH)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨⟨g, hg⟩, hord⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hordg : orderOf g = 3 := by simpa [Subgroup.orderOf_coe] using hord
  cases g with
  | sr k => rw [DihedralGroup.orderOf_sr] at hordg; norm_num at hordg
  | r k =>
    have hall : ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases hall k with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hordg
    · exfalso; rw [DihedralGroup.orderOf_r_one] at hordg; norm_num at hordg
    · exact hg
    · exfalso; have hdvd : orderOf (DihedralGroup.r (3 : ZMod 6)) ∣ 2 :=
        orderOf_dvd_of_pow_eq_one (by decide); rw [hordg] at hdvd; norm_num at hdvd
    · rw [← show (DihedralGroup.r (4 : ZMod 6)) ^ 2 = DihedralGroup.r 2 by decide]
      exact H.pow_mem hg 2
    · exfalso; have : orderOf (DihedralGroup.r (5 : ZMod 6)) = 6 := by
        rw [DihedralGroup.orderOf_r]; decide
      rw [this] at hordg; norm_num at hordg

/-- **Fixed-point classification of the order-3 rotation on the equilateral torus**: a point in
`equilateralFundDomain` is fixed by multiplication by $\epsilon^2$ modulo `equilateralLattice` if
and only if it is `0`, `equilateralCenter1`, or `equilateralCenter2`. -/
theorem equilateral_z3_fixed_iff {z : ℂ} (hz : z ∈ equilateralFundDomain) :
    equilateralEpsilon ^ 2 * z - z ∈ equilateralLattice ↔
      z = 0 ∨ z = equilateralCenter1 ∨ z = equilateralCenter2 := by
  constructor
  · intro hfix; rcases hz with ⟨a, b, ha0, ha1, hb0, hb1, rfl⟩
    rcases (mem_equilateralLattice_iff _).mp hfix with ⟨m, n, hmn⟩
    have ⟨hm, hn⟩ := equilateral_coord_inj (a₁ := -2 * a - b) (b₁ := a - b) (a₂ := m) (b₂ := n)
      (by push_cast; linear_combination hmn - (a : ℂ) * equilateralEpsilon_sq -
        (b : ℂ) * equilateralEpsilon_cube)
    have hn0 : n = 0 := int_eq_zero_of_lt_one (by linarith) (by linarith)
    subst hn0; simp only [Int.cast_zero] at hn; have hab : a = b := by linarith
    have hm_cases : m = 0 ∨ m = -1 ∨ m = -2 := by
      have : (-3 : ℤ) < m := by exact_mod_cast (by linarith : (-3 : ℝ) < m)
      have : m ≤ (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) ≤ 0)
      omega
    rcases hm_cases with rfl | rfl | rfl
    · left; simp only [Int.cast_zero] at hm; simp [show a = 0 by linarith, hab.symm]
    · right; left; simp only [Int.cast_neg, Int.cast_one] at hm
      simp [equilateralCenter1_def, show a = 1 / 3 by linarith, hab.symm]
    · right; right; simp only [Int.cast_neg, Int.cast_ofNat] at hm
      simp [equilateralCenter2_def, show a = 2 / 3 by linarith, hab.symm]
  · rintro (rfl | rfl | rfl)
    · simp
    · convert intCast_add_intCast_mul_epsilon_mem_equilateralLattice (-1) 0 using 1
      simp only [equilateralCenter1_def, Int.cast_neg, Int.cast_one, Int.cast_zero]
      linear_combination (1 / 3 : ℂ) * equilateralEpsilon_sq + (1 / 3 : ℂ) * equilateralEpsilon_cube
    · convert intCast_add_intCast_mul_epsilon_mem_equilateralLattice (-2) 0 using 1
      simp only [equilateralCenter2_def, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
      linear_combination (2 / 3 : ℂ) * equilateralEpsilon_sq + (2 / 3 : ℂ) * equilateralEpsilon_cube

/-- Every non-fixed point of `equilateralFundDomain` has a 3-element $Z_3$-orbit modulo
`equilateralLattice`. -/
theorem equilateral_z3_orbit_pairwise_ne {z : ℂ} (hz : z ∈ equilateralFundDomain)
    (hz0 : z ≠ 0) (hz1 : z ≠ equilateralCenter1) (hz2 : z ≠ equilateralCenter2) :
    equilateralEpsilon ^ 2 * z - z ∉ equilateralLattice ∧
      equilateralEpsilon ^ 4 * z - z ∉ equilateralLattice ∧
      equilateralEpsilon ^ 4 * z - equilateralEpsilon ^ 2 * z ∉ equilateralLattice := by
  have hnot : equilateralEpsilon ^ 2 * z - z ∉ equilateralLattice := by
    rw [equilateral_z3_fixed_iff hz]; push Not; exact ⟨hz0, hz1, hz2⟩
  have hmul2 : ∀ w : ℂ, equilateralEpsilon ^ 2 * w ∈ equilateralLattice ↔ w ∈ equilateralLattice :=
    fun w ↦ by rw [pow_two, mul_assoc, mul_equilateralEpsilon_mem_equilateralLattice_iff,
      mul_equilateralEpsilon_mem_equilateralLattice_iff]
  refine ⟨hnot, fun h40 ↦ hnot ?_, fun h42 ↦ hnot ?_⟩
  · have h := (hmul2 (equilateralEpsilon ^ 4 * z - z)).mpr h40
    rw [show equilateralEpsilon ^ 2 * (equilateralEpsilon ^ 4 * z - z) =
      -(equilateralEpsilon ^ 2 * z - z) by linear_combination z * equilateralEpsilon_pow_six] at h
    exact equilateralLattice.neg_mem_iff.mp h
  · rwa [show equilateralEpsilon ^ 4 * z - equilateralEpsilon ^ 2 * z =
      equilateralEpsilon ^ 2 * (equilateralEpsilon ^ 2 * z - z) by ring, hmul2] at h42

lemma half_not_z3_fixed :
    (1 / 2 : ℂ) ∈ equilateralFundDomain ∧
      equilateralEpsilon ^ 2 * (1 / 2 : ℂ) - (1 / 2 : ℂ) ∉ equilateralLattice := by
  have hmem : (1 / 2 : ℂ) ∈ equilateralFundDomain :=
    ⟨1 / 2, 0, by norm_num, by norm_num, le_rfl, zero_lt_one, by simp⟩
  refine ⟨hmem, ?_⟩; rw [equilateral_z3_fixed_iff hmem]; push Not
  refine ⟨by norm_num, fun h ↦ ?_, fun h ↦ ?_⟩
  · have ⟨_, hb⟩ := equilateral_coord_inj (a₁ := 1 / 2) (b₁ := 0) (a₂ := 1 / 3) (b₂ := 1 / 3)
      (by simpa [equilateralCenter1_def] using h); norm_num at hb
  · have ⟨_, hb⟩ := equilateral_coord_inj (a₁ := 1 / 2) (b₁ := 0) (a₂ := 2 / 3) (b₂ := 2 / 3)
      (by simpa [equilateralCenter2_def] using h); norm_num at hb

private lemma mem_centers_of_r_two_fixed {z : ℂ} (hz : z ∈ equilateralFundDomain) (hz0 : z ≠ 0)
    (hq : equilateralTorusAction (.r 2) (z : ℂ ⧸ equilateralLattice) =
      (z : ℂ ⧸ equilateralLattice)) : z = equilateralCenter1 ∨ z = equilateralCenter2 := by
  have hfix : equilateralEpsilon ^ 2 * z - z ∈ equilateralLattice := by
    have h := quotient_eq_iff_sub_mem.mp hq
    rwa [equilateralDihedralAction_r, show (2 : ZMod 6).val = 2 from rfl] at h
  rcases (equilateral_z3_fixed_iff hz).mp hfix with rfl | h1 | h2
  · exact absurd rfl hz0
  · exact Or.inl h1
  · exact Or.inr h2

/-- **Invariant 2-point set rigidity on the punctured equilateral torus**: if `z₁, z₂` lie in
`equilateralFundDomain` with `z₁ ≠ 0` and `z₁ + z₂ ∈ equilateralLattice`, and `{[z₁], [z₂]}` is
preserved modulo `equilateralLattice` by a subgroup `H ≤ DihedralGroup 6` of order $> 4$, then
`{z₁, z₂} = {equilateralCenter1, equilateralCenter2}`. -/
theorem eq_equilateralCenters_of_invariant_pair_dihedral6 {H : Subgroup (DihedralGroup 6)}
    (hH : 4 < Nat.card H) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ equilateralFundDomain)
    (hz₂ : z₂ ∈ equilateralFundDomain) (hz₁0 : z₁ ≠ 0) (hsum : z₁ + z₂ ∈ equilateralLattice)
    (hinv : ∀ g ∈ H,
      (equilateralDihedralAction g z₁ - z₁ ∈ equilateralLattice ∨
        equilateralDihedralAction g z₁ - z₂ ∈ equilateralLattice) ∧
      (equilateralDihedralAction g z₂ - z₁ ∈ equilateralLattice ∨
        equilateralDihedralAction g z₂ - z₂ ∈ equilateralLattice)) :
    (z₁ = equilateralCenter1 ∧ z₂ = equilateralCenter2) ∨
      (z₁ = equilateralCenter2 ∧ z₂ = equilateralCenter1) := by
  have hact := hinv (.r 2) (r_two_mem_of_four_lt_card_dihedral6 hH)
  have lift (z : ℂ) (h : equilateralDihedralAction (.r 2) z - z₁ ∈ equilateralLattice ∨
      equilateralDihedralAction (.r 2) z - z₂ ∈ equilateralLattice) :
      equilateralTorusAction (.r 2) (z : ℂ ⧸ equilateralLattice) = (z₁ : ℂ ⧸ equilateralLattice) ∨
      equilateralTorusAction (.r 2) (z : ℂ ⧸ equilateralLattice) = (z₂ : ℂ ⧸ equilateralLattice) :=
    h.imp quotient_eq_iff_sub_mem.mpr quotient_eq_iff_sub_mem.mpr
  have hfix1 := (order_three_fixed_of_pair_invariant equilateralTorusAction_r_two_cube
    (lift z₁ hact.1) (lift z₂ hact.2)).1
  rcases mem_centers_of_r_two_fixed hz₁ hz₁0 hfix1 with rfl | rfl
  · exact Or.inl ⟨rfl, eq_of_sub_mem_equilateralLattice_of_mem_equilateralFundDomain hz₂
      equilateralCenter2_mem_equilateralFundDomain
      (by convert equilateralLattice.sub_mem hsum equilateralCenter1_add_equilateralCenter2_mem
            using 1; ring)⟩
  · exact Or.inr ⟨rfl, eq_of_sub_mem_equilateralLattice_of_mem_equilateralFundDomain hz₂
      equilateralCenter1_mem_equilateralFundDomain
      (by convert equilateralLattice.sub_mem hsum equilateralCenter1_add_equilateralCenter2_mem
            using 1; ring)⟩

/-- **Two-pair $Z_3$-invariance/interchange rigidity on the equilateral torus**: if `r 2`
preserves or swaps two two-point sets `{v₁, v₂}` and `{n₁, n₂}` in `ℂ ⧸ equilateralLattice`,
then it preserves each pair individually and fixes all four cosets. -/
theorem equilateral_two_pair_z3_rigidity {v₁ v₂ n₁ n₂ : ℂ ⧸ equilateralLattice}
    (h : (equilateralTorusAction (.r 2) '' ({v₁, v₂} : Set _) = {v₁, v₂} ∧
          equilateralTorusAction (.r 2) '' ({n₁, n₂} : Set _) = {n₁, n₂}) ∨
         (equilateralTorusAction (.r 2) '' ({v₁, v₂} : Set _) = {n₁, n₂} ∧
          equilateralTorusAction (.r 2) '' ({n₁, n₂} : Set _) = {v₁, v₂})) :
    (equilateralTorusAction (.r 2) '' ({v₁, v₂} : Set _) = {v₁, v₂} ∧
      equilateralTorusAction (.r 2) '' ({n₁, n₂} : Set _) = {n₁, n₂}) ∧
      equilateralTorusAction (.r 2) v₁ = v₁ ∧ equilateralTorusAction (.r 2) v₂ = v₂ ∧
      equilateralTorusAction (.r 2) n₁ = n₁ ∧ equilateralTorusAction (.r 2) n₂ = n₂ := by
  have hpres := order_three_preserve_of_preserve_or_swap equilateralTorusAction_r_two_cube h
  have fixPair : ∀ {x y : ℂ ⧸ equilateralLattice},
      equilateralTorusAction (.r 2) '' ({x, y} : Set _) = {x, y} →
      equilateralTorusAction (.r 2) x = x ∧ equilateralTorusAction (.r 2) y = y := fun hxy ↦
    order_three_fixed_of_pair_invariant equilateralTorusAction_r_two_cube
      (by simpa using show _ ∈ ({_, _} : Set _) from hxy ▸ ⟨_, by simp, rfl⟩)
      (by simpa using show _ ∈ ({_, _} : Set _) from hxy ▸ ⟨_, by simp, rfl⟩)
  exact ⟨hpres, (fixPair hpres.1).1, (fixPair hpres.1).2, (fixPair hpres.2).1, (fixPair hpres.2).2⟩

/-- Coordinate form of `equilateral_two_pair_z3_rigidity`: if `v₁, v₂, n₁, n₂` lie in
`equilateralFundDomain \ {0}` and `r 2` preserves or swaps `{[v₁], [v₂]}` and `{[n₁], [n₂]}` in
`ℂ ⧸ equilateralLattice`, then all four lie in `{equilateralCenter1, equilateralCenter2}`. -/
theorem equilateral_two_pair_z3_mem_centers {v₁ v₂ n₁ n₂ : ℂ}
    (hv₁ : v₁ ∈ equilateralFundDomain) (hv₂ : v₂ ∈ equilateralFundDomain)
    (hn₁ : n₁ ∈ equilateralFundDomain) (hn₂ : n₂ ∈ equilateralFundDomain)
    (hv₁0 : v₁ ≠ 0) (hv₂0 : v₂ ≠ 0) (hn₁0 : n₁ ≠ 0) (hn₂0 : n₂ ≠ 0)
    (h : let q : ℂ → ℂ ⧸ equilateralLattice := QuotientAddGroup.mk
      (equilateralTorusAction (.r 2) '' ({q v₁, q v₂} : Set _) = {q v₁, q v₂} ∧
        equilateralTorusAction (.r 2) '' ({q n₁, q n₂} : Set _) = {q n₁, q n₂}) ∨
      (equilateralTorusAction (.r 2) '' ({q v₁, q v₂} : Set _) = {q n₁, q n₂} ∧
        equilateralTorusAction (.r 2) '' ({q n₁, q n₂} : Set _) = {q v₁, q v₂})) :
    (v₁ = equilateralCenter1 ∨ v₁ = equilateralCenter2) ∧
      (v₂ = equilateralCenter1 ∨ v₂ = equilateralCenter2) ∧
      (n₁ = equilateralCenter1 ∨ n₁ = equilateralCenter2) ∧
      (n₂ = equilateralCenter1 ∨ n₂ = equilateralCenter2) := by
  have ⟨_, hfv1, hfv2, hfn1, hfn2⟩ := equilateral_two_pair_z3_rigidity h
  exact ⟨mem_centers_of_r_two_fixed hv₁ hv₁0 hfv1, mem_centers_of_r_two_fixed hv₂ hv₂0 hfv2,
    mem_centers_of_r_two_fixed hn₁ hn₁0 hfn1, mem_centers_of_r_two_fixed hn₂ hn₂0 hfn2⟩

/-! ### Equilateral conjugate-period relation and obstruction -/

/-- **Equilateral conjugate-period relation**: if
$-\overline{\omega_1} = \alpha \Phi_1 + \beta \omega_1$ and
$-\overline{\epsilon \omega_1} = \alpha ((\epsilon - 1) \Phi_1) + \beta (\epsilon \omega_1)$, then
$2(1 - \epsilon)\alpha \Phi_1 = (2\epsilon - 1)\beta \omega_1$. -/
theorem equilateral_period_relation {ω₁ Φ₁ α β : ℂ}
    (h₁ : -starRingEnd ℂ ω₁ = α * Φ₁ + β * ω₁)
    (h₂ : -starRingEnd ℂ (equilateralEpsilon * ω₁) =
      α * ((equilateralEpsilon - 1) * Φ₁) + β * (equilateralEpsilon * ω₁)) :
    2 * (1 - equilateralEpsilon) * (α * Φ₁) = (2 * equilateralEpsilon - 1) * (β * ω₁) := by
  have hconj : -starRingEnd ℂ (equilateralEpsilon * ω₁) =
      (1 - equilateralEpsilon) * (-starRingEnd ℂ ω₁) := by
    rw [map_mul, conj_equilateralEpsilon]; ring
  rw [hconj, h₁] at h₂; linear_combination h₂

/-- **Equilateral period contradiction**: the system
$-\overline{\omega_1} = \alpha \Phi_1 + \beta \omega_1$ and
$-\overline{\epsilon \omega_1} = \alpha ((\epsilon - 1) \Phi_1) + \beta (\epsilon \omega_1)$
has no solution with $\omega_1 \ne 0$ and $\beta = 0$. -/
theorem equilateral_period_contradiction {ω₁ Φ₁ α β : ℂ}
    (hω : ω₁ ≠ 0) (hβ : β = 0)
    (h₁ : -starRingEnd ℂ ω₁ = α * Φ₁ + β * ω₁)
    (h₂ : -starRingEnd ℂ (equilateralEpsilon * ω₁) =
      α * ((equilateralEpsilon - 1) * Φ₁) + β * (equilateralEpsilon * ω₁)) : False := by
  have hrel := equilateral_period_relation h₁ h₂
  rw [hβ, zero_mul, mul_zero] at hrel
  have hαΦ : α * Φ₁ = 0 :=
    (mul_eq_zero.mp hrel).resolve_left (mul_ne_zero two_ne_zero one_sub_equilateralEpsilon_ne_zero)
  rw [hαΦ, hβ, zero_mul, add_zero, neg_eq_zero] at h₁
  exact hω (by simpa using congrArg (starRingEnd ℂ) h₁)

/-- Sharpness witness for `equilateral_period_contradiction`: when $\beta \ne 0$ is permitted, the
equilateral conjugate-period system admits solutions with $\omega_1 \ne 0$. -/
theorem exists_equilateral_period_solution_of_ne_zero :
    ∃ ω₁ Φ₁ α β : ℂ, ω₁ ≠ 0 ∧ β ≠ 0 ∧
      -starRingEnd ℂ ω₁ = α * Φ₁ + β * ω₁ ∧
      -starRingEnd ℂ (equilateralEpsilon * ω₁) =
        α * ((equilateralEpsilon - 1) * Φ₁) + β * (equilateralEpsilon * ω₁) := by
  refine ⟨1, 1, 1 - 2 * equilateralEpsilon, 2 * equilateralEpsilon - 2, one_ne_zero,
    fun h ↦ one_sub_equilateralEpsilon_ne_zero (by linear_combination -(1 / 2 : ℂ) * h),
    by simp; ring, by rw [mul_one, conj_equilateralEpsilon]; ring⟩

end SymmetricTorus
