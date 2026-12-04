module

public import PaperLib.Combinatorics.Polytope.CubeCover.AffineHyperplane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Finite-Field Affine Hyperplane Covers: Jamison's and Bruen's Theorems

This module formalizes affine hyperplanes via linear functionals, Taylor-shift vanishing order for
multivariate polynomials, and the polynomial-method proofs of Bruen's multiset covering theorem
and Jamison's hyperplane covering theorem over finite fields:

1. **Dual linear equations for affine hyperplanes (`AffineSubspace`)**:
   - `AffineSubspace.ofDualEq φ b`: the affine subspace `{v : V | φ v = b}` defined by a linear
     functional `φ : Module.Dual F V` and scalar `b : F` (`⊥` when `φ = 0` and `b ≠ 0`, `⊤` when
     `φ = 0` and `b = 0`, and nonempty with direction `LinearMap.ker φ` when `φ ≠ 0`).
   - Characterization of `PaperLib.AffineSubspace.IsHyperplane` via nonzero linear functionals and
     unit-RHS normalization when `(0 : V) ∉ H`.
2. **Taylor-shift vanishing multiplicity and polynomial degree bound (`MvPolynomial`)**:
   - `MvPolynomial.vanishesWithOrder f v t`: vanishing of all Taylor coefficients of `f` at `v` of
     total degree `< t`, with closure under `0`, `1`, `+`, `•`, `*`, and `Finset.prod`.
   - `MvPolynomial.le_totalDegree_of_vanishesWithOrder`: for a finite field `F` of order `q`,
     `1 ≤ m`, `1 ≤ t`, and `f : MvPolynomial (Fin m) F` with `eval 0 f ≠ 0` vanishing with order
     `≥ t` at every nonzero point of `Fin m → F`, `(m + t - 1) * (q - 1) ≤ f.totalDegree`.
3. **Bruen's and Jamison's covering theorems and witnesses (`AffineSubspace`)**:
   - `AffineSubspace.bruen_multiset_hyperplane_cover`: any multiset `ℋ` of affine hyperplanes
     avoiding `0` in a finite-dimensional space `V` (`1 ≤ finrank F V`) over a finite field `F`
     that covers every `v ≠ 0` at least `t ≥ 1` times satisfies
     `(finrank F V + t - 1) * (Nat.card F - 1) ≤ ℋ.card`.
   - `AffineSubspace.jamison_finset_hyperplane_cover` and
     `AffineSubspace.jamison_finset_hyperplane_cover_eq`: Jamison's bound
     `finrank F V * (Nat.card F - 1) ≤ ℋ.card` for finite sets of hyperplanes covering
     `Set.univ \ {0}`.
   - Tightness and hypothesis-sharpness witnesses on `Fin 2 → ZMod 3` and `Fin 0 → ZMod 3`.

## Main declarations

- `AffineSubspace.ofDualEq`, `AffineSubspace.isHyperplane_ofDualEq`,
  `AffineSubspace.isHyperplane_iff_exists_ofDualEq`,
  `AffineSubspace.isHyperplane_and_zero_notMem_iff_exists_ofDualEq_one`.
- `MvPolynomial.vanishesWithOrder`, `MvPolynomial.vanishesWithOrder_finset_prod`,
  `MvPolynomial.le_totalDegree_of_vanishesWithOrder`.
- `AffineSubspace.bruen_multiset_hyperplane_cover`,
  `AffineSubspace.jamison_finset_hyperplane_cover`,
  `AffineSubspace.jamison_finset_hyperplane_cover_eq`.
- `AffineSubspace.bruen_tight_witness_zmod3`,
  `AffineSubspace.bruen_sharp_finrank_zero_zmod3`,
  `AffineSubspace.jamison_sharp_zero_mem_zmod3`.
-/

@[expose] public section

namespace AffineSubspace

open PaperLib.AffineSubspace (IsHyperplane isHyperplane_iff_finrank_direction_add_one_eq)

/-! ### 1. Affine hyperplanes and dual linear equations -/

section DualEq

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]

/-- The affine subspace `{v : V | φ v = b}` cut out by a linear functional `φ : Module.Dual F V`
and scalar `b : F`. It equals `⊥` when `φ = 0` and `b ≠ 0`, `⊤` when `φ = 0` and `b = 0`, and an
affine hyperplane whenever `φ ≠ 0` over a field. -/
def ofDualEq (φ : Module.Dual F V) (b : F) : AffineSubspace F V where
  carrier := {v : V | φ v = b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq] at hp₁ hp₂ hp₃ ⊢
    simp [map_add, map_smul, map_sub, hp₁, hp₂, hp₃]

/-- Explicit carrier description of `AffineSubspace.ofDualEq`. -/
theorem ofDualEq_def (φ : Module.Dual F V) (b : F) : (ofDualEq φ b : Set V) = {v : V | φ v = b} :=
  rfl

@[simp] theorem coe_ofDualEq (φ : Module.Dual F V) (b : F) :
    ((ofDualEq φ b : AffineSubspace F V) : Set V) = {v : V | φ v = b} := rfl

@[simp, grind =] theorem mem_ofDualEq_iff {φ : Module.Dual F V} {b : F} {v : V} :
    v ∈ ofDualEq φ b ↔ φ v = b := Iff.rfl

/-- The origin `0 : V` lies outside `ofDualEq φ b` if and only if `b ≠ 0`. -/
theorem zero_notMem_ofDualEq_iff (φ : Module.Dual F V) (b : F) :
    (0 : V) ∉ ofDualEq φ b ↔ b ≠ 0 := by simp [eq_comm]

/-- For `φ = 0` and `b ≠ 0`, `ofDualEq 0 b` is empty (`⊥`). -/
theorem ofDualEq_zero_of_ne_zero {b : F} (hb : b ≠ 0) : ofDualEq (0 : Module.Dual F V) b = ⊥ := by
  rw [AffineSubspace.ext_iff, coe_ofDualEq, bot_coe]; ext v; simp [hb.symm]

/-- For `φ = 0` and `b = 0`, `ofDualEq 0 0` is the whole space (`⊤`). -/
theorem ofDualEq_zero_zero : ofDualEq (0 : Module.Dual F V) (0 : F) = ⊤ := by ext v; simp

end DualEq

section DualEqField

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Rescaling both the linear functional and constant term by a nonzero scalar preserves
`ofDualEq`. -/
theorem ofDualEq_smul_eq {c : F} (hc : c ≠ 0) (φ : Module.Dual F V) (b : F) :
    ofDualEq (c • φ) (c * b) = ofDualEq φ b := by ext v; simp [hc]

/-- When `φ ≠ 0`, the affine subspace `ofDualEq φ b` is nonempty. -/
theorem nonempty_ofDualEq_of_ne_zero {φ : Module.Dual F V} (hφ : φ ≠ 0) (b : F) :
    (ofDualEq φ b : Set V).Nonempty := by
  have hne : ∃ u : V, φ u ≠ 0 := by by_contra h; push Not at h; exact hφ (LinearMap.ext h)
  obtain ⟨u, hu⟩ := hne
  exact ⟨(b * (φ u)⁻¹) • u, by simp [hu]⟩

/-- When `φ ≠ 0`, the direction of `ofDualEq φ b` is `LinearMap.ker φ`. -/
theorem direction_ofDualEq_of_ne_zero {φ : Module.Dual F V} (hφ : φ ≠ 0) (b : F) :
    (ofDualEq φ b).direction = LinearMap.ker φ := by
  obtain ⟨p, hp⟩ := nonempty_ofDualEq_of_ne_zero hφ b
  have hp' : φ p = b := hp
  ext v
  rw [← vadd_mem_iff_mem_direction v hp, vadd_eq_add, mem_ofDualEq_iff, map_add, hp',
    LinearMap.mem_ker, add_eq_right]

end DualEqField

section IsHyperplane

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- An affine locus `ofDualEq φ b` is a hyperplane if and only if `φ ≠ 0`. -/
@[grind =]
theorem isHyperplane_ofDualEq (φ : Module.Dual F V) (b : F) :
    IsHyperplane (ofDualEq φ b) ↔ φ ≠ 0 := by
  rw [isHyperplane_iff_finrank_direction_add_one_eq]
  constructor
  · rintro ⟨hne, hrank⟩ rfl
    by_cases hb : b = 0
    · subst hb; rw [ofDualEq_zero_zero, direction_top, finrank_top] at hrank; omega
    · rw [ofDualEq_zero_of_ne_zero hb, bot_coe] at hne; exact Set.not_nonempty_empty hne
  · intro hφ
    refine ⟨nonempty_ofDualEq_of_ne_zero hφ b, ?_⟩
    rw [direction_ofDualEq_of_ne_zero hφ b]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hφ

/-- An affine subspace is a hyperplane if and only if it equals `ofDualEq φ b` for some nonzero
linear functional `φ : Module.Dual F V` and scalar `b : F`. -/
theorem isHyperplane_iff_exists_ofDualEq (H : AffineSubspace F V) :
    IsHyperplane H ↔ ∃ (φ : Module.Dual F V) (b : F), φ ≠ 0 ∧ H = ofDualEq φ b := by
  constructor
  · intro hH
    obtain ⟨⟨p, hp⟩, hrank⟩ := (isHyperplane_iff_finrank_direction_add_one_eq H).mp hH
    have hann : Module.finrank F H.direction.dualAnnihilator = 1 := by
      have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq H.direction; omega
    have hbot : H.direction.dualAnnihilator ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hann; omega
    obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hle : H.direction ≤ LinearMap.ker φ := fun v hv ↦
      (Submodule.mem_dualAnnihilator φ).mp hφ_mem v hv
    have hker_rank : Module.finrank F (LinearMap.ker φ) = Module.finrank F H.direction := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne; omega
    have hdir : H.direction = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hle hker_rank.symm
    exact ⟨φ, φ p, hφ_ne, (eq_iff_direction_eq_of_mem hp (mem_ofDualEq_iff.mpr rfl)).mpr
      (hdir.trans (direction_ofDualEq_of_ne_zero hφ_ne (φ p)).symm)⟩
  · rintro ⟨φ, b, hφ, rfl⟩; exact (isHyperplane_ofDualEq φ b).mpr hφ

/-- An affine subspace is a hyperplane if and only if its carrier has the form `{v : V | φ v = b}`
for some nonzero `φ : Module.Dual F V` and `b : F`. -/
theorem isHyperplane_iff_exists_dual_set (H : AffineSubspace F V) :
    IsHyperplane H ↔
      ∃ (φ : Module.Dual F V) (b : F), φ ≠ 0 ∧ (H : Set V) = {v : V | φ v = b} := by
  rw [isHyperplane_iff_exists_ofDualEq]
  exact ⟨fun ⟨φ, b, hφ, h⟩ ↦ ⟨φ, b, hφ, congrArg (fun S : AffineSubspace F V ↦ (S : Set V)) h⟩,
    fun ⟨φ, b, hφ, h⟩ ↦ ⟨φ, b, hφ, SetLike.coe_injective h⟩⟩

/-- An affine subspace `H` is a hyperplane missing `0` if and only if `H = ofDualEq φ 1` for some
nonzero linear functional `φ : Module.Dual F V`. -/
theorem isHyperplane_and_zero_notMem_iff_exists_ofDualEq_one (H : AffineSubspace F V) :
    (IsHyperplane H ∧ (0 : V) ∉ H) ↔ ∃ φ : Module.Dual F V, φ ≠ 0 ∧ H = ofDualEq φ 1 := by
  constructor
  · rintro ⟨hH, h0⟩
    obtain ⟨φ, b, hφ, rfl⟩ := (isHyperplane_iff_exists_ofDualEq H).mp hH
    have hb : b ≠ 0 := (zero_notMem_ofDualEq_iff φ b).mp h0
    refine ⟨b⁻¹ • φ, smul_ne_zero (inv_ne_zero hb) hφ, ?_⟩
    rw [← ofDualEq_smul_eq (inv_ne_zero hb) φ b, inv_mul_cancel₀ hb]
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨(isHyperplane_ofDualEq φ 1).mpr hφ, (zero_notMem_ofDualEq_iff φ 1).mpr one_ne_zero⟩

/-- An affine subspace `H` is a hyperplane missing `0` if and only if its carrier has the form
`{v : V | φ v = 1}` for some nonzero `φ : Module.Dual F V`. -/
theorem isHyperplane_and_zero_notMem_iff_exists_dual_eq_one (H : AffineSubspace F V) :
    (IsHyperplane H ∧ (0 : V) ∉ H) ↔
      ∃ φ : Module.Dual F V, φ ≠ 0 ∧ (H : Set V) = {v : V | φ v = 1} := by
  rw [isHyperplane_and_zero_notMem_iff_exists_ofDualEq_one]
  exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, congrArg (fun S : AffineSubspace F V ↦ (S : Set V)) h⟩,
    fun ⟨φ, hφ, h⟩ ↦ ⟨φ, hφ, SetLike.coe_injective h⟩⟩

end IsHyperplane

end AffineSubspace

/-! ### 2. Polynomial vanishing order via Taylor shifts and Bruen's degree bound -/

namespace MvPolynomial

section VanishesWithOrder

variable {σ F : Type*} [CommRing F]

/-- Predicate that a multivariate polynomial `f : MvPolynomial σ F` vanishes at `v : σ → F` with
order at least `t`: all monomial coefficients of total degree `< t` in the Taylor shift
`aeval (fun i ↦ X i + C (v i)) f` are zero. -/
def vanishesWithOrder (f : MvPolynomial σ F) (v : σ → F) (t : ℕ) : Prop :=
  ∀ α : σ →₀ ℕ, α.sum (fun _ k ↦ k) < t → (aeval (fun i ↦ X i + C (v i)) f).coeff α = 0

/-- Definitional unfolding of `MvPolynomial.vanishesWithOrder`. -/
theorem vanishesWithOrder_def (f : MvPolynomial σ F) (v : σ → F) (t : ℕ) :
    vanishesWithOrder f v t =
      (∀ α : σ →₀ ℕ, α.sum (fun _ k ↦ k) < t →
        (aeval (fun i ↦ X i + C (v i)) f).coeff α = 0) := rfl

/-- Characterization of `MvPolynomial.vanishesWithOrder` in terms of Taylor coefficients. -/
theorem vanishesWithOrder_iff (f : MvPolynomial σ F) (v : σ → F) (t : ℕ) :
    vanishesWithOrder f v t ↔
      ∀ α : σ →₀ ℕ, α.sum (fun _ k ↦ k) < t → (aeval (fun i ↦ X i + C (v i)) f).coeff α = 0 :=
  Iff.rfl

private lemma vanishesWithOrder_iff_le_orderAt (f : MvPolynomial σ F) (v : σ → F) (t : ℕ) :
    vanishesWithOrder f v t ↔ (t : ℕ∞) ≤ f.orderAt v := by
  rw [vanishesWithOrder_iff, le_orderAt_iff]
  refine forall_congr' fun α ↦ ?_
  rw [taylor_apply, Finsupp.degree_apply]
  exact ⟨fun h hlt ↦ h (Nat.cast_lt.mp hlt), fun h hlt ↦ h (Nat.cast_lt.mpr hlt)⟩

/-- The zero polynomial vanishes with every order at every point. -/
@[simp]
theorem vanishesWithOrder_zero (v : σ → F) (t : ℕ) :
    vanishesWithOrder (0 : MvPolynomial σ F) v t := by
  rw [vanishesWithOrder_iff_le_orderAt, orderAt_zero]; exact le_top

/-- Every polynomial vanishes with order at least `0` at every point. -/
@[simp]
theorem vanishesWithOrder_zero_order (f : MvPolynomial σ F) (v : σ → F) :
    vanishesWithOrder f v 0 := fun _ hα ↦ by omega

/-- Vanishing with order `≥ t₂` implies vanishing with order `≥ t₁` for `t₁ ≤ t₂`. -/
theorem vanishesWithOrder_mono {f : MvPolynomial σ F} {v : σ → F} {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) (hf : vanishesWithOrder f v t₂) : vanishesWithOrder f v t₁ :=
  fun α hα ↦ hf α (lt_of_lt_of_le hα h)

/-- Vanishing with order at least `1` at `v` is equivalent to `eval v f = 0`. -/
@[simp, grind =] theorem vanishesWithOrder_one_iff (f : MvPolynomial σ F) (v : σ → F) :
    vanishesWithOrder f v 1 ↔ eval v f = 0 := by
  rw [vanishesWithOrder_iff_le_orderAt, ← orderAt_pos_iff, Nat.cast_one, Order.one_le_iff_pos]

/-- Vanishing with order `≥ t` is closed under polynomial addition. -/
theorem vanishesWithOrder_add {f g : MvPolynomial σ F} {v : σ → F} {t : ℕ}
    (hf : vanishesWithOrder f v t) (hg : vanishesWithOrder g v t) : vanishesWithOrder (f + g) v t :=
  (vanishesWithOrder_iff_le_orderAt ..).mpr <|
    (le_min ((vanishesWithOrder_iff_le_orderAt ..).mp hf)
      ((vanishesWithOrder_iff_le_orderAt ..).mp hg)).trans (min_orderAt_le_orderAt_add f g v)

/-- Vanishing with order `≥ t` is preserved under scalar multiplication. -/
theorem vanishesWithOrder_smul (c : F) {f : MvPolynomial σ F} {v : σ → F} {t : ℕ}
    (hf : vanishesWithOrder f v t) : vanishesWithOrder (c • f) v t := by
  rw [vanishesWithOrder_iff_le_orderAt] at hf ⊢; rw [Algebra.smul_def, algebraMap_eq]
  exact (le_add_of_nonneg_of_le bot_le hf).trans (le_orderAt_mul (C c) f v)

/-- Vanishing with order `≥ t` is closed under finite sums. -/
theorem vanishesWithOrder_finset_sum {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ F)
    {v : σ → F} {t : ℕ} (hg : ∀ i ∈ s, vanishesWithOrder (g i) v t) :
    vanishesWithOrder (∑ i ∈ s, g i) v t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact vanishesWithOrder_add (hg i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

/-- Multiplying polynomials that vanish with orders `≥ t₁` and `≥ t₂` at `v` produces a polynomial
vanishing with order `≥ t₁ + t₂` at `v`. -/
theorem vanishesWithOrder_mul {f g : MvPolynomial σ F} {v : σ → F} {t₁ t₂ : ℕ}
    (hf : vanishesWithOrder f v t₁) (hg : vanishesWithOrder g v t₂) :
    vanishesWithOrder (f * g) v (t₁ + t₂) := by
  rw [vanishesWithOrder_iff_le_orderAt] at hf hg ⊢
  rw [show ((t₁ + t₂ : ℕ) : ℕ∞) = (t₁ : ℕ∞) + (t₂ : ℕ∞) from Nat.cast_add t₁ t₂]
  exact (add_le_add hf hg).trans (le_orderAt_mul f g v)

/-- If at least `t` factors of a finite product `∏ i ∈ s, g i` vanish at `v`, then the product
vanishes at `v` with order at least `t`. -/
theorem vanishesWithOrder_finset_prod {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ F)
    (v : σ → F) {t : ℕ} [DecidablePred fun i ↦ eval v (g i) = 0]
    (ht : t ≤ (s.filter fun i ↦ eval v (g i) = 0).card) :
    vanishesWithOrder (∏ i ∈ s, g i) v t := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hfull : ∀ (s₀ : Finset ι),
      vanishesWithOrder (∏ i ∈ s₀, g i) v (s₀.filter fun i ↦ eval v (g i) = 0).card := by
    intro s₀
    induction s₀ using Finset.induction_on with
    | empty => simp
    | @insert i s₀ hi ih =>
      rw [Finset.prod_insert hi, Finset.filter_insert]
      by_cases hvi : eval v (g i) = 0
      · rw [show (if eval v (g i) = 0 then insert i (s₀.filter fun j ↦ eval v (g j) = 0)
            else s₀.filter fun j ↦ eval v (g j) = 0).card =
            1 + (s₀.filter fun j ↦ eval v (g j) = 0).card from by
          split_ifs; rw [Finset.card_insert_of_notMem (by simp [hi]), add_comm]]
        exact vanishesWithOrder_mul ((vanishesWithOrder_one_iff (g i) v).mpr hvi) ih
      · rw [show (if eval v (g i) = 0 then insert i (s₀.filter fun j ↦ eval v (g j) = 0)
            else s₀.filter fun j ↦ eval v (g j) = 0).card =
            0 + (s₀.filter fun j ↦ eval v (g j) = 0).card from by split_ifs; rw [zero_add]]
        exact vanishesWithOrder_mul (vanishesWithOrder_zero_order (g i) v) ih
  exact vanishesWithOrder_mono ht (hfull s)

end VanishesWithOrder

section DegreeBound

private lemma uniqueAlgEquiv_comp_X_add_C {F : Type*} [CommRing F]
    (f : MvPolynomial (Fin 1) F) (c : F) :
    (uniqueAlgEquiv F (Fin 1) f).comp (Polynomial.X + Polynomial.C c) =
      uniqueAlgEquiv F (Fin 1) (aeval (fun i ↦ X i + C c) f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, Polynomial.add_comp, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [Subsingleton.elim i 0, map_mul, map_mul, Polynomial.mul_comp, hp]; simp

private lemma le_totalDegree_of_vanishesWithOrder_one {F : Type*} [Field F] [Finite F]
    {t : ℕ} (f : MvPolynomial (Fin 1) F) (hf0 : eval 0 f ≠ 0)
    (hvan : ∀ v : Fin 1 → F, v ≠ 0 → vanishesWithOrder f v t) :
    t * (Nat.card F - 1) ≤ f.totalDegree := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let P : Polynomial F := uniqueAlgEquiv F (Fin 1) f
  have hP_eval0 : P.eval 0 ≠ 0 := by
    have hev : P.eval 0 = eval 0 f :=
      eval₂_const_uniqueAlgEquiv (R := F) (σ := Fin 1) (f := f) (φ := RingHom.id F) (a := (0 : F))
    rw [hev]; exact hf0
  have hP_ne0 : P ≠ 0 := fun h ↦ hP_eval0 (by simp [h])
  have hP_deg : P.natDegree = f.totalDegree := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
      rw [coeff_uniqueAlgEquiv]; by_contra hcoeff
      have hle := le_totalDegree (mem_support_iff.mpr hcoeff)
      simp only [Finsupp.sum_single_index] at hle; omega
    · refine Finset.sup_le fun d hd ↦ ?_
      rw [show d.sum (fun _ k ↦ k) = d 0 from by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp]
      apply Polynomial.le_natDegree_of_mem_supp
      rw [Polynomial.mem_support_iff, coeff_uniqueAlgEquiv, show (default : Fin 1) = 0 from rfl,
        show Finsupp.single (0 : Fin 1) (d 0) = d from
          Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, Finsupp.single_eq_same]]
      exact mem_support_iff.mp hd
  have hdvd :
      (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c) ^ t) ∣ P := by
    refine Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab ↦ (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab).pow)
      fun c hc ↦ ?_
    have hvan_c := hvan (fun _ : Fin 1 ↦ c) fun hv0 ↦
      (Finset.mem_erase.mp hc).1 (congrFun hv0 0)
    rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
    intro k hk; rw [uniqueAlgEquiv_comp_X_add_C f c, coeff_uniqueAlgEquiv]
    exact hvan_c (Finsupp.single default k) (by simpa using hk)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hP_ne0
  rw [Polynomial.natDegree_prod_of_monic _ _
    fun c _ ↦ (Polynomial.monic_X_sub_C c).pow t] at hdeg_le
  have hcard : ((Finset.univ : Finset F).erase 0).card = Nat.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.card_eq_fintype_card]
  have hsum : (∑ c ∈ (Finset.univ : Finset F).erase 0,
      ((Polynomial.X - Polynomial.C c) ^ t).natDegree) = t * (Nat.card F - 1) := by
    simp_rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
      smul_eq_mul, hcard, mul_comm]
  omega

private noncomputable def reducePowCard {A : Type*} [CommRing A] (q : ℕ) (hq : 2 ≤ q)
    (g : Polynomial A) : Polynomial A :=
  if h : q ≤ g.natDegree then
    reducePowCard q hq
      (g.eraseLead + Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - q + 1))
  else g
termination_by g.natDegree
decreasing_by
  have h1 : 1 ≤ g.natDegree := by omega
  have h_erase : g.eraseLead.natDegree ≤ g.natDegree - 1 := Polynomial.eraseLead_natDegree_le g
  have h_term : (Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - q + 1)).natDegree ≤
      g.natDegree - q + 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
  have h_sum := Polynomial.natDegree_add_le g.eraseLead
    (Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - q + 1))
  omega

private lemma natDegree_reducePowCard_lt {A : Type*} [CommRing A] {q : ℕ} (hq : 2 ≤ q)
    (g : Polynomial A) : (reducePowCard q hq g).natDegree < q := by
  fun_induction reducePowCard q hq g with
  | case1 g h ih => exact ih
  | case2 g h => omega

private lemma eval_C_reducePowCard {m : ℕ} {F : Type*} [Field F] [Finite F]
    (hq : 2 ≤ Nat.card F) (g : Polynomial (MvPolynomial (Fin m) F)) (c : F) :
    (reducePowCard (Nat.card F) hq g).eval (C c) = g.eval (C c) := by
  let _ : Fintype F := Fintype.ofFinite F
  fun_induction reducePowCard (Nat.card F) hq g with
  | case1 g h ih =>
    rw [ih, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← Polynomial.eraseLead_add_C_mul_X_pow g]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hcard : (C c : MvPolynomial (Fin m) F) ^ Nat.card F = C c := by
      rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    have hpow : (C c : MvPolynomial (Fin m) F) ^ (g.natDegree - Nat.card F + 1) =
        (C c : MvPolynomial (Fin m) F) ^ g.natDegree := by
      rw [pow_add, pow_one]
      conv_lhs => rhs; rw [← hcard]
      rw [← pow_add, Nat.sub_add_cancel h]
    rw [hpow]
  | case2 g h => rfl

private lemma totalDegree_symm_reducePowCard_le {m : ℕ} {F : Type*} [Field F]
    {q : ℕ} (hq : 2 ≤ q) (g : Polynomial (MvPolynomial (Fin m) F)) :
    ((finSuccEquiv F m).symm (reducePowCard q hq g)).totalDegree ≤
      ((finSuccEquiv F m).symm g).totalDegree := by
  fun_induction reducePowCard q hq g with
  | case1 g h ih =>
    refine ih.trans ?_
    have hg_ne : g ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at h; omega
    have herase_supp : ((finSuccEquiv F m).symm g.eraseLead).support ⊆
        ((finSuccEquiv F m).symm g).support := by
      intro α hα
      rw [mem_support_iff] at hα ⊢
      have hcons : α = α.tail.cons (α 0) := (Finsupp.cons_tail α).symm
      rw [hcons, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply,
        Polynomial.eraseLead_coeff] at hα
      rw [hcons, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply]
      split_ifs at hα with hdeg
      · simp at hα
      · exact hα
    have h1 : ((finSuccEquiv F m).symm g.eraseLead).totalDegree ≤
        ((finSuccEquiv F m).symm g).totalDegree := totalDegree_le_of_support_subset herase_supp
    have hcoeff_bound : ((finSuccEquiv F m).symm
        (Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - q + 1))).totalDegree ≤
        g.leadingCoeff.totalDegree + (g.natDegree - q + 1) := by
      rw [totalDegree, Finset.sup_le_iff]
      intro β hβ
      rw [mem_support_iff] at hβ
      have hcons : β = β.tail.cons (β 0) := (Finsupp.cons_tail β).symm
      rw [hcons, ← finSuccEquiv_coeff_coeff, AlgEquiv.apply_symm_apply,
        Polynomial.coeff_C_mul_X_pow] at hβ
      split_ifs at hβ with hβ0
      · have hsum_cons : β.sum (fun _ e ↦ e) = β 0 + β.tail.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
            Fin.sum_univ_succ]; congr 1
        have hle_lc := le_totalDegree (mem_support_iff.mpr hβ)
        rw [hsum_cons, hβ0]; omega
      · simp at hβ
    have hle_full : g.leadingCoeff.totalDegree + g.natDegree ≤
        ((finSuccEquiv F m).symm g).totalDegree := by
      have hlc_ne : ((finSuccEquiv F m ((finSuccEquiv F m).symm g)).coeff g.natDegree) ≠ 0 := by
        rw [AlgEquiv.apply_symm_apply, ← Polynomial.leadingCoeff]
        exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne
      have htmp := totalDegree_coeff_finSuccEquiv_add_le ((finSuccEquiv F m).symm g)
        g.natDegree hlc_ne
      rw [AlgEquiv.apply_symm_apply, ← Polynomial.leadingCoeff] at htmp; exact htmp
    have h2 : ((finSuccEquiv F m).symm
        (Polynomial.C g.leadingCoeff * Polynomial.X ^ (g.natDegree - q + 1))).totalDegree ≤
        ((finSuccEquiv F m).symm g).totalDegree := by omega
    rw [map_add]; exact (totalDegree_add _ _).trans (max_le h1 h2)
  | case2 g h => exact le_rfl

private lemma eval_finSuccEquiv_C {m : ℕ} {F : Type*} [CommRing F]
    (f : MvPolynomial (Fin (m + 1)) F) (c : F) :
    (finSuccEquiv F m f).eval (C c) = aeval (Fin.cases (C c) X) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i using Fin.cases with
    | zero => simp [hp, finSuccEquiv_X_zero]
    | succ j => simp [hp, finSuccEquiv_X_succ]

private lemma vanishesWithOrder_eval_finSuccEquiv_C {m : ℕ} {F : Type*} [CommRing F]
    {f : MvPolynomial (Fin (m + 1)) F} {c : F} {v : Fin m → F} {t : ℕ}
    (hf : vanishesWithOrder f (Fin.cons c v : Fin (m + 1) → F) t) :
    vanishesWithOrder ((finSuccEquiv F m f).eval (C c)) v t := by
  rw [vanishesWithOrder_iff_le_orderAt] at hf ⊢
  rw [eval_finSuccEquiv_C]; refine hf.trans ?_
  convert orderAt_le_orderAt_aeval (Fin.cases (C c) X) v f using 2
  ext i; cases i using Fin.cases <;> simp

private lemma eval_map_eval_C {m : ℕ} {F : Type*} [CommRing F]
    (R : Polynomial (MvPolynomial (Fin m) F)) (c : F) :
    (R.map (eval 0)).eval c = eval 0 (R.eval (C c)) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial, map_mul,
      map_pow, eval_C]

private lemma eval_map_C_eval {m : ℕ} {F : Type*} [CommRing F] (L : Polynomial F) (d : F) :
    (L.map (C : F →+* MvPolynomial (Fin m) F)).eval (C d) = C (L.eval d) := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, Polynomial.eval_add, hp, hq, Polynomial.eval_add, map_add]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial, map_mul,
      map_pow]

private lemma lagrange_interp_of_natDegree_lt {m : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (R p : Polynomial (MvPolynomial (Fin m) F))
    (hR_natDeg : R.natDegree < Fintype.card F)
    (hR_eval : ∀ c : F, R.eval (C c) = p.eval (C c)) :
    R = ∑ c : F, Polynomial.C (p.eval (C c)) *
      Polynomial.map (C : F →+* MvPolynomial (Fin m) F) (Lagrange.basis Finset.univ id c) := by
  let R_interp : Polynomial (MvPolynomial (Fin m) F) :=
    ∑ c : F, Polynomial.C (p.eval (C c)) *
      Polynomial.map (C : F →+* MvPolynomial (Fin m) F) (Lagrange.basis Finset.univ id c)
  have hR_deg : R.degree < ((Finset.univ : Finset F).card : WithBot ℕ) := by
    rw [Finset.card_univ]; by_cases hR0 : R = 0
    · simp [hR0]
    · rw [Polynomial.degree_eq_natDegree hR0]; exact WithBot.coe_lt_coe.mpr hR_natDeg
  have hInterp_deg : R_interp.degree < ((Finset.univ : Finset F).card : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun c hc ↦ ?_)
    have hL :
        (Lagrange.basis Finset.univ id c).degree < ((Finset.univ : Finset F).card : WithBot ℕ) := by
      rw [Lagrange.degree_basis (Set.injOn_id _) hc, Finset.card_univ]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt Fintype.card_pos one_pos)
    have hL_map : (Polynomial.map (C : F →+* MvPolynomial (Fin m) F)
        (Lagrange.basis Finset.univ id c)).degree < ((Finset.univ : Finset F).card : WithBot ℕ) :=
      (Polynomial.degree_map_le).trans_lt hL
    have hsum : (Polynomial.C (p.eval (C c))).degree + (Polynomial.map (C : F →+*
        MvPolynomial (Fin m) F) (Lagrange.basis Finset.univ id c)).degree ≤
        0 + (Polynomial.map (C : F →+* MvPolynomial (Fin m) F)
          (Lagrange.basis Finset.univ id c)).degree := add_le_add Polynomial.degree_C_le le_rfl
    rw [zero_add] at hsum; exact (Polynomial.degree_mul_le _ _).trans_lt (hsum.trans_lt hL_map)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset F)
    ((MvPolynomial.C_injective (R := F) (σ := Fin m)).injOn) hR_deg hInterp_deg fun d _ ↦ ?_
  rw [hR_eval d]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_map_C_eval]
  rw [Finset.sum_eq_single d]
  · rw [show (Lagrange.basis Finset.univ id d).eval d = 1 from
      Lagrange.eval_basis_self (Set.injOn_id _) (Finset.mem_univ d), map_one, mul_one]
  · intro c _ hcd
    rw [show (Lagrange.basis Finset.univ id c).eval d = 0 from
      Lagrange.eval_basis_of_ne (v := id) hcd (Finset.mem_univ d), map_zero, mul_zero]
  · intro hd; exact absurd (Finset.mem_univ d) hd

private lemma eval_zero_coeff_reducePowCard {m : ℕ} {F : Type*} [Field F] [Fintype F]
    {t : ℕ} (ht : 1 ≤ t) (f : MvPolynomial (Fin (m + 1)) F) (hf0 : eval 0 f ≠ 0)
    (hvan : ∀ v : Fin (m + 1) → F, v ≠ 0 → vanishesWithOrder f v t)
    (R : Polynomial (MvPolynomial (Fin m) F)) (hR_natDeg : R.natDegree < Fintype.card F)
    (hR_eval : ∀ c : F, R.eval (C c) = (finSuccEquiv F m f).eval (C c)) :
    eval 0 (R.coeff (Fintype.card F - 1)) ≠ 0 := by
  classical
  let q := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  let R0 : Polynomial F := R.map (eval 0)
  have hR0_natDeg : R0.natDegree < q := (Polynomial.natDegree_map_le).trans_lt hR_natDeg
  have hR0_eval_eq :
      ∀ c : F, R0.eval c = eval (Fin.cons c (0 : Fin m → F) : Fin (m + 1) → F) f := fun c ↦ by
    rw [eval_map_eval_C, hR_eval c, ← eval_map_eval_C, ← eval_eq_eval_mv_eval']
  have hR0_eval0 : R0.eval 0 ≠ 0 := by
    rw [hR0_eval_eq 0, show (Fin.cons (0 : F) (0 : Fin m → F) : Fin (m + 1) → F) = 0 from
      funext fun i ↦ by cases i using Fin.cases <;> rfl]; exact hf0
  have hR0_ne0 : R0 ≠ 0 := fun h ↦ hR0_eval0 (by simp [h])
  have hR0_roots : ∀ c ∈ (Finset.univ : Finset F).erase 0, R0.eval c = 0 := by
    intro c hc
    have hcons_ne : (Fin.cons c (0 : Fin m → F) : Fin (m + 1) → F) ≠ 0 := fun h0 ↦
      (Finset.mem_erase.mp hc).1 (by simpa using congrFun h0 0)
    rw [hR0_eval_eq c, ← vanishesWithOrder_one_iff]
    exact vanishesWithOrder_mono ht (hvan (Fin.cons c 0) hcons_ne)
  have hprod_eq : (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)) =
      Polynomial.X ^ (q - 1) - 1 := by
    have hmon1 : (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C c
    have hmon2 : (Polynomial.X ^ (q - 1) - Polynomial.C (1 : F)).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hdvd_prod : (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)) ∣
        (Polynomial.X ^ (q - 1) - Polynomial.C (1 : F)) :=
      Finset.prod_dvd_of_coprime
        (fun _ _ _ _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
        fun c hc ↦ by
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
            FiniteField.pow_card_sub_one_eq_one c (Finset.mem_erase.mp hc).1, sub_self]
    have hdeg_le : (Polynomial.X ^ (q - 1) - Polynomial.C (1 : F)).natDegree ≤
        (∏ c ∈ (Finset.univ : Finset F).erase 0, (Polynomial.X - Polynomial.C c)).natDegree := by
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_prod_of_monic _ _
        (fun c _ ↦ Polynomial.monic_X_sub_C c)]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    simpa using (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon1 hmon2 hdvd_prod hdeg_le).symm
  obtain ⟨Q, hQ⟩ : (Polynomial.X ^ (q - 1) - 1) ∣ R0 := by
    rw [← hprod_eq]
    exact Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
      fun c hc ↦ Polynomial.dvd_iff_isRoot.mpr (hR0_roots c hc)
  have hQ_ne0 : Q ≠ 0 := fun h ↦ hR0_ne0 (by simp [hQ, h])
  have hQ_deg : Q.natDegree = 0 := by
    have hmul_deg : R0.natDegree = (q - 1) + Q.natDegree := by
      rw [hQ, ← Polynomial.C_1,
        Polynomial.natDegree_mul (Polynomial.monic_X_pow_sub_C (1 : F) (by omega)).ne_zero hQ_ne0,
        Polynomial.natDegree_X_pow_sub_C]
    have hle : R0.natDegree ≤ Fintype.card F - 1 := Nat.le_pred_of_lt hR0_natDeg
    dsimp [q] at hmul_deg; omega
  obtain ⟨α, hα⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
  have h_eval : eval 0 f = -α := by
    have h0 := hR0_eval_eq 0
    rw [show (Fin.cons (0 : F) (0 : Fin m → F) : Fin (m + 1) → F) = 0 from
      funext fun i ↦ by cases i using Fin.cases <;> rfl, hQ, ← hα, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_C, zero_pow (by omega), zero_sub, neg_one_mul] at h0
    exact h0.symm
  have hR0_form : R0 = Polynomial.C (eval 0 f) * (1 - Polynomial.X ^ (q - 1)) := by
    rw [hQ, ← hα, show α = -eval 0 f by rw [h_eval, neg_neg], map_neg, mul_neg, sub_mul,
      one_mul, neg_sub, mul_sub, mul_one,
      mul_comm (Polynomial.C (eval 0 f)) (Polynomial.X ^ (q - 1))]
  have hcoeff_R0 : R0.coeff (q - 1) = -eval 0 f := by
    rw [hR0_form, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]; simp [show q - 1 ≠ 0 by omega]
  rw [← Polynomial.coeff_map (eval 0) (q - 1)]; change R0.coeff (q - 1) ≠ 0
  rw [hcoeff_R0]; exact neg_ne_zero.mpr hf0

/-- **Multivariate polynomial vanishing-order degree bound**: over a finite field `F` of order `q`,
if `1 ≤ m`, `1 ≤ t`, and `f : MvPolynomial (Fin m) F` satisfies `eval 0 f ≠ 0` and vanishes with
order at least `t` at every nonzero point `v : Fin m → F`, then
`(m + t - 1) * (q - 1) ≤ f.totalDegree`. -/
theorem le_totalDegree_of_vanishesWithOrder {F : Type*} [Field F] [Finite F]
    {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) (f : MvPolynomial (Fin m) F)
    (hf0 : eval 0 f ≠ 0) (hvan : ∀ v : Fin m → F, v ≠ 0 → vanishesWithOrder f v t) :
    (m + t - 1) * (Nat.card F - 1) ≤ f.totalDegree := by
  classical
  revert hm f hf0 hvan; intro hm f hf0 hvan
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simpa using le_totalDegree_of_vanishesWithOrder_one f hf0 hvan
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    let _ : Fintype F := Fintype.ofFinite F
    set q : ℕ := Nat.card F; have hq2 : 2 ≤ q := Finite.one_lt_card
    set p : Polynomial (MvPolynomial (Fin m) F) := finSuccEquiv F m f
    set R : Polynomial (MvPolynomial (Fin m) F) := reducePowCard q hq2 p
    have hR_natDeg : R.natDegree < q := natDegree_reducePowCard_lt hq2 p
    have hR_eval : ∀ c : F, R.eval (C c) = p.eval (C c) := eval_C_reducePowCard hq2 p
    have hR_interp := lagrange_interp_of_natDegree_lt R p
      (by simpa [q, Nat.card_eq_fintype_card] using hR_natDeg) hR_eval
    have hcoeff_van : ∀ v : Fin m → F, v ≠ 0 → vanishesWithOrder (R.coeff (q - 1)) v t := by
      intro v hv
      have hcoeff_eq : R.coeff (q - 1) = ∑ c : F,
          ((Lagrange.basis Finset.univ id c).coeff (q - 1)) • p.eval (C c) := by
        conv_lhs => rw [hR_interp, ← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Algebra.smul_def, algebraMap_eq, mul_comm]
      rw [hcoeff_eq]
      refine vanishesWithOrder_finset_sum Finset.univ _ fun c _ ↦ vanishesWithOrder_smul _ ?_
      have hcons_ne : (Fin.cons c v : Fin (m + 1) → F) ≠ 0 := fun h0 ↦ by
        apply hv; ext j; simpa using congrFun h0 j.succ
      exact vanishesWithOrder_eval_finSuccEquiv_C (hvan (Fin.cons c v) hcons_ne)
    have hcoeff_eval0 : eval 0 (R.coeff (q - 1)) ≠ 0 := by
      simpa [q, Nat.card_eq_fintype_card] using eval_zero_coeff_reducePowCard ht f hf0 hvan R
        (by simpa [q, Nat.card_eq_fintype_card] using hR_natDeg) hR_eval
    have hIH := ih hm1 (R.coeff (q - 1)) hcoeff_eval0 hcoeff_van
    have hR_coeff_ne : R.coeff (q - 1) ≠ 0 := fun h ↦ hcoeff_eval0 (by simp [h])
    have h_step_deg : (R.coeff (q - 1)).totalDegree + (q - 1) ≤
        ((finSuccEquiv F m).symm R).totalDegree := by
      have htmp := totalDegree_coeff_finSuccEquiv_add_le ((finSuccEquiv F m).symm R) (q - 1)
        (by simpa [AlgEquiv.apply_symm_apply] using hR_coeff_ne)
      simpa [AlgEquiv.apply_symm_apply] using htmp
    have h_red_deg : ((finSuccEquiv F m).symm R).totalDegree ≤ f.totalDegree := by
      simpa [p] using totalDegree_symm_reducePowCard_le hq2 p
    have h_arith : (m + 1 + t - 1) * (q - 1) = (m + t - 1) * (q - 1) + (q - 1) := by
      rw [show m + 1 + t - 1 = (m + t - 1) + 1 by omega, add_mul, one_mul]
    omega

end DegreeBound

end MvPolynomial

/-! ### 3. Bruen's and Jamison's affine hyperplane covering theorems and witnesses -/

namespace AffineSubspace

open PaperLib.AffineSubspace (IsHyperplane)

section CoveringTheorems

private lemma card_filter_cons_multiset {α : Type*} (a : α) (s : Multiset α) (p : α → Prop)
    [Decidable (p a)] :
    (@Multiset.filter _ p (Classical.decPred _) (a ::ₘ s)).card =
      (if p a then 1 else 0) + (@Multiset.filter _ p (Classical.decPred _) s).card := by
  classical
  by_cases hpa : p a
  · rw [Multiset.filter_cons_of_pos _ hpa, Multiset.card_cons]; simp [hpa, add_comm]
  · rw [Multiset.filter_cons_of_neg _ hpa]; simp [hpa]

private lemma card_filter_coe_list {α : Type*} (l : List α) (p : α → Prop) :
    (@Multiset.filter _ p (Classical.decPred _) (l : Multiset α)).card =
      (@Finset.filter _ (fun i : Fin l.length ↦ p l[i])
        (Classical.decPred _) Finset.univ).card := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have h_rhs : (@Finset.filter _ (fun i : Fin (a :: l).length ↦ p (a :: l)[i])
        (Classical.decPred _) Finset.univ).card =
        (if p a then 1 else 0) + (@Finset.filter _ (fun i : Fin l.length ↦ p l[i])
          (Classical.decPred _) Finset.univ).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      by_cases hpa : p a <;> simp [hpa, Finset.filter_map, add_comm]
    rw [h_rhs, ← ih]
    exact card_filter_cons_multiset a (l : Multiset α) p

private lemma bruen_fin_fun {F : Type*} [Field F] [Finite F] {m t : ℕ}
    (hm : 1 ≤ m) (ht : 1 ≤ t) (ℋ : Multiset (AffineSubspace F (Fin m → F)))
    (hℋ : ∀ H ∈ ℋ, IsHyperplane H ∧ (0 : Fin m → F) ∉ H)
    (hcov : ∀ v : Fin m → F, v ≠ 0 →
      t ≤ (@Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _) ℋ).card) :
    (m + t - 1) * (Nat.card F - 1) ≤ ℋ.card := by
  classical
  induction ℋ using Quotient.inductionOn with | _ l =>
  change (m + t - 1) * (Nat.card F - 1) ≤ (l : Multiset (AffineSubspace F (Fin m → F))).card
  have hcov' : ∀ v : Fin m → F, v ≠ 0 →
      t ≤ (@Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _)
        (l : Multiset (AffineSubspace F (Fin m → F)))).card := hcov
  have hl : ∀ i : Fin l.length, ∃ φ : Module.Dual F (Fin m → F), φ ≠ 0 ∧ l[i] = ofDualEq φ 1 := by
    intro i
    exact (isHyperplane_and_zero_notMem_iff_exists_ofDualEq_one l[i]).mp (hℋ l[i] (by simp))
  choose φ hφ_ne hφ_eq using hl
  let L : Fin l.length → MvPolynomial (Fin m) F :=
    fun i ↦ (∑ j : Fin m, MvPolynomial.C ((φ i) (Pi.single j 1)) * MvPolynomial.X j) - 1
  have hL_eval : ∀ (i : Fin l.length) (v : Fin m → F), MvPolynomial.eval v (L i) = (φ i) v - 1 := by
    intro i v
    have hlin : (φ i) v = ∑ j : Fin m, v j * (φ i) (Pi.single j 1) := by
      have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : F) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    simp only [L, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_one]
    rw [hlin]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hL_eval0 : ∀ i : Fin l.length, MvPolynomial.eval 0 (L i) = -1 := fun i ↦ by
    rw [hL_eval i 0, map_zero, zero_sub]
  have hL_deg : ∀ i : Fin l.length, (L i).totalDegree ≤ 1 := by
    intro i; dsimp [L]; rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le
      (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X _).le))
      (by rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_one]; exact zero_le_one))
  let f : MvPolynomial (Fin m) F := ∏ i : Fin l.length, L i
  have hf0 : MvPolynomial.eval 0 f ≠ 0 := by
    simp only [f, map_prod, hL_eval0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hf_van : ∀ v : Fin m → F, v ≠ 0 → MvPolynomial.vanishesWithOrder f v t := by
    intro v hv; refine MvPolynomial.vanishesWithOrder_finset_prod Finset.univ L v ?_
    have hcard_cov := hcov' v hv; rw [card_filter_coe_list] at hcard_cov
    have hfilter_eq : Finset.univ.filter (fun i : Fin l.length ↦ MvPolynomial.eval v (L i) = 0) =
        @Finset.filter _ (fun i : Fin l.length ↦ v ∈ l[i]) (Classical.decPred _) Finset.univ :=
      Finset.filter_congr fun i _ ↦ by simp [hL_eval i v, sub_eq_zero, hφ_eq i]
    exact hcard_cov.trans_eq (congrArg Finset.card hfilter_eq.symm)
  have hf_deg : f.totalDegree ≤ l.length :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hL_deg i).trans (by simp))
  exact (MvPolynomial.le_totalDegree_of_vanishesWithOrder hm ht f hf0 hf_van).trans
    (by simpa using hf_deg)

/-- **Bruen's hyperplane covering theorem**: in a finite-dimensional vector space `V` of dimension
at least `1` over a finite field `F` of order `q`, if a multiset `ℋ` of affine hyperplanes
avoiding `0` covers every nonzero vector at least `t ≥ 1` times, then
`(Module.finrank F V + t - 1) * (q - 1) ≤ ℋ.card`. -/
theorem bruen_multiset_hyperplane_cover {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {t : ℕ}
    (hm : 1 ≤ Module.finrank F V) (ht : 1 ≤ t) (ℋ : Multiset (AffineSubspace F V))
    (hℋ : ∀ H ∈ ℋ, IsHyperplane H ∧ (0 : V) ∉ H)
    (hcov : ∀ v : V, v ≠ 0 →
      t ≤ (@Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _) ℋ).card) :
    (Module.finrank F V + t - 1) * (Nat.card F - 1) ≤ ℋ.card := by
  classical
  set m := Module.finrank F V
  let e : (Fin m → F) ≃ₗ[F] V :=
    LinearEquiv.ofFinrankEq (Fin m → F) V (Module.finrank_fin_fun F)
  let eAff : (Fin m → F) ≃ᵃ[F] V := e.toAffineEquiv
  let ℋ' : Multiset (AffineSubspace F (Fin m → F)) := ℋ.map (AffineSubspace.comap eAff.toAffineMap)
  have hℋ' : ∀ H' ∈ ℋ', IsHyperplane H' ∧ (0 : Fin m → F) ∉ H' := by
    intro H' hH'
    obtain ⟨H, hH_mem, rfl⟩ := Multiset.mem_map.mp hH'
    obtain ⟨hHyp, h0⟩ := hℋ H hH_mem
    obtain ⟨φ, b, hφ, rfl⟩ := (isHyperplane_iff_exists_ofDualEq H).mp hHyp
    rw [show AffineSubspace.comap eAff.toAffineMap (ofDualEq φ b) =
        ofDualEq (φ ∘ₗ e.toLinearMap) b from by ext x; simp [eAff]]
    have hφe : φ ∘ₗ e.toLinearMap ≠ 0 := fun h0_lin ↦ hφ <| LinearMap.ext fun v ↦ by
      simpa using LinearMap.congr_fun h0_lin (e.symm v)
    refine ⟨(isHyperplane_ofDualEq _ b).mpr hφe, ?_⟩
    rw [zero_notMem_ofDualEq_iff]; exact (zero_notMem_ofDualEq_iff φ b).mp h0
  have hcov' : ∀ x : Fin m → F, x ≠ 0 →
      t ≤ (@Multiset.filter _ (fun H' ↦ x ∈ H') (Classical.decPred _) ℋ').card := by
    intro x hx
    have hex : e x ≠ 0 := fun h0 ↦ hx (e.injective (by simpa using h0))
    have hfilt_eq :
        @Multiset.filter _ ((fun H' ↦ x ∈ H') ∘ AffineSubspace.comap eAff.toAffineMap)
            (Classical.decPred _) ℋ =
          @Multiset.filter _ (fun H ↦ e x ∈ H) (Classical.decPred _) ℋ :=
      Multiset.filter_congr fun H _ ↦ by simp [eAff]
    rw [Multiset.filter_map, Multiset.card_map, congrArg Multiset.card hfilt_eq]
    exact hcov (e x) hex
  exact (bruen_fin_fun hm ht ℋ' hℋ' hcov').trans_eq (Multiset.card_map _ _)

/-- **Jamison's hyperplane covering theorem**: in a finite-dimensional vector space `V` over a
finite field `F` of order `q`, any finite set `ℋ` of affine hyperplanes avoiding `0` whose union
contains `Set.univ \ {0}` satisfies `Module.finrank F V * (q - 1) ≤ ℋ.card`. -/
theorem jamison_finset_hyperplane_cover {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ℋ : Finset (AffineSubspace F V))
    (hℋ : ∀ H ∈ ℋ, IsHyperplane H ∧ (0 : V) ∉ H)
    (hcov : (Set.univ \ {0} : Set V) ⊆ ⋃ H ∈ ℋ, (H : Set V)) :
    Module.finrank F V * (Nat.card F - 1) ≤ ℋ.card := by
  classical
  by_cases hm : Module.finrank F V = 0
  · simp [hm]
  have hm1 : 1 ≤ Module.finrank F V := Nat.one_le_iff_ne_zero.mpr hm
  have hbruen := bruen_multiset_hyperplane_cover hm1 (t := 1) (le_refl 1) ℋ.val hℋ fun v hv ↦ by
    obtain ⟨H, hH, hvH⟩ := Set.mem_iUnion₂.mp (hcov ⟨Set.mem_univ v, hv⟩)
    have hmem_filt : H ∈ @Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _) ℋ.val :=
      Multiset.mem_filter.mpr ⟨hH, hvH⟩
    exact Nat.succ_le_of_lt (Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hmem_filt)
  simpa using hbruen

/-- **Jamison's hyperplane covering theorem (exact union form)**: if `ℋ` is a finite set of affine
hyperplanes in `V` over a finite field `F` whose union equals `Set.univ \ {0}`, then
`Module.finrank F V * (q - 1) ≤ ℋ.card`. -/
theorem jamison_finset_hyperplane_cover_eq {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ℋ : Finset (AffineSubspace F V))
    (hℋ : ∀ H ∈ ℋ, IsHyperplane H)
    (hcov : (⋃ H ∈ ℋ, (H : Set V)) = Set.univ \ {0}) :
    Module.finrank F V * (Nat.card F - 1) ≤ ℋ.card := by
  refine jamison_finset_hyperplane_cover ℋ (fun H hH ↦ ⟨hℋ H hH, fun h0 ↦ ?_⟩) hcov.superset
  have hmem : (0 : V) ∈ ⋃ H' ∈ ℋ, (H' : Set V) := Set.mem_biUnion hH h0
  rw [hcov] at hmem; exact hmem.2 rfl

end CoveringTheorems

section Witnesses

private def dual2 (a b : ZMod 3) : Module.Dual (ZMod 3) (Fin 2 → ZMod 3) where
  toFun v := a * v 0 + b * v 1
  map_add' u v := by simp; ring
  map_smul' c u := by simp; ring

private lemma dual2_ne_zero {a b : ZMod 3} (hab : a ≠ 0 ∨ b ≠ 0) : dual2 a b ≠ 0 := by
  intro h; rcases hab with ha | hb
  · exact ha (by simpa [dual2] using LinearMap.congr_fun h ![1, 0])
  · exact hb (by simpa [dual2] using LinearMap.congr_fun h ![0, 1])

/-- **Tightness witness for Bruen's bound**: in `Fin 2 → ZMod 3`, the `6` affine lines
`y = 1`, `y = 2`, `x + y = 1`, `x + 2y = 1`, `2x + y = 1`, `2x + 2y = 1` are hyperplanes missing
`0` that cover every nonzero vector at least `2` times, achieving `6 = (2 + 2 - 1) * (3 - 1)`. -/
theorem bruen_tight_witness_zmod3 :
    ∃ ℋ : Multiset (AffineSubspace (ZMod 3) (Fin 2 → ZMod 3)),
      (∀ H ∈ ℋ, IsHyperplane H ∧ (0 : Fin 2 → ZMod 3) ∉ H) ∧
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 →
        2 ≤ (@Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _) ℋ).card) ∧
      ℋ.card = (Module.finrank (ZMod 3) (Fin 2 → ZMod 3) + 2 - 1) * (Nat.card (ZMod 3) - 1) := by
  classical
  let H₁ := ofDualEq (dual2 0 1) 1; let H₂ := ofDualEq (dual2 0 2) 1
  let H₃ := ofDualEq (dual2 1 1) 1; let H₄ := ofDualEq (dual2 1 2) 1
  let H₅ := ofDualEq (dual2 2 1) 1; let H₆ := ofDualEq (dual2 2 2) 1
  let ℋ : Multiset (AffineSubspace (ZMod 3) (Fin 2 → ZMod 3)) :=
    H₁ ::ₘ H₂ ::ₘ H₃ ::ₘ H₄ ::ₘ H₅ ::ₘ H₆ ::ₘ 0
  refine ⟨ℋ, ?_, ?_, ?_⟩
  · intro H hH
    simp only [ℋ, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hH
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨(isHyperplane_ofDualEq _ 1).mpr (dual2_ne_zero (by decide)),
      (zero_notMem_ofDualEq_iff _ 1).mpr one_ne_zero⟩
  · intro v hv
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h.1, h.2]
    dsimp [ℋ]
    rw [card_filter_cons_multiset, card_filter_cons_multiset, card_filter_cons_multiset,
      card_filter_cons_multiset, card_filter_cons_multiset,
      show ({H₆} : Multiset (AffineSubspace (ZMod 3) (Fin 2 → ZMod 3))) = H₆ ::ₘ 0 from rfl,
      card_filter_cons_multiset, Multiset.filter_zero, Multiset.card_zero, add_zero]
    simp only [H₁, H₂, H₃, H₄, H₅, H₆, mem_ofDualEq_iff, dual2, LinearMap.coe_mk, AddHom.coe_mk]
    have hz : ∀ x y : ZMod 3, (x ≠ 0 ∨ y ≠ 0) →
        2 ≤ (if 0 * x + 1 * y = 1 then 1 else 0) + ((if 0 * x + 2 * y = 1 then 1 else 0) +
          ((if 1 * x + 1 * y = 1 then 1 else 0) + ((if 1 * x + 2 * y = 1 then 1 else 0) +
            ((if 2 * x + 1 * y = 1 then 1 else 0) + (if 2 * x + 2 * y = 1 then 1 else 0))))) := by
      decide
    exact hz (v 0) (v 1) hv_ne
  · rw [show ℋ.card = 6 from rfl, Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]

/-- **Sharpness counterexample (`m = 0`)**: in the zero-dimensional space `Fin 0 → ZMod 3`, the
empty multiset `ℋ = 0` vacuously covers every nonzero vector `t = 2` times with `ℋ.card = 0`,
showing that the hypothesis `1 ≤ Module.finrank F V` in `bruen_multiset_hyperplane_cover` cannot
be omitted. -/
theorem bruen_sharp_finrank_zero_zmod3 :
    let ℋ : Multiset (AffineSubspace (ZMod 3) (Fin 0 → ZMod 3)) := 0
    (∀ H ∈ ℋ, IsHyperplane H ∧ (0 : Fin 0 → ZMod 3) ∉ H) ∧
      (∀ v : Fin 0 → ZMod 3, v ≠ 0 →
        2 ≤ (@Multiset.filter _ (fun H ↦ v ∈ H) (Classical.decPred _) ℋ).card) ∧
      ℋ.card < (Module.finrank (ZMod 3) (Fin 0 → ZMod 3) + 2 - 1) * (Nat.card (ZMod 3) - 1) :=
  ⟨fun _ h ↦ absurd h (Multiset.notMem_zero _), fun v hv ↦ absurd (Subsingleton.elim v 0) hv,
    by simp [Nat.card_eq_fintype_card, ZMod.card]⟩

/-- **Sharpness counterexample (omitting `(0 : V) ∉ H`)**: in `Fin 2 → ZMod 3`, the three
parallel lines `v 0 = 0`, `v 0 = 1`, `v 0 = 2` are hyperplanes whose union covers `Set.univ \ {0}`,
yet `ℋ.card = 3 < 4 = Module.finrank (ZMod 3) (Fin 2 → ZMod 3) * (Nat.card (ZMod 3) - 1)`. -/
theorem jamison_sharp_zero_mem_zmod3 :
    ∃ ℋ : Finset (AffineSubspace (ZMod 3) (Fin 2 → ZMod 3)),
      (∀ H ∈ ℋ, IsHyperplane H) ∧
      (Set.univ \ {0} : Set (Fin 2 → ZMod 3)) ⊆ (⋃ H ∈ ℋ, (H : Set (Fin 2 → ZMod 3))) ∧
      ℋ.card < Module.finrank (ZMod 3) (Fin 2 → ZMod 3) * (Nat.card (ZMod 3) - 1) := by
  classical
  let H₀ := ofDualEq (dual2 1 0) 0; let H₁ := ofDualEq (dual2 1 0) 1
  let H₂ := ofDualEq (dual2 1 0) 2
  let ℋ : Finset (AffineSubspace (ZMod 3) (Fin 2 → ZMod 3)) := {H₀, H₁, H₂}
  have hne : ∀ {a b : ZMod 3}, a ≠ b → ofDualEq (dual2 1 0) a ≠ ofDualEq (dual2 1 0) b := by
    intro a b hab heq
    have hmem : (![a, 0] : Fin 2 → ZMod 3) ∈ ofDualEq (dual2 1 0) a := by simp [dual2]
    rw [heq] at hmem; simp only [mem_ofDualEq_iff, dual2, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
      one_mul] at hmem
    exact hab hmem
  refine ⟨ℋ, ?_, ?_, ?_⟩
  · intro H hH; simp only [ℋ, Finset.mem_insert, Finset.mem_singleton] at hH
    rcases hH with rfl | rfl | rfl
    all_goals exact (isHyperplane_ofDualEq _ _).mpr (dual2_ne_zero (by decide))
  · intro v _; rw [Set.mem_iUnion₂]
    have hx : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hx (v 0) with h0 | h1 | h2
    · exact ⟨H₀, Finset.mem_insert_self _ _, by simp [H₀, dual2, h0]⟩
    · exact ⟨H₁, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [H₁, dual2, h1]⟩
    · exact ⟨H₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        by simp [H₂, dual2, h2]⟩
  · have hne01 : H₀ ≠ H₁ := hne (by decide); have hne02 : H₀ ≠ H₂ := hne (by decide)
    have hne12 : H₁ ≠ H₂ := hne (by decide)
    have hcard : ℋ.card = 3 := by
      dsimp [ℋ]
      rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]),
        Finset.card_insert_of_notMem (by simp [hne12]), Finset.card_singleton]
    rw [hcard, Module.finrank_fin_fun, Nat.card_eq_fintype_card, ZMod.card]; norm_num

end Witnesses

end AffineSubspace
