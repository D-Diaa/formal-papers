module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Large Fourier Coefficients and Subgroup-Coset Density Increment

This module formalizes the Fourier-analytic subgroup-coset density-increment reduction for subsets
without nontrivial three-term arithmetic progressions on finite abelian groups and on finite grids
`(Fin (n + 1) → ZMod m)` for arbitrary moduli `m ≥ 2` (both prime and composite), proved strictly
under standard Lean axioms.

## Main declarations

* `setDensity`, `fourierInd`, `cosetPullback`, `cosetDensity`
* `sum_norm_sq_fourierInd_eq_setDensity`, `sum_erase_zero_norm_sq_fourierInd`
* `threeAPFree_cosetPullback`, `mean_cosetDensity_eq_setDensity`
* `cosetDensity_fourier_eq_fourierInd`, `exists_cosetDensity_increment`
* `exists_threeAPFree_coset_density_increment`
* `pivotHyperplaneHom`, `exists_linear_kernel_embedding`, `exists_hyperplane_kernel_embedding`
* `exists_hyperplane_coset_density_increment`, `density_add_half_norm_le_roth_density`
* `prime_mod3_density_increment_witness`, `composite_mod9_density_increment_witness`
* `zero_char_no_coset_density_increment`, `zero_char_threeAPFree_sharpness_mod3`

## Source correspondence

Corresponds to the paired textbook exposition.
Classical literature references:
* R. Meshulam (1995), *On subsets of finite abelian groups with no 3-term arithmetic progressions*,
  J. Combin. Theory Ser. A 71, 168–170.
* J. Bourgain (1999), *On triples in arithmetic progression*, Geom. Funct. Anal. 9, 968–984.
* T. Tao and V. H. Vu (2006), *Additive Combinatorics*, Cambridge Univ. Press, Ch. 4 and Ch. 10.
-/

@[expose] public section

namespace MeshulamCapSet.LargeFourierCoset

open scoped BigOperators

/-!
## Section 1. Subset Density and Normalized Indicator Fourier Transform
-/

/-- The uniform density `|A| / |G|` of a finite subset `A : Finset G` inside a finite ambient
type `G`. -/
noncomputable def setDensity {G : Type*} [Fintype G] (A : Finset G) : ℝ :=
  (A.card : ℝ) / (Fintype.card G : ℝ)

/-- Uniform subset density lies in the unit interval `[0, 1]`. -/
theorem setDensity_mem_Icc {G : Type*} [Fintype G] (A : Finset G) :
    0 ≤ setDensity A ∧ setDensity A ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [setDensity]
    positivity
  · rw [setDensity]
    rcases Nat.eq_zero_or_pos (Fintype.card G) with hzero | hpos
    · rw [hzero]
      simp
    · have hcard : (A.card : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast A.card_le_univ
      have hposR : (0 : ℝ) < (Fintype.card G : ℝ) := by
        exact_mod_cast hpos
      exact (div_le_one hposR).mpr hcard

/-- The normalized Fourier transform `|G|⁻¹ * ∑ z ∈ A, conj (ψ z)` of the indicator of a subset
`A : Finset G` on a finite abelian group `G` at an additive character `ψ : AddChar G ℂ`. -/
noncomputable def fourierInd {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ z ∈ A, starRingEnd ℂ (ψ z)

/-- Representation of `fourierInd A ψ` as a full group average weighted by the `{0, 1}`-valued
membership indicator of `A`. -/
theorem fourierInd_eq_sum_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    fourierInd A ψ =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ z : G, (if z ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ z) := by
  rw [fourierInd]
  congr 1
  have hfilter : Finset.univ.filter (fun z : G ↦ z ∈ A) = A := by
    ext z
    simp
  calc
    ∑ z ∈ A, starRingEnd ℂ (ψ z)
        = ∑ z ∈ Finset.univ.filter (fun z : G ↦ z ∈ A), starRingEnd ℂ (ψ z) := by rw [hfilter]
    _ = ∑ z : G, if z ∈ A then starRingEnd ℂ (ψ z) else 0 := by rw [Finset.sum_filter]
    _ = ∑ z : G, (if z ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ z) := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          split_ifs
          · simp
          · simp

/-- At the trivial character `0 : AddChar G ℂ`, `fourierInd A 0` equals `(setDensity A : ℂ)` and has
real norm `setDensity A`. -/
@[scoped simp]
theorem fourierInd_zero_char {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    fourierInd A 0 = (setDensity A : ℂ) := by
  rw [fourierInd, setDensity]
  simp [div_eq_inv_mul, mul_comm]

/-- The norm of `fourierInd A 0` at the trivial character equals `setDensity A`. -/
theorem norm_fourierInd_zero_char {G : Type*} [AddCommGroup G] [Fintype G] (A : Finset G) :
    ‖fourierInd A 0‖ = setDensity A := by
  rw [fourierInd_zero_char, Complex.norm_real]
  exact abs_of_nonneg (setDensity_mem_Icc A).1

/-- The sum of complex conjugates `starRingEnd ℂ (ψ x)` over a finite abelian group vanishes for
every nonzero character `ψ ≠ 0`. -/
theorem sum_conj_addChar_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ∑ x : G, starRingEnd ℂ (ψ x) = 0 := by
  rw [← map_sum (starRingEnd ℂ)]
  have hsum : ∑ x : G, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  rw [hsum]
  exact map_zero (starRingEnd ℂ)

/-- Triangle-inequality bound: `‖fourierInd A ψ‖ ≤ setDensity A` for every subset `A` and every
character `ψ`. -/
theorem norm_fourierInd_le_setDensity {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (ψ : AddChar G ℂ) :
    ‖fourierInd A ψ‖ ≤ setDensity A := by
  rw [fourierInd, setDensity, norm_mul, norm_inv, Complex.norm_natCast]
  have hinv : 0 ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  have hsum : ‖∑ z ∈ A, starRingEnd ℂ (ψ z)‖ ≤ (A.card : ℝ) := by
    calc
      ‖∑ z ∈ A, starRingEnd ℂ (ψ z)‖
          ≤ ∑ z ∈ A, ‖starRingEnd ℂ (ψ z)‖ := norm_sum_le A _
      _ = ∑ _z ∈ A, (1 : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [RCLike.norm_conj, AddChar.norm_apply]
      _ = (A.card : ℝ) := by simp
  calc
    (Fintype.card G : ℝ)⁻¹ * ‖∑ z ∈ A, starRingEnd ℂ (ψ z)‖
        ≤ (Fintype.card G : ℝ)⁻¹ * (A.card : ℝ) := mul_le_mul_of_nonneg_left hsum hinv
    _ = (A.card : ℝ) / (Fintype.card G : ℝ) := by rw [div_eq_inv_mul]

/-- Parseval–Plancherel identity for `fourierInd`: summing `‖fourierInd A ψ‖ ^ 2` over all complex
characters `ψ : AddChar G ℂ` recovers the subset density `setDensity A`. -/
theorem sum_norm_sq_fourierInd_eq_setDensity {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖fourierInd A ψ‖ ^ 2 = setDensity A := by
  classical
  suffices hC : (∑ ψ : AddChar G ℂ, ‖fourierInd A ψ‖ ^ 2 : ℝ) = (setDensity A : ℂ) by
    exact Complex.ofReal_injective hC
  push_cast
  have hterm : ∀ ψ : AddChar G ℂ,
      (‖fourierInd A ψ‖ : ℂ) ^ 2 = fourierInd A ψ * starRingEnd ℂ (fourierInd A ψ) :=
    fun ψ ↦ (Complex.mul_conj' (fourierInd A ψ)).symm
  simp_rw [hterm]
  have hexpand : ∀ ψ : AddChar G ℂ,
      fourierInd A ψ * starRingEnd ℂ (fourierInd A ψ) =
        ((Fintype.card G : ℂ)⁻¹) ^ 2 * ∑ x ∈ A, ∑ y ∈ A, ψ (y - x) := by
    intro ψ
    rw [fourierInd, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    have hconj : ∑ y ∈ A, (starRingEnd ℂ) ((starRingEnd ℂ) (ψ y)) = ∑ y ∈ A, ψ y :=
      Finset.sum_congr rfl (fun y _hy ↦ starRingEnd_self_apply (ψ y))
    rw [hconj]
    have hprod : (∑ x ∈ A, (starRingEnd ℂ) (ψ x)) * (∑ y ∈ A, ψ y) =
        ∑ x ∈ A, ∑ y ∈ A, ψ (y - x) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _hx ↦ ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _hy ↦ ?_)
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm]
    rw [← hprod]
    ring
  simp_rw [hexpand]
  rw [← Finset.mul_sum]
  have hswap : (∑ ψ : AddChar G ℂ, ∑ x ∈ A, ∑ y ∈ A, ψ (y - x)) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ ψ : AddChar G ℂ, ψ (y - x) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _hx ↦ Finset.sum_comm)
  rw [hswap]
  have horth : (∑ x ∈ A, ∑ y ∈ A, ∑ ψ : AddChar G ℂ, ψ (y - x)) =
      (A.card : ℂ) * (Fintype.card G : ℂ) := by
    have hinner : ∀ x ∈ A, (∑ y ∈ A, ∑ ψ : AddChar G ℂ, ψ (y - x)) = (Fintype.card G : ℂ) := by
      intro x hx
      have hrewrite : (∑ y ∈ A, ∑ ψ : AddChar G ℂ, ψ (y - x)) =
          ∑ y ∈ A, if y = x then (Fintype.card G : ℂ) else 0 := by
        refine Finset.sum_congr rfl (fun y _hy ↦ ?_)
        rw [AddChar.sum_apply_eq_ite, sub_eq_zero]
      rw [hrewrite, Finset.sum_ite_eq' A x]
      simp [hx]
    rw [Finset.sum_congr rfl hinner]
    simp
  rw [horth, setDensity]
  have hcardG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  push_cast
  field_simp [hcardG]

/-- Balanced Parseval variance identity: summing `‖fourierInd A ψ‖ ^ 2` over all nonzero complex
characters `ψ ≠ 0` equals `setDensity A * (1 - setDensity A)`. -/
theorem sum_erase_zero_norm_sq_fourierInd {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) :
    ∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, ‖fourierInd A ψ‖ ^ 2 =
      setDensity A * (1 - setDensity A) := by
  have hmem : (0 : AddChar G ℂ) ∈ (Finset.univ : Finset (AddChar G ℂ)) := Finset.mem_univ 0
  have hsplit :
      ‖fourierInd A 0‖ ^ 2 +
          ∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, ‖fourierInd A ψ‖ ^ 2 =
        ∑ ψ : AddChar G ℂ, ‖fourierInd A ψ‖ ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun ψ : AddChar G ℂ ↦ ‖fourierInd A ψ‖ ^ 2) hmem
  rw [sum_norm_sq_fourierInd_eq_setDensity, norm_fourierInd_zero_char] at hsplit
  linarith

/-!
## Section 2. Affine Coset Pullbacks, Density Conservation, and 3-AP-Freeness Inheritance
-/

/-- The pullback `{y : H | x + E y ∈ A}` in `H` of the affine coset slice `(x + E(H)) ∩ A` along an
additive homomorphism `E : H →+ G`. -/
def cosetPullback {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) (x : G) : Finset H :=
  Finset.univ.filter (fun y : H ↦ x + E y ∈ A)

/-- Membership characterization for `cosetPullback`. -/
@[scoped simp]
theorem mem_cosetPullback
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    {A : Finset G} {E : H →+ G} {x : G} {y : H} :
    y ∈ cosetPullback A E x ↔ x + E y ∈ A := by
  rw [cosetPullback]
  simp

/-- Translating the basepoint `x` by an element `E y₀` in the image of `E` preserves the cardinality
of `cosetPullback A E x`. -/
theorem card_cosetPullback_add_apply
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) (x : G) (y₀ : H) :
    (cosetPullback A E (x + E y₀)).card = (cosetPullback A E x).card := by
  have himg :
      cosetPullback A E x =
        (cosetPullback A E (x + E y₀)).map (Equiv.addLeft y₀).toEmbedding := by
    ext y
    simp only [mem_cosetPullback, Finset.mem_map_equiv, Equiv.addLeft_symm]
    change x + E y ∈ A ↔ x + E y₀ + E (-y₀ + y) ∈ A
    rw [map_add, map_neg]
    have hshift : x + E y₀ + (-E y₀ + E y) = x + E y := by abel
    rw [hshift]
  rw [himg, Finset.card_map]

/-- If `A` contains no nontrivial three-term arithmetic progression and `E : H →+ G` is injective,
then every affine coset pullback `cosetPullback A E x` in `H` is also `ThreeAPFree`. -/
theorem threeAPFree_cosetPullback
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    {A : Finset G} (hA : ThreeAPFree (A : Set G))
    {E : H →+ G} (hE : Function.Injective E) (x : G) :
    ThreeAPFree ((cosetPullback A E x : Finset H) : Set H) := by
  intro y₁ hy₁ y₂ hy₂ y₃ hy₃ hy_ap
  have h₁ : x + E y₁ ∈ (A : Set G) :=
    Finset.mem_coe.mpr (mem_cosetPullback.mp (Finset.mem_coe.mp hy₁))
  have h₂ : x + E y₂ ∈ (A : Set G) :=
    Finset.mem_coe.mpr (mem_cosetPullback.mp (Finset.mem_coe.mp hy₂))
  have h₃ : x + E y₃ ∈ (A : Set G) :=
    Finset.mem_coe.mpr (mem_cosetPullback.mp (Finset.mem_coe.mp hy₃))
  have hE_ap : E y₁ + E y₃ = E y₂ + E y₂ := by
    rw [← map_add, ← map_add, hy_ap]
  have hG_ap : (x + E y₁) + (x + E y₃) = (x + E y₂) + (x + E y₂) := by
    calc
      (x + E y₁) + (x + E y₃) = (x + x) + (E y₁ + E y₃) := by abel
      _ = (x + x) + (E y₂ + E y₂) := by rw [hE_ap]
      _ = (x + E y₂) + (x + E y₂) := by abel
  exact hE (add_left_cancel (hA h₁ h₂ h₃ hG_ap))

/-- The relative density `|(cosetPullback A E x)| / |H|` of `A` on the affine coset `x + E(H)`
parameterized by `E : H →+ G`. -/
noncomputable def cosetDensity
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) (x : G) : ℝ :=
  setDensity (cosetPullback A E x)

/-- Every coset density lies in `[0, 1]`. -/
theorem cosetDensity_mem_Icc
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) (x : G) :
    0 ≤ cosetDensity A E x ∧ cosetDensity A E x ≤ 1 :=
  setDensity_mem_Icc (cosetPullback A E x)

/-- Coset density is invariant under shifts of the basepoint `x` by elements of `E(H)`. -/
theorem cosetDensity_add_apply
    {G H : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) (x : G) (y₀ : H) :
    cosetDensity A E (x + E y₀) = cosetDensity A E x := by
  rw [cosetDensity, setDensity, cosetDensity, setDensity, card_cosetPullback_add_apply]

/-- Double-counting identity: summing `(cosetPullback A E x).card` over all `x : G` gives
`Fintype.card H * A.card`. -/
theorem sum_card_cosetPullback
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) :
    ∑ x : G, (cosetPullback A E x).card = Fintype.card H * A.card := by
  have hcard :
      ∀ x : G, (cosetPullback A E x).card = ∑ y : H, if x + E y ∈ A then 1 else 0 := by
    intro x
    rw [cosetPullback, Finset.card_filter]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  have hshift : ∀ y : H, (∑ x : G, if x + E y ∈ A then 1 else 0) = A.card := by
    intro y
    have hbij :
        (∑ x : G, if x + E y ∈ A then 1 else 0) = ∑ z : G, if z ∈ A then 1 else 0 := by
      refine Fintype.sum_equiv (Equiv.addRight (E y)) _ _ ?_
      intro x
      rfl
    rw [hbij, ← Finset.card_filter]
    congr 1
    ext z
    simp
  simp_rw [hshift]
  simp

/-- Global density conservation: averaging `cosetDensity A E x` uniformly over `x : G` recovers the
ambient density `setDensity A`. -/
theorem mean_cosetDensity_eq_setDensity
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) :
    (Fintype.card G : ℝ)⁻¹ * ∑ x : G, cosetDensity A E x = setDensity A := by
  simp_rw [cosetDensity, setDensity]
  rw [← Finset.sum_div]
  have hsum :
      (∑ x : G, ((cosetPullback A E x).card : ℝ)) =
        (Fintype.card H : ℝ) * (A.card : ℝ) := by
    exact_mod_cast sum_card_cosetPullback A E
  rw [hsum]
  have hH : (Fintype.card H : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp [hH]

/-- The balanced coset-density fluctuation `x ↦ cosetDensity A E x - setDensity A` has zero sum
over `G`. -/
theorem sum_cosetDensity_sub_setDensity
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G) :
    ∑ x : G, (cosetDensity A E x - setDensity A) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hmean := mean_cosetDensity_eq_setDensity A E
  have hG : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ x : G, cosetDensity A E x = (Fintype.card G : ℝ) * setDensity A := by
    calc
      ∑ x : G, cosetDensity A E x
          = (Fintype.card G : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x : G, cosetDensity A E x) := by
            field_simp [hG]
      _ = (Fintype.card G : ℝ) * setDensity A := by rw [hmean]
  rw [hsum]
  simp

/-!
## Section 3. Abstract Subgroup-Coset Density Increment from a Nonzero Character
-/

/-- Fundamental coset-correlation identity: if an additive character `ψ : AddChar G ℂ` vanishes
along `E : H →+ G` (`∀ y : H, ψ (E y) = 1`), then the character correlation of `cosetDensity A E`
equals `fourierInd A ψ`, even when `E(H)` is a proper subgroup of `ker ψ`. -/
theorem cosetDensity_fourier_eq_fourierInd
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G)
    {ψ : AddChar G ℂ} (hker : ∀ y : H, ψ (E y) = 1) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, (cosetDensity A E x : ℂ) * starRingEnd ℂ (ψ x) =
      fourierInd A ψ := by
  have hH : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : ∀ x : G, (cosetDensity A E x : ℂ) =
      (Fintype.card H : ℂ)⁻¹ * ∑ y : H, if x + E y ∈ A then (1 : ℂ) else 0 := by
    intro x
    rw [cosetDensity, setDensity, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [Complex.ofReal_natCast, div_eq_inv_mul, cosetPullback, Finset.card_filter]
    push_cast
    rfl
  simp_rw [hcard]
  have hpull :
      (∑ x : G, ((Fintype.card H : ℂ)⁻¹ * ∑ y : H, if x + E y ∈ A then (1 : ℂ) else 0) *
          starRingEnd ℂ (ψ x)) =
        (Fintype.card H : ℂ)⁻¹ *
          ∑ y : H, ∑ x : G, (if x + E y ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ x) := by
    have hmul : ∀ x ∈ (Finset.univ : Finset G),
        ((Fintype.card H : ℂ)⁻¹ * ∑ y : H, if x + E y ∈ A then (1 : ℂ) else 0) *
            starRingEnd ℂ (ψ x) =
          (Fintype.card H : ℂ)⁻¹ *
            ∑ y : H, (if x + E y ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ x) := by
      intro x _hx
      rw [mul_assoc, Finset.sum_mul]
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum, Finset.sum_comm]
  rw [hpull]
  have hinner : ∀ y : H,
      (∑ x : G, (if x + E y ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ x)) =
        ∑ z : G, (if z ∈ A then (1 : ℂ) else 0) * starRingEnd ℂ (ψ z) := by
    intro y
    refine Fintype.sum_equiv (Equiv.addRight (E y)) _ _ (fun x ↦ ?_)
    change (if x + E y ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ x) =
      (if x + E y ∈ A then (1 : ℂ) else 0) * (starRingEnd ℂ) (ψ (x + E y))
    rw [AddChar.map_add_eq_mul, hker y, mul_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, fourierInd_eq_sum_ite]
  field_simp [hH]

/-- Balanced coset-correlation identity: for a nonzero character `ψ ≠ 0` vanishing along `E`,
correlating the centered fluctuation `cosetDensity A E x - setDensity A` against `conj (ψ x)`
recovers `fourierInd A ψ`. -/
theorem balanced_cosetDensity_fourier_eq_fourierInd
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) (hker : ∀ y : H, ψ (E y) = 1) :
    (Fintype.card G : ℂ)⁻¹ *
        ∑ x : G, ((cosetDensity A E x - setDensity A : ℝ) : ℂ) * starRingEnd ℂ (ψ x) =
      fourierInd A ψ := by
  have hsplit :
      (∑ x : G, ((cosetDensity A E x - setDensity A : ℝ) : ℂ) * starRingEnd ℂ (ψ x)) =
        (∑ x : G, (cosetDensity A E x : ℂ) * starRingEnd ℂ (ψ x)) -
          (setDensity A : ℂ) * ∑ x : G, starRingEnd ℂ (ψ x) := by
    push_cast
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_conj_addChar_eq_zero hψ, mul_zero, sub_zero]
  exact cosetDensity_fourier_eq_fourierInd A E hker

/-- Mean `L¹` fluctuation lower bound: when `ψ ≠ 0` vanishes along `E`, the average absolute
deviation of `cosetDensity A E x` from `setDensity A` is at least `‖fourierInd A ψ‖`. -/
theorem norm_fourierInd_le_mean_abs_cosetDensity_sub
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) (hker : ∀ y : H, ψ (E y) = 1) :
    ‖fourierInd A ψ‖ ≤
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, |cosetDensity A E x - setDensity A| := by
  rw [← balanced_cosetDensity_fourier_eq_fourierInd A E hψ hker]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hinv : 0 ≤ (Fintype.card G : ℝ)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hinv
  calc
    ‖∑ x : G, ((cosetDensity A E x - setDensity A : ℝ) : ℂ) * starRingEnd ℂ (ψ x)‖
        ≤ ∑ x : G, ‖((cosetDensity A E x - setDensity A : ℝ) : ℂ) * starRingEnd ℂ (ψ x)‖ :=
          norm_sum_le Finset.univ _
    _ = ∑ x : G, |cosetDensity A E x - setDensity A| := by
          refine Finset.sum_congr rfl ?_
          intro x _hx
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj, AddChar.norm_apply]
          rw [mul_one]

/-- Pointwise identity `2 * max r 0 = |r| + r` for every real number `r`. -/
private lemma two_mul_max_zero_eq_abs_add (r : ℝ) :
    2 * max r 0 = |r| + r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [max_eq_left hr, abs_of_nonneg hr]
    ring
  · rw [max_eq_right (le_of_lt hr), abs_of_neg hr]
    ring

/-- Zero-mean positive-part `L¹` identity: if `f : ι → ℝ` on a finite type satisfies
`∑ i, f i = 0`, then `∑ i, max (f i) 0 = (∑ i, |f i|) / 2`. -/
theorem sum_max_zero_eq_half_sum_abs_of_sum_eq_zero {ι : Type*} [Fintype ι]
    {f : ι → ℝ} (hsum : ∑ i : ι, f i = 0) :
    ∑ i : ι, max (f i) 0 = (∑ i : ι, |f i|) / 2 := by
  have hpoint : ∀ i : ι, max (f i) 0 = (|f i| + f i) / 2 := by
    intro i
    have h2 := two_mul_max_zero_eq_abs_add (f i)
    linarith
  simp_rw [hpoint, ← Finset.sum_div, Finset.sum_add_distrib, hsum, add_zero]

/-- Zero-mean `L¹`-to-`L∞` pigeonhole lemma: if a zero-sum real function `f` on a nonempty finite
type has mean absolute value at least `η ≥ 0`, then `f` attains at least `η / 2` at some point. -/
theorem exists_half_le_of_sum_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} (hsum : ∑ i : ι, f i = 0)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |f i|) :
    ∃ i₀ : ι, η / 2 ≤ f i₀ := by
  rcases eq_or_lt_of_le hη0 with rfl | hη_pos
  · have h0 : ∑ _i ∈ (Finset.univ : Finset ι), (0 : ℝ) ≤ ∑ i ∈ Finset.univ, f i := by
      simp [hsum]
    obtain ⟨i₀, _hi₀_mem, hi₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h0
    refine ⟨i₀, ?_⟩
    linarith
  · have hpos_card : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hmul : (Fintype.card ι : ℝ) * η ≤ ∑ i : ι, |f i| := by
      have h1 := mul_le_mul_of_nonneg_left hη (le_of_lt hpos_card)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos_card), one_mul] at h1
    have hmax_sum :
        ∑ _i ∈ (Finset.univ : Finset ι), (η / 2) ≤ ∑ i ∈ Finset.univ, max (f i) 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [sum_max_zero_eq_half_sum_abs_of_sum_eq_zero hsum]
      linarith
    obtain ⟨i₀, _hi₀_mem, hi₀⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hmax_sum
    rcases le_or_gt (f i₀) 0 with hfi | hfi
    · rw [max_eq_right hfi] at hi₀
      linarith
    · rw [max_eq_left (le_of_lt hfi)] at hi₀
      exact ⟨i₀, hi₀⟩

/-- Abstract subgroup-coset density-increment theorem: for any finite abelian groups `G` and `H`,
homomorphism `E : H →+ G`, subset `A : Finset G`, and nonzero character `ψ : AddChar G ℂ`
satisfying `∀ y : H, ψ (E y) = 1`, there exists `x₀ : G` such that
`setDensity A + ‖fourierInd A ψ‖ / 2 ≤ cosetDensity A E x₀`. -/
theorem exists_cosetDensity_increment
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (E : H →+ G)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) (hker : ∀ y : H, ψ (E y) = 1) :
    ∃ x₀ : G, setDensity A + ‖fourierInd A ψ‖ / 2 ≤ cosetDensity A E x₀ := by
  have hsum := sum_cosetDensity_sub_setDensity A E
  have hL1 := norm_fourierInd_le_mean_abs_cosetDensity_sub A E hψ hker
  obtain ⟨x₀, hx₀⟩ := exists_half_le_of_sum_eq_zero hsum (norm_nonneg _) hL1
  refine ⟨x₀, ?_⟩
  linarith

/-- Complementary upper bound for nonzero characters: `‖fourierInd A ψ‖ ≤ 2 * (1 - setDensity A)`
whenever `ψ ≠ 0`. -/
theorem norm_fourierInd_le_two_mul_one_sub_setDensity
    {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) :
    ‖fourierInd A ψ‖ ≤ 2 * (1 - setDensity A) := by
  classical
  let E₀ : Unit →+ G := 0
  have hker : ∀ y : Unit, ψ (E₀ y) = 1 := by
    intro y
    change ψ 0 = 1
    exact AddChar.map_zero_eq_one ψ
  obtain ⟨x₀, hx₀⟩ := exists_cosetDensity_increment A E₀ hψ hker
  have hle1 : cosetDensity A E₀ x₀ ≤ 1 := (cosetDensity_mem_Icc A E₀ x₀).2
  linarith

/-- Combined abstract 3-AP-free coset density-increment theorem: if `A : Finset G` is `ThreeAPFree`,
`E : H →+ G` is injective, and a nonzero character `ψ ≠ 0` satisfies `∀ y : H, ψ (E y) = 1`, then
some coset pullback `cosetPullback A E x₀` in `H` is simultaneously `ThreeAPFree` and has density at
least `setDensity A + ‖fourierInd A ψ‖ / 2`. -/
theorem exists_threeAPFree_coset_density_increment
    {G H : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup H] [Fintype H]
    (A : Finset G) (hA : ThreeAPFree (A : Set G))
    (E : H →+ G) (hE : Function.Injective E)
    {ψ : AddChar G ℂ} (hψ : ψ ≠ 0) (hker : ∀ y : H, ψ (E y) = 1) :
    ∃ x₀ : G,
      ThreeAPFree ((cosetPullback A E x₀ : Finset H) : Set H) ∧
        setDensity A + ‖fourierInd A ψ‖ / 2 ≤ cosetDensity A E x₀ := by
  obtain ⟨x₀, hx₀⟩ := exists_cosetDensity_increment A E hψ hker
  exact ⟨x₀, threeAPFree_cosetPullback hA hE x₀, hx₀⟩

/-!
## Section 4. Composite-Modulus Hyperplane Kernel Embeddings on `(ZMod m)^(n + 1)`
-/

/-- Coordinate hyperplane embedding `(Fin n → R) →+ (Fin (n + 1) → R)` over a commutative ring `R`,
inserting `-(q ⬝ᵥ y)` at pivot index `i₀` and keeping `y` on the remaining coordinates
`i₀.succAbove s`. -/
def pivotHyperplaneHom {R : Type*} [CommRing R] {n : ℕ}
    (i₀ : Fin (n + 1)) (q : Fin n → R) :
    (Fin n → R) →+ (Fin (n + 1) → R) where
  toFun y := i₀.insertNth (-(q ⬝ᵥ y)) y
  map_zero' := by
    ext j
    refine i₀.succAboveCases ?_ ?_ j
    · simp
    · intro s
      simp
  map_add' y₁ y₂ := by
    ext j
    refine i₀.succAboveCases ?_ ?_ j
    · simp only [Fin.insertNth_apply_same, Pi.add_apply, dotProduct_add]
      ring
    · intro s
      simp

/-- Evaluation of `pivotHyperplaneHom i₀ q y` at the pivot coordinate `i₀`. -/
@[scoped simp]
theorem pivotHyperplaneHom_apply_same {R : Type*} [CommRing R] {n : ℕ}
    (i₀ : Fin (n + 1)) (q : Fin n → R) (y : Fin n → R) :
    pivotHyperplaneHom i₀ q y i₀ = -(q ⬝ᵥ y) :=
  @Fin.insertNth_apply_same n (fun _ ↦ R) i₀ (-(q ⬝ᵥ y)) y

/-- Evaluation of `pivotHyperplaneHom i₀ q y` at a non-pivot coordinate `i₀.succAbove s`. -/
@[scoped simp]
theorem pivotHyperplaneHom_apply_succAbove {R : Type*} [CommRing R] {n : ℕ}
    (i₀ : Fin (n + 1)) (q : Fin n → R) (y : Fin n → R) (s : Fin n) :
    pivotHyperplaneHom i₀ q y (i₀.succAbove s) = y s :=
  @Fin.insertNth_apply_succAbove n (fun _ ↦ R) i₀ (-(q ⬝ᵥ y)) y s

/-- Deleting coordinate `i₀` via `Fin.removeNth i₀` is a left inverse to
`pivotHyperplaneHom i₀ q`. -/
theorem leftInverse_removeNth_pivotHyperplaneHom {R : Type*} [CommRing R] {n : ℕ}
    (i₀ : Fin (n + 1)) (q : Fin n → R) :
    Function.LeftInverse (@Fin.removeNth n (fun _ ↦ R) i₀) (pivotHyperplaneHom i₀ q) := by
  intro y
  exact @Fin.removeNth_insertNth n (fun _ ↦ R) i₀ (-(q ⬝ᵥ y)) y

/-- Every `pivotHyperplaneHom i₀ q` is injective. -/
theorem pivotHyperplaneHom_injective {R : Type*} [CommRing R] {n : ℕ}
    (i₀ : Fin (n + 1)) (q : Fin n → R) :
    Function.Injective (pivotHyperplaneHom i₀ q) :=
  (leftInverse_removeNth_pivotHyperplaneHom i₀ q).injective

/-- Whenever every non-pivot frequency entry `ξ (i₀.succAbove s)` is a ring multiple `q s * ξ i₀`
of the pivot entry `ξ i₀`, `pivotHyperplaneHom i₀ q` maps `(Fin n → R)` into `ker (ξ ⬝ᵥ ·)`. -/
theorem dotProduct_pivotHyperplaneHom_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {ξ : Fin (n + 1) → R} {i₀ : Fin (n + 1)} {q : Fin n → R}
    (hq : ∀ s : Fin n, ξ (i₀.succAbove s) = q s * ξ i₀) (y : Fin n → R) :
    ξ ⬝ᵥ pivotHyperplaneHom i₀ q y = 0 := by
  change ∑ j : Fin (n + 1), ξ j * pivotHyperplaneHom i₀ q y j = 0
  rw [Fin.sum_univ_succAbove _ i₀, pivotHyperplaneHom_apply_same]
  have hrest :
      (∑ s : Fin n, ξ (i₀.succAbove s) * pivotHyperplaneHom i₀ q y (i₀.succAbove s)) =
        ξ i₀ * (q ⬝ᵥ y) := by
    change _ = ξ i₀ * ∑ s : Fin n, q s * y s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro s _hs
    rw [pivotHyperplaneHom_apply_succAbove, hq s]
    ring
  rw [hrest]
  ring

/-- Prime-power pivot divisibility in `ZMod (p ^ k)`: for any prime `p`, exponent `k`, and vector
`ξ : Fin (n + 1) → ZMod (p ^ k)`, choosing `i₀` to minimize `Nat.gcd (ξ i).val (p ^ k)` yields
multipliers `q : Fin n → ZMod (p ^ k)` with `ξ (i₀.succAbove s) = q s * ξ i₀` for all `s`. -/
theorem exists_pivot_multipliers_prime_pow {p : ℕ} (hp : p.Prime) (k n : ℕ)
    (ξ : Fin (n + 1) → ZMod (p ^ k)) :
    ∃ (i₀ : Fin (n + 1)) (q : Fin n → ZMod (p ^ k)),
      ∀ s : Fin n, ξ (i₀.succAbove s) = q s * ξ i₀ := by
  have hne : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  obtain ⟨i₀, _hi₀_mem, hi₀_min⟩ :=
    Finset.exists_min_image Finset.univ
      (fun i : Fin (n + 1) ↦ Nat.gcd (ξ i).val (p ^ k))
      Finset.univ_nonempty
  have hbez :
      (Nat.gcd (ξ i₀).val (p ^ k) : ZMod (p ^ k)) =
        ξ i₀ * (Nat.gcdA (ξ i₀).val (p ^ k) : ZMod (p ^ k)) := by
    have hbezZ := Nat.gcd_eq_gcd_ab (ξ i₀).val (p ^ k)
    have hcast := congr_arg (Int.cast : ℤ → ZMod (p ^ k)) hbezZ
    push_cast at hcast
    rw [ZMod.natCast_zmod_val, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero] at hcast
    exact hcast
  have hmul : ∀ s : Fin n, ∃ qs : ZMod (p ^ k), ξ (i₀.succAbove s) = qs * ξ i₀ := by
    intro s
    let j : Fin (n + 1) := i₀.succAbove s
    obtain ⟨r₀, _hr₀_le, hr₀⟩ :=
      (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (ξ i₀).val (p ^ k))
    obtain ⟨rj, _hrj_le, hrj⟩ :=
      (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (ξ j).val (p ^ k))
    have hle_gcd : Nat.gcd (ξ i₀).val (p ^ k) ≤ Nat.gcd (ξ j).val (p ^ k) :=
      hi₀_min j (Finset.mem_univ j)
    rw [hr₀, hrj] at hle_gcd
    have hr_le : r₀ ≤ rj := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle_gcd
    have hdvd_gcd : Nat.gcd (ξ i₀).val (p ^ k) ∣ Nat.gcd (ξ j).val (p ^ k) := by
      rw [hr₀, hrj]
      exact Nat.pow_dvd_pow p hr_le
    obtain ⟨t, ht⟩ := dvd_trans hdvd_gcd (Nat.gcd_dvd_left (ξ j).val (p ^ k))
    refine ⟨(t : ZMod (p ^ k)) * (Nat.gcdA (ξ i₀).val (p ^ k) : ZMod (p ^ k)), ?_⟩
    calc
      ξ j = ((ξ j).val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val (ξ j)).symm
      _ = ((Nat.gcd (ξ i₀).val (p ^ k) * t : ℕ) : ZMod (p ^ k)) := by rw [ht]
      _ = (Nat.gcd (ξ i₀).val (p ^ k) : ZMod (p ^ k)) * (t : ZMod (p ^ k)) := by
            push_cast
            rfl
      _ = (ξ i₀ * (Nat.gcdA (ξ i₀).val (p ^ k) : ZMod (p ^ k))) * (t : ZMod (p ^ k)) := by
            rw [hbez]
      _ = ((t : ZMod (p ^ k)) * (Nat.gcdA (ξ i₀).val (p ^ k) : ZMod (p ^ k))) * ξ i₀ := by ring
  exact ⟨i₀, fun s ↦ Classical.choose (hmul s), fun s ↦ Classical.choose_spec (hmul s)⟩

/-- Prime-power linear kernel embedding: for every prime `p`, exponent `k`, and `ξ`, there exists an
injective additive homomorphism `(Fin n → ZMod (p ^ k)) →+ (Fin (n + 1) → ZMod (p ^ k))` annihilated
by `ξ ⬝ᵥ ·`. -/
theorem exists_linear_kernel_embedding_prime_pow {p : ℕ} (hp : p.Prime) (k n : ℕ)
    (ξ : Fin (n + 1) → ZMod (p ^ k)) :
    ∃ E : (Fin n → ZMod (p ^ k)) →+ (Fin (n + 1) → ZMod (p ^ k)),
      Function.Injective E ∧ ∀ y : Fin n → ZMod (p ^ k), ξ ⬝ᵥ E y = 0 := by
  obtain ⟨i₀, q, hq⟩ := exists_pivot_multipliers_prime_pow hp k n ξ
  exact ⟨pivotHyperplaneHom i₀ q, pivotHyperplaneHom_injective i₀ q,
    dotProduct_pivotHyperplaneHom_eq_zero hq⟩

/-- Product ring-isomorphism lifting of linear kernel embeddings: if `e : R ≃+* R₁ × R₂` and both
factors `R₁`, `R₂` admit injective kernel embeddings for the projected frequencies, so does `R`. -/
private lemma exists_linear_kernel_embedding_of_ringEquiv_prod
    {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
    (e : R ≃+* R₁ × R₂) {n : ℕ} (ξ : Fin (n + 1) → R)
    (h₁ : ∃ E₁ : (Fin n → R₁) →+ (Fin (n + 1) → R₁),
      Function.Injective E₁ ∧ ∀ y₁ : Fin n → R₁, (fun j ↦ (e (ξ j)).1) ⬝ᵥ E₁ y₁ = 0)
    (h₂ : ∃ E₂ : (Fin n → R₂) →+ (Fin (n + 1) → R₂),
      Function.Injective E₂ ∧ ∀ y₂ : Fin n → R₂, (fun j ↦ (e (ξ j)).2) ⬝ᵥ E₂ y₂ = 0) :
    ∃ E : (Fin n → R) →+ (Fin (n + 1) → R),
      Function.Injective E ∧ ∀ y : Fin n → R, ξ ⬝ᵥ E y = 0 := by
  obtain ⟨E₁, hE₁_inj, hE₁_ker⟩ := h₁
  obtain ⟨E₂, hE₂_inj, hE₂_ker⟩ := h₂
  let E : (Fin n → R) →+ (Fin (n + 1) → R) :=
    { toFun := fun y j ↦ e.symm (E₁ (fun s ↦ (e (y s)).1) j, E₂ (fun s ↦ (e (y s)).2) j)
      map_zero' := by
        ext j
        have hz1 : (fun s : Fin n ↦ (e ((0 : Fin n → R) s)).1) = 0 := funext (fun _ ↦ by simp)
        have hz2 : (fun s : Fin n ↦ (e ((0 : Fin n → R) s)).2) = 0 := funext (fun _ ↦ by simp)
        rw [hz1, hz2, map_zero, map_zero]
        exact map_zero e.symm
      map_add' := fun y y' ↦ by
        ext j
        have ha1 : (fun s : Fin n ↦ (e ((y + y') s)).1) =
            (fun s ↦ (e (y s)).1) + (fun s ↦ (e (y' s)).1) := funext (fun _ ↦ by simp)
        have ha2 : (fun s : Fin n ↦ (e ((y + y') s)).2) =
            (fun s ↦ (e (y s)).2) + (fun s ↦ (e (y' s)).2) := funext (fun _ ↦ by simp)
        rw [ha1, ha2, map_add, map_add]
        simp only [Pi.add_apply]
        rw [← Prod.mk_add_mk, map_add] }
  refine ⟨E, ?_, ?_⟩
  · intro y y' hy
    have h1_eq : E₁ (fun s ↦ (e (y s)).1) = E₁ (fun s ↦ (e (y' s)).1) := by
      ext j
      exact congr_arg Prod.fst (e.symm.injective (congr_fun hy j))
    have h2_eq : E₂ (fun s ↦ (e (y s)).2) = E₂ (fun s ↦ (e (y' s)).2) := by
      ext j
      exact congr_arg Prod.snd (e.symm.injective (congr_fun hy j))
    ext s
    refine e.injective ?_
    exact Prod.ext (congr_fun (hE₁_inj h1_eq) s) (congr_fun (hE₂_inj h2_eq) s)
  · intro y
    refine e.injective ?_
    rw [map_zero]
    change e (∑ j : Fin (n + 1), ξ j * E y j) = (0, 0)
    rw [map_sum]
    have hfst :
        (∑ j : Fin (n + 1), e (ξ j * E y j)).1 =
          (fun j ↦ (e (ξ j)).1) ⬝ᵥ E₁ (fun s ↦ (e (y s)).1) := by
      rw [Prod.fst_sum]
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [map_mul]
      change (e (ξ j)).1 * (e (e.symm _)).1 = _
      rw [RingEquiv.apply_symm_apply]
    have hsnd :
        (∑ j : Fin (n + 1), e (ξ j * E y j)).2 =
          (fun j ↦ (e (ξ j)).2) ⬝ᵥ E₂ (fun s ↦ (e (y s)).2) := by
      rw [Prod.snd_sum]
      refine Finset.sum_congr rfl ?_
      intro j _hj
      rw [map_mul]
      change (e (ξ j)).2 * (e (e.symm _)).2 = _
      rw [RingEquiv.apply_symm_apply]
    ext
    · rw [hfst]
      exact hE₁_ker _
    · rw [hsnd]
      exact hE₂_ker _

/-- Elementary prime-power peeling: every positive integer `m` factors as `p ^ k * r` with
`p.Coprime r` and `1 ≤ r`. -/
private lemma exists_prime_pow_mul_coprime {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 1 ≤ m → ∃ k r : ℕ, 1 ≤ r ∧ p.Coprime r ∧ m = p ^ k * r := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hpm : p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hp2 : 2 ≤ p := hp.two_le
      have hm'1 : 1 ≤ m' := by
        rcases Nat.eq_zero_or_pos m' with rfl | hpos
        · simp at hm
        · exact hpos
      obtain ⟨k, r, hr1, hcop, hm'_eq⟩ := ih m' (by nlinarith) hm'1
      refine ⟨k + 1, r, hr1, hcop, ?_⟩
      rw [hm'_eq, pow_succ]
      ring
    · refine ⟨0, m, hm, hp.coprime_iff_not_dvd.mpr hpm, ?_⟩
      simp

/-- Strong-induction engine for composite-modulus linear kernel embeddings over `ZMod m`. -/
private lemma exists_linear_kernel_embedding_aux (n : ℕ) :
    ∀ m : ℕ, 1 ≤ m → ∀ ξ : Fin (n + 1) → ZMod m,
      ∃ E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m),
        Function.Injective E ∧ ∀ y : Fin n → ZMod m, ξ ⬝ᵥ E y = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 ξ
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · refine ⟨0, ?_, ?_⟩
      · intro y₁ y₂ _h
        exact Subsingleton.elim y₁ y₂
      · intro y
        exact Subsingleton.elim _ _
    · let p : ℕ := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, r, hr1, hcop, hm_eq⟩ := exists_prime_pow_mul_coprime hp m hm1
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [pow_zero, one_mul] at hm_eq
          rw [hm_eq] at hp_dvd
          exact False.elim ((hp.coprime_iff_not_dvd.mp hcop) hp_dvd)
        · exact hk
      have hp2 : 2 ≤ p ^ k := by
        calc
          2 ≤ p ^ 1 := by simpa using hp.two_le
          _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
      let e : ZMod m ≃+* ZMod (p ^ k) × ZMod r :=
        (ZMod.ringEquivCongr hm_eq).trans (ZMod.chineseRemainder (hcop.pow_left k))
      exact exists_linear_kernel_embedding_of_ringEquiv_prod e ξ
        (exists_linear_kernel_embedding_prime_pow hp k n _)
        (ih r (by nlinarith) hr1 _)

/-- Composite-modulus linear kernel embedding: for EVERY nonzero modulus `m` (prime or composite),
dimension `n : ℕ`, and linear functional `ξ : Fin (n + 1) → ZMod m`, there exists an injective
additive homomorphism `E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m)` satisfying
`∀ y, ξ ⬝ᵥ E y = 0`. -/
theorem exists_linear_kernel_embedding {m : ℕ} [NeZero m] (n : ℕ)
    (ξ : Fin (n + 1) → ZMod m) :
    ∃ E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m),
      Function.Injective E ∧ ∀ y : Fin n → ZMod m, ξ ⬝ᵥ E y = 0 :=
  exists_linear_kernel_embedding_aux n m (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)) ξ

/-- Every cyclic character `AddChar.zmodAddEquiv c` on `ZMod m` acts by multiplication shift
`t ↦ AddChar.zmodAddEquiv 1 (c * t)`. -/
theorem zmodAddEquiv_apply_eq_one_mul {m : ℕ} [NeZero m] (c t : ZMod m) :
    (AddChar.zmodAddEquiv c) t = (AddChar.zmodAddEquiv (1 : ZMod m)) (c * t) := by
  have hc : c = c.val • (1 : ZMod m) := by
    rw [nsmul_one, ZMod.natCast_zmod_val]
  conv_lhs => rw [hc]
  rw [map_nsmul, AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow]
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]

/-- Coordinate inclusion homomorphism `R →+ (Fin d → R)` sending `t` to `Pi.single i t`. -/
def coordInclusionHom {R : Type*} [AddCommMonoid R] {d : ℕ} (i : Fin d) :
    R →+ (Fin d → R) where
  toFun t := Pi.single i t
  map_zero' := @Pi.single_zero (Fin d) (fun _ ↦ R) _ _ i
  map_add' x y := @Pi.single_add (Fin d) (fun _ ↦ R) _ _ i x y

/-- Additive homomorphism `(Fin d → R) →+ R` given by inner product `x ↦ ξ ⬝ᵥ x`. -/
def dotProductHom {R : Type*} [CommRing R] {d : ℕ} (ξ : Fin d → R) :
    (Fin d → R) →+ R where
  toFun x := ξ ⬝ᵥ x
  map_zero' := dotProduct_zero ξ
  map_add' x y := dotProduct_add ξ x y

/-- The complex additive character `x ↦ AddChar.zmodAddEquiv 1 (ξ ⬝ᵥ x)` on `(Fin d → ZMod m)`
associated to a frequency vector `ξ : Fin d → ZMod m`. -/
noncomputable def charOfFreq {m d : ℕ} [NeZero m] (ξ : Fin d → ZMod m) :
    AddChar (Fin d → ZMod m) ℂ :=
  (AddChar.zmodAddEquiv (1 : ZMod m)).compAddMonoidHom (dotProductHom ξ)

/-- Pontryagin frequency coordinates `charFreq ψ : Fin d → ZMod m` of an additive character
`ψ : AddChar (Fin d → ZMod m) ℂ`. -/
noncomputable def charFreq {m d : ℕ} [NeZero m]
    (ψ : AddChar (Fin d → ZMod m) ℂ) : Fin d → ZMod m :=
  fun i ↦ AddChar.zmodAddEquiv.symm (ψ.compAddMonoidHom (coordInclusionHom i))

/-- Finite-sum product formula for additive characters into a commutative monoid. -/
private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- Explicit dot-product representation of every additive character on `(Fin d → ZMod m)`:
`ψ x = AddChar.zmodAddEquiv 1 (charFreq ψ ⬝ᵥ x)`. -/
theorem addChar_apply_eq_zmodAddEquiv_dotProduct {m d : ℕ} [NeZero m]
    (ψ : AddChar (Fin d → ZMod m) ℂ) (x : Fin d → ZMod m) :
    ψ x = (AddChar.zmodAddEquiv (1 : ZMod m)) (charFreq ψ ⬝ᵥ x) := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [addChar_map_sum]
  change _ = (AddChar.zmodAddEquiv (1 : ZMod m)) (∑ i : Fin d, charFreq ψ i * x i)
  rw [addChar_map_sum]
  refine Finset.prod_congr rfl ?_
  intro i _hi
  rw [← zmodAddEquiv_apply_eq_one_mul (charFreq ψ i) (x i)]
  have happ := AddEquiv.apply_symm_apply AddChar.zmodAddEquiv
    (ψ.compAddMonoidHom (coordInclusionHom i))
  change _ = (AddChar.zmodAddEquiv (charFreq ψ i)) (x i)
  rw [charFreq, happ]
  rfl

/-- Recovering the frequency vector of `charOfFreq ξ` yields `ξ`. -/
@[scoped simp]
theorem charFreq_charOfFreq {m d : ℕ} [NeZero m] (ξ : Fin d → ZMod m) :
    charFreq (charOfFreq ξ) = ξ := by
  ext i
  rw [charFreq]
  have hcomp :
      (charOfFreq ξ).compAddMonoidHom (coordInclusionHom i) = AddChar.zmodAddEquiv (ξ i) := by
    ext t
    rw [AddChar.compAddMonoidHom_apply, charOfFreq, AddChar.compAddMonoidHom_apply]
    rw [zmodAddEquiv_apply_eq_one_mul (ξ i) t]
    refine congr_arg (AddChar.zmodAddEquiv (1 : ZMod m)) ?_
    change ∑ j : Fin d, ξ j * coordInclusionHom i t j = ξ i * t
    rw [Finset.sum_eq_single i]
    · change ξ i * Pi.single (M := fun _ : Fin d ↦ ZMod m) i t i = ξ i * t
      rw [Pi.single_eq_same]
    · intro j _hj hji
      change ξ j * Pi.single (M := fun _ : Fin d ↦ ZMod m) i t j = 0
      rw [Pi.single_eq_of_ne hji, mul_zero]
    · intro hi_abs
      exact False.elim (hi_abs (Finset.mem_univ i))
  rw [hcomp]
  exact AddEquiv.symm_apply_apply AddChar.zmodAddEquiv (ξ i)

/-- A character `ψ : AddChar (Fin d → ZMod m) ℂ` is zero if and only if `charFreq ψ = 0`. -/
theorem charFreq_eq_zero_iff {m d : ℕ} [NeZero m] (ψ : AddChar (Fin d → ZMod m) ℂ) :
    charFreq ψ = 0 ↔ ψ = 0 := by
  refine ⟨?_, ?_⟩
  · intro hfreq
    ext x
    rw [addChar_apply_eq_zmodAddEquiv_dotProduct ψ x, hfreq, zero_dotProduct]
    simp
  · rintro rfl
    ext i
    rw [charFreq]
    have hcomp :
        (0 : AddChar (Fin d → ZMod m) ℂ).compAddMonoidHom (coordInclusionHom i) = 0 := by
      ext t
      rfl
    rw [hcomp, map_zero, Pi.zero_apply]

/-- The character `charOfFreq ξ` is zero if and only if `ξ = 0`. -/
@[scoped simp]
theorem charOfFreq_eq_zero_iff {m d : ℕ} [NeZero m] (ξ : Fin d → ZMod m) :
    charOfFreq ξ = 0 ↔ ξ = 0 := by
  rw [← charFreq_eq_zero_iff, charFreq_charOfFreq]

/-- Composite-modulus hyperplane kernel embedding theorem: for EVERY nonzero modulus `m` (both prime
and composite), every `n : ℕ`, and every character `ψ : AddChar (Fin (n + 1) → ZMod m) ℂ`, there
exists an injective additive homomorphism `E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m)` whose
image lies in `ker ψ` (`∀ y, ψ (E y) = 1`). -/
theorem exists_hyperplane_kernel_embedding {m : ℕ} [NeZero m] (n : ℕ)
    (ψ : AddChar (Fin (n + 1) → ZMod m) ℂ) :
    ∃ E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m),
      Function.Injective E ∧ ∀ y : Fin n → ZMod m, ψ (E y) = 1 := by
  obtain ⟨E, hE_inj, hE_dot⟩ := exists_linear_kernel_embedding n (charFreq ψ)
  refine ⟨E, hE_inj, ?_⟩
  intro y
  rw [addChar_apply_eq_zmodAddEquiv_dotProduct ψ (E y), hE_dot y]
  exact AddChar.map_zero_eq_one _

/-- When `ψ ≠ 0`, the embedded rank-`n` hyperplane subgroup `Set.range E` is a proper subset of
`(Fin (n + 1) → ZMod m)`. -/
theorem exists_proper_hyperplane_kernel_embedding {m n : ℕ} [NeZero m]
    {ψ : AddChar (Fin (n + 1) → ZMod m) ℂ} (hψ : ψ ≠ 0) :
    ∃ E : (Fin n → ZMod m) →+ (Fin (n + 1) → ZMod m),
      Function.Injective E ∧
        (∀ y : Fin n → ZMod m, ψ (E y) = 1) ∧
        ∃ z : Fin (n + 1) → ZMod m, z ∉ Set.range E := by
  obtain ⟨E, hE_inj, hE_ker⟩ := exists_hyperplane_kernel_embedding n ψ
  obtain ⟨z, hz⟩ := AddChar.ne_zero_iff.mp hψ
  refine ⟨E, hE_inj, hE_ker, z, ?_⟩
  rintro ⟨y, rfl⟩
  exact hz (hE_ker y)

/-!
## Section 5. Combined One-Step `(ZMod m)^(n + 1) → (ZMod m)^n` Density Increment
-/

/-- Uniform subset density on `(Fin d → ZMod m)` equals `(A.card : ℝ) / (m : ℝ) ^ d`. -/
theorem setDensity_fin_zmod {m d : ℕ} [NeZero m] (A : Finset (Fin d → ZMod m)) :
    setDensity A = (A.card : ℝ) / (m : ℝ) ^ d := by
  rw [setDensity, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

/-- Existence of any nonzero character on `(Fin d → ZMod m)` forces `2 ≤ m`. -/
theorem two_le_of_addChar_ne_zero {m d : ℕ} [NeZero m]
    {ψ : AddChar (Fin d → ZMod m) ℂ} (hψ : ψ ≠ 0) :
    2 ≤ m := by
  by_contra hm
  have hm1 : m = 1 := by
    have hm0 : m ≠ 0 := NeZero.ne m
    omega
  have hsub : Subsingleton (ZMod m) := ZMod.subsingleton_iff.mpr hm1
  refine hψ ?_
  ext x
  have hx : x = 0 := by
    ext i
    exact @Subsingleton.elim (ZMod m) hsub (x i) 0
  rw [hx, AddChar.map_zero_eq_one, AddChar.zero_apply]

/-- Combined one-step hyperplane-coset density-increment theorem on `(Fin (n + 1) → ZMod m)` for all
moduli `m ≥ 2` (both prime and composite): given any `ThreeAPFree` subset `A` and any nonzero
character `ψ ≠ 0`, there exists a `ThreeAPFree` subset `A'` of `(Fin n → ZMod m)` satisfying
`(A.card : ℝ) / (m : ℝ) ^ (n + 1) + ‖fourierInd A ψ‖ / 2 ≤ (A'.card : ℝ) / (m : ℝ) ^ n`. -/
theorem exists_hyperplane_coset_density_increment {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    (A : Finset (Fin (n + 1) → ZMod m))
    (hA : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m)))
    {ψ : AddChar (Fin (n + 1) → ZMod m) ℂ} (hψ : ψ ≠ 0) :
    ∃ A' : Finset (Fin n → ZMod m),
      ThreeAPFree (A' : Set (Fin n → ZMod m)) ∧
        (A.card : ℝ) / (m : ℝ) ^ (n + 1) + ‖fourierInd A ψ‖ / 2 ≤
          (A'.card : ℝ) / (m : ℝ) ^ n := by
  have hm_ne : NeZero m := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hm)⟩
  obtain ⟨E, hE_inj, hE_ker⟩ := @exists_hyperplane_kernel_embedding m hm_ne n ψ
  obtain ⟨x₀, h3ap, hinc⟩ :=
    exists_threeAPFree_coset_density_increment A hA E hE_inj hψ hE_ker
  refine ⟨cosetPullback A E x₀, h3ap, ?_⟩
  rw [setDensity_fin_zmod] at hinc
  rw [cosetDensity, setDensity_fin_zmod] at hinc
  exact hinc

/-- Threshold formulation of the one-step `(ZMod m)^(n + 1) → (ZMod m)^n` density increment from a
nonzero character satisfying `η ≤ ‖fourierInd A ψ‖`. -/
theorem exists_hyperplane_coset_density_increment_of_norm_ge {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    (A : Finset (Fin (n + 1) → ZMod m))
    (hA : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m)))
    {ψ : AddChar (Fin (n + 1) → ZMod m) ℂ} (hψ : ψ ≠ 0)
    {η : ℝ} (hη : η ≤ ‖fourierInd A ψ‖) :
    ∃ A' : Finset (Fin n → ZMod m),
      ThreeAPFree (A' : Set (Fin n → ZMod m)) ∧
        (A.card : ℝ) / (m : ℝ) ^ (n + 1) + η / 2 ≤ (A'.card : ℝ) / (m : ℝ) ^ n := by
  obtain ⟨A', hA'_free, hinc⟩ := exists_hyperplane_coset_density_increment hm A hA hψ
  refine ⟨A', hA'_free, ?_⟩
  linarith

/-- Inductive Roth-number upper bound on `(Fin (n + 1) → ZMod m)`: for any `ThreeAPFree` set `A`
and nonzero character `ψ ≠ 0`, `(A.card : ℝ) / m ^ (n + 1) + ‖fourierInd A ψ‖ / 2` is bounded above
by the maximal 3-AP-free density `addRothNumber univ / m ^ n` in dimension `n`. -/
theorem density_add_half_norm_le_roth_density {m n : ℕ} [NeZero m] (hm : 2 ≤ m)
    (A : Finset (Fin (n + 1) → ZMod m))
    (hA : ThreeAPFree (A : Set (Fin (n + 1) → ZMod m)))
    {ψ : AddChar (Fin (n + 1) → ZMod m) ℂ} (hψ : ψ ≠ 0) :
    (A.card : ℝ) / (m : ℝ) ^ (n + 1) + ‖fourierInd A ψ‖ / 2 ≤
      (addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) : ℝ) / (m : ℝ) ^ n := by
  obtain ⟨A', hA'_free, hinc⟩ := exists_hyperplane_coset_density_increment hm A hA hψ
  have hroth : A'.card ≤ addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) :=
    hA'_free.le_addRothNumber (Finset.subset_univ A')
  have hrothR :
      (A'.card : ℝ) ≤ (addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) : ℝ) := by
    exact_mod_cast hroth
  have hdiv :
      (A'.card : ℝ) / (m : ℝ) ^ n ≤
        (addRothNumber (Finset.univ : Finset (Fin n → ZMod m)) : ℝ) / (m : ℝ) ^ n :=
    div_le_div_of_nonneg_right hrothR (by positivity)
  exact hinc.trans hdiv

/-!
## Section 6. Concrete Witnesses (`m = 3` Prime, `m = 9` Composite) and Sharpness (`ψ ≠ 0`)
-/

/-- The binary cube `{0, 1} ^ d` inside `(Fin d → ZMod m)`. -/
def binaryCubeCap (m d : ℕ) : Finset (Fin d → ZMod m) :=
  Fintype.piFinset (fun _ : Fin d ↦ ({0, 1} : Finset (ZMod m)))

/-- For every `m ≥ 2`, `binaryCubeCap m d` has cardinality `2 ^ d`. -/
theorem card_binaryCubeCap {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    (binaryCubeCap m d).card = 2 ^ d := by
  have hne : NeZero m := ⟨by omega⟩
  rw [binaryCubeCap, Fintype.card_piFinset]
  have h01 : (0 : ZMod m) ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  simp [Finset.card_pair h01]

/-- For every modulus `m ≥ 3`, `{0, 1}` in `ZMod m` is `ThreeAPFree`. -/
private lemma threeAPFree_pair_zero_one {m : ℕ} (hm : 3 ≤ m) :
    ThreeAPFree (({0, 1} : Finset (ZMod m)) : Set (ZMod m)) := by
  have hne : NeZero m := ⟨by omega⟩
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv
    omega
  have h20 : (1 + 1 : ZMod m) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod m) = 1 + 1 := by norm_num
    rw [← h2] at h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  intro a ha b hb c hc habc
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    at ha hb hc
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · rfl
    · rcases hc with rfl | rfl
      · rw [add_zero] at habc
        exact False.elim (h20 habc.symm)
      · exact False.elim (h10 (add_right_cancel habc).symm)
  · rcases hb with rfl | rfl
    · rcases hc with rfl | rfl
      · rw [add_zero, add_zero] at habc
        exact False.elim (h10 habc)
      · rw [add_zero] at habc
        exact False.elim (h20 habc)
    · rfl

/-- For every modulus `m ≥ 3` and dimension `d`, `binaryCubeCap m d` is `ThreeAPFree`. -/
theorem threeAPFree_binaryCubeCap {m : ℕ} (hm : 3 ≤ m) (d : ℕ) :
    ThreeAPFree ((binaryCubeCap m d : Finset (Fin d → ZMod m)) : Set (Fin d → ZMod m)) := by
  have hcoe :
      ((binaryCubeCap m d : Finset (Fin d → ZMod m)) : Set (Fin d → ZMod m)) =
        Set.pi Set.univ (fun _ : Fin d ↦ (({0, 1} : Finset (ZMod m)) : Set (ZMod m))) := by
    ext x
    simp [binaryCubeCap]
  rw [hcoe]
  exact threeAPFree_pi (fun _ ↦ threeAPFree_pair_zero_one hm)

/-- For any odd modulus `m`, no `m`-th root of unity in `ℂ` equals `-1`, so
`1 + conj (AddChar.zmodAddEquiv 1 t) ≠ 0` for every `t : ZMod m`. -/
private lemma one_add_conj_zmodAddEquiv_ne_zero {m : ℕ} [NeZero m] (hodd : Odd m) (t : ZMod m) :
    (1 : ℂ) + starRingEnd ℂ ((AddChar.zmodAddEquiv (1 : ZMod m)) t) ≠ 0 := by
  intro hsum
  set z : ℂ := starRingEnd ℂ ((AddChar.zmodAddEquiv (1 : ZMod m)) t)
  have hz_neg1 : z = -1 := by
    have h1 : 1 + z = 0 := hsum
    linear_combination h1
  have hzm : z ^ m = 1 := by
    dsimp [z]
    rw [← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [AddChar.map_zero_eq_one]
    exact map_one (starRingEnd ℂ)
  rw [hz_neg1, Odd.neg_one_pow hodd] at hzm
  have h2 : (2 : ℂ) = 0 := by linear_combination -hzm
  exact two_ne_zero h2

/-- Exact two-variable product factorization of `fourierInd (binaryCubeCap m 2) (charOfFreq ξ)`
establishing `fourierInd (binaryCubeCap m 2) (charOfFreq ξ) ≠ 0` for every odd `m ≥ 3`. -/
theorem fourierInd_binaryCubeCap_two_ne_zero {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hodd : Odd m)
    (ξ : Fin 2 → ZMod m) :
    fourierInd (binaryCubeCap m 2) (charOfFreq ξ) ≠ 0 := by
  have h01 : (0 : ZMod m) ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at hv
    omega
  rw [fourierInd]
  refine mul_ne_zero (inv_ne_zero ?_) ?_
  · exact_mod_cast Fintype.card_ne_zero
  · let e₁ : AddChar (ZMod m) ℂ := AddChar.zmodAddEquiv (1 : ZMod m)
    have hprod : (∑ z ∈ binaryCubeCap m 2, starRingEnd ℂ (charOfFreq ξ z)) =
        ∏ i : Fin 2, ∑ a ∈ ({0, 1} : Finset (ZMod m)), starRingEnd ℂ (e₁ (ξ i * a)) := by
      rw [binaryCubeCap]
      have hterm : ∀ z : Fin 2 → ZMod m,
          starRingEnd ℂ (charOfFreq ξ z) = ∏ i : Fin 2, starRingEnd ℂ (e₁ (ξ i * z i)) := by
        intro z
        rw [charOfFreq, AddChar.compAddMonoidHom_apply]
        change starRingEnd ℂ (e₁ (∑ i : Fin 2, ξ i * z i)) = _
        rw [addChar_map_sum, map_prod]
      simp_rw [hterm]
      exact (Finset.prod_univ_sum (fun _ : Fin 2 ↦ ({0, 1} : Finset (ZMod m)))
        (fun i a ↦ starRingEnd ℂ (e₁ (ξ i * a)))).symm
    rw [hprod, Fin.prod_univ_two]
    refine mul_ne_zero ?_ ?_
    · rw [Finset.sum_pair h01, mul_zero, mul_one, AddChar.map_zero_eq_one, map_one]
      exact one_add_conj_zmodAddEquiv_ne_zero hodd (ξ 0)
    · rw [Finset.sum_pair h01, mul_zero, mul_one, AddChar.map_zero_eq_one, map_one]
      exact one_add_conj_zmodAddEquiv_ne_zero hodd (ξ 1)

/-- Concrete prime-modulus witness (`m = 3` on `Fin 2 → ZMod 3`): `binaryCubeCap 3 2` is a
4-element `ThreeAPFree` cap set, `charOfFreq (1, 0)` is nonzero with strictly positive Fourier
coefficient norm, and a `ThreeAPFree` hyperplane coset slice in `Fin 1 → ZMod 3` achieves a strict
density increment above `4 / 9`. -/
theorem prime_mod3_density_increment_witness :
    let A := binaryCubeCap 3 2
    let ψ := charOfFreq (Fin.cons (1 : ZMod 3) (fun _ ↦ 0))
    A.card = 4 ∧ ThreeAPFree (A : Set (Fin 2 → ZMod 3)) ∧ ψ ≠ 0 ∧ 0 < ‖fourierInd A ψ‖ ∧
      ∃ A' : Finset (Fin 1 → ZMod 3), ThreeAPFree (A' : Set (Fin 1 → ZMod 3)) ∧
        (4 : ℝ) / 9 + ‖fourierInd A ψ‖ / 2 ≤ (A'.card : ℝ) / 3 := by
  dsimp only
  have hcard : (binaryCubeCap 3 2).card = 4 := card_binaryCubeCap (by omega) 2
  have hfree := threeAPFree_binaryCubeCap (m := 3) (by omega) 2
  let ξ₃ : Fin 2 → ZMod 3 := Fin.cons 1 (fun _ ↦ 0)
  have hξ₃ : ξ₃ ≠ 0 := fun h ↦ by simpa [ξ₃] using congr_fun h 0
  have hψ : charOfFreq ξ₃ ≠ 0 := (charOfFreq_eq_zero_iff ξ₃).not.mpr hξ₃
  have hpos : 0 < ‖fourierInd (binaryCubeCap 3 2) (charOfFreq ξ₃)‖ :=
    norm_pos_iff.mpr (fourierInd_binaryCubeCap_two_ne_zero (by omega) ⟨1, by ring⟩ ξ₃)
  obtain ⟨A', hA'_free, hinc⟩ := exists_hyperplane_coset_density_increment (by omega) _ hfree hψ
  refine ⟨hcard, hfree, hψ, hpos, A', hA'_free, ?_⟩
  rw [hcard] at hinc
  norm_num at hinc ⊢
  exact hinc

/-- Non-unit composite frequency vector `ξ = (3, 6)` in `(Fin 2 → ZMod 9)`. -/
def compositeFreqMod9 : Fin 2 → ZMod 9 :=
  Fin.cons 3 (fun _ ↦ 6)

/-- Composite-modulus obstruction to field elimination: `9` is not prime and NEITHER coordinate of
`compositeFreqMod9 = (3, 6)` is a unit in `ZMod 9`. -/
theorem not_isUnit_compositeFreqMod9 :
    ¬ Nat.Prime 9 ∧ ∀ i : Fin 2, ¬ IsUnit (compositeFreqMod9 i) := by
  have hmul : ∀ i : Fin 2, (3 : ZMod 9) * compositeFreqMod9 i = 0 := by decide
  refine ⟨by decide, fun i ⟨u, hu⟩ ↦ ?_⟩
  have hmul_u : (3 : ZMod 9) * (u : ZMod 9) = 0 := by
    rw [hu]
    exact hmul i
  have h3 : (3 : ZMod 9) = 0 := by
    calc
      (3 : ZMod 9) = (3 : ZMod 9) * ((u : ZMod 9) * ↑u⁻¹) := by simp
      _ = ((3 : ZMod 9) * (u : ZMod 9)) * ↑u⁻¹ := by ring
      _ = 0 := by rw [hmul_u, zero_mul]
  exact absurd h3 (by decide)

/-- Explicit rank-1 free `ZMod 9` hyperplane embedding `y ↦ (-2 * y 0, y 0)` annihilated by
`compositeFreqMod9 = (3, 6)`. -/
def compositeKernelHomMod9 : (Fin 1 → ZMod 9) →+ (Fin 2 → ZMod 9) :=
  pivotHyperplaneHom 0 (fun _ ↦ 2)

/-- Even though neither coordinate of `(3, 6)` is invertible mod `9` and `ker ((3, 6) ⬝ᵥ ·)` has
size `27 > 9`, `compositeKernelHomMod9` embeds a free rank-1 `ZMod 9` hyperplane properly inside
that kernel (`(3, 0)` lies in the kernel but outside `Set.range compositeKernelHomMod9`). -/
theorem compositeKernelHomMod9_injective_and_proper_kernel :
    Function.Injective compositeKernelHomMod9 ∧
      (∀ y : Fin 1 → ZMod 9, compositeFreqMod9 ⬝ᵥ compositeKernelHomMod9 y = 0) ∧
      ∃ z : Fin 2 → ZMod 9,
        compositeFreqMod9 ⬝ᵥ z = 0 ∧ z ∉ Set.range compositeKernelHomMod9 := by
  refine ⟨pivotHyperplaneHom_injective 0 (fun _ ↦ 2), ?_, ?_⟩
  · refine dotProduct_pivotHyperplaneHom_eq_zero ?_
    intro s
    fin_cases s
    decide
  · let z₀ : Fin 2 → ZMod 9 := Fin.cons 3 (fun _ : Fin 1 ↦ 0)
    refine ⟨z₀, ?_, ?_⟩
    · decide
    · rintro ⟨y, hy⟩
      have hy1 : compositeKernelHomMod9 y 1 = z₀ 1 := congr_fun hy 1
      have hy0 : compositeKernelHomMod9 y 0 = z₀ 0 := congr_fun hy 0
      change pivotHyperplaneHom 0 (fun _ ↦ (2 : ZMod 9)) y ((0 : Fin 2).succAbove 0) = 0 at hy1
      rw [pivotHyperplaneHom_apply_succAbove] at hy1
      change pivotHyperplaneHom 0 (fun _ ↦ (2 : ZMod 9)) y 0 = 3 at hy0
      rw [pivotHyperplaneHom_apply_same] at hy0
      have hdot : ((fun _ : Fin 1 ↦ (2 : ZMod 9)) ⬝ᵥ y) = 0 := by
        change ∑ s : Fin 1, (2 : ZMod 9) * y s = 0
        rw [Fin.sum_univ_one, hy1, mul_zero]
      rw [hdot, neg_zero] at hy0
      exact absurd hy0 (by decide)

/-- Concrete composite-modulus witness (`m = 9` on `Fin 2 → ZMod 9` at non-unit frequency
`compositeFreqMod9 = (3, 6)`): `binaryCubeCap 9 2` is `ThreeAPFree` of size `4`, the character
`charOfFreq (3, 6)` is nonzero with strictly positive correlation norm, and some `ThreeAPFree`
slice in `Fin 1 → ZMod 9` achieves a strict density increment above `4 / 81`. -/
theorem composite_mod9_density_increment_witness :
    let A := binaryCubeCap 9 2
    let ψ := charOfFreq compositeFreqMod9
    A.card = 4 ∧ ThreeAPFree (A : Set (Fin 2 → ZMod 9)) ∧ ψ ≠ 0 ∧ 0 < ‖fourierInd A ψ‖ ∧
      ∃ A' : Finset (Fin 1 → ZMod 9), ThreeAPFree (A' : Set (Fin 1 → ZMod 9)) ∧
        (4 : ℝ) / 81 + ‖fourierInd A ψ‖ / 2 ≤ (A'.card : ℝ) / 9 := by
  dsimp only
  have hcard : (binaryCubeCap 9 2).card = 4 := card_binaryCubeCap (by omega) 2
  have hfree := threeAPFree_binaryCubeCap (m := 9) (by omega) 2
  have hξ₉ : compositeFreqMod9 ≠ 0 := fun h ↦ absurd (congr_fun h 0) (by decide)
  have hψ : charOfFreq compositeFreqMod9 ≠ 0 :=
    (charOfFreq_eq_zero_iff compositeFreqMod9).not.mpr hξ₉
  have hpos : 0 < ‖fourierInd (binaryCubeCap 9 2) (charOfFreq compositeFreqMod9)‖ :=
    norm_pos_iff.mpr
      (fourierInd_binaryCubeCap_two_ne_zero (by omega) ⟨4, by ring⟩ compositeFreqMod9)
  obtain ⟨A', hA'_free, hinc⟩ := exists_hyperplane_coset_density_increment (by omega) _ hfree hψ
  refine ⟨hcard, hfree, hψ, hpos, A', hA'_free, ?_⟩
  rw [hcard] at hinc
  norm_num at hinc ⊢
  exact hinc

/-- Along the identity embedding `AddMonoidHom.id G`, every coset pullback has density equal to the
global density `setDensity A`. -/
theorem cosetDensity_id_eq_setDensity {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    cosetDensity A (AddMonoidHom.id G) x = setDensity A := by
  have hx : x = 0 + AddMonoidHom.id G x := by simp
  conv_lhs => rw [hx]
  rw [cosetDensity_add_apply, cosetDensity]
  congr 1
  ext y
  simp

/-- Sharpness of `ψ ≠ 0` in `exists_cosetDensity_increment`: for the trivial character `ψ₀ = 0` and
any nonempty subset `A : Finset G`, the identity homomorphism `AddMonoidHom.id G` is injective and
lies in `ker ψ₀`, `‖fourierInd A 0‖ = setDensity A > 0`, yet no coset achieves a positive density
increment. -/
theorem zero_char_no_coset_density_increment
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    let ψ₀ : AddChar G ℂ := 0
    let E := AddMonoidHom.id G
    Function.Injective E ∧
      (∀ y : G, ψ₀ (E y) = 1) ∧
      fourierInd A ψ₀ = (setDensity A : ℂ) ∧
      0 < ‖fourierInd A ψ₀‖ ∧
      ¬ ∃ x₀ : G, setDensity A + ‖fourierInd A ψ₀‖ / 2 ≤ cosetDensity A E x₀ := by
  dsimp only
  have hpos_dens : 0 < setDensity A := by
    rw [setDensity]
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
    have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
    exact div_pos hA_pos hG_pos
  have hpos_norm : 0 < ‖fourierInd A (0 : AddChar G ℂ)‖ := by
    rw [norm_fourierInd_zero_char]
    exact hpos_dens
  refine ⟨Function.injective_id, fun _ ↦ rfl, fourierInd_zero_char A, hpos_norm, ?_⟩
  rintro ⟨x₀, hx₀⟩
  rw [cosetDensity_id_eq_setDensity] at hx₀
  linarith

/-- Concrete 3-AP-free sharpness witness on `ZMod 3`: `A = {0, 1}` is `ThreeAPFree` with
`setDensity A = 2 / 3` and `‖fourierInd A 0‖ = 2 / 3`, yet NO `ThreeAPFree` subset `A'` of `ZMod 3`
satisfies `setDensity A + ‖fourierInd A 0‖ / 2 ≤ setDensity A'`. -/
theorem zero_char_threeAPFree_sharpness_mod3 :
    let A : Finset (ZMod 3) := {0, 1}
    ThreeAPFree (A : Set (ZMod 3)) ∧ setDensity A = 2 / 3 ∧ ‖fourierInd A 0‖ = 2 / 3 ∧
      ¬ ∃ A' : Finset (ZMod 3), ThreeAPFree (A' : Set (ZMod 3)) ∧
        setDensity A + ‖fourierInd A 0‖ / 2 ≤ setDensity A' := by
  dsimp only
  have hfree := threeAPFree_pair_zero_one (m := 3) (by omega)
  have hcard : ({0, 1} : Finset (ZMod 3)).card = 2 := by decide
  have hdens : setDensity ({0, 1} : Finset (ZMod 3)) = 2 / 3 := by
    rw [setDensity, hcard, ZMod.card]
    norm_num
  have hnorm : ‖fourierInd ({0, 1} : Finset (ZMod 3)) 0‖ = 2 / 3 := by
    rw [norm_fourierInd_zero_char, hdens]
  refine ⟨hfree, hdens, hnorm, fun ⟨A', hA'_free, hinc⟩ ↦ ?_⟩
  rw [hdens, hnorm, setDensity, ZMod.card] at hinc
  have hR : (3 : ℝ) ≤ (A'.card : ℝ) := by linarith
  have hcard3 : 3 ≤ A'.card := by exact_mod_cast hR
  have hle3 : A'.card ≤ 3 := by simpa [ZMod.card] using A'.card_le_univ
  rw [Finset.eq_univ_of_card A' (le_antisymm hle3 hcard3)] at hA'_free
  have h01 : (0 : ZMod 3) = 1 :=
    hA'_free (Finset.mem_coe.mpr (Finset.mem_univ 0))
      (Finset.mem_coe.mpr (Finset.mem_univ 1))
      (Finset.mem_coe.mpr (Finset.mem_univ 2))
      (by decide)
  exact absurd h01 (by decide)

end MeshulamCapSet.LargeFourierCoset
