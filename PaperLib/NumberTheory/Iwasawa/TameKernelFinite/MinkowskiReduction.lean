module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

import Mathlib.GroupTheory.Coset.Card
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.NumberTheory.NumberField.Units.Balanced

/-!
# Geometry-of-Numbers Simultaneous Norm Reduction and Residue Finiteness

For an algebraic number field `F` of degree `d = [F : ℚ]` with ring of integers `𝓞 F`, we establish
the Bass--Tate / Quillen simultaneous norm-reduction engine (`Bass & Tate 1973, Ch. II, §2`;
`Quillen 1973`):

1. **Dirichlet--Minkowski Simultaneous Norm Reduction**: combining pigeonhole approximation along
   the integral `ℚ`-basis `NumberField.integralBasis F` with logarithmic unit balancing along the
   fundamental unit system `NumberField.Units.dirichletUnitTheorem.fundSystem F`, we construct
   field-only bounds `minkowskiMultBound F ≥ 1` and `minkowskiQuotNormBound F ≥ 1` such that for
   every pair of nonzero algebraic integers `α, β : 𝓞 F` with
   `(Algebra.norm ℤ α).natAbs ≤ (Algebra.norm ℤ β).natAbs`, there exist global units
   `ε_α, ε_β : (𝓞 F)ˣ`, a multiplier `1 ≤ m ≤ minkowskiMultBound F`, and `q, r : 𝓞 F` satisfying
   `(m : 𝓞 F) * (ε_α * α) = q * (ε_β * β) + r`,
   `2 * (Algebra.norm ℤ r).natAbs ≤ (Algebra.norm ℤ β).natAbs`, and
   `(Algebra.norm ℤ q).natAbs ≤ minkowskiQuotNormBound F`.
2. **Steinberg Division-Remainder and Unit-Scaling Identities in `MilnorKGroup K 2`**: over any
   field `K`, expanding `{q * b * a⁻¹, r * a⁻¹} = 0` for `a = q * b + r` expresses `{a, b}` in
   terms of `{a, r}`, `{b, r}`, `{q, a}`, `{q, r}`, and `{a, -1}`, together with the multiplied
   variant `m * a = q * b + r` and global-unit scaling formulas.
3. **Height-One Residue Unit Finiteness and Abelian-Group Finite-Quotient Transfer**: for every
   height-one prime `v` of `𝓞 F`, the residue ring `𝓞 F ⧸ v.asIdeal` is finite of cardinality `≥ 2`,
   isomorphic to `IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)`, and the additive
   residue unit group has finite cardinality `Nat.card (𝓞 F ⧸ v.asIdeal) - 1 ≥ 1`; moreover, finite
   generation (`AddGroup.FG`), finiteness (`Finite`), and group order transfer across any subgroup
   inclusion `H₁ ≤ H₂` with finite-target homomorphism `φ : H₂ →+ Q` of kernel
   `H₁.addSubgroupOf H₂`.
4. **Concrete Rational Witness and Non-Euclidean Sharpness in `ℤ[√-5]`**: explicit instantiation of
   `5 = 1 * 3 + 2` in `MilnorKGroup ℚ 2` (with `{5, 3} ≠ 0`), failure of `m = 1` Euclidean norm
   reduction on `α = 1 + √-5`, `β = 2`, and sharpness even for equal-norm unit-scaled pairs
   `α' = 2 - √-5`, `β' = 2 + √-5` (`N = 9`) resolved at `m = 2`.

All declarations rely only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## Main declarations

- `KTheory.MinkowskiReduction.basisEmbeddingSum`, `KTheory.MinkowskiReduction.unitLogSum`,
  `KTheory.MinkowskiReduction.unitBalanceFactor`, `KTheory.MinkowskiReduction.minkowskiGridSize`,
  `KTheory.MinkowskiReduction.minkowskiMultBound`,
  `KTheory.MinkowskiReduction.minkowskiQuotNormBound`.
- `KTheory.MinkowskiReduction.exists_nat_mul_sub_coord_lt`,
  `KTheory.MinkowskiReduction.norm_embedding_nat_mul_sub_le`,
  `KTheory.MinkowskiReduction.abs_intNorm_eq_prod_embeddings`,
  `KTheory.MinkowskiReduction.exists_bounded_mult_norm_lt`,
  `KTheory.MinkowskiReduction.exists_bounded_mult_norm_strict_lt`.
- `KTheory.MinkowskiReduction.milnorSymbolTwo_eq_of_eq_mul_add`,
  `KTheory.MinkowskiReduction.milnorSymbolTwo_eq_of_mul_eq_mul_add`,
  `KTheory.MinkowskiReduction.milnorSymbolTwo_unit_mul`,
  `KTheory.MinkowskiReduction.milnorSymbolTwo_ringOfIntegers_units_mul`.
- `KTheory.MinkowskiReduction.finite_quotient_asIdeal`,
  `KTheory.MinkowskiReduction.two_le_card_quotient_asIdeal`,
  `KTheory.MinkowskiReduction.quotientAsIdealRingEquivResidueField`,
  `KTheory.MinkowskiReduction.finite_additive_units_residueField`,
  `KTheory.MinkowskiReduction.card_additive_units_residueField`,
  `KTheory.MinkowskiReduction.one_le_card_additive_units_residueField`.
- `KTheory.MinkowskiReduction.addGroup_fg_iff_of_ker_eq_subgroupOf`,
  `KTheory.MinkowskiReduction.finite_iff_of_ker_eq_subgroupOf`,
  `KTheory.MinkowskiReduction.card_eq_mul_card_range_of_ker_eq_subgroupOf`,
  `KTheory.MinkowskiReduction.card_dvd_mul_of_ker_eq_subgroupOf`.
- `KTheory.MinkowskiReduction.milnorSymbolTwo_rat_five_three`,
  `KTheory.MinkowskiReduction.milnorSymbolTwo_rat_five_three_ne_zero`,
  `KTheory.MinkowskiReduction.not_exists_norm_sub_mul_lt_zsqrtd_neg_five`,
  `KTheory.MinkowskiReduction.nine_le_norm_unit_balanced_zsqrtd_neg_five`,
  `KTheory.MinkowskiReduction.exists_mult_two_norm_lt_zsqrtd_neg_five`.
-/

public section

open Module NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped NumberField

namespace PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction

/-! ### Part 1: Field Constants, Simultaneous Dirichlet Approximation, and Norm Reduction -/

section NormReduction

variable (F : Type*) [Field F] [NumberField F]

/-- Sum of archimedean norms `∑ i, ∑ φ : F →+* ℂ, ‖φ (ω_i)‖` over the canonical integral `ℚ`-basis
`NumberField.integralBasis F`. -/
@[expose]
noncomputable def basisEmbeddingSum : ℝ :=
  ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
    ∑ φ : F →+* ℂ, ‖φ (NumberField.integralBasis F i)‖

/-- Explicit unfolding of `basisEmbeddingSum`. -/
theorem basisEmbeddingSum_def :
    basisEmbeddingSum F =
      ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
        ∑ φ : F →+* ℂ, ‖φ (NumberField.integralBasis F i)‖ := by
  rfl

/-- Logarithmic unit-balancing deviation bound
`rank F * ∑ j, ∑ w : InfinitePlace F, |mult w * log (w (fundSystem F j))|` associated to the
fundamental system of units of `𝓞 F`. -/
@[expose]
noncomputable def unitLogSum : ℝ :=
  (NumberField.Units.rank F : ℝ) *
    ∑ j : Fin (NumberField.Units.rank F),
      ∑ w : NumberField.InfinitePlace F,
        |(NumberField.InfinitePlace.mult w : ℝ) * Real.log (w (fundSystem F j : F))|

/-- Explicit unfolding of `unitLogSum`. -/
theorem unitLogSum_def :
    unitLogSum F =
      (NumberField.Units.rank F : ℝ) *
        ∑ j : Fin (NumberField.Units.rank F),
          ∑ w : NumberField.InfinitePlace F,
            |(NumberField.InfinitePlace.mult w : ℝ) * Real.log (w (fundSystem F j : F))| := by
  rfl

/-- Multiplicative archimedean unit-balancing factor `E₁(F) = exp (unitLogSum F) ≥ 1`. -/
@[expose]
noncomputable def unitBalanceFactor : ℝ :=
  Real.exp (unitLogSum F)

/-- Explicit unfolding of `unitBalanceFactor`. -/
theorem unitBalanceFactor_def :
    unitBalanceFactor F = Real.exp (unitLogSum F) := by
  rfl

/-- Dirichlet pigeonhole grid subdivision parameter
`N_F = ⌈2 * (1 + basisEmbeddingSum F) * unitBalanceFactor F⌉₊ + 1`. -/
@[expose]
noncomputable def minkowskiGridSize : ℕ :=
  ⌈2 * (1 + basisEmbeddingSum F) * unitBalanceFactor F⌉₊ + 1

/-- Explicit unfolding of `minkowskiGridSize`. -/
theorem minkowskiGridSize_def :
    minkowskiGridSize F =
      ⌈2 * (1 + basisEmbeddingSum F) * unitBalanceFactor F⌉₊ + 1 := by
  rfl

/-- Field-dependent multiplier bound `M_F = (minkowskiGridSize F) ^ [F : ℚ]` for simultaneous
Dirichlet--Minkowski norm reduction in `𝓞 F`. -/
@[expose]
noncomputable def minkowskiMultBound : ℕ :=
  minkowskiGridSize F ^ Module.finrank ℚ F

/-- Explicit unfolding of `minkowskiMultBound`. -/
theorem minkowskiMultBound_def :
    minkowskiMultBound F = minkowskiGridSize F ^ Module.finrank ℚ F := by
  rfl

/-- Field-dependent norm bound
`Q_F = ⌈((minkowskiMultBound F) * unitBalanceFactor F ^ 2 + 1) ^ [F : ℚ]⌉₊ + 1` on the quotient `q`
in Dirichlet--Minkowski norm reduction. -/
@[expose]
noncomputable def minkowskiQuotNormBound : ℕ :=
  ⌈((minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1) ^ Module.finrank ℚ F⌉₊ + 1

/-- Explicit unfolding of `minkowskiQuotNormBound`. -/
theorem minkowskiQuotNormBound_def :
    minkowskiQuotNormBound F =
      ⌈((minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1) ^ Module.finrank ℚ F⌉₊ + 1 := by
  rfl

/-- The Dirichlet grid parameter `minkowskiGridSize F` is at least `1`. -/
theorem one_le_minkowskiGridSize : 1 ≤ minkowskiGridSize F := by
  rw [minkowskiGridSize_def]
  omega

/-- The multiplier bound `minkowskiMultBound F` is at least `1`. -/
theorem one_le_minkowskiMultBound : 1 ≤ minkowskiMultBound F := by
  rw [minkowskiMultBound_def]
  exact Nat.one_le_pow _ _ (one_le_minkowskiGridSize F)

/-- The quotient norm bound `minkowskiQuotNormBound F` is at least `1`. -/
theorem one_le_minkowskiQuotNormBound : 1 ≤ minkowskiQuotNormBound F := by
  rw [minkowskiQuotNormBound_def]
  omega

private lemma basisEmbeddingSum_nonneg : 0 ≤ basisEmbeddingSum F := by
  classical
  rw [basisEmbeddingSum_def]
  refine Finset.sum_nonneg fun _ _ ↦ ?_
  exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

private lemma unitLogSum_nonneg : 0 ≤ unitLogSum F := by
  rw [unitLogSum_def]
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ ?_)
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma one_le_unitBalanceFactor : 1 ≤ unitBalanceFactor F := by
  rw [unitBalanceFactor_def]
  exact Real.one_le_exp (unitLogSum_nonneg F)

private lemma unitBalanceFactor_pos : 0 < unitBalanceFactor F := by
  rw [unitBalanceFactor_def]
  exact Real.exp_pos _

private lemma exists_lt_map_eq_of_ne {α β : Type*} [LinearOrder α] {f : α → β} {x y : α}
    (hne : x ≠ y) (heq : f x = f y) : ∃ a b : α, a < b ∧ f a = f b := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact ⟨x, y, hlt, heq⟩
  · exact absurd rfl hne
  · exact ⟨y, x, hgt, heq.symm⟩

/-- **Simultaneous Rational-Basis Dirichlet Approximation**: for any `N ≥ 1` and any `z : F`, there
exist a multiplier `1 ≤ m ≤ N ^ [F : ℚ]` and an algebraic integer `q : 𝓞 F` such that every
coordinate of `(m : F) * z - algebraMap (𝓞 F) F q` in `NumberField.integralBasis F` has absolute
value strictly less than `1 / N`. -/
theorem exists_nat_mul_sub_coord_lt {N : ℕ} (hN : 1 ≤ N) (z : F) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ^ Module.finrank ℚ F ∧
      ∃ q : 𝓞 F, ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
        |((NumberField.integralBasis F).repr
          ((m : F) * z - algebraMap (𝓞 F) F q) i : ℝ)| < (1 : ℝ) / (N : ℝ) := by
  classical
  set d : ℕ := Module.finrank ℚ F
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  set b := NumberField.integralBasis F
  have hN_pos_rat : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  let θ : Fin (N ^ d + 1) → I → ℚ := fun k i ↦ Int.fract ((k.1 : ℚ) * b.repr z i)
  have hθ_nonneg : ∀ k i, 0 ≤ (N : ℚ) * θ k i := fun k i ↦
    mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
  have hθ_lt : ∀ k i, ⌊(N : ℚ) * θ k i⌋₊ < N := fun k i ↦ by
    rw [Nat.floor_lt (hθ_nonneg k i)]
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one _) hN_pos_rat
  let bucket : Fin (N ^ d + 1) → (I → Fin N) := fun k i ↦ ⟨⌊(N : ℚ) * θ k i⌋₊, hθ_lt k i⟩
  have hcard_I : Fintype.card I = d := (Module.finrank_eq_card_basis b).symm
  have hcard : Fintype.card (I → Fin N) < Fintype.card (Fin (N ^ d + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard_I]
    omega
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  obtain ⟨k₁, k₂, hlt, hbucket⟩ := exists_lt_map_eq_of_ne hne heq
  have hk_lt : k₁.1 < k₂.1 := hlt
  have hk₂_le : k₂.1 ≤ N ^ d := Nat.lt_succ_iff.mp k₂.2
  set m : ℕ := k₂.1 - k₁.1
  have hm_ge : 1 ≤ m := by omega
  have hm_le : m ≤ N ^ d := by omega
  let c : I → ℤ := fun i ↦ ⌊(k₂.1 : ℚ) * b.repr z i⌋ - ⌊(k₁.1 : ℚ) * b.repr z i⌋
  set q : 𝓞 F := (RingOfIntegers.basis F).equivFun.symm c
  refine ⟨m, hm_ge, hm_le, q, fun i ↦ ?_⟩
  have hq_repr : (RingOfIntegers.basis F).repr q i = c i := by
    change (RingOfIntegers.basis F).equivFun ((RingOfIntegers.basis F).equivFun.symm c) i = c i
    rw [LinearEquiv.apply_symm_apply]
  have hb_q : b.repr (algebraMap (𝓞 F) F q) i = (c i : ℚ) := by
    simpa [b] using (NumberField.integralBasis_repr_apply (K := F) q i).trans
      (congrArg (algebraMap ℤ ℚ) hq_repr)
  have hm_cast : (m : ℚ) = (k₂.1 : ℚ) - (k₁.1 : ℚ) := Nat.cast_sub hk_lt.le
  have hmz : (m : F) * z = (m : ℚ) • z := by
    rw [Rat.smul_def, Rat.cast_natCast]
  have hcoord : b.repr ((m : F) * z - algebraMap (𝓞 F) F q) i = θ k₂ i - θ k₁ i := by
    rw [map_sub, Finsupp.coe_sub, Pi.sub_apply, hmz, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, hb_q, hm_cast]
    simp only [c, θ, Int.fract, Int.cast_sub]
    ring
  have hfl_eq : ⌊(N : ℚ) * θ k₁ i⌋₊ = ⌊(N : ℚ) * θ k₂ i⌋₊ :=
    congrArg Fin.val (congrFun hbucket i)
  set t : ℚ := (⌊(N : ℚ) * θ k₁ i⌋₊ : ℚ)
  have h1_lo : t ≤ (N : ℚ) * θ k₁ i := Nat.floor_le (hθ_nonneg k₁ i)
  have h1_hi : (N : ℚ) * θ k₁ i < t + 1 := Nat.lt_floor_add_one _
  have h2_lo : t ≤ (N : ℚ) * θ k₂ i := by
    simpa [t, hfl_eq] using Nat.floor_le (hθ_nonneg k₂ i)
  have h2_hi : (N : ℚ) * θ k₂ i < t + 1 := by
    simpa [t, hfl_eq] using Nat.lt_floor_add_one ((N : ℚ) * θ k₂ i)
  have habs_mul : |(N : ℚ) * (θ k₂ i - θ k₁ i)| < 1 := by
    rw [abs_lt]
    constructor
    · linarith
    · linarith
  have habs_rat : |θ k₂ i - θ k₁ i| < (1 : ℚ) / (N : ℚ) := by
    rw [lt_div_iff₀ hN_pos_rat]
    calc
      |θ k₂ i - θ k₁ i| * (N : ℚ)
        = |(N : ℚ)| * |θ k₂ i - θ k₁ i| := by
            rw [mul_comm, abs_of_pos hN_pos_rat]
      _ = |(N : ℚ) * (θ k₂ i - θ k₁ i)| := (abs_mul _ _).symm
      _ < 1 := habs_mul
  rw [hcoord]
  have hcast : ((|θ k₂ i - θ k₁ i| : ℚ) : ℝ) < (((1 : ℚ) / (N : ℚ) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr habs_rat
  simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using hcast

/-- Every element `y : F` whose coordinates in `NumberField.integralBasis F` are bounded by `1 / N`
satisfies `‖φ y‖ ≤ basisEmbeddingSum F / N` at every complex embedding `φ : F →+* ℂ`. -/
theorem norm_embedding_nat_mul_sub_le {N : ℕ} (hN : 1 ≤ N) {y : F}
    (hy : ∀ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
      |((NumberField.integralBasis F).repr y i : ℝ)| < (1 : ℝ) / (N : ℝ))
    (φ : F →+* ℂ) :
    ‖φ y‖ ≤ basisEmbeddingSum F / (N : ℝ) := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  set b := NumberField.integralBasis F
  have hy_sum : y = ∑ i : I, (b.repr y i : F) * b i := by
    conv_lhs => rw [← b.sum_repr y]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Rat.smul_def]
  have hφ_sum : φ y = ∑ i : I, (b.repr y i : ℂ) * φ (b i) := by
    conv_lhs => rw [hy_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_ratCast]
  rw [hφ_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i : I, ‖(b.repr y i : ℂ) * φ (b i)‖ ≤ ((1 : ℝ) / (N : ℝ)) * ‖φ (b i)‖ := by
    intro i
    rw [norm_mul, Complex.norm_ratCast]
    exact mul_le_mul_of_nonneg_right (hy i).le (norm_nonneg _)
  calc
    ∑ i : I, ‖(b.repr y i : ℂ) * φ (b i)‖
      ≤ ∑ i : I, ((1 : ℝ) / (N : ℝ)) * ‖φ (b i)‖ := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((1 : ℝ) / (N : ℝ)) * ∑ i : I, ‖φ (b i)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ ((1 : ℝ) / (N : ℝ)) * basisEmbeddingSum F := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [basisEmbeddingSum_def]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.single_le_sum
            (f := fun ψ : F →+* ℂ ↦ ‖ψ (NumberField.integralBasis F i)‖)
            (fun ψ _ ↦ norm_nonneg _) (Finset.mem_univ φ)
    _ = basisEmbeddingSum F / (N : ℝ) := by
          have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          ring

/-- For every algebraic integer `γ : 𝓞 F`, the absolute value of `Algebra.norm ℤ γ` equals the
product of `‖φ γ‖` over all complex embeddings `φ : F →+* ℂ`. -/
theorem abs_intNorm_eq_prod_embeddings (γ : 𝓞 F) :
    ((Algebra.norm ℤ γ).natAbs : ℝ) = ∏ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F γ)‖ := by
  classical
  have h1 : ((Algebra.norm ℤ γ).natAbs : ℝ) = |(Algebra.norm ℚ (γ : F) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, Algebra.coe_norm_int]
  have h2 : |(Algebra.norm ℚ (γ : F) : ℝ)| = ‖∏ σ : F →ₐ[ℚ] ℂ, σ (γ : F)‖ := by
    rw [← Complex.norm_ratCast,
      ← eq_ratCast (algebraMap ℚ ℂ), Algebra.norm_eq_prod_embeddings ℚ ℂ (γ : F)]
  have h3 : ‖∏ σ : F →ₐ[ℚ] ℂ, σ (γ : F)‖ = ∏ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F γ)‖ := by
    rw [norm_prod]
    exact (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ)
      (fun φ : F →+* ℂ ↦ ‖φ (algebraMap (𝓞 F) F γ)‖)
      (fun σ : F →ₐ[ℚ] ℂ ↦ ‖σ (γ : F)‖)
      (fun _ ↦ rfl)).symm
  exact (h1.trans h2).trans h3

private lemma basisEmbeddingSum_mul_unitBalanceFactor_div_grid_le_half :
    basisEmbeddingSum F * unitBalanceFactor F / (minkowskiGridSize F : ℝ) ≤ (1 : ℝ) / 2 := by
  have hB : 0 ≤ basisEmbeddingSum F := basisEmbeddingSum_nonneg F
  have hE_pos : 0 < unitBalanceFactor F := unitBalanceFactor_pos F
  have hgrid_pos : (0 : ℝ) < (minkowskiGridSize F : ℝ) :=
    Nat.cast_pos.mpr (one_le_minkowskiGridSize F)
  have hle_grid : 2 * basisEmbeddingSum F * unitBalanceFactor F ≤ (minkowskiGridSize F : ℝ) := by
    rw [minkowskiGridSize_def, Nat.cast_add, Nat.cast_one]
    have hceil : 2 * (1 + basisEmbeddingSum F) * unitBalanceFactor F ≤
        (⌈2 * (1 + basisEmbeddingSum F) * unitBalanceFactor F⌉₊ : ℝ) := Nat.le_ceil _
    nlinarith
  rw [div_le_iff₀ hgrid_pos]
  linarith

private lemma basisEmbeddingSum_div_grid_le_one :
    basisEmbeddingSum F / (minkowskiGridSize F : ℝ) ≤ 1 := by
  have hB : 0 ≤ basisEmbeddingSum F := basisEmbeddingSum_nonneg F
  have hE1 : 1 ≤ unitBalanceFactor F := one_le_unitBalanceFactor F
  have hgrid_pos : (0 : ℝ) < (minkowskiGridSize F : ℝ) :=
    Nat.cast_pos.mpr (one_le_minkowskiGridSize F)
  have hhalf := basisEmbeddingSum_mul_unitBalanceFactor_div_grid_le_half F
  have hprod : basisEmbeddingSum F ≤ basisEmbeddingSum F * unitBalanceFactor F :=
    le_mul_of_one_le_right hB hE1
  have hdiv : basisEmbeddingSum F / (minkowskiGridSize F : ℝ) ≤
      basisEmbeddingSum F * unitBalanceFactor F / (minkowskiGridSize F : ℝ) :=
    div_le_div_of_nonneg_right hprod hgrid_pos.le
  linarith

/-- **Dirichlet--Minkowski Simultaneous Norm-Reduction Theorem**: for any number field `F` and any
nonzero algebraic integers `α, β : 𝓞 F` with
`(Algebra.norm ℤ α).natAbs ≤ (Algebra.norm ℤ β).natAbs`, there exist units `ε_α, ε_β : (𝓞 F)ˣ`, a
multiplier `1 ≤ m ≤ minkowskiMultBound F`, and `q, r : 𝓞 F` such that
`(m : 𝓞 F) * (ε_α * α) = q * (ε_β * β) + r`,
`2 * (Algebra.norm ℤ r).natAbs ≤ (Algebra.norm ℤ β).natAbs`, and
`(Algebra.norm ℤ q).natAbs ≤ minkowskiQuotNormBound F`. -/
theorem exists_bounded_mult_norm_lt {α β : 𝓞 F} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hnorm : (Algebra.norm ℤ α).natAbs ≤ (Algebra.norm ℤ β).natAbs) :
    ∃ (ε_α ε_β : (𝓞 F)ˣ) (m : ℕ) (q r : 𝓞 F),
      1 ≤ m ∧ m ≤ minkowskiMultBound F ∧
        (m : 𝓞 F) * ((ε_α : 𝓞 F) * α) = q * ((ε_β : 𝓞 F) * β) + r ∧
        2 * (Algebra.norm ℤ r).natAbs ≤ (Algebra.norm ℤ β).natAbs ∧
        (Algebra.norm ℤ q).natAbs ≤ minkowskiQuotNormBound F := by
  classical
  set d : ℕ := Module.finrank ℚ F
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hu : IsMaxRank (fundSystem F) := isMaxRank_fundSystem F
  have hαF : (α : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hα
  have hβF : (β : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hβ
  obtain ⟨nα, hnα⟩ :=
    TauCeti.NumberField.Units.exists_forall_norm_embedding_prod_zpow_mul_mem_Icc hu hαF
  obtain ⟨nβ, hnβ⟩ :=
    TauCeti.NumberField.Units.exists_forall_norm_embedding_prod_zpow_mul_mem_Icc hu hβF
  set ε_α : (𝓞 F)ˣ := ∏ j, fundSystem F j ^ nα j
  set ε_β : (𝓞 F)ˣ := ∏ j, fundSystem F j ^ nβ j
  set α' : 𝓞 F := (ε_α : 𝓞 F) * α
  set β' : 𝓞 F := (ε_β : 𝓞 F) * β
  have hβ'_ne : (algebraMap (𝓞 F) F β') ≠ 0 := by
    rw [← RingOfIntegers.coe_eq_algebraMap]
    exact mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero ε_β)) hβF
  set z : F := algebraMap (𝓞 F) F α' / algebraMap (𝓞 F) F β'
  obtain ⟨m, hm_ge, hm_le, q, hcoord⟩ :=
    exists_nat_mul_sub_coord_lt F (one_le_minkowskiGridSize F) z
  set r : 𝓞 F := (m : 𝓞 F) * α' - q * β'
  have hrel : (m : 𝓞 F) * ((ε_α : 𝓞 F) * α) = q * ((ε_β : 𝓞 F) * β) + r := by
    simp only [α', β', r]
    ring
  have herr : ∀ φ : F →+* ℂ,
      ‖φ ((m : F) * z - algebraMap (𝓞 F) F q)‖ ≤
        basisEmbeddingSum F / (minkowskiGridSize F : ℝ) :=
    norm_embedding_nat_mul_sub_le F (one_le_minkowskiGridSize F) hcoord
  set Nα_real : ℝ := ((Algebra.norm ℤ α).natAbs : ℝ)
  set Nβ_real : ℝ := ((Algebra.norm ℤ β).natAbs : ℝ)
  have hNα_eq : |(Algebra.norm ℚ (α : F) : ℝ)| = Nα_real := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hNβ_eq : |(Algebra.norm ℚ (β : F) : ℝ)| = Nβ_real := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hNβ_pos : 0 < Nβ_real := by
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (β : F) : ℝ)| := RingOfIntegers.one_le_abs_norm hβ
    linarith
  have hNα_le_Nβ : Nα_real ≤ Nβ_real := Nat.cast_le.mpr hnorm
  have hlog_le :
      (NumberField.Units.rank F : ℝ) *
          ∑ j : Fin (NumberField.Units.rank F),
            ‖logEmbedding F (Additive.ofMul (fundSystem F j))‖ ≤
        unitLogSum F := by
    rw [unitLogSum_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    intro w
    rw [Real.norm_eq_abs, logEmbedding_component]
    exact Finset.single_le_sum
      (f := fun v : NumberField.InfinitePlace F ↦
        |(NumberField.InfinitePlace.mult v : ℝ) * Real.log (v (fundSystem F j : F))|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ w.1)
  have hα'_hi : ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F α')‖ ≤ unitBalanceFactor F * Nα_real ^ (1 / (d : ℝ)) := by
    intro φ
    have hmem : ‖φ (((ε_α : (𝓞 F)ˣ) : F) * (α : F))‖ ≤
        Real.exp ((NumberField.Units.rank F : ℝ) *
          ∑ j, ‖logEmbedding F (Additive.ofMul (fundSystem F j))‖) *
          |(Algebra.norm ℚ (α : F) : ℝ)| ^ (1 / (d : ℝ)) := (hnα φ).2
    rw [hNα_eq, RingOfIntegers.coe_eq_algebraMap, ← map_mul] at hmem
    exact hmem.trans (mul_le_mul_of_nonneg_right
      (by rw [unitBalanceFactor_def]
          exact Real.exp_le_exp.mpr hlog_le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hβ'_lo : ∀ φ : F →+* ℂ,
      Real.exp (-unitLogSum F) * Nβ_real ^ (1 / (d : ℝ)) ≤ ‖φ (algebraMap (𝓞 F) F β')‖ := by
    intro φ
    have hmem :
        Real.exp (-((NumberField.Units.rank F : ℝ) *
          ∑ j, ‖logEmbedding F (Additive.ofMul (fundSystem F j))‖)) *
          |(Algebra.norm ℚ (β : F) : ℝ)| ^ (1 / (d : ℝ)) ≤
          ‖φ (((ε_β : (𝓞 F)ˣ) : F) * (β : F))‖ := (hnβ φ).1
    rw [hNβ_eq, RingOfIntegers.coe_eq_algebraMap, ← map_mul] at hmem
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg hlog_le))
      (Real.rpow_nonneg hNβ_pos.le _)).trans hmem
  have hβ'_hi : ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F β')‖ ≤ unitBalanceFactor F * Nβ_real ^ (1 / (d : ℝ)) := by
    intro φ
    have hmem : ‖φ (((ε_β : (𝓞 F)ˣ) : F) * (β : F))‖ ≤
        Real.exp ((NumberField.Units.rank F : ℝ) *
          ∑ j, ‖logEmbedding F (Additive.ofMul (fundSystem F j))‖) *
          |(Algebra.norm ℚ (β : F) : ℝ)| ^ (1 / (d : ℝ)) := (hnβ φ).2
    rw [hNβ_eq, RingOfIntegers.coe_eq_algebraMap, ← map_mul] at hmem
    exact hmem.trans (mul_le_mul_of_nonneg_right
      (by rw [unitBalanceFactor_def]
          exact Real.exp_le_exp.mpr hlog_le)
      (Real.rpow_nonneg hNβ_pos.le _))
  have hr_emb : ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F r)‖ ≤ (1 / 2 : ℝ) * Nβ_real ^ (1 / (d : ℝ)) := by
    intro φ
    have hrF : algebraMap (𝓞 F) F r =
        ((m : F) * z - algebraMap (𝓞 F) F q) * algebraMap (𝓞 F) F β' := by
      simp only [r, z, map_sub, map_mul, map_natCast]
      rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hβ'_ne]
    rw [hrF, map_mul, norm_mul]
    calc
      ‖φ ((m : F) * z - algebraMap (𝓞 F) F q)‖ * ‖φ (algebraMap (𝓞 F) F β')‖
        ≤ (basisEmbeddingSum F / (minkowskiGridSize F : ℝ)) *
            (unitBalanceFactor F * Nβ_real ^ (1 / (d : ℝ))) :=
          mul_le_mul (herr φ) (hβ'_hi φ) (norm_nonneg _)
            (div_nonneg (basisEmbeddingSum_nonneg F) (Nat.cast_nonneg _))
      _ = (basisEmbeddingSum F * unitBalanceFactor F / (minkowskiGridSize F : ℝ)) *
            Nβ_real ^ (1 / (d : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * Nβ_real ^ (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (basisEmbeddingSum_mul_unitBalanceFactor_div_grid_le_half F)
            (Real.rpow_nonneg hNβ_pos.le _)
  have hcard_emb : Fintype.card (F →+* ℂ) = d := NumberField.Embeddings.card F ℂ
  have hr_norm_real : ((Algebra.norm ℤ r).natAbs : ℝ) ≤ (1 / 2 : ℝ) * Nβ_real := by
    rw [abs_intNorm_eq_prod_embeddings F r]
    calc
      ∏ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F r)‖
        ≤ ∏ _φ : F →+* ℂ, ((1 / 2 : ℝ) * Nβ_real ^ (1 / (d : ℝ))) := by
          gcongr with φ
          exact hr_emb φ
      _ = ((1 / 2 : ℝ) * Nβ_real ^ (1 / (d : ℝ))) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, hcard_emb]
      _ = ((1 / 2 : ℝ) ^ d) * (Nβ_real ^ (1 / (d : ℝ))) ^ d := mul_pow _ _ _
      _ = ((1 / 2 : ℝ) ^ d) * Nβ_real := by
          rw [← Real.rpow_natCast (Nβ_real ^ (1 / (d : ℝ))) d,
            ← Real.rpow_mul hNβ_pos.le, one_div_mul_cancel hd_ne, Real.rpow_one]
      _ ≤ (1 / 2 : ℝ) * Nβ_real := by
          refine mul_le_mul_of_nonneg_right ?_ hNβ_pos.le
          exact pow_le_of_le_one (by positivity) (by norm_num) hd_pos.ne'
  have hr_nat : 2 * (Algebra.norm ℤ r).natAbs ≤ (Algebra.norm ℤ β).natAbs := by
    have h2 : ((2 * (Algebra.norm ℤ r).natAbs : ℕ) : ℝ) ≤ ((Algebra.norm ℤ β).natAbs : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp h2
  have hq_emb : ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F q)‖ ≤
        (minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1 := by
    intro φ
    have hqF : algebraMap (𝓞 F) F q =
        (m : F) * z - ((m : F) * z - algebraMap (𝓞 F) F q) := by ring
    have hφβ_pos : 0 < ‖φ (algebraMap (𝓞 F) F β')‖ :=
      lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hNβ_pos _)) (hβ'_lo φ)
    have hexp_cancel :
        unitBalanceFactor F ^ 2 * Real.exp (-unitLogSum F) = unitBalanceFactor F := by
      rw [unitBalanceFactor_def, sq, mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    have hratio : ‖φ z‖ ≤ unitBalanceFactor F ^ 2 := by
      have hφz : φ z = φ (algebraMap (𝓞 F) F α') / φ (algebraMap (𝓞 F) F β') := by
        simp only [z, map_div₀]
      rw [hφz, norm_div, div_le_iff₀ hφβ_pos]
      have hrpow_le : Nα_real ^ (1 / (d : ℝ)) ≤ Nβ_real ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNα_le_Nβ (by positivity)
      calc
        ‖φ (algebraMap (𝓞 F) F α')‖
          ≤ unitBalanceFactor F * Nα_real ^ (1 / (d : ℝ)) := hα'_hi φ
        _ ≤ unitBalanceFactor F * Nβ_real ^ (1 / (d : ℝ)) :=
            mul_le_mul_of_nonneg_left hrpow_le (unitBalanceFactor_pos F).le
        _ = unitBalanceFactor F ^ 2 *
              (Real.exp (-unitLogSum F) * Nβ_real ^ (1 / (d : ℝ))) := by
            rw [← mul_assoc, hexp_cancel]
        _ ≤ unitBalanceFactor F ^ 2 * ‖φ (algebraMap (𝓞 F) F β')‖ :=
            mul_le_mul_of_nonneg_left (hβ'_lo φ) (sq_nonneg _)
    have hm_bound : (m : ℝ) ≤ (minkowskiMultBound F : ℝ) := by
      exact_mod_cast hm_le
    rw [hqF, map_sub]
    calc
      ‖φ ((m : F) * z) - φ ((m : F) * z - algebraMap (𝓞 F) F q)‖
        ≤ ‖φ ((m : F) * z)‖ + ‖φ ((m : F) * z - algebraMap (𝓞 F) F q)‖ := norm_sub_le _ _
      _ = (m : ℝ) * ‖φ z‖ + ‖φ ((m : F) * z - algebraMap (𝓞 F) F q)‖ := by
            rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      _ ≤ (minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1 := by
            have h1 : (m : ℝ) * ‖φ z‖ ≤ (minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 :=
              mul_le_mul hm_bound hratio (norm_nonneg _) (Nat.cast_nonneg _)
            have h2 : ‖φ ((m : F) * z - algebraMap (𝓞 F) F q)‖ ≤ 1 :=
              (herr φ).trans (basisEmbeddingSum_div_grid_le_one F)
            linarith
  have hq_norm_real : ((Algebra.norm ℤ q).natAbs : ℝ) ≤
      ((minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1) ^ d := by
    rw [abs_intNorm_eq_prod_embeddings F q]
    calc
      ∏ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F q)‖
        ≤ ∏ _φ : F →+* ℂ, ((minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1) := by
          gcongr with φ
          exact hq_emb φ
      _ = ((minkowskiMultBound F : ℝ) * unitBalanceFactor F ^ 2 + 1) ^ d := by
          rw [Finset.prod_const, Finset.card_univ, hcard_emb]
  have hq_nat : (Algebra.norm ℤ q).natAbs ≤ minkowskiQuotNormBound F := by
    have hceil : ((Algebra.norm ℤ q).natAbs : ℝ) ≤ (minkowskiQuotNormBound F : ℝ) := by
      rw [minkowskiQuotNormBound_def, Nat.cast_add, Nat.cast_one]
      exact hq_norm_real.trans ((Nat.le_ceil _).trans (by linarith))
    exact_mod_cast hceil
  exact ⟨ε_α, ε_β, m, q, r, hm_ge, hm_le, hrel, hr_nat, hq_nat⟩

/-- Strict-inequality corollary of `exists_bounded_mult_norm_lt`: under the same hypotheses,
`(Algebra.norm ℤ r).natAbs < (Algebra.norm ℤ β).natAbs`. -/
theorem exists_bounded_mult_norm_strict_lt {α β : 𝓞 F} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hnorm : (Algebra.norm ℤ α).natAbs ≤ (Algebra.norm ℤ β).natAbs) :
    ∃ (ε_α ε_β : (𝓞 F)ˣ) (m : ℕ) (q r : 𝓞 F),
      1 ≤ m ∧ m ≤ minkowskiMultBound F ∧
        (m : 𝓞 F) * ((ε_α : 𝓞 F) * α) = q * ((ε_β : 𝓞 F) * β) + r ∧
        (Algebra.norm ℤ r).natAbs < (Algebra.norm ℤ β).natAbs ∧
        (Algebra.norm ℤ q).natAbs ≤ minkowskiQuotNormBound F := by
  obtain ⟨ε_α, ε_β, m, q, r, hm1, hm2, hrel, hr, hq⟩ :=
    exists_bounded_mult_norm_lt F hα hβ hnorm
  have hβ_pos : 1 ≤ (Algebra.norm ℤ β).natAbs := by
    have hne : Algebra.norm ℤ β ≠ 0 := Algebra.norm_ne_zero_iff.mpr hβ
    omega
  exact ⟨ε_α, ε_β, m, q, r, hm1, hm2, hrel, by omega, hq⟩

end NormReduction

/-! ### Part 2: Exact Steinberg Division-Remainder and Unit-Scaling Identities in `MilnorKGroup` -/

section SteinbergDivisionRemainder

variable (K : Type*) [Field K]

private lemma milnorSymbolTwo_one_left (b : Kˣ) :
    TauCeti.milnorSymbolTwo K 1 b = 0 := by
  apply add_left_cancel (a := TauCeti.milnorSymbolTwo K 1 b)
  rw [← TauCeti.milnorSymbolTwo_mul_left, one_mul, add_zero]

private lemma milnorSymbolTwo_one_right (a : Kˣ) :
    TauCeti.milnorSymbolTwo K a 1 = 0 := by
  apply add_left_cancel (a := TauCeti.milnorSymbolTwo K a 1)
  rw [← TauCeti.milnorSymbolTwo_mul_right, one_mul, add_zero]

private lemma milnorSymbolTwo_inv_left (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a⁻¹ b = -TauCeti.milnorSymbolTwo K a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← TauCeti.milnorSymbolTwo_mul_left, inv_mul_cancel, milnorSymbolTwo_one_left]

private lemma milnorSymbolTwo_inv_right (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a b⁻¹ = -TauCeti.milnorSymbolTwo K a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← TauCeti.milnorSymbolTwo_mul_right, inv_mul_cancel, milnorSymbolTwo_one_right]

private lemma milnorSymbolTwo_swap_eq_neg (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K b a = -TauCeti.milnorSymbolTwo K a b :=
  eq_neg_of_add_eq_zero_right (TauCeti.milnorSymbolTwo_add_swap K a b)

private lemma neg_milnorSymbolTwo_neg_one (a : Kˣ) :
    -TauCeti.milnorSymbolTwo K a (-1) = TauCeti.milnorSymbolTwo K a (-1) := by
  symm
  apply eq_neg_of_add_eq_zero_left
  rw [← TauCeti.milnorSymbolTwo_mul_right,
    show (-1 : Kˣ) * -1 = 1 from Units.ext (by simp),
    milnorSymbolTwo_one_right]

/-- **Steinberg Division-Remainder Identity** in `TauCeti.MilnorKGroup K 2`: if `a b q r : Kˣ`
satisfy `(a : K) = (q : K) * (b : K) + (r : K)`, then expanding `{q * b * a⁻¹, r * a⁻¹} = 0` yields
`{a, b} = {a, r} - {b, r} + {q, a} - {q, r} + {a, -1}`. -/
theorem milnorSymbolTwo_eq_of_eq_mul_add {a b q r : Kˣ}
    (h : (a : K) = (q : K) * (b : K) + (r : K)) :
    TauCeti.milnorSymbolTwo K a b =
      TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
        TauCeti.milnorSymbolTwo K q a - TauCeti.milnorSymbolTwo K q r +
        TauCeti.milnorSymbolTwo K a (-1) := by
  set x : Kˣ := q * b * a⁻¹
  set y : Kˣ := r * a⁻¹
  have hsub : (1 : K) - (x : K) = (y : K) := by
    simp only [x, y, Units.val_mul, Units.val_inv_eq_inv_val]
    calc
      (1 : K) - (q : K) * (b : K) * (a : K)⁻¹
        = ((a : K) - (q : K) * (b : K)) * (a : K)⁻¹ := by
            rw [sub_mul, mul_inv_cancel₀ a.ne_zero]
      _ = (r : K) * (a : K)⁻¹ := by
            rw [h, add_sub_cancel_left]
  have hne : (1 : K) - (x : K) ≠ 0 := hsub ▸ y.ne_zero
  have hmk : Units.mk0 ((1 : K) - (x : K)) hne = y := Units.ext hsub
  have hst : TauCeti.milnorSymbolTwo K x y = 0 := by
    simpa only [hmk] using TauCeti.milnorSymbolTwo_steinberg K x hne
  simp only [x, y, TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right,
    milnorSymbolTwo_inv_left, milnorSymbolTwo_inv_right,
    TauCeti.milnorSymbolTwo_self K a] at hst
  rw [milnorSymbolTwo_swap_eq_neg K a b] at hst
  have hsolve : TauCeti.milnorSymbolTwo K a b =
      TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
        TauCeti.milnorSymbolTwo K q a - TauCeti.milnorSymbolTwo K q r -
        TauCeti.milnorSymbolTwo K a (-1) := by
    calc
      TauCeti.milnorSymbolTwo K a b
        = (TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
            TauCeti.milnorSymbolTwo K q a - TauCeti.milnorSymbolTwo K q r -
            TauCeti.milnorSymbolTwo K a (-1)) +
          (TauCeti.milnorSymbolTwo K q r + TauCeti.milnorSymbolTwo K b r +
            -TauCeti.milnorSymbolTwo K a r +
            -(TauCeti.milnorSymbolTwo K q a + -TauCeti.milnorSymbolTwo K a b +
              -TauCeti.milnorSymbolTwo K a (-1))) := by
            abel
      _ = (TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
            TauCeti.milnorSymbolTwo K q a - TauCeti.milnorSymbolTwo K q r -
            TauCeti.milnorSymbolTwo K a (-1)) + 0 := by
            rw [hst]
      _ = TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
            TauCeti.milnorSymbolTwo K q a - TauCeti.milnorSymbolTwo K q r -
            TauCeti.milnorSymbolTwo K a (-1) := add_zero _
  rw [hsolve, sub_eq_add_neg, neg_milnorSymbolTwo_neg_one K a]

/-- **Multiplied Steinberg Division-Remainder Identity** in `TauCeti.MilnorKGroup K 2`: if
`m a b q r : Kˣ` satisfy `(m : K) * (a : K) = (q : K) * (b : K) + (r : K)`, then `{a, b}` expands
into symbols each involving `m`, `q`, `r`, or `-1`. -/
theorem milnorSymbolTwo_eq_of_mul_eq_mul_add {m a b q r : Kˣ}
    (h : (m : K) * (a : K) = (q : K) * (b : K) + (r : K)) :
    TauCeti.milnorSymbolTwo K a b =
      -TauCeti.milnorSymbolTwo K m b + TauCeti.milnorSymbolTwo K m r +
        TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
        TauCeti.milnorSymbolTwo K q m + TauCeti.milnorSymbolTwo K q a -
        TauCeti.milnorSymbolTwo K q r + TauCeti.milnorSymbolTwo K m (-1) +
        TauCeti.milnorSymbolTwo K a (-1) := by
  have hma : ((m * a : Kˣ) : K) = (q : K) * (b : K) + (r : K) := by
    simpa only [Units.val_mul] using h
  have hbase := milnorSymbolTwo_eq_of_eq_mul_add K hma
  simp only [TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right] at hbase
  calc
    TauCeti.milnorSymbolTwo K a b
      = (TauCeti.milnorSymbolTwo K m b + TauCeti.milnorSymbolTwo K a b) -
          TauCeti.milnorSymbolTwo K m b := by
          abel
    _ = ((TauCeti.milnorSymbolTwo K m r + TauCeti.milnorSymbolTwo K a r) -
          TauCeti.milnorSymbolTwo K b r +
          (TauCeti.milnorSymbolTwo K q m + TauCeti.milnorSymbolTwo K q a) -
          TauCeti.milnorSymbolTwo K q r +
          (TauCeti.milnorSymbolTwo K m (-1) + TauCeti.milnorSymbolTwo K a (-1))) -
          TauCeti.milnorSymbolTwo K m b := by
          rw [hbase]
    _ = -TauCeti.milnorSymbolTwo K m b + TauCeti.milnorSymbolTwo K m r +
          TauCeti.milnorSymbolTwo K a r - TauCeti.milnorSymbolTwo K b r +
          TauCeti.milnorSymbolTwo K q m + TauCeti.milnorSymbolTwo K q a -
          TauCeti.milnorSymbolTwo K q r + TauCeti.milnorSymbolTwo K m (-1) +
          TauCeti.milnorSymbolTwo K a (-1) := by
          abel

/-- **Unit-Scaled Symbol Reduction** in `TauCeti.MilnorKGroup K 2`: for any `u_a, u_b, a, b : Kˣ`,
`{a, b} = {u_a * a, u_b * b} - {u_a, b} - {a, u_b} - {u_a, u_b}`. -/
theorem milnorSymbolTwo_unit_mul (u_a u_b a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a b =
      TauCeti.milnorSymbolTwo K (u_a * a) (u_b * b) -
        TauCeti.milnorSymbolTwo K u_a b -
        TauCeti.milnorSymbolTwo K a u_b -
        TauCeti.milnorSymbolTwo K u_a u_b := by
  simp only [TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right]
  abel

/-- **Global-Unit Symbol Reduction**: for any field `F` of characteristic zero or positive, any
integral units `ε_α, ε_β : (𝓞 F)ˣ`, and any `a, b : Fˣ`, `{a, b}` equals `{ε_α * a, ε_β * b}` modulo
symbols with at least one entry in `(𝓞 F)ˣ`. -/
theorem milnorSymbolTwo_ringOfIntegers_units_mul (F : Type*) [Field F]
    (ε_α ε_β : (𝓞 F)ˣ) (a b : Fˣ) :
    TauCeti.milnorSymbolTwo F a b =
      TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_α * a)
          (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_β * b) -
        TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_α) b -
        TauCeti.milnorSymbolTwo F a (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_β) -
        TauCeti.milnorSymbolTwo F (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_α)
          (Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) ε_β) :=
  milnorSymbolTwo_unit_mul F _ _ a b

end SteinbergDivisionRemainder

/-! ### Part 3: Height-One Residue Unit Finiteness and Abelian-Group Finite-Quotient Transfer -/

section ResidueFiniteness

variable (F : Type*) [Field F] [NumberField F]

/-- For every height-one prime `v` of `𝓞 F`, the residue quotient `𝓞 F ⧸ v.asIdeal` is finite. -/
theorem finite_quotient_asIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Finite (𝓞 F ⧸ v.asIdeal) :=
  (Ring.HasFiniteQuotients.of_module_finite ℤ (𝓞 F)).finiteQuotient v.ne_bot

/-- For every height-one prime `v` of `𝓞 F`, the finite residue field `𝓞 F ⧸ v.asIdeal` has
cardinality at least `2`. -/
theorem two_le_card_quotient_asIdeal (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_asIdeal F v
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

/-- Canonical ring isomorphism `(𝓞 F ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField
(Localization.AtPrime v.asIdeal)` at a height-one prime `v` of `𝓞 F`. -/
@[expose]
noncomputable def quotientAsIdealRingEquivResidueField
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (𝓞 F ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) :=
  RingEquiv.ofBijective
    (algebraMap (𝓞 F ⧸ v.asIdeal) (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)))
    (Ideal.bijective_algebraMap_quotient_residueField v.asIdeal)

/-- Evaluation of `quotientAsIdealRingEquivResidueField` as `algebraMap`
into the localization residue field. -/
@[simp]
theorem quotientAsIdealRingEquivResidueField_apply
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (x : 𝓞 F ⧸ v.asIdeal) :
    quotientAsIdealRingEquivResidueField F v x =
      algebraMap (𝓞 F ⧸ v.asIdeal)
        (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) x := by
  rfl

/-- For every height-one prime `v` of `𝓞 F`, the additive residue unit group
`Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ` is finite. -/
theorem finite_additive_units_residueField
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Finite (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) := by
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_asIdeal F v
  have hres : Finite (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) :=
    Finite.of_equiv (𝓞 F ⧸ v.asIdeal) (quotientAsIdealRingEquivResidueField F v).toEquiv
  exact Finite.of_equiv (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ
    Additive.ofMul

/-- Exact cardinality of the additive residue unit group at a height-one prime `v` of `𝓞 F`:
`Nat.card (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) =
Nat.card (𝓞 F ⧸ v.asIdeal) - 1`. -/
theorem card_additive_units_residueField
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    Nat.card (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) =
      Nat.card (𝓞 F ⧸ v.asIdeal) - 1 := by
  classical
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := finite_quotient_asIdeal F v
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let _ : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  set e := quotientAsIdealRingEquivResidueField F v
  rw [Nat.card_congr (Units.mapEquiv e.toMulEquiv).symm.toAdditive.toEquiv,
    Nat.card_congr Additive.toMul, Nat.card_eq_fintype_card, Fintype.card_units,
    Nat.card_eq_fintype_card]

/-- At every height-one prime `v` of `𝓞 F`, the additive residue unit group is nonempty of
cardinality at least `1`. -/
theorem one_le_card_additive_units_residueField
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    1 ≤ Nat.card (Additive (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal))ˣ) := by
  rw [card_additive_units_residueField F v]
  have h2 := two_le_card_quotient_asIdeal F v
  omega

end ResidueFiniteness

section AbelianGroupTransfer

variable {A Q : Type*} [AddCommGroup A] [AddCommGroup Q]

/-- **Finite-Generation Transfer Across a Finite Cokernel**: given additive subgroups `H₁ ≤ H₂` of
an additive commutative group `A` and a homomorphism `φ : H₂ →+ Q` into a finite group `Q` with
`φ.ker = H₁.addSubgroupOf H₂`, `H₂` is finitely generated if and only if `H₁` is finitely
generated. -/
theorem addGroup_fg_iff_of_ker_eq_subgroupOf {H₁ H₂ : AddSubgroup A} (h : H₁ ≤ H₂)
    (φ : H₂ →+ Q) [Finite Q] (hker : φ.ker = H₁.addSubgroupOf H₂) :
    AddGroup.FG H₂ ↔ AddGroup.FG H₁ := by
  have hequiv : AddGroup.FG (H₁.addSubgroupOf H₂) ↔ AddGroup.FG H₁ :=
    isAddFG_congr (AddSubgroup.addSubgroupOfEquivOfLe h)
  rw [← hequiv]
  constructor
  · intro hH₂
    have hmod₂ : Module.Finite ℤ H₂ := Module.Finite.iff_addGroup_fg.mpr hH₂
    have hnoeth : IsNoetherian ℤ H₂ := isNoetherian_of_isNoetherianRing_of_finite ℤ H₂
    have hfg_sub : (H₁.addSubgroupOf H₂).toIntSubmodule.FG := IsNoetherian.noetherian _
    exact (AddGroup.fg_iff_addSubgroup_fg _).mpr
      ((Submodule.fg_iff_addSubgroup_fg _).mp hfg_sub)
  · intro hsub
    let f : H₂ →ₗ[ℤ] Q := φ.toIntLinearMap
    have hmap_fg : (Submodule.map f ⊤).FG := Submodule.FG.of_finite
    have hker_eq :
        (⊤ : Submodule ℤ H₂) ⊓ LinearMap.ker f = (H₁.addSubgroupOf H₂).toIntSubmodule := by
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_top, true_and, LinearMap.mem_ker]
      change φ x = 0 ↔ x ∈ H₁.addSubgroupOf H₂
      rw [← AddMonoidHom.mem_ker, hker]
    have hker_fg : ((⊤ : Submodule ℤ H₂) ⊓ LinearMap.ker f).FG := by
      rw [hker_eq, Submodule.fg_iff_addSubgroup_fg]
      exact (AddGroup.fg_iff_addSubgroup_fg _).mp hsub
    have htop_fg : (⊤ : Submodule ℤ H₂).FG :=
      Submodule.fg_of_fg_map_of_fg_inf_ker f hmap_fg hker_fg
    exact Module.Finite.iff_addGroup_fg.mp (Module.finite_def.mpr htop_fg)

/-- **Finiteness Transfer Across a Finite Cokernel**: given additive subgroups `H₁ ≤ H₂` of `A` and
a homomorphism `φ : H₂ →+ Q` into `[Finite Q]` with `φ.ker = H₁.addSubgroupOf H₂`, `H₂` is finite
if and only if `H₁` is finite. -/
theorem finite_iff_of_ker_eq_subgroupOf {H₁ H₂ : AddSubgroup A} (h : H₁ ≤ H₂)
    (φ : H₂ →+ Q) [Finite Q] (hker : φ.ker = H₁.addSubgroupOf H₂) :
    Finite H₂ ↔ Finite H₁ := by
  constructor
  · intro _
    exact Finite.of_equiv (H₁.addSubgroupOf H₂) (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv
  · intro _
    have hfin_sub : Finite (H₁.addSubgroupOf H₂) :=
      Finite.of_equiv H₁ (AddSubgroup.addSubgroupOfEquivOfLe h).symm.toEquiv
    have hfin_ker : Finite φ.ker := by
      rw [hker]
      exact hfin_sub
    have hfin_quot : Finite (H₂ ⧸ φ.ker) :=
      Finite.of_equiv φ.range (QuotientAddGroup.quotientKerEquivRange φ).symm.toEquiv
    exact Finite.of_equiv ((H₂ ⧸ φ.ker) × φ.ker)
      AddSubgroup.addGroupEquivQuotientProdAddSubgroup.symm

/-- **Exact Index-Order Formula**: given `H₁ ≤ H₂` in `A` and `φ : H₂ →+ Q` with
`φ.ker = H₁.addSubgroupOf H₂`, `Nat.card H₂ = Nat.card H₁ * Nat.card φ.range`. -/
theorem card_eq_mul_card_range_of_ker_eq_subgroupOf {H₁ H₂ : AddSubgroup A} (h : H₁ ≤ H₂)
    (φ : H₂ →+ Q) (hker : φ.ker = H₁.addSubgroupOf H₂) :
    Nat.card H₂ = Nat.card H₁ * Nat.card φ.range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv,
    hker, Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv, mul_comm]

/-- **Lagrange Divisibility Across a Quotient Homomorphism**: given `H₁ ≤ H₂` in `A` and
`φ : H₂ →+ Q` with `φ.ker = H₁.addSubgroupOf H₂`, `Nat.card H₂ ∣ Nat.card H₁ * Nat.card Q`. -/
theorem card_dvd_mul_of_ker_eq_subgroupOf {H₁ H₂ : AddSubgroup A} (h : H₁ ≤ H₂)
    (φ : H₂ →+ Q) (hker : φ.ker = H₁.addSubgroupOf H₂) :
    Nat.card H₂ ∣ Nat.card H₁ * Nat.card Q := by
  rw [card_eq_mul_card_range_of_ker_eq_subgroupOf h φ hker]
  exact Nat.mul_dvd_mul_left (Nat.card H₁) (AddSubgroup.card_addSubgroup_dvd_card φ.range)

end AbelianGroupTransfer

/-! ### Part 4: Concrete Rational Witness and Non-Euclidean Sharpness in `ℤ[√-5]` -/

section WitnessAndSharpness

open scoped TauCeti

/-- Concrete Euclidean decomposition `(5 : ℚ) = 1 * 3 + 2` on rational units. -/
theorem rat_five_eq_one_mul_three_add_two :
    ((Units.mk0 (5 : ℚ) (by norm_num) : ℚˣ) : ℚ) =
      ((1 : ℚˣ) : ℚ) * ((Units.mk0 (3 : ℚ) (by norm_num) : ℚˣ) : ℚ) +
        ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) := by
  norm_num

/-- Concrete Steinberg remainder identity in `TauCeti.MilnorKGroup ℚ 2` instantiated at
`5 = 1 * 3 + 2`: `{5, 3} = {5, 2} - {3, 2} + {5, -1}`. -/
theorem milnorSymbolTwo_rat_five_three :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
        (Units.mk0 (3 : ℚ) (by norm_num)) =
      TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
          (Units.mk0 (2 : ℚ) (by norm_num)) -
        TauCeti.milnorSymbolTwo ℚ (Units.mk0 (3 : ℚ) (by norm_num))
          (Units.mk0 (2 : ℚ) (by norm_num)) +
        TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num)) (-1) := by
  have h := milnorSymbolTwo_eq_of_eq_mul_add ℚ rat_five_eq_one_mul_three_add_two
  rw [milnorSymbolTwo_one_left ℚ (Units.mk0 (5 : ℚ) (by norm_num)),
    milnorSymbolTwo_one_left ℚ (Units.mk0 (2 : ℚ) (by norm_num))] at h
  simpa using h

/-- Non-triviality of the concrete witness symbol `{5, 3} ≠ 0` in `TauCeti.MilnorKGroup ℚ 2`,
detected by the `3`-adic tame residue homomorphism. -/
theorem milnorSymbolTwo_rat_five_three_ne_zero :
    TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
      (Units.mk0 (3 : ℚ) (by norm_num)) ≠ 0 := by
  intro h0
  have hp3 : Nat.Prime 3 := by decide
  let _ : Fact (Nat.Prime 3) := ⟨hp3⟩
  have h5_not_mem : (5 : ℤ) ∉ Ideal.span {((3 : ℕ) : ℤ)} := by
    rw [Ideal.mem_span_singleton]
    omega
  have hu5_isUnit :
      IsUnit (algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 5) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))
      (Ideal.span {((3 : ℕ) : ℤ)}) 5).mpr h5_not_mem
  set u5 : (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))ˣ := hu5_isUnit.unit
  have hu5_coe : (u5 : Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) =
      algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 5 :=
    hu5_isUnit.unit_spec
  have hu5_map :
      Units.map (algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ :
        Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}) →* ℚ) u5 =
      Units.mk0 (5 : ℚ) (by norm_num) := by
    ext
    change algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ (u5 : _) = (5 : ℚ)
    rw [hu5_coe]
    simp only [map_ofNat]
  set ϖ3 : Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}) :=
    algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ((3 : ℕ) : ℤ)
  have hϖ3_irr : Irreducible ϖ3 := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hπ3_rat :
      algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ ϖ3 = (3 : ℚ) := by
    change algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ((3 : ℕ) : ℤ)) = (3 : ℚ)
    rw [map_natCast, map_natCast]
    norm_num
  have hπ3_ne :
      algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ ϖ3 ≠ 0 := by
    rw [hπ3_rat]
    norm_num
  have hmk3 :
      Units.mk0 (algebraMap (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ ϖ3) hπ3_ne =
        Units.mk0 (3 : ℚ) (by norm_num) := by
    ext
    exact hπ3_rat
  have htame_zero :
      TauCeti.milnorKTameHom (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) ℚ
        (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (5 : ℚ) (by norm_num))
          (Units.mk0 (3 : ℚ) (by norm_num))) = 0 := by
    rw [h0, map_zero]
  rw [TauCeti.milnorKTameHom_milnorSymbolTwo, ← hu5_map, ← hmk3,
    TauCeti.tameSymbol_unit_irreducible _ ℚ u5 hϖ3_irr hπ3_ne, ofMul_eq_zero] at htame_zero
  have hres1 : IsLocalRing.residue (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 5) = 1 := by
    have hval := congrArg Units.val htame_zero
    simpa [hu5_coe] using hval
  have hmem_max :
      algebraMap ℤ (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) 4 ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)})) := by
    have h4 : (4 : ℤ) = 5 - 1 := by norm_num
    rw [h4, map_sub, map_one, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_one,
      hres1, sub_self]
  have h4_mem_P : (4 : ℤ) ∈ Ideal.span {((3 : ℕ) : ℤ)} :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime (Ideal.span {((3 : ℕ) : ℤ)}))
      (Ideal.span {((3 : ℕ) : ℤ)}) 4).mp hmem_max
  rw [Ideal.mem_span_singleton] at h4_mem_P
  omega

/-- Lower bound `(Zsqrtd.norm (⟨1, 1⟩ - q * 2)).natAbs ≥ 6` for every `q : Zsqrtd (-5)` in
`ℤ[√-5]`. -/
theorem six_le_norm_one_add_sqrtd_sub_mul_two (q : Zsqrtd (-5)) :
    6 ≤ (Zsqrtd.norm ((⟨1, 1⟩ : Zsqrtd (-5)) - q * 2)).natAbs := by
  have hnorm_eq : Zsqrtd.norm ((⟨1, 1⟩ : Zsqrtd (-5)) - q * 2) =
      (1 - 2 * q.re) ^ 2 + 5 * (1 - 2 * q.im) ^ 2 := by
    change ((⟨1, 1⟩ : Zsqrtd (-5)) - q * (⟨2, 0⟩ : Zsqrtd (-5))).norm = _
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  have hx_ne : 1 - 2 * q.re ≠ 0 := by omega
  have hy_ne : 1 - 2 * q.im ≠ 0 := by omega
  have hx_sq : 1 ≤ (1 - 2 * q.re) ^ 2 := by
    have habs : 1 ≤ |1 - 2 * q.re| := Int.one_le_abs hx_ne
    nlinarith [sq_abs (1 - 2 * q.re)]
  have hy_sq : 1 ≤ (1 - 2 * q.im) ^ 2 := by
    have habs : 1 ≤ |1 - 2 * q.im| := Int.one_le_abs hy_ne
    nlinarith [sq_abs (1 - 2 * q.im)]
  have hge6 : (6 : ℤ) ≤ Zsqrtd.norm ((⟨1, 1⟩ : Zsqrtd (-5)) - q * 2) := by
    linarith
  omega

/-- **Failure of `m = 1` Euclidean Norm Reduction in `ℤ[√-5]`**: for `α = 1 + √-5` and `β = 2`
(`|N(β)| = 4`), no quotient `q : Zsqrtd (-5)` satisfies `|N(α - q * β)| < |N(β)|`. -/
theorem not_exists_norm_sub_mul_lt_zsqrtd_neg_five :
    ¬ ∃ q : Zsqrtd (-5),
      (Zsqrtd.norm ((⟨1, 1⟩ : Zsqrtd (-5)) - q * 2)).natAbs <
        (Zsqrtd.norm (2 : Zsqrtd (-5))).natAbs := by
  rintro ⟨q, hq⟩
  have h6 := six_le_norm_one_add_sqrtd_sub_mul_two q
  have h4 : (Zsqrtd.norm (2 : Zsqrtd (-5))).natAbs = 4 := by decide
  omega

private lemma zsqrtd_neg_five_unit_eq_one_or_neg_one (u : (Zsqrtd (-5))ˣ) :
    (u : Zsqrtd (-5)) = 1 ∨ (u : Zsqrtd (-5)) = -1 := by
  have hmul : Zsqrtd.norm (u : Zsqrtd (-5)) * Zsqrtd.norm (↑u⁻¹ : Zsqrtd (-5)) = 1 := by
    rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
  have hnonneg_inv : 0 ≤ Zsqrtd.norm (↑u⁻¹ : Zsqrtd (-5)) := by
    simp only [Zsqrtd.norm]
    nlinarith [sq_nonneg (↑u⁻¹ : Zsqrtd (-5)).re, sq_nonneg (↑u⁻¹ : Zsqrtd (-5)).im]
  have hge1_inv : 1 ≤ Zsqrtd.norm (↑u⁻¹ : Zsqrtd (-5)) := by
    by_cases h0 : Zsqrtd.norm (↑u⁻¹ : Zsqrtd (-5)) = 0
    · rw [h0, mul_zero] at hmul
      omega
    · omega
  have hge0 : 0 ≤ Zsqrtd.norm (u : Zsqrtd (-5)) := by
    simp only [Zsqrtd.norm]
    nlinarith [sq_nonneg (u : Zsqrtd (-5)).re, sq_nonneg (u : Zsqrtd (-5)).im]
  have heq1 : Zsqrtd.norm (u : Zsqrtd (-5)) = 1 := by
    nlinarith [hmul, hge1_inv, hge0]
  have hu_norm : (u : Zsqrtd (-5)).re ^ 2 + 5 * (u : Zsqrtd (-5)).im ^ 2 = 1 := by
    calc
      (u : Zsqrtd (-5)).re ^ 2 + 5 * (u : Zsqrtd (-5)).im ^ 2
        = Zsqrtd.norm (u : Zsqrtd (-5)) := by
            simp only [Zsqrtd.norm]
            ring
      _ = 1 := heq1
  have him0 : (u : Zsqrtd (-5)).im = 0 := by
    nlinarith [sq_nonneg (u : Zsqrtd (-5)).re, sq_nonneg (u : Zsqrtd (-5)).im]
  rw [him0] at hu_norm
  have hre : (u : Zsqrtd (-5)).re = 1 ∨ (u : Zsqrtd (-5)).re = -1 := by
    rcases le_or_gt (u : Zsqrtd (-5)).re 0 with hle | hgt
    · right
      nlinarith
    · left
      nlinarith
  rcases hre with h1 | hm1
  · left
    ext
    · exact h1
    · exact him0
  · right
    ext
    · exact hm1
    · exact him0

private lemma nine_le_norm_two_sub_sqrtd_sub_mul (q : Zsqrtd (-5)) :
    (9 : ℤ) ≤ Zsqrtd.norm ((⟨2, -1⟩ : Zsqrtd (-5)) - q * ⟨2, 1⟩) := by
  set x : ℤ := q.re
  set y : ℤ := q.im
  have hnorm_eq : Zsqrtd.norm ((⟨2, -1⟩ : Zsqrtd (-5)) - q * ⟨2, 1⟩) =
      (2 - 2 * x + 5 * y) ^ 2 + 5 * (1 + x + 2 * y) ^ 2 := by
    change ((⟨2, -1⟩ : Zsqrtd (-5)) - (⟨x, y⟩ : Zsqrtd (-5)) * ⟨2, 1⟩).norm = _
    simp only [Zsqrtd.norm, Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_mul, Zsqrtd.im_mul]
    ring
  rw [hnorm_eq]
  set t : ℤ := 1 + x + 2 * y
  by_cases ht2 : 2 ≤ |t|
  · have ht_sq : 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
    nlinarith [sq_nonneg (2 - 2 * x + 5 * y)]
  · have ht_cases : t = -1 ∨ t = 0 ∨ t = 1 := by
      have habs : |t| < 2 := not_le.mp ht2
      rw [abs_lt] at habs
      omega
    have hrew : 2 - 2 * x + 5 * y = 4 - 2 * t + 9 * y := by
      simp only [t]
      ring
    rw [hrew]
    rcases ht_cases with ht | ht | ht
    · rw [ht]
      rcases le_or_gt y (-1) with hy | hy
      · nlinarith
      · nlinarith
    · rw [ht]
      rcases le_or_gt y (-1) with hy | hy
      · nlinarith
      · nlinarith
    · rw [ht]
      rcases le_or_gt y (-1) with hy | hy
      · nlinarith
      · nlinarith

/-- **Sharpness Against Unit Balancing at `m = 1` in `ℤ[√-5]`**: for the equal-norm pair
`α' = 2 - √-5` and `β' = 2 + √-5` (`|N(α')| = |N(β')| = 9`), EVERY pair of units
`ε_α, ε_β : (Zsqrtd (-5))ˣ` and EVERY `q : Zsqrtd (-5)` has
`9 ≤ |N(ε_α * α' - q * (ε_β * β'))|`, proving that `m > 1` in `exists_bounded_mult_norm_lt` cannot
be omitted even when `|N(α')| ≤ |N(β')|` and unit scaling is allowed. -/
theorem nine_le_norm_unit_balanced_zsqrtd_neg_five
    (ε_α ε_β : (Zsqrtd (-5))ˣ) (q : Zsqrtd (-5)) :
    9 ≤ (Zsqrtd.norm ((ε_α : Zsqrtd (-5)) * ⟨2, -1⟩ -
      q * ((ε_β : Zsqrtd (-5)) * ⟨2, 1⟩))).natAbs := by
  rcases zsqrtd_neg_five_unit_eq_one_or_neg_one ε_α with hα1 | hαm1
  · rw [hα1, one_mul, ← mul_assoc]
    have h9 := nine_le_norm_two_sub_sqrtd_sub_mul (q * (ε_β : Zsqrtd (-5)))
    omega
  · have hneg : (ε_α : Zsqrtd (-5)) * ⟨2, -1⟩ - q * ((ε_β : Zsqrtd (-5)) * ⟨2, 1⟩) =
        -((⟨2, -1⟩ : Zsqrtd (-5)) - (-q * (ε_β : Zsqrtd (-5))) * ⟨2, 1⟩) := by
      rw [hαm1]
      ring
    have hnorm_neg : Zsqrtd.norm
        (-((⟨2, -1⟩ : Zsqrtd (-5)) - (-q * (ε_β : Zsqrtd (-5))) * ⟨2, 1⟩)) =
        Zsqrtd.norm ((⟨2, -1⟩ : Zsqrtd (-5)) - (-q * (ε_β : Zsqrtd (-5))) * ⟨2, 1⟩) := by
      simp only [Zsqrtd.norm, Zsqrtd.re_neg, Zsqrtd.im_neg]
      ring
    rw [hneg, hnorm_neg]
    have h9 := nine_le_norm_two_sub_sqrtd_sub_mul (-q * (ε_β : Zsqrtd (-5)))
    omega

/-- **Multiplier `m = 2` Norm Reduction Witness in `ℤ[√-5]`**: with `m = 2`, the equal-norm pair
`α' = 2 - √-5`, `β' = 2 + √-5` (`|N| = 9`) admits `q = -√-5` and `r = -1` satisfying
`2 * α' = q * β' + r` and `2 * |N(r)| ≤ |N(β')|`. -/
theorem exists_mult_two_norm_lt_zsqrtd_neg_five :
    ∃ q r : Zsqrtd (-5),
      (2 : Zsqrtd (-5)) * ⟨2, -1⟩ = q * ⟨2, 1⟩ + r ∧
        2 * (Zsqrtd.norm r).natAbs ≤ (Zsqrtd.norm (⟨2, 1⟩ : Zsqrtd (-5))).natAbs := by
  refine ⟨⟨0, -1⟩, -1, ?_, ?_⟩
  · ext
    · decide
    · decide
  · decide

end WitnessAndSharpness

end PaperLib.NumberTheory.Iwasawa.TameKernelFinite.MinkowskiReduction
