module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.NumberTheory.NumberField.SUnits.Height
public import TauCeti.NumberTheory.NumberField.SUnits.Lattice
public import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Floor
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lattice Point Counting and `S`-Unit Shell Bounds

This file develops uniform lattice point-counting bounds in shifted balls for full `ℤ`-lattices,
simplex cone counting bounds in the `S`-unit logarithmic lattice
`TauCeti.NumberField.SUnit.unitLattice S`, shell-summation power bounds over `S`-units with
exponential archimedean excess decay, and two-regime global `t^{ε/2}` estimates.

## Main declarations

* `NumberField.AdelicTheta.SUnitDecay.finite_int_Icc_real`,
  `NumberField.AdelicTheta.SUnitDecay.ncard_int_Icc_real_le`: finiteness and explicit cardinality
  bound for integers inside a real closed interval.
* `NumberField.AdelicTheta.SUnitDecay.exists_ncard_lattice_inter_closedBall_le`: uniform polynomial
  bound in the radius `R` (independent of the shift `ξ`) on the number of points of a full
  `ℤ`-lattice in a shifted closed ball.
* `NumberField.AdelicTheta.SUnitDecay.finite_sUnit_torsion`,
  `NumberField.AdelicTheta.SUnitDecay.sUnitTorsionCard`,
  `NumberField.AdelicTheta.SUnitDecay.sUnitTorsionCard_pos`,
  `NumberField.AdelicTheta.SUnitDecay.finite_sUnit_logEmbedding_fiber`,
  `NumberField.AdelicTheta.SUnitDecay.ncard_sUnit_logEmbedding_fiber_le`: finiteness and uniform
  fiber bound for the `S`-unit logarithmic embedding.
* `NumberField.AdelicTheta.SUnitDecay.sUnitLogCone`,
  `NumberField.AdelicTheta.SUnitDecay.mem_sUnitLogCone_iff`,
  `NumberField.AdelicTheta.SUnitDecay.sUnitLogCone_eq_empty_of_sum_neg`,
  `NumberField.AdelicTheta.SUnitDecay.exists_ncard_sUnitLogCone_le`: `S`-unit logarithmic cone and
  its polynomial point count in the excess `(∑ w, U_inf w) + (∑ v, U_fin v)`.
* `NumberField.AdelicTheta.SUnitDecay.maxArchLogExcess`,
  `NumberField.AdelicTheta.SUnitDecay.maxArchLogExcess_nonneg`,
  `NumberField.AdelicTheta.SUnitDecay.le_add_maxArchLogExcess`,
  `NumberField.AdelicTheta.SUnitDecay.summable_pow_mul_exp_neg`,
  `NumberField.AdelicTheta.SUnitDecay.exists_tsum_sUnit_exp_decay_bounds`: maximal archimedean
  logarithmic excess and the master shell-summation bounds for `S`-unit sums with exponential decay.
* `NumberField.AdelicTheta.SUnitDecay.exists_poly_log_mul_rpow_le`,
  `NumberField.AdelicTheta.SUnitDecay.exists_exp_decay_mul_rpow_le`,
  `NumberField.AdelicTheta.SUnitDecay.exists_uniform_rpow_half_bound_of_log_and_exp`: small- and
  large-norm power-absorption inequalities yielding uniform `t^{ε/2}` bounds over `t > 0`.
-/

public section

noncomputable section

open Finset IsDedekindDomain Module NumberField NumberField.InfinitePlace TauCeti.NumberField.SUnit
open scoped Pointwise

namespace NumberField.AdelicTheta.SUnitDecay

/-! ### Shifted box and closed-ball lattice point counting -/

section LatticeBalls

/-- The set of integers lying in a real closed interval `[a, b]` is finite. -/
theorem finite_int_Icc_real (a b : ℝ) :
    {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}.Finite := by
  have hsub : {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} ⊆ (Finset.Icc ⌈a⌉ ⌊b⌋ : Set ℤ) :=
    fun _ hk ↦ Int.cast_mem_Icc_iff.mp hk
  exact (Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet.subset hsub

/-- The number of integers in `[a, b]` (for `a ≤ b`) is at most `b - a + 1`. -/
theorem ncard_int_Icc_real_le {a b : ℝ} (hab : a ≤ b) :
    ({k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}.ncard : ℝ) ≤ b - a + 1 := by
  have hsub : {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b} ⊆ (Finset.Icc ⌈a⌉ ⌊b⌋ : Set ℤ) :=
    fun _ hk ↦ Int.cast_mem_Icc_iff.mp hk
  have hncard : {k : ℤ | a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b}.ncard ≤ (Finset.Icc ⌈a⌉ ⌊b⌋).card := by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_le_ncard hsub (Finset.Icc ⌈a⌉ ⌊b⌋).finite_toSet
  have hfl : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hce : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  have hcard : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
    rw [Int.card_Icc]
    have htoNat : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) =
        ((max (⌊b⌋ + 1 - ⌈a⌉) 0 : ℤ) : ℝ) := by
      exact_mod_cast Int.ofNat_toNat (⌊b⌋ + 1 - ⌈a⌉)
    rw [← Int.cast_natCast, htoNat]
    push_cast
    exact max_le (by linarith [hfl, hce]) (by linarith [hab])
  exact (Nat.cast_le.mpr hncard).trans hcard

private lemma prod_ncard_int_Icc_real_le {ι : Type*} [Fintype ι] (c : ι → ℝ) {r : ℝ}
    (hr : 0 ≤ r) :
    ((Set.pi Set.univ (fun i : ι ↦
        {k : ℤ | c i - r ≤ (k : ℝ) ∧ (k : ℝ) ≤ c i + r})).ncard : ℝ) ≤
      (2 * r + 1) ^ Fintype.card ι := by
  let s : ι → Set ℤ := fun i ↦ {k : ℤ | c i - r ≤ (k : ℝ) ∧ (k : ℝ) ≤ c i + r}
  have hsfin : ∀ i, (s i).Finite := fun i ↦ finite_int_Icc_real _ _
  have hpi_fin : (Set.pi Set.univ s).Finite := Set.Finite.pi hsfin
  have hencard : (Set.pi Set.univ s).encard = ∏ i : ι, (s i).encard :=
    Set.encard_pi_eq_prod_encard
  rw [← hpi_fin.cast_ncard_eq] at hencard
  have hprod_cast : (∏ i : ι, (s i).encard) = ((∏ i : ι, (s i).ncard : ℕ) : ℕ∞) := by
    rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ (hsfin i).cast_ncard_eq.symm
  rw [hprod_cast, Nat.cast_inj] at hencard
  have hcast : ((Set.pi Set.univ s).ncard : ℝ) = ∏ i : ι, ((s i).ncard : ℝ) := by
    rw [hencard, Nat.cast_prod]
  rw [hcast]
  calc
    ∏ i : ι, ((s i).ncard : ℝ)
        ≤ ∏ _i : ι, (2 * r + 1) := by
      refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) (fun i _ ↦ ?_)
      have h := ncard_int_Icc_real_le (show c i - r ≤ c i + r by linarith)
      linarith
    _ = (2 * r + 1) ^ Fintype.card ι := by
      rw [Finset.prod_const, Finset.card_univ]

/-- **Uniform shifted-ball lattice point counting.** For any full `ℤ`-lattice `L` in a
finite-dimensional real normed space `E`, there is a constant `C ≥ 0` depending only on `E` and `L`
such that for every center `ξ : E` and radius `R ≥ 0`, `L ∩ closedBall ξ R` is finite of
cardinality at most `C * (1 + R) ^ dim E`. -/
theorem exists_ncard_lattice_inter_closedBall_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ C ≥ (0 : ℝ), ∀ (ξ : E) (R : ℝ), 0 ≤ R →
      ((L : Set E) ∩ Metric.closedBall ξ R).Finite ∧
        (((L : Set E) ∩ Metric.closedBall ξ R).ncard : ℝ) ≤
          C * (1 + R) ^ (Module.finrank ℝ E) := by
  classical
  have hfin : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have hfree : Module.Free ℤ L := ZLattice.module_free ℝ L
  let b₀ := Module.Free.chooseBasis ℤ L
  let b := b₀.ofZLatticeBasis ℝ L
  let φ : E →L[ℝ] (Module.Free.ChooseBasisIndex ℤ L → ℝ) := b.equivFunL.toContinuousLinearMap
  let M : ℝ := ‖φ‖
  have hM : 0 ≤ M := norm_nonneg φ
  let A : ℝ := max (2 * M) 1
  have hA_nonneg : 0 ≤ A := le_trans zero_le_one (le_max_right _ _)
  let d : ℕ := Module.finrank ℝ E
  have hcard_eq : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = d := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L]
  refine ⟨A ^ d, pow_nonneg hA_nonneg d, fun ξ R hR ↦ ?_⟩
  let box : Set (Module.Free.ChooseBasisIndex ℤ L → ℤ) :=
    Set.pi Set.univ fun i ↦
      {k : ℤ | b.repr ξ i - M * R ≤ (k : ℝ) ∧ (k : ℝ) ≤ b.repr ξ i + M * R}
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ finite_int_Icc_real _ _
  let coeff : E → (Module.Free.ChooseBasisIndex ℤ L → ℤ) := fun x i ↦
    if hx : x ∈ L then b₀.repr ⟨x, hx⟩ i else 0
  have hmaps : Set.MapsTo coeff ((L : Set E) ∩ Metric.closedBall ξ R) box := by
    intro x hx
    rcases hx with ⟨hxL, hxball⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hxball
    have hnorm : ‖φ (x - ξ)‖ ≤ M * R := (φ.le_opNorm (x - ξ)).trans
      (mul_le_mul_of_nonneg_left hxball hM)
    intro i _
    have hcoord : |b.repr x i - b.repr ξ i| ≤ M * R := by
      have hsub : b.repr x i - b.repr ξ i = (φ (x - ξ)) i := by
        have hφx : φ (x - ξ) = b.equivFun (x - ξ) := rfl
        rw [hφx, b.equivFun_apply, map_sub, Finsupp.coe_sub, Pi.sub_apply]
      rw [hsub, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (φ (x - ξ)) i).trans hnorm
    have hcrepr : (coeff x i : ℝ) = b.repr x i := by
      have hxL' : x ∈ L := hxL
      have hif : coeff x i = b₀.repr ⟨x, hxL'⟩ i := by
        simp only [coeff, hxL', ↓reduceDIte]
      rw [hif]
      exact (b₀.ofZLatticeBasis_repr_apply ℝ L ⟨x, hxL'⟩ i).symm
    change b.repr ξ i - M * R ≤ (coeff x i : ℝ) ∧ (coeff x i : ℝ) ≤ b.repr ξ i + M * R
    rw [hcrepr]
    rcases abs_le.mp hcoord with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn coeff ((L : Set E) ∩ Metric.closedBall ξ R) := by
    intro x hx y hy hxy
    have hxL : x ∈ L := hx.1
    have hyL : y ∈ L := hy.1
    have hrepr : b₀.repr ⟨x, hxL⟩ = b₀.repr ⟨y, hyL⟩ := by
      ext i
      have hi := congrFun hxy i
      simpa only [coeff, hxL, hyL, ↓reduceDIte] using hi
    exact congrArg Subtype.val (b₀.repr.injective hrepr)
  have hset_fin : ((L : Set E) ∩ Metric.closedBall ξ R).Finite :=
    hbox_fin.of_injOn hmaps hinj
  refine ⟨hset_fin, ?_⟩
  have hncard_le : ((L : Set E) ∩ Metric.closedBall ξ R).ncard ≤ box.ncard :=
    Set.ncard_le_ncard_of_injOn coeff hmaps hinj hbox_fin
  have hncard_real : (((L : Set E) ∩ Metric.closedBall ξ R).ncard : ℝ) ≤ (box.ncard : ℝ) :=
    Nat.cast_le.mpr hncard_le
  have hbox_bound : (box.ncard : ℝ) ≤ (2 * (M * R) + 1) ^ d := by
    have h := prod_ncard_int_Icc_real_le (fun i ↦ b.repr ξ i) (mul_nonneg hM hR)
    simpa only [box, hcard_eq] using h
  have hbase : 2 * (M * R) + 1 ≤ A * (1 + R) := by
    have h2M : 2 * M ≤ A := le_max_left _ _
    have h1 : 1 ≤ A := le_max_right _ _
    nlinarith [hR]
  have hpow : (2 * (M * R) + 1) ^ d ≤ (A * (1 + R)) ^ d :=
    pow_le_pow_left₀ (by positivity) hbase d
  calc
    (((L : Set E) ∩ Metric.closedBall ξ R).ncard : ℝ)
        ≤ (box.ncard : ℝ) := hncard_real
    _ ≤ (2 * (M * R) + 1) ^ d := hbox_bound
    _ ≤ (A * (1 + R)) ^ d := hpow
    _ = A ^ d * (1 + R) ^ d := mul_pow A (1 + R) d

end LatticeBalls

/-! ### Simplex lattice point counting in the `S`-unit logarithmic lattice -/

section SUnitCone

variable {F : Type*} [Field F] [NumberField F]

/-- The torsion subgroup of the `S`-units of a number field is finite. -/
theorem finite_sUnit_torsion (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ((CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
      Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F))).Finite := by
  have hnorth : {x : F | Height.logHeight₁ x ≤ 0}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le (K := F) 0
  let ι : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → F := fun u ↦ ((u : Fˣ) : F)
  have hinj : Function.Injective ι := Units.val_injective.comp Subtype.val_injective
  have hsub : (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
      Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) ⊆
      ι ⁻¹' {x : F | Height.logHeight₁ x ≤ 0} := by
    intro u hu
    change Height.logHeight₁ (ι u) ≤ 0
    exact ((TauCeti.NumberField.SUnit.logHeight₁_eq_zero_iff u).mpr hu).le
  exact (hnorth.preimage hinj.injOn).subset hsub

variable (F) in
/-- The number of roots of unity in the `S`-unit group of `F`. -/
def sUnitTorsionCard (S : Finset (HeightOneSpectrum (𝓞 F))) : ℕ :=
  Nat.card (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F))

/-- `sUnitTorsionCard F S` is strictly positive. -/
theorem sUnitTorsionCard_pos (S : Finset (HeightOneSpectrum (𝓞 F))) :
    0 < sUnitTorsionCard F S := by
  have : Finite (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) :=
    (finite_sUnit_torsion S).to_subtype
  exact Nat.card_pos

private lemma sUnit_fiber_mapsTo_torsion (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : logSpace S)
    {u₀ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F}
    (hu₀ : logEmbedding S (Additive.ofMul u₀) = y) :
    Set.MapsTo (fun u ↦ u * u₀⁻¹)
      {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
        logEmbedding S (Additive.ofMul u) = y}
      (CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
        Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) := by
  intro u hu
  change u * u₀⁻¹ ∈ CommGroup.torsion ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)
  rw [← logEmbedding_eq_zero_iff S]
  have hdiff : logEmbedding S (Additive.ofMul (u * u₀⁻¹)) =
      logEmbedding S (Additive.ofMul u) - logEmbedding S (Additive.ofMul u₀) := by
    rw [ofMul_mul, map_add, ofMul_inv, map_neg, sub_eq_add_neg]
  rw [hdiff, hu, hu₀, sub_self]

/-- Every fiber of `logEmbedding S` on `O_{F,S}ˣ` is finite. -/
theorem finite_sUnit_logEmbedding_fiber (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : logSpace S) :
    {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul u) = y}.Finite := by
  by_cases hne : {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul u) = y}.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    exact (finite_sUnit_torsion S).of_injOn (sUnit_fiber_mapsTo_torsion S y hu₀)
      (fun _ _ _ _ h ↦ mul_right_cancel h)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Every fiber of `logEmbedding S` on `O_{F,S}ˣ` has cardinality at most
`sUnitTorsionCard F S`. -/
theorem ncard_sUnit_logEmbedding_fiber_le (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : logSpace S) :
    {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul u) = y}.ncard ≤ sUnitTorsionCard F S := by
  by_cases hne : {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
      logEmbedding S (Additive.ofMul u) = y}.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hncard := Set.ncard_le_ncard_of_injOn (fun u ↦ u * u₀⁻¹)
      (sUnit_fiber_mapsTo_torsion S y hu₀) (fun _ _ _ _ h ↦ mul_right_cancel h)
      (finite_sUnit_torsion S)
    simpa only [sUnitTorsionCard, SetLike.coe_sort_coe, ← Nat.card_coe_set_eq] using hncard
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Set.ncard_empty]
    exact Nat.zero_le _

variable (F) in
/-- The `S`-unit logarithmic cone associated with archimedean upper bounds `U_inf` and
finite-place upper bounds `U_fin` on `S`. -/
def sUnitLogCone (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U_inf : InfinitePlace F → ℝ) (U_fin : S → ℝ) :
    Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
  {u | (∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) ≤ U_inf w) ∧
    (∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin v)}

@[simp]
theorem mem_sUnitLogCone_iff {S : Finset (HeightOneSpectrum (𝓞 F))}
    {U_inf : InfinitePlace F → ℝ} {U_fin : S → ℝ}
    {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F} :
    u ∈ sUnitLogCone F S U_inf U_fin ↔
      (∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) ≤ U_inf w) ∧
        (∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin v) :=
  Iff.rfl

/-- By the `S`-unit product formula, `sUnitLogCone F S U_inf U_fin` is empty whenever the total
bound sum is negative. -/
theorem sUnitLogCone_eq_empty_of_sum_neg {S : Finset (HeightOneSpectrum (𝓞 F))}
    {U_inf : InfinitePlace F → ℝ} {U_fin : S → ℝ}
    (hneg : (∑ w : InfinitePlace F, U_inf w) + (∑ v : S, U_fin v) < 0) :
    sUnitLogCone F S U_inf U_fin = ∅ := by
  ext u
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hu
  rw [mem_sUnitLogCone_iff] at hu
  have hsum_inf : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) ≤
      ∑ w : InfinitePlace F, U_inf w :=
    Finset.sum_le_sum fun w _ ↦ hu.1 w
  have hsum_fin : ∑ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ ∑ v : S, U_fin v :=
    Finset.sum_le_sum fun v _ ↦ hu.2 v
  have hprod := sum_mult_mul_log_add_sum_log_finitePlace S u
  linarith

private lemma finite_and_ncard_le_of_finite_fibers {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (hf : Set.MapsTo f s t) (ht : t.Finite) (k : ℕ)
    (hfib : ∀ y ∈ t, (s ∩ f ⁻¹' {y}).Finite ∧ (s ∩ f ⁻¹' {y}).ncard ≤ k) :
    s.Finite ∧ s.ncard ≤ t.ncard * k := by
  classical
  have hs_sub : s ⊆ ⋃ y ∈ t, (s ∩ f ⁻¹' {y}) := fun _ hx ↦ Set.mem_biUnion (hf hx) ⟨hx, rfl⟩
  have hs_fin : s.Finite := (ht.biUnion fun y hy ↦ (hfib y hy).1).subset hs_sub
  refine ⟨hs_fin, ?_⟩
  let s' : Finset α := hs_fin.toFinset
  let t' : Finset β := ht.toFinset
  have hmaps' : (s' : Set α).MapsTo f (t' : Set β) := by
    intro x hx
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx ⊢
    exact hf hx
  have hcard_eq : s'.card = ∑ y ∈ t', #{x ∈ s' | f x = y} :=
    Finset.card_eq_sum_card_fiberwise hmaps'
  have hle_sum : ∑ y ∈ t', #{x ∈ s' | f x = y} ≤ ∑ _y ∈ t', k := by
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have hy_t : y ∈ t := (Set.Finite.mem_toFinset ht).mp hy
    have hset : (({x ∈ s' | f x = y} : Finset α) : Set α) = s ∩ f ⁻¹' {y} := by
      ext x
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, s']
    have hcard_fib : #{x ∈ s' | f x = y} = (s ∩ f ⁻¹' {y}).ncard := by
      rw [← Set.ncard_coe_finset, hset]
    rw [hcard_fib]
    exact (hfib y hy_t).2
  have hsum_const : ∑ _y ∈ t', k = t'.card * k := by
    rw [Finset.sum_const, smul_eq_mul]
  rw [Set.ncard_eq_toFinset_card s hs_fin, Set.ncard_eq_toFinset_card t ht]
  exact hcard_eq.trans_le (hle_sum.trans_eq hsum_const)

/-- **Simplex lattice-point count in the `S`-unit logarithmic lattice.** There exists a constant
`C ≥ 0` depending only on `F` and `S` such that for all upper-bound vectors `U_inf` and `U_fin`,
`sUnitLogCone F S U_inf U_fin` is finite with cardinality at most
`C * (1 + max 0 ((∑ w, U_inf w) + (∑ v, U_fin v))) ^ (rank F + #S)`. -/
theorem exists_ncard_sUnitLogCone_le (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ C ≥ (0 : ℝ), ∀ (U_inf : InfinitePlace F → ℝ) (U_fin : S → ℝ),
      (sUnitLogCone F S U_inf U_fin).Finite ∧
        ((sUnitLogCone F S U_inf U_fin).ncard : ℝ) ≤
          C * (1 + max 0 ((∑ w : InfinitePlace F, U_inf w) + (∑ v : S, U_fin v))) ^
            (NumberField.Units.rank F + #S) := by
  classical
  obtain ⟨C₀, hC₀_nonneg, hlat⟩ := exists_ncard_lattice_inter_closedBall_le (unitLattice S)
  have hfinrank : Module.finrank ℝ (logSpace S) = NumberField.Units.rank F + #S :=
    TauCeti.NumberField.SUnit.finrank_logSpace S
  let C : ℝ := (sUnitTorsionCard F S : ℝ) * C₀
  refine ⟨C, mul_nonneg (Nat.cast_nonneg _) hC₀_nonneg, fun U_inf U_fin ↦ ?_⟩
  let Δ : ℝ := (∑ w : InfinitePlace F, U_inf w) + (∑ v : S, U_fin v)
  by_cases hΔ : Δ < 0
  · rw [sUnitLogCone_eq_empty_of_sum_neg hΔ]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    positivity
  · have hΔ_nonneg : 0 ≤ Δ := not_lt.mp hΔ
    let ξ : logSpace S := Sum.elim (fun w ↦ U_inf w.1) (fun v ↦ U_fin v)
    let ballSet : Set (logSpace S) := (unitLattice S : Set (logSpace S)) ∩ Metric.closedBall ξ Δ
    obtain ⟨hball_fin, hball_card⟩ := hlat ξ Δ hΔ_nonneg
    rw [hfinrank] at hball_card
    have hmaps : Set.MapsTo (fun u ↦ logEmbedding S (Additive.ofMul u))
        (sUnitLogCone F S U_inf U_fin) ballSet := by
      intro u hu
      refine ⟨logEmbedding_mem_unitLattice S (Additive.ofMul u), ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hΔ_nonneg).mpr fun i ↦ ?_
      have hprod := sum_mult_mul_log_add_sum_log_finitePlace S u
      have hdiff_sum :
          (∑ w : InfinitePlace F, (U_inf w - (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)))) +
            ∑ v : S, (U_fin v - Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F))) = Δ := by
        simp only [Δ, Finset.sum_sub_distrib]
        linarith
      have hinf_nonneg : ∀ w : InfinitePlace F,
          0 ≤ U_inf w - (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) :=
        fun w ↦ sub_nonneg.mpr (hu.1 w)
      have hfin_nonneg : ∀ v : S,
          0 ≤ U_fin v - Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) :=
        fun v ↦ sub_nonneg.mpr (hu.2 v)
      have hsum_inf_nonneg :
          0 ≤ ∑ w : InfinitePlace F, (U_inf w - (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F))) :=
        Finset.sum_nonneg fun w _ ↦ hinf_nonneg w
      have hsum_fin_nonneg :
          0 ≤ ∑ v : S, (U_fin v - Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F))) :=
        Finset.sum_nonneg fun v _ ↦ hfin_nonneg v
      rw [Pi.sub_apply, Real.norm_eq_abs]
      cases i with
      | inl w =>
        have h1 : logEmbedding S (Additive.ofMul u) (Sum.inl w) =
            (w.1.mult : ℝ) * Real.log (w.1 ((u : Fˣ) : F)) := logEmbedding_apply_inl S u w
        have h2 : ξ (Sum.inl w) = U_inf w.1 := Sum.elim_inl _ _ w
        change |logEmbedding S (Additive.ofMul u) (Sum.inl w) - ξ (Sum.inl w)| ≤ Δ
        rw [h1, h2]
        have hle_sum : U_inf w.1 - (w.1.mult : ℝ) * Real.log (w.1 ((u : Fˣ) : F)) ≤
            ∑ w' : InfinitePlace F,
              (U_inf w' - (w'.mult : ℝ) * Real.log (w' ((u : Fˣ) : F))) :=
          Finset.single_le_sum (fun w' _ ↦ hinf_nonneg w') (Finset.mem_univ w.1)
        rw [abs_le]
        exact ⟨by linarith [hinf_nonneg w.1, hΔ_nonneg], by linarith [hinf_nonneg w.1]⟩
      | inr v =>
        have h1 : logEmbedding S (Additive.ofMul u) (Sum.inr v) =
            Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) := logEmbedding_apply_inr S u v
        have h2 : ξ (Sum.inr v) = U_fin v := Sum.elim_inr _ _ v
        change |logEmbedding S (Additive.ofMul u) (Sum.inr v) - ξ (Sum.inr v)| ≤ Δ
        rw [h1, h2]
        have hle_sum : U_fin v - Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤
            ∑ v' : S, (U_fin v' - Real.log (FinitePlace.mk v'.1 ((u : Fˣ) : F))) :=
          Finset.single_le_sum (fun v' _ ↦ hfin_nonneg v') (Finset.mem_univ v)
        rw [abs_le]
        exact ⟨by linarith [hfin_nonneg v, hΔ_nonneg], by linarith [hfin_nonneg v]⟩
    have hfib : ∀ y ∈ ballSet,
        (sUnitLogCone F S U_inf U_fin ∩
          (fun u ↦ logEmbedding S (Additive.ofMul u)) ⁻¹' {y}).Finite ∧
        (sUnitLogCone F S U_inf U_fin ∩
          (fun u ↦ logEmbedding S (Additive.ofMul u)) ⁻¹' {y}).ncard ≤ sUnitTorsionCard F S := by
      intro y _
      have hfull_fin := finite_sUnit_logEmbedding_fiber S y
      have hsub : sUnitLogCone F S U_inf U_fin ∩
          (fun u ↦ logEmbedding S (Additive.ofMul u)) ⁻¹' {y} ⊆
          {u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F |
            logEmbedding S (Additive.ofMul u) = y} := Set.inter_subset_right
      exact ⟨hfull_fin.subset hsub,
        (Set.ncard_le_ncard hsub hfull_fin).trans (ncard_sUnit_logEmbedding_fiber_le S y)⟩
    obtain ⟨hcone_fin, hcone_card⟩ :=
      finite_and_ncard_le_of_finite_fibers (fun u ↦ logEmbedding S (Additive.ofMul u))
        hmaps hball_fin (sUnitTorsionCard F S) hfib
    refine ⟨hcone_fin, ?_⟩
    have hcast : ((sUnitLogCone F S U_inf U_fin).ncard : ℝ) ≤
        (ballSet.ncard : ℝ) * (sUnitTorsionCard F S : ℝ) := by
      exact_mod_cast hcone_card
    calc
      ((sUnitLogCone F S U_inf U_fin).ncard : ℝ)
          ≤ (ballSet.ncard : ℝ) * (sUnitTorsionCard F S : ℝ) := hcast
      _ ≤ (C₀ * (1 + Δ) ^ (NumberField.Units.rank F + #S)) * (sUnitTorsionCard F S : ℝ) :=
        mul_le_mul_of_nonneg_right hball_card (Nat.cast_nonneg _)
      _ = C * (1 + max 0 Δ) ^ (NumberField.Units.rank F + #S) := by
        rw [max_eq_right hΔ_nonneg]
        simp only [C]
        ring

end SUnitCone

/-! ### Shell summation and master `S`-unit series bounds -/

section ShellSummation

variable {F : Type*} [Field F] [NumberField F]

/-- The maximal archimedean logarithmic excess of an `S`-unit `u` relative to threshold vector
`L_inf : InfinitePlace F → ℝ`. -/
def maxArchLogExcess {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty
    (fun w : InfinitePlace F ↦ (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) - L_inf w))

/-- Definitional expansion of `maxArchLogExcess`. -/
theorem maxArchLogExcess_def {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    maxArchLogExcess L_inf u =
      max 0 (Finset.univ.sup' Finset.univ_nonempty
        (fun w : InfinitePlace F ↦ (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) - L_inf w)) :=
  (rfl)

/-- `maxArchLogExcess L_inf u` is always nonnegative. -/
theorem maxArchLogExcess_nonneg {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    0 ≤ maxArchLogExcess L_inf u :=
  le_max_left _ _

/-- Every weighted archimedean logarithm of `u` is bounded above by `L_inf w` plus
`maxArchLogExcess L_inf u`. -/
theorem le_add_maxArchLogExcess {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ) (u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (w : InfinitePlace F) :
    (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) ≤ L_inf w + maxArchLogExcess L_inf u := by
  have hsup : (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) - L_inf w ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun w' : InfinitePlace F ↦ (w'.mult : ℝ) * Real.log (w' ((u : Fˣ) : F)) - L_inf w') :=
    Finset.le_sup'
      (fun w' : InfinitePlace F ↦ (w'.mult : ℝ) * Real.log (w' ((u : Fˣ) : F)) - L_inf w')
      (Finset.mem_univ w)
  have hle : (w.mult : ℝ) * Real.log (w ((u : Fˣ) : F)) - L_inf w ≤ maxArchLogExcess L_inf u :=
    hsup.trans (le_max_right _ _)
  linarith

/-- For every `r : ℕ` and `α > 0`, the series `∑' k : ℕ, (1 + k) ^ r * exp (-α * k)` converges. -/
theorem summable_pow_mul_exp_neg (r : ℕ) {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))) := by
  have hsum : ∀ j : ℕ, j ≤ r →
      Summable (fun k : ℕ ↦ (r.choose j : ℝ) * ((k : ℝ) ^ j * Real.exp (-α * (k : ℝ)))) :=
    fun j _ ↦ Summable.mul_left (r.choose j : ℝ) (Real.summable_pow_mul_exp_neg_nat_mul j hα)
  have hfin : Summable (fun k : ℕ ↦ ∑ j ∈ Finset.range (r + 1),
      (r.choose j : ℝ) * ((k : ℝ) ^ j * Real.exp (-α * (k : ℝ)))) :=
    summable_sum fun j hj ↦ hsum j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine hfin.congr fun k ↦ ?_
  have hbin : (1 + (k : ℝ)) ^ r = ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * (k : ℝ) ^ j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_comm]
  rw [hbin, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma sUnit_shell_partition {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ) :
    ∀ u : (S : Set (HeightOneSpectrum (𝓞 F))).unit F,
      ∃! k : ℕ, u ∈ {u | ⌊maxArchLogExcess L_inf u⌋₊ = k} :=
  fun u ↦ ⟨⌊maxArchLogExcess L_inf u⌋₊, rfl, fun _ hk ↦ hk.symm⟩

private lemma shell_tsum_eq_active_tsum {S : Finset (HeightOneSpectrum (𝓞 F))}
    (L_inf : InfinitePlace F → ℝ)
    (a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ) (k : ℕ) :
    let shell : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
      {u | ⌊maxArchLogExcess L_inf u⌋₊ = k}
    let active : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
      shell ∩ Function.support a
    (Summable (fun u : shell ↦ a u) ↔ Summable (fun u : active ↦ a u)) ∧
      ∑' u : shell, a u = ∑' u : active, a u := by
  intro shell active
  let inc : active → shell := Set.inclusion Set.inter_subset_left
  have hinj : Function.Injective inc := Set.inclusion_injective _
  have hsupp_zero : ∀ u : shell, u ∉ Set.range inc → a u = 0 := by
    intro u hu
    by_contra hne
    exact hu ⟨⟨u.1, ⟨u.2, hne⟩⟩, Subtype.ext rfl⟩
  have hsupp_sub : Function.support (fun u : shell ↦ a u) ⊆ Set.range inc := by
    intro u hu
    exact ⟨⟨u.1, ⟨u.2, hu⟩⟩, Subtype.ext rfl⟩
  exact ⟨(hinj.summable_iff hsupp_zero).symm, (hinj.tsum_eq hsupp_sub).symm⟩

private lemma active_tsum_le_ncard_mul {S : Finset (HeightOneSpectrum (𝓞 F))}
    (a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ)
    (s : Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F)) (hs : s.Finite)
    {M : ℝ} (hbound : ∀ u ∈ s, a u ≤ M) :
    Summable (fun u : s ↦ a u) ∧ ∑' u : s, a u ≤ (s.ncard : ℝ) * M := by
  classical
  let _ : Fintype s := hs.fintype
  refine ⟨Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  have hsum_le : ∑ u : s, a u ≤ ∑ _u : s, M := Finset.sum_le_sum fun u _ ↦ hbound u.1 u.2
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  have hcard_nat : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hcard : (Fintype.card s : ℝ) = (s.ncard : ℝ) := congrArg Nat.cast hcard_nat
  simpa only [hcard] using hsum_le

/-- **Master `S`-unit shell-summation theorem.** For any `α > 0`, there is `C ≥ 0` depending
only on `F`, `S`, and `α` such that every nonnegative function `a` on `O_{F,S}ˣ` supported in the
finite-place cone `U_fin` and decaying exponentially in `maxArchLogExcess L_inf` with rate `α`
and amplitude `K ≥ 0` is summable and satisfies both the polynomial excess bound (for all `D`) and
the exponential saving bound when `D = (∑ w, L_inf w) + (∑ v, U_fin v) ≤ 0`. -/
theorem exists_tsum_sUnit_exp_decay_bounds (S : Finset (HeightOneSpectrum (𝓞 F)))
    {α : ℝ} (hα : 0 < α) :
    ∃ C ≥ (0 : ℝ), ∀ (L_inf : InfinitePlace F → ℝ) (U_fin : S → ℝ) (K : ℝ)
      (a : (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ℝ),
      0 ≤ K →
      (∀ u, 0 ≤ a u) →
      (∀ u, a u ≠ 0 → ∀ v : S, Real.log (FinitePlace.mk v.1 ((u : Fˣ) : F)) ≤ U_fin v) →
      (∀ u, a u ≤ K * Real.exp (-α * maxArchLogExcess L_inf u)) →
      let D : ℝ := (∑ w : InfinitePlace F, L_inf w) + (∑ v : S, U_fin v)
      Summable a ∧
        (∑' u, a u ≤ C * K * (1 + max 0 D) ^ (NumberField.Units.rank F + #S)) ∧
        (D ≤ 0 →
          ∑' u, a u ≤ C * K * Real.exp ((α / (2 * (Fintype.card (InfinitePlace F) : ℝ))) * D)) := by
  classical
  obtain ⟨C₀, hC₀_nonneg, hcone_bound⟩ := exists_ncard_sUnitLogCone_le (F := F) S
  let r : ℕ := NumberField.Units.rank F + #S
  let nInf : ℕ := Fintype.card (InfinitePlace F)
  have hnInf_pos : (0 : ℝ) < (nInf : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let S₁ : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))
  let S₂ : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) ^ r * Real.exp (-(α / 2) * (k : ℝ))
  have hsumm₁ : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))) :=
    summable_pow_mul_exp_neg r hα
  have hsumm₂ : Summable (fun k : ℕ ↦ (1 + (k : ℝ)) ^ r * Real.exp (-(α / 2) * (k : ℝ))) :=
    summable_pow_mul_exp_neg r (half_pos hα)
  have hS₁_nonneg : 0 ≤ S₁ := tsum_nonneg fun k ↦ by positivity
  have hS₂_nonneg : 0 ≤ S₂ := tsum_nonneg fun k ↦ by positivity
  let C : ℝ := C₀ * (2 * (1 + (nInf : ℝ))) ^ r * max S₁ (Real.exp α * S₂)
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun L_inf U_fin K a hK hnonneg hsupp hdecay ↦ ?_⟩
  intro D
  let shell : ℕ → Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    fun k ↦ {u | ⌊maxArchLogExcess L_inf u⌋₊ = k}
  let active : ℕ → Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    fun k ↦ shell k ∩ Function.support a
  let cone : ℕ → Set ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    fun k ↦ sUnitLogCone F S (fun w ↦ L_inf w + ((k : ℝ) + 1)) U_fin
  have hactive_sub : ∀ k : ℕ, active k ⊆ cone k := by
    intro k u hu
    rcases hu with ⟨hk, ha_ne⟩
    refine ⟨fun w ↦ ?_, hsupp u ha_ne⟩
    have hlt : maxArchLogExcess L_inf u < (k : ℝ) + 1 := by
      have hfloor := Nat.lt_floor_add_one (maxArchLogExcess L_inf u)
      have hkeq : ⌊maxArchLogExcess L_inf u⌋₊ = k := hk
      rwa [hkeq] at hfloor
    exact (le_add_maxArchLogExcess L_inf u w).trans (by linarith)
  have hcone_fin : ∀ k : ℕ, (cone k).Finite := fun k ↦ (hcone_bound _ _).1
  have hact_fin : ∀ k : ℕ, (active k).Finite := fun k ↦ (hcone_fin k).subset (hactive_sub k)
  have hshell_summ : ∀ k : ℕ, Summable (fun u : shell k ↦ a u) := by
    intro k
    have hts := (shell_tsum_eq_active_tsum L_inf a k).1
    let _ : Fintype (active k) := (hact_fin k).fintype
    exact hts.mpr Summable.of_finite
  have hshell_bound : ∀ k : ℕ,
      ∑' u : shell k, a u ≤
        C₀ * K * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r * Real.exp (-α * (k : ℝ)) := by
    intro k
    rw [(shell_tsum_eq_active_tsum L_inf a k).2]
    have hact_point : ∀ u ∈ active k, a u ≤ K * Real.exp (-α * (k : ℝ)) := by
      intro u hu
      have hk_le : (k : ℝ) ≤ maxArchLogExcess L_inf u := by
        have hfl := Nat.floor_le (maxArchLogExcess_nonneg L_inf u)
        have hkeq : ⌊maxArchLogExcess L_inf u⌋₊ = k := hu.1
        rwa [hkeq] at hfl
      refine (hdecay u).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
      nlinarith [hα]
    have hact_sum := (active_tsum_le_ncard_mul a (active k) (hact_fin k) hact_point).2
    have hact_card : ((active k).ncard : ℝ) ≤ ((cone k).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard (hactive_sub k) (hcone_fin k))
    have hcone_c := (hcone_bound (fun w ↦ L_inf w + ((k : ℝ) + 1)) U_fin).2
    have hsum_cone :
        (∑ w : InfinitePlace F, (L_inf w + ((k : ℝ) + 1))) + (∑ v : S, U_fin v) =
          D + (nInf : ℝ) * ((k : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp only [D, nInf]
      ring
    rw [hsum_cone] at hcone_c
    have hcard_bound : ((active k).ncard : ℝ) ≤
        C₀ * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r :=
      hact_card.trans hcone_c
    calc
      ∑' u : active k, a u
          ≤ ((active k).ncard : ℝ) * (K * Real.exp (-α * (k : ℝ))) := hact_sum
      _ ≤ (C₀ * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r) *
            (K * Real.exp (-α * (k : ℝ))) := by
          exact mul_le_mul_of_nonneg_right hcard_bound (by positivity)
      _ = C₀ * K * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r *
            Real.exp (-α * (k : ℝ)) := by ring
  have hshell_poly : ∀ k : ℕ,
      ∑' u : shell k, a u ≤
        (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r) *
          ((1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))) := by
    intro k
    have hbase : 1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1)) ≤
        2 * (1 + (nInf : ℝ)) * (1 + max 0 D) * (1 + (k : ℝ)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmaxD : 0 ≤ max 0 D := le_max_left _ _
      have hmax_le : max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1)) ≤
          max 0 D + (nInf : ℝ) * ((k : ℝ) + 1) := by
        refine max_le (by positivity) ?_
        nlinarith [le_max_right 0 D, hnInf_pos]
      have hstep : 1 + max 0 D + (nInf : ℝ) * ((k : ℝ) + 1) ≤
          (1 + max 0 D) * (1 + (nInf : ℝ) * (1 + (k : ℝ))) := by
        have hprod_nonneg : 0 ≤ max 0 D * ((nInf : ℝ) * (1 + (k : ℝ))) := by positivity
        have hexpand : (1 + max 0 D) * (1 + (nInf : ℝ) * (1 + (k : ℝ))) =
            1 + max 0 D + (nInf : ℝ) * ((k : ℝ) + 1) +
              max 0 D * ((nInf : ℝ) * (1 + (k : ℝ))) := by ring
        linarith
      have hstep2 : 1 + (nInf : ℝ) * (1 + (k : ℝ)) ≤ 2 * (1 + (nInf : ℝ)) * (1 + (k : ℝ)) := by
        nlinarith [hnInf_pos, hk0]
      calc
        1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))
            ≤ 1 + max 0 D + (nInf : ℝ) * ((k : ℝ) + 1) := by linarith
        _ ≤ (1 + max 0 D) * (1 + (nInf : ℝ) * (1 + (k : ℝ))) := hstep
        _ ≤ (1 + max 0 D) * (2 * (1 + (nInf : ℝ)) * (1 + (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep2 (by positivity)
        _ = 2 * (1 + (nInf : ℝ)) * (1 + max 0 D) * (1 + (k : ℝ)) := by ring
    have hpow : (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r ≤
        (2 * (1 + (nInf : ℝ)) * (1 + max 0 D) * (1 + (k : ℝ))) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase r
    have hpow' : (2 * (1 + (nInf : ℝ)) * (1 + max 0 D) * (1 + (k : ℝ))) ^ r =
        (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r * (1 + (k : ℝ)) ^ r := by
      rw [mul_pow, mul_pow]
    calc
      ∑' u : shell k, a u
          ≤ C₀ * K * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r *
              Real.exp (-α * (k : ℝ)) := hshell_bound k
      _ ≤ C₀ * K * ((2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r * (1 + (k : ℝ)) ^ r) *
            Real.exp (-α * (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow.trans_eq hpow') (mul_nonneg hC₀_nonneg hK))
            (Real.exp_pos _).le
      _ = (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r) *
            ((1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))) := by ring
  have hshell_tsum_summ : Summable (fun k : ℕ ↦ ∑' u : shell k, a u) := by
    refine Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun u ↦ hnonneg u.1)
      hshell_poly (hsumm₁.mul_left _)
  have ha_summ : Summable a :=
    (summable_partition hnonneg (sUnit_shell_partition L_inf)).mpr ⟨hshell_summ, hshell_tsum_summ⟩
  refine ⟨ha_summ, ?_, ?_⟩
  · have ha_eq_sigma :
        ∑' u, a u = ∑' p : (Σ k : ℕ, shell k), a p.2 :=
      ((Set.sigmaEquiv shell (sUnit_shell_partition L_inf)).tsum_eq a).symm
    have hsigma_summ : Summable (fun p : (Σ k : ℕ, shell k) ↦ a p.2) :=
      (Set.sigmaEquiv shell (sUnit_shell_partition L_inf)).summable_iff.mpr ha_summ
    have ha_eq_iter : ∑' u, a u = ∑' k : ℕ, ∑' u : shell k, a u :=
      ha_eq_sigma.trans (hsigma_summ.tsum_sigma' hshell_summ)
    rw [ha_eq_iter]
    have htsum_le :
        ∑' k : ℕ, ∑' u : shell k, a u ≤
          ∑' k : ℕ, (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r) *
            ((1 + (k : ℝ)) ^ r * Real.exp (-α * (k : ℝ))) :=
      hshell_tsum_summ.tsum_le_tsum hshell_poly (hsumm₁.mul_left _)
    rw [tsum_mul_left] at htsum_le
    refine htsum_le.trans ?_
    have hS₁_le : S₁ ≤ max S₁ (Real.exp α * S₂) := le_max_left _ _
    have hgoal :
        C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r * S₁ ≤
          C * K * (1 + max 0 D) ^ r := by
      have h1 : C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r * S₁ ≤
          C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (1 + max 0 D) ^ r * max S₁ (Real.exp α * S₂) :=
        mul_le_mul_of_nonneg_left hS₁_le (by positivity)
      refine h1.trans_eq ?_
      simp only [C]
      ring
    exact hgoal
  · intro hD_nonpos
    have ha_eq_sigma :
        ∑' u, a u = ∑' p : (Σ k : ℕ, shell k), a p.2 :=
      ((Set.sigmaEquiv shell (sUnit_shell_partition L_inf)).tsum_eq a).symm
    have hsigma_summ : Summable (fun p : (Σ k : ℕ, shell k) ↦ a p.2) :=
      (Set.sigmaEquiv shell (sUnit_shell_partition L_inf)).summable_iff.mpr ha_summ
    have ha_eq_iter : ∑' u, a u = ∑' k : ℕ, ∑' u : shell k, a u :=
      ha_eq_sigma.trans (hsigma_summ.tsum_sigma' hshell_summ)
    rw [ha_eq_iter]
    have hshell_exp : ∀ k : ℕ,
        ∑' u : shell k, a u ≤
          (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * Real.exp α *
            Real.exp ((α / (2 * (nInf : ℝ))) * D)) *
            ((1 + (k : ℝ)) ^ r * Real.exp (-(α / 2) * (k : ℝ))) := by
      intro k
      by_cases hne : (active k).Nonempty
      · obtain ⟨u₀, hu₀⟩ := hne
        have hu₀_cone : u₀ ∈ cone k := hactive_sub k hu₀
        have hsum_nonneg : 0 ≤ D + (nInf : ℝ) * ((k : ℝ) + 1) := by
          by_contra hneg
          push Not at hneg
          have hsum_cone :
              (∑ w : InfinitePlace F, (L_inf w + ((k : ℝ) + 1))) + (∑ v : S, U_fin v) < 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            simp only [D, nInf] at hneg ⊢
            linarith
          have hempty := sUnitLogCone_eq_empty_of_sum_neg hsum_cone
          rw [show cone k = ∅ from hempty] at hu₀_cone
          exact hu₀_cone
        have hk1_ge : -D / (nInf : ℝ) ≤ (k : ℝ) + 1 := by
          rw [div_le_iff₀ hnInf_pos]
          linarith
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hmax_le : 1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1)) ≤
            2 * (1 + (nInf : ℝ)) * (1 + (k : ℝ)) := by
          have hle1 : D + (nInf : ℝ) * ((k : ℝ) + 1) ≤ (nInf : ℝ) * ((k : ℝ) + 1) := by linarith
          have hle2 : max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1)) ≤ (nInf : ℝ) * ((k : ℝ) + 1) :=
            max_le (by positivity) hle1
          nlinarith [hnInf_pos, hk0]
        have hpow_le : (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r ≤
            (2 * (1 + (nInf : ℝ))) ^ r * (1 + (k : ℝ)) ^ r := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hmax_le r
        have hexp_split :
            Real.exp (-α * (k : ℝ)) ≤
              Real.exp α * Real.exp ((α / (2 * (nInf : ℝ))) * D) *
                Real.exp (-(α / 2) * (k : ℝ)) := by
          have hexp_mul :
              Real.exp α * Real.exp ((α / (2 * (nInf : ℝ))) * D) *
                  Real.exp (-(α / 2) * (k : ℝ)) =
                Real.exp (α + (α / (2 * (nInf : ℝ))) * D - (α / 2) * (k : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            ring_nf
          rw [hexp_mul]
          refine Real.exp_le_exp.mpr ?_
          have hhalf_k : (α / 2) * (k : ℝ) + (α / 2) * (k : ℝ) = α * (k : ℝ) := by ring
          have hD_le : -(α / 2) * ((k : ℝ) + 1) ≤ (α / (2 * (nInf : ℝ))) * D := by
            have hmul : (α / 2) * (-D / (nInf : ℝ)) ≤ (α / 2) * ((k : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hk1_ge (half_pos hα).le
            have heq1 : (α / 2) * (-D / (nInf : ℝ)) = -(α / (2 * (nInf : ℝ))) * D := by ring
            linarith
          linarith
        calc
          ∑' u : shell k, a u
              ≤ C₀ * K * (1 + max 0 (D + (nInf : ℝ) * ((k : ℝ) + 1))) ^ r *
                  Real.exp (-α * (k : ℝ)) := hshell_bound k
          _ ≤ C₀ * K * ((2 * (1 + (nInf : ℝ))) ^ r * (1 + (k : ℝ)) ^ r) *
                (Real.exp α * Real.exp ((α / (2 * (nInf : ℝ))) * D) *
                  Real.exp (-(α / 2) * (k : ℝ))) := by
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC₀_nonneg hK))
                hexp_split (Real.exp_pos _).le (by positivity)
          _ = (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * Real.exp α *
                Real.exp ((α / (2 * (nInf : ℝ))) * D)) *
                ((1 + (k : ℝ)) ^ r * Real.exp (-(α / 2) * (k : ℝ))) := by ring
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hzero : ∑' u : shell k, a u = 0 := by
          rw [(shell_tsum_eq_active_tsum L_inf a k).2]
          let _ : IsEmpty (active k) := by
            rw [hne]
            infer_instance
          exact tsum_empty
        rw [hzero]
        positivity
    have htsum_le :
        ∑' k : ℕ, ∑' u : shell k, a u ≤
          ∑' k : ℕ, (C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * Real.exp α *
            Real.exp ((α / (2 * (nInf : ℝ))) * D)) *
            ((1 + (k : ℝ)) ^ r * Real.exp (-(α / 2) * (k : ℝ))) :=
      hshell_tsum_summ.tsum_le_tsum hshell_exp (hsumm₂.mul_left _)
    rw [tsum_mul_left] at htsum_le
    refine htsum_le.trans ?_
    have hS₂_le : Real.exp α * S₂ ≤ max S₁ (Real.exp α * S₂) := le_max_right _ _
    have h1 :
        C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * Real.exp α *
            Real.exp ((α / (2 * (nInf : ℝ))) * D) * S₂ ≤
          C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * max S₁ (Real.exp α * S₂) *
            Real.exp ((α / (2 * (nInf : ℝ))) * D) := by
      have heq :
          C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * Real.exp α *
              Real.exp ((α / (2 * (nInf : ℝ))) * D) * S₂ =
            C₀ * K * (2 * (1 + (nInf : ℝ))) ^ r * (Real.exp α * S₂) *
              Real.exp ((α / (2 * (nInf : ℝ))) * D) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS₂_le (by positivity)) (Real.exp_pos _).le
    refine h1.trans_eq ?_
    simp only [C, nInf]
    ring

end ShellSummation

/-! ### Global power-absorption bounds across norm regimes -/

section GlobalPowerBounds

/-- For `t > 0` bounded above by `t₀ > 0`, any polynomial in `max 0 (c - d * log t)` is
absorbed by `t ^ (ε / 2)` for every `ε > 0`. -/
theorem exists_poly_log_mul_rpow_le {c d t₀ ε : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) (r : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (1 + max 0 (c - d * Real.log t)) ^ r * t ^ (ε / 2) ≤ A := by
  by_cases hr : r = 0
  · subst hr
    refine ⟨t₀ ^ (ε / 2), Real.rpow_nonneg ht₀.le _, fun t ht_pos ht_le ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.rpow_le_rpow ht_pos.le ht_le (half_pos hε).le
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    let δ : ℝ := ε / (2 * (r : ℝ))
    have hδ : 0 < δ := div_pos hε (mul_pos two_pos hr_pos)
    let c₀ : ℝ := 1 + |c| + |d| * |Real.log t₀| + |d| / δ
    have hc₀ : 0 ≤ c₀ := by positivity
    let A : ℝ := (c₀ ^ r) * (max 1 t₀) ^ (ε / 2)
    refine ⟨A, by positivity, fun t ht_pos ht_le ↦ ?_⟩
    have hlog_inv : Real.log (t₀ / t) ≤ (t₀ / t) ^ δ / δ :=
      Real.log_le_rpow_div (div_nonneg ht₀.le ht_pos.le) hδ
    have hlog_sub : Real.log t₀ - Real.log t ≤ (t₀ / t) ^ δ / δ := by
      rwa [Real.log_div ht₀.ne' ht_pos.ne'] at hlog_inv
    have hneg_log : -Real.log t ≤ -Real.log t₀ + (t₀ / t) ^ δ / δ := by linarith
    have habs_log : |Real.log t| ≤ |Real.log t₀| + (t₀ / t) ^ δ / δ := by
      rcases le_total (Real.log t) 0 with hlog_nonpos | hlog_nonneg
      · rw [abs_of_nonpos hlog_nonpos]
        exact hneg_log.trans (add_le_add (neg_le_abs _) le_rfl)
      · have ht_ge_one : 1 ≤ t := Real.log_nonneg_iff ht_pos |>.mp hlog_nonneg
        have ht₀_ge_one : 1 ≤ t₀ := ht_ge_one.trans ht_le
        have hmono : Real.log t ≤ Real.log t₀ := Real.log_le_log ht_pos ht_le
        rw [abs_of_nonneg hlog_nonneg]
        have hpos_div : 0 ≤ (t₀ / t) ^ δ / δ :=
          div_nonneg (Real.rpow_nonneg (by positivity) _) hδ.le
        exact (hmono.trans (le_abs_self _)).trans (le_add_of_nonneg_right hpos_div)
    have hdiv_ge : 1 ≤ t₀ / t := (one_le_div ht_pos).mpr ht_le
    have hrpow_ge : 1 ≤ (t₀ / t) ^ δ := Real.one_le_rpow hdiv_ge hδ.le
    have hbase : 1 + max 0 (c - d * Real.log t) ≤ c₀ * (t₀ / t) ^ δ := by
      have hcd : c - d * Real.log t ≤ |c| + |d| * |Real.log t| := by
        have h1 : c ≤ |c| := le_abs_self c
        have h2 : -d * Real.log t ≤ |d| * |Real.log t| := by
          calc
            -d * Real.log t ≤ |-d * Real.log t| := le_abs_self _
            _ = |d| * |Real.log t| := by rw [abs_mul, abs_neg]
        linarith
      have hmax : max 0 (c - d * Real.log t) ≤ |c| + |d| * |Real.log t| :=
        max_le (by positivity) hcd
      have hmul_abs : |d| * |Real.log t| ≤ |d| * |Real.log t₀| + (|d| / δ) * (t₀ / t) ^ δ := by
        calc
          |d| * |Real.log t| ≤ |d| * (|Real.log t₀| + (t₀ / t) ^ δ / δ) :=
              mul_le_mul_of_nonneg_left habs_log (abs_nonneg d)
          _ = |d| * |Real.log t₀| + (|d| / δ) * (t₀ / t) ^ δ := by ring
      have h1_le : 1 + |c| + |d| * |Real.log t₀| ≤
          (1 + |c| + |d| * |Real.log t₀|) * (t₀ / t) ^ δ :=
        le_mul_of_one_le_right (by positivity) hrpow_ge
      calc
        1 + max 0 (c - d * Real.log t)
            ≤ 1 + |c| + |d| * |Real.log t| := by linarith
        _ ≤ 1 + |c| + |d| * |Real.log t₀| + (|d| / δ) * (t₀ / t) ^ δ := by linarith
        _ ≤ (1 + |c| + |d| * |Real.log t₀|) * (t₀ / t) ^ δ + (|d| / δ) * (t₀ / t) ^ δ := by
            linarith
        _ = c₀ * (t₀ / t) ^ δ := by
            simp only [c₀]
            ring
    have hpow : (1 + max 0 (c - d * Real.log t)) ^ r ≤ (c₀ * (t₀ / t) ^ δ) ^ r :=
      pow_le_pow_left₀ (by positivity) hbase r
    have hpow_simp : (c₀ * (t₀ / t) ^ δ) ^ r = c₀ ^ r * (t₀ / t) ^ (ε / 2) := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
      congr 2
      simp only [δ]
      field_simp [hr_pos.ne']
    have hprod_rpow : (t₀ / t) ^ (ε / 2) * t ^ (ε / 2) = t₀ ^ (ε / 2) := by
      rw [Real.div_rpow ht₀.le ht_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht_pos _).ne']
    have ht₀_le_max : t₀ ^ (ε / 2) ≤ (max 1 t₀) ^ (ε / 2) :=
      Real.rpow_le_rpow ht₀.le (le_max_right _ _) (half_pos hε).le
    calc
      (1 + max 0 (c - d * Real.log t)) ^ r * t ^ (ε / 2)
          ≤ (c₀ ^ r * (t₀ / t) ^ (ε / 2)) * t ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right (hpow.trans_eq hpow_simp) (Real.rpow_nonneg ht_pos.le _)
      _ = c₀ ^ r * ((t₀ / t) ^ (ε / 2) * t ^ (ε / 2)) := by ring
      _ = c₀ ^ r * t₀ ^ (ε / 2) := by rw [hprod_rpow]
      _ ≤ c₀ ^ r * (max 1 t₀) ^ (ε / 2) := mul_le_mul_of_nonneg_left ht₀_le_max (by positivity)
      _ = A := rfl

/-- For `t ≥ t₀ > 0`, `exp (-β * log t) * t ^ (ε / 2)` is bounded uniformly whenever
`ε ≤ 2 * β`. -/
theorem exists_exp_decay_mul_rpow_le {t₀ β ε : ℝ} (ht₀ : 0 < t₀) (hβ : ε ≤ 2 * β) :
    ∃ A ≥ (0 : ℝ), ∀ t : ℝ, t₀ ≤ t →
      Real.exp (-β * Real.log t) * t ^ (ε / 2) ≤ A := by
  refine ⟨t₀ ^ (ε / 2 - β), Real.rpow_nonneg ht₀.le _, fun t ht_ge ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht_ge
  have hexp : Real.exp (-β * Real.log t) = t ^ (-β) := by
    rw [Real.rpow_def_of_pos ht_pos, mul_comm]
  rw [hexp, ← Real.rpow_add ht_pos, add_comm (-β) (ε / 2), ← sub_eq_add_neg]
  exact Real.rpow_le_rpow_of_nonpos ht₀ ht_ge (by linarith)

/-- **Uniform two-regime `t^{ε/2}` master bound.** Combining the small-`t` polynomial-logarithmic
bound (`t ≤ t₀`) and the large-`t` exponential-decay bound (`t₀ ≤ t`) yields a global uniform bound
`f t * t ^ (ε / 2) ≤ A` over all `t > 0`. -/
theorem exists_uniform_rpow_half_bound_of_log_and_exp {f : ℝ → ℝ} {t₀ c d β ε K₁ K₂ : ℝ}
    (r : ℕ) (ht₀ : 0 < t₀) (hε : 0 < ε) (hβ : ε ≤ 2 * β) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ t₀ → f t ≤ K₁ * (1 + max 0 (c - d * Real.log t)) ^ r)
    (hlarge : ∀ t : ℝ, t₀ ≤ t → f t ≤ K₂ * Real.exp (-β * Real.log t)) :
    ∃ A ≥ (0 : ℝ), ∀ t : ℝ, 0 < t → f t * t ^ (ε / 2) ≤ A := by
  obtain ⟨A₁, hA₁, hpoly⟩ := exists_poly_log_mul_rpow_le (c := c) (d := d) ht₀ hε r
  obtain ⟨A₂, hA₂, hexp⟩ := exists_exp_decay_mul_rpow_le ht₀ hβ
  refine ⟨max (K₁ * A₁) (K₂ * A₂), by positivity, fun t ht_pos ↦ ?_⟩
  have hrpow_nonneg : 0 ≤ t ^ (ε / 2) := Real.rpow_nonneg ht_pos.le _
  rcases le_total t t₀ with hle | hge
  · calc
      f t * t ^ (ε / 2)
          ≤ (K₁ * (1 + max 0 (c - d * Real.log t)) ^ r) * t ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right (hsmall t ht_pos hle) hrpow_nonneg
      _ = K₁ * ((1 + max 0 (c - d * Real.log t)) ^ r * t ^ (ε / 2)) := by ring
      _ ≤ K₁ * A₁ := mul_le_mul_of_nonneg_left (hpoly t ht_pos hle) hK₁
      _ ≤ max (K₁ * A₁) (K₂ * A₂) := le_max_left _ _
  · calc
      f t * t ^ (ε / 2)
          ≤ (K₂ * Real.exp (-β * Real.log t)) * t ^ (ε / 2) :=
            mul_le_mul_of_nonneg_right (hlarge t hge) hrpow_nonneg
      _ = K₂ * (Real.exp (-β * Real.log t) * t ^ (ε / 2)) := by ring
      _ ≤ K₂ * A₂ := mul_le_mul_of_nonneg_left (hexp t hge) hK₂
      _ ≤ max (K₁ * A₁) (K₂ * A₂) := le_max_right _ _

end GlobalPowerBounds

end NumberField.AdelicTheta.SUnitDecay
