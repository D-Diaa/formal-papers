/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Padics.TensorApproximation
public import PaperLib.NumberTheory.Padics.PrueferDual

/-!
# Cross-Characteristic Haar Integration, Fourier Isometry, and Non-Archimedean Wiener Tauberian

Whereas translation-invariant linear functionals on `C(ℤ_[p], K)` vanish identically when `K` is a
`ℤ_[p]`-algebra (`PadicInt.translationInvariant_linearMap_eq_zero`), the situation changes
completely in **cross-characteristic** (`‖(p : K)‖ = 1`, for example `K = ℚ_[q]` or `ℂ_[q]` with a
prime `q ≠ p`): `p ^ N` is an isometric unit of `K`, so Riemann–Haar averages modulo `p ^ N`
converge to a norm-one translation-invariant Haar integral on `C(Fin r → ℤ_[p], K)`.

This module develops four reusable pillars of cross-characteristic `p`-adic harmonic analysis:

1. **Multivariate Prüfer dual boxes, spheres, fractional dot pairing, and Ramanujan sums**:
   finite torsion boxes `Padic.PrueferDual.boxLevelSet p r n` of cardinality `p ^ (r * n)`, shells
   `Padic.PrueferDual.boxSphereSet p r n`, bi-additive dot pairing `Padic.prueferDotFract`,
   continuous characters `Padic.prueferTupleChar`, box orthogonality, and multivariate Ramanujan
   sums.
2. **Cross-characteristic Haar integration (`‖(p : K)‖ = 1`)**:
   normalized coset averages `PadicInt.crossHaarApprox` converge for every
   `f : C(Fin r → ℤ_[p], K)` to a continuous linear functional
   `PadicInt.crossHaarIntegralCLM p r hpK : C(Fin r → ℤ_[p], K) →L[K] K` of norm at most `1`,
   satisfying `∫ 1 = 1`, translation invariance `∫ f(· + a) = ∫ f`, and character orthogonality.
3. **Cross-characteristic Fourier isometric isomorphism and discrete convolution**:
   given an injective character `ψ : PrueferDual p →+ Additive Kˣ`, Fourier analysis defines a
   linear isometric isomorphism
   `PadicInt.crossFourierEquiv : C(Fin r → ℤ_[p], K) ≃ₗᵢ[K] C₀(Fin r → PrueferDual p, K)`
   intertwining pointwise multiplication on `C(Fin r → ℤ_[p], K)` with discrete convolution
   `PadicInt.prueferDiscreteConv` on `C₀(Fin r → PrueferDual p, K)`.
4. **Multivariate non-archimedean Wiener Tauberian theorem**:
   for `f : C(Fin r → ℤ_[p], Fin d → K)`, existence of a continuous coordinatewise inverse,
   existence of a `C₀` convolution inverse of `f̂`, density of the `(Fin d → K)`-module span of
   translates of `f̂` in `C₀(Fin r → PrueferDual p, Fin d → K)`, and nonvanishing `f z i ≠ 0` for
   all `z, i` are mutually equivalent.

## Main declarations

* `Padic.PrueferDual.boxLevelSet`, `Padic.PrueferDual.boxSphereSet`, `Padic.prueferDotFract`,
  `Padic.prueferTupleChar`, `Padic.sum_boxLevelSet_prueferTupleChar_eq`,
  `Padic.sum_boxSphereSet_prueferTupleChar_eq`.
* `PadicInt.crossHaarApprox`, `PadicInt.crossHaarIntegralCLM`,
  `PadicInt.tendsto_crossHaarApprox`, `PadicInt.crossHaarIntegralCLM_translate`,
  `PadicInt.crossHaarIntegralCLM_prueferTupleChar`.
* `PadicInt.crossFourierCoeff`, `PadicInt.hasSum_crossFourier`, `PadicInt.crossFourierEquiv`,
  `PadicInt.prueferDiscreteConv`, `PadicInt.crossFourierEquiv_mul`.
* `PadicInt.crossVecFourierEquiv`, `PadicInt.prueferVecConv`, `PadicInt.prueferVecTranslate`,
  `PadicInt.crossWienerTauberian_iff`.
-/

public section

open Filter Function Metric Set Topology
open scoped BigOperators ZeroAtInfty

/-! ### 1. Multivariate Prüfer Dual Boxes, Dot Pairing, and Ramanujan Sums -/

namespace Padic

namespace PrueferDual

instance instDecidableEq (p : ℕ) : DecidableEq (PrueferDual p) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) PrueferDual.ext_iff.symm

instance instTopologicalSpace (p : ℕ) : TopologicalSpace (PrueferDual p) := ⊥

instance instDiscreteTopology (p : ℕ) : DiscreteTopology (PrueferDual p) := ⟨rfl⟩

theorem levelSet_mono {p m n : ℕ} [Fact p.Prime] (hmn : m ≤ n) :
    levelSet p m ⊆ levelSet p n := fun t ht ↦ by
  rw [mem_levelSet_iff] at ht ⊢; rcases Nat.exists_eq_add_of_le hmn with ⟨k, rfl⟩
  have hnum : ((t.val * (p : ℚ) ^ m).num : ℚ) = t.val * (p : ℚ) ^ m := (Rat.den_eq_one_iff _).mp ht
  have heq : t.val * (p : ℚ) ^ (m + k) = (((t.val * (p : ℚ) ^ m).num * (p : ℤ) ^ k : ℤ) : ℚ) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hnum, pow_add, mul_assoc]
  rw [heq]; exact Rat.den_intCast _

/-- Finite `p ^ n`-torsion box `(ℤ̂_p[p^n])^r` in `Fin r → PrueferDual p`. -/
def boxLevelSet (p r : ℕ) [Fact p.Prime] (n : ℕ) : Finset (Fin r → PrueferDual p) :=
  Fintype.piFinset fun _ : Fin r ↦ levelSet p n

@[simp]
theorem mem_boxLevelSet_iff {p r : ℕ} [Fact p.Prime] {n : ℕ} {t : Fin r → PrueferDual p} :
    t ∈ boxLevelSet p r n ↔ ∀ i : Fin r, t i ∈ levelSet p n := by
  simp [boxLevelSet, Fintype.mem_piFinset]

@[simp]
theorem card_boxLevelSet (p r : ℕ) [Fact p.Prime] (n : ℕ) :
    (boxLevelSet p r n).card = p ^ (r * n) := by
  rw [boxLevelSet, Fintype.card_piFinset_const, card_levelSet, ← pow_mul, mul_comm]

theorem boxLevelSet_mono {p r : ℕ} [Fact p.Prime] {m n : ℕ} (hmn : m ≤ n) :
    boxLevelSet p r m ⊆ boxLevelSet p r n := fun t ht ↦ by
  rw [mem_boxLevelSet_iff] at ht ⊢; exact fun i ↦ levelSet_mono hmn (ht i)

theorem exists_mem_boxLevelSet {p r : ℕ} [Fact p.Prime] (t : Fin r → PrueferDual p) :
    ∃ n : ℕ, t ∈ boxLevelSet p r n := by
  choose f hf using fun i : Fin r ↦ (t i).exists_mul_pow_den_eq_one
  exact ⟨Finset.univ.sup f, mem_boxLevelSet_iff.mpr fun i ↦
    levelSet_mono (Finset.le_sup (Finset.mem_univ i)) ((mem_levelSet_iff p (f i) (t i)).mpr (hf i))⟩

theorem tendsto_boxLevelSet_atTop (p r : ℕ) [Fact p.Prime] :
    Tendsto (boxLevelSet p r) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro F
  choose g hg using fun t : Fin r → PrueferDual p ↦ exists_mem_boxLevelSet t
  exact ⟨F.sup g, fun k hk t ht ↦ boxLevelSet_mono (le_trans (Finset.le_sup ht) hk) (hg t)⟩

/-- Shell `boxLevelSet p r n \ boxLevelSet p r (n - 1)` (`boxLevelSet p r 0` at `n = 0`). -/
def boxSphereSet (p r : ℕ) [Fact p.Prime] (n : ℕ) : Finset (Fin r → PrueferDual p) :=
  if n = 0 then boxLevelSet p r 0 else boxLevelSet p r n \ boxLevelSet p r (n - 1)

theorem boxSphereSet_eq (p r : ℕ) [Fact p.Prime] (n : ℕ) :
    boxSphereSet p r n =
      if n = 0 then boxLevelSet p r 0 else boxLevelSet p r n \ boxLevelSet p r (n - 1) := by rfl

end PrueferDual

private lemma fractPart_add_prueferDual_mul_padicInt (p : ℕ) [Fact p.Prime]
    (a b : PrueferDual p) (z : ℤ_[p]) :
    fractPart p (((a + b).val : ℚ_[p]) * (z : ℚ_[p])) =
      fractPart p ((a.val : ℚ_[p]) * (z : ℚ_[p])) +
        fractPart p ((b.val : ℚ_[p]) * (z : ℚ_[p])) := by
  have hval : (a + b).val = a.val + b.val - (⌊a.val + b.val⌋ : ℚ) := by
    rw [PrueferDual.val_add, ← Int.self_sub_floor]
  have hmul : (((a + b).val : ℚ_[p]) * (z : ℚ_[p])) =
      (a.val : ℚ_[p]) * (z : ℚ_[p]) + (b.val : ℚ_[p]) * (z : ℚ_[p]) +
        (((-⌊a.val + b.val⌋ * z : ℤ_[p]) : ℚ_[p])) := by
    rw [hval]; push_cast; ring
  rw [hmul, map_add, map_add, fractPart_padicInt, add_zero]

private lemma fractPart_neg_prueferDual_mul_padicInt (p : ℕ) [Fact p.Prime]
    (a : PrueferDual p) (z : ℤ_[p]) :
    fractPart p (((-a).val : ℚ_[p]) * (z : ℚ_[p])) =
      -fractPart p ((a.val : ℚ_[p]) * (z : ℚ_[p])) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← fractPart_add_prueferDual_mul_padicInt, neg_add_cancel, PrueferDual.val_zero,
    Rat.cast_zero, zero_mul, map_zero]

/-- Fractional dot pairing `{t · z}_p = ∑ i, {t_i z_i}_p ∈ PrueferDual p`. -/
noncomputable def prueferDotFract (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) : PrueferDual p :=
  ∑ i : Fin r, fractPart p (((t i).val : ℚ_[p]) * (z i : ℚ_[p]))

@[simp]
theorem prueferDotFract_zero_left (p : ℕ) [Fact p.Prime] {r : ℕ} (z : Fin r → ℤ_[p]) :
    prueferDotFract p (0 : Fin r → PrueferDual p) z = 0 := by
  simp [prueferDotFract]

@[simp]
theorem prueferDotFract_zero_right (p : ℕ) [Fact p.Prime] {r : ℕ} (t : Fin r → PrueferDual p) :
    prueferDotFract p t (0 : Fin r → ℤ_[p]) = 0 := by
  simp [prueferDotFract]

theorem prueferDotFract_add_left (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t₁ t₂ : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    prueferDotFract p (t₁ + t₂) z = prueferDotFract p t₁ z + prueferDotFract p t₂ z := by
  simp only [prueferDotFract, Pi.add_apply, fractPart_add_prueferDual_mul_padicInt,
    Finset.sum_add_distrib]

theorem prueferDotFract_neg_left (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    prueferDotFract p (-t) z = -prueferDotFract p t z := by
  simp only [prueferDotFract, Pi.neg_apply, fractPart_neg_prueferDual_mul_padicInt,
    Finset.sum_neg_distrib]

theorem prueferDotFract_add_right (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t : Fin r → PrueferDual p) (z₁ z₂ : Fin r → ℤ_[p]) :
    prueferDotFract p t (z₁ + z₂) = prueferDotFract p t z₁ + prueferDotFract p t z₂ := by
  simp only [prueferDotFract, Pi.add_apply, PadicInt.coe_add, mul_add, map_add,
    Finset.sum_add_distrib]

theorem prueferDotFract_neg_right (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    prueferDotFract p t (-z) = -prueferDotFract p t z := by
  simp only [prueferDotFract, Pi.neg_apply, PadicInt.coe_neg, mul_neg, map_neg,
    Finset.sum_neg_distrib]

theorem prueferDotFract_sub_right (p : ℕ) [Fact p.Prime] {r : ℕ}
    (t : Fin r → PrueferDual p) (z₁ z₂ : Fin r → ℤ_[p]) :
    prueferDotFract p t (z₁ - z₂) = prueferDotFract p t z₁ - prueferDotFract p t z₂ := by
  rw [sub_eq_add_neg, prueferDotFract_add_right, prueferDotFract_neg_right, sub_eq_add_neg]

theorem prueferDotFract_eq_of_appr_eq (p : ℕ) [Fact p.Prime] {r n : ℕ}
    {t : Fin r → PrueferDual p} (ht : t ∈ PrueferDual.boxLevelSet p r n)
    {z₁ z₂ : Fin r → ℤ_[p]} (hz : ∀ i : Fin r, (z₁ i).appr n = (z₂ i).appr n) :
    prueferDotFract p t z₁ = prueferDotFract p t z₂ := by
  rw [PrueferDual.mem_boxLevelSet_iff] at ht
  refine Finset.sum_congr rfl fun i _ ↦ PrueferDual.ext ?_
  rw [fractPart_mul_padicInt_val p (ht i) (z₁ i), fractPart_mul_padicInt_val p (ht i) (z₂ i),
    hz i]

private lemma toMul_units_sum {ι R : Type*} [CommRing R] (s : Finset ι) (g : ι → Additive Rˣ) :
    (((Additive.toMul (∑ i ∈ s, g i)) : Rˣ) : R) =
      ∏ i ∈ s, (((Additive.toMul (g i)) : Rˣ) : R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, toMul_add, Units.val_mul, ih]

/-- Continuous Prüfer tuple character `z ↦ ψ({t · z}_p)` in `C(Fin r → ℤ_[p], R)`. -/
noncomputable def prueferTupleChar (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ)
    (t : Fin r → PrueferDual p) : C(Fin r → ℤ_[p], R) where
  toFun z := ((Additive.toMul (ψ (prueferDotFract p t z)) : Rˣ) : R)
  continuous_toFun := by
    rcases PrueferDual.exists_mem_boxLevelSet t with ⟨n, hn⟩
    have hproj : Continuous (fun z : Fin r → ℤ_[p] ↦ fun i : Fin r ↦ (z i).appr n) :=
      continuous_pi fun i ↦ (PadicInt.continuous_appr n).comp (continuous_apply i)
    have hdisc : Continuous (fun m : Fin r → ℕ ↦
        ((Additive.toMul (ψ (prueferDotFract p t (fun i ↦ (m i : ℤ_[p])))) : Rˣ) : R)) :=
      continuous_of_discreteTopology
    refine (hdisc.comp hproj).congr fun z ↦ ?_
    change ((Additive.toMul (ψ (prueferDotFract p t (fun i ↦ ((z i).appr n : ℤ_[p])))) : Rˣ) : R) =
      ((Additive.toMul (ψ (prueferDotFract p t z)) : Rˣ) : R)
    congr 3
    refine prueferDotFract_eq_of_appr_eq p hn fun i ↦ ?_
    rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt ((z i).appr_lt n)]

theorem prueferTupleChar_apply (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ)
    (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    prueferTupleChar p ψ t z = ((Additive.toMul (ψ (prueferDotFract p t z)) : Rˣ) : R) := by
  rfl

theorem prueferTupleChar_eq_prod (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ)
    (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    prueferTupleChar p ψ t z =
      ∏ i : Fin r,
        ((Additive.toMul (ψ (fractPart p (((t i).val : ℚ_[p]) * (z i : ℚ_[p])))) : Rˣ) : R) := by
  rw [prueferTupleChar_apply, prueferDotFract, map_sum, toMul_units_sum]

@[simp]
theorem prueferTupleChar_zero (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ) :
    prueferTupleChar p ψ (0 : Fin r → PrueferDual p) = 1 := by
  ext z
  simp [prueferTupleChar_apply]

theorem prueferTupleChar_add (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] [ContinuousMul R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ)
    (t₁ t₂ : Fin r → PrueferDual p) :
    prueferTupleChar p ψ (t₁ + t₂) = prueferTupleChar p ψ t₁ * prueferTupleChar p ψ t₂ := by
  ext z
  simp [prueferTupleChar_apply, prueferDotFract_add_left, map_add, toMul_add]

theorem prueferTupleChar_translate (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] {r : ℕ} (ψ : PrueferDual p →+ Additive Rˣ)
    (t : Fin r → PrueferDual p) (z a : Fin r → ℤ_[p]) :
    prueferTupleChar p ψ t (z + a) = prueferTupleChar p ψ t z * prueferTupleChar p ψ t a := by
  simp [prueferTupleChar_apply, prueferDotFract_add_right, map_add, toMul_add]

@[simp]
theorem norm_prueferTupleChar_apply_eq_one (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]
    {r : ℕ} (ψ : PrueferDual p →+ Additive Kˣ) (t : Fin r → PrueferDual p) (z : Fin r → ℤ_[p]) :
    ‖prueferTupleChar p ψ t z‖ = 1 := by
  set u : PrueferDual p := prueferDotFract p t z
  rcases u.exists_mul_pow_den_eq_one with ⟨n, hn⟩
  have hu0 : (p ^ n) • u = 0 := by
    ext
    rw [PrueferDual.val_nsmul, PrueferDual.val_zero]
    have hnum : ((u.val * (p : ℚ) ^ n).num : ℚ) = u.val * (p : ℚ) ^ n :=
      (Rat.den_eq_one_iff _).mp hn
    have heq : (p ^ n : ℕ) * u.val = ((u.val * (p : ℚ) ^ n).num : ℚ) := by
      rw [hnum]
      push_cast
      ring
    rw [heq, Int.fract_intCast]
  have hpow : (prueferTupleChar p ψ t z) ^ (p ^ n) = 1 := by
    change (((Additive.toMul (ψ u) : Kˣ) : K)) ^ (p ^ n) = 1
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← map_nsmul, hu0, map_zero, toMul_zero,
      Units.val_one]
  have hnorm_pow : ‖prueferTupleChar p ψ t z‖ ^ (p ^ n) = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero n hp.out.ne_zero)).mp hnorm_pow

@[simp]
theorem norm_prueferTupleChar_eq_one (p : ℕ) [Fact p.Prime] {K : Type*} [NormedField K]
    {r : ℕ} (ψ : PrueferDual p →+ Additive Kˣ) (t : Fin r → PrueferDual p) :
    ‖prueferTupleChar p ψ t‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun z ↦ ?_) ?_
  · rw [norm_prueferTupleChar_apply_eq_one]
  · simpa using (prueferTupleChar p ψ t).norm_coe_le_norm 0

/-- **Multivariate Prüfer Character Orthogonality**: summing `prueferTupleChar p ψ t w` over
`t ∈ boxLevelSet p r n` yields `p ^ (r * n)` if `p ^ n ∣ w_i` for every `i`, and `0` otherwise. -/
theorem sum_boxLevelSet_prueferTupleChar_eq (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsDomain R] {r : ℕ} {ψ : PrueferDual p →+ Additive Rˣ}
    (hψ : Function.Injective ψ) (n : ℕ) (w : Fin r → ℤ_[p]) :
    (∑ t ∈ PrueferDual.boxLevelSet p r n, prueferTupleChar p ψ t w) =
      if ∀ i : Fin r, PadicInt.toZModPow n (w i) = 0 then (p : R) ^ (r * n) else 0 := by
  let g : Fin r → PrueferDual p → R := fun i s ↦
    ((Additive.toMul (ψ (fractPart p ((s.val : ℚ_[p]) * (w i : ℚ_[p])))) : Rˣ) : R)
  have hrew : (∑ t ∈ PrueferDual.boxLevelSet p r n, prueferTupleChar p ψ t w) =
      ∏ i : Fin r, ∑ s ∈ PrueferDual.levelSet p n, g i s := by
    rw [Finset.sum_congr rfl fun t _ ↦ prueferTupleChar_eq_prod p ψ t w]
    exact (Finset.prod_univ_sum (t := fun _ : Fin r ↦ PrueferDual.levelSet p n) g).symm
  rw [hrew]
  have hfac : ∀ i : Fin r,
      (∑ s ∈ PrueferDual.levelSet p n, g i s) =
        if PadicInt.toZModPow n (w i) = 0 then (p : R) ^ n else 0 :=
    fun i ↦ sum_levelSet_char_eq p hψ n (w i)
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i]
  by_cases hall : ∀ i : Fin r, PadicInt.toZModPow n (w i) = 0
  · rw [ite_eq_left hall]
    have hprod : (∏ i : Fin r,
        if PadicInt.toZModPow n (w i) = 0 then (p : R) ^ n else 0) = ∏ _ : Fin r, (p : R) ^ n :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
  · rw [ite_eq_right hall]; push Not at hall; rcases hall with ⟨i₀, hi₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)

/-- **Multivariate Ramanujan Sum Formula**: for `n ≥ 1`, summing `prueferTupleChar p ψ t w` over
the shell `boxLevelSet p r n \ boxLevelSet p r (n - 1)` yields the difference of the level-`n` and
level-`(n - 1)` congruence indicators weighted by `p ^ (r * n)` and `p ^ (r * (n - 1))`. -/
theorem sum_boxSphereSet_prueferTupleChar_eq (p : ℕ) [Fact p.Prime]
    {R : Type*} [CommRing R] [TopologicalSpace R] [IsDomain R]
    {r : ℕ} {ψ : PrueferDual p →+ Additive Rˣ} (hψ : Function.Injective ψ) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin r → ℤ_[p]) :
    (∑ t ∈ PrueferDual.boxSphereSet p r n, prueferTupleChar p ψ t w) =
      (if ∀ i : Fin r, PadicInt.toZModPow n (w i) = 0 then (p : R) ^ (r * n) else 0) -
        (if ∀ i : Fin r, PadicInt.toZModPow (n - 1) (w i) = 0 then
          (p : R) ^ (r * (n - 1)) else 0) := by
  have hn0 : n ≠ 0 := by omega
  rw [PrueferDual.boxSphereSet, ite_eq_right hn0,
    Finset.sum_sdiff_eq_sub (PrueferDual.boxLevelSet_mono (Nat.sub_le n 1)),
    sum_boxLevelSet_prueferTupleChar_eq p hψ n w,
    sum_boxLevelSet_prueferTupleChar_eq p hψ (n - 1) w]

end Padic

/-! ### 2. Cross-Characteristic (`‖(p : K)‖ = 1`) Haar Integral on `C(Fin r → ℤ_[p], K)` -/

namespace PadicInt

/-- Level-`N` cross-characteristic Riemann–Haar average
`p ^ (-r * N) * ∑_{m ∈ natBox r (p ^ N)} f(m)`. -/
noncomputable def crossHaarApprox {p r : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (f : (Fin r → ℤ_[p]) → K) (N : ℕ) : K :=
  ((p : K) ^ (r * N))⁻¹ * ∑ m ∈ natBox r (p ^ N), f (fun i ↦ (m i : ℤ_[p]))

private lemma norm_inv_pow_p_eq_one {p : ℕ} {K : Type*} [NormedField K]
    (hpK : ‖(p : K)‖ = 1) (m : ℕ) :
    ‖((p : K) ^ m)⁻¹‖ = 1 := by
  rw [norm_inv, norm_pow, hpK, one_pow, inv_one]

private lemma pow_p_ne_zero {p : ℕ} {K : Type*} [NormedField K]
    (hpK : ‖(p : K)‖ = 1) (m : ℕ) :
    (p : K) ^ m ≠ 0 := by
  have hp_ne : (p : K) ≠ 0 := norm_ne_zero_iff.mp (by rw [hpK]; exact one_ne_zero)
  exact pow_ne_zero m hp_ne

private lemma sum_natBox_pow_succ {p r N : ℕ} [hp : Fact p.Prime] {β : Type*} [AddCommMonoid β]
    (g : (Fin r → ℕ) → β) :
    ∑ m' ∈ natBox r (p ^ (N + 1)), g m' =
      ∑ m ∈ natBox r (p ^ N), ∑ j ∈ natBox r p, g (fun i ↦ m i + p ^ N * j i) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij
    (fun m' _ ↦ (fun i ↦ m' i % p ^ N, fun i ↦ m' i / p ^ N))
    (fun m' hm' ↦ ?_)
    (fun a _ b _ hab ↦ ?_)
    (fun q hq ↦ ⟨fun i ↦ q.1 i + p ^ N * q.2 i, ?_, ?_⟩)
    (fun m' _ ↦ ?_)
  · rw [Finset.mem_product, mem_natBox_iff, mem_natBox_iff]
    rw [mem_natBox_iff] at hm'
    refine ⟨fun i ↦ Nat.mod_lt _ (pow_pos hp.out.pos N), fun i ↦ ?_⟩
    exact Nat.div_lt_of_lt_mul (by simpa [pow_succ] using hm' i)
  · rcases Prod.mk.inj hab with ⟨hmod, hdiv⟩
    ext i
    have h1 := congrFun hmod i
    have h2 := congrFun hdiv i
    rw [← Nat.mod_add_div (a i) (p ^ N), ← Nat.mod_add_div (b i) (p ^ N), h1, h2]
  · rw [Finset.mem_product, mem_natBox_iff, mem_natBox_iff] at hq
    rw [mem_natBox_iff]
    intro i
    have h1 := hq.1 i
    have h2 := hq.2 i
    have hle : q.2 i ≤ p - 1 := Nat.le_sub_one_of_lt h2
    have hmul : p ^ N * q.2 i ≤ p ^ N * (p - 1) := Nat.mul_le_mul_left _ hle
    have hp1 : 1 + (p - 1) = p := Nat.add_sub_of_le hp.out.pos
    calc
      q.1 i + p ^ N * q.2 i < p ^ N + p ^ N * (p - 1) := Nat.add_lt_add_of_lt_of_le h1 hmul
      _ = p ^ N * (1 + (p - 1)) := by ring
      _ = p ^ (N + 1) := by rw [hp1, pow_succ]
  · rw [Finset.mem_product, mem_natBox_iff, mem_natBox_iff] at hq
    have hpN : 0 < p ^ N := pow_pos hp.out.pos N
    ext i
    · dsimp
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hq.1 i)]
    · dsimp
      rw [Nat.add_mul_div_left _ _ hpN, Nat.div_eq_of_lt (hq.1 i), zero_add]
  · congr 1
    ext i
    exact (Nat.mod_add_div (m' i) (p ^ N)).symm

theorem norm_crossHaarApprox_le {p r : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hpK : ‖(p : K)‖ = 1) (f : C(Fin r → ℤ_[p], K)) (N : ℕ) :
    ‖crossHaarApprox (p := p) f N‖ ≤ ‖f‖ := by
  rw [crossHaarApprox, norm_mul, norm_inv_pow_p_eq_one hpK, one_mul]
  exact ultra_norm_sum_le _ _ (norm_nonneg f) fun m _ ↦ f.norm_coe_le_norm _

theorem crossHaarApprox_eq_of_appr_invariant {p r : ℕ} [Fact p.Prime] {K : Type*}
    [NormedField K] (hpK : ‖(p : K)‖ = 1) {f : (Fin r → ℤ_[p]) → K} {M N : ℕ} (hMN : M ≤ N)
    (hf : ∀ z : Fin r → ℤ_[p], f (fun i ↦ ((z i).appr M : ℤ_[p])) = f z) :
    crossHaarApprox (p := p) f N = crossHaarApprox (p := p) f M := by
  rcases Nat.exists_eq_add_of_le hMN with ⟨k, rfl⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih le_self_add]
    set n := M + k
    have hn_succ : M + (k + 1) = n + 1 := (Nat.add_assoc M k 1).symm
    have hmn : M ≤ n := Nat.le_add_right M k
    rw [hn_succ, crossHaarApprox, crossHaarApprox, sum_natBox_pow_succ (p := p) (N := n)]
    have hinner : ∀ m ∈ natBox r (p ^ n),
        (∑ j ∈ natBox r p, f (fun i ↦ ((m i + p ^ n * j i : ℕ) : ℤ_[p]))) =
          (p : K) ^ r * f (fun i ↦ (m i : ℤ_[p])) := by
      intro m _
      have hconst : ∀ j ∈ natBox r p,
          f (fun i ↦ ((m i + p ^ n * j i : ℕ) : ℤ_[p])) = f (fun i ↦ (m i : ℤ_[p])) := by
        intro j _
        rw [← hf (fun i ↦ ((m i + p ^ n * j i : ℕ) : ℤ_[p])), ← hf (fun i ↦ (m i : ℤ_[p]))]
        congr 1
        ext i
        simp only [appr_natCast]
        have hdvd : p ^ M ∣ p ^ n * j i := dvd_mul_of_dvd_left (pow_dvd_pow p hmn) _
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_natBox, nsmul_eq_mul, Nat.cast_pow]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    rw [mul_add, mul_one, pow_add]
    field_simp [pow_p_ne_zero hpK (r * n), pow_p_ne_zero hpK r]

theorem cauchySeq_crossHaarApprox {p r : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]
    [IsUltrametricDist K] (hpK : ‖(p : K)‖ = 1) (f : C(Fin r → ℤ_[p], K)) :
    CauchySeq (crossHaarApprox (p := p) f) := by
  refine NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero ?_
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p hδ
  filter_upwards [eventually_ge_atTop k] with N hN
  have hdiff : crossHaarApprox (p := p) f (N + 1) - crossHaarApprox (p := p) f N =
      ((p : K) ^ (r * (N + 1)))⁻¹ *
        ∑ m ∈ natBox r (p ^ N), ∑ j ∈ natBox r p,
          (f (fun i ↦ ((m i + p ^ N * j i : ℕ) : ℤ_[p])) - f (fun i ↦ (m i : ℤ_[p]))) := by
    rw [crossHaarApprox, crossHaarApprox, sum_natBox_pow_succ (p := p) (N := N)]
    have hconst : ∑ m ∈ natBox r (p ^ N), ∑ _j ∈ natBox r p, f (fun i ↦ (m i : ℤ_[p])) =
        (p : K) ^ r * ∑ m ∈ natBox r (p ^ N), f (fun i ↦ (m i : ℤ_[p])) := by
      simp_rw [Finset.sum_const, card_natBox, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    have hpow : ((p : K) ^ (r * (N + 1)))⁻¹ * (p : K) ^ r = ((p : K) ^ (r * N))⁻¹ := by
      rw [mul_add, mul_one, pow_add]
      field_simp [pow_p_ne_zero hpK (r * N), pow_p_ne_zero hpK r]
    simp_rw [Finset.sum_sub_distrib]
    rw [mul_sub, hconst, ← mul_assoc, hpow]
  rw [hdiff, norm_mul, norm_inv_pow_p_eq_one hpK, one_mul]
  refine ultra_norm_sum_lt _ _ hε fun m _ ↦ ultra_norm_sum_lt _ _ hε fun j _ ↦ ?_
  rw [← dist_eq_norm]
  refine hf (lt_of_le_of_lt
    ((dist_pi_le_iff (r := (p : ℝ) ^ (-k : ℤ)) (by positivity)).mpr fun i ↦ ?_) hk)
  rw [dist_eq_norm]
  have happr : (((m i + p ^ N * j i : ℕ) : ℤ_[p]) - (m i : ℤ_[p])).appr k = 0 := by
    rw [← val_toZModPow_eq_appr, map_sub, map_natCast, map_natCast]
    have hdvd : p ^ k ∣ p ^ N * j i := dvd_mul_of_dvd_left (pow_dvd_pow p hN) _
    have hmod : (m i + p ^ N * j i) % p ^ k = m i % p ^ k := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod, sub_self, ZMod.val_zero]
  simpa using (appr_eq_iff_norm_sub_le _ (pow_pos hp.out.pos k)).mp happr

section CrossHaar

variable (p r : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [CompleteSpace K]

/-- **Cross-Characteristic Haar Integral**: when `‖(p : K)‖ = 1`, normalized coset averages define
a continuous `K`-linear functional `C(Fin r → ℤ_[p], K) →L[K] K` of operator norm at most `1`. -/
noncomputable def crossHaarIntegralCLM (hpK : ‖(p : K)‖ = 1) :
    C(Fin r → ℤ_[p], K) →L[K] K :=
  LinearMap.mkContinuous
    { toFun f := limUnder atTop (crossHaarApprox (p := p) f)
      map_add' f g := by
        rcases cauchySeq_tendsto_of_complete (cauchySeq_crossHaarApprox hpK f) with ⟨lf, hlf⟩
        rcases cauchySeq_tendsto_of_complete (cauchySeq_crossHaarApprox hpK g) with ⟨lg, hlg⟩
        have hsum : Tendsto (crossHaarApprox (p := p) (f + g)) atTop (𝓝 (lf + lg)) := by
          refine (hlf.add hlg).congr fun N ↦ ?_
          simp [crossHaarApprox, Finset.sum_add_distrib, mul_add]
        rw [hlf.limUnder_eq, hlg.limUnder_eq, hsum.limUnder_eq]
      map_smul' c f := by
        rcases cauchySeq_tendsto_of_complete (cauchySeq_crossHaarApprox hpK f) with ⟨lf, hlf⟩
        have hsmul : Tendsto (crossHaarApprox (p := p) (c • f)) atTop (𝓝 (c * lf)) := by
          refine (hlf.const_mul c).congr fun N ↦ ?_
          simp only [crossHaarApprox, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
            ← Finset.mul_sum]
          ring
        rw [hlf.limUnder_eq, RingHom.id_apply, smul_eq_mul, hsmul.limUnder_eq] }
    1 fun f ↦ by
      rcases cauchySeq_tendsto_of_complete (cauchySeq_crossHaarApprox hpK f) with ⟨lf, hlf⟩
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hlf.limUnder_eq, one_mul]
      exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlf)
        (Eventually.of_forall (norm_crossHaarApprox_le hpK f))

theorem tendsto_crossHaarApprox (hpK : ‖(p : K)‖ = 1) (f : C(Fin r → ℤ_[p], K)) :
    Tendsto (crossHaarApprox (p := p) f) atTop (𝓝 (crossHaarIntegralCLM p r hpK f)) := by
  rcases cauchySeq_tendsto_of_complete (cauchySeq_crossHaarApprox hpK f) with ⟨lf, hlf⟩
  have heq : crossHaarIntegralCLM p r hpK f = lf := hlf.limUnder_eq
  rwa [heq]

theorem norm_crossHaarIntegralCLM_apply_le (hpK : ‖(p : K)‖ = 1) (f : C(Fin r → ℤ_[p], K)) :
    ‖crossHaarIntegralCLM p r hpK f‖ ≤ ‖f‖ :=
  le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (tendsto_crossHaarApprox p r hpK f))
    (Eventually.of_forall (norm_crossHaarApprox_le hpK f))

theorem crossHaarIntegralCLM_eq_approx_of_appr_invariant (hpK : ‖(p : K)‖ = 1)
    {f : C(Fin r → ℤ_[p], K)} {M : ℕ}
    (hf : ∀ z : Fin r → ℤ_[p], f (fun i ↦ ((z i).appr M : ℤ_[p])) = f z) :
    crossHaarIntegralCLM p r hpK f = crossHaarApprox (p := p) f M := by
  have hev : ∀ᶠ N in atTop, crossHaarApprox (p := p) f M = crossHaarApprox (p := p) f N := by
    filter_upwards [eventually_ge_atTop M] with N hMN
    exact (crossHaarApprox_eq_of_appr_invariant hpK hMN hf).symm
  exact tendsto_nhds_unique (tendsto_crossHaarApprox p r hpK f) (tendsto_const_nhds.congr' hev)

@[simp]
theorem crossHaarIntegralCLM_const (hpK : ‖(p : K)‖ = 1) (c : K) :
    crossHaarIntegralCLM p r hpK (ContinuousMap.const (Fin r → ℤ_[p]) c) = c := by
  rw [crossHaarIntegralCLM_eq_approx_of_appr_invariant p r hpK (M := 0) (fun _ ↦ rfl),
    crossHaarApprox]
  have hbox1 : natBox r (p ^ 0) = {0} := by
    ext m; simp only [pow_zero, mem_natBox_iff, Finset.mem_singleton]
    exact ⟨fun hm ↦ funext fun i ↦ Nat.lt_one_iff.mp (hm i), fun hm i ↦ by simp [hm]⟩
  rw [hbox1]; simp

/-- Translation invariance of the cross-characteristic Haar integral on `Fin r → ℤ_[p]`. -/
theorem crossHaarIntegralCLM_translate (hpK : ‖(p : K)‖ = 1) (f : C(Fin r → ℤ_[p], K))
    (a : Fin r → ℤ_[p]) :
    crossHaarIntegralCLM p r hpK
      (f.comp ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩) =
      crossHaarIntegralCLM p r hpK f := by
  have hlim : Tendsto
      (fun N : ℕ ↦
        crossHaarApprox (p := p)
          (⇑(f.comp ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩)) N -
          crossHaarApprox (p := p) ⇑f N)
      atTop (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
    obtain ⟨k, hk⟩ := exists_pow_neg_lt p hδ
    filter_upwards [eventually_ge_atTop k] with N hN
    have hbij : ∑ m ∈ natBox r (p ^ N), f (fun i ↦ (m i : ℤ_[p])) =
        ∑ m ∈ natBox r (p ^ N), f (fun i ↦ (((m i : ℤ_[p]) + a i).appr N : ℤ_[p])) := by
      symm
      refine Finset.sum_bij (fun m _ i ↦ ((m i : ℤ_[p]) + a i).appr N)
        (fun m _ ↦ mem_natBox_iff.mpr fun i ↦ ((m i : ℤ_[p]) + a i).appr_lt N)
        (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
        (fun m hm ↦ ⟨fun i ↦ ((m i : ℤ_[p]) - a i).appr N,
          mem_natBox_iff.mpr fun i ↦ ((m i : ℤ_[p]) - a i).appr_lt N, ?_⟩)
        (fun _ _ ↦ rfl)
      · rw [mem_natBox_iff] at hm₁ hm₂
        ext i
        have hi := congrFun heq i
        have hmod : toZModPow N ((m₁ i : ℤ_[p]) + a i) = toZModPow N ((m₂ i : ℤ_[p]) + a i) := by
          rw [toZModPow_eq_natCast_appr, toZModPow_eq_natCast_appr, hi]
        rw [map_add, map_add] at hmod
        have hsub : toZModPow N (m₁ i : ℤ_[p]) = toZModPow N (m₂ i : ℤ_[p]) :=
          add_right_cancel hmod
        have happr := congrArg ZMod.val hsub
        simpa only [val_toZModPow_eq_appr, appr_natCast,
          Nat.mod_eq_of_lt (hm₁ i), Nat.mod_eq_of_lt (hm₂ i)] using happr
      · rw [mem_natBox_iff] at hm
        ext i
        have hmod : toZModPow N ((((m i : ℤ_[p]) - a i).appr N : ℤ_[p]) + a i) =
            toZModPow N (m i : ℤ_[p]) := by
          rw [map_add, map_natCast, ← toZModPow_eq_natCast_appr, map_sub, sub_add_cancel]
        have happr := congrArg ZMod.val hmod
        simpa only [val_toZModPow_eq_appr, appr_natCast, Nat.mod_eq_of_lt (hm i)] using happr
    have hdiff :
        crossHaarApprox (p := p) (f.comp ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩) N -
          crossHaarApprox (p := p) f N =
        ((p : K) ^ (r * N))⁻¹ * ∑ m ∈ natBox r (p ^ N),
          (f (fun i ↦ (m i : ℤ_[p]) + a i) -
            f (fun i ↦ (((m i : ℤ_[p]) + a i).appr N : ℤ_[p]))) := by
      rw [crossHaarApprox, crossHaarApprox, hbij, ← mul_sub, ← Finset.sum_sub_distrib]
      rfl
    rw [hdiff, norm_mul, norm_inv_pow_p_eq_one hpK, one_mul]
    refine ultra_norm_sum_lt _ _ hε fun m _ ↦ ?_
    rw [← dist_eq_norm]
    refine hf (lt_of_le_of_lt
      ((dist_pi_le_iff (r := (p : ℝ) ^ (-k : ℤ)) (by positivity)).mpr fun i ↦ ?_) hk)
    rw [dist_eq_norm]
    exact norm_sub_appr_le_of_le ((m i : ℤ_[p]) + a i) hN
  have hsub := (tendsto_crossHaarApprox p r hpK
    (f.comp ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩)).sub
      (tendsto_crossHaarApprox p r hpK f)
  exact sub_eq_zero.mp (tendsto_nhds_unique hsub hlim)

/-- Orthogonality of Prüfer characters under the cross-characteristic Haar integral. -/
theorem crossHaarIntegralCLM_prueferTupleChar
    (hpK : ‖(p : K)‖ = 1) {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (t : Fin r → Padic.PrueferDual p) :
    crossHaarIntegralCLM p r hpK (Padic.prueferTupleChar p ψ t) =
      if t = 0 then 1 else 0 := by
  by_cases ht : t = 0
  · subst ht
    rw [ite_eq_left rfl, Padic.prueferTupleChar_zero]
    exact crossHaarIntegralCLM_const p r hpK 1
  · rw [ite_eq_right ht]
    rcases Function.ne_iff.mp ht with ⟨i₀, hi₀⟩
    let e : Fin r → ℤ_[p] := Pi.single i₀ 1
    have hshift : (Padic.prueferTupleChar p ψ t).comp
        ⟨fun z ↦ z + e, continuous_id.add continuous_const⟩ =
        (Padic.prueferTupleChar p ψ t e) • Padic.prueferTupleChar p ψ t := by
      ext z
      change Padic.prueferTupleChar p ψ t (z + e) =
        Padic.prueferTupleChar p ψ t e * Padic.prueferTupleChar p ψ t z
      rw [Padic.prueferTupleChar_translate, mul_comm]
    have hinv := crossHaarIntegralCLM_translate p r hpK (Padic.prueferTupleChar p ψ t) e
    rw [hshift, map_smul, smul_eq_mul] at hinv
    have hchar_e : Padic.prueferTupleChar p ψ t e ≠ 1 := by
      have hdot : Padic.prueferDotFract p t e = t i₀ := by
        rw [Padic.prueferDotFract, Finset.sum_eq_single i₀]
        · simp [e]
        · intro j _ hji
          simp [e, Pi.single_eq_of_ne hji]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i₀))
      rw [Padic.prueferTupleChar_apply, hdot]
      intro h1
      have hunit : Additive.toMul (ψ (t i₀)) = (1 : Kˣ) := Units.ext h1
      have hψ0 : ψ (t i₀) = ψ 0 := by
        rw [map_zero]
        exact Additive.toMul.injective hunit
      exact hi₀ (hψ hψ0)
    have hzero : (Padic.prueferTupleChar p ψ t e - 1) *
        crossHaarIntegralCLM p r hpK (Padic.prueferTupleChar p ψ t) = 0 := by
      rw [sub_mul, one_mul, hinv, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_e)

/-! ### 3. Cross-Characteristic Fourier Isometry and Discrete Convolution -/

/-- Cross-characteristic `(p, K)`-adic Fourier coefficient
`f̂(t) = ∫_{ℤ_p^r} f(z) ψ(-{t · z}_p) dz`. -/
noncomputable def crossFourierCoeff (hpK : ‖(p : K)‖ = 1)
    (ψ : Padic.PrueferDual p →+ Additive Kˣ) (f : C(Fin r → ℤ_[p], K))
    (t : Fin r → Padic.PrueferDual p) : K :=
  crossHaarIntegralCLM p r hpK (f * Padic.prueferTupleChar p ψ (-t))

theorem crossFourierCoeff_add (hpK : ‖(p : K)‖ = 1) (ψ : Padic.PrueferDual p →+ Additive Kˣ)
    (f g : C(Fin r → ℤ_[p], K)) (t : Fin r → Padic.PrueferDual p) :
    crossFourierCoeff p r hpK ψ (f + g) t =
      crossFourierCoeff p r hpK ψ f t + crossFourierCoeff p r hpK ψ g t := by
  rw [crossFourierCoeff, crossFourierCoeff, crossFourierCoeff, add_mul, map_add]

theorem crossFourierCoeff_smul (hpK : ‖(p : K)‖ = 1) (ψ : Padic.PrueferDual p →+ Additive Kˣ)
    (c : K) (f : C(Fin r → ℤ_[p], K)) (t : Fin r → Padic.PrueferDual p) :
    crossFourierCoeff p r hpK ψ (c • f) t = c * crossFourierCoeff p r hpK ψ f t := by
  rw [crossFourierCoeff, crossFourierCoeff, smul_mul_assoc, map_smul, smul_eq_mul]

theorem norm_crossFourierCoeff_le (hpK : ‖(p : K)‖ = 1) (ψ : Padic.PrueferDual p →+ Additive Kˣ)
    (f : C(Fin r → ℤ_[p], K)) (t : Fin r → Padic.PrueferDual p) :
    ‖crossFourierCoeff p r hpK ψ f t‖ ≤ ‖f‖ := by
  refine (norm_crossHaarIntegralCLM_apply_le p r hpK _).trans ?_
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_
  rw [ContinuousMap.mul_apply, norm_mul, Padic.norm_prueferTupleChar_apply_eq_one, mul_one]
  exact f.norm_coe_le_norm z

@[simp]
theorem crossFourierCoeff_prueferTupleChar (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (s t : Fin r → Padic.PrueferDual p) :
    crossFourierCoeff p r hpK ψ (Padic.prueferTupleChar p ψ s) t =
      if t = s then 1 else 0 := by
  rw [crossFourierCoeff, ← Padic.prueferTupleChar_add,
    crossHaarIntegralCLM_prueferTupleChar p r hpK hψ]
  have hiff : s + -t = 0 ↔ t = s := by
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]
  exact if_congr hiff rfl rfl

private lemma crossFourierCoeff_eq_zero_of_appr_invariant (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    {g : C(Fin r → ℤ_[p], K)} {N : ℕ}
    (hg : ∀ z : Fin r → ℤ_[p], g (fun i ↦ ((z i).appr N : ℤ_[p])) = g z)
    {t : Fin r → Padic.PrueferDual p} (ht : t ∉ Padic.PrueferDual.boxLevelSet p r N) :
    crossFourierCoeff p r hpK ψ g t = 0 := by
  rw [Padic.PrueferDual.mem_boxLevelSet_iff] at ht
  push Not at ht
  rcases ht with ⟨i₀, hi₀⟩
  let a : Fin r → ℤ_[p] := Pi.single i₀ ((p : ℤ_[p]) ^ N)
  have hg_shift : ∀ z : Fin r → ℤ_[p], g (z + a) = g z := by
    intro z
    rw [← hg (z + a), ← hg z]
    congr 1
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [Pi.add_apply, a, Pi.single_eq_same]
      have hker : (p : ℤ_[p]) ^ N ∈ RingHom.ker (toZModPow (p := p) N) :=
        (ker_toZModPow (p := p) N).symm ▸ Ideal.mem_span_singleton_self _
      have hmod : toZModPow N (z i + (p : ℤ_[p]) ^ N) = toZModPow N (z i) := by
        rw [map_add, RingHom.mem_ker.mp hker, add_zero]
      have happr_eq : (z i + (p : ℤ_[p]) ^ N).appr N = (z i).appr N := by
        simpa only [val_toZModPow_eq_appr] using congrArg ZMod.val hmod
      rw [happr_eq]
    · simp [a, Pi.single_eq_of_ne hi]
  have hshift_prod : (g * Padic.prueferTupleChar p ψ (-t)).comp
      ⟨fun z ↦ z + a, continuous_id.add continuous_const⟩ =
      (Padic.prueferTupleChar p ψ (-t) a) • (g * Padic.prueferTupleChar p ψ (-t)) := by
    ext z
    change g (z + a) * Padic.prueferTupleChar p ψ (-t) (z + a) =
      Padic.prueferTupleChar p ψ (-t) a * (g z * Padic.prueferTupleChar p ψ (-t) z)
    rw [hg_shift z, Padic.prueferTupleChar_translate]
    ring
  have hinv := crossHaarIntegralCLM_translate p r hpK (g * Padic.prueferTupleChar p ψ (-t)) a
  rw [hshift_prod, map_smul, smul_eq_mul] at hinv
  have hchar_ne : Padic.prueferTupleChar p ψ (-t) a ≠ 1 := by
    have hdot : Padic.prueferDotFract p (-t) a = -((p ^ N) • t i₀) := by
      rw [Padic.prueferDotFract_neg_left, Padic.prueferDotFract, Finset.sum_eq_single i₀]
      · simp only [a, Pi.single_eq_same, PadicInt.coe_pow, PadicInt.coe_natCast]
        have hmul_eq : ((t i₀).val : ℚ_[p]) * (p : ℚ_[p]) ^ N =
            (p ^ N) • ((t i₀).val : ℚ_[p]) := by
          rw [nsmul_eq_mul]
          push_cast
          ring
        rw [hmul_eq, map_nsmul, Padic.fractPart_coe_prueferDual]
      · intro j _ hji
        simp [a, Pi.single_eq_of_ne hji]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i₀))
    have hnsmul_ne : (p ^ N) • t i₀ ≠ 0 := by
      intro h0
      apply hi₀
      rw [Padic.PrueferDual.mem_levelSet_iff]
      have hval := congrArg Padic.PrueferDual.val h0
      rw [Padic.PrueferDual.val_nsmul, Padic.PrueferDual.val_zero, Int.fract_eq_zero_iff] at hval
      rcases hval with ⟨k, hk⟩
      have heq : (t i₀).val * (p : ℚ) ^ N = (k : ℚ) := by
        simpa [mul_comm] using hk.symm
      rw [heq]
      exact Rat.den_intCast k
    rw [Padic.prueferTupleChar_apply, hdot]
    intro h1
    have hunit : Additive.toMul (ψ (-((p ^ N) • t i₀))) = (1 : Kˣ) := Units.ext h1
    have hψ0 : ψ (-((p ^ N) • t i₀)) = ψ 0 := by
      rw [map_zero]
      exact Additive.toMul.injective hunit
    exact neg_ne_zero.mpr hnsmul_ne (hψ hψ0)
  have hzero : (Padic.prueferTupleChar p ψ (-t) a - 1) * crossFourierCoeff p r hpK ψ g t = 0 := by
    rw [crossFourierCoeff, sub_mul, one_mul, hinv, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hchar_ne)

/-- Cofinite vanishing of cross-characteristic Fourier coefficients of continuous functions. -/
theorem tendsto_crossFourierCoeff_cofinite (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f : C(Fin r → ℤ_[p], K)) :
    Tendsto (crossFourierCoeff p r hpK ψ f) cofinite (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_pow_neg_lt p hδ
  let fN : C(Fin r → ℤ_[p], K) :=
    f.comp ⟨fun z : Fin r → ℤ_[p] ↦ fun i : Fin r ↦ ((z i).appr N : ℤ_[p]),
      continuous_pi fun i ↦ (continuous_of_discreteTopology (f := fun m : ℕ ↦ (m : ℤ_[p]))).comp
        ((continuous_appr N).comp (continuous_apply i))⟩
  have hfN_inv : ∀ z : Fin r → ℤ_[p], fN (fun i ↦ ((z i).appr N : ℤ_[p])) = fN z := by
    intro z
    change f (fun i ↦ ((((z i).appr N : ℤ_[p]).appr N : ℕ) : ℤ_[p])) =
      f (fun i ↦ ((z i).appr N : ℤ_[p]))
    congr 1
    ext i
    rw [appr_natCast, Nat.mod_eq_of_lt ((z i).appr_lt N)]
  have hnorm_diff : ‖f - fN‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun z ↦ ?_
    change ‖f z - f (fun i ↦ ((z i).appr N : ℤ_[p]))‖ ≤ ε / 2
    rw [← dist_eq_norm]
    refine (hf (lt_of_le_of_lt
      ((dist_pi_le_iff (r := (p : ℝ) ^ (-N : ℤ)) (by positivity)).mpr fun i ↦ ?_) hN)).le
    rw [dist_eq_norm]
    exact norm_sub_appr_le_of_le (z i) le_rfl
  refine (Padic.PrueferDual.boxLevelSet p r N).finite_toSet.subset fun t ht ↦ ?_
  by_contra ht_not
  have hzero := crossFourierCoeff_eq_zero_of_appr_invariant p r hpK hψ hfN_inv ht_not
  have hfeq : crossFourierCoeff p r hpK ψ f t = crossFourierCoeff p r hpK ψ (f - fN) t := by
    have hadd := crossFourierCoeff_add p r hpK ψ (f - fN) fN t
    rw [sub_add_cancel, hzero, add_zero] at hadd
    exact hadd
  apply ht
  rw [hfeq]
  exact lt_of_le_of_lt (norm_crossFourierCoeff_le p r hpK ψ (f - fN) t)
    (lt_of_le_of_lt hnorm_diff (half_lt_self hε))

/-- **Cross-Characteristic Fourier Inversion**: every `f ∈ C(Fin r → ℤ_[p], K)` is the
unconditionally uniformly convergent sum of `crossFourierCoeff f t • prueferTupleChar t`. -/
theorem hasSum_crossFourier (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f : C(Fin r → ℤ_[p], K)) :
    HasSum (fun t : Fin r → Padic.PrueferDual p ↦
      crossFourierCoeff p r hpK ψ f t • Padic.prueferTupleChar p ψ t) f := by
  have hC := NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero
    (f := fun t : Fin r → Padic.PrueferDual p ↦
      crossFourierCoeff p r hpK ψ f t • Padic.prueferTupleChar p ψ t) (by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_smul, Padic.norm_prueferTupleChar_eq_one, mul_one] using
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_crossFourierCoeff_cofinite p r hpK hψ f))
  refine tendsto_nhds_of_cauchySeq_of_subseq hC
    (Padic.PrueferDual.tendsto_boxLevelSet_atTop p r) ?_
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε / 2) (half_pos hε)
  obtain ⟨k, hk⟩ := exists_pow_neg_lt p hδ
  filter_upwards [eventually_ge_atTop k] with N hN z
  let K_Nz : C(Fin r → ℤ_[p], K) :=
    { toFun w := if ∀ i : Fin r, (w i).appr N = (z i).appr N then (p : K) ^ (r * N) else 0
      continuous_toFun := by
        have hproj : Continuous (fun w : Fin r → ℤ_[p] ↦ fun i : Fin r ↦ (w i).appr N) :=
          continuous_pi fun i ↦ (continuous_appr N).comp (continuous_apply i)
        have hdisc : Continuous (fun m : Fin r → ℕ ↦
            if ∀ i : Fin r, m i = (z i).appr N then (p : K) ^ (r * N) else 0) :=
          continuous_of_discreteTopology
        exact (hdisc.comp hproj).congr fun _ ↦ rfl }
  have hKN_eq : ∑ t ∈ Padic.PrueferDual.boxLevelSet p r N,
      (Padic.prueferTupleChar p ψ t z) • Padic.prueferTupleChar p ψ (-t) = K_Nz := by
    ext w
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hterm : ∀ t : Fin r → Padic.PrueferDual p,
        Padic.prueferTupleChar p ψ t z * Padic.prueferTupleChar p ψ (-t) w =
          Padic.prueferTupleChar p ψ t (z - w) := by
      intro t
      rw [Padic.prueferTupleChar_apply, Padic.prueferTupleChar_apply,
        Padic.prueferTupleChar_apply, Padic.prueferDotFract_neg_left,
        Padic.prueferDotFract_sub_right, map_sub, map_neg, sub_eq_add_neg, toMul_add,
        Units.val_mul]
    simp_rw [hterm]
    rw [Padic.sum_boxLevelSet_prueferTupleChar_eq p hψ N (z - w)]
    change (if ∀ i : Fin r, toZModPow N (z i - w i) = 0 then (p : K) ^ (r * N) else 0) =
      if ∀ i : Fin r, (w i).appr N = (z i).appr N then (p : K) ^ (r * N) else 0
    refine if_congr (forall_congr' fun i ↦ ?_) rfl rfl
    rw [map_sub, sub_eq_zero]
    constructor
    · intro heq
      have hval := congrArg ZMod.val heq.symm
      simpa only [val_toZModPow_eq_appr] using hval
    · intro happr
      rw [toZModPow_eq_natCast_appr, toZModPow_eq_natCast_appr, happr]
  have hKN_int : crossHaarIntegralCLM p r hpK K_Nz = 1 := by
    rw [crossHaarIntegralCLM_eq_approx_of_appr_invariant p r hpK (M := N)]
    · rw [crossHaarApprox]
      have hmem : (fun i : Fin r ↦ (z i).appr N) ∈ natBox r (p ^ N) :=
        mem_natBox_iff.mpr fun i ↦ (z i).appr_lt N
      rw [Finset.sum_eq_single (fun i : Fin r ↦ (z i).appr N)]
      · change ((p : K) ^ (r * N))⁻¹ *
          (if ∀ i : Fin r, (((z i).appr N : ℤ_[p]).appr N) = (z i).appr N then
            (p : K) ^ (r * N) else 0) = 1
        rw [ite_eq_left]
        · exact inv_mul_cancel₀ (pow_p_ne_zero hpK (r * N))
        · intro i
          rw [appr_natCast, Nat.mod_eq_of_lt ((z i).appr_lt N)]
      · intro m hm hne
        rw [mem_natBox_iff] at hm
        change (if ∀ i : Fin r, ((m i : ℤ_[p]).appr N) = (z i).appr N then
          (p : K) ^ (r * N) else 0) = 0
        rw [ite_eq_right]
        intro hall
        apply hne
        ext i
        have hi := hall i
        rwa [appr_natCast, Nat.mod_eq_of_lt (hm i)] at hi
      · intro hnot
        exact False.elim (hnot hmem)
    · intro w
      change (if ∀ i : Fin r, (((w i).appr N : ℤ_[p]).appr N) = (z i).appr N then
        (p : K) ^ (r * N) else 0) =
        if ∀ i : Fin r, (w i).appr N = (z i).appr N then (p : K) ^ (r * N) else 0
      refine if_congr (forall_congr' fun i ↦ ?_) rfl rfl
      rw [appr_natCast, Nat.mod_eq_of_lt ((w i).appr_lt N)]
  have hpartial : (∑ t ∈ Padic.PrueferDual.boxLevelSet p r N,
      crossFourierCoeff p r hpK ψ f t • Padic.prueferTupleChar p ψ t) z =
      crossHaarIntegralCLM p r hpK (f * K_Nz) := by
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      crossFourierCoeff]
    have hterm : ∀ t : Fin r → Padic.PrueferDual p,
        crossHaarIntegralCLM p r hpK (f * Padic.prueferTupleChar p ψ (-t)) *
          Padic.prueferTupleChar p ψ t z =
        crossHaarIntegralCLM p r hpK
          (f * ((Padic.prueferTupleChar p ψ t z) • Padic.prueferTupleChar p ψ (-t))) := by
      intro t
      rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
    simp_rw [hterm]
    rw [← map_sum, ← Finset.mul_sum, hKN_eq]
  have hfz : f z = crossHaarIntegralCLM p r hpK
      (ContinuousMap.const (Fin r → ℤ_[p]) (f z) * K_Nz) := by
    have hsmul : ContinuousMap.const (Fin r → ℤ_[p]) (f z) * K_Nz = (f z) • K_Nz := by
      ext w
      rfl
    rw [hsmul, map_smul, smul_eq_mul, hKN_int, mul_one]
  change dist (f z) ((∑ t ∈ Padic.PrueferDual.boxLevelSet p r N,
    crossFourierCoeff p r hpK ψ f t • Padic.prueferTupleChar p ψ t) z) < ε
  rw [dist_eq_norm, hpartial]
  conv_lhs => rw [hfz]
  rw [← map_sub, ← sub_mul]
  refine lt_of_le_of_lt (norm_crossHaarIntegralCLM_apply_le p r hpK _) ?_
  refine lt_of_le_of_lt
    ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun w₀ ↦ ?_) (half_lt_self hε)
  change ‖(f z - f w₀) *
    (if ∀ i : Fin r, (w₀ i).appr N = (z i).appr N then (p : K) ^ (r * N) else 0)‖ ≤ ε / 2
  by_cases hw_congr : ∀ i : Fin r, (w₀ i).appr N = (z i).appr N
  · rw [ite_eq_left hw_congr, norm_mul, norm_pow, hpK, one_pow, mul_one, ← dist_eq_norm]
    refine (hf (lt_of_le_of_lt
      ((dist_pi_le_iff (r := (p : ℝ) ^ (-k : ℤ)) (by positivity)).mpr fun i ↦ ?_) hk)).le
    rw [dist_eq_norm]
    have happr0 : (z i - w₀ i).appr k = 0 := by
      have hmodN : toZModPow N (z i - w₀ i) = 0 := by
        rw [map_sub, toZModPow_eq_natCast_appr, toZModPow_eq_natCast_appr, hw_congr i, sub_self]
      rcases Ideal.mem_span_singleton.mp ((ker_toZModPow (p := p) N) ▸ RingHom.mem_ker.mpr hmodN)
        with ⟨u, hu⟩
      have hdvd_k : (p : ℤ_[p]) ^ k ∣ z i - w₀ i :=
        dvd_trans (pow_dvd_pow (p : ℤ_[p]) hN) ⟨u, hu⟩
      have hmodk : toZModPow k (z i - w₀ i) = 0 :=
        RingHom.mem_ker.mp ((ker_toZModPow (p := p) k).symm ▸ Ideal.mem_span_singleton.mpr hdvd_k)
      simpa only [val_toZModPow_eq_appr, ZMod.val_zero] using congrArg ZMod.val hmodk
    simpa using (appr_eq_iff_norm_sub_le _ (pow_pos hp.out.pos k)).mp happr0
  · rw [ite_eq_right hw_congr, mul_zero, norm_zero]; exact (half_pos hε).le

/-- Cross-characteristic Fourier synthesis series `z ↦ ∑' t, c t • prueferTupleChar t z`. -/
noncomputable def crossFourierSeries (ψ : Padic.PrueferDual p →+ Additive Kˣ)
    (c : (Fin r → Padic.PrueferDual p) → K) : C(Fin r → ℤ_[p], K) :=
  ∑' t : Fin r → Padic.PrueferDual p, c t • Padic.prueferTupleChar p ψ t

theorem hasSum_crossFourierSeries (ψ : Padic.PrueferDual p →+ Additive Kˣ)
    {c : (Fin r → Padic.PrueferDual p) → K} (hc : Tendsto c cofinite (𝓝 0)) :
    HasSum (fun t : Fin r → Padic.PrueferDual p ↦ c t • Padic.prueferTupleChar p ψ t)
      (crossFourierSeries p r ψ c) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_).hasSum
  rw [tendsto_zero_iff_norm_tendsto_zero] at hc ⊢
  simpa only [norm_smul, Padic.norm_prueferTupleChar_eq_one, mul_one] using hc

theorem crossFourierCoeff_crossFourierSeries (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    {c : (Fin r → Padic.PrueferDual p) → K} (hc : Tendsto c cofinite (𝓝 0))
    (t : Fin r → Padic.PrueferDual p) :
    crossFourierCoeff p r hpK ψ (crossFourierSeries p r ψ c) t = c t := by
  let mulMap : C(Fin r → ℤ_[p], K) →ₗ[K] C(Fin r → ℤ_[p], K) :=
    { toFun f := f * Padic.prueferTupleChar p ψ (-t)
      map_add' f g := add_mul f g _
      map_smul' a f := smul_mul_assoc a f _ }
  let L : C(Fin r → ℤ_[p], K) →L[K] K :=
    (crossHaarIntegralCLM p r hpK).comp (mulMap.mkContinuous 1 fun f ↦ by
      dsimp only [mulMap, LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun z ↦ ?_
      rw [ContinuousMap.mul_apply, norm_mul, Padic.norm_prueferTupleChar_apply_eq_one, mul_one]
      exact f.norm_coe_le_norm z)
  have hsum := L.hasSum (hasSum_crossFourierSeries p r ψ hc)
  have hterm : ∀ s : Fin r → Padic.PrueferDual p,
      L (c s • Padic.prueferTupleChar p ψ s) = if t = s then c s else 0 := fun s ↦ by
    rw [map_smul, smul_eq_mul]
    change c s * crossFourierCoeff p r hpK ψ (Padic.prueferTupleChar p ψ s) t = _
    rw [crossFourierCoeff_prueferTupleChar p r hpK hψ s t]; split_ifs <;> simp
  simp_rw [hterm] at hsum; refine hsum.unique ?_
  convert hasSum_ite_eq t (c t) using 2 with s
  rcases eq_or_ne s t with rfl | hne
  · simp
  · simp [hne, hne.symm]

/-- **Cross-Characteristic Fourier Isometric Isomorphism**: when `‖(p : K)‖ = 1` and `ψ` is an
injective Prüfer character into `Kˣ`, `crossFourierCoeff` gives a linear isometric isomorphism
`C(Fin r → ℤ_[p], K) ≃ₗᵢ[K] C₀(Fin r → PrueferDual p, K)`. -/
noncomputable def crossFourierEquiv (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ) :
    C(Fin r → ℤ_[p], K) ≃ₗᵢ[K] C₀(Fin r → Padic.PrueferDual p, K) where
  toFun f := ZeroAtInftyContinuousMap.mkOfDiscrete (crossFourierCoeff p r hpK ψ f)
    (tendsto_crossFourierCoeff_cofinite p r hpK hψ f)
  invFun c := crossFourierSeries p r ψ c
  map_add' f g := by
    ext t
    simp [crossFourierCoeff_add p r hpK ψ f g t]
  map_smul' a f := by
    ext t
    simp [crossFourierCoeff_smul p r hpK ψ a f t]
  left_inv f := by
    simpa [crossFourierSeries] using (hasSum_crossFourier p r hpK hψ f).tsum_eq
  right_inv c := ZeroAtInftyContinuousMap.ext fun t ↦ by
    simpa using crossFourierCoeff_crossFourierSeries p r hpK hψ c.tendsto_cofinite t
  norm_map' f := by
    simp only [LinearEquiv.coe_mk, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine le_antisymm (BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun t ↦ ?_) ?_
    · simpa using norm_crossFourierCoeff_le p r hpK ψ f t
    conv_lhs => rw [← (hasSum_crossFourier p r hpK hψ f).tsum_eq]
    refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun t ↦ ?_)
    rw [norm_smul, Padic.norm_prueferTupleChar_eq_one, mul_one]
    refine le_trans (le_of_eq ?_) (BoundedContinuousFunction.norm_coe_le_norm _ t)
    simp

@[simp]
theorem crossFourierEquiv_apply (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f : C(Fin r → ℤ_[p], K)) (t : Fin r → Padic.PrueferDual p) :
    crossFourierEquiv p r hpK hψ f t = crossFourierCoeff p r hpK ψ f t :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) t

@[simp]
theorem crossFourierEquiv_one (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ) :
    crossFourierEquiv p r hpK hψ 1 = ZeroAtInftyContinuousMap.single 0 1 := by
  ext t
  rw [crossFourierEquiv_apply, ← Padic.prueferTupleChar_zero p ψ,
    crossFourierCoeff_prueferTupleChar p r hpK hψ 0 t, ZeroAtInftyContinuousMap.single_apply]

/-- Discrete convolution `(a * b)(t) = ∑' s, a(t - s) * b(s)` on `C₀(G, K)` over any discrete
additive commutative group `G`. -/
noncomputable def prueferDiscreteConv {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (a b : C₀(G, K)) : C₀(G, K) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun t : G ↦ ∑' s : G, a (t - s) * b s) <| by
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
    let M : ℝ := max 1 (max ‖a‖ ‖b‖)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
    have hSa : {u : G | ¬ ‖a u‖ < δ}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp a.tendsto_cofinite δ hδ)
    have hSb : {s : G | ¬ ‖b s‖ < δ}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp b.tendsto_cofinite δ hδ)
    refine ((hSa.prod hSb).image fun q : G × G ↦ q.1 + q.2).subset fun t ht ↦ ?_
    by_contra ht_not
    apply ht
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le fun s : G ↦ a (t - s) * b s) ?_
    have hbound : ∀ s : G, ‖a (t - s) * b s‖ ≤ ε / 2 := by
      intro s
      rw [norm_mul]
      by_cases hs : ‖b s‖ < δ
      · have haM : ‖a (t - s)‖ ≤ M :=
          (a.norm_coe_le_norm (t - s)).trans ((le_max_left ‖a‖ ‖b‖).trans (le_max_right 1 _))
        calc
          ‖a (t - s)‖ * ‖b s‖ ≤ M * δ := mul_le_mul haM hs.le (norm_nonneg _) hM_pos.le
          _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
      · have hts : ‖a (t - s)‖ < δ := by
          by_contra hna
          exact ht_not ⟨(t - s, s), ⟨hna, hs⟩, sub_add_cancel t s⟩
        have hbM : ‖b s‖ ≤ M :=
          (b.norm_coe_le_norm s).trans ((le_max_right ‖a‖ ‖b‖).trans (le_max_right 1 _))
        calc
          ‖a (t - s)‖ * ‖b s‖ ≤ δ * M := mul_le_mul hts.le hbM (norm_nonneg _) hδ.le
          _ = ε / 2 := by dsimp [δ]; field_simp [hM_pos.ne']
    exact lt_of_le_of_lt (ciSup_le hbound) (half_lt_self hε)

omit [CompleteSpace K] in
@[simp]
theorem prueferDiscreteConv_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (a b : C₀(G, K)) (t : G) :
    prueferDiscreteConv a b t = ∑' s : G, a (t - s) * b s :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) t

/-- **Cross-Characteristic Convolution Theorem**: `crossFourierEquiv` sends pointwise products in
`C(Fin r → ℤ_[p], K)` to discrete convolutions in `C₀(Fin r → PrueferDual p, K)`. -/
theorem crossFourierEquiv_mul (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f g : C(Fin r → ℤ_[p], K)) :
    crossFourierEquiv p r hpK hψ (f * g) =
      prueferDiscreteConv (crossFourierEquiv p r hpK hψ f) (crossFourierEquiv p r hpK hψ g) := by
  ext t; rw [crossFourierEquiv_apply, prueferDiscreteConv_apply]
  let mulMap : C(Fin r → ℤ_[p], K) →ₗ[K] C(Fin r → ℤ_[p], K) :=
    { toFun h := f * h * Padic.prueferTupleChar p ψ (-t)
      map_add' h₁ h₂ := by ext z; simp [mul_add, add_mul]
      map_smul' c h := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }
  let L : C(Fin r → ℤ_[p], K) →L[K] K :=
    (crossHaarIntegralCLM p r hpK).comp (mulMap.mkContinuous ‖f‖ fun h ↦ by
      dsimp only [mulMap, LinearMap.coe_mk, AddHom.coe_mk]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg h))).mpr fun z ↦ ?_
      rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, norm_mul, norm_mul,
        Padic.norm_prueferTupleChar_apply_eq_one, mul_one]
      exact mul_le_mul (f.norm_coe_le_norm z) (h.norm_coe_le_norm z)
        (norm_nonneg _) (norm_nonneg f))
  have hL_sum := L.hasSum (hasSum_crossFourier p r hpK hψ g)
  have hterm : ∀ s : Fin r → Padic.PrueferDual p,
      L (crossFourierCoeff p r hpK ψ g s • Padic.prueferTupleChar p ψ s) =
        crossFourierEquiv p r hpK hψ f (t - s) * crossFourierEquiv p r hpK hψ g s := fun s ↦ by
    rw [map_smul, smul_eq_mul, crossFourierEquiv_apply, crossFourierEquiv_apply]
    change crossFourierCoeff p r hpK ψ g s *
      crossHaarIntegralCLM p r hpK
        (f * Padic.prueferTupleChar p ψ s * Padic.prueferTupleChar p ψ (-t)) = _
    have hchar : Padic.prueferTupleChar p ψ s * Padic.prueferTupleChar p ψ (-t) =
        Padic.prueferTupleChar p ψ (-(t - s)) := by
      rw [← Padic.prueferTupleChar_add]; congr 1; abel
    rw [mul_assoc, hchar, mul_comm]; rfl
  simp_rw [hterm] at hL_sum; exact hL_sum.tsum_eq.symm

/-! ### 4. Multivariate Vector-Valued Non-Archimedean Wiener Tauberian Theorem -/

private def vecCoordProj {d : ℕ} (i : Fin d) (f : C(Fin r → ℤ_[p], Fin d → K)) :
    C(Fin r → ℤ_[p], K) :=
  ⟨fun z ↦ f z i, (continuous_apply i).comp f.continuous⟩

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
private lemma vecCoordProj_apply {d : ℕ} (i : Fin d) (f : C(Fin r → ℤ_[p], Fin d → K))
    (z : Fin r → ℤ_[p]) : vecCoordProj p r i f z = f z i := rfl

private def c0CoordProj {G : Type*} [TopologicalSpace G] [DiscreteTopology G] {d : ℕ} (i : Fin d)
    (c : C₀(G, Fin d → K)) : C₀(G, K) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun t ↦ c t i) <|
    NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦
      (NormedAddGroup.tendsto_nhds_zero.mp c.tendsto_cofinite ε hε).mono fun t ht ↦
        lt_of_le_of_lt (norm_le_pi_norm (c t) i) ht

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
private lemma c0CoordProj_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G] {d : ℕ}
    (i : Fin d) (c : C₀(G, Fin d → K)) (t : G) : c0CoordProj i c t = c t i :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) t

private def c0OfCoords {G : Type*} [TopologicalSpace G] [DiscreteTopology G] {d : ℕ}
    (g : Fin d → C₀(G, K)) : C₀(G, Fin d → K) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun t i ↦ g i t) <| by
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
    have hfin : ∀ i : Fin d, {t : G | ¬ ‖g i t‖ < ε / 2}.Finite := fun i ↦
      eventually_cofinite.mp
        (NormedAddGroup.tendsto_nhds_zero.mp (g i).tendsto_cofinite (ε / 2) (half_pos hε))
    refine (Set.finite_iUnion hfin).subset fun t ht ↦ ?_
    by_contra hni; apply ht
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ ?_)
      (half_lt_self hε)
    by_contra hlt_i; exact hni (Set.mem_iUnion.mpr ⟨i, fun hlt ↦ hlt_i hlt.le⟩)

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
private lemma c0OfCoords_apply {G : Type*} [TopologicalSpace G] [DiscreteTopology G] {d : ℕ}
    (g : Fin d → C₀(G, K)) (t : G) (i : Fin d) : c0OfCoords g t i = g i t :=
  congrFun (congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) t) i

/-- Coordinatewise cross-characteristic Fourier isometric isomorphism on vector-valued continuous
functions `C(Fin r → ℤ_[p], Fin d → K) ≃ₗᵢ[K] C₀(Fin r → PrueferDual p, Fin d → K)`. -/
noncomputable def crossVecFourierEquiv {d : ℕ} (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ) :
    C(Fin r → ℤ_[p], Fin d → K) ≃ₗᵢ[K] C₀(Fin r → Padic.PrueferDual p, Fin d → K) where
  toFun f := c0OfCoords (K := K) fun i ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r i f)
  invFun c :=
    { toFun z i := (crossFourierEquiv p r hpK hψ).symm (c0CoordProj i c) z
      continuous_toFun := continuous_pi fun i ↦
        ((crossFourierEquiv p r hpK hψ).symm (c0CoordProj i c)).continuous }
  map_add' f g := by
    ext t i
    have hproj : vecCoordProj p r i (f + g) = vecCoordProj p r i f + vecCoordProj p r i g := rfl
    simp [hproj, map_add]
  map_smul' a f := by
    ext t i
    have hproj : vecCoordProj p r i (a • f) = a • vecCoordProj p r i f := rfl
    simp [hproj, map_smul]
  left_inv f := by
    ext z i
    have hc : c0CoordProj i (c0OfCoords (K := K)
        fun j ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r j f)) =
        crossFourierEquiv p r hpK hψ (vecCoordProj p r i f) := by ext t; simp
    change ((crossFourierEquiv p r hpK hψ).symm (c0CoordProj i (c0OfCoords (K := K)
        fun j ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r j f)))) z = f z i
    rw [hc, (crossFourierEquiv p r hpK hψ).symm_apply_apply]; rfl
  right_inv c := by
    ext t i
    have hv : vecCoordProj p r i
        { toFun := fun z j ↦ (crossFourierEquiv p r hpK hψ).symm (c0CoordProj j c) z
          continuous_toFun := continuous_pi fun j ↦
            ((crossFourierEquiv p r hpK hψ).symm (c0CoordProj j c)).continuous } =
        (crossFourierEquiv p r hpK hψ).symm (c0CoordProj i c) := by ext z; rfl
    change c0OfCoords (K := K) (fun j ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r j _)) t i =
      c t i
    rw [c0OfCoords_apply, hv, (crossFourierEquiv p r hpK hψ).apply_symm_apply, c0CoordProj_apply]
  norm_map' f := by
    let g : C₀(Fin r → Padic.PrueferDual p, Fin d → K) :=
      c0OfCoords (K := K) fun i ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r i f)
    change ‖g‖ = ‖f‖
    refine le_antisymm
      ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun t ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun i ↦ ?_)
      ((ContinuousMap.norm_le _ (norm_nonneg g)).mpr fun z ↦
        (pi_norm_le_iff_of_nonneg (norm_nonneg g)).mpr fun i ↦ ?_)
    · rw [show g t i = crossFourierEquiv p r hpK hψ (vecCoordProj p r i f) t from
        c0OfCoords_apply _ t i]
      have h1 := (crossFourierEquiv p r hpK hψ (vecCoordProj p r i f)).norm_coe_le_norm t
      have h2 : ‖vecCoordProj p r i f‖ ≤ ‖f‖ :=
        (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun w ↦
          (norm_le_pi_norm (f w) i).trans (f.norm_coe_le_norm w)
      exact h1.trans ((LinearIsometryEquiv.norm_map _ _).trans_le h2)
    · have h1 : ‖f z i‖ ≤ ‖vecCoordProj p r i f‖ := (vecCoordProj p r i f).norm_coe_le_norm z
      have h2 : ‖crossFourierEquiv p r hpK hψ (vecCoordProj p r i f)‖ ≤ ‖g‖ :=
        (ZeroAtInftyContinuousMap.norm_le (norm_nonneg g)).mpr fun t ↦ by
          rw [← show g t i = crossFourierEquiv p r hpK hψ (vecCoordProj p r i f) t from
            c0OfCoords_apply _ t i]
          exact (norm_le_pi_norm (g t) i).trans (g.norm_coe_le_norm t)
      exact h1.trans
        ((LinearIsometryEquiv.norm_map (crossFourierEquiv p r hpK hψ) _).symm.trans_le h2)

@[simp]
theorem crossVecFourierEquiv_apply {d : ℕ} (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f : C(Fin r → ℤ_[p], Fin d → K)) (t : Fin r → Padic.PrueferDual p) (i : Fin d) :
    crossVecFourierEquiv p r hpK hψ f t i =
      crossFourierCoeff p r hpK ψ ⟨fun z ↦ f z i, (continuous_apply i).comp f.continuous⟩ t := by
  change c0OfCoords (K := K)
    (fun j ↦ crossFourierEquiv p r hpK hψ (vecCoordProj p r j f)) t i = _
  rw [c0OfCoords_apply, crossFourierEquiv_apply]; rfl

@[simp]
theorem crossVecFourierEquiv_one {d : ℕ} (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ) :
    crossVecFourierEquiv p r hpK hψ (1 : C(Fin r → ℤ_[p], Fin d → K)) =
      ZeroAtInftyContinuousMap.single 0 1 := by
  ext t i
  have ht := congrFun (congrArg DFunLike.coe (crossFourierEquiv_one p r hpK hψ)) t
  rw [crossVecFourierEquiv_apply, ← crossFourierEquiv_apply p r hpK hψ]
  change crossFourierEquiv p r hpK hψ 1 t = (ZeroAtInftyContinuousMap.single 0 (1 : Fin d → K)) t i
  rw [ht, ZeroAtInftyContinuousMap.single_apply, ZeroAtInftyContinuousMap.single_apply]
  split_ifs <;> rfl

/-- Entrywise discrete convolution on `C₀(Fin r → PrueferDual p, Fin d → K)`. -/
noncomputable def prueferVecConv {p r d : ℕ}
    (a b : C₀(Fin r → Padic.PrueferDual p, Fin d → K)) :
    C₀(Fin r → Padic.PrueferDual p, Fin d → K) :=
  c0OfCoords (K := K) fun i ↦ prueferDiscreteConv (c0CoordProj i a) (c0CoordProj i b)

omit [CompleteSpace K] in
@[simp]
theorem prueferVecConv_apply {p r d : ℕ}
    (a b : C₀(Fin r → Padic.PrueferDual p, Fin d → K))
    (t : Fin r → Padic.PrueferDual p) (i : Fin d) :
    prueferVecConv a b t i = ∑' s : Fin r → Padic.PrueferDual p, a (t - s) i * b s i := by
  change c0OfCoords (K := K)
    (fun j ↦ prueferDiscreteConv (c0CoordProj j a) (c0CoordProj j b)) t i = _
  simp

theorem crossVecFourierEquiv_mul {d : ℕ} (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f g : C(Fin r → ℤ_[p], Fin d → K)) :
    crossVecFourierEquiv p r hpK hψ (f * g) =
      prueferVecConv (crossVecFourierEquiv p r hpK hψ f) (crossVecFourierEquiv p r hpK hψ g) := by
  ext t i; rw [prueferVecConv_apply, crossVecFourierEquiv_apply]
  have hmul := crossFourierEquiv_mul p r hpK hψ (vecCoordProj p r i f) (vecCoordProj p r i g)
  have ht := congrFun (congrArg DFunLike.coe hmul) t
  rw [crossFourierEquiv_apply, prueferDiscreteConv_apply] at ht
  have h1 : ∀ s, (crossVecFourierEquiv p r hpK hψ f) (t - s) i *
      (crossVecFourierEquiv p r hpK hψ g) s i =
      (crossFourierEquiv p r hpK hψ (vecCoordProj p r i f)) (t - s) *
        (crossFourierEquiv p r hpK hψ (vecCoordProj p r i g)) s := fun s ↦ by
    rw [crossVecFourierEquiv_apply, crossVecFourierEquiv_apply,
      crossFourierEquiv_apply, crossFourierEquiv_apply]; rfl
  simp_rw [h1]; exact ht

/-- Translation `(τ_s a)(t) = a(t + s)` with entrywise scaling `c * a(t + s)` on
`C₀(Fin r → PrueferDual p, Fin d → K)`. -/
def prueferVecTranslate {p r d : ℕ} (c : Fin d → K) (s : Fin r → Padic.PrueferDual p)
    (a : C₀(Fin r → Padic.PrueferDual p, Fin d → K)) :
    C₀(Fin r → Padic.PrueferDual p, Fin d → K) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun t i ↦ c i * a (t + s) i) <| by
    have hshift : Tendsto (fun t ↦ a (t + s)) cofinite (𝓝 0) :=
      a.tendsto_cofinite.comp (add_left_injective s).tendsto_cofinite
    refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    let M : ℝ := max 1 ‖c‖
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (NormedAddGroup.tendsto_nhds_zero.mp hshift (ε / (2 * M))
      (div_pos hε (mul_pos zero_lt_two hM))).mono fun t ht ↦ ?_
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ ?_)
      (half_lt_self hε)
    rw [norm_mul]
    have hcM : ‖c i‖ ≤ M := (norm_le_pi_norm c i).trans (le_max_right 1 ‖c‖)
    have ha_lt : ‖a (t + s) i‖ ≤ ε / (2 * M) := (norm_le_pi_norm (a (t + s)) i).trans ht.le
    calc
      ‖c i‖ * ‖a (t + s) i‖ ≤ M * (ε / (2 * M)) := mul_le_mul hcM ha_lt (norm_nonneg _) hM.le
      _ = ε / 2 := by field_simp [hM.ne']

omit [IsUltrametricDist K] [CompleteSpace K] in
@[simp]
theorem prueferVecTranslate_apply {p r d : ℕ} (c : Fin d → K)
    (s t : Fin r → Padic.PrueferDual p)
    (a : C₀(Fin r → Padic.PrueferDual p, Fin d → K)) (i : Fin d) :
    prueferVecTranslate c s a t i = c i * a (t + s) i :=
  congrFun (congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) t) i

/-- **Multivariate Cross-Characteristic Non-Archimedean Wiener Tauberian Theorem**:
for any `f ∈ C(Fin r → ℤ_[p], Fin d → K)` over a complete ultrametric field `K` with
`‖(p : K)‖ = 1` and injective Prüfer character `ψ`, existence of a continuous inverse, existence of
a `C₀` convolution inverse of `f̂`, density of `(Fin d → K)`-weighted translates of `f̂`, and
pointwise nonvanishing `∀ z i, f z i ≠ 0` are mutually equivalent. -/
theorem crossWienerTauberian_iff {d : ℕ} (hpK : ‖(p : K)‖ = 1)
    {ψ : Padic.PrueferDual p →+ Additive Kˣ} (hψ : Function.Injective ψ)
    (f : C(Fin r → ℤ_[p], Fin d → K)) :
    let fHat := crossVecFourierEquiv p r hpK hψ f
    let spanTranslates : Submodule K C₀(Fin r → Padic.PrueferDual p, Fin d → K) :=
      Submodule.span K {u | ∃ (c : Fin d → K) (s : Fin r → Padic.PrueferDual p),
        u = prueferVecTranslate c s fHat}
    ((∃ g : C(Fin r → ℤ_[p], Fin d → K), f * g = 1) ↔
      (∃ b : C₀(Fin r → Padic.PrueferDual p, Fin d → K),
        prueferVecConv fHat b = ZeroAtInftyContinuousMap.single 0 1)) ∧
    ((∃ b : C₀(Fin r → Padic.PrueferDual p, Fin d → K),
        prueferVecConv fHat b = ZeroAtInftyContinuousMap.single 0 1) ↔
      Dense (spanTranslates : Set C₀(Fin r → Padic.PrueferDual p, Fin d → K))) ∧
    (Dense (spanTranslates : Set C₀(Fin r → Padic.PrueferDual p, Fin d → K)) ↔
      ∀ (z : Fin r → ℤ_[p]) (i : Fin d), f z i ≠ 0) := by
  intro fHat spanTranslates
  have h12 : (∃ g : C(Fin r → ℤ_[p], Fin d → K), f * g = 1) ↔
      (∃ b : C₀(Fin r → Padic.PrueferDual p, Fin d → K),
        prueferVecConv fHat b = ZeroAtInftyContinuousMap.single 0 1) := by
    refine ⟨fun ⟨g, hfg⟩ ↦ ⟨crossVecFourierEquiv p r hpK hψ g, ?_⟩, fun ⟨b, hb⟩ ↦
      ⟨(crossVecFourierEquiv p r hpK hψ).symm b, (crossVecFourierEquiv p r hpK hψ).injective ?_⟩⟩
    · rw [← crossVecFourierEquiv_mul p r hpK hψ f g, hfg, crossVecFourierEquiv_one]
    · rw [crossVecFourierEquiv_mul, (crossVecFourierEquiv p r hpK hψ).apply_symm_apply,
        crossVecFourierEquiv_one]
      exact hb
  have h41 : (∀ (z : Fin r → ℤ_[p]) (i : Fin d), f z i ≠ 0) →
      ∃ g : C(Fin r → ℤ_[p], Fin d → K), f * g = 1 := fun hne ↦
    ⟨⟨fun z i ↦ (f z i)⁻¹, continuous_pi fun i ↦
      ((continuous_apply i).comp f.continuous).inv₀ (fun z ↦ hne z i)⟩,
      by ext z i; exact mul_inv_cancel₀ (hne z i)⟩
  have h23 : (∃ b : C₀(Fin r → Padic.PrueferDual p, Fin d → K),
        prueferVecConv fHat b = ZeroAtInftyContinuousMap.single 0 1) →
      Dense (spanTranslates : Set C₀(Fin r → Padic.PrueferDual p, Fin d → K)) := by
    rintro ⟨b, hb⟩
    have hfg : f * (crossVecFourierEquiv p r hpK hψ).symm b = 1 := by
      apply (crossVecFourierEquiv p r hpK hψ).injective
      rw [crossVecFourierEquiv_mul, (crossVecFourierEquiv p r hpK hψ).apply_symm_apply,
        crossVecFourierEquiv_one]
      exact hb
    rw [Metric.dense_iff]; intro target ε hε
    let g0 : C(Fin r → ℤ_[p], Fin d → K) := (crossVecFourierEquiv p r hpK hψ).symm b
    let k : C(Fin r → ℤ_[p], Fin d → K) := (crossVecFourierEquiv p r hpK hψ).symm target
    let h : C(Fin r → ℤ_[p], Fin d → K) := k * g0
    let hHat : C₀(Fin r → Padic.PrueferDual p, Fin d → K) := crossVecFourierEquiv p r hpK hψ h
    have htarget_eq : f * h = k := by
      calc f * (k * g0) = k * (f * g0) := by ring
        _ = k := by rw [hfg, mul_one]
    let Mf : ℝ := max 1 ‖fHat‖
    have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hS : {s : Fin r → Padic.PrueferDual p | ¬ ‖hHat s‖ < ε / (2 * Mf)}.Finite :=
      eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp hHat.tendsto_cofinite
        (ε / (2 * Mf)) (div_pos hε (mul_pos zero_lt_two hMf_pos)))
    rcases (Filter.eventually_atTop.mp
      ((Padic.PrueferDual.tendsto_boxLevelSet_atTop p r).eventually_mem
        (Filter.mem_atTop hS.toFinset))) with ⟨N, hN⟩
    have hbox : hS.toFinset ⊆ Padic.PrueferDual.boxLevelSet p r N := hN N le_rfl
    let approx : C₀(Fin r → Padic.PrueferDual p, Fin d → K) :=
      ∑ s ∈ Padic.PrueferDual.boxLevelSet p r N, prueferVecTranslate (hHat s) (-s) fHat
    refine ⟨approx, ?_, Submodule.sum_mem _ fun s _ ↦ Submodule.subset_span ⟨hHat s, -s, rfl⟩⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have htarget_conv : target = prueferVecConv fHat hHat := by
      have hm := crossVecFourierEquiv_mul p r hpK hψ f h
      rwa [htarget_eq, (crossVecFourierEquiv p r hpK hψ).apply_symm_apply] at hm
    refine lt_of_le_of_lt
      ((ZeroAtInftyContinuousMap.norm_le (half_pos hε).le).mpr fun t ↦
        (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun i ↦ ?_) (half_lt_self hε)
    have happrox_t : approx t i =
        ∑ s ∈ Padic.PrueferDual.boxLevelSet p r N, fHat (t - s) i * hHat s i := by
      have hsum_app : approx t = ∑ s ∈ Padic.PrueferDual.boxLevelSet p r N,
          (prueferVecTranslate (hHat s) (-s) fHat) t := by
        change (↑(∑ s ∈ Padic.PrueferDual.boxLevelSet p r N,
          prueferVecTranslate (hHat s) (-s) fHat) :
            (Fin r → Padic.PrueferDual p) → Fin d → K) t = _
        rw [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      rw [hsum_app, Finset.sum_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [prueferVecTranslate_apply, mul_comm, sub_eq_add_neg]
    have hsummable : Summable (fun s : Fin r → Padic.PrueferDual p ↦
        fHat (t - s) i * hHat s i) := by
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (NormedAddGroup.tendsto_nhds_zero.mpr fun η hη ↦ ?_)
      refine (NormedAddGroup.tendsto_nhds_zero.mp hHat.tendsto_cofinite
        (η / (2 * Mf)) (div_pos hη (mul_pos zero_lt_two hMf_pos))).mono fun s hs ↦ ?_
      rw [norm_mul]
      have hfM : ‖fHat (t - s) i‖ ≤ Mf :=
        ((norm_le_pi_norm (fHat (t - s)) i).trans (fHat.norm_coe_le_norm _)).trans
          (le_max_right 1 _)
      have hhM : ‖hHat s i‖ ≤ η / (2 * Mf) := (norm_le_pi_norm (hHat s) i).trans hs.le
      calc ‖fHat (t - s) i‖ * ‖hHat s i‖ ≤ Mf * (η / (2 * Mf)) :=
            mul_le_mul hfM hhM (norm_nonneg _) hMf_pos.le
        _ = η / 2 := by field_simp [hMf_pos.ne']
        _ < η := half_lt_self hη
    let tail : (Fin r → Padic.PrueferDual p) → K := fun s ↦
      if s ∈ Padic.PrueferDual.boxLevelSet p r N then 0 else fHat (t - s) i * hHat s i
    have hfin_sum : HasSum (fun s : Fin r → Padic.PrueferDual p ↦
        if s ∈ Padic.PrueferDual.boxLevelSet p r N then fHat (t - s) i * hHat s i else 0)
        (approx t i) := by
      have hsum_eq : (∑ s ∈ Padic.PrueferDual.boxLevelSet p r N,
          if s ∈ Padic.PrueferDual.boxLevelSet p r N then fHat (t - s) i * hHat s i else 0) =
          approx t i := by
        rw [happrox_t]
        exact Finset.sum_congr rfl fun s hs ↦ ite_eq_left hs
      rw [← hsum_eq]
      exact hasSum_sum_of_ne_finset_zero fun s hs ↦ ite_eq_right hs
    have htail_sum : HasSum tail (target t i - approx t i) := by
      have hconv_t : target t i = ∑' s, fHat (t - s) i * hHat s i := by
        rw [htarget_conv, prueferVecConv_apply]
      rw [hconv_t]
      refine (hsummable.hasSum.sub hfin_sum).congr_fun fun s ↦ ?_
      by_cases hs : s ∈ Padic.PrueferDual.boxLevelSet p r N
      · dsimp only [tail]; rw [ite_eq_left hs, ite_eq_left hs, sub_self]
      · dsimp only [tail]; rw [ite_eq_right hs, ite_eq_right hs, sub_zero]
    change ‖approx t i - target t i‖ ≤ ε / 2
    rw [← norm_neg, neg_sub, ← htail_sum.tsum_eq]
    refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun s ↦ ?_)
    by_cases hs_in : s ∈ Padic.PrueferDual.boxLevelSet p r N
    · dsimp only [tail]; rw [ite_eq_left hs_in, norm_zero]; exact (half_pos hε).le
    · dsimp only [tail]; rw [ite_eq_right hs_in, norm_mul]
      have hs_lt : ‖hHat s‖ < ε / (2 * Mf) := by
        by_contra hge; exact hs_in (hbox (hS.mem_toFinset.mpr hge))
      have hfM : ‖fHat (t - s) i‖ ≤ Mf :=
        ((norm_le_pi_norm (fHat (t - s)) i).trans (fHat.norm_coe_le_norm _)).trans
          (le_max_right 1 _)
      have hhM : ‖hHat s i‖ ≤ ε / (2 * Mf) := (norm_le_pi_norm (hHat s) i).trans hs_lt.le
      calc ‖fHat (t - s) i‖ * ‖hHat s i‖ ≤ Mf * (ε / (2 * Mf)) :=
            mul_le_mul hfM hhM (norm_nonneg _) hMf_pos.le
        _ = ε / 2 := by field_simp [hMf_pos.ne']
  have h34 : Dense (spanTranslates : Set C₀(Fin r → Padic.PrueferDual p, Fin d → K)) →
      ∀ (z : Fin r → ℤ_[p]) (i : Fin d), f z i ≠ 0 := by
    intro hdense z i hfz0
    have hmem_fact : ∀ u ∈ spanTranslates, ∃ P : C(Fin r → ℤ_[p], Fin d → K),
        (crossVecFourierEquiv p r hpK hψ).symm u = P * f := fun u hu ↦ by
      refine Submodule.span_induction ?_ ⟨0, by simp⟩
        (fun _ _ _ _ ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ ↦ ⟨P₁ + P₂, by rw [map_add, hP₁, hP₂, add_mul]⟩)
        (fun a _ _ ⟨P, hP⟩ ↦ ⟨a • P, by rw [map_smul, hP, smul_mul_assoc]⟩) hu
      rintro _ ⟨c, s, rfl⟩
      let Pc : C(Fin r → ℤ_[p], Fin d → K) :=
        ⟨fun w j ↦ c j * Padic.prueferTupleChar p ψ (-s) w, continuous_pi fun j ↦
          continuous_const.mul (Padic.prueferTupleChar p ψ (-s)).continuous⟩
      refine ⟨Pc, (crossVecFourierEquiv p r hpK hψ).injective ?_⟩
      rw [(crossVecFourierEquiv p r hpK hψ).apply_symm_apply]; ext t j
      rw [prueferVecTranslate_apply, crossVecFourierEquiv_apply, crossVecFourierEquiv_apply]
      change c j * crossHaarIntegralCLM p r hpK
          (vecCoordProj p r j f * Padic.prueferTupleChar p ψ (-(t + s))) =
        crossHaarIntegralCLM p r hpK
          (vecCoordProj p r j (Pc * f) * Padic.prueferTupleChar p ψ (-t))
      have hfun : vecCoordProj p r j (Pc * f) * Padic.prueferTupleChar p ψ (-t) =
          (c j) • (vecCoordProj p r j f * Padic.prueferTupleChar p ψ (-(t + s))) := by
        ext w
        have h1 := congrFun (congrArg DFunLike.coe
          (Padic.prueferTupleChar_add p ψ (-s) (-t))) w
        have hneg : -s + -t = -(t + s) := by abel
        rw [hneg, ContinuousMap.mul_apply] at h1
        change (c j * Padic.prueferTupleChar p ψ (-s) w * f w j) *
            Padic.prueferTupleChar p ψ (-t) w =
          c j * (f w j * Padic.prueferTupleChar p ψ (-(t + s)) w)
        rw [h1]; ring
      rw [hfun, map_smul, smul_eq_mul]
    rcases Metric.dense_iff.mp hdense (ZeroAtInftyContinuousMap.single 0 1) 1 zero_lt_one with
      ⟨u, hu_ball, hu_span⟩
    rcases hmem_fact u hu_span with ⟨P, hP⟩
    rw [Metric.mem_ball, dist_eq_norm, ← (crossVecFourierEquiv p r hpK hψ).symm.norm_map,
      map_sub, hP, ← crossVecFourierEquiv_one p r hpK hψ,
      (crossVecFourierEquiv p r hpK hψ).symm_apply_apply] at hu_ball
    have hlt1 : ‖P z i * f z i - 1‖ < 1 :=
      lt_of_le_of_lt ((norm_le_pi_norm ((P * f - 1) z) i).trans ((P * f - 1).norm_coe_le_norm z))
        hu_ball
    rw [hfz0, mul_zero, zero_sub, norm_neg, norm_one] at hlt1
    exact lt_irrefl 1 hlt1
  exact ⟨h12, ⟨h23, fun hd ↦ h12.mp (h41 (h34 hd))⟩, ⟨h34, fun hne ↦ h23 (h12.mp (h41 hne))⟩⟩

end CrossHaar

end PadicInt
