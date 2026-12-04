module

public import PaperLib.Algebra.Module.FormalGroupsModules.FrobeniusSeries
public import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.RingTheory.PowerSeries.EvalAt

import Mathlib.RingTheory.AdicCompletion.Topology
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Local Field and Power Series Evaluation Bridge for Lubin--Tate Theory

This module provides reusable foundational bridges over nonarchimedean local fields `K₀`, `K`, `L`,
proved under standard Lean axioms:

1. Local-field bridge: `isLubinTateUniformizer_of_irreducible`,
   `exists_isLubinTateUniformizer_of_irreducible`, `isAdicComplete_maximalIdeal_integerRing`, and
   `compactSpace_powerSeries_integerRing`.
2. Shifted quotient power series `shiftQuot` (`X · shiftQuot f = f` when `f.constantCoeff = 0`).
3. Convergent evaluation homomorphism `evalAtHom : PowerSeries R →ₐ[R] 𝒪[L]` at elements of
   `𝓂[L]`, including Weierstrass root equivalence, Galois equivariance (`smul_evalAtHom_map`,
   `smul_evalAtHom`), substitution compatibility (`evalAtHom_subst`), and scalar extension
   (`algebraMap_evalAtHom`).

## Main definitions

* `PaperLib.LubinTate.shiftQuot`: the shifted quotient power series `(f(T) - f(0)) / T` in
  `PowerSeries R`.
* `PaperLib.LubinTate.evalAtHom`: the convergent `R`-algebra evaluation homomorphism
  `PowerSeries R →ₐ[R] 𝒪[L]` at an element of `𝓂[L]`.

## Main results

* `PaperLib.LubinTate.isLubinTateUniformizer_of_irreducible` and
  `PaperLib.LubinTate.exists_isLubinTateUniformizer_of_irreducible`: every irreducible element of
  `𝒪[K₀]` is a Lubin--Tate uniformizer for the residue characteristic and residue degree.
* `PaperLib.LubinTate.isAdicComplete_maximalIdeal_integerRing`: `𝒪[K₀]` is `𝓂[K₀]`-adically
  complete.
* `PaperLib.LubinTate.compactSpace_powerSeries_integerRing`: `PowerSeries 𝒪[K₀]` is compact in the
  coefficientwise product topology.
* `PaperLib.LubinTate.X_mul_shiftQuot` and `PaperLib.LubinTate.constantCoeff_shiftQuot`:
  factorization and constant-coefficient identities for `shiftQuot`.
* `PaperLib.LubinTate.evalAtHom_subst` and
  `PaperLib.LubinTate.evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization`: substitution
  compatibility and Weierstrass root equivalence for `evalAtHom`.
* `PaperLib.LubinTate.smul_evalAtHom_map`, `PaperLib.LubinTate.smul_evalAtHom`, and
  `PaperLib.LubinTate.algebraMap_evalAtHom`: Galois equivariance and scalar-extension
  compatibility of `evalAtHom`.

## References

* J. Coates and A. Wiles, *On the conjecture of Birch and Swinnerton-Dyer*, Invent. Math. 39
  (1977), 223--251.
* R. F. Coleman, *Division values of local fields*, Invent. Math. 53 (1979), 91--116.
* S. Lang, *Cyclotomic Fields I and II*, GTM 121, Springer-Verlag, 1990, Ch. 13.
* K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Appendix B.
-/

public section

open Filter Polynomial ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped PowerSeries.WithPiTopology Topology

namespace PaperLib.LubinTate

/-! ### 1. Local field bridge for `IsLubinTateUniformizer` and adic completeness -/

section LocalFieldBridge

variable {K₀ : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
  [IsNonarchimedeanLocalField K₀]

/-- Every prime element `π : 𝒪[K₀]` of the integer ring of a nonarchimedean local field is a
Lubin--Tate uniformizer for `(p, r)` whenever `CharP 𝓀[K₀] p` and `Nat.card 𝓀[K₀] = p ^ r`. -/
theorem isLubinTateUniformizer_of_irreducible {π : 𝒪[K₀]} (hπ : Irreducible π)
    {p r : ℕ} (hchar : CharP 𝓀[K₀] p) (hcard : Nat.card 𝓀[K₀] = p ^ r) :
    IsLubinTateUniformizer p r π := by
  have : CharP 𝓀[K₀] p := hchar
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite 𝓀[K₀]
  refine IsLubinTateUniformizer.ofIsLocalRing ?_ ?_
    (mem_nonZeroDivisors_iff_ne_zero.2 hπ.ne_zero)
    (hπ.maximalIdeal_eq ▸ Ideal.subset_span rfl)
  · rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff,
      map_natCast, CharP.cast_eq_zero]
  · intro a
    rw [← Ideal.mem_span_singleton, ← hπ.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, map_pow, ← hcard]
    have hpow : (residue 𝒪[K₀] a) ^ Fintype.card 𝓀[K₀] = residue 𝒪[K₀] a :=
      FiniteField.pow_card _
    rw [Fintype.card_eq_nat_card] at hpow
    rw [hpow, sub_self]

/-- The residue field of any nonarchimedean local field has prime-power cardinality `p ^ r` with
`p` prime and `r > 0`, making any prime `π : 𝒪[K₀]` a Lubin--Tate uniformizer. -/
theorem exists_isLubinTateUniformizer_of_irreducible {π : 𝒪[K₀]} (hπ : Irreducible π) :
    ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ CharP 𝓀[K₀] p ∧ Nat.card 𝓀[K₀] = p ^ r ∧
      IsLubinTateUniformizer p r π := by
  let _ : Fintype 𝓀[K₀] := Fintype.ofFinite 𝓀[K₀]
  obtain ⟨p, hchar, r, hp, hcard⟩ := FiniteField.card' 𝓀[K₀]
  rw [Fintype.card_eq_nat_card] at hcard
  exact ⟨p, r.1, hp, r.2, hchar, hcard, isLubinTateUniformizer_of_irreducible hπ hchar hcard⟩

/-- Over a nonarchimedean local field `K₀`, the integer ring `𝒪[K₀]` is `𝓂[K₀]`-adically
complete. -/
theorem isAdicComplete_maximalIdeal_integerRing : IsAdicComplete 𝓂[K₀] 𝒪[K₀] := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := K₀)
  obtain ⟨π, hπ, _⟩ := (TauCeti.isUniformizer_iff_exists_irreducible (K := K₀) ϖ).1 hϖ
  have hHaus : IsHausdorff 𝓂[K₀] 𝒪[K₀] := by
    rw [isHausdorff_iff]
    intro x hx
    have hmem : ∀ n : ℕ, x ∈ 𝓂[K₀] ^ n := fun n ↦ by
      have := SModEq.sub_mem.1 (hx n)
      simpa [Ideal.smul_top_eq_map] using this
    have hbot : x ∈ (⨅ n : ℕ, 𝓂[K₀] ^ n) := Ideal.mem_iInf.2 hmem
    rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing 𝓂[K₀] (Ideal.IsMaximal.ne_top inferInstance),
      Ideal.mem_bot] at hbot
  have hPrec : IsPrecomplete 𝓂[K₀] 𝒪[K₀] := by
    rw [isPrecomplete_iff]
    intro f hf
    have hcauchy : ∀ m n : ℕ, m ≤ n → f n - f m ∈ 𝓂[K₀] ^ m := fun m n hmn ↦ by
      have := SModEq.sub_mem.1 (hf hmn)
      have hsub : f m - f n ∈ 𝓂[K₀] ^ m := by simpa [Ideal.smul_top_eq_map] using this
      simpa [neg_sub] using neg_mem hsub
    have hclosed : ∀ n : ℕ, IsClosed ((𝓂[K₀] ^ n : Ideal 𝒪[K₀]) : Set 𝒪[K₀]) := fun n ↦ by
      have heq : ((𝓂[K₀] ^ n : Ideal 𝒪[K₀]) : Set 𝒪[K₀]) =
          (fun c : 𝒪[K₀] ↦ π ^ n * c) '' Set.univ := by
        ext x
        rw [SetLike.mem_coe, hπ.maximalIdeal_eq, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton, Set.mem_image]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, Set.mem_univ _, hc.symm⟩,
          fun ⟨c, _, hc⟩ ↦ ⟨c, hc.symm⟩⟩
      rw [heq]
      exact (isCompact_univ.image (continuous_const.mul continuous_id)).isClosed
    let S : ℕ → Set 𝒪[K₀] := fun n ↦ {y : 𝒪[K₀] | y - f n ∈ 𝓂[K₀] ^ n}
    have hS_closed : ∀ n, IsClosed (S n) := fun n ↦
      (hclosed n).preimage (continuous_id.sub continuous_const)
    have hS_ne : ∀ n, (S n).Nonempty := fun n ↦ ⟨f n, by simp [S]⟩
    have hS_anti : ∀ n, S (n + 1) ⊆ S n := by
      intro n y hy
      have hy' : y - f (n + 1) ∈ 𝓂[K₀] ^ (n + 1) := hy
      have hpow : 𝓂[K₀] ^ (n + 1) ≤ 𝓂[K₀] ^ n := Ideal.pow_le_pow_right (Nat.le_succ n)
      have heq : y - f n = (y - f (n + 1)) + (f (n + 1) - f n) := by ring
      change y - f n ∈ 𝓂[K₀] ^ n
      rw [heq]
      exact add_mem (hpow hy') (hcauchy n (n + 1) (Nat.le_succ n))
    obtain ⟨L, hL⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hS_anti hS_ne (hS_closed 0).isCompact hS_closed
    refine ⟨L, fun n ↦ ?_⟩
    rw [SModEq.sub_mem]
    have hLn : f n - L ∈ 𝓂[K₀] ^ n := by
      have : L ∈ S n := Set.mem_iInter.1 hL n
      simpa [S, neg_sub] using neg_mem this
    simpa [Ideal.smul_top_eq_map] using hLn
  exact { toIsHausdorff := hHaus, toIsPrecomplete := hPrec }

end LocalFieldBridge

/-- `PowerSeries 𝒪[K₀]` is compact under the coefficientwise product topology (`PiTopology`). -/
theorem compactSpace_powerSeries_integerRing (K₀ : Type*) [Field K₀] [ValuativeRel K₀]
    [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀] :
    CompactSpace (PowerSeries 𝒪[K₀]) := by
  let e : PowerSeries 𝒪[K₀] ≃ₜ (ℕ → 𝒪[K₀]) :=
    { toFun := fun f n ↦ PowerSeries.coeff n f
      invFun := PowerSeries.mk
      left_inv := fun f ↦ by ext n; simp
      right_inv := fun a ↦ by ext n; simp
      continuous_toFun := continuous_pi fun n ↦
        PowerSeries.WithPiTopology.continuous_coeff 𝒪[K₀] n
      continuous_invFun := continuous_iff_continuousAt.2 fun a ↦ by
        rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
        intro d
        simpa using (continuous_apply d).tendsto a }
  exact e.symm.compactSpace

/-! ### 2. Shifted quotient power series -/

section ShiftQuot

/-- The shifted quotient series `g(T) = (f(T) - f(0)) / T`, satisfying `T · g(T) = f(T)` whenever
`f(0) = 0`. -/
@[expose] noncomputable def shiftQuot {R : Type*} [CommRing R] (f : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) f

/-- Multiplying the shifted quotient `shiftQuot f` by `PowerSeries.X` recovers `f` whenever
`f.constantCoeff = 0`. -/
theorem X_mul_shiftQuot {R : Type*} [CommRing R] {f : PowerSeries R}
    (hf₀ : f.constantCoeff = 0) :
    PowerSeries.X * shiftQuot f = f := by
  ext n
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hf₀]
  | succ n => simp [shiftQuot, PowerSeries.coeff_succ_X_mul]

/-- The constant coefficient of `shiftQuot f` equals the linear coefficient
`PowerSeries.coeff 1 f`. -/
theorem constantCoeff_shiftQuot {R : Type*} [CommRing R] (f : PowerSeries R) :
    (shiftQuot f).constantCoeff = PowerSeries.coeff 1 f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [shiftQuot]

end ShiftQuot

/-! ### 3. Convergent power series evaluation on `𝓂[L]` -/

section EvalAtBridge

private lemma norm_evalAt_le_one_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [IsUltrametricDist L'] [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g : PowerSeries R) :
    ‖g.evalAt b‖ ≤ 1 := by
  rw [PowerSeries.evalAt_def]
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun k ↦ ?_)
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc _)).trans
    (pow_le_one₀ (norm_nonneg _) hb.le)

private lemma summable_norm_smul_pow_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g : PowerSeries R) :
    Summable fun k : ℕ ↦ ‖PowerSeries.coeff k g • b ^ k‖ := by
  have hbound : ∀ k : ℕ, ‖PowerSeries.coeff k g • b ^ k‖ ≤ ‖b‖ ^ k := fun k ↦ by
    rw [Algebra.smul_def, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc _)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    (summable_geometric_of_lt_one (norm_nonneg _) hb)

private lemma evalAt_mul_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [CompleteSpace L'] [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g₁ g₂ : PowerSeries R) :
    (g₁ * g₂).evalAt b = g₁.evalAt b * g₂.evalAt b :=
  PowerSeries.evalAt_mul_of_summable_norm
    (summable_norm_smul_pow_of_normed hc hb g₁)
    (summable_norm_smul_pow_of_normed hc hb g₂)

private lemma evalAt_add_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [CompleteSpace L'] [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g₁ g₂ : PowerSeries R) :
    (g₁ + g₂).evalAt b = g₁.evalAt b + g₂.evalAt b :=
  PowerSeries.evalAt_add_of_summable_norm
    (summable_norm_smul_pow_of_normed hc hb g₁)
    (summable_norm_smul_pow_of_normed hc hb g₂)

private lemma evalAt_pow_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [CompleteSpace L'] [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g : PowerSeries R) :
    ∀ n : ℕ, (g ^ n).evalAt b = g.evalAt b ^ n
  | 0 => by simp [PowerSeries.evalAt_one]
  | n + 1 => by
    rw [pow_succ, evalAt_mul_of_normed hc hb, evalAt_pow_of_normed hc hb g n, pow_succ]

private lemma evalAt_subst_of_normed {R S L' : Type*} [CommRing R] [CommRing S]
    [NormedField L'] [CompleteSpace L'] [IsUltrametricDist L']
    [Algebra R S] [Algebra R L'] [Algebra S L'] [IsScalarTower R S L']
    (hcR : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    (hcS : ∀ s : S, ‖algebraMap S L' s‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) {h : PowerSeries S} (hh : h.constantCoeff = 0)
    (g : PowerSeries R) :
    PowerSeries.evalAt (g.subst h : PowerSeries S) b = g.evalAt (h.evalAt b) := by
  set y : L' := h.evalAt b
  have hsub : PowerSeries.HasSubst h := .of_constantCoeff_zero' hh
  have hy_le : ‖y‖ ≤ ‖b‖ := by
    have hmul : PowerSeries.X * shiftQuot h = h := X_mul_shiftQuot hh
    have hy_eq : y = b * (shiftQuot h).evalAt b := by
      change h.evalAt b = _
      conv_lhs => rw [← hmul]
      rw [evalAt_mul_of_normed hcS hb, PowerSeries.evalAt_X]
    rw [hy_eq, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_evalAt_le_one_of_normed hcS hb _)
  have hy_lt : ‖y‖ < 1 := hy_le.trans_lt hb
  have hdiff_bound : ∀ N : ℕ, ‖PowerSeries.evalAt (g.subst h : PowerSeries S) b - g.evalAt y‖ ≤
      ‖b‖ ^ N := by
    intro N
    let tail : PowerSeries R := PowerSeries.mk fun i ↦ PowerSeries.coeff (i + N) g
    have hg_eq : g = PowerSeries.X ^ N * tail + (g.trunc N : PowerSeries R) :=
      PowerSeries.eq_X_pow_mul_shift_add_trunc N g
    have hsubst_eq : (g.subst h : PowerSeries S) = h ^ N * (tail.subst h : PowerSeries S) +
        (Polynomial.aeval h (g.trunc N) : PowerSeries S) := by
      conv_lhs => rw [hg_eq]
      rw [← PowerSeries.coe_substAlgHom hsub, map_add, map_mul, map_pow,
        PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub, PowerSeries.subst_coe hsub]
    have hpoly_L : (Polynomial.aeval h (g.trunc N) : PowerSeries S).evalAt b =
        Polynomial.aeval y (g.trunc N) := by
      rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range]
      have hsum_eval : ∀ (m : ℕ) (p : Polynomial R),
          (∑ i ∈ Finset.range m, p.coeff i • h ^ i).evalAt b =
          ∑ i ∈ Finset.range m, p.coeff i • y ^ i := by
        intro m p
        induction m with
        | zero => simp [PowerSeries.evalAt_zero]
        | succ m hm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ,
            evalAt_add_of_normed hcS hb, hm]
          congr 1
          have hc : ∀ s : S, algebraMap S (PowerSeries S) s = PowerSeries.C s := fun _ ↦ rfl
          rw [Algebra.smul_def, Algebra.smul_def,
            IsScalarTower.algebraMap_apply R S (PowerSeries S), hc,
            evalAt_mul_of_normed hcS hb, PowerSeries.evalAt_C,
            evalAt_pow_of_normed hcS hb h m, ← IsScalarTower.algebraMap_apply R S L']
      exact hsum_eval _ _
    have hL : PowerSeries.evalAt (g.subst h : PowerSeries S) b =
        y ^ N * PowerSeries.evalAt (tail.subst h : PowerSeries S) b +
          Polynomial.aeval y (g.trunc N) := by
      rw [hsubst_eq, evalAt_add_of_normed hcS hb, evalAt_mul_of_normed hcS hb,
        evalAt_pow_of_normed hcS hb, hpoly_L]
    have hR : g.evalAt y =
        y ^ N * tail.evalAt y + Polynomial.aeval y (g.trunc N) := by
      conv_lhs => rw [hg_eq]
      rw [evalAt_add_of_normed hcR hy_lt, evalAt_mul_of_normed hcR hy_lt,
        evalAt_pow_of_normed hcR hy_lt, PowerSeries.evalAt_X, PowerSeries.evalAt_coe]
    rw [hL, hR, show y ^ N * PowerSeries.evalAt (tail.subst h : PowerSeries S) b +
        Polynomial.aeval y (g.trunc N) - (y ^ N * tail.evalAt y + Polynomial.aeval y (g.trunc N)) =
        y ^ N * (PowerSeries.evalAt (tail.subst h : PowerSeries S) b - tail.evalAt y) by ring,
      norm_mul, norm_pow]
    have hsub_le : ‖PowerSeries.evalAt (tail.subst h : PowerSeries S) b - tail.evalAt y‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.isNonarchimedean_norm _ _).trans
        (max_le (norm_evalAt_le_one_of_normed hcS hb _)
          (by simpa [norm_neg] using norm_evalAt_le_one_of_normed hcR hy_lt _))
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hsub_le).trans
      (pow_le_pow_left₀ (norm_nonneg _) hy_le N)
  have htend : Filter.Tendsto (fun N : ℕ ↦ ‖b‖ ^ N) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hb
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hdiff_bound) (norm_nonneg _)))

private lemma norm_algebraMap_le_one_of_integerRing {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L] (r : R) :
    @norm L (TauCeti.normalizedNormedField L).toNorm (algebraMap R L r) ≤ 1 := by
  let nt := TauCeti.normalizedNormedField L
  change @norm L nt.toNorm (algebraMap R L r) ≤ 1
  rw [@TauCeti.normalizedNormedField_norm_def L _ _ _ _ (algebraMap R L r), NNRat.cast_le_one,
    ← TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one,
    IsScalarTower.algebraMap_apply R 𝒪[L] L]
  exact (algebraMap R 𝒪[L] r).2

private lemma norm_lt_one_of_mem_maximalIdeal {L : Type*} [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    @norm L (TauCeti.normalizedNormedField L).toNorm (x : L) < 1 := by
  let nt := TauCeti.normalizedNormedField L
  change @norm L nt.toNorm (x : L) < 1
  rw [@TauCeti.normalizedNormedField_norm_def L _ _ _ _ (x : L), NNRat.cast_lt_one,
    TauCeti.normalizedAbsoluteValue_lt_one_iff]
  exact (valuation L).mem_maximalIdeal_iff.1 hx

/-- Evaluating `g : PowerSeries R` (`[Algebra R 𝒪[L]]`) at `x ∈ 𝓂[L]` produces an element of
`𝒪[L]`. -/
theorem evalAt_mem_integerRing_of_mem_maximalIdeal {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    (g : PowerSeries R) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    g.evalAt (x : L) ∈ 𝒪[L] := by
  let nt := TauCeti.normalizedNormedField L
  have hul : @IsUltrametricDist L nt.toDist :=
    TauCeti.normalizedNormedField_isUltrametricDist L
  have htp : g.evalAt (x : L) =
      @PowerSeries.evalAt R L _ _ _ nt.toUniformSpace.toTopologicalSpace g (x : L) :=
    congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt R L _ _ _ tp g (x : L))
      (TauCeti.normalizedNormedField_topology_eq L).symm
  have hle : @norm L nt.toNorm (g.evalAt (x : L)) ≤ 1 := by
    rw [htp]
    exact @norm_evalAt_le_one_of_normed R L _ nt hul _
      (norm_algebraMap_le_one_of_integerRing (R := R) (L := L))
      (x : L) (norm_lt_one_of_mem_maximalIdeal hx) g
  rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one]
  rwa [@TauCeti.normalizedNormedField_norm_def L _ _ _ _ (g.evalAt (x : L)), NNRat.cast_le_one]
    at hle

/-- Evaluation of formal power series `PowerSeries R` at an element `x ∈ 𝓂[L]` as an
`R`-algebra homomorphism into `𝒪[L]`. -/
@[expose] noncomputable def evalAtHom {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) : PowerSeries R →ₐ[R] 𝒪[L] where
  toFun g := ⟨g.evalAt (x : L), evalAt_mem_integerRing_of_mem_maximalIdeal g hx⟩
  map_one' := Subtype.ext (PowerSeries.evalAt_one (x : L))
  map_mul' g₁ g₂ := by
    ext
    let nt := TauCeti.normalizedNormedField L
    have hcomp : @CompleteSpace L nt.toUniformSpace :=
      TauCeti.normalizedNormedField_completeSpace L
    have htp : ∀ h : PowerSeries R, h.evalAt (x : L) =
        @PowerSeries.evalAt R L _ _ _ nt.toUniformSpace.toTopologicalSpace h (x : L) :=
      fun h ↦ congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt R L _ _ _ tp h (x : L))
        (TauCeti.normalizedNormedField_topology_eq L).symm
    change (g₁ * g₂).evalAt (x : L) = g₁.evalAt (x : L) * g₂.evalAt (x : L)
    rw [htp (g₁ * g₂), htp g₁, htp g₂]
    exact @evalAt_mul_of_normed R L _ nt hcomp _
      (norm_algebraMap_le_one_of_integerRing (R := R) (L := L))
      (x : L) (norm_lt_one_of_mem_maximalIdeal hx) g₁ g₂
  map_zero' := Subtype.ext (PowerSeries.evalAt_zero (x : L))
  map_add' g₁ g₂ := by
    ext
    let nt := TauCeti.normalizedNormedField L
    have hcomp : @CompleteSpace L nt.toUniformSpace :=
      TauCeti.normalizedNormedField_completeSpace L
    have htp : ∀ h : PowerSeries R, h.evalAt (x : L) =
        @PowerSeries.evalAt R L _ _ _ nt.toUniformSpace.toTopologicalSpace h (x : L) :=
      fun h ↦ congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt R L _ _ _ tp h (x : L))
        (TauCeti.normalizedNormedField_topology_eq L).symm
    change (g₁ + g₂).evalAt (x : L) = g₁.evalAt (x : L) + g₂.evalAt (x : L)
    rw [htp (g₁ + g₂), htp g₁, htp g₂]
    exact @evalAt_add_of_normed R L _ nt hcomp _
      (norm_algebraMap_le_one_of_integerRing (R := R) (L := L))
      (x : L) (norm_lt_one_of_mem_maximalIdeal hx) g₁ g₂
  commutes' r := by
    ext
    change (PowerSeries.C r).evalAt (x : L) = ((algebraMap R 𝒪[L] r : 𝒪[L]) : L)
    rw [PowerSeries.evalAt_C, IsScalarTower.algebraMap_apply R 𝒪[L] L]
    rfl

/-- Coercing `evalAtHom hx g : 𝒪[L]` to `L` yields the convergent evaluation
`g.evalAt (x : L)`. -/
theorem coe_evalAtHom_apply {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    ((evalAtHom (R := R) (L := L) hx g : 𝒪[L]) : L) = g.evalAt (x : L) := rfl

/-- Evaluating `PowerSeries.X` under `evalAtHom hx` returns `x`. -/
@[simp] theorem evalAtHom_X {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    evalAtHom (R := R) (L := L) hx PowerSeries.X = x :=
  Subtype.ext (PowerSeries.evalAt_X (x : L))

/-- On a polynomial `P : Polynomial R` viewed in `PowerSeries R`, `evalAtHom hx` agrees with
polynomial evaluation at `x` after base change to `𝒪[L]`. -/
theorem evalAtHom_coe_polynomial {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (P : Polynomial R) :
    evalAtHom (R := R) (L := L) hx (P : PowerSeries R) =
      Polynomial.aeval x (P.map (algebraMap R 𝒪[L])) := by
  ext
  change (P : PowerSeries R).evalAt (x : L) =
    ((Polynomial.aeval x (P.map (algebraMap R 𝒪[L])) : 𝒪[L]) : L)
  rw [PowerSeries.evalAt_coe, Polynomial.aeval_map_algebraMap]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Subring.coe_mul, SubmonoidClass.coe_pow]
    rw [IsScalarTower.algebraMap_apply R 𝒪[L] L]
    rfl

/-- Evaluating a power series with zero constant coefficient at `x ∈ 𝓂[L]` produces an element
of `𝓂[L]`. -/
theorem evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) {h : PowerSeries R} (hh : h.constantCoeff = 0) :
    evalAtHom (R := R) (L := L) hx h ∈ 𝓂[L] := by
  have hmul : PowerSeries.X * shiftQuot h = h := X_mul_shiftQuot hh
  rw [← hmul, map_mul, evalAtHom_X]
  exact Ideal.mul_mem_right _ _ hx

/-- Evaluation at `x ∈ 𝓂[L]` commutes with formal substitution `g.subst h` whenever
`h.constantCoeff = 0`. -/
theorem evalAtHom_subst {R S L : Type*} [CommRing R] [CommRing S] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R S] [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    [Algebra S 𝒪[L]] [Algebra S L] [IsScalarTower S 𝒪[L] L] [IsScalarTower R S L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) {h : PowerSeries S} (hh : h.constantCoeff = 0)
    (g : PowerSeries R) :
    evalAtHom (R := S) (L := L) hx (g.subst h) =
      evalAtHom (R := R) (L := L)
        (evalAtHom_mem_maximalIdeal_of_constantCoeff_eq_zero hx hh) g := by
  ext
  let nt := TauCeti.normalizedNormedField L
  have hcomp : @CompleteSpace L nt.toUniformSpace :=
    TauCeti.normalizedNormedField_completeSpace L
  have hul : @IsUltrametricDist L nt.toDist :=
    TauCeti.normalizedNormedField_isUltrametricDist L
  have htpR : ∀ u : PowerSeries R, ∀ b : L,
      u.evalAt b = @PowerSeries.evalAt R L _ _ _ nt.toUniformSpace.toTopologicalSpace u b :=
    fun u b ↦ congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt R L _ _ _ tp u b)
      (TauCeti.normalizedNormedField_topology_eq L).symm
  have htpS : ∀ u : PowerSeries S, ∀ b : L,
      u.evalAt b = @PowerSeries.evalAt S L _ _ _ nt.toUniformSpace.toTopologicalSpace u b :=
    fun u b ↦ congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt S L _ _ _ tp u b)
      (TauCeti.normalizedNormedField_topology_eq L).symm
  change PowerSeries.evalAt (g.subst h : PowerSeries S) (x : L) = g.evalAt (h.evalAt (x : L))
  rw [htpS (g.subst h) (x : L), htpS h (x : L), htpR g _]
  exact @evalAt_subst_of_normed R S L _ _ nt hcomp hul _ _ _ _
    (norm_algebraMap_le_one_of_integerRing (R := R) (L := L))
    (norm_algebraMap_le_one_of_integerRing (R := S) (L := L))
    (x : L) (norm_lt_one_of_mem_maximalIdeal hx) h hh g

/-- Given a Weierstrass factorization `g = P * u` over `𝒪[K₀]` and `x ∈ 𝓂[L]`, `evalAtHom hx g`
vanishes iff `x` is a root of `P` over `𝒪[L]`. -/
theorem evalAtHom_eq_zero_iff_isRoot_of_isWeierstrassFactorization {K₀ L : Type*} [Field K₀]
    [ValuativeRel K₀] [TopologicalSpace K₀] [IsNonarchimedeanLocalField K₀]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ L] [ValuativeExtension K₀ L]
    {g : PowerSeries 𝒪[K₀]} {P : Polynomial 𝒪[K₀]} {u : PowerSeries 𝒪[K₀]}
    (H : g.IsWeierstrassFactorization P u) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) :
    evalAtHom (R := 𝒪[K₀]) (L := L) hx g = 0 ↔
      (P.map (algebraMap 𝒪[K₀] 𝒪[L])).IsRoot x := by
  have heq := H.eq_mul
  have hu : IsUnit (evalAtHom (R := 𝒪[K₀]) (L := L) hx u) :=
    H.isUnit.map (evalAtHom (R := 𝒪[K₀]) (L := L) hx)
  calc
    evalAtHom (R := 𝒪[K₀]) (L := L) hx g = 0
      ↔ evalAtHom (R := 𝒪[K₀]) (L := L) hx (P : PowerSeries 𝒪[K₀]) *
          evalAtHom (R := 𝒪[K₀]) (L := L) hx u = 0 := by rw [heq, map_mul]
    _ ↔ evalAtHom (R := 𝒪[K₀]) (L := L) hx (P : PowerSeries 𝒪[K₀]) = 0 :=
      hu.mul_left_eq_zero
    _ ↔ Polynomial.aeval x (P.map (algebraMap 𝒪[K₀] 𝒪[L])) = 0 := by
      rw [evalAtHom_coe_polynomial]
    _ ↔ (P.map (algebraMap 𝒪[K₀] 𝒪[L])).IsRoot x := by
      rw [Polynomial.IsRoot, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

private lemma hasSum_evalAt_of_normed {R L' : Type*} [CommRing R] [NormedField L']
    [CompleteSpace L'] [Algebra R L'] (hc : ∀ r : R, ‖algebraMap R L' r‖ ≤ 1)
    {b : L'} (hb : ‖b‖ < 1) (g : PowerSeries R) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k g • b ^ k) (g.evalAt b) :=
  PowerSeries.hasSum_evalAt_of_summable_norm (summable_norm_smul_pow_of_normed hc hb g)

/-- The series `∑ k, PowerSeries.coeff k g • (x : L) ^ k` converges unconditionally in `L` to
`(evalAtHom hx g : L)` for any `x ∈ 𝓂[L]`. -/
theorem hasSum_evalAtHom {R L : Type*} [CommRing R] [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries R) :
    HasSum (fun k : ℕ ↦ PowerSeries.coeff k g • (x : L) ^ k)
      ((evalAtHom (R := R) (L := L) hx g : 𝒪[L]) : L) := by
  let nt := TauCeti.normalizedNormedField L
  have hcomp : @CompleteSpace L nt.toUniformSpace :=
    TauCeti.normalizedNormedField_completeSpace L
  have htop : nt.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace L› :=
    TauCeti.normalizedNormedField_topology_eq L
  have hsum := @hasSum_evalAt_of_normed R L _ nt hcomp _
    (norm_algebraMap_le_one_of_integerRing (R := R) (L := L))
    (x : L) (norm_lt_one_of_mem_maximalIdeal hx) g
  have hev : ((evalAtHom (R := R) (L := L) hx g : 𝒪[L]) : L) =
      @PowerSeries.evalAt R L _ _ _ nt.toUniformSpace.toTopologicalSpace g (x : L) :=
    congrArg (fun tp : TopologicalSpace L ↦ @PowerSeries.evalAt R L _ _ _ tp g (x : L)) htop.symm
  change HasSum (fun k : ℕ ↦ PowerSeries.coeff k g • (x : L) ^ k) (g.evalAt (x : L))
  rw [coe_evalAtHom_apply] at hev
  rw [hev]
  convert hsum
  exact htop.symm

/-- Every `K`-algebra automorphism `σ : L ≃ₐ[K] L` preserves the maximal ideal `𝓂[L]`. -/
theorem smul_mem_maximalIdeal_of_mem {K L : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (σ : L ≃ₐ[K] L) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) : σ • x ∈ 𝓂[L] := by
  refine (valuation L).mem_maximalIdeal_iff.2 ?_
  rw [AlgEquiv.coe_smul_integerRing, AlgEquiv.valuation_eq]
  exact (valuation L).mem_maximalIdeal_iff.1 hx

/-- Galois equivariance of `evalAtHom`: if `σ : L ≃ₐ[K₀] L` restricts to `φ : K ≃ₐ[K₀] K`, then
`σ • evalAtHom hx g = evalAtHom (smul_mem_maximalIdeal_of_mem σ hx) (g.map φ.integerRingEquiv)`. -/
theorem smul_evalAtHom_map {K₀ K L : Type*} [Field K₀] [ValuativeRel K₀] [TopologicalSpace K₀]
    [IsNonarchimedeanLocalField K₀]
    [Field K] [ValuativeRel K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K₀ K] [ValuativeExtension K₀ K] [Algebra K₀ L] [ValuativeExtension K₀ L]
    [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K₀ K] [Module.Finite K₀ L]
    (φ : K ≃ₐ[K₀] K) (σ : L ≃ₐ[K₀] L)
    (hφσ : ∀ c : K, σ (algebraMap K L c) = algebraMap K L (φ c))
    {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries 𝒪[K]) :
    σ • evalAtHom (R := 𝒪[K]) (L := L) hx g =
      evalAtHom (R := 𝒪[K]) (L := L) (smul_mem_maximalIdeal_of_mem σ hx)
        (g.map φ.integerRingEquiv.toRingHom) := by
  ext
  have hcont : Continuous σ := AlgEquiv.continuous_of_valuativeExtension σ
  have hsum1 := (hasSum_evalAtHom hx g).map σ.toAddMonoidHom hcont
  have hσx : σ • x ∈ 𝓂[L] := smul_mem_maximalIdeal_of_mem σ hx
  have hsum2 := hasSum_evalAtHom hσx (g.map φ.integerRingEquiv.toRingHom)
  change HasSum (fun k : ℕ ↦ σ (PowerSeries.coeff k g • (x : L) ^ k))
    (σ ((evalAtHom (R := 𝒪[K]) (L := L) hx g : 𝒪[L]) : L)) at hsum1
  have hfun : (fun k : ℕ ↦ σ (PowerSeries.coeff k g • (x : L) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k (g.map φ.integerRingEquiv.toRingHom) •
        ((σ • x : 𝒪[L]) : L) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, PowerSeries.coeff_map,
      IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L,
      IsScalarTower.algebraMap_apply 𝒪[K] 𝒪[L] L]
    change σ (algebraMap K L ((PowerSeries.coeff k g : 𝒪[K]) : K)) * σ (x : L) ^ k =
      algebraMap K L ((φ.integerRingEquiv (PowerSeries.coeff k g) : 𝒪[K]) : K) *
        ((σ • x : 𝒪[L]) : L) ^ k
    rw [hφσ, AlgEquiv.coe_integerRingEquiv_apply, AlgEquiv.coe_smul_integerRing]
  rw [hfun] at hsum1
  have hu := hsum1.unique hsum2
  change ((σ • evalAtHom (R := 𝒪[K]) (L := L) hx g : 𝒪[L]) : L) =
    ((evalAtHom (R := 𝒪[K]) (L := L) hσx (g.map φ.integerRingEquiv.toRingHom) : 𝒪[L]) : L)
  rw [AlgEquiv.coe_smul_integerRing]
  exact hu

/-- Every `K`-algebra automorphism `σ : L ≃ₐ[K] L` commutes with `evalAtHom` on
`PowerSeries 𝒪[K]`. -/
theorem smul_evalAtHom {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
    (σ : L ≃ₐ[K] L) {x : 𝒪[L]} (hx : x ∈ 𝓂[L]) (g : PowerSeries 𝒪[K]) :
    σ • evalAtHom (R := 𝒪[K]) (L := L) hx g =
      evalAtHom (R := 𝒪[K]) (L := L) (smul_mem_maximalIdeal_of_mem σ hx) g := by
  have _ : Module.Finite K K := Module.Finite.self K
  have h := smul_evalAtHom_map (AlgEquiv.refl : K ≃ₐ[K] K) σ
    (fun c ↦ σ.commutes c) hx g
  have heq : (AlgEquiv.refl : K ≃ₐ[K] K).integerRingEquiv.toRingHom = RingHom.id 𝒪[K] := by
    ext c
    exact AlgEquiv.coe_integerRingEquiv_apply (AlgEquiv.refl : K ≃ₐ[K] K) c
  rw [heq, PowerSeries.map_id] at h
  exact h

/-- Evaluation `evalAtHom` commutes with passing from `𝒪[E]` to `𝒪[L]` along an algebraic
extension `L / E` of nonarchimedean local fields. -/
theorem algebraMap_evalAtHom {R E L : Type*} [CommRing R]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra R 𝒪[E]] [Algebra R E] [IsScalarTower R 𝒪[E] E]
    [Algebra R 𝒪[L]] [Algebra R L] [IsScalarTower R 𝒪[L] L]
    [Algebra E L] [IsScalarTower R E L] [ValuativeExtension E L] [Algebra.IsAlgebraic E L]
    {x : 𝒪[E]} (hx : x ∈ 𝓂[E]) (hxL : algebraMap 𝒪[E] 𝒪[L] x ∈ 𝓂[L]) (g : PowerSeries R) :
    algebraMap 𝒪[E] 𝒪[L] (evalAtHom (R := R) (L := E) hx g) =
      evalAtHom (R := R) (L := L) hxL g := by
  ext
  have hcont : Continuous (algebraMap E L) :=
    TauCeti.continuous_algebraMap_of_valuativeExtension E L
  have hsum1 := (hasSum_evalAtHom hx g).map (algebraMap E L).toAddMonoidHom hcont
  have hsum2 := hasSum_evalAtHom hxL g
  change HasSum (fun k : ℕ ↦ algebraMap E L (PowerSeries.coeff k g • (x : E) ^ k))
    (algebraMap E L ((evalAtHom (R := R) (L := E) hx g : 𝒪[E]) : E)) at hsum1
  have hfun : (fun k : ℕ ↦ algebraMap E L (PowerSeries.coeff k g • (x : E) ^ k)) =
      fun k : ℕ ↦ PowerSeries.coeff k g • ((algebraMap 𝒪[E] 𝒪[L] x : 𝒪[L]) : L) ^ k := by
    ext k
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply R E L]
    rfl
  rw [hfun] at hsum1
  have hu := hsum1.unique hsum2
  change algebraMap E L ((evalAtHom (R := R) (L := E) hx g : 𝒪[E]) : E) = _
  exact hu

end EvalAtBridge

end PaperLib.LubinTate
