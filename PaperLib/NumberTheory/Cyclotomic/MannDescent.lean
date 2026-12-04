module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.NumberTheory.Cyclotomic.PrimaryPart
import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Mann's $p$-Descent for Minimal Vanishing Rational Root Sums

This module develops Mann's theorem (1965) on minimal vanishing $\mathbb{Q}$-linear combinations
of complex roots of unity:

1. **Minimal vanishing rational root sums**: `Complex.IsMinimalRootSum T` characterizes finite
   nonempty sets $T \subseteq \mathbb{C}$ of roots of unity supporting an all-nonzero vanishing
   $\mathbb{Q}$-linear combination such that no nonempty proper subset $U \subsetneq T$ supports
   such a relation. Any nontrivial vanishing rational root-of-unity relation contains a minimal
   subset (`Complex.exists_isMinimalRootSum_subset`), and multiplication by $z_0^{-1}$ preserves
   minimality (`Complex.IsMinimalRootSum.image_mul_inv`).
2. **Mann's $p$-descent**: for $T$ satisfying `Complex.IsMinimalRootSum T` with $1 \in T$ and
   $N = \mathrm{lcm}_{z \in T} \mathrm{orderOf}(z)$:
   - $N$ is squarefree (`Complex.IsMinimalRootSum.squarefree_lcm_orderOf`);
   - every prime $p \mid N$ satisfies $p \le \#T$
     (`Complex.IsMinimalRootSum.prime_le_card_of_dvd_lcm_orderOf`).
3. **Small-cardinality and negation-free corollaries**: for $\#T \le 5$ with $1 \in T$, every
   $z \in T$ satisfies $z^{30} = 1$ (and $z^6 = 1$ when $\#T \le 4$); if $T$ is negation-free
   ($\forall x, y \in T,\, x \ne -y$), then $\#T \notin \{1, 2, 4\}$, every $z \in T$ satisfies
   $z^6 = 1$ when $\#T = 3$ and $z^{10} = 1$ when $\#T = 5$ (given $1 \in T$).
4. **Non-vacuity and sharpness witnesses**: `{1, -1}` witnesses non-vacuity and sharpness of the
   negation-free hypothesis (`Complex.isMinimalRootSum_one_neg_one`), while `{I, -I}` witnesses
   sharpness of `1 ∈ T` in the squarefree lcm theorem
   (`Complex.isMinimalRootSum_I_neg_I_not_squarefree`).
-/

public section

namespace Complex

/-- A finite set `T ⊆ ℂ` of roots of unity is a **minimal vanishing rational root sum** if it is
nonempty, every element has finite multiplicative order, `T` supports a vanishing `ℚ`-linear
combination with all coefficients nonzero, and no proper nonempty subset of `T` supports such a
vanishing `ℚ`-linear combination. -/
def IsMinimalRootSum (T : Finset ℂ) : Prop :=
  T.Nonempty ∧
    (∀ z ∈ T, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ∧
    (∃ c : ℂ → ℚ, (∀ z ∈ T, c z ≠ 0) ∧ ∑ z ∈ T, (c z : ℂ) * z = 0) ∧
    (∀ U ⊂ T, U.Nonempty →
      ¬ ∃ d : ℂ → ℚ, (∀ z ∈ U, d z ≠ 0) ∧ ∑ z ∈ U, (d z : ℂ) * z = 0)

/-- Definitional unfolding of `Complex.IsMinimalRootSum`. -/
theorem isMinimalRootSum_def (T : Finset ℂ) :
    IsMinimalRootSum T =
      (T.Nonempty ∧
        (∀ z ∈ T, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ∧
        (∃ c : ℂ → ℚ, (∀ z ∈ T, c z ≠ 0) ∧ ∑ z ∈ T, (c z : ℂ) * z = 0) ∧
        (∀ U ⊂ T, U.Nonempty →
          ¬ ∃ d : ℂ → ℚ, (∀ z ∈ U, d z ≠ 0) ∧ ∑ z ∈ U, (d z : ℂ) * z = 0)) := by
  rfl

/-- Equivalent propositional form of `Complex.IsMinimalRootSum`. -/
theorem isMinimalRootSum_iff (T : Finset ℂ) :
    IsMinimalRootSum T ↔
      T.Nonempty ∧
        (∀ z ∈ T, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ∧
        (∃ c : ℂ → ℚ, (∀ z ∈ T, c z ≠ 0) ∧ ∑ z ∈ T, (c z : ℂ) * z = 0) ∧
        (∀ U ⊂ T, U.Nonempty →
          ¬ ∃ d : ℂ → ℚ, (∀ z ∈ U, d z ≠ 0) ∧ ∑ z ∈ U, (d z : ℂ) * z = 0) := by
  rfl

/-- Every element `z ∈ T` satisfies `z ^ (T.lcm orderOf) = 1`. -/
theorem pow_lcm_orderOf_eq_one {T : Finset ℂ} {z : ℂ} (hz : z ∈ T) :
    z ^ (T.lcm orderOf) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm hz)

namespace IsMinimalRootSum

/-- Any minimal vanishing root sum `T` is nonempty. -/
theorem nonempty {T : Finset ℂ} (hT : IsMinimalRootSum T) : T.Nonempty :=
  (isMinimalRootSum_iff T).mp hT |>.1

/-- Every element of a minimal vanishing root sum `T` has finite multiplicative order. -/
theorem isOfFinOrder {T : Finset ℂ} (hT : IsMinimalRootSum T) {z : ℂ} (hz : z ∈ T) :
    IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr (((isMinimalRootSum_iff T).mp hT).2.1 z hz)

/-- Every element of a minimal vanishing root sum `T` is nonzero. -/
theorem ne_zero {T : Finset ℂ} (hT : IsMinimalRootSum T) {z : ℂ} (hz : z ∈ T) : z ≠ 0 :=
  (hT.isOfFinOrder hz).isUnit.ne_zero

/-- Multiplying every element of a minimal vanishing root sum `T` by the inverse of a root of unity
`z₀` preserves `Complex.IsMinimalRootSum`. -/
theorem image_mul_inv {T : Finset ℂ} (hT : IsMinimalRootSum T) {z₀ : ℂ}
    (hz₀ : ∃ m : ℕ, 0 < m ∧ z₀ ^ m = 1) :
    IsMinimalRootSum (T.image (· * z₀⁻¹)) := by
  classical
  obtain ⟨m, hmpos, hm⟩ := hz₀
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hmpos.ne'] at hm; exact one_ne_zero hm.symm
  have hT_props := (isMinimalRootSum_iff T).mp hT
  obtain ⟨c, hc_ne, hcsum⟩ := hT_props.2.2.1
  have hinj : Function.Injective (· * z₀⁻¹ : ℂ → ℂ) :=
    fun x y hxy ↦ mul_right_cancel₀ (inv_ne_zero hz₀_ne) hxy
  refine (isMinimalRootSum_iff _).mpr ⟨hT_props.1.image _, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    obtain ⟨n, hnpos, hn⟩ := hT_props.2.1 z hz
    refine ⟨n * m, Nat.mul_pos hnpos hmpos, ?_⟩
    rw [mul_pow, inv_pow, pow_mul, hn, one_pow, one_mul, mul_comm n m, pow_mul, hm,
      one_pow, inv_one]
  · refine ⟨fun w ↦ c (w * z₀), ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      dsimp only; rw [mul_assoc, inv_mul_cancel₀ hz₀_ne, mul_one]; exact hc_ne z hz
    · rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
      have hrew : ∑ z ∈ T, (c (z * z₀⁻¹ * z₀) : ℂ) * (z * z₀⁻¹) =
          (∑ z ∈ T, (c z : ℂ) * z) * z₀⁻¹ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [mul_assoc, inv_mul_cancel₀ hz₀_ne, mul_one]
      rw [hrew, hcsum, zero_mul]
  · intro U' hU'_sub hU'_ne ⟨d', hd'_ne, hd'_sum⟩
    let U : Finset ℂ := U'.image (· * z₀)
    have hU_sub : U ⊆ T := fun z hzU ↦ by
      rcases Finset.mem_image.mp hzU with ⟨w, hwU', rfl⟩
      rcases Finset.mem_image.mp (hU'_sub.1 hwU') with ⟨z₁, hz₁, hzw⟩
      rw [← hzw, mul_assoc, inv_mul_cancel₀ hz₀_ne, mul_one]; exact hz₁
    have hU_ssub : U ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hU_sub, fun heq ↦ by
      have hcard_lt : U'.card < (T.image (· * z₀⁻¹)).card := Finset.card_lt_card hU'_sub
      have hcard_eq : U.card = U'.card :=
        Finset.card_image_of_injective U' (fun x y hxy ↦ mul_right_cancel₀ hz₀_ne hxy)
      rw [Finset.card_image_of_injective T hinj, ← heq, hcard_eq] at hcard_lt
      exact (lt_irrefl _) hcard_lt⟩
    refine hT_props.2.2.2 U hU_ssub (hU'_ne.image _) ⟨fun z ↦ d' (z * z₀⁻¹), ?_, ?_⟩
    · intro z hzU
      rcases Finset.mem_image.mp hzU with ⟨w, hwU', rfl⟩
      dsimp only; rw [mul_assoc, mul_inv_cancel₀ hz₀_ne, mul_one]; exact hd'_ne w hwU'
    · rw [Finset.sum_image (fun x _ y _ hxy ↦ mul_right_cancel₀ hz₀_ne hxy)]
      have hrew : ∑ w ∈ U', (d' (w * z₀ * z₀⁻¹) : ℂ) * (w * z₀) =
          (∑ w ∈ U', (d' w : ℂ) * w) * z₀ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [mul_assoc, mul_inv_cancel₀ hz₀_ne, mul_one]
      rw [hrew, hd'_sum, zero_mul]

/-- The lcm of multiplicative orders in a minimal vanishing root sum is nonzero. -/
theorem lcm_orderOf_ne_zero {T : Finset ℂ} (hT : IsMinimalRootSum T) :
    T.lcm orderOf ≠ 0 := by
  intro h0
  obtain ⟨z, hz, hz0⟩ := Finset.lcm_eq_zero_iff.mp h0
  exact (hT.isOfFinOrder hz).orderOf_pos.ne' hz0

end IsMinimalRootSum

/-- Any nontrivial vanishing rational linear combination of roots of unity contains a subset
satisfying `Complex.IsMinimalRootSum`. -/
theorem exists_isMinimalRootSum_subset {S : Finset ℂ}
    (hS_root : ∀ z ∈ S, ∃ n : ℕ, 0 < n ∧ z ^ n = 1) {c : ℂ → ℚ}
    (hc_nontriv : ∃ z ∈ S, c z ≠ 0) (hcsum : ∑ z ∈ S, (c z : ℂ) * z = 0) :
    ∃ T ⊆ S, IsMinimalRootSum T := by
  classical
  let P : Finset ℂ → Prop := fun U ↦
    U.Nonempty ∧ ∃ d : ℂ → ℚ, (∀ z ∈ U, d z ≠ 0) ∧ ∑ z ∈ U, (d z : ℂ) * z = 0
  let F : Finset (Finset ℂ) := S.powerset.filter P
  have hU0 : S.filter (fun z ↦ c z ≠ 0) ∈ F := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_, c, fun z hz ↦ (Finset.mem_filter.mp hz).2, ?_⟩
    · obtain ⟨z₀, hz₀, hc0⟩ := hc_nontriv; exact ⟨z₀, Finset.mem_filter.mpr ⟨hz₀, hc0⟩⟩
    · rw [← hcsum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ ↦ by split_ifs with hcz <;> simp_all
  obtain ⟨T, hTF, hTmin⟩ := Finset.exists_min_image F Finset.card ⟨_, hU0⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hTF
  refine ⟨T, hTF.1, (isMinimalRootSum_iff T).mpr ⟨hTF.2.1, fun z hz ↦ hS_root z (hTF.1 hz),
    hTF.2.2, fun U hUT hUne hUd ↦ absurd (Finset.card_lt_card hUT) (not_lt.mpr (hTmin U
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hUT.le.trans hTF.1), hUne, hUd⟩)))⟩⟩

section CyclotomicFieldHelpers

private lemma squarefree_prime_div_props {p N : ℕ} (hp : p.Prime) (hsq : Squarefree N)
    (hpN : p ∣ N) (hN0 : N ≠ 0) :
    p * (N / p) = N ∧ N / p ≠ 0 ∧ ¬ p ∣ N / p ∧ p.Coprime (N / p) ∧
      ordProj[p] N = p ∧ ordCompl[p] N = N / p := by
  have hNpm : p * (N / p) = N := Nat.mul_div_cancel' hpN
  have hm0 : N / p ≠ 0 := fun h0 ↦ hN0 (by rw [← hNpm, h0, mul_zero])
  have hnot_sq : ¬ p ^ 2 ∣ N := fun h ↦ hp.not_isUnit (hsq p (by simpa [sq] using h))
  have hnot_pm : ¬ p ∣ N / p := fun h ↦ hnot_sq (by rw [← hNpm, sq]; exact mul_dvd_mul_left p h)
  have hfacN : N.factorization p = 1 := by
    rw [← hNpm, Nat.factorization_mul hp.ne_zero hm0, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnot_pm, add_zero]
  have hprojN : ordProj[p] N = p := by rw [hfacN, pow_one]
  exact ⟨hNpm, hm0, hnot_pm, hp.coprime_iff_not_dvd.mpr hnot_pm, hprojN, by rw [hprojN]⟩

private lemma sum_filter_fin_partition {p : ℕ} (T : Finset ℂ) (f : ℂ → Fin p) (g : ℂ → ℂ) :
    ∑ r : Fin p, ∑ z ∈ T.filter (fun z ↦ f z = r), g z = ∑ z ∈ T, g z :=
  Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin p)))
    (fun _ _ ↦ Finset.mem_univ _) g

private lemma sum_card_filter_fin_partition {p : ℕ} (T : Finset ℂ) (f : ℂ → Fin p) :
    ∑ r : Fin p, (T.filter (fun z ↦ f z = r)).card = T.card := by
  simp only [Finset.card_eq_sum_ones]
  exact Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Fin p)))
    (fun _ _ ↦ Finset.mem_univ _) _

private lemma finrank_cyclotomicIntermediateField (n : ℕ) (hn : n ≠ 0) :
    Module.finrank ℚ (cyclotomicIntermediateField n) = n.totient := by
  have : NeZero n := ⟨hn⟩
  have := isCyclotomicExtension_cyclotomicIntermediateField n
  exact IsCyclotomicExtension.finrank (cyclotomicIntermediateField n)
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))

private lemma mul_natDegree_minpoly_cyclotomicIntermediateField {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) {α : ℂ} (hα_int : IsIntegral ℚ α)
    (hgen : (IntermediateField.adjoin (cyclotomicIntermediateField m)
      ({α} : Set ℂ)).restrictScalars ℚ = cyclotomicIntermediateField n) :
    m.totient * (minpoly (cyclotomicIntermediateField m) α).natDegree = n.totient := by
  let M := cyclotomicIntermediateField m
  let E := IntermediateField.adjoin M ({α} : Set ℂ)
  have : IsCyclotomicExtension {m} ℚ M := isCyclotomicExtension_cyclotomicIntermediateField m
  have : FiniteDimensional ℚ M := IsCyclotomicExtension.finiteDimensional {m} ℚ M
  have hαM : IsIntegral M α := hα_int.tower_top
  have : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hαM
  have hmul := Module.finrank_mul_finrank ℚ M E
  have e : E ≃ₗ[ℚ] cyclotomicIntermediateField n :=
    { toFun := fun x ↦ ⟨x.1, hgen ▸ (show x.1 ∈ E.restrictScalars ℚ from x.2)⟩
      invFun := fun x ↦ ⟨x.1, show x.1 ∈ E.restrictScalars ℚ from hgen.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun q x ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  rw [finrank_cyclotomicIntermediateField m hm, IntermediateField.adjoin.finrank hαM] at hmul
  rw [hmul, e.finrank_eq, finrank_cyclotomicIntermediateField n hn]

private lemma adjoin_cyclotomicIntermediateField_le {m N : ℕ}
    (hMK : cyclotomicIntermediateField m ≤ cyclotomicIntermediateField N)
    {α : ℂ} (hα : α ∈ cyclotomicIntermediateField N) :
    (IntermediateField.adjoin (cyclotomicIntermediateField m)
      ({α} : Set ℂ)).restrictScalars ℚ ≤ cyclotomicIntermediateField N := by
  let K_M : IntermediateField (cyclotomicIntermediateField m) ℂ :=
    (cyclotomicIntermediateField N).toSubfield.toIntermediateField fun x ↦ hMK x.2
  exact fun _ hx ↦ (IntermediateField.adjoin_simple_le_iff (K := K_M).mpr hα) hx

private lemma slicePoly_coeff {M : Type*} [Semiring M] {p : ℕ} (b : Fin p → M) (r : Fin p) :
    (∑ k : Fin p, Polynomial.C (b k) * Polynomial.X ^ k.val).coeff r.val = b r := by
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hkne
    have hne : k.val ≠ r.val := fun h ↦ hkne (Fin.ext h)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
  · exact fun hr_mem ↦ absurd (Finset.mem_univ r) hr_mem

private lemma slicePoly_natDegree_le {M : Type*} [Semiring M] {p : ℕ} (b : Fin p → M) :
    (∑ k : Fin p, Polynomial.C (b k) * Polynomial.X ^ k.val).natDegree ≤ p - 1 :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt k.isLt)

private lemma slicePoly_aeval_eq_zero {M : IntermediateField ℚ ℂ} {p : ℕ} (a : Fin p → ℂ)
    (ha : ∀ r : Fin p, a r ∈ M) {ξ : ℂ} (hsum : ∑ r : Fin p, a r * ξ ^ r.val = 0) :
    Polynomial.aeval ξ
      (∑ r : Fin p, Polynomial.C (⟨a r, ha r⟩ : M) * Polynomial.X ^ r.val) = 0 := by
  simp only [map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  simpa [IntermediateField.algebraMap_apply] using hsum

private lemma linearIndependent_pow_of_prime_sq_dvd {p N : ℕ} (hp : p.Prime)
    (hpN : p ^ 2 ∣ N) (hN0 : N ≠ 0) :
    ∀ a : Fin p → ℂ, (∀ r : Fin p, a r ∈ cyclotomicIntermediateField (N / p)) →
      ∑ r : Fin p, a r * (Complex.exp (2 * Real.pi * Complex.I / N)) ^ r.val = 0 →
        ∀ r : Fin p, a r = 0 := by
  have : NeZero N := ⟨hN0⟩
  let m := N / p
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hNpm : p * m = N := Nat.mul_div_cancel' (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpN)
  have hm0 : m ≠ 0 := fun h0 ↦ hN0 (by rw [← hNpm, h0, mul_zero])
  have hpm : p ∣ m := by
    rw [← hNpm, sq] at hpN; exact (mul_dvd_mul_iff_left hp.ne_zero).mp hpN
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  have hζ_int : IsIntegral ℚ ζ :=
    IsIntegral.of_pow (Nat.pos_of_ne_zero hN0) (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let M := cyclotomicIntermediateField m
  let K := cyclotomicIntermediateField N
  let E := IntermediateField.adjoin M ({ζ} : Set ℂ)
  have hMK : M ≤ K := cyclotomicIntermediateField_le_of_dvd hN0 ⟨p, by rw [← hNpm, mul_comm]⟩
  have hgen : E.restrictScalars ℚ = K := by
    refine le_antisymm (adjoin_cyclotomicIntermediateField_le hMK
      (mem_cyclotomicIntermediateField_of_pow_eq_one (n := N) hζ.pow_eq_one)) ?_
    rw [cyclotomicIntermediateField_le_iff]
    intro z _ hzN
    obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hzN
    exact pow_mem (IntermediateField.mem_adjoin_simple_self M ζ) k
  have hmul_deg := mul_natDegree_minpoly_cyclotomicIntermediateField hm0 hN0 hζ_int hgen
  have hmin_deg : (minpoly M ζ).natDegree = p := by
    rw [show N.totient = p * m.totient from by rw [← hNpm, Nat.totient_mul_of_dvd hpm],
      mul_comm p] at hmul_deg
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)) hmul_deg
  intro a ha hsum
  let P : Polynomial M := ∑ r : Fin p, Polynomial.C ⟨a r, ha r⟩ * Polynomial.X ^ r.val
  have hP0 : P = 0 := by
    by_contra hPne
    have hle := Polynomial.natDegree_le_of_dvd
      (minpoly.dvd M ζ (slicePoly_aeval_eq_zero a ha hsum)) hPne
    have hP_le := slicePoly_natDegree_le (fun r : Fin p ↦ (⟨a r, ha r⟩ : M))
    have hp_pos : 0 < p := hp.pos
    omega
  intro r
  have hcoeff := slicePoly_coeff (fun k : Fin p ↦ (⟨a k, ha k⟩ : M)) r
  change P.coeff r.val = ⟨a r, ha r⟩ at hcoeff
  rw [hP0, Polynomial.coeff_zero] at hcoeff
  exact congrArg Subtype.val hcoeff.symm

private lemma eq_of_sum_mul_pPrimitive_eq_zero {p N : ℕ} (hp : p.Prime)
    (hsq : Squarefree N) (hpN : p ∣ N) (hN0 : N ≠ 0) :
    ∀ a : Fin p → ℂ, (∀ r : Fin p, a r ∈ cyclotomicIntermediateField (N / p)) →
      ∑ r : Fin p, a r * (Complex.exp (2 * Real.pi * Complex.I / p)) ^ r.val = 0 →
        ∀ i j : Fin p, a i = a j := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero N := ⟨hN0⟩
  let m := N / p
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  obtain ⟨hNpm, hm0, _, hcop, hprojN, hcomplN⟩ := squarefree_prime_div_props hp hsq hpN hN0
  have : NeZero m := ⟨hm0⟩
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hω_int : IsIntegral ℚ ω :=
    IsIntegral.of_pow hp.pos (by rw [hω.pow_eq_one]; exact isIntegral_one)
  let M := cyclotomicIntermediateField m
  let K := cyclotomicIntermediateField N
  let E := IntermediateField.adjoin M ({ω} : Set ℂ)
  have hMK : M ≤ K := cyclotomicIntermediateField_le_of_dvd hN0 ⟨p, by rw [← hNpm, mul_comm]⟩
  have hgen : E.restrictScalars ℚ = K := by
    have hωN : ω ^ N = 1 := by rw [← hNpm, pow_mul, hω.pow_eq_one, one_pow]
    refine le_antisymm (adjoin_cyclotomicIntermediateField_le hMK
      (mem_cyclotomicIntermediateField_of_pow_eq_one (n := N) hωN)) ?_
    rw [cyclotomicIntermediateField_le_iff]
    intro z _ hzN
    have hz_fin : IsOfFinOrder z :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨N, Nat.pos_of_ne_zero hN0, hzN⟩
    have hp_pow : (Monoid.pPart p z) ^ p = 1 := by
      simpa [hprojN] using Monoid.pPart_pow_ordProj_eq_one hp hN0 hzN
    have hc_pow : (Monoid.pComplPart p z) ^ m = 1 := by
      simpa [hcomplN] using Monoid.pComplPart_pow_ordCompl_eq_one hp hN0 hzN
    obtain ⟨k, _, hk⟩ := hω.eq_pow_of_pow_eq_one hp_pow
    rw [← Monoid.pPart_mul_pComplPart_eq_self hp hz_fin]
    exact mul_mem (hk ▸ pow_mem (IntermediateField.mem_adjoin_simple_self M ω) k)
      (E.algebraMap_mem ⟨Monoid.pComplPart p z,
        mem_cyclotomicIntermediateField_of_pow_eq_one hc_pow⟩)
  have hmul_deg := mul_natDegree_minpoly_cyclotomicIntermediateField hm0 hN0 hω_int hgen
  have hmin_deg : (minpoly M ω).natDegree = p - 1 := by
    rw [show N.totient = (p - 1) * m.totient from by
      rw [← hNpm, Nat.totient_mul hcop, Nat.totient_prime hp], mul_comm (p - 1)] at hmul_deg
    exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)) hmul_deg
  have hmin_eq : minpoly M ω = Polynomial.cyclotomic p M :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hω_int.tower_top)
      (Polynomial.cyclotomic.monic p M) (minpoly.dvd M ω (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
          ← Polynomial.IsRoot.def]
        exact hω.isRoot_cyclotomic hp.pos))
      (by rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp, hmin_deg])).symm
  intro a ha hsum
  let P : Polynomial M := ∑ r : Fin p, Polynomial.C ⟨a r, ha r⟩ * Polynomial.X ^ r.val
  have hP_coeff := slicePoly_coeff (fun r : Fin p ↦ (⟨a r, ha r⟩ : M))
  obtain ⟨Q, hQ⟩ := show Polynomial.cyclotomic p M ∣ P from
    hmin_eq ▸ minpoly.dvd M ω (slicePoly_aeval_eq_zero a ha hsum)
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne Q 0 with rfl | hQ0
  · rw [mul_zero] at hQ
    intro i j
    have hi := hP_coeff i; have hj := hP_coeff j
    change P.coeff i.val = ⟨a i, ha i⟩ at hi
    change P.coeff j.val = ⟨a j, ha j⟩ at hj
    rw [hQ, Polynomial.coeff_zero] at hi hj
    exact congrArg Subtype.val (hi.symm.trans hj)
  · have hP0 : P ≠ 0 := hQ ▸ mul_ne_zero (Polynomial.cyclotomic_ne_zero p M) hQ0
    have hP_le : P.natDegree ≤ p - 1 :=
      slicePoly_natDegree_le (fun r : Fin p ↦ (⟨a r, ha r⟩ : M))
    have hQ_deg : Q.natDegree = 0 := by
      have hmul_deg' : P.natDegree = (Polynomial.cyclotomic p M).natDegree + Q.natDegree :=
        hQ ▸ Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero p M) hQ0
      rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp] at hmul_deg'
      have hp1 : 1 ≤ p := hp.one_lt.le
      omega
    obtain ⟨q, hq⟩ := Polynomial.natDegree_eq_zero.mp hQ_deg
    have hP_eq : P = Polynomial.C q * ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
      rw [hQ, ← hq, Polynomial.cyclotomic_prime M p, mul_comm]
    have hP_val (r : Fin p) : P.coeff r.val = q := by
      rw [hP_eq, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp [Polynomial.coeff_X_pow, r.isLt]
    intro i j
    exact congrArg Subtype.val
      (((hP_coeff i).symm.trans (hP_val i)).trans ((hP_val j).symm.trans (hP_coeff j)))

private lemma dvd_of_squarefree_prime_dvd {N M : ℕ} (hN0 : N ≠ 0) (hsq : Squarefree N)
    (hM0 : M ≠ 0) (hpri : ∀ p : ℕ, p.Prime → p ∣ N → p ∣ M) : N ∣ M := by
  rw [← Nat.factorization_le_iff_dvd hN0 hM0]
  intro p
  by_cases hp : p.Prime
  · by_cases hpN : p ∣ N
    · have hfacN : N.factorization p ≤ 1 := by
        by_contra hgt
        have hp2 : p ^ 2 ∣ N := (hp.pow_dvd_iff_le_factorization hN0).mpr (by omega)
        exact hp.not_isUnit (hsq p (by simpa [sq] using hp2))
      exact hfacN.trans (hp.factorization_pos_of_dvd hM0 (hpri p hp hpN))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpN]; exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime N hp]; exact Nat.zero_le _

end CyclotomicFieldHelpers

namespace IsMinimalRootSum

/-- **Mann's squarefree theorem**: if `T` is a minimal vanishing rational root sum containing `1`,
then `T.lcm orderOf` is squarefree. -/
theorem squarefree_lcm_orderOf {T : Finset ℂ} (hT : IsMinimalRootSum T) (h1 : (1 : ℂ) ∈ T) :
    Squarefree (T.lcm orderOf) := by
  classical
  let N := T.lcm orderOf
  have hN0 : N ≠ 0 := hT.lcm_orderOf_ne_zero
  have : NeZero N := ⟨hN0⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq_pp
  have hpN : p ^ 2 ∣ N := by simpa [sq] using hsq_pp
  let m := N / p
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN0
  have hNpm : p * m = N := Nat.mul_div_cancel' (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hpN)
  have hm0 : m ≠ 0 := fun h0 ↦ hN0 (by rw [← hNpm, h0, mul_zero])
  have : NeZero m := ⟨hm0⟩
  have hT_props := (isMinimalRootSum_iff T).mp hT
  obtain ⟨c, hc_ne, hcsum⟩ := hT_props.2.2.1
  let e : ℂ → ℕ := fun z ↦ if hz : z ^ N = 1 then (hζ.eq_pow_of_pow_eq_one hz).choose else 0
  have he_spec {z : ℂ} (hz : z ^ N = 1) : ζ ^ e z = z := by
    dsimp [e]; rw [dite_eq_left hz]; exact (hζ.eq_pow_of_pow_eq_one hz).choose_spec.2
  have he1 : e 1 = 0 := by
    have h1N : (1 : ℂ) ^ N = 1 := one_pow N
    have he1_lt : e 1 < N := by
      dsimp [e]; rw [dite_eq_left h1N]; exact (hζ.eq_pow_of_pow_eq_one h1N).choose_spec.1
    exact Nat.eq_zero_of_dvd_of_lt ((hζ.pow_eq_one_iff_dvd (e 1)).mp (he_spec h1N)) he1_lt
  let f : ℂ → Fin p := fun z ↦ ⟨e z % p, Nat.mod_lt (e z) hp.pos⟩
  let Tslice : Fin p → Finset ℂ := fun r ↦ T.filter (fun z ↦ f z = r)
  let a : Fin p → ℂ := fun r ↦ ∑ z ∈ Tslice r, (c z : ℂ) * (ζ ^ p) ^ (e z / p)
  have ha_mem : ∀ r : Fin p, a r ∈ cyclotomicIntermediateField m := fun r ↦
    sum_mem fun z _ ↦ mul_mem (algebraMap_mem (cyclotomicIntermediateField m) (c z))
      (pow_mem (mem_cyclotomicIntermediateField_of_pow_eq_one
        (by rw [← pow_mul, hNpm, hζ.pow_eq_one])) _)
  have hslice_eq (r : Fin p) : a r * ζ ^ r.val = ∑ z ∈ Tslice r, (c z : ℂ) * z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
    have hmod : e z % p = r.val := congrArg Fin.val (Finset.mem_filter.mp hz).2
    rw [mul_assoc, ← pow_mul, ← pow_add, ← hmod, Nat.div_add_mod,
      he_spec (pow_lcm_orderOf_eq_one hzT)]
  have hsum_slice : ∑ r : Fin p, a r * ζ ^ r.val = 0 := by
    simp_rw [hslice_eq]
    rw [sum_filter_fin_partition T f (fun z ↦ (c z : ℂ) * z), hcsum]
  have ha0 := linearIndependent_pow_of_prime_sq_dvd hp hpN hN0 a ha_mem hsum_slice
  let r0 : Fin p := ⟨0, hp.pos⟩
  have hT0_sum : ∑ z ∈ Tslice r0, (c z : ℂ) * z = 0 := by
    rw [← hslice_eq r0, ha0 r0, zero_mul]
  have hT0_eq : Tslice r0 = T := by
    by_contra hne
    exact hT_props.2.2.2 (Tslice r0)
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne⟩)
      ⟨1, Finset.mem_filter.mpr ⟨h1, Fin.ext (by dsimp [f, r0]; rw [he1, Nat.zero_mod])⟩⟩
      ⟨c, fun z hz ↦ hc_ne z (Finset.filter_subset _ _ hz), hT0_sum⟩
  have hdvd_m : N ∣ m := Finset.lcm_dvd fun z hzT ↦ by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hz_slice : z ∈ Tslice r0 := hT0_eq.symm ▸ hzT
    have hzp : e z % p = 0 := congrArg Fin.val (Finset.mem_filter.mp hz_slice).2
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hzp
    rw [← he_spec (pow_lcm_orderOf_eq_one hzT), hq, ← pow_mul,
      show p * q * m = (p * m) * q by ring, pow_mul, hNpm, hζ.pow_eq_one, one_pow]
  have hle : N ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd_m
  have hlt : m < N := by rw [← hNpm]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
  omega

private lemma exists_p_slice_data {T : Finset ℂ} (hT : IsMinimalRootSum T) (h1 : (1 : ℂ) ∈ T)
    {p : ℕ} (hp : p.Prime) (hpN : p ∣ T.lcm orderOf) :
    ∃ (c : ℂ → ℚ) (res : ℂ → Fin p),
      (∀ z ∈ T, c z ≠ 0) ∧
      (∀ r : Fin p, (T.filter (fun z ↦ res z = r)).Nonempty) ∧
      (∀ i j : Fin p,
        (∑ z ∈ T.filter (fun z ↦ res z = i), (c z : ℂ) * Monoid.pComplPart p z) =
        ∑ z ∈ T.filter (fun z ↦ res z = j), (c z : ℂ) * Monoid.pComplPart p z) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let N := T.lcm orderOf
  have hN0 : N ≠ 0 := hT.lcm_orderOf_ne_zero
  have hsq : Squarefree N := hT.squarefree_lcm_orderOf h1
  let m := N / p
  obtain ⟨hNpm, hm0, _, _, hprojN, hcomplN⟩ := squarefree_prime_div_props hp hsq hpN hN0
  have : NeZero m := ⟨hm0⟩
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hω : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hT_props := (isMinimalRootSum_iff T).mp hT
  obtain ⟨c, hc_ne, hcsum⟩ := hT_props.2.2.1
  have hp_pow {z : ℂ} (hz : z ∈ T) : (Monoid.pPart p z) ^ p = 1 := by
    simpa [hprojN] using Monoid.pPart_pow_ordProj_eq_one hp hN0 (pow_lcm_orderOf_eq_one hz)
  let res : ℂ → Fin p := fun z ↦
    if hz : z ∈ T then
      ⟨(hω.eq_pow_of_pow_eq_one (hp_pow hz)).choose,
       (hω.eq_pow_of_pow_eq_one (hp_pow hz)).choose_spec.1⟩
    else ⟨0, hp.pos⟩
  have hres_spec {z : ℂ} (hz : z ∈ T) : ω ^ (res z).val = Monoid.pPart p z := by
    dsimp [res]; rw [dite_eq_left hz]; exact (hω.eq_pow_of_pow_eq_one (hp_pow hz)).choose_spec.2
  let Tslice : Fin p → Finset ℂ := fun r ↦ T.filter (fun z ↦ res z = r)
  let S : Fin p → ℂ := fun r ↦ ∑ z ∈ Tslice r, (c z : ℂ) * Monoid.pComplPart p z
  have hS_mem : ∀ r : Fin p, S r ∈ cyclotomicIntermediateField m := fun r ↦
    sum_mem fun z hz ↦ mul_mem (algebraMap_mem (cyclotomicIntermediateField m) (c z))
      (mem_cyclotomicIntermediateField_of_pow_eq_one (by
        simpa [hcomplN] using Monoid.pComplPart_pow_ordCompl_eq_one hp hN0
          (pow_lcm_orderOf_eq_one (Finset.mem_filter.mp hz).1)))
  have hslice_eq (r : Fin p) : S r * ω ^ r.val = ∑ z ∈ Tslice r, (c z : ℂ) * z := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzT : z ∈ T := (Finset.mem_filter.mp hz).1
    rw [mul_assoc, ← (Finset.mem_filter.mp hz).2, hres_spec hzT,
      Monoid.pComplPart_mul_pPart_eq_self hp (hT.isOfFinOrder hzT)]
  have hsum_S : ∑ r : Fin p, S r * ω ^ r.val = 0 := by
    simp_rw [hslice_eq]; rw [sum_filter_fin_partition T res (fun z ↦ (c z : ℂ) * z), hcsum]
  have hS_eq := eq_of_sum_mul_pPrimitive_eq_zero hp hsq hpN hN0 S hS_mem hsum_S
  have hne : ∀ r : Fin p, (Tslice r).Nonempty := by
    intro r; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hS_all : ∀ s : Fin p, S s = 0 := fun s ↦ (hS_eq s r).trans (by simp [S, hemp])
    let r1 : Fin p := res 1
    have hres_one : ω ^ r1.val = 1 := by simpa [Monoid.pPart_one] using hres_spec h1
    have hT1_sum : ∑ z ∈ Tslice r1, (c z : ℂ) * z = 0 := by
      rw [← hslice_eq r1, hS_all r1, zero_mul]
    have hT1_eq : Tslice r1 = T := by
      by_contra hne_eq
      exact hT_props.2.2.2 (Tslice r1)
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, hne_eq⟩)
        ⟨1, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
        ⟨c, fun z hz ↦ hc_ne z (Finset.filter_subset _ _ hz), hT1_sum⟩
    have hdvd_m : N ∣ m := Finset.lcm_dvd fun z hzT ↦ by
      rw [orderOf_dvd_iff_pow_eq_one]
      have hz_slice : z ∈ Tslice r1 := hT1_eq.symm ▸ hzT
      have hpz1 : Monoid.pPart p z = 1 := by
        rw [← hres_spec hzT, (Finset.mem_filter.mp hz_slice).2, hres_one]
      have hz_eq : z = Monoid.pComplPart p z := by
        simpa [hpz1] using (Monoid.pComplPart_mul_pPart_eq_self hp (hT.isOfFinOrder hzT)).symm
      rw [hz_eq]
      simpa [hcomplN] using Monoid.pComplPart_pow_ordCompl_eq_one hp hN0
        (pow_lcm_orderOf_eq_one hzT)
    have hle_m : N ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd_m
    have hlt_m : m < N := by
      rw [← hNpm]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
    omega
  exact ⟨c, res, hc_ne, hne, hS_eq⟩

/-- **Mann's prime-bound theorem**: if `T` is a minimal vanishing rational root sum containing `1`,
then every prime dividing `T.lcm orderOf` satisfies `p ≤ T.card`. -/
theorem prime_le_card_of_dvd_lcm_orderOf {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (h1 : (1 : ℂ) ∈ T) {p : ℕ} (hp : p.Prime) (hpN : p ∣ T.lcm orderOf) : p ≤ T.card := by
  obtain ⟨_, res, _, hne, _⟩ := exists_p_slice_data hT h1 hp hpN
  calc p = ∑ _ : Fin p, 1 := by simp
    _ ≤ ∑ r : Fin p, (T.filter (fun z ↦ res z = r)).card :=
        Finset.sum_le_sum fun r _ ↦ Finset.card_pos.mpr (hne r)
    _ = T.card := sum_card_filter_fin_partition T res

/-- If `T` is a minimal vanishing rational root sum with `1 ∈ T` and `T.card ≤ 5`, then every
`z ∈ T` satisfies `z ^ 30 = 1`. -/
theorem pow_thirty_eq_one_of_card_le_five {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (h1 : (1 : ℂ) ∈ T) (hcard : T.card ≤ 5) {z : ℂ} (hz : z ∈ T) : z ^ 30 = 1 := by
  have hN_dvd : T.lcm orderOf ∣ 30 := by
    refine dvd_of_squarefree_prime_dvd hT.lcm_orderOf_ne_zero (hT.squarefree_lcm_orderOf h1)
      (by decide) fun p hp hpN ↦ ?_
    have hle : p ≤ 5 := (hT.prime_le_card_of_dvd_lcm_orderOf h1 hp hpN).trans hcard
    interval_cases p <;> first | exact (by decide) | contradiction
  exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm hz).trans hN_dvd)

/-- If `T` is a minimal vanishing rational root sum with `1 ∈ T` and `T.card ≤ 4`, then every
`z ∈ T` satisfies `z ^ 6 = 1`. -/
theorem pow_six_eq_one_of_card_le_four {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (h1 : (1 : ℂ) ∈ T) (hcard : T.card ≤ 4) {z : ℂ} (hz : z ∈ T) : z ^ 6 = 1 := by
  have hN_dvd : T.lcm orderOf ∣ 6 := by
    refine dvd_of_squarefree_prime_dvd hT.lcm_orderOf_ne_zero (hT.squarefree_lcm_orderOf h1)
      (by decide) fun p hp hpN ↦ ?_
    have hle : p ≤ 4 := (hT.prime_le_card_of_dvd_lcm_orderOf h1 hp hpN).trans hcard
    interval_cases p <;> first | exact (by decide) | contradiction
  exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm hz).trans hN_dvd)

/-- No minimal vanishing rational root sum has cardinality `1`. -/
theorem card_ne_one {T : Finset ℂ} (hT : IsMinimalRootSum T) : T.card ≠ 1 := by
  intro hcard
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨c, hc_ne, hcsum⟩ := ((isMinimalRootSum_iff T).mp hT).2.2.1
  rw [hz, Finset.sum_singleton] at hcsum
  rcases mul_eq_zero.mp hcsum with hc0 | hz0
  · exact hc_ne z (hz ▸ Finset.mem_singleton_self z) (Rat.cast_eq_zero.mp hc0)
  · exact hT.ne_zero (hz ▸ Finset.mem_singleton_self z) hz0

private lemma ratCast_pow_six_eq_one_iff {q : ℚ} : (q : ℂ) ^ 6 = 1 ↔ q = 1 ∨ q = -1 := by
  constructor
  · intro h
    have hq6 : q ^ 6 = 1 := by exact_mod_cast h
    rcases mul_eq_zero.mp (by linear_combination hq6 : (q ^ 3 - 1) * (q ^ 3 + 1) = 0) with
      h1 | hneg1
    · rcases mul_eq_zero.mp (by linear_combination h1 : (q - 1) * (q ^ 2 + q + 1) = 0) with
        hq1 | _
      · exact Or.inl (sub_eq_zero.mp hq1)
      · exfalso; nlinarith [sq_nonneg (2 * q + 1)]
    · rcases mul_eq_zero.mp (by linear_combination hneg1 : (q + 1) * (q ^ 2 - q + 1) = 0) with
        hq1 | _
      · exact Or.inr (eq_neg_of_add_eq_zero_left hq1)
      · exfalso; nlinarith [sq_nonneg (2 * q - 1)]
  · rintro (rfl | rfl) <;> norm_num

private lemma card_le_three_of_pow_six_of_forall_ne_neg {T : Finset ℂ}
    (h6 : ∀ z ∈ T, z ^ 6 = 1) (hneg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y) : T.card ≤ 3 := by
  have hinj : Set.InjOn (fun z : ℂ ↦ z ^ 2) T := fun x hx y hy hsq ↦
    (mul_eq_zero.mp (by linear_combination hsq : (x - y) * (x + y) = 0)).elim sub_eq_zero.mp
      fun h ↦ absurd (eq_neg_of_add_eq_zero_left h) (hneg x hx y hy)
  have hsub : T.image (fun z : ℂ ↦ z ^ 2) ⊆ (Polynomial.nthRoots 3 (1 : ℂ)).toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by decide : 0 < 3), ← pow_mul, h6 z hz]
  calc T.card = (T.image (fun z : ℂ ↦ z ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Polynomial.nthRoots 3 (1 : ℂ)).toFinset.card := Finset.card_le_card hsub
    _ ≤ (Polynomial.nthRoots 3 (1 : ℂ)).card := Multiset.toFinset_card_le _
    _ ≤ 3 := Polynomial.card_nthRoots 3 (1 : ℂ)

private lemma exists_one_mem_of_forall_ne_neg {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (hneg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y) :
    ∃ T' : Finset ℂ, IsMinimalRootSum T' ∧ (1 : ℂ) ∈ T' ∧ T'.card = T.card ∧
      (∀ x ∈ T', ∀ y ∈ T', x ≠ -y) := by
  obtain ⟨z₀, hz₀⟩ := hT.nonempty
  have hinj : Function.Injective (· * z₀⁻¹ : ℂ → ℂ) :=
    fun x y hxy ↦ mul_right_cancel₀ (inv_ne_zero (hT.ne_zero hz₀)) hxy
  refine ⟨T.image (· * z₀⁻¹), hT.image_mul_inv (((isMinimalRootSum_iff T).mp hT).2.1 z₀ hz₀),
    Finset.mem_image.mpr ⟨z₀, hz₀, mul_inv_cancel₀ (hT.ne_zero hz₀)⟩,
    Finset.card_image_of_injOn hinj.injOn, ?_⟩
  rintro _ hx _ hy hxy
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  exact hneg a ha b hb (mul_right_cancel₀ (inv_ne_zero (hT.ne_zero hz₀))
    (by linear_combination hxy))

/-- No minimal vanishing rational root sum with no negation pairs `{x, -x}` has cardinality `2`. -/
theorem card_ne_two_of_forall_ne_neg {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (hneg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y) : T.card ≠ 2 := by
  intro hcard
  obtain ⟨T', hT', h1', hcard', hneg'⟩ := exists_one_mem_of_forall_ne_neg hT hneg
  rw [hcard] at hcard'
  obtain ⟨u, v, huv, hT'eq⟩ := Finset.card_eq_two.mp hcard'
  obtain ⟨w, hwT', hw1, hpair⟩ : ∃ w ∈ T', w ≠ 1 ∧ T' = {1, w} := by
    have h1uv : 1 = u ∨ 1 = v := by simpa [hT'eq] using h1'
    rcases h1uv with rfl | rfl
    · exact ⟨v, hT'eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v), huv.symm, hT'eq⟩
    · exact ⟨u, hT'eq ▸ Finset.mem_insert_self u {1}, huv, by rw [hT'eq, Finset.pair_comm]⟩
  obtain ⟨c, hc_ne, hcsum⟩ := ((isMinimalRootSum_iff T').mp hT').2.2.1
  rw [hpair, Finset.sum_pair hw1.symm, mul_one] at hcsum
  have hw_rat : w = ((-c 1 / c w : ℚ) : ℂ) := by
    push_cast; exact eq_div_of_mul_eq (Rat.cast_ne_zero.mpr (hc_ne w hwT'))
      (by linear_combination hcsum)
  have hw6 : w ^ 6 = 1 := hT'.pow_six_eq_one_of_card_le_four h1' (by omega) hwT'
  rw [hw_rat] at hw6
  rcases ratCast_pow_six_eq_one_iff.mp hw6 with hq1 | hqn1
  · exact hw1 (by rw [hw_rat, hq1, Rat.cast_one])
  · exact hneg' 1 h1' w hwT' (by rw [hw_rat, hqn1]; norm_num)

/-- If `T` is a minimal vanishing rational root sum with `1 ∈ T` and `T.card = 3`, then every
`z ∈ T` satisfies `z ^ 6 = 1`. -/
theorem pow_six_eq_one_of_card_eq_three {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (h1 : (1 : ℂ) ∈ T) (hcard : T.card = 3) {z : ℂ} (hz : z ∈ T) : z ^ 6 = 1 :=
  hT.pow_six_eq_one_of_card_le_four h1 (by omega) hz

/-- No minimal vanishing rational root sum with no negation pairs `{x, -x}` has cardinality `4`. -/
theorem card_ne_four_of_forall_ne_neg {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (hneg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y) : T.card ≠ 4 := by
  intro hcard
  obtain ⟨T', hT', h1', hcard', hneg'⟩ := exists_one_mem_of_forall_ne_neg hT hneg
  have hle3 := card_le_three_of_pow_six_of_forall_ne_neg
    (fun z hz ↦ hT'.pow_six_eq_one_of_card_le_four h1' (by omega) hz) hneg'
  omega

private lemma dvd_six_of_dvd_lcm_not_five {T : Finset ℂ} (hT : IsMinimalRootSum T)
    (h1 : (1 : ℂ) ∈ T) (hcard : T.card = 5) (hsq : Squarefree (T.lcm orderOf)) {D : ℕ}
    (hD0 : D ≠ 0) (hDN : D ∣ T.lcm orderOf) (h5 : ¬ 5 ∣ D) : D ∣ 6 :=
  dvd_of_squarefree_prime_dvd hD0 (hsq.squarefree_of_dvd hDN) (by decide) fun q hq hqD ↦ by
    have hle : q ≤ 5 := (hT.prime_le_card_of_dvd_lcm_orderOf h1 hq (hqD.trans hDN)).trans (by omega)
    have hne5 : q ≠ 5 := fun h ↦ h5 (h ▸ hqD)
    interval_cases q <;> first | exact (by decide) | contradiction

/-- If `T` is a minimal vanishing rational root sum with `1 ∈ T`, `T.card = 5`, and no negation
pairs `{x, -x}`, then every `z ∈ T` satisfies `z ^ 10 = 1`. -/
theorem pow_ten_eq_one_of_card_eq_five_of_forall_ne_neg {T : Finset ℂ}
    (hT : IsMinimalRootSum T) (h1 : (1 : ℂ) ∈ T) (hcard : T.card = 5)
    (hneg : ∀ x ∈ T, ∀ y ∈ T, x ≠ -y) {z : ℂ} (hz : z ∈ T) : z ^ 10 = 1 := by
  classical
  let N := T.lcm orderOf
  have hN0 : N ≠ 0 := hT.lcm_orderOf_ne_zero
  have hsq : Squarefree N := hT.squarefree_lcm_orderOf h1
  have h5_dvd : 5 ∣ N := by
    by_contra hnot5
    have hN6 := dvd_six_of_dvd_lcm_not_five hT h1 hcard hsq hN0 dvd_rfl hnot5
    have hle3 := card_le_three_of_pow_six_of_forall_ne_neg
      (fun w hw ↦ orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm hw).trans hN6)) hneg
    omega
  let p : ℕ := 5; have hp : p.Prime := by decide
  let m := N / p
  obtain ⟨hNpm, hm0, hnot_pm, _, hprojN, hcomplN⟩ := squarefree_prime_div_props hp hsq h5_dvd hN0
  have hm6 := dvd_six_of_dvd_lcm_not_five hT h1 hcard hsq hm0
    ⟨p, hNpm.symm.trans (mul_comm p m)⟩ hnot_pm
  obtain ⟨c, res, hc_ne, hne, hS_eq⟩ := exists_p_slice_data hT h1 hp h5_dvd
  let Tslice : Fin p → Finset ℂ := fun r ↦ T.filter (fun w ↦ res w = r)
  have hsum_card : ∑ r : Fin p, (Tslice r).card = 5 :=
    (sum_card_filter_fin_partition T res).trans hcard
  have hslice_pos : ∀ r : Fin p, 1 ≤ (Tslice r).card := fun r ↦ Finset.card_pos.mpr (hne r)
  have hslice_one : ∀ r : Fin p, (Tslice r).card = 1 := fun r ↦ by
    by_contra hne1
    have h2 : 2 ≤ (Tslice r).card := by have := hslice_pos r; omega
    have hrest : 4 ≤ ∑ s ∈ Finset.univ.erase r, (Tslice s).card :=
      calc 4 = ∑ _ ∈ Finset.univ.erase r, 1 := by simp [p]
        _ ≤ ∑ s ∈ Finset.univ.erase r, (Tslice s).card := Finset.sum_le_sum fun s _ ↦ hslice_pos s
    have hsplit := Finset.add_sum_erase Finset.univ (fun s ↦ (Tslice s).card) (Finset.mem_univ r)
    omega
  have hsingleton {w : ℂ} (hw : w ∈ T) : T.filter (fun x ↦ res x = res w) = {w} :=
    (Finset.eq_of_subset_of_card_le (s := {w}) (t := T.filter (fun x ↦ res x = res w))
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hw, rfl⟩))
      (by rw [Finset.card_singleton]; exact (hslice_one (res w)).le)).symm
  have hc_eq : Monoid.pComplPart p z = ((c 1 / c z : ℚ) : ℂ) := by
    have heq := hS_eq (res z) (res 1)
    simp only [hsingleton hz, hsingleton h1, Finset.sum_singleton, Monoid.pComplPart_one,
      mul_one] at heq; push_cast
    exact eq_div_of_mul_eq (Rat.cast_ne_zero.mpr (hc_ne z hz)) (by linear_combination heq)
  have hc6 : (Monoid.pComplPart p z) ^ 6 = 1 := by
    obtain ⟨k, hk⟩ := hm6
    have hc_m : (Monoid.pComplPart p z) ^ m = 1 := by
      simpa [hcomplN] using Monoid.pComplPart_pow_ordCompl_eq_one hp hN0 (pow_lcm_orderOf_eq_one hz)
    rw [hk, pow_mul, hc_m, one_pow]
  have hc2 : (Monoid.pComplPart p z) ^ 2 = 1 := by
    rw [hc_eq] at hc6 ⊢
    rcases ratCast_pow_six_eq_one_iff.mp hc6 with hq | hq <;> rw [hq] <;> norm_num
  have hp5 : (Monoid.pPart p z) ^ 5 = 1 := by
    simpa [hprojN] using Monoid.pPart_pow_ordProj_eq_one hp hN0 (pow_lcm_orderOf_eq_one hz)
  rw [← Monoid.pPart_mul_pComplPart_eq_self hp (hT.isOfFinOrder hz), mul_pow,
    show (10 : ℕ) = 5 * 2 by decide, pow_mul, hp5, one_pow, one_mul,
    show (5 * 2 : ℕ) = 2 * 5 by decide, pow_mul, hc2, one_pow]

end IsMinimalRootSum

private lemma isMinimalRootSum_of_pair {a b : ℂ} (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : ∃ n : ℕ, 0 < n ∧ a ^ n = 1) (hb : ∃ n : ℕ, 0 < n ∧ b ^ n = 1)
    (hadd : a + b = 0) : IsMinimalRootSum ({a, b} : Finset ℂ) := by
  refine (isMinimalRootSum_iff _).mpr ⟨⟨a, Finset.mem_insert_self a {b}⟩, ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rw [Finset.mem_singleton.mp hz]; exact hb
  · refine ⟨fun _ ↦ 1, fun _ _ ↦ one_ne_zero, ?_⟩
    rw [Finset.sum_pair hab]
    simpa using hadd
  · intro U hU hUne ⟨d, hd_ne, hd_sum⟩
    have hcard_lt : U.card < ({a, b} : Finset ℂ).card := Finset.card_lt_card hU
    rw [Finset.card_pair hab] at hcard_lt
    have hcard_pos : 0 < U.card := Finset.card_pos.mpr hUne
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp (by omega : U.card = 1)
    have hz_mem : z ∈ ({a, b} : Finset ℂ) := hU.1 (hz_eq ▸ Finset.mem_singleton_self z)
    rw [hz_eq, Finset.sum_singleton] at hd_sum
    rcases mul_eq_zero.mp hd_sum with hd0 | hz0
    · exact hd_ne z (hz_eq ▸ Finset.mem_singleton_self z) (Rat.cast_eq_zero.mp hd0)
    · rcases Finset.mem_insert.mp hz_mem with rfl | hz_mem
      · exact ha0 hz0
      · exact hb0 (Finset.mem_singleton.mp hz_mem ▸ hz0)

/-- Non-vacuity and sharpness witness for `Complex.IsMinimalRootSum.card_ne_two_of_forall_ne_neg`:
`{1, -1}` is a minimal vanishing rational root sum of card `2` (containing a negation pair). -/
theorem isMinimalRootSum_one_neg_one : IsMinimalRootSum ({1, -1} : Finset ℂ) :=
  isMinimalRootSum_of_pair (by norm_num) one_ne_zero (by norm_num)
    ⟨1, one_pos, one_pow 1⟩ ⟨2, two_pos, neg_one_sq⟩ (add_neg_cancel 1)

/-- Sharpness witness for `Complex.IsMinimalRootSum.squarefree_lcm_orderOf`: `{I, -I}` is a
minimal vanishing rational root sum with `1 ∉ {I, -I}`, and its order lcm is divisible by `4`
(hence not squarefree). -/
theorem isMinimalRootSum_I_neg_I_not_squarefree :
    IsMinimalRootSum ({Complex.I, -Complex.I} : Finset ℂ) ∧
      ¬ Squarefree (({Complex.I, -Complex.I} : Finset ℂ).lcm orderOf) := by
  have hne : Complex.I ≠ -Complex.I := by
    intro h
    have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).elim (by norm_num) Complex.I_ne_zero
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq, neg_one_sq]
  have hnI4 : (-Complex.I) ^ 4 = 1 := by
    rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num, one_mul, hI4]
  refine ⟨isMinimalRootSum_of_pair hne Complex.I_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    ⟨4, by decide, hI4⟩ ⟨4, by decide, hnI4⟩ (add_neg_cancel Complex.I), ?_⟩
  have hord : orderOf Complex.I = 4 := by
    refine (orderOf_eq_iff (by decide)).mpr ⟨hI4, fun m hm0 hm4 ↦ ?_⟩
    interval_cases m
    · rw [pow_one]
      intro h
      have := congrArg Complex.im h
      norm_num at this
    · rw [Complex.I_sq]; norm_num
    · rw [show (3 : ℕ) = 2 + 1 by decide, pow_add, Complex.I_sq, pow_one, neg_one_mul]
      intro h
      have := congrArg Complex.im h
      norm_num at this
  have h4dvd : 2 * 2 ∣ ({Complex.I, -Complex.I} : Finset ℂ).lcm orderOf := by
    rw [show (2 * 2 : ℕ) = 4 by decide, ← hord]
    exact Finset.dvd_lcm (Finset.mem_insert_self _ _)
  intro hsq
  exact absurd (Nat.isUnit_iff.mp (hsq 2 h4dvd)) (by decide)

end Complex
