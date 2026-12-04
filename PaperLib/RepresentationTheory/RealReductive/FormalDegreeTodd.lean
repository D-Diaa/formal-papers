module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Equivariant Todd Localization, Harish-Chandra Formal Degrees, and Discrete Series of U(p, q)
Following M. Atiyah and W. Schmid (1977), Invent. Math. 42, 1-62, Thms. 5.9 and 9.3, and R.
Parthasarathy (1972), Ann. of Math. (2) 96, 1-30, Thm. 1.
-/

@[expose] public section
namespace RepresentationTheory.RealReductive.FormalDegreeTodd

/-! ### 1. Compact/Noncompact Root Splitting and Standard Weyl Vector on U(p, q) -/
/-- Standard positive root pairs $(i, j)$ with $i < j$ for $\mathfrak{gl}_{p + q}(\mathbb{C})$. -/
def posRootPairs (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := (Finset.univ ×ˢ
    Finset.univ).filter (fun α => α.1 < α.2)
/-- Compact positive root pairs $(i, j)$ inside $\mathfrak{u}(p) \oplus \mathfrak{u}(q)$. -/
def compactPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := (posRootPairs p q).filter (fun
    α => (α.1.1 < p ∧ α.2.1 < p) ∨ (p ≤ α.1.1 ∧ p ≤ α.2.1))
/-- Noncompact positive root pairs $(i, j)$ with $i < p \le j$ at $e(U(p) \times U(q))$. -/
def noncompactPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := (posRootPairs p q).filter
    (fun α => α.1.1 < p ∧ p ≤ α.2.1)
/-- Disjoint decomposition $\Delta^+ = \Delta^+_c \sqcup \Delta^+_n$ of positive roots. -/
theorem compactPosRoots_disjoint_union (p q : ℕ) : Disjoint (compactPosRoots p q)
    (noncompactPosRoots p q) ∧ compactPosRoots p q ∪ noncompactPosRoots p q = posRootPairs p q := by
  refine ⟨Finset.disjoint_left.mpr fun α hc hn => ?_, Finset.ext fun α => ?_⟩
  · simp only [compactPosRoots, noncompactPosRoots, Finset.mem_filter] at hc hn
    exact hc.2.elim (fun h => Nat.not_le_of_lt h.2 hn.2.2) (fun h => Nat.not_lt_of_ge h.1 hn.2.1)
  · simp only [Finset.mem_union, compactPosRoots, noncompactPosRoots, posRootPairs,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨fun h => h.elim And.left And.left, fun hlt => ?_⟩
    by_cases h1 : α.1.1 < p
    · exact if h2 : α.2.1 < p then Or.inl ⟨hlt, Or.inl ⟨h1, h2⟩⟩ else Or.inr ⟨hlt, h1,
      Nat.le_of_not_lt h2⟩
    · have hp1 : p ≤ α.1.1 := Nat.le_of_not_lt h1
      exact Or.inl ⟨hlt, Or.inr ⟨hp1, le_trans hp1 (le_of_lt hlt)⟩⟩
private theorem card_ltPairs (n : ℕ) : ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter
    (fun α => α.1 < α.2)).card = Nat.choose n 2 := by
  have hbij : ((Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)).filter (fun α => α.1 <
    α.2)).card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := Finset.card_bij (fun
    α _ => {α.1, α.2}) (fun α hα => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
    Finset.card_pair (ne_of_lt (Finset.mem_filter.mp hα).2)⟩)
      (fun α₁ hα₁ α₂ hα₂ heq => by
        have h1 := (Finset.mem_filter.mp hα₁).2
        have h2 := (Finset.mem_filter.mp hα₂).2
        have hm1 : α₁.1 ∈ ({α₂.1, α₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have hm2 : α₁.2 ∈ ({α₂.1, α₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)
        have hn1 : α₂.1 ∈ ({α₁.1, α₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_self _ _
        have hn2 : α₂.2 ∈ ({α₁.1, α₁.2} : Finset (Fin n)) := heq.symm ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1 hn2
        exact Prod.ext (hm1.elim id fun h => hn1.elim Eq.symm fun h' => False.elim (lt_asymm h1 (h ▸
          h' ▸ h2))) (hm2.elim (fun h => hn2.elim (fun h' => False.elim (lt_asymm h1 (h' ▸ h ▸ h2)))
          (fun h' => False.elim (lt_irrefl α₂.1 (lt_of_lt_of_eq h2 (h'.trans h))))) id))
      (fun s hs => by
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact absurd rfl hab
        · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]
/-- Cardinalities of positive, noncompact positive, and compact positive root sets. -/
theorem card_posRoots_splitting (p q : ℕ) : (posRootPairs p q).card = Nat.choose (p + q) 2 ∧
    (noncompactPosRoots p q).card = p * q ∧ (compactPosRoots p q).card + p * q = Nat.choose (p + q)
    2 := by
  have hp : (posRootPairs p q).card = Nat.choose (p + q) 2 := card_ltPairs (p + q)
  have hn : (noncompactPosRoots p q).card = p * q := by
    have heq : (Finset.univ : Finset (Fin p × Fin q)).card = (noncompactPosRoots p q).card :=
      Finset.card_bij (fun ab _ => (Fin.castAdd q ab.1, Fin.natAdd p ab.2))
        (fun ab _ => by
          simp only [noncompactPosRoots, posRootPairs, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
          exact ⟨lt_of_lt_of_le ab.1.2 (Nat.le_add_right p ab.2.1), ab.1.2, Nat.le_add_right p
            ab.2.1⟩)
        (fun _ _ _ _ h => Prod.ext (Fin.ext (congrArg (fun x => x.1.1) h)) (Fin.ext
          (Nat.add_left_cancel (congrArg (fun x => x.2.1) h))))
        (fun α hα => by
          have h := (Finset.mem_filter.mp hα).2
          rcases Nat.exists_eq_add_of_le h.2 with ⟨d, hd⟩
          exact ⟨(⟨α.1.1, h.1⟩, ⟨d, by omega⟩), Finset.mem_univ _,
            Prod.ext rfl (Fin.ext (by simp [hd]))⟩)
    rw [← heq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdu := compactPosRoots_disjoint_union p q
  exact ⟨hp, hn, by rw [← hn, ← Finset.card_union_of_disjoint hdu.1, hdu.2, hp]⟩
/-- Root pairing $\langle \mu, e_i - e_j \rangle = \mu_i - \mu_j$ for a Cartan parameter $\mu$. -/
def rootPair {R : Type*} [Ring R] {n : ℕ} (lam : Fin n → R) (α : Fin n × Fin n) : R := lam α.1 - lam
    α.2
/-- Diagonal root pairing $\langle \mu, e_i - e_i \rangle$ vanishes. -/
@[scoped simp] theorem rootPair_self {R : Type*} [Ring R] {n : ℕ} (lam : Fin n → R) (i : Fin n) :
    rootPair lam (i, i) = 0 := sub_self (lam i)
/-- Reversing a root pair negates the root pairing. -/
theorem rootPair_swap {R : Type*} [Ring R] {n : ℕ} (lam : Fin n → R) (i j : Fin n) :
    rootPair lam (j, i) = -rootPair lam (i, j) := by simp only [rootPair, neg_sub]
/-- Regularity: $\lambda$ is injective iff $\langle \lambda, \alpha \rangle \ne 0$ on $\Delta^+$. -/
theorem injective_iff_rootPair_ne_zero {R : Type*} [Ring R] (p q : ℕ) (lam : Fin (p + q) → R) :
    Function.Injective lam ↔ ∀ α ∈ posRootPairs p q, rootPair lam α ≠ 0 := by
  refine ⟨fun hinj α hα hzero => ne_of_lt (Finset.mem_filter.mp hα).2 (hinj (sub_eq_zero.mp hzero)),
    fun hne i j hij => ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (hne (i, j) (by simp [posRootPairs, hlt]) (sub_eq_zero.mpr hij))
  · rfl
  · exact False.elim (hne (j, i) (by simp [posRootPairs, hgt]) (sub_eq_zero.mpr hij.symm))
/-- Twice the standard Weyl vector $2\rho \in \mathbb{Z}^{p + q}$, with entry $(p + q) - 1 - 2k$. -/
def twoRhoInt (p q : ℕ) (k : Fin (p + q)) : ℤ := (p + q : ℤ) - 1 - 2 * (k.1 : ℤ)
/-- Coordinate sum of all positive roots $\sum_{\alpha \in \Delta^+} \alpha$ equals $2\rho$. -/
theorem sum_posRootPairs_eq_twoRhoInt (p q : ℕ) (k : Fin (p + q)) : (∑ α ∈ posRootPairs p q, ((if
    α.1 = k then (1 : ℤ) else 0) - (if α.2 = k then (1 : ℤ) else 0))) = twoRhoInt p q k := by
  have hf1 : ((posRootPairs p q).filter fun α => α.1 = k) = (Finset.Ioi k).image (k, ·) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, posRootPairs, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_Ioi, Prod.mk.injEq]
    exact ⟨fun ⟨h, hk⟩ => ⟨j, hk ▸ h, hk.symm, rfl⟩, fun ⟨_, hj, hi, rfl⟩ => ⟨hi ▸ hj, hi.symm⟩⟩
  have hf2 : ((posRootPairs p q).filter fun α => α.2 = k) = (Finset.Iio k).image (·, k) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, posRootPairs, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_Iio, Prod.mk.injEq]
    exact ⟨fun ⟨h, hk⟩ => ⟨i, hk ▸ h, rfl, hk.symm⟩, fun ⟨_, hi, rfl, hj⟩ => ⟨hj ▸ hi, hj.symm⟩⟩
  have hklt : k.1 < p + q := k.2
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole, hf1, hf2,
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2, Finset.card_image_of_injective
    _ fun _ _ h => (Prod.mk.inj h).1, Fin.card_Ioi k, Fin.card_Iio k, twoRhoInt]
  omega
/-- Standard half-sum of positive roots $\rho = \frac{1}{2}\sum_{\alpha \in \Delta^+} \alpha$. -/
noncomputable def standardRho (K : Type*) [Field K] (p q : ℕ) (k : Fin (p + q)) : K := (twoRhoInt p
    q k : K) / 2
/-- Over any characteristic-zero field, $\langle \rho, e_i - e_j \rangle = j - i$. -/
theorem rootPair_standardRho (K : Type*) [Field K] [CharZero K] (p q : ℕ) (α : Fin (p + q) × Fin (p
    + q)) : rootPair (standardRho K p q) α = (α.2.1 : K) - (α.1.1 : K) := by
  simp only [rootPair, standardRho, twoRhoInt]
  push_cast
  ring
/-- Nonvanishing Weyl factor $\langle \rho, \alpha \rangle \ne 0$ on $\Delta^+$ in char zero. -/
theorem rootPair_standardRho_ne_zero (K : Type*) [Field K] [CharZero K] (p q : ℕ) {α : Fin (p + q) ×
    Fin (p + q)} (hα : α ∈ posRootPairs p q) : rootPair (standardRho K p q) α ≠ 0 := by
  rw [rootPair_standardRho]
  exact fun h => ne_of_gt (Finset.mem_filter.mp hα).2 (Fin.ext (Nat.cast_injective (sub_eq_zero.mp
    h)))
/-- Strict positivity $\langle \rho, \alpha \rangle > 0$ on $\Delta^+$ over ordered fields. -/
theorem rootPair_standardRho_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p q
    : ℕ) {α : Fin (p + q) × Fin (p + q)} (hα : α ∈ posRootPairs p q) : 0 < rootPair (standardRho K p
    q) α := by
  rw [rootPair_standardRho]
  have hlt : (α.1.1 : K) < (α.2.1 : K) := Nat.cast_lt.mpr (Finset.mem_filter.mp hα).2
  linarith
/-- Standard Weyl denominator $\prod_{\alpha \in \Delta^+} \langle \rho, \alpha \rangle$. -/
noncomputable def weylDenominator (K : Type*) [Field K] (p q : ℕ) : K := ∏ α ∈ posRootPairs p q,
    rootPair (standardRho K p q) α
/-- The Weyl denominator is nonzero in characteristic zero. -/
theorem weylDenominator_ne_zero (K : Type*) [Field K] [CharZero K] (p q : ℕ) : weylDenominator K p q
    ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ hα => rootPair_standardRho_ne_zero K p q hα
/-- The Weyl denominator is strictly positive over any linearly ordered field. -/
theorem weylDenominator_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p q : ℕ)
    : 0 < weylDenominator K p q := Finset.prod_pos fun _ hα => rootPair_standardRho_pos p q hα

/-! ### 2. Equivariant A-Hat and Todd Identity-Coset Localization (Invent. Math. 42 Thm. 5.9) -/
/-- Equivariant $\widehat{A}$-factor $z / (e^{z/2} - e^{-z/2})$ normalized to $1$ at $z = 0$. -/
noncomputable def aHatFactor (z : ℂ) : ℂ := if z = 0 then 1 else z / (Complex.exp (z / 2) -
    Complex.exp (-(z / 2)))
/-- Equivariant Todd factor $z / (1 - e^{-z})$ normalized to $1$ at $z = 0$. -/
noncomputable def toddFactor (z : ℂ) : ℂ := if z = 0 then 1 else z / (1 - Complex.exp (-z))
/-- Normalization $\widehat{A}(0) = 1$ at the origin. -/
@[scoped simp] theorem aHatFactor_zero : aHatFactor 0 = 1 := by simp [aHatFactor]
/-- Normalization $\mathrm{Td}(0) = 1$ at the origin. -/
@[scoped simp] theorem toddFactor_zero : toddFactor 0 = 1 := by simp [toddFactor]
/-- Spinor half-twist identity $\mathrm{Td}(z) = e^{z/2} \widehat{A}(z)$ away from poles. -/
theorem toddFactor_eq_exp_mul_aHat {z : ℂ} (htd : z ≠ 0 → 1 - Complex.exp (-z) ≠ 0) : toddFactor z =
    Complex.exp (z / 2) * aHatFactor z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp only [toddFactor, aHatFactor, hz, ↓reduceIte]
    have hexp : Complex.exp (-(z / 2)) * (Complex.exp (z / 2) - Complex.exp (-(z / 2))) = 1 -
      Complex.exp (-z) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      exact congrArg (1 - ·) (congrArg Complex.exp (by ring))
    have h2 : Complex.exp (z / 2) - Complex.exp (-(z / 2)) ≠ 0 := fun hzero => htd hz (by rw [←
      hexp, hzero, mul_zero])
    rw [← hexp]
    field_simp [h2, Complex.exp_ne_zero]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
/-- Small-parameter spinor denominator limit $(e^{s r / 2} - e^{-s r / 2}) / s \to r$. -/
theorem tendsto_spinor_denom_slope (r : ℝ) : Filter.Tendsto (fun s : ℝ => (Real.exp (s * r / 2) -
    Real.exp (-(s * r / 2))) / s) (nhdsWithin 0 {0}ᶜ) (nhds r) := by
  have hd1 : HasDerivAt (fun s : ℝ => Real.exp (s * (r / 2))) (r / 2) 0 := ((hasDerivAt_id (0 :
    ℝ)).mul_const (r / 2)).exp.congr_deriv (by simp)
  have hd2 : HasDerivAt (fun s : ℝ => Real.exp (s * (-(r / 2)))) (-(r / 2)) 0 := ((hasDerivAt_id (0
    : ℝ)).mul_const (-(r / 2))).exp.congr_deriv (by simp)
  have hsub : HasDerivAt (fun s : ℝ => Real.exp (s * (r / 2)) - Real.exp (s * (-(r / 2)))) r 0 :=
    (hd1.sub hd2).congr_deriv (by ring)
  refine hsub.tendsto_slope_zero.congr' (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  rw [zero_add, zero_mul, zero_mul, sub_self, sub_zero, smul_eq_mul, inv_mul_eq_div]
  exact congrArg₂ (· / ·) (congrArg₂ (· - ·) (by rw [mul_div_assoc]) (congrArg Real.exp (by ring)))
    rfl
private theorem tendstoProd {n : ℕ} (s : Finset (Fin n × Fin n)) (f : (Fin n × Fin n) → ℝ → ℝ)
    (g : (Fin n × Fin n) → ℝ) (l : Filter ℝ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x => ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using tendsto_const_nhds
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem
      hi))
/-- Scaled equivariant spinor denominator product converges as $s \to 0$ ($s \ne 0$). -/
theorem tendsto_spinor_weylDenominator (p q : ℕ) : Filter.Tendsto (fun s : ℝ => ∏ α ∈ posRootPairs p
    q, (Real.exp (s * rootPair (standardRho ℝ p q) α / 2) - Real.exp (-(s * rootPair (standardRho ℝ
    p q) α / 2))) / s) (nhdsWithin 0 {0}ᶜ) (nhds (weylDenominator ℝ p q)) := tendstoProd
    (posRootPairs p q) _ _ _ fun α _ => tendsto_spinor_denom_slope (rootPair (standardRho ℝ p q) α)
/-- Convergent Bosonic character on the noncompact tangent polydisk. -/
noncomputable def noncompactBosonicSeries (p q : ℕ) (z : (Fin (p + q) × Fin (p + q)) → ℂ) : ℂ := ∏ β
    ∈ noncompactPosRoots p q, ∑' m : ℕ, (z β) ^ m
/-- Polydisk summability and product evaluation of the noncompact Bosonic series. -/
theorem noncompactBosonicSeries_polydisk (p q : ℕ) {z : (Fin (p + q) × Fin (p + q)) → ℂ} (hz : ∀ β ∈
    noncompactPosRoots p q, ‖z β‖ < 1) : (∀ β ∈ noncompactPosRoots p q, Summable fun m : ℕ => (z β)
    ^ m) ∧ (∏ β ∈ noncompactPosRoots p q, (1 - z β)) ≠ 0 ∧ noncompactBosonicSeries p q z = (∏ β ∈
    noncompactPosRoots p q, (1 - z β))⁻¹ := by
  refine ⟨fun β hβ => summable_geometric_of_norm_lt_one (hz β hβ), Finset.prod_ne_zero_iff.mpr fun β
    hβ hsub => ?_, ?_⟩
  · have hnorm : ‖z β‖ = 1 := by simp [(sub_eq_zero.mp hsub).symm]
    exact lt_irrefl (1 : ℝ) (hnorm ▸ hz β hβ)
  · rw [noncompactBosonicSeries, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun β hβ => tsum_geometric_of_norm_lt_one (hz β hβ)
/-- Weyl alternating sum for a multi-exponent $e : \mathrm{Fin}\,n \to \mathbb{N}$. -/
def weylAlternant {R : Type*} [CommRing R] {n : ℕ} (e : Fin n → ℕ) (lam : Fin n → R) : R := ∑ σ :
    Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ j : Fin n, lam (σ j) ^ e j
/-- Determinant representation of the Weyl alternating sum for any multi-exponent $e$. -/
theorem weylAlternant_eq_det {R : Type*} [CommRing R] {n : ℕ} (e : Fin n → ℕ) (lam : Fin n → R) :
    weylAlternant e lam = (Matrix.of fun i j : Fin n => lam i ^ e j).det := by
  rw [Matrix.det_apply', weylAlternant]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl
private theorem cardSum_le (s : Finset ℕ) : Nat.choose s.card 2 ≤ ∑ x ∈ s, x := by
  induction hn : s.card generalizing s with
  | zero => simp
  | succ k ih =>
    have hne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.max' hne
    let s' := s.erase m
    have hm : m ∈ s := Finset.max'_mem s hne
    have hcard' : s'.card = k := by rw [Finset.card_erase_of_mem hm, hn, Nat.add_sub_cancel]
    have hle_c := Finset.card_le_card (show s' ⊆ Finset.range m from fun x hx =>
      Finset.mem_range.mpr (lt_of_le_of_ne (Finset.le_max' s x (Finset.mem_of_mem_erase hx))
      (Finset.ne_of_mem_erase hx)))
    rw [hcard', Finset.card_range] at hle_c
    have hih : Nat.choose k 2 ≤ ∑ x ∈ s', x := ih s' hcard'
    have hsum : ∑ x ∈ s, x = m + ∑ x ∈ s', x := (Finset.add_sum_erase s id hm).symm
    have hchoose : Nat.choose (k + 1) 2 = k + Nat.choose k 2 := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
    omega
/-- Pigeonhole vanishing of sub-top-degree Weyl alternants of total degree $< |\Delta^+|$. -/
theorem weylAlternant_eq_zero_of_sum_lt {R : Type*} [CommRing R] (p q : ℕ) {e : Fin (p + q) → ℕ} (he
    : (∑ j : Fin (p + q), e j) < (posRootPairs p q).card) (lam : Fin (p + q) → R) : weylAlternant e
    lam = 0 := by
  rw [(card_posRoots_splitting p q).1] at he
  have hnot_inj : ¬Function.Injective e := fun hinj => by
    have hcard : (Finset.univ.image e).card = p + q := by
      rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]
    have hle := cardSum_le (Finset.univ.image e)
    rw [hcard, Finset.sum_image fun _ _ _ _ h => hinj h] at hle
    exact not_le_of_gt he hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨j₁, j₂, hej, hjne⟩
  rw [weylAlternant_eq_det]
  exact Matrix.det_zero_of_column_eq hjne fun _ => by simp [hej]
/-- Canonical staircase exponents $e_j = j$ of top homogeneous degree $\binom{n}{2}$. -/
def staircaseExponents (n : ℕ) (j : Fin n) : ℕ := j.1
private theorem vandermonde_signed {R : Type*} [CommRing R] (p q : ℕ) (lam : Fin (p + q) → R) :
    weylAlternant (staircaseExponents (p + q)) lam = (-1 : R) ^ (posRootPairs p q).card * ∏ α ∈
    posRootPairs p q, rootPair lam α := by
  rw [show weylAlternant (staircaseExponents (p + q)) lam = (Matrix.vandermonde lam).det from
    weylAlternant_eq_det _ _, Matrix.det_vandermonde]
  let rowSet : Fin (p + q) → Finset (Fin (p + q) × Fin (p + q)) := fun i => (Finset.Ioi i).image
    (fun j => (i, j))
  have hbij : posRootPairs p q = Finset.univ.biUnion rowSet := Finset.ext fun ⟨i, j⟩ => by
    simp only [posRootPairs, rowSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioi, Prod.mk.injEq]
    exact ⟨fun hij => ⟨i, j, hij, rfl, rfl⟩, fun ⟨_, _, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab⟩
  have hprod : (∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i, (lam j - lam i)) = ∏ α ∈ posRootPairs p q,
    (lam α.2 - lam α.1) := by
    rw [hbij, Finset.prod_biUnion]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_image]
      exact fun _ _ _ _ heq => (Prod.mk.inj heq).2
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun α h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hprod, show (∏ α ∈ posRootPairs p q, (lam α.2 - lam α.1)) = ∏ α ∈ posRootPairs p q, (-1 : R) *
    rootPair lam α from
    Finset.prod_congr rfl fun _ _ => by rw [rootPair, neg_one_mul, neg_sub],
    Finset.prod_mul_distrib, Finset.prod_const]
/-- Top-degree equivariant Todd residue localized at $e(U(p) \times U(q))$. -/
noncomputable def toddLocalizedResidue {K : Type*} [Field K] (p q : ℕ) (cSub : (Fin (p + q) → ℕ) →
    K) (S : Finset (Fin (p + q) → ℕ)) (lam : Fin (p + q) → K) : K := (weylAlternant
    (staircaseExponents (p + q)) lam + ∑ e ∈ S, cSub e * weylAlternant e lam) / weylAlternant
    (staircaseExponents (p + q)) (standardRho K p q)
/-- Atiyah-Schmid identity-coset Todd residue localization (Invent. Math. 42, Theorem 5.9). -/
theorem toddResidue_eq_compact_mul_noncompact {K : Type*} [Field K] [CharZero K] (p q : ℕ) (cSub :
    (Fin (p + q) → ℕ) → K) (S : Finset (Fin (p + q) → ℕ)) (hS : ∀ e ∈ S, (∑ j : Fin (p + q), e j) <
    (posRootPairs p q).card) (lam : Fin (p + q) → K) : weylAlternant (staircaseExponents (p + q))
    (standardRho K p q) ≠ 0 ∧ toddLocalizedResidue p q cSub S lam = (∏ α ∈ compactPosRoots p q,
    rootPair lam α / rootPair (standardRho K p q) α) * (∏ β ∈ noncompactPosRoots p q, rootPair lam β
    / rootPair (standardRho K p q) β) := by
  have hsign : (-1 : K) ^ (posRootPairs p q).card ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  refine ⟨?_, ?_⟩
  · rw [vandermonde_signed]
    exact mul_ne_zero hsign (weylDenominator_ne_zero K p q)
  · have hsub : (∑ e ∈ S, cSub e * weylAlternant e lam) = 0 := Finset.sum_eq_zero fun e he => by
      rw [weylAlternant_eq_zero_of_sum_lt p q (hS e he) lam, mul_zero]
    have hdu := compactPosRoots_disjoint_union p q
    rw [toddLocalizedResidue, hsub, add_zero, vandermonde_signed, vandermonde_signed,
      mul_div_mul_left _ _ hsign, ← Finset.prod_div_distrib, ← hdu.2, Finset.prod_union hdu.1]

/-! ### 3. Chamber-Adapted Roots, Formal Degree, Compact Weyl Group, and (p, q)-Shuffles -/
/-- Oriented Weyl root-pairing ratio relative to standard positive roots. -/
noncomputable def weylRootRatio {K : Type*} [Field K] (p q : ℕ) (lam : Fin (p + q) → K) : K := ∏ α ∈
    posRootPairs p q, rootPair lam α / rootPair (standardRho K p q) α
/-- Weyl permutation covariance of the oriented root-pairing ratio. -/
theorem weylRootRatio_comp_perm {K : Type*} [Field K] (p q : ℕ) (lam : Fin (p + q) → K)
    (σ : Equiv.Perm (Fin (p + q))) : weylRootRatio p q (lam ∘ σ) = (Equiv.Perm.sign σ : ℤ) *
    weylRootRatio p q lam := by
  have hdet : (Matrix.vandermonde (lam ∘ σ)).det = (Equiv.Perm.sign σ : ℤ) * (Matrix.vandermonde
    lam).det := by
    rw [show Matrix.vandermonde (lam ∘ σ) = (Matrix.vandermonde lam).submatrix σ id from Matrix.ext
      fun _ _ => rfl, Matrix.det_permute σ (Matrix.vandermonde lam)]
  have hv : ∀ μ : Fin (p + q) → K, (Matrix.vandermonde μ).det =
      (-1 : K) ^ (posRootPairs p q).card * ∏ α ∈ posRootPairs p q, rootPair μ α := fun μ => by
    rw [← vandermonde_signed, weylAlternant_eq_det]
    rfl
  rw [hv, hv] at hdet
  have hsign : (-1 : K) ^ (posRootPairs p q).card ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hprod : (∏ α ∈ posRootPairs p q, rootPair (lam ∘ σ) α) =
      (Equiv.Perm.sign σ : ℤ) * ∏ α ∈ posRootPairs p q, rootPair lam α :=
    mul_left_cancel₀ hsign (by linear_combination hdet)
  rw [weylRootRatio, weylRootRatio, Finset.prod_div_distrib, Finset.prod_div_distrib, hprod,
    mul_div_assoc]
/-- Chamber-adapted positive roots $\Delta^+(\lambda) = \{(i, j) : \lambda_j < \lambda_i\}$. -/
def chamberPosRoots {K : Type*} [LinearOrder K] (p q : ℕ) (lam : Fin (p + q) → K) : Finset (Fin (p +
    q) × Fin (p + q)) := (Finset.univ ×ˢ Finset.univ).filter (fun α => lam α.2 < lam α.1)
/-- Half-sum $\rho(\lambda) = \frac{1}{2}\sum_{\alpha \in \Delta^+(\lambda)} \alpha$. -/
noncomputable def chamberRho {K : Type*} [Field K] [LinearOrder K] (p q : ℕ) (lam : Fin (p + q) → K)
    (k : Fin (p + q)) : K := ((∑ β ∈ chamberPosRoots p q lam, ((if β.1 = k then (1 : ℤ) else 0) -
    (if β.2 = k then (1 : ℤ) else 0)) : ℤ) : K) / 2
/-- Chamber-adapted root-pairing product over chamber positive roots. -/
noncomputable def chamberRootProduct {K : Type*} [Field K] [LinearOrder K] (p q : ℕ) (lam : Fin (p +
    q) → K) : K := ∏ α ∈ chamberPosRoots p q lam, rootPair lam α / rootPair (chamberRho p q lam) α
private theorem chamberSurj {K : Type*} [LinearOrder K] (p q : ℕ) {lam : Fin (p + q) → K} (hreg :
    Function.Injective lam) : ∀ b ∈ chamberPosRoots p q lam, ∃ a, ∃ (_ : a ∈ posRootPairs p q),
    (Tuple.sortDesc lam a.1, Tuple.sortDesc lam a.2) = b := by
  let w := Tuple.sortDesc lam
  have hanti : StrictAnti (lam ∘ w) := (Tuple.antitone_sortDesc lam).strictAnti_of_injective
    (hreg.comp w.injective)
  refine fun β hβ => ⟨(w.symm β.1, w.symm β.2), ?_, Prod.ext (w.apply_symm_apply β.1)
    (w.apply_symm_apply β.2)⟩
  simp only [posRootPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  refine hanti.lt_iff_gt.mp ?_
  dsimp only [Function.comp_apply]
  rw [w.apply_symm_apply, w.apply_symm_apply]
  exact (Finset.mem_filter.mp hβ).2
private theorem chamberRho_sort {K : Type*} [Field K] [LinearOrder K] (p q : ℕ)
    {lam : Fin (p + q) → K} (hreg : Function.Injective lam) (k : Fin (p + q)) : chamberRho p q
    lam (Tuple.sortDesc lam k) = standardRho K p q k := by
  let w := Tuple.sortDesc lam
  have hanti : StrictAnti (lam ∘ w) := (Tuple.antitone_sortDesc lam).strictAnti_of_injective
    (hreg.comp w.injective)
  have hsum : (∑ β ∈ chamberPosRoots p q lam, ((if β.1 = w k then (1 : ℤ) else 0) - (if β.2 = w k
    then (1 : ℤ) else 0))) = ∑ α ∈ posRootPairs p q, ((if α.1 = k then (1 : ℤ) else 0) - (if α.2 = k
    then (1 : ℤ) else 0)) := by
    refine (Finset.sum_bij (fun α _ => (w α.1, w α.2)) ?_ (fun _ _ _ _ h => Prod.ext (w.injective
      (Prod.mk.inj h).1) (w.injective (Prod.mk.inj h).2))
      (chamberSurj p q hreg) (fun _ _ => by simp only [w.injective.eq_iff])).symm
    intro α hα
    simp only [chamberPosRoots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact hanti (Finset.mem_filter.mp hα).2
  rw [chamberRho, hsum, sum_posRootPairs_eq_twoRhoInt, standardRho]
/-- Strict positivity and nonvanishing of chamber Weyl denominator factors. -/
theorem rootPair_chamberRho_pos {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (p q :
    ℕ) {lam : Fin (p + q) → K} (hreg : Function.Injective lam) {β : Fin (p + q) × Fin (p + q)} (hβ :
    β ∈ chamberPosRoots p q lam) : 0 < rootPair (chamberRho p q lam) β ∧ rootPair (chamberRho p q
    lam) β ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w : Equiv.Perm (Fin (p + q)), w = Tuple.sortDesc lam := ⟨_, rfl⟩
  have hanti : StrictAnti (lam ∘ w) := hw ▸ (Tuple.antitone_sortDesc lam).strictAnti_of_injective
    (hreg.comp (Tuple.sortDesc lam).injective)
  have hlt : w.symm β.1 < w.symm β.2 := hanti.lt_iff_gt.mp (by
    dsimp only [Function.comp_apply]
    rw [w.apply_symm_apply, w.apply_symm_apply]
    exact (Finset.mem_filter.mp hβ).2)
  have h1 := chamberRho_sort p q hreg (w.symm β.1)
  have h2 := chamberRho_sort p q hreg (w.symm β.2)
  rw [← hw, w.apply_symm_apply] at h1 h2
  have hmem : (w.symm β.1, w.symm β.2) ∈ posRootPairs p q :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
  have hpos : 0 < rootPair (chamberRho p q lam) β := by
    rw [rootPair, h1, h2]
    exact rootPair_standardRho_pos (K := K) p q hmem
  exact ⟨hpos, ne_of_gt hpos⟩
/-- Chamber root cardinality, absolute Weyl identity, and positivity on regular parameters. -/
theorem chamberRootProduct_eq_abs_weyl {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : ℕ) {lam : Fin (p + q) → K} (hreg : Function.Injective lam) : (chamberPosRoots p q
    lam).card = Nat.choose (p + q) 2 ∧ chamberRootProduct p q lam = |weylRootRatio p q lam| ∧ 0 <
    chamberRootProduct p q lam := by
  let w := Tuple.sortDesc lam
  have hanti : StrictAnti (lam ∘ w) := (Tuple.antitone_sortDesc lam).strictAnti_of_injective
    (hreg.comp w.injective)
  have hmap : ∀ α ∈ posRootPairs p q, (w α.1, w α.2) ∈ chamberPosRoots p q lam := fun α hα => by
    simp only [chamberPosRoots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact hanti (Finset.mem_filter.mp hα).2
  have hinj : ∀ a₁ ∈ posRootPairs p q, ∀ a₂ ∈ posRootPairs p q, (w a₁.1, w a₁.2) = (w a₂.1, w a₂.2)
    → a₁ = a₂ := fun _ _ _ _ h => Prod.ext (w.injective (Prod.mk.inj h).1) (w.injective (Prod.mk.inj
    h).2)
  have hcard : (chamberPosRoots p q lam).card = Nat.choose (p + q) 2 := by
    rw [← (card_posRoots_splitting p q).1]
    exact (Finset.card_bij (fun α _ => (w α.1, w α.2)) hmap hinj (chamberSurj p q hreg)).symm
  have hprod : chamberRootProduct p q lam = weylRootRatio p q (lam ∘ w) := by
    rw [chamberRootProduct, weylRootRatio]
    refine (Finset.prod_bij (fun α _ => (w α.1, w α.2)) hmap hinj (chamberSurj p q hreg) fun α _ =>
      ?_).symm
    have h1 : chamberRho p q lam (w α.1) = standardRho K p q α.1 := chamberRho_sort p q hreg α.1
    have h2 : chamberRho p q lam (w α.2) = standardRho K p q α.2 := chamberRho_sort p q hreg α.2
    dsimp only [rootPair, Function.comp_apply]
    rw [h1, h2]
  have hpos : 0 < weylRootRatio p q (lam ∘ w) := Finset.prod_pos fun α hα => div_pos (sub_pos.mpr
    (hanti (Finset.mem_filter.mp hα).2)) (rootPair_standardRho_pos p q hα)
  have habs_sign : |((Equiv.Perm.sign w : ℤ) : K)| = 1 :=
    (Int.units_eq_one_or (Equiv.Perm.sign w)).elim (fun hs => by simp [hs]) (fun hs => by simp [hs])
  rw [hprod]
  exact ⟨hcard, by rw [← abs_of_pos hpos, weylRootRatio_comp_perm, abs_mul, habs_sign, one_mul],
    hpos⟩
/-- Compact dominance predicate: $\lambda$ is strictly decreasing along every compact root. -/
def IsCompactDominant {K : Type*} [Preorder K] (p q : ℕ) (lam : Fin (p + q) → K) : Prop := ∀ α ∈
    compactPosRoots p q, lam α.2 < lam α.1
/-- Noncompact root inversion count indexing Dolbeault degree and chirality parity. -/
def noncompactInversions {K : Type*} [LinearOrder K] (p q : ℕ) (lam : Fin (p + q) → K) : ℕ :=
    ((noncompactPosRoots p q).filter (fun β => lam β.1 < lam β.2)).card
/-- Parthasarathy-Atiyah-Schmid chamber sign identity for compact-dominant regular $\lambda$. -/
theorem chamberRootProduct_eq_signed_weyl {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing
    K] (p q : ℕ) {lam : Fin (p + q) → K} (hreg : Function.Injective lam) (hdom : IsCompactDominant p
    q lam) : chamberRootProduct p q lam = (-1 : K) ^ noncompactInversions p q lam * weylRootRatio p
    q lam := by
  rw [(chamberRootProduct_eq_abs_weyl p q hreg).2.1, weylRootRatio, Finset.prod_div_distrib, ←
    weylDenominator, abs_div, abs_of_pos (weylDenominator_pos (K := K) p q)]
  have hcomp_abs : (∏ α ∈ compactPosRoots p q, |rootPair lam α|) = ∏ α ∈ compactPosRoots p q,
    rootPair lam α := Finset.prod_congr rfl fun α hα => abs_of_pos (sub_pos.mpr (hdom α hα))
  let invSet := (noncompactPosRoots p q).filter (fun β => lam β.1 < lam β.2)
  let posSet := (noncompactPosRoots p q).filter (fun β => ¬lam β.1 < lam β.2)
  have hdisj : Disjoint invSet posSet := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : invSet ∪ posSet = noncompactPosRoots p q := Finset.ext fun β => by
    simp only [invSet, posSet, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h => if hlt : lam β.1 < lam β.2 then Or.inl ⟨h,
      hlt⟩ else Or.inr ⟨h, hlt⟩⟩
  have hnon_abs : (∏ β ∈ noncompactPosRoots p q, |rootPair lam β|) = (-1 : K) ^ noncompactInversions
    p q lam * ∏ β ∈ noncompactPosRoots p q, rootPair lam β := by
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_union hdisj]
    have heq : (∏ β ∈ invSet, |rootPair lam β|) = ∏ β ∈ invSet, (-1 : K) * rootPair lam β :=
      Finset.prod_congr rfl fun β hβ => by
        rw [rootPair, abs_of_neg (sub_neg.mpr (Finset.mem_filter.mp hβ).2)]
        ring
    have hpos_prod : (∏ β ∈ posSet, |rootPair lam β|) = ∏ β ∈ posSet, rootPair lam β :=
      Finset.prod_congr rfl fun β hβ => abs_of_nonneg (sub_nonneg.mpr (not_lt.mp
      (Finset.mem_filter.mp hβ).2))
    rw [heq, Finset.prod_mul_distrib, Finset.prod_const, hpos_prod, noncompactInversions, mul_assoc]
  have hdu := compactPosRoots_disjoint_union p q
  rw [Finset.abs_prod, ← hdu.2, Finset.prod_union hdu.1, Finset.prod_union hdu.1, hcomp_abs,
    hnon_abs]
  ring
/-- Chamber-independent normalized formal-degree magnitude. -/
noncomputable def normalizedFormalDegree {K : Type*} [Field K] [LinearOrder K] (p q : ℕ) (lam : Fin
    (p + q) → K) : K := |weylRootRatio p q lam|
/-- Canonical Harish-Chandra Plancherel normalization constant $c_{p, q} = (2\pi)^{-p q} > 0$. -/
noncomputable def harishChandraConst (p q : ℕ) : ℝ := ((2 * Real.pi) ^ (p * q))⁻¹
/-- Strict positivity of the Harish-Chandra normalization constant $c_{p, q} > 0$. -/
theorem harishChandraConst_pos (p q : ℕ) : 0 < harishChandraConst p q := by
  rw [harishChandraConst]
  positivity
/-- Exact Harish-Chandra Plancherel formal degree $d(\pi_\lambda)$. -/
noncomputable def formalDegree (p q : ℕ) (lam : Fin (p + q) → ℝ) : ℝ := harishChandraConst p q *
    normalizedFormalDegree p q lam
/-- Chamber-product formula and strict positivity of the Harish-Chandra formal degree. -/
theorem formalDegree_eq_chamber_and_pos (p q : ℕ) {lam : Fin (p + q) → ℝ} (hreg : Function.Injective
    lam) : formalDegree p q lam = harishChandraConst p q * chamberRootProduct p q lam ∧ 0 <
    formalDegree p q lam := by
  have hch := (chamberRootProduct_eq_abs_weyl p q hreg).2
  refine ⟨by rw [formalDegree, normalizedFormalDegree, hch.1], ?_⟩
  rw [formalDegree, normalizedFormalDegree, ← hch.1]
  exact mul_pos (harishChandraConst_pos p q) hch.2
/-- Full Weyl-group (and $W_K$-) invariance of normalized and Plancherel formal degrees. -/
theorem formalDegree_comp_perm (p q : ℕ) (lam : Fin (p + q) → ℝ) (σ : Equiv.Perm (Fin (p + q))) :
    formalDegree p q (lam ∘ σ) = formalDegree p q lam ∧ normalizedFormalDegree p q (lam ∘ σ) =
    normalizedFormalDegree p q lam := by
  have habs_sign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 :=
    (Int.units_eq_one_or (Equiv.Perm.sign σ)).elim (fun hs => by simp [hs]) (fun hs => by simp [hs])
  have hnorm : normalizedFormalDegree p q (lam ∘ σ) = normalizedFormalDegree p q lam := by
    rw [normalizedFormalDegree, normalizedFormalDegree, weylRootRatio_comp_perm, abs_mul, habs_sign,
      one_mul]
  exact ⟨by rw [formalDegree, formalDegree, hnorm], hnorm⟩
/-- Compact Weyl subgroup $W_K \subset S_{p + q}$ stabilizing $\{i : i < p\}$. -/
def compactWeylGroup (p q : ℕ) : Subgroup (Equiv.Perm (Fin (p + q))) where
  carrier := {σ | ∀ i : Fin (p + q), (σ i).1 < p ↔ i.1 < p}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ i => (hσ (τ i)).trans (hτ i)
  inv_mem' := fun {σ} hσ i => by
    have h : (σ (σ.symm i)).1 < p ↔ (σ.symm i).1 < p := hσ (σ.symm i)
    rw [σ.apply_symm_apply] at h
    exact h.symm
/-- Computable membership decidability for the compact Weyl subgroup $W_K$. -/
scoped instance instDecidableMemCompactWeyl (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Decidable (σ
    ∈ compactWeylGroup p q) := decidable_of_iff (∀ i : Fin (p + q), (σ i).1 < p ↔ i.1 < p) Iff.rfl
/-- Block-diagonal monoid homomorphism $S_p \times S_q \to^* W_K$. -/
def compactWeylHom (p q : ℕ) : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) →* compactWeylGroup p q where
  toFun τ := ⟨finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ.1 τ.2), by
    change ∀ i : Fin (p + q), _
    intro i
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
    · simp [Equiv.permCongr_apply, finSumFinEquiv_apply_left, a.2, (τ.1 a).2]
    · simp [Equiv.permCongr_apply, finSumFinEquiv_apply_right]⟩
  map_one' := Subtype.ext (Equiv.ext fun _ => by simp [Equiv.permCongr_apply])
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ => by simp [Equiv.permCongr_apply])
/-- Bijectivity of the block-diagonal monoid homomorphism $S_p \times S_q \to^* W_K$. -/
theorem bijective_compactWeylHom (p q : ℕ) : Function.Bijective (compactWeylHom p q) := by
  refine ⟨fun τ₁ τ₂ h => ?_, fun σ => ?_⟩
  · have h1 := Equiv.ext_iff.mp (Subtype.ext_iff.mp h)
    refine Prod.ext (Equiv.ext fun a => Fin.castAdd_injective p q ?_) (Equiv.ext fun b =>
      Fin.natAdd_injective q p ?_)
    · simpa [compactWeylHom, Equiv.permCongr_apply, finSumFinEquiv_apply_left] using h1 (Fin.castAdd
      q a)
    · simpa [compactWeylHom, Equiv.permCongr_apply, finSumFinEquiv_apply_right] using h1 (Fin.natAdd
      p b)
  · have hmem : ∀ i : Fin (p + q), (σ.1 i).1 < p ↔ i.1 < p := σ.2
    let fL : Fin p → Fin p := fun a => ⟨(σ.1 (Fin.castAdd q a)).1, (hmem (Fin.castAdd q a)).mpr a.2⟩
    have hfL : ∀ a, Fin.castAdd q (fL a) = σ.1 (Fin.castAdd q a) := fun _ => rfl
    let τL := Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr ⟨fun a₁ a₂ h
      => Fin.castAdd_injective p q (σ.1.injective (by rw [← hfL, ← hfL, h])), rfl⟩)
    have hge : ∀ b : Fin q, p ≤ (σ.1 (Fin.natAdd p b)).1 := fun b => Nat.le_of_not_lt fun hlt =>
      Nat.not_lt_of_ge (Nat.le_add_right p b.1) ((hmem (Fin.natAdd p b)).mp hlt)
    let fR : Fin q → Fin q := fun b => ⟨Classical.choose (Nat.exists_eq_add_of_le (hge b)), by
      have hd := Classical.choose_spec (Nat.exists_eq_add_of_le (hge b))
      have hlt := (σ.1 (Fin.natAdd p b)).2
      omega⟩
    have hfR : ∀ b, Fin.natAdd p (fR b) = σ.1 (Fin.natAdd p b) := fun b => Fin.ext
      (Classical.choose_spec (Nat.exists_eq_add_of_le (hge b))).symm
    let τR := Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr ⟨fun b₁ b₂ h
      => Fin.natAdd_injective q p (σ.1.injective (by rw [← hfR, ← hfR, h])), rfl⟩)
    refine ⟨(τL, τR), Subtype.ext (Equiv.ext fun i => ?_)⟩
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [compactWeylHom, Equiv.permCongr_apply, finSumFinEquiv_apply_left, τL] using hfL a
    · simpa [compactWeylHom, Equiv.permCongr_apply, finSumFinEquiv_apply_right, τR] using hfR b
/-- Group isomorphism $S_p \times S_q \simeq^* W_K$ onto the compact Weyl subgroup. -/
noncomputable def compactWeylMulEquiv (p q : ℕ) : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃*
    compactWeylGroup p q := MulEquiv.ofBijective (compactWeylHom p q) (bijective_compactWeylHom p q)
/-- Bijectivity of $S_p \times S_q \simeq^* W_K$ and exact cardinality $|W_K| = p! \, q!$. -/
theorem card_compactWeylGroup (p q : ℕ) : Function.Bijective (compactWeylMulEquiv p q) ∧
    Fintype.card (compactWeylGroup p q) = p.factorial * q.factorial := by
  refine ⟨(compactWeylMulEquiv p q).bijective, ?_⟩
  rw [← Fintype.card_congr (compactWeylMulEquiv p q).toEquiv, Fintype.card_prod, Fintype.card_perm,
    Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
/-- Predicate for $(p, q)$-shuffles $u \in S_{p + q}$: strictly order-preserving on both blocks. -/
def IsPQShuffle (p q : ℕ) (u : Equiv.Perm (Fin (p + q))) : Prop := (∀ i j : Fin (p + q), i < j → j.1
    < p → u i < u j) ∧ (∀ i j : Fin (p + q), i < j → p ≤ i.1 → u i < u j)
/-- Computable decidability for the $(p, q)$-shuffle predicate. -/
scoped instance instDecidableIsPQShuffle (p q : ℕ) (u : Equiv.Perm (Fin (p + q))) : Decidable
    (IsPQShuffle p q u) := by
  unfold IsPQShuffle
  exact inferInstance
/-- Complement cardinality $|S^c| = q$ for any $p$-element subset $S$. -/
theorem card_compl_of_card_eq {p q : ℕ} {S : Finset (Fin (p + q))} (hS : S.card = p) : (Sᶜ : Finset
    (Fin (p + q))).card = q := by
  have hcard := Finset.card_union_of_disjoint (disjoint_compl_right : Disjoint S Sᶜ)
  rw [Finset.union_compl, Finset.card_fin, hS] at hcard
  exact Nat.add_left_cancel hcard.symm
/-- Underlying map of the canonical $(p, q)$-shuffle associated to $S$. -/
def shuffleFun (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) (i : Fin (p + q)) : Fin (p +
    q) := match finSumFinEquiv.symm i with
  | Sum.inl a => (S.orderIsoOfFin hS a).1
  | Sum.inr b => ((Sᶜ : Finset (Fin (p + q))).orderIsoOfFin (card_compl_of_card_eq hS) b).1
/-- Bijectivity of the subset-to-shuffle map on $\mathrm{Fin}(p + q)$. -/
theorem bijective_shuffleFun (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Function.Bijective (shuffleFun p q S hS) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ heq => ?_, rfl⟩
  have hdisj : ∀ a b, (S.orderIsoOfFin hS a).1 ≠ ((Sᶜ : Finset (Fin (p + q))).orderIsoOfFin
    (card_compl_of_card_eq hS) b).1 := fun a b h => Finset.mem_compl.mp (((Sᶜ : Finset
    _).orderIsoOfFin (card_compl_of_card_eq hS) b).2) (h ▸ (S.orderIsoOfFin hS a).2)
  unfold shuffleFun at heq
  rcases h1 : finSumFinEquiv.symm i₁ with a₁ | b₁
  · rw [h1] at heq
    rcases h2 : finSumFinEquiv.symm i₂ with a₂ | b₂
    · rw [h2] at heq
      dsimp only at heq
      exact finSumFinEquiv.symm.injective (h1.trans (((S.orderIsoOfFin hS).injective (Subtype.ext
        heq)) ▸ h2.symm))
    · rw [h2] at heq
      dsimp only at heq
      exact False.elim (hdisj a₁ b₂ heq)
  · rw [h1] at heq
    rcases h2 : finSumFinEquiv.symm i₂ with a₂ | b₂
    · rw [h2] at heq
      dsimp only at heq
      exact False.elim (hdisj a₂ b₁ heq.symm)
    · rw [h2] at heq
      dsimp only at heq
      have hb : b₁ = b₂ := ((Sᶜ : Finset (Fin (p + q))).orderIsoOfFin (card_compl_of_card_eq
        hS)).injective (Subtype.ext heq)
      exact finSumFinEquiv.symm.injective (h1.trans (hb ▸ h2.symm))
/-- Canonical $(p, q)$-shuffle permutation associated to a $p$-element subset $S$. -/
noncomputable def shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    Equiv.Perm (Fin (p + q)) := Equiv.ofBijective (shuffleFun p q S hS) (bijective_shuffleFun p q S
    hS)
private theorem shuffleOfSubset_castAdd (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) (a :
    Fin p) : shuffleOfSubset p q S hS (Fin.castAdd q a) = (S.orderIsoOfFin hS a).1 := by
  simp only [shuffleOfSubset, Equiv.ofBijective_apply, shuffleFun,
    finSumFinEquiv_symm_apply_castAdd]
private theorem shuffleOfSubset_natAdd (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) (b :
    Fin q) : shuffleOfSubset p q S hS (Fin.natAdd p b) = ((Sᶜ : Finset (Fin (p + q))).orderIsoOfFin
    (card_compl_of_card_eq hS) b).1 := by
  simp only [shuffleOfSubset, Equiv.ofBijective_apply, shuffleFun, finSumFinEquiv_symm_apply_natAdd]
/-- Every $p$-element subset $S \subseteq \mathrm{Fin}(p + q)$ yields a valid $(p, q)$-shuffle. -/
theorem isPQShuffle_shuffleOfSubset (p q : ℕ) (S : Finset (Fin (p + q))) (hS : S.card = p) :
    IsPQShuffle p q (shuffleOfSubset p q S hS) := by
  refine ⟨fun i j hij hj => ?_, fun i j hij hi => ?_⟩
  · let a₁ : Fin p := ⟨i.1, lt_trans hij hj⟩
    let a₂ : Fin p := ⟨j.1, hj⟩
    change shuffleOfSubset p q S hS (Fin.castAdd q a₁) < shuffleOfSubset p q S hS (Fin.castAdd q a₂)
    rw [shuffleOfSubset_castAdd, shuffleOfSubset_castAdd]
    exact (S.orderIsoOfFin hS).strictMono (hij : a₁ < a₂)
  · rcases Nat.exists_eq_add_of_le hi with ⟨d₁, hd₁⟩
    rcases Nat.exists_eq_add_of_le (le_trans hi (le_of_lt hij)) with ⟨d₂, hd₂⟩
    let b₁ : Fin q := ⟨d₁, by omega⟩
    let b₂ : Fin q := ⟨d₂, by omega⟩
    have hb : b₁ < b₂ := by
      change d₁ < d₂
      have hlt : i.1 < j.1 := hij
      omega
    rw [show i = Fin.natAdd p b₁ from Fin.ext hd₁, show j = Fin.natAdd p b₂ from Fin.ext hd₂,
      shuffleOfSubset_natAdd, shuffleOfSubset_natAdd]
    exact ((Sᶜ : Finset (Fin (p + q))).orderIsoOfFin (card_compl_of_card_eq hS)).strictMono hb
private theorem orderIso_val_eq {m n : ℕ} (T : Finset (Fin n)) (hT : T.card = m) (g : Fin m → Fin n)
    (hg : StrictMono g) (hmem : ∀ x, g x ∈ T) (x : Fin m) : ((T.orderIsoOfFin hT x).1 : Fin n) = g x
    := by
  let e : Fin m ≃o T := ⟨Equiv.ofBijective (fun z : Fin m => (⟨g z, hmem z⟩ : T))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => hg.injective
      (Subtype.ext_iff.mp h), by rw [Fintype.card_fin, Fintype.card_coe, hT]⟩), hg.le_iff_le⟩
  exact congrArg (fun f : Fin m ≃o T => (f x).1) (Subsingleton.elim (T.orderIsoOfFin hT) e)
/-- Equivalence between $(p, q)$-shuffles in $S_{p + q}$ and $p$-element subsets. -/
noncomputable def pqShuffleEquivPowerset (p q : ℕ) : {u : Equiv.Perm (Fin (p + q)) // IsPQShuffle p
    q u} ≃ {S : Finset (Fin (p + q)) // S.card = p} where
  toFun u := ⟨(Finset.univ : Finset (Fin p)).image (fun a => u.1 (Fin.castAdd q a)), by
    rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.castAdd_injective p q (u.1.injective h)),
      Finset.card_fin]⟩
  invFun S := ⟨shuffleOfSubset p q S.1 S.2, isPQShuffle_shuffleOfSubset p q S.1 S.2⟩
  left_inv u := by
    ext i
    let S := (Finset.univ : Finset (Fin p)).image (fun a => u.1 (Fin.castAdd q a))
    have hS : S.card = p := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.castAdd_injective p q (u.1.injective
        h)), Finset.card_fin]
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
    · rw [finSumFinEquiv_apply_left]
      change (shuffleOfSubset p q S hS (Fin.castAdd q a)).1 = (u.1 (Fin.castAdd q a)).1
      rw [shuffleOfSubset_castAdd]
      exact congrArg Fin.val (orderIso_val_eq S hS (fun z => u.1 (Fin.castAdd q z))
        (fun z₁ z₂ hz => u.2.1 _ _ hz z₂.2) (fun z => Finset.mem_image.mpr ⟨z, by simp, rfl⟩) a)
    · rw [finSumFinEquiv_apply_right]
      have hmem : ∀ y : Fin q, u.1 (Fin.natAdd p y) ∈ (Sᶜ : Finset (Fin (p + q))) := fun y => by
        rw [Finset.mem_compl, Finset.mem_image]
        rintro ⟨x, _, hxy⟩
        have hlt : (Fin.castAdd q x).1 < p := x.2
        rw [u.1.injective hxy] at hlt
        exact Nat.not_lt_of_ge (Nat.le_add_right p y.1) hlt
      change (shuffleOfSubset p q S hS (Fin.natAdd p b)).1 = (u.1 (Fin.natAdd p b)).1
      rw [shuffleOfSubset_natAdd]
      exact congrArg Fin.val (orderIso_val_eq (Sᶜ : Finset _) (card_compl_of_card_eq hS) (fun y =>
        u.1 (Fin.natAdd p y)) (fun z₁ z₂ hz => u.2.2 _ _ (by simp [hz]) (Nat.le_add_right p z₁.1))
        hmem b)
  right_inv S := Subtype.ext (Finset.ext fun x => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, fun hx => ⟨(S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩, ?_⟩⟩
    · rintro ⟨a, rfl⟩
      rw [shuffleOfSubset_castAdd]
      exact ((S.1.orderIsoOfFin S.2) a).2
    · rw [shuffleOfSubset_castAdd, OrderIso.apply_symm_apply])
/-- Subset bijection and binomial cardinality of (p, q)-shuffles. -/
theorem card_pqShuffle (p q : ℕ) : Function.Bijective (pqShuffleEquivPowerset p q) ∧ Fintype.card {u
    : Equiv.Perm (Fin (p + q)) // IsPQShuffle p q u} = Nat.choose (p + q) p := by
  refine ⟨(pqShuffleEquivPowerset p q).bijective, ?_⟩
  rw [Fintype.card_congr (pqShuffleEquivPowerset p q)]
  have heq : Fintype.card {S : Finset (Fin (p + q)) // S.card = p} = (Finset.powersetCard p
    (Finset.univ : Finset (Fin (p + q)))).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun S => ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      S.2⟩⟩, fun S => ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [heq, Finset.card_powersetCard, Finset.card_fin]
/-- Equivalence between $(p, q)$-shuffles and $W_K$-dominant chambers in a regular $W_G$-orbit. -/
noncomputable def chamberOrbitEquivShuffle {K : Type*} [LinearOrder K] (p q : ℕ) {lam₀ : Fin (p + q)
    → K} (hanti : StrictAnti lam₀) : {u : Equiv.Perm (Fin (p + q)) // IsPQShuffle p q u} ≃ {lam :
    Fin (p + q) → K // (∃ u : Equiv.Perm (Fin (p + q)), lam = lam₀ ∘ u) ∧ IsCompactDominant p q lam}
    where
  toFun u := ⟨lam₀ ∘ u.1, ⟨⟨u.1, rfl⟩, fun α hα => by
    simp only [compactPosRoots, posRootPairs, Finset.mem_filter] at hα
    exact hα.2.elim (fun h => hanti (u.2.1 α.1 α.2 hα.1.2 h.2)) (fun h => hanti (u.2.2 α.1 α.2
      hα.1.2 h.1))⟩⟩
  invFun lam :=
    let w := @Classical.choose (Equiv.Perm (Fin (p + q))) (fun u => lam.1 = lam₀ ∘ u) lam.2.1
    ⟨w, by
      have hlam : lam.1 = lam₀ ∘ w := @Classical.choose_spec (Equiv.Perm (Fin (p + q))) (fun u =>
        lam.1 = lam₀ ∘ u) lam.2.1
      have hdom : IsCompactDominant p q (lam₀ ∘ w) := hlam ▸ lam.2.2
      refine ⟨fun i j hij hj => hanti.lt_iff_gt.mp (hdom (i, j) ?_), fun i j hij hi =>
        hanti.lt_iff_gt.mp (hdom (i, j) ?_)⟩
      · simp only [compactPosRoots, posRootPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
        exact ⟨hij, Or.inl ⟨lt_trans hij hj, hj⟩⟩
      · simp only [compactPosRoots, posRootPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, true_and]
        exact ⟨hij, Or.inr ⟨hi, le_trans hi (le_of_lt hij)⟩⟩⟩
  left_inv u := by
    ext i
    dsimp only
    have hspec := @Classical.choose_spec (Equiv.Perm (Fin (p + q))) (fun w => lam₀ ∘ u.1 = lam₀ ∘ w)
      ⟨u.1, rfl⟩
    exact congrArg Fin.val (hanti.injective (congrFun hspec i).symm)
  right_inv lam := Subtype.ext (funext fun i => (congrFun (@Classical.choose_spec (Equiv.Perm (Fin
    (p + q))) (fun u => lam.1 = lam₀ ∘ u) lam.2.1) i).symm)
/-- Bijectivity and compact dominance of the $(p, q)$-shuffle chamber parameterization. -/
theorem bijective_chamberOrbitEquivShuffle {K : Type*} [LinearOrder K] (p q : ℕ) {lam₀ : Fin (p + q)
    → K} (hanti : StrictAnti lam₀) (u : {u : Equiv.Perm (Fin (p + q)) // IsPQShuffle p q u}) :
    Function.Bijective (chamberOrbitEquivShuffle p q hanti) ∧
      IsCompactDominant p q (chamberOrbitEquivShuffle p q hanti u).1 :=
  ⟨(chamberOrbitEquivShuffle p q hanti).bijective, (chamberOrbitEquivShuffle p q hanti u).2.2⟩

/-! ### 4. Coherent Continuation Across Walls and Exhaustion of L^2_d(U(p, q)) (Thm. 9.3) -/
/-- Univariate wall-crossing formal-degree polynomial $P_{w, \lambda, \nu}(t) \in K[t]$. -/
noncomputable def formalDegreePoly {K : Type*} [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q)))
    (lam nu : Fin (p + q) → K) : Polynomial K := Polynomial.C ((Equiv.Perm.sign w : ℤ) : K) * ∏ α ∈
    posRootPairs p q, Polynomial.C (rootPair (standardRho K p q) α)⁻¹ * (Polynomial.C (rootPair lam
    α) + Polynomial.C (rootPair nu α) * Polynomial.X)
/-- Evaluating the wall-crossing polynomial at $t \in K$ recovers the signed Weyl root ratio. -/
theorem eval_formalDegreePoly {K : Type*} [Field K] (p q : ℕ) (w : Equiv.Perm (Fin (p + q))) (lam nu
    : Fin (p + q) → K) (t : K) : (formalDegreePoly p q w lam nu).eval t = ((Equiv.Perm.sign w : ℤ) :
    K) * weylRootRatio p q (fun k => lam k + t * nu k) := by
  rw [formalDegreePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, weylRootRatio]
  refine congrArg _ (Finset.prod_congr rfl fun α _ => ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    rootPair]
  ring
/-- Exact top degree of the wall-crossing formal-degree polynomial along regular shifts. -/
theorem degree_formalDegreePoly {K : Type*} [Field K] [CharZero K] (p q : ℕ) (w : Equiv.Perm (Fin (p
    + q))) (lam : Fin (p + q) → K) {nu : Fin (p + q) → K} (hnu : ∀ α ∈ posRootPairs p q, rootPair nu
    α ≠ 0) : (formalDegreePoly p q w lam nu).degree = ((posRootPairs p q).card : WithBot ℕ) := by
  have hw_ne : ((Equiv.Perm.sign w : ℤ) : K) ≠ 0 :=
    (Int.units_eq_one_or (Equiv.Perm.sign w)).elim (fun hs => by simp [hs]) (fun hs => by simp [hs])
  rw [formalDegreePoly, Polynomial.degree_mul, Polynomial.degree_C hw_ne, zero_add,
    Polynomial.degree_prod]
  have hdeg_each : ∀ α ∈ posRootPairs p q, (Polynomial.C (rootPair (standardRho K p q) α)⁻¹ *
    (Polynomial.C (rootPair lam α) + Polynomial.C (rootPair nu α) * Polynomial.X)).degree =
          (1 : WithBot ℕ) := fun α hα => by
    have hinv_ne : (rootPair (standardRho K p q) α)⁻¹ ≠ 0 := inv_ne_zero
      (rootPair_standardRho_ne_zero K p q hα)
    have hlt : (Polynomial.C (rootPair lam α)).degree < (Polynomial.C (rootPair nu α) *
      Polynomial.X).degree := by
      rw [Polynomial.degree_C_mul_X (hnu α hα)]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one : (0 :
        WithBot ℕ) < (1 : ℕ))
    rw [Polynomial.degree_mul, Polynomial.degree_C hinv_ne, zero_add,
      Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.degree_C_mul_X (hnu α hα)]
  rw [Finset.sum_congr rfl hdeg_each, Finset.sum_const, nsmul_eq_mul, mul_one]
/-- Root reflection $s_{i, j}(\lambda) = \lambda \circ (i\ j)$ swapping coordinates $i$ and $j$. -/
def reflectRoot {R : Type*} {n : ℕ} (i j : Fin n) (lam : Fin n → R) : Fin n → R := lam ∘ Equiv.swap
    i j
/-- Root reflection is an involution. -/
@[scoped simp] theorem reflectRoot_involutive {R : Type*} {n : ℕ} (i j : Fin n) (lam : Fin n → R) :
    reflectRoot i j (reflectRoot i j lam) = lam := funext fun _ => by simp [reflectRoot]
/-- Weyl alternating exponential numerator on the compact Cartan torus. -/
noncomputable def coherentCharNumerator (p q : ℕ) (lam : Fin (p + q) → ℝ) (θ : Fin (p + q) → ℝ) : ℂ
    := ∑ w : Equiv.Perm (Fin (p + q)), (Equiv.Perm.sign w : ℤ) * Complex.exp (Complex.I * ((∑ k :
    Fin (p + q), lam (w k) * θ k : ℝ) : ℂ))
/-- Elliptic Weyl denominator $\Delta_T(\theta)$ on the compact Cartan torus $T \subset U(p, q)$. -/
noncomputable def ellipticWeylDenom (p q : ℕ) (θ : Fin (p + q) → ℝ) : ℂ := coherentCharNumerator p q
    (standardRho ℝ p q) θ
/-- Swapping distinct compact Cartan torus angles negates the elliptic Weyl denominator. -/
theorem ellipticWeylDenom_reflectRoot (p q : ℕ) {i j : Fin (p + q)} (hij : i ≠ j) (θ : Fin (p + q) →
    ℝ) : ellipticWeylDenom p q (reflectRoot i j θ) = -ellipticWeylDenom p q θ := by
  rw [ellipticWeylDenom, ellipticWeylDenom, coherentCharNumerator, coherentCharNumerator, ←
    Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun w _ => w * Equiv.swap i j) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _
    heq => mul_right_cancel heq)
    (fun w _ => ⟨w * Equiv.swap i j, Finset.mem_univ _, Equiv.ext fun k => by simp⟩) fun w _ => ?_
  have hsign : Equiv.Perm.sign (w * Equiv.swap i j) = -Equiv.Perm.sign w := by
    rw [map_mul, Equiv.Perm.sign_swap hij, mul_neg_one]
  have hsum : (∑ k : Fin (p + q), standardRho ℝ p q (w k) * reflectRoot i j θ k) = ∑ k : Fin (p +
    q), standardRho ℝ p q ((w * Equiv.swap i j) k) * θ k :=
    Fintype.sum_equiv (Equiv.swap i j) _ _ fun k => by simp [reflectRoot, Equiv.Perm.mul_apply]
  rw [hsum, hsign]
  simp
/-- Harish-Chandra-Schmid coherent virtual character $\Theta_C(\lambda)(\theta)$ on $T$. -/
noncomputable def coherentVirtualChar (p q : ℕ) (wC : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) →
    ℝ) (θ : Fin (p + q) → ℝ) : ℂ := (-1 : ℂ) ^ (p * q) * (Equiv.Perm.sign wC : ℤ) *
    coherentCharNumerator p q lam θ / ellipticWeylDenom p q θ
/-- Additive lattice shift coherence of virtual characters across integral weights. -/
theorem coherentVirtualChar_shift_add (p q : ℕ) (wC : Equiv.Perm (Fin (p + q))) (lam : Fin (p + q) →
    ℝ) (μ ν : Fin (p + q) → ℤ) (θ : Fin (p + q) → ℝ) : coherentVirtualChar p q wC (fun k => (lam k +
    (μ k : ℝ)) + (ν k : ℝ)) θ = coherentVirtualChar p q wC (fun k => lam k + ((μ k + ν k : ℤ) : ℝ))
    θ := by
  refine congrFun (congrArg (coherentVirtualChar p q wC) (funext fun _ => ?_)) θ
  push_cast
  ring
/-- Weyl reflection antisymmetry of the numerator, virtual character, and Weyl ratio. -/
theorem coherentVirtualChar_reflectRoot (p q : ℕ) (wC : Equiv.Perm (Fin (p + q))) {i j : Fin (p +
    q)} (hij : i ≠ j) (lam : Fin (p + q) → ℝ) (θ : Fin (p + q) → ℝ) : coherentCharNumerator p q
    (reflectRoot i j lam) θ = -coherentCharNumerator p q lam θ ∧ coherentVirtualChar p q wC
    (reflectRoot i j lam) θ = -coherentVirtualChar p q wC lam θ ∧ weylRootRatio p q (reflectRoot i j
    lam) = -weylRootRatio p q lam := by
  have hnum : coherentCharNumerator p q (reflectRoot i j lam) θ = -coherentCharNumerator p q lam θ
    := by
    rw [coherentCharNumerator, coherentCharNumerator, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun w _ => Equiv.swap i j * w) (fun _ _ => Finset.mem_univ _) (fun _ _ _
      _ heq => mul_left_cancel heq)
      (fun w _ => ⟨Equiv.swap i j * w, Finset.mem_univ _, Equiv.ext fun k => by simp⟩) fun w _ => ?_
    have hsign : Equiv.Perm.sign (Equiv.swap i j * w) = -Equiv.Perm.sign w := by
      rw [map_mul, Equiv.Perm.sign_swap hij, neg_one_mul]
    simp [reflectRoot, Function.comp_apply, Equiv.Perm.mul_apply, hsign]
  have hweyl : weylRootRatio p q (reflectRoot i j lam) = -weylRootRatio p q lam := by
    rw [reflectRoot, weylRootRatio_comp_perm, Equiv.Perm.sign_swap hij]
    simp
  refine ⟨hnum, ?_, hweyl⟩
  rw [coherentVirtualChar, coherentVirtualChar, hnum]
  ring
/-- Exact vanishing of $\Theta_C(\lambda)$ and $d(\pi_\lambda)$ on singular walls. -/
theorem coherentVirtualChar_eq_zero_of_wall (p q : ℕ) (wC : Equiv.Perm (Fin (p + q))) {i j : Fin (p
    + q)} (hij : i ≠ j) {lam : Fin (p + q) → ℝ} (hwall : rootPair lam (i, j) = 0) (θ : Fin (p + q) →
    ℝ) : coherentVirtualChar p q wC lam θ = 0 ∧ formalDegree p q lam = 0 := by
  have hlam_eq : lam i = lam j := sub_eq_zero.mp hwall
  have hrefl : reflectRoot i j lam = lam := funext fun k => by
    simp only [reflectRoot, Function.comp_apply]
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_left, hlam_eq]
    · by_cases hkj : k = j
      · rw [hkj, Equiv.swap_apply_right, hlam_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hanti := (coherentVirtualChar_reflectRoot p q wC hij lam θ).2
  rw [hrefl] at hanti
  have h2 : (2 : ℂ) * coherentVirtualChar p q wC lam θ = 0 := by linear_combination hanti.1
  have hratio0 : weylRootRatio p q lam = 0 := by linarith [hanti.2]
  exact ⟨(mul_eq_zero.mp h2).resolve_left two_ne_zero,
    by rw [formalDegree, normalizedFormalDegree, hratio0, abs_zero, mul_zero]⟩
/-- Harish-Chandra parameter $\lambda(\mu) = \mu + \rho$ for an integral shift $\mu$. -/
noncomputable def hcParam (K : Type*) [Field K] (p q : ℕ) (μ : Fin (p + q) → ℤ) (k : Fin (p + q)) :
    K := (μ k : K) + standardRho K p q k
/-- Affine Weyl dot action $(\sigma \bullet \mu)_k = \mu_{\sigma(k)} + k - \sigma(k)$. -/
def dotAction (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) (μ : Fin (p + q) → ℤ) (k : Fin (p + q)) : ℤ
    := μ (σ k) + (k.1 : ℤ) - ((σ k).1 : ℤ)
/-- Identity law for the integral dot action. -/
@[scoped simp] theorem dotAction_one (p q : ℕ) (μ : Fin (p + q) → ℤ) : dotAction p q 1 μ = μ :=
  funext fun _ => by simp [dotAction]
/-- Contravariant composition law for the integral affine Weyl dot action. -/
theorem dotAction_mul (p q : ℕ) (σ τ : Equiv.Perm (Fin (p + q))) (μ : Fin (p + q) → ℤ) : dotAction p
    q τ (dotAction p q σ μ) = dotAction p q (σ * τ) μ := by
  ext k
  simp only [dotAction, Equiv.Perm.mul_apply]
  ring
/-- Exact equivariance $\lambda(\sigma \bullet \mu) = \lambda(\mu) \circ \sigma$ in char zero. -/
theorem hcParam_dotAction (K : Type*) [Field K] [CharZero K] (p q : ℕ) (σ : Equiv.Perm (Fin (p +
    q))) (μ : Fin (p + q) → ℤ) : hcParam K p q (dotAction p q σ μ) = hcParam K p q μ ∘ σ := by
  ext k
  simp only [hcParam, dotAction, standardRho, twoRhoInt, Function.comp_apply]
  push_cast
  ring
/-- Canonical geometric Dirac-spinor discrete-series shifts: regular and strictly $W_K$-dominant. -/
def IsDiscreteSeriesShift (p q : ℕ) (μ : Fin (p + q) → ℤ) : Prop := Function.Injective (hcParam ℝ p
    q μ) ∧ IsCompactDominant p q (hcParam ℝ p q μ)
/-- Zero shift $\mu = 0$ ($\lambda = \rho$) is always a valid discrete-series parameter. -/
theorem isDiscreteSeriesShift_zero (p q : ℕ) : IsDiscreteSeriesShift p q 0 := by
  have h0 : hcParam ℝ p q 0 = standardRho ℝ p q := funext fun _ => by simp [hcParam]
  rw [IsDiscreteSeriesShift, h0]
  exact ⟨(injective_iff_rootPair_ne_zero p q _).mpr fun _ hα => rootPair_standardRho_ne_zero ℝ p q
    hα, fun α hα => sub_pos.mp (rootPair_standardRho_pos p q (Finset.mem_of_mem_filter α hα))⟩
/-- Canonical nonemptiness instance for geometric discrete-series shift parameters of $U(p, q)$. -/
noncomputable scoped instance instNonemptyDiscreteSeriesShift (p q : ℕ) : Nonempty {μ : Fin (p + q)
    → ℤ // IsDiscreteSeriesShift p q μ} := ⟨⟨0, isDiscreteSeriesShift_zero p q⟩⟩
/-- Canonical compact Weyl sorting element on both compact blocks. -/
noncomputable def compactSortElem (p q : ℕ) (μ : Fin (p + q) → ℤ) : compactWeylGroup p q :=
    compactWeylMulEquiv p q (Tuple.sortDesc (fun a : Fin p => hcParam ℝ p q μ (Fin.castAdd q a)),
    Tuple.sortDesc (fun b : Fin q => hcParam ℝ p q μ (Fin.natAdd p b)))
/-- Acting by the canonical compact sorting element carries any regular shift into its chamber. -/
theorem isDiscreteSeriesShift_compactSort (p q : ℕ) {μ : Fin (p + q) → ℤ} (hreg : Function.Injective
    (hcParam ℝ p q μ)) : IsDiscreteSeriesShift p q (dotAction p q (compactSortElem p q μ).1 μ) := by
  let σ := compactSortElem p q μ
  rw [IsDiscreteSeriesShift, hcParam_dotAction]
  refine ⟨hreg.comp σ.1.injective, fun α hα => ?_⟩
  simp only [compactPosRoots, posRootPairs, Finset.mem_filter] at hα
  rcases hα.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · let a₁ : Fin p := ⟨α.1.1, h1⟩
    let a₂ : Fin p := ⟨α.2.1, h2⟩
    let fL : Fin p → ℝ := fun a => hcParam ℝ p q μ (Fin.castAdd q a)
    have hanti : StrictAnti (fL ∘ Tuple.sortDesc fL) := (Tuple.antitone_sortDesc
      fL).strictAnti_of_injective ((hreg.comp (Fin.castAdd_injective p q)).comp (Tuple.sortDesc
      fL).injective)
    rw [show α.1 = Fin.castAdd q a₁ from rfl, show α.2 = Fin.castAdd q a₂ from rfl]
    simpa [σ, compactSortElem, compactWeylMulEquiv, compactWeylHom, Equiv.permCongr_apply,
      finSumFinEquiv_apply_left, fL] using hanti (hα.1.2 : a₁ < a₂)
  · rcases Nat.exists_eq_add_of_le h1 with ⟨d₁, hd₁⟩
    rcases Nat.exists_eq_add_of_le h2 with ⟨d₂, hd₂⟩
    let b₁ : Fin q := ⟨d₁, by omega⟩
    let b₂ : Fin q := ⟨d₂, by omega⟩
    have hb : b₁ < b₂ := by
      change d₁ < d₂
      have hlt_val : α.1.1 < α.2.1 := hα.1.2
      omega
    let fR : Fin q → ℝ := fun b => hcParam ℝ p q μ (Fin.natAdd p b)
    have hanti : StrictAnti (fR ∘ Tuple.sortDesc fR) := (Tuple.antitone_sortDesc
      fR).strictAnti_of_injective ((hreg.comp (Fin.natAdd_injective q p)).comp (Tuple.sortDesc
      fR).injective)
    rw [show α.1 = Fin.natAdd p b₁ from Fin.ext hd₁, show α.2 = Fin.natAdd p b₂ from Fin.ext hd₂]
    simpa [σ, compactSortElem, compactWeylMulEquiv, compactWeylHom, Equiv.permCongr_apply,
      finSumFinEquiv_apply_right, fR] using hanti hb
private theorem perm_eq_one {n : ℕ} {f g : Fin n → ℝ} {η : Equiv.Perm (Fin n)} (hinj :
    Function.Injective f) (hf : Antitone f) (hg : Antitone g) (hcomp : f ∘ η = g) : η = 1 := by
  have hm1 : Monotone ((OrderDual.toDual ∘ f) ∘ η) := fun x₁ x₂ hle => by
    have hc2 : f (η x₂) = g x₂ := congrFun hcomp x₂
    have hc1 : f (η x₁) = g x₁ := congrFun hcomp x₁
    change f (η x₂) ≤ f (η x₁)
    rw [hc2, hc1]
    exact hg hle
  have hm2 : Monotone ((OrderDual.toDual ∘ f) ∘ (1 : Equiv.Perm (Fin n))) := fun _ _ h => hf h
  have hunique := Tuple.unique_monotone hm1 hm2
  exact Equiv.ext fun a => hinj (OrderDual.toDual.injective (congrFun hunique a))
private theorem antitone_left {p q : ℕ} {lam : Fin (p + q) → ℝ} (hdom : IsCompactDominant p q lam) :
    Antitone (fun a : Fin p => lam (Fin.castAdd q a)) := by
  intro a₁ a₂ hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · refine le_of_lt (hdom (Fin.castAdd q a₁, Fin.castAdd q a₂) ?_)
    simp only [compactPosRoots, posRootPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Fin.val_castAdd]
    exact ⟨hlt, Or.inl ⟨a₁.2, a₂.2⟩⟩
  · exact le_rfl
private theorem antitone_right {p q : ℕ} {lam : Fin (p + q) → ℝ} (hdom : IsCompactDominant p q lam)
    : Antitone (fun b : Fin q => lam (Fin.natAdd p b)) := by
  intro b₁ b₂ hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · refine le_of_lt (hdom (Fin.natAdd p b₁, Fin.natAdd p b₂) ?_)
    simp only [compactPosRoots, posRootPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and, Fin.natAdd_lt_natAdd_iff, Fin.val_natAdd]
    exact ⟨hlt, Or.inr ⟨Nat.le_add_right p b₁.1, Nat.le_add_right p b₂.1⟩⟩
  · exact le_rfl
/-- Free and transitive $W_K$-orbit decomposition of regular Harish-Chandra lattice parameters. -/
noncomputable def regularLatticeEquiv (p q : ℕ) : {μ : Fin (p + q) → ℤ // Function.Injective
    (hcParam ℝ p q μ)} ≃ compactWeylGroup p q × {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ}
    where
  toFun μ := ((compactSortElem p q μ.1)⁻¹, ⟨dotAction p q (compactSortElem p q μ.1).1 μ.1,
    isDiscreteSeriesShift_compactSort p q μ.2⟩)
  invFun x := ⟨dotAction p q x.1.1 x.2.1, by
    rw [hcParam_dotAction]
    exact x.2.2.1.comp x.1.1.injective⟩
  left_inv μ := Subtype.ext (by
    dsimp only
    rw [dotAction_mul, show (compactSortElem p q μ.1).1 * ((compactSortElem p q μ.1)⁻¹).1 = 1 from
      congrArg Subtype.val (mul_inv_cancel (compactSortElem p q μ.1)), dotAction_one])
  right_inv x := by
    rcases x with ⟨σ, π⟩
    let μ := dotAction p q σ.1 π.1
    have hreg : Function.Injective (hcParam ℝ p q μ) := by
      rw [hcParam_dotAction]
      exact π.2.1.comp σ.1.injective
    let σ₀ := compactSortElem p q μ
    let π₀ : {ν : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q ν} := ⟨dotAction p q σ₀.1 μ,
      isDiscreteSeriesShift_compactSort p q hreg⟩
    have heq_dot : dotAction p q (σ₀⁻¹).1 π₀.1 = dotAction p q σ.1 π.1 := by
      change dotAction p q (σ₀⁻¹).1 (dotAction p q σ₀.1 μ) = μ
      rw [dotAction_mul, show σ₀.1 * (σ₀⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel σ₀),
        dotAction_one]
    let τ : compactWeylGroup p q := σ₀⁻¹ * σ⁻¹
    have hhc : hcParam ℝ p q π₀.1 ∘ τ.1 = hcParam ℝ p q π.1 := by
      have h1 := congrArg (hcParam ℝ p q) heq_dot
      rw [hcParam_dotAction ℝ p q (σ₀⁻¹).1 π₀.1, hcParam_dotAction ℝ p q σ.1 π.1] at h1
      ext k
      have hval := congrFun h1 (σ.1.symm k)
      dsimp only [Function.comp_apply] at hval ⊢
      rwa [σ.1.apply_symm_apply] at hval
    let η := (compactWeylMulEquiv p q).symm τ
    have hτ : compactWeylMulEquiv p q η = τ := (compactWeylMulEquiv p q).apply_symm_apply τ
    have hη1 : η.1 = 1 := perm_eq_one (π₀.2.1.comp (Fin.castAdd_injective p q))
      (antitone_left π₀.2.2) (antitone_left π.2.2) (funext fun a => by
        have hk := congrFun hhc (Fin.castAdd q a)
        rw [← hτ] at hk
        simpa [compactWeylMulEquiv, compactWeylHom, Equiv.permCongr_apply,
          finSumFinEquiv_apply_left] using hk)
    have hη2 : η.2 = 1 := perm_eq_one (π₀.2.1.comp (Fin.natAdd_injective q p))
      (antitone_right π₀.2.2) (antitone_right π.2.2) (funext fun b => by
        have hk := congrFun hhc (Fin.natAdd p b)
        rw [← hτ] at hk
        simpa [compactWeylMulEquiv, compactWeylHom, Equiv.permCongr_apply,
          finSumFinEquiv_apply_right] using hk)
    have hτ1 : τ = 1 := by rw [← hτ, show η = 1 from Prod.ext hη1 hη2, map_one]
    refine Prod.ext (eq_of_mul_inv_eq_one hτ1) (Subtype.ext (funext fun k => ?_))
    have heq_hc : hcParam ℝ p q π₀.1 = hcParam ℝ p q π.1 := by
      simpa [show τ.1 = 1 from congrArg Subtype.val hτ1] using hhc
    have hvk := congrFun heq_hc k
    simp only [hcParam] at hvk
    exact Int.cast_injective (add_right_cancel hvk)
/-- Bijectivity and inverse dot-action formula for the regular lattice decomposition. -/
theorem regularLatticeEquiv_bijective_and_symm (p q : ℕ) (σ : compactWeylGroup p q) (π : {μ : Fin (p
    + q) → ℤ // IsDiscreteSeriesShift p q μ}) : Function.Bijective (regularLatticeEquiv p q) ∧
    ((regularLatticeEquiv p q).symm (σ, π)).1 = dotAction p q σ.1 π.1 := ⟨(regularLatticeEquiv p
    q).bijective, rfl⟩
/-- Weighted Plancherel point-mass summand $d(\pi_{\lambda(\mu)}) \|a(\mu)\|^2 \ge 0$. -/
noncomputable def plancherelTerm (p q : ℕ) (a : (Fin (p + q) → ℤ) → ℂ) (μ : Fin (p + q) → ℤ) : ℝ :=
    formalDegree p q (hcParam ℝ p q μ) * ‖a μ‖ ^ 2
private theorem plancherel_singular_zero (p q : ℕ) (a : (Fin (p + q) → ℤ) → ℂ) {μ : Fin (p + q) → ℤ}
    (hμ : ¬Function.Injective (hcParam ℝ p q μ)) : plancherelTerm p q a μ = 0 := by
  rw [injective_iff_rootPair_ne_zero] at hμ
  push Not at hμ
  rcases hμ with ⟨α, hα, hwall⟩
  rw [plancherelTerm, (coherentVirtualChar_eq_zero_of_wall p q 1 (ne_of_lt (Finset.mem_filter.mp
    hα).2) hwall (fun _ => 0)).2, zero_mul]
/-- $W_K$-invariant indicator amplitude of a geometric Dirac-spinor discrete-series packet. -/
def diracSpinorPacket (p q : ℕ) (π : {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ}) (μ : Fin
    (p + q) → ℤ) : ℂ := if ∃ σ : compactWeylGroup p q, dotAction p q σ.1 π.1 = μ then 1 else 0
/-- Atiyah-Schmid Plancherel decomposition (Invent. Math. 42, Theorem 9.3). -/
theorem hasSum_plancherel_discreteSeries (p q : ℕ) {a : (Fin (p + q) → ℤ) → ℂ} (hinv : ∀ σ :
    compactWeylGroup p q, ∀ μ, a (dotAction p q σ.1 μ) = a μ) (hsum : Summable (plancherelTerm p q
    a)) : Summable (fun π : {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ} => plancherelTerm p
    q a π.1) ∧ HasSum (fun π : {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ} =>
    plancherelTerm p q a π.1) (((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ * ∑' μ : Fin (p + q) → ℤ,
    plancherelTerm p q a μ) := by
  let RegSet : Set (Fin (p + q) → ℤ) := {μ | Function.Injective (hcParam ℝ p q μ)}
  have htsum_split : (∑' μ : Fin (p + q) → ℤ, plancherelTerm p q a μ) = ∑' μ : RegSet,
    plancherelTerm p q a μ.1 := by
    rw [← hsum.tsum_subtype_add_tsum_subtype_compl RegSet]
    have hc0 : (∑' μ : ↑RegSetᶜ, plancherelTerm p q a μ.1) = 0 := by
      simp [fun μ : ↑RegSetᶜ => plancherel_singular_zero p q a μ.2]
    rw [hc0, add_zero]
  let fProd : compactWeylGroup p q × {μ // IsDiscreteSeriesShift p q μ} → ℝ := fun x =>
    plancherelTerm p q a ((regularLatticeEquiv p q).symm x).1
  have hfProd_eq : ∀ x, fProd x = plancherelTerm p q a x.2.1 := fun ⟨σ, π⟩ => by
    dsimp only [fProd]
    rw [(regularLatticeEquiv_bijective_and_symm p q σ π).2, plancherelTerm, plancherelTerm,
      hcParam_dotAction, (formalDegree_comp_perm p q _ σ.1).1, hinv σ π.1]
  have hsum_prod : Summable fProd := (hsum.subtype (· ∈ RegSet)).comp_injective (regularLatticeEquiv
    p q).symm.injective
  have hsum_ds : Summable (fun π : {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ} =>
    plancherelTerm p q a π.1) := (hsum_prod.comp_injective (fun _ _ h => (Prod.mk.inj h).2)).congr
    fun π => hfProd_eq (1, π)
  refine ⟨hsum_ds, ?_⟩
  have htsum_prod : (∑' μ : RegSet, plancherelTerm p q a μ.1) = ∑' x, fProd x :=
    ((regularLatticeEquiv p q).symm.tsum_eq (fun μ : RegSet => plancherelTerm p q a μ.1)).symm
  let slice : compactWeylGroup p q → Set (compactWeylGroup p q × {μ // IsDiscreteSeriesShift p q μ})
    := fun σ => {x | x.1 = σ}
  have huniv : (⋃ σ ∈ (Finset.univ : Finset (compactWeylGroup p q)), slice σ) = Set.univ :=
    Set.ext fun _ => by simp [slice]
  have hdisj : ((Finset.univ : Finset (compactWeylGroup p q)) : Set (compactWeylGroup p q)).Pairwise
    (Function.onFun Disjoint slice) := fun _ _ _ _ hne => Set.disjoint_left.mpr fun _ hx1 hx2 => hne
    (hx1.symm.trans hx2)
  have hbunion := Summable.tsum_finset_bUnion_disjoint hdisj fun σ _ => hsum_prod.subtype (· ∈ slice
    σ)
  rw [tsum_congr_set_coe fProd huniv, tsum_univ] at hbunion
  have hslice_eq : ∀ σ : compactWeylGroup p q, (∑' x : slice σ, fProd x.1) =
      ∑' π : {μ // IsDiscreteSeriesShift p q μ}, plancherelTerm p q a π.1 := fun σ => by
    let eσ : {μ // IsDiscreteSeriesShift p q μ} ≃ slice σ := ⟨fun π => ⟨(σ, π), rfl⟩,
      fun x => x.1.2, fun _ => rfl, fun ⟨⟨_, _⟩, hσ'⟩ => Subtype.ext (Prod.ext hσ'.symm rfl)⟩
    rw [← eσ.tsum_eq]
    exact tsum_congr fun π => hfProd_eq (σ, π)
  have hcard_ne : ((p.factorial * q.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have htotal : (∑' μ : Fin (p + q) → ℤ, plancherelTerm p q a μ) = ((p.factorial * q.factorial : ℕ)
    : ℝ) * ∑' π : {μ // IsDiscreteSeriesShift p q μ}, plancherelTerm p q a π.1 := by
    rw [htsum_split, htsum_prod, hbunion, Finset.sum_congr rfl fun σ _ => hslice_eq σ,
      Finset.sum_const, Finset.card_univ, (card_compactWeylGroup p q).2, nsmul_eq_mul]
  rw [htotal, inv_mul_cancel_left₀ hcard_ne]
  exact hsum_ds.hasSum
/-- Plancherel norm of a single Dirac-spinor packet equals $|W_K| \cdot d(\pi_\lambda) > 0$. -/
theorem plancherel_diracSpinorPacket_pos (p q : ℕ) (π : {μ // IsDiscreteSeriesShift p q μ}) :
    Summable (plancherelTerm p q (diracSpinorPacket p q π)) ∧ (∑' μ : Fin (p + q) → ℤ,
      plancherelTerm p q (diracSpinorPacket p q π) μ) = ((p.factorial * q.factorial : ℕ) : ℝ) *
      formalDegree p q (hcParam ℝ p q π.1) ∧ 0 < formalDegree p q (hcParam ℝ p q π.1) := by
  let orbFinset : Finset (Fin (p + q) → ℤ) := (Finset.univ : Finset (compactWeylGroup p q)).image
    (fun σ => dotAction p q σ.1 π.1)
  have hsupp : ∀ μ ∉ orbFinset, plancherelTerm p q (diracSpinorPacket p q π) μ = 0 :=
      fun μ hnot => by
    have hne : ¬∃ σ : compactWeylGroup p q, dotAction p q σ.1 π.1 = μ := fun ⟨σ, h⟩ =>
      hnot (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, h⟩)
    simp [plancherelTerm, diracSpinorPacket, hne]
  have hcard_orb : orbFinset.card = p.factorial * q.factorial := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, (card_compactWeylGroup p q).2]
    · intro σ₁ σ₂ heq
      have hval : ((regularLatticeEquiv p q).symm (σ₁, π)).1 = ((regularLatticeEquiv p q).symm (σ₂,
        π)).1 := by
        rw [(regularLatticeEquiv_bijective_and_symm p q σ₁ π).2,
          (regularLatticeEquiv_bijective_and_symm p q σ₂ π).2]
        exact heq
      exact (Prod.mk.inj ((regularLatticeEquiv p q).symm.injective (Subtype.ext hval))).1
  have hval_on : ∀ μ ∈ orbFinset, plancherelTerm p q (diracSpinorPacket p q π) μ = formalDegree p q
      (hcParam ℝ p q π.1) := by
    intro μ hμ
    rcases Finset.mem_image.mp hμ with ⟨σ, _, rfl⟩
    have hex : ∃ τ : compactWeylGroup p q, dotAction p q τ.1 π.1 = dotAction p q σ.1 π.1 := ⟨σ, rfl⟩
    simp only [plancherelTerm, diracSpinorPacket, hex, ↓reduceIte, norm_one, one_pow, mul_one,
      hcParam_dotAction, (formalDegree_comp_perm p q _ σ.1).1]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_, (formalDegree_eq_chamber_and_pos p q π.2.1).2⟩
  rw [tsum_eq_sum hsupp, Finset.sum_congr rfl hval_on, Finset.sum_const, hcard_orb, nsmul_eq_mul]
/-- Exhaustion and completeness of the geometric Dirac-spinor discrete series in $L^2_d$. -/
theorem exhaustion_discreteSpectrum (p q : ℕ) {a : (Fin (p + q) → ℤ) → ℂ}
    (hinv : ∀ σ : compactWeylGroup p q, ∀ μ, a (dotAction p q σ.1 μ) = a μ)
    (hsum : Summable (plancherelTerm p q a)) :
    ((∀ π : {μ // IsDiscreteSeriesShift p q μ}, (formalDegree p q (hcParam ℝ p q π.1) : ℂ) * a π.1 =
      0) → (∑' μ : Fin (p + q) → ℤ, plancherelTerm p q a μ) = 0) ∧
    (∀ μ : Fin (p + q) → ℤ, 0 < plancherelTerm p q a μ → 0 < formalDegree p q (hcParam ℝ p q μ) ∧
      ∃! π : {μ // IsDiscreteSeriesShift p q μ}, ∃ σ : compactWeylGroup p q,
        dotAction p q σ.1 π.1 = μ) := by
  refine ⟨fun horth => ?_, fun μ hpos => ?_⟩
  · have hparseval := (hasSum_plancherel_discreteSeries p q hinv hsum).2
    have hzero_term : (fun π : {μ : Fin (p + q) → ℤ // IsDiscreteSeriesShift p q μ} =>
        plancherelTerm p q a π.1) = fun _ => 0 := funext fun π => by
      have hd_ne : (formalDegree p q (hcParam ℝ p q π.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (ne_of_gt (formalDegree_eq_chamber_and_pos p q π.2.1).2)
      rw [plancherelTerm, (mul_eq_zero.mp (horth π)).resolve_left hd_ne, norm_zero]
      ring
    rw [hzero_term] at hparseval
    have hinv_ne : ((p.factorial * q.factorial : ℕ) : ℝ)⁻¹ ≠ 0 := by positivity
    exact (mul_eq_zero.mp (hasSum_zero.unique hparseval).symm).resolve_left hinv_ne
  · have hreg : Function.Injective (hcParam ℝ p q μ) := by
      by_contra hnot
      rw [plancherel_singular_zero p q a hnot] at hpos
      exact lt_irrefl 0 hpos
    let pair := regularLatticeEquiv p q ⟨μ, hreg⟩
    refine ⟨(formalDegree_eq_chamber_and_pos p q hreg).2, pair.2, ⟨pair.1, ?_⟩, ?_⟩
    · have hleft := congrArg Subtype.val ((regularLatticeEquiv p q).symm_apply_apply ⟨μ, hreg⟩)
      rwa [(regularLatticeEquiv_bijective_and_symm p q pair.1 pair.2).2] at hleft
    · rintro π' ⟨σ', hσ'⟩
      have hsub : (regularLatticeEquiv p q).symm (σ', π') = ⟨μ, hreg⟩ := Subtype.ext (by rwa
        [(regularLatticeEquiv_bijective_and_symm p q σ' π').2])
      have happ := congrArg (regularLatticeEquiv p q) hsub
      rw [(regularLatticeEquiv p q).apply_symm_apply] at happ
      exact (Prod.mk.inj happ).2

/-! ### 5. Concrete Multi-Rank Ground Evaluations on U(1, 1), U(2, 1), and U(2, 2) -/
private theorem posRoots_one_one : posRootPairs 1 1 = {(0, 1)} := by decide
private theorem posRoots_two_one : posRootPairs 2 1 = {(0, 1), (0, 2), (1, 2)} := by decide
private theorem noncompactRoots_two_one : noncompactPosRoots 2 1 = {(0, 2), (1, 2)} := by decide
private theorem posRoots_two_two :
    posRootPairs 2 2 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
private theorem weylRatio_u21 {K : Type*} [Field K] [CharZero K] (μ : Fin 3 → ℤ) : weylRootRatio 2 1
    (hcParam K 2 1 μ) = ((μ 0 : K) - μ 1 + 1) * ((μ 0 : K) - μ 2 + 2) * ((μ 1 : K) - μ 2 + 1) / 2 :=
    by
  rw [weylRootRatio, posRoots_two_one, Finset.prod_insert (by decide), Finset.prod_insert (by
    decide), Finset.prod_singleton]
  simp only [rootPair, hcParam, standardRho, twoRhoInt, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring
private theorem weylRatio_u22 {K : Type*} [Field K] [CharZero K] (μ : Fin 4 → ℤ) : weylRootRatio 2 2
    (hcParam K 2 2 μ) = ((μ 0 : K) - μ 1 + 1) * ((μ 0 : K) - μ 2 + 2) * ((μ 0 : K) - μ 3 + 3) * ((μ
    1 : K) - μ 2 + 1) * ((μ 1 : K) - μ 3 + 2) * ((μ 2 : K) - μ 3 + 1) / 12 := by
  rw [weylRootRatio, posRoots_two_two, Finset.prod_insert (by decide), Finset.prod_insert (by
    decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by
    decide), Finset.prod_singleton]
  have c3 : ((3 : Fin 4).1 : ℤ) = 3 := rfl
  simp only [rootPair, hcParam, standardRho, twoRhoInt, Fin.val_zero, Fin.val_one, Fin.val_two, c3]
  push_cast
  ring
/-- Parametric $U(1, 1)$ linear formal degree formula: normalized formal degree equals $|m|$. -/
theorem u11_linear_formalDegree (m : ℤ) : normalizedFormalDegree 1 1 (hcParam ℚ 1 1 ![m - 1, 0]) =
    |(m : ℚ)| := by
  rw [normalizedFormalDegree, weylRootRatio, posRoots_one_one, Finset.prod_singleton]
  simp only [rootPair, hcParam, standardRho, twoRhoInt, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one]
  congr 1
  push_cast
  ring
/-- Ground holomorphic shift $\mu = (2, 0)$ on $U(1, 1)$ ($\lambda = (5/2, -1/2)$, $m = 3$). -/
def u11HolomorphicShift : Fin (1 + 1) → ℤ := ![2, 0]
/-- Ground antiholomorphic shift $\mu = (-4, 0)$ on $U(1, 1)$ ($m = -3$). -/
def u11AntiholomorphicShift : Fin (1 + 1) → ℤ := ![-4, 0]
/-- Closed ground formal degrees on $U(1, 1)$: normalized value $3$ and Plancherel $3 / (2\pi)$. -/
theorem u11_ground_formalDegrees : normalizedFormalDegree 1 1 (hcParam ℚ 1 1 u11HolomorphicShift) =
    3 ∧ normalizedFormalDegree 1 1 (hcParam ℚ 1 1 u11AntiholomorphicShift) = 3 ∧ formalDegree 1 1
    (hcParam ℝ 1 1 u11HolomorphicShift) = 3 * (2 * Real.pi)⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show u11HolomorphicShift = ![(3 : ℤ) - 1, 0] by decide, u11_linear_formalDegree]
    norm_num
  · rw [show u11AntiholomorphicShift = ![(-3 : ℤ) - 1, 0] by decide, u11_linear_formalDegree]
    norm_num
  · rw [formalDegree, harishChandraConst, normalizedFormalDegree, weylRootRatio, posRoots_one_one,
    Finset.prod_singleton, u11HolomorphicShift]
    simp only [rootPair, hcParam, standardRho, twoRhoInt, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.val_zero, Fin.val_one]
    norm_num
    ring
/-- Ground holomorphic shift $\mu = (2, 1, 0)$ on $U(2, 1)$ ($\lambda = (3, 1, -1)$, $q = 0$). -/
def u21HolomorphicShift : Fin (2 + 1) → ℤ := ![2, 1, 0]
/-- Ground non-holomorphic middle shift $\mu = (2, -1, 2)$ on $U(2, 1)$ ($q = 1$). -/
def u21MiddleShift : Fin (2 + 1) → ℤ := ![2, -1, 2]
/-- Ground antiholomorphic shift $\mu = (0, -1, 4)$ on $U(2, 1)$ ($q = 2$). -/
def u21AntiholomorphicShift : Fin (2 + 1) → ℤ := ![0, -1, 4]
/-- Ground Dolbeault degrees $q(\lambda) = 0, 1, 2$ across the three chambers of $U(2, 1)$. -/
theorem u21_ground_inversions : noncompactInversions 2 1 (hcParam ℚ 2 1 u21HolomorphicShift) = 0 ∧
    noncompactInversions 2 1 (hcParam ℚ 2 1 u21MiddleShift) = 1 ∧ noncompactInversions 2 1 (hcParam
    ℚ 2 1 u21AntiholomorphicShift) = 2 := by
  simp only [noncompactInversions, noncompactRoots_two_one, Finset.filter_insert,
    Finset.filter_singleton, hcParam, standardRho, twoRhoInt, u21HolomorphicShift, u21MiddleShift,
    u21AntiholomorphicShift, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
/-- Closed cubic formal-degree evaluations across all three chambers of $U(2, 1)$. -/
theorem u21_ground_formalDegrees : normalizedFormalDegree 2 1 (hcParam ℚ 2 1 u21HolomorphicShift) =
    8 ∧ normalizedFormalDegree 2 1 (hcParam ℚ 2 1 u21MiddleShift) = 8 ∧ normalizedFormalDegree 2 1
    (hcParam ℚ 2 1 u21AntiholomorphicShift) = 8 ∧ formalDegree 2 1 (hcParam ℝ 2 1 u21MiddleShift) =
    8 * ((2 * Real.pi) ^ 2)⁻¹ := by
  refine ⟨by norm_num [normalizedFormalDegree, weylRatio_u21, u21HolomorphicShift],
    by norm_num [normalizedFormalDegree, weylRatio_u21, u21MiddleShift],
    by norm_num [normalizedFormalDegree, weylRatio_u21, u21AntiholomorphicShift], ?_⟩
  rw [formalDegree, harishChandraConst, normalizedFormalDegree, weylRatio_u21, u21MiddleShift]
  norm_num
  ring
/-- Ground holomorphic shift $\mu = (3, 1, -1, -3)$ on $U(2, 2)$ ($\lambda = 3\rho$, $q = 0$). -/
def u22HolomorphicShift : Fin (2 + 2) → ℤ := ![3, 1, -1, -3]
/-- Ground non-holomorphic middle shift $\mu = (3, -2, 2, -3)$ on $U(2, 2)$ ($q = 1$). -/
def u22MiddleShift : Fin (2 + 2) → ℤ := ![3, -2, 2, -3]
/-- Closed ground chamber counts: $2$ on $U(1, 1)$, $3$ on $U(2, 1)$, and $6$ on $U(2, 2)$. -/
theorem ground_chamber_counts : Fintype.card {u : Equiv.Perm (Fin (1 + 1)) // IsPQShuffle 1 1 u} = 2
    ∧ Fintype.card {u : Equiv.Perm (Fin (2 + 1)) // IsPQShuffle 2 1 u} = 3 ∧ Fintype.card {u :
    Equiv.Perm (Fin (2 + 2)) // IsPQShuffle 2 2 u} = 6 := by
  rw [(card_pqShuffle 1 1).2, (card_pqShuffle 2 1).2, (card_pqShuffle 2 2).2]
  decide
/-- Closed degree-6 root-ratio evaluations on $U(2, 2)$: normalized $729$ and $729 / (2\pi)^4$. -/
theorem u22_ground_formalDegrees : normalizedFormalDegree 2 2 (hcParam ℚ 2 2 u22HolomorphicShift) =
    729 ∧ normalizedFormalDegree 2 2 (hcParam ℚ 2 2 u22MiddleShift) = 729 ∧ formalDegree 2 2
    (hcParam ℝ 2 2 u22MiddleShift) = 729 * ((2 * Real.pi) ^ 4)⁻¹ := by
  refine ⟨by norm_num [normalizedFormalDegree, weylRatio_u22, u22HolomorphicShift],
    by norm_num [normalizedFormalDegree, weylRatio_u22, u22MiddleShift], ?_⟩
  rw [formalDegree, harishChandraConst, normalizedFormalDegree, weylRatio_u22, u22MiddleShift]
  norm_num
  ring

/-! ### 6. Three Genuine Sharpness Counterexamples -/
/-- Singular wall shift $\mu = (-1, 0)$ on $U(1, 1)$ placing $\lambda = (-1/2, -1/2)$. -/
def u11SingularWallShift : Fin (1 + 1) → ℤ := ![-1, 0]
/-- Knapp-Zuckerman limit-of-discrete-series shift $\mu = (0, 0, 1)$ on $U(2, 1)$. -/
def u21LimitWallShift : Fin (2 + 1) → ℤ := ![0, 0, 1]
/-- Sharpness counterexample (i): singular walls and limits of discrete series have $d = 0$. -/
theorem singularWall_formalDegree_zero : IsCompactDominant 2 1 (hcParam ℝ 2 1 u21LimitWallShift) ∧
    rootPair (hcParam ℝ 2 1 u21LimitWallShift) (1, 2) = 0 ∧ formalDegree 2 1 (hcParam ℝ 2 1
    u21LimitWallShift) = 0 ∧ formalDegree 1 1 (hcParam ℝ 1 1 u11SingularWallShift) = 0 := by
  have hw21 : rootPair (hcParam ℝ 2 1 u21LimitWallShift) (1, 2) = 0 := by
    norm_num [rootPair, hcParam, standardRho, twoRhoInt, u21LimitWallShift, Fin.val_one,
      Fin.val_two]
  have hw11 : rootPair (hcParam ℝ 1 1 u11SingularWallShift) (0, 1) = 0 := by
    norm_num [rootPair, hcParam, standardRho, twoRhoInt, u11SingularWallShift, Fin.val_zero,
      Fin.val_one]
  refine ⟨?_, hw21, (coherentVirtualChar_eq_zero_of_wall 2 1 1 (by decide) hw21 (fun _ => 0)).2,
    (coherentVirtualChar_eq_zero_of_wall 1 1 1 (by decide) hw11 (fun _ => 0)).2⟩
  intro α hα
  rw [show compactPosRoots 2 1 = {(0, 1)} by decide, Finset.mem_singleton] at hα
  rw [hα]
  norm_num [hcParam, standardRho, twoRhoInt, u21LimitWallShift, Fin.val_zero, Fin.val_one]
/-- Sharpness counterexample (ii): negative raw Weyl ratios on middle chambers. -/
theorem middleChamber_weylRatio_neg : IsDiscreteSeriesShift 2 1 u21MiddleShift ∧ weylRootRatio 2 1
    (hcParam ℚ 2 1 u21MiddleShift) = -8 ∧ weylRootRatio 2 1 (hcParam ℚ 2 1 u21MiddleShift) < 0 ∧
    weylRootRatio 2 2 (hcParam ℚ 2 2 u22MiddleShift) = -729 := by
  have hw21 : weylRootRatio 2 1 (hcParam ℚ 2 1 u21MiddleShift) = -8 := by
    norm_num [weylRatio_u21, u21MiddleShift]
  refine ⟨⟨?_, ?_⟩, hw21, by linarith, by norm_num [weylRatio_u22, u22MiddleShift]⟩
  · have hwnz : weylRootRatio 2 1 (hcParam ℝ 2 1 u21MiddleShift) ≠ 0 := by
      norm_num [weylRatio_u21, u21MiddleShift]
    rw [injective_iff_rootPair_ne_zero]
    exact fun α hα h0 => hwnz (by rw [weylRootRatio, Finset.prod_eq_zero hα (by rw [h0, zero_div])])
  · intro α hα
    rw [show compactPosRoots 2 1 = {(0, 1)} by decide, Finset.mem_singleton] at hα
    rw [hα]
    norm_num [hcParam, standardRho, twoRhoInt, u21MiddleShift, Fin.val_zero, Fin.val_one]
/-- Predicate for extreme holomorphic or antiholomorphic discrete-series chambers. -/
def IsExtremeHolomorphic {K : Type*} [LinearOrder K] (p q : ℕ) (lam : Fin (p + q) → K) : Prop :=
    noncompactInversions p q lam = 0 ∨ noncompactInversions p q lam = p * q
/-- Both holomorphic and antiholomorphic $U(2, 1)$ ground chambers satisfy extreme chirality. -/
theorem isExtremeHolomorphic_u21_extreme : IsExtremeHolomorphic 2 1 (hcParam ℚ 2 1
    u21HolomorphicShift) ∧ IsExtremeHolomorphic 2 1 (hcParam ℚ 2 1 u21AntiholomorphicShift) := by
  rcases u21_ground_inversions with ⟨h0, _, h2⟩
  exact ⟨Or.inl h0, Or.inr h2⟩
/-- The middle discrete-series chamber of $U(2, 1)$ is neither holomorphic nor antiholomorphic. -/
theorem not_isExtremeHolomorphic_u21Middle : ¬IsExtremeHolomorphic 2 1 (hcParam ℚ 2 1
    u21MiddleShift) := by
  have h1 := u21_ground_inversions.2.1
  simp [IsExtremeHolomorphic, h1]
private theorem sum_le_choose (a b : ℕ) : a + b + 2 ≤ Nat.choose (a + 1 + (b + 1)) (a + 1) := by
  induction a generalizing b with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_one_right]
    omega
  | succ a ih =>
    induction b with
    | zero =>
      rw [show a + 1 + 1 + (0 + 1) = (a + 2) + 1 by omega, Nat.choose_succ_self_right (a + 2)]
    | succ b _ =>
      rw [show a + 1 + 1 + (b + 1 + 1) = (a + 1 + (b + 2)) + 1 by omega,
        Nat.choose_succ_succ (a + 1 + (b + 2)) (a + 1)]
      have h1 : a + (b + 1) + 2 ≤ Nat.choose (a + 1 + (b + 2)) (a + 1) := ih (b + 1)
      have hpos : 1 ≤ Nat.choose (a + 1 + (b + 2)) (a + 1).succ := Nat.choose_pos (by omega)
      omega
/-- Sharpness counterexample (iii): chamber count strictly exceeds two for rank at least three. -/
theorem two_lt_choose_of_rank_ge_three {p q : ℕ} (hmin : 1 ≤ min p q) (hsum : 3 ≤ p + q) : 2 <
    Nat.choose (p + q) p ∧ 2 < Fintype.card {u : Equiv.Perm (Fin (p + q)) // IsPQShuffle p q u} :=
    by
  have hp : 1 ≤ p := le_trans hmin (min_le_left p q)
  have hq : 1 ≤ q := le_trans hmin (min_le_right p q)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨a, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨b, rfl⟩
  have hle := sum_le_choose a b
  have hgt : 2 < Nat.choose (a + 1 + (b + 1)) (a + 1) := by omega
  exact ⟨hgt, by rwa [(card_pqShuffle (a + 1) (b + 1)).2]⟩
/-- Sharpness counterexample (iii): explicit non-holomorphic discrete-series chamber. -/
theorem exists_nonHolomorphic_chamber {p q : ℕ} (hmin : 1 ≤ min p q) (hsum : 3 ≤ p + q) {lam₀ : Fin
    (p + q) → ℝ} (hanti : StrictAnti lam₀) : ∃ u : Equiv.Perm (Fin (p + q)), IsPQShuffle p q u ∧
    IsCompactDominant p q (lam₀ ∘ u) ∧ ¬IsExtremeHolomorphic p q (lam₀ ∘ u) ∧ 0 < formalDegree p q
    (lam₀ ∘ u) := by
  have hp : 1 ≤ p := le_trans hmin (min_le_left p q)
  have hq : 1 ≤ q := le_trans hmin (min_le_right p q)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0) with ⟨a, rfl⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0) with ⟨b, rfl⟩
  let i₀ : Fin (a + 1 + (b + 1)) := ⟨a, by omega⟩
  let j₀ : Fin (a + 1 + (b + 1)) := ⟨a + 1, by omega⟩
  let u : Equiv.Perm (Fin (a + 1 + (b + 1))) := Equiv.swap i₀ j₀
  have hi₀ : i₀.1 = a := rfl
  have hj₀ : j₀.1 = a + 1 := rfl
  have ha_ne : a + 1 ≠ a := by omega
  have hval_u : ∀ k : Fin (a + 1 + (b + 1)),
      (u k).1 = if k.1 = a then a + 1 else if k.1 = a + 1 then a else k.1 := fun k => by
    by_cases hk1 : k.1 = a
    · have hu : (u k).1 = a + 1 := by rw [show k = i₀ from Fin.ext hk1, Equiv.swap_apply_left]
      simp only [hu, hk1, ↓reduceIte]
    · by_cases hk2 : k.1 = a + 1
      · have hu : (u k).1 = a := by rw [show k = j₀ from Fin.ext hk2, Equiv.swap_apply_right]
        simp only [hu, hk2, ha_ne, ↓reduceIte]
      · have hu : u k = k := Equiv.swap_apply_of_ne_of_ne (fun h => hk1 (congrArg Fin.val h)) (fun h
        => hk2 (congrArg Fin.val h))
        simp only [hu, hk1, hk2, ↓reduceIte]
  have hshuf : IsPQShuffle (a + 1) (b + 1) u := by
    refine ⟨fun i j hij hj => ?_, fun i j hij hi => ?_⟩
    · rw [Fin.lt_def, hval_u, hval_u]
      have hlt : i.1 < j.1 := hij
      rcases eq_or_ne j.1 a with hj1 | hj1
      · simp only [show i.1 ≠ a by omega, show i.1 ≠ a + 1 by omega, hj1, ↓reduceIte]
        omega
      · simp only [show i.1 ≠ a by omega, show i.1 ≠ a + 1 by omega, hj1,
          show j.1 ≠ a + 1 by omega, ↓reduceIte]
        exact hlt
    · rw [Fin.lt_def, hval_u, hval_u]
      have hlt : i.1 < j.1 := hij
      rcases eq_or_ne i.1 (a + 1) with hi2 | hi2
      · simp only [hi2, ha_ne, show j.1 ≠ a by omega, show j.1 ≠ a + 1 by omega, ↓reduceIte]
        omega
      · simp only [show i.1 ≠ a by omega, hi2, show j.1 ≠ a by omega, show j.1 ≠ a + 1 by omega,
          ↓reduceIte]
        exact hlt
  have hinv_set : (noncompactPosRoots (a + 1) (b + 1)).filter (fun β => (lam₀ ∘ u) β.1 < (lam₀ ∘ u)
    β.2) = {(i₀, j₀)} := by
    ext ⟨r, s⟩
    simp only [Finset.mem_filter, noncompactPosRoots, posRootPairs, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq, Function.comp_apply,
      hanti.lt_iff_gt, Fin.lt_def, Fin.ext_iff, hval_u]
    refine ⟨fun ⟨⟨_, hr, hs⟩, hus⟩ => ?_, fun ⟨hr, hs⟩ => ?_⟩
    · rcases eq_or_ne r.1 a with hr1 | hr1
      · rcases eq_or_ne s.1 (a + 1) with hs2 | hs2
        · exact ⟨hr1, hs2⟩
        · simp only [hr1, show s.1 ≠ a by omega, hs2, ↓reduceIte] at hus
          omega
      · rcases eq_or_ne s.1 (a + 1) with hs2 | hs2
        · simp only [hr1, show r.1 ≠ a + 1 by omega, hs2, ha_ne, ↓reduceIte] at hus
          omega
        · simp only [hr1, show r.1 ≠ a + 1 by omega, show s.1 ≠ a by omega, hs2, ↓reduceIte] at hus
          omega
    · rw [hi₀] at hr
      rw [hj₀] at hs
      simp only [hr, hs, ha_ne, ↓reduceIte]
      omega
  have hq1 : noncompactInversions (a + 1) (b + 1) (lam₀ ∘ u) = 1 := by
    rw [noncompactInversions, hinv_set, Finset.card_singleton]
  have hab : 1 ≤ a + b := by omega
  have hpq_gt : 1 < (a + 1) * (b + 1) := by nlinarith [Nat.zero_le (a * b)]
  have hnot_ext : ¬IsExtremeHolomorphic (a + 1) (b + 1) (lam₀ ∘ u) := by
    rw [IsExtremeHolomorphic, hq1]
    omega
  exact ⟨u, hshuf, ((chamberOrbitEquivShuffle (a + 1) (b + 1) hanti) ⟨u, hshuf⟩).2.2, hnot_ext,
    (formalDegree_eq_chamber_and_pos (a + 1) (b + 1) (hanti.injective.comp u.injective)).2⟩

end RepresentationTheory.RealReductive.FormalDegreeTodd
