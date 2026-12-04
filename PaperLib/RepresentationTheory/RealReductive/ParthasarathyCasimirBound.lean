module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parthasarathy's Casimir Formula, Dirac Inequality, and Blattner Minimal K-Types

Algebraic Dirac operator theory of R. Parthasarathy (1972) and J.-S. Huang and P. Pandžić (2006)
in full signature generality `(p, q)` for `(u(p, q), u(p) ⊕ u(q))` under standard Lean axioms.

## Main declarations

* **Roots & Weyl vectors**: `posRoots`, `compactRoots`, `noncompactRoots`, `twoRhoG`, `twoRhoK`,
  `twoRhoNc`, `rhoG`, `rhoK`, `rhoNc`, `hermInner_rhoK_rhoNc`, `hermNormSq_rhoG_pythag`.
* **Spinors & Dirac**: `spinorSubsets`, `spinorWeight`, `compactWeyl`, `cliffordGen`, `spinorRep`,
  `UnitaryDiracModule`, `diracCohomology`, `parthasarathy_dirac_ineq`, `ker_pinned_to_blattner`.

## References

* R. Parthasarathy, *Dirac operator and the discrete series*, Ann. of Math. (2) **96** (1972), 1–30.
* J.-S. Huang and P. Pandžić, *Dirac Operators in Representation Theory*, Birkhäuser, 2006.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.ParthasarathyCasimirBound

/-! ### 1. Cartan Grading and Compact / Noncompact Positive Root Partition -/

/-- Standard positive root indices `{(i, j) | i < j}` of `gl(p + q, ℂ)`. -/
def posRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) := Finset.univ.filter fun α ↦ α.1 < α.2
/-- Compact positive root indices of `u(p) ⊕ u(q)` inside `u(p, q)`. -/
def compactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (posRoots p q).filter fun α ↦ α.2.1 < p ∨ p ≤ α.1.1
/-- Noncompact positive root indices `{(i, j) | i < p ≤ j}` of `p⁺ ⊆ p_ℂ`. -/
def noncompactRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (posRoots p q).filter fun α ↦ α.1.1 < p ∧ p ≤ α.2.1
private theorem mem_posRoots_iff {p q : ℕ} {α : Fin (p + q) × Fin (p + q)} :
    α ∈ posRoots p q ↔ α.1 < α.2 :=
  Finset.mem_filter.trans ⟨And.right, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩
private theorem mem_compactRoots_iff {p q : ℕ} {α : Fin (p + q) × Fin (p + q)} :
    α ∈ compactRoots p q ↔ α.1 < α.2 ∧ (α.2.1 < p ∨ p ≤ α.1.1) := by
  simp only [compactRoots, mem_posRoots_iff, Finset.mem_filter]
private theorem mem_noncompactRoots_iff {p q : ℕ} {α : Fin (p + q) × Fin (p + q)} :
    α ∈ noncompactRoots p q ↔ α.1.1 < p ∧ p ≤ α.2.1 := by
  simp only [noncompactRoots, mem_posRoots_iff, Finset.mem_filter, Fin.lt_def]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le h1 h2, h1, h2⟩⟩
/-- Compact and noncompact positive root sets of `u(p, q)` are disjoint. -/
theorem disjoint_compact_noncompact (p q : ℕ) :
    Disjoint (compactRoots p q) (noncompactRoots p q) :=
  Finset.disjoint_left.mpr fun _ hc hnc ↦ (mem_compactRoots_iff.mp hc).2.elim
    (fun h ↦ not_le_of_gt h (mem_noncompactRoots_iff.mp hnc).2)
    (fun h ↦ not_lt_of_ge h (mem_noncompactRoots_iff.mp hnc).1)
/-- Every positive root of `u(p, q)` is either compact or noncompact. -/
theorem union_compact_noncompact (p q : ℕ) :
    compactRoots p q ∪ noncompactRoots p q = posRoots p q := by
  ext α
  simp only [Finset.mem_union, mem_compactRoots_iff, mem_noncompactRoots_iff, mem_posRoots_iff,
    Fin.lt_def]
  refine ⟨fun h ↦ h.elim And.left fun ⟨h1, h2⟩ ↦ lt_of_lt_of_le h1 h2, fun h ↦ ?_⟩
  by_cases h1 : α.1.1 < p
  · exact if h2 : α.2.1 < p then Or.inl ⟨h, Or.inl h2⟩ else Or.inr ⟨h1, Nat.le_of_not_lt h2⟩
  · exact Or.inl ⟨h, Or.inr (Nat.le_of_not_lt h1)⟩
private theorem card_posRoots_eq_add (p q : ℕ) :
    (posRoots p q).card = (compactRoots p q).card + (noncompactRoots p q).card :=
  union_compact_noncompact p q ▸ Finset.card_union_of_disjoint (disjoint_compact_noncompact p q)
private theorem even_compact_count (m : ℕ) : Even (m * (m - 1)) := by
  rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (r + r - 1), add_mul r r (r + r - 1)⟩
  · exact ⟨(2 * r + 1) * r, by simp only [Nat.add_sub_cancel, ← mul_add, two_mul]⟩
private def ncPair (p q : ℕ) (x : Fin p × Fin q) : Fin (p + q) × Fin (p + q) :=
  (Fin.castAdd q x.1, Fin.natAdd p x.2)
private theorem ncPair_inj (p q : ℕ) : Function.Injective (ncPair p q) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
  Prod.ext (Fin.castAdd_inj.mp (Prod.mk.injEq _ _ _ _ ▸ h).1)
    ((Fin.natAdd_inj p).mp (Prod.mk.injEq _ _ _ _ ▸ h).2)
private theorem ncRoots_eq_image (p q : ℕ) :
    noncompactRoots p q = Finset.univ.image (ncPair p q) := by
  ext ⟨i, j⟩
  simp only [mem_noncompactRoots_iff, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
    ncPair, Prod.mk.injEq]
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨⟨i.1, hi⟩, ⟨j.1 - p, Nat.sub_lt_left_of_lt_add hj j.2⟩, Fin.ext rfl,
    Fin.ext (by simp only [Fin.val_natAdd, Nat.add_sub_of_le hj])⟩, ?_⟩
  rintro ⟨a, b, rfl, rfl⟩
  exact ⟨a.2, Nat.le_add_right p b.1⟩
/-- Exact cardinality `|Φ⁺_nc(p, q)| = p * q`. -/
theorem card_noncompactRoots (p q : ℕ) : (noncompactRoots p q).card = p * q := by
  rw [ncRoots_eq_image, Finset.card_image_of_injective _ (ncPair_inj p q), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
private theorem card_strict_pairs (n : ℕ) :
    2 * ((Finset.univ : Finset (Fin n × Fin n)).filter fun α ↦ α.1 < α.2).card = n * (n - 1) := by
  set S : Finset (Fin n × Fin n) := Finset.univ.filter fun α ↦ α.1 < α.2
  have h1 : ∀ α : Fin n × Fin n, (if α.1 < α.2 then 1 else 0) + (if α.2 < α.1 then 1 else 0) +
      (if α.1 = α.2 then 1 else 0) = (1 : ℕ) := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, lt_asymm h, ne_of_lt h, ↓reduceIte]
    · simp only [lt_irrefl, ↓reduceIte]
    · simp only [lt_asymm h, h, ne_of_gt h, ↓reduceIte]
  have hsum : (∑ α : Fin n × Fin n, (if α.1 < α.2 then 1 else 0)) +
      (∑ α : Fin n × Fin n, (if α.2 < α.1 then 1 else 0)) +
      (∑ α : Fin n × Fin n, (if α.1 = α.2 then 1 else 0)) = n * n := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun α _ ↦ h1 α,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
  have hswap : (∑ α : Fin n × Fin n, (if α.2 < α.1 then 1 else 0)) =
      ∑ α : Fin n × Fin n, (if α.1 < α.2 then 1 else 0) :=
    Equiv.sum_comp (Equiv.prodComm (Fin n) (Fin n)) fun α ↦ if α.1 < α.2 then 1 else 0
  have hdiag : (∑ α : Fin n × Fin n, (if α.1 = α.2 then 1 else 0)) = n := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  have hcard : (∑ α : Fin n × Fin n, (if α.1 < α.2 then 1 else 0)) = S.card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hswap, hdiag, hcard] at hsum
  have hns := Nat.mul_sub_one n n
  omega
/-- Exact cardinality of `posRoots p q` for `1 ≤ p` and `1 ≤ q`. -/
theorem card_posRoots (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (posRoots p q).card = (p + q) * (p + q - 1) / 2 := by
  have hsub : p + q - 1 = (p - 1) + (q - 1) + 1 := by omega
  have h : 2 * (posRoots p q).card = (p + q) * (p + q - 1) := card_strict_pairs (p + q)
  rw [hsub] at h ⊢
  omega
/-- Parity guards and exact cardinality `|Φ⁺_c(p, q)| = p(p - 1)/2 + q(q - 1)/2`. -/
theorem card_compactRoots (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Even (p * (p - 1)) ∧ Even (q * (q - 1)) ∧
      (compactRoots p q).card = p * (p - 1) / 2 + q * (q - 1) / 2 := by
  obtain ⟨kp, hkp⟩ := even_compact_count p
  obtain ⟨kq, hkq⟩ := even_compact_count q
  refine ⟨even_compact_count p, even_compact_count q, ?_⟩
  have hpart := card_posRoots_eq_add p q
  have hnc := card_noncompactRoots p q
  have htot : 2 * (posRoots p q).card = (p + q) * (p + q - 1) := card_strict_pairs (p + q)
  have hexp : (p + q) * (p + q - 1) = p * (p - 1) + q * (q - 1) + 2 * (p * q) := by
    zify [hp, hq, show 1 ≤ p + q by omega]
    ring
  omega

/-! ### 2. Integral Doubled Weyl Vectors, Field Half-Sums, and Orthogonality -/

/-- Standard root vector `e_i - e_j ∈ ℤ^n` attached to an index pair `α = (i, j)`. -/
def rootVec {n : ℕ} (α : Fin n × Fin n) : Fin n → ℤ :=
  fun k ↦ (if k = α.1 then 1 else 0) - (if k = α.2 then 1 else 0)
/-- Doubled full Weyl vector `2ρ_G = ∑_{α ∈ Φ⁺} α ∈ ℤ^(p + q)` of `u(p, q)`. -/
def twoRhoG (p q : ℕ) : Fin (p + q) → ℤ := ∑ α ∈ posRoots p q, rootVec α
/-- Doubled compact Weyl vector `2ρ_K = ∑_{α ∈ Φ⁺_c} α ∈ ℤ^(p + q)` of `u(p) ⊕ u(q)`. -/
def twoRhoK (p q : ℕ) : Fin (p + q) → ℤ := ∑ α ∈ compactRoots p q, rootVec α
/-- Doubled noncompact Weyl vector `2ρ_nc = ∑_{α ∈ Φ⁺_nc} α ∈ ℤ^(p + q)`. -/
def twoRhoNc (p q : ℕ) : Fin (p + q) → ℤ := ∑ α ∈ noncompactRoots p q, rootVec α
/-- Additive decomposition `2ρ_G = 2ρ_K + 2ρ_nc` induced by `Φ⁺ = Φ⁺_c ⊔ Φ⁺_nc`. -/
theorem twoRhoG_eq_add (p q : ℕ) : twoRhoG p q = twoRhoK p q + twoRhoNc p q := by
  unfold twoRhoG twoRhoK twoRhoNc
  rw [← union_compact_noncompact p q, Finset.sum_union (disjoint_compact_noncompact p q)]
private theorem sum_ite_one {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ s, if P x then (1 : ℤ) else 0) = ((s.filter P).card : ℤ) := by
  rw [← Finset.sum_filter, Finset.sum_const, Int.nsmul_eq_mul, mul_one]
/-- Block-constant coordinate formula for `2ρ_nc`: `q` for `k < p` and `-p` for `p ≤ k`. -/
theorem twoRhoNc_apply (p q : ℕ) (k : Fin (p + q)) :
    twoRhoNc p q k = if k.1 < p then (q : ℤ) else -(p : ℤ) := by
  rw [twoRhoNc, ncRoots_eq_image, Finset.sum_image (fun _ _ _ _ h ↦ ncPair_inj p q h),
    Finset.sum_apply, Fintype.sum_prod_type]
  simp only [ncPair]
  rcases finSumFinEquiv.surjective k with ⟨a₀ | b₀, rfl⟩
  · have hne (b : Fin q) : Fin.castAdd q a₀ ≠ Fin.natAdd p b := fun h ↦
      not_lt_of_ge (Nat.le_add_right p b.1) (lt_of_eq_of_lt (congrArg Fin.val h).symm a₀.2)
    rw [Finset.sum_comm]
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, a₀.2, ↓reduceIte, rootVec,
      Fin.castAdd_inj, hne, sub_zero, Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Int.nsmul_eq_mul, mul_one]
  · have hne (a : Fin p) : Fin.natAdd p b₀ ≠ Fin.castAdd q a := fun h ↦
      not_lt_of_ge (Nat.le_add_right p b₀.1) (lt_of_eq_of_lt (congrArg Fin.val h) a.2)
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, not_lt.mpr (Nat.le_add_right p b₀.1),
      ↓reduceIte, rootVec, hne, Fin.natAdd_inj, zero_sub, Finset.sum_neg_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Int.nsmul_eq_mul, mul_one]
/-- Staircase coordinate formula `(2ρ_G)_k = (p + q) - 1 - 2k` on `Fin (p + q)`. -/
theorem twoRhoG_apply (p q : ℕ) (k : Fin (p + q)) :
    twoRhoG p q k = (p + q : ℤ) - 1 - 2 * (k.1 : ℤ) := by
  unfold twoRhoG rootVec
  rw [Finset.sum_apply, Finset.sum_sub_distrib, sum_ite_one, sum_ite_one]
  have h1 : (posRoots p q).filter (fun α ↦ k = α.1) = (Finset.Ioi k).image (fun j ↦ (k, j)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_posRoots_iff, Finset.mem_image, Finset.mem_Ioi,
      Prod.mk.injEq]
    exact ⟨fun ⟨hij, hki⟩ ↦ ⟨j, lt_of_eq_of_lt hki hij, hki, rfl⟩,
      fun ⟨_, hkj, hki, haj⟩ ↦ ⟨lt_of_eq_of_lt hki.symm (lt_of_lt_of_eq hkj haj), hki⟩⟩
  have h2 : (posRoots p q).filter (fun α ↦ k = α.2) = (Finset.Iio k).image (fun i ↦ (i, k)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, mem_posRoots_iff, Finset.mem_image, Finset.mem_Iio,
      Prod.mk.injEq]
    exact ⟨fun ⟨hij, hkj⟩ ↦ ⟨i, lt_of_lt_of_eq hij hkj.symm, rfl, hkj⟩,
      fun ⟨_, hik, hai, hkj⟩ ↦ ⟨lt_of_eq_of_lt hai.symm (lt_of_lt_of_eq hik hkj), hkj⟩⟩
  rw [h1, h2, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Fin.card_Ioi, Fin.card_Iio]
  have hk := k.2
  omega
/-- Block-staircase coordinate formula for the doubled compact Weyl vector `2ρ_K`. -/
theorem twoRhoK_apply (p q : ℕ) (k : Fin (p + q)) : twoRhoK p q k =
    if k.1 < p then (p : ℤ) - 1 - 2 * (k.1 : ℤ) else (q : ℤ) - 1 - 2 * ((k.1 : ℤ) - (p : ℤ)) := by
  have hadd := congrFun (twoRhoG_eq_add p q) k
  simp only [Pi.add_apply, twoRhoG_apply, twoRhoNc_apply] at hadd
  omega
/-- Half-sum scaling `(2 : K)⁻¹ * w_i` embedding a doubled integral weight `w ∈ ℤ^n` into `K^n`. -/
noncomputable def rhoField (K : Type*) [Field K] {n : ℕ} (w : Fin n → ℤ) : Fin n → K :=
  fun i ↦ (2 : K)⁻¹ * (w i : K)
/-- Over any characteristic-zero field, doubling `rhoField K w` recovers `(w i : K)`. -/
theorem two_mul_rhoField (K : Type*) [Field K] [CharZero K] {n : ℕ} (w : Fin n → ℤ) (i : Fin n) :
    (2 : K) * rhoField K w i = (w i : K) := by
  unfold rhoField
  rw [← mul_assoc, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_mul]
/-- Additivity of `rhoField` across `2ρ_G = 2ρ_K + 2ρ_nc` over any field `K`. -/
theorem rhoField_twoRhoG_add (K : Type*) [Field K] (p q : ℕ) :
    rhoField K (twoRhoG p q) = rhoField K (twoRhoK p q) + rhoField K (twoRhoNc p q) :=
  funext fun i ↦ by simp only [rhoField, twoRhoG_eq_add, Pi.add_apply, Int.cast_add, mul_add]
/-- Complex Weyl half-sum vector `ρ_G ∈ ℂ^(p + q)` of `u(p, q)`. -/
noncomputable def rhoG (p q : ℕ) : Fin (p + q) → ℂ := rhoField ℂ (twoRhoG p q)
/-- Complex compact Weyl half-sum vector `ρ_K ∈ ℂ^(p + q)` of `u(p) ⊕ u(q)`. -/
noncomputable def rhoK (p q : ℕ) : Fin (p + q) → ℂ := rhoField ℂ (twoRhoK p q)
/-- Complex noncompact Weyl half-sum vector `ρ_nc ∈ ℂ^(p + q)`. -/
noncomputable def rhoNc (p q : ℕ) : Fin (p + q) → ℂ := rhoField ℂ (twoRhoNc p q)
/-- Real compact Weyl half-sum vector `ρ_K ∈ ℝ^(p + q)`. -/
noncomputable def rhoKReal (p q : ℕ) : Fin (p + q) → ℝ := rhoField ℝ (twoRhoK p q)
/-- Real noncompact Weyl half-sum vector `ρ_nc ∈ ℝ^(p + q)`. -/
noncomputable def rhoNcReal (p q : ℕ) : Fin (p + q) → ℝ := rhoField ℝ (twoRhoNc p q)
/-- Inclusion of an integral weight `w ∈ ℤ^n` into the real Cartan dual `ℝ^n`. -/
noncomputable def intVecReal {n : ℕ} (w : Fin n → ℤ) : Fin n → ℝ := fun i ↦ (w i : ℝ)
private theorem rhoG_eq_add (p q : ℕ) : rhoG p q = rhoK p q + rhoNc p q :=
  rhoField_twoRhoG_add ℂ p q
/-- Standard Euclidean inner product `⟨u, v⟩ = ∑_i u_i v_i` on `ℝ^n`. -/
noncomputable def weightInner {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i
/-- Standard Euclidean norm-square `‖u‖² = ∑_i u_i²` on `ℝ^n`. -/
noncomputable def weightNormSq {n : ℕ} (u : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * u i
/-- Standard Hermitian inner product `⟨u, v⟩ = ∑_i conj(u_i) v_i` on `ℂ^n`. -/
noncomputable def hermInner {n : ℕ} (u v : Fin n → ℂ) : ℂ := ∑ i : Fin n, starRingEnd ℂ (u i) * v i
/-- Standard Hermitian norm-square `‖u‖² = ∑_i |u_i|²` on `ℂ^n`. -/
noncomputable def hermNormSq {n : ℕ} (u : Fin n → ℂ) : ℝ := ∑ i : Fin n, Complex.normSq (u i)
@[scoped simp] theorem weightNormSq_zero {n : ℕ} : weightNormSq (0 : Fin n → ℝ) = 0 := by
  simp only [weightNormSq, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
@[scoped simp] theorem hermNormSq_zero {n : ℕ} : hermNormSq (0 : Fin n → ℂ) = 0 := by
  simp only [hermNormSq, Pi.zero_apply, map_zero, Finset.sum_const_zero]
private theorem weightNormSq_nonneg {n : ℕ} (u : Fin n → ℝ) : 0 ≤ weightNormSq u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
private theorem weightNormSq_add {n : ℕ} (u v : Fin n → ℝ) :
    weightNormSq (u + v) = weightNormSq u + 2 * weightInner u v + weightNormSq v := by
  unfold weightNormSq weightInner
  simp only [Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem weightNormSq_sub {n : ℕ} (u v : Fin n → ℝ) :
    weightNormSq (u - v) = weightNormSq u - 2 * weightInner u v + weightNormSq v := by
  unfold weightNormSq weightInner
  simp only [Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem hermInner_self_re {n : ℕ} (v : Fin n → ℂ) : (hermInner v v).re = hermNormSq v := by
  unfold hermInner hermNormSq
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
private theorem hermNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ hermNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)
private theorem hermNormSq_eq_zero_iff {n : ℕ} (v : Fin n → ℂ) : hermNormSq v = 0 ↔ v = 0 := by
  unfold hermNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (v i))]
  simp only [Finset.mem_univ, Complex.normSq_eq_zero, forall_true_left]
  exact funext_iff.symm
/-- Polarization identity `‖ρ_G‖² = ‖ρ_K‖² + ‖ρ_nc‖² + 2 Re⟨ρ_K, ρ_nc⟩`. -/
theorem hermNormSq_rhoG (p q : ℕ) : hermNormSq (rhoG p q) =
    hermNormSq (rhoK p q) + hermNormSq (rhoNc p q) + 2 * (hermInner (rhoK p q) (rhoNc p q)).re := by
  rw [rhoG_eq_add]
  unfold hermNormSq hermInner
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Complex.normSq_add]
  have hs : starRingEnd ℂ (starRingEnd ℂ (rhoK p q i) * rhoNc p q i) =
      rhoK p q i * starRingEnd ℂ (rhoNc p q i) := by
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  linarith [show (starRingEnd ℂ (rhoK p q i) * rhoNc p q i).re =
    (rhoK p q i * starRingEnd ℂ (rhoNc p q i)).re by rw [← hs, Complex.conj_re]]
private theorem sum_delta_mul {n : ℕ} {R : Type*} [Ring R] (m : Fin n) (f : Fin n → R) :
    ∑ i : Fin n, (((if i = m then 1 else 0) : ℤ) : R) * f i = f m := by
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte, Int.cast_one, one_mul]
  · intro b _ hbm
    simp only [hbm, ↓reduceIte, Int.cast_zero, zero_mul]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ m))
/-- Orthogonality `⟨ρ_K, ρ_nc⟩ = 0` for `(u(p, q), u(p) ⊕ u(q))`. -/
theorem hermInner_rhoK_rhoNc (p q : ℕ) : hermInner (rhoK p q) (rhoNc p q) = 0 := by
  unfold hermInner rhoK rhoNc rhoField twoRhoK
  have hsum : ∑ i : Fin (p + q),
      starRingEnd ℂ ((2 : ℂ)⁻¹ * ((∑ α ∈ compactRoots p q, rootVec α) i : ℂ)) *
        ((2 : ℂ)⁻¹ * (twoRhoNc p q i : ℂ)) = ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) *
        ∑ α ∈ compactRoots p q, ∑ i : Fin (p + q), (rootVec α i : ℂ) * (twoRhoNc p q i : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.sum_apply, Int.cast_sum, map_mul, map_inv₀, map_ofNat, map_sum, map_intCast,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  suffices h0 : ∑ α ∈ compactRoots p q, ∑ i, (rootVec α i : ℂ) * (twoRhoNc p q i : ℂ) = 0 by
    rw [h0, mul_zero]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  rw [mem_compactRoots_iff] at hα
  unfold rootVec
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_delta_mul, twoRhoNc_apply]
  exact hα.2.elim (fun hlt ↦ by simp only [lt_trans (Fin.lt_def.mp hα.1) hlt, hlt, ↓reduceIte,
    sub_self]) fun hge ↦ by simp only [not_lt.mpr hge,
    not_lt.mpr (le_trans hge (le_of_lt (Fin.lt_def.mp hα.1))), ↓reduceIte, sub_self]
/-- Pythagorean norm-square identity `‖ρ_G‖² = ‖ρ_K‖² + ‖ρ_nc‖²` on `u(p, q)`. -/
theorem hermNormSq_rhoG_pythag (p q : ℕ) :
    hermNormSq (rhoG p q) = hermNormSq (rhoK p q) + hermNormSq (rhoNc p q) := by
  rw [hermNormSq_rhoG, hermInner_rhoK_rhoNc, Complex.zero_re, mul_zero, add_zero]

/-! ### 3. Algebraic Spinor Subset Weights, Multiplicity, and Compact Weyl Stability -/

/-- Indexing family `𝒫(Φ⁺_nc(p, q))` of the algebraic spinor basis of `S_spin(p, q)`. -/
def spinorSubsets (p q : ℕ) : Finset (Finset (Fin (p + q) × Fin (p + q))) :=
  (noncompactRoots p q).powerset
/-- Exact spinor dimension `|𝒫(Φ⁺_nc(p, q))| = 2^(p * q)`. -/
theorem card_spinorSubsets (p q : ℕ) : (spinorSubsets p q).card = 2 ^ (p * q) := by
  rw [spinorSubsets, Finset.card_powerset, card_noncompactRoots]
/-- Doubled integral spinor weight `2γ_I = 2 ∑_{α ∈ I} α - 2ρ_nc ∈ ℤ^(p + q)`. -/
def twoSpinorWeight (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) : Fin (p + q) → ℤ :=
  (2 : ℤ) • (∑ α ∈ I, rootVec α) - twoRhoNc p q
/-- Complex spinor weight `γ_I = ∑_{α ∈ I} α - ρ_nc ∈ ℂ^(p + q)`. -/
noncomputable def spinorWeight (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) :
    Fin (p + q) → ℂ := rhoField ℂ (twoSpinorWeight p q I)
/-- Real spinor weight `γ_I = ∑_{α ∈ I} α - ρ_nc ∈ ℝ^(p + q)`. -/
noncomputable def spinorReal (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) :
    Fin (p + q) → ℝ := rhoField ℝ (twoSpinorWeight p q I)
private theorem twoSpinorWeight_signed (p q : ℕ) {I : Finset (Fin (p + q) × Fin (p + q))}
    (hI : I ∈ spinorSubsets p q) :
    twoSpinorWeight p q I = (∑ α ∈ I, rootVec α) - (∑ α ∈ noncompactRoots p q \ I, rootVec α) := by
  have hsplit : ∑ α ∈ noncompactRoots p q, rootVec α =
      (∑ α ∈ I, rootVec α) + (∑ α ∈ noncompactRoots p q \ I, rootVec α) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI)]
  unfold twoSpinorWeight twoRhoNc
  rw [hsplit, two_smul]
  abel
/-- Pointwise coordinate formula `γ_I = ∑_{α ∈ I} α - ρ_nc` in `ℂ^(p + q)`. -/
theorem spinorWeight_eq_sub (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) (k : Fin (p + q)) :
    spinorWeight p q I k = (∑ α ∈ I, (rootVec α k : ℂ)) - rhoNc p q k := by
  unfold spinorWeight twoSpinorWeight rhoNc rhoField
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_sub,
    Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_mul]
@[scoped simp] theorem twoSpinorWeight_empty (p q : ℕ) :
    twoSpinorWeight p q ∅ = -twoRhoNc p q := by
  simp only [twoSpinorWeight, Finset.sum_empty, smul_zero, zero_sub]
@[scoped simp] theorem twoSpinorWeight_full (p q : ℕ) :
    twoSpinorWeight p q (noncompactRoots p q) = twoRhoNc p q := by
  unfold twoSpinorWeight twoRhoNc
  rw [two_smul, add_sub_cancel_right]
@[scoped simp] theorem spinorWeight_empty (p q : ℕ) : spinorWeight p q ∅ = -rhoNc p q :=
  funext fun _ ↦ by simp only [spinorWeight, twoSpinorWeight_empty, rhoNc, rhoField, Pi.neg_apply,
    Int.cast_neg, mul_neg]
@[scoped simp] theorem spinorWeight_full (p q : ℕ) :
    spinorWeight p q (noncompactRoots p q) = rhoNc p q :=
  funext fun _ ↦ by simp only [spinorWeight, twoSpinorWeight_full, rhoNc]
private theorem twoSpinorWeight_sdiff (p q : ℕ) {I : Finset (Fin (p + q) × Fin (p + q))}
    (hI : I ∈ spinorSubsets p q) :
    twoSpinorWeight p q (noncompactRoots p q \ I) = -twoSpinorWeight p q I := by
  rw [twoSpinorWeight_signed p q (Finset.mem_powerset.mpr Finset.sdiff_subset),
    twoSpinorWeight_signed p q hI, sdiff_sdiff_eq_self (Finset.mem_powerset.mp hI), neg_sub]
private theorem sum_first_block_rootVec (p q : ℕ) {I : Finset (Fin (p + q) × Fin (p + q))}
    (hI : I ∈ spinorSubsets p q) :
    ∑ a : Fin p, (∑ α ∈ I, rootVec α) (Fin.castAdd q a) = (I.card : ℤ) := by
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ α ∈ I, ∑ a : Fin p, rootVec α (Fin.castAdd q a) = 1 := fun α hα ↦ by
    have hmem : α ∈ Finset.univ.image (ncPair p q) :=
      ncRoots_eq_image p q ▸ Finset.mem_powerset.mp hI hα
    rcases Finset.mem_image.mp hmem with ⟨⟨a₀, b₀⟩, _, rfl⟩
    have hne (a : Fin p) : Fin.castAdd q a ≠ Fin.natAdd p b₀ := fun h ↦
      not_lt_of_ge (Nat.le_add_right p b₀.1) (lt_of_eq_of_lt (congrArg Fin.val h).symm a.2)
    simp only [ncPair, rootVec, Fin.castAdd_inj, hne, ↓reduceIte, sub_zero, Finset.sum_ite_eq',
      Finset.mem_univ]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.nsmul_eq_mul, mul_one]
private theorem filter_neg_rhoNc_eq (p q : ℕ) :
    (spinorSubsets p q).filter (fun I ↦ spinorWeight p q I = -rhoNc p q) = {∅} := by
  ext I
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hI, hwt⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.empty_mem_powerset _, spinorWeight_empty p q⟩⟩
  have hsum0 : (∑ α ∈ I, rootVec α) = 0 := funext fun k ↦ by
    have hmul := congrArg ((2 : ℂ) * ·) (congrFun hwt k)
    simp only [spinorWeight, rhoNc, Pi.neg_apply] at hmul
    rw [mul_neg, two_mul_rhoField ℂ, two_mul_rhoField ℂ, ← Int.cast_neg, Int.cast_inj] at hmul
    simp only [twoSpinorWeight, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hmul
    change (∑ α ∈ I, rootVec α) k = 0
    omega
  have hcard := sum_first_block_rootVec p q hI
  rw [hsum0] at hcard
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hcard
  exact Finset.card_eq_zero.mp (Int.ofNat_eq_zero.mp hcard.symm)
/-- Exact multiplicity `1` of the lowest spinor weight `-ρ_nc` in `S_spin(p, q)`. -/
theorem mult_neg_rhoNc_eq_one (p q : ℕ) :
    ((spinorSubsets p q).filter (fun I ↦ spinorWeight p q I = -rhoNc p q)).card = 1 := by
  rw [filter_neg_rhoNc_eq, Finset.card_singleton]
/-- Exact multiplicity `1` of the highest spinor weight `+ρ_nc` in `S_spin(p, q)`. -/
theorem mult_pos_rhoNc_eq_one (p q : ℕ) :
    ((spinorSubsets p q).filter (fun I ↦ spinorWeight p q I = rhoNc p q)).card = 1 := by
  suffices heq : (spinorSubsets p q).filter (fun I ↦ spinorWeight p q I = rhoNc p q) =
      {noncompactRoots p q} by rw [heq, Finset.card_singleton]
  ext I
  simp only [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hI, hwt⟩ ↦ ?_, fun h ↦ h ▸ ⟨Finset.mem_powerset_self _, spinorWeight_full p q⟩⟩
  have hsdiff_wt : spinorWeight p q (noncompactRoots p q \ I) = -rhoNc p q := funext fun k ↦ by
    have hk := congrFun hwt k
    have hsd := congrFun (twoSpinorWeight_sdiff p q hI) k
    simp only [spinorWeight, rhoNc, rhoField, Pi.neg_apply] at hk hsd ⊢
    rw [hsd, Int.cast_neg, mul_neg, hk]
  have hmem : noncompactRoots p q \ I ∈
      (spinorSubsets p q).filter (fun J ↦ spinorWeight p q J = -rhoNc p q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, hsdiff_wt⟩
  rw [filter_neg_rhoNc_eq, Finset.mem_singleton, Finset.sdiff_eq_empty_iff_subset] at hmem
  exact Finset.Subset.antisymm (Finset.mem_powerset.mp hI) hmem
private theorem sq_twoSpinor_le_twoRhoNc (p q : ℕ) {I : Finset (Fin (p + q) × Fin (p + q))}
    (hI : I ∈ spinorSubsets p q) (k : Fin (p + q)) :
    (twoSpinorWeight p q I k) ^ 2 ≤ (twoRhoNc p q k) ^ 2 := by
  rw [twoSpinorWeight_signed p q hI]
  set a : ℤ := (∑ α ∈ I, rootVec α) k
  set b : ℤ := (∑ α ∈ noncompactRoots p q \ I, rootVec α) k
  have hab : twoRhoNc p q k = a + b := by
    unfold twoRhoNc a b
    rw [← Pi.add_apply, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hI)]
  have hab_prod : 0 ≤ a * b := by
    by_cases hk : k.1 < p
    · have hpos : ∀ α ∈ noncompactRoots p q, 0 ≤ rootVec α k := fun α hα ↦ by
        have hne : k ≠ α.2 := fun h ↦ not_lt_of_ge (mem_noncompactRoots_iff.mp hα).2 (h ▸ hk)
        simp only [rootVec, hne, ↓reduceIte, sub_zero]
        omega
      simp only [a, b, Finset.sum_apply]
      exact mul_nonneg (Finset.sum_nonneg fun α hα ↦ hpos α (Finset.mem_powerset.mp hI hα))
        (Finset.sum_nonneg fun α hα ↦ hpos α (Finset.sdiff_subset hα))
    · have hneg : ∀ α ∈ noncompactRoots p q, rootVec α k ≤ 0 := fun α hα ↦ by
        have hne : k ≠ α.1 := fun h ↦ hk (h ▸ (mem_noncompactRoots_iff.mp hα).1)
        simp only [rootVec, hne, ↓reduceIte, zero_sub]
        omega
      simp only [a, b, Finset.sum_apply]
      exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun α hα ↦ hneg α (Finset.mem_powerset.mp hI hα))
        (Finset.sum_nonpos fun α hα ↦ hneg α (Finset.sdiff_subset hα))
  simp only [Pi.sub_apply]
  change (a - b) ^ 2 ≤ (twoRhoNc p q k) ^ 2
  rw [hab]
  nlinarith
/-- Every spinor weight `γ_I` of `S_spin(p, q)` satisfies `‖γ_I‖² ≤ ‖ρ_nc‖²`. -/
theorem normSq_spinor_le_rhoNc (p q : ℕ) {I : Finset (Fin (p + q) × Fin (p + q))}
    (hI : I ∈ spinorSubsets p q) :
    weightNormSq (spinorReal p q I) ≤ weightNormSq (rhoNcReal p q) := by
  unfold weightNormSq spinorReal rhoNcReal rhoField
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsq : ((twoSpinorWeight p q I k : ℝ)) ^ 2 ≤ ((twoRhoNc p q k : ℝ)) ^ 2 := by
    exact_mod_cast sq_twoSpinor_le_twoRhoNc p q hI k
  nlinarith
/-- Block-diagonal embedding `S_p × S_q ↪ S_(p + q)` of the compact Weyl group `W_K`. -/
def compactWeyl (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr w.1 w.2)).trans finSumFinEquiv
/-- Diagonal permutation action on root pairs `(i, j) ↦ (π i, π j)`. -/
def permPair {n : ℕ} (π : Equiv.Perm (Fin n)) (α : Fin n × Fin n) : Fin n × Fin n := (π α.1, π α.2)
/-- Contragredient Weyl action `(π · v)_k = v_(π⁻¹ k)` on `Fin n → R`. -/
def weylAct {n : ℕ} {R : Type*} (π : Equiv.Perm (Fin n)) (v : Fin n → R) : Fin n → R :=
  fun k ↦ v (π.symm k)
@[scoped simp] theorem weylAct_one {n : ℕ} {R : Type*} (v : Fin n → R) :
    weylAct (1 : Equiv.Perm (Fin n)) v = v := rfl
/-- Every permutation `π ∈ S_n` acts isometrically for `weightNormSq`. -/
theorem weylAct_isometry {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    weightNormSq (weylAct π v) = weightNormSq v := Equiv.sum_comp π.symm fun k ↦ v k * v k
private theorem compactWeyl_castAdd (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (a : Fin p) : compactWeyl p q w (Fin.castAdd q a) = Fin.castAdd q (w.1 a) := by
  simp only [compactWeyl, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
private theorem compactWeyl_natAdd (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    (b : Fin q) : compactWeyl p q w (Fin.natAdd p b) = Fin.natAdd p (w.2 b) := by
  simp only [compactWeyl, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
private theorem compactWeyl_symm (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    (compactWeyl p q w).symm = compactWeyl p q (w.1.symm, w.2.symm) :=
  Equiv.ext fun _ ↦ by simp only [compactWeyl, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.sumCongr_symm, Equiv.trans_apply]
/-- The compact Weyl group `W_K ≅ S_p × S_q` preserves `noncompactRoots p q`. -/
theorem mem_noncompact_permPair (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    {α : Fin (p + q) × Fin (p + q)} (hα : α ∈ noncompactRoots p q) :
    permPair (compactWeyl p q w) α ∈ noncompactRoots p q := by
  obtain ⟨hi, hj⟩ := mem_noncompactRoots_iff.mp hα
  rw [permPair, mem_noncompactRoots_iff]
  have h1 : α.1 = Fin.castAdd q ⟨α.1.1, hi⟩ := Fin.ext rfl
  have h2 : α.2 = Fin.natAdd p ⟨α.2.1 - p, Nat.sub_lt_left_of_lt_add hj α.2.2⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd, Nat.add_sub_of_le hj])
  dsimp only
  rw [h1, h2, compactWeyl_castAdd, compactWeyl_natAdd]
  exact ⟨(w.1 ⟨α.1.1, hi⟩).2, Nat.le_add_right p _⟩
private theorem weylAct_rootVec {n : ℕ} (π : Equiv.Perm (Fin n)) (α : Fin n × Fin n) :
    weylAct π (rootVec α) = rootVec (permPair π α) := by
  ext k
  unfold weylAct rootVec permPair
  simp only [Equiv.symm_apply_eq π]
private theorem weylAct_twoRhoNc (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    weylAct (compactWeyl p q w) (twoRhoNc p q) = twoRhoNc p q := by
  ext k
  unfold weylAct
  rw [compactWeyl_symm, twoRhoNc_apply, twoRhoNc_apply]
  rcases finSumFinEquiv.surjective k with ⟨a | b, rfl⟩
  · simp only [finSumFinEquiv_apply_left, compactWeyl_castAdd, Fin.val_castAdd, a.2,
      (w.1.symm a).2, ↓reduceIte]
  · simp only [finSumFinEquiv_apply_right, compactWeyl_natAdd, Fin.val_natAdd,
      not_lt.mpr (Nat.le_add_right p b.1), not_lt.mpr (Nat.le_add_right p (w.2.symm b).1),
      ↓reduceIte]
/-- `W_K`-equivariance of spinor subset weights: `w(2γ_I) = 2γ_(w(I))` on `spinorSubsets`. -/
theorem weylAct_twoSpinorWeight (p q : ℕ) (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q))
    {I : Finset (Fin (p + q) × Fin (p + q))} (hI : I ∈ spinorSubsets p q) :
    I.image (permPair (compactWeyl p q w)) ∈ spinorSubsets p q ∧
      weylAct (compactWeyl p q w) (twoSpinorWeight p q I) =
        twoSpinorWeight p q (I.image (permPair (compactWeyl p q w))) := by
  have hinj : Function.Injective (permPair (compactWeyl p q w)) := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext ((compactWeyl p q w).injective (Prod.mk.injEq _ _ _ _ ▸ h).1)
      ((compactWeyl p q w).injective (Prod.mk.injEq _ _ _ _ ▸ h).2)
  refine ⟨Finset.mem_powerset.mpr fun _ hβ ↦ ?_, funext fun k ↦ ?_⟩
  · rcases Finset.mem_image.mp hβ with ⟨α, hα, rfl⟩
    exact mem_noncompact_permPair p q w (Finset.mem_powerset.mp hI hα)
  · unfold twoSpinorWeight
    have hact_sum : weylAct (compactWeyl p q w) (∑ α ∈ I, rootVec α) k =
        (∑ β ∈ I.image (permPair (compactWeyl p q w)), rootVec β) k := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      simp only [weylAct, Finset.sum_apply]
      exact Finset.sum_congr rfl fun α _ ↦ congrFun (weylAct_rootVec (compactWeyl p q w) α) k
    have hnc := congrFun (weylAct_twoRhoNc p q w) k
    unfold weylAct at hact_sum hnc ⊢
    simp only [Pi.sub_apply, Pi.smul_apply] at hact_sum hnc ⊢
    rw [hact_sum, hnc]

/-! ### 4. Concrete Exterior-Fock Clifford Operators and `CliffordAlgebra` Realization -/

/-- Fermionic occupation-bit toggle `S ↦ S Δ {r}` on `Finset (Fin m)`. -/
def toggleBit {m : ℕ} (r : Fin m) (S : Finset (Fin m)) : Finset (Fin m) :=
  if r ∈ S then S.erase r else insert r S
@[scoped simp] theorem toggleBit_self {m : ℕ} (r : Fin m) (S : Finset (Fin m)) :
    toggleBit r (toggleBit r S) = S := by
  unfold toggleBit
  by_cases hr : r ∈ S
  · simp only [hr, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase hr]
  · simp only [hr, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hr]
private theorem mem_toggleBit_iff {m : ℕ} (r j : Fin m) (S : Finset (Fin m)) :
    j ∈ toggleBit r S ↔ (if j = r then r ∉ S else j ∈ S) := by
  unfold toggleBit
  rcases eq_or_ne j r with rfl | hjr
  · by_cases hr : j ∈ S
    · simp only [hr, ↓reduceIte, Finset.notMem_erase, not_true_eq_false]
    · simp only [hr, ↓reduceIte, Finset.mem_insert_self, not_false_eq_true]
  · by_cases hr : r ∈ S
    · simp only [hr, hjr, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, true_and]
    · simp only [hr, hjr, ↓reduceIte, Finset.mem_insert, false_or]
private theorem toggleBit_comm {m : ℕ} (r s : Fin m) (S : Finset (Fin m)) :
    toggleBit r (toggleBit s S) = toggleBit s (toggleBit r S) := by
  ext j
  rcases eq_or_ne j r with rfl | hjr
  · rcases eq_or_ne j s with rfl | hjs
    · rfl
    · simp only [mem_toggleBit_iff, hjs, ↓reduceIte]
  · rcases eq_or_ne j s with rfl | hjs
    · simp only [mem_toggleBit_iff, hjr, ↓reduceIte]
    · simp only [mem_toggleBit_iff, hjr, hjs, ↓reduceIte]
/-- Jordan–Wigner graded sign `(-1)^|{j ∈ S | j < r}|` on `Finset (Fin m)`. -/
noncomputable def jwSign {m : ℕ} (r : Fin m) (S : Finset (Fin m)) : ℂ :=
  (-1 : ℂ) ^ (S.filter fun j ↦ j < r).card
private theorem jwSign_sq {m : ℕ} (r : Fin m) (S : Finset (Fin m)) :
    jwSign r S * jwSign r S = 1 := by
  unfold jwSign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num
private theorem jwSign_toggle_of_le {m : ℕ} {r s : Fin m} (hrs : r ≤ s) (S : Finset (Fin m)) :
    jwSign r (toggleBit s S) = jwSign r S := by
  unfold jwSign
  congr 2
  ext j
  by_cases hlt : j < r
  · simp only [Finset.mem_filter, mem_toggleBit_iff, ne_of_lt (lt_of_lt_of_le hlt hrs), ↓reduceIte]
  · simp only [Finset.mem_filter, hlt, and_false]
private theorem jwSign_toggle_gt {m : ℕ} {r s : Fin m} (hrs : r < s) (S : Finset (Fin m)) :
    jwSign s (toggleBit r S) = -jwSign s S := by
  unfold jwSign
  have hfilt : (toggleBit r S).filter (fun j ↦ j < s) = toggleBit r (S.filter fun j ↦ j < s) := by
    ext j
    rcases eq_or_ne j r with rfl | hjr
    · simp only [Finset.mem_filter, mem_toggleBit_iff, ↓reduceIte, hrs, and_true]
    · simp only [Finset.mem_filter, mem_toggleBit_iff, hjr, ↓reduceIte]
  rw [hfilt]
  set T : Finset (Fin m) := S.filter fun j ↦ j < s
  unfold toggleBit
  by_cases hr : r ∈ T
  · simp only [hr, ↓reduceIte, ← Finset.card_erase_add_one hr, pow_succ]
    ring
  · simp only [hr, ↓reduceIte, Finset.card_insert_of_notMem hr, pow_succ]
    ring
private theorem jwSign_anticomm {m : ℕ} {r s : Fin m} (hrs : r ≠ s) (S : Finset (Fin m)) :
    jwSign r (toggleBit s S) * jwSign s S = -(jwSign s (toggleBit r S) * jwSign r S) := by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · rw [jwSign_toggle_of_le (le_of_lt hlt), jwSign_toggle_gt hlt]
    ring
  · exact False.elim (hrs rfl)
  · rw [jwSign_toggle_of_le (le_of_lt hgt), jwSign_toggle_gt hgt]
    ring
/-- Skew-Hermitian Clifford generator `γ_r = i(e_r ∧ · + ι_(e_r))` on `Finset (Fin m) → ℂ`. -/
noncomputable def cliffordGen {m : ℕ} (r : Fin m) :
    (Finset (Fin m) → ℂ) →ₗ[ℂ] (Finset (Fin m) → ℂ) where
  toFun ψ S := Complex.I * jwSign r S * ψ (toggleBit r S)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
/-- Pointwise canonical Clifford anticommutation relation `(γ_r γ_s + γ_s γ_r) ψ = -2 δ_{r,s} ψ`. -/
theorem cliffordGen_anticomm {m : ℕ} (r s : Fin m) (ψ : Finset (Fin m) → ℂ) (S : Finset (Fin m)) :
    cliffordGen r (cliffordGen s ψ) S + cliffordGen s (cliffordGen r ψ) S =
      (if r = s then (-2 : ℂ) else 0) * ψ S := by
  by_cases hrs : r = s
  · subst hrs
    simp only [cliffordGen, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      jwSign_toggle_of_le (le_refl r), toggleBit_self]
    linear_combination 2 * (jwSign r S * jwSign r S * ψ S) * Complex.I_mul_I -
      2 * ψ S * jwSign_sq r S
  · simp only [cliffordGen, LinearMap.coe_mk, AddHom.coe_mk, hrs, ↓reduceIte, zero_mul]
    rw [toggleBit_comm r s S]
    linear_combination (Complex.I * Complex.I * ψ (toggleBit s (toggleBit r S))) *
      jwSign_anticomm hrs S
/-- Skew-Hermitian adjointness of `cliffordGen r` on the Fock spinor space. -/
theorem hermInner_cliffordGen {m : ℕ} (r : Fin m) (φ ψ : Finset (Fin m) → ℂ) :
    ∑ S : Finset (Fin m), starRingEnd ℂ (cliffordGen r φ S) * ψ S =
      -(∑ S : Finset (Fin m), starRingEnd ℂ (φ S) * cliffordGen r ψ S) := by
  rw [← Equiv.sum_comp ⟨toggleBit r, toggleBit r, toggleBit_self r, toggleBit_self r⟩,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hconj : starRingEnd ℂ (jwSign r T) = jwSign r T := by
    unfold jwSign
    simp only [map_pow, map_neg, map_one]
  simp only [Equiv.coe_fn_mk, cliffordGen, LinearMap.coe_mk, AddHom.coe_mk,
    toggleBit_self, jwSign_toggle_of_le (le_refl r), map_mul, Complex.conj_I, hconj]
  ring
/-- Negative-definite complex quadratic form `Q(x) = -∑_r x_r²` on `ℂ^m`. -/
noncomputable def negDefQuad (m : ℕ) : QuadraticForm ℂ (Fin m → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin m ↦ (-1 : ℂ))
/-- Linear generator map `x ↦ ∑_r x_r γ_r` into endomorphisms of the Fock spinor space. -/
noncomputable def cliffordLin (m : ℕ) :
    (Fin m → ℂ) →ₗ[ℂ] Module.End ℂ (Finset (Fin m) → ℂ) :=
  ∑ r : Fin m, (LinearMap.proj r).smulRight (cliffordGen r)
/-- Clifford relation `(cliffordLin m x)² = Q(x) · 1` for `negDefQuad m`. -/
theorem cliffordLin_sq (m : ℕ) (x : Fin m → ℂ) :
    cliffordLin m x * cliffordLin m x =
      algebraMap ℂ (Module.End ℂ (Finset (Fin m) → ℂ)) (negDefQuad m x) := by
  refine LinearMap.ext fun ψ ↦ funext fun S ↦ ?_
  change cliffordLin m x (cliffordLin m x ψ) S = negDefQuad m x * ψ S
  simp only [cliffordLin, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    negDefQuad, QuadraticMap.weightedSumSquares_apply, neg_one_mul]
  set lhs : ℂ := ∑ r : Fin m, ∑ s : Fin m, x r * (x s * cliffordGen r (cliffordGen s ψ) S)
  have hswap : lhs = ∑ r : Fin m, ∑ s : Fin m, x r * (x s * cliffordGen s (cliffordGen r ψ) S) := by
    unfold lhs
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : 2 * lhs = 2 * ∑ r : Fin m, -(x r * x r) * ψ S := by
    rw [two_mul]
    nth_rw 2 [hswap]
    unfold lhs
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single r]
    · have hac := cliffordGen_anticomm r r ψ S
      simp only [↓reduceIte] at hac
      linear_combination x r * x r * hac
    · intro s _ hsr
      have hac := cliffordGen_anticomm r s ψ S
      simp only [Ne.symm hsr, ↓reduceIte, zero_mul] at hac
      linear_combination x r * x s * hac
    · exact fun hr ↦ False.elim (hr (Finset.mem_univ r))
  simp_rw [Finset.mul_sum]
  rw [← hswap, mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) h2, Finset.sum_mul]
/-- Canonical `ℂ`-algebra homomorphism from `CliffordAlgebra (negDefQuad m)` to Fock spinors. -/
noncomputable def spinorRep (m : ℕ) :
    CliffordAlgebra (negDefQuad m) →ₐ[ℂ] Module.End ℂ (Finset (Fin m) → ℂ) :=
  CliffordAlgebra.lift (negDefQuad m) ⟨cliffordLin m, cliffordLin_sq m⟩
/-- Action of `spinorRep m` on Clifford vector generators `CliffordAlgebra.ι`. -/
theorem spinorRep_iota_apply (m : ℕ) (x : Fin m → ℂ) (ψ : Finset (Fin m) → ℂ) :
    spinorRep m (CliffordAlgebra.ι (negDefQuad m) x) ψ = ∑ r : Fin m, x r • cliffordGen r ψ := by
  rw [spinorRep, CliffordAlgebra.lift_ι_apply]
  simp only [cliffordLin, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    LinearMap.smul_apply]

/-! ### 5. Algebraic Unitary Dirac Modules, Casimir Square, and Dirac Cohomology -/

/-- Finite-dimensional `K_Δ`-isotypic algebraic Dirac module over `u(p, q)` on `V ⊗ S`. -/
structure UnitaryDiracModule (p q : ℕ) where
  /-- Dimension of the truncated `(g, K)`-spinor subspace of `V ⊗ S_spin(p, q)`. -/
  totalDim : ℕ
  /-- Algebraic Dirac operator `D : V ⊗ S → V ⊗ S`. -/
  diracOp : (Fin totalDim → ℂ) →ₗ[ℂ] (Fin totalDim → ℂ)
  /-- Real Harish-Chandra infinitesimal character parameter `Λ ∈ i t* ≅ ℝ^(p + q)`. -/
  infChar : Fin (p + q) → ℝ
  /-- Doubled `K̃_Δ`-isotypic highest weight `2ν_b ∈ ℤ^(p + q)` at basis index `b`. -/
  kDeltaWeight : Fin totalDim → Fin (p + q) → ℤ
  /-- Integral `V`-component `K`-type highest weight `μ_b ∈ ℤ^(p + q)` at basis index `b`. -/
  kTypeWeight : Fin totalDim → Fin (p + q) → ℤ
  /-- Noncompact spinor subset `I_b ⊆ Φ⁺_nc(p, q)` at basis index `b`. -/
  spinSubset : Fin totalDim → Finset (Fin (p + q) × Fin (p + q))
/-- Real `K̃_Δ`-isotypic highest weight `ν_b = (1/2)(2ν_b) ∈ ℝ^(p + q)`. -/
noncomputable def nuReal {p q : ℕ} (M : UnitaryDiracModule p q) (b : Fin M.totalDim) :
    Fin (p + q) → ℝ := rhoField ℝ (M.kDeltaWeight b)
/-- `ρ_K`-shifted real `K̃_Δ`-weight `ν_b + ρ_K ∈ ℝ^(p + q)`. -/
noncomputable def nuShift {p q : ℕ} (M : UnitaryDiracModule p q) (b : Fin M.totalDim) :
    Fin (p + q) → ℝ := rhoField ℝ (M.kDeltaWeight b + twoRhoK p q)
/-- `ρ_K`-shifted real `K`-type weight `μ + ρ_K ∈ ℝ^(p + q)`. -/
noncomputable def muShift (p q : ℕ) (μ : Fin (p + q) → ℤ) : Fin (p + q) → ℝ :=
  intVecReal μ + rhoKReal p q
/-- Harish-Chandra Casimir eigenvalue `Ω_G(Λ) = ‖Λ‖² - ‖ρ_G‖²`. -/
noncomputable def casimirG (p q : ℕ) (Λ : Fin (p + q) → ℝ) : ℝ :=
  weightNormSq Λ - hermNormSq (rhoG p q)
/-- Compact Casimir eigenvalue `Ω_K(ν) = ‖ν + ρ_K‖² - ‖ρ_K‖²`. -/
noncomputable def casimirK (p q : ℕ) (ν : Fin (p + q) → ℝ) : ℝ :=
  weightNormSq (ν + rhoKReal p q) - hermNormSq (rhoK p q)
/-- Parthasarathy Casimir shift-constant cancellation identity. -/
theorem casimir_cancellation (p q : ℕ) (Λ ν : Fin (p + q) → ℝ) :
    -casimirG p q Λ + casimirK p q ν + (hermNormSq (rhoK p q) - hermNormSq (rhoG p q)) =
      weightNormSq (ν + rhoKReal p q) - weightNormSq Λ := by
  unfold casimirG casimirK
  ring
/-- Unitary algebraic Dirac predicate: Hermitian symmetry of `diracOp`, Parthasarathy's Casimir
square, spinor tensor-weight compatibility, and PRV minimal spinor partner `I = ∅`. -/
def IsUnitaryDirac {p q : ℕ} (M : UnitaryDiracModule p q) : Prop :=
  (∀ u v : Fin M.totalDim → ℂ, hermInner (M.diracOp u) v = hermInner u (M.diracOp v)) ∧
    (∀ (v : Fin M.totalDim → ℂ) (b : Fin M.totalDim), M.diracOp (M.diracOp v) b =
      ((weightNormSq (nuShift M b) - weightNormSq M.infChar : ℝ) : ℂ) * v b) ∧
    (∀ b, M.spinSubset b ∈ spinorSubsets p q ∧
      M.kDeltaWeight b = (2 : ℤ) • M.kTypeWeight b + twoSpinorWeight p q (M.spinSubset b)) ∧
    (∀ b, ∃ b', M.kTypeWeight b' = M.kTypeWeight b ∧ M.spinSubset b' = ∅)
/-- Square of the algebraic Dirac operator `D² = D ∘ₗ D`. -/
noncomputable def diracSq {p q : ℕ} (M : UnitaryDiracModule p q) :
    (Fin M.totalDim → ℂ) →ₗ[ℂ] (Fin M.totalDim → ℂ) := M.diracOp.comp M.diracOp
/-- Support condition expressing that `v` lies in the `K̃_Δ`-isotypic subspace of `twoNu`. -/
def IsIsotypicVec {p q : ℕ} (M : UnitaryDiracModule p q) (twoNu : Fin (p + q) → ℤ)
    (v : Fin M.totalDim → ℂ) : Prop :=
  ∀ b : Fin M.totalDim, v b ≠ 0 → M.kDeltaWeight b = twoNu
/-- Hermitian norm-square identity `‖D v‖² = Re⟨v, D(D v)⟩ ≥ 0` on any unitary Dirac module. -/
theorem hermNormSq_diracOp {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (v : Fin M.totalDim → ℂ) : hermNormSq (M.diracOp v) =
      (hermInner v (M.diracOp (M.diracOp v))).re ∧ 0 ≤ (hermInner v (M.diracOp (M.diracOp v))).re :=
  have heq := (hermInner_self_re (M.diracOp v)).symm.trans (congrArg Complex.re (hM.1 v _))
  ⟨heq, heq ▸ hermNormSq_nonneg (M.diracOp v)⟩
/-- Spectral Rayleigh expansion `‖D v‖² = ∑_b (‖ν_b + ρ_K‖² - ‖Λ‖²) |v_b|²`. -/
theorem hermNormSq_diracOp_eq_sum {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (v : Fin M.totalDim → ℂ) : hermNormSq (M.diracOp v) = ∑ b : Fin M.totalDim,
      (weightNormSq (nuShift M b) - weightNormSq M.infChar) * Complex.normSq (v b) := by
  rw [(hermNormSq_diracOp hM v).1]
  unfold hermInner
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hM.2.1 v b]
  have hmul : starRingEnd ℂ (v b) *
      (((weightNormSq (nuShift M b) - weightNormSq M.infChar : ℝ) : ℂ) * v b) =
    ((weightNormSq (nuShift M b) - weightNormSq M.infChar : ℝ) : ℂ) *
      (v b * starRingEnd ℂ (v b)) := by ring
  rw [hmul, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
/-- Parthasarathy's basis-index eigenvalue bound: `‖Λ‖² ≤ ‖ν_b + ρ_K‖²` at every basis index `b`. -/
theorem parthasarathy_basis_bound {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (b : Fin M.totalDim) : weightNormSq M.infChar ≤ weightNormSq (nuShift M b) := by
  let eb : Fin M.totalDim → ℂ := fun i ↦ if i = b then 1 else 0
  have hnonneg := hermNormSq_nonneg (M.diracOp eb)
  rw [hermNormSq_diracOp_eq_sum hM eb, Finset.sum_eq_single b] at hnonneg
  · simp only [eb, ↓reduceIte, map_one, mul_one] at hnonneg
    linarith
  · intro c _ hcb
    simp only [eb, hcb, ↓reduceIte, map_zero, mul_zero]
  · exact fun hb ↦ False.elim (hb (Finset.mem_univ b))
private theorem isotypic_rayleigh_eq {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    {twoNu : Fin (p + q) → ℤ} {v : Fin M.totalDim → ℂ} (hIso : IsIsotypicVec M twoNu v) :
    hermNormSq (M.diracOp v) =
      (weightNormSq (rhoField ℝ (twoNu + twoRhoK p q)) - weightNormSq M.infChar) *
        hermNormSq v := by
  rw [hermNormSq_diracOp_eq_sum hM v]
  unfold hermNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hvb : v b = 0
  · simp only [hvb, map_zero, mul_zero]
  · unfold nuShift
    rw [hIso b hvb]
/-- Parthasarathy's isotypic eigenvalue bound `‖Λ‖² ≤ ‖ν + ρ_K‖²`, with equality iff `D v = 0`. -/
theorem parthasarathy_isotypic_bound {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    {twoNu : Fin (p + q) → ℤ} {v : Fin M.totalDim → ℂ} (hv : v ≠ 0)
    (hIso : IsIsotypicVec M twoNu v) :
    weightNormSq M.infChar ≤ weightNormSq (rhoField ℝ (twoNu + twoRhoK p q)) ∧
      (M.diracOp v = 0 ↔
        weightNormSq (rhoField ℝ (twoNu + twoRhoK p q)) = weightNormSq M.infChar) := by
  have hv_ne : hermNormSq v ≠ 0 := (hermNormSq_eq_zero_iff v).not.mpr hv
  have hv_pos : 0 < hermNormSq v := lt_of_le_of_ne (hermNormSq_nonneg v) hv_ne.symm
  have hnonneg := isotypic_rayleigh_eq hM hIso ▸ hermNormSq_nonneg (M.diracOp v)
  refine ⟨by linarith [nonneg_of_mul_nonneg_left hnonneg hv_pos], ?_⟩
  rw [← hermNormSq_eq_zero_iff (M.diracOp v), isotypic_rayleigh_eq hM hIso, mul_eq_zero,
    or_iff_left hv_ne, sub_eq_zero]
/-- Harmonic kernel identity `ker D = ker D²` for any unitary Dirac module. -/
theorem ker_diracOp_eq_ker_sq {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M) :
    LinearMap.ker M.diracOp = LinearMap.ker (diracSq M) := by
  ext v
  simp only [LinearMap.mem_ker, diracSq, LinearMap.comp_apply]
  refine ⟨fun hv ↦ by rw [hv, map_zero], fun hv2 ↦ ?_⟩
  rw [← hermNormSq_eq_zero_iff, (hermNormSq_diracOp hM v).1, hv2]
  simp only [hermInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re]
/-- Pointwise harmonic spinor characterization: `D v = 0 ↔ ∀ b, v_b ≠ 0 → ‖ν_b + ρ_K‖² = ‖Λ‖²`. -/
theorem harmonic_mem_ker_iff {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (v : Fin M.totalDim → ℂ) : v ∈ LinearMap.ker M.diracOp ↔
      ∀ b : Fin M.totalDim, v b ≠ 0 → weightNormSq (nuShift M b) = weightNormSq M.infChar := by
  rw [LinearMap.mem_ker, ← hermNormSq_eq_zero_iff (M.diracOp v), hermNormSq_diracOp_eq_sum hM v,
    Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg
      (by linarith [parthasarathy_basis_bound hM b]) (Complex.normSq_nonneg (v b))]
  simp only [Finset.mem_univ, mul_eq_zero, Complex.normSq_eq_zero, sub_eq_zero, forall_true_left]
  exact ⟨fun h b hvb ↦ (h b).resolve_right hvb,
    fun h b ↦ if hvb : v b = 0 then Or.inr hvb else Or.inl (h b hvb)⟩
/-- Boundary submodule `(range D ⊓ ker D)` pulled back to `ker D`. -/
def diracBoundSub {p q : ℕ} (M : UnitaryDiracModule p q) :
    Submodule ℂ (LinearMap.ker M.diracOp) :=
  (LinearMap.range M.diracOp ⊓ LinearMap.ker M.diracOp).comap (LinearMap.ker M.diracOp).subtype
/-- Vogan's Dirac cohomology `H_D(M) = ker D ⧸ (im D ∩ ker D)`. -/
def diracCohomology {p q : ℕ} (M : UnitaryDiracModule p q) :=
  LinearMap.ker M.diracOp ⧸ diracBoundSub M
/-- Additive group structure on `diracCohomology M`. -/
noncomputable instance instGroupCohom {p q : ℕ} (M : UnitaryDiracModule p q) :
    AddCommGroup (diracCohomology M) := Submodule.Quotient.addCommGroup (diracBoundSub M)
/-- Complex vector-space structure on `diracCohomology M`. -/
noncomputable instance instModuleCohom {p q : ℕ} (M : UnitaryDiracModule p q) :
    Module ℂ (diracCohomology M) := Submodule.Quotient.module (diracBoundSub M)
/-- On any unitary Dirac module, `range D ⊓ ker D = ⊥`. -/
theorem range_inf_ker_eq_bot {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M) :
    LinearMap.range M.diracOp ⊓ LinearMap.ker M.diracOp = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨⟨u, rfl⟩, hw⟩
  have hu2 : u ∈ LinearMap.ker (diracSq M) := hw
  rw [← ker_diracOp_eq_ker_sq hM, LinearMap.mem_ker] at hu2
  exact (Submodule.mem_bot ℂ).mpr hu2
/-- On any unitary Dirac module, `diracBoundSub M = ⊥`. -/
theorem diracBoundSub_eq_bot {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M) :
    diracBoundSub M = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ (Submodule.mem_bot ℂ).mpr
    (Subtype.ext ((Submodule.mem_bot ℂ).mp (range_inf_ker_eq_bot hM ▸ hx)))
/-- Harmonic Hodge decomposition of Dirac cohomology (`ker D ≃ₗ[ℂ] H_D(M)`) for unitary modules. -/
noncomputable def harmonicEquiv {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M) :
    LinearMap.ker M.diracOp ≃ₗ[ℂ] diracCohomology M :=
  (Submodule.quotEquivOfEqBot (diracBoundSub M) (diracBoundSub_eq_bot hM)).symm
/-- Unitary specialization of Vogan's conjecture: every nonzero Dirac cohomology class `c ≠ 0`
pins `‖Λ‖² = ‖ν_b + ρ_K‖²` on some `K̃_Δ`-component `b`. -/
theorem vogan_harmonic_infChar {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (c : diracCohomology M) (hc : c ≠ 0) : ∃ b : Fin M.totalDim,
      ((harmonicEquiv hM).symm c : Fin M.totalDim → ℂ) b ≠ 0 ∧
        weightNormSq M.infChar = weightNormSq (nuShift M b) := by
  set u : LinearMap.ker M.diracOp := (harmonicEquiv hM).symm c
  have hex : ∃ b : Fin M.totalDim, (u : Fin M.totalDim → ℂ) b ≠ 0 := by
    by_contra hall
    push Not at hall
    have hu0 : u = 0 := Subtype.ext (funext hall)
    exact hc ((harmonicEquiv hM).symm_apply_eq.mp hu0 ▸ map_zero _)
  rcases hex with ⟨b, hb⟩
  exact ⟨b, hb, ((harmonic_mem_ker_iff hM u.1).mp u.2 b hb).symm⟩

/-! ### 6. PRV Weyl-Orbit Bound, Parthasarathy's Dirac Inequality, and Blattner Equality -/

/-- Compact dominance of an integral weight `μ ∈ ℤ^(p + q)` with respect to `Φ⁺_c(p, q)`. -/
def IsKDominant (p q : ℕ) (μ : Fin (p + q) → ℤ) : Prop :=
  ∀ α ∈ compactRoots p q, μ α.2 ≤ μ α.1
/-- Noncompact spinor defect vector `δ_I = ρ_nc - ∑_{α ∈ I} α = -γ_I ∈ ℝ^(p + q)`. -/
noncomputable def ncDefect (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) :
    Fin (p + q) → ℝ := -spinorReal p q I
/-- PRV pairing condition between a `K`-dominant integral weight `μ` and a spinor subset `I`. -/
def IsPrvPaired (p q : ℕ) (μ : Fin (p + q) → ℤ)
    (I : Finset (Fin (p + q) × Fin (p + q))) : Prop :=
  IsKDominant p q μ ∧ I ∈ spinorSubsets p q ∧
    (∀ α ∈ compactRoots p q, ncDefect p q I α.1 ≤ ncDefect p q I α.2) ∧
    weightNormSq (ncDefect p q I) ≤ 2 * weightInner (muShift p q μ) (ncDefect p q I)
private theorem strict_dom_muShift {p q : ℕ} {μ : Fin (p + q) → ℤ} (hDom : IsKDominant p q μ)
    {α : Fin (p + q) × Fin (p + q)} (hα : α ∈ compactRoots p q) :
    muShift p q μ α.2 < muShift p q μ α.1 := by
  have hμ : (μ α.2 : ℝ) ≤ (μ α.1 : ℝ) := by exact_mod_cast hDom α hα
  rw [mem_compactRoots_iff] at hα
  unfold muShift intVecReal rhoKReal rhoField
  simp only [Pi.add_apply]
  have hlt : α.1.1 < α.2.1 := hα.1
  have hrho : (twoRhoK p q α.2 : ℝ) < (twoRhoK p q α.1 : ℝ) := by
    exact_mod_cast (show twoRhoK p q α.2 < twoRhoK p q α.1 by
      rw [twoRhoK_apply, twoRhoK_apply]
      omega)
  nlinarith
private theorem antivary_of_strict_anti {ι : Type*} [LinearOrder ι] {f g : ι → ℝ}
    (hf : ∀ ⦃i j : ι⦄, i < j → f j < f i) (hg : ∀ ⦃i j : ι⦄, i < j → g i ≤ g j) :
    Antivary f g := fun i j hgj ↦ by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact le_of_lt (hf hij)
  · exact False.elim (lt_irrefl _ hgj)
  · exact False.elim (not_le_of_gt hgj (hg hji))
private theorem weyl_antivary_inner_le {p q : ℕ} {μ : Fin (p + q) → ℤ} {δ : Fin (p + q) → ℝ}
    (hDom : IsKDominant p q μ) (hAnti : ∀ α ∈ compactRoots p q, δ α.1 ≤ δ α.2)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    weightInner (muShift p q μ) δ ≤
      weightInner (weylAct (compactWeyl p q w) (muShift p q μ)) δ := by
  have hsplit (f : Fin (p + q) → ℝ) : (∑ k : Fin (p + q), f k) =
      (∑ a : Fin p, f (Fin.castAdd q a)) + (∑ b : Fin q, f (Fin.natAdd p b)) := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    rfl
  unfold weightInner
  rw [hsplit, hsplit]
  have hc₁ {a₁ a₂ : Fin p} (h : a₁ < a₂) :
      (Fin.castAdd q a₁, Fin.castAdd q a₂) ∈ compactRoots p q :=
    mem_compactRoots_iff.mpr ⟨show Fin.castAdd q a₁ < Fin.castAdd q a₂ from h, Or.inl a₂.2⟩
  have hc₂ {b₁ b₂ : Fin q} (h : b₁ < b₂) :
      (Fin.natAdd p b₁, Fin.natAdd p b₂) ∈ compactRoots p q :=
    mem_compactRoots_iff.mpr ⟨Nat.add_lt_add_left h p, Or.inr (Nat.le_add_right p b₁.1)⟩
  have hle₁ := (@antivary_of_strict_anti (Fin p) _
    (fun a ↦ muShift p q μ (Fin.castAdd q a)) (fun a ↦ δ (Fin.castAdd q a))
    (fun _ _ h ↦ strict_dom_muShift hDom (hc₁ h))
    (fun _ _ h ↦ hAnti _ (hc₁ h))).sum_smul_le_sum_comp_perm_smul (σ := w.1.symm)
  have hle₂ := (@antivary_of_strict_anti (Fin q) _
    (fun b ↦ muShift p q μ (Fin.natAdd p b)) (fun b ↦ δ (Fin.natAdd p b))
    (fun _ _ h ↦ strict_dom_muShift hDom (hc₂ h))
    (fun _ _ h ↦ hAnti _ (hc₂ h))).sum_smul_le_sum_comp_perm_smul (σ := w.2.symm)
  simp only [smul_eq_mul] at hle₁ hle₂
  simp_rw [weylAct, compactWeyl_symm, compactWeyl_castAdd, compactWeyl_natAdd]
  exact add_le_add hle₁ hle₂
/-- **PRV / Weyl-Orbit Weight Inequality** on `ℝ^(p + q)`: for any PRV-paired `(μ, I)` and any
`w ∈ W_K`, `‖w(μ + ρ_K) - (ρ_nc - ∑_{α ∈ I} α)‖² ≤ ‖μ + ρ_K‖²`. -/
theorem prv_weyl_orbit_bound {p q : ℕ} {μ : Fin (p + q) → ℤ}
    {I : Finset (Fin (p + q) × Fin (p + q))} (hPrv : IsPrvPaired p q μ I)
    (w : Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    weightNormSq (weylAct (compactWeyl p q w) (muShift p q μ) - ncDefect p q I) ≤
      weightNormSq (muShift p q μ) := by
  rw [weightNormSq_sub, weylAct_isometry]
  linarith [weyl_antivary_inner_le hPrv.1 hPrv.2.2.1 w, hPrv.2.2.2]
/-- **Universal Shifted Dirac Inequality**: in every unitary Dirac module `M`, every occurring
`K`-type `μ_b` satisfies `‖Λ‖² ≤ ‖μ_b + ρ_K - ρ_nc‖²`. -/
theorem shifted_dirac_inequality {p q : ℕ} {M : UnitaryDiracModule p q} (hM : IsUnitaryDirac M)
    (b : Fin M.totalDim) :
    weightNormSq M.infChar ≤ weightNormSq (muShift p q (M.kTypeWeight b) - rhoNcReal p q) := by
  rcases hM.2.2.2 b with ⟨b', hb'_mu, hb'_empty⟩
  have hshift : nuShift M b' = muShift p q (M.kTypeWeight b) - rhoNcReal p q := funext fun k ↦ by
    have hkd := (hM.2.2.1 b').2
    rw [hb'_mu, hb'_empty, twoSpinorWeight_empty] at hkd
    simp only [nuShift, muShift, intVecReal, rhoKReal, rhoNcReal, rhoField, hkd, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg]
    ring
  exact hshift ▸ parthasarathy_basis_bound hM b'
/-- Blattner minimal `K`-type parameter `μ_Bl = Λ + ρ_nc - ρ_K ∈ ℝ^(p + q)`. -/
noncomputable def blattnerParam (p q : ℕ) (Λ : Fin (p + q) → ℝ) : Fin (p + q) → ℝ :=
  (Λ + rhoNcReal p q) - rhoKReal p q
/-- Regular Harish-Chandra parameter predicate: `⟨Λ, α⟩ > 0` on `Φ⁺_c` and `Φ⁺_nc`. -/
def IsRegularChar (p q : ℕ) (Λ : Fin (p + q) → ℝ) : Prop :=
  (∀ α ∈ compactRoots p q, Λ α.2 < Λ α.1) ∧ (∀ α ∈ noncompactRoots p q, Λ α.2 < Λ α.1)
/-- Blattner-cone condition placing every occurring `K`-type `μ_b` above `blattnerParam`. -/
def IsBlattnerCone (p q : ℕ) (M : UnitaryDiracModule p q) : Prop :=
  ∀ b : Fin M.totalDim, ∃ c : Fin (p + q) × Fin (p + q) → ℕ, intVecReal (M.kTypeWeight b) =
    blattnerParam p q M.infChar + ∑ α ∈ noncompactRoots p q, (c α : ℝ) • intVecReal (rootVec α)
private theorem inner_rootVec_eq {n : ℕ} (Λ : Fin n → ℝ) (α : Fin n × Fin n) :
    weightInner Λ (intVecReal (rootVec α)) = Λ α.1 - Λ α.2 := by
  unfold weightInner intVecReal rootVec
  have hmul (m : Fin n) : ∑ i : Fin n, Λ i * (((if i = m then 1 else 0) : ℤ) : ℝ) = Λ m := by
    simpa only [mul_comm] using sum_delta_mul m Λ
  simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib, hmul]
private theorem inner_sum_rootVec {n : ℕ} (v : Fin n → ℝ) (s : Finset (Fin n × Fin n))
    (g : Fin n × Fin n → ℝ) :
    weightInner v (∑ α ∈ s, g α • intVecReal (rootVec α)) = ∑ α ∈ s, g α * (v α.1 - v α.2) := by
  have h1 : weightInner v (∑ α ∈ s, g α • intVecReal (rootVec α)) =
      ∑ α ∈ s, g α * weightInner v (intVecReal (rootVec α)) := by
    unfold weightInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [inner_rootVec_eq]
private theorem inner_infChar_rhoNc_nonneg {p q : ℕ} {Λ : Fin (p + q) → ℝ}
    (hReg : IsRegularChar p q Λ) : 0 ≤ weightInner Λ (rhoNcReal p q) := by
  have hrw : rhoNcReal p q = ∑ α ∈ noncompactRoots p q, (2 : ℝ)⁻¹ • intVecReal (rootVec α) :=
    funext fun _ ↦ by simp only [rhoNcReal, rhoField, twoRhoNc, intVecReal, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Int.cast_sum, Finset.mul_sum]
  rw [hrw, inner_sum_rootVec]
  exact Finset.sum_nonneg fun α hα ↦ mul_nonneg (by norm_num) (by linarith [hReg.2 α hα])
/-- Exact Blattner equality `‖μ_Bl + ρ_K - ρ_nc‖² = ‖Λ‖²`. -/
theorem blattner_norm_eq (p q : ℕ) (Λ : Fin (p + q) → ℝ) :
    weightNormSq ((blattnerParam p q Λ + rhoKReal p q) - rhoNcReal p q) = weightNormSq Λ :=
  congrArg weightNormSq (funext fun _ ↦ by
    simp only [blattnerParam, Pi.add_apply, Pi.sub_apply]
    ring)
private theorem weightInner_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℝ) :
    weightInner (u₁ + u₂) v = weightInner u₁ v + weightInner u₂ v := by
  unfold weightInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
private theorem weightInner_comm {n : ℕ} (u v : Fin n → ℝ) : weightInner u v = weightInner v u :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- **Parthasarathy's Dirac Inequality** (`‖μ_b + ρ_K‖² ≥ ‖Λ‖² + ‖ρ_nc‖² ≥ ‖Λ‖²`) for any
unitary Dirac module with regular Harish-Chandra parameter in the Blattner cone. -/
theorem parthasarathy_dirac_ineq {p q : ℕ} {M : UnitaryDiracModule p q}
    (hM : IsUnitaryDirac M) (hReg : IsRegularChar p q M.infChar) (hCone : IsBlattnerCone p q M)
    (b : Fin M.totalDim) :
    weightNormSq M.infChar + weightNormSq (rhoNcReal p q) ≤
      weightNormSq (muShift p q (M.kTypeWeight b)) ∧
    weightNormSq M.infChar ≤ weightNormSq (muShift p q (M.kTypeWeight b)) := by
  have hshift := shifted_dirac_inequality hM b
  set η : Fin (p + q) → ℝ := muShift p q (M.kTypeWeight b) - rhoNcReal p q
  have hdecomp : muShift p q (M.kTypeWeight b) = η + rhoNcReal p q :=
    funext fun _ ↦ (sub_add_cancel _ _).symm
  rcases hCone b with ⟨c, hc⟩
  have hη_eq : η = M.infChar + ∑ α ∈ noncompactRoots p q, (c α : ℝ) • intVecReal (rootVec α) :=
    funext fun k ↦ by
      have hck := congrFun hc k
      simp only [η, muShift, blattnerParam, Pi.sub_apply, Pi.add_apply] at hck ⊢
      linarith
  have hinner_nonneg : 0 ≤ weightInner η (rhoNcReal p q) := by
    rw [hη_eq, weightInner_add_left]
    nth_rw 2 [weightInner_comm]
    rw [inner_sum_rootVec]
    refine add_nonneg (inner_infChar_rhoNc_nonneg hReg) (Finset.sum_nonneg fun α hα ↦ ?_)
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    have hnc := mem_noncompactRoots_iff.mp hα
    unfold rhoNcReal rhoField
    rw [twoRhoNc_apply, twoRhoNc_apply]
    simp only [hnc.1, not_lt.mpr hnc.2, ↓reduceIte, Int.cast_natCast, Int.cast_neg]
    have hpq : (0 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by positivity
    linarith
  have hstrong : weightNormSq M.infChar + weightNormSq (rhoNcReal p q) ≤
      weightNormSq (muShift p q (M.kTypeWeight b)) := by
    rw [hdecomp, weightNormSq_add]
    linarith
  exact ⟨hstrong, le_trans (le_add_of_nonneg_right (weightNormSq_nonneg _)) hstrong⟩
/-- **Blattner Minimal K-Type Kernel Pinning**: in any unitary Dirac module with regular
Harish-Chandra parameter in the Blattner cone, every harmonic spinor `v ∈ ker D` is supported
purely on `μ_b = μ_Bl` and `I_b = ∅`. -/
theorem ker_pinned_to_blattner {p q : ℕ} {M : UnitaryDiracModule p q}
    (hM : IsUnitaryDirac M) (hReg : IsRegularChar p q M.infChar) (hCone : IsBlattnerCone p q M)
    {v : Fin M.totalDim → ℂ} (hv : v ∈ LinearMap.ker M.diracOp)
    {b : Fin M.totalDim} (hvb : v b ≠ 0) :
    intVecReal (M.kTypeWeight b) = blattnerParam p q M.infChar ∧ M.spinSubset b = ∅ := by
  have heq_norm := (harmonic_mem_ker_iff hM v).mp hv b hvb
  rcases hCone b with ⟨c, hc⟩
  obtain ⟨hI_mem, hkd⟩ := hM.2.2.1 b
  set β : Fin (p + q) → ℝ := (∑ α ∈ noncompactRoots p q, (c α : ℝ) • intVecReal (rootVec α)) +
      (∑ α ∈ M.spinSubset b, (1 : ℝ) • intVecReal (rootVec α))
  have hnu_eq : nuShift M b = M.infChar + β := funext fun k ↦ by
    have hck := congrFun hc k
    simp only [nuShift, rhoField, hkd, twoSpinorWeight, blattnerParam, rhoNcReal, rhoKReal,
      intVecReal, β, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      one_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum] at hck ⊢
    linarith
  have hI_sub : M.spinSubset b ⊆ noncompactRoots p q := Finset.mem_powerset.mp hI_mem
  have hs1_nn : 0 ≤ ∑ α ∈ noncompactRoots p q, (c α : ℝ) * (M.infChar α.1 - M.infChar α.2) :=
    Finset.sum_nonneg fun α hα ↦ mul_nonneg (Nat.cast_nonneg _) (by linarith [hReg.2 α hα])
  have hs2_nn : 0 ≤ ∑ α ∈ M.spinSubset b, (1 : ℝ) * (M.infChar α.1 - M.infChar α.2) :=
    Finset.sum_nonneg fun α hα ↦ by linarith [hReg.2 α (hI_sub hα)]
  rw [hnu_eq, weightNormSq_add, weightInner_comm M.infChar β, weightInner_add_left,
    weightInner_comm _ M.infChar, weightInner_comm _ M.infChar, inner_sum_rootVec,
    inner_sum_rootVec] at heq_norm
  have hnb := weightNormSq_nonneg β
  have hs1_zero : ∑ α ∈ noncompactRoots p q, (c α : ℝ) * (M.infChar α.1 - M.infChar α.2) = 0 := by
    linarith
  have hs2_zero : ∑ α ∈ M.spinSubset b, (1 : ℝ) * (M.infChar α.1 - M.infChar α.2) = 0 := by
    linarith
  have hc_zero : ∀ α ∈ noncompactRoots p q, c α = 0 := fun α hα ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α hα ↦
      mul_nonneg (Nat.cast_nonneg (c α)) (by linarith [hReg.2 α hα])).mp hs1_zero α hα
    exact_mod_cast (mul_eq_zero.mp hall).resolve_right (by linarith [hReg.2 α hα])
  have hI_empty : M.spinSubset b = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨α₀, hα₀⟩
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α hα ↦
      (by linarith [hReg.2 α (hI_sub hα)] : 0 ≤ (1 : ℝ) * (M.infChar α.1 - M.infChar α.2))).mp
      hs2_zero α₀ hα₀
    linarith [hReg.2 α₀ (hI_sub hα₀)]
  refine ⟨?_, hI_empty⟩
  rw [hc, Finset.sum_eq_zero fun α hα ↦ by rw [hc_zero α hα, Nat.cast_zero, zero_smul], add_zero]

/-! ### 7. Closed Ground Realizations (`U(1, 1)` & `U(2, 1)`) and Sharpness Counterexamples -/

/-- Gaussian-integer coupling operator `(coupleOp π reC imC v)_i = (reC_i + i imC_i) v_{π(i)}`. -/
noncomputable def coupleOp {n : ℕ} (partner : Equiv.Perm (Fin n)) (reC imC : Fin n → ℤ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := ((reC i : ℂ) + (imC i : ℂ) * Complex.I) * v (partner i)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
private theorem coupleOp_herm {n : ℕ} {π : Equiv.Perm (Fin n)} {reC imC : Fin n → ℤ}
    (hInv : ∀ i, π (π i) = i) (hSym : ∀ i, reC (π i) = reC i ∧ imC (π i) = -imC i)
    (u v : Fin n → ℂ) :
    hermInner (coupleOp π reC imC u) v = hermInner u (coupleOp π reC imC v) := by
  unfold hermInner coupleOp
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hInv j, map_mul, map_add, map_neg, map_intCast,
    Complex.conj_I, (hSym j).1, (hSym j).2, Int.cast_neg]
  ring
private theorem coupleOp_skew {n : ℕ} {π : Equiv.Perm (Fin n)} {reC imC : Fin n → ℤ}
    (hInv : ∀ i, π (π i) = i) (hSkew : ∀ i, reC (π i) = -reC i ∧ imC (π i) = imC i)
    (u v : Fin n → ℂ) :
    hermInner (coupleOp π reC imC u) v = -hermInner u (coupleOp π reC imC v) := by
  unfold hermInner coupleOp
  rw [← Equiv.sum_comp π, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [LinearMap.coe_mk, AddHom.coe_mk, hInv j, map_mul, map_add, map_neg, map_intCast,
    Complex.conj_I, (hSkew j).1, (hSkew j).2, Int.cast_neg]
  ring
private theorem coupleOp_sq_herm {n : ℕ} {π : Equiv.Perm (Fin n)} {reC imC : Fin n → ℤ}
    (hInv : ∀ i, π (π i) = i) (hSym : ∀ i, reC (π i) = reC i ∧ imC (π i) = -imC i)
    (v : Fin n → ℂ) (b : Fin n) :
    coupleOp π reC imC (coupleOp π reC imC v) b = ((reC b ^ 2 + imC b ^ 2 : ℤ) : ℂ) * v b := by
  simp only [coupleOp, LinearMap.coe_mk, AddHom.coe_mk, hInv b, (hSym b).1, (hSym b).2,
    Int.cast_neg, Int.cast_add, Int.cast_pow]
  linear_combination -((imC b : ℂ) ^ 2 * v b) * Complex.I_mul_I
private theorem rhoField_normSq_diff {n : ℕ} (u v : Fin n → ℤ) (qNum : ℤ)
    (hq : (∑ i : Fin n, u i ^ 2) - (∑ i : Fin n, v i ^ 2) = qNum) :
    weightNormSq (rhoField ℝ u) - weightNormSq (rhoField ℝ v) = (4 : ℝ)⁻¹ * (qNum : ℝ) := by
  have hcast : ((∑ i, u i ^ 2 : ℤ) : ℝ) - ((∑ i, v i ^ 2 : ℤ) : ℝ) = (qNum : ℝ) := by
    exact_mod_cast hq
  have heq (w : Fin n → ℤ) :
      weightNormSq (rhoField ℝ w) = (4 : ℝ)⁻¹ * ((∑ i, w i ^ 2 : ℤ) : ℝ) := by
    unfold weightNormSq rhoField
    simp only [Int.cast_sum, Int.cast_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq u, heq v]
  linarith
private theorem intVecReal_eq_rhoField {n : ℕ} (w : Fin n → ℤ) :
    intVecReal w = rhoField ℝ ((2 : ℤ) • w) := funext fun _ ↦ by
  simp only [intVecReal, rhoField, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  ring
private theorem muShift_eq_rhoField (p q : ℕ) (μ : Fin (p + q) → ℤ) :
    muShift p q μ = rhoField ℝ ((2 : ℤ) • μ + twoRhoK p q) := funext fun _ ↦ by
  simp only [muShift, intVecReal, rhoKReal, rhoField, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  ring
/-- Closed Blattner minimal `K`-type weight `(1, -1)` of `U(1, 1)` at `Λ = (1/2, -1/2)`. -/
def u11Mu : Fin (1 + 1) → ℤ := ![1, -1]
/-- Closed Blattner minimal `K`-type weight `(2, 1, -3)` of `U(2, 1)` at `Λ = (2, 0, -2)`. -/
def u21Mu : Fin (2 + 1) → ℤ := ![2, 1, -3]
/-- Closed lowest spinor subset `∅ ⊆ Φ⁺_nc(1, 1)`. -/
def u11SpinSet : Finset (Fin (1 + 1) × Fin (1 + 1)) := ∅
/-- Closed lowest spinor subset `∅ ⊆ Φ⁺_nc(2, 1)`. -/
def u21SpinSet : Finset (Fin (2 + 1) × Fin (2 + 1)) := ∅
/-- Closed regular Harish-Chandra parameter `(1/2, -1/2)` for `U(1, 1)`. -/
noncomputable def u11InfChar : Fin (1 + 1) → ℝ := rhoField ℝ ![1, -1]
/-- Closed regular Harish-Chandra parameter `(2, 0, -2)` for `U(2, 1)`. -/
noncomputable def u21InfChar : Fin (2 + 1) → ℝ := rhoField ℝ ![4, 0, -4]
/-- Concrete `3`-dimensional unitary Dirac realization on `U(1, 1)` (`p = 1, q = 1`). -/
noncomputable def u11Dirac : UnitaryDiracModule 1 1 where
  totalDim := 3
  diracOp := coupleOp (Equiv.swap 1 2) (fun b ↦ match b.1 with | 0 => 0 | _ => 2) (fun _ ↦ 0)
  infChar := u11InfChar
  kDeltaWeight := fun b ↦ match b.1 with | 0 => ![1, -1] | _ => ![3, -3]
  kTypeWeight := fun b ↦ match b.1 with | 2 => ![2, -2] | _ => ![1, -1]
  spinSubset := fun b ↦ match b.1 with | 1 => {(0, 1)} | _ => ∅
/-- Concrete `6`-dimensional unitary Dirac realization on `U(2, 1)` (`p = 2, q = 1`). -/
noncomputable def u21Dirac : UnitaryDiracModule 2 1 where
  totalDim := 6
  diracOp := coupleOp ((Equiv.swap 2 3).trans (Equiv.swap 4 5))
    (fun b ↦ match b.1 with | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | _ => 0)
    (fun b ↦ match b.1 with | 2 => -3 | 3 => 3 | 4 => -3 | 5 => 3 | _ => 0)
  infChar := u21InfChar
  kDeltaWeight := fun b ↦ match b.1 with
    | 0 => ![3, 1, -4] | 1 => ![3, 1, -4] | 2 => ![5, 1, -6] | 3 => ![5, 1, -6] | _ => ![5, 3, -8]
  kTypeWeight := fun b ↦ match b.1 with | 3 => ![3, 1, -4] | 5 => ![3, 2, -5] | _ => ![2, 1, -3]
  spinSubset := fun b ↦ match b.1 with | 2 => {(0, 2)} | 4 => {(0, 2), (1, 2)} | _ => ∅
/-- Closed excited `K̃_Δ`-weight `(3, -3)` of `u11Dirac`. -/
def u11TwoNu : Fin (1 + 1) → ℤ := ![3, -3]
/-- Closed excited `K̃_Δ`-weight `(5, 1, -6)` of `u21Dirac`. -/
def u21TwoNu : Fin (2 + 1) → ℤ := ![5, 1, -6]
/-- Closed nonzero excited isotypic spinor vector on `u11Dirac`. -/
noncomputable def u11ExcVec : Fin u11Dirac.totalDim → ℂ := ![0, 1, 1]
/-- Closed nonzero excited isotypic spinor vector on `u21Dirac`. -/
noncomputable def u21ExcVec : Fin u21Dirac.totalDim → ℂ := ![0, 0, 1, 1, 0, 0]
private theorem mk_unitary_couple {p q : ℕ} {M : UnitaryDiracModule p q}
    {π : Equiv.Perm (Fin M.totalDim)} {reC imC : Fin M.totalDim → ℤ} {twoLam : Fin (p + q) → ℤ}
    (hOp : M.diracOp = coupleOp π reC imC) (hLam : M.infChar = rhoField ℝ twoLam)
    (hInv : ∀ i, π (π i) = i) (hSym : ∀ i, reC (π i) = reC i ∧ imC (π i) = -imC i)
    (hSq : ∀ b, (∑ i, (M.kDeltaWeight b + twoRhoK p q) i ^ 2) - (∑ i, twoLam i ^ 2) =
      4 * (reC b ^ 2 + imC b ^ 2))
    (hSub : ∀ b, M.spinSubset b ∈ spinorSubsets p q)
    (hWt : ∀ b k, M.kDeltaWeight b k =
      ((2 : ℤ) • M.kTypeWeight b + twoSpinorWeight p q (M.spinSubset b)) k)
    (hMin : ∀ b, ∃ b', M.kTypeWeight b' = M.kTypeWeight b ∧ M.spinSubset b' = ∅) :
    IsUnitaryDirac M := by
  refine ⟨fun u v ↦ hOp ▸ coupleOp_herm hInv hSym u v, fun v b ↦ ?_,
    fun b ↦ ⟨hSub b, funext (hWt b)⟩, hMin⟩
  have hnorm : weightNormSq (nuShift M b) - weightNormSq M.infChar =
      ((reC b ^ 2 + imC b ^ 2 : ℤ) : ℝ) := by
    unfold nuShift
    rw [hLam]
    have hd := rhoField_normSq_diff (M.kDeltaWeight b + twoRhoK p q) twoLam
      (4 * (reC b ^ 2 + imC b ^ 2)) (hSq b)
    rw [Int.cast_mul, Int.cast_ofNat] at hd
    linarith
  rw [hOp, coupleOp_sq_herm hInv hSym v b, hnorm, Complex.ofReal_intCast]
/-- Positive ground producer conjunction verifying `IsUnitaryDirac` on `U(1, 1)` and `U(2, 1)`. -/
theorem isValid_ground_dirac : IsUnitaryDirac u11Dirac ∧ IsUnitaryDirac u21Dirac := by
  let re11 : Fin 3 → ℤ := fun b ↦ match b.1 with | 0 => 0 | _ => 2
  let kd11 : Fin 3 → Fin (1 + 1) → ℤ := fun b ↦ match b.1 with | 0 => ![1, -1] | _ => ![3, -3]
  let kt11 : Fin 3 → Fin (1 + 1) → ℤ := fun b ↦ match b.1 with | 2 => ![2, -2] | _ => ![1, -1]
  let ss11 : Fin 3 → Finset (Fin (1 + 1) × Fin (1 + 1)) :=
    fun b ↦ match b.1 with | 1 => {(0, 1)} | _ => ∅
  let re21 : Fin 6 → ℤ := fun b ↦ match b.1 with | 2 => 1 | 3 => 1 | 4 => 3 | 5 => 3 | _ => 0
  let im21 : Fin 6 → ℤ := fun b ↦ match b.1 with | 2 => -3 | 3 => 3 | 4 => -3 | 5 => 3 | _ => 0
  let kd21 : Fin 6 → Fin (2 + 1) → ℤ := fun b ↦ match b.1 with
    | 0 => ![3, 1, -4] | 1 => ![3, 1, -4] | 2 => ![5, 1, -6] | 3 => ![5, 1, -6] | _ => ![5, 3, -8]
  let kt21 : Fin 6 → Fin (2 + 1) → ℤ := fun b ↦
    match b.1 with | 3 => ![3, 1, -4] | 5 => ![3, 2, -5] | _ => ![2, 1, -3]
  let ss21 : Fin 6 → Finset (Fin (2 + 1) × Fin (2 + 1)) := fun b ↦
    match b.1 with | 2 => {(0, 2)} | 4 => {(0, 2), (1, 2)} | _ => ∅
  have hsq11 : ∀ b : Fin 3, (∑ i, (kd11 b + twoRhoK 1 1) i ^ 2) -
      (∑ i, (![1, -1] : Fin (1 + 1) → ℤ) i ^ 2) = 4 * (re11 b ^ 2 + (0 : ℤ) ^ 2) := by decide
  have hsub11 : ∀ b : Fin 3, ss11 b ∈ spinorSubsets 1 1 := by decide
  have hwt11 : ∀ (b : Fin 3) (k : Fin (1 + 1)),
      kd11 b k = ((2 : ℤ) • kt11 b + twoSpinorWeight 1 1 (ss11 b)) k := by decide
  have hmin11 : ∀ b : Fin 3, ∃ b' : Fin 3, kt11 b' = kt11 b ∧ ss11 b' = ∅ := by decide
  have hsq21 : ∀ b : Fin 6, (∑ i, (kd21 b + twoRhoK 2 1) i ^ 2) -
      (∑ i, (![4, 0, -4] : Fin (2 + 1) → ℤ) i ^ 2) = 4 * (re21 b ^ 2 + im21 b ^ 2) := by decide
  have hsub21 : ∀ b : Fin 6, ss21 b ∈ spinorSubsets 2 1 := by decide
  have hwt21 : ∀ (b : Fin 6) (k : Fin (2 + 1)),
      kd21 b k = ((2 : ℤ) • kt21 b + twoSpinorWeight 2 1 (ss21 b)) k := by decide
  have hmin21 : ∀ b : Fin 6, ∃ b' : Fin 6, kt21 b' = kt21 b ∧ ss21 b' = ∅ := by decide
  exact ⟨mk_unitary_couple rfl rfl (by decide) (by decide) hsq11 hsub11 hwt11 hmin11,
    mk_unitary_couple rfl rfl (by decide) (by decide) hsq21 hsub21 hwt21 hmin21⟩
/-- Positive ground producer conjunction for `IsKDominant`. -/
theorem isKDominant_ground : IsKDominant 1 1 u11Mu ∧ IsKDominant 2 1 u21Mu := by
  unfold IsKDominant
  decide
private theorem rhoField_le_iff {n : ℕ} (u v : Fin n → ℤ) (i j : Fin n) (h : u i ≤ v j) :
    rhoField ℝ u i ≤ rhoField ℝ v j := by
  unfold rhoField
  have hcast : (u i : ℝ) ≤ (v j : ℝ) := by exact_mod_cast h
  linarith
private theorem rhoField_lt_iff {n : ℕ} (u v : Fin n → ℤ) (i j : Fin n) (h : u i < v j) :
    rhoField ℝ u i < rhoField ℝ v j := by
  unfold rhoField
  have hcast : (u i : ℝ) < (v j : ℝ) := by exact_mod_cast h
  linarith
private theorem prv_cone_of_int {p q : ℕ} {μ : Fin (p + q) → ℤ}
    {I : Finset (Fin (p + q) × Fin (p + q))}
    (h : ∑ k, (twoSpinorWeight p q I k) ^ 2 ≤
      2 * ∑ k, (2 * μ k + twoRhoK p q k) * (-twoSpinorWeight p q I k)) :
    weightNormSq (ncDefect p q I) ≤ 2 * weightInner (muShift p q μ) (ncDefect p q I) := by
  have hcast : ((∑ k, (twoSpinorWeight p q I k) ^ 2 : ℤ) : ℝ) ≤
      2 * ((∑ k, (2 * μ k + twoRhoK p q k) * (-twoSpinorWeight p q I k) : ℤ) : ℝ) := by
    exact_mod_cast h
  have hlhs : weightNormSq (ncDefect p q I) =
      (4 : ℝ)⁻¹ * ((∑ k, (twoSpinorWeight p q I k) ^ 2 : ℤ) : ℝ) := by
    unfold weightNormSq ncDefect spinorReal rhoField
    simp only [Pi.neg_apply, Int.cast_sum, Int.cast_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : weightInner (muShift p q μ) (ncDefect p q I) = (4 : ℝ)⁻¹ *
      ((∑ k, (2 * μ k + twoRhoK p q k) * (-twoSpinorWeight p q I k) : ℤ) : ℝ) := by
    unfold weightInner muShift intVecReal rhoKReal ncDefect spinorReal rhoField
    simp only [Pi.add_apply, Pi.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_add,
      Int.cast_ofNat, Int.cast_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith
/-- Positive ground producer conjunction for `IsPrvPaired`. -/
theorem isPrvPaired_ground :
    IsPrvPaired 1 1 u11Mu u11SpinSet ∧ IsPrvPaired 2 1 u21Mu u21SpinSet := by
  obtain ⟨hd1, hd2⟩ := isKDominant_ground
  have ha11 : ∀ α ∈ compactRoots 1 1,
      (-twoSpinorWeight 1 1 u11SpinSet) α.1 ≤ (-twoSpinorWeight 1 1 u11SpinSet) α.2 := by decide
  have ha21 : ∀ α ∈ compactRoots 2 1,
      (-twoSpinorWeight 2 1 u21SpinSet) α.1 ≤ (-twoSpinorWeight 2 1 u21SpinSet) α.2 := by decide
  have hneg (p q : ℕ) (I : Finset (Fin (p + q) × Fin (p + q))) :
      ncDefect p q I = rhoField ℝ (-twoSpinorWeight p q I) := funext fun _ ↦ by
    simp only [ncDefect, spinorReal, rhoField, Pi.neg_apply, Int.cast_neg, mul_neg]
  exact ⟨⟨hd1, by decide, fun α hα ↦ hneg 1 1 u11SpinSet ▸ rhoField_le_iff _ _ α.1 α.2 (ha11 α hα),
      prv_cone_of_int (by decide)⟩,
    ⟨hd2, by decide, fun α hα ↦ hneg 2 1 u21SpinSet ▸ rhoField_le_iff _ _ α.1 α.2 (ha21 α hα),
      prv_cone_of_int (by decide)⟩⟩
private theorem regChar_of_int (p q : ℕ) (w : Fin (p + q) → ℤ)
    (h : (∀ α ∈ compactRoots p q, w α.2 < w α.1) ∧ (∀ α ∈ noncompactRoots p q, w α.2 < w α.1)) :
    IsRegularChar p q (rhoField ℝ w) :=
  ⟨fun α hα ↦ rhoField_lt_iff _ _ α.2 α.1 (h.1 α hα),
   fun α hα ↦ rhoField_lt_iff _ _ α.2 α.1 (h.2 α hα)⟩
/-- Positive ground producer conjunction for `IsRegularChar`. -/
theorem isRegularChar_ground :
    IsRegularChar 1 1 u11InfChar ∧ IsRegularChar 2 1 u21InfChar :=
  ⟨regChar_of_int 1 1 ![1, -1] (by decide), regChar_of_int 2 1 ![4, 0, -4] (by decide)⟩
private theorem blattner_cone_of_int {p q : ℕ} {M : UnitaryDiracModule p q}
    {twoLam : Fin (p + q) → ℤ} (hLam : M.infChar = rhoField ℝ twoLam)
    (c : Fin M.totalDim → Fin (p + q) × Fin (p + q) → ℕ)
    (hInt : ∀ (b : Fin M.totalDim) (k : Fin (p + q)),
      2 * M.kTypeWeight b k = twoLam k + twoRhoNc p q k - twoRhoK p q k +
        2 * ∑ α ∈ noncompactRoots p q, (c b α : ℤ) * rootVec α k) :
    IsBlattnerCone p q M := fun b ↦ ⟨c b, funext fun k ↦ by
  have hk : (2 * M.kTypeWeight b k : ℝ) = (twoLam k + twoRhoNc p q k - twoRhoK p q k +
      2 * ∑ α ∈ noncompactRoots p q, (c b α : ℤ) * rootVec α k : ℤ) := by exact_mod_cast hInt b k
  rw [hLam]
  simp only [intVecReal, blattnerParam, rhoNcReal, rhoKReal, rhoField, Pi.add_apply, Pi.sub_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Int.cast_sum, Int.cast_natCast] at hk ⊢
  linarith⟩
/-- Positive ground producer conjunction for `IsBlattnerCone`. -/
theorem isBlattnerCone_ground : IsBlattnerCone 1 1 u11Dirac ∧ IsBlattnerCone 2 1 u21Dirac := by
  let kt11 : Fin 3 → Fin (1 + 1) → ℤ := fun b ↦ match b.1 with | 2 => ![2, -2] | _ => ![1, -1]
  let kt21 : Fin 6 → Fin (2 + 1) → ℤ :=
    fun b ↦ match b.1 with | 3 => ![3, 1, -4] | 5 => ![3, 2, -5] | _ => ![2, 1, -3]
  let c11 : Fin 3 → Fin (1 + 1) × Fin (1 + 1) → ℕ := fun b _ ↦ match b.1 with | 2 => 1 | _ => 0
  let c21 : Fin 6 → Fin (2 + 1) × Fin (2 + 1) → ℕ :=
    fun b α ↦ match b.1 with | 3 => if α = (0, 2) then 1 else 0 | 5 => 1 | _ => 0
  have hint11 : ∀ (b : Fin 3) (k : Fin (1 + 1)),
      2 * kt11 b k = (![1, -1] : Fin (1 + 1) → ℤ) k + twoRhoNc 1 1 k - twoRhoK 1 1 k +
        2 * ∑ α ∈ noncompactRoots 1 1, (c11 b α : ℤ) * rootVec α k := by decide
  have hint21 : ∀ (b : Fin 6) (k : Fin (2 + 1)),
      2 * kt21 b k = (![4, 0, -4] : Fin (2 + 1) → ℤ) k + twoRhoNc 2 1 k - twoRhoK 2 1 k +
        2 * ∑ α ∈ noncompactRoots 2 1, (c21 b α : ℤ) * rootVec α k := by decide
  exact ⟨blattner_cone_of_int rfl c11 hint11, blattner_cone_of_int rfl c21 hint21⟩
/-- Positive ground producer conjunction for `IsIsotypicVec`. -/
theorem isIsotypicVec_ground :
    IsIsotypicVec u11Dirac u11TwoNu u11ExcVec ∧ IsIsotypicVec u21Dirac u21TwoNu u21ExcVec :=
  ⟨fun (b : Fin 3) hb ↦ match b with
    | ⟨0, _⟩ => False.elim (hb rfl) | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    | ⟨_ + 3, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 _)),
   fun (b : Fin 6) hb ↦ match b with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => False.elim (hb rfl) | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | ⟨_ + 6, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 6 _))⟩
/-- Non-unitary skew-Hermitian Dirac realization on `U(1, 1)` at `Λ = (3/2, -3/2)` and `μ = 0`. -/
noncomputable def skewDirac : UnitaryDiracModule 1 1 where
  totalDim := 2
  diracOp := coupleOp (Equiv.swap 0 1) (fun _ ↦ 0) (fun _ ↦ 2)
  infChar := rhoField ℝ ![3, -3]
  kDeltaWeight := fun b ↦ match b.1 with | 0 => ![-1, 1] | _ => ![1, -1]
  kTypeWeight := fun _ ↦ ![0, 0]
  spinSubset := fun b ↦ match b.1 with | 0 => ∅ | _ => {(0, 1)}
/-- Sharpness of Hermitian positivity: `skewDirac` is skew-Hermitian with exact Casimir square,
yet strictly violates both `‖ν_0 + ρ_K‖² ≥ ‖Λ‖²` and `‖μ_0 + ρ_K‖² ≥ ‖Λ‖²`. -/
theorem skewDirac_violates_bound :
    (∀ u v : Fin skewDirac.totalDim → ℂ,
      hermInner (skewDirac.diracOp u) v = -hermInner u (skewDirac.diracOp v)) ∧
    (∀ (v : Fin skewDirac.totalDim → ℂ) (b : Fin skewDirac.totalDim),
      skewDirac.diracOp (skewDirac.diracOp v) b =
        ((weightNormSq (nuShift skewDirac b) - weightNormSq skewDirac.infChar : ℝ) : ℂ) * v b) ∧
    weightNormSq (nuShift skewDirac ⟨0, by decide⟩) < weightNormSq skewDirac.infChar ∧
    weightNormSq (muShift 1 1 (skewDirac.kTypeWeight ⟨0, by decide⟩)) <
      weightNormSq skewDirac.infChar := by
  let skKd : Fin 2 → Fin (1 + 1) → ℤ := fun b ↦ match b.1 with | 0 => ![-1, 1] | _ => ![1, -1]
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hdiff0 := rhoField_normSq_diff (skKd 0 + twoRhoK 1 1) ![3, -3] (-16) (by decide)
  have hmu0 := rhoField_normSq_diff ((2 : ℤ) • (![0, 0] : Fin (1 + 1) → ℤ) + twoRhoK 1 1)
    ![3, -3] (-18) (by decide)
  have hd_all : ∀ b : Fin 2, (∑ i, (skKd b + twoRhoK 1 1) i ^ 2) -
      (∑ i, (![3, -3] : Fin (1 + 1) → ℤ) i ^ 2) = -16 := by decide
  have hinv_all : ∀ i : Fin 2, sw (sw i) = i := by decide
  refine ⟨coupleOp_skew hinv_all (by decide), fun v (b : Fin 2) ↦ ?_, ?_, ?_⟩
  · have hnorm : weightNormSq (nuShift skewDirac b) - weightNormSq skewDirac.infChar = (-4 : ℝ) :=
      by
        change weightNormSq (rhoField ℝ (skKd b + twoRhoK 1 1)) -
          weightNormSq (rhoField ℝ ![3, -3]) = (-4 : ℝ)
        linarith [rhoField_normSq_diff (skKd b + twoRhoK 1 1) ![3, -3] (-16) (hd_all b),
          show (4 : ℝ)⁻¹ * ((-16 : ℤ) : ℝ) = -4 by norm_num]
    change coupleOp sw (fun _ ↦ 0) (fun _ ↦ 2) (coupleOp sw (fun _ ↦ 0) (fun _ ↦ 2) v) b = _
    rw [hnorm]
    simp only [coupleOp, LinearMap.coe_mk, AddHom.coe_mk, hinv_all b, Int.cast_zero, zero_add,
      Int.cast_ofNat, Complex.ofReal_neg, Complex.ofReal_ofNat]
    linear_combination (4 * v b) * Complex.I_mul_I
  · change weightNormSq (rhoField ℝ (skKd 0 + twoRhoK 1 1)) < weightNormSq (rhoField ℝ ![3, -3])
    linarith [hdiff0, show (4 : ℝ)⁻¹ * ((-16 : ℤ) : ℝ) < 0 by norm_num]
  · rw [muShift_eq_rhoField]
    change weightNormSq (rhoField ℝ ((2 : ℤ) • (![0, 0] : Fin (1 + 1) → ℤ) + twoRhoK 1 1)) <
      weightNormSq (rhoField ℝ ![3, -3])
    linarith [hmu0, show (4 : ℝ)⁻¹ * ((-18 : ℤ) : ℝ) < 0 by norm_num]
/-- Sharpness of the `+ρ_K` shift in Parthasarathy's eigenvalue bound on `u21Dirac`. -/
theorem u21_unshifted_nu_fails :
    IsUnitaryDirac u21Dirac ∧
      weightNormSq (nuShift u21Dirac ⟨0, by decide⟩) = weightNormSq u21Dirac.infChar ∧
      weightNormSq (nuReal u21Dirac ⟨0, by decide⟩) < weightNormSq u21Dirac.infChar := by
  let kd0 : Fin (2 + 1) → ℤ := ![3, 1, -4]
  have hshift0 := rhoField_normSq_diff (kd0 + twoRhoK 2 1) ![4, 0, -4] 0 (by decide)
  have hunshift := rhoField_normSq_diff kd0 ![4, 0, -4] (-6) (by decide)
  refine ⟨isValid_ground_dirac.2, ?_, ?_⟩
  · change weightNormSq (rhoField ℝ (kd0 + twoRhoK 2 1)) = weightNormSq (rhoField ℝ ![4, 0, -4])
    linarith [hshift0, show (4 : ℝ)⁻¹ * ((0 : ℤ) : ℝ) = 0 by norm_num]
  · change weightNormSq (rhoField ℝ kd0) < weightNormSq (rhoField ℝ ![4, 0, -4])
    linarith [hunshift, show (4 : ℝ)⁻¹ * ((-6 : ℤ) : ℝ) < 0 by norm_num]
/-- Compact-dominant integral weight `(1, -1, 0)` on `U(2, 1)` for `+ρ_K` shift sharpness. -/
def shiftCounterMu : Fin (2 + 1) → ℤ := ![1, -1, 0]
/-- Sharpness of the `+ρ_K` shift on `K`-type weights of `U(2, 1)`: `shiftCounterMu` is
`K`-dominant and satisfies `‖Λ‖² ≤ ‖μ + ρ_K‖²` at `Λ = (1, -1, -1)`, yet `‖μ‖² < ‖Λ‖²`. -/
theorem unshifted_mu_bound_fails :
    IsKDominant 2 1 shiftCounterMu ∧
      weightNormSq (intVecReal ![1, -1, -1]) ≤ weightNormSq (muShift 2 1 shiftCounterMu) ∧
      weightNormSq (intVecReal shiftCounterMu) < weightNormSq (intVecReal ![1, -1, -1]) := by
  have hdom : ∀ α ∈ compactRoots 2 1, shiftCounterMu α.2 ≤ shiftCounterMu α.1 := by decide
  have h1 := rhoField_normSq_diff ((2 : ℤ) • shiftCounterMu + twoRhoK 2 1)
    ((2 : ℤ) • (![1, -1, -1] : Fin (2 + 1) → ℤ)) 6 (by decide)
  have h2 := rhoField_normSq_diff ((2 : ℤ) • shiftCounterMu)
    ((2 : ℤ) • (![1, -1, -1] : Fin (2 + 1) → ℤ)) (-4) (by decide)
  rw [intVecReal_eq_rhoField (![1, -1, -1]), intVecReal_eq_rhoField shiftCounterMu,
    muShift_eq_rhoField]
  exact ⟨hdom, by linarith [h1, show (0 : ℝ) ≤ (4 : ℝ)⁻¹ * ((6 : ℤ) : ℝ) by norm_num],
    by linarith [h2, show (4 : ℝ)⁻¹ * ((-4 : ℤ) : ℝ) < 0 by norm_num]⟩

end RepresentationTheory.RealReductive.ParthasarathyCasimirBound
