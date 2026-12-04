module

public import PaperLib.FieldTheory.IsRealClosed.Basic
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.Analysis.Complex.OrderedRoots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousMap.Units

/-!
# Residue Fields and Prime Ideal Chains in $C(X, \mathbb{R})$

This module develops the real-closed residue field theorem and the order-theoretic and cardinal
structure of prime ideal chains in $C(X, \mathbb{R})$ on an arbitrary topological space $X$:

1. **Absolute convexity and canonical linear order on prime quotients**:
   every prime ideal $P$ of $C(X, \mathbb{R})$ is absolutely convex
   (`ContinuousMap.isAbsolutelyConvex_of_isPrime`), and $C(X, \mathbb{R}) / P$ carries a canonical
   strict-ordered-ring linear order (`ContinuousMap.quotientLinearOrder`,
   `ContinuousMap.quotientIsStrictOrderedRing`).
2. **Real-closed residue fields (`ContinuousMap.isRealClosed_quotient_of_isMaximal`)**:
   for every maximal ideal $M$ of $C(X, \mathbb{R})$, $C(X, \mathbb{R}) / M$ is real closed via
   continuous square roots and continuous ordered real parts of complex roots
   (`Complex.orderedRootRe`).
3. **Complete linear order on prime ideals above a prime ideal**:
   the prime ideals containing a prime ideal $P$ form a chain
   (`ContinuousMap.isChain_primeIdeals_ge`), so $P$ lies in a unique maximal ideal
   (`ContinuousMap.existsUnique_isMaximal_ge_of_isPrime`), and
   `ContinuousMap.primeIdealsBetween P M` carries a canonical `CompleteLinearOrder`
   (`ContinuousMap.completeLinearOrderPrimeIdealsBetween`).
4. **Cardinality bound (`ContinuousMap.two_pow_aleph_one_le_cardinalMk_primeIdealsBetween`)**:
   via Du Bois-Reymond $\eta_1$-interpolation of continuous growth functions and a transfinite
   binary tree of height $\omega_1$, whenever $P < M$ with $P$ prime and $M$ maximal,
   $2^{\aleph_1} \le |\mathrm{primeIdealsBetween}\; P\; M|$.
5. **Non-vacuity witnesses on $\mathbb{R}$**:
   evaluation at $0$ gives a maximal ideal $M_0$ with real-closed residue field, a prime ideal
   $P < M_0$, and a verification that $\bot$ is not prime in $C(\mathbb{R}, \mathbb{R})$.

## Main declarations

- `ContinuousMap.isAbsolutelyConvex_of_isPrime`, `ContinuousMap.isAbsolutelyConvex_of_isMaximal`
- `ContinuousMap.quotientLinearOrder`, `ContinuousMap.quotientLinearOrder_le_iff`,
  `ContinuousMap.quotientIsStrictOrderedRing`
- `ContinuousMap.isRealClosed_quotient_of_isMaximal`
- `ContinuousMap.isChain_primeIdeals_ge`, `ContinuousMap.existsUnique_isMaximal_ge_of_isPrime`,
  `ContinuousMap.primeIdealsBetween`, `ContinuousMap.isChain_primeIdealsBetween`,
  `ContinuousMap.sSup_mem_primeIdealsBetween`, `ContinuousMap.sInf_mem_primeIdealsBetween`,
  `ContinuousMap.completeLinearOrderPrimeIdealsBetween`
- `ContinuousMap.two_pow_aleph_one_le_cardinalMk_primeIdealsBetween`
- `ContinuousMap.isRealClosed_quotient_evalKer_real`,
  `ContinuousMap.exists_isPrime_lt_evalKer_real`, `ContinuousMap.not_isPrime_bot_real`
-/

@[expose] public section

open Filter Polynomial Set Topology

namespace ContinuousMap

/-! ### 1. Absolute convexity and canonical linear order on prime quotients -/

section PrimeQuotientOrder

variable {X : Type*} [TopologicalSpace X]

/-- Every prime ideal of $C(X, \mathbb{R})$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isPrime {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    P.IsAbsolutelyConvex := by
  have hAC :=
    IsIntermediateRing.isAbsolutelyConvex_of_isPrime (hP.comap (⊤ : Subring C(X, ℝ)).subtype)
  intro f g hfg hgP
  exact hAC (x := ⟨f, trivial⟩) (y := ⟨g, trivial⟩) hfg hgP

/-- Every maximal ideal of $C(X, \mathbb{R})$ is absolutely convex. -/
theorem isAbsolutelyConvex_of_isMaximal {M : Ideal C(X, ℝ)} (hM : M.IsMaximal) :
    M.IsAbsolutelyConvex :=
  isAbsolutelyConvex_of_isPrime hM.isPrime

private lemma posPart_mul_negPart_eq_zero (f : C(X, ℝ)) : (f ⊔ 0) * ((-f) ⊔ 0) = 0 := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.sup_apply, ContinuousMap.neg_apply,
    ContinuousMap.zero_apply]
  rcases le_total (f x) 0 with hx | hx
  · rw [sup_eq_right.mpr hx, zero_mul]
  · rw [sup_eq_right.mpr (neg_nonpos.mpr hx), mul_zero]

private lemma posPart_sub_negPart (f : C(X, ℝ)) : (f ⊔ 0) - ((-f) ⊔ 0) = f := by
  ext x
  simp only [ContinuousMap.sub_apply, ContinuousMap.sup_apply, ContinuousMap.neg_apply,
    ContinuousMap.zero_apply]
  rcases le_total (f x) 0 with hx | hx
  · rw [sup_eq_right.mpr hx, sup_eq_left.mpr (neg_nonneg.mpr hx), zero_sub, neg_neg]
  · rw [sup_eq_left.mpr hx, sup_eq_right.mpr (neg_nonpos.mpr hx), sub_zero]

/-- Canonical linear order on the prime quotient $C(X, \mathbb{R}) / P$: $a \le b$ holds if and
only if $b - a$ is the residue class of a pointwise nonnegative continuous function. Declared as
a `def` rather than a global `instance` to avoid order diamonds. -/
@[instance_reducible]
noncomputable def quotientLinearOrder {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    LinearOrder (C(X, ℝ) ⧸ P) where
  le a b := ∃ h : C(X, ℝ), (∀ x : X, 0 ≤ h x) ∧ Ideal.Quotient.mk P h = b - a
  le_refl a := ⟨0, fun _ ↦ le_rfl, by simp⟩
  le_trans a b c := by
    rintro ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩
    exact ⟨h₁ + h₂, fun x ↦ add_nonneg (hh₁ x) (hh₂ x), by rw [map_add, heq₁, heq₂]; abel⟩
  le_antisymm a b := by
    rintro ⟨h₁, hh₁, heq₁⟩ ⟨h₂, hh₂, heq₂⟩
    have hsum : h₁ + h₂ ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, heq₁, heq₂, sub_add_sub_cancel', sub_self]
    have h1P : h₁ ∈ P := (isAbsolutelyConvex_of_isPrime hP).of_le_of_nonneg hh₁
      (fun x ↦ le_add_of_nonneg_right (hh₂ x)) hsum
    exact (sub_eq_zero.mp (heq₁.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h1P))).symm
  le_total a b := by
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (I := P) (b - a)
    have hmul : (f ⊔ 0) * ((-f) ⊔ 0) ∈ P := by
      rw [posPart_mul_negPart_eq_zero]
      exact P.zero_mem
    have hsub := congrArg (Ideal.Quotient.mk P) (posPart_sub_negPart f)
    rcases hP.mem_or_mem hmul with hpos | hneg
    · right
      refine ⟨(-f) ⊔ 0, fun _ ↦ le_sup_right, ?_⟩
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hpos, zero_sub, hf] at hsub
      linear_combination -hsub
    · left
      refine ⟨f ⊔ 0, fun _ ↦ le_sup_right, ?_⟩
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hneg, sub_zero, hf] at hsub
      exact hsub
  toDecidableLE := fun _ _ ↦ Classical.propDecidable _

/-- Definitional unfolding of the inequality relation in `ContinuousMap.quotientLinearOrder`. -/
lemma quotientLinearOrder_def {P : Ideal C(X, ℝ)} (hP : P.IsPrime) (a b : C(X, ℝ) ⧸ P) :
    (quotientLinearOrder hP).le a b =
      (∃ h : C(X, ℝ), (∀ x : X, 0 ≤ h x) ∧ Ideal.Quotient.mk P h = b - a) :=
  rfl

/-- Characterization of `≤` in `ContinuousMap.quotientLinearOrder`. -/
theorem quotientLinearOrder_le_iff {P : Ideal C(X, ℝ)} (hP : P.IsPrime) {a b : C(X, ℝ) ⧸ P} :
    (quotientLinearOrder hP).le a b ↔
      ∃ h : C(X, ℝ), (∀ x : X, 0 ≤ h x) ∧ Ideal.Quotient.mk P h = b - a :=
  Iff.rfl

/-- Equipped with `ContinuousMap.quotientLinearOrder`, the quotient $C(X, \mathbb{R}) / P$ by any
prime ideal $P$ is a strictly ordered ring. -/
theorem quotientIsStrictOrderedRing {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    @IsStrictOrderedRing (C(X, ℝ) ⧸ P) _ (quotientLinearOrder hP).toPartialOrder := by
  let := quotientLinearOrder hP
  have : P.IsPrime := hP
  have : IsDomain (C(X, ℝ) ⧸ P) := Ideal.Quotient.isDomain P
  have : IsOrderedAddMonoid (C(X, ℝ) ⧸ P) :=
    { add_le_add_left := fun _ _ ⟨h, hh, heq⟩ _ ↦ ⟨h, hh, by rw [heq]; ring⟩ }
  have : ZeroLEOneClass (C(X, ℝ) ⧸ P) := { zero_le_one := ⟨1, fun _ ↦ zero_le_one, by simp⟩ }
  have : IsOrderedRing (C(X, ℝ) ⧸ P) := IsOrderedRing.of_mul_nonneg fun _ _ ⟨h₁, hh₁, heq₁⟩
      ⟨h₂, hh₂, heq₂⟩ ↦ ⟨h₁ * h₂, fun x ↦ mul_nonneg (hh₁ x) (hh₂ x), by
        rw [map_mul, heq₁, heq₂, sub_zero, sub_zero, sub_zero]⟩
  infer_instance

end PrimeQuotientOrder

/-! ### 2. Real-closed residue fields of $C(X, \mathbb{R})$ -/

section ResidueFieldRealClosed

variable {X : Type*} [TopologicalSpace X]

/-- **Gillman--Jerison real-closed residue field theorem**: for any topological space $X$ and any
maximal ideal $M$ of $C(X, \mathbb{R})$, the residue field $C(X, \mathbb{R}) / M$ is real
closed. -/
theorem isRealClosed_quotient_of_isMaximal (M : Ideal C(X, ℝ)) [hM : M.IsMaximal] :
    @IsRealClosed (C(X, ℝ) ⧸ M) (Ideal.Quotient.field M) := by
  let := Ideal.Quotient.field M
  have hP : M.IsPrime := hM.isPrime
  let := quotientLinearOrder hP
  have := quotientIsStrictOrderedRing hP
  refine IsRealClosed.of_linearOrderedField (fun {y} hy ↦ ?_) (fun {p} hp ↦ ?_)
  · obtain ⟨h, hh, heq⟩ := hy
    let s : C(X, ℝ) := ⟨fun x ↦ Real.sqrt (h x), h.continuous.sqrt⟩
    refine ⟨Ideal.Quotient.mk M s, ?_⟩
    have hss : s * s = h := ContinuousMap.ext fun x ↦ Real.mul_self_sqrt (hh x)
    rw [← map_mul, hss, heq, sub_zero]
  · set n : ℕ := p.natDegree
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hp.pos
    have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
    let q : (C(X, ℝ) ⧸ M)[X] := Polynomial.C p.leadingCoeff⁻¹ * p
    have hq_monic : q.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    have hq_deg : q.natDegree = n := by
      rw [natDegree_mul (C_ne_zero.mpr (inv_ne_zero hlc)) hp0, natDegree_C, zero_add]
    choose a ha using fun i : Fin n ↦ Ideal.Quotient.mk_surjective (I := M) (q.coeff i)
    have hq_eq : q = monicCoeffPoly (fun i : Fin n ↦ Ideal.Quotient.mk M (a i)) := by
      ext k
      rcases lt_trichotomy k n with hlt | rfl | hgt
      · rw [coeff_monicCoeffPoly_of_lt _ hlt, ha ⟨k, hlt⟩]
      · rw [coeff_monicCoeffPoly_self, ← hq_deg, coeff_natDegree, hq_monic.leadingCoeff]
      · rw [coeff_eq_zero_of_natDegree_lt (hq_deg.symm ▸ hgt),
          coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_monicCoeffPoly] using hgt)]
    let r : Fin n → C(X, ℝ) := fun k ↦
      ⟨fun x ↦ Complex.orderedRootRe n k (fun i ↦ (a i x : ℂ)),
        (Complex.continuous_orderedRootRe n k).comp
          (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (a i).continuous)⟩
    let val : Fin n → C(X, ℝ) := fun k ↦ r k ^ n + ∑ i : Fin n, a i * r k ^ (i : ℕ)
    have hprod_zero : (∏ k : Fin n, val k) = 0 := by
      ext x
      have hpt : (∏ k : Fin n, val k) x =
          ∏ k : Fin n, (monicCoeffPoly (fun i : Fin n ↦ a i x)).eval
            (Complex.orderedRootRe n k (fun i ↦ (a i x : ℂ))) := by
        simp only [ContinuousMap.coe_prod, Finset.prod_apply, val, r, ContinuousMap.add_apply,
          ContinuousMap.pow_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          ContinuousMap.mul_apply, ContinuousMap.coe_mk, eval_monicCoeffPoly]
      rw [hpt, ContinuousMap.zero_apply]
      exact Complex.prod_eval_orderedRootRe_eq_zero_of_odd hp (fun i ↦ a i x)
    obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.mp
      (show (∏ k : Fin n, Ideal.Quotient.mk M (val k)) = 0 by
        rw [← map_prod, hprod_zero, map_zero])
    refine ⟨Ideal.Quotient.mk M (r k), ?_⟩
    have hq_root : q.eval (Ideal.Quotient.mk M (r k)) = 0 := by
      rw [hq_eq, eval_monicCoeffPoly]
      simpa only [val, map_add, map_pow, map_sum, map_mul] using hk
    have hqp : p.leadingCoeff⁻¹ * p.eval (Ideal.Quotient.mk M (r k)) = 0 := by
      simpa only [q, eval_mul, eval_C] using hq_root
    exact (mul_eq_zero.mp hqp).resolve_left (inv_ne_zero hlc)

end ResidueFieldRealClosed

/-! ### 3. Complete linear order on prime ideals above a prime ideal -/

section PrimeIdealChain

variable {X : Type*} [TopologicalSpace X]

/-- The prime ideals of $C(X, \mathbb{R})$ containing a fixed prime ideal $P$ form a chain under
inclusion. -/
theorem isChain_primeIdeals_ge {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    IsChain (· ≤ ·) {Q : Ideal C(X, ℝ) | Q.IsPrime ∧ P ≤ Q} := by
  rintro Q₁ ⟨hQ₁, hPQ₁⟩ Q₂ ⟨hQ₂, hPQ₂⟩ _
  by_contra h
  rw [not_or] at h
  obtain ⟨f, hf₁, hf₂⟩ := IsConcreteLE.not_le_iff_exists.mp h.1
  obtain ⟨g, hg₂, hg₁⟩ := IsConcreteLE.not_le_iff_exists.mp h.2
  let u : C(X, ℝ) := (|f| - |g|) ⊔ 0
  let v : C(X, ℝ) := (|g| - |f|) ⊔ 0
  have huv : u * v = 0 := by
    simpa only [u, v, neg_sub] using posPart_mul_negPart_eq_zero (|f| - |g|)
  rcases hP.mem_or_mem (huv ▸ P.zero_mem) with hu | hv
  · have hAC := isAbsolutelyConvex_of_isPrime hQ₂
    have hle : |f| ≤ |g| + u := fun x ↦ by
      change |f x| ≤ |g x| + max (|f x| - |g x|) 0
      linarith [le_max_left (|f x| - |g x|) 0]
    exact hf₂ (hAC.abs_mem_iff.mp (hAC.of_le_of_nonneg (abs_nonneg f) hle
      (Q₂.add_mem (hAC.abs_mem hg₂) (hPQ₂ hu))))
  · have hAC := isAbsolutelyConvex_of_isPrime hQ₁
    have hle : |g| ≤ |f| + v := fun x ↦ by
      change |g x| ≤ |f x| + max (|g x| - |f x|) 0
      linarith [le_max_left (|g x| - |f x|) 0]
    exact hg₁ (hAC.abs_mem_iff.mp (hAC.of_le_of_nonneg (abs_nonneg g) hle
      (Q₁.add_mem (hAC.abs_mem hf₁) (hPQ₁ hv))))

/-- Every prime ideal $P$ of $C(X, \mathbb{R})$ is contained in a unique maximal ideal. -/
theorem existsUnique_isMaximal_ge_of_isPrime {P : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    ∃! M : Ideal C(X, ℝ), M.IsMaximal ∧ P ≤ M := by
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  refine ⟨M, ⟨hM, hPM⟩, fun M' ⟨hM', hPM'⟩ ↦ ?_⟩
  rcases (isChain_primeIdeals_ge hP).total ⟨hM'.isPrime, hPM'⟩ ⟨hM.isPrime, hPM⟩ with hle | hle
  · exact hM'.eq_of_le hM.ne_top hle
  · exact (hM.eq_of_le hM'.ne_top hle).symm

/-- The set of all prime ideals of $C(X, \mathbb{R})$ lying between $P$ and $M$. -/
def primeIdealsBetween (P M : Ideal C(X, ℝ)) : Set (Ideal C(X, ℝ)) :=
  {Q : Ideal C(X, ℝ) | Q.IsPrime ∧ P ≤ Q ∧ Q ≤ M}

/-- Definitional unfolding of `ContinuousMap.primeIdealsBetween`. -/
lemma primeIdealsBetween_def (P M : Ideal C(X, ℝ)) :
    primeIdealsBetween P M = {Q : Ideal C(X, ℝ) | Q.IsPrime ∧ P ≤ Q ∧ Q ≤ M} :=
  rfl

/-- Membership characterization for `ContinuousMap.primeIdealsBetween`. -/
@[simp, grind =]
theorem mem_primeIdealsBetween_iff {P M Q : Ideal C(X, ℝ)} :
    Q ∈ primeIdealsBetween P M ↔ Q.IsPrime ∧ P ≤ Q ∧ Q ≤ M :=
  Iff.rfl

/-- For any prime ideal $P$ and ideal $M$ of $C(X, \mathbb{R})$, `primeIdealsBetween P M` is a
chain under inclusion. -/
theorem isChain_primeIdealsBetween {P M : Ideal C(X, ℝ)} (hP : P.IsPrime) :
    IsChain (· ≤ ·) (primeIdealsBetween P M) :=
  (isChain_primeIdeals_ge hP).mono fun _ h ↦ show _ ∧ _ from ⟨h.1, h.2.1⟩

/-- The supremum of any nonempty subset of `primeIdealsBetween P M` belongs to
`primeIdealsBetween P M`. -/
theorem sSup_mem_primeIdealsBetween {P M : Ideal C(X, ℝ)} (hP : P.IsPrime)
    {S : Set (Ideal C(X, ℝ))} (hSne : S.Nonempty) (hS : S ⊆ primeIdealsBetween P M) :
    sSup S ∈ primeIdealsBetween P M := by
  have hmem : ∀ f : C(X, ℝ), f ∈ sSup S ↔ ∃ Q ∈ S, f ∈ Q := fun _ ↦
    Submodule.mem_sSup_of_directed hSne ((isChain_primeIdealsBetween hP).mono hS).directedOn
  obtain ⟨Q₀, hQ₀⟩ := hSne
  refine ⟨⟨?_, ?_⟩, (hS hQ₀).2.1.trans (le_sSup hQ₀), sSup_le fun Q hQ ↦ (hS hQ).2.2⟩
  · intro htop
    obtain ⟨Q, hQS, h1Q⟩ := (hmem 1).mp (htop.symm ▸ Submodule.mem_top)
    exact (hS hQS).1.ne_top (Ideal.eq_top_of_isUnit_mem Q h1Q isUnit_one)
  · intro a b hab
    obtain ⟨Q, hQS, habQ⟩ := (hmem (a * b)).mp hab
    exact ((hS hQS).1.mem_or_mem habQ).imp (fun ha ↦ (hmem a).mpr ⟨Q, hQS, ha⟩)
      (fun hb ↦ (hmem b).mpr ⟨Q, hQS, hb⟩)

/-- The infimum of any nonempty subset of `primeIdealsBetween P M` belongs to
`primeIdealsBetween P M`. -/
theorem sInf_mem_primeIdealsBetween {P M : Ideal C(X, ℝ)} (hP : P.IsPrime)
    {S : Set (Ideal C(X, ℝ))} (hSne : S.Nonempty) (hS : S ⊆ primeIdealsBetween P M) :
    sInf S ∈ primeIdealsBetween P M := by
  have hchain : IsChain (· ≤ ·) S := (isChain_primeIdealsBetween hP).mono hS
  obtain ⟨Q₀, hQ₀⟩ := hSne
  refine ⟨⟨fun htop ↦ (hS hQ₀).1.ne_top (top_unique (htop ▸ sInf_le hQ₀)), ?_⟩,
    le_sInf fun Q hQ ↦ (hS hQ).2.1, (sInf_le hQ₀).trans (hS hQ₀).2.2⟩
  intro a b hab
  by_contra h
  rw [not_or] at h
  obtain ⟨ha, hb⟩ := h
  rw [Ideal.mem_sInf] at ha hb
  push Not at ha hb
  obtain ⟨Q₁, hQ₁, haQ₁⟩ := ha
  obtain ⟨Q₂, hQ₂, hbQ₂⟩ := hb
  rcases hchain.total hQ₁ hQ₂ with h12 | h21
  · exact ((hS hQ₁).1.mem_or_mem (Ideal.mem_sInf.mp hab hQ₁)).elim haQ₁ fun hbQ₁ ↦ hbQ₂ (h12 hbQ₁)
  · exact ((hS hQ₂).1.mem_or_mem (Ideal.mem_sInf.mp hab hQ₂)).elim (fun haQ₂ ↦ haQ₁ (h21 haQ₂)) hbQ₂

/-- Canonical `CompleteLinearOrder` on `primeIdealsBetween P M` for prime ideals $P \le M$ of
$C(X, \mathbb{R})$, extending the subtype inclusion order with $\bot = P$, $\top = M$, and
nonempty suprema/infima coinciding with those in `Ideal C(X, ℝ)`. -/
@[instance_reducible]
noncomputable def completeLinearOrderPrimeIdealsBetween {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsPrime) (hPM : P ≤ M) :
    CompleteLinearOrder (primeIdealsBetween P M) :=
  let lo : LinearOrder (primeIdealsBetween P M) :=
    { __ := (inferInstance : PartialOrder (primeIdealsBetween P M))
      le_total := fun Q₁ Q₂ ↦ (isChain_primeIdealsBetween hP).total Q₁.2 Q₂.2
      toDecidableLE := fun _ _ ↦ Classical.propDecidable _ }
  let cl : CompleteLattice (primeIdealsBetween P M) :=
    { __ := lo.toLattice
      top := ⟨M, hM, hPM, le_rfl⟩
      bot := ⟨P, hP, le_rfl, hPM⟩
      le_top := fun Q ↦ Q.2.2.2
      bot_le := fun Q ↦ Q.2.2.1
      sSup := fun T ↦ @dite _ T.Nonempty (Classical.propDecidable _)
        (fun hT ↦ ⟨sSup (Subtype.val '' T),
          sSup_mem_primeIdealsBetween hP (hT.image _) (Subtype.coe_image_subset _ _)⟩)
        (fun _ ↦ ⟨P, hP, le_rfl, hPM⟩)
      sInf := fun T ↦ @dite _ T.Nonempty (Classical.propDecidable _)
        (fun hT ↦ ⟨sInf (Subtype.val '' T),
          sInf_mem_primeIdealsBetween hP (hT.image _) (Subtype.coe_image_subset _ _)⟩)
        (fun _ ↦ ⟨M, hM, hPM, le_rfl⟩)
      isLUB_sSup := fun T ↦ by
        by_cases hT : T.Nonempty
        · simp only [dite_eq_left hT]
          exact ⟨fun Q hQ ↦ le_sSup (Set.mem_image_of_mem Subtype.val hQ),
            fun Q hQ ↦ Subtype.mk_le_mk.mpr <|
              sSup_le fun _ ⟨R, hRT, hR⟩ ↦ hR ▸ hQ hRT⟩
        · simp only [dite_eq_right hT]
          exact ⟨fun Q hQ ↦ False.elim (hT ⟨Q, hQ⟩), fun Q _ ↦ Q.2.2.1⟩
      isGLB_sInf := fun T ↦ by
        by_cases hT : T.Nonempty
        · simp only [dite_eq_left hT]
          exact ⟨fun Q hQ ↦ sInf_le (Set.mem_image_of_mem Subtype.val hQ),
            fun Q hQ ↦ Subtype.mk_le_mk.mpr <|
              le_sInf fun _ ⟨R, hRT, hR⟩ ↦ hR ▸ hQ hRT⟩
        · simp only [dite_eq_right hT]
          exact ⟨fun Q hQ ↦ False.elim (hT ⟨Q, hQ⟩), fun Q _ ↦ Q.2.2.2⟩ }
  { __ := lo
    __ := cl
    __ := @LinearOrder.toBiheytingAlgebra _ lo cl.toBoundedOrder }

/-- The bottom element of `completeLinearOrderPrimeIdealsBetween hP hM hPM` has carrier $P$. -/
@[simp]
theorem completeLinearOrderPrimeIdealsBetween_bot {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsPrime) (hPM : P ≤ M) :
    ((completeLinearOrderPrimeIdealsBetween hP hM hPM).bot : Ideal C(X, ℝ)) = P :=
  rfl

/-- The top element of `completeLinearOrderPrimeIdealsBetween hP hM hPM` has carrier $M$. -/
@[simp]
theorem completeLinearOrderPrimeIdealsBetween_top {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsPrime) (hPM : P ≤ M) :
    ((completeLinearOrderPrimeIdealsBetween hP hM hPM).top : Ideal C(X, ℝ)) = M :=
  rfl

/-- For any nonempty subset `T` of `primeIdealsBetween P M`, its supremum in
`completeLinearOrderPrimeIdealsBetween hP hM hPM` agrees with `sSup` in `Ideal C(X, ℝ)`. -/
theorem completeLinearOrderPrimeIdealsBetween_sSup {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsPrime) (hPM : P ≤ M)
    {T : Set (primeIdealsBetween P M)} (hT : T.Nonempty) :
    ((completeLinearOrderPrimeIdealsBetween hP hM hPM).sSup T : Ideal C(X, ℝ)) =
      sSup (Subtype.val '' T) := by
  change (@dite _ T.Nonempty (Classical.propDecidable _) _ _ : primeIdealsBetween P M).1 = _
  simp only [dite_eq_left hT]

/-- For any nonempty subset `T` of `primeIdealsBetween P M`, its infimum in
`completeLinearOrderPrimeIdealsBetween hP hM hPM` agrees with `sInf` in `Ideal C(X, ℝ)`. -/
theorem completeLinearOrderPrimeIdealsBetween_sInf {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsPrime) (hPM : P ≤ M)
    {T : Set (primeIdealsBetween P M)} (hT : T.Nonempty) :
    ((completeLinearOrderPrimeIdealsBetween hP hM hPM).sInf T : Ideal C(X, ℝ)) =
      sInf (Subtype.val '' T) := by
  change (@dite _ T.Nonempty (Classical.propDecidable _) _ _ : primeIdealsBetween P M).1 = _
  simp only [dite_eq_left hT]

end PrimeIdealChain

/-! ### 4. Cardinality bound $2^{\aleph_1} \le |\mathrm{primeIdealsBetween}\; P\; M|$ -/

section CardinalityBound

private abbrev GrowthFun : Type :=
  {g : C(ℝ, ℝ) // (∀ y : ℝ, 1 ≤ y → 1 ≤ g y ∧ g y ≤ y) ∧ Tendsto g atTop atTop}

private def GrowthLT (g₁ g₂ : GrowthFun) : Prop :=
  Tendsto (fun y : ℝ ↦ g₁.1 y / g₂.1 y) atTop (nhds 0)

private noncomputable def growthBot : GrowthFun :=
  ⟨⟨fun y ↦ max 1 (Real.log (max y 1)),
      continuous_const.max <| Real.continuousOn_log.comp_continuous
        (continuous_id.max continuous_const) fun y ↦
          (lt_of_lt_of_le zero_lt_one (le_max_right y 1)).ne'⟩,
    ⟨fun y hy ↦ ⟨le_max_left _ _, max_le hy <| by
        rw [max_eq_left hy]
        linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hy)]⟩,
      tendsto_atTop_mono' atTop (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ by
        simp only [ContinuousMap.coe_mk, max_eq_left hy]; exact le_max_right _ _⟩)
        Real.tendsto_log_atTop⟩⟩

private noncomputable def growthTop : GrowthFun :=
  ⟨⟨fun y ↦ max 1 y, continuous_const.max continuous_id⟩,
    ⟨fun _ hy ↦ ⟨le_max_left _ _, max_le hy le_rfl⟩,
      tendsto_atTop_mono (fun y ↦ le_max_right 1 y) tendsto_id⟩⟩

private lemma growthLT_bot_top : GrowthLT growthBot growthTop := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (nhds 0) := by
    simpa [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  refine hlog.congr' (Filter.eventually_atTop.mpr ⟨Real.exp 1, fun y hy ↦ ?_⟩)
  have hy1 : 1 ≤ y := (Real.one_le_exp zero_le_one).trans hy
  have hlog1 : 1 ≤ Real.log y := by simpa using Real.log_le_log (Real.exp_pos 1) hy
  simp only [growthBot, growthTop, ContinuousMap.coe_mk, max_eq_left hy1, max_eq_right hy1,
    max_eq_right hlog1]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun y ↦ ∑ i ∈ s, f i y) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def finSupGrowth (a : ℕ → GrowthFun) (n : ℕ) : GrowthFun :=
  ⟨(Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ (a i).1),
    ⟨fun y hy ↦ by
      rw [show ((Finset.range (n + 1)).sup' _ (fun i ↦ (a i).1)) y =
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ (a i).1 y) by simp]
      exact ⟨((a 0).2.1 y hy).1.trans
          (Finset.le_sup' (f := fun i ↦ (a i).1 y) (Finset.mem_range.mpr (Nat.succ_pos n))),
        Finset.sup'_le _ _ fun i _ ↦ ((a i).2.1 y hy).2⟩,
    tendsto_atTop_mono (fun y ↦
      (Finset.le_sup' (f := fun i ↦ (a i).1) (Finset.mem_range.mpr (Nat.succ_pos n))) y)
      (a 0).2.2⟩⟩

private noncomputable def finInfGrowth (b : ℕ → GrowthFun) (n : ℕ) : GrowthFun :=
  ⟨(Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (b j).1),
    ⟨fun y hy ↦ by
      rw [show ((Finset.range (n + 1)).inf' _ (fun j ↦ (b j).1)) y =
          (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (b j).1 y) by simp]
      exact ⟨Finset.le_inf' _ _ fun j _ ↦ ((b j).2.1 y hy).1,
        (Finset.inf'_le (f := fun j ↦ (b j).1 y)
          (Finset.mem_range.mpr (Nat.succ_pos n))).trans ((b 0).2.1 y hy).2⟩,
    tendsto_atTop_atTop.mpr fun M ↦ by
      choose R hR using fun j : Fin (n + 1) ↦ tendsto_atTop_atTop.mp (b j.1).2.2 M
      refine ⟨Finset.univ.sup' Finset.univ_nonempty R, fun y hy ↦ ?_⟩
      rw [show ((Finset.range (n + 1)).inf' _ (fun j ↦ (b j).1)) y =
          (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (b j).1 y) by simp]
      exact Finset.le_inf' _ _ fun j hj ↦
        hR ⟨j, Finset.mem_range.mp hj⟩ y
          ((Finset.le_sup' R (Finset.mem_univ ⟨j, Finset.mem_range.mp hj⟩)).trans hy)⟩⟩

private lemma growthLT_finSup_finInf {a b : ℕ → GrowthFun}
    (hab : ∀ i j, GrowthLT (a i) (b j)) (n : ℕ) :
    GrowthLT (finSupGrowth a n) (finInfGrowth b n) := by
  have hsum : Tendsto (fun y : ℝ ↦
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), (a i).1 y / (b j).1 y)
      atTop (nhds 0) :=
    tendsto_sum_zero (Finset.range (n + 1)) _ fun i _ ↦
      tendsto_sum_zero (Finset.range (n + 1)) _ fun j _ ↦ hab i j
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦
      div_nonneg (zero_le_one.trans ((finSupGrowth a n).2.1 y hy).1)
        (zero_le_one.trans ((finInfGrowth b n).2.1 y hy).1)⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩) hsum
  obtain ⟨i₀, hi₀, heqi⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
    Finset.nonempty_range_add_one (fun i ↦ (a i).1 y)
  obtain ⟨j₀, hj₀, heqj⟩ := Finset.exists_mem_eq_inf' (s := Finset.range (n + 1))
    Finset.nonempty_range_add_one (fun j ↦ (b j).1 y)
  have hsup : (finSupGrowth a n).1 y = (a i₀).1 y := by simp [finSupGrowth, heqi]
  have hinf : (finInfGrowth b n).1 y = (b j₀).1 y := by simp [finInfGrowth, heqj]
  rw [hsup, hinf]
  have hnn : ∀ i j, 0 ≤ (a i).1 y / (b j).1 y := fun i j ↦
    div_nonneg (zero_le_one.trans ((a i).2.1 y hy).1) (zero_le_one.trans ((b j).2.1 y hy).1)
  exact (Finset.single_le_sum (fun j _ ↦ hnn i₀ j) hj₀).trans
    (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j) hi₀)

private lemma strictMono_of_step {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1)) : StrictMono T :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [hT n]

private lemma exists_gt_of_step {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1)) (y : ℝ) :
    ∃ n : ℕ, y < T n := by
  have hlin : ∀ n : ℕ, T 0 + (n : ℝ) ≤ T n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; linarith [hT n]
  obtain ⟨n, hn⟩ := exists_nat_gt (y - T 0)
  exact ⟨n, by linarith [hlin n]⟩

private noncomputable def segInterp (T : ℕ → ℝ) (m : ℕ → ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ((T (n + 1) - y) / (T (n + 1) - T n)) * m n y +
    ((y - T n) / (T (n + 1) - T n)) * m (n + 1) y

private noncomputable def pwInterp (T : ℕ → ℝ) (hT : ∀ n, T n + 1 ≤ T (n + 1))
    (m : ℕ → ℝ → ℝ) (y : ℝ) : ℝ :=
  @ite _ (y < T 0) (Classical.propDecidable _) (m 0 y)
    (segInterp T m (@Nat.find (fun n ↦ y < T n) (fun _ ↦ Classical.propDecidable _)
      (exists_gt_of_step hT y) - 1) y)

private lemma segInterp_mem_Icc_min_max {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1))
    (m : ℕ → ℝ → ℝ) {n : ℕ} {y : ℝ} (hy : y ∈ Set.Icc (T n) (T (n + 1))) :
    min (m n y) (m (n + 1) y) ≤ segInterp T m n y ∧
      segInterp T m n y ≤ max (m n y) (m (n + 1) y) := by
  have hden : 0 < T (n + 1) - T n := by linarith [hT n]
  set t₁ : ℝ := (T (n + 1) - y) / (T (n + 1) - T n)
  set t₂ : ℝ := (y - T n) / (T (n + 1) - T n)
  have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hy.2) hden.le
  have ht₂ : 0 ≤ t₂ := div_nonneg (sub_nonneg.mpr hy.1) hden.le
  have hsum : t₁ + t₂ = 1 := by
    dsimp only [t₁, t₂]
    rw [← add_div, show T (n + 1) - y + (y - T n) = T (n + 1) - T n by ring, div_self hden.ne']
  refine ⟨?_, ?_⟩
  · calc min (m n y) (m (n + 1) y)
        = t₁ * min (m n y) (m (n + 1) y) + t₂ * min (m n y) (m (n + 1) y) := by
            rw [← add_mul, hsum, one_mul]
      _ ≤ t₁ * m n y + t₂ * m (n + 1) y :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ht₁)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) ht₂)
  · calc t₁ * m n y + t₂ * m (n + 1) y
        ≤ t₁ * max (m n y) (m (n + 1) y) + t₂ * max (m n y) (m (n + 1) y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht₁)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₂)
      _ = max (m n y) (m (n + 1) y) := by rw [← add_mul, hsum, one_mul]

private lemma pwInterp_eq_of_le {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1))
    (m : ℕ → ℝ → ℝ) {y : ℝ} (hy : y ≤ T 0) : pwInterp T hT m y = m 0 y := by
  have hsm := strictMono_of_step hT
  rcases hy.lt_or_eq with hlt | rfl
  · simp only [pwInterp, hlt, ↓reduceIte]
  · simp only [pwInterp, lt_irrefl, ↓reduceIte]
    have hfind : @Nat.find (fun n ↦ T 0 < T n) (fun _ ↦ Classical.propDecidable _)
        (exists_gt_of_step hT (T 0)) = 1 := by
      refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) _ 1
        (hsm Nat.zero_lt_one)) ?_
      by_contra hlt
      have h0 : @Nat.find (fun n ↦ T 0 < T n) (fun _ ↦ Classical.propDecidable _)
          (exists_gt_of_step hT (T 0)) = 0 := by omega
      have hsp := @Nat.find_spec (fun n ↦ T 0 < T n) (fun _ ↦ Classical.propDecidable _)
        (exists_gt_of_step hT (T 0))
      rw [h0] at hsp
      exact lt_irrefl _ hsp
    have hpos : (0 : ℝ) < T 1 - T 0 := by linarith [hT 0]
    rw [hfind]
    simp only [Nat.sub_self, segInterp, sub_self, zero_div, zero_mul, add_zero,
      div_self hpos.ne', one_mul]

private lemma pwInterp_eq_of_mem_Icc {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1))
    (m : ℕ → ℝ → ℝ) {n : ℕ} {y : ℝ} (hy : y ∈ Set.Icc (T n) (T (n + 1))) :
    pwInterp T hT m y = segInterp T m n y := by
  have hsm := strictMono_of_step hT
  have hge0 : ¬ y < T 0 := not_lt.mpr ((hsm.monotone (Nat.zero_le n)).trans hy.1)
  simp only [pwInterp, hge0, ↓reduceIte]
  rcases hy.2.lt_or_eq with hlt | rfl
  · have hfind : @Nat.find (fun k ↦ y < T k) (fun _ ↦ Classical.propDecidable _)
        (exists_gt_of_step hT y) = n + 1 := by
      refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) _ (n + 1) hlt) ?_
      by_contra hlt'
      have hle : @Nat.find (fun k ↦ y < T k) (fun _ ↦ Classical.propDecidable _)
          (exists_gt_of_step hT y) ≤ n := by omega
      exact not_lt.mpr ((hsm.monotone hle).trans hy.1)
        (@Nat.find_spec (fun k ↦ y < T k) (fun _ ↦ Classical.propDecidable _)
          (exists_gt_of_step hT y))
    rw [hfind, Nat.add_sub_cancel]
  · have hfind : @Nat.find (fun k ↦ T (n + 1) < T k) (fun _ ↦ Classical.propDecidable _)
        (exists_gt_of_step hT (T (n + 1))) = n + 2 := by
      refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) _ (n + 2)
        (hsm (Nat.lt_succ_self (n + 1)))) ?_
      by_contra hlt'
      have hle : @Nat.find (fun k ↦ T (n + 1) < T k) (fun _ ↦ Classical.propDecidable _)
          (exists_gt_of_step hT (T (n + 1))) ≤ n + 1 := by omega
      exact not_lt.mpr (hsm.monotone hle)
        (@Nat.find_spec (fun k ↦ T (n + 1) < T k) (fun _ ↦ Classical.propDecidable _)
          (exists_gt_of_step hT (T (n + 1))))
    have hp1 : (0 : ℝ) < T (n + 2) - T (n + 1) := by linarith [hT (n + 1)]
    have hp2 : (0 : ℝ) < T (n + 1) - T n := by linarith [hT n]
    rw [hfind, show n + 2 - 1 = n + 1 by omega]
    simp only [segInterp, sub_self, zero_div, zero_mul, add_zero, zero_add,
      div_self hp1.ne', div_self hp2.ne', one_mul]

private lemma exists_mem_Icc_of_ge {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1))
    {N : ℕ} {y : ℝ} (hy : T N ≤ y) :
    ∃ n : ℕ, N ≤ n ∧ y ∈ Set.Icc (T n) (T (n + 1)) := by
  classical
  have hsm := strictMono_of_step hT
  let idx := Nat.find (exists_gt_of_step hT y)
  have hspec : y < T idx := Nat.find_spec (exists_gt_of_step hT y)
  have hN_lt : N < idx := hsm.lt_iff_lt.mp (hy.trans_lt hspec)
  refine ⟨idx - 1, by omega, ?_, by rw [show idx - 1 + 1 = idx by omega]; exact hspec.le⟩
  by_contra hlt
  exact Nat.find_min (exists_gt_of_step hT y) (show idx - 1 < idx by omega) (not_le.mp hlt)

private lemma continuous_pwInterp {T : ℕ → ℝ} (hT : ∀ n, T n + 1 ≤ T (n + 1))
    {m : ℕ → ℝ → ℝ} (hm : ∀ n, Continuous (m n)) : Continuous (pwInterp T hT m) := by
  have hsm := strictMono_of_step hT
  have hseg_cont : ∀ n, Continuous (segInterp T m n) := fun n ↦
    (((continuous_const.sub continuous_id).div_const _).mul (hm n)).add
      (((continuous_id.sub continuous_const).div_const _).mul (hm (n + 1)))
  rw [continuous_iff_continuousAt]
  intro y₀
  by_cases hlt0 : y₀ < T 0
  · exact ((hm 0).continuousAt).congr <|
      Filter.mem_of_superset (Iio_mem_nhds hlt0) fun y hy ↦ (pwInterp_eq_of_le hT m hy.le).symm
  · obtain ⟨n, -, hn_le, hn_hi⟩ := exists_mem_Icc_of_ge hT (N := 0) (not_lt.mp hlt0)
    have hcase : ∀ k : ℕ, y₀ = T k → ContinuousAt (pwInterp T hT m) y₀ := by
      rintro k rfl
      refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
      · cases k with
        | zero =>
          exact (((hm 0).continuousWithinAt (s := Set.Iic (T 0))).congr
            (fun y hy ↦ pwInterp_eq_of_le hT m hy) (pwInterp_eq_of_le hT m le_rfl)).mono
            Set.Iio_subset_Iic_self
        | succ k' =>
          have hmem : Set.Icc (T k') (T (k' + 1)) ∈ 𝓝[≤] (T (k' + 1)) :=
            Icc_mem_nhdsLE (hsm (Nat.lt_succ_self k'))
          exact (((hseg_cont k').continuousWithinAt.mono_of_mem_nhdsWithin
              hmem).congr_of_eventuallyEq
            (Filter.mem_of_superset hmem fun y hy ↦ pwInterp_eq_of_mem_Icc hT m hy)
            (pwInterp_eq_of_mem_Icc hT m ⟨(hsm (Nat.lt_succ_self k')).le, le_rfl⟩)).mono
            Set.Iio_subset_Iic_self
      · have hmem : Set.Icc (T k) (T (k + 1)) ∈ 𝓝[≥] (T k) :=
          Icc_mem_nhdsGE (hsm (Nat.lt_succ_self k))
        exact (((hseg_cont k).continuousWithinAt.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
          (Filter.mem_of_superset hmem fun y hy ↦ pwInterp_eq_of_mem_Icc hT m hy)
          (pwInterp_eq_of_mem_Icc hT m ⟨le_rfl, (hsm (Nat.lt_succ_self k)).le⟩)).mono
          Set.Ioi_subset_Ici_self
    rcases hn_le.lt_or_eq with hgt | heq
    · rcases hn_hi.lt_or_eq with hlt | heq'
      · exact ((hseg_cont n).continuousAt).congr <|
          Filter.mem_of_superset (Ioo_mem_nhds hgt hlt) fun y hy ↦
            (pwInterp_eq_of_mem_Icc hT m ⟨hy.1.le, hy.2.le⟩).symm
      · exact hcase (n + 1) heq'
    · exact hcase n heq.symm

private lemma finSupGrowth_mono (a : ℕ → GrowthFun) {k n : ℕ} (hkn : k ≤ n) (y : ℝ) :
    (finSupGrowth a k).1 y ≤ (finSupGrowth a n).1 y := by
  have h1 : (finSupGrowth a k).1 y =
      (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ (a i).1 y) := by
    simp [finSupGrowth]
  have h2 : (finSupGrowth a n).1 y =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ (a i).1 y) := by
    simp [finSupGrowth]
  rw [h1, h2]
  exact Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (f := fun i ↦ (a i).1 y)
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))

private lemma finInfGrowth_anti (b : ℕ → GrowthFun) {k n : ℕ} (hkn : k ≤ n) (y : ℝ) :
    (finInfGrowth b n).1 y ≤ (finInfGrowth b k).1 y := by
  have h1 : (finInfGrowth b n).1 y =
      (Finset.range (n + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (b j).1 y) := by
    simp [finInfGrowth]
  have h2 : (finInfGrowth b k).1 y =
      (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ (b j).1 y) := by
    simp [finInfGrowth]
  rw [h1, h2]
  exact Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le (f := fun j ↦ (b j).1 y)
    (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))

private lemma sqrt_div_geomMean_le {u v : ℝ} {n : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huv : u / v ≤ 1 / ((n + 1 : ℝ) ^ 2)) :
    u / Real.sqrt (u * v) ≤ 1 / (n + 1 : ℝ) ∧ Real.sqrt (u * v) / v ≤ 1 / (n + 1 : ℝ) := by
  have hsq_le : Real.sqrt (u / v) ≤ 1 / (n + 1 : ℝ) :=
    (Real.sqrt_le_sqrt huv).trans_eq <| by
      rw [one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n + 1), one_div]
  have h1 : u / Real.sqrt (u * v) = Real.sqrt (u / v) := by
    rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le]
    have hsq := Real.mul_self_sqrt hu.le
    field_simp [(Real.sqrt_pos.mpr hu).ne', (Real.sqrt_pos.mpr hv).ne']; linarith
  have h2 : Real.sqrt (u * v) / v = Real.sqrt (u / v) := by
    rw [Real.sqrt_div hu.le, Real.sqrt_mul hu.le]
    have hsq := Real.mul_self_sqrt hv.le
    field_simp [(Real.sqrt_pos.mpr hv).ne']; linarith
  exact ⟨h1 ▸ hsq_le, h2 ▸ hsq_le⟩

private lemma exists_growthFun_between {A B : Set GrowthFun}
    (hAc : A.Countable) (hBc : B.Countable) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, GrowthLT a b) :
    ∃ c : GrowthFun, (∀ a ∈ A, GrowthLT a c) ∧ (∀ b ∈ B, GrowthLT c b) := by
  obtain ⟨a₀, ha₀⟩ := hAc.exists_surjective hAne
  obtain ⟨b₀, hb₀⟩ := hBc.exists_surjective hBne
  let a : ℕ → GrowthFun := fun n ↦ (a₀ n).1
  let b : ℕ → GrowthFun := fun n ↦ (b₀ n).1
  have hab : ∀ i j, GrowthLT (a i) (b j) := fun i j ↦ hAB _ (a₀ i).2 _ (b₀ j).2
  let aBar : ℕ → GrowthFun := finSupGrowth a
  let bBar : ℕ → GrowthFun := finInfGrowth b
  have hR_ex : ∀ n : ℕ, ∃ R : ℝ, 1 ≤ R ∧
      ∀ y : ℝ, R ≤ y →
        (aBar n).1 y / (bBar n).1 y ≤ 1 / ((n + 1 : ℝ) ^ 2) ∧
        (aBar (n + 1)).1 y / (bBar (n + 1)).1 y ≤ 1 / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) := by positivity
    obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (growthLT_finSup_finInf hab n) _ hpos
    obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp (growthLT_finSup_finInf hab (n + 1)) _ hpos
    refine ⟨max 1 (max R₁ R₂), le_max_left _ _, fun y hy ↦ ⟨?_, ?_⟩⟩
    · have hlt := hR₁ y ((le_max_left R₁ R₂).trans ((le_max_right 1 _).trans hy))
      rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
    · have hlt := hR₂ y ((le_max_right R₁ R₂).trans ((le_max_right 1 _).trans hy))
      rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
  choose R hR1 hRbound using hR_ex
  let T : ℕ → ℝ := Nat.rec (R 0) (fun n tn ↦ max (tn + 1) (R (n + 1)))
  have hT_step : ∀ n : ℕ, T n + 1 ≤ T (n + 1) := fun n ↦ le_max_left _ _
  have hT_ge_R : ∀ n : ℕ, R n ≤ T n := fun n ↦ by cases n <;> simp [T]
  let m : ℕ → ℝ → ℝ := fun n y ↦ Real.sqrt ((aBar n).1 y * (bBar n).1 y)
  have hm_bounds : ∀ n y, 1 ≤ y → 1 ≤ m n y ∧ m n y ≤ y := fun n y hy ↦ by
    have ha1 := (aBar n).2.1 y hy; have hb1 := (bBar n).2.1 y hy
    refine ⟨?_, Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hy, by nlinarith⟩⟩
    have h1 := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (aBar n).1 y * (bBar n).1 y by nlinarith)
    rwa [Real.sqrt_one] at h1
  let cFun : ℝ → ℝ := pwInterp T hT_step m
  have hc_bounds : ∀ y : ℝ, 1 ≤ y → 1 ≤ cFun y ∧ cFun y ≤ y := fun y hy ↦ by
    dsimp only [cFun]
    by_cases hle0 : y ≤ T 0
    · rw [pwInterp_eq_of_le hT_step m hle0]; exact hm_bounds 0 y hy
    · obtain ⟨n, -, hIcc⟩ := exists_mem_Icc_of_ge hT_step (N := 0) (not_le.mp hle0).le
      rw [pwInterp_eq_of_mem_Icc hT_step m hIcc]
      have hseg := segInterp_mem_Icc_min_max hT_step m hIcc
      exact ⟨(le_min (hm_bounds n y hy).1 (hm_bounds (n + 1) y hy).1).trans hseg.1,
        hseg.2.trans (max_le (hm_bounds n y hy).2 (hm_bounds (n + 1) y hy).2)⟩
  have hratio_left : ∀ k : ℕ, Tendsto (fun y : ℝ ↦ (a k).1 y / cFun y) atTop (nhds 0) := by
    intro k; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨T (max k N₀), fun y hy ↦ ?_⟩
    obtain ⟨n, hNn, hIcc⟩ := exists_mem_Icc_of_ge hT_step hy
    have hy1 : 1 ≤ y := ((hR1 n).trans (hT_ge_R n)).trans hIcc.1
    have hkn : k ≤ n := (le_max_left k N₀).trans hNn
    have hbd := hRbound n y ((hT_ge_R n).trans hIcc.1)
    have hseg : min (m n y) (m (n + 1) y) ≤ cFun y := by
      dsimp only [cFun]; rw [pwInterp_eq_of_mem_Icc hT_step m hIcc]
      exact (segInterp_mem_Icc_min_max hT_step m hIcc).1
    have hmin_pos : 0 < min (m n y) (m (n + 1) y) :=
      lt_min (lt_of_lt_of_le zero_lt_one (hm_bounds n y hy1).1)
        (lt_of_lt_of_le zero_lt_one (hm_bounds (n + 1) y hy1).1)
    have hak_le : (a k).1 y ≤ (aBar k).1 y :=
      (Finset.le_sup' (f := fun i ↦ (a i).1) (Finset.mem_range.mpr (Nat.lt_succ_self k))) y
    have hinv : 1 / (n + 1 : ℝ) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((le_max_right k N₀).trans hNn))).trans_lt hN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (zero_le_one.trans ((a k).2.1 y hy1).1) (zero_le_one.trans (hc_bounds y hy1).1))]
    refine ((div_le_div_of_nonneg_left (zero_le_one.trans ((a k).2.1 y hy1).1) hmin_pos hseg).trans
      ?_).trans_lt hinv
    rcases le_total (m n y) (m (n + 1) y) with hle | hle
    · rw [min_eq_left hle]
      exact (div_le_div_of_nonneg_right (hak_le.trans (finSupGrowth_mono a hkn y))
        (zero_le_one.trans (hm_bounds n y hy1).1)).trans
        (sqrt_div_geomMean_le (lt_of_lt_of_le zero_lt_one ((aBar n).2.1 y hy1).1)
          (lt_of_lt_of_le zero_lt_one ((bBar n).2.1 y hy1).1) hbd.1).1
    · rw [min_eq_right hle]
      exact (div_le_div_of_nonneg_right
        (hak_le.trans (finSupGrowth_mono a (hkn.trans (Nat.le_succ n)) y))
        (zero_le_one.trans (hm_bounds (n + 1) y hy1).1)).trans
        (sqrt_div_geomMean_le (lt_of_lt_of_le zero_lt_one ((aBar (n + 1)).2.1 y hy1).1)
          (lt_of_lt_of_le zero_lt_one ((bBar (n + 1)).2.1 y hy1).1) hbd.2).1
  have hratio_right : ∀ k : ℕ, Tendsto (fun y : ℝ ↦ cFun y / (b k).1 y) atTop (nhds 0) := by
    intro k; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨T (max k N₀), fun y hy ↦ ?_⟩
    obtain ⟨n, hNn, hIcc⟩ := exists_mem_Icc_of_ge hT_step hy
    have hy1 : 1 ≤ y := ((hR1 n).trans (hT_ge_R n)).trans hIcc.1
    have hkn : k ≤ n := (le_max_left k N₀).trans hNn
    have hbd := hRbound n y ((hT_ge_R n).trans hIcc.1)
    have hseg : cFun y ≤ max (m n y) (m (n + 1) y) := by
      dsimp only [cFun]; rw [pwInterp_eq_of_mem_Icc hT_step m hIcc]
      exact (segInterp_mem_Icc_min_max hT_step m hIcc).2
    have hbk_ge : (bBar k).1 y ≤ (b k).1 y :=
      (Finset.inf'_le (f := fun j ↦ (b j).1) (Finset.mem_range.mpr (Nat.lt_succ_self k))) y
    have hinv : 1 / (n + 1 : ℝ) < ε :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ ((le_max_right k N₀).trans hNn))).trans_lt hN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
      (zero_le_one.trans (hc_bounds y hy1).1) (zero_le_one.trans ((b k).2.1 y hy1).1))]
    refine ((div_le_div_of_nonneg_right hseg (zero_le_one.trans ((b k).2.1 y hy1).1)).trans
      ?_).trans_lt hinv
    rcases le_total (m n y) (m (n + 1) y) with hle | hle
    · rw [max_eq_right hle]
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (lt_of_lt_of_le zero_lt_one ((bBar (n + 1)).2.1 y hy1).1)
        ((finInfGrowth_anti b (hkn.trans (Nat.le_succ n)) y).trans hbk_ge)).trans
        (sqrt_div_geomMean_le (lt_of_lt_of_le zero_lt_one ((aBar (n + 1)).2.1 y hy1).1)
          (lt_of_lt_of_le zero_lt_one ((bBar (n + 1)).2.1 y hy1).1) hbd.2).2
    · rw [max_eq_left hle]
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (lt_of_lt_of_le zero_lt_one ((bBar n).2.1 y hy1).1)
        ((finInfGrowth_anti b hkn y).trans hbk_ge)).trans
        (sqrt_div_geomMean_le (lt_of_lt_of_le zero_lt_one ((aBar n).2.1 y hy1).1)
          (lt_of_lt_of_le zero_lt_one ((bBar n).2.1 y hy1).1) hbd.1).2
  have hc_tendsto : Tendsto cFun atTop atTop := by
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hratio_left 0)) 1 zero_lt_one
    refine tendsto_atTop_mono' atTop
      (Filter.eventually_atTop.mpr ⟨max 1 M, fun y hy ↦ ?_⟩) (a 0).2.2
    have hlt := hM y ((le_max_right 1 M).trans hy)
    rw [Real.dist_eq, sub_zero] at hlt
    exact (div_le_one (lt_of_lt_of_le zero_lt_one (hc_bounds y ((le_max_left 1 M).trans hy)).1)).mp
      ((le_abs_self _).trans hlt.le)
  let c : GrowthFun := ⟨⟨cFun, continuous_pwInterp hT_step fun n ↦
    ((aBar n).1.continuous.mul (bBar n).1.continuous).sqrt⟩, hc_bounds, hc_tendsto⟩
  refine ⟨c, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨k, hk⟩ := ha₀ ⟨g, hg⟩
    have hkg : a k = g := congrArg Subtype.val hk
    change Tendsto (fun y ↦ g.1 y / cFun y) atTop (nhds 0)
    rw [← hkg]; exact hratio_left k
  · obtain ⟨k, hk⟩ := hb₀ ⟨g, hg⟩
    have hkg : b k = g := congrArg Subtype.val hk
    change Tendsto (fun y ↦ cFun y / g.1 y) atTop (nhds 0)
    rw [← hkg]; exact hratio_right k

private abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).ord.ToType

private lemma countable_Iio_omega1 (β : Omega1) : (Set.Iio β).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
  have hcard := Cardinal.lt_ord.mp (Ordinal.typein_lt_self (o := (Cardinal.aleph.{0} 1).ord) β)
  rwa [Ordinal.card_typein] at hcard

private def restrictSeq {β γ : Omega1} (hγ : γ < β) (s : Set.Iio β → Bool) : Set.Iio γ → Bool :=
  fun ⟨δ, hδ⟩ ↦ s ⟨δ, hδ.trans hγ⟩

private noncomputable def growthTreeStep (β : Omega1)
    (rec : ∀ γ : Omega1, γ < β → (Set.Iio γ → Bool) → GrowthFun)
    (s : Set.Iio β → Bool) : GrowthFun := by
  classical
  let A : Set GrowthFun :=
    insert growthBot {g | ∃ (γ : Omega1) (hγ : γ < β),
      s ⟨γ, hγ⟩ = true ∧ g = rec γ hγ (restrictSeq hγ s)}
  let B : Set GrowthFun :=
    insert growthTop {g | ∃ (γ : Omega1) (hγ : γ < β),
      s ⟨γ, hγ⟩ = false ∧ g = rec γ hγ (restrictSeq hγ s)}
  have : Countable (Set.Iio β) := (countable_Iio_omega1 β).to_subtype
  have hAc : A.Countable := (Set.countable_singleton growthBot).union <|
    (Set.countable_range fun γ : Set.Iio β ↦ rec γ.1 γ.2 (restrictSeq γ.2 s)).mono fun g hg ↦ by
      rcases hg with ⟨γ, hγ, -, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩
  have hBc : B.Countable := (Set.countable_singleton growthTop).union <|
    (Set.countable_range fun γ : Set.Iio β ↦ rec γ.1 γ.2 (restrictSeq γ.2 s)).mono fun g hg ↦ by
      rcases hg with ⟨γ, hγ, -, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩
  exact if h : ∀ a ∈ A, ∀ b ∈ B, GrowthLT a b then
    (exists_growthFun_between hAc hBc ⟨growthBot, Or.inl rfl⟩ ⟨growthTop, Or.inl rfl⟩ h).choose
  else growthBot

private noncomputable def growthTree : ∀ β : Omega1, (Set.Iio β → Bool) → GrowthFun :=
  (wellFounded_lt (α := Omega1)).fix growthTreeStep

private lemma growthTree_spec :
    ∀ (β : Omega1) (s : Set.Iio β → Bool),
      (GrowthLT growthBot (growthTree β s) ∧ GrowthLT (growthTree β s) growthTop) ∧
      ∀ (γ : Omega1) (hγ : γ < β),
        (s ⟨γ, hγ⟩ = true → GrowthLT (growthTree γ (restrictSeq hγ s)) (growthTree β s)) ∧
        (s ⟨γ, hγ⟩ = false → GrowthLT (growthTree β s) (growthTree γ (restrictSeq hγ s))) := by
  intro β
  refine (wellFounded_lt (α := Omega1)).induction
    (C := fun β ↦ ∀ s : Set.Iio β → Bool,
      (GrowthLT growthBot (growthTree β s) ∧ GrowthLT (growthTree β s) growthTop) ∧
      ∀ (γ : Omega1) (hγ : γ < β),
        (s ⟨γ, hγ⟩ = true → GrowthLT (growthTree γ (restrictSeq hγ s)) (growthTree β s)) ∧
        (s ⟨γ, hγ⟩ = false → GrowthLT (growthTree β s) (growthTree γ (restrictSeq hγ s)))) β ?_
  intro β ih s
  let A : Set GrowthFun :=
    insert growthBot {g | ∃ (γ : Omega1) (hγ : γ < β),
      s ⟨γ, hγ⟩ = true ∧ g = growthTree γ (restrictSeq hγ s)}
  let B : Set GrowthFun :=
    insert growthTop {g | ∃ (γ : Omega1) (hγ : γ < β),
      s ⟨γ, hγ⟩ = false ∧ g = growthTree γ (restrictSeq hγ s)}
  have hAB : ∀ a ∈ A, ∀ b ∈ B, GrowthLT a b := by
    rintro a (rfl | ⟨γ₁, hγ₁, hs₁, rfl⟩) b (rfl | ⟨γ₂, hγ₂, hs₂, rfl⟩)
    · exact growthLT_bot_top
    · exact (ih γ₂ hγ₂ (restrictSeq hγ₂ s)).1.1
    · exact (ih γ₁ hγ₁ (restrictSeq hγ₁ s)).1.2
    · rcases lt_trichotomy γ₁ γ₂ with h12 | rfl | h21
      · exact ((ih γ₂ hγ₂ (restrictSeq hγ₂ s)).2 γ₁ h12).1 hs₁
      · rw [hs₁] at hs₂; exact absurd hs₂ (by decide)
      · exact ((ih γ₁ hγ₁ (restrictSeq hγ₁ s)).2 γ₂ h21).2 hs₂
  have hfix : growthTree β s = growthTreeStep β (fun γ _ ↦ growthTree γ) s := by
    rw [growthTree, WellFounded.fix_eq]
  rw [hfix]
  unfold growthTreeStep
  dsimp only
  split_ifs with hcond
  · have : Countable (Set.Iio β) := (countable_Iio_omega1 β).to_subtype
    have hAc : A.Countable := (Set.countable_singleton growthBot).union <|
      (Set.countable_range fun γ : Set.Iio β ↦ growthTree γ.1 (restrictSeq γ.2 s)).mono
        fun g hg ↦ by rcases hg with ⟨γ, hγ, -, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩
    have hBc : B.Countable := (Set.countable_singleton growthTop).union <|
      (Set.countable_range fun γ : Set.Iio β ↦ growthTree γ.1 (restrictSeq γ.2 s)).mono
        fun g hg ↦ by rcases hg with ⟨γ, hγ, -, rfl⟩; exact ⟨⟨γ, hγ⟩, rfl⟩
    have hspec :=
      (exists_growthFun_between hAc hBc ⟨growthBot, Or.inl rfl⟩ ⟨growthTop, Or.inl rfl⟩
        hcond).choose_spec
    exact ⟨⟨hspec.1 growthBot (Or.inl rfl), hspec.2 growthTop (Or.inl rfl)⟩,
      fun γ hγ ↦ ⟨fun ht ↦ hspec.1 _ (Or.inr ⟨γ, hγ, ht, rfl⟩),
        fun hf ↦ hspec.2 _ (Or.inr ⟨γ, hγ, hf, rfl⟩)⟩⟩
  · exact absurd hAB hcond

section PrimeChainCard

variable {X : Type*} [TopologicalSpace X]

private noncomputable def growthMap (f₀ : C(X, ℝ)) (hf₀ : ∀ x : X, 0 ≤ f₀ x) (g : GrowthFun) :
    C(X, ℝ) :=
  ⟨fun x ↦ if f₀ x ≤ 0 then 0 else Real.exp (-g.1 (-Real.log (f₀ x))), by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : 0 < f₀ x₀
    · have hcont : ContinuousAt (fun x ↦ Real.exp (-g.1 (-Real.log (f₀ x)))) x₀ :=
        Real.continuous_exp.continuousAt.comp
          (g.1.continuous.continuousAt.comp
            ((Real.continuousAt_log hx₀.ne').comp f₀.continuous.continuousAt).neg).neg
      exact hcont.congr <| Filter.mem_of_superset
        ((isOpen_lt continuous_const f₀.continuous).mem_nhds hx₀) fun x hx ↦ by
          have hx' : 0 < f₀ x := hx
          change _ = _
          simp only [not_le.mpr hx', ↓reduceIte]
    · have hx₀0 : f₀ x₀ = 0 := le_antisymm (not_lt.mp hx₀) (hf₀ x₀)
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp g.2.2)) ε hε
      have hU : {x : X | f₀ x < Real.exp (-M)} ∈ 𝓝 x₀ :=
        (isOpen_lt f₀.continuous continuous_const).mem_nhds
          (by change f₀ x₀ < Real.exp (-M); rw [hx₀0]; exact Real.exp_pos _)
      filter_upwards [hU] with x hx
      have hx' : f₀ x < Real.exp (-M) := hx
      have hval₀ : (if f₀ x₀ ≤ 0 then (0 : ℝ) else Real.exp (-g.1 (-Real.log (f₀ x₀)))) = 0 := by
        simp [hx₀0]
      rw [hval₀, Real.dist_eq, sub_zero]
      split_ifs with hfx
      · simpa using hε
      · have hlog_lt : Real.log (f₀ x) < -M := by
          simpa using Real.log_lt_log (not_le.mp hfx) hx'
        simpa [Real.dist_eq] using hM (-Real.log (f₀ x)) (by linarith)⟩

private lemma growthMap_nonneg {f₀ : C(X, ℝ)} (hf₀ : ∀ x : X, 0 ≤ f₀ x) (g : GrowthFun) (x : X) :
    0 ≤ growthMap f₀ hf₀ g x := by
  change 0 ≤ if f₀ x ≤ 0 then (0 : ℝ) else Real.exp (-g.1 (-Real.log (f₀ x)))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma growthMap_zeroSet {f₀ : C(X, ℝ)} (hf₀ : ∀ x : X, 0 ≤ f₀ x) (g : GrowthFun) :
    (growthMap f₀ hf₀ g).zeroSet = f₀.zeroSet := by
  ext x
  simp only [mem_zeroSet_iff, growthMap, ContinuousMap.coe_mk]
  split_ifs with hfx
  · exact ⟨fun _ ↦ le_antisymm hfx (hf₀ x), fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim ((Real.exp_pos _).ne' h), fun h ↦ False.elim (hfx h.le)⟩

private lemma le_growthMap {f₀ : C(X, ℝ)} (hf₀ : ∀ x : X, 0 ≤ f₀ x)
    (hf₀_le : ∀ x : X, f₀ x ≤ Real.exp (-1)) (g : GrowthFun) :
    f₀ ≤ growthMap f₀ hf₀ g := by
  intro x
  change f₀ x ≤ if f₀ x ≤ 0 then (0 : ℝ) else Real.exp (-g.1 (-Real.log (f₀ x)))
  split_ifs with hfx
  · exact hfx
  · have hpos : 0 < f₀ x := not_le.mp hfx
    have hlog_le : Real.log (f₀ x) ≤ -1 := by simpa using Real.log_le_log hpos (hf₀_le x)
    have hg_le := (g.2.1 (-Real.log (f₀ x)) (by linarith)).2
    calc f₀ x = Real.exp (Real.log (f₀ x)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (-g.1 (-Real.log (f₀ x))) := Real.exp_le_exp.mpr (by linarith)

private noncomputable def growthRatioMap (f₀ : C(X, ℝ)) (hf₀ : ∀ x : X, 0 ≤ f₀ x)
    (u : C(X, ℝ)) {h g : GrowthFun} (hhg : GrowthLT h g) (n : ℕ) : C(X, ℝ) :=
  ⟨fun x ↦ if f₀ x ≤ 0 then 0 else |u x| * growthMap f₀ hf₀ g x / (growthMap f₀ hf₀ h x) ^ n, by
    have hdiv_tendsto :
        Tendsto (fun y : ℝ ↦ Real.exp ((n : ℝ) * h.1 y - g.1 y)) atTop (nhds 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hlin : Tendsto (fun y : ℝ ↦ (n : ℝ) * (h.1 y / g.1 y) - 1) atTop (nhds (-1)) := by
        simpa using (hhg.const_mul (n : ℝ)).sub_const 1
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlin) (1 / 2) (by norm_num)
      refine tendsto_atBot_mono' atTop (Filter.eventually_atTop.mpr ⟨max 1 M₀, fun y hy ↦ ?_⟩)
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) g.2.2)
      have hg_pos : 0 < g.1 y :=
        lt_of_lt_of_le zero_lt_one (g.2.1 y ((le_max_left 1 M₀).trans hy)).1
      have hdist := hM₀ y ((le_max_right 1 M₀).trans hy)
      rw [Real.dist_eq] at hdist
      have hmul := mul_le_mul_of_nonneg_right
        (show (n : ℝ) * (h.1 y / g.1 y) - 1 ≤ -(1 / 2) by linarith [(abs_lt.mp hdist).2])
        hg_pos.le
      have hsimp : ((n : ℝ) * (h.1 y / g.1 y) - 1) * g.1 y = (n : ℝ) * h.1 y - g.1 y := by
        field_simp [hg_pos.ne']
      linarith
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : 0 < f₀ x₀
    · have hhx₀ : (growthMap f₀ hf₀ h x₀) ^ n ≠ 0 := by
        have : growthMap f₀ hf₀ h x₀ = Real.exp (-h.1 (-Real.log (f₀ x₀))) := by
          simp [growthMap, not_le.mpr hx₀]
        rw [this]; exact pow_ne_zero n (Real.exp_pos _).ne'
      exact ((u.continuous.abs.continuousAt.mul
        (growthMap f₀ hf₀ g).continuous.continuousAt).div
        ((growthMap f₀ hf₀ h).continuous.pow n).continuousAt hhx₀).congr <|
        Filter.mem_of_superset ((isOpen_lt continuous_const f₀.continuous).mem_nhds hx₀)
          fun x hx ↦ by
            have hx' : 0 < f₀ x := hx
            change _ = _
            simp only [not_le.mpr hx', ↓reduceIte, Pi.div_apply, Pi.mul_apply, Pi.pow_apply]
    · have hx₀0 : f₀ x₀ = 0 := le_antisymm (not_lt.mp hx₀) (hf₀ x₀)
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      let C : ℝ := |u x₀| + 1
      have hC : 0 < C := by positivity
      have hU₁ : {x : X | |u x| < C} ∈ 𝓝 x₀ :=
        (isOpen_lt u.continuous.abs continuous_const).mem_nhds
          (by change |u x₀| < C; dsimp [C]; linarith)
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hdiv_tendsto (ε / C) (div_pos hε hC)
      have hU₂ : {x : X | f₀ x < Real.exp (-M₀)} ∈ 𝓝 x₀ :=
        (isOpen_lt f₀.continuous continuous_const).mem_nhds
          (by change f₀ x₀ < Real.exp (-M₀); rw [hx₀0]; exact Real.exp_pos _)
      filter_upwards [Filter.inter_mem hU₁ hU₂] with x ⟨hux, hfx⟩
      have hux' : |u x| < C := hux; have hfx' : f₀ x < Real.exp (-M₀) := hfx
      have h0 : (if f₀ x₀ ≤ 0 then (0 : ℝ) else
          |u x₀| * growthMap f₀ hf₀ g x₀ / (growthMap f₀ hf₀ h x₀) ^ n) = 0 := by simp [hx₀0]
      rw [h0, Real.dist_eq, sub_zero]
      split_ifs with hfx0
      · simpa using hε
      · have hlog_lt : Real.log (f₀ x) < -M₀ := by
          simpa using Real.log_lt_log (not_le.mp hfx0) hfx'
        have hratio : growthMap f₀ hf₀ g x / (growthMap f₀ hf₀ h x) ^ n =
            Real.exp ((n : ℝ) * h.1 (-Real.log (f₀ x)) - g.1 (-Real.log (f₀ x))) := by
          simp only [growthMap, ContinuousMap.coe_mk, hfx0, ↓reduceIte,
            ← Real.exp_nat_mul, ← Real.exp_sub]
          congr 1; ring
        have hlt := hM₀ (-Real.log (f₀ x)) (by linarith)
        rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hlt
        rw [mul_div_assoc, hratio,
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
        calc |u x| * Real.exp ((n : ℝ) * h.1 (-Real.log (f₀ x)) - g.1 (-Real.log (f₀ x)))
            ≤ C * Real.exp ((n : ℝ) * h.1 (-Real.log (f₀ x)) - g.1 (-Real.log (f₀ x))) :=
              mul_le_mul_of_nonneg_right hux'.le (Real.exp_pos _).le
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC
          _ = ε := mul_div_cancel₀ ε hC.ne'⟩

private lemma exists_prime_separating_growthMap {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsMaximal) (hPM : P ≤ M)
    {f₀ : C(X, ℝ)} (hf₀ : ∀ x : X, 0 ≤ f₀ x) (hf₀_le : ∀ x : X, f₀ x ≤ Real.exp (-1))
    (hf₀M : f₀ ∈ M) (hf₀P : f₀ ∉ P) {h g : GrowthFun} (hhg : GrowthLT h g) :
    ∃ Q ∈ primeIdealsBetween P M, growthMap f₀ hf₀ g ∈ Q ∧ growthMap f₀ hf₀ h ∉ Q := by
  have hgM : growthMap f₀ hf₀ g ∈ M :=
    (isZIdeal_iff_isZeroSetZIdeal.mp hM.isZIdeal) (growthMap_zeroSet hf₀ g).symm.subset hf₀M
  have hhP : growthMap f₀ hf₀ h ∉ P := fun hh_mem ↦
    hf₀P ((isAbsolutelyConvex_of_isPrime hP).of_le_of_nonneg hf₀ (le_growthMap hf₀ hf₀_le h) hh_mem)
  have hdisj : Disjoint ((P ⊔ Ideal.span {growthMap f₀ hf₀ g} : Ideal C(X, ℝ)) : Set C(X, ℝ))
      (Submonoid.powers (growthMap f₀ hf₀ h) : Set C(X, ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ hmem ⟨n, rfl⟩
    dsimp only at hmem
    cases n with
    | zero =>
      rw [pow_zero] at hmem
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M ((sup_le hPM (Ideal.span_le.mpr
        (Set.singleton_subset_iff.mpr hgM))) hmem) isUnit_one)
    | succ k =>
      set n := k + 1
      obtain ⟨p, hpP, _, hqspan, hpq⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hqspan
      let s : C(X, ℝ) := growthRatioMap f₀ hf₀ u hhg n
      let w : C(X, ℝ) := (0 : C(X, ℝ)) ⊔ (1 - s)
      have hle_p : (growthMap f₀ hf₀ h) ^ n * w ≤ |p| := fun x ↦ by
        change (growthMap f₀ hf₀ h x) ^ n * max 0 (1 - s x) ≤ |p x|
        by_cases hfx : f₀ x ≤ 0
        · rw [show growthMap f₀ hf₀ h x = 0 by simp [growthMap, hfx],
            zero_pow (Nat.succ_ne_zero k), zero_mul]
          exact abs_nonneg _
        · have hpow_pos : 0 < (growthMap f₀ hf₀ h x) ^ n :=
            pow_pos (by
              simp only [growthMap, ContinuousMap.coe_mk, hfx, ↓reduceIte]
              exact Real.exp_pos _) n
          rcases le_total (0 : ℝ) (1 - s x) with h1s | h1s
          · rw [max_eq_right h1s]
            have hpt : p x + growthMap f₀ hf₀ g x * u x = (growthMap f₀ hf₀ h x) ^ n := by
              simpa [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
                using DFunLike.congr_fun hpq x
            rw [show s x = |u x| * growthMap f₀ hf₀ g x / (growthMap f₀ hf₀ h x) ^ n by
                simp [s, growthRatioMap, hfx], mul_sub, mul_one, mul_div_cancel₀ _ hpow_pos.ne']
            have hub : u x * growthMap f₀ hf₀ g x ≤ |u x| * growthMap f₀ hf₀ g x :=
              mul_le_mul_of_nonneg_right (le_abs_self (u x)) (growthMap_nonneg hf₀ g x)
            exact (by linarith :
              (growthMap f₀ hf₀ h x) ^ n - |u x| * growthMap f₀ hf₀ g x ≤ p x).trans
              (le_abs_self (p x))
          · rw [max_eq_left h1s, mul_zero]; exact abs_nonneg _
      have hmul_P : (growthMap f₀ hf₀ h) ^ n * w ∈ P :=
        (isAbsolutelyConvex_of_isPrime hP).of_le_of_nonneg
          (fun x ↦ mul_nonneg (pow_nonneg (growthMap_nonneg hf₀ h x) n)
            (le_sup_left (a := (0 : ℝ))))
          hle_p ((isAbsolutelyConvex_of_isPrime hP).abs_mem hpP)
      have hwP : w ∈ P :=
        (hP.mem_or_mem hmul_P).resolve_left fun hpow ↦ hhP (hP.mem_of_pow_mem n hpow)
      have hzM : f₀ ^ 2 + w ^ 2 ∈ M := M.add_mem
        (by simpa [sq] using M.mul_mem_left f₀ hf₀M)
        (by simpa [sq] using M.mul_mem_left w (hPM hwP))
      have hz_unit : IsUnit (f₀ ^ 2 + w ^ 2) := (isUnit_iff_forall_ne_zero _).mpr fun x ↦ by
        change (f₀ x) ^ 2 + (w x) ^ 2 ≠ 0
        by_cases hfx : f₀ x = 0
        · have hs0 : s x = 0 := by simp [s, growthRatioMap, hfx]
          have hw1 : w x = 1 := by
            simp only [w, ContinuousMap.sup_apply, ContinuousMap.zero_apply,
              ContinuousMap.sub_apply, ContinuousMap.one_apply, hs0, sub_zero]
            norm_num
          rw [hfx, hw1]; norm_num
        · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hfx) (sq_nonneg _)).ne'
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hzM hz_unit)
  obtain ⟨Q, hQ_prime, hQ_le, hQ_disj⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  have hPQ : P ≤ Q := le_sup_left.trans hQ_le
  have hQM : Q ≤ M := by
    obtain ⟨M', hM', hQM'⟩ := Q.exists_le_maximal hQ_prime.ne_top
    exact ((existsUnique_isMaximal_ge_of_isPrime hP).unique
      ⟨hM', hPQ.trans hQM'⟩ ⟨hM, hPM⟩) ▸ hQM'
  exact ⟨Q, ⟨hQ_prime, hPQ, hQM⟩, hQ_le (Ideal.mem_sup_right (Ideal.subset_span rfl)),
    fun hh_mem ↦ Set.disjoint_left.mp hQ_disj hh_mem ⟨1, pow_one _⟩⟩

/-- **Gillman--Jerison cardinality theorem**: for any topological space $X$, any prime ideal $P$,
and any maximal ideal $M$ of $C(X, \mathbb{R})$ with $P < M$, the chain of prime ideals lying
between $P$ and $M$ has cardinality at least $2^{\aleph_1}$. -/
theorem two_pow_aleph_one_le_cardinalMk_primeIdealsBetween {P M : Ideal C(X, ℝ)}
    (hP : P.IsPrime) (hM : M.IsMaximal) (hPM : P < M) :
    (2 : Cardinal) ^ Cardinal.aleph 1 ≤ Cardinal.mk (primeIdealsBetween P M) := by
  classical
  obtain ⟨f₁, hf₁M, hf₁P⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hPM)
  let c₀ : ℝ := Real.exp (-1)
  have hc₀_pos : 0 < c₀ := Real.exp_pos (-1)
  let f₀ : C(X, ℝ) := |f₁| ⊓ ContinuousMap.const X c₀
  have hf₀_nonneg : ∀ x : X, 0 ≤ f₀ x := fun x ↦ le_inf (abs_nonneg (f₁ x)) hc₀_pos.le
  have hf₀_le : ∀ x : X, f₀ x ≤ Real.exp (-1) := fun _ ↦ inf_le_right
  have hf₀M : f₀ ∈ M := (isAbsolutelyConvex_of_isMaximal hM).of_le_of_nonneg hf₀_nonneg
    (fun _ ↦ inf_le_left) ((isAbsolutelyConvex_of_isMaximal hM).abs_mem hf₁M)
  have hf₀P : f₀ ∉ P := fun hf₀_mem ↦ by
    have hprod : (|f₁| - f₀) * (ContinuousMap.const X c₀ - f₀) = 0 := by
      ext x
      simp only [f₀, ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.inf_apply,
        ContinuousMap.abs_apply, ContinuousMap.const_apply, ContinuousMap.zero_apply]
      rcases le_total |f₁ x| c₀ with hle | hle
      · rw [inf_eq_left.mpr hle, sub_self, zero_mul]
      · rw [inf_eq_right.mpr hle, sub_self, mul_zero]
    rcases hP.mem_or_mem (hprod ▸ P.zero_mem) with h1 | h2
    · exact hf₁P ((isAbsolutelyConvex_of_isPrime hP).abs_mem_iff.mp
        (sub_add_cancel |f₁| f₀ ▸ P.add_mem h1 hf₀_mem))
    · exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P
        (sub_add_cancel (ContinuousMap.const X c₀) f₀ ▸ P.add_mem h2 hf₀_mem)
        ((isUnit_iff_forall_ne_zero _).mpr fun _ ↦ hc₀_pos.ne'))
  let Qge : GrowthFun → Ideal C(X, ℝ) := fun g ↦
    sInf {Q : Ideal C(X, ℝ) | Q ∈ primeIdealsBetween P M ∧ growthMap f₀ hf₀_nonneg g ∈ Q}
  have hQge_mem : ∀ g : GrowthFun, Qge g ∈ primeIdealsBetween P M := fun g ↦
    sInf_mem_primeIdealsBetween hP
      ⟨M, ⟨hM.isPrime, hPM.le, le_rfl⟩,
        (isZIdeal_iff_isZeroSetZIdeal.mp hM.isZIdeal)
          (growthMap_zeroSet hf₀_nonneg g).symm.subset hf₀M⟩
      fun _ hQ ↦ hQ.1
  have hQge_notMem : ∀ {h g : GrowthFun}, GrowthLT h g → growthMap f₀ hf₀_nonneg h ∉ Qge g := by
    intro h g hhg hmem
    obtain ⟨Q, hQ, hgQ, hhQ⟩ :=
      exists_prime_separating_growthMap hP hM hPM.le hf₀_nonneg hf₀_le hf₀M hf₀P hhg
    exact hhQ (Ideal.mem_sInf.mp hmem ⟨hQ, hgQ⟩)
  let S : (Omega1 → Bool) → Set (Ideal C(X, ℝ)) := fun ρ ↦
    insert P {Q | ∃ γ : Omega1, ρ γ = false ∧ Q = Qge (growthTree γ (fun ⟨δ, _⟩ ↦ ρ δ))}
  have hS_sub : ∀ ρ, S ρ ⊆ primeIdealsBetween P M := by
    rintro ρ Q (rfl | ⟨γ, -, rfl⟩)
    · exact ⟨hP, le_rfl, hPM.le⟩
    · exact hQge_mem _
  let Φ : (Omega1 → Bool) → primeIdealsBetween P M := fun ρ ↦
    ⟨sSup (S ρ), sSup_mem_primeIdealsBetween hP ⟨P, Or.inl rfl⟩ (hS_sub ρ)⟩
  have hΦ_inj : Function.Injective Φ := by
    intro ρ₁ ρ₂ heq
    by_contra hne
    have hex : ∃ γ : Omega1, ρ₁ γ ≠ ρ₂ γ := by
      by_contra h; push Not at h; exact hne (funext h)
    let γ₀ : Omega1 := (wellFounded_lt (α := Omega1)).min {γ | ρ₁ γ ≠ ρ₂ γ} hex
    have hγ₀_ne : ρ₁ γ₀ ≠ ρ₂ γ₀ := (wellFounded_lt (α := Omega1)).min_mem {γ | ρ₁ γ ≠ ρ₂ γ} hex
    have hγ₀_min : ∀ δ : Omega1, δ < γ₀ → ρ₁ δ = ρ₂ δ := fun δ hδ ↦ by
      by_contra hδne
      exact (wellFounded_lt (α := Omega1)).not_lt_min {γ | ρ₁ γ ≠ ρ₂ γ} hδne hδ
    have hsep : ∀ (σ₁ σ₂ : Omega1 → Bool), (∀ δ : Omega1, δ < γ₀ → σ₁ δ = σ₂ δ) →
        σ₁ γ₀ = false → σ₂ γ₀ = true → Φ σ₁ ≠ Φ σ₂ := by
      intro σ₁ σ₂ hagree hfalse htrue hΦeq
      let s₀ : Set.Iio γ₀ → Bool := fun ⟨δ, _⟩ ↦ σ₁ δ
      let g₀ : GrowthFun := growthTree γ₀ s₀
      have hmem₁ : growthMap f₀ hf₀_nonneg g₀ ∈ (Φ σ₁).1 :=
        (le_sSup (s := S σ₁) (show Qge g₀ ∈ S σ₁ from Or.inr ⟨γ₀, hfalse, rfl⟩))
          (Ideal.mem_sInf.mpr fun _ hQ ↦ hQ.2)
      obtain ⟨Q, hQS, hgQ⟩ := (Submodule.mem_sSup_of_directed ⟨P, Or.inl rfl⟩
        ((isChain_primeIdealsBetween hP).mono (hS_sub σ₂)).directedOn).mp (hΦeq ▸ hmem₁)
      rcases hQS with rfl | ⟨γ, hγf, rfl⟩
      · exact hf₀P ((isAbsolutelyConvex_of_isPrime hP).of_le_of_nonneg hf₀_nonneg
          (le_growthMap hf₀_nonneg hf₀_le g₀) hgQ)
      · rcases lt_trichotomy γ γ₀ with hlt | rfl | hgt
        · have hs₀f : s₀ ⟨γ, hlt⟩ = false := by
            change σ₁ γ = false; rw [hagree γ hlt, hγf]
          have hdom : GrowthLT g₀ (growthTree γ (restrictSeq hlt s₀)) :=
            ((growthTree_spec γ₀ s₀).2 γ hlt).2 hs₀f
          have hreq : restrictSeq hlt s₀ = fun ⟨δ, _⟩ ↦ σ₂ δ :=
            funext fun ⟨δ, hδ⟩ ↦ hagree δ (hδ.trans hlt)
          exact hQge_notMem (hreq ▸ hdom) hgQ
        · rw [htrue] at hγf; exact absurd hγf (by decide)
        · let s₂ : Set.Iio γ → Bool := fun ⟨δ, _⟩ ↦ σ₂ δ
          have hdom : GrowthLT (growthTree γ₀ (restrictSeq hgt s₂)) (growthTree γ s₂) :=
            ((growthTree_spec γ s₂).2 γ₀ hgt).1 htrue
          have hreq : restrictSeq hgt s₂ = s₀ := funext fun ⟨δ, hδ⟩ ↦ (hagree δ hδ).symm
          rw [hreq] at hdom
          exact hQge_notMem hdom hgQ
    cases h1 : ρ₁ γ₀ <;> cases h2 : ρ₂ γ₀
    · exact hγ₀_ne (h1.trans h2.symm)
    · exact hsep ρ₁ ρ₂ hγ₀_min h1 h2 heq
    · exact hsep ρ₂ ρ₁ (fun δ hδ ↦ (hγ₀_min δ hδ).symm) h2 h1 heq.symm
    · exact hγ₀_ne (h1.trans h2.symm)
  have hcard_dom : Cardinal.mk (Omega1 → Bool) = (2 : Cardinal.{0}) ^ Cardinal.aleph.{0} 1 := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_bool, Cardinal.mk_toType,
      Cardinal.card_ord]
    simp only [Cardinal.lift_id]
  have hlift := Cardinal.mk_le_of_injective (f := fun ρ : ULift (Omega1 → Bool) ↦ Φ ρ.down)
    (fun _ _ h ↦ ULift.ext (hΦ_inj h))
  rw [Cardinal.mk_uLift, hcard_dom, Cardinal.lift_power, Cardinal.lift_ofNat,
    Cardinal.lift_aleph, Ordinal.lift_one] at hlift
  exact hlift

end PrimeChainCard

end CardinalityBound

/-! ### 5. Non-vacuity and separating witnesses on $\mathbb{R}$ -/

section Witnesses

/-- Positive witness on $\mathbb{R}$: the residue field of $C(\mathbb{R}, \mathbb{R})$ at the
maximal ideal of functions vanishing at $0$ is real closed. -/
theorem isRealClosed_quotient_evalKer_real :
    let M₀ : Ideal C(ℝ, ℝ) := RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ (0 : ℝ)).toRingHom
    have hM₀ : M₀.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨ContinuousMap.const ℝ r, rfl⟩
    @IsRealClosed (C(ℝ, ℝ) ⧸ M₀) (@Ideal.Quotient.field _ _ M₀ hM₀) := by
  let M₀ : Ideal C(ℝ, ℝ) := RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ (0 : ℝ)).toRingHom
  have : M₀.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun r ↦ ⟨ContinuousMap.const ℝ r, rfl⟩
  exact isRealClosed_quotient_of_isMaximal M₀

/-- Non-vacuity witness on $\mathbb{R}$: there exists a prime ideal $P$ of
$C(\mathbb{R}, \mathbb{R})$ strictly contained in the fixed maximal ideal
$M_0 = \{f \mid f(0) = 0\}$, so `two_pow_aleph_one_le_cardinalMk_primeIdealsBetween` applies
non-vacuously. -/
theorem exists_isPrime_lt_evalKer_real :
    ∃ P : Ideal C(ℝ, ℝ),
      P.IsPrime ∧ P < RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ (0 : ℝ)).toRingHom := by
  let M₀ : Ideal C(ℝ, ℝ) := RingHom.ker (ContinuousMap.evalAlgHom ℝ ℝ (0 : ℝ)).toRingHom
  let S : Submonoid C(ℝ, ℝ) :=
    Submonoid.closure (insert (ContinuousMap.id ℝ) {g : C(ℝ, ℝ) | g 0 ≠ 0})
  have hS_ne : ∀ f ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x| < δ → x ≠ 0 → f x ≠ 0 := by
    intro f hf
    induction hf using Submonoid.closure_induction with
    | mem g hg =>
      rcases hg with rfl | hg0
      · exact ⟨1, zero_lt_one, fun _ _ hx ↦ hx⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage g.continuous) 0 hg0
        exact ⟨δ, hδ, fun x hx _ ↦ hball (by simpa [Metric.mem_ball, Real.dist_eq] using hx)⟩
    | one => exact ⟨1, zero_lt_one, fun _ _ _ ↦ one_ne_zero⟩
    | mul _ _ _ _ ih₁ ih₂ =>
      obtain ⟨δ₁, hδ₁, h1⟩ := ih₁; obtain ⟨δ₂, hδ₂, h2⟩ := ih₂
      exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hx0 ↦
        mul_ne_zero (h1 x (hx.trans_le (min_le_left _ _)) hx0)
          (h2 x (hx.trans_le (min_le_right _ _)) hx0)⟩
  have hdisj : Disjoint ((⊥ : Ideal C(ℝ, ℝ)) : Set C(ℝ, ℝ)) (S : Set C(ℝ, ℝ)) := by
    rw [Set.disjoint_left]
    intro f hfbot hfS
    rw [Ideal.mem_bot.mp hfbot] at hfS
    obtain ⟨δ, hδ, hne⟩ := hS_ne 0 hfS
    exact hne (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith) (half_pos hδ).ne' rfl
  obtain ⟨P, hP_prime, -, hP_disj⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdisj
  refine ⟨P, hP_prime, lt_of_le_of_ne ?_ ?_⟩
  · intro f hfP
    by_contra hf0
    exact Set.disjoint_left.mp hP_disj hfP (Submonoid.subset_closure (Or.inr hf0))
  · intro hEq
    exact Set.disjoint_left.mp hP_disj (hEq.symm ▸ (rfl : ContinuousMap.id ℝ ∈ M₀))
      (Submonoid.subset_closure (Or.inl rfl))

/-- Separating witness on $\mathbb{R}$: the zero ideal $\bot$ of $C(\mathbb{R}, \mathbb{R})$ is
not prime. -/
theorem not_isPrime_bot_real : ¬ (⊥ : Ideal C(ℝ, ℝ)).IsPrime := by
  intro hbot
  let f : C(ℝ, ℝ) := ContinuousMap.id ℝ
  have hmul : (f ⊔ 0) * ((-f) ⊔ 0) ∈ (⊥ : Ideal C(ℝ, ℝ)) := by
    rw [posPart_mul_negPart_eq_zero]; exact Ideal.zero_mem _
  rcases hbot.mem_or_mem hmul with h1 | h2
  · have hval := DFunLike.congr_fun (Ideal.mem_bot.mp h1) (1 : ℝ); simp [f] at hval
  · have hval := DFunLike.congr_fun (Ideal.mem_bot.mp h2) (-1 : ℝ); simp [f] at hval

end Witnesses

end ContinuousMap
