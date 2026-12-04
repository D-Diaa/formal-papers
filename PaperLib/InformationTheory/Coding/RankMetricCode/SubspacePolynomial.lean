module

public import PaperLib.InformationTheory.Coding.RankMetricCode.GaloisEndomorphism
public import Mathlib.GroupTheory.QuotientGroup.Basic

import PaperLib.FieldTheory.Galois.MooreMatrix
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RingTheory.Trace.Basic

/-!
# Subspace $\sigma$-Annihilator Polynomials, Hilbert's Theorem 90, and Duality

For a finite cyclic Galois extension $L / F$ of degree $n = [L : F]$ with cyclic generator
$\sigma \in \mathrm{Gal}(L / F)$, every $r$-dimensional $F$-subspace $U \le L$ ($0 \le r \le n$)
is the kernel of a unique monic $\sigma$-polynomial
$$m_U = \sum_{i = 0}^r c_i(U)\, \sigma^i \in \mathrm{End}_F(L) \qquad (c_r(U) = 1).$$
This module develops the algebraic and Galois-theoretic calculus of $m_U$ over arbitrary fields:

1. **Existence, uniqueness, and constant-term identities (`subspacePoly`, `subspaceConstTerm`)**:
   - `PaperLib.RankMetric.existsUnique_monic_sigmaPoly_ker_eq`: unique supported monic degree-$r$
     $\sigma$-polynomial with kernel $U$.
   - `PaperLib.RankMetric.norm_subspaceConstTerm`: $N_{L/F}(c_0(U)) = (-1)^{r [L:F]}$ and
     nonvanishing `PaperLib.RankMetric.subspaceConstTerm_ne_zero`.
   - Hyperplane step `PaperLib.RankMetric.subspaceConstTerm_sup_span_singleton`, multiplicative
     scaling `PaperLib.RankMetric.subspaceConstTerm_map_mulLeft`, fixed-line quotient
     `PaperLib.RankMetric.subspaceConstTerm_of_one_mem`, and trace-orthogonal range duality
     `PaperLib.RankMetric.subspaceConstTerm_traceOrthogonal_range` together with injectivity of
     $U \mapsto (\mathrm{range}\, m_U)^\perp$.
2. **Multiplicative Hilbert's Theorem 90 and the quotient invariant (`subspaceDelta`)**:
   - `PaperLib.RankMetric.norm_eq_one_iff_mem_range_hilbert90Hom`: Dedekind-independence proof of
     Hilbert's Theorem 90 for $(L, \sigma)$, characterizing $\{y \in L^\times : N_{L/F}(y) = 1\}$
     as $\{\sigma(u) u^{-1} : u \in L^\times\}$.
   - `PaperLib.RankMetric.hilbert90QuotEquiv`: group isomorphism
     $L^\times / F^\times \xrightarrow{\sim} \ker(N_{L/F} : L^\times \to F^\times)$.
   - `PaperLib.RankMetric.subspaceDelta`: the canonical invariant
     $\delta(U) \in L^\times / F^\times$ with
     $\sigma(\delta(U)) / \delta(U) = (-1)^{\dim_F U} c_0(U)$, satisfying sign-free hyperplane,
     scaling, $1 \in U$, and trace-duality laws.
3. **Unconditional $k = 1$ realization and $k \leftrightarrow n - k$ complementary duality**:
   - `PaperLib.RankMetric.exists_monic_sigmaPoly_finrank_ker_eq_one`: every $\lambda \in L$ with
     $N_{L/F}(\lambda) = (-1)^{[L:F]}$ is realized at $k = 1$ over any cyclic Galois extension.
   - `PaperLib.RankMetric.exists_monic_sigmaPoly_finrank_ker_eq_of_sub`: realizing $-\lambda^{-1}$
     in degree $n - k$ implies realizing $\lambda$ in degree $k$ ($1 \le k < n$).

## Main definitions

* `PaperLib.RankMetric.mulLeftUnitsLinearEquiv`, `PaperLib.RankMetric.traceOrthogonal`: unit
  left-multiplication equivalence and trace-orthogonal complement.
* `PaperLib.RankMetric.subspacePolyCoeff`, `PaperLib.RankMetric.subspacePoly`,
  `PaperLib.RankMetric.subspaceConstTerm`: monic subspace $\sigma$-annihilator polynomial, its
  coefficients, and constant term.
* `PaperLib.RankMetric.baseUnitsSubgroup`, `PaperLib.RankMetric.hilbert90Hom`,
  `PaperLib.RankMetric.quotGalAut`, `PaperLib.RankMetric.quotTruncNorm`,
  `PaperLib.RankMetric.normOneUnitsSubgroup`, `PaperLib.RankMetric.hilbert90QuotEquiv`,
  `PaperLib.RankMetric.subspaceDelta`: Hilbert's Theorem 90 isomorphism and quotient invariant.

## Main results

* `PaperLib.RankMetric.existsUnique_monic_sigmaPoly_ker_eq`,
  `PaperLib.RankMetric.norm_subspaceConstTerm`,
  `PaperLib.RankMetric.subspaceConstTerm_traceOrthogonal_range`: existence/uniqueness, norm
  identity, and trace-orthogonal range duality for subspace annihilator polynomials.
* `PaperLib.RankMetric.norm_eq_one_iff_mem_range_hilbert90Hom`,
  `PaperLib.RankMetric.subspaceDelta_sup_span_singleton`,
  `PaperLib.RankMetric.subspaceDelta_map_mulLeft`,
  `PaperLib.RankMetric.subspaceDelta_traceOrthogonal_range`: multiplicative Hilbert's Theorem 90
  and calculus of `subspaceDelta`.
* `PaperLib.RankMetric.exists_monic_sigmaPoly_finrank_ker_eq_one`,
  `PaperLib.RankMetric.exists_monic_sigmaPoly_finrank_ker_eq_of_sub`: degree-$1$ realization and
  $k \leftrightarrow [L : F] - k$ complementary duality.

## References

* O. Ore, "On a special class of polynomials", *Trans. Amer. Math. Soc.* 35 (1933), 559--584,
  DOI: `10.2307/1989849`.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia of Mathematics and its
  Applications 20, Cambridge University Press, 1997, ISBN: `978-0-521-39231-0`.
* R. Gow and R. Quinlan, "Galois extensions and subspaces of alternating bilinear forms with
  special rank properties", *Linear Algebra Appl.* 430 (2009), 2212--2224,
  DOI: `10.1016/j.laa.2008.11.023`.
* A.-L. Trautmann and K. Marshall, "New criteria for MRD and Gabidulin codes and some rank-metric
  code constructions", *Adv. Math. Commun.* 11 (2017), 533--548,
  DOI: `10.3934/amc.2017042`.
-/

public section

namespace PaperLib.RankMetric

section SubspaceAnnihilator

/-- Left multiplication by a unit $\alpha \in L^\times$ as an $F$-linear equivalence on $L$. -/
@[expose] def mulLeftUnitsLinearEquiv (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (α : Lˣ) : L ≃ₗ[F] L where
  toFun x := (α : L) * x
  invFun x := ((α⁻¹ : Lˣ) : L) * x
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := mul_add (α : L) x y
  map_smul' r x := by simp [Algebra.smul_def, mul_left_comm]

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Pointwise evaluation of `PaperLib.RankMetric.mulLeftUnitsLinearEquiv`. -/
@[simp, grind =] lemma mulLeftUnitsLinearEquiv_apply (α : Lˣ) (x : L) :
    mulLeftUnitsLinearEquiv F α x = (α : L) * x := rfl

/-- Pointwise evaluation of the inverse of `PaperLib.RankMetric.mulLeftUnitsLinearEquiv`. -/
@[simp, grind =] lemma mulLeftUnitsLinearEquiv_symm_apply (α : Lˣ) (x : L) :
    (mulLeftUnitsLinearEquiv F α).symm x = ((α⁻¹ : Lˣ) : L) * x := rfl

end

/-- Trace-orthogonal complement
$S^\perp := \{y \in L : \forall x \in S,\, \mathrm{Tr}_{L/F}(x y) = 0\}$ of an $F$-subspace
$S \le L$ with respect to `Algebra.traceForm F L`. -/
noncomputable def traceOrthogonal (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (S : Submodule F L) : Submodule F L :=
  (Algebra.traceForm F L).orthogonal S

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Membership characterization for `PaperLib.RankMetric.traceOrthogonal`. -/
@[grind =] lemma mem_traceOrthogonal_iff {S : Submodule F L} {y : L} :
    y ∈ traceOrthogonal F S ↔ ∀ x ∈ S, Algebra.trace F L (x * y) = 0 := by
  rw [traceOrthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxy : (Algebra.traceForm F L) x y = 0 := h x hx
    simpa [Algebra.traceForm_apply] using hxy
  · change (Algebra.traceForm F L) x y = 0
    simpa [Algebra.traceForm_apply] using h x hx

/-- Galois invariance of the field trace: $\mathrm{Tr}_{L/F}(\tau(z)) = \mathrm{Tr}_{L/F}(z)$ for
all $\tau \in \mathrm{Gal}(L / F)$. -/
theorem trace_algEquiv_apply (τ : L ≃ₐ[F] L) (z : L) :
    Algebra.trace F L (τ z) = Algebra.trace F L z := by
  have hconj : Algebra.lmul F L (τ z) = τ.toLinearEquiv.conj (Algebra.lmul F L z) := by
    ext w
    change τ z * w = τ (z * τ.symm w)
    rw [map_mul, AlgEquiv.apply_symm_apply]
  rw [Algebra.trace_apply, Algebra.trace_apply, hconj]
  exact LinearMap.trace_conj' (Algebra.lmul F L z) τ.toLinearEquiv

private lemma comp_sub_id_sigmaPoly (σ : L ≃ₐ[F] L) (a : L) (s : ℕ) (c : ℕ → L) :
    (σ.toLinearMap - a • LinearMap.id) ∘ₗ sigmaPoly σ s c =
      sigmaPoly σ (s + 1) (fun i ↦
        (if 0 < i ∧ i ≤ s + 1 then σ (c (i - 1)) else 0) -
          (if i ≤ s then a * c i else 0)) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, sigmaPoly_apply, sigmaPoly_apply,
    map_sum, Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range (s + 1), σ (c i * (σ ^ i) x) =
      ∑ i ∈ Finset.range (s + 2),
        (if 0 < i ∧ i ≤ s + 1 then σ (c (i - 1)) else 0) * (σ ^ i) x := by
    symm
    rw [Finset.sum_range_succ']
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i < s + 1 := Finset.mem_range.mp hi
    have hcond : 0 < i + 1 ∧ i + 1 ≤ s + 1 := ⟨Nat.succ_pos i, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel, map_mul, ← AlgEquiv.mul_apply,
      ← pow_succ']
  have h2 : ∑ i ∈ Finset.range (s + 1), a * (c i * (σ ^ i) x) =
      ∑ i ∈ Finset.range (s + 2), (if i ≤ s then a * c i else 0) * (σ ^ i) x := by
    symm
    rw [Finset.sum_range_succ]
    have hns : ¬ s + 1 ≤ s := by omega
    simp only [hns, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [his, ↓reduceIte, mul_assoc]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm

private lemma sigmaPoly_comp_sigma_sub_id (σ : L ≃ₐ[F] L) (s : ℕ) (c : ℕ → L) :
    sigmaPoly σ s c ∘ₗ (σ.toLinearMap - LinearMap.id) =
      sigmaPoly σ (s + 1) (fun i ↦
        (if 0 < i ∧ i ≤ s + 1 then c (i - 1) else 0) -
          (if i ≤ s then c i else 0)) := by
  ext x
  rw [LinearMap.comp_apply, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply, sigmaPoly_apply, sigmaPoly_apply]
  have hsplit : ∑ i ∈ Finset.range (s + 1), c i * (σ ^ i) (σ x - x) =
      (∑ i ∈ Finset.range (s + 1), c i * (σ ^ (i + 1)) x) -
        ∑ i ∈ Finset.range (s + 1), c i * (σ ^ i) x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, mul_sub, ← AlgEquiv.mul_apply, ← pow_succ]
  rw [hsplit]
  have h1 : ∑ i ∈ Finset.range (s + 1), c i * (σ ^ (i + 1)) x =
      ∑ i ∈ Finset.range (s + 2),
        (if 0 < i ∧ i ≤ s + 1 then c (i - 1) else 0) * (σ ^ i) x := by
    symm
    rw [Finset.sum_range_succ']
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i < s + 1 := Finset.mem_range.mp hi
    have hcond : 0 < i + 1 ∧ i + 1 ≤ s + 1 := ⟨Nat.succ_pos i, by omega⟩
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel]
  have h2 : ∑ i ∈ Finset.range (s + 1), c i * (σ ^ i) x =
      ∑ i ∈ Finset.range (s + 2), (if i ≤ s then c i else 0) * (σ ^ i) x := by
    symm
    rw [Finset.sum_range_succ]
    have hns : ¬ s + 1 ≤ s := by omega
    simp only [hns, ↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [his, ↓reduceIte]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm

private lemma norm_neg_one_pow (r : ℕ) :
    Algebra.norm F ((-1 : L) ^ r) = (-1 : F) ^ (r * Module.finrank F L) := by
  have hneg : (-1 : L) = algebraMap F L (-1) := by simp
  rw [map_pow, hneg, Algebra.norm_algebraMap, ← pow_mul, mul_comm]

private lemma norm_unit_inv (u : Lˣ) :
    Algebra.norm F ((u⁻¹ : Lˣ) : L) = (Algebra.norm F (u : L))⁻¹ := by
  have hmul : Algebra.norm F (u : L) * Algebra.norm F ((u⁻¹ : Lˣ) : L) = 1 := by
    rw [← map_mul]
    simp
  exact eq_inv_of_mul_eq_one_right hmul

variable [FiniteDimensional F L] [IsGalois F L]

private lemma sigmaPoly_unique_of_le_ker {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {U : Submodule F L} {r : ℕ} (hr : Module.finrank F U = r)
    {c₁ c₂ : ℕ → L} (hc₁_top : c₁ r = 1) (hc₂_top : c₂ r = 1)
    (hc₁_gt : ∀ i, r < i → c₁ i = 0) (hc₂_gt : ∀ i, r < i → c₂ i = 0)
    (hU₁ : U ≤ LinearMap.ker (sigmaPoly σ r c₁))
    (hU₂ : U ≤ LinearMap.ker (sigmaPoly σ r c₂)) :
    c₁ = c₂ := by
  classical
  by_contra hne
  have hex : ∃ i < r, c₁ i ≠ c₂ i := by
    by_contra! hall
    apply hne
    ext i
    rcases lt_trichotomy i r with hlt | rfl | hgt
    · exact hall i hlt
    · exact hc₁_top.trans hc₂_top.symm
    · exact (hc₁_gt i hgt).trans (hc₂_gt i hgt).symm
  let S : Finset ℕ := (Finset.range r).filter (fun i ↦ c₁ i ≠ c₂ i)
  have hSne : S.Nonempty := by
    rcases hex with ⟨i, hir, hci⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hir, hci⟩⟩
  let m : ℕ := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hm_lt : m < r := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_ne : c₁ m - c₂ m ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hm_mem).2
  have hdiff : sigmaPoly σ r c₁ - sigmaPoly σ r c₂ = sigmaPoly σ m (fun i ↦ c₁ i - c₂ i) := by
    ext x
    rw [LinearMap.sub_apply, sigmaPoly_apply, sigmaPoly_apply, sigmaPoly_apply,
      ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    symm
    refine Finset.sum_subset (f := fun i ↦ (c₁ i - c₂ i) * (σ ^ i) x)
      (Finset.range_mono (by omega : m + 1 ≤ r + 1)) fun i hi hni ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmi : m < i := by
      have : ¬ i < m + 1 := fun h ↦ hni (Finset.mem_range.mpr h)
      omega
    rcases eq_or_lt_of_le hir with rfl | hilt
    · rw [hc₁_top, hc₂_top, sub_self, zero_mul]
    · have heq : c₁ i = c₂ i := by
        by_contra hci
        have him : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hci⟩
        exact absurd (Finset.le_max' S i him) (by omega)
      rw [heq, sub_self, zero_mul]
  have hle_ker : U ≤ LinearMap.ker (sigmaPoly σ m (fun i ↦ c₁ i - c₂ i)) := by
    intro u hu
    rw [LinearMap.mem_ker, ← hdiff, LinearMap.sub_apply, LinearMap.mem_ker.mp (hU₁ hu),
      LinearMap.mem_ker.mp (hU₂ hu), sub_self]
  have hdim_le : Module.finrank F U ≤
      Module.finrank F (LinearMap.ker (sigmaPoly σ m (fun i ↦ c₁ i - c₂ i))) :=
    Submodule.finrank_mono hle_ker
  have hgow := (sigmaPoly_finrank_ker_le_and_norm hσ m (fun i ↦ c₁ i - c₂ i) hm_ne).1
  omega

/-- Every $F$-subspace $U \le L$ of dimension $r = \dim_F U$ is the kernel of a unique monic
degree-$r$ $\sigma$-polynomial supported on $\{0, \dots, r\}$. -/
theorem existsUnique_monic_sigmaPoly_ker_eq {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    ∃! c : ℕ → L, c (Module.finrank F U) = 1 ∧
      (∀ i, Module.finrank F U < i → c i = 0) ∧
      LinearMap.ker (sigmaPoly σ (Module.finrank F U) c) = U := by
  have hex : ∀ r : ℕ, ∀ U : Submodule F L, Module.finrank F U = r →
      ∃ c : ℕ → L, c r = 1 ∧ (∀ i, r < i → c i = 0) ∧
        LinearMap.ker (sigmaPoly σ r c) = U := by
    intro r
    induction r with
    | zero =>
      intro U hU
      have hbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU
      refine ⟨fun i ↦ if i = 0 then 1 else 0, by simp, fun i hi ↦ ?_, ?_⟩
      · have hne : i ≠ 0 := by omega
        simp [hne]
      · subst hbot
        ext x
        simp [LinearMap.mem_ker, sigmaPoly_apply]
    | succ s ih =>
      intro U hU
      obtain ⟨U', hU'le, hU'dim⟩ :=
        Submodule.exists_le_and_finrank_eq U (by omega : s ≤ Module.finrank F U)
      have hne : U' ≠ U := fun heq ↦ by rw [heq] at hU'dim; omega
      have hnotle : ¬ U ≤ U' := fun hle ↦ hne (le_antisymm hU'le hle)
      obtain ⟨u, huU, huU'⟩ : ∃ u ∈ U, u ∉ U' := by
        by_contra! hall
        exact hnotle hall
      have hsup : U' ⊔ Submodule.span F {u} = U :=
        Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hU'le huU huU' (by omega)
      obtain ⟨c', hc's, _, hker'⟩ := ih U' hU'dim
      let g : L →ₗ[F] L := sigmaPoly σ s c'
      have hgu_ne : g u ≠ 0 := by
        intro hgu
        apply huU'
        rw [← hker']
        exact hgu
      let a : L := σ (g u) * (g u)⁻¹
      let c : ℕ → L := fun i ↦
        (if 0 < i ∧ i ≤ s + 1 then σ (c' (i - 1)) else 0) -
          (if i ≤ s then a * c' i else 0)
      have hcs : c (s + 1) = 1 := by
        dsimp [c]
        have h1 : 0 < s + 1 ∧ s + 1 ≤ s + 1 := ⟨Nat.succ_pos s, le_rfl⟩
        have h2 : ¬ s + 1 ≤ s := by omega
        simp only [h1, and_self, h2, ↓reduceIte, hc's, map_one, sub_zero]
      refine ⟨c, hcs, ?_, ?_⟩
      · intro i hi
        dsimp [c]
        have h1 : ¬ (0 < i ∧ i ≤ s + 1) := by omega
        have h2 : ¬ i ≤ s := by omega
        simp [h1, h2]
      · have hcomp : sigmaPoly σ (s + 1) c = (σ.toLinearMap - a • LinearMap.id) ∘ₗ g :=
          (comp_sub_id_sigmaPoly σ a s c').symm
        have hU_le : U ≤ LinearMap.ker (sigmaPoly σ (s + 1) c) := by
          rw [← hsup, sup_le_iff, Submodule.span_singleton_le_iff_mem]
          refine ⟨fun x hx ↦ ?_, ?_⟩
          · rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply]
            have hxg : g x = 0 := LinearMap.mem_ker.mp (hker' ▸ hx)
            rw [hxg, map_zero]
          · rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearMap.sub_apply,
              AlgEquiv.toLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
            dsimp [a]
            rw [inv_mul_cancel_right₀ hgu_ne, sub_self]
        have hle_dim := (sigmaPoly_finrank_ker_le_and_norm hσ (s + 1) c
          (by rw [hcs]; exact one_ne_zero)).1
        exact (Submodule.eq_of_le_of_finrank_le hU_le (by omega)).symm
  obtain ⟨c, hcr, hcgt, hker⟩ := hex (Module.finrank F U) U rfl
  refine ⟨c, ⟨hcr, hcgt, hker⟩, fun c' ⟨hc'r, hc'gt, hker'⟩ ↦ ?_⟩
  exact sigmaPoly_unique_of_le_ker hσ rfl hc'r hcr hc'gt hcgt (hker'.ge) (hker.ge)

variable (F) in
/-- Coefficient sequence $c(U) : \mathbb{N} \to L$ of the unique monic $\sigma$-annihilator of an
$F$-subspace $U \le L$. -/
noncomputable def subspacePolyCoeff (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) : ℕ → L :=
  (existsUnique_monic_sigmaPoly_ker_eq hσ U).choose

variable (F) in
/-- The unique monic degree-$(\dim_F U)$ $\sigma$-polynomial $m_U \in \mathrm{End}_F(L)$ with
$\ker(m_U) = U$. -/
@[expose] noncomputable def subspacePoly (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) : L →ₗ[F] L :=
  sigmaPoly σ (Module.finrank F U) (subspacePolyCoeff F σ hσ U)

/-- Definitional unfolding of `PaperLib.RankMetric.subspacePoly`. -/
lemma subspacePoly_def (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) (U : Submodule F L) :
    subspacePoly F σ hσ U = sigmaPoly σ (Module.finrank F U) (subspacePolyCoeff F σ hσ U) := rfl

/-- Leading coefficient of `PaperLib.RankMetric.subspacePolyCoeff` at $i = \dim_F U$ equals
$1$. -/
@[simp] theorem subspacePolyCoeff_finrank (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    subspacePolyCoeff F σ hσ U (Module.finrank F U) = 1 :=
  (existsUnique_monic_sigmaPoly_ker_eq hσ U).choose_spec.1.1

/-- Coefficients of `PaperLib.RankMetric.subspacePolyCoeff` strictly above $\dim_F U$ vanish. -/
theorem subspacePolyCoeff_eq_zero_of_gt (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) {i : ℕ} (hi : Module.finrank F U < i) :
    subspacePolyCoeff F σ hσ U i = 0 :=
  (existsUnique_monic_sigmaPoly_ker_eq hσ U).choose_spec.1.2.1 i hi

/-- The kernel of `PaperLib.RankMetric.subspacePoly` is $U$. -/
@[simp] theorem ker_subspacePoly (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    LinearMap.ker (subspacePoly F σ hσ U) = U :=
  (existsUnique_monic_sigmaPoly_ker_eq hσ U).choose_spec.1.2.2

/-- Dimension of the range of `PaperLib.RankMetric.subspacePoly`:
$\dim_F \mathrm{range}(m_U) = [L : F] - \dim_F U$. -/
theorem finrank_range_subspacePoly (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    Module.finrank F (LinearMap.range (subspacePoly F σ hσ U)) =
      Module.finrank F L - Module.finrank F U := by
  have h := LinearMap.finrank_range_add_finrank_ker (subspacePoly F σ hσ U)
  have hle : Module.finrank F U ≤ Module.finrank F L := Submodule.finrank_le U
  rw [ker_subspacePoly] at h
  omega

/-- Uniqueness eliminator for `PaperLib.RankMetric.subspacePolyCoeff`: any monic degree-$r$
$\sigma$-polynomial ($r = \dim_F U$) supported on $\{0, \dots, r\}$ that vanishes on $U$ has
coefficient sequence `subspacePolyCoeff F σ hσ U`. -/
theorem eq_subspacePolyCoeff_of_le_ker {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {U : Submodule F L} {r : ℕ} (hr : Module.finrank F U = r)
    {c : ℕ → L} (hc_top : c r = 1) (hc_gt : ∀ i, r < i → c i = 0)
    (hU : U ≤ LinearMap.ker (sigmaPoly σ r c)) :
    c = subspacePolyCoeff F σ hσ U := by
  subst hr
  exact sigmaPoly_unique_of_le_ker hσ rfl hc_top (subspacePolyCoeff_finrank σ hσ U)
    hc_gt (fun i hi ↦ subspacePolyCoeff_eq_zero_of_gt σ hσ U hi)
    hU (ker_subspacePoly σ hσ U).ge

variable (F) in
/-- Constant term $c_0(U) \in L$ of the monic $\sigma$-annihilator $m_U$ of $U \le L$. -/
@[expose] noncomputable def subspaceConstTerm (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) : L :=
  subspacePolyCoeff F σ hσ U 0

/-- Definitional unfolding of `PaperLib.RankMetric.subspaceConstTerm`. -/
lemma subspaceConstTerm_def (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ) (U : Submodule F L) :
    subspaceConstTerm F σ hσ U = subspacePolyCoeff F σ hσ U 0 := rfl

/-- **Norm of the subspace constant term**: for every $F$-subspace $U \le L$,
$N_{L/F}(c_0(U)) = (-1)^{(\dim_F U)[L:F]}$. -/
theorem norm_subspaceConstTerm {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) (U : Submodule F L) :
    Algebra.norm F (subspaceConstTerm F σ hσ U) =
      (-1) ^ (Module.finrank F U * Module.finrank F L) := by
  have htop : subspacePolyCoeff F σ hσ U (Module.finrank F U) = 1 :=
    subspacePolyCoeff_finrank σ hσ U
  have hker : Module.finrank F (LinearMap.ker (subspacePoly F σ hσ U)) = Module.finrank F U := by
    rw [ker_subspacePoly]
  have hgow := (sigmaPoly_finrank_ker_le_and_norm hσ (Module.finrank F U)
    (subspacePolyCoeff F σ hσ U) (by rw [htop]; exact one_ne_zero)).2 hker
  rw [subspaceConstTerm_def, hgow, htop, map_one, mul_one]

/-- The constant term $c_0(U)$ of the monic $\sigma$-annihilator $m_U$ is always nonzero. -/
theorem subspaceConstTerm_ne_zero {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) (U : Submodule F L) :
    subspaceConstTerm F σ hσ U ≠ 0 := by
  intro h0
  have hn := norm_subspaceConstTerm hσ U
  rw [h0, Algebra.norm_zero (R := F) (S := L)] at hn
  exact pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero (α := F))) hn.symm

/-- Constant term for the zero subspace: $c_0(\bot) = 1$. -/
@[simp] theorem subspaceConstTerm_bot {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    subspaceConstTerm F σ hσ ⊥ = 1 := by
  have hdim : Module.finrank F (⊥ : Submodule F L) = 0 := by rw [finrank_bot]
  let c0 : ℕ → L := fun i ↦ if i = 0 then 1 else 0
  have hc := eq_subspacePolyCoeff_of_le_ker hσ hdim (c := c0) (by simp [c0])
    (fun i hi ↦ by
      have hne : i ≠ 0 := by omega
      simp [c0, hne])
    bot_le
  rw [subspaceConstTerm_def, ← hc]
  simp [c0]

/-- Constant term for a $1$-dimensional subspace $F \cdot u$ ($u \ne 0$):
$c_0(F \cdot u) = -\sigma(u) u^{-1}$. -/
theorem subspaceConstTerm_span_singleton {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {u : L} (hu : u ≠ 0) :
    subspaceConstTerm F σ hσ (Submodule.span F {u}) = -(σ u * u⁻¹) := by
  have hdim : Module.finrank F (Submodule.span F {u}) = 1 := finrank_span_singleton hu
  let c : ℕ → L := fun i ↦ if i = 0 then -(σ u * u⁻¹) else if i = 1 then 1 else 0
  have hc := eq_subspacePolyCoeff_of_le_ker hσ hdim (c := c) (by simp [c])
    (fun i hi ↦ by
      have h0 : i ≠ 0 := by omega
      have h1 : i ≠ 1 := by omega
      simp [c, h0, h1])
    (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, sigmaPoly_apply,
        Finset.sum_range_succ, Finset.sum_range_one]
      dsimp [c]
      simp [pow_zero, pow_one, inv_mul_cancel_right₀ hu])
  rw [subspaceConstTerm_def, ← hc]
  simp [c]

/-- **Hyperplane-extension formula**: for any $F$-subspace $U' \le L$ and $u \notin U'$,
setting $w := m_{U'}(u) \ne 0$, we have
$c_0(U' \sqcup F \cdot u) = -(\sigma(w) w^{-1}) c_0(U')$. -/
theorem subspaceConstTerm_sup_span_singleton {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U' : Submodule F L) {u : L} (hu : u ∉ U') :
    subspaceConstTerm F σ hσ (U' ⊔ Submodule.span F {u}) =
      -(σ (subspacePoly F σ hσ U' u) * (subspacePoly F σ hσ U' u)⁻¹) *
        subspaceConstTerm F σ hσ U' := by
  let s := Module.finrank F U'
  let c' := subspacePolyCoeff F σ hσ U'
  let w := subspacePoly F σ hσ U' u
  have hw : w ≠ 0 := by
    intro h0
    apply hu
    rw [← ker_subspacePoly σ hσ U']
    exact h0
  let a : L := σ w * w⁻¹
  let c : ℕ → L := fun i ↦
    (if 0 < i ∧ i ≤ s + 1 then σ (c' (i - 1)) else 0) -
      (if i ≤ s then a * c' i else 0)
  have hdim : Module.finrank F ↥(U' ⊔ Submodule.span F {u}) = s + 1 := by
    have hinf : Disjoint U' (Submodule.span F {u}) := by
      rw [Submodule.disjoint_def]
      intro x hxU' hxu
      rcases Submodule.mem_span_singleton.mp hxu with ⟨c, rfl⟩
      by_contra hne0
      have hc0 : c ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
      exact hu (by simpa [inv_smul_smul₀ hc0] using U'.smul_mem c⁻¹ hxU')
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span F {u})
    have hu_ne : u ≠ 0 := fun h0 ↦ hu (h0 ▸ U'.zero_mem)
    rw [hinf.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hgrass
    exact hgrass
  have hcomp : sigmaPoly σ (s + 1) c =
      (σ.toLinearMap - a • LinearMap.id) ∘ₗ subspacePoly F σ hσ U' :=
    (comp_sub_id_sigmaPoly σ a s c').symm
  have hc_top : c (s + 1) = 1 := by
    dsimp [c, c', s]
    have h1 : 0 < Module.finrank F U' + 1 ∧ Module.finrank F U' + 1 ≤ Module.finrank F U' + 1 :=
      ⟨Nat.succ_pos _, le_rfl⟩
    have h2 : ¬ Module.finrank F U' + 1 ≤ Module.finrank F U' := by omega
    simp only [h1, and_self, h2, ↓reduceIte,
      subspacePolyCoeff_finrank σ hσ U', map_one, sub_zero]
  have hc_gt : ∀ i, s + 1 < i → c i = 0 := fun i hi ↦ by
    dsimp [c]
    have h1 : ¬ (0 < i ∧ i ≤ s + 1) := by omega
    have h2 : ¬ i ≤ s := by omega
    simp [h1, h2]
  have hle_ker : U' ⊔ Submodule.span F {u} ≤ LinearMap.ker (sigmaPoly σ (s + 1) c) := by
    rw [sup_le_iff, Submodule.span_singleton_le_iff_mem]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply]
      have hx0 : subspacePoly F σ hσ U' x = 0 := by
        rw [← LinearMap.mem_ker, ker_subspacePoly]
        exact hx
      rw [hx0, map_zero]
    · rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply, LinearMap.sub_apply,
        AlgEquiv.toLinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      change σ w - σ w * w⁻¹ * w = 0
      rw [inv_mul_cancel_right₀ hw, sub_self]
  have heq := eq_subspacePolyCoeff_of_le_ker hσ hdim hc_top hc_gt hle_ker
  rw [subspaceConstTerm_def, subspaceConstTerm_def, ← heq]
  dsimp [c, c', a, w]
  simp [neg_mul]

/-- **Multiplicative scaling formula**: for any unit $\alpha \in L^\times$ and $F$-subspace
$U \le L$ of dimension $r = \dim_F U$,
$c_0(\alpha \cdot U) = \sigma^r(\alpha) \alpha^{-1} c_0(U)$. -/
theorem subspaceConstTerm_map_mulLeft {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (α : Lˣ) (U : Submodule F L) :
    subspaceConstTerm F σ hσ (U.map (mulLeftUnitsLinearEquiv F α).toLinearMap) =
      (σ ^ Module.finrank F U) (α : L) * ((α : L))⁻¹ * subspaceConstTerm F σ hσ U := by
  let r := Module.finrank F U
  let c' := subspacePolyCoeff F σ hσ U
  let c : ℕ → L := fun i ↦
    if i ≤ r then (σ ^ r) (α : L) * ((σ ^ i) (α : L))⁻¹ * c' i else 0
  have hdim : Module.finrank F (U.map (mulLeftUnitsLinearEquiv F α).toLinearMap) = r :=
    LinearEquiv.finrank_map_eq (mulLeftUnitsLinearEquiv F α) U
  have hc_top : c r = 1 := by
    dsimp [c, c', r]
    have hne : (σ ^ Module.finrank F U) (α : L) ≠ 0 := (map_ne_zero _).mpr α.ne_zero
    simp only [le_rfl, ↓reduceIte, mul_inv_cancel₀ hne, one_mul,
      subspacePolyCoeff_finrank σ hσ U]
  have hc_gt : ∀ i, r < i → c i = 0 := fun i hi ↦ by
    have hni : ¬ i ≤ r := by omega
    simp [c, hni]
  have hle_ker : U.map (mulLeftUnitsLinearEquiv F α).toLinearMap ≤
      LinearMap.ker (sigmaPoly σ r c) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.mem_ker, sigmaPoly_apply]
    change ∑ i ∈ Finset.range (r + 1), c i * (σ ^ i) ((α : L) * x) = 0
    have hval : ∑ i ∈ Finset.range (r + 1), c i * (σ ^ i) ((α : L) * x) =
        (σ ^ r) (α : L) * subspacePoly F σ hσ U x := by
      rw [subspacePoly_def, sigmaPoly_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : (σ ^ i) (α : L) ≠ 0 := (map_ne_zero (σ ^ i)).mpr α.ne_zero
      dsimp [c, c', r]
      simp only [show i ≤ Module.finrank F U from hir, ↓reduceIte, map_mul]
      calc (σ ^ Module.finrank F U) (α : L) * ((σ ^ i) (α : L))⁻¹ *
            subspacePolyCoeff F σ hσ U i * ((σ ^ i) (α : L) * (σ ^ i) x)
          = (σ ^ Module.finrank F U) (α : L) * subspacePolyCoeff F σ hσ U i *
              (((σ ^ i) (α : L))⁻¹ * (σ ^ i) (α : L)) * (σ ^ i) x := by ring
        _ = (σ ^ Module.finrank F U) (α : L) *
              (subspacePolyCoeff F σ hσ U i * (σ ^ i) x) := by
            rw [inv_mul_cancel₀ hne]
            ring
    have hx0 : subspacePoly F σ hσ U x = 0 := by
      rw [← LinearMap.mem_ker, ker_subspacePoly]
      exact hx
    rw [hval, hx0, mul_zero]
  have heq := eq_subspacePolyCoeff_of_le_ker hσ hdim hc_top hc_gt hle_ker
  rw [subspaceConstTerm_def, subspaceConstTerm_def, ← heq]
  dsimp [c, c', r]
  simp

/-- Kernel of $\sigma - \mathrm{id} \in \mathrm{End}_F(L)$ equals $F \cdot 1$. -/
theorem ker_sigma_sub_id {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    LinearMap.ker (σ.toLinearMap - LinearMap.id) = Submodule.span F {(1 : L)} := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply,
    LinearMap.id_apply, sub_eq_zero, hσ.fixed_iff_mem_range_algebraMap,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [Algebra.smul_def, mul_one]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [Algebra.smul_def, mul_one]⟩

/-- Dimension of $H_0 := \mathrm{range}(\sigma - \mathrm{id})$ equals $[L : F] - 1$. -/
theorem finrank_range_sigma_sub_id {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    Module.finrank F (LinearMap.range (σ.toLinearMap - LinearMap.id)) =
      Module.finrank F L - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (σ.toLinearMap - LinearMap.id)
  rw [ker_sigma_sub_id hσ, finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)] at h
  omega

/-- **Fixed-line quotient formula**: if $1 \in U$, setting $W := (\sigma - \mathrm{id})(U)$, we
have $\dim_F W = \dim_F U - 1$ and $c_0(U) = -c_0(W)$. -/
theorem subspaceConstTerm_of_one_mem {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {U : Submodule F L} (h1 : (1 : L) ∈ U) :
    Module.finrank F (U.map (σ.toLinearMap - LinearMap.id)) = Module.finrank F U - 1 ∧
      subspaceConstTerm F σ hσ U =
        -subspaceConstTerm F σ hσ (U.map (σ.toLinearMap - LinearMap.id)) := by
  let T : L →ₗ[F] L := σ.toLinearMap - LinearMap.id
  let W : Submodule F L := U.map T
  have h1le : Submodule.span F {(1 : L)} ≤ U := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact h1
  have hdim1 : Module.finrank F (Submodule.span F {(1 : L)}) = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)
  have hUpos : 1 ≤ Module.finrank F U := hdim1 ▸ Submodule.finrank_mono h1le
  have hker_res : LinearMap.ker (T.domRestrict U) =
      (Submodule.span F {(1 : L)}).comap U.subtype := by
    ext ⟨x, hx⟩
    change T x = 0 ↔ x ∈ Submodule.span F {(1 : L)}
    rw [← LinearMap.mem_ker, ker_sigma_sub_id hσ]
  have hdim_ker : Module.finrank F (LinearMap.ker (T.domRestrict U)) = 1 := by
    rw [hker_res, (Submodule.comapSubtypeEquivOfLe h1le).finrank_eq, hdim1]
  have hrange_res : LinearMap.range (T.domRestrict U) = W := by
    ext y
    simp [W]
  have hrn := LinearMap.finrank_range_add_finrank_ker (T.domRestrict U)
  rw [hrange_res, hdim_ker] at hrn
  have hdimW : Module.finrank F W = Module.finrank F U - 1 := by omega
  refine ⟨hdimW, ?_⟩
  let s := Module.finrank F W
  have hr : Module.finrank F U = s + 1 := by omega
  let c' := subspacePolyCoeff F σ hσ W
  let c : ℕ → L := fun i ↦
    (if 0 < i ∧ i ≤ s + 1 then c' (i - 1) else 0) -
      (if i ≤ s then c' i else 0)
  have hcomp : sigmaPoly σ (s + 1) c = subspacePoly F σ hσ W ∘ₗ T :=
    (sigmaPoly_comp_sigma_sub_id σ s c').symm
  have hc_top : c (s + 1) = 1 := by
    dsimp [c, c', s]
    have h1' : 0 < Module.finrank F W + 1 ∧ Module.finrank F W + 1 ≤ Module.finrank F W + 1 :=
      ⟨Nat.succ_pos _, le_rfl⟩
    have h2' : ¬ Module.finrank F W + 1 ≤ Module.finrank F W := by omega
    simp only [h1', and_self, h2', ↓reduceIte,
      subspacePolyCoeff_finrank σ hσ W, sub_zero]
  have hc_gt : ∀ i, s + 1 < i → c i = 0 := fun i hi ↦ by
    dsimp [c]
    have h1' : ¬ (0 < i ∧ i ≤ s + 1) := by omega
    have h2' : ¬ i ≤ s := by omega
    simp [h1', h2']
  have hle_ker : U ≤ LinearMap.ker (sigmaPoly σ (s + 1) c) := by
    intro x hx
    rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply]
    have hTx : T x ∈ W := Submodule.mem_map_of_mem hx
    rw [← LinearMap.mem_ker, ker_subspacePoly]
    exact hTx
  have heq := eq_subspacePolyCoeff_of_le_ker hσ hr hc_top hc_gt hle_ker
  rw [subspaceConstTerm_def, subspaceConstTerm_def, ← heq]
  dsimp [c, c', W, T]
  simp

/-- Double-orthogonal involutivity `(S^\perp)^\perp = S` for
`PaperLib.RankMetric.traceOrthogonal`. -/
@[simp] theorem traceOrthogonal_traceOrthogonal (S : Submodule F L) :
    traceOrthogonal F (traceOrthogonal F S) = S :=
  LinearMap.BilinForm.orthogonal_orthogonal (traceForm_nondegenerate F L)
    (Algebra.traceForm_isSymm (R := F) (S := L)).isRefl S

/-- Dimension of `PaperLib.RankMetric.traceOrthogonal`: $\dim_F S^\perp = [L : F] - \dim_F S$. -/
theorem finrank_traceOrthogonal (S : Submodule F L) :
    Module.finrank F (traceOrthogonal F S) = Module.finrank F L - Module.finrank F S :=
  LinearMap.BilinForm.finrank_orthogonal (traceForm_nondegenerate F L) S

/-- The trace-orthogonal complement of $H_0 = \mathrm{range}(\sigma - \mathrm{id})$ is $F \cdot 1$,
and consequently $H_0 = \ker(\mathrm{Tr}_{L/F})$. -/
theorem traceOrthogonal_range_sigma_sub_id {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    traceOrthogonal F (LinearMap.range (σ.toLinearMap - LinearMap.id)) =
      Submodule.span F {(1 : L)} := by
  ext y
  rw [mem_traceOrthogonal_iff, ← ker_sigma_sub_id hσ, LinearMap.mem_ker, LinearMap.sub_apply,
    AlgEquiv.toLinearMap_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro hy
    have hortho : ∀ z : L, Algebra.trace F L (z * (y - σ y)) = 0 := by
      intro z
      obtain ⟨x, rfl⟩ := σ.surjective z
      have hmem : σ x - x ∈ LinearMap.range (σ.toLinearMap - LinearMap.id) :=
        LinearMap.mem_range.mpr ⟨x, rfl⟩
      have h1 := hy (σ x - x) hmem
      have h2 : Algebra.trace F L (x * y) = Algebra.trace F L (σ x * σ y) := by
        rw [← trace_algEquiv_apply σ (x * y), map_mul]
      calc Algebra.trace F L (σ x * (y - σ y))
          = Algebra.trace F L (σ x * y) - Algebra.trace F L (σ x * σ y) := by
            rw [mul_sub, map_sub]
        _ = Algebra.trace F L ((σ x - x) * y) := by rw [← h2, sub_mul, map_sub]
        _ = 0 := h1
    have hsub : y - σ y = 0 := (traceForm_nondegenerate F L).2 (y - σ y) hortho
    exact (sub_eq_zero.mp hsub).symm
  · rintro hy w ⟨x, rfl⟩
    change Algebra.trace F L ((σ x - x) * y) = 0
    have hxy : σ x * y = σ (x * y) := by rw [map_mul, hy]
    rw [sub_mul, map_sub, hxy, trace_algEquiv_apply, sub_self]

/-- Characterization of $H_0 = \mathrm{range}(\sigma - \mathrm{id})$ as
$\ker(\mathrm{Tr}_{L/F})$. -/
theorem mem_range_sigma_sub_id_iff_trace_eq_zero {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {z : L} :
    z ∈ LinearMap.range (σ.toLinearMap - LinearMap.id) ↔ Algebra.trace F L z = 0 := by
  rw [← traceOrthogonal_traceOrthogonal (LinearMap.range (σ.toLinearMap - LinearMap.id)),
    traceOrthogonal_range_sigma_sub_id hσ, mem_traceOrthogonal_iff]
  constructor
  · intro h
    simpa using h 1 (Submodule.mem_span_singleton_self 1)
  · intro hz x hx
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [Algebra.smul_def, mul_assoc, one_mul, ← Algebra.smul_def, map_smul, hz, smul_zero]

/-- **Trace-orthogonal range duality for `subspacePoly`**: for any $F$-subspace $U \le L$ of
dimension $r = \dim_F U$, setting $V := (\mathrm{range}\, m_U)^\perp$, we have $\dim_F V = r$,
$c_j(V) = (\sigma^r(c_0(U)))^{-1} \sigma^j(c_{r - j}(U))$ for $0 \le j \le r$, and in particular
$c_0(V) = (\sigma^r(c_0(U)))^{-1}$. -/
theorem subspacePolyCoeff_traceOrthogonal_range {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    let r := Module.finrank F U
    let V := traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U))
    Module.finrank F V = r ∧
      (∀ j ≤ r, subspacePolyCoeff F σ hσ V j =
        ((σ ^ r) (subspaceConstTerm F σ hσ U))⁻¹ *
          (σ ^ j) (subspacePolyCoeff F σ hσ U (r - j))) := by
  intro r V
  have hle : r ≤ Module.finrank F L := Submodule.finrank_le U
  have hdimV : Module.finrank F V = r := by
    dsimp [V]
    rw [finrank_traceOrthogonal, finrank_range_subspacePoly σ hσ U]
    omega
  let c := subspacePolyCoeff F σ hσ U
  have hc0 : (σ ^ r) (c 0) ≠ 0 := (map_ne_zero (σ ^ r)).mpr (subspaceConstTerm_ne_zero hσ U)
  let d : ℕ → L := fun j ↦ if j ≤ r then ((σ ^ r) (c 0))⁻¹ * (σ ^ j) (c (r - j)) else 0
  have hd_top : d r = 1 := by
    change (if r ≤ r then ((σ ^ r) (c 0))⁻¹ * (σ ^ r) (c (r - r)) else 0) = 1
    simp only [le_rfl, ↓reduceIte, Nat.sub_self]
    exact inv_mul_cancel₀ hc0
  have hd_gt : ∀ j, r < j → d j = 0 := fun j hj ↦ by
    have hnj : ¬ j ≤ r := by omega
    simp [d, hnj]
  have hV_le : V ≤ LinearMap.ker (sigmaPoly σ r d) := by
    intro y hy
    rw [LinearMap.mem_ker]
    have hsum_zero : (∑ j ∈ Finset.range (r + 1), (σ ^ j) (c (r - j)) * (σ ^ j) y) = 0 := by
      apply (traceForm_nondegenerate F L).2
      intro z
      obtain ⟨x, rfl⟩ := (σ ^ r).surjective z
      have hy0 : Algebra.trace F L (subspacePoly F σ hσ U x * y) = 0 :=
        mem_traceOrthogonal_iff.mp hy _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)
      change Algebra.trace F L
        ((σ ^ r) x * ∑ j ∈ Finset.range (r + 1), (σ ^ j) (c (r - j)) * (σ ^ j) y) = 0
      rw [Finset.mul_sum, map_sum]
      have hrefl : ∑ j ∈ Finset.range (r + 1),
            Algebra.trace F L ((σ ^ r) x * ((σ ^ j) (c (r - j)) * (σ ^ j) y)) =
          ∑ i ∈ Finset.range (r + 1), Algebra.trace F L (c i * (σ ^ i) x * y) := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hidx : r + 1 - 1 - i = r - i := by omega
        have hsub1 : r - (r - i) = i := by omega
        rw [hidx]
        have hpow : (σ ^ (r - i)) ((σ ^ i) x) = (σ ^ r) x := by
          rw [← AlgEquiv.mul_apply, ← pow_add, Nat.sub_add_cancel hir]
        rw [hsub1, ← hpow, ← map_mul (σ ^ (r - i)), ← map_mul (σ ^ (r - i)),
          trace_algEquiv_apply]
        ring_nf
      rw [hrefl, ← map_sum, ← Finset.sum_mul, ← sigmaPoly_apply, ← subspacePoly_def]
      exact hy0
    rw [sigmaPoly_apply]
    have hd_eq : ∑ j ∈ Finset.range (r + 1), d j * (σ ^ j) y =
        ((σ ^ r) (c 0))⁻¹ * ∑ j ∈ Finset.range (r + 1), (σ ^ j) (c (r - j)) * (σ ^ j) y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp [d]
      simp only [hjr, ↓reduceIte, mul_assoc]
    rw [hd_eq, hsum_zero, mul_zero]
  have heq := eq_subspacePolyCoeff_of_le_ker hσ hdimV hd_top hd_gt hV_le
  refine ⟨hdimV, fun j hj ↦ ?_⟩
  rw [← heq]
  dsimp [d, c]
  simp only [hj, ↓reduceIte, subspaceConstTerm_def]

/-- Constant-term specialization of `subspacePolyCoeff_traceOrthogonal_range`:
$c_0((\mathrm{range}\, m_U)^\perp) = (\sigma^{\dim_F U}(c_0(U)))^{-1}$. -/
theorem subspaceConstTerm_traceOrthogonal_range {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    subspaceConstTerm F σ hσ (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U))) =
      ((σ ^ Module.finrank F U) (subspaceConstTerm F σ hσ U))⁻¹ := by
  have h := (subspacePolyCoeff_traceOrthogonal_range hσ U).2 0 (Nat.zero_le _)
  simpa [subspaceConstTerm_def, subspacePolyCoeff_finrank] using h

/-- Injectivity of the dual-subspace correspondence $U \mapsto (\mathrm{range}\, m_U)^\perp$ on
$F$-subspaces of $L$. -/
theorem traceOrthogonal_range_subspacePoly_injective {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    Function.Injective
      (fun U : Submodule F L ↦ traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U))) := by
  intro U₁ U₂ hV
  have hV' : traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₁)) =
      traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₂)) := hV
  have hd₁ : Module.finrank F
      (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₁))) =
      Module.finrank F U₁ := (subspacePolyCoeff_traceOrthogonal_range hσ U₁).1
  have hd₂ : Module.finrank F
      (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₂))) =
      Module.finrank F U₂ := (subspacePolyCoeff_traceOrthogonal_range hσ U₂).1
  have hr : Module.finrank F U₁ = Module.finrank F U₂ := by
    rw [← hd₁, hV', hd₂]
  have hc0 : subspaceConstTerm F σ hσ U₁ = subspaceConstTerm F σ hσ U₂ := by
    have h1 := subspaceConstTerm_traceOrthogonal_range hσ U₁
    have h2 := subspaceConstTerm_traceOrthogonal_range hσ U₂
    have heq_inv : ((σ ^ Module.finrank F U₁) (subspaceConstTerm F σ hσ U₁))⁻¹ =
        ((σ ^ Module.finrank F U₁) (subspaceConstTerm F σ hσ U₂))⁻¹ := by
      calc ((σ ^ Module.finrank F U₁) (subspaceConstTerm F σ hσ U₁))⁻¹
          = subspaceConstTerm F σ hσ
              (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₁))) := h1.symm
        _ = subspaceConstTerm F σ hσ
              (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₂))) := by rw [hV']
        _ = ((σ ^ Module.finrank F U₂) (subspaceConstTerm F σ hσ U₂))⁻¹ := h2
        _ = ((σ ^ Module.finrank F U₁) (subspaceConstTerm F σ hσ U₂))⁻¹ := by rw [hr]
    exact (σ ^ Module.finrank F U₁).injective (inv_injective heq_inv)
  have hcoeff : subspacePolyCoeff F σ hσ U₁ = subspacePolyCoeff F σ hσ U₂ := by
    ext i
    rcases le_or_gt i (Module.finrank F U₁) with hi | hi
    · have hj : Module.finrank F U₁ - i ≤ Module.finrank F U₁ := Nat.sub_le _ _
      have hf₁ := (subspacePolyCoeff_traceOrthogonal_range hσ U₁).2 (Module.finrank F U₁ - i) hj
      have hf₂ := (subspacePolyCoeff_traceOrthogonal_range hσ U₂).2 (Module.finrank F U₂ - i)
        (hr ▸ hj)
      have heq_V : subspacePolyCoeff F σ hσ
            (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₁)))
            (Module.finrank F U₁ - i) =
          subspacePolyCoeff F σ hσ
            (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U₂)))
            (Module.finrank F U₂ - i) := by
        rw [hV', hr]
      rw [hf₁, hf₂, ← hr, hc0] at heq_V
      have hne : ((σ ^ Module.finrank F U₁) (subspaceConstTerm F σ hσ U₂))⁻¹ ≠ 0 :=
        inv_ne_zero ((map_ne_zero (σ ^ Module.finrank F U₁)).mpr
          (subspaceConstTerm_ne_zero hσ U₂))
      have hpow_eq := mul_left_cancel₀ hne heq_V
      have hsub : Module.finrank F U₁ - (Module.finrank F U₁ - i) = i := by omega
      rw [hsub] at hpow_eq
      exact (σ ^ (Module.finrank F U₁ - i)).injective hpow_eq
    · rw [subspacePolyCoeff_eq_zero_of_gt σ hσ U₁ hi,
        subspacePolyCoeff_eq_zero_of_gt σ hσ U₂ (hr ▸ hi)]
  rw [← ker_subspacePoly σ hσ U₁, ← ker_subspacePoly σ hσ U₂, subspacePoly_def, subspacePoly_def,
    hr, hcoeff]

end SubspaceAnnihilator

/-! ### 2. Multiplicative Hilbert's Theorem 90 and the Quotient Invariant -/

section Hilbert90AndDelta

/-- Subgroup of base-field units $\mathrm{im}(F^\times \to L^\times) \le L^\times$. -/
def baseUnitsSubgroup (F L : Type*) [Field F] [Field L] [Algebra F L] : Subgroup Lˣ :=
  (Units.map (algebraMap F L).toMonoidHom).range

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Membership characterization for `PaperLib.RankMetric.baseUnitsSubgroup`. -/
@[simp] lemma mem_baseUnitsSubgroup_iff {u : Lˣ} :
    u ∈ baseUnitsSubgroup F L ↔ (u : L) ∈ Set.range (algebraMap F L) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨(c : F), rfl⟩
  · rintro ⟨c, hc⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hc, h0, map_zero])
    refine ⟨Units.mk0 c hc_ne, Units.ext hc⟩

/-- Group homomorphism $\Phi_\sigma : L^\times \to L^\times$ sending
$u \mapsto \sigma(u) u^{-1}$. -/
def hilbert90Hom (σ : L ≃ₐ[F] L) : Lˣ →* Lˣ where
  toFun u := Units.map σ.toMulEquiv.toMonoidHom u * u⁻¹
  map_one' := by simp
  map_mul' u v := by
    ext
    simp only [Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, mul_inv_rev, map_mul]
    ring

/-- Evaluation of `PaperLib.RankMetric.hilbert90Hom` in $L$. -/
@[simp, grind =] lemma coe_hilbert90Hom (σ : L ≃ₐ[F] L) (u : Lˣ) :
    ((hilbert90Hom σ u : Lˣ) : L) = σ (u : L) * ((u : L))⁻¹ := by
  simp [hilbert90Hom, Units.val_inv_eq_inv_val]

end

/-- Galois automorphism induced by $\tau \in \mathrm{Gal}(L / F)$ on $L^\times / F^\times$. -/
noncomputable def quotGalAut (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (τ : L ≃ₐ[F] L) : (Lˣ ⧸ baseUnitsSubgroup F L) ≃* (Lˣ ⧸ baseUnitsSubgroup F L) :=
  QuotientGroup.congr (baseUnitsSubgroup F L) (baseUnitsSubgroup F L) (Units.mapEquiv τ.toMulEquiv)
    (by
      ext u
      simp only [Subgroup.mem_map, mem_baseUnitsSubgroup_iff]
      constructor
      · rintro ⟨v, ⟨c, hc⟩, rfl⟩
        refine ⟨c, ?_⟩
        change (algebraMap F L) c = τ (v : L)
        rw [← hc, τ.commutes]
      · rintro ⟨c, hc⟩
        have hc_ne : c ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hc, h0, map_zero])
        refine ⟨Units.mk0 (algebraMap F L c) (by simpa using hc_ne),
          ⟨c, rfl⟩, Units.ext ?_⟩
        change τ (algebraMap F L c) = (u : L)
        rw [τ.commutes, hc])

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Evaluation of `PaperLib.RankMetric.quotGalAut` on a coset representative. -/
@[simp] lemma quotGalAut_mk (τ : L ≃ₐ[F] L) (u : Lˣ) :
    quotGalAut F τ (QuotientGroup.mk u) =
      QuotientGroup.mk (Units.map τ.toMulEquiv.toMonoidHom u) := by
  rfl

end

/-- Truncated $\sigma$-norm $\overline{N}_r([u]) := [\prod_{i=0}^{r-1} \sigma^i(u)]$ on
$L^\times / F^\times$. -/
noncomputable def quotTruncNorm (F : Type*) [Field F] {L : Type*} [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (r : ℕ) : (Lˣ ⧸ baseUnitsSubgroup F L) →* (Lˣ ⧸ baseUnitsSubgroup F L) :=
  let : CommGroup (Lˣ ⧸ baseUnitsSubgroup F L) :=
    QuotientGroup.Quotient.commGroup (baseUnitsSubgroup F L)
  ∏ i ∈ Finset.range r, (quotGalAut F (σ ^ i)).toMonoidHom

section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Evaluation of `PaperLib.RankMetric.quotTruncNorm` at $r = 1$ is the identity homomorphism. -/
@[simp] lemma quotTruncNorm_one (σ : L ≃ₐ[F] L) :
    quotTruncNorm F σ 1 = MonoidHom.id (Lˣ ⧸ baseUnitsSubgroup F L) := by
  refine DFunLike.ext _ _ fun g ↦ ?_
  rcases QuotientGroup.mk_surjective g with ⟨u, rfl⟩
  simp only [quotTruncNorm, Finset.prod_range_one, pow_zero, MonoidHom.id_apply]
  rfl

/-- Step formula for `PaperLib.RankMetric.quotTruncNorm` at $r + 1$. -/
lemma quotTruncNorm_succ (σ : L ≃ₐ[F] L) (r : ℕ) (g : Lˣ ⧸ baseUnitsSubgroup F L) :
    quotTruncNorm F σ (r + 1) g = quotTruncNorm F σ r g * quotGalAut F (σ ^ r) g := by
  simp only [quotTruncNorm, Finset.prod_range_succ]
  rfl

/-- Commutation of `quotGalAut F (σ ^ m)` with `quotTruncNorm F σ r` for all $m \in \mathbb{Z}$. -/
theorem quotGalAut_zpow_quotTruncNorm (σ : L ≃ₐ[F] L) (m : ℤ) (r : ℕ)
    (g : Lˣ ⧸ baseUnitsSubgroup F L) :
    quotGalAut F (σ ^ m) (quotTruncNorm F σ r g) =
      quotTruncNorm F σ r (quotGalAut F (σ ^ m) g) := by
  induction r with
  | zero => simp [quotTruncNorm]
  | succ r ih =>
    rcases QuotientGroup.mk_surjective g with ⟨u, rfl⟩
    rw [quotTruncNorm_succ, map_mul, ih, quotTruncNorm_succ]
    congr 1
    simp only [quotGalAut_mk]
    congr 1
    ext
    change (σ ^ m) ((σ ^ r) (u : L)) = (σ ^ r) ((σ ^ m) (u : L))
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add]

end

/-- Subgroup of norm-$1$ units $\ker(N_{L/F} : L^\times \to F^\times) \le L^\times$. -/
noncomputable def normOneUnitsSubgroup (F L : Type*) [Field F] [Field L] [Algebra F L] :
    Subgroup Lˣ :=
  (Units.map (Algebra.norm F (S := L))).ker

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Membership characterization for `PaperLib.RankMetric.normOneUnitsSubgroup`. -/
@[simp] lemma mem_normOneUnitsSubgroup_iff {y : Lˣ} :
    y ∈ normOneUnitsSubgroup F L ↔ Algebra.norm F (y : L) = 1 := by
  rw [normOneUnitsSubgroup, MonoidHom.mem_ker, Units.ext_iff]
  rfl

variable [FiniteDimensional F L] [IsGalois F L]

/-- The kernel of `PaperLib.RankMetric.hilbert90Hom` is
`PaperLib.RankMetric.baseUnitsSubgroup`. -/
theorem ker_hilbert90Hom {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    (hilbert90Hom σ).ker = baseUnitsSubgroup F L := by
  ext u
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_hilbert90Hom, Units.val_one,
    mul_inv_eq_one₀ u.ne_zero, hσ.fixed_iff_mem_range_algebraMap, mem_baseUnitsSubgroup_iff]

private lemma prod_pow_sigma_eq_norm {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) (y : L) :
    (∏ i ∈ Finset.range (Module.finrank F L), (σ ^ i) y) =
      algebraMap F L (Algebra.norm F y) := by
  rw [← Algebra.groupNorm_galRingEndHom_eq_norm F L y, MonoidHom.groupNorm_apply]
  have hbij : (∏ i ∈ Finset.range (Module.finrank F L), (σ ^ i) y) =
      ∏ i : Fin (Module.finrank F L), (σ ^ (i : ℕ)) y :=
    (Fin.prod_univ_eq_prod_range (fun i ↦ (σ ^ i) y) (Module.finrank F L)).symm
  rw [hbij]
  have hcard : Fintype.card (Fin (Module.finrank F L)) = Fintype.card (L ≃ₐ[F] L) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank F L]
  let e : Fin (Module.finrank F L) ≃ (L ≃ₐ[F] L) :=
    Equiv.ofBijective (fun i ↦ σ ^ (i : ℕ))
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσ.pow_injective_fin, hcard⟩)
  exact Equiv.prod_comp e (fun τ : L ≃ₐ[F] L ↦ τ y)

/-- **Multiplicative Hilbert's Theorem 90**: in a finite cyclic Galois extension $L / F$ generated
by $\sigma$, an element $y \in L^\times$ satisfies $N_{L/F}(y) = 1$ if and only if
$y = \sigma(u) u^{-1}$ for some $u \in L^\times$. -/
theorem norm_eq_one_iff_mem_range_hilbert90Hom {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {y : Lˣ} :
    Algebra.norm F (y : L) = 1 ↔ y ∈ (hilbert90Hom σ).range := by
  constructor
  · intro hnorm
    let n := Module.finrank F L
    have hn_pos : 0 < n := Module.finrank_pos
    let b : Fin n → L := fun i ↦ ∏ j ∈ Finset.range (i : ℕ), (σ ^ j) ((y⁻¹ : Lˣ) : L)
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h0 : b ⟨0, hn_pos⟩ = 0 := congr_fun hb0 ⟨0, hn_pos⟩
      simp [b] at h0
    have hf_ne : galoisEnd F σ b ≠ 0 := fun hf0 ↦
      hb_ne (hσ.galoisEnd_injective (hf0.trans (map_zero _).symm))
    obtain ⟨z, hz⟩ : ∃ z : L, galoisEnd F σ b z ≠ 0 := by
      by_contra! hall
      exact hf_ne (LinearMap.ext hall)
    let w : L := galoisEnd F σ b z
    have hy_inv_prod : (∏ j ∈ Finset.range n, (σ ^ j) ((y⁻¹ : Lˣ) : L)) = 1 := by
      rw [prod_pow_sigma_eq_norm hσ, norm_unit_inv, hnorm, inv_one, map_one]
    have hsigma_w : ((y⁻¹ : Lˣ) : L) * σ w = w := by
      dsimp [w]
      rw [galoisEnd_apply, map_sum, Finset.mul_sum]
      have h1 : (∑ i : Fin n, ((y⁻¹ : Lˣ) : L) * σ (b i * (σ ^ (i : ℕ)) z)) =
          ∑ i ∈ Finset.range n,
            ((y⁻¹ : Lˣ) : L) *
              σ ((∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z) :=
        Fin.sum_univ_eq_sum_range
          (fun i ↦ ((y⁻¹ : Lˣ) : L) *
            σ ((∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z)) n
      have h2 : (∑ i : Fin n, b i * (σ ^ (i : ℕ)) z) =
          ∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z :=
        Fin.sum_univ_eq_sum_range
          (fun i ↦ (∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z) n
      rw [h1, h2]
      have hshift : ∑ i ∈ Finset.range n,
            ((y⁻¹ : Lˣ) : L) *
              σ ((∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z) =
          ∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range (i + 1), (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ (i + 1)) z := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_prod, ← mul_assoc]
        congr 1
        · rw [Finset.prod_range_succ']
          simp only [pow_zero, AlgEquiv.one_apply, mul_comm ((y⁻¹ : Lˣ) : L)]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← AlgEquiv.mul_apply, ← pow_succ']
        · rw [← AlgEquiv.mul_apply, ← pow_succ']
      rw [hshift]
      rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, hm⟩
      have hpow_n : σ ^ n = 1 := by
        dsimp [n]
        rw [← hσ.orderOf_eq_finrank, pow_orderOf_eq_one]
      have hlhs : ∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range (i + 1), (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ (i + 1)) z =
          (∑ i ∈ Finset.range m,
            (∏ j ∈ Finset.range (i + 1), (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ (i + 1)) z) + z := by
        rw [hm, Finset.sum_range_succ]
        have hm1 : m + 1 = n := hm.symm
        rw [hm1, hy_inv_prod, one_mul, hpow_n, AlgEquiv.one_apply]
      have hrhs : ∑ i ∈ Finset.range n,
            (∏ j ∈ Finset.range i, (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ i) z =
          (∑ i ∈ Finset.range m,
            (∏ j ∈ Finset.range (i + 1), (σ ^ j) ((y⁻¹ : Lˣ) : L)) * (σ ^ (i + 1)) z) + z := by
        rw [hm, Finset.sum_range_succ']
        simp
      rw [hlhs, hrhs]
    let u : Lˣ := Units.mk0 w hz
    refine ⟨u, Units.ext ?_⟩
    rw [coe_hilbert90Hom]
    dsimp [u]
    apply mul_left_cancel₀ (Units.ne_zero y⁻¹)
    calc ((y⁻¹ : Lˣ) : L) * (σ w * w⁻¹)
        = (((y⁻¹ : Lˣ) : L) * σ w) * w⁻¹ := (mul_assoc _ _ _).symm
      _ = w * w⁻¹ := by rw [hsigma_w]
      _ = 1 := mul_inv_cancel₀ hz
      _ = ((y⁻¹ : Lˣ) : L) * (y : L) := by simp
  · rintro ⟨u, rfl⟩
    have hu_inv : ((u : L))⁻¹ = ((u⁻¹ : Lˣ) : L) := (Units.val_inv_eq_inv_val u).symm
    rw [coe_hilbert90Hom, hu_inv, map_mul, norm_unit_inv, norm_algEquiv_eq σ (u : L),
      mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr u.ne_zero)]

/-- **Hilbert's Theorem 90 group isomorphism**:
$L^\times / F^\times \xrightarrow{\sim} \{y \in L^\times : N_{L/F}(y) = 1\}$ sending
$[u] \mapsto \sigma(u) u^{-1}$. -/
noncomputable def hilbert90QuotEquiv {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    (Lˣ ⧸ baseUnitsSubgroup F L) ≃* normOneUnitsSubgroup F L :=
  (QuotientGroup.congr (hilbert90Hom σ).ker (baseUnitsSubgroup F L) (MulEquiv.refl Lˣ)
      (by simpa using ker_hilbert90Hom hσ)).symm.trans
    ((QuotientGroup.quotientKerEquivRange (hilbert90Hom σ)).trans
      (MulEquiv.subgroupCongr
        (by
          ext y
          rw [mem_normOneUnitsSubgroup_iff]
          exact (norm_eq_one_iff_mem_range_hilbert90Hom hσ).symm)))

/-- Evaluation of `PaperLib.RankMetric.hilbert90QuotEquiv` on a coset representative
$u \in L^\times$. -/
@[simp] lemma coe_hilbert90QuotEquiv_mk {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) (u : Lˣ) :
    (((hilbert90QuotEquiv hσ (QuotientGroup.mk u) : normOneUnitsSubgroup F L) : Lˣ) : L) =
      σ (u : L) * ((u : L))⁻¹ := by
  change ((hilbert90Hom σ u : Lˣ) : L) = σ (u : L) * ((u : L))⁻¹
  exact coe_hilbert90Hom σ u

variable (F) in
/-- Signed constant term $(-1)^{\dim_F U} c_0(U)$ as an element of `normOneUnitsSubgroup F L`. -/
noncomputable def subspaceSignedConstUnit (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) : normOneUnitsSubgroup F L :=
  ⟨Units.mk0 ((-1 : L) ^ Module.finrank F U * subspaceConstTerm F σ hσ U)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (subspaceConstTerm_ne_zero hσ U)),
    by
      rw [mem_normOneUnitsSubgroup_iff, Units.val_mk0, map_mul, norm_neg_one_pow,
        norm_subspaceConstTerm hσ U, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]⟩

variable (F) in
/-- Canonical quotient invariant $\delta(U) \in L^\times / F^\times$ of an $F$-subspace $U \le L$,
characterized by $\Phi_\sigma(\delta(U)) = (-1)^{\dim_F U} c_0(U)$. -/
noncomputable def subspaceDelta (σ : L ≃ₐ[F] L) (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) : Lˣ ⧸ baseUnitsSubgroup F L :=
  (hilbert90QuotEquiv hσ).symm (subspaceSignedConstUnit F σ hσ U)

/-- Defining cocycle relation of `PaperLib.RankMetric.subspaceDelta`:
`hilbert90QuotEquiv hσ (subspaceDelta F σ hσ U) = subspaceSignedConstUnit F σ hσ U`. -/
@[simp] theorem hilbert90QuotEquiv_subspaceDelta {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    hilbert90QuotEquiv hσ (subspaceDelta F σ hσ U) = subspaceSignedConstUnit F σ hσ U :=
  (hilbert90QuotEquiv hσ).apply_symm_apply _

/-- Two subspaces have equal constant terms (when of the same dimension) iff they have equal
`subspaceDelta`. -/
theorem subspaceConstTerm_eq_iff_subspaceDelta_eq {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {U : Submodule F L} {y : Lˣ}
    (hy : Algebra.norm F (y : L) = (-1) ^ (Module.finrank F U * Module.finrank F L)) :
    subspaceConstTerm F σ hσ U = (y : L) ↔
      subspaceDelta F σ hσ U =
        (hilbert90QuotEquiv hσ).symm
          ⟨Units.mk0 ((-1 : L) ^ Module.finrank F U * (y : L))
              (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) y.ne_zero),
            by
              rw [mem_normOneUnitsSubgroup_iff, Units.val_mk0, map_mul, norm_neg_one_pow, hy,
                ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]⟩ := by
  rw [subspaceDelta, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq, Units.ext_iff]
  dsimp [subspaceSignedConstUnit]
  exact (mul_right_inj' (pow_ne_zero (Module.finrank F U) (neg_ne_zero.mpr one_ne_zero))).symm

/-- Telescoping cocycle identity $\Phi_\sigma(\overline{N}_r([u])) = \sigma^r(u) u^{-1}$. -/
theorem coe_hilbert90QuotEquiv_quotTruncNorm_mk {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (r : ℕ) (u : Lˣ) :
    (((hilbert90QuotEquiv hσ (quotTruncNorm F σ r (QuotientGroup.mk u)) :
        normOneUnitsSubgroup F L) : Lˣ) : L) =
      (σ ^ r) (u : L) * ((u : L))⁻¹ := by
  induction r with
  | zero =>
    simp [quotTruncNorm]
  | succ r ih =>
    rw [quotTruncNorm_succ, quotGalAut_mk, map_mul, Subgroup.coe_mul, Units.val_mul, ih,
      coe_hilbert90QuotEquiv_mk]
    have hne : (σ ^ r) (u : L) ≠ 0 := (map_ne_zero (σ ^ r)).mpr u.ne_zero
    change (σ ^ r) (u : L) * ((u : L))⁻¹ * (σ ((σ ^ r) (u : L)) * ((σ ^ r) (u : L))⁻¹) =
      (σ ^ (r + 1)) (u : L) * ((u : L))⁻¹
    rw [← AlgEquiv.mul_apply, ← pow_succ']
    calc (σ ^ r) (u : L) * ((u : L))⁻¹ * ((σ ^ (r + 1)) (u : L) * ((σ ^ r) (u : L))⁻¹)
        = (σ ^ (r + 1)) (u : L) * (((σ ^ r) (u : L) * ((σ ^ r) (u : L))⁻¹)) * ((u : L))⁻¹ := by ring
      _ = (σ ^ (r + 1)) (u : L) * ((u : L))⁻¹ := by rw [mul_inv_cancel₀ hne, mul_one]

/-- Kernel characterization for `PaperLib.RankMetric.quotTruncNorm`:
$\overline{N}_r([u]) = 1 \iff \sigma^r(u) = u$. -/
theorem quotTruncNorm_mk_eq_one_iff {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (r : ℕ) (u : Lˣ) :
    quotTruncNorm F σ r (QuotientGroup.mk u) = 1 ↔ (σ ^ r) (u : L) = (u : L) := by
  rw [← (hilbert90QuotEquiv hσ).map_eq_one_iff, Subtype.ext_iff, Units.ext_iff,
    coe_hilbert90QuotEquiv_quotTruncNorm_mk, Subgroup.coe_one, Units.val_one,
    mul_inv_eq_one₀ u.ne_zero]

/-- Sign-free value of `PaperLib.RankMetric.subspaceDelta` on $\bot$: $\delta(\bot) = 1$. -/
@[simp] theorem subspaceDelta_bot {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ) :
    subspaceDelta F σ hσ ⊥ = 1 := by
  apply (hilbert90QuotEquiv hσ).injective
  ext
  simp [hilbert90QuotEquiv_subspaceDelta, subspaceSignedConstUnit, finrank_bot]

/-- Sign-free hyperplane-extension identity for `PaperLib.RankMetric.subspaceDelta`: for
$u \notin U'$, $\delta(U' \sqcup F \cdot u) = [m_{U'}(u)] \cdot \delta(U')$. -/
theorem subspaceDelta_sup_span_singleton {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U' : Submodule F L) {u : L} (hu : u ∉ U') :
    have hw : subspacePoly F σ hσ U' u ≠ 0 := fun h0 ↦
      hu ((ker_subspacePoly σ hσ U') ▸ h0)
    subspaceDelta F σ hσ (U' ⊔ Submodule.span F {u}) =
      QuotientGroup.mk (Units.mk0 (subspacePoly F σ hσ U' u) hw) *
        subspaceDelta F σ hσ U' := by
  intro hw
  have hdim : Module.finrank F ↥(U' ⊔ Submodule.span F {u}) = Module.finrank F U' + 1 := by
    have hinf : Disjoint U' (Submodule.span F {u}) := by
      rw [Submodule.disjoint_def]
      intro x hxU' hxu
      rcases Submodule.mem_span_singleton.mp hxu with ⟨c, rfl⟩
      by_contra hne0
      have hc0 : c ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
      exact hu (by simpa [inv_smul_smul₀ hc0] using U'.smul_mem c⁻¹ hxU')
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U' (Submodule.span F {u})
    have hu_ne : u ≠ 0 := fun h0 ↦ hu (h0 ▸ U'.zero_mem)
    rw [hinf.eq_bot, finrank_bot, add_zero, finrank_span_singleton hu_ne] at hgrass
    exact hgrass
  apply (hilbert90QuotEquiv hσ).injective
  ext
  rw [hilbert90QuotEquiv_subspaceDelta, map_mul, Subgroup.coe_mul, Units.val_mul,
    coe_hilbert90QuotEquiv_mk, hilbert90QuotEquiv_subspaceDelta]
  dsimp [subspaceSignedConstUnit]
  rw [hdim, subspaceConstTerm_sup_span_singleton hσ U' hu, pow_succ]
  ring

/-- Sign-free multiplicative scaling identity for `PaperLib.RankMetric.subspaceDelta`:
$\delta(\alpha \cdot U) = \overline{N}_{\dim_F U}([\alpha]) \cdot \delta(U)$. -/
theorem subspaceDelta_map_mulLeft {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (α : Lˣ) (U : Submodule F L) :
    subspaceDelta F σ hσ (U.map (mulLeftUnitsLinearEquiv F α).toLinearMap) =
      quotTruncNorm F σ (Module.finrank F U) (QuotientGroup.mk α) *
        subspaceDelta F σ hσ U := by
  apply (hilbert90QuotEquiv hσ).injective
  ext
  rw [hilbert90QuotEquiv_subspaceDelta, map_mul, Subgroup.coe_mul, Units.val_mul,
    coe_hilbert90QuotEquiv_quotTruncNorm_mk, hilbert90QuotEquiv_subspaceDelta]
  dsimp [subspaceSignedConstUnit]
  rw [LinearEquiv.finrank_map_eq (mulLeftUnitsLinearEquiv F α) U,
    subspaceConstTerm_map_mulLeft hσ α U]
  ring

/-- Sign-free fixed-line quotient identity for `PaperLib.RankMetric.subspaceDelta`: if $1 \in U$,
$\delta(U) = \delta((\sigma - \mathrm{id})(U))$. -/
theorem subspaceDelta_of_one_mem {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {U : Submodule F L} (h1 : (1 : L) ∈ U) :
    subspaceDelta F σ hσ U =
      subspaceDelta F σ hσ (U.map (σ.toLinearMap - LinearMap.id)) := by
  obtain ⟨hdim, hc0⟩ := subspaceConstTerm_of_one_mem hσ h1
  have hpos : 1 ≤ Module.finrank F U := by
    have h1le : Submodule.span F {(1 : L)} ≤ U := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact h1
    have hd1 : Module.finrank F (Submodule.span F {(1 : L)}) = 1 :=
      finrank_span_singleton (one_ne_zero : (1 : L) ≠ 0)
    exact hd1 ▸ Submodule.finrank_mono h1le
  apply (hilbert90QuotEquiv hσ).injective
  ext
  rw [hilbert90QuotEquiv_subspaceDelta, hilbert90QuotEquiv_subspaceDelta]
  dsimp [subspaceSignedConstUnit]
  have hru : Module.finrank F U = Module.finrank F (U.map (σ.toLinearMap - LinearMap.id)) + 1 := by
    omega
  rw [hc0, hru, pow_succ]
  ring

/-- Sign-free trace-duality identity for `PaperLib.RankMetric.subspaceDelta`:
$\delta((\mathrm{range}\, m_U)^\perp) = (\bar{\sigma}^{\dim_F U}(\delta(U)))^{-1}$. -/
theorem subspaceDelta_traceOrthogonal_range {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    (U : Submodule F L) :
    subspaceDelta F σ hσ (traceOrthogonal F (LinearMap.range (subspacePoly F σ hσ U))) =
      (quotGalAut F (σ ^ Module.finrank F U) (subspaceDelta F σ hσ U))⁻¹ := by
  let r := Module.finrank F U
  rcases QuotientGroup.mk_surjective (subspaceDelta F σ hσ U) with ⟨u, hu⟩
  have hu_eq : (-1 : L) ^ r * subspaceConstTerm F σ hσ U = σ (u : L) * ((u : L))⁻¹ := by
    have h1 := congr_arg (fun x : normOneUnitsSubgroup F L ↦ ((x : Lˣ) : L))
      (hilbert90QuotEquiv_subspaceDelta hσ U)
    rw [← hu, coe_hilbert90QuotEquiv_mk] at h1
    exact h1.symm
  apply (hilbert90QuotEquiv hσ).injective
  ext
  rw [hilbert90QuotEquiv_subspaceDelta, ← hu, quotGalAut_mk, ← QuotientGroup.mk_inv,
    coe_hilbert90QuotEquiv_mk]
  dsimp [subspaceSignedConstUnit]
  rw [(subspacePolyCoeff_traceOrthogonal_range hσ U).1,
    subspaceConstTerm_traceOrthogonal_range hσ U]
  have hsign : (-1 : L) ^ r * ((σ ^ r) (subspaceConstTerm F σ hσ U))⁻¹ =
      ((σ ^ r) ((-1 : L) ^ r * subspaceConstTerm F σ hσ U))⁻¹ := by
    rw [map_mul, map_pow, map_neg, map_one, mul_inv]
    have hneg_inv : ((-1 : L) ^ r)⁻¹ = (-1 : L) ^ r := by
      rw [← inv_pow, inv_neg, inv_one]
    rw [hneg_inv]
  have hu_inv : (((σ ^ r) ((u⁻¹ : Lˣ) : L))) = (((σ ^ r) (u : L))⁻¹) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  change (-1 : L) ^ r * ((σ ^ r) (subspaceConstTerm F σ hσ U))⁻¹ =
    σ ((σ ^ r) ((u⁻¹ : Lˣ) : L)) * ((σ ^ r) ((u⁻¹ : Lˣ) : L))⁻¹
  rw [hu_inv, hsign, hu_eq, map_mul, map_inv₀, mul_inv, inv_inv, map_inv₀,
    ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ, ← pow_succ', mul_comm]

end Hilbert90AndDelta

/-! ### 3. Unconditional $k = 1$ Case and $k \leftrightarrow n - k$ Complementary Duality -/

section DegreeOneAndDuality

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- **Degree-$1$ prescribed-norm theorem (over any field)**: for any cyclic Galois extension $L / F$
generated by $\sigma$ and any $\lambda \in L$ satisfying $N_{L/F}(\lambda) = (-1)^{[L:F]}$, there
exists a monic degree-$1$ $\sigma$-polynomial with constant term $\lambda$ and $1$-dimensional
kernel. -/
theorem exists_monic_sigmaPoly_finrank_ker_eq_one {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {c₀ : L} (hc₀ : Algebra.norm F c₀ = (-1) ^ Module.finrank F L) :
    ∃ c : ℕ → L, c 1 = 1 ∧ c 0 = c₀ ∧ (∀ i, 1 < i → c i = 0) ∧
      Module.finrank F (LinearMap.ker (sigmaPoly σ 1 c)) = 1 := by
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    rw [h0, Algebra.norm_zero (R := F) (S := L)] at hc₀
    exact pow_ne_zero _ (neg_ne_zero.mpr (one_ne_zero (α := F))) hc₀.symm
  let y : Lˣ := Units.mk0 (-c₀) (neg_ne_zero.mpr hc₀_ne)
  have hy_norm : Algebra.norm F (y : L) = 1 := by
    dsimp [y]
    have hneg : (-c₀ : L) = (-1 : L) ^ 1 * c₀ := by ring
    rw [hneg, map_mul, norm_neg_one_pow 1, one_mul, hc₀, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  obtain ⟨u, hu⟩ := (norm_eq_one_iff_mem_range_hilbert90Hom hσ).mp hy_norm
  let U := Submodule.span F {(u : L)}
  have hdim : Module.finrank F U = 1 := finrank_span_singleton u.ne_zero
  refine ⟨subspacePolyCoeff F σ hσ U, ?_, ?_, ?_, ?_⟩
  · simpa [hdim] using subspacePolyCoeff_finrank σ hσ U
  · rw [← subspaceConstTerm_def]
    dsimp [U]
    rw [subspaceConstTerm_span_singleton hσ u.ne_zero]
    have hu' : σ (u : L) * ((u : L))⁻¹ = -c₀ := by
      have := congr_arg (fun z : Lˣ ↦ (z : L)) hu
      simpa [y, coe_hilbert90Hom] using this
    rw [hu', neg_neg]
  · intro i hi
    exact subspacePolyCoeff_eq_zero_of_gt σ hσ U (hdim ▸ hi)
  · rw [← hdim, ← subspacePoly_def, ker_subspacePoly]

/-- **Complementary duality ($k \leftrightarrow [L : F] - k$)**: if $1 \le k < [L : F]$,
$\lambda \ne 0$, and $-\lambda^{-1}$ is the constant term of a monic degree-$([L : F] - k)$
$\sigma$-polynomial with kernel of dimension $[L : F] - k$, then $\lambda$ is the constant term of
a monic degree-$k$ $\sigma$-polynomial with kernel of dimension $k$. -/
theorem exists_monic_sigmaPoly_finrank_ker_eq_of_sub {σ : L ≃ₐ[F] L} (hσ : IsCyclicGalGen F σ)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk : k < Module.finrank F L) {c₀ : L} (hc₀ : c₀ ≠ 0)
    (hsub : ∃ d : ℕ → L, d (Module.finrank F L - k) = 1 ∧ d 0 = -c₀⁻¹ ∧
      (∀ j, Module.finrank F L - k < j → d j = 0) ∧
      Module.finrank F (LinearMap.ker (sigmaPoly σ (Module.finrank F L - k) d)) =
        Module.finrank F L - k) :
    ∃ c : ℕ → L, c k = 1 ∧ c 0 = c₀ ∧ (∀ i, k < i → c i = 0) ∧
      Module.finrank F (LinearMap.ker (sigmaPoly σ k c)) = k := by
  let n := Module.finrank F L
  rcases hsub with ⟨d, hd_top, hd0, _, hd_ker⟩
  let g := sigmaPoly σ (n - k) d
  let U := LinearMap.range g
  have hdimU : Module.finrank F U = k := by
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    change Module.finrank F (LinearMap.range g) = k
    have hker_g : Module.finrank F (LinearMap.ker g) = Module.finrank F L - k := hd_ker
    omega
  let c := subspacePolyCoeff F σ hσ U
  have hc_top : c k = 1 := by simpa [c, hdimU] using subspacePolyCoeff_finrank σ hσ U
  have hc_gt : ∀ i, k < i → c i = 0 := fun i hi ↦
    subspacePolyCoeff_eq_zero_of_gt σ hσ U (hdimU ▸ hi)
  have hfg : subspacePoly F σ hσ U ∘ₗ g = 0 := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have hgx : g x ∈ U := LinearMap.mem_range.mpr ⟨x, rfl⟩
    rw [← LinearMap.mem_ker, ker_subspacePoly]
    exact hgx
  have hpow_n : σ ^ n = 1 := by
    dsimp [n]
    rw [← hσ.orderOf_eq_finrank, pow_orderOf_eq_one]
  let S : Finset (ℕ × ℕ) := Finset.range (k + 1) ×ˢ Finset.range (n - k + 1)
  let b : Fin n → L := fun m ↦
    if (m : ℕ) = 0 then c 0 * d 0 + 1
    else ∑ p ∈ S.filter (fun p ↦ p.1 + p.2 = (m : ℕ)), c p.1 * (σ ^ p.1) (d p.2)
  have hb_eq : galoisEnd F σ b = subspacePoly F σ hσ U ∘ₗ g := by
    ext x
    rw [LinearMap.comp_apply, subspacePoly_def, hdimU, sigmaPoly_apply]
    dsimp [g]
    rw [sigmaPoly_apply]
    have hexp : (∑ i ∈ Finset.range (k + 1), c i * (σ ^ i)
          (∑ j ∈ Finset.range (n - k + 1), d j * (σ ^ j) x)) =
        ∑ p ∈ S, c p.1 * (σ ^ p.1) (d p.2) * (σ ^ (p.1 + p.2)) x := by
      calc ∑ i ∈ Finset.range (k + 1), c i * (σ ^ i)
            (∑ j ∈ Finset.range (n - k + 1), d j * (σ ^ j) x)
          = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (n - k + 1),
              c i * (σ ^ i) (d j) * (σ ^ (i + j)) x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, ← AlgEquiv.mul_apply, ← pow_add, mul_assoc]
        _ = ∑ p ∈ S, c p.1 * (σ ^ p.1) (d p.2) * (σ ^ (p.1 + p.2)) x := by
            rw [Finset.sum_product]
    rw [hexp, galoisEnd_apply]
    let f_idx : ℕ × ℕ → Fin n := fun p ↦
      if hp : p.1 + p.2 < n then ⟨p.1 + p.2, hp⟩ else ⟨0, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := f_idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases eq_or_ne (m : ℕ) 0 with hm0 | hm_ne
    · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
      rw [hm]
      have hfib : S.filter (fun p ↦ f_idx p = ⟨0, by omega⟩) = {(0, 0), (k, n - k)} := by
        ext ⟨i, j⟩
        simp only [S, f_idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij⟩
          split_ifs at hij with hlt
          · change i + j = 0 at hij
            left; omega
          · right
            have hge : k + (n - k) ≤ i + j := by
              have : n ≤ i + j := Nat.not_lt.mp hlt
              have : k + (n - k) = n := by dsimp [n]; omega
              omega
            have : i ≤ k := Nat.lt_succ_iff.mp hi
            have : j ≤ n - k := Nat.lt_succ_iff.mp hj
            exact ⟨by omega, by omega⟩
        · rintro (⟨hi0, hj0⟩ | ⟨hik, hjnk⟩)
          · rw [hi0, hj0]
            have hn0 : (0 : ℕ) < n := by dsimp [n]; omega
            exact ⟨⟨by omega, by omega⟩, by simp [hn0]⟩
          · rw [hik, hjnk]
            refine ⟨⟨by omega, by dsimp [n]; omega⟩, ?_⟩
            have hlt : ¬ k + (n - k) < n := by dsimp [n]; omega
            simp [hlt]
      have hne_pair : ((0 : ℕ), (0 : ℕ)) ≠ (k, n - k) := fun h ↦ by
        have := congr_arg Prod.fst h; omega
      rw [hfib, Finset.sum_pair hne_pair]
      have hkn : k + (n - k) = n := by dsimp [n]; omega
      change (c 0 * d 0 + 1) * (σ ^ 0) x =
        c 0 * (σ ^ 0) (d 0) * (σ ^ (0 + 0)) x +
          c k * (σ ^ k) (d (n - k)) * (σ ^ (k + (n - k))) x
      have hd_top' : d (n - k) = 1 := hd_top
      rw [add_zero, hkn, pow_zero, hpow_n, AlgEquiv.one_apply, AlgEquiv.one_apply,
        hc_top, hd_top', map_one]
      ring
    · have hfib : S.filter (fun p ↦ f_idx p = m) = S.filter (fun p ↦ p.1 + p.2 = (m : ℕ)) := by
        ext ⟨i, j⟩
        simp only [S, f_idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fin.ext_iff]
        constructor
        · rintro ⟨⟨hi, hj⟩, hij⟩
          split_ifs at hij with hlt
          · exact ⟨⟨hi, hj⟩, hij⟩
          · exact absurd hij.symm hm_ne
        · rintro ⟨⟨hi, hj⟩, hij⟩
          refine ⟨⟨hi, hj⟩, ?_⟩
          have hlt_m : i + j < n := hij.symm ▸ m.2
          simpa [hlt_m] using hij
      rw [hfib]
      dsimp [b]
      simp only [hm_ne, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
  have hb0 : b ⟨0, by omega⟩ = 0 := by
    have hzero : b = 0 := hσ.galoisEnd_injective (by rw [hb_eq, hfg, map_zero])
    exact congr_fun hzero ⟨0, by omega⟩
  have hc0 : c 0 = c₀ := by
    change c 0 * d 0 + 1 = 0 at hb0
    rw [hd0] at hb0
    have h1 : c 0 * c₀⁻¹ = 1 := by linear_combination -hb0
    calc c 0 = c 0 * c₀⁻¹ * c₀ := by rw [inv_mul_cancel_right₀ hc₀]
      _ = c₀ := by rw [h1, one_mul]
  refine ⟨c, hc_top, hc0, hc_gt, ?_⟩
  dsimp [c]
  rw [← hdimU, ← subspacePoly_def, ker_subspacePoly]

end DegreeOneAndDuality

end PaperLib.RankMetric
