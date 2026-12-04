module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Geometric Realization of the Discrete Series on Indefinite Unitary Groups
This module develops the geometric and algebraic realization of Harish-Chandra's discrete series
for the indefinite unitary group $U(p, q)$ of equal Cartan rank $n = p + q \ge 2$, following the
chiral $L^2$-spinor index method of Atiyah and Schmid, Parthasarathy's Dirac curvature bound, the
Kostant–Blattner minimal $K$-type formula, and Zuckerman coherent continuation across chambers.
## Main declarations
* `RepresentationTheory.RealReductive.AtiyahSchmidRealization.compactWeylIso`,
  `RepresentationTheory.RealReductive.AtiyahSchmidRealization.chamberCosetEquiv`,
  `RepresentationTheory.RealReductive.AtiyahSchmidRealization.index_compactWeyl`.
* `RepresentationTheory.RealReductive.AtiyahSchmidRealization.blattnerWeight`,
  `RepresentationTheory.RealReductive.AtiyahSchmidRealization.formalDegreeVal`,
  `RepresentationTheory.RealReductive.AtiyahSchmidRealization.blattnerMult`,
  `RepresentationTheory.RealReductive.AtiyahSchmidRealization.orbitPoly`.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.AtiyahSchmidRealization

/-! ### Root System and Weyl Chamber Packet Enumeration on $U(p, q)$ -/
/-- Full root system $\Phi_{p+q} = \{(i, j) \mid i \neq j\}$ of $\mathfrak{gl}_{p+q}$. -/
def allRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.univ.filter (fun r ↦ r.1 ≠ r.2)
/-- Standard positive root system $\Phi^+_{p+q} = \{(i, j) \mid i < j\}$. -/
def stdPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  Finset.univ.filter (fun r ↦ r.1 < r.2)
/-- Compact positive roots $\Phi^+_c(p, q)$ inside $\mathfrak{u}(p) \oplus \mathfrak{u}(q)$. -/
def compactPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (stdPosRoots p q).filter (fun r ↦ (r.1.1 < p ∧ r.2.1 < p) ∨ (p ≤ r.1.1 ∧ p ≤ r.2.1))
/-- Noncompact positive roots $\Phi^+_{\mathrm{nc}}(p, q) = \{(i, j) \mid i < p \le j\}$. -/
def noncompactPosRoots (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (stdPosRoots p q).filter (fun r ↦ r.1.1 < p ∧ p ≤ r.2.1)
/-- Compact and noncompact positive roots of $U(p, q)$ are disjoint. -/
theorem disjoint_compact_noncompact (p q : ℕ) :
    Disjoint (compactPosRoots p q) (noncompactPosRoots p q) :=
  Finset.disjoint_left.mpr fun r hrC hrN ↦ by
    simp only [compactPosRoots, noncompactPosRoots, Finset.mem_filter] at hrC hrN
    omega
/-- Every standard positive root of $U(p, q)$ is either compact or noncompact. -/
theorem compact_union_noncompact (p q : ℕ) :
    compactPosRoots p q ∪ noncompactPosRoots p q = stdPosRoots p q := Finset.ext fun r ↦ by
  simp only [Finset.mem_union, compactPosRoots, noncompactPosRoots, stdPosRoots, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.lt_def]
  omega
/-- Bijection between $\mathrm{Fin}\,p \times \mathrm{Fin}\,q$ and $\Phi^+_{\mathrm{nc}}(p, q)$. -/
def noncompactEquiv (p q : ℕ) : Fin p × Fin q ≃ {r // r ∈ noncompactPosRoots p q} where
  toFun ab := ⟨(⟨ab.1.1, Nat.lt_add_right q ab.1.2⟩, ⟨p + ab.2.1, Nat.add_lt_add_left ab.2.2 p⟩), by
    simp only [noncompactPosRoots, stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def]
    exact ⟨Nat.lt_of_lt_of_le ab.1.2 (Nat.le_add_right p ab.2.1), ab.1.2, Nat.le_add_right p _⟩⟩
  invFun r := (⟨r.1.1.1, (Finset.mem_filter.mp r.2).2.1⟩,
    ⟨r.1.2.1 - p, Nat.sub_lt_left_of_lt_add (Finset.mem_filter.mp r.2).2.2 r.1.2.2⟩)
  left_inv ab := Prod.ext (Fin.ext rfl) (Fin.ext (Nat.add_sub_cancel_left p ab.2.1))
  right_inv r := Subtype.ext (Prod.ext (Fin.ext rfl)
    (Fin.ext (Nat.add_sub_of_le (Finset.mem_filter.mp r.2).2.2)))
/-- The number of noncompact positive roots of $U(p, q)$ equals $pq$. -/
@[scoped simp]
theorem card_noncompactPosRoots (p q : ℕ) : (noncompactPosRoots p q).card = p * q := by
  rw [← Fintype.card_coe (noncompactPosRoots p q), ← Fintype.card_congr (noncompactEquiv p q)]
  simp
/-- The first $p$ indices in $\mathrm{Fin}(p + q)$, indexing the compact $U(p)$ block. -/
def compactBlock (p q : ℕ) : Finset (Fin (p + q)) :=
  Finset.univ.filter (fun i : Fin (p + q) ↦ i.1 < p)
/-- The compact coordinate block has cardinality $p$. -/
@[scoped simp] theorem card_compactBlock (p q : ℕ) : (compactBlock p q).card = p := by
  refine ((compactBlock p q).card_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin p))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    fun a _ ↦ ⟨⟨a.1, Nat.lt_add_right q a.2⟩, by simp [compactBlock, a.2], rfl⟩).trans (by simp)
/-- Compact Weyl subgroup $W_K(p, q) \subseteq S_{p+q}$ stabilizing the $U(p)$ and $U(q)$ blocks. -/
def compactWeylSubgroup (p q : ℕ) : Subgroup (Equiv.Perm (Fin (p + q))) where
  carrier := {σ | ∀ i : Fin (p + q), (σ i).1 < p ↔ i.1 < p}
  mul_mem' {σ τ} hσ hτ i := (hσ (τ i)).trans (hτ i)
  one_mem' _ := Iff.rfl
  inv_mem' {σ} hσ i := by simpa using (hσ (σ.symm i)).symm
/-- Membership criterion for `compactWeylSubgroup p q`. -/
@[scoped simp] theorem mem_compactWeyl_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ compactWeylSubgroup p q ↔ ∀ i : Fin (p + q), (σ i).1 < p ↔ i.1 < p := Iff.rfl
/-- Computable `Finset` enumeration of $W_K(p, q)$. -/
def compactWeylFinset (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter (fun σ ↦ ∀ i : Fin (p + q), (σ i).1 < p ↔ i.1 < p)
/-- Explicit group isomorphism $S_p \times S_q \simeq_* W_K(p, q)$. -/
noncomputable def compactWeylIso (p q : ℕ) :
    (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) ≃* compactWeylSubgroup p q := by
  let hom : (Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) →* compactWeylSubgroup p q :=
    { toFun := fun ab ↦
        ⟨finSumFinEquiv.symm.trans ((Equiv.sumCongr ab.1 ab.2).trans finSumFinEquiv), fun i ↦ by
          rcases finSumFinEquiv.surjective i with ⟨a | b, rfl⟩
          · simp
          · simp⟩
      map_one' := Subtype.ext (Equiv.ext fun _ ↦ by simp)
      map_mul' := fun _ _ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp [Equiv.Perm.mul_apply]) }
  refine MulEquiv.ofBijective hom ⟨fun ab cd h ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · have hval := congrArg Subtype.val h
    exact Prod.ext
      (Equiv.ext fun x ↦ by simpa [hom] using Equiv.Perm.congr_fun hval (finSumFinEquiv (.inl x)))
      (Equiv.ext fun x ↦ by simpa [hom] using
        finSumFinEquiv.injective (Equiv.Perm.congr_fun hval (finSumFinEquiv (.inr x))))
  · let τ : Equiv.Perm (Fin p ⊕ Fin q) := finSumFinEquiv.trans (σ.trans finSumFinEquiv.symm)
    have hmap : Set.MapsTo τ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have ha : (σ (finSumFinEquiv (Sum.inl a))).1 < p := by
        rw [mem_compactWeyl_iff.mp hσ]
        simp
      rcases finSumFinEquiv.surjective (σ (finSumFinEquiv (Sum.inl a))) with ⟨a' | b', hs⟩
      · exact ⟨a', by simpa [τ] using congrArg finSumFinEquiv.symm hs⟩
      · rw [← hs] at ha
        simp at ha
    obtain ⟨ab, hab⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmap
    refine ⟨ab, Subtype.ext (Equiv.ext fun i ↦ ?_)⟩
    simpa [hom, τ, Equiv.Perm.sumCongrHom] using
      congrArg finSumFinEquiv (Equiv.Perm.congr_fun hab (finSumFinEquiv.symm i))
/-- The compact Weyl group $W_K(p, q)$ has cardinality $p!\,q!$. -/
theorem card_compactWeyl (p q : ℕ) :
    Nat.card (compactWeylSubgroup p q) = p.factorial * q.factorial := by
  rw [← Nat.card_congr (compactWeylIso p q).toEquiv, Nat.card_eq_fintype_card]
  simp [Fintype.card_perm]
/-- Binomial equivalence between cosets $W_G / W_K(p, q)$ and $p$-subsets of $\mathrm{Fin}(p+q)$. -/
noncomputable def chamberCosetEquiv (p q : ℕ) :
    (Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) ≃
      {S : Finset (Fin (p + q)) // S ∈ (Finset.univ : Finset (Fin (p + q))).powersetCard p} := by
  refine Equiv.ofBijective (Quotient.lift
    (fun w : Equiv.Perm (Fin (p + q)) ↦ ⟨(compactBlock p q).map w.toEmbedding,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, card_compactBlock]⟩⟩)
    (fun w1 w2 hrel ↦ Subtype.ext (Finset.ext fun j ↦ by
      have hw := QuotientGroup.leftRel_apply.mp hrel
      have hinv : w2⁻¹ * w1 ∈ compactWeylSubgroup p q := by
        simpa [mul_inv_rev] using (compactWeylSubgroup p q).inv_mem hw
      simp only [Finset.mem_map, Equiv.toEmbedding_apply, compactBlock, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ ↦ ⟨(w2⁻¹ * w1) i, (mem_compactWeyl_iff.mp hinv i).mpr hi,
          by simpa [Equiv.Perm.mul_apply] using congrArg id heq⟩,
        fun ⟨i, hi, heq⟩ ↦ ⟨(w1⁻¹ * w2) i, (mem_compactWeyl_iff.mp hw i).mpr hi,
          by simpa [Equiv.Perm.mul_apply] using congrArg id heq⟩⟩)))
    ⟨fun q1 q2 hq ↦ ?_, fun ⟨S, hS⟩ ↦ ?_⟩
  · refine Quotient.inductionOn₂ q1 q2 (fun w1 w2 h ↦ QuotientGroup.eq.mpr ?_) hq
    have hval : (compactBlock p q).map w1.toEmbedding = (compactBlock p q).map w2.toEmbedding :=
      congrArg Subtype.val h
    rw [mem_compactWeyl_iff]
    intro i
    have hmem := Finset.ext_iff.mp hval (w2 i)
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, compactBlock, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    exact ⟨fun hi ↦ by
        obtain ⟨k, hk, hkw⟩ := hmem.mp ⟨w1.symm (w2 i), hi, w1.apply_symm_apply (w2 i)⟩
        exact w2.injective hkw ▸ hk,
      fun hi ↦ by
        obtain ⟨k, hk, hkw⟩ := hmem.mpr ⟨i, hi, rfl⟩
        have hki : (w1⁻¹ * w2) i = k :=
          w1.injective (by simpa [Equiv.Perm.mul_apply] using hkw.symm)
        rwa [hki]⟩
  · have hScard : S.card = p := (Finset.mem_powersetCard.mp hS).2
    let A := compactBlock p q
    let e1 : A ≃ S := Fintype.equivOfCardEq (by simp [A, card_compactBlock, hScard])
    let e2 : (Aᶜ : Finset (Fin (p + q))) ≃ (Sᶜ : Finset (Fin (p + q))) :=
      Fintype.equivOfCardEq (by simp [A, card_compactBlock, hScard])
    let w : Equiv.Perm (Fin (p + q)) :=
      { toFun := fun i ↦ if hi : i ∈ A then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, Finset.mem_compl.mpr hi⟩).1
        invFun := fun j ↦
          if hj : j ∈ S then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).1
        left_inv := fun i ↦ if hi : i ∈ A then by simp [hi, (e1 ⟨i, hi⟩).2]
          else by simp [hi, Finset.mem_compl.mp (e2 ⟨i, Finset.mem_compl.mpr hi⟩).2]
        right_inv := fun j ↦ if hj : j ∈ S then by simp [hj, (e1.symm ⟨j, hj⟩).2]
          else by simp [hj, Finset.mem_compl.mp (e2.symm ⟨j, Finset.mem_compl.mpr hj⟩).2] }
    refine ⟨QuotientGroup.mk w, Subtype.ext (Finset.ext fun j ↦ ?_)⟩
    change j ∈ A.map w.toEmbedding ↔ j ∈ S
    rw [Finset.mem_map]
    exact ⟨fun ⟨i, hi, hji⟩ ↦ hji ▸ (by simp [w, hi, (e1 ⟨i, hi⟩).2]),
      fun hj ↦ ⟨w.symm j, by simp [w, hj, (e1.symm ⟨j, hj⟩).2], w.apply_symm_apply j⟩⟩
/-- Exact discrete-series chamber index $[W_G : W_K(p, q)] = \binom{p+q}{p}$. -/
theorem index_compactWeyl (p q : ℕ) : (compactWeylSubgroup p q).index = (p + q).choose p := by
  change Nat.card (Equiv.Perm (Fin (p + q)) ⧸ compactWeylSubgroup p q) = (p + q).choose p
  rw [Nat.card_congr (chamberCosetEquiv p q), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Harish-Chandra Parameters, Chambers $\Psi^+(\Lambda)$, and Blattner Weights -/
/-- Root pairing $\langle \mu, e_i - e_j \rangle = \mu_i - \mu_j$. -/
def rootPair {R : Type*} [Sub R] {n : ℕ} (μ : Fin n → R) (r : Fin n × Fin n) : R := μ r.1 - μ r.2
@[scoped simp]
theorem rootPair_apply {R : Type*} [Sub R] {n : ℕ} (μ : Fin n → R) (r : Fin n × Fin n) :
    rootPair μ r = μ r.1 - μ r.2 := rfl
/-- Standard root vector $e_i - e_j$ in $R^n$. -/
def rootVec {R : Type*} [Ring R] {n : ℕ} (r : Fin n × Fin n) (i : Fin n) : R :=
  (if i = r.1 then 1 else 0) - (if i = r.2 then 1 else 0)
/-- Doubled Weyl vector $2\rho_G$ of $\mathfrak{gl}_{p+q}$. -/
def twoRhoG (p q : ℕ) (i : Fin (p + q)) : ℤ := (p + q : ℤ) - 1 - 2 * (i.1 : ℤ)
/-- Doubled compact Weyl vector $2\rho_K$ of $\mathfrak{u}(p) \oplus \mathfrak{u}(q)$. -/
def twoRhoK (p q : ℕ) (i : Fin (p + q)) : ℤ :=
  if i.1 < p then (p : ℤ) - 1 - 2 * (i.1 : ℤ) else (q : ℤ) - 1 - 2 * ((i.1 - p : ℕ) : ℤ)
/-- Half-sum $\rho_G$ of standard positive roots over $k$. -/
noncomputable def rhoG (k : Type*) [Field k] (p q : ℕ) (i : Fin (p + q)) : k :=
  (twoRhoG p q i : k) / 2
/-- Half-sum $\rho_K$ of compact positive roots over $k$. -/
noncomputable def rhoK (k : Type*) [Field k] (p q : ℕ) (i : Fin (p + q)) : k :=
  (twoRhoK p q i : k) / 2
/-- Doubled Harish-Chandra parameter $2\Lambda = 2\lambda_0 + 2\rho_G \in \mathbb{Z}^{p+q}$. -/
def hcTwoParam {p q : ℕ} (lam : Fin (p + q) → ℤ) (i : Fin (p + q)) : ℤ := 2 * lam i + twoRhoG p q i
/-- Harish-Chandra parameter $\Lambda = \lambda_0 + \rho_G$ valued in $k$. -/
noncomputable def hcParam (k : Type*) [Field k] {p q : ℕ} (lam : Fin (p + q) → ℤ)
    (i : Fin (p + q)) : k := (lam i : k) + rhoG k p q i
/-- Doubled root pairing $\langle 2\Lambda, \alpha \rangle \in \mathbb{Z}$. -/
def hcTwoPair {p q : ℕ} (lam : Fin (p + q) → ℤ) (r : Fin (p + q) × Fin (p + q)) : ℤ :=
  rootPair (hcTwoParam lam) r
/-- Formula $\langle 2\Lambda, e_i - e_j \rangle = 2(\lambda_0(i) - \lambda_0(j) + j - i)$. -/
theorem hcTwoPair_eq {p q : ℕ} (lam : Fin (p + q) → ℤ) (r : Fin (p + q) × Fin (p + q)) :
    hcTwoPair lam r = 2 * (lam r.1 - lam r.2 + (r.2.1 : ℤ) - (r.1.1 : ℤ)) := by
  simp only [hcTwoPair, rootPair, hcTwoParam, twoRhoG]
  ring
/-- Identity $2\langle \Lambda, \alpha \rangle = \langle 2\Lambda, \alpha \rangle$ over $k$. -/
theorem two_mul_hcParam_pair (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    (lam : Fin (p + q) → ℤ) (r : Fin (p + q) × Fin (p + q)) :
    2 * rootPair (hcParam k lam) r = (hcTwoPair lam r : k) := by
  simp only [rootPair, hcParam, rhoG, hcTwoPair, hcTwoParam]
  push_cast
  ring
/-- Every standard root pair $(i, j)$ pairs with $\rho_G$ to $j - i$. -/
theorem rhoG_pair_eq (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    {r : Fin (p + q) × Fin (p + q)} : rootPair (rhoG k p q) r = (r.2.1 : k) - (r.1.1 : k) := by
  simp only [rootPair, rhoG, twoRhoG]
  push_cast
  ring
/-- Nonvanishing Weyl denominator guard $\langle \rho_G, \alpha \rangle \neq 0$ on $\Phi^+$. -/
theorem rhoG_pair_ne_zero (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ stdPosRoots p q) :
    rootPair (rhoG k p q) r ≠ 0 := by
  rw [rhoG_pair_eq]
  have hlt : r.1.1 < r.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hr).2
  intro h
  have heq := Int.cast_injective (show ((r.2.1 : ℤ) : k) = ((r.1.1 : ℤ) : k) by
    push_cast
    exact sub_eq_zero.mp h)
  omega
/-- Every compact positive root $(i, j) \in \Phi^+_c(p, q)$ pairs with $\rho_K$ to $j - i$. -/
theorem rhoK_pair_eq_of_compact (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ compactPosRoots p q) :
    rootPair (rhoK k p q) r = (r.2.1 : k) - (r.1.1 : k) := by
  simp only [compactPosRoots, stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  simp only [rootPair, rhoK, twoRhoK]
  rcases hr.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, ↓reduceIte]
    push_cast
    ring
  · simp only [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, ↓reduceIte, Int.ofNat_sub h1, Int.ofNat_sub h2]
    push_cast
    ring
/-- Nonvanishing compact denominator guard $\langle \rho_K, \alpha \rangle \neq 0$ on $\Phi^+_c$. -/
theorem rhoK_pair_ne_zero (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ compactPosRoots p q) :
    rootPair (rhoK k p q) r ≠ 0 := by
  rw [rhoK_pair_eq_of_compact k hr, ← rhoG_pair_eq k]
  exact rhoG_pair_ne_zero k (Finset.mem_filter.mp hr).1
/-- Regularity predicate $\langle 2\Lambda, \alpha \rangle \neq 0$ for all $\alpha \in \Phi^+$. -/
def IsRegularParam {p q : ℕ} (lam : Fin (p + q) → ℤ) : Prop :=
  ∀ r ∈ stdPosRoots p q, hcTwoPair lam r ≠ 0
/-- Compact dominance predicate $\langle 2\Lambda, \alpha \rangle > 0$ on $\Phi^+_c(p, q)$. -/
def IsCompactDom {p q : ℕ} (lam : Fin (p + q) → ℤ) : Prop :=
  ∀ r ∈ compactPosRoots p q, 0 < hcTwoPair lam r
/-- Discrete-series chamber parameter predicate combining regularity and compact dominance. -/
def IsChamberParam {p q : ℕ} (lam : Fin (p + q) → ℤ) : Prop := IsRegularParam lam ∧ IsCompactDom lam
/-- Chamber degree $q(\Lambda)$ counting positive noncompact roots with positive pairing. -/
def chamberDeg {p q : ℕ} (lam : Fin (p + q) → ℤ) : ℕ :=
  ((noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r)).card
/-- Chamber orientation sign $\epsilon(\Lambda) = (-1)^{q(\Lambda)}$. -/
def chamberSign {p q : ℕ} (lam : Fin (p + q) → ℤ) : ℤ := (-1 : ℤ) ^ chamberDeg lam
/-- Upper bound $q(\Lambda) \le pq$ on the chamber degree. -/
theorem chamberDeg_le {p q : ℕ} (lam : Fin (p + q) → ℤ) : chamberDeg lam ≤ p * q :=
  (Finset.card_filter_le _ _).trans (card_noncompactPosRoots p q).le
/-- The chamber orientation sign squares to $1$. -/
@[scoped simp]
theorem chamberSign_sq {p q : ℕ} (lam : Fin (p + q) → ℤ) : chamberSign lam ^ 2 = 1 := by
  rw [chamberSign, sq, ← mul_pow]
  simp
/-- Positive root system $\Psi^+(\Lambda)$ where $\langle 2\Lambda, \alpha \rangle > 0$. -/
def psiPosRoots {p q : ℕ} (lam : Fin (p + q) → ℤ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (allRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r)
/-- Compact positive roots $\Psi^+_c(\Lambda)$ inside $\Psi^+(\Lambda)$. -/
def psiCompactRoots {p q : ℕ} (lam : Fin (p + q) → ℤ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (psiPosRoots lam).filter (fun r ↦ (r.1.1 < p ∧ r.2.1 < p) ∨ (p ≤ r.1.1 ∧ p ≤ r.2.1))
/-- Noncompact positive roots $\Psi^+_{\mathrm{nc}}(\Lambda)$ inside $\Psi^+(\Lambda)$. -/
def psiNoncompactRoots {p q : ℕ} (lam : Fin (p + q) → ℤ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (psiPosRoots lam).filter (fun r ↦ ¬ ((r.1.1 < p ∧ r.2.1 < p) ∨ (p ≤ r.1.1 ∧ p ≤ r.2.1)))
/-- Every root in $\Psi^+(\Lambda)$ pairs strictly positively with $2\Lambda$. -/
theorem hcTwoPair_pos_of_psi {p q : ℕ} {lam : Fin (p + q) → ℤ}
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ psiPosRoots lam) : 0 < hcTwoPair lam r :=
  (Finset.mem_filter.mp hr).2
/-- For a compact-dominant regular parameter, $\Psi^+_c(\Lambda) = \Phi^+_c(p, q)$. -/
theorem psiCompact_eq_of_chamber {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsChamberParam lam) :
    psiCompactRoots lam = compactPosRoots p q := by
  ext r
  simp only [psiCompactRoots, psiPosRoots, allRoots, compactPosRoots, stdPosRoots,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  refine ⟨fun ⟨⟨hne, hpos⟩, hblk⟩ ↦ ⟨?_, hblk⟩, fun ⟨hlt, hblk⟩ ↦ ?_⟩
  · by_contra hnot
    have hne_val : r.1.1 ≠ r.2.1 := fun hv ↦ hne (Fin.ext hv)
    have hgt : r.2.1 < r.1.1 := by omega
    have hpos_swap := h.2 r.swap (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr hgt⟩,
        hblk.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)⟩)
    simp only [hcTwoPair, rootPair, Prod.fst_swap, Prod.snd_swap] at hpos hpos_swap
    omega
  · exact ⟨⟨fun heq ↦ Nat.lt_irrefl _ (heq ▸ hlt),
      h.2 r (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Fin.lt_def.mpr hlt⟩, hblk⟩)⟩, hblk⟩
/-- Half-sum $\rho_c(\Lambda)$ of $\Lambda$-positive compact roots over $k$. -/
noncomputable def rhoCompact (k : Type*) [Field k] {p q : ℕ} (lam : Fin (p + q) → ℤ)
    (i : Fin (p + q)) : k := (∑ r ∈ psiCompactRoots lam, rootVec (R := k) r i) / 2
/-- Half-sum $\rho_{\mathrm{nc}}(\Lambda)$ of $\Lambda$-positive noncompact roots over $k$. -/
noncomputable def rhoNoncompact (k : Type*) [Field k] {p q : ℕ} (lam : Fin (p + q) → ℤ)
    (i : Fin (p + q)) : k := (∑ r ∈ psiNoncompactRoots lam, rootVec (R := k) r i) / 2
/-- Blattner minimal $K$-type parameter $\Lambda + \rho_{\mathrm{nc}}(\Lambda) - \rho_K$. -/
noncomputable def blattnerWeight (k : Type*) [Field k] {p q : ℕ} (lam : Fin (p + q) → ℤ)
    (i : Fin (p + q)) : k := hcParam k lam i + rhoNoncompact k lam i - rhoK k p q i
/-- Integral Blattner minimal $K$-type weight in $\mathbb{Z}^{p+q}$. -/
def blattnerInt {p q : ℕ} (lam : Fin (p + q) → ℤ) (i : Fin (p + q)) : ℤ :=
  lam i + ∑ r ∈ (noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r), rootVec (R := ℤ) r i
private theorem cast_rootVec (k : Type*) [Ring k] {n : ℕ} (r : Fin n × Fin n) (i : Fin n) :
    rootVec (R := k) r i = ((rootVec (R := ℤ) r i : ℤ) : k) := by
  simp only [rootVec, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
private theorem card_noncompactTail (p q : ℕ) :
    (Finset.univ.filter (fun j : Fin (p + q) ↦ p ≤ j.1)).card = q := by
  refine ((Finset.univ.filter (fun j : Fin (p + q) ↦ p ≤ j.1)).card_bij
    (fun j hj ↦ (⟨j.1 - p, Nat.sub_lt_left_of_lt_add (Finset.mem_filter.mp hj).2 j.2⟩ : Fin q))
    (fun _ _ ↦ Finset.mem_univ _) ?_
    fun b _ ↦ ⟨⟨p + b.1, Nat.add_lt_add_left b.2 p⟩, by simp, Fin.ext (by simp)⟩).trans (by simp)
  intro j1 hj1 j2 hj2 heq
  have h1 := (Finset.mem_filter.mp hj1).2
  have h2 := (Finset.mem_filter.mp hj2).2
  have hv : j1.1 - p = j2.1 - p := congrArg Fin.val heq
  exact Fin.ext (by omega)
private theorem sum_stdPosRoots_rootVec (p q : ℕ) (i : Fin (p + q)) :
    ∑ r ∈ stdPosRoots p q, rootVec (R := ℤ) r i = twoRhoG p q i := by
  simp only [rootVec, Finset.sum_sub_distrib, Finset.sum_boole]
  have h1 : ((stdPosRoots p q).filter (fun r ↦ i = r.1)).card = p + q - 1 - i.1 := by
    rw [← Fin.card_Ioi i]
    exact Finset.card_bij (fun r _ ↦ r.2)
      (fun r hr ↦ Finset.mem_Ioi.mpr ((Finset.mem_filter.mp hr).2 ▸
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2))
      (fun _ hr1 _ hr2 h ↦ Prod.ext
        (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2) h)
      fun j hj ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Ioi.mp hj⟩, rfl⟩, rfl⟩
  have h2 : ((stdPosRoots p q).filter (fun r ↦ i = r.2)).card = i.1 := by
    rw [← Fin.card_Iio i]
    exact Finset.card_bij (fun r _ ↦ r.1)
      (fun r hr ↦ Finset.mem_Iio.mpr ((Finset.mem_filter.mp hr).2 ▸
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2))
      (fun _ hr1 _ hr2 h ↦ Prod.ext h
        (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2))
      fun j hj ↦ ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_Iio.mp hj⟩, rfl⟩, rfl⟩
  rw [h1, h2]
  have hi := i.2
  simp only [twoRhoG]
  omega
private theorem sum_noncompact_rootVec (p q : ℕ) (i : Fin (p + q)) :
    ∑ r ∈ noncompactPosRoots p q, rootVec (R := ℤ) r i =
      if i.1 < p then (q : ℤ) else -(p : ℤ) := by
  simp only [rootVec, Finset.sum_sub_distrib, Finset.sum_boole]
  by_cases hi : i.1 < p
  · have h1 : ((noncompactPosRoots p q).filter (fun r ↦ i = r.1)).card = q :=
      (Finset.card_bij (fun (r : Fin (p + q) × Fin (p + q)) _ ↦ r.2)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2⟩)
        (fun _ hr1 _ hr2 h ↦ Prod.ext
          (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2) h)
        fun j hj ↦ by
          have hjp := (Finset.mem_filter.mp hj).2
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.lt_of_lt_of_le hi hjp)⟩, hi, hjp⟩, rfl⟩, rfl⟩
      ).trans (card_noncompactTail p q)
    have h2 : ((noncompactPosRoots p q).filter (fun r ↦ i = r.2)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ hr heq ↦
        Nat.not_le_of_gt hi (heq ▸ (Finset.mem_filter.mp hr).2.2))
    simp [hi, h1, h2]
  · have hpi : p ≤ i.1 := Nat.not_lt.mp hi
    have h1 : ((noncompactPosRoots p q).filter (fun r ↦ i = r.1)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ hr heq ↦
        Nat.not_lt_of_ge hpi (heq ▸ (Finset.mem_filter.mp hr).2.1))
    have h2 : ((noncompactPosRoots p q).filter (fun r ↦ i = r.2)).card = p :=
      (Finset.card_bij (fun (r : Fin (p + q) × Fin (p + q)) _ ↦ r.1)
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.1⟩)
        (fun _ hr1 _ hr2 h ↦ Prod.ext h
          (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2))
        fun j hj ↦ by
          have hjp := (Finset.mem_filter.mp hj).2
          exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.lt_of_lt_of_le hjp hpi)⟩, hjp, hpi⟩, rfl⟩, rfl⟩
      ).trans (card_compactBlock p q)
    simp [hi, h1, h2]
private theorem sum_compactPos_rootVec (p q : ℕ) (i : Fin (p + q)) :
    ∑ r ∈ compactPosRoots p q, rootVec (R := ℤ) r i = twoRhoK p q i := by
  have hunion := Finset.sum_union (disjoint_compact_noncompact p q)
    (f := fun r ↦ rootVec (R := ℤ) r i)
  rw [compact_union_noncompact, sum_stdPosRoots_rootVec, sum_noncompact_rootVec] at hunion
  simp only [twoRhoG, twoRhoK] at hunion ⊢
  by_cases hi : i.1 < p
  · simp only [hi, ↓reduceIte] at hunion ⊢
    omega
  · simp only [hi, ↓reduceIte, Int.ofNat_sub (Nat.not_lt.mp hi)] at hunion ⊢
    omega
/-- For any discrete-series chamber parameter $\Lambda$, $\rho_c(\Lambda) = \rho_K$. -/
theorem rhoCompact_eq_rhoK (k : Type*) [Field k] {p q : ℕ} {lam : Fin (p + q) → ℤ}
    (h : IsChamberParam lam) (i : Fin (p + q)) : rhoCompact k lam i = rhoK k p q i := by
  simp only [rhoCompact, psiCompact_eq_of_chamber h, rhoK, ← sum_compactPos_rootVec, Int.cast_sum]
  exact congrArg (· / 2) (Finset.sum_congr rfl fun r _ ↦ cast_rootVec k r i)
private theorem psiNoncompact_partition {p q : ℕ} (lam : Fin (p + q) → ℤ) :
    psiNoncompactRoots lam =
      (noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r) ∪
        ((noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0)).map
          (Equiv.prodComm (Fin (p + q)) (Fin (p + q))).toEmbedding := by
  ext ⟨a, b⟩
  simp only [psiNoncompactRoots, psiPosRoots, allRoots, noncompactPosRoots, stdPosRoots,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.prodComm_apply, Fin.lt_def]
  refine ⟨fun ⟨⟨hne, hpos⟩, hnc⟩ ↦ ?_, ?_⟩
  · by_cases hab : a.1 < b.1
    · exact Or.inl ⟨⟨hab, by omega, by omega⟩, hpos⟩
    · have hne' : a.1 ≠ b.1 := fun hv ↦ hne (Fin.ext hv)
      have hba : b.1 < a.1 := by omega
      have hbp : b.1 < p := by omega
      have hap : p ≤ a.1 := by omega
      refine Or.inr ⟨(b, a), ⟨⟨hba, hbp, hap⟩, ?_⟩, rfl⟩
      simp only [hcTwoPair, rootPair] at hpos ⊢
      omega
  · rintro (⟨⟨hab, _, _⟩, hpos⟩ | ⟨⟨c, d⟩, ⟨⟨hcd, _, _⟩, hneg⟩, hswap⟩)
    · exact ⟨⟨fun heq ↦ Nat.lt_irrefl _ (heq ▸ hab), hpos⟩, by omega⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
      refine ⟨⟨fun heq ↦ Nat.lt_irrefl _ (heq ▸ hcd), ?_⟩, by omega⟩
      simp only [hcTwoPair, rootPair] at hneg ⊢
      omega
private theorem psiNoncompact_disjoint {p q : ℕ} (lam : Fin (p + q) → ℤ) :
    Disjoint ((noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r))
      (((noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0)).map
        (Equiv.prodComm (Fin (p + q)) (Fin (p + q))).toEmbedding) :=
  Finset.disjoint_left.mpr fun r hr1 hr2 ↦ by
  simp only [noncompactPosRoots, stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.toEmbedding_apply, Equiv.prodComm_apply, Fin.lt_def] at hr1 hr2
  rcases hr2 with ⟨⟨c, d⟩, ⟨⟨hcd, _, _⟩, _⟩, hswap⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hswap
  exact Nat.lt_asymm hcd hr1.1.1
private theorem noncompact_sign_union {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsRegularParam lam) :
    (noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r) ∪
      (noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0) = noncompactPosRoots p q :=
  Finset.ext fun r ↦ by
  simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h1 ↦ h1.elim And.left And.left, fun hr ↦
    (lt_or_gt_of_ne (h r (Finset.mem_filter.mp hr).1)).elim
      (fun hn ↦ Or.inr ⟨hr, hn⟩) (fun hp ↦ Or.inl ⟨hr, hp⟩)⟩
/-- Spin$^c$ integrality: `blattnerWeight` equals `blattnerInt` for regular $\Lambda$. -/
theorem blattnerWeight_eq_intCast (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    {lam : Fin (p + q) → ℤ} (h : IsRegularParam lam) (i : Fin (p + q)) :
    blattnerWeight k lam i = (blattnerInt lam i : k) := by
  have hdisj : Disjoint ((noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r))
      ((noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hsum_psi : ∑ r ∈ psiNoncompactRoots lam, rootVec (R := ℤ) r i =
      2 * (∑ r ∈ (noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r),
        rootVec (R := ℤ) r i) - ∑ r ∈ noncompactPosRoots p q, rootVec (R := ℤ) r i := by
    rw [psiNoncompact_partition lam, Finset.sum_union (psiNoncompact_disjoint lam), Finset.sum_map]
    have hswap : ∀ r ∈ (noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0),
        rootVec (R := ℤ) ((Equiv.prodComm (Fin (p + q)) (Fin (p + q))).toEmbedding r) i =
          -rootVec (R := ℤ) r i := fun r _ ↦ by
      simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, rootVec, Prod.fst_swap,
        Prod.snd_swap]
      omega
    rw [Finset.sum_congr rfl hswap, Finset.sum_neg_distrib]
    have hsplit := (Finset.sum_union hdisj (f := fun r ↦ rootVec (R := ℤ) r i)).symm
    rw [noncompact_sign_union h] at hsplit
    linarith
  have hrho_diff : twoRhoG p q i - twoRhoK p q i =
      ∑ r ∈ noncompactPosRoots p q, rootVec (R := ℤ) r i := by
    rw [← sum_stdPosRoots_rootVec, ← sum_compactPos_rootVec, ← compact_union_noncompact,
      Finset.sum_union (disjoint_compact_noncompact p q)]
    ring
  refine mul_left_cancel₀ two_ne_zero ?_
  simp only [blattnerWeight, hcParam, rhoG, rhoK, rhoNoncompact, blattnerInt]
  have hcast : ∑ r ∈ psiNoncompactRoots lam, rootVec (R := k) r i =
      ((∑ r ∈ psiNoncompactRoots lam, rootVec (R := ℤ) r i : ℤ) : k) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ ↦ cast_rootVec k r i
  rw [hcast, hsum_psi, ← hrho_diff]
  push_cast
  ring
private theorem lam_antitone_compact {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsCompactDom lam) :
    ∀ d : ℕ, ∀ r ∈ compactPosRoots p q, r.2.1 - r.1.1 = d → lam r.2 ≤ lam r.1 := by
  intro d
  induction d with
  | zero =>
    intro r hr hd
    have hlt := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    omega
  | succ d ih =>
    intro r hr hd
    by_cases hd0 : d = 0
    · have hp := h r hr
      have heq := hcTwoPair_eq lam r
      omega
    · have h2 := r.2.2
      let m : Fin (p + q) := ⟨r.1.1 + 1, by omega⟩
      have hrm1 : (r.1, m) ∈ compactPosRoots p q := by
        simp only [compactPosRoots, stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, m] at hr ⊢
        exact ⟨by omega, by omega⟩
      have hrm2 : (m, r.2) ∈ compactPosRoots p q := by
        simp only [compactPosRoots, stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, m] at hr ⊢
        exact ⟨by omega, by omega⟩
      have hstep1 : lam m ≤ lam r.1 := by
        have hp1 := h (r.1, m) hrm1
        rw [hcTwoPair_eq] at hp1
        dsimp only [m] at hp1 ⊢
        omega
      have hdm : r.2.1 - m.1 = d := by
        dsimp [m] at *
        omega
      exact le_trans (ih (m, r.2) hrm2 hdm) hstep1
/-- Compact dominance of `blattnerInt lam` along $\Phi^+_c(p, q)$ on chambers. -/
theorem blattnerInt_compact_dom {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsChamberParam lam)
    {r : Fin (p + q) × Fin (p + q)} (hr : r ∈ compactPosRoots p q) :
    0 ≤ rootPair (blattnerInt lam) r := by
  have hpos : 0 < hcTwoPair lam r := h.2 r hr
  have hlam0 : lam r.2 ≤ lam r.1 := lam_antitone_compact h.2 (r.2.1 - r.1.1) r hr rfl
  let S := (noncompactPosRoots p q).filter (fun s ↦ 0 < hcTwoPair lam s)
  have hsub : rootPair (blattnerInt lam) r =
      (lam r.1 - lam r.2) + ∑ s ∈ S, (rootVec (R := ℤ) s r.1 - rootVec (R := ℤ) s r.2) := by
    dsimp only [rootPair, blattnerInt, S]
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsub]
  rcases (Finset.mem_filter.mp hr).2 with ⟨hp1, hp2⟩ | ⟨hq1, hq2⟩
  · have hvec : ∀ i : Fin (p + q), i.1 < p → ∀ s ∈ S,
        rootVec (R := ℤ) s i = if i = s.1 then 1 else 0 := fun i hip s hs ↦ by
      have hs2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.2
      simp [rootVec, show i ≠ s.2 from fun heq ↦ Nat.not_le_of_gt hip (heq ▸ hs2)]
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (hvec r.1 hp1),
      Finset.sum_congr rfl (hvec r.2 hp2), Finset.sum_boole, Finset.sum_boole]
    have hle : (S.filter (fun s ↦ r.2 = s.1)).card ≤ (S.filter (fun s ↦ r.1 = s.1)).card := by
      refine Finset.card_le_card_of_injOn (fun s ↦ (r.1, s.2)) (fun s hs ↦ ?_)
        fun _ hs1 _ hs2 heq ↦ Prod.ext
          (((Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2).symm.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2) (Prod.mk.inj heq).2
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsS, hr2s⟩
      rcases Finset.mem_filter.mp hsS with ⟨hsN, hspos⟩
      have hsp : p ≤ s.2.1 := (Finset.mem_filter.mp hsN).2.2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (Nat.lt_of_lt_of_le hp1 hsp)⟩, hp1, hsp⟩, ?_⟩, rfl⟩)
      simp only [hcTwoPair, rootPair] at hspos hpos ⊢
      rw [← hr2s] at hspos
      omega
    omega
  · have hvec : ∀ i : Fin (p + q), p ≤ i.1 → ∀ s ∈ S,
        rootVec (R := ℤ) s i = -(if i = s.2 then 1 else 0) := fun i hip s hs ↦ by
      have hs1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2.1
      simp [rootVec, show i ≠ s.1 from fun heq ↦ Nat.not_lt_of_ge hip (heq ▸ hs1)]
    rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (hvec r.1 hq1),
      Finset.sum_congr rfl (hvec r.2 hq2), Finset.sum_neg_distrib, Finset.sum_neg_distrib,
      Finset.sum_boole, Finset.sum_boole]
    have hle : (S.filter (fun s ↦ r.1 = s.2)).card ≤ (S.filter (fun s ↦ r.2 = s.2)).card := by
      refine Finset.card_le_card_of_injOn (fun s ↦ (s.1, r.2)) (fun s hs ↦ ?_)
        fun _ hs1 _ hs2 heq ↦ Prod.ext (Prod.mk.inj heq).1
          (((Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).2).symm.trans
            (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).2)
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hs) with ⟨hsS, hr1s⟩
      rcases Finset.mem_filter.mp hsS with ⟨hsN, hspos⟩
      have hsp : s.1.1 < p := (Finset.mem_filter.mp hsN).2.1
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.lt_def.mpr (Nat.lt_of_lt_of_le hsp hq2)⟩, hsp, hq2⟩, ?_⟩, rfl⟩)
      simp only [hcTwoPair, rootPair] at hspos hpos ⊢
      rw [← hr1s] at hspos
      omega
    omega

/-! ### Harish-Chandra Formal Degree Product -/
/-- Algebraic signed Harish-Chandra formal degree polynomial over an arbitrary field $k$. -/
noncomputable def algebraicDegree (k : Type*) [Field k] {p q : ℕ} (μ : Fin (p + q) → k) : k :=
  (∏ r ∈ compactPosRoots p q, rootPair μ r / rootPair (rhoK k p q) r) *
    (∏ r ∈ noncompactPosRoots p q, rootPair μ r / rootPair (rhoG k p q) r)
/-- Positive Weyl-invariant Harish-Chandra formal degree on $\mathbb{R}$. -/
noncomputable def formalDegreeVal {p q : ℕ} (μ : Fin (p + q) → ℝ) : ℝ :=
  (∏ r ∈ compactPosRoots p q, |rootPair μ r| / rootPair (rhoK ℝ p q) r) *
    (∏ r ∈ noncompactPosRoots p q, |rootPair μ r| / rootPair (rhoG ℝ p q) r)
private theorem formalDegreeVal_eq_std_prod {p q : ℕ} (μ : Fin (p + q) → ℝ) :
    formalDegreeVal μ = ∏ r ∈ stdPosRoots p q, |rootPair μ r| / rootPair (rhoG ℝ p q) r := by
  rw [formalDegreeVal, ← compact_union_noncompact,
    Finset.prod_union (disjoint_compact_noncompact p q)]
  exact congrArg (· * _) (Finset.prod_congr rfl fun r hr ↦ by
    rw [rhoK_pair_eq_of_compact ℝ hr, rhoG_pair_eq ℝ])
/-- Over characteristic-zero $k$, `algebraicDegree` is nonzero iff $\Lambda$ is regular. -/
theorem algebraicDegree_ne_zero_iff (k : Type*) [Field k] [CharZero k] {p q : ℕ}
    (lam : Fin (p + q) → ℤ) : algebraicDegree k (hcParam k lam) ≠ 0 ↔ IsRegularParam lam := by
  have hrew : algebraicDegree k (hcParam k lam) =
      ∏ r ∈ stdPosRoots p q, rootPair (hcParam k lam) r / rootPair (rhoG k p q) r := by
    rw [algebraicDegree, ← compact_union_noncompact,
      Finset.prod_union (disjoint_compact_noncompact p q)]
    exact congrArg (· * _) (Finset.prod_congr rfl fun r hr ↦ by
      rw [rhoK_pair_eq_of_compact k hr, rhoG_pair_eq k])
  rw [hrew, Finset.prod_ne_zero_iff]
  refine ⟨fun h r hr h2 ↦ ?_, fun h r hr ↦ div_ne_zero (fun h0 ↦ ?_) (rhoG_pair_ne_zero k hr)⟩
  · have hm := two_mul_hcParam_pair k lam r
    rw [h2, Int.cast_zero] at hm
    have hdiv := h r hr
    rw [(mul_eq_zero.mp hm).resolve_left two_ne_zero, zero_div] at hdiv
    exact hdiv rfl
  · have hm := two_mul_hcParam_pair k lam r
    rw [h0, mul_zero] at hm
    exact h r hr (Int.cast_eq_zero.mp hm.symm)
private theorem rhoG_pair_real_pos {p q : ℕ} {r : Fin (p + q) × Fin (p + q)}
    (hr : r ∈ stdPosRoots p q) : 0 < rootPair (rhoG ℝ p q) r := by
  rw [rhoG_pair_eq ℝ]
  exact sub_pos.mpr (Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hr).2))
/-- On compact-dominant parameters, `formalDegreeVal` drops absolute values on $\Phi^+_c(p, q)$. -/
theorem formalDegree_chamber_eq {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsCompactDom lam) :
    formalDegreeVal (hcParam ℝ lam) =
      (∏ r ∈ compactPosRoots p q, rootPair (hcParam ℝ lam) r / rootPair (rhoK ℝ p q) r) *
        (∏ r ∈ noncompactPosRoots p q, |rootPair (hcParam ℝ lam) r| / rootPair (rhoG ℝ p q) r) :=
  congrArg (· * _) (Finset.prod_congr rfl fun r hr ↦ by
    have hpos2 : (0 : ℝ) < (hcTwoPair lam r : ℝ) := Int.cast_pos.mpr (h r hr)
    rw [← two_mul_hcParam_pair ℝ lam r] at hpos2
    rw [abs_of_pos (by linarith)])
/-- Nonnegativity of `formalDegreeVal` for every real weight $\mu$. -/
theorem formalDegreeVal_nonneg {p q : ℕ} (μ : Fin (p + q) → ℝ) : 0 ≤ formalDegreeVal μ := by
  rw [formalDegreeVal_eq_std_prod]
  exact Finset.prod_nonneg fun _ hr ↦ div_nonneg (abs_nonneg _) (le_of_lt (rhoG_pair_real_pos hr))
/-- Strict positivity $0 < d(\Lambda)$ holds if and only if $\Lambda$ is regular. -/
theorem formalDegreeVal_pos_iff {p q : ℕ} (lam : Fin (p + q) → ℤ) :
    0 < formalDegreeVal (hcParam ℝ lam) ↔ IsRegularParam lam := by
  rw [formalDegreeVal_eq_std_prod]
  refine ⟨fun hpos r hr hzero ↦ ?_, fun hreg ↦ Finset.prod_pos fun r hr ↦ ?_⟩
  · have hm := two_mul_hcParam_pair ℝ lam r
    rw [hzero, Int.cast_zero] at hm
    have hprod0 := Finset.prod_eq_zero hr
      (f := fun s ↦ |rootPair (hcParam ℝ lam) s| / rootPair (rhoG ℝ p q) s)
      (by rw [show rootPair (hcParam ℝ lam) r = 0 by linarith, abs_zero, zero_div])
    linarith
  · refine div_pos (abs_pos.mpr fun hp0 ↦ ?_) (rhoG_pair_real_pos hr)
    have hm := two_mul_hcParam_pair ℝ lam r
    rw [hp0, mul_zero] at hm
    exact hreg r hr (Int.cast_eq_zero.mp hm.symm)
/-- Exact $W_G$-invariance of `formalDegreeVal` across the entire symmetric group $S_{p+q}$. -/
theorem formalDegree_perm_eq {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) (μ : Fin (p + q) → ℝ) :
    formalDegreeVal (fun i ↦ μ (w i)) = formalDegreeVal μ := by
  rw [formalDegreeVal_eq_std_prod, formalDegreeVal_eq_std_prod, Finset.prod_div_distrib,
    Finset.prod_div_distrib]
  congr 1
  let ordImg (σ : Equiv.Perm (Fin (p + q))) (r : Fin (p + q) × Fin (p + q)) :=
    if σ r.1 < σ r.2 then (σ r.1, σ r.2) else (σ r.2, σ r.1)
  have hmem : ∀ (σ : Equiv.Perm (Fin (p + q))) {r}, r ∈ stdPosRoots p q →
      ordImg σ r ∈ stdPosRoots p q := fun σ {r} hr ↦ by
    have hlt : r.1 < r.2 := (Finset.mem_filter.mp hr).2
    have hne : σ r.1 ≠ σ r.2 := fun heq ↦ lt_irrefl r.1 (σ.injective heq ▸ hlt)
    simp only [stdPosRoots, Finset.mem_filter, Finset.mem_univ, true_and, ordImg]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
  have hinv : ∀ (σ : Equiv.Perm (Fin (p + q))) {r}, r ∈ stdPosRoots p q →
      ordImg σ.symm (ordImg σ r) = r := fun σ {r} hr ↦ by
    have hlt : r.1 < r.2 := (Finset.mem_filter.mp hr).2
    dsimp only [ordImg]
    by_cases hs : σ r.1 < σ r.2
    · simp only [hs, ↓reduceIte, σ.symm_apply_apply, hlt]
    · simp only [hs, ↓reduceIte, σ.symm_apply_apply, not_lt.mpr (le_of_lt hlt)]
  refine Finset.prod_nbij' (ordImg w) (ordImg w.symm) (fun _ hr ↦ hmem w hr)
    (fun _ hs ↦ hmem w.symm hs) (fun _ hr ↦ hinv w hr) (fun _ hs ↦ hinv w.symm hs) fun r _ ↦ ?_
  dsimp only [ordImg, rootPair]
  split_ifs
  · rfl
  · exact abs_sub_comm (μ (w r.1)) (μ (w r.2))
/-- Invariance of `formalDegreeVal` under the compact Weyl subgroup $W_K(p, q)$. -/
theorem formalDegree_compactWeyl_eq {p q : ℕ} (w : compactWeylSubgroup p q)
    (μ : Fin (p + q) → ℝ) : formalDegreeVal (fun i ↦ μ (w.1 i)) = formalDegreeVal μ :=
  formalDegree_perm_eq w.1 μ
/-- Equality of `formalDegreeVal` across all chambers in the same $W_G$-orbit. -/
theorem formalDegree_orbit_eq {p q : ℕ} {lam1 lam2 : Fin (p + q) → ℤ}
    (w : Equiv.Perm (Fin (p + q)))
    (horb : ∀ i : Fin (p + q), hcParam ℝ lam2 i = hcParam ℝ lam1 (w i)) :
    formalDegreeVal (hcParam ℝ lam2) = formalDegreeVal (hcParam ℝ lam1) := by
  rw [funext horb, formalDegree_perm_eq]
/-! ### Kostant–Blattner Multiplicity Partition Sums -/
/-- Doubled Harish-Chandra dot pairing $\sum_i (2\Lambda)_i \nu_i \in \mathbb{Z}$. -/
def hcDot {p q : ℕ} (lam ν : Fin (p + q) → ℤ) : ℤ := ∑ i : Fin (p + q), hcTwoParam lam i * ν i
/-- Kostant noncompact partition count along $\Psi^+_{\mathrm{nc}}(\Lambda)$. -/
def ncPartCount {p q : ℕ} (lam ν : Fin (p + q) → ℤ) : ℕ :=
  if hcDot lam ν < 0 then 0
  else (Finset.univ.filter (fun m : psiNoncompactRoots lam → Fin ((hcDot lam ν).toNat + 2) ↦
    ∀ i : Fin (p + q),
      ∑ r : psiNoncompactRoots lam, ((m r).1 : ℤ) * rootVec (R := ℤ) r.1 i = ν i)).card
/-- Weyl-shifted weight difference $w(\mu + \rho_K) - (\nu + \rho_K) \in \mathbb{Z}^{p+q}$. -/
def weylShiftDiff {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) (μ ν : Fin (p + q) → ℤ)
    (i : Fin (p + q)) : ℤ := μ (w.symm i) - ν i + ((i.1 : ℤ) - ((w.symm i).1 : ℤ))
/-- Alternating Kostant–Blattner $K$-type multiplicity formula over $W_K(p, q)$. -/
def blattnerMult {p q : ℕ} (lam μ : Fin (p + q) → ℤ) : ℤ :=
  ∑ w ∈ compactWeylFinset p q,
    (Equiv.Perm.sign w : ℤ) * (ncPartCount lam (weylShiftDiff w μ (blattnerInt lam)) : ℤ)
private theorem decomp_zero_of_hcDot_zero {p q B : ℕ} {lam ν : Fin (p + q) → ℤ}
    {m : psiNoncompactRoots lam → Fin B}
    (hm : ∀ i, ∑ r : psiNoncompactRoots lam, ((m r).1 : ℤ) * rootVec (R := ℤ) r.1 i = ν i)
    (h0 : hcDot lam ν = 0) (r : psiNoncompactRoots lam) : (m r).1 = 0 := by
  have hpair0 : ∑ s : psiNoncompactRoots lam, ((m s).1 : ℤ) * hcTwoPair lam s.1 = 0 := by
    have h1 : hcDot lam ν = ∑ i : Fin (p + q), hcTwoParam lam i *
        (∑ s : psiNoncompactRoots lam, ((m s).1 : ℤ) * rootVec (R := ℤ) s.1 i) := by
      simp only [hcDot, hm]
    rw [h0] at h1
    refine (Finset.sum_congr rfl fun s _ ↦ ?_).symm.trans (by
      simp only [Finset.mul_sum] at h1
      rw [Finset.sum_comm] at h1
      exact h1.symm)
    simp only [rootVec, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcTwoPair, rootPair]
    ring
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (le_of_lt (hcTwoPair_pos_of_psi (Finset.mem_filter.mp s.2).1))).mp hpair0 r (Finset.mem_univ r)
  have hpos := hcTwoPair_pos_of_psi (Finset.mem_filter.mp r.2).1
  exact Nat.cast_injective ((mul_eq_zero.mp hall0).resolve_right (ne_of_gt hpos))
private theorem sum_rearr {p q : ℕ} {x y : Fin (p + q) → ℤ}
    (hx : ∀ r ∈ compactPosRoots p q, x r.2 < x r.1)
    (hy : ∀ r ∈ compactPosRoots p q, y r.2 < y r.1) :
    ∀ k : ℕ, ∀ τ : Equiv.Perm (Fin (p + q)), τ ∈ compactWeylSubgroup p q →
      (Finset.univ.filter (fun i : Fin (p + q) ↦ τ i ≠ i)).card = k → τ ≠ 1 →
      ∑ i : Fin (p + q), x i * y (τ i) < ∑ i : Fin (p + q), x i * y i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro τ hτ hcard hne1
    let S := Finset.univ.filter (fun i : Fin (p + q) ↦ τ i ≠ i)
    have hne_set : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hne1
      (Equiv.ext fun i ↦ Decidable.not_not.mp fun hni ↦
        Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩))
    let i0 := S.min' hne_set
    have hi0_mem : i0 ∈ S := Finset.min'_mem S hne_set
    have hi0_ne : τ i0 ≠ i0 := (Finset.mem_filter.mp hi0_mem).2
    have hgt : ∀ u : Fin (p + q), u ≠ i0 → τ u ≠ u → i0 < u := fun u hne htu ↦
      lt_of_le_of_ne (Finset.min'_le S u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, htu⟩)) hne.symm
    have hi0_lt_tau : i0 < τ i0 := hgt (τ i0) hi0_ne fun h ↦ hi0_ne (τ.injective h)
    let j0 := τ.symm i0
    have htj0 : τ j0 = i0 := τ.apply_symm_apply i0
    have hj0_ne : j0 ≠ i0 := fun heq ↦ hi0_ne (heq ▸ htj0)
    have hi0_lt_j0 : i0 < j0 := hgt j0 hj0_ne fun h ↦ hj0_ne (htj0.symm.trans h).symm
    have hτ_iff := mem_compactWeyl_iff.mp hτ
    have hτ_inv : ∀ u : Fin (p + q), (τ.symm u).1 < p ↔ u.1 < p :=
      mem_compactWeyl_iff.mp ((compactWeylSubgroup p q).inv_mem hτ)
    have hcomp_mk : ∀ u : Fin (p + q), i0 < u → (u.1 < p ↔ i0.1 < p) →
        (i0, u) ∈ compactPosRoots p q := fun u hlt hiff ↦
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        if hp : i0.1 < p then Or.inl ⟨hp, hiff.mpr hp⟩
        else Or.inr ⟨Nat.not_lt.mp hp, Nat.not_lt.mp fun h ↦ hp (hiff.mp h)⟩⟩
    let τ' := τ * Equiv.swap i0 j0
    have hτ'i0 : τ' i0 = i0 := by simp [τ', j0]
    have hτ'j0 : τ' j0 = τ i0 := by simp [τ']
    have hτ'_mem : τ' ∈ compactWeylSubgroup p q :=
      (compactWeylSubgroup p q).mul_mem hτ (mem_compactWeyl_iff.mpr fun u ↦ by
        by_cases hu1 : u = i0
        · simpa [hu1] using hτ_inv i0
        · by_cases hu2 : u = j0
          · simpa [hu2] using (hτ_inv i0).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hu1 hu2])
    have hsub_ssub : Finset.univ.filter (fun i : Fin (p + q) ↦ τ' i ≠ i) ⊂ S := by
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i0, hi0_mem, by simp [hτ'i0]⟩
      intro u hu
      have hu' := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩
      by_cases hui : u = i0
      · exact False.elim (hu' (hui ▸ hτ'i0))
      · by_cases huj : u = j0
        · exact huj ▸ fun htj ↦ hj0_ne (htj.symm.trans (τ.apply_symm_apply i0))
        · have heq_u : τ' u = τ u := by simp [τ', Equiv.swap_apply_of_ne_of_ne hui huj]
          exact heq_u ▸ hu'
    have hdiff_lt : ∑ i : Fin (p + q), x i * y (τ i) < ∑ i : Fin (p + q), x i * y (τ' i) := by
      have hsub0 : ∑ i : Fin (p + q), (x i * y (τ' i) - x i * y (τ i)) =
          ∑ i ∈ ({i0, j0} : Finset (Fin (p + q))), (x i * y (τ' i) - x i * y (τ i)) :=
        (Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          simp [τ', Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]).symm
      rw [← sub_pos, ← Finset.sum_sub_distrib, hsub0, Finset.sum_pair hj0_ne.symm, hτ'i0, hτ'j0,
        show τ j0 = i0 from τ.apply_symm_apply i0]
      nlinarith [hx (i0, j0) (hcomp_mk j0 hi0_lt_j0 (hτ_inv i0)),
        hy (i0, τ i0) (hcomp_mk (τ i0) hi0_lt_tau (hτ_iff i0))]
    by_cases hτ'1 : τ' = 1
    · simpa [hτ'1] using hdiff_lt
    · exact lt_trans hdiff_lt (ih _ (hcard ▸ Finset.card_lt_card hsub_ssub) τ' hτ'_mem rfl hτ'1)
private theorem hcDot_weylShift_neg {p q : ℕ} {lam μ : Fin (p + q) → ℤ}
    (hdomL : IsCompactDom lam) (hdomM : ∀ r ∈ compactPosRoots p q, 0 ≤ rootPair μ r)
    {w : Equiv.Perm (Fin (p + q))} (hw : w ∈ compactWeylSubgroup p q) (hne : w ≠ 1) :
    hcDot lam (weylShiftDiff w μ μ) < 0 := by
  let x := hcTwoParam lam
  let y := fun i : Fin (p + q) ↦ 2 * μ i + twoRhoK p q i
  have hx : ∀ r ∈ compactPosRoots p q, x r.2 < x r.1 := fun r hr ↦ by
    have hp := hdomL r hr
    simp only [hcTwoPair, rootPair] at hp
    dsimp [x]
    omega
  have hy : ∀ r ∈ compactPosRoots p q, y r.2 < y r.1 := fun r hr ↦ by
    have hm := hdomM r hr
    have hlt := Fin.lt_def.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    simp only [rootPair] at hm
    dsimp only [y, twoRhoK]
    rcases (Finset.mem_filter.mp hr).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, ↓reduceIte]
      omega
    · simp only [Nat.not_lt.mpr h1, Nat.not_lt.mpr h2, ↓reduceIte, Int.ofNat_sub h1,
        Int.ofNat_sub h2]
      omega
  have htau_ne : w.symm ≠ (1 : Equiv.Perm (Fin (p + q))) := fun h1 ↦
    hne (Equiv.ext fun i ↦ by simpa using (Equiv.Perm.congr_fun h1 (w i)).symm)
  have hrearr := sum_rearr hx hy _ w.symm ((compactWeylSubgroup p q).inv_mem hw) rfl htau_ne
  have h2dot : 2 * hcDot lam (weylShiftDiff w μ μ) =
      (∑ i : Fin (p + q), x i * y (w.symm i)) - (∑ i : Fin (p + q), x i * y i) := by
    rw [hcDot, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hblk : (w.symm i).1 < p ↔ i.1 < p :=
      mem_compactWeyl_iff.mp ((compactWeylSubgroup p q).inv_mem hw) i
    have hsh : 2 * weylShiftDiff w μ μ i = y (w.symm i) - y i := by
      dsimp only [weylShiftDiff, y, twoRhoK]
      by_cases hi : i.1 < p
      · simp only [hi, hblk.mpr hi, ↓reduceIte]
        ring
      · have hnwi : ¬ (w.symm i).1 < p := fun h ↦ hi (hblk.mp h)
        simp only [hi, hnwi, ↓reduceIte, Int.ofNat_sub (Nat.not_lt.mp hi),
          Int.ofNat_sub (Nat.not_lt.mp hnwi)]
        ring
    dsimp only [x]
    linarith [congrArg (hcTwoParam lam i * ·) hsh]
  omega
/-- Minimal $K$-type multiplicity `blattnerMult lam (blattnerInt lam) = 1` on chambers. -/
theorem blattnerMult_at_min {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsChamberParam lam) :
    blattnerMult lam (blattnerInt lam) = 1 := by
  have hnc0 : ncPartCount lam 0 = 1 := by
    have hdot0 : hcDot lam 0 = 0 := by simp [hcDot]
    simp only [ncPartCount, show ¬ hcDot lam 0 < 0 from hdot0.symm ▸ lt_irrefl 0, ↓reduceIte]
    let B := (hcDot lam 0).toNat + 2
    let z0 : psiNoncompactRoots lam → Fin B := fun _ ↦ ⟨0, by omega⟩
    have heq : Finset.univ.filter (fun m : psiNoncompactRoots lam → Fin B ↦ ∀ i : Fin (p + q),
        ∑ r : psiNoncompactRoots lam, ((m r).1 : ℤ) * rootVec (R := ℤ) r.1 i = (0 : Fin _ → ℤ) i) =
        {z0} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hm ↦ funext fun r ↦ Fin.ext (decomp_zero_of_hcDot_zero hm hdot0 r),
        fun hm i ↦ by simp [hm, z0]⟩
    change (Finset.univ.filter (fun m : psiNoncompactRoots lam → Fin B ↦ _)).card = 1
    rw [heq, Finset.card_singleton]
  rw [blattnerMult, Finset.sum_eq_single (1 : Equiv.Perm (Fin (p + q)))]
  · have hdiff1 : weylShiftDiff (1 : Equiv.Perm (Fin (p + q))) (blattnerInt lam)
        (blattnerInt lam) = 0 := funext fun i ↦ by
      change blattnerInt lam i - blattnerInt lam i + ((i.1 : ℤ) - (i.1 : ℤ)) = 0
      ring
    simp [hdiff1, hnc0]
  · intro w hw hne
    simp [ncPartCount, hcDot_weylShift_neg h.2 (fun _ hr ↦ blattnerInt_compact_dom h hr)
      (Finset.mem_filter.mp hw).2 hne]
  · exact fun h1_not ↦ False.elim (h1_not (by simp [compactWeylFinset]))
/-- Vanishing of `blattnerMult` for $K$-dominant weights below `blattnerInt lam`. -/
theorem blattnerMult_zero_below {p q : ℕ} {lam μ : Fin (p + q) → ℤ} (h : IsChamberParam lam)
    (hdomM : ∀ r ∈ compactPosRoots p q, 0 ≤ rootPair μ r)
    (hbelow : hcDot lam (fun i ↦ μ i - blattnerInt lam i) ≤ 0)
    (hne : μ ≠ blattnerInt lam) : blattnerMult lam μ = 0 := by
  rw [blattnerMult]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hmem : w ∈ compactWeylSubgroup p q := (Finset.mem_filter.mp hw).2
  have hsplit : ∀ i, weylShiftDiff w μ (blattnerInt lam) i =
      weylShiftDiff w μ μ i + (μ i - blattnerInt lam i) := fun i ↦ by
    simp only [weylShiftDiff]
    ring
  have hdot_split : hcDot lam (weylShiftDiff w μ (blattnerInt lam)) =
      hcDot lam (weylShiftDiff w μ μ) + hcDot lam (fun i ↦ μ i - blattnerInt lam i) := by
    simp only [hcDot, hsplit, mul_add, Finset.sum_add_distrib]
  by_cases hw1 : w = 1
  · subst hw1
    have hw_eq : weylShiftDiff (1 : Equiv.Perm (Fin (p + q))) μ (blattnerInt lam) =
        fun i ↦ μ i - blattnerInt lam i := funext fun i ↦ by
      change μ i - blattnerInt lam i + ((i.1 : ℤ) - (i.1 : ℤ)) = μ i - blattnerInt lam i
      ring
    rw [hw_eq]
    by_cases hlt : hcDot lam (fun i ↦ μ i - blattnerInt lam i) < 0
    · simp [ncPartCount, hlt]
    · have heq0 := le_antisymm hbelow (not_lt.mp hlt)
      have hnc0 : ncPartCount lam (fun i ↦ μ i - blattnerInt lam i) = 0 := by
        simp only [ncPartCount, hlt, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro m _ hm
        exact hne (funext fun i ↦ sub_eq_zero.mp ((hm i).symm.trans (Finset.sum_eq_zero fun r _ ↦
          by simp [decomp_zero_of_hcDot_zero hm heq0 r])))
      simp [hnc0]
  · have hneg := hcDot_weylShift_neg h.2 hdomM hmem hw1
    simp [ncPartCount, show hcDot lam (weylShiftDiff w μ (blattnerInt lam)) < 0 by linarith]

/-! ### Zuckerman Coherent Family Polynomiality and Unique Cone Continuation -/
/-- Multivariate root-product polynomial $P_\Psi(X) = \prod_{(i, j) \in \Psi} (X_i - X_j)$. -/
noncomputable def orbitPoly (R : Type*) [CommRing R] {p q : ℕ}
    (Ψ : Finset (Fin (p + q) × Fin (p + q))) : MvPolynomial (Fin (p + q)) R :=
  ∏ r ∈ Ψ, (MvPolynomial.X r.1 - MvPolynomial.X r.2)
/-- Evaluation of `orbitPoly` equals $\prod_{\alpha \in \Psi} \langle \mu, \alpha \rangle$. -/
@[scoped simp] theorem eval_orbitPoly (R : Type*) [CommRing R] {p q : ℕ}
    (Ψ : Finset (Fin (p + q) × Fin (p + q))) (μ : Fin (p + q) → R) :
    MvPolynomial.eval μ (orbitPoly R Ψ) = ∏ r ∈ Ψ, rootPair μ r := by simp [orbitPoly, rootPair]
/-- Weyl-permuted positive root system $w(\Phi^+) = \{(w(a), w(b)) \mid a < b\}$. -/
def permPosRoots {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) : Finset (Fin (p + q) × Fin (p + q)) :=
  (stdPosRoots p q).map ⟨fun r ↦ (w r.1, w r.2),
    fun _ _ h ↦ Prod.ext (w.injective (Prod.mk.inj h).1) (w.injective (Prod.mk.inj h).2)⟩
private noncomputable def upperSub (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (i : Fin n) : MvPolynomial (Fin n) R :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (w.symm i).1 ≤ k.1), MvPolynomial.X k
private noncomputable def upperInv (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (k : Fin n) : MvPolynomial (Fin n) R :=
  if hk : k.1 + 1 < n then MvPolynomial.X (w k) - MvPolynomial.X (w ⟨k.1 + 1, hk⟩)
  else MvPolynomial.X (w k)
private theorem sum_upperInv_from {R : Type*} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n)) :
    ∀ d : ℕ, ∀ a : Fin n, n - 1 - a.1 = d →
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ a.1 ≤ k.1), upperInv R w k =
        MvPolynomial.X (w a) := by
  intro d
  induction d with
  | zero =>
    intro a hd
    have ha2 := a.2
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ a.1 ≤ k.1) = {a} := Finset.ext fun k ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hk2 := k.2
      exact ⟨fun hk ↦ Fin.ext (by omega), fun h ↦ h ▸ le_rfl⟩
    rw [hfilt, Finset.sum_singleton]
    simp [upperInv, show ¬ a.1 + 1 < n by omega]
  | succ d ih =>
    intro a hd
    have ha2 := a.2
    have ha_succ : a.1 + 1 < n := by omega
    let a' : Fin n := ⟨a.1 + 1, ha_succ⟩
    have hsplit : Finset.univ.filter (fun k : Fin n ↦ a.1 ≤ k.1) =
        insert a (Finset.univ.filter (fun k : Fin n ↦ a'.1 ≤ k.1)) := Finset.ext fun k ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, a']
      refine ⟨fun hk ↦ ?_, fun h ↦ h.elim (fun h1 ↦ h1 ▸ le_rfl) fun hk ↦ by omega⟩
      by_cases hka : k = a
      · exact Or.inl hka
      · have hne : k.1 ≠ a.1 := fun hv ↦ hka (Fin.ext hv)
        exact Or.inr (by omega)
    have hd' : n - 1 - a'.1 = d := by
      dsimp [a'] at *
      omega
    rw [hsplit, Finset.sum_insert (by simp [a']), ih a' hd']
    simp [upperInv, ha_succ, a']
/-- Uniqueness of Zuckerman coherent polynomial continuation from a deep far-from-wall cone. -/
theorem orbitPoly_unique_of_cone {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {p q : ℕ} (w : Equiv.Perm (Fin (p + q))) (M : ℕ) {P Q : MvPolynomial (Fin (p + q)) R}
    (hcone : ∀ x : Fin (p + q) → ℤ, (∀ r ∈ permPosRoots w, (M : ℤ) ≤ rootPair x r) →
      MvPolynomial.eval (fun i ↦ (x i : R)) P = MvPolynomial.eval (fun i ↦ (x i : R)) Q) :
    P = Q := by
  let shift : ℕ := max M 1
  let s : Fin (p + q) → Set R := fun _ ↦ Set.range (fun d : ℕ ↦ ((d + shift : ℕ) : R))
  have hs_inf : ∀ i, (s i).Infinite := fun _ ↦
    Set.infinite_range_of_injective fun _ _ heq ↦ Nat.add_right_cancel (Nat.cast_injective heq)
  have hsub_eq : MvPolynomial.eval₂Hom MvPolynomial.C (upperSub R w) P =
      MvPolynomial.eval₂Hom MvPolynomial.C (upperSub R w) Q := by
    refine MvPolynomial.funext_set s hs_inf fun y hy ↦ ?_
    choose d hd using fun k : Fin (p + q) ↦ hy k (Set.mem_univ k)
    let x : Fin (p + q) → ℤ := fun i ↦
      ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q) ↦ (w.symm i).1 ≤ k.1), ((d k + shift : ℕ) : ℤ)
    have hx_cone : ∀ r ∈ permPosRoots w, (M : ℤ) ≤ rootPair x r := by
      rintro ⟨r1, r2⟩ hr
      simp only [permPosRoots, stdPosRoots, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr
      rcases hr with ⟨⟨a, b⟩, hab, hpair_eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (w a, w b) = (r1, r2) from hpair_eq)
      have hab_val : a.1 < b.1 := Fin.lt_def.mp hab
      simp only [rootPair, x, Equiv.symm_apply_apply]
      rw [← Finset.sum_sdiff (show Finset.univ.filter (fun k : Fin (p + q) ↦ b.1 ≤ k.1) ⊆
          Finset.univ.filter (fun k : Fin (p + q) ↦ a.1 ≤ k.1) from fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ k,
          le_trans (le_of_lt hab_val) (Finset.mem_filter.mp hk).2⟩)]
      have ha_in : a ∈ (Finset.univ.filter (fun k : Fin (p + q) ↦ a.1 ≤ k.1)) \
          (Finset.univ.filter (fun k : Fin (p + q) ↦ b.1 ≤ k.1)) := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have hge_a := Finset.single_le_sum (f := fun k : Fin (p + q) ↦ ((d k + shift : ℕ) : ℤ))
        (fun _ _ ↦ Nat.cast_nonneg _) ha_in
      have hsh : M ≤ shift := le_max_left M 1
      omega
    have hy_sub : (fun i ↦ MvPolynomial.eval y (upperSub R w i)) = fun i ↦ (x i : R) := funext
      fun i ↦ by simp only [upperSub, map_sum, MvPolynomial.eval_X, ← hd, x, Int.cast_sum,
        Int.cast_natCast]
    have hhom : (MvPolynomial.eval y).comp (MvPolynomial.eval₂Hom MvPolynomial.C (upperSub R w)) =
        MvPolynomial.eval (fun i ↦ (x i : R)) :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by simpa using congrFun hy_sub i
    exact (DFunLike.congr_fun hhom P).trans ((hcone x hx_cone).trans
      (DFunLike.congr_fun hhom Q).symm)
  have hhom_inv : (MvPolynomial.eval₂Hom MvPolynomial.C (upperInv R w)).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C (upperSub R w)) =
      RingHom.id (MvPolynomial (Fin (p + q)) R) :=
    MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun i ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X', upperSub,
        map_sum, RingHom.id_apply]
      rw [sum_upperInv_from w (p + q - 1 - (w.symm i).1) (w.symm i) rfl, w.apply_symm_apply]
  exact (DFunLike.congr_fun hhom_inv P).symm.trans
    ((congrArg (MvPolynomial.eval₂Hom MvPolynomial.C (upperInv R w)) hsub_eq).trans
      (DFunLike.congr_fun hhom_inv Q))
/-- Relation between `orbitPoly` on $\Psi^+(\Lambda)$ and Harish-Chandra's formal degree. -/
theorem eval_orbitPoly_eq_degree {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsChamberParam lam) :
    MvPolynomial.eval (hcParam ℝ lam) (orbitPoly ℝ (psiPosRoots lam)) =
      (∏ r ∈ stdPosRoots p q, rootPair (rhoG ℝ p q) r) * formalDegreeVal (hcParam ℝ lam) := by
  have hpsi_union : psiCompactRoots lam ∪ psiNoncompactRoots lam = psiPosRoots lam := by
    ext r
    simp only [Finset.mem_union, psiCompactRoots, psiNoncompactRoots, Finset.mem_filter]
    tauto
  have hpsi_disj : Disjoint (psiCompactRoots lam) (psiNoncompactRoots lam) :=
    Finset.disjoint_left.mpr fun _ hr1 hr2 ↦
      (Finset.mem_filter.mp hr2).2 (Finset.mem_filter.mp hr1).2
  rw [eval_orbitPoly, ← hpsi_union, Finset.prod_union hpsi_disj, psiCompact_eq_of_chamber h]
  have hcomp_abs : ∏ r ∈ compactPosRoots p q, rootPair (hcParam ℝ lam) r =
      ∏ r ∈ compactPosRoots p q, |rootPair (hcParam ℝ lam) r| :=
    Finset.prod_congr rfl fun r hr ↦ by
      have hp2 : (0 : ℝ) < (hcTwoPair lam r : ℝ) := Int.cast_pos.mpr (h.2 r hr)
      exact (abs_of_pos (by linarith [two_mul_hcParam_pair ℝ lam r])).symm
  have hnc_abs : ∏ r ∈ psiNoncompactRoots lam, rootPair (hcParam ℝ lam) r =
      ∏ r ∈ noncompactPosRoots p q, |rootPair (hcParam ℝ lam) r| := by
    rw [psiNoncompact_partition lam, Finset.prod_union (psiNoncompact_disjoint lam),
      Finset.prod_map]
    have hp_pos : ∀ r ∈ (noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r),
        rootPair (hcParam ℝ lam) r = |rootPair (hcParam ℝ lam) r| := fun r hr ↦ by
      have hp2 : (0 : ℝ) < (hcTwoPair lam r : ℝ) := Int.cast_pos.mpr (Finset.mem_filter.mp hr).2
      exact (abs_of_pos (by linarith [two_mul_hcParam_pair ℝ lam r])).symm
    have hp_neg : ∀ r ∈ (noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0),
        rootPair (hcParam ℝ lam) ((Equiv.prodComm (Fin (p + q)) (Fin (p + q))).toEmbedding r) =
          |rootPair (hcParam ℝ lam) r| := fun r hr ↦ by
      have hn2 : (hcTwoPair lam r : ℝ) < 0 := Int.cast_lt_zero.mpr (Finset.mem_filter.mp hr).2
      rw [abs_of_neg (by linarith [two_mul_hcParam_pair ℝ lam r])]
      simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, rootPair, Prod.fst_swap,
        Prod.snd_swap]
      ring
    have hdisj : Disjoint ((noncompactPosRoots p q).filter (fun r ↦ 0 < hcTwoPair lam r))
        ((noncompactPosRoots p q).filter (fun r ↦ hcTwoPair lam r < 0)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    rw [Finset.prod_congr rfl hp_pos, Finset.prod_congr rfl hp_neg,
      ← Finset.prod_union hdisj, noncompact_sign_union h.1]
  rw [hcomp_abs, hnc_abs, formalDegreeVal_eq_std_prod, Finset.prod_div_distrib,
    ← Finset.prod_union (disjoint_compact_noncompact p q), compact_union_noncompact]
  exact (mul_div_cancel₀ _ (Finset.prod_ne_zero_iff.mpr fun _ hr ↦ rhoG_pair_ne_zero ℝ hr)).symm
/-- Zuckerman coherent continuation of formal degree, sign, and minimal $K$-type. -/
theorem zuckerman_continuation {p q : ℕ} {lam : Fin (p + q) → ℤ} (h : IsChamberParam lam) :
    0 < formalDegreeVal (hcParam ℝ lam) ∧ chamberSign lam ^ 2 = 1 ∧
      blattnerMult lam (blattnerInt lam) = 1 ∧
      MvPolynomial.eval (hcParam ℝ lam) (orbitPoly ℝ (psiPosRoots lam)) =
        (∏ r ∈ stdPosRoots p q, rootPair (rhoG ℝ p q) r) * formalDegreeVal (hcParam ℝ lam) :=
  ⟨(formalDegreeVal_pos_iff lam).mpr h.1, chamberSign_sq lam, blattnerMult_at_min h,
    eval_orbitPoly_eq_degree h⟩

/-! ### Closed Ground Producers and Sharpness Counterexamples on $U(1, 1)$ and $U(2, 1)$ -/
/-- Holomorphic discrete-series shift $\lambda_0 = (1, -1)$ on $U(1, 1)$ ($q(\Lambda) = 1$). -/
def u11HolShift : Fin (1 + 1) → ℤ := ![1, -1]
/-- Antiholomorphic discrete-series shift $\lambda_0 = (-2, 2)$ on $U(1, 1)$ ($q(\Lambda) = 0$). -/
def u11AntiShift : Fin (1 + 1) → ℤ := ![-2, 2]
/-- Holomorphic discrete-series shift $\lambda_0 = (2, 1, -1)$ on $U(2, 1)$ ($q(\Lambda) = 2$). -/
def u21HolShift : Fin (2 + 1) → ℤ := ![2, 1, -1]
/-- Middle non-holomorphic discrete-series shift $\lambda_0 = (2, -2, 2)$ on $U(2, 1)$. -/
def u21MidShift : Fin (2 + 1) → ℤ := ![2, -2, 2]
/-- Antiholomorphic discrete-series shift $\lambda_0 = (0, -2, 4)$ on $U(2, 1)$ ($q(\Lambda)=0$). -/
def u21AntiShift : Fin (2 + 1) → ℤ := ![0, -2, 4]
/-- Singular noncompact-wall limit-of-discrete-series shift $\lambda_0 = (1, 0, 1)$ on $U(2, 1)$. -/
def u21WallShift : Fin (2 + 1) → ℤ := ![1, 0, 1]
/-- Positive regularity witnesses on $U(1, 1)$ and $U(2, 1)$. -/
theorem isRegularParam_ground : IsRegularParam u11HolShift ∧ IsRegularParam u21MidShift := by
  unfold IsRegularParam
  decide
/-- Positive compact-dominance witnesses on $U(1, 1)$ and $U(2, 1)$. -/
theorem isCompactDom_ground : IsCompactDom u11HolShift ∧ IsCompactDom u21MidShift := by
  unfold IsCompactDom
  decide
/-- Positive discrete-series chamber parameter witnesses on $U(1, 1)$ and $U(2, 1)$. -/
theorem isChamberParam_ground : IsChamberParam u11HolShift ∧ IsChamberParam u21MidShift :=
  ⟨⟨isRegularParam_ground.1, isCompactDom_ground.1⟩,
    ⟨isRegularParam_ground.2, isCompactDom_ground.2⟩⟩
private theorem u21_mid_formalDegree_eq : formalDegreeVal (hcParam ℝ u21MidShift) = 15 := by
  have hcomp : compactPosRoots 2 1 = {((0 : Fin 3), (1 : Fin 3))} := by decide
  have hnc : noncompactPosRoots 2 1 = {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
    decide
  have hne : ((0 : Fin 3), (2 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) := by decide
  norm_num [formalDegreeVal, hcomp, hnc, Finset.prod_pair hne, rootPair, hcParam, rhoK, twoRhoK,
    rhoG, twoRhoG, u21MidShift]
/-- Three-chamber $L$-packet on $U(2, 1)$: index $3$ and shared formal degree $15$. -/
theorem u21_three_chamber_packet :
    (compactWeylSubgroup 2 1).index = 3 ∧ formalDegreeVal (hcParam ℝ u21HolShift) = 15 ∧
      formalDegreeVal (hcParam ℝ u21MidShift) = 15 ∧
      formalDegreeVal (hcParam ℝ u21AntiShift) = 15 := by
  have hcomp : compactPosRoots 2 1 = {((0 : Fin 3), (1 : Fin 3))} := by decide
  have hnc : noncompactPosRoots 2 1 = {((0 : Fin 3), (2 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} := by
    decide
  have hne : ((0 : Fin 3), (2 : Fin 3)) ≠ ((1 : Fin 3), (2 : Fin 3)) := by decide
  have hidx : (compactWeylSubgroup 2 1).index = 3 := by
    rw [index_compactWeyl]
    decide
  refine ⟨hidx, ?_, u21_mid_formalDegree_eq, ?_⟩
  · norm_num [formalDegreeVal, hcomp, hnc, Finset.prod_pair hne, rootPair, hcParam, rhoK, twoRhoK,
      rhoG, twoRhoG, u21HolShift]
  · norm_num [formalDegreeVal, hcomp, hnc, Finset.prod_pair hne, rootPair, hcParam, rhoK, twoRhoK,
      rhoG, twoRhoG, u21AntiShift]
/-- Explicit chamber degrees $q(\Lambda)$ across the packets on $U(1, 1)$ and $U(2, 1)$. -/
theorem chamberDeg_ground_packets :
    chamberDeg u11HolShift = 1 ∧ chamberDeg u11AntiShift = 0 ∧
      chamberDeg u21HolShift = 2 ∧ chamberDeg u21MidShift = 1 :=
  ⟨by decide, by decide, by decide, by decide⟩
/-- Sharpness counterexample 1: singular wall parameter `u21WallShift` has formal degree $0$. -/
theorem singular_wall_degree_zero :
    IsCompactDom u21WallShift ∧ ¬ IsRegularParam u21WallShift ∧
      formalDegreeVal (hcParam ℝ u21WallShift) = 0 := by
  have hdom : IsCompactDom u21WallShift := by
    unfold IsCompactDom
    decide
  have hnreg : ¬ IsRegularParam u21WallShift := by
    unfold IsRegularParam
    decide
  refine ⟨hdom, hnreg, ?_⟩
  by_contra hne0
  exact hnreg ((formalDegreeVal_pos_iff u21WallShift).mp
    (lt_of_le_of_ne (formalDegreeVal_nonneg _) (Ne.symm hne0)))

end RepresentationTheory.RealReductive.AtiyahSchmidRealization
