module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

/-!
# Nilpotent Lie-Algebra Homology and the Casselman-Osborne Theorem for U(p, q)

This module develops the algebraic foundations of $\mathfrak{u}$-homology for Harish-Chandra
modules of the real reductive group $G = U(p, q)$ of signature $(p, q)$ and Cartan rank
$n = p + q \ge 2$, following Casselman and Osborne, Hecht and Schmid, and Wallach:

* W. Casselman and M. S. Osborne (1975), *The $\mathfrak{n}$-cohomology of representations with an
  infinitesimal character*, Compositio Math. **31**, 219--227.
* H. Hecht and W. Schmid (1983), *Characters, asymptotics and $\mathfrak{n}$-homology of
  Harish-Chandra modules*, Acta Math. **151**, 49--151, Theorem 3.6.
* N. R. Wallach (1988), *Real Reductive Groups I*, Pure and Applied Mathematics **132-I**,
  Academic Press, Chapter 7, Theorems 7.5.6 and 7.5.8.

## Mathematical overview

1. **Cartan grading and root partition on $\mathfrak{gl}_{p+q}(\mathbb{C})$**:
   Positive roots $\Phi^+ = \{(i, k) \mid i < k\}$ of cardinality $n(n - 1)/2$ partition into
   compact roots $\Phi^+_c$ of cardinality $p(p - 1)/2 + q(q - 1)/2$ and noncompact roots
   $\Phi^+_n$ of cardinality $p q$, matching $\dim_{\mathbb{C}} \mathfrak{k}_{\mathbb{C}} = p^2+q^2$
   and $\dim_{\mathbb{C}} \mathfrak{p}_{\mathbb{C}} = 2 p q$.
2. **Equivariant chain complexes and Euler-Poincare trace invariance**:
   For a finite-dimensional $\mathfrak{t}_{\mathbb{C}}$-weight-graded chain complex concentrated in
   degrees $0 \le j \le d$, homology spaces $H_j = \ker \partial_{j-1} / \mathrm{im}\,\partial_j$
   vanish for $j > d$ and satisfy $\sum_{j=0}^d (-1)^j \mathrm{tr}(T_j \mid C_j) =
   \sum_{j=0}^d (-1)^j \mathrm{tr}(\overline{T}_j \mid H_j)$.
3. **Harish-Chandra central action and the Casselman-Osborne theorem**:
   Explicit $W$-invariant separating polynomials in $\mathbb{C}[X_1, \dots, X_n]^{S_n}$ annihilate
   every homology weight space with $\mu + \rho \notin W \cdot \Lambda$, forcing
   $\mu + \rho = w\Lambda$.
4. **Concrete $U(1, 1)$ and $U(2, 1)$ complexes and sharpness**:
   Explicit Chevalley-Eilenberg complexes for $\mathrm{Sym}^3(\mathbb{C}^2)$ on $U(1, 1)$ and
   $\Lambda^\bullet \mathfrak{u}_3 \otimes \mathbb{C}^3$ on $U(2, 1)$, with exact integer Casimir
   homotopies, instantiate all structures and prove sharpness of the $\rho$-shift and
   $W$-invariance.
-/

@[expose] public section

namespace RepresentationTheory.RealReductive.NilpotentLieHomology

open scoped BigOperators

/-! ### Signature `(p, q)` Root Partition and Half-Sum `ρ` on `gl_{p+q}(ℂ)` -/
/-- Strict upper-triangular pairs `(i, k)` (`i < k`) indexing positive roots `e_i - e_k`. -/
def posRootSet (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => α.1 < α.2)
/-- Compact positive roots of `gl_{p+q}(ℂ)` lying inside `k_ℂ = gl_p(ℂ) ⊕ gl_q(ℂ)`. -/
def compactRootSet (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (posRootSet (p + q)).filter (fun α => (α.1.1 < p ∧ α.2.1 < p) ∨ (p ≤ α.1.1 ∧ p ≤ α.2.1))
/-- Noncompact positive roots of `gl_{p+q}(ℂ)` lying inside `p_ℂ`. -/
def noncompactRootSet (p q : ℕ) : Finset (Fin (p + q) × Fin (p + q)) :=
  (posRootSet (p + q)).filter (fun α => α.1.1 < p ∧ p ≤ α.2.1)
/-- Complex dimension `p^2 + q^2` of the complexified maximal compact subalgebra `k_ℂ`. -/
def compactLieDim (p q : ℕ) : ℕ := p ^ 2 + q ^ 2
/-- Complex dimension `2 * p * q` of the Cartan complement `p_ℂ` for `U(p, q)`. -/
def noncompactLieDim (p q : ℕ) : ℕ := 2 * p * q
/-- Real split rank `min p q` of the indefinite unitary group `U(p, q)`. -/
def splitRankUpq (p q : ℕ) : ℕ := min p q
/-- Integral root vector `e_{α.1} - e_{α.2} ∈ ℤ^n` associated to a root pair `α`. -/
def rootWeightVec {n : ℕ} (α : Fin n × Fin n) : Fin n → ℤ :=
  fun i => (if i = α.1 then 1 else 0) - (if i = α.2 then 1 else 0)
/-- Integral sum `2ρ = ∑_{i < k} (e_i - e_k)` with `i`-th coordinate `n - 1 - 2i`. -/
def doubleRhoVec (n : ℕ) : Fin n → ℤ := fun i => (n : ℤ) - 1 - 2 * (i.1 : ℤ)
/-- Half-sum `ρ = (1/2) ∑_{α ∈ Φ⁺} α ∈ ℂ^n` of positive roots in standard Cartan coordinates. -/
noncomputable def halfRhoVec (n : ℕ) : Fin n → ℂ := fun i => (2 : ℂ)⁻¹ * (doubleRhoVec n i : ℂ)
/-- Membership in `posRootSet n` holds if and only if `α.1 < α.2`. -/
@[scoped simp] theorem mem_posRootSet_iff {n : ℕ} {α : Fin n × Fin n} :
    α ∈ posRootSet n ↔ α.1 < α.2 := by simp [posRootSet]
/-- Membership in `compactRootSet p q` characterizes block-diagonal positive roots. -/
@[scoped simp] theorem mem_compactRootSet_iff {p q : ℕ} {α : Fin (p + q) × Fin (p + q)} :
    α ∈ compactRootSet p q ↔
      α.1 < α.2 ∧ ((α.1.1 < p ∧ α.2.1 < p) ∨ (p ≤ α.1.1 ∧ p ≤ α.2.1)) := by simp [compactRootSet]
/-- Membership in `noncompactRootSet p q` characterizes off-diagonal block roots `i < p ≤ k`. -/
@[scoped simp] theorem mem_noncompactRootSet_iff {p q : ℕ} {α : Fin (p + q) × Fin (p + q)} :
    α ∈ noncompactRootSet p q ↔ α.1.1 < p ∧ p ≤ α.2.1 := by
  simp only [noncompactRootSet, Finset.mem_filter, mem_posRootSet_iff, Fin.lt_def]
  exact ⟨fun h => h.2, fun ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 h2, ⟨h1, h2⟩⟩⟩
/-- Coordinate evaluation of `rootWeightVec`. -/
@[scoped simp] theorem rootWeightVec_apply {n : ℕ} (α : Fin n × Fin n) (i : Fin n) :
    rootWeightVec α i = (if i = α.1 then 1 else 0) - (if i = α.2 then 1 else 0) := rfl
/-- Coordinate evaluation of `doubleRhoVec`. -/
@[scoped simp] theorem doubleRhoVec_apply (n : ℕ) (i : Fin n) :
    doubleRhoVec n i = (n : ℤ) - 1 - 2 * (i.1 : ℤ) := rfl
/-- Coordinate evaluation of `halfRhoVec`. -/
theorem halfRhoVec_apply (n : ℕ) (i : Fin n) :
    halfRhoVec n i = (2 : ℂ)⁻¹ * (doubleRhoVec n i : ℂ) := rfl
/-- For every positive natural number `1 ≤ n`, the product `n * (n - 1)` is even. -/
theorem even_mul_pred {n : ℕ} (hn : 1 ≤ n) : Even (n * (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.mul_comm] using Nat.even_mul_succ_self m
/-- Both `p * (p - 1)` and `q * (q - 1)` are even for every positive signature `1 ≤ p`, `1 ≤ q`. -/
theorem even_compact_numer {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Even (p * (p - 1)) ∧ Even (q * (q - 1)) :=
  ⟨even_mul_pred hp, even_mul_pred hq⟩
/-- Exact cardinality `n * (n - 1) / 2` of `posRootSet n` (`1 ≤ n`), with even parity guard. -/
theorem card_posRootSet {n : ℕ} (hn : 1 ≤ n) :
    Even (n * (n - 1)) ∧
      (posRootSet n).card = n * (n - 1) / 2 ∧ 2 * (posRootSet n).card = n * (n - 1) := by
  let negSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => α.2 < α.1)
  let diagSet : Finset (Fin n × Fin n) := Finset.univ.filter (fun α => α.1 = α.2)
  have hswap : negSet = (posRootSet n).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [negSet, posRootSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists]
    exact ⟨fun hba => ⟨b, a, hba, rfl⟩, fun ⟨_, _, hxy, hp⟩ => by
      cases hp
      exact hxy⟩
  have hneg_card : negSet.card = (posRootSet n).card := by
    rw [hswap, Finset.card_image_of_injective _ Prod.swap_injective]
  have hdiag_eq : diagSet = Finset.univ.image (fun i : Fin n => (i, i)) := by
    ext ⟨a, b⟩
    simp only [diagSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hab => ⟨a, Prod.ext rfl hab⟩,
      fun ⟨_, hi⟩ => (congrArg Prod.fst hi).symm.trans (congrArg Prod.snd hi)⟩
  have hdiag_card : diagSet.card = n := by
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint (posRootSet n) negSet := Finset.disjoint_left.mpr (fun α h1 h2 => by
    simp only [posRootSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2)
  have hdisj2 : Disjoint (posRootSet n ∪ negSet) diagSet :=
    Finset.disjoint_left.mpr (fun α h12 h3 => by
      simp only [Finset.mem_union, posRootSet, negSet, diagSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at h12 h3
      exact h12.elim (fun h1 => ne_of_lt h1 h3) (fun h2 => ne_of_gt h2 h3))
  have hunion : (posRootSet n ∪ negSet) ∪ diagSet = Finset.univ := by
    ext α
    simp only [Finset.mem_union, posRootSet, negSet, diagSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact (lt_trichotomy α.1 α.2).elim (fun h => Or.inl (Or.inl h))
      (fun h => h.elim Or.inr (fun hgt => Or.inl (Or.inr hgt)))
  have hc1 := Finset.card_union_of_disjoint hdisj2
  have hc2 := Finset.card_union_of_disjoint hdisj1
  have htot : (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by simp
  rw [hunion, htot, hc2, hneg_card, hdiag_card] at hc1
  have hmul : 2 * (posRootSet n).card = n * (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [Nat.add_sub_cancel]
    have hexp : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega
  exact ⟨even_mul_pred hn, by omega, hmul⟩
/-- Compact and noncompact positive root sets of `U(p, q)` are disjoint. -/
theorem disjoint_compact_noncompact (p q : ℕ) :
    Disjoint (compactRootSet p q) (noncompactRootSet p q) := by
  rw [Finset.disjoint_left]
  intro α hc hn
  rw [mem_compactRootSet_iff] at hc
  rw [mem_noncompactRootSet_iff] at hn
  omega
/-- Positive roots of `gl_{p+q}(ℂ)` partition into compact and noncompact positive roots. -/
theorem union_compact_noncompact (p q : ℕ) :
    compactRootSet p q ∪ noncompactRootSet p q = posRootSet (p + q) := by
  ext α
  rw [Finset.mem_union, mem_compactRootSet_iff, mem_noncompactRootSet_iff, mem_posRootSet_iff,
    Fin.lt_def]
  omega
/-- Exact cardinality `p * q` of `noncompactRootSet p q`. -/
theorem card_noncompactRootSet (p q : ℕ) : (noncompactRootSet p q).card = p * q := by
  let emb : Fin p × Fin q → Fin (p + q) × Fin (p + q) :=
    fun ab => (Fin.castAdd q ab.1, Fin.natAdd p ab.2)
  have hinj : Function.Injective emb := fun x y hxy => by
    have h1 : (emb x).1.1 = (emb y).1.1 := congrArg Fin.val (congrArg Prod.fst hxy)
    have h2 : (emb x).2.1 = (emb y).2.1 := congrArg Fin.val (congrArg Prod.snd hxy)
    dsimp [emb] at h1 h2
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  have himg : (Finset.univ : Finset (Fin p × Fin q)).image emb = noncompactRootSet p q := by
    ext ⟨i, k⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists,
      mem_noncompactRootSet_iff, emb, Prod.mk.injEq]
    refine ⟨fun ⟨a, b, ha, hb⟩ => ?_, fun ⟨hi, hk⟩ => ⟨⟨i.1, hi⟩, ⟨k.1 - p, by omega⟩, Fin.ext rfl,
      Fin.ext (by
        dsimp
        omega)⟩⟩
    rw [← ha, ← hb]
    exact ⟨a.2, Nat.le_add_right p b.1⟩
  rw [← himg, Finset.card_image_of_injective _ hinj]
  simp
private theorem add_mul_pred_split {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p + q) * (p + q - 1) = p * (p - 1) + q * (q - 1) + 2 * (p * q) := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_add_of_le' hp
  obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
  have hsub : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
  simp only [hsub, Nat.add_sub_cancel]
  ring
/-- Exact cardinality `p * (p - 1) / 2 + q * (q - 1) / 2` of `compactRootSet p q` (`1 ≤ p`, `1 ≤ q`)
with explicit even-numerator parity guards. -/
theorem card_compactRootSet {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Even (p * (p - 1)) ∧ Even (q * (q - 1)) ∧
      (compactRootSet p q).card = p * (p - 1) / 2 + q * (q - 1) / 2 := by
  have hunion := Finset.card_union_of_disjoint (disjoint_compact_noncompact p q)
  rw [union_compact_noncompact, card_noncompactRootSet] at hunion
  have hpos := (card_posRootSet (Nat.le_trans hp (Nat.le_add_right p q))).2.2
  have hsplit := add_mul_pred_split hp hq
  obtain ⟨kp, hkp⟩ := even_mul_pred hp
  obtain ⟨kq, hkq⟩ := even_mul_pred hq
  exact ⟨even_mul_pred hp, even_mul_pred hq, by omega⟩
/-- Cartan decomposition dimension identities `dim k_ℂ + dim p_ℂ = (p + q)^2` and root-space
decompositions of `k_ℂ` and `p_ℂ` (`1 ≤ p`, `1 ≤ q`). -/
theorem cartan_dim_decomp {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    compactLieDim p q + noncompactLieDim p q = (p + q) ^ 2 ∧
      compactLieDim p q = p + q + 2 * (compactRootSet p q).card ∧
      noncompactLieDim p q = 2 * (noncompactRootSet p q).card := by
  have hc := (card_compactRootSet hp hq).2.2
  have hnc := card_noncompactRootSet p q
  obtain ⟨kp, hkp⟩ := even_mul_pred hp
  obtain ⟨kq, hkq⟩ := even_mul_pred hq
  dsimp only [compactLieDim, noncompactLieDim]
  refine ⟨by ring, ?_, by
    rw [hnc]
    ring⟩
  rw [hc]
  have hpp : p + p * (p - 1) = p ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp
    simp only [Nat.add_sub_cancel]
    ring
  have hqq : q + q * (q - 1) = q ^ 2 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
    simp only [Nat.add_sub_cancel]
    ring
  omega
/-- Bounds and compactness criterion for the real split rank `splitRankUpq p q = min p q`. -/
theorem splitRankUpq_bounds (p q : ℕ) :
    2 * splitRankUpq p q ≤ p + q ∧ (splitRankUpq p q = 0 ↔ p = 0 ∨ q = 0) := by
  dsimp [splitRankUpq]
  exact ⟨by omega, by omega⟩
/-- Exact identity `∑_{α ∈ Φ⁺} α = 2ρ` in Cartan coordinates on `Fin n → ℤ`. -/
theorem sum_rootWeightVec_eq (n : ℕ) (i : Fin n) :
    (∑ α ∈ posRootSet n, rootWeightVec α i) = doubleRhoVec n i := by
  simp only [rootWeightVec_apply, Finset.sum_sub_distrib]
  let afterSet : Finset (Fin n × Fin n) := (posRootSet n).filter (fun α => i = α.1)
  let beforeSet : Finset (Fin n × Fin n) := (posRootSet n).filter (fun α => i = α.2)
  have h1 : (∑ α ∈ posRootSet n, if i = α.1 then (1 : ℤ) else 0) = (afterSet.card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [afterSet]
  have h2 : (∑ α ∈ posRootSet n, if i = α.2 then (1 : ℤ) else 0) = (beforeSet.card : ℤ) := by
    rw [← Finset.sum_filter]
    simp [beforeSet]
  have hafter_card : afterSet.card = n - 1 - i.1 := by
    let f : Fin (n - 1 - i.1) → Fin n × Fin n := fun t => (i, ⟨i.1 + 1 + t.1, by omega⟩)
    have hinj : Function.Injective f := fun a b hab => by
      have h2eq : i.1 + 1 + a.1 = i.1 + 1 + b.1 := congrArg Fin.val (congrArg Prod.snd hab)
      exact Fin.ext (by omega)
    have himg : Finset.univ.image f = afterSet := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, afterSet, Finset.mem_filter,
        mem_posRootSet_iff, f, Prod.mk.injEq, Fin.lt_def]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        refine ⟨?_, rfl⟩
        dsimp
        omega
      · rintro ⟨hab, rfl⟩
        refine ⟨⟨b.1 - (i.1 + 1), by omega⟩, rfl, ?_⟩
        apply Fin.ext
        dsimp
        omega
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hbefore_card : beforeSet.card = i.1 := by
    let g : Fin i.1 → Fin n × Fin n := fun t => (⟨t.1, Nat.lt_trans t.2 i.2⟩, i)
    have hinj : Function.Injective g := fun a b hab => by
      have h1 : (g a).1.1 = (g b).1.1 := congrArg Fin.val (congrArg Prod.fst hab)
      exact Fin.ext h1
    have himg : Finset.univ.image g = beforeSet := by
      ext ⟨a, b⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, beforeSet, Finset.mem_filter,
        mem_posRootSet_iff, g, Prod.mk.injEq, Fin.lt_def]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        exact ⟨t.2, rfl⟩
      · rintro ⟨hab, rfl⟩
        exact ⟨⟨a.1, hab⟩, Fin.ext rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  rw [h1, h2, hafter_card, hbefore_card, doubleRhoVec_apply]
  have hi_lt : i.1 < n := i.2
  omega
/-- Twice `halfRhoVec n` equals `doubleRhoVec n`, and over any characteristic-zero field `k`,
`(2 : k)⁻¹` recovers half the sum of positive root weights. -/
theorem two_mul_halfRhoVec {k : Type*} [Field k] [CharZero k] (n : ℕ) (i : Fin n) :
    2 * halfRhoVec n i = (doubleRhoVec n i : ℂ) ∧
      2 * ((2 : k)⁻¹ * ∑ α ∈ posRootSet n, (rootWeightVec α i : k)) =
        (doubleRhoVec n i : k) := by
  have htwoC : (2 : ℂ) ≠ 0 := two_ne_zero
  have htwoK : (2 : k) ≠ 0 := two_ne_zero
  rw [halfRhoVec_apply]
  exact ⟨by rw [← mul_assoc, mul_inv_cancel₀ htwoC, one_mul],
    by rw [← mul_assoc, mul_inv_cancel₀ htwoK, one_mul, ← Int.cast_sum, sum_rootWeightVec_eq n i]⟩

/-! ### Weyl Group Actions and Orbit-Separating Symmetric Invariants -/
/-- Left action `(w · ν)_i = ν(w⁻¹(i))` of `Equiv.Perm (Fin n)` on `Fin n → ℂ`. -/
def weylAct {n : ℕ} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) : Fin n → ℂ := fun i => ν (w.symm i)
/-- Harish-Chandra `ρ`-shifted integral dot action `w ∙ μ = w(μ + ρ) - ρ` on `Fin n → ℤ`. -/
def weylDotAct {n : ℕ} (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ) : Fin n → ℤ :=
  fun i => μ (w.symm i) + (i.1 : ℤ) - ((w.symm i).1 : ℤ)
/-- Predicate asserting that `P ∈ MvPolynomial (Fin n) ℂ` lies in `S(t_ℂ)^W`. -/
def IsWeylPoly {n : ℕ} (P : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ w : Equiv.Perm (Fin n), MvPolynomial.rename w P = P
/-- Explicit `S_n`-symmetrized Vandermonde product polynomial vanishing on the orbit `W · Λ`. -/
noncomputable def orbitSepPoly {n : ℕ} (Λ : Fin n → ℂ) (t : ℂ) : MvPolynomial (Fin n) ℂ :=
  ∏ w : Equiv.Perm (Fin n),
    ∑ i : Fin n, MvPolynomial.C (t ^ i.1) * (MvPolynomial.X (w.symm i) - MvPolynomial.C (Λ i))
/-- Canonical quadratic Casimir invariant `∑_i X_i^2 ∈ MvPolynomial (Fin n) ℂ`. -/
noncomputable def quadCasimir (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i : Fin n, MvPolynomial.X i ^ 2
/-- Coordinate evaluation of `weylAct`. -/
@[scoped simp] theorem weylAct_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) (i : Fin n) :
    weylAct w ν i = ν (w.symm i) := rfl
/-- Coordinate evaluation of `weylDotAct`. -/
@[scoped simp] theorem weylDotAct_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (μ : Fin n → ℤ)
    (i : Fin n) : weylDotAct w μ i = μ (w.symm i) + (i.1 : ℤ) - ((w.symm i).1 : ℤ) := rfl
/-- Group-action laws for `weylAct` and `weylDotAct`, and compatibility with `halfRhoVec`. -/
theorem weylDotAct_compat {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n))
    (ν : Fin n → ℂ) (μ : Fin n → ℤ) :
    weylAct 1 ν = ν ∧ weylAct (w₁ * w₂) ν = weylAct w₁ (weylAct w₂ ν) ∧
      weylDotAct (w₁ * w₂) μ = weylDotAct w₁ (weylDotAct w₂ μ) ∧
      (fun i => (weylDotAct w₁ μ i : ℂ) + halfRhoVec n i) =
        weylAct w₁ (fun i => (μ i : ℂ) + halfRhoVec n i) := by
  refine ⟨rfl, funext (fun _ => rfl), ?_, ?_⟩
  · funext i
    have hs : (w₁ * w₂).symm i = w₂.symm (w₁.symm i) := rfl
    simp only [weylDotAct_apply, hs]
    ring
  · funext i
    have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
    simp only [weylDotAct_apply, weylAct_apply, halfRhoVec_apply, doubleRhoVec_apply,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat]
    apply mul_left_cancel₀ htwo
    ring
/-- Evaluation of any `W`-invariant polynomial `P` is constant along `weylAct`-orbits. -/
theorem eval_weylAct_of_isWeylPoly {n : ℕ} {P : MvPolynomial (Fin n) ℂ}
    (hP : IsWeylPoly P) (w : Equiv.Perm (Fin n)) (ν : Fin n → ℂ) :
    MvPolynomial.eval (weylAct w ν) P = MvPolynomial.eval ν P := by
  calc
    MvPolynomial.eval (weylAct w ν) P = MvPolynomial.eval (ν ∘ w.symm) P := rfl
    _ = MvPolynomial.eval ν (MvPolynomial.rename w.symm P) :=
        (MvPolynomial.eval_rename w.symm ν P).symm
    _ = MvPolynomial.eval ν P := by rw [hP w.symm]
/-- The quadratic Casimir polynomial `quadCasimir n` is `W`-invariant and evaluates to
`∑_i (ν i)^2`. -/
theorem isWeylPoly_quadCasimir (n : ℕ) (ν : Fin n → ℂ) :
    IsWeylPoly (quadCasimir n) ∧ MvPolynomial.eval ν (quadCasimir n) = ∑ i : Fin n, (ν i) ^ 2 := by
  unfold quadCasimir
  refine ⟨fun w => ?_, by simp [map_sum]⟩
  rw [map_sum]
  simp only [map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp w (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ^ 2)
/-- Every `orbitSepPoly Λ t` belongs to the `W`-invariant subalgebra `IsWeylPoly`. -/
theorem isWeylPoly_orbitSepPoly {n : ℕ} (Λ : Fin n → ℂ) (t : ℂ) :
    IsWeylPoly (orbitSepPoly Λ t) := by
  intro σ
  unfold orbitSepPoly
  rw [map_prod]
  have hmap : ∀ w : Equiv.Perm (Fin n),
      MvPolynomial.rename σ
        (∑ i : Fin n,
          MvPolynomial.C (t ^ i.1) * (MvPolynomial.X (w.symm i) - MvPolynomial.C (Λ i))) =
      ∑ i : Fin n, MvPolynomial.C (t ^ i.1) *
        (MvPolynomial.X ((w * σ.symm).symm i) - MvPolynomial.C (Λ i)) := fun w => by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [Equiv.Perm.mul_def])
  simp_rw [hmap]
  exact Equiv.prod_comp (Equiv.mulRight σ.symm)
    (fun u =>
      ∑ i : Fin n, MvPolynomial.C (t ^ i.1) * (MvPolynomial.X (u.symm i) - MvPolynomial.C (Λ i)))
/-- Orbit separation over `ℂ`: whenever `ν ∉ W · Λ`, some `orbitSepPoly Λ t` vanishes at `Λ` (hence
on `W · Λ`) while taking a nonzero value at `ν`. -/
theorem exists_weylPoly_sep {n : ℕ} (Λ ν : Fin n → ℂ)
    (h_not : ∀ w : Equiv.Perm (Fin n), ν ≠ weylAct w Λ) :
    ∃ P : MvPolynomial (Fin n) ℂ,
      IsWeylPoly P ∧ MvPolynomial.eval Λ P = 0 ∧ MvPolynomial.eval ν P ≠ 0 := by
  let q : Equiv.Perm (Fin n) → Polynomial ℂ := fun w =>
    ∑ i : Fin n, Polynomial.C (ν (w.symm i) - Λ i) * Polynomial.X ^ i.1
  have hq_ne : ∀ w : Equiv.Perm (Fin n), q w ≠ 0 := by
    intro w hzero
    apply h_not w.symm
    funext k
    set i : Fin n := w k
    have hc : (q w).coeff i.1 = ν (w.symm i) - Λ i := by
      dsimp only [q]
      change (Polynomial.lcoeff ℂ i.1) (∑ b : Fin n, _) = _
      rw [map_sum]
      have hterm : ∀ b : Fin n,
          (Polynomial.lcoeff ℂ i.1) (Polynomial.C (ν (w.symm b) - Λ b) * Polynomial.X ^ b.1) =
            if i = b then ν (w.symm b) - Λ b else 0 := by
        intro b
        change (Polynomial.C (ν (w.symm b) - Λ b) * Polynomial.X ^ b.1).coeff i.1 = _
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hib : i = b
        · subst hib
          simp
        · have hval : i.1 ≠ b.1 := fun hv => hib (Fin.ext hv)
          simp [hib, hval]
      simp_rw [hterm]
      simp
    rw [hzero, Polynomial.coeff_zero] at hc
    have hsub : ν (w.symm i) = Λ i := sub_eq_zero.mp hc.symm
    have hwk : w.symm i = k := by simp [i]
    rw [hwk] at hsub
    simpa [weylAct] using hsub
  let Q : Polynomial ℂ := ∏ w : Equiv.Perm (Fin n), q w
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun w _ => hq_ne w)
  have hex_t : ∃ m : ℕ, Polynomial.eval (m : ℂ) Q ≠ 0 := by
    by_contra h_all
    push Not at h_all
    let S : Finset ℂ := (Finset.range (Q.natDegree + 1)).image (fun m : ℕ => (m : ℂ))
    have hS_card : Q.natDegree < S.card := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      omega
    exact hQ_ne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q S
      (fun z hz => by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hz
        exact h_all m) hS_card)
  obtain ⟨m, hm⟩ := hex_t
  refine ⟨orbitSepPoly Λ (m : ℂ), isWeylPoly_orbitSepPoly Λ (m : ℂ), ?_, ?_⟩
  · unfold orbitSepPoly
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin n)))
    rw [map_sum]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have hself : Λ ((1 : Equiv.Perm (Fin n)).symm i) - Λ i = 0 := sub_self (Λ i)
    simp [hself]
  · unfold orbitSepPoly
    rw [map_prod]
    rw [Polynomial.eval_prod] at hm
    convert hm using 1
    refine Finset.prod_congr rfl (fun w _ => ?_)
    rw [map_sum]
    change (∑ i : Fin n, _) = (Polynomial.evalRingHom (m : ℂ)) (∑ i : Fin n, _)
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])
/-- Abstract Casselman-Osborne weight-annihilation principle: if every `W`-invariant polynomial `P`
acts on a finite-dimensional `ℂ`-vector space `M` at weight `μ` with generalized eigenvalue `P(Λ)`
via `P(μ + ρ)`, then `M = 0` and `finrank ℂ M = 0` whenever `μ + ρ ∉ W · Λ`. -/
theorem casselman_osborne_vanish {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (Λ μ : Fin n → ℂ)
    (hact : ∀ P : MvPolynomial (Fin n) ℂ, IsWeylPoly P →
      ∃ k : ℕ, ∀ v : M,
        ((MvPolynomial.eval (μ + halfRhoVec n) P - MvPolynomial.eval Λ P) ^ k) • v = 0)
    (hnot : ∀ w : Equiv.Perm (Fin n), μ + halfRhoVec n ≠ weylAct w Λ) :
    (∀ v : M, v = 0) ∧ Module.finrank ℂ M = 0 := by
  have hv0 : ∀ v : M, v = 0 := by
    obtain ⟨P, hP_inv, hP_lam, hP_mu⟩ := exists_weylPoly_sep Λ (μ + halfRhoVec n) hnot
    obtain ⟨k, hk⟩ := hact P hP_inv
    intro v
    have hdiff_ne : MvPolynomial.eval (μ + halfRhoVec n) P - MvPolynomial.eval Λ P ≠ 0 := by
      rw [hP_lam, sub_zero]
      exact hP_mu
    exact (smul_eq_zero.mp (hk v)).resolve_left (pow_ne_zero k hdiff_ne)
  exact ⟨hv0, Module.finrank_eq_zero_iff.mpr (fun x => ⟨1, one_ne_zero, by simp [hv0 x]⟩)⟩

/-! ### Graded Equivariant Chain Complexes and Euler-Poincare Trace Invariance -/
private theorem trace_restrict_add_quotient {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M]
    (N : Submodule ℂ M) (f : M →ₗ[ℂ] M) (hf : ∀ x ∈ N, f x ∈ N) :
    LinearMap.trace ℂ M f = LinearMap.trace ℂ N (f.restrict hf) +
      LinearMap.trace ℂ (M ⧸ N) (Submodule.mapQ N N f hf) := by
  obtain ⟨Q, hNQ⟩ := Submodule.exists_isCompl N
  let e : (N × Q) ≃ₗ[ℂ] M := Submodule.prodEquivOfIsCompl N Q hNQ
  let eQ : Q ≃ₗ[ℂ] (M ⧸ N) := (N.quotientEquivOfIsCompl Q hNQ).symm
  let bN := Module.finBasis ℂ N
  let bQ := Module.finBasis ℂ Q
  let b := bN.prod bQ
  have htrM : LinearMap.trace ℂ M f = LinearMap.trace ℂ (N × Q) (e.symm.conj f) := by simp
  have htrQ : LinearMap.trace ℂ (M ⧸ N) (Submodule.mapQ N N f hf) =
      LinearMap.trace ℂ Q (eQ.symm.conj (Submodule.mapQ N N f hf)) := by simp
  rw [htrM, htrQ, LinearMap.trace_eq_matrix_trace ℂ b,
    LinearMap.trace_eq_matrix_trace ℂ bN, LinearMap.trace_eq_matrix_trace ℂ bQ]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    have hb_inl : b (Sum.inl i) = (bN i, 0) := by simp [b, Module.Basis.prod_apply]
    have happ : (e.symm.conj f) (b (Sum.inl i)) = (f.restrict hf (bN i), 0) := e.injective (by
      rw [hb_inl]
      have hconj : e ((e.symm.conj f) (bN i, 0)) = f (e (bN i, 0)) := by simp
      have he0 : e (bN i, 0) = (bN i : M) := by simp [e]
      have he2 : e (f.restrict hf (bN i), 0) = f (bN i) := by simp [e]
      rw [hconj, he0, he2])
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, happ]
    simp [b]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    set z := (e.symm.conj f) (b (Sum.inr j))
    have hb_inr : b (Sum.inr j) = (0, bQ j) := by simp [b, Module.Basis.prod_apply]
    have hz_eq : e z = f (bQ j) := by
      have h1 : e z = f (e (0, bQ j)) := by
        dsimp [z]
        rw [hb_inr]
        simp
      exact h1.trans (congrArg f (by simp [e]))
    have hq_eq : z.2 = (eQ.symm.conj (Submodule.mapQ N N f hf)) (bQ j) := eQ.injective (by
      have hexp : e z = (z.1 : M) + (z.2 : M) := by simp [e]
      have hz1 : Submodule.mkQ N (z.1 : M) = 0 :=
        (Submodule.Quotient.mk_eq_zero N).mpr z.1.2
      have hmk : Submodule.mkQ N (e z) = eQ z.2 := by
        rw [hexp, map_add, hz1, zero_add]
        simp [eQ]
      have hc1 : eQ ((eQ.symm.conj (Submodule.mapQ N N f hf)) (bQ j)) =
          (Submodule.mapQ N N f hf) (eQ (bQ j)) := by simp
      have heQ_apply : eQ (bQ j) = Submodule.mkQ N (bQ j : M) := by simp [eQ]
      have h2 : eQ ((eQ.symm.conj (Submodule.mapQ N N f hf)) (bQ j)) =
          Submodule.mkQ N (f (bQ j)) := by
        rw [hc1, heQ_apply]
        rfl
      exact (hmk.symm.trans (congrArg (Submodule.mkQ N) hz_eq)).trans h2.symm)
    have hsplit : z = (z.1, 0) + (0, z.2) := Prod.ext (by simp) (by simp)
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (b.repr z) (Sum.inr j) = _
    rw [hsplit, map_add, Finsupp.add_apply]
    have hinl : (b.repr (z.1, (0 : Q))) (Sum.inr j) = 0 := by simp [b]
    have hinr : (b.repr ((0 : N), z.2)) (Sum.inr j) = (bQ.repr z.2) j := by simp [b]
    rw [hinl, zero_add, hinr, hq_eq]
private theorem trace_ker_add_range {M P : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup P] [Module ℂ P]
    (dmap : M →ₗ[ℂ] P) (TM : M →ₗ[ℂ] M) (TP : P →ₗ[ℂ] P)
    (hcomm : dmap.comp TM = TP.comp dmap)
    (hker : ∀ x ∈ LinearMap.ker dmap, TM x ∈ LinearMap.ker dmap)
    (hran : ∀ y ∈ LinearMap.range dmap, TP y ∈ LinearMap.range dmap) :
    LinearMap.trace ℂ M TM =
      LinearMap.trace ℂ (LinearMap.ker dmap) (TM.restrict hker) +
      LinearMap.trace ℂ (LinearMap.range dmap) (TP.restrict hran) := by
  rw [trace_restrict_add_quotient (LinearMap.ker dmap) TM hker]
  congr 1
  let e : (M ⧸ LinearMap.ker dmap) ≃ₗ[ℂ] LinearMap.range dmap := dmap.quotKerEquivRange
  let qOp := Submodule.mapQ (LinearMap.ker dmap) (LinearMap.ker dmap) TM hker
  have hconj : e.conj qOp = TP.restrict hran := by
    apply LinearMap.ext
    rintro ⟨y, ⟨x, rfl⟩⟩
    apply Subtype.ext
    have he_symm : e.symm ⟨dmap x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x :=
      e.injective ((e.apply_symm_apply _).trans rfl)
    change (e (qOp (e.symm ⟨dmap x, ⟨x, rfl⟩⟩))).1 = TP (dmap x)
    rw [he_symm]
    exact LinearMap.congr_fun hcomm x
  rw [← hconj]
  have htr_q : LinearMap.trace ℂ (LinearMap.range dmap) (e.conj qOp) =
      LinearMap.trace ℂ (M ⧸ LinearMap.ker dmap) qOp := by simp
  exact htr_q.symm
/-- Finite-dimensional weight-graded chain complex concentrated in degrees `0 ≤ j ≤ d` over a
rank-`n` Cartan subalgebra. -/
structure NilpotentChainComplex (n d : ℕ) where
  /-- Complex dimension `dim_ℂ C_j` of the `j`-th chain group `Fin (chainDim j) → ℂ`. -/
  chainDim : ℕ → ℕ
  /-- Chain differential `∂_j : C_{j+1} →ₗ[ℂ] C_j`. -/
  diffMap : (j : ℕ) → (Fin (chainDim (j + 1)) → ℂ) →ₗ[ℂ] (Fin (chainDim j) → ℂ)
  /-- Integral `t_ℂ`-weight `μ_{j, b} ∈ ℤ^n` of the `b`-th standard basis vector in `C_j`. -/
  torusWeight : (j : ℕ) → Fin (chainDim j) → Fin n → ℤ
/-- Diagonal operator on `C_j` multiplying each basis vector `b` by `φ (C.torusWeight j b)`. -/
def diagWeightEndo {n d : ℕ} (C : NilpotentChainComplex n d) (φ : (Fin n → ℤ) → ℂ) (j : ℕ) :
    (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ) where
  toFun v b := φ (C.torusWeight j b) * v b
  map_add' u v := funext (fun b => by simp [mul_add])
  map_smul' c v := funext (fun b => by simp [mul_left_comm])
/-- Infinitesimal Cartan action of `H : Fin n → ℂ` on `C_j` via `⟨μ_{j, b}, H⟩`. -/
def cartanEndo {n d : ℕ} (C : NilpotentChainComplex n d) (H : Fin n → ℂ) (j : ℕ) :
    (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ) :=
  diagWeightEndo C (fun μ => ∑ i : Fin n, (μ i : ℂ) * H i) j
/-- Diagonal `ρ`-shifted action of `P ∈ MvPolynomial (Fin n) ℂ` on `C_j` evaluating `P` at
`μ_{j, b} + ρ`. -/
noncomputable def shiftedPolyEndo {n d : ℕ} (C : NilpotentChainComplex n d)
    (P : MvPolynomial (Fin n) ℂ) (j : ℕ) :
    (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ) :=
  diagWeightEndo C (fun μ => MvPolynomial.eval ((fun i => (μ i : ℂ)) + halfRhoVec n) P) j
/-- Structural laws for a bounded `t_ℂ`-equivariant chain complex: vanishing above top degree `d`,
nontrivial degree-`0` chains, `∂_j ∘ ∂_{j+1} = 0`, and weight preservation of `∂_j`. -/
def IsEquivariantComplex {n d : ℕ} (C : NilpotentChainComplex n d) : Prop :=
  (0 < C.chainDim 0) ∧
    (∀ j : ℕ, d < j → C.chainDim j = 0) ∧
    (∀ j : ℕ, (C.diffMap j).comp (C.diffMap (j + 1)) = 0) ∧
    (∀ (j : ℕ) (b : Fin (C.chainDim (j + 1))) (a : Fin (C.chainDim j)),
      C.diffMap j (Pi.single b 1) a ≠ 0 → C.torusWeight j a = C.torusWeight (j + 1) b)
/-- Cycle subspace `Z_j ⊆ C_j` (`⊤` in degree `0` and `ker ∂_{j-1}` in degree `j + 1`). -/
def cycleSubspace {n d : ℕ} (C : NilpotentChainComplex n d) :
    (j : ℕ) → Submodule ℂ (Fin (C.chainDim j) → ℂ)
  | 0 => ⊤
  | j + 1 => LinearMap.ker (C.diffMap j)
/-- Boundary subspace `B_j = range ∂_j ⊆ C_j`. -/
def boundSubspace {n d : ℕ} (C : NilpotentChainComplex n d) (j : ℕ) :
    Submodule ℂ (Fin (C.chainDim j) → ℂ) := LinearMap.range (C.diffMap j)
/-- Relative boundary submodule `B'_j ⊆ Z_j` pulled back along `Z_j ↪ C_j`. -/
def relBoundSubspace {n d : ℕ} (C : NilpotentChainComplex n d) (j : ℕ) :
    Submodule ℂ (cycleSubspace C j) := (boundSubspace C j).comap (cycleSubspace C j).subtype
/-- Coordinate evaluation of `diagWeightEndo`. -/
@[scoped simp] theorem diagWeightEndo_apply {n d : ℕ} (C : NilpotentChainComplex n d)
    (φ : (Fin n → ℤ) → ℂ) (j : ℕ) (v : Fin (C.chainDim j) → ℂ) (b : Fin (C.chainDim j)) :
    diagWeightEndo C φ j v b = φ (C.torusWeight j b) * v b := rfl
private theorem shiftedPolyEndo_apply {n d : ℕ} (C : NilpotentChainComplex n d)
    (P : MvPolynomial (Fin n) ℂ) (j : ℕ) (v : Fin (C.chainDim j) → ℂ) (b : Fin (C.chainDim j)) :
    shiftedPolyEndo C P j v b =
      MvPolynomial.eval ((fun i => (C.torusWeight j b i : ℂ)) + halfRhoVec n) P * v b := rfl
/-- Every `diagWeightEndo C φ` commutes with the differentials of an equivariant chain complex,
and its trace equals `∑_b φ(μ_{j, b})`. -/
theorem diagWeightEndo_comm_and_trace {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C) (φ : (Fin n → ℤ) → ℂ) (j : ℕ) :
    (C.diffMap j).comp (diagWeightEndo C φ (j + 1)) =
        (diagWeightEndo C φ j).comp (C.diffMap j) ∧
      LinearMap.trace ℂ (Fin (C.chainDim j) → ℂ) (diagWeightEndo C φ j) =
        ∑ b : Fin (C.chainDim j), φ (C.torusWeight j b) := by
  refine ⟨?_, ?_⟩
  · apply LinearMap.ext
    intro v
    have hv : v = ∑ b : Fin (C.chainDim (j + 1)), v b • Pi.single b (1 : ℂ) :=
      funext (fun b => by simp [Finset.sum_apply, Pi.single_apply])
    rw [hv]
    simp only [LinearMap.comp_apply, map_sum, map_smul]
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, diagWeightEndo_apply]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have hsingle : diagWeightEndo C φ (j + 1) (Pi.single b 1) =
        φ (C.torusWeight (j + 1) b) • Pi.single b (1 : ℂ) := funext (fun k => by
      simp only [diagWeightEndo_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hkb : k = b
      · subst hkb
        simp
      · simp [hkb])
    rw [hsingle, map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hnz : C.diffMap j (Pi.single b 1) a = 0
    · simp [hnz]
    · rw [hC.2.2.2 j b a hnz]
  · let b := Pi.basisFun ℂ (Fin (C.chainDim j))
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      simp [b, Pi.basisFun_apply, Pi.basisFun_repr, diagWeightEndo_apply])
/-- Infinitesimal Cartan operators `cartanEndo C H` commute with `C.diffMap`. -/
theorem cartanEndo_comm {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C) (H : Fin n → ℂ) (j : ℕ) :
    (C.diffMap j).comp (cartanEndo C H (j + 1)) = (cartanEndo C H j).comp (C.diffMap j) :=
  (diagWeightEndo_comm_and_trace hC _ j).1
/-- In an equivariant chain complex, every boundary is a cycle (`B_j ≤ Z_j`). -/
theorem boundSubspace_le_cycle {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C) (j : ℕ) : boundSubspace C j ≤ cycleSubspace C j := by
  rcases j with _ | m
  · exact le_top
  · rintro _ ⟨x, rfl⟩
    change C.diffMap m (C.diffMap (m + 1) x) = 0
    simpa using LinearMap.congr_fun (hC.2.2.1 m) x
/-- Invariance of `cycleSubspace` and `boundSubspace` under equivariant chain endomorphisms. -/
theorem cycle_and_bound_invariant {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) (j : ℕ) :
    (∀ x ∈ cycleSubspace C j, T j x ∈ cycleSubspace C j) ∧
      (∀ y ∈ boundSubspace C j, T j y ∈ boundSubspace C j) := by
  refine ⟨?_, ?_⟩
  · rcases j with _ | m
    · exact fun _ _ => Submodule.mem_top
    · intro x hx
      change C.diffMap m (T (m + 1) x) = 0
      have hc : C.diffMap m (T (m + 1) x) = T m (C.diffMap m x) := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hcomm m) x
      change C.diffMap m x = 0 at hx
      rw [hc, hx, map_zero]
  · rintro _ ⟨x, rfl⟩
    exact ⟨T (j + 1) x, by simpa [LinearMap.comp_apply] using LinearMap.congr_fun (hcomm j) x⟩
/-- Restriction of an equivariant chain endomorphism family `T` to `cycleSubspace C j`. -/
def cycleRestrictEndo {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) (j : ℕ) :
    cycleSubspace C j →ₗ[ℂ] cycleSubspace C j :=
  (T j).restrict (cycle_and_bound_invariant C T hcomm j).1
/-- Induced endomorphism `T̄_j` on the `j`-th homology space `Z_j ⧸ B'_j`. -/
def homologyEndo {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) (j : ℕ) :
    (cycleSubspace C j ⧸ relBoundSubspace C j) →ₗ[ℂ] (cycleSubspace C j ⧸ relBoundSubspace C j) :=
  Submodule.mapQ (relBoundSubspace C j) (relBoundSubspace C j)
    (cycleRestrictEndo C T hcomm j) (fun z hz => (cycle_and_bound_invariant C T hcomm j).2 z.1 hz)
/-- Alternating sum of chain-level traces `∑_{j=0}^d (-1)^j tr(T_j | C_j)`. -/
noncomputable def chainAltTrace {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ)) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j * LinearMap.trace ℂ (Fin (C.chainDim j) → ℂ) (T j)
/-- Alternating sum of homology traces `∑_{j=0}^d (-1)^j tr(T̄_j | H_j)`. -/
noncomputable def homologyAltTrace {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j *
    LinearMap.trace ℂ (cycleSubspace C j ⧸ relBoundSubspace C j) (homologyEndo C T hcomm j)
/-- Unfolding identity for `chainAltTrace`. -/
@[scoped simp] theorem chainAltTrace_def {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ)) :
    chainAltTrace C T = ∑ j ∈ Finset.range (d + 1),
      (-1 : ℂ) ^ j * LinearMap.trace ℂ (Fin (C.chainDim j) → ℂ) (T j) := rfl
/-- Unfolding identity for `homologyAltTrace`. -/
@[scoped simp] theorem homologyAltTrace_def {n d : ℕ} (C : NilpotentChainComplex n d)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) :
    homologyAltTrace C T hcomm = ∑ j ∈ Finset.range (d + 1), (-1 : ℂ) ^ j *
      LinearMap.trace ℂ (cycleSubspace C j ⧸ relBoundSubspace C j)
        (homologyEndo C T hcomm j) := rfl
/-- Cycle-space trace splitting `tr(T | Z_j) = tr(T | B_j) + tr(T̄ | H_j)` in degree `j`. -/
theorem trace_cycleRestrict_eq {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) (j : ℕ) :
    LinearMap.trace ℂ (cycleSubspace C j) (cycleRestrictEndo C T hcomm j) =
      LinearMap.trace ℂ (boundSubspace C j)
        ((T j).restrict (cycle_and_bound_invariant C T hcomm j).2) +
      LinearMap.trace ℂ (cycleSubspace C j ⧸ relBoundSubspace C j)
        (homologyEndo C T hcomm j) := by
  let relInv : ∀ z ∈ relBoundSubspace C j,
      cycleRestrictEndo C T hcomm j z ∈ relBoundSubspace C j :=
    fun z hz => (cycle_and_bound_invariant C T hcomm j).2 z.1 hz
  have hle : boundSubspace C j ≤ cycleSubspace C j := boundSubspace_le_cycle hC j
  let inc : relBoundSubspace C j ≃ₗ[ℂ] boundSubspace C j :=
    { toFun := fun z => ⟨z.1.1, z.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
      invFun := fun w => ⟨⟨w.1, hle w.2⟩, w.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl }
  let bBd := Module.finBasis ℂ (boundSubspace C j)
  have hrel_eq : LinearMap.trace ℂ (relBoundSubspace C j)
      ((cycleRestrictEndo C T hcomm j).restrict relInv) =
      LinearMap.trace ℂ (boundSubspace C j)
        ((T j).restrict (cycle_and_bound_invariant C T hcomm j).2) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (bBd.map inc.symm), LinearMap.trace_eq_matrix_trace ℂ bBd]
    rfl
  exact (trace_restrict_add_quotient (relBoundSubspace C j)
    (cycleRestrictEndo C T hcomm j) relInv).trans (congrArg (fun x => x + _) hrel_eq)
/-- Homology dimension bound `finrank H_j ≤ chainDim j` and vanishing above top degree `d`. -/
theorem homology_finrank_vanish {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C) (j : ℕ) :
    Module.finrank ℂ (cycleSubspace C j ⧸ relBoundSubspace C j) ≤ C.chainDim j ∧
      (d < j → Module.finrank ℂ (cycleSubspace C j ⧸ relBoundSubspace C j) = 0) := by
  have hq := Submodule.finrank_quotient_add_finrank (relBoundSubspace C j)
  have hle_cyc := Submodule.finrank_le (cycleSubspace C j)
  have hdim_tot : Module.finrank ℂ (Fin (C.chainDim j) → ℂ) = C.chainDim j :=
    Module.finrank_fin_fun ℂ
  refine ⟨by omega, fun hgt => ?_⟩
  have hz : C.chainDim j = 0 := hC.2.1 j hgt
  omega
/-- Euler-Poincare alternating trace theorem for equivariant operator families on `C`. -/
theorem euler_poincare_trace_eq {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C)
    (T : (j : ℕ) → (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ))
    (hcomm : ∀ j : ℕ, (C.diffMap j).comp (T (j + 1)) = (T j).comp (C.diffMap j)) :
    chainAltTrace C T = homologyAltTrace C T hcomm := by
  let bTr (j : ℕ) : ℂ := LinearMap.trace ℂ (boundSubspace C j)
    ((T j).restrict (cycle_and_bound_invariant C T hcomm j).2)
  have hcyc_split (j : ℕ) := trace_cycleRestrict_eq hC T hcomm j
  have hdeg0 : LinearMap.trace ℂ (Fin (C.chainDim 0) → ℂ) (T 0) =
      bTr 0 + LinearMap.trace ℂ (cycleSubspace C 0 ⧸ relBoundSubspace C 0)
        (homologyEndo C T hcomm 0) := by
    let eTop : (cycleSubspace C 0) ≃ₗ[ℂ] (Fin (C.chainDim 0) → ℂ) := Submodule.topEquiv
    have hconj0 : eTop.conj (cycleRestrictEndo C T hcomm 0) = T 0 := LinearMap.ext (fun _ => rfl)
    have htr0 : LinearMap.trace ℂ (Fin (C.chainDim 0) → ℂ)
        (eTop.conj (cycleRestrictEndo C T hcomm 0)) =
        LinearMap.trace ℂ (cycleSubspace C 0) (cycleRestrictEndo C T hcomm 0) := by simp
    rw [← hconj0, htr0, hcyc_split 0]
  have hdeg_succ : ∀ m : ℕ,
      LinearMap.trace ℂ (Fin (C.chainDim (m + 1)) → ℂ) (T (m + 1)) =
        bTr (m + 1) + bTr m +
          LinearMap.trace ℂ (cycleSubspace C (m + 1) ⧸ relBoundSubspace C (m + 1))
            (homologyEndo C T hcomm (m + 1)) := fun m => by
    have hkn := trace_ker_add_range (C.diffMap m) (T (m + 1)) (T m) (hcomm m)
      (cycle_and_bound_invariant C T hcomm (m + 1)).1 (cycle_and_bound_invariant C T hcomm m).2
    change LinearMap.trace ℂ (Fin (C.chainDim (m + 1)) → ℂ) (T (m + 1)) =
      LinearMap.trace ℂ (cycleSubspace C (m + 1)) (cycleRestrictEndo C T hcomm (m + 1)) + bTr m
      at hkn
    rw [hkn, hcyc_split (m + 1)]
    ring
  have hbTr_top : bTr d = 0 := by
    have hdim0 : C.chainDim (d + 1) = 0 := hC.2.1 (d + 1) (Nat.lt_succ_self d)
    have hzero_vec : ∀ w : boundSubspace C d, w = 0 := by
      rintro ⟨x, ⟨u, rfl⟩⟩
      apply Subtype.ext
      have hu0 : u = 0 := funext (fun k => False.elim (Nat.not_lt_zero k.1 (hdim0 ▸ k.2)))
      change C.diffMap d u = 0
      rw [hu0, map_zero]
    let bEmpty := Module.finBasis ℂ (boundSubspace C d)
    dsimp only [bTr]
    rw [LinearMap.trace_eq_matrix_trace ℂ bEmpty]
    simp only [Matrix.trace, Matrix.diag_apply]
    exact Finset.sum_eq_zero (fun idx _ => False.elim (bEmpty.ne_zero idx (hzero_vec (bEmpty idx))))
  have hpartial : ∀ k : ℕ,
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * LinearMap.trace ℂ (Fin (C.chainDim j) → ℂ) (T j)) =
      (∑ j ∈ Finset.range (k + 1),
        (-1 : ℂ) ^ j * LinearMap.trace ℂ (cycleSubspace C j ⧸ relBoundSubspace C j)
          (homologyEndo C T hcomm j)) + (-1 : ℂ) ^ k * bTr k := by
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul, one_mul, hdeg0]
      ring
    | succ m ih =>
      have lhs_step := Finset.sum_range_succ
        (fun j => (-1 : ℂ) ^ j * LinearMap.trace ℂ (Fin (C.chainDim j) → ℂ) (T j)) (m + 1)
      have rhs_step := Finset.sum_range_succ
        (fun j => (-1 : ℂ) ^ j * LinearMap.trace ℂ (cycleSubspace C j ⧸ relBoundSubspace C j)
          (homologyEndo C T hcomm j)) (m + 1)
      rw [lhs_step, rhs_step, ih, hdeg_succ m]
      ring
  rw [chainAltTrace_def, homologyAltTrace_def, hpartial d, hbTr_top, mul_zero, add_zero]

/-! ### Harish-Chandra Homology Complexes and the Casselman-Osborne Theorem -/
/-- Harish-Chandra `u`-homology complex on `U(p, q)` with infinitesimal character and homotopy. -/
structure HarishChandraComplex (p q d : ℕ) where
  /-- Underlying `t_ℂ`-equivariant chain complex over Cartan rank `p + q`. -/
  chain : NilpotentChainComplex (p + q) d
  /-- Harish-Chandra infinitesimal character parameter `Λ ∈ t_ℂ^* ≅ ℂ^{p+q}`. -/
  infChar : Fin (p + q) → ℂ
  /-- Chain homotopy `s_j : C_j → C_{j+1}` witnessing quadratic Casimir nullhomotopy on `H_j`. -/
  casimirHomotopy :
    (j : ℕ) → (Fin (chain.chainDim j) → ℂ) →ₗ[ℂ] (Fin (chain.chainDim (j + 1)) → ℂ)
/-- Total boundary commutator `∂_j ∘ s_j + s_{j-1} ∘ ∂_{j-1}` of `casimirHomotopy` in degree `j`. -/
def homotopyTerm {p q d : ℕ} (M : HarishChandraComplex p q d) :
    (j : ℕ) → (Fin (M.chain.chainDim j) → ℂ) →ₗ[ℂ] (Fin (M.chain.chainDim j) → ℂ)
  | 0 => (M.chain.diffMap 0).comp (M.casimirHomotopy 0)
  | j + 1 => (M.chain.diffMap (j + 1)).comp (M.casimirHomotopy (j + 1)) +
      (M.casimirHomotopy j).comp (M.chain.diffMap j)
/-- Projection of a chain `v ∈ C_j` onto its `t_ℂ`-weight component of weight `μ ∈ ℤ^n`. -/
def weightProj {n d : ℕ} (C : NilpotentChainComplex n d) (μ : Fin n → ℤ) (j : ℕ) :
    (Fin (C.chainDim j) → ℂ) →ₗ[ℂ] (Fin (C.chainDim j) → ℂ) :=
  diagWeightEndo C (fun ν => if ν = μ then 1 else 0) j
/-- Admissibility laws for a Harish-Chandra `u`-homology complex on `U(p, q)`. -/
def IsAdmissibleComplex {p q d : ℕ} (M : HarishChandraComplex p q d) : Prop :=
  (2 ≤ p + q) ∧ (d = (posRootSet (p + q)).card) ∧ IsEquivariantComplex M.chain ∧
    (∀ (j : ℕ) (v : Fin (M.chain.chainDim j) → ℂ),
      shiftedPolyEndo M.chain (quadCasimir (p + q)) j v -
        (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • v = homotopyTerm M j v) ∧
    (∀ (P : MvPolynomial (Fin (p + q)) ℂ), IsWeylPoly P →
      ∀ (j : ℕ) (z : Fin (M.chain.chainDim j) → ℂ), z ∈ cycleSubspace M.chain j →
        shiftedPolyEndo M.chain P j z - (MvPolynomial.eval M.infChar P) • z ∈
          boundSubspace M.chain j)
/-- For every cycle `z ∈ Z_j`, the homotopy transgression `homotopyTerm M j z` is a boundary. -/
theorem homotopyTerm_mem_bound {p q d : ℕ} (M : HarishChandraComplex p q d)
    (j : ℕ) (z : Fin (M.chain.chainDim j) → ℂ) (hz : z ∈ cycleSubspace M.chain j) :
    homotopyTerm M j z ∈ boundSubspace M.chain j := by
  rcases j with _ | m
  · exact ⟨M.casimirHomotopy 0 z, rfl⟩
  · have hz_ker : M.chain.diffMap m z = 0 := hz
    simp only [homotopyTerm, LinearMap.add_apply, LinearMap.comp_apply, hz_ker, map_zero, add_zero]
    exact ⟨M.casimirHomotopy (m + 1) z, rfl⟩
/-- Rank, top degree, and chain equivariance extracted from `IsAdmissibleComplex`. -/
theorem admissible_rank_and_chain {p q d : ℕ} {M : HarishChandraComplex p q d}
    (hM : IsAdmissibleComplex M) :
    2 ≤ p + q ∧ d = (posRootSet (p + q)).card ∧ IsEquivariantComplex M.chain :=
  ⟨hM.1, hM.2.1, hM.2.2.1⟩
/-- Every cycle of an admissible Harish-Chandra complex satisfies Casimir compatibility. -/
theorem casimir_cycle_mem_bound {p q d : ℕ} {M : HarishChandraComplex p q d}
    (hM : IsAdmissibleComplex M) (j : ℕ) (z : Fin (M.chain.chainDim j) → ℂ)
    (hz : z ∈ cycleSubspace M.chain j) :
    shiftedPolyEndo M.chain (quadCasimir (p + q)) j z -
        (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • z ∈ boundSubspace M.chain j := by
  rw [hM.2.2.2.1 j z]
  exact homotopyTerm_mem_bound M j z hz
/-- Weight-space decomposition of chains and equivariance of `weightProj`. -/
theorem weightProj_idem_and_preserve {n d : ℕ} {C : NilpotentChainComplex n d}
    (hC : IsEquivariantComplex C) (μ : Fin n → ℤ) (j : ℕ) (z : Fin (C.chainDim j) → ℂ) :
    (weightProj C μ j).comp (weightProj C μ j) = weightProj C μ j ∧
      (z ∈ cycleSubspace C j → weightProj C μ j z ∈ cycleSubspace C j) ∧
      (z ∈ boundSubspace C j → weightProj C μ j z ∈ boundSubspace C j) := by
  have hcomm : ∀ k : ℕ, (C.diffMap k).comp (weightProj C μ (k + 1)) =
      (weightProj C μ k).comp (C.diffMap k) := fun k => (diagWeightEndo_comm_and_trace hC _ k).1
  refine ⟨LinearMap.ext (fun v => funext (fun b => ?_)),
    (cycle_and_bound_invariant C (weightProj C μ) hcomm j).1 z,
    (cycle_and_bound_invariant C (weightProj C μ) hcomm j).2 z⟩
  simp only [LinearMap.comp_apply, weightProj, diagWeightEndo_apply]
  by_cases hb : C.torusWeight j b = μ
  · simp [hb]
  · simp [hb]
private theorem shiftedPolyEndo_weightProj {n d : ℕ} (C : NilpotentChainComplex n d)
    (P : MvPolynomial (Fin n) ℂ) (μ : Fin n → ℤ) (j : ℕ) (z : Fin (C.chainDim j) → ℂ) :
    shiftedPolyEndo C P j (weightProj C μ j z) =
      (MvPolynomial.eval ((fun i => (μ i : ℂ)) + halfRhoVec n) P) • weightProj C μ j z :=
  funext (fun b => by
    simp only [shiftedPolyEndo_apply, Pi.smul_apply, smul_eq_mul, weightProj, diagWeightEndo_apply]
    by_cases hb : C.torusWeight j b = μ
    · simp [hb]
    · simp [hb])
/-- **Casselman-Osborne Theorem on `U(p, q)`** (Casselman-Osborne 1975, Theorem 2.3, Hecht-Schmid
1983, Proposition 2.24, Wallach 1988, Theorem 7.5.6): for any admissible Harish-Chandra homology
complex `M` (`2 ≤ p + q`), `d = (p + q)(p + q - 1)/2` and every weight-`μ` cycle component with
`μ + ρ ∉ W · Λ` lies in `boundSubspace M.chain j`. -/
theorem casselman_osborne_complex {p q d : ℕ} {M : HarishChandraComplex p q d}
    (hrank : 2 ≤ p + q) (hM : IsAdmissibleComplex M) (j : ℕ) (μ : Fin (p + q) → ℤ)
    (z : Fin (M.chain.chainDim j) → ℂ) (hz : z ∈ cycleSubspace M.chain j) :
    Even ((p + q) * (p + q - 1)) ∧ (d = (p + q) * (p + q - 1) / 2) ∧
      ((∀ w : Equiv.Perm (Fin (p + q)),
          (fun i => (μ i : ℂ)) + halfRhoVec (p + q) ≠ weylAct w M.infChar) →
        weightProj M.chain μ j z ∈ boundSubspace M.chain j) ∧
      (weightProj M.chain μ j z ∉ boundSubspace M.chain j →
        ∃ w : Equiv.Perm (Fin (p + q)),
          (fun i => (μ i : ℂ)) + halfRhoVec (p + q) = weylAct w M.infChar) := by
  have hcard := card_posRootSet (Nat.one_le_of_lt hrank)
  have hvan : (∀ w : Equiv.Perm (Fin (p + q)),
        (fun i => (μ i : ℂ)) + halfRhoVec (p + q) ≠ weylAct w M.infChar) →
      weightProj M.chain μ j z ∈ boundSubspace M.chain j := fun hnot => by
    obtain ⟨P, hP_inv, hP_lam, hP_mu⟩ :=
      exists_weylPoly_sep M.infChar ((fun i => (μ i : ℂ)) + halfRhoVec (p + q)) hnot
    have hact_mem := hM.2.2.2.2 P hP_inv j (weightProj M.chain μ j z)
      ((weightProj_idem_and_preserve hM.2.2.1 μ j z).2.1 hz)
    rw [shiftedPolyEndo_weightProj, hP_lam, zero_smul, sub_zero] at hact_mem
    simpa [inv_smul_smul₀ hP_mu] using (boundSubspace M.chain j).smul_mem
      (MvPolynomial.eval ((fun i => (μ i : ℂ)) + halfRhoVec (p + q)) P)⁻¹ hact_mem
  refine ⟨hcard.1, hM.2.1.trans hcard.2.1, hvan, fun hnot_bd => ?_⟩
  by_contra hno_w
  push Not at hno_w
  exact hnot_bd (hvan hno_w)

/-! ### Concrete Ground Producers on `U(1, 1)` and `U(2, 1)` and Sharpness -/
/-- Concrete `u`-chain complex for `Sym^3(ℂ^2)` on `U(1, 1)` (`n = 2, d = 1`). -/
noncomputable def u11SymComplex : NilpotentChainComplex 2 1 where
  chainDim | 0 => 4 | 1 => 4 | _ + 2 => 0
  diffMap
    | 0 => Matrix.toLin' ((Matrix.of fun (r c : Fin 4) =>
        if r.1 = 1 ∧ c.1 = 0 then (3 : ℤ) else if r.1 = 2 ∧ c.1 = 1 then 2
        else if r.1 = 3 ∧ c.1 = 2 then 1 else 0).map (Int.castRingHom ℂ))
    | _ + 1 => 0
  torusWeight
    | 0 => fun b => ![(3 : ℤ) - (b.1 : ℤ), (b.1 : ℤ)]
    | 1 => fun b => ![(2 : ℤ) - (b.1 : ℤ), (b.1 : ℤ) + 1]
    | _ + 2 => fun b => nomatch b
/-- Concrete Harish-Chandra complex for `Sym^3(ℂ^2)` on `U(1, 1)` with `Λ = (7/2, -1/2)`. -/
noncomputable def u11HarishChandra : HarishChandraComplex 1 1 1 where
  chain := u11SymComplex
  infChar := ![(7 : ℂ) / 2, -(1 : ℂ) / 2]
  casimirHomotopy
    | 0 => Matrix.toLin' ((Matrix.of fun (r c : Fin 4) =>
        if r.1 = 0 ∧ c.1 = 1 then (-2 : ℤ) else if r.1 = 1 ∧ c.1 = 2 then -4
        else if r.1 = 2 ∧ c.1 = 3 then -6 else 0).map (Int.castRingHom ℂ))
    | _ + 1 => 0
/-- Concrete `u_3`-chain complex `Λ^• u_3 ⊗ ℂ^3` on `U(2, 1)` (`n = 3, d = 3`). -/
noncomputable def u21StdComplex : NilpotentChainComplex 3 3 where
  chainDim | 0 => 3 | 1 => 9 | 2 => 9 | 3 => 3 | _ + 4 => 0
  diffMap
    | 0 => Matrix.toLin' ((Matrix.of fun (r : Fin 3) (c : Fin 9) =>
        if (r.1 = 1 ∧ c.1 = 0) ∨ (r.1 = 2 ∧ c.1 = 3) ∨ (r.1 = 2 ∧ c.1 = 7) then (1 : ℤ)
        else 0).map (Int.castRingHom ℂ))
    | 1 => Matrix.toLin' ((Matrix.of fun (r c : Fin 9) =>
        if (r.1 = 4 ∧ c.1 = 0) ∨ (r.1 = 7 ∧ c.1 = 3) ∨ (r.1 = 8 ∧ c.1 = 6) then (1 : ℤ)
        else if (r.1 = 2 ∧ c.1 = 0) ∨ (r.1 = 2 ∧ c.1 = 4) ∨ (r.1 = 3 ∧ c.1 = 3) ∨
            (r.1 = 4 ∧ c.1 = 4) ∨ (r.1 = 5 ∧ c.1 = 5) ∨ (r.1 = 5 ∧ c.1 = 7) then -1
        else 0).map (Int.castRingHom ℂ))
    | 2 => Matrix.toLin' ((Matrix.of fun (r : Fin 9) (c : Fin 3) =>
        if (r.1 = 2 ∧ c.1 = 1) ∨ (r.1 = 7 ∧ c.1 = 0) then (1 : ℤ)
        else if r.1 = 5 ∧ c.1 = 0 then -1 else 0).map (Int.castRingHom ℂ))
    | _ + 3 => 0
  torusWeight
    | 0 => fun b i => (if b.1 = 0 then (![1, 0, 0] : Fin 3 → ℤ)
        else if b.1 = 1 then ![0, 1, 0] else ![0, 0, 1]) i
    | 1 => fun b i => (if b.1 / 3 = 0 then (![-1, 1, 0] : Fin 3 → ℤ)
        else if b.1 / 3 = 1 then ![-1, 0, 1] else ![0, -1, 1]) i +
        (if b.1 % 3 = 0 then (![1, 0, 0] : Fin 3 → ℤ)
        else if b.1 % 3 = 1 then ![0, 1, 0] else ![0, 0, 1]) i
    | 2 => fun b i => (if b.1 / 3 = 0 then (![-2, 1, 1] : Fin 3 → ℤ)
        else if b.1 / 3 = 1 then ![-1, 0, 1] else ![-1, -1, 2]) i +
        (if b.1 % 3 = 0 then (![1, 0, 0] : Fin 3 → ℤ)
        else if b.1 % 3 = 1 then ![0, 1, 0] else ![0, 0, 1]) i
    | 3 => fun b i => (![-2, 0, 2] : Fin 3 → ℤ) i +
        (if b.1 = 0 then (![1, 0, 0] : Fin 3 → ℤ)
        else if b.1 = 1 then ![0, 1, 0] else ![0, 0, 1]) i
    | _ + 4 => fun b => nomatch b
/-- Concrete Harish-Chandra complex for `Λ^• u_3 ⊗ ℂ^3` on `U(2, 1)` with `Λ = (2, 0, -1)`. -/
noncomputable def u21HarishChandra : HarishChandraComplex 2 1 3 where
  chain := u21StdComplex
  infChar := ![(2 : ℂ), 0, -1]
  casimirHomotopy
    | 0 => Matrix.toLin' ((Matrix.of fun (r : Fin 9) (c : Fin 3) =>
        if r.1 = 0 ∧ c.1 = 1 then (-2 : ℤ) else if r.1 = 3 ∧ c.1 = 2 then -4
        else 0).map (Int.castRingHom ℂ))
    | 1 => Matrix.toLin' ((Matrix.of fun (r c : Fin 9) =>
        if r.1 = 5 ∧ c.1 = 5 then (4 : ℤ)
        else if (r.1 = 0 ∧ c.1 = 2) ∨ (r.1 = 4 ∧ c.1 = 2) ∨ (r.1 = 4 ∧ c.1 = 4) then 2
        else if (r.1 = 0 ∧ c.1 = 4) ∨ (r.1 = 6 ∧ c.1 = 8) then -2
        else if r.1 = 3 ∧ c.1 = 7 then -4 else 0).map (Int.castRingHom ℂ))
    | 2 => Matrix.toLin' ((Matrix.of fun (r : Fin 3) (c : Fin 9) =>
        if r.1 = 0 ∧ c.1 = 7 then (-4 : ℤ) else if r.1 = 1 ∧ c.1 = 2 then -2
        else 0).map (Int.castRingHom ℂ))
    | _ + 3 => 0
private theorem admissible_of_casimir_gap {p q d : ℕ} (M : HarishChandraComplex p q d)
    (hrank : 2 ≤ p + q) (hd : d = (posRootSet (p + q)).card) (heq : IsEquivariantComplex M.chain)
    (hcas : ∀ (j : ℕ) (v : Fin (M.chain.chainDim j) → ℂ),
      shiftedPolyEndo M.chain (quadCasimir (p + q)) j v -
        (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • v = homotopyTerm M j v)
    (hgap : ∀ (j : ℕ) (b : Fin (M.chain.chainDim j)),
      (∃ w : Equiv.Perm (Fin (p + q)),
        (fun i => (M.chain.torusWeight j b i : ℂ)) + halfRhoVec (p + q) = weylAct w M.infChar) ∨
      MvPolynomial.eval ((fun i => (M.chain.torusWeight j b i : ℂ)) + halfRhoVec (p + q))
        (quadCasimir (p + q)) ≠ MvPolynomial.eval M.infChar (quadCasimir (p + q))) :
    IsAdmissibleComplex M := by
  refine ⟨hrank, hd, heq, hcas, fun P hP j z hz => ?_⟩
  let S : Finset (Fin (p + q) → ℤ) :=
    Finset.univ.image (fun b : Fin (M.chain.chainDim j) => M.chain.torusWeight j b)
  have hz_sum : z = ∑ μ ∈ S, weightProj M.chain μ j z := funext (fun b => by
    simp only [Finset.sum_apply, weightProj, diagWeightEndo_apply]
    have hmem : M.chain.torusWeight j b ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ b)
    rw [Finset.sum_eq_single (M.chain.torusWeight j b)]
    · simp
    · exact fun _ _ hne => by simp [Ne.symm hne]
    · exact fun hnot => False.elim (hnot hmem))
  have hlin : shiftedPolyEndo M.chain P j z - (MvPolynomial.eval M.infChar P) • z =
      ∑ μ ∈ S, (shiftedPolyEndo M.chain P j (weightProj M.chain μ j z) -
        (MvPolynomial.eval M.infChar P) • weightProj M.chain μ j z) := by
    conv_lhs => rw [hz_sum]
    rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [hlin]
  apply Submodule.sum_mem
  intro μ hμ
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hμ
  set μ0 := M.chain.torusWeight j b
  rcases hgap j b with ⟨w, hw⟩ | hne_cas
  · rw [shiftedPolyEndo_weightProj, hw, eval_weylAct_of_isWeylPoly hP w M.infChar, sub_self]
    exact (boundSubspace M.chain j).zero_mem
  · set zμ := weightProj M.chain μ0 j z
    have hcas_bd : shiftedPolyEndo M.chain (quadCasimir (p + q)) j zμ -
        (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • zμ ∈ boundSubspace M.chain j := by
      rw [hcas j zμ]
      exact homotopyTerm_mem_bound M j zμ ((weightProj_idem_and_preserve heq μ0 j z).2.1 hz)
    rw [shiftedPolyEndo_weightProj, ← sub_smul] at hcas_bd
    set δ : ℂ :=
      MvPolynomial.eval ((fun i => (μ0 i : ℂ)) + halfRhoVec (p + q)) (quadCasimir (p + q)) -
        MvPolynomial.eval M.infChar (quadCasimir (p + q))
    have hδ_ne : δ ≠ 0 := sub_ne_zero.mpr hne_cas
    have hzμ_bd : zμ ∈ boundSubspace M.chain j := by
      change δ • zμ ∈ boundSubspace M.chain j at hcas_bd
      simpa [inv_smul_smul₀ hδ_ne] using (boundSubspace M.chain j).smul_mem δ⁻¹ hcas_bd
    rcases hzμ_bd with ⟨y, hy⟩
    have hcommP := (diagWeightEndo_comm_and_trace heq
      (fun ν => MvPolynomial.eval ((fun i => (ν i : ℂ)) + halfRhoVec (p + q)) P) j).1
    have hshift_bd : shiftedPolyEndo M.chain P j zμ ∈ boundSubspace M.chain j := by
      refine ⟨shiftedPolyEndo M.chain P (j + 1) y, ?_⟩
      have hc : M.chain.diffMap j (shiftedPolyEndo M.chain P (j + 1) y) =
          shiftedPolyEndo M.chain P j (M.chain.diffMap j y) := LinearMap.congr_fun hcommP y
      rw [hc, hy]
    exact (boundSubspace M.chain j).sub_mem hshift_bd
      ((boundSubspace M.chain j).smul_mem (MvPolynomial.eval M.infChar P) ⟨y, hy⟩)
private theorem int_mat_single_apply {rDim cDim : ℕ} (A : Matrix (Fin rDim) (Fin cDim) ℤ)
    (b : Fin cDim) (a : Fin rDim) :
    Matrix.toLin' (A.map (Int.castRingHom ℂ)) (Pi.single b 1) a = (A a b : ℂ) := by
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
private theorem shifted_sub_eq_diag_int {p q d : ℕ} (M : HarishChandraComplex p q d)
    (c : ℂ) (j : ℕ) (diagZ : Fin (M.chain.chainDim j) → ℤ)
    (hval : MvPolynomial.eval M.infChar (quadCasimir (p + q)) = c)
    (hφ : ∀ a : Fin (M.chain.chainDim j),
      MvPolynomial.eval ((fun i => (M.chain.torusWeight j a i : ℂ)) + halfRhoVec (p + q))
        (quadCasimir (p + q)) - c = (diagZ a : ℂ))
    (v : Fin (M.chain.chainDim j) → ℂ) :
    shiftedPolyEndo M.chain (quadCasimir (p + q)) j v -
        (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • v =
      Matrix.toLin' ((Matrix.diagonal diagZ).map (Int.castRingHom ℂ)) v := by
  funext a
  have hlhs : (shiftedPolyEndo M.chain (quadCasimir (p + q)) j v -
      (MvPolynomial.eval M.infChar (quadCasimir (p + q))) • v) a = (diagZ a : ℂ) * v a := by
    simp only [Pi.sub_apply, shiftedPolyEndo_apply, Pi.smul_apply, smul_eq_mul, hval]
    rw [← sub_mul, hφ a]
  have hrhs : Matrix.toLin' ((Matrix.diagonal diagZ).map (Int.castRingHom ℂ)) v a =
      (diagZ a : ℂ) * v a := by
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
  exact hlhs.trans hrhs.symm
private def u11D0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r c =>
  if r.1 = 1 ∧ c.1 = 0 then 3 else if r.1 = 2 ∧ c.1 = 1 then 2
  else if r.1 = 3 ∧ c.1 = 2 then 1 else 0
private def u11H0 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun r c =>
  if r.1 = 0 ∧ c.1 = 1 then -2 else if r.1 = 1 ∧ c.1 = 2 then -4
  else if r.1 = 2 ∧ c.1 = 3 then -6 else 0
private def u21D0 : Matrix (Fin 3) (Fin 9) ℤ := Matrix.of fun r c =>
  if (r.1 = 1 ∧ c.1 = 0) ∨ (r.1 = 2 ∧ c.1 = 3) ∨ (r.1 = 2 ∧ c.1 = 7) then 1 else 0
private def u21D1 : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun r c =>
  if (r.1 = 4 ∧ c.1 = 0) ∨ (r.1 = 7 ∧ c.1 = 3) ∨ (r.1 = 8 ∧ c.1 = 6) then 1
  else if (r.1 = 2 ∧ c.1 = 0) ∨ (r.1 = 2 ∧ c.1 = 4) ∨ (r.1 = 3 ∧ c.1 = 3) ∨
      (r.1 = 4 ∧ c.1 = 4) ∨ (r.1 = 5 ∧ c.1 = 5) ∨ (r.1 = 5 ∧ c.1 = 7) then -1 else 0
private def u21D2 : Matrix (Fin 9) (Fin 3) ℤ := Matrix.of fun r c =>
  if (r.1 = 2 ∧ c.1 = 1) ∨ (r.1 = 7 ∧ c.1 = 0) then 1 else if r.1 = 5 ∧ c.1 = 0 then -1 else 0
private def u21H0 : Matrix (Fin 9) (Fin 3) ℤ := Matrix.of fun r c =>
  if r.1 = 0 ∧ c.1 = 1 then -2 else if r.1 = 3 ∧ c.1 = 2 then -4 else 0
private def u21H1 : Matrix (Fin 9) (Fin 9) ℤ := Matrix.of fun r c =>
  if r.1 = 5 ∧ c.1 = 5 then 4
  else if (r.1 = 0 ∧ c.1 = 2) ∨ (r.1 = 4 ∧ c.1 = 2) ∨ (r.1 = 4 ∧ c.1 = 4) then 2
  else if (r.1 = 0 ∧ c.1 = 4) ∨ (r.1 = 6 ∧ c.1 = 8) then -2
  else if r.1 = 3 ∧ c.1 = 7 then -4 else 0
private def u21H2 : Matrix (Fin 3) (Fin 9) ℤ := Matrix.of fun r c =>
  if r.1 = 0 ∧ c.1 = 7 then -4 else if r.1 = 1 ∧ c.1 = 2 then -2 else 0
/-- Closed ground verification that `u11SymComplex` is a valid equivariant chain complex with
non-constant weights and non-scalar differential entries `3, 2, 1`. -/
theorem u11SymComplex_valid :
    IsEquivariantComplex u11SymComplex ∧ u11SymComplex.chainDim 0 = 4 ∧
      u11SymComplex.diffMap 0 (Pi.single ⟨0, by decide⟩ 1) ⟨1, by decide⟩ = 3 ∧
      u11SymComplex.torusWeight 0 ⟨0, by decide⟩ ≠ u11SymComplex.torusWeight 1 ⟨3, by decide⟩ := by
  have hwt0 : ∀ (b : Fin (u11SymComplex.chainDim 1)) (a : Fin (u11SymComplex.chainDim 0)),
      u11D0 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ = 0 ∨
      ∀ i : Fin 2, u11SymComplex.torusWeight 0 a i = u11SymComplex.torusWeight 1 b i := by
    dsimp only [u11SymComplex, u11D0, Matrix.of_apply]
    decide
  have heq : IsEquivariantComplex u11SymComplex := by
    refine ⟨by decide, fun j hj => ?_, fun j => ?_, fun j b a hnz => ?_⟩
    · rcases j with _ | _ | k
      · omega
      · omega
      · rfl
    · rcases j with _ | k
      · exact LinearMap.comp_zero _
      · exact LinearMap.comp_zero _
    · rcases j with _ | k
      · exact funext ((hwt0 b a).resolve_left (fun hz => hnz (by
          change Matrix.toLin' (u11D0.map (Int.castRingHom ℂ))
            (Pi.single ⟨b.1, b.2⟩ 1) ⟨a.1, a.2⟩ = 0
          rw [int_mat_single_apply u11D0 ⟨b.1, b.2⟩ ⟨a.1, a.2⟩, hz, Int.cast_zero])))
      · exact False.elim (hnz rfl)
  refine ⟨heq, rfl, ?_, fun h => ?_⟩
  · change Matrix.toLin' (u11D0.map (Int.castRingHom ℂ)) (Pi.single 0 1) 1 = 3
    rw [int_mat_single_apply u11D0 0 1]
    have ha : u11D0 1 0 = 3 := by decide
    rw [ha]
    norm_num
  · have h0 := congrFun h 0
    have hl : u11SymComplex.torusWeight 0 ⟨0, by decide⟩ 0 = 3 := by decide
    have hr : u11SymComplex.torusWeight 1 ⟨3, by decide⟩ 0 = -1 := by decide
    omega
/-- Closed ground verification that `u11HarishChandra` satisfies `IsAdmissibleComplex` with exact
degree-`1` dimension `4` and quadratic Casimir eigenvalue `25/2`. -/
theorem u11HarishChandra_valid :
    IsAdmissibleComplex u11HarishChandra ∧ u11HarishChandra.chain.chainDim 1 = 4 ∧
      MvPolynomial.eval u11HarishChandra.infChar (quadCasimir 2) = (25 : ℂ) / 2 := by
  let u11ShiftZ (μ : Fin 2 → ℤ) : ℤ := ((2 * μ 0 + 1) ^ 2 + (2 * μ 1 - 1) ^ 2 - 50) / 4
  let u11Orb (μ : Fin 2 → ℤ) : Prop :=
    (∃ w : Equiv.Perm (Fin 2), ∀ i : Fin 2, 2 * μ i + doubleRhoVec 2 i = (![7, -1] : Fin 2 → ℤ)
      (w.symm i)) ∨ u11ShiftZ μ ≠ 0
  have hcas_val : MvPolynomial.eval u11HarishChandra.infChar (quadCasimir 2) = (25 : ℂ) / 2 := by
    rw [(isWeylPoly_quadCasimir 2 u11HarishChandra.infChar).2, Fin.sum_univ_two]
    norm_num [u11HarishChandra]
  have hm0 : u11D0 * u11H0 =
      Matrix.diagonal (fun a : Fin 4 => u11ShiftZ (u11SymComplex.torusWeight 0 a)) := by decide
  have hm1 : u11H0 * u11D0 =
      Matrix.diagonal (fun a : Fin 4 => u11ShiftZ (u11SymComplex.torusWeight 1 a)) := by decide
  have hd0 : ∀ a : Fin 4, ((2 * u11SymComplex.torusWeight 0 a 0 + 1) ^ 2 +
      (2 * u11SymComplex.torusWeight 0 a 1 - 1) ^ 2 - 50) =
      4 * u11ShiftZ (u11SymComplex.torusWeight 0 a) := by decide
  have hd1 : ∀ a : Fin 4, ((2 * u11SymComplex.torusWeight 1 a 0 + 1) ^ 2 +
      (2 * u11SymComplex.torusWeight 1 a 1 - 1) ^ 2 - 50) =
      4 * u11ShiftZ (u11SymComplex.torusWeight 1 a) := by decide
  have hshift_eq : ∀ (j : ℕ) (a : Fin (u11HarishChandra.chain.chainDim j)),
      MvPolynomial.eval ((fun i => (u11HarishChandra.chain.torusWeight j a i : ℂ)) + halfRhoVec 2)
        (quadCasimir 2) - (25 : ℂ) / 2 = (u11ShiftZ (u11HarishChandra.chain.torusWeight j a) : ℂ) :=
    fun j a => by
      have hdiv : ((2 * u11SymComplex.torusWeight j a 0 + 1) ^ 2 +
          (2 * u11SymComplex.torusWeight j a 1 - 1) ^ 2 - 50) =
          4 * u11ShiftZ (u11SymComplex.torusWeight j a) := by
        rcases j with _ | _ | k
        · exact hd0 a
        · exact hd1 a
        · exact nomatch a
      change MvPolynomial.eval ((fun i => (u11SymComplex.torusWeight j a i : ℂ)) + halfRhoVec 2)
          (quadCasimir 2) - (25 : ℂ) / 2 = (u11ShiftZ (u11SymComplex.torusWeight j a) : ℂ)
      rw [(isWeylPoly_quadCasimir 2 _).2, Fin.sum_univ_two]
      apply mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
      have hcast := congrArg (Int.cast : ℤ → ℂ) hdiv
      simp only [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_one,
        Int.cast_ofNat] at hcast
      have hr0 : halfRhoVec 2 0 = (2 : ℂ)⁻¹ := by norm_num [halfRhoVec, doubleRhoVec]
      have hr1 : halfRhoVec 2 1 = -(2 : ℂ)⁻¹ := by norm_num [halfRhoVec, doubleRhoVec]
      simp only [Pi.add_apply, hr0, hr1]
      linear_combination hcast
  have hg0 : ∀ a : Fin 4, u11Orb (u11SymComplex.torusWeight 0 a) := by decide
  have hg1 : ∀ a : Fin 4, u11Orb (u11SymComplex.torusWeight 1 a) := by decide
  have hadm : IsAdmissibleComplex u11HarishChandra := by
    apply admissible_of_casimir_gap u11HarishChandra (by decide) (by decide) u11SymComplex_valid.1
    · intro j v
      rcases j with _ | _ | k
      · rw [shifted_sub_eq_diag_int u11HarishChandra ((25 : ℂ) / 2) 0
          (fun a => u11ShiftZ (u11SymComplex.torusWeight 0 a)) hcas_val (hshift_eq 0) v]
        change _ = ((Matrix.toLin' (u11D0.map (Int.castRingHom ℂ))).comp
          (Matrix.toLin' (u11H0.map (Int.castRingHom ℂ)))) v
        rw [← Matrix.toLin'_mul, ← Matrix.map_mul, hm0]
        rfl
      · rw [shifted_sub_eq_diag_int u11HarishChandra ((25 : ℂ) / 2) 1
          (fun a => u11ShiftZ (u11SymComplex.torusWeight 1 a)) hcas_val (hshift_eq 1) v]
        change _ = ((0 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) +
          (Matrix.toLin' (u11H0.map (Int.castRingHom ℂ))).comp
            (Matrix.toLin' (u11D0.map (Int.castRingHom ℂ)))) v
        rw [zero_add, ← Matrix.toLin'_mul, ← Matrix.map_mul, hm1]
        rfl
      · exact funext (fun a => nomatch a)
    · intro j b
      have horb : u11Orb (u11SymComplex.torusWeight j b) := by
        rcases j with _ | _ | k
        · exact hg0 b
        · exact hg1 b
        · exact nomatch b
      rcases horb with ⟨w, hw⟩ | hne_int
      · left
        refine ⟨w, funext (fun i => ?_)⟩
        have htwo : (2 : ℂ) ≠ 0 := two_ne_zero
        apply mul_left_cancel₀ htwo
        have hwi := congrArg (Int.cast : ℤ → ℂ) (hw i)
        change 2 * ((u11SymComplex.torusWeight j b i : ℂ) + halfRhoVec 2 i) =
          2 * weylAct w u11HarishChandra.infChar i
        simp only [halfRhoVec_apply, weylAct_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          at hwi ⊢
        have h2r : 2 * ((2 : ℂ)⁻¹ * (doubleRhoVec 2 i : ℂ)) = (doubleRhoVec 2 i : ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ htwo, one_mul]
        rw [mul_add, h2r, hwi]
        generalize (w.symm i) = idx
        fin_cases idx
        · norm_num [u11HarishChandra]
        · norm_num [u11HarishChandra]
      · right
        rw [hcas_val]
        exact fun heq_c => hne_int (Int.cast_eq_zero.mp ((hshift_eq j b).symm.trans
          (sub_eq_zero.mpr heq_c)))
  exact ⟨hadm, rfl, hcas_val⟩
/-- Non-degenerate distinct entries `-2` and `-6` of `u11HarishChandra.casimirHomotopy`. -/
theorem u11HarishChandra_homotopy :
    u11HarishChandra.casimirHomotopy 0 (Pi.single ⟨1, by decide⟩ 1) ⟨0, by decide⟩ = -2 ∧
      u11HarishChandra.casimirHomotopy 0 (Pi.single ⟨3, by decide⟩ 1) ⟨2, by decide⟩ = -6 := by
  refine ⟨?_, ?_⟩
  · change Matrix.toLin' (u11H0.map (Int.castRingHom ℂ)) (Pi.single 1 1) 0 = -2
    rw [int_mat_single_apply u11H0 1 0]
    have hs1 : u11H0 0 1 = -2 := by decide
    rw [hs1]
    norm_num
  · change Matrix.toLin' (u11H0.map (Int.castRingHom ℂ)) (Pi.single 3 1) 2 = -6
    rw [int_mat_single_apply u11H0 3 2]
    have hs2 : u11H0 2 3 = -6 := by decide
    rw [hs2]
    norm_num
/-- Closed ground verification that `u21StdComplex` is an equivariant `U(2, 1)` chain complex of
dimensions `(3, 9, 9, 3)` with nontrivial Heisenberg differential `∂_1`. -/
theorem u21StdComplex_valid :
    IsEquivariantComplex u21StdComplex ∧ u21StdComplex.chainDim 1 = 9 ∧
      u21StdComplex.diffMap 1 (Pi.single ⟨3, by decide⟩ 1) ⟨3, by decide⟩ = -1 ∧
      u21StdComplex.torusWeight 0 ⟨0, by decide⟩ ≠ u21StdComplex.torusWeight 3 ⟨2, by decide⟩ := by
  have hd01 : u21D0 * u21D1 = 0 := by decide
  have hd12 : u21D1 * u21D2 = 0 := by decide
  have hwt0 : ∀ (b : Fin (u21StdComplex.chainDim 1)) (a : Fin (u21StdComplex.chainDim 0)),
      u21D0 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ = 0 ∨
      ∀ i : Fin 3, u21StdComplex.torusWeight 0 a i = u21StdComplex.torusWeight 1 b i := by
    dsimp only [u21StdComplex, u21D0, Matrix.of_apply]
    decide
  have hwt1 : ∀ (b : Fin (u21StdComplex.chainDim 2)) (a : Fin (u21StdComplex.chainDim 1)),
      u21D1 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ = 0 ∨
      ∀ i : Fin 3, u21StdComplex.torusWeight 1 a i = u21StdComplex.torusWeight 2 b i := by
    dsimp only [u21StdComplex, u21D1, Matrix.of_apply]
    decide
  have hwt2 : ∀ (b : Fin (u21StdComplex.chainDim 3)) (a : Fin (u21StdComplex.chainDim 2)),
      u21D2 ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ = 0 ∨
      ∀ i : Fin 3, u21StdComplex.torusWeight 2 a i = u21StdComplex.torusWeight 3 b i := by
    dsimp only [u21StdComplex, u21D2, Matrix.of_apply]
    decide
  have heq : IsEquivariantComplex u21StdComplex := by
    refine ⟨by decide, fun j hj => ?_, fun j => ?_, fun j b a hnz => ?_⟩
    · rcases j with _ | _ | _ | _ | k
      · omega
      · omega
      · omega
      · omega
      · rfl
    · rcases j with _ | _ | k
      · change (Matrix.toLin' (u21D0.map (Int.castRingHom ℂ))).comp
            (Matrix.toLin' (u21D1.map (Int.castRingHom ℂ))) = 0
        rw [← Matrix.toLin'_mul, ← Matrix.map_mul, hd01, Matrix.map_zero _ (map_zero _), map_zero]
      · change (Matrix.toLin' (u21D1.map (Int.castRingHom ℂ))).comp
            (Matrix.toLin' (u21D2.map (Int.castRingHom ℂ))) = 0
        rw [← Matrix.toLin'_mul, ← Matrix.map_mul, hd12, Matrix.map_zero _ (map_zero _), map_zero]
      · rcases k with _ | m
        · exact LinearMap.comp_zero _
        · exact LinearMap.comp_zero _
    · rcases j with _ | _ | _ | k
      · exact funext ((hwt0 b a).resolve_left (fun hz => hnz (by
          change Matrix.toLin' (u21D0.map (Int.castRingHom ℂ))
            (Pi.single ⟨b.1, b.2⟩ 1) ⟨a.1, a.2⟩ = 0
          rw [int_mat_single_apply u21D0 ⟨b.1, b.2⟩ ⟨a.1, a.2⟩, hz, Int.cast_zero])))
      · exact funext ((hwt1 b a).resolve_left (fun hz => hnz (by
          change Matrix.toLin' (u21D1.map (Int.castRingHom ℂ))
            (Pi.single ⟨b.1, b.2⟩ 1) ⟨a.1, a.2⟩ = 0
          rw [int_mat_single_apply u21D1 ⟨b.1, b.2⟩ ⟨a.1, a.2⟩, hz, Int.cast_zero])))
      · exact funext ((hwt2 b a).resolve_left (fun hz => hnz (by
          change Matrix.toLin' (u21D2.map (Int.castRingHom ℂ))
            (Pi.single ⟨b.1, b.2⟩ 1) ⟨a.1, a.2⟩ = 0
          rw [int_mat_single_apply u21D2 ⟨b.1, b.2⟩ ⟨a.1, a.2⟩, hz, Int.cast_zero])))
      · exact False.elim (hnz rfl)
  refine ⟨heq, rfl, ?_, ?_⟩
  · change Matrix.toLin' (u21D1.map (Int.castRingHom ℂ)) (Pi.single 3 1) 3 = -1
    rw [int_mat_single_apply u21D1 3 3]
    have hd_entry : u21D1 3 3 = -1 := by decide
    rw [hd_entry]
    norm_num
  · intro h
    have h0 := congrFun h 0
    have hl : u21StdComplex.torusWeight 0 ⟨0, by decide⟩ 0 = 1 := by decide
    have hr : u21StdComplex.torusWeight 3 ⟨2, by decide⟩ 0 = -2 := by decide
    omega
/-- Closed ground verification that `u21HarishChandra` satisfies `IsAdmissibleComplex` on `U(2, 1)`
with degree-`2` dimension `9` and Casimir eigenvalue `5`. -/
theorem u21HarishChandra_valid :
    IsAdmissibleComplex u21HarishChandra ∧ u21HarishChandra.chain.chainDim 2 = 9 ∧
      MvPolynomial.eval u21HarishChandra.infChar (quadCasimir 3) = 5 := by
  let u21ShiftZ (μ : Fin 3 → ℤ) : ℤ := (∑ i : Fin 3, (μ i + (1 - (i.1 : ℤ))) ^ 2) - 5
  let u21Orb (μ : Fin 3 → ℤ) : Prop :=
    (∃ w : Equiv.Perm (Fin 3), ∀ i : Fin 3, μ i + (1 - (i.1 : ℤ)) = (![2, 0, -1] : Fin 3 → ℤ)
      (w.symm i)) ∨ u21ShiftZ μ ≠ 0
  have hcas_val : MvPolynomial.eval u21HarishChandra.infChar (quadCasimir 3) = 5 := by
    rw [(isWeylPoly_quadCasimir 3 u21HarishChandra.infChar).2, Fin.sum_univ_three]
    norm_num [u21HarishChandra]
  have hrho3 : ∀ i : Fin 3, halfRhoVec 3 i = ((1 - (i.1 : ℤ) : ℤ) : ℂ) := fun i => by
    fin_cases i
    · norm_num [halfRhoVec, doubleRhoVec]
    · norm_num [halfRhoVec, doubleRhoVec]
    · norm_num [halfRhoVec, doubleRhoVec]
  have hshift_eq : ∀ (j : ℕ) (a : Fin (u21HarishChandra.chain.chainDim j)),
      MvPolynomial.eval ((fun i => (u21HarishChandra.chain.torusWeight j a i : ℂ)) + halfRhoVec 3)
        (quadCasimir 3) - 5 = (u21ShiftZ (u21HarishChandra.chain.torusWeight j a) : ℂ) :=
    fun j a => by
      change MvPolynomial.eval ((fun i => (u21StdComplex.torusWeight j a i : ℂ)) + halfRhoVec 3)
          (quadCasimir 3) - 5 = (u21ShiftZ (u21StdComplex.torusWeight j a) : ℂ)
      rw [(isWeylPoly_quadCasimir 3 _).2]
      simp only [u21ShiftZ, Pi.add_apply, hrho3, Int.cast_sub, Int.cast_sum, Int.cast_pow,
        Int.cast_add, Int.cast_ofNat]
  have hm0 : u21D0 * u21H0 =
      Matrix.diagonal (fun a : Fin 3 => u21ShiftZ (u21StdComplex.torusWeight 0 a)) := by decide
  have hm1 : u21D1 * u21H1 + u21H0 * u21D0 =
      Matrix.diagonal (fun a : Fin 9 => u21ShiftZ (u21StdComplex.torusWeight 1 a)) := by decide
  have hm2 : u21D2 * u21H2 + u21H1 * u21D1 =
      Matrix.diagonal (fun a : Fin 9 => u21ShiftZ (u21StdComplex.torusWeight 2 a)) := by decide
  have hm3 : u21H2 * u21D2 =
      Matrix.diagonal (fun a : Fin 3 => u21ShiftZ (u21StdComplex.torusWeight 3 a)) := by decide
  have hg0 : ∀ a : Fin 3, u21Orb (u21StdComplex.torusWeight 0 a) := by decide
  have hg1 : ∀ a : Fin 9, u21Orb (u21StdComplex.torusWeight 1 a) := by decide
  have hg2 : ∀ a : Fin 9, u21Orb (u21StdComplex.torusWeight 2 a) := by decide
  have hg3 : ∀ a : Fin 3, u21Orb (u21StdComplex.torusWeight 3 a) := by decide
  have hadm : IsAdmissibleComplex u21HarishChandra := by
    let diagL (m : ℕ) (f : Fin m → ℤ) :=
      Matrix.toLin' ((Matrix.diagonal f).map (Int.castRingHom ℂ))
    let mL {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℤ) := Matrix.toLin' (M.map (Int.castRingHom ℂ))
    apply admissible_of_casimir_gap u21HarishChandra (by decide) (by decide) u21StdComplex_valid.1
    · intro j v
      rcases j with _ | _ | _ | _ | k
      · rw [shifted_sub_eq_diag_int u21HarishChandra 5 0
          (fun a => u21ShiftZ (u21HarishChandra.chain.torusWeight 0 a)) hcas_val (hshift_eq 0) v]
        change diagL 3 (fun a => u21ShiftZ (u21StdComplex.torusWeight 0 a)) v =
          ((mL u21D0).comp (mL u21H0)) v
        rw [← Matrix.toLin'_mul, ← Matrix.map_mul, hm0]
      · rw [shifted_sub_eq_diag_int u21HarishChandra 5 1
          (fun a => u21ShiftZ (u21HarishChandra.chain.torusWeight 1 a)) hcas_val (hshift_eq 1) v]
        change diagL 9 (fun a => u21ShiftZ (u21StdComplex.torusWeight 1 a)) v =
          ((mL u21D1).comp (mL u21H1) + (mL u21H0).comp (mL u21D0)) v
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add Matrix.toLin',
          ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _) _ _, hm1]
      · rw [shifted_sub_eq_diag_int u21HarishChandra 5 2
          (fun a => u21ShiftZ (u21HarishChandra.chain.torusWeight 2 a)) hcas_val (hshift_eq 2) v]
        change diagL 9 (fun a => u21ShiftZ (u21StdComplex.torusWeight 2 a)) v =
          ((mL u21D2).comp (mL u21H2) + (mL u21H1).comp (mL u21D1)) v
        rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← map_add Matrix.toLin',
          ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add _) _ _, hm2]
      · rw [shifted_sub_eq_diag_int u21HarishChandra 5 3
          (fun a => u21ShiftZ (u21HarishChandra.chain.torusWeight 3 a)) hcas_val (hshift_eq 3) v]
        change diagL 3 (fun a => u21ShiftZ (u21StdComplex.torusWeight 3 a)) v =
          ((0 : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) + (mL u21H2).comp (mL u21D2)) v
        rw [zero_add, ← Matrix.toLin'_mul, ← Matrix.map_mul, hm3]
      · exact funext (fun a => nomatch a)
    · intro j b
      have horb : u21Orb (u21StdComplex.torusWeight j b) := by
        rcases j with _ | _ | _ | _ | k
        · exact hg0 b
        · exact hg1 b
        · exact hg2 b
        · exact hg3 b
        · exact nomatch b
      rcases horb with ⟨w, hw⟩ | hne_int
      · left
        refine ⟨w, funext (fun i => ?_)⟩
        change (u21StdComplex.torusWeight j b i : ℂ) + halfRhoVec 3 i =
          weylAct w u21HarishChandra.infChar i
        rw [hrho3 i, weylAct_apply]
        have hwi := congrArg (Int.cast : ℤ → ℂ) (hw i)
        simp only [Int.cast_add] at hwi
        rw [hwi]
        generalize (w.symm i) = idx
        fin_cases idx
        · norm_num [u21HarishChandra]
        · norm_num [u21HarishChandra]
        · norm_num [u21HarishChandra]
      · right
        rw [hcas_val]
        exact fun heq_c => hne_int (Int.cast_eq_zero.mp ((hshift_eq j b).symm.trans
          (sub_eq_zero.mpr heq_c)))
  exact ⟨hadm, rfl, hcas_val⟩
/-- Non-degenerate entries `4` and `-4` of `u21HarishChandra.casimirHomotopy` in degrees `1, 2`. -/
theorem u21HarishChandra_homotopy :
    u21HarishChandra.casimirHomotopy 1 (Pi.single ⟨5, by decide⟩ 1) ⟨5, by decide⟩ = 4 ∧
      u21HarishChandra.casimirHomotopy 2 (Pi.single ⟨7, by decide⟩ 1) ⟨0, by decide⟩ = -4 := by
  refine ⟨?_, ?_⟩
  · change Matrix.toLin' (u21H1.map (Int.castRingHom ℂ)) (Pi.single 5 1) 5 = 4
    rw [int_mat_single_apply u21H1 5 5]
    have hh1 : u21H1 5 5 = 4 := by decide
    rw [hh1]
    norm_num
  · change Matrix.toLin' (u21H2.map (Int.castRingHom ℂ)) (Pi.single 7 1) 0 = -4
    rw [int_mat_single_apply u21H2 7 0]
    have hh2 : u21H2 0 7 = -4 := by decide
    rw [hh2]
    norm_num
/-- Combined admissibility witness for `u11HarishChandra` and `u21HarishChandra`. -/
theorem isAdmissible_u11_and_u21 :
    IsAdmissibleComplex u11HarishChandra ∧ IsAdmissibleComplex u21HarishChandra :=
  ⟨u11HarishChandra_valid.1, u21HarishChandra_valid.1⟩
/-- Sharpness of both the Harish-Chandra `ρ`-shift and `W`-invariance in Casselman-Osborne:
without adding `halfRhoVec 2`, the highest homology weight `(3, 0)` of `u11SymComplex` misses the
entire Weyl orbit `W · Λ`, and the non-`W`-invariant coordinate polynomial `X_0` separates the
two `H_•`-contributing shifted weights `(7/2, -1/2)` and `(-1/2, 7/2)`. -/
theorem casselman_osborne_sharpness :
    (∀ w : Equiv.Perm (Fin 2),
      (fun i => (u11SymComplex.torusWeight 0 ⟨0, by decide⟩ i : ℂ)) ≠
        weylAct w u11HarishChandra.infChar) ∧
      ¬ IsWeylPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ∧
      MvPolynomial.eval
          ((fun i => (u11SymComplex.torusWeight 1 ⟨3, by decide⟩ i : ℂ)) + halfRhoVec 2)
          (MvPolynomial.X 0) ≠
        MvPolynomial.eval u11HarishChandra.infChar (MvPolynomial.X 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w h
    have h0 : (u11SymComplex.torusWeight 0 ⟨0, by decide⟩ 0 : ℂ) =
        u11HarishChandra.infChar (w.symm 0) := congrFun h 0
    have hw0 : u11SymComplex.torusWeight 0 ⟨0, by decide⟩ 0 = 3 := by decide
    rw [hw0] at h0
    generalize (w.symm 0) = idx at h0
    fin_cases idx
    · norm_num [u11HarishChandra] at h0
    · norm_num [u11HarishChandra] at h0
  · intro hinv
    have h := hinv (Equiv.swap 0 1)
    have hev := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) h
    norm_num [MvPolynomial.rename_X] at hev
  · have hw1 : u11SymComplex.torusWeight 1 ⟨3, by decide⟩ 0 = -1 := by decide
    simp only [MvPolynomial.eval_X, Pi.add_apply, hw1]
    norm_num [u11HarishChandra, halfRhoVec, doubleRhoVec]

end RepresentationTheory.RealReductive.NilpotentLieHomology

end
