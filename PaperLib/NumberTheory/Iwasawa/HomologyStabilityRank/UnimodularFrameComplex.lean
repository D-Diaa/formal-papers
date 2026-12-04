/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Van der Kallen's Unimodular Frame Complex and Bass Stable Rank

Under standard Lean axioms, this module develops van der Kallen's unimodular frame complex
`U_k(R^N)` over commutative rings of bounded Bass stable rank `sr(R) ≤ d`, proves Bass's theorem
`sr(𝒪_F) ≤ 2` for Dedekind domains, establishes transitive `GL_N(R)`-action with affine block
stabilizer isomorphism `Stab_{GL_N(R)}(e_0, …, e_k) ≃* [[I_{k+1}, *], [0, GL_{N-k-1}(R)]]`, builds
the `GL_N(R)`-equivariant differentials `∂_k` (`∂_k ∘ ∂_{k+1} = 0`), and proves reduced acyclicity
from cone contractions with explicit degree-`0` contraction at `N = 3`.

## Main definitions

* `IsUnimodularVec`, `HasStableRankLe`: unimodular vectors and Bass stable rank `sr(R) ≤ d`.
* `PartialFrame`, `IsUnimodularFrame`, `UnimodularFrame`: partial and unimodular `(k + 1)`-frames.
* `AffineBlockElem`, `affineBlockToGL`, `stabEquivAffine`: affine block stabilizer isomorphism.
* `unimodularFace`, `FrameChainGroup`, `frameBoundary`, `frameAugment`: simplicial chain complex.
* `vdkThreshold`, `dedekindBound`, `FrameContraction`, `IsFrameAcyclic`: van der Kallen's bound.

## Main results

* `dedekind_sr_le_two`: Bass's theorem `sr(R) ≤ 2` for every Dedekind domain `R`.
* `gl_trans_frame`, `orbitStabEquiv`: transitivity of `GL_N(R)` on `U_k(R^N)` and coset bijection.
* `boundary_comp_zero`, `augment_comp_zero`, `boundary_equivar`: chain and `GL_N`-equivariance laws.
* `acyclic_of_cone`, `dedekind_acyclic0`, `int3_ground_check`: cone acyclicity and `ℤ^3` check.

## References

* H. Bass (1964), *K-theory and stable algebra*, Publ. Math. IHÉS **22**, pp. 5--60.
* H. Maazen (1979), *Homology stability for the general linear group*, PhD Thesis, Utrecht.
* W. van der Kallen (1980), *Homology stability for linear groups*, Invent. Math. **60**, 269--295.
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.HomologyStabilityRank.UnimodularFrameComplex

open scoped BigOperators Matrix

universe u

/-! ### 1. Unimodular Vectors and Bass Stable Rank `sr(R) ≤ d` -/

private theorem gl_val_congr {n : Type*} [DecidableEq n] [Fintype n] {R : Type u} [CommRing R]
    {g₁ g₂ : Matrix.GeneralLinearGroup n R} (h : g₁ = g₂) (i j : n) :
    g₁.val i j = g₂.val i j := h ▸ rfl

/-- A vector `v : Fin N → R` is unimodular if its entries admit an `R`-combination equal to `1`. -/
@[expose] def IsUnimodularVec {R : Type u} [CommRing R] {N : ℕ} (v : Fin N → R) : Prop :=
  ∃ c : Fin N → R, ∑ j : Fin N, c j * v j = 1

/-- Standard `i`-th basis column vector `e_i` in `R^N`. -/
@[expose] def stdBasisVec (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) : Fin N → R :=
  fun j => if j = i then 1 else 0

@[simp] theorem stdBasisVec_self (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) :
    stdBasisVec R N i i = 1 := by simp [stdBasisVec]

theorem stdBasisVec_ne (R : Type u) [CommRing R] (N : ℕ) {i j : Fin N} (h : j ≠ i) :
    stdBasisVec R N i j = 0 := by simp [stdBasisVec, h]

/-- Matrix-vector product of `M` against the `j`-th standard basis vector extracts column `j`. -/
@[simp]
theorem mulVec_stdBasis {R : Type u} [CommRing R] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) R) (j a : Fin N) :
    M.mulVec (stdBasisVec R N j) a = M a j := by
  change (∑ x : Fin N, M a x * stdBasisVec R N j x) = M a j
  rw [Finset.sum_eq_single j (fun x _ hxj => by simp [stdBasisVec, hxj])
    (fun hj => False.elim (hj (Finset.mem_univ j)))]
  simp [stdBasisVec]

/-- Every standard basis vector `e_i ∈ R^N` is unimodular. -/
theorem unimod_stdBasis (R : Type u) [CommRing R] (N : ℕ) (i : Fin N) :
    IsUnimodularVec (stdBasisVec R N i) := by
  refine ⟨stdBasisVec R N i, ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [stdBasisVec, hji])
    (fun hi => False.elim (hi (Finset.mem_univ i)))]
  simp [stdBasisVec]

/-- Equivalence between `IsUnimodularVec v` and `Ideal.span (Set.range v) = ⊤`. -/
theorem unimod_iff_span {R : Type u} [CommRing R] {N : ℕ} (v : Fin N → R) :
    IsUnimodularVec v ↔ Ideal.span (Set.range v) = ⊤ :=
  ⟨fun ⟨c, hc⟩ => Ideal.eq_top_iff_one _ |>.mpr <| hc ▸
      Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ (c j) (Ideal.subset_span ⟨j, rfl⟩),
   fun htop =>
    let ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp ((Ideal.eq_top_iff_one _).mp htop)
    ⟨fun j => c j, by simpa [Finsupp.sum_fintype, smul_eq_mul] using hc⟩⟩

/-- Left multiplication by `g ∈ GL_N(R)` preserves unimodularity of column vectors. -/
theorem unimod_mulVec_gl {R : Type u} [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) {v : Fin N → R} (hv : IsUnimodularVec v) :
    IsUnimodularVec (g.val.mulVec v) :=
  let ⟨c, hc⟩ := hv
  ⟨g.inv.transpose.mulVec c, show dotProduct (g.inv.transpose.mulVec c) (g.val.mulVec v) = 1 by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.vecMul_vecMul, g.inv_val,
      Matrix.vecMul_one]
    exact hc⟩

/-- Bass stable rank inequality `sr(R) ≤ d`: `1 ≤ d` and every unimodular `(d + 1)`-tuple in
`R^(d+1)` can be shortened by adding multiples of the last coordinate to obtain a unimodular
`d`-tuple in `R^d`. -/
@[expose] def HasStableRankLe (R : Type u) [CommRing R] (d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ u : Fin (d + 1) → R, IsUnimodularVec u →
    ∃ t : Fin d → R, IsUnimodularVec (fun j : Fin d => u j.castSucc + t j * u (Fin.last d))

private theorem hasStableRankLe_succ {R : Type u} [CommRing R] {d : ℕ}
    (hd : HasStableRankLe R d) : HasStableRankLe R (d + 1) := by
  refine ⟨by omega, fun u ⟨c, hc⟩ => ?_⟩
  let u' : Fin (d + 1) → R := fun j =>
    if hj : j.1 < d then u ⟨j.1, by omega⟩
    else c ⟨d, by omega⟩ * u ⟨d, by omega⟩ + c (Fin.last (d + 1)) * u (Fin.last (d + 1))
  have hu' : IsUnimodularVec u' := by
    refine ⟨fun j => if j.1 < d then c ⟨j.1, by omega⟩ else 1, ?_⟩
    have hsplit : (∑ j : Fin (d + 2), c j * u j) =
        (∑ j : Fin d, c ⟨j.1, by omega⟩ * u ⟨j.1, by omega⟩) +
          (c ⟨d, by omega⟩ * u ⟨d, by omega⟩ +
            c (Fin.last (d + 1)) * u (Fin.last (d + 1))) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_mk, Fin.last, add_assoc]
      rfl
    rw [Fin.sum_univ_castSucc]
    have hsum_eq :
        (∑ i : Fin d,
          (if (i.castSucc).1 < d then c ⟨(i.castSucc).1, by omega⟩ else 1) * u' i.castSucc) =
        ∑ i : Fin d, c ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [u', Fin.val_castSucc, i.2, ↓reduceDIte, ↓reduceIte]
    have hlast :
        (if (Fin.last d).1 < d then c ⟨(Fin.last d).1, by omega⟩ else 1) * u' (Fin.last d) =
        c ⟨d, by omega⟩ * u ⟨d, by omega⟩ +
          c (Fin.last (d + 1)) * u (Fin.last (d + 1)) := by
      simp only [u', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte, one_mul]
    rw [hsum_eq, hlast, ← hsplit]
    exact hc
  rcases hd.2 u' hu' with ⟨s, a, ha⟩
  let t : Fin (d + 1) → R := fun j =>
    if hj : j.1 < d then s ⟨j.1, hj⟩ * c (Fin.last (d + 1)) else 0
  let b : Fin (d + 1) → R := fun j =>
    if hj : j.1 < d then a ⟨j.1, hj⟩ else ∑ i : Fin d, a i * s i * c ⟨d, by omega⟩
  refine ⟨t, b, ?_⟩
  rw [Fin.sum_univ_castSucc]
  have hfirst :
      (∑ i : Fin d, b i.castSucc *
        (u i.castSucc.castSucc + t i.castSucc * u (Fin.last (d + 1)))) =
      ∑ i : Fin d, a i *
        (u ⟨i.1, by omega⟩ + s i * c (Fin.last (d + 1)) * u (Fin.last (d + 1))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [b, t, Fin.val_castSucc, i.2, ↓reduceDIte]
    rfl
  have hsecond :
      b (Fin.last d) *
        (u (Fin.last d).castSucc + t (Fin.last d) * u (Fin.last (d + 1))) =
      (∑ i : Fin d, a i * s i * c ⟨d, by omega⟩) * u ⟨d, by omega⟩ := by
    simp only [b, t, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, zero_mul, add_zero]
    rfl
  rw [hfirst, hsecond, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hpoint :
      (∑ x : Fin d,
        (a x * (u ⟨x.1, by omega⟩ + s x * c (Fin.last (d + 1)) * u (Fin.last (d + 1))) +
          a x * s x * c ⟨d, by omega⟩ * u ⟨d, by omega⟩)) =
      ∑ x : Fin d, a x * (u' x.castSucc + s x * u' (Fin.last d)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hu'x : u' x.castSucc = u ⟨x.1, by omega⟩ := by
      simp only [u', Fin.val_castSucc, x.2, ↓reduceDIte]
    have hu'last : u' (Fin.last d) =
        c ⟨d, by omega⟩ * u ⟨d, by omega⟩ + c (Fin.last (d + 1)) * u (Fin.last (d + 1)) := by
      simp only [u', Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
    rw [hu'x, hu'last]
    ring
  rw [hpoint]
  exact ha

/-- Monotonicity of Bass stable rank: if `sr(R) ≤ d` and `d ≤ d'`, then `sr(R) ≤ d'`. -/
theorem stableRankLe_mono {R : Type u} [CommRing R] {d d' : ℕ}
    (hd : HasStableRankLe R d) (hle : d ≤ d') : HasStableRankLe R d' := by
  induction hle with
  | refl => exact hd
  | step _ ih => exact hasStableRankLe_succ ih

/-- Every field `K` has Bass stable rank `sr(K) ≤ 1`. -/
theorem field_sr_le_one (K : Type u) [Field K] : HasStableRankLe K 1 := by
  refine ⟨le_rfl, fun u ⟨c, hc⟩ => ?_⟩
  by_cases hu0 : u 0 = 0
  · have hu1 : u 1 ≠ 0 := fun h10 => by simp [Fin.sum_univ_two, hu0, h10] at hc
    exact ⟨fun _ => 1, fun _ => (u 1)⁻¹, by
      simpa [Fin.sum_univ_one, hu0] using inv_mul_cancel₀ hu1⟩
  · exact ⟨fun _ => 0, fun _ => (u 0)⁻¹, by
      simpa [Fin.sum_univ_one] using inv_mul_cancel₀ hu0⟩

private theorem ideal_prod_le_of_mem {R : Type u} [CommRing R] {S : Finset (Ideal R)}
    {P : Ideal R} (hP : P ∈ S) : (∏ Q ∈ S, Q) ≤ P := by
  classical
  rw [← Finset.insert_erase hP, Finset.prod_insert (Finset.notMem_erase P S), mul_comm]
  exact Ideal.mul_le_right

/-- **Bass's Stable Rank Theorem for Dedekind Domains**: every Dedekind domain `R` (in particular,
the ring of integers `𝒪_F` of any number field) satisfies `sr(R) ≤ 2`. -/
theorem dedekind_sr_le_two (R : Type u) [CommRing R] [IsDedekindDomain R] :
    HasStableRankLe R 2 := by
  classical
  refine ⟨by omega, fun u ⟨c, hc⟩ => ?_⟩
  have hc3 : c 0 * u 0 + c 1 * u 1 + c 2 * u 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hc
  by_cases hu0 : u 0 = 0
  · refine ⟨![1, 0], ![c 2, c 1], ?_⟩
    rw [Fin.sum_univ_two]
    change c 2 * (u 0 + 1 * u 2) + c 1 * (u 1 + 0 * u 2) = 1
    rw [hu0] at hc3 ⊢
    linear_combination hc3
  · by_cases hu2 : u 2 = 0
    · refine ⟨![0, 0], ![c 0, c 1], ?_⟩
      rw [Fin.sum_univ_two]
      change c 0 * (u 0 + 0 * u 2) + c 1 * (u 1 + 0 * u 2) = 1
      rw [hu2] at hc3 ⊢
      linear_combination hc3
    · let I : Ideal R := Ideal.span {u 0}
      have hI_ne_bot : I ≠ ⊥ := fun hbot =>
        hu0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
      let S : Finset (Ideal R) := (UniqueFactorizationMonoid.factors I).toFinset
      have hS_max : ∀ P ∈ S, P.IsMaximal := fun P hP =>
        let hpr := UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp hP)
        (Ideal.isPrime_of_prime hpr).isMaximal hpr.ne_zero
      let A : Finset (Ideal R) := S.filter (fun P => u 1 ∉ P)
      let B : Finset (Ideal R) := S.filter (fun P => u 1 ∈ P)
      have hcop : IsCoprime (∏ P ∈ A, P) (∏ Q ∈ B, Q) := by
        refine IsCoprime.prod_left fun P hP => IsCoprime.prod_right fun Q hQ => ?_
        have hPS := (Finset.mem_filter.mp hP).1
        have hP1 := (Finset.mem_filter.mp hP).2
        have hQS := (Finset.mem_filter.mp hQ).1
        have hQ1 := (Finset.mem_filter.mp hQ).2
        exact Ideal.isCoprime_iff_codisjoint.mpr (codisjoint_iff.mpr
          ((hS_max P hPS).coprime_of_ne (hS_max Q hQS) (fun heq => hP1 (heq ▸ hQ1))))
      have hsup : (∏ P ∈ A, P) ⊔ (∏ Q ∈ B, Q) = ⊤ :=
        codisjoint_iff.mp (Ideal.isCoprime_iff_codisjoint.mp hcop)
      have hone_mem : (1 : R) ∈ (∏ P ∈ A, P) ⊔ (∏ Q ∈ B, Q) := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hone_mem with ⟨t₁, ht₁, s, hs, hts⟩
      refine ⟨![0, t₁], ?_⟩
      rw [unimod_iff_span]
      by_contra hne_top
      obtain ⟨M, hM_max, hle_M⟩ := Ideal.exists_le_maximal _ hne_top
      have hu0_M : u 0 ∈ M := by
        have h0 : (fun j : Fin 2 => u j.castSucc + (![0, t₁] : Fin 2 → R) j * u 2) 0 = u 0 := by
          simp
        exact h0 ▸ hle_M (Ideal.subset_span ⟨0, rfl⟩)
      have hv1_M : u 1 + t₁ * u 2 ∈ M := by
        have h1 : (fun j : Fin 2 => u j.castSucc + (![0, t₁] : Fin 2 → R) j * u 2) 1 =
            u 1 + t₁ * u 2 := by simp
        exact h1 ▸ hle_M (Ideal.subset_span ⟨1, rfl⟩)
      have hI_le_M : I ≤ M := (Ideal.span_singleton_le_iff_mem M).mpr hu0_M
      rcases UniqueFactorizationMonoid.factors_prod hI_ne_bot with ⟨u_assoc, hu_assoc⟩
      have hprod_le_I : (UniqueFactorizationMonoid.factors I).prod ≤ I := by
        have hmul : (UniqueFactorizationMonoid.factors I).prod = I * ↑(u_assoc⁻¹) := by
          calc (UniqueFactorizationMonoid.factors I).prod
              = (UniqueFactorizationMonoid.factors I).prod * (↑u_assoc * ↑(u_assoc⁻¹)) := by
                rw [Units.mul_inv, mul_one]
            _ = I * ↑(u_assoc⁻¹) := by rw [← mul_assoc, hu_assoc]
        rw [hmul, mul_comm]
        exact Ideal.mul_le_right
      rcases (hM_max.isPrime.multiset_prod_le).mp (hprod_le_I.trans hI_le_M) with
        ⟨P, hP_fac, hPM⟩
      have hPS : P ∈ S := Multiset.mem_toFinset.mpr hP_fac
      have hPM_eq : P = M := (hS_max P hPS).eq_of_le hM_max.ne_top hPM
      subst hPM_eq
      by_cases hu1_P : u 1 ∈ P
      · have hs_P : s ∈ P := ideal_prod_le_of_mem (Finset.mem_filter.mpr ⟨hPS, hu1_P⟩) hs
        have ht1u2_P : t₁ * u 2 ∈ P := by simpa using P.sub_mem hv1_M hu1_P
        have hu2_P : u 2 ∈ P := by
          have hadd := P.add_mem ht1u2_P (P.mul_mem_right (u 2) hs_P)
          rwa [← add_mul, hts, one_mul] at hadd
        have h1_P : (1 : R) ∈ P := by
          rw [← hc3]
          exact P.add_mem (P.add_mem (P.mul_mem_left (c 0) hu0_M)
            (P.mul_mem_left (c 1) hu1_P)) (P.mul_mem_left (c 2) hu2_P)
        exact hM_max.ne_top (Ideal.eq_top_of_isUnit_mem P h1_P isUnit_one)
      · have ht1_P : t₁ ∈ P := ideal_prod_le_of_mem (Finset.mem_filter.mpr ⟨hPS, hu1_P⟩) ht₁
        have hu1_in : u 1 ∈ P := by simpa using P.sub_mem hv1_M (P.mul_mem_right (u 2) ht1_P)
        exact hu1_P hu1_in

/-- Ground specialization: the ring of rational integers `ℤ` satisfies `sr(ℤ) ≤ 2`. -/
theorem int_sr_le_two : HasStableRankLe ℤ 2 :=
  dedekind_sr_le_two ℤ

/-! ### 2. Partial Frames, Transitive `GL_N(R)` Action, and Unimodular Frames `U_k(R^N)` -/

/-- A `(k + 1)`-tuple of column vectors in `R^N` (a raw `k`-simplex before imposing
unimodularity). -/
@[ext] structure PartialFrame (R : Type u) (N k : ℕ) where
  /-- The `j`-th column vector `cols j : Fin N → R` (`j ∈ Fin (k + 1)`). -/
  cols : Fin (k + 1) → Fin N → R

/-- Standard `(k + 1)`-frame `(e_0, …, e_k)` in `R^N` when `k + 1 ≤ N`. -/
@[expose] def stdPartialFrame (R : Type u) [CommRing R] (N k : ℕ) (hk : k + 1 ≤ N) :
    PartialFrame R N k where
  cols j := stdBasisVec R N ⟨j.1, by omega⟩

/-- Columnwise left action of `GL_N(R)` on `PartialFrame R N k`. -/
@[expose] def actPartialFrame {R : Type u} [CommRing R] {N k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (F : PartialFrame R N k) :
    PartialFrame R N k where
  cols j := g.val.mulVec (F.cols j)

@[simp]
theorem actPartialFrame_cols {R : Type u} [CommRing R] {N k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (F : PartialFrame R N k) (j : Fin (k + 1)) :
    (actPartialFrame g F).cols j = g.val.mulVec (F.cols j) :=
  rfl

/-- Canonical `MulAction` of `GL_N(R)` on `PartialFrame R N k`. -/
instance instMulActionGLPartialFrame (R : Type u) [CommRing R] (N k : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin N) R) (PartialFrame R N k) where
  smul := actPartialFrame
  one_smul F := by
    ext j a
    change ((1 : Matrix (Fin N) (Fin N) R).mulVec (F.cols j)) a = F.cols j a
    rw [Matrix.one_mulVec]
  mul_smul g₁ g₂ F := by
    ext j a
    change ((g₁.val * g₂.val).mulVec (F.cols j)) a =
      (g₁.val.mulVec (g₂.val.mulVec (F.cols j))) a
    rw [Matrix.mulVec_mulVec]

/-- Permutation matrix in `GL_N(R)` associated to `σ ∈ Equiv.Perm (Fin N)`, mapping `e_b ↦ e_{σ b}`.
-/
@[expose] def permGL (R : Type u) [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    Matrix.GeneralLinearGroup (Fin N) R where
  val := Matrix.of fun a b => if a = σ b then 1 else 0
  inv := Matrix.of fun a b => if a = σ.symm b then 1 else 0
  val_inv := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ.symm c) (fun b _ hne => by simp [hne])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp
  inv_val := by
    ext a c
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ c) (fun b _ hne => by simp [hne])
      (fun h => False.elim (h (Finset.mem_univ _)))]
    simp

@[simp]
theorem permGL_mulVec (R : Type u) [CommRing R] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (v : Fin N → R) (a : Fin N) :
    (permGL R σ).val.mulVec v a = v (σ.symm a) := by
  change (∑ b : Fin N, (if a = σ b then (1 : R) else 0) * v b) = v (σ.symm a)
  rw [Finset.sum_eq_single (σ.symm a)]
  · simp
  · intro b _ hne
    have hne' : a ≠ σ b := fun h => hne (by rw [h, Equiv.symm_apply_apply])
    simp [hne']
  · exact fun h => False.elim (h (Finset.mem_univ _))

@[simp]
theorem permGL_mulVec_stdBasis (R : Type u) [CommRing R] {N : ℕ}
    (σ : Equiv.Perm (Fin N)) (b : Fin N) :
    (permGL R σ).val.mulVec (stdBasisVec R N b) = stdBasisVec R N (σ b) := by
  ext a
  rw [mulVec_stdBasis]
  rfl

/-- A partial frame `F : PartialFrame R N k` is unimodular (`F ∈ U_k(R^N)`) if `k + 1 ≤ N` and its
columns lie in the `GL_N(R)`-orbit of `(e_0, …, e_k)`. -/
@[expose] def IsUnimodularFrame {R : Type u} [CommRing R] {N k : ℕ}
    (F : PartialFrame R N k) : Prop :=
  ∃ (hk : k + 1 ≤ N) (g : Matrix.GeneralLinearGroup (Fin N) R),
    g • stdPartialFrame R N k hk = F

theorem unimodFrame_std (R : Type u) [CommRing R] (N k : ℕ) (hk : k + 1 ≤ N) :
    IsUnimodularFrame (stdPartialFrame R N k hk) :=
  ⟨hk, 1, one_smul _ _⟩

theorem unimodFrame_smul {R : Type u} [CommRing R] {N k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) {F : PartialFrame R N k}
    (hF : IsUnimodularFrame F) : IsUnimodularFrame (g • F) := by
  rcases hF with ⟨hk, h, rfl⟩
  exact ⟨hk, g * h, mul_smul g h _⟩

theorem col_unimod_frame {R : Type u} [CommRing R] {N k : ℕ}
    {F : PartialFrame R N k} (hF : IsUnimodularFrame F) (j : Fin (k + 1)) :
    IsUnimodularVec (F.cols j) := by
  rcases hF with ⟨hk, g, rfl⟩
  exact unimod_mulVec_gl g (unimod_stdBasis R N ⟨j.1, by omega⟩)

/-- Type `U_k(R^N)` of unimodular `(k + 1)`-frames in `R^N`. -/
@[expose] def UnimodularFrame (R : Type u) [CommRing R] (N k : ℕ) : Type u :=
  {F : PartialFrame R N k // IsUnimodularFrame F}

/-- Standard unimodular `(k + 1)`-frame `(e_0, …, e_k) ∈ U_k(R^N)` when `k + 1 ≤ N`. -/
@[expose] def stdUnimodularFrame (R : Type u) [CommRing R] (N k : ℕ) (hk : k + 1 ≤ N) :
    UnimodularFrame R N k :=
  ⟨stdPartialFrame R N k hk, unimodFrame_std R N k hk⟩

/-- Canonical `GL_N(R)`-action on `UnimodularFrame R N k`. -/
instance instMulActionGLUnimodularFrame (R : Type u) [CommRing R] (N k : ℕ) :
    MulAction (Matrix.GeneralLinearGroup (Fin N) R) (UnimodularFrame R N k) where
  smul g F := ⟨g • F.1, unimodFrame_smul g F.2⟩
  one_smul F := Subtype.ext (one_smul _ F.1)
  mul_smul g₁ g₂ F := Subtype.ext (mul_smul g₁ g₂ F.1)

@[simp]
theorem val_smul_unimodularFrame {R : Type u} [CommRing R] {N k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (F : UnimodularFrame R N k) :
    (g • F).1 = g • F.1 :=
  rfl

/-- `GL_N(R)` acts transitively on `UnimodularFrame R N k`. -/
theorem gl_trans_frame {R : Type u} [CommRing R] {N k : ℕ}
    (F₁ F₂ : UnimodularFrame R N k) :
    ∃ g : Matrix.GeneralLinearGroup (Fin N) R, g • F₁ = F₂ := by
  rcases F₁.2 with ⟨hk₁, g₁, hg₁⟩
  rcases F₂.2 with ⟨hk₂, g₂, hg₂⟩
  have hstd : stdPartialFrame R N k hk₁ = stdPartialFrame R N k hk₂ := rfl
  refine ⟨g₂ * g₁⁻¹, Subtype.ext ?_⟩
  change (g₂ * g₁⁻¹) • F₁.1 = F₂.1
  rw [← hg₁, smul_smul, mul_assoc, inv_mul_cancel, mul_one, hstd, hg₂]

/-! ### 3. Affine Block Stabilizer Subgroup `[[I_{k+1}, *], [0, GL_{N-k-1}(R)]]` -/

/-- Element of the affine block subgroup `M_{p×m}(R) ⋊ GL_m(R)` representing upper-triangular block
matrices `[[I_p, trans], [0, linear]]`. -/
@[ext] structure AffineBlockElem (R : Type u) [CommRing R] (p m : ℕ) where
  /-- Upper-right unipotent translation block `B ∈ M_{p×m}(R)`. -/
  trans : Matrix (Fin p) (Fin m) R
  /-- Lower-right invertible linear block `D ∈ GL_m(R)`. -/
  linear : Matrix.GeneralLinearGroup (Fin m) R

/-- Semidirect-product `Group` structure on `AffineBlockElem R p m`. -/
instance instGroupAffineBlockElem (R : Type u) [CommRing R] (p m : ℕ) :
    Group (AffineBlockElem R p m) where
  one := ⟨0, 1⟩
  mul x y := ⟨y.trans + x.trans * y.linear.val, x.linear * y.linear⟩
  inv x := ⟨-(x.trans * x.linear.inv), x.linear⁻¹⟩
  mul_assoc x y z := by
    ext : 1
    · change z.trans + (y.trans + x.trans * y.linear.val) * z.linear.val =
        z.trans + y.trans * z.linear.val + x.trans * (y.linear * z.linear).val
      rw [Matrix.add_mul, Matrix.mul_assoc, add_assoc]
      rfl
    · exact mul_assoc x.linear y.linear z.linear
  one_mul x := by
    ext : 1
    · change x.trans + 0 * x.linear.val = x.trans
      rw [Matrix.zero_mul, add_zero]
    · exact one_mul x.linear
  mul_one x := by
    ext : 1
    · change 0 + x.trans * (1 : Matrix (Fin m) (Fin m) R) = x.trans
      rw [Matrix.mul_one, zero_add]
    · exact mul_one x.linear
  inv_mul_cancel x := by
    ext : 1
    · change x.trans + -(x.trans * x.linear.inv) * x.linear.val = 0
      rw [Matrix.neg_mul, Matrix.mul_assoc, x.linear.inv_val, Matrix.mul_one, add_neg_cancel]
    · exact inv_mul_cancel x.linear

@[simp]
theorem affineBlock_one_trans (R : Type u) [CommRing R] (p m : ℕ) :
    (1 : AffineBlockElem R p m).trans = 0 := rfl

@[simp]
theorem affineBlock_one_linear (R : Type u) [CommRing R] (p m : ℕ) :
    (1 : AffineBlockElem R p m).linear = 1 := rfl

@[simp]
theorem affineBlock_mul_trans {R : Type u} [CommRing R] {p m : ℕ}
    (x y : AffineBlockElem R p m) :
    (x * y).trans = y.trans + x.trans * y.linear.val := rfl

@[simp]
theorem affineBlock_mul_linear {R : Type u} [CommRing R] {p m : ℕ}
    (x y : AffineBlockElem R p m) :
    (x * y).linear = x.linear * y.linear := rfl

/-- Canonical projection `AffineBlockElem R p m →* GL_m(R)` onto the lower-right block. -/
@[expose] def affineLinearProj (R : Type u) [CommRing R] (p m : ℕ) :
    AffineBlockElem R p m →* Matrix.GeneralLinearGroup (Fin m) R where
  toFun x := x.linear
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Splitting section `GL_m(R) →* AffineBlockElem R p m` (`D ↦ [[I_p, 0], [0, D]]`). -/
@[expose] def glToAffineBlock (R : Type u) [CommRing R] (p m : ℕ) :
    Matrix.GeneralLinearGroup (Fin m) R →* AffineBlockElem R p m where
  toFun D := ⟨0, D⟩
  map_one' := rfl
  map_mul' _ _ := by
    ext : 1
    all_goals simp

@[simp]
theorem glToAffineBlock_trans {R : Type u} [CommRing R] {p m : ℕ}
    (D : Matrix.GeneralLinearGroup (Fin m) R) :
    (glToAffineBlock R p m D).trans = 0 :=
  rfl

@[simp]
theorem glToAffineBlock_linear {R : Type u} [CommRing R] {p m : ℕ}
    (D : Matrix.GeneralLinearGroup (Fin m) R) :
    (glToAffineBlock R p m D).linear = D :=
  rfl

@[simp]
theorem affineLinearProj_comp_gl (R : Type u) [CommRing R] (p m : ℕ) :
    (affineLinearProj R p m).comp (glToAffineBlock R p m) =
      MonoidHom.id (Matrix.GeneralLinearGroup (Fin m) R) :=
  rfl

/-- Normal unipotent translation subgroup `T_{p,m}(R) = ker(affineLinearProj R p m)`. -/
@[expose] def unipotentSubgroup (R : Type u) [CommRing R] (p m : ℕ) :
    Subgroup (AffineBlockElem R p m) :=
  (affineLinearProj R p m).ker

/-- `unipotentSubgroup R p m` is normal in `AffineBlockElem R p m`. -/
instance instNormalUnipotentSubgroup (R : Type u) [CommRing R] (p m : ℕ) :
    (unipotentSubgroup R p m).Normal :=
  MonoidHom.normal_ker (affineLinearProj R p m)

/-- Unipotent element `[[I_p, B], [0, I_m]] ∈ AffineBlockElem R p m` for `B ∈ M_{p×m}(R)`. -/
@[expose] def unipotentOfMatrix {R : Type u} [CommRing R] {p m : ℕ}
    (B : Matrix (Fin p) (Fin m) R) : AffineBlockElem R p m :=
  ⟨B, 1⟩

theorem mem_unipotent_iff {R : Type u} [CommRing R] {p m : ℕ}
    (x : AffineBlockElem R p m) :
    x ∈ unipotentSubgroup R p m ↔ x = unipotentOfMatrix x.trans := by
  constructor
  · intro hx
    have hlin : x.linear = 1 := hx
    ext : 1
    · rfl
    · exact hlin
  · intro hx
    change x.linear = 1
    rw [hx]
    rfl

@[simp]
theorem unipotentOfMatrix_zero (R : Type u) [CommRing R] (p m : ℕ) :
    unipotentOfMatrix (0 : Matrix (Fin p) (Fin m) R) = 1 :=
  rfl

@[simp]
theorem unipotentOfMatrix_add {R : Type u} [CommRing R] {p m : ℕ}
    (B₁ B₂ : Matrix (Fin p) (Fin m) R) :
    unipotentOfMatrix (B₁ + B₂) = unipotentOfMatrix B₁ * unipotentOfMatrix B₂ := by
  ext : 1
  · change B₁ + B₂ = B₂ + B₁ * (1 : Matrix (Fin m) (Fin m) R)
    rw [Matrix.mul_one, add_comm]
  · exact (mul_one 1).symm

theorem unipotentOfMatrix_mem {R : Type u} [CommRing R] {p m : ℕ}
    (B : Matrix (Fin p) (Fin m) R) :
    unipotentOfMatrix B ∈ unipotentSubgroup R p m :=
  rfl

/-- Conjugation formula `(glToAffineBlock D)⁻¹ * unipotentOfMatrix B * glToAffineBlock D =
unipotentOfMatrix (B * D.val)`. -/
theorem conj_gl_unipotent {R : Type u} [CommRing R] {p m : ℕ}
    (D : Matrix.GeneralLinearGroup (Fin m) R) (B : Matrix (Fin p) (Fin m) R) :
    (glToAffineBlock R p m D)⁻¹ * unipotentOfMatrix B * glToAffineBlock R p m D =
      unipotentOfMatrix (B * D.val) := by
  ext : 1
  · change (0 : Matrix (Fin p) (Fin m) R) +
      (B + -(0 * D.inv) * (1 : Matrix (Fin m) (Fin m) R)) * D.val = B * D.val
    simp
  · change D⁻¹ * 1 * D = 1
    rw [mul_one, inv_mul_cancel]

/-- Commutator identity `[unipotentOfMatrix B, glToAffineBlock D] =
unipotentOfMatrix (B * D.val - B)`. -/
theorem comm_unipotent_gl {R : Type u} [CommRing R] {p m : ℕ}
    (B : Matrix (Fin p) (Fin m) R) (D : Matrix.GeneralLinearGroup (Fin m) R) :
    (unipotentOfMatrix B)⁻¹ * (glToAffineBlock R p m D)⁻¹ *
        unipotentOfMatrix B * glToAffineBlock R p m D =
      unipotentOfMatrix (B * D.val - B) := by
  calc
    (unipotentOfMatrix B)⁻¹ * (glToAffineBlock R p m D)⁻¹ *
        unipotentOfMatrix B * glToAffineBlock R p m D
        = (unipotentOfMatrix B)⁻¹ *
            ((glToAffineBlock R p m D)⁻¹ * unipotentOfMatrix B * glToAffineBlock R p m D) := by
          simp only [mul_assoc]
    _ = unipotentOfMatrix (-B) * unipotentOfMatrix (B * D.val) := by
          rw [conj_gl_unipotent]
          congr 1
          ext : 1
          · change -(B * (1 : Matrix (Fin m) (Fin m) R)) = -B
            rw [Matrix.mul_one]
          · exact inv_one
    _ = unipotentOfMatrix (B * D.val - B) := by
          rw [← unipotentOfMatrix_add, sub_eq_add_neg, add_comm]

/-- Reindexing isomorphism `GL(Fin p ⊕ Fin m, R) ≃* GL(Fin (p + m), R)` along `finSumFinEquiv`. -/
@[expose] def glSumEquiv (R : Type u) [CommRing R] (p m : ℕ) :
    Matrix.GeneralLinearGroup (Fin p ⊕ Fin m) R ≃*
      Matrix.GeneralLinearGroup (Fin (p + m)) R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R (finSumFinEquiv (m := p) (n := m))).toMulEquiv

/-- Block-matrix group monomorphism `AffineBlockElem R p m →* GL(Fin p ⊕ Fin m, R)`. -/
@[expose] def affineToGLSum (R : Type u) [CommRing R] (p m : ℕ) :
    AffineBlockElem R p m →* Matrix.GeneralLinearGroup (Fin p ⊕ Fin m) R where
  toFun x :=
    { val := Matrix.fromBlocks 1 x.trans 0 x.linear.val
      inv := Matrix.fromBlocks 1 (-(x.trans * x.linear.inv)) 0 x.linear.inv
      val_inv := by
        rw [Matrix.fromBlocks_multiply]
        simp
      inv_val := by
        rw [Matrix.fromBlocks_multiply]
        simp [Matrix.mul_assoc] }
  map_one' := Units.ext Matrix.fromBlocks_one
  map_mul' x y := by
    apply Units.ext
    change Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) R)
      (y.trans + x.trans * y.linear.val) 0 (x.linear.val * y.linear.val) =
      Matrix.fromBlocks 1 x.trans 0 x.linear.val * Matrix.fromBlocks 1 y.trans 0 y.linear.val
    rw [Matrix.fromBlocks_multiply]
    simp

/-- Canonical block group monomorphism `AffineBlockElem R p m →* GL_{p+m}(R)`. -/
@[expose] def affineBlockToGL (R : Type u) [CommRing R] (p m : ℕ) :
    AffineBlockElem R p m →* Matrix.GeneralLinearGroup (Fin (p + m)) R :=
  (glSumEquiv R p m).toMonoidHom.comp (affineToGLSum R p m)

@[simp]
theorem affineBlockToGL_val {R : Type u} [CommRing R] {p m : ℕ}
    (x : AffineBlockElem R p m) (a b : Fin p ⊕ Fin m) :
    (affineBlockToGL R p m x).val (finSumFinEquiv a) (finSumFinEquiv b) =
      (Matrix.fromBlocks 1 x.trans 0 x.linear.val) a b := by
  change (Matrix.reindexAlgEquiv R R finSumFinEquiv
    (Matrix.fromBlocks 1 x.trans 0 x.linear.val)) (finSumFinEquiv a) (finSumFinEquiv b) = _
  simp [Matrix.coe_reindexAlgEquiv]

theorem affineToGL_inj (R : Type u) [CommRing R] (p m : ℕ) :
    Function.Injective (affineBlockToGL R p m) := by
  intro x y hxy
  have hsum : affineToGLSum R p m x = affineToGLSum R p m y :=
    (glSumEquiv R p m).injective hxy
  ext : 1
  · exact Matrix.ext fun i j => gl_val_congr hsum (Sum.inl i) (Sum.inr j)
  · exact Units.ext <| Matrix.ext fun i j => gl_val_congr hsum (Sum.inr i) (Sum.inr j)

private theorem mem_stab_stdFrame_iff {R : Type u} [CommRing R] {k m : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R) :
    g ∈ MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R)
        (stdUnimodularFrame R ((k + 1) + m) k (by omega)) ↔
      ∀ (a : Fin (k + 1) ⊕ Fin m) (j : Fin (k + 1)),
        ((glSumEquiv R (k + 1) m).symm g).val a (Sum.inl j) =
          if a = Sum.inl j then 1 else 0 := by
  constructor
  · intro hg a j
    have hframe : g • stdPartialFrame R ((k + 1) + m) k (by omega) =
        stdPartialFrame R ((k + 1) + m) k (by omega) := congrArg Subtype.val hg
    have hcol := congr_fun (congrArg (fun F => F.cols j) hframe) (finSumFinEquiv a)
    have hj_eq : (⟨j.1, by omega⟩ : Fin ((k + 1) + m)) = finSumFinEquiv (Sum.inl j) := Fin.ext rfl
    change (g.val.mulVec (stdBasisVec R ((k + 1) + m) ⟨j.1, by omega⟩)) (finSumFinEquiv a) =
      stdBasisVec R ((k + 1) + m) ⟨j.1, by omega⟩ (finSumFinEquiv a) at hcol
    rw [hj_eq, mulVec_stdBasis] at hcol
    have hlhs : ((glSumEquiv R (k + 1) m).symm g).val a (Sum.inl j) =
        g.val (finSumFinEquiv a) (finSumFinEquiv (Sum.inl j)) := rfl
    rw [hlhs, hcol]
    by_cases ha : a = Sum.inl j
    · rw [ha]
      simp [stdBasisVec]
    · have hne : finSumFinEquiv a ≠ Fin.castAdd m j := fun h =>
        ha (finSumFinEquiv.injective (by simpa using h))
      simp [stdBasisVec, ha, hne]
  · intro hcols
    refine Subtype.ext <| PartialFrame.ext <| funext fun j => funext fun b => ?_
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective b
    have hj_eq : (⟨j.1, by omega⟩ : Fin ((k + 1) + m)) = finSumFinEquiv (Sum.inl j) := Fin.ext rfl
    change (g.val.mulVec (stdBasisVec R ((k + 1) + m) ⟨j.1, by omega⟩)) (finSumFinEquiv a) =
      stdBasisVec R ((k + 1) + m) ⟨j.1, by omega⟩ (finSumFinEquiv a)
    rw [hj_eq, mulVec_stdBasis]
    have hlhs : g.val (finSumFinEquiv a) (finSumFinEquiv (Sum.inl j)) =
        ((glSumEquiv R (k + 1) m).symm g).val a (Sum.inl j) := rfl
    rw [hlhs, hcols a j]
    by_cases ha : a = Sum.inl j
    · rw [ha]
      simp [stdBasisVec]
    · have hne : finSumFinEquiv a ≠ Fin.castAdd m j := fun h =>
        ha (finSumFinEquiv.injective (by simpa using h))
      simp [stdBasisVec, ha, hne]

private def stabToAffine (R : Type u) [CommRing R] (k m : ℕ)
    (g : MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R)
      (stdUnimodularFrame R ((k + 1) + m) k (by omega))) :
    AffineBlockElem R (k + 1) m :=
  let M := (glSumEquiv R (k + 1) m).symm g.1
  let Minv := (glSumEquiv R (k + 1) m).symm g.1⁻¹
  have hg := (mem_stab_stdFrame_iff g.1).mp g.2
  have hginv := (mem_stab_stdFrame_iff g.1⁻¹).mp (Subgroup.inv_mem _ g.2)
  { trans := Matrix.of fun i r => M.val (Sum.inl i) (Sum.inr r)
    linear :=
      { val := Matrix.of fun r s => M.val (Sum.inr r) (Sum.inr s)
        inv := Matrix.of fun r s => Minv.val (Sum.inr r) (Sum.inr s)
        val_inv := by
          ext r s
          have hMM : M * Minv = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          have hmul := gl_val_congr hMM (Sum.inr r) (Sum.inr s)
          change (M.val * Minv.val) (Sum.inr r) (Sum.inr s) =
            (1 : Matrix _ _ R) (Sum.inr r) (Sum.inr s) at hmul
          simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hmul
          have hleft0 :
              (∑ x : Fin (k + 1), M.val (Sum.inr r) (Sum.inl x) *
                Minv.val (Sum.inl x) (Sum.inr s)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [hg (Sum.inr r) x]
            simp
          rw [hleft0, zero_add] at hmul
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
        inv_val := by
          ext r s
          have hMM : Minv * M = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
          have hmul := gl_val_congr hMM (Sum.inr r) (Sum.inr s)
          change (Minv.val * M.val) (Sum.inr r) (Sum.inr s) =
            (1 : Matrix _ _ R) (Sum.inr r) (Sum.inr s) at hmul
          simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hmul
          have hleft0 :
              (∑ x : Fin (k + 1), Minv.val (Sum.inr r) (Sum.inl x) *
                M.val (Sum.inl x) (Sum.inr s)) = 0 := by
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [hginv (Sum.inr r) x]
            simp
          rw [hleft0, zero_add] at hmul
          simpa [Matrix.mul_apply, Matrix.one_apply] using hmul } }

/-- Exact group isomorphism identifying the `GL_{(k+1)+m}(R)`-stabilizer of `(e_0, …, e_k)` with
the affine upper-triangular block group `AffineBlockElem R (k + 1) m`. -/
def stabEquivAffine (R : Type u) [CommRing R] (k m : ℕ) :
    MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R)
      (stdUnimodularFrame R ((k + 1) + m) k (by omega)) ≃*
    AffineBlockElem R (k + 1) m where
  toFun := stabToAffine R k m
  invFun x :=
    ⟨affineBlockToGL R (k + 1) m x, by
      rw [mem_stab_stdFrame_iff]
      intro a j
      have happ : ((glSumEquiv R (k + 1) m).symm (affineBlockToGL R (k + 1) m x)).val a
          (Sum.inl j) = (affineToGLSum R (k + 1) m x).val a (Sum.inl j) :=
        gl_val_congr ((glSumEquiv R (k + 1) m).symm_apply_apply _) a (Sum.inl j)
      rw [happ]
      cases a
      all_goals simp [affineToGLSum, Matrix.one_apply]⟩
  left_inv g := by
    apply Subtype.ext
    apply (glSumEquiv R (k + 1) m).symm.injective
    have hg := (mem_stab_stdFrame_iff g.1).mp g.2
    refine Units.ext <| Matrix.ext fun a b => ?_
    have happ : ((glSumEquiv R (k + 1) m).symm
        (affineBlockToGL R (k + 1) m (stabToAffine R k m g))).val a b =
        (affineToGLSum R (k + 1) m (stabToAffine R k m g)).val a b :=
      gl_val_congr ((glSumEquiv R (k + 1) m).symm_apply_apply _) a b
    rw [happ]
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        rw [hg (Sum.inl i) j]
        simp [affineToGLSum, Matrix.one_apply]
      | inr r => simp [affineToGLSum, stabToAffine]
    | inr r =>
      cases b with
      | inl j =>
        rw [hg (Sum.inr r) j]
        simp [affineToGLSum]
      | inr s => simp [affineToGLSum, stabToAffine]
  right_inv x := by
    dsimp only [stabToAffine]
    ext : 1
    · ext i r
      have happ := gl_val_congr ((glSumEquiv R (k + 1) m).symm_apply_apply
        (affineToGLSum R (k + 1) m x)) (Sum.inl i) (Sum.inr r)
      exact happ.trans (by simp [affineToGLSum])
    · refine Units.ext <| Matrix.ext fun r s => ?_
      have happ := gl_val_congr ((glSumEquiv R (k + 1) m).symm_apply_apply
        (affineToGLSum R (k + 1) m x)) (Sum.inr r) (Sum.inr s)
      exact happ.trans (by simp [affineToGLSum])
  map_mul' g₁ g₂ := by
    dsimp only [stabToAffine]
    have hg₁ := (mem_stab_stdFrame_iff g₁.1).mp g₁.2
    have hmul_eq : (glSumEquiv R (k + 1) m).symm (g₁.1 * g₂.1) =
        (glSumEquiv R (k + 1) m).symm g₁.1 * (glSumEquiv R (k + 1) m).symm g₂.1 :=
      map_mul _ g₁.1 g₂.1
    ext : 1
    · ext i r
      have hentry := gl_val_congr hmul_eq (Sum.inl i) (Sum.inr r)
      change _ = (((glSumEquiv R (k + 1) m).symm g₁.1).val *
        ((glSumEquiv R (k + 1) m).symm g₂.1).val) (Sum.inl i) (Sum.inr r) at hentry
      simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hentry
      have hleft :
          (∑ x : Fin (k + 1), ((glSumEquiv R (k + 1) m).symm g₁.1).val (Sum.inl i) (Sum.inl x) *
            ((glSumEquiv R (k + 1) m).symm g₂.1).val (Sum.inl x) (Sum.inr r)) =
          ((glSumEquiv R (k + 1) m).symm g₂.1).val (Sum.inl i) (Sum.inr r) := by
        rw [Finset.sum_eq_single i
          (fun x _ hxi => by
            rw [hg₁ (Sum.inl i) x]
            simp [Ne.symm hxi])
          (fun hi => False.elim (hi (Finset.mem_univ i)))]
        rw [hg₁ (Sum.inl i) i]
        simp
      rw [hleft] at hentry
      simpa [Matrix.mul_apply] using hentry
    · refine Units.ext <| Matrix.ext fun r s => ?_
      have hentry := gl_val_congr hmul_eq (Sum.inr r) (Sum.inr s)
      change _ = (((glSumEquiv R (k + 1) m).symm g₁.1).val *
        ((glSumEquiv R (k + 1) m).symm g₂.1).val) (Sum.inr r) (Sum.inr s) at hentry
      simp only [Matrix.mul_apply, Fintype.sum_sum_type] at hentry
      have hleft0 :
          (∑ x : Fin (k + 1), ((glSumEquiv R (k + 1) m).symm g₁.1).val (Sum.inr r) (Sum.inl x) *
            ((glSumEquiv R (k + 1) m).symm g₂.1).val (Sum.inl x) (Sum.inr s)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [hg₁ (Sum.inr r) x]
        simp
      rw [hleft0, zero_add] at hentry
      simpa [Matrix.mul_apply] using hentry

/-- Orbit-stabilizer bijection identifying `GL_{(k+1)+m}(R) ⧸ Stab(e_0, …, e_k)` with
`UnimodularFrame R ((k + 1) + m) k`. -/
noncomputable def orbitStabEquiv (R : Type u) [CommRing R] (k m : ℕ) :
    (Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R ⧸
      MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R)
        (stdUnimodularFrame R ((k + 1) + m) k (by omega))) ≃
    UnimodularFrame R ((k + 1) + m) k :=
  let x₀ := stdUnimodularFrame R ((k + 1) + m) k (by omega)
  Equiv.ofBijective
    (Quotient.lift (fun g : Matrix.GeneralLinearGroup (Fin ((k + 1) + m)) R => g • x₀)
      (fun g₁ g₂ hrel => by
        have hmem : g₁⁻¹ * g₂ ∈ MulAction.stabilizer _ x₀ := QuotientGroup.leftRel_apply.mp hrel
        calc
          g₁ • x₀ = g₁ • ((g₁⁻¹ * g₂) • x₀) := by rw [hmem]
          _ = g₂ • x₀ := by rw [smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]))
    ⟨fun q₁ q₂ hq => by
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      have hq' : g₁ • x₀ = g₂ • x₀ := hq
      exact QuotientGroup.eq.mpr
        (show (g₁⁻¹ * g₂) • x₀ = x₀ by rw [mul_smul, ← hq', inv_smul_smul]),
     fun F => let ⟨g, hg⟩ := gl_trans_frame x₀ F
      ⟨QuotientGroup.mk g, hg⟩⟩

/-! ### 4. Simplicial Face Maps, Alternating Boundary Operators `∂_k`, and `∂_k ∘ ∂_{k+1} = 0` -/

/-- `i`-th face of a partial `(k + 2)`-frame obtained by deleting column `i ∈ Fin (k + 2)`. -/
@[expose] def partialFrameFace {R : Type u} {N k : ℕ} (i : Fin (k + 2))
    (F : PartialFrame R N (k + 1)) : PartialFrame R N k where
  cols j := F.cols (i.succAbove j)

private def faceCycleNat (k i n : ℕ) : ℕ :=
  if n < i then n else if n < k + 1 then n + 1 else if n = k + 1 then i else n

private def faceCycleInvNat (k i n : ℕ) : ℕ :=
  if n < i then n else if n = i then k + 1 else if n ≤ k + 1 then n - 1 else n

private def faceCyclePerm {N k : ℕ} (hk : k + 2 ≤ N) (i : Fin (k + 2)) :
    Equiv.Perm (Fin N) where
  toFun a := ⟨faceCycleNat k i.1 a.1, by
    unfold faceCycleNat
    split_ifs
    all_goals omega⟩
  invFun b := ⟨faceCycleInvNat k i.1 b.1, by
    unfold faceCycleInvNat
    split_ifs
    all_goals omega⟩
  left_inv a := Fin.ext <| by
    change faceCycleInvNat k i.1 (faceCycleNat k i.1 a.1) = a.1
    unfold faceCycleInvNat faceCycleNat
    split_ifs
    all_goals omega
  right_inv b := Fin.ext <| by
    change faceCycleNat k i.1 (faceCycleInvNat k i.1 b.1) = b.1
    unfold faceCycleNat faceCycleInvNat
    split_ifs
    all_goals omega

private theorem faceCyclePerm_succAbove {N k : ℕ} (hk : k + 2 ≤ N)
    (i : Fin (k + 2)) (j : Fin (k + 1)) :
    faceCyclePerm hk i ⟨j.1, by omega⟩ = ⟨(i.succAbove j).1, by omega⟩ := by
  apply Fin.ext
  change faceCycleNat k i.1 j.1 = (i.succAbove j).1
  unfold faceCycleNat
  by_cases hji : j.1 < i.1
  · have hlt : j.castSucc < i := hji
    have hs : (i.succAbove j).1 = j.1 := congrArg Fin.val (Fin.succAbove_of_castSucc_lt i j hlt)
    simp only [hji, ↓reduceIte, hs]
  · have hle : i ≤ j.castSucc := Nat.le_of_not_lt hji
    have hs : (i.succAbove j).1 = j.1 + 1 := congrArg Fin.val (Fin.succAbove_of_le_castSucc i j hle)
    have hjlt : j.1 < k + 1 := j.2
    simp only [hji, hjlt, ↓reduceIte, hs]

theorem unimodFrame_face {R : Type u} [CommRing R] {N k : ℕ}
    (i : Fin (k + 2)) {F : PartialFrame R N (k + 1)} (hF : IsUnimodularFrame F) :
    IsUnimodularFrame (partialFrameFace i F) := by
  rcases hF with ⟨hk, g, rfl⟩
  refine ⟨by omega, g * permGL R (faceCyclePerm hk i), ?_⟩
  ext j a
  change ((g.val * (permGL R (faceCyclePerm hk i)).val).mulVec
    (stdBasisVec R N ⟨j.1, by omega⟩)) a =
    (g.val.mulVec (stdBasisVec R N ⟨(i.succAbove j).1, by omega⟩)) a
  rw [← Matrix.mulVec_mulVec, permGL_mulVec_stdBasis, faceCyclePerm_succAbove]

/-- Simplicial face map `∂_i : U_{k+1}(R^N) → U_k(R^N)` deleting the `i`-th frame vector. -/
@[expose] def unimodularFace {R : Type u} [CommRing R] {N k : ℕ}
    (i : Fin (k + 2)) (F : UnimodularFrame R N (k + 1)) : UnimodularFrame R N k :=
  ⟨partialFrameFace i F.1, unimodFrame_face i F.2⟩

@[simp]
theorem unimodularFace_cols {R : Type u} [CommRing R] {N k : ℕ}
    (i : Fin (k + 2)) (F : UnimodularFrame R N (k + 1)) (j : Fin (k + 1)) :
    (unimodularFace i F).1.cols j = F.1.cols (i.succAbove j) :=
  rfl

@[simp]
theorem unimodularFace_smul {R : Type u} [CommRing R] {N k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (i : Fin (k + 2))
    (F : UnimodularFrame R N (k + 1)) :
    unimodularFace i (g • F) = g • unimodularFace i F :=
  rfl

private theorem succAbove_succAbove_of_le {m : ℕ} {i j : Fin (m + 1)} (hij : i ≤ j)
    (x : Fin m) :
    (j.succ).succAbove (i.succAbove x) = (i.castSucc).succAbove (j.succAbove x) := by
  apply Fin.ext
  by_cases hxi : x.1 < i.1
  · have hxj : x.1 < j.1 := lt_of_lt_of_le hxi hij
    have h1 : x.castSucc < i := hxi
    have h2 : x.castSucc < j := hxj
    rw [Fin.succAbove_of_castSucc_lt i x h1, Fin.succAbove_of_castSucc_lt j x h2]
    have h3 : x.castSucc.castSucc < j.succ := Fin.lt_def.mpr (Nat.lt_succ_of_lt hxj)
    have h4 : x.castSucc.castSucc < i.castSucc := hxi
    rw [Fin.succAbove_of_castSucc_lt j.succ _ h3, Fin.succAbove_of_castSucc_lt i.castSucc _ h4]
  · have hix : i ≤ x.castSucc := Nat.le_of_not_lt hxi
    rw [Fin.succAbove_of_le_castSucc i x hix]
    by_cases hxj : x.1 < j.1
    · have h2 : x.castSucc < j := hxj
      rw [Fin.succAbove_of_castSucc_lt j x h2]
      have h3 : (x.succ).castSucc < j.succ := Fin.lt_def.mpr (Nat.add_lt_add_right hxj 1)
      have h4 : i.castSucc ≤ (x.castSucc).castSucc := hix
      rw [Fin.succAbove_of_castSucc_lt j.succ _ h3, Fin.succAbove_of_le_castSucc i.castSucc _ h4]
      rfl
    · have hjx : j ≤ x.castSucc := Nat.le_of_not_lt hxj
      rw [Fin.succAbove_of_le_castSucc j x hjx]
      have h3 : j.succ ≤ (x.succ).castSucc := Nat.add_le_add_right hjx 1
      have h4 : i.castSucc ≤ (x.succ).castSucc := Fin.le_def.mpr (Nat.le_succ_of_le hix)
      rw [Fin.succAbove_of_le_castSucc j.succ _ h3, Fin.succAbove_of_le_castSucc i.castSucc _ h4]

/-- Simplicial face identity `∂_i (∂_{j+1} F) = ∂_j (∂_i F)` for `i ≤ j` in `Fin (k + 2)`. -/
theorem face_comp_le {R : Type u} [CommRing R] {N k : ℕ}
    {i j : Fin (k + 2)} (hij : i ≤ j) (F : UnimodularFrame R N (k + 2)) :
    unimodularFace i (unimodularFace j.succ F) =
      unimodularFace j (unimodularFace i.castSucc F) := by
  refine Subtype.ext <| PartialFrame.ext <| funext fun x => funext fun a => ?_
  change F.1.cols ((j.succ).succAbove (i.succAbove x)) a =
    F.1.cols ((i.castSucc).succAbove (j.succAbove x)) a
  rw [succAbove_succAbove_of_le hij x]

/-- Free abelian chain group `C_k(U(R^N)) = ℤ[U_k(R^N)]` supported on unimodular `(k + 1)`-frames.
-/
@[expose] def FrameChainGroup (R : Type u) [CommRing R] (N k : ℕ) : Type u :=
  UnimodularFrame R N k →₀ ℤ

/-- Canonical additive group structure on `FrameChainGroup R N k`. -/
noncomputable instance instAddCommGroupFrameChainGroup (R : Type u) [CommRing R] (N k : ℕ) :
    AddCommGroup (FrameChainGroup R N k) :=
  inferInstanceAs (AddCommGroup (UnimodularFrame R N k →₀ ℤ))

/-- Basis generator `[F]_c ∈ C_k(U(R^N))` at coefficient `c : ℤ`. -/
@[expose] noncomputable def frameSingle {R : Type u} [CommRing R] {N k : ℕ}
    (F : UnimodularFrame R N k) (c : ℤ) : FrameChainGroup R N k :=
  Finsupp.single F c

/-- Induced `GL_N(R)`-action on `FrameChainGroup R N k` permuting basis simplices. -/
@[expose] noncomputable def frameChainAction (R : Type u) [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (k : ℕ) :
    FrameChainGroup R N k →+ FrameChainGroup R N k :=
  Finsupp.mapDomain.addMonoidHom (fun F : UnimodularFrame R N k => g • F)

@[simp] theorem frameChainAction_single {R : Type u} [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (k : ℕ) (F : UnimodularFrame R N k) (c : ℤ) :
    frameChainAction R g k (Finsupp.single F c) = frameSingle (g • F) c :=
  Finsupp.mapDomain_single

@[simp] theorem frameChainAction_frameSingle {R : Type u} [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (k : ℕ) (F : UnimodularFrame R N k) (c : ℤ) :
    frameChainAction R g k (frameSingle F c) = frameSingle (g • F) c :=
  Finsupp.mapDomain_single

/-- Alternating simplicial boundary operator `∂_k : C_{k+1}(U(R^N)) →+ C_k(U(R^N))` mapping
`[F] ↦ ∑_{i : Fin (k + 2)} (-1)^i • [∂_i F]`. -/
@[expose] noncomputable def frameBoundary (R : Type u) [CommRing R] (N k : ℕ) :
    FrameChainGroup R N (k + 1) →+ FrameChainGroup R N k :=
  (Finsupp.lsum ℤ fun F : UnimodularFrame R N (k + 1) =>
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (Finsupp.lsingle (unimodularFace i F) : ℤ →ₗ[ℤ] (UnimodularFrame R N k →₀ ℤ))).toAddMonoidHom

@[simp] theorem frameBoundary_single (R : Type u) [CommRing R] (N k : ℕ)
    (F : UnimodularFrame R N (k + 1)) (c : ℤ) :
    frameBoundary R N k (Finsupp.single F c) =
      ∑ i : Fin (k + 2), frameSingle (unimodularFace i F) (((-1 : ℤ) ^ (i : ℕ)) * c) := by
  change (Finsupp.lsum ℤ fun F : UnimodularFrame R N (k + 1) =>
    ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      (Finsupp.lsingle (unimodularFace i F) :
        ℤ →ₗ[ℤ] (UnimodularFrame R N k →₀ ℤ))) (Finsupp.single F c) =
    ∑ i : Fin (k + 2), Finsupp.single (unimodularFace i F) (((-1 : ℤ) ^ (i : ℕ)) * c)
  simp [Finsupp.smul_single]

@[simp] theorem frameBoundary_frameSingle (R : Type u) [CommRing R] (N k : ℕ)
    (F : UnimodularFrame R N (k + 1)) (c : ℤ) :
    frameBoundary R N k (frameSingle F c) =
      ∑ i : Fin (k + 2), frameSingle (unimodularFace i F) (((-1 : ℤ) ^ (i : ℕ)) * c) :=
  frameBoundary_single R N k F c

/-- Augmentation homomorphism `ε : C_0(U(R^N)) →+ ℤ` summing coefficients over `U_0(R^N)`. -/
@[expose] noncomputable def frameAugment (R : Type u) [CommRing R] (N : ℕ) :
    FrameChainGroup R N 0 →+ ℤ :=
  (Finsupp.lsum ℤ fun _ : UnimodularFrame R N 0 => (1 : ℤ →ₗ[ℤ] ℤ)).toAddMonoidHom

@[simp] theorem frameAugment_single (R : Type u) [CommRing R] (N : ℕ)
    (v : UnimodularFrame R N 0) (c : ℤ) :
    frameAugment R N (Finsupp.single v c) = c := by
  change (Finsupp.lsum ℤ fun _ : UnimodularFrame R N 0 => (1 : ℤ →ₗ[ℤ] ℤ)) (Finsupp.single v c) = c
  simp

@[simp] theorem frameAugment_frameSingle (R : Type u) [CommRing R] (N : ℕ)
    (v : UnimodularFrame R N 0) (c : ℤ) :
    frameAugment R N (frameSingle v c) = c :=
  frameAugment_single R N v c

/-- Surjectivity of `ε : C_0(U(R^N)) →+ ℤ` whenever `1 ≤ N`. -/
theorem augment_surjective (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    Function.Surjective (frameAugment R N) := fun c =>
  ⟨frameSingle (stdUnimodularFrame R N 0 hN) c, frameAugment_frameSingle R N _ c⟩

/-- Augmentation chain identity `ε ∘ ∂_1 = 0` on `C_1(U(R^N))`. -/
theorem augment_comp_zero (R : Type u) [CommRing R] (N : ℕ) :
    (frameAugment R N).comp (frameBoundary R N 0) = 0 := by
  refine Finsupp.addHom_ext' fun F => AddMonoidHom.ext_int ?_
  change frameAugment R N (frameBoundary R N 0 (Finsupp.single F 1)) = 0
  rw [frameBoundary_single, map_sum, Fin.sum_univ_two, frameAugment_frameSingle,
    frameAugment_frameSingle]
  simp

/-- Fundamental simplicial chain-complex identity `∂_k ∘ ∂_{k+1} = 0` across all degrees `k : ℕ`. -/
theorem boundary_comp_zero (R : Type u) [CommRing R] (N k : ℕ) :
    (frameBoundary R N k).comp (frameBoundary R N (k + 1)) = 0 := by
  refine Finsupp.addHom_ext' fun F => AddMonoidHom.ext_int ?_
  change frameBoundary R N k (frameBoundary R N (k + 1) (Finsupp.single F 1)) = 0
  rw [frameBoundary_single, map_sum]
  simp_rw [frameBoundary_frameSingle, mul_one]
  rw [Finset.sum_comm]
  have hprod :
      (∑ x : Fin (k + 2), ∑ y : Fin (k + 3),
        frameSingle (unimodularFace x (unimodularFace y F))
          ((-1 : ℤ) ^ (x : ℕ) * (-1 : ℤ) ^ (y : ℕ))) =
      ∑ p ∈ (Finset.univ : Finset (Fin (k + 2) × Fin (k + 3))),
        frameSingle (unimodularFace p.1 (unimodularFace p.2 F))
          ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [pow_add]
  rw [hprod]
  let invPair : Fin (k + 2) × Fin (k + 3) → Fin (k + 2) × Fin (k + 3) := fun p =>
    if h : p.2.1 ≤ p.1.1 then (⟨p.2.1, by omega⟩, p.1.succ)
    else (⟨p.2.1 - 1, by omega⟩, p.1.castSucc)
  refine Finset.sum_involution (fun p _ => invPair p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · intro ⟨i, j⟩ _
    by_cases hji : j.1 ≤ i.1
    · simp only [invPair, hji, ↓reduceDIte]
      let a : Fin (k + 2) := ⟨j.1, by omega⟩
      have hface : unimodularFace i (unimodularFace j F) =
          unimodularFace a (unimodularFace i.succ F) :=
        (Fin.ext rfl : a.castSucc = j) ▸ (face_comp_le (hji : a ≤ i) F).symm
      have hsum : a.1 + i.succ.1 = (i.1 + j.1) + 1 :=
        show j.1 + (i.1 + 1) = (i.1 + j.1) + 1 by omega
      have hexp : (-1 : ℤ) ^ (i.1 + j.1) + (-1 : ℤ) ^ (a.1 + i.succ.1) = 0 := by
        rw [hsum, pow_succ]
        ring
      rw [hface]
      exact (Finsupp.single_add (unimodularFace a (unimodularFace i.succ F)) _ _).symm.trans
        (by rw [hexp]; exact Finsupp.single_zero _)
    · simp only [invPair, hji, ↓reduceDIte]
      let b : Fin (k + 2) := ⟨j.1 - 1, by omega⟩
      have hbs : b.succ = j := Fin.ext (Nat.sub_add_cancel (by omega))
      have hib : i ≤ b := Fin.le_def.mpr (Nat.le_pred_of_lt (Nat.lt_of_not_ge hji))
      have hface : unimodularFace i (unimodularFace j F) =
          unimodularFace b (unimodularFace i.castSucc F) := hbs ▸ face_comp_le hib F
      have hsum : i.1 + j.1 = (b.1 + i.castSucc.1) + 1 :=
        show i.1 + j.1 = (j.1 - 1 + i.1) + 1 by omega
      have hexp : (-1 : ℤ) ^ (i.1 + j.1) + (-1 : ℤ) ^ (b.1 + i.castSucc.1) = 0 := by
        rw [hsum, pow_succ]
        ring
      rw [hface]
      exact (Finsupp.single_add (unimodularFace b (unimodularFace i.castSucc F)) _ _).symm.trans
        (by rw [hexp]; exact Finsupp.single_zero _)
  · intro ⟨i, j⟩ _ _ hfix
    have h2 := congrArg (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1) hfix
    by_cases hji : j.1 ≤ i.1
    · simp only [invPair, hji, ↓reduceDIte, Fin.val_succ] at h2
      omega
    · simp only [invPair, hji, ↓reduceDIte, Fin.val_castSucc] at h2
      omega
  · intro ⟨i, j⟩ _
    by_cases hji : j.1 ≤ i.1
    · have hn : ¬ (i.1 + 1 ≤ j.1) := by omega
      ext
      all_goals simp [invPair, hji, hn]
    · have hy : i.1 ≤ j.1 - 1 := by omega
      ext
      · simp [invPair, hji, hy]
      · simp only [invPair, hji, hy, ↓reduceDIte, Fin.val_succ, Fin.val_castSucc]
        omega

/-- `GL_N(R)`-equivariance of the simplicial boundary operator `frameBoundary R N k`. -/
theorem boundary_equivar (R : Type u) [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) (k : ℕ) :
    (frameBoundary R N k).comp (frameChainAction R g (k + 1)) =
      (frameChainAction R g k).comp (frameBoundary R N k) := by
  refine Finsupp.addHom_ext' fun F => AddMonoidHom.ext_int ?_
  change frameBoundary R N k (frameChainAction R g (k + 1) (Finsupp.single F 1)) =
    frameChainAction R g k (frameBoundary R N k (Finsupp.single F 1))
  rw [frameChainAction_single, frameBoundary_frameSingle, frameBoundary_single, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [frameChainAction_frameSingle, unimodularFace_smul]

/-- `GL_N(R)`-invariance of the augmentation homomorphism `frameAugment R N`. -/
theorem augment_equivar (R : Type u) [CommRing R] {N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin N) R) :
    (frameAugment R N).comp (frameChainAction R g 0) = frameAugment R N := by
  refine Finsupp.addHom_ext' fun v => AddMonoidHom.ext_int ?_
  change frameAugment R N (frameChainAction R g 0 (Finsupp.single v 1)) =
    frameAugment R N (Finsupp.single v 1)
  rw [frameChainAction_single, frameAugment_frameSingle, frameAugment_single]

/-! ### 5. Van der Kallen Stability Range, Cone Contractions, and Dedekind Ground Realization -/

/-- Van der Kallen's rank threshold `2 * q + sr + 1` for homological degree `q` over a ring of Bass
stable rank `≤ sr` (van der Kallen 1980, Theorem 2.6). -/
@[expose] def vdkThreshold (sr q : ℕ) : ℕ :=
  2 * q + sr + 1

/-- Dedekind-domain frame threshold `vdkThreshold 2 q = 2 * q + 3` (`sr(𝒪_F) ≤ 2`). -/
@[expose] def dedekindBound (q : ℕ) : ℕ :=
  vdkThreshold 2 q

@[simp]
theorem vdkThreshold_apply (sr q : ℕ) : vdkThreshold sr q = 2 * q + sr + 1 := rfl

@[simp]
theorem dedekindBound_apply (q : ℕ) : dedekindBound q = 2 * q + 3 := rfl

theorem vdkThreshold_mono {sr₁ sr₂ q₁ q₂ : ℕ}
    (hsr : sr₁ ≤ sr₂) (hq : q₁ ≤ q₂) :
    vdkThreshold sr₁ q₁ ≤ vdkThreshold sr₂ q₂ := by
  dsimp [vdkThreshold]
  omega

/-- Contracting chain-homotopy operator family on the augmented unimodular frame complex
`C_•(U(R^N)) → ℤ → 0`. -/
@[ext] structure FrameContraction (R : Type u) [CommRing R] (N : ℕ) where
  /-- Augmentation section `η : ℤ →+ C_0(U(R^N))`. -/
  eta : ℤ →+ FrameChainGroup R N 0
  /-- Degree-`k` cone homotopy `h_k : C_k(U(R^N)) →+ C_{k+1}(U(R^N))`. -/
  homotopy : ∀ k : ℕ, FrameChainGroup R N k →+ FrameChainGroup R N (k + 1)

/-- Contracting homotopy identity through degree `q`:
`ε ∘ η = id_ℤ`, `∂_1 ∘ h_0 + η ∘ ε = id_{C_0}`, and `∂_{k+2} ∘ h_{k+1} + h_k ∘ ∂_{k+1} = id` for
all `k + 1 ≤ q`. -/
@[expose] def IsContractionUpTo {R : Type u} [CommRing R] {N : ℕ}
    (C : FrameContraction R N) (q : ℕ) : Prop :=
  (frameAugment R N).comp C.eta = AddMonoidHom.id ℤ ∧
    (frameBoundary R N 0).comp (C.homotopy 0) + C.eta.comp (frameAugment R N) =
      AddMonoidHom.id (FrameChainGroup R N 0) ∧
    ∀ k : ℕ, k + 1 ≤ q →
      (frameBoundary R N (k + 1)).comp (C.homotopy (k + 1)) +
          (C.homotopy k).comp (frameBoundary R N k) =
        AddMonoidHom.id (FrameChainGroup R N (k + 1))

/-- Reduced acyclicity of `C_•(U(R^N))` through degree `q`: `ε` is surjective, `ker(ε) = im(∂_1)`,
and `ker(∂_{k+1}) = im(∂_{k+2})` for all `k + 1 ≤ q`. -/
@[expose] def IsFrameAcyclic (R : Type u) [CommRing R] (N q : ℕ) : Prop :=
  Function.Surjective (frameAugment R N) ∧
    (frameAugment R N).ker = (frameBoundary R N 0).range ∧
    ∀ k : ℕ, k + 1 ≤ q →
      (frameBoundary R N k).ker = (frameBoundary R N (k + 1)).range

/-- Any `FrameContraction` satisfying `IsContractionUpTo C q` establishes full reduced acyclicity
`IsFrameAcyclic R N q`. -/
theorem acyclic_of_cone {R : Type u} [CommRing R] {N q : ℕ}
    {C : FrameContraction R N} (hC : IsContractionUpTo C q) :
    IsFrameAcyclic R N q := by
  refine ⟨fun n => ⟨C.eta n, DFunLike.congr_fun hC.1 n⟩,
    AddSubgroup.ext fun z => ⟨fun hz => ?_,
      fun ⟨w, hw⟩ => hw ▸ DFunLike.congr_fun (augment_comp_zero R N) w⟩,
    fun k hk => AddSubgroup.ext fun z => ⟨fun hz => ?_,
      fun ⟨w, hw⟩ => hw ▸ DFunLike.congr_fun (boundary_comp_zero R N k) w⟩⟩
  · have hid : frameBoundary R N 0 (C.homotopy 0 z) + C.eta (frameAugment R N z) = z :=
      DFunLike.congr_fun hC.2.1 z
    rw [(hz : frameAugment R N z = 0), map_zero, add_zero] at hid
    exact ⟨C.homotopy 0 z, hid⟩
  · have hid : frameBoundary R N (k + 1) (C.homotopy (k + 1) z) +
        C.homotopy k (frameBoundary R N k z) = z :=
      DFunLike.congr_fun (hC.2.2 k hk) z
    rw [(hz : frameBoundary R N k z = 0), map_zero, add_zero] at hid
    exact ⟨C.homotopy (k + 1) z, hid⟩

private def glThreeEdgeOne {R : Type u} [CommRing R]
    (a b w₁ w₂ : R) (hab : a * w₁ + b * w₂ = 1) :
    Matrix.GeneralLinearGroup (Fin 3) R where
  val := Matrix.of ![![1, 0, 0], ![0, -b, w₁], ![0, a, w₂]]
  inv := Matrix.of ![![1, 0, 0], ![0, -w₂, w₁], ![0, a, b]]
  val_inv := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab
  inv_val := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hab
    · ring
    · ring
    · linear_combination hab

private def glThreeEdgeTwo {R : Type u} [CommRing R]
    (v₀ v₁ v₂ t₁ t₂ a b : R)
    (hw : a * (v₁ + t₁ * v₀) + b * (v₂ + t₂ * v₀) = 1) :
    Matrix.GeneralLinearGroup (Fin 3) R where
  val := Matrix.of ![![0, v₀, 1], ![-b, v₁, -t₁], ![a, v₂, -t₂]]
  inv := Matrix.of
    ![![t₂ * v₁ - t₁ * v₂, -(v₂ + t₂ * v₀), v₁ + t₁ * v₀],
      ![a * t₁ + b * t₂, a, b],
      ![1 - (a * t₁ + b * t₂) * v₀, -a * v₀, -b * v₀]]
  val_inv := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
    · ring
    · ring
    · ring
    · linear_combination t₁ * hw
    · linear_combination hw
    · ring
    · linear_combination t₂ * hw
    · ring
    · linear_combination hw
  inv_val := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination hw
    · ring
    · ring
    · ring
    · linear_combination hw
    · ring
    · linear_combination -v₀ * hw
    · ring

private theorem exists_edge_rankThree {R : Type u} [CommRing R]
    (hsr : HasStableRankLe R 2) (u : UnimodularFrame R 3 0) :
    ∃ e : FrameChainGroup R 3 1,
      frameBoundary R 3 0 e =
        frameSingle u 1 - frameSingle (stdUnimodularFrame R 3 0 (by omega)) 1 := by
  rcases col_unimod_frame u.2 0 with ⟨c, hc⟩
  let u3 : Fin 3 → R := ![u.1.cols 0 1, u.1.cols 0 2, u.1.cols 0 0]
  have hu3_uni : IsUnimodularVec u3 := by
    refine ⟨![c 1, c 2, c 0], ?_⟩
    have hc3 : c 0 * u.1.cols 0 0 + c 1 * u.1.cols 0 1 + c 2 * u.1.cols 0 2 = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    rw [Fin.sum_univ_three]
    change c 1 * u.1.cols 0 1 + c 2 * u.1.cols 0 2 + c 0 * u.1.cols 0 0 = 1
    linear_combination hc3
  rcases hsr.2 u3 hu3_uni with ⟨t, a_vec, ha_vec⟩
  have hab :
      a_vec 0 * (u.1.cols 0 1 + t 0 * u.1.cols 0 0) +
        a_vec 1 * (u.1.cols 0 2 + t 1 * u.1.cols 0 0) = 1 := by
    simpa [Fin.sum_univ_two, u3] using ha_vec
  let G₁ := glThreeEdgeOne (a_vec 0) (a_vec 1)
    (u.1.cols 0 1 + t 0 * u.1.cols 0 0) (u.1.cols 0 2 + t 1 * u.1.cols 0 0) hab
  let G₂ := glThreeEdgeTwo (u.1.cols 0 0) (u.1.cols 0 1) (u.1.cols 0 2)
    (t 0) (t 1) (a_vec 0) (a_vec 1) hab
  let E₁ : UnimodularFrame R 3 1 := G₁ • stdUnimodularFrame R 3 1 (by omega)
  let E₂ : UnimodularFrame R 3 1 := G₂ • stdUnimodularFrame R 3 1 (by omega)
  have hE1_f0 : unimodularFace 0 E₁ = unimodularFace 1 E₂ :=
    Subtype.ext <| PartialFrame.ext <| funext fun j => funext fun r => by
      fin_cases j
      change (G₁.val.mulVec (stdBasisVec R 3 1)) r = (G₂.val.mulVec (stdBasisVec R 3 0)) r
      rw [mulVec_stdBasis, mulVec_stdBasis]
      fin_cases r
      all_goals rfl
  have hE1_f1 : unimodularFace 1 E₁ = stdUnimodularFrame R 3 0 (by omega) :=
    Subtype.ext <| PartialFrame.ext <| funext fun j => funext fun r => by
      fin_cases j
      change (G₁.val.mulVec (stdBasisVec R 3 0)) r = stdBasisVec R 3 0 r
      rw [mulVec_stdBasis]
      fin_cases r
      all_goals rfl
  have hE2_f0 : unimodularFace 0 E₂ = u :=
    Subtype.ext <| PartialFrame.ext <| funext fun j => funext fun r => by
      fin_cases j
      change (G₂.val.mulVec (stdBasisVec R 3 1)) r = u.1.cols 0 r
      rw [mulVec_stdBasis]
      fin_cases r
      all_goals rfl
  refine ⟨frameSingle E₁ 1 + frameSingle E₂ 1, ?_⟩
  rw [map_add, frameBoundary_frameSingle, frameBoundary_frameSingle, Fin.sum_univ_two,
    Fin.sum_univ_two, hE1_f0, hE1_f1, hE2_f0]
  have hneg : ∀ x : UnimodularFrame R 3 0, frameSingle x (-1) = -frameSingle x 1 :=
    fun x => Finsupp.single_neg x 1
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, hneg]
  abel

/-- Explicit closed-form `FrameContraction R 3` at van der Kallen's `q = 0` Dedekind threshold
`N = dedekindBound 0 = 3` over any commutative ring with `HasStableRankLe R 2`. -/
noncomputable def srTwoCone3 {R : Type u} [CommRing R]
    (hsr : HasStableRankLe R 2) : FrameContraction R 3 where
  eta := Finsupp.singleAddHom (stdUnimodularFrame R 3 0 (by omega))
  homotopy
    | 0 =>
      Finsupp.liftAddHom fun u : UnimodularFrame R 3 0 =>
        let e := Classical.choose (exists_edge_rankThree hsr u)
        { toFun := fun c => c • e
          map_zero' := zero_smul ℤ e
          map_add' := fun x y => add_smul x y e }
    | _ + 1 => 0

/-- `srTwoCone3 hsr` satisfies `IsContractionUpTo` in degree `0`. -/
theorem isCone_srTwo3 {R : Type u} [CommRing R] (hsr : HasStableRankLe R 2) :
    IsContractionUpTo (srTwoCone3 hsr) 0 := by
  refine ⟨AddMonoidHom.ext_int (frameAugment_single R 3 _ 1),
    Finsupp.addHom_ext' fun u => AddMonoidHom.ext_int ?_, fun _ hk => by omega⟩
  change frameBoundary R 3 0 ((srTwoCone3 hsr).homotopy 0 (Finsupp.single u 1)) +
    (srTwoCone3 hsr).eta (frameAugment R 3 (Finsupp.single u 1)) = frameSingle u 1
  have h0 : (srTwoCone3 hsr).homotopy 0 (Finsupp.single u 1) =
      Classical.choose (exists_edge_rankThree hsr u) := by
    change (Finsupp.liftAddHom fun v : UnimodularFrame R 3 0 =>
      let e := Classical.choose (exists_edge_rankThree hsr v)
      { toFun := fun c => c • e
        map_zero' := zero_smul ℤ e
        map_add' := fun x y => add_smul x y e }) (Finsupp.single u 1) = _
    simp
  have heta : (srTwoCone3 hsr).eta (frameAugment R 3 (Finsupp.single u 1)) =
      frameSingle (stdUnimodularFrame R 3 0 (by omega)) 1 := by
    rw [frameAugment_single]
    rfl
  rw [h0, heta, Classical.choose_spec (exists_edge_rankThree hsr u), sub_add_cancel]

/-- Unconditional degree-`0` van der Kallen acyclicity over any Dedekind domain `R`: at
`N = dedekindBound 0 = 3`, `C_•(U(R^3))` is reduced acyclic in degree `0` (`ε` surjective and
`ker(ε) = im(∂_1)`). -/
theorem dedekind_acyclic0 (R : Type u) [CommRing R] [IsDedekindDomain R] :
    IsFrameAcyclic R (dedekindBound 0) 0 :=
  acyclic_of_cone (isCone_srTwo3 (dedekind_sr_le_two R))

/-! ### 6. Concrete Ground Realizations over `ℤ` (`N = 3`, Non-Pairwise-Coprime Vector) -/

/-- Invertible matrix in `GL_3(ℤ)` with pairwise non-coprime unimodular column `(6, 10, 15)`. -/
@[expose] def intGroundGL3 : Matrix.GeneralLinearGroup (Fin 3) ℤ where
  val := Matrix.of ![![6, 1, 0], ![10, 2, 1], ![15, 3, 1]]
  inv := Matrix.of ![![1, 1, -1], ![-5, -6, 6], ![0, 3, -2]]
  val_inv := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := Matrix.ext fun i j => by
    fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Non-standard unimodular vertex `(6, 10, 15) ∈ U_0(ℤ^3)` produced by `intGroundGL3`. -/
@[expose] def intGroundVertex : UnimodularFrame ℤ 3 0 :=
  intGroundGL3 • stdUnimodularFrame ℤ 3 0 (by omega)

/-- Non-trivial stabilizer element in `AffineBlockElem ℤ 1 2` with translation `[5, -3]`. -/
@[expose] def intAffineGround : AffineBlockElem ℤ 1 2 where
  trans := Matrix.of fun _ j => if j = 0 then 5 else -3
  linear :=
    { val := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0
      inv := Matrix.of fun i j => if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0
      val_inv := Matrix.ext fun i j => by
        fin_cases i
        all_goals fin_cases j
        all_goals simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := Matrix.ext fun i j => by
        fin_cases i
        all_goals fin_cases j
        all_goals simp [Matrix.mul_apply, Fin.sum_univ_two] }

/-- `intGroundVertex` is strictly distinct from the standard frame `(1, 0, 0) ∈ U_0(ℤ^3)`. -/
theorem intGroundVertex_ne_std :
    intGroundVertex ≠ stdUnimodularFrame ℤ 3 0 (by omega) := by
  intro heq
  have h0 := congr_fun (congrArg (fun u : UnimodularFrame ℤ 3 0 => u.1.cols 0) heq) 0
  change (intGroundGL3.val.mulVec (stdBasisVec ℤ 3 0)) 0 = 1 at h0
  rw [mulVec_stdBasis] at h0
  change (6 : ℤ) = 1 at h0
  omega

/-- Closed ground verification over `ℤ^3` on `intGroundVertex` and `intAffineGround`. -/
theorem int3_ground_check :
    intGroundVertex.1.cols 0 = ![6, 10, 15] ∧
      orbitStabEquiv ℤ 0 2 ((orbitStabEquiv ℤ 0 2).symm intGroundVertex) = intGroundVertex ∧
      stabEquivAffine ℤ 0 2 ((stabEquivAffine ℤ 0 2).symm intAffineGround) = intAffineGround ∧
      (frameSingle intGroundVertex 1 - frameSingle (stdUnimodularFrame ℤ 3 0 (by omega)) 1) ∈
        (frameBoundary ℤ 3 0).range := by
  refine ⟨?_, (orbitStabEquiv ℤ 0 2).apply_symm_apply intGroundVertex,
    (stabEquivAffine ℤ 0 2).apply_symm_apply intAffineGround, ?_⟩
  · ext r
    change (intGroundGL3.val.mulVec (stdBasisVec ℤ 3 0)) r = (![6, 10, 15] : Fin 3 → ℤ) r
    rw [mulVec_stdBasis]
    fin_cases r
    all_goals rfl
  · have hacyc : IsFrameAcyclic ℤ 3 0 := dedekind_acyclic0 ℤ
    rw [← hacyc.2.1, AddMonoidHom.mem_ker, map_sub, frameAugment_frameSingle,
      frameAugment_frameSingle, sub_self]

end PaperLib.NumberTheory.Iwasawa.HomologyStabilityRank.UnimodularFrameComplex
