/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ConstantDimCode
public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-!
# Lifted Rank-Metric Subspace Codes and Delsarte Rank Distribution

This module develops the Silva--Kschischang--Kötter lifting construction from matrix rank-metric
codes to constant-dimension Grassmann subspace codes and Delsarte's closed-form rank distribution
for linear Maximum Rank Distance (MRD) codes, proved under standard Lean axioms:

1. **Lifted matrix subspaces and subspace distance (`RankMetric.liftMatrixSubspace`)**:
   For an $m \times n$ matrix $A$ over a semiring $F$, `liftMatrixSubspace A` is the $F$-submodule
   of $m \oplus n \to F$ spanned by the rows of $[I_m \mid A]$, i.e., the image of
   $v \mapsto v \oplus (v A)$. Over a division ring $F$, `liftMatrixSubspace A` has dimension $|m|$
   (`RankMetric.finrank_liftMatrixSubspace`), and over a field $F$,
   $$\dim_F\bigl(\Lambda(A) \cap \Lambda(B)\bigr) = |m| - \mathrm{rank}(A - B), \qquad
     d_S\bigl(\Lambda(A), \Lambda(B)\bigr) = 2\,\mathrm{rank}(A - B)$$
   (`RankMetric.finrank_inf_liftMatrixSubspace`, `RankMetric.subspaceDist_liftMatrixSubspace`),
   yielding injectivity `RankMetric.liftMatrixSubspace_injective`.
2. **Lifted rank-metric codes and lower bounds on $A_q(n + m, n, 2d)$**:
   For $M \subseteq \mathrm{Mat}_{m \times n}(F)$, `RankMetric.liftedRankCode M` is the image of $M$
   under `liftMatrixSubspace`, preserving cardinality (`RankMetric.ncard_liftedRankCode`),
   having constant dimension $|m|$ (`RankMetric.isConstantDimCode_liftedRankCode`), and achieving
   minimum subspace distance at least $2d$ whenever $d \le d_{\mathrm{rk}}(M)$
   (`RankMetric.isMinDistCode_liftedRankCode`). Lifting an MRD code and instantiating with matrix
   Gabidulin codes yields the lower bound $q^{m(n - d + 1)} \le A_q(n + m, n, 2d)$ for
   $1 \le d \le n \le m$ (`RankMetric.le_maxCodeCard_of_isMRD`,
   `RankMetric.le_maxCodeCard_of_gabidulin`).
3. **Delsarte's rank distribution theorem for linear MRD codes**:
   For a matrix set $M$, `RankMetric.rankCount M r` counts matrices of rank $r$ in $M$. For a
   linear code $C$, `rankCount C r = 0` when $1 \le r < d_{\mathrm{rk}}(C)$
   (`RankMetric.rankCount_eq_zero_of_lt_minRankDist`). For a linear MRD code
   $C \le \mathrm{Mat}_{n \times n}(\mathbb{F}_q)$ of minimum rank distance $d$ and $d \le r \le n$,
   $$\bigl|\{A \in C : \mathrm{rank}(A) = r\}\bigr| =
     \binom{n}{r}_q \sum_{i = 0}^{r - d} (-1)^i q^{\binom{i}{2}} \binom{r}{i}_q
       \bigl(q^{n(r - d + 1 - i)} - 1\bigr)$$
   (`RankMetric.rankCount_eq_of_isMRD`), proved by double-counting pairs $(A, U)$ with
   $\mathrm{im}(A) \le U$ and applying $q$-binomial inversion.
4. **Concrete base-case evaluations**:
   Explicit evaluations over $\mathbb{F}_2$ for lifted subspaces, $A_2(4, 2, 4)$, and the rank
   distribution $(1, 9, 6)$ of $\mathrm{Mat}_{2 \times 2}(\mathbb{F}_2)$.

## Main definitions

* `RankMetric.liftMatrixSubspace`: row-space lifting map $A \mapsto \Lambda(A)$.
* `RankMetric.liftedRankCode`: lifted constant-dimension subspace code $\Lambda(M)$.
* `RankMetric.rankCount`: rank-$r$ weight count of a matrix code.

## Main results

* `RankMetric.liftMatrixSubspace_def`, `RankMetric.mem_liftMatrixSubspace_iff`,
  `RankMetric.sum_elim_mem_liftMatrixSubspace`, `RankMetric.finrank_liftMatrixSubspace`,
  `RankMetric.finrank_inf_liftMatrixSubspace`, `RankMetric.subspaceDist_liftMatrixSubspace`,
  `RankMetric.liftMatrixSubspace_injective`:
  membership, dimension, intersection dimension, subspace distance identity, and injectivity.
* `RankMetric.liftedRankCode_def`, `RankMetric.mem_liftedRankCode_iff`,
  `RankMetric.ncard_liftedRankCode`, `RankMetric.isConstantDimCode_liftedRankCode`,
  `RankMetric.isMinDistCode_liftedRankCode`, `RankMetric.le_maxCodeCard_of_isMRD`,
  `RankMetric.le_maxCodeCard_of_gabidulin`:
  lifted rank-metric subspace codes and MRD/Gabidulin lower bounds on $A_q(n + m, n, 2d)$.
* `RankMetric.rankCount_def`, `RankMetric.rankCount_eq_zero_of_lt_minRankDist`,
  `RankMetric.rankCount_eq_of_isMRD`:
  rank weight enumerator and Delsarte's exact rank distribution formula for linear MRD codes.
* `RankMetric.subspaceDist_liftMatrixSubspace_zero_one_zmod_two`,
  `RankMetric.four_le_maxCodeCard_zmod_two_fin_four_two_four`,
  `RankMetric.rankCount_top_zmod_two_fin_two`: concrete binary evaluations.

## References

* [D. Silva, F. R. Kschischang, and R. Kötter, *A Rank-Metric Approach to Error Control in
  Random Network Coding*][silva_kschischang_kotter2008], IEEE Trans. Inform. Theory **54** (2008),
  3951–3967, doi:10.1109/tit.2008.928291.
* [P. Delsarte, *Bilinear forms over a finite field, with applications to coding
  theory*][delsarte1978], J. Combin. Theory Ser. A **25** (1978), 226–241,
  doi:10.1016/0097-3165(78)90015-8.
* [W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*][huffman_pless2003],
  Cambridge University Press, Cambridge (2003), ISBN 978-0-521-78280-7.

## Tags

rank-metric code, subspace code, lifted rank-metric code, Gabidulin code, MRD code,
Delsarte rank distribution
-/

public section

open scoped Matrix

namespace RankMetric

/-! ### 1. Lifted Matrix Subspaces and Subspace Distance -/

section LiftMatrixSubspace

variable {m n F : Type*}

private def liftRowLinearMap [Fintype m] [Semiring F] (A : Matrix m n F) :
    (m → F) →ₗ[F] (m ⊕ n → F) where
  toFun v := Sum.elim v (v ᵥ* A)
  map_add' v w := by
    ext (i | j) <;> simp [Matrix.add_vecMul]
  map_smul' c v := by
    ext (i | j) <;> simp [Matrix.smul_vecMul]

private lemma liftRowLinearMap_apply [Fintype m] [Semiring F] (A : Matrix m n F) (v : m → F) :
    liftRowLinearMap A v = Sum.elim v (v ᵥ* A) := rfl

private lemma liftRowLinearMap_injective [Fintype m] [Semiring F] (A : Matrix m n F) :
    Function.Injective (liftRowLinearMap A) := by
  intro v w hvw
  ext i
  exact congr_fun hvw (Sum.inl i)

/-- The lifted subspace $\Lambda(A) \le (m \oplus n \to F)$ of an $m \times n$ matrix $A$,
defined as the image of the $F$-linear map $v \mapsto v \oplus (v A)$ (the row space of
$[I_m \mid A]$). -/
@[expose]
def liftMatrixSubspace [Fintype m] [Semiring F] (A : Matrix m n F) :
    Submodule F (m ⊕ n → F) :=
  LinearMap.range
    ({ toFun := fun v : m → F ↦ Sum.elim v (v ᵥ* A)
       map_add' := fun v w ↦ by ext (i | j) <;> simp [Matrix.add_vecMul]
       map_smul' := fun c v ↦ by ext (i | j) <;> simp [Matrix.smul_vecMul] } :
      (m → F) →ₗ[F] (m ⊕ n → F))

/-- Definitional unfolding of `RankMetric.liftMatrixSubspace`. -/
theorem liftMatrixSubspace_def [Fintype m] [Semiring F] (A : Matrix m n F) :
    liftMatrixSubspace A =
      LinearMap.range
        ({ toFun := fun v : m → F ↦ Sum.elim v (v ᵥ* A)
           map_add' := fun v w ↦ by ext (i | j) <;> simp [Matrix.add_vecMul]
           map_smul' := fun c v ↦ by ext (i | j) <;> simp [Matrix.smul_vecMul] } :
          (m → F) →ₗ[F] (m ⊕ n → F)) := rfl

private lemma liftMatrixSubspace_eq_range_liftRowLinearMap [Fintype m] [Semiring F]
    (A : Matrix m n F) :
    liftMatrixSubspace A = LinearMap.range (liftRowLinearMap A) := rfl

/-- Membership characterization of `RankMetric.liftMatrixSubspace`:
$x \in \Lambda(A)$ if and only if $x = v \oplus (v A)$ for some row vector $v : m \to F$. -/
theorem mem_liftMatrixSubspace_iff [Fintype m] [Semiring F] {A : Matrix m n F}
    {x : m ⊕ n → F} :
    x ∈ liftMatrixSubspace A ↔ ∃ v : m → F, Sum.elim v (v ᵥ* A) = x :=
  Iff.rfl

/-- Every lifted row vector $v \oplus (v A)$ belongs to `liftMatrixSubspace A`. -/
theorem sum_elim_mem_liftMatrixSubspace [Fintype m] [Semiring F] (A : Matrix m n F)
    (v : m → F) :
    Sum.elim v (v ᵥ* A) ∈ liftMatrixSubspace A :=
  ⟨v, rfl⟩

/-- Over a division ring $F$, the lifted subspace $\Lambda(A)$ has dimension $|m|$. -/
theorem finrank_liftMatrixSubspace [Fintype m] [DivisionRing F] (A : Matrix m n F) :
    Module.finrank F (liftMatrixSubspace A) = Fintype.card m := by
  rw [liftMatrixSubspace_eq_range_liftRowLinearMap,
    LinearMap.finrank_range_of_inj (liftRowLinearMap_injective A),
    Module.finrank_fintype_fun_eq_card]

private def liftInfEquivKer [Fintype m] [Field F] (A B : Matrix m n F) :
    LinearMap.ker (A - B)ᵀ.mulVecLin ≃ₗ[F] ↥(liftMatrixSubspace A ⊓ liftMatrixSubspace B) where
  toFun v :=
    ⟨liftRowLinearMap A v.1, by
      refine ⟨⟨v.1, rfl⟩, ⟨v.1, ?_⟩⟩
      have hv0 : (A - B)ᵀ.mulVec v.1 = 0 := LinearMap.mem_ker.mp v.2
      have hsub : v.1 ᵥ* A - v.1 ᵥ* B = 0 := by
        rw [← Matrix.vecMul_sub, ← Matrix.mulVec_transpose]
        exact hv0
      change Sum.elim v.1 (v.1 ᵥ* B) = Sum.elim v.1 (v.1 ᵥ* A)
      rw [← sub_eq_zero.mp hsub]⟩
  invFun x :=
    ⟨fun i ↦ x.1 (Sum.inl i), by
      rw [LinearMap.mem_ker]
      obtain ⟨⟨v, hv⟩, ⟨w, hw⟩⟩ := x.2
      have hvw : v = w := by
        ext i
        exact (congr_fun hv (Sum.inl i)).trans (congr_fun hw (Sum.inl i)).symm
      have hvx : (fun i ↦ x.1 (Sum.inl i)) = v := by
        ext i
        exact congr_fun hv.symm (Sum.inl i)
      rw [hvx, Matrix.mulVecLin_apply, Matrix.mulVec_transpose, Matrix.vecMul_sub, sub_eq_zero]
      ext j
      have hj := (congr_fun hv (Sum.inr j)).trans (congr_fun hw (Sum.inr j)).symm
      simpa [liftRowLinearMap_apply, hvw] using hj⟩
  left_inv v := by
    ext i
    rfl
  right_inv x := by
    obtain ⟨⟨v, hv⟩, _⟩ := x.2
    apply Subtype.ext
    have hvx : (fun i ↦ x.1 (Sum.inl i)) = v := by
      ext i
      exact congr_fun hv.symm (Sum.inl i)
    simpa [liftRowLinearMap_apply, hvx] using hv
  map_add' u v := Subtype.ext (map_add (liftRowLinearMap A) u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul (liftRowLinearMap A) c v.1)

/-- Over a field $F$, the intersection of two lifted subspaces satisfies
$\dim_F(\Lambda(A) \cap \Lambda(B)) = |m| - \mathrm{rank}(A - B)$. -/
theorem finrank_inf_liftMatrixSubspace [Fintype m] [Fintype n] [Field F] (A B : Matrix m n F) :
    Module.finrank F ↥(liftMatrixSubspace A ⊓ liftMatrixSubspace B) =
      Fintype.card m - (A - B).rank := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (A - B)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hrk : Module.finrank F (LinearMap.range (A - B)ᵀ.mulVecLin) = (A - B).rank := by
    rw [← Matrix.rank_transpose]
    rfl
  rw [← (liftInfEquivKer A B).finrank_eq]
  omega

/-- **Silva--Kschischang--Kötter subspace distance identity**: over a field $F$,
$d_S(\Lambda(A), \Lambda(B)) = 2\,\mathrm{rank}(A - B)$. -/
theorem subspaceDist_liftMatrixSubspace [Fintype m] [Fintype n] [Field F] (A B : Matrix m n F) :
    SubspaceCode.subspaceDist (liftMatrixSubspace A) (liftMatrixSubspace B) =
      2 * (A - B).rank := by
  rw [SubspaceCode.subspaceDist_eq_add_sub_two_mul, finrank_liftMatrixSubspace A,
    finrank_liftMatrixSubspace B, finrank_inf_liftMatrixSubspace A B]
  have hrk : (A - B).rank ≤ Fintype.card m := Matrix.rank_le_card_height (A - B)
  omega

/-- The lifting map $A \mapsto \Lambda(A)$ is injective on $m \times n$ matrices over any
semiring $F$. -/
theorem liftMatrixSubspace_injective [Fintype m] [Semiring F] :
    Function.Injective (liftMatrixSubspace (m := m) (n := n) (F := F)) := by
  classical
  intro A B hAB
  ext i j
  have hmem : Sum.elim (Pi.single i (1 : F)) ((Pi.single i (1 : F)) ᵥ* A) ∈
      liftMatrixSubspace B :=
    hAB ▸ sum_elim_mem_liftMatrixSubspace A (Pi.single i 1)
  obtain ⟨w, hw⟩ := mem_liftMatrixSubspace_iff.mp hmem
  have hw_eq : w = Pi.single i 1 := by
    ext i'
    exact congr_fun hw (Sum.inl i')
  have hj := congr_fun hw (Sum.inr j)
  rw [hw_eq] at hj
  simpa [Matrix.vecMul, Pi.single_apply] using hj.symm

end LiftMatrixSubspace

/-! ### 2. Lifted Rank-Metric Codes and Lower Bounds on $A_q(n + m, n, 2d)$ -/

section LiftedRankCode

variable {m n F : Type*}

/-- The lifted subspace code $\Lambda(M) = \{\Lambda(A) : A \in M\}$ associated to a set of
$m \times n$ matrices $M$. -/
@[expose]
def liftedRankCode [Fintype m] [Semiring F] (M : Set (Matrix m n F)) :
    Set (Submodule F (m ⊕ n → F)) :=
  liftMatrixSubspace '' M

/-- Definitional unfolding of `RankMetric.liftedRankCode`. -/
theorem liftedRankCode_def [Fintype m] [Semiring F] (M : Set (Matrix m n F)) :
    liftedRankCode M = liftMatrixSubspace '' M := rfl

/-- Membership characterization of `RankMetric.liftedRankCode`. -/
theorem mem_liftedRankCode_iff [Fintype m] [Semiring F] {M : Set (Matrix m n F)}
    {U : Submodule F (m ⊕ n → F)} :
    U ∈ liftedRankCode M ↔ ∃ A ∈ M, liftMatrixSubspace A = U :=
  Iff.rfl

/-- Lifting preserves code cardinality: $|\Lambda(M)| = |M|$. -/
theorem ncard_liftedRankCode [Fintype m] [Semiring F] (M : Set (Matrix m n F)) :
    (liftedRankCode M).ncard = M.ncard :=
  Set.ncard_image_of_injective M liftMatrixSubspace_injective

/-- Over a division ring $F$, every lifted matrix code $\Lambda(M)$ is a constant-dimension
$|m|$ subspace code. -/
theorem isConstantDimCode_liftedRankCode [Fintype m] [DivisionRing F] (M : Set (Matrix m n F)) :
    SubspaceCode.IsConstantDimCode (Fintype.card m) (liftedRankCode M) := by
  rintro _ ⟨A, _, rfl⟩
  exact finrank_liftMatrixSubspace A

/-- Over a field $F$, if a matrix code $M$ satisfies $d \le d_{\mathrm{rk}}(M)$, then its lifted
subspace code $\Lambda(M)$ has minimum subspace distance at least $2d$. -/
theorem isMinDistCode_liftedRankCode [Fintype m] [Fintype n] [Field F]
    {M : Set (Matrix m n F)} {d : ℕ} (hM : d ≤ minRankDist M) :
    SubspaceCode.IsMinDistCode (2 * d) (liftedRankCode M) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
  have hAB : A ≠ B := fun h ↦ hne (congrArg liftMatrixSubspace h)
  rw [subspaceDist_liftMatrixSubspace A B]
  refine Nat.mul_le_mul_left 2 (hM.trans ?_)
  rw [minRankDist_def]
  exact Nat.sInf_le ⟨A, hA, B, hB, hAB, rfl⟩

/-- Lifting a linear MRD code $C \le \mathrm{Mat}_{m \times n}(F)$ with $|m| \le |n|$ yields
$q^{|n|(|m| - d + 1)} \le A_q(|m| + |n|, |m|, 2d)$. -/
theorem le_maxCodeCard_of_isMRD [Field F] [Fintype F] [Fintype m] [Fintype n]
    {C : Submodule F (Matrix m n F)} (hC : IsMRD C)
    (hmn : Fintype.card m ≤ Fintype.card n) :
    Fintype.card F ^
        (Fintype.card n *
          (Fintype.card m - minRankDist (C : Set (Matrix m n F)) + 1)) ≤
      SubspaceCode.maxCodeCard F (m ⊕ n → F) (Fintype.card m)
        (2 * minRankDist (C : Set (Matrix m n F))) := by
  have hdim : SubspaceCode.IsConstantDimCode (Fintype.card m)
      (liftedRankCode (C : Set (Matrix m n F))) :=
    isConstantDimCode_liftedRankCode (C : Set (Matrix m n F))
  have hdist : SubspaceCode.IsMinDistCode (2 * minRankDist (C : Set (Matrix m n F)))
      (liftedRankCode (C : Set (Matrix m n F))) :=
    isMinDistCode_liftedRankCode le_rfl
  have hle := hdim.ncard_le_maxCodeCard hdist
  have : Finite C := Finite.of_injective Subtype.val Subtype.val_injective
  cases nonempty_fintype C
  have hcard_C : (C : Set (Matrix m n F)).ncard =
      Fintype.card F ^ (Fintype.card n *
        (Fintype.card m - minRankDist (C : Set (Matrix m n F)) + 1)) := by
    have h1 : (C : Set (Matrix m n F)).ncard = Fintype.card C := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl C)
    rw [h1, Module.card_eq_pow_finrank (K := F) (V := C), hC.finrank_eq,
      max_eq_right hmn, min_eq_left hmn]
  rwa [ncard_liftedRankCode, hcard_C] at hle

/-- **Gabidulin lower bound on extremal constant-dimension subspace codes**: for any finite field
$F$ of cardinality $q$ and integers $1 \le d \le n \le m$,
$q^{m(n - d + 1)} \le A_q(n + m, n, 2d)$. -/
theorem le_maxCodeCard_of_gabidulin (F : Type*) [Field F] [Fintype F] {d n m : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hnm : n ≤ m) :
    Fintype.card F ^ (m * (n - d + 1)) ≤
      SubspaceCode.maxCodeCard F (Fin (n + m) → F) n (2 * d) := by
  -- Step 1: Embed `F` into an `m`-dimensional extension `E` and form a Gabidulin code.
  obtain ⟨p, hchar, r, hp, hcardF⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have : Algebra (ZMod p) F := ZMod.algebra F p
  have hm1 : 1 ≤ m := hd.trans (hdn.trans hnm)
  have hrm_ne : (r : ℕ) * m ≠ 0 := Nat.mul_ne_zero r.ne_zero (by omega)
  let E := GaloisField p ((r : ℕ) * m)
  have hfinF : Module.finrank (ZMod p) F = r := by
    have hpow := FiniteField.pow_finrank_eq_card p F
    rw [hcardF] at hpow
    exact Nat.pow_right_injective hp.one_lt hpow
  have hfinE : Module.finrank (ZMod p) E = (r : ℕ) * m := GaloisField.finrank p hrm_ne
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := E)
    ⟨m, by rw [hfinF, hfinE]⟩
  algebraize [φ.toRingHom]
  have hfinFE : Module.finrank F E = m := by
    have hmul := Module.finrank_mul_finrank (ZMod p) F E
    rw [hfinF, hfinE] at hmul
    exact Nat.eq_of_mul_eq_mul_left r.pos hmul
  let γ : Module.Basis (Fin m) F E := (Module.finBasis F E).reindex (finCongr hfinFE)
  let g : Fin n → E := fun i ↦ γ (Fin.castLE hnm i)
  have hg : LinearIndependent F g :=
    γ.linearIndependent.comp (Fin.castLE hnm) (Fin.castLE_injective hnm)
  let κ : ℕ := n - d + 1
  have hκ1 : 1 ≤ κ := by omega
  have hκn : κ ≤ Fintype.card (Fin n) := by simp [κ]; omega
  let C : Submodule F (Matrix (Fin m) (Fin n) F) := matrixGabidulinCode γ g κ
  have hmindist : minRankDist (C : Set (Matrix (Fin m) (Fin n) F)) = d := by
    rw [minRankDist_matrixGabidulinCode γ hg hκ1 hκn]
    simp only [Fintype.card_fin, κ]
    omega
  -- Step 2: Transpose `C` to an `n × m` linear MRD code `C'` and lift it.
  let tr : Matrix (Fin m) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin m) F :=
    { toFun := Matrix.transpose
      invFun := Matrix.transpose
      left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c X ↦ Matrix.transpose_smul c X }
  let C' : Submodule F (Matrix (Fin n) (Fin m) F) := C.map tr.toLinearMap
  have hfinC' : Module.finrank F C' = m * (n - d + 1) := by
    rw [LinearEquiv.finrank_map_eq, finrank_matrixGabidulinCode γ hg hκn, Fintype.card_fin]
  have hmindistC' : minRankDist (C' : Set (Matrix (Fin n) (Fin m) F)) = d := by
    rw [minRankDist_submodule_eq_sInf_rank, ← hmindist, minRankDist_submodule_eq_sInf_rank]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq, C', Submodule.mem_map, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨X, hX, rfl⟩, hne, hk⟩
      refine ⟨X, hX, fun h0 ↦ hne (by simp [tr, h0]), ?_⟩
      change Xᵀ.rank = k at hk
      rwa [Matrix.rank_transpose] at hk
    · rintro ⟨X, hX, hne, hk⟩
      refine ⟨Xᵀ, ⟨X, hX, rfl⟩, fun h0 ↦ hne (by simpa [tr] using congrArg Matrix.transpose h0), ?_⟩
      exact (Matrix.rank_transpose X).trans hk
  have hmrdC' : IsMRD C' := by
    refine ⟨?_, ?_⟩
    · intro hbot
      have h0 := congrArg (fun S : Submodule F (Matrix (Fin n) (Fin m) F) ↦ Module.finrank F S) hbot
      rw [hfinC', finrank_bot] at h0
      have hpos : 0 < m * (n - d + 1) := Nat.mul_pos hm1 hκ1
      omega
    · rw [hfinC', hmindistC', Fintype.card_fin, Fintype.card_fin, max_eq_right hnm, min_eq_left hnm]
  have hbound := le_maxCodeCard_of_isMRD hmrdC' (by simp [hnm])
  rw [Fintype.card_fin, Fintype.card_fin, hmindistC'] at hbound
  let e : (Fin n ⊕ Fin m → F) ≃ₗ[F] (Fin (n + m) → F) :=
    LinearEquiv.piCongrLeft' F (fun _ ↦ F) finSumFinEquiv
  rwa [SubspaceCode.maxCodeCard_congr e n (2 * d)] at hbound

end LiftedRankCode

/-! ### 3. Delsarte's Rank Distribution Theorem for Linear MRD Codes -/

section DelsarteRankDistribution

variable {m n R F : Type*}

/-- The rank weight count $A_r(M) = |\{A \in M : \mathrm{rank}(A) = r\}|$ of a matrix set
$M \subseteq \mathrm{Mat}_{m \times n}(R)$. -/
@[expose]
noncomputable def rankCount [Fintype n] [CommRing R] (M : Set (Matrix m n R)) (r : ℕ) : ℕ :=
  {A ∈ M | A.rank = r}.ncard

/-- Definitional unfolding of `RankMetric.rankCount`. -/
theorem rankCount_def [Fintype n] [CommRing R] (M : Set (Matrix m n R)) (r : ℕ) :
    rankCount M r = {A ∈ M | A.rank = r}.ncard := rfl

/-- For a linear matrix code $C$, `rankCount C r = 0` whenever $1 \le r < d_{\mathrm{rk}}(C)$. -/
theorem rankCount_eq_zero_of_lt_minRankDist [Fintype n] [Field F]
    (C : Submodule F (Matrix m n F)) {r : ℕ} (hr1 : 1 ≤ r)
    (hr : r < minRankDist (C : Set (Matrix m n F))) :
    rankCount (C : Set (Matrix m n F)) r = 0 := by
  rw [rankCount_def]
  have hemp : {A ∈ (C : Set (Matrix m n F)) | A.rank = r} = ∅ := by
    ext A
    constructor
    · rintro ⟨hAC, hrA⟩
      have hAne : A ≠ 0 := by
        rintro rfl
        rw [Matrix.rank_zero] at hrA
        exact Nat.not_lt_of_ge hr1 (hrA ▸ Nat.zero_lt_one)
      exact Nat.not_le_of_gt hr (hrA ▸ minRankDist_le_rank_of_mem hAC hAne)
    · rintro ⟨⟩
  rw [hemp, Set.ncard_empty]

private lemma qBinom_mul_qBinom_eq {R : Type*} [CommSemiring R] (q : R) :
    ∀ {n s r : ℕ}, r ≤ s → s ≤ n →
      qBinom q n s * qBinom q s r = qBinom q n r * qBinom q (n - r) (s - r)
  | 0, s, r, hrs, hsn => by
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hsn
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    simp
  | n + 1, s, 0, _, _ => by
    simp
  | n + 1, s, r + 1, hrs, hsn => by
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · simp
    · rcases eq_or_lt_of_le hsn with rfl | hsn_lt
      · simp
      · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        have hrs' : r + 1 ≤ s' := Nat.lt_succ_iff.mp hlt
        have hsn' : s' ≤ n := (Nat.lt_of_succ_lt_succ hsn_lt).le
        have ih1 := qBinom_mul_qBinom_eq q (Nat.le_succ_of_le hrs') (Nat.le_of_lt_succ hsn_lt)
        have ih2 := qBinom_mul_qBinom_eq q hrs' hsn'
        have ih3 := qBinom_mul_qBinom_eq q (Nat.le_of_succ_le hrs') hsn'
        have hexp : s' + 1 = (r + 1) + (s' - r) := by omega
        have hsub1 : s' - (r + 1) + 1 = s' - r := by omega
        have hsub2 : n - (r + 1) + 1 = n - r := by omega
        calc qBinom q (n + 1) (s' + 1) * qBinom q (s' + 1) (r + 1)
            = (q ^ (s' + 1) * qBinom q n (s' + 1) + qBinom q n s') *
                qBinom q (s' + 1) (r + 1) := by
              rw [qBinom_succ_succ]
          _ = q ^ (s' + 1) * (qBinom q n (s' + 1) * qBinom q (s' + 1) (r + 1)) +
                q ^ (r + 1) * (qBinom q n s' * qBinom q s' (r + 1)) +
                qBinom q n s' * qBinom q s' r := by
              rw [add_mul, qBinom_succ_succ q s' r, mul_add]
              ring
          _ = q ^ (s' + 1) * (qBinom q n (r + 1) * qBinom q (n - (r + 1)) (s' + 1 - (r + 1))) +
                q ^ (r + 1) * (qBinom q n (r + 1) * qBinom q (n - (r + 1)) (s' - (r + 1))) +
                qBinom q n r * qBinom q (n - r) (s' - r) := by
              rw [ih1, ih2, ih3]
          _ = qBinom q n (r + 1) * q ^ (r + 1) *
                (q ^ (s' - r) * qBinom q (n - (r + 1)) (s' - r) +
                  qBinom q (n - (r + 1)) (s' - (r + 1))) +
                qBinom q n r * qBinom q (n - r) (s' - r) := by
              rw [Nat.succ_sub_succ_eq_sub, hexp, pow_add]
              ring
          _ = (q ^ (r + 1) * qBinom q n (r + 1) + qBinom q n r) *
                qBinom q (n - r) (s' - r) := by
              have hstep : q ^ (s' - r) * qBinom q (n - (r + 1)) (s' - r) +
                  qBinom q (n - (r + 1)) (s' - (r + 1)) = qBinom q (n - r) (s' - r) := by
                rw [← hsub1, ← hsub2, qBinom_succ_succ]
              rw [hstep]
              ring
          _ = qBinom q (n + 1) (r + 1) * qBinom q (n + 1 - (r + 1)) (s' + 1 - (r + 1)) := by
              rw [qBinom_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub]

private lemma qBinom_inversion_formula {R : Type*} [CommRing R] (q : R) (f h : ℕ → R)
    {n d r : ℕ} (hdr : d ≤ r) (hrn : r ≤ n)
    (hrel : ∀ s : ℕ, d ≤ s → s ≤ r →
      (∑ t ∈ Finset.Icc d s, qBinom q (n - t) (s - t) * f t) = qBinom q n s * h s) :
    f r =
      qBinom q n r *
        ∑ i ∈ Finset.range (r - d + 1),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q r i * h (r - i) := by
  -- Step 1: Expand `qBinom q n r * qBinom q r i * h (r - i)` via `hrel` at `s = r - i`.
  have hrewrite :
      qBinom q n r *
        (∑ i ∈ Finset.range (r - d + 1),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q r i * h (r - i)) =
      ∑ i ∈ Finset.range (r - d + 1),
        (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
          ∑ t ∈ Finset.Icc d (r - i), qBinom q (n - t) (r - i - t) * f t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hird : i ≤ r - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hir : i ≤ r := by omega
    have hprod : qBinom q n r * qBinom q r i =
        qBinom q n (r - i) * qBinom q (n - (r - i)) i := by
      have h1 := qBinom_mul_qBinom_eq q (n := n) (s := r) (r := r - i) (by omega) hrn
      have hsym1 : qBinom q r (r - i) = qBinom q r i := qBinom_symm q hir
      have hsym2 : qBinom q (n - (r - i)) (r - (r - i)) = qBinom q (n - (r - i)) i := by
        rw [(by omega : r - (r - i) = i)]
      rwa [hsym1, hsym2] at h1
    rw [hrel (r - i) (by omega) (by omega)]
    calc qBinom q n r * ((-1 : R) ^ i * q ^ (i.choose 2) * qBinom q r i * h (r - i))
        = (-1 : R) ^ i * q ^ (i.choose 2) * (qBinom q n r * qBinom q r i) * h (r - i) := by ring
      _ = (-1 : R) ^ i * q ^ (i.choose 2) *
            (qBinom q n (r - i) * qBinom q (n - (r - i)) i) * h (r - i) := by rw [hprod]
      _ = (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
            (qBinom q n (r - i) * h (r - i)) := by ring
  rw [hrewrite]
  -- Step 2: Swap the summation order over `(i, t)` and collapse via alternating `qBinom` sum.
  have hswap :
      (∑ i ∈ Finset.range (r - d + 1),
        ∑ t ∈ Finset.Icc d (r - i),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
            (qBinom q (n - t) (r - i - t) * f t)) =
      ∑ t ∈ Finset.Icc d r,
        ∑ i ∈ Finset.range (r - t + 1),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
            (qBinom q (n - t) (r - i - t) * f t) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · rintro ⟨i, t⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · rintro ⟨i₁, t₁⟩ _ ⟨i₂, t₂⟩ _ heq
      cases heq
      rfl
    · rintro ⟨t, i⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
      rcases hp with ⟨⟨hdt, htr⟩, hirt⟩
      refine ⟨⟨i, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        Finset.mem_Icc.mpr ⟨hdt, by dsimp only; omega⟩⟩, rfl⟩
    · rintro ⟨_, _⟩ _
      rfl
  simp_rw [Finset.mul_sum]
  rw [hswap]
  have hinner :
      ∀ t ∈ Finset.Icc d r,
        (∑ i ∈ Finset.range (r - t + 1),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
            (qBinom q (n - t) (r - i - t) * f t)) =
        if t = r then f r else 0 := by
    intro t ht
    obtain ⟨_, htr⟩ := Finset.mem_Icc.mp ht
    have hcoeff :
        ∀ i ∈ Finset.range (r - t + 1),
          (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
            (qBinom q (n - t) (r - i - t) * f t) =
          qBinom q (n - t) (r - t) * f t *
            ((-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (r - t) i) := by
      intro i hi
      have hirt : i ≤ r - t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hprod' := qBinom_mul_qBinom_eq q (n := n - t) (s := r - t) (r := r - t - i)
        (by omega) (by omega)
      have hsub_eq1 : n - t - (r - t - i) = n - (r - i) := by omega
      have hsub_eq2 : r - t - (r - t - i) = i := by omega
      have hsym_rt : qBinom q (r - t) (r - t - i) = qBinom q (r - t) i :=
        qBinom_symm q hirt
      rw [hsub_eq1, hsub_eq2, hsym_rt] at hprod'
      have hidx : r - t - i = r - i - t := by omega
      rw [hidx] at hprod'
      calc (-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (n - (r - i)) i *
              (qBinom q (n - t) (r - i - t) * f t)
          = (-1 : R) ^ i * q ^ (i.choose 2) *
              (qBinom q (n - t) (r - i - t) * qBinom q (n - (r - i)) i) * f t := by ring
        _ = (-1 : R) ^ i * q ^ (i.choose 2) *
              (qBinom q (n - t) (r - t) * qBinom q (r - t) i) * f t := by rw [← hprod']
        _ = qBinom q (n - t) (r - t) * f t *
              ((-1 : R) ^ i * q ^ (i.choose 2) * qBinom q (r - t) i) := by ring
    rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum,
      Submodule.sum_neg_one_pow_mul_pow_choose_two_mul_qBinom]
    split_ifs with hrt0 htr_eq
    · subst htr_eq
      rw [Nat.sub_self, qBinom_zero_right, mul_one, one_mul]
    · exfalso
      omega
    · exfalso
      omega
    · ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.Icc d r) r (fun _ ↦ f r)]
  simp [hdr]

private def colSpaceBoundedSubmodule {F : Type*} [Field F] {n : ℕ}
    (U : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | ∀ j : Fin n, A.col j ∈ U}
  zero_mem' _ := U.zero_mem
  add_mem' hA hB j := U.add_mem (hA j) (hB j)
  smul_mem' c _ hA j := U.smul_mem c (hA j)

private lemma mem_colSpaceBoundedSubmodule_entries {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ colSpaceBoundedSubmodule U ↔ ∀ j : Fin n, A.col j ∈ U :=
  Iff.rfl

private lemma mem_colSpaceBoundedSubmodule_iff {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {A : Matrix (Fin n) (Fin n) F} :
    A ∈ colSpaceBoundedSubmodule U ↔ LinearMap.range A.mulVecLin ≤ U := by
  refine ⟨fun hA _ ⟨v, hv⟩ ↦ hv ▸ ?_, fun hA j ↦ ?_⟩
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
    refine U.sum_mem fun j _ ↦ ?_
    rw [op_smul_eq_smul]
    exact U.smul_mem (v j) (hA j)
  · have hcol : A.col j = A.mulVecLin (Pi.single j 1) := by
      ext i
      simp [Matrix.mulVec_single]
    rw [hcol]
    exact hA ⟨Pi.single j 1, rfl⟩

private lemma finrank_colSpaceBoundedSubmodule {F : Type*} [Field F] {n : ℕ}
    (U : Submodule F (Fin n → F)) :
    Module.finrank F (colSpaceBoundedSubmodule U) = n * Module.finrank F U := by
  let e : colSpaceBoundedSubmodule U ≃ₗ[F] (Fin n → U) :=
    { toFun := fun A j ↦ ⟨A.1.col j, A.2 j⟩
      invFun := fun f ↦ ⟨fun i j ↦ (f j).1 i, fun j ↦ (f j).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma finrank_inf_colSpaceBoundedSubmodule_of_isMRD {F : Type*} [Field F] {n : ℕ}
    {C : Submodule F (Matrix (Fin n) (Fin n) F)} (hC : IsMRD C)
    {U : Submodule F (Fin n → F)}
    (hdU : minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) ≤ Module.finrank F U) :
    Module.finrank F ↥(C ⊓ colSpaceBoundedSubmodule U) =
      n * (Module.finrank F U - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1) := by
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) F))
  set s := Module.finrank F U
  have hd1 : 1 ≤ d := minRankDist_pos_of_ne_bot hC.ne_bot
  have hsn : s ≤ n := by
    simpa [s] using Submodule.finrank_le U
  -- Step 1: Map `C ⊓ colSpaceBoundedSubmodule U` into `Matrix (Fin n) (Fin s) F`.
  let φ : U ≃ₗ[F] (Fin s → F) :=
    LinearEquiv.ofFinrankEq U (Fin s → F) (by simp [s])
  let Ψ : ↥(C ⊓ colSpaceBoundedSubmodule U) →ₗ[F] Matrix (Fin n) (Fin s) F :=
    { toFun := fun A i j ↦ φ ⟨A.1.col i, A.2.2 i⟩ j
      map_add' := fun A B ↦ by
        ext i j
        have hcol : (⟨(A.1 + B.1).col i, (A + B).2.2 i⟩ : U) =
            ⟨A.1.col i, A.2.2 i⟩ + ⟨B.1.col i, B.2.2 i⟩ := by
          ext k
          rfl
        change φ ⟨(A.1 + B.1).col i, (A + B).2.2 i⟩ j =
          φ ⟨A.1.col i, A.2.2 i⟩ j + φ ⟨B.1.col i, B.2.2 i⟩ j
        rw [hcol, map_add, Pi.add_apply]
      map_smul' := fun c A ↦ by
        ext i j
        have hcol : (⟨(c • A.1).col i, (c • A).2.2 i⟩ : U) =
            c • ⟨A.1.col i, A.2.2 i⟩ := by
          ext k
          rfl
        change φ ⟨(c • A.1).col i, (c • A).2.2 i⟩ j = c • φ ⟨A.1.col i, A.2.2 i⟩ j
        rw [hcol, map_smul, Pi.smul_apply] }
  have hΨ_rank : ∀ A : ↥(C ⊓ colSpaceBoundedSubmodule U), (Ψ A).rank = A.1.rank := by
    intro A
    have hleU : LinearMap.range A.1.mulVecLin ≤ U := mem_colSpaceBoundedSubmodule_iff.mp A.2.2
    have hmul : ∀ v : Fin n → F, ((Ψ A)ᵀ).mulVec v = φ ⟨A.1.mulVec v, hleU ⟨v, rfl⟩⟩ := by
      intro v
      ext j
      have hvec : (⟨A.1.mulVec v, hleU ⟨v, rfl⟩⟩ : U) =
          ∑ i : Fin n, v i • ⟨A.1.col i, A.2.2 i⟩ := by
        ext k
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec, map_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n,
          v i * Ψ A i j = φ ⟨v i • A.1.col i, U.smul_mem (v i) (A.2.2 i)⟩ j := by
        intro i
        have hsmul : (⟨v i • A.1.col i, U.smul_mem (v i) (A.2.2 i)⟩ : U) =
            v i • ⟨A.1.col i, A.2.2 i⟩ := rfl
        change v i * φ ⟨A.1.col i, A.2.2 i⟩ j =
          φ ⟨v i • A.1.col i, U.smul_mem (v i) (A.2.2 i)⟩ j
        rw [hsmul, map_smul, Pi.smul_apply, smul_eq_mul]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using
        Finset.sum_congr rfl fun i _ ↦ hterm i
    have hrange : LinearMap.range ((Ψ A)ᵀ).mulVecLin =
        ((LinearMap.range A.1.mulVecLin).comap U.subtype).map φ.toLinearMap := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mem_comap,
        Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨⟨A.1.mulVec v, hleU ⟨v, rfl⟩⟩, ⟨v, rfl⟩, (hmul v).symm⟩
      · rintro ⟨u, ⟨v, hv⟩, rfl⟩
        refine ⟨v, ?_⟩
        have hmul' : ((Ψ A)ᵀ).mulVecLin v = φ ⟨A.1.mulVec v, hleU ⟨v, rfl⟩⟩ := hmul v
        rw [hmul']
        congr 1
        ext k
        exact congr_fun hv k
    have hdim1 : Module.finrank F (LinearMap.range ((Ψ A)ᵀ).mulVecLin) =
        Module.finrank F ((LinearMap.range A.1.mulVecLin).comap U.subtype) := by
      rw [hrange]
      exact LinearEquiv.finrank_map_eq φ _
    have hdim2 : Module.finrank F ((LinearMap.range A.1.mulVecLin).comap U.subtype) =
        Module.finrank F (LinearMap.range A.1.mulVecLin) := by
      have hmap_eq :=
        (Submodule.equivMapOfInjective U.subtype U.injective_subtype
          ((LinearMap.range A.1.mulVecLin).comap U.subtype)).finrank_eq
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hleU] at hmap_eq
      exact hmap_eq
    rw [← Matrix.rank_transpose]
    change Module.finrank F (LinearMap.range ((Ψ A)ᵀ).mulVecLin) = A.1.rank
    rw [hdim1, hdim2]
    rfl
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro A hA0
    apply Subtype.ext
    have hrk0 : A.1.rank = 0 := by
      rw [← hΨ_rank A, hA0, Matrix.rank_zero]
    ext i j
    have hcol : A.1.mulVec (Pi.single j 1) = 0 :=
      (Submodule.mem_bot F).mp ((Submodule.finrank_eq_zero.mp hrk0) ▸ ⟨Pi.single j 1, rfl⟩)
    simpa [Matrix.mulVec_single] using congr_fun hcol i
  -- Step 2: Combine the Singleton upper bound on `LinearMap.range Ψ` with Grassmann's formula.
  have hle : Module.finrank F ↥(C ⊓ colSpaceBoundedSubmodule U) ≤ n * (s - d + 1) := by
    have hrange_bound := finrank_le_card_mul_sub_of_forall_rank_ge (C := LinearMap.range Ψ) hd1 ?_
    · rw [LinearMap.finrank_range_of_inj hΨ_inj, Fintype.card_fin, Fintype.card_fin]
        at hrange_bound
      exact hrange_bound
    · rintro _ ⟨A, rfl⟩ hne
      have hAne : A ≠ 0 := fun h ↦ hne (by simp [h])
      have hA1 : A.1 ≠ 0 := fun h ↦ hAne (Subtype.ext h)
      rw [hΨ_rank A]
      exact minRankDist_le_rank_of_mem A.2.1 hA1
  have hge : n * (s - d + 1) ≤ Module.finrank F ↥(C ⊓ colSpaceBoundedSubmodule U) := by
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq C (colSpaceBoundedSubmodule U)
    have hsup : Module.finrank F ↥(C ⊔ colSpaceBoundedSubmodule U) ≤ n * n := by
      have htop : Module.finrank F (Matrix (Fin n) (Fin n) F) = n * n := by
        rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]
      exact htop ▸ Submodule.finrank_le _
    have hCdim : Module.finrank F C = n * (n - d + 1) := by
      simpa [d] using hC.finrank_eq
    have hs_eq : Module.finrank F U = s := rfl
    rw [hCdim, finrank_colSpaceBoundedSubmodule, hs_eq] at hgrass
    have hid : n * (n - d + 1) + n * s = n * n + n * (s - d + 1) := by
      calc n * (n - d + 1) + n * s
          = n * ((n - d + 1) + s) := by ring
        _ = n * (n + (s - d + 1)) := by congr 1; omega
        _ = n * n + n * (s - d + 1) := by ring
    omega
  exact le_antisymm hle hge

private lemma card_colSpaceBounded_ne_zero_eq [Field F] [Fintype F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin n) F)) (hC : IsMRD C)
    (U : Submodule F (Fin n → F)) (hUs : Module.finrank F U = s)
    (hds : minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) ≤ s)
    [DecidablePred fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ C ∧ A ≠ 0]
    [DecidablePred fun A : Matrix (Fin n) (Fin n) F ↦ ∀ j : Fin n, A.col j ∈ U] :
    ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ C ∧ A ≠ 0).filter
      fun A ↦ ∀ j : Fin n, A.col j ∈ U).card =
      Fintype.card F ^ (n * (s - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1)) - 1 := by
  classical
  let Cne := Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ C ∧ A ≠ 0
  let W := C ⊓ colSpaceBoundedSubmodule U
  have hW_card : (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ W).card =
      Fintype.card F ^ (n * (s - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1)) := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := F) (V := W),
      finrank_inf_colSpaceBoundedSubmodule_of_isMRD hC (hUs.symm ▸ hds), hUs]
  have hsplit :
      (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ W) =
        insert 0 (Cne.filter fun A ↦ ∀ j : Fin n, A.col j ∈ U) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Cne, W,
      Submodule.mem_inf, mem_colSpaceBoundedSubmodule_entries]
    by_cases hA0 : A = 0
    · subst hA0
      simp only [true_or, iff_true]
      exact ⟨C.zero_mem, fun _ ↦ U.zero_mem⟩
    · simp [hA0]
  have h0_notMem : (0 : Matrix (Fin n) (Fin n) F) ∉
      Cne.filter fun A ↦ ∀ j : Fin n, A.col j ∈ U := by
    simp [Cne]
  have hcard_eq :
      ((Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ C ∧ A ≠ 0).filter
        fun A ↦ ∀ j : Fin n, A.col j ∈ U).card =
        (Cne.filter fun A ↦ ∀ j : Fin n, A.col j ∈ U).card := by
    congr 1
  rw [hcard_eq]
  rw [hsplit, Finset.card_insert_of_notMem h0_notMem] at hW_card
  omega

private lemma card_subspaces_containing_cols_eq [Field F] [Fintype F] {n s t : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hAt : A.rank = t) (hts : t ≤ s)
    [DecidablePred fun U : Submodule F (Fin n → F) ↦ Module.finrank F U = s]
    [DecidablePred fun U : Submodule F (Fin n → F) ↦ ∀ j : Fin n, A.col j ∈ U] :
    ((Finset.univ.filter fun U : Submodule F (Fin n → F) ↦ Module.finrank F U = s).filter
      fun U ↦ ∀ j : Fin n, A.col j ∈ U).card =
      qBinom (Fintype.card F) (n - t) (s - t) := by
  classical
  let u := LinearMap.range A.mulVecLin
  have hu_dim : Module.finrank F u = t := hAt
  have hiff : ∀ U : Submodule F (Fin n → F), (∀ j : Fin n, A.col j ∈ U) ↔ u ≤ U :=
    fun U ↦ (mem_colSpaceBoundedSubmodule_entries (U := U) (A := A)).symm.trans
      (mem_colSpaceBoundedSubmodule_iff (U := U) (A := A))
  have heq_filter :
      ((Finset.univ.filter fun U : Submodule F (Fin n → F) ↦ Module.finrank F U = s).filter
        fun U ↦ ∀ j : Fin n, A.col j ∈ U) =
        Finset.univ.filter fun U : Submodule F (Fin n → F) ↦
          u ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F u + (s - t) := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top, hiff]
    rw [hu_dim]
    constructor
    · rintro ⟨hUs, hle⟩
      exact ⟨hle, by omega⟩
    · rintro ⟨hle, hUs⟩
      exact ⟨by omega, hle⟩
  rw [heq_filter, Submodule.card_le_and_le_and_finrank_eq (le_top : u ≤ (⊤ : Submodule F _))
    (s - t)]
  simp [hu_dim]

private lemma sum_rankCount_mul_qBinom_eq_of_isMRD [Field F] [Fintype F] {n s : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin n) F)) (hC : IsMRD C)
    (hds : minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) ≤ s) :
    (∑ t ∈ Finset.Icc (minRankDist (C : Set (Matrix (Fin n) (Fin n) F))) s,
      qBinom (Fintype.card F) (n - t) (s - t) *
        rankCount (C : Set (Matrix (Fin n) (Fin n) F)) t) =
      qBinom (Fintype.card F) n s *
        (Fintype.card F ^
          (n * (s - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1)) - 1) := by
  classical
  set q := Fintype.card F
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) F))
  have hd1 : 1 ≤ d := minRankDist_pos_of_ne_bot hC.ne_bot
  let Cne := Finset.univ.filter fun A : Matrix (Fin n) (Fin n) F ↦ A ∈ C ∧ A ≠ 0
  let Ss := Finset.univ.filter fun U : Submodule F (Fin n → F) ↦ Module.finrank F U = s
  let P := (Cne ×ˢ Ss).filter fun p ↦ ∀ j : Fin n, p.1.col j ∈ p.2
  -- Step 1: Count `P` by projecting onto `s`-dimensional subspaces `U`.
  have hP1 : P.card = qBinom q n s * (q ^ (n * (s - d + 1)) - 1) := by
    have hfib : P.card =
        ∑ U ∈ Ss, (Cne.filter fun A ↦ ∀ j : Fin n, A.col j ∈ U).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfib]
    have hterm : ∀ U ∈ Ss,
        (Cne.filter fun A ↦ ∀ j : Fin n, A.col j ∈ U).card = q ^ (n * (s - d + 1)) - 1 :=
      fun U hU ↦ card_colSpaceBounded_ne_zero_eq C hC U (Finset.mem_filter.mp hU).2 hds
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hSs : Ss.card = qBinom q n s := by
      simpa [Ss, q] using Submodule.card_finrank_eq (F := F) (V := Fin n → F) s
    rw [hSs]
  -- Step 2: Count `P` by projecting onto matrices `A ∈ C \ {0}` grouped by `A.rank`.
  have hP2 : P.card =
      ∑ t ∈ Finset.Icc d s,
        qBinom q (n - t) (s - t) * rankCount (C : Set (Matrix (Fin n) (Fin n) F)) t := by
    have hfib : P.card =
        ∑ A ∈ Cne, (Ss.filter fun U ↦ ∀ j : Fin n, A.col j ∈ U).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Finset.card_filter]
    rw [hfib]
    have hpart : Cne = (Finset.Icc d s).biUnion (fun t ↦ Cne.filter fun A ↦ A.rank = t) ∪
        (Cne.filter fun A ↦ s < A.rank) := by
      ext A
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Cne]
      constructor
      · intro hA
        obtain ⟨_, hAC, hAne⟩ := hA
        have hdA : d ≤ A.rank := minRankDist_le_rank_of_mem hAC hAne
        rcases le_or_gt A.rank s with hAs | hAs
        · exact Or.inl ⟨A.rank, ⟨hdA, hAs⟩, ⟨Finset.mem_univ A, hAC, hAne⟩, rfl⟩
        · exact Or.inr ⟨⟨Finset.mem_univ A, hAC, hAne⟩, hAs⟩
      · rintro (h1 | h2)
        · obtain ⟨_, _, hA, _⟩ := h1
          exact hA
        · exact h2.1
    have hdisj_union : Disjoint
        ((Finset.Icc d s).biUnion (fun t ↦ Cne.filter fun A ↦ A.rank = t))
        (Cne.filter fun A ↦ s < A.rank) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      obtain ⟨t, ht, hAt⟩ := Finset.mem_biUnion.mp h1
      have hts := (Finset.mem_Icc.mp ht).2
      have hAt' := (Finset.mem_filter.mp hAt).2
      have hAs := (Finset.mem_filter.mp h2).2
      omega
    have hdisj_bi : ((Finset.Icc d s : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun t ↦ Cne.filter fun A ↦ A.rank = t) := by
      intro t₁ _ t₂ _ hne
      change Disjoint (Cne.filter fun A ↦ A.rank = t₁) (Cne.filter fun A ↦ A.rank = t₂)
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.sum_union hdisj_union, Finset.sum_biUnion hdisj_bi]
    have hhigh_zero :
        ∑ A ∈ Cne.filter (fun A ↦ s < A.rank),
          (Ss.filter fun U ↦ ∀ j : Fin n, A.col j ∈ U).card = 0 := by
      refine Finset.sum_eq_zero fun A hA ↦ ?_
      have hAs : s < A.rank := (Finset.mem_filter.mp hA).2
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U hU hcol
      have hUs : Module.finrank F U = s := (Finset.mem_filter.mp hU).2
      have hle : LinearMap.range A.mulVecLin ≤ U := mem_colSpaceBoundedSubmodule_iff.mp hcol
      have hrk_le : A.rank ≤ Module.finrank F U := Submodule.finrank_mono hle
      omega
    rw [hhigh_zero, add_zero]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hdt, hts⟩ := Finset.mem_Icc.mp ht
    have hterm : ∀ A ∈ Cne.filter (fun A ↦ A.rank = t),
        (Ss.filter fun U ↦ ∀ j : Fin n, A.col j ∈ U).card = qBinom q (n - t) (s - t) :=
      fun A hA ↦ card_subspaces_containing_cols_eq A (Finset.mem_filter.mp hA).2 hts
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    rw [rankCount_def, ← Set.ncard_coe_finset]
    congr 1
    ext A
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Cne]
    constructor
    · rintro ⟨⟨hAC, _⟩, hAt⟩
      exact ⟨hAC, hAt⟩
    · rintro ⟨hAC, hAt⟩
      refine ⟨⟨hAC, ?_⟩, hAt⟩
      rintro rfl
      rw [Matrix.rank_zero] at hAt
      omega
  exact hP2.symm.trans hP1

/-- **Delsarte's rank distribution theorem for linear MRD codes**: for a linear MRD code
$C \le \mathrm{Mat}_{n \times n}(F)$ over a finite field $F$ of cardinality $q = |F|$ and minimum
rank distance $d = d_{\mathrm{rk}}(C)$, and for every $r$ with $d \le r \le n$,
$$\bigl|\{A \in C : \mathrm{rank}(A) = r\}\bigr| =
  \binom{n}{r}_q \sum_{i = 0}^{r - d} (-1)^i q^{\binom{i}{2}} \binom{r}{i}_q
    \bigl(q^{n(r - d + 1 - i)} - 1\bigr).$$ -/
theorem rankCount_eq_of_isMRD [Field F] [Fintype F] {n : ℕ}
    (C : Submodule F (Matrix (Fin n) (Fin n) F)) (hC : IsMRD C) {r : ℕ}
    (hdr : minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) ≤ r) (hrn : r ≤ n) :
    (rankCount (C : Set (Matrix (Fin n) (Fin n) F)) r : ℤ) =
      (qBinom (Fintype.card F) n r : ℤ) *
        ∑ i ∈ Finset.range (r - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1),
          (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ (i.choose 2) *
            (qBinom (Fintype.card F) r i : ℤ) *
            ((Fintype.card F : ℤ) ^
              (n * (r - minRankDist (C : Set (Matrix (Fin n) (Fin n) F)) + 1 - i)) - 1) := by
  set q := Fintype.card F
  set d := minRankDist (C : Set (Matrix (Fin n) (Fin n) F))
  have hrel_int : ∀ s : ℕ, d ≤ s → s ≤ r →
      (∑ t ∈ Finset.Icc d s,
        (qBinom q (n - t) (s - t) : ℤ) *
          (rankCount (C : Set (Matrix (Fin n) (Fin n) F)) t : ℤ)) =
      (qBinom q n s : ℤ) * ((q : ℤ) ^ (n * (s - d + 1)) - 1) := by
    intro s hds _
    have hnat := congrArg (Nat.cast (R := ℤ)) (sum_rankCount_mul_qBinom_eq_of_isMRD C hC hds)
    have hq1 : 1 ≤ Fintype.card F ^ (n * (s - d + 1)) := Nat.one_le_pow _ _ Fintype.card_pos
    have hmap : ∀ a b : ℕ, ((qBinom (Fintype.card F) a b : ℕ) : ℤ) =
        qBinom (Fintype.card F : ℤ) a b :=
      fun a b ↦ RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) a b
    dsimp only [q, d]
    dsimp only [d] at hq1
    simpa only [Nat.cast_sum, Nat.cast_mul, hmap, Nat.cast_sub hq1, Nat.cast_pow,
      Nat.cast_one] using hnat
  have hinv := qBinom_inversion_formula (q : ℤ)
    (fun t ↦ (rankCount (C : Set (Matrix (Fin n) (Fin n) F)) t : ℤ))
    (fun s ↦ (q : ℤ) ^ (n * (s - d + 1)) - 1) hdr hrn hrel_int
  rw [hinv]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hird : i ≤ r - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  congr 4
  omega

end DelsarteRankDistribution

/-! ### 4. Concrete Base-Case Evaluations -/

section ConcreteWitnesses

/-- Concrete lifted-subspace distance evaluation over $\mathbb{F}_2$: for $0, I_2 \in
\mathrm{Mat}_{2 \times 2}(\mathbb{F}_2)$, $d_S(\Lambda(0), \Lambda(I_2)) = 4$. -/
theorem subspaceDist_liftMatrixSubspace_zero_one_zmod_two :
    SubspaceCode.subspaceDist
      (liftMatrixSubspace (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (liftMatrixSubspace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) = 4 := by
  have hneg : -(1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by decide
  rw [subspaceDist_liftMatrixSubspace, zero_sub, hneg, Matrix.rank_one, Fintype.card_fin]

/-- Concrete lower-bound evaluation over $\mathbb{F}_2$: lifting a $2 \times 2$ binary Gabidulin
spread yields $4 \le A_2(4, 2, 4)$. -/
theorem four_le_maxCodeCard_zmod_two_fin_four_two_four :
    4 ≤ SubspaceCode.maxCodeCard (ZMod 2) (Fin 4 → ZMod 2) 2 4 := by
  have h := le_maxCodeCard_of_gabidulin (ZMod 2) (d := 2) (n := 2) (m := 2)
    (by decide) le_rfl le_rfl
  simpa [Nat.card_zmod] using h

/-- Concrete Delsarte rank distribution evaluation over $\mathbb{F}_2$: in
$\mathrm{Mat}_{2 \times 2}(\mathbb{F}_2)$, there are $9$ matrices of rank $1$ and $6$ matrices
of rank $2$. -/
theorem rankCount_top_zmod_two_fin_two :
    rankCount ((⊤ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) :
      Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 = 9 ∧
      rankCount ((⊤ : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))) :
        Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) 2 = 6 := by
  let C : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) := ⊤
  have hCne : C ≠ ⊥ := top_ne_bot
  have hfin : Module.finrank (ZMod 2) C = 4 := by
    rw [finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]
  have hd : minRankDist (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 1 := by
    refine le_antisymm ?_ (minRankDist_pos_of_ne_bot hCne)
    let E0 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 0 1
    have hE0_ne : E0 ≠ 0 := by
      intro h0
      have := congr_fun (congr_fun h0 0) 0
      simp [E0] at this
    have hE0_rk : E0.rank ≤ 1 := by
      calc E0.rank = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range E0.col)) :=
            Matrix.rank_eq_finrank_span_cols E0
        _ ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) ({E0.col 0} : Set (Fin 2 → ZMod 2))) := by
            refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
            rintro _ ⟨j, rfl⟩
            fin_cases j
            · exact Submodule.subset_span rfl
            · have hcol1 : E0.col ⟨1, by omega⟩ = 0 := by
                ext i
                simp [E0]
              rw [hcol1]
              exact Submodule.zero_mem _
        _ ≤ 1 := (finrank_span_le_card ({E0.col 0} : Set (Fin 2 → ZMod 2))).trans (by simp)
    exact (minRankDist_le_rank_of_mem trivial hE0_ne).trans hE0_rk
  have hmrd : IsMRD C := by
    refine ⟨hCne, ?_⟩
    rw [hfin, hd, Fintype.card_fin]
    decide
  have h1 := rankCount_eq_of_isMRD C hmrd (r := 1) (by omega) (by omega)
  have h2 := rankCount_eq_of_isMRD C hmrd (r := 2) (by omega) (by omega)
  rw [hd] at h1 h2
  simp only [ZMod.card] at h1 h2
  have h1_val : (rankCount (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 : ℤ) = 9 :=
    h1.trans (by decide)
  have h2_val : (rankCount (C : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) 2 : ℤ) = 6 :=
    h2.trans (by decide)
  exact ⟨Int.ofNat.inj h1_val, Int.ofNat.inj h2_val⟩

end ConcreteWitnesses

end RankMetric
