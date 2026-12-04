module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Finite, Subhomogeneous, and Purely Infinite Unital C*-Algebras

This module formalizes finite unital C*-algebras, subhomogeneous unital C*-algebras, and purely
infinite simple unital C*-algebras, together with the unconditional structural results needed for
the non-existence of a model companion for unital C*-algebras:

1. Every commutative unital C*-algebra and every complex matrix C*-algebra $M_n(\mathbb{C})$ is
   finite, and finiteness passes to $C(X, M_n(\mathbb{C}))$ for compact spaces $X$ and to
   C*-subalgebras along injective unital $*$-algebra homomorphisms.
2. On $\ell^2(\mathbb{N}, H)$ for any nontrivial complex Hilbert space $H$, the unilateral shift
   $S$ is a non-unitary isometry with $S^* S = 1$ and $\|1 - S S^*\| = 1$; in particular,
   $\mathcal{B}(\ell^2(\mathbb{N}))$ is neither finite nor subhomogeneous. Moreover, the diagonal
   action embeds $\mathcal{B}(H)$ faithfully into $\mathcal{B}(\ell^2(\mathbb{N}, H))$.
3. Every subhomogeneous unital C*-algebra embeds into $C(X, M_n(\mathbb{C}))$ for some $n$ and
   compact space $X$, and is therefore finite.
4. Under Cuntz's algebraic characterization of purely infinite simple unital C*-algebras (every
   nonzero $x$ satisfies $a x b = 1$ for some $a, b$, and the algebra is not scalar), the
   continuous functional calculus yields a non-unitary isometry, proving unconditionally that no
   purely infinite simple unital C*-algebra is finite or subhomogeneous.

## Main declarations

- `CStarAlgebra.IsFiniteCStarAlgebra`: finiteness of a unital C*-algebra
  ($s^* s = 1 \implies s s^* = 1$).
- `CStarAlgebra.isFiniteCStarAlgebra_cstarMatrix_complex`: $M_n(\mathbb{C})$ is finite.
- `CStarAlgebra.isFiniteCStarAlgebra_continuousMap_cstarMatrix`: $C(X, M_n(\mathbb{C}))$ is finite.
- `CStarAlgebra.L2Seq`, `CStarAlgebra.L2Nat`: $\ell^2(\mathbb{N}, H)$ and $\ell^2(\mathbb{N})$.
- `CStarAlgebra.unilateralShiftOn`, `CStarAlgebra.unilateralShift`: the unilateral shift operator.
- `CStarAlgebra.diagActionOnL2Seq`: the injective diagonal $*$-homomorphism
  $\mathcal{B}(H) \to \mathcal{B}(\ell^2(\mathbb{N}, H))$.
- `CStarAlgebra.not_isFiniteCStarAlgebra_boundedOperators_l2Nat`: $\mathcal{B}(\ell^2(\mathbb{N}))$
  is not finite.
- `CStarAlgebra.IsSubhomogeneous`: embeddability into $C(X, M_n(\mathbb{C}))$ for compact $X$.
- `CStarAlgebra.IsSubhomogeneous.isFiniteCStarAlgebra`: every subhomogeneous C*-algebra is finite.
- `CStarAlgebra.not_isSubhomogeneous_boundedOperators_l2Nat`: $\mathcal{B}(\ell^2(\mathbb{N}))$ is
  not subhomogeneous.
- `CStarAlgebra.IsPurelyInfiniteCStarAlgebra`: Cuntz's characterization of purely infinite simple
  unital C*-algebras.
- `CStarAlgebra.IsPurelyInfiniteCStarAlgebra.not_isFiniteCStarAlgebra`: no purely infinite simple
  unital C*-algebra is finite.
- `CStarAlgebra.IsPurelyInfiniteCStarAlgebra.not_isSubhomogeneous`: no purely infinite simple unital
  C*-algebra is subhomogeneous.
-/

public section

open scoped ComplexOrder

namespace CStarAlgebra

section FiniteCStarAlgebra

/-- A unital C*-algebra $A$ is *finite* if every isometry in $A$ is unitary, that is,
$s^* s = 1 \implies s s^* = 1$ for all $s \in A$. -/
@[expose] def IsFiniteCStarAlgebra (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ s : A, star s * s = 1 → s * star s = 1

@[simp]
lemma isFiniteCStarAlgebra_iff {A : Type*} [CStarAlgebra A] :
    IsFiniteCStarAlgebra A ↔ ∀ s : A, star s * s = 1 → s * star s = 1 :=
  Iff.rfl

lemma IsFiniteCStarAlgebra.mul_star_eq_one {A : Type*} [CStarAlgebra A]
    (hA : IsFiniteCStarAlgebra A) {s : A} (hs : star s * s = 1) : s * star s = 1 :=
  hA s hs

lemma IsFiniteCStarAlgebra.star_mul_eq_one {A : Type*} [CStarAlgebra A]
    (hA : IsFiniteCStarAlgebra A) {s : A} (hs : s * star s = 1) : star s * s = 1 := by
  simpa using hA (star s) (by simpa using hs)

lemma IsFiniteCStarAlgebra.star_mul_eq_one_iff {A : Type*} [CStarAlgebra A]
    (hA : IsFiniteCStarAlgebra A) (s : A) : star s * s = 1 ↔ s * star s = 1 :=
  ⟨hA.mul_star_eq_one, hA.star_mul_eq_one⟩

lemma IsFiniteCStarAlgebra.of_injective_starAlgHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (hB : IsFiniteCStarAlgebra B) (ι : A →⋆ₐ[ℂ] B) (hι : Function.Injective ι) :
    IsFiniteCStarAlgebra A := by
  intro s hs
  apply hι
  rw [map_mul, map_star, map_one]
  exact hB (ι s) (by rw [← map_star, ← map_mul, hs, map_one])

lemma IsFiniteCStarAlgebra.of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsFiniteCStarAlgebra A) : IsFiniteCStarAlgebra B :=
  hA.of_injective_starAlgHom e.symm.toStarAlgHom e.symm.injective

lemma isFiniteCStarAlgebra_congr {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsFiniteCStarAlgebra A ↔ IsFiniteCStarAlgebra B :=
  ⟨IsFiniteCStarAlgebra.of_starAlgEquiv e, IsFiniteCStarAlgebra.of_starAlgEquiv e.symm⟩

/-- Every commutative unital C*-algebra is finite. -/
lemma isFiniteCStarAlgebra_of_comm (A : Type*) [CommCStarAlgebra A] : IsFiniteCStarAlgebra A :=
  fun s hs ↦ by rw [mul_comm, hs]

/-- Concrete nontrivial witness: $\mathbb{C}$ is a finite unital C*-algebra. -/
theorem isFiniteCStarAlgebra_complex : IsFiniteCStarAlgebra ℂ :=
  isFiniteCStarAlgebra_of_comm ℂ

/-- Every finite-dimensional complex matrix C*-algebra $M_n(\mathbb{C})$ is finite. -/
theorem isFiniteCStarAlgebra_cstarMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    IsFiniteCStarAlgebra (CStarMatrix n n ℂ) := by
  intro s hs
  change CStarMatrix.ofMatrix.symm (star s) * CStarMatrix.ofMatrix.symm s = 1 at hs
  change CStarMatrix.ofMatrix.symm s * CStarMatrix.ofMatrix.symm (star s) = 1
  exact mul_eq_one_comm.mp hs

/-- For every $n \in \mathbb{N}$, the complex matrix C*-algebra $M_n(\mathbb{C})$ is finite. -/
theorem isFiniteCStarAlgebra_cstarMatrix_complex (n : ℕ) :
    IsFiniteCStarAlgebra (CStarMatrix (Fin n) (Fin n) ℂ) :=
  isFiniteCStarAlgebra_cstarMatrix (Fin n)

/-- For any compact space $X$ and finite unital C*-algebra $A$, $C(X, A)$ is finite. -/
theorem isFiniteCStarAlgebra_continuousMap {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra A] (hA : IsFiniteCStarAlgebra A) : IsFiniteCStarAlgebra C(X, A) := by
  intro s hs
  ext x
  simpa using hA (s x) (by simpa using congr_arg (fun f : C(X, A) ↦ f x) hs)

/-- For every compact space $X$ and $n \in \mathbb{N}$, $C(X, M_n(\mathbb{C}))$ is finite. -/
theorem isFiniteCStarAlgebra_continuousMap_cstarMatrix {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (n : ℕ) : IsFiniteCStarAlgebra C(X, CStarMatrix (Fin n) (Fin n) ℂ) :=
  isFiniteCStarAlgebra_continuousMap (isFiniteCStarAlgebra_cstarMatrix_complex n)

end FiniteCStarAlgebra

section UnilateralShift

open scoped ENNReal ComplexInnerProductSpace

/-- The $\ell^2$-sequence space $\ell^2(\mathbb{N}, H)$ with values in $H$. -/
abbrev L2Seq (H : Type*) [NormedAddCommGroup H] : Type _ :=
  lp (fun _ : ℕ ↦ H) 2

/-- The separable complex Hilbert space $\ell^2(\mathbb{N})$. -/
abbrev L2Nat : Type :=
  L2Seq ℂ

private def shiftRightSeq {H : Type*} [Zero H] (f : ℕ → H) : ℕ → H
  | 0 => 0
  | n + 1 => f n

private lemma memℓp_shiftRightSeq {H : Type*} [NormedAddCommGroup H] (f : L2Seq H) :
    Memℓp (shiftRightSeq f) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp, ← summable_nat_add_iff 1]
  simpa [shiftRightSeq] using (lp.memℓp f).summable hp

/-- The unilateral right-shift operator $S$ on $\ell^2(\mathbb{N}, H)$, satisfying $(S f)(0) = 0$
and $(S f)(n + 1) = f(n)$. -/
noncomputable def unilateralShiftOn (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    L2Seq H →L[ℂ] L2Seq H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨shiftRightSeq f, memℓp_shiftRightSeq f⟩
      map_add' := fun f g ↦ by
        ext n
        change shiftRightSeq (f + g) n = shiftRightSeq f n + shiftRightSeq g n
        cases n <;> simp [shiftRightSeq]
      map_smul' := fun c f ↦ by
        ext n
        cases n <;> simp [shiftRightSeq] }
    1
    (fun f ↦ by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp ?_
      rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
      have hsum : Summable (fun n : ℕ ↦ ‖shiftRightSeq f n‖ ^ (2 : ℝ≥0∞).toReal) :=
        (memℓp_shiftRightSeq f).summable hp
      change ∑' n : ℕ, ‖shiftRightSeq f n‖ ^ (2 : ℝ≥0∞).toReal ≤ _
      rw [hsum.tsum_eq_zero_add]
      simp [shiftRightSeq])

/-- The unilateral right-shift operator on $\ell^2(\mathbb{N})$. -/
noncomputable abbrev unilateralShift : L2Nat →L[ℂ] L2Nat :=
  unilateralShiftOn ℂ

@[simp]
lemma unilateralShiftOn_apply_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : L2Seq H) : unilateralShiftOn H f 0 = 0 := by
  rw [unilateralShiftOn]; rfl

@[simp]
lemma unilateralShiftOn_apply_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (f : L2Seq H) (n : ℕ) : unilateralShiftOn H f (n + 1) = f n := by
  rw [unilateralShiftOn]; rfl

private lemma unilateralShiftOn_single {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (n : ℕ) (x : H) : unilateralShiftOn H (lp.single 2 n x) = lp.single 2 (n + 1) x := by
  ext m
  rcases m with _ | k
  · simp [lp.single_apply]
  · by_cases hk : k = n <;> simp [lp.single_apply, hk]

@[simp]
lemma star_unilateralShiftOn_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : L2Seq H) (n : ℕ) :
    (star (unilateralShiftOn H) f) n = f (n + 1) := by
  refine ext_inner_right ℂ fun x ↦ ?_
  calc
    ⟪(star (unilateralShiftOn H) f) n, x⟫
      = ⟪star (unilateralShiftOn H) f, lp.single 2 n x⟫ := by
        simpa using (lp.inner_single_right n x (star (unilateralShiftOn H) f)).symm
    _ = ⟪f, unilateralShiftOn H (lp.single 2 n x)⟫ :=
        ContinuousLinearMap.adjoint_inner_left (unilateralShiftOn H) (lp.single 2 n x) f
    _ = ⟪f, lp.single 2 (n + 1) x⟫ := by rw [unilateralShiftOn_single]
    _ = ⟪f (n + 1), x⟫ := by simpa using lp.inner_single_right (n + 1) x f

/-- The unilateral shift on $\ell^2(\mathbb{N}, H)$ is an isometry: $S^* S = 1$. -/
theorem star_mul_unilateralShiftOn (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    star (unilateralShiftOn H) * unilateralShiftOn H = 1 := by
  ext f n; simp

private lemma one_sub_unilateralShiftOn_mul_star_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (f : L2Seq H) :
    ((1 : L2Seq H →L[ℂ] L2Seq H) - unilateralShiftOn H * star (unilateralShiftOn H)) f =
      lp.single 2 0 (f 0) := by
  ext n
  rcases n with _ | k <;> simp [lp.single_apply]

/-- For any nontrivial complex Hilbert space $H$, the defect projection $1 - S S^*$ of the
unilateral shift on $\ell^2(\mathbb{N}, H)$ has operator norm $1$. -/
theorem norm_one_sub_unilateralShiftOn_mul_star (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ‖(1 : L2Seq H →L[ℂ] L2Seq H) - unilateralShiftOn H * star (unilateralShiftOn H)‖ = 1 := by
  set P : L2Seq H →L[ℂ] L2Seq H :=
    (1 : L2Seq H →L[ℂ] L2Seq H) - unilateralShiftOn H * star (unilateralShiftOn H)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound P zero_le_one fun f ↦ ?_
    rw [one_sub_unilateralShiftOn_mul_star_apply, lp.norm_single (p := 2) zero_lt_two, one_mul]
    exact lp.norm_apply_le_norm (by simp) f 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let f : L2Seq H := lp.single 2 0 v
    have hf_norm : 0 < ‖f‖ := by
      rw [lp.norm_single (p := 2) zero_lt_two]
      exact norm_pos_iff.mpr hv
    have hPf : P f = f := by rw [one_sub_unilateralShiftOn_mul_star_apply]; simp [f]
    exact le_of_mul_le_mul_right (by simpa [hPf] using P.le_opNorm f) hf_norm

/-- For any nontrivial complex Hilbert space $H$, the unilateral shift on $\ell^2(\mathbb{N}, H)$
is not co-isometric: $S S^* \ne 1$. -/
theorem unilateralShiftOn_mul_star_ne_one (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    unilateralShiftOn H * star (unilateralShiftOn H) ≠ 1 := by
  intro h
  have hnorm := norm_one_sub_unilateralShiftOn_mul_star H
  rw [h, sub_self, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma norm_apply_rpow_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) :
    ‖T x‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖T‖ ^ (2 : ℝ≥0∞).toReal * ‖x‖ ^ (2 : ℝ≥0∞).toReal := by
  have hp : 0 ≤ (2 : ℝ≥0∞).toReal := by simp
  rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm x) hp

private lemma memℓp_diagAction {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (f : L2Seq H) : Memℓp (fun n ↦ T (f n)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hp]
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ norm_apply_rpow_le T (f n))
    (((lp.memℓp f).summable hp).mul_left _)

private lemma norm_diagAction_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (f : L2Seq H) :
    ‖(⟨fun n ↦ T (f n), memℓp_diagAction T f⟩ : L2Seq H)‖ ≤ ‖T‖ * ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  refine (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp ?_
  rw [lp.norm_rpow_eq_tsum hp, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    lp.norm_rpow_eq_tsum hp, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n ↦ norm_apply_rpow_le T (f n))
    ((memℓp_diagAction T f).summable hp) (((lp.memℓp f).summable hp).mul_left _)

/-- The diagonal action $\mathcal{B}(H) \to \mathcal{B}(\ell^2(\mathbb{N}, H))$ applying an
operator $T \in \mathcal{B}(H)$ coordinatewise: $((\mathrm{diag}\ T) f)(n) = T (f(n))$. -/
noncomputable def diagActionOnL2Seq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (L2Seq H →L[ℂ] L2Seq H) where
  toFun T :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun n ↦ T (f n), memℓp_diagAction T f⟩
        map_add' := fun f g ↦ by ext n; exact map_add T (f n) (g n)
        map_smul' := fun c f ↦ by ext n; exact map_smul T c (f n) }
      ‖T‖ (norm_diagAction_le T)
  map_one' := by ext f n; rfl
  map_mul' _ _ := by ext f n; rfl
  map_zero' := by ext f n; rfl
  map_add' _ _ := by ext f n; rfl
  commutes' c := by
    ext f n
    change (algebraMap ℂ (H →L[ℂ] H) c) (f n) = (algebraMap ℂ (L2Seq H →L[ℂ] L2Seq H) c f) n
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℂ fun g ↦ ?_
    symm
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun n ↦ (ContinuousLinearMap.adjoint_inner_left T (g n) (f n)).symm

@[simp]
lemma diagActionOnL2Seq_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (f : L2Seq H) (n : ℕ) :
    diagActionOnL2Seq H T f n = T (f n) := by
  rw [diagActionOnL2Seq]; rfl

/-- The diagonal action $\mathcal{B}(H) \to \mathcal{B}(\ell^2(\mathbb{N}, H))$ is injective. -/
lemma diagActionOnL2Seq_injective (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Function.Injective (diagActionOnL2Seq H) := by
  intro T₁ T₂ hT
  ext v
  have h := congr_arg (fun S : L2Seq H →L[ℂ] L2Seq H ↦ S (lp.single 2 0 v) 0) hT
  simpa [lp.single_apply] using h

/-- For any nontrivial complex Hilbert space $H$, $\mathcal{B}(\ell^2(\mathbb{N}, H))$ is not
finite. -/
theorem not_isFiniteCStarAlgebra_boundedOperators_l2Seq (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] :
    ¬ IsFiniteCStarAlgebra (L2Seq H →L[ℂ] L2Seq H) :=
  fun hfin ↦ unilateralShiftOn_mul_star_ne_one H
    (hfin (unilateralShiftOn H) (star_mul_unilateralShiftOn H))

/-- Concrete nontrivial witness: $\mathcal{B}(\ell^2(\mathbb{N}))$ is not finite. -/
theorem not_isFiniteCStarAlgebra_boundedOperators_l2Nat :
    ¬ IsFiniteCStarAlgebra (L2Nat →L[ℂ] L2Nat) :=
  not_isFiniteCStarAlgebra_boundedOperators_l2Seq ℂ

end UnilateralShift

section SubhomogeneousCStarAlgebra

universe u

/-- A unital C*-algebra $A$ is *subhomogeneous* if there exist $n \in \mathbb{N}$, a compact
topological space $X$, and an injective unital $*$-algebra homomorphism
$A \to C(X, M_n(\mathbb{C}))$. -/
@[expose] def IsSubhomogeneous (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ (n : ℕ) (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X)
    (ι : A →⋆ₐ[ℂ] C(X, CStarMatrix (Fin n) (Fin n) ℂ)), Function.Injective ι

@[simp]
lemma isSubhomogeneous_iff {A : Type u} [CStarAlgebra A] :
    IsSubhomogeneous A ↔
      ∃ (n : ℕ) (X : Type u) (_ : TopologicalSpace X) (_ : CompactSpace X)
        (ι : A →⋆ₐ[ℂ] C(X, CStarMatrix (Fin n) (Fin n) ℂ)), Function.Injective ι :=
  Iff.rfl

lemma IsSubhomogeneous.of_injective_starAlgHom {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hB : IsSubhomogeneous B) (ι : A →⋆ₐ[ℂ] B) (hι : Function.Injective ι) :
    IsSubhomogeneous A := by
  rcases hB with ⟨n, X, hX, hC, j, hj⟩
  exact ⟨n, X, hX, hC, j.comp ι, hj.comp hι⟩

lemma IsSubhomogeneous.of_starAlgEquiv {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsSubhomogeneous A) : IsSubhomogeneous B :=
  hA.of_injective_starAlgHom e.symm.toStarAlgHom e.symm.injective

lemma isSubhomogeneous_congr {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsSubhomogeneous A ↔ IsSubhomogeneous B :=
  ⟨IsSubhomogeneous.of_starAlgEquiv e, IsSubhomogeneous.of_starAlgEquiv e.symm⟩

/-- For every $n \in \mathbb{N}$, the complex matrix C*-algebra $M_n(\mathbb{C})$ is
subhomogeneous. -/
theorem isSubhomogeneous_cstarMatrix_complex (n : ℕ) :
    IsSubhomogeneous (CStarMatrix (Fin n) (Fin n) ℂ) := by
  let ι : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] C(Unit, CStarMatrix (Fin n) (Fin n) ℂ) :=
    { toFun := fun M ↦ ContinuousMap.const Unit M
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  refine ⟨n, Unit, inferInstance, inferInstance, ι, fun M₁ M₂ hM ↦ ?_⟩
  exact congr_arg (fun f : C(Unit, CStarMatrix (Fin n) (Fin n) ℂ) ↦ f ()) hM

/-- Concrete nontrivial witness: $\mathbb{C}$ is subhomogeneous. -/
theorem isSubhomogeneous_complex : IsSubhomogeneous ℂ := by
  let ι : ℂ →⋆ₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ :=
    { toFun := algebraMap ℂ (CStarMatrix (Fin 1) (Fin 1) ℂ)
      map_one' := map_one _, map_mul' := map_mul _, map_zero' := map_zero _,
      map_add' := map_add _, commutes' := fun _ ↦ rfl,
      map_star' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }
  refine (isSubhomogeneous_cstarMatrix_complex 1).of_injective_starAlgHom ι fun c₁ c₂ hc ↦ ?_
  have hsmul : c₁ • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) = c₂ • 1 := by
    simpa [ι, Algebra.algebraMap_eq_smul_one] using hc
  exact smul_left_injective ℂ one_ne_zero hsmul

/-- Every subhomogeneous unital C*-algebra is finite. -/
theorem IsSubhomogeneous.isFiniteCStarAlgebra {A : Type u} [CStarAlgebra A]
    (h : IsSubhomogeneous A) : IsFiniteCStarAlgebra A := by
  rcases h with ⟨n, X, _, _, ι, hι⟩
  exact (isFiniteCStarAlgebra_continuousMap_cstarMatrix n).of_injective_starAlgHom ι hι

/-- Concrete nontrivial witness: $\mathcal{B}(\ell^2(\mathbb{N}))$ is not subhomogeneous. -/
theorem not_isSubhomogeneous_boundedOperators_l2Nat :
    ¬ IsSubhomogeneous (L2Nat →L[ℂ] L2Nat) :=
  fun hsub ↦ not_isFiniteCStarAlgebra_boundedOperators_l2Nat hsub.isFiniteCStarAlgebra

end SubhomogeneousCStarAlgebra

section PurelyInfiniteCStarAlgebra

universe u

/-- A unital C*-algebra $A$ is *purely infinite simple* (in the sense of Cuntz) if $A$ is
nontrivial, not equal to $\mathbb{C} \cdot 1$, and for every nonzero $x \in A$ there exist
$a, b \in A$ such that $a x b = 1$. -/
@[expose] def IsPurelyInfiniteCStarAlgebra (A : Type*) [CStarAlgebra A] : Prop :=
  Nontrivial A ∧
    (∃ a : A, ∀ c : ℂ, a ≠ algebraMap ℂ A c) ∧
    ∀ x : A, x ≠ 0 → ∃ a b : A, a * x * b = 1

@[simp]
lemma isPurelyInfiniteCStarAlgebra_iff {A : Type*} [CStarAlgebra A] :
    IsPurelyInfiniteCStarAlgebra A ↔
      Nontrivial A ∧
        (∃ a : A, ∀ c : ℂ, a ≠ algebraMap ℂ A c) ∧
        ∀ x : A, x ≠ 0 → ∃ a b : A, a * x * b = 1 :=
  Iff.rfl

lemma IsPurelyInfiniteCStarAlgebra.nontrivial {A : Type*} [CStarAlgebra A]
    (h : IsPurelyInfiniteCStarAlgebra A) : Nontrivial A :=
  h.1

lemma IsPurelyInfiniteCStarAlgebra.exists_not_scalar {A : Type*} [CStarAlgebra A]
    (h : IsPurelyInfiniteCStarAlgebra A) : ∃ a : A, ∀ c : ℂ, a ≠ algebraMap ℂ A c :=
  h.2.1

lemma IsPurelyInfiniteCStarAlgebra.exists_mul_mul_eq_one {A : Type*} [CStarAlgebra A]
    (h : IsPurelyInfiniteCStarAlgebra A) {x : A} (hx : x ≠ 0) : ∃ a b : A, a * x * b = 1 :=
  h.2.2 x hx

lemma IsPurelyInfiniteCStarAlgebra.of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsPurelyInfiniteCStarAlgebra A) : IsPurelyInfiniteCStarAlgebra B := by
  rcases hA with ⟨hnt, ⟨a₀, ha₀⟩, hscale⟩
  refine ⟨@Equiv.nontrivial B A e.symm.toEquiv hnt, ⟨e a₀, fun c hc ↦ ?_⟩, fun y hy ↦ ?_⟩
  · exact ha₀ c (by simpa [AlgHomClass.commutes] using congr_arg e.symm hc)
  · obtain ⟨a, b, hab⟩ := hscale (e.symm y) (by simpa using hy)
    refine ⟨e a, e b, ?_⟩
    rw [← e.apply_symm_apply y, ← map_mul, ← map_mul, hab, map_one]

lemma isPurelyInfiniteCStarAlgebra_congr {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsPurelyInfiniteCStarAlgebra A ↔ IsPurelyInfiniteCStarAlgebra B :=
  ⟨IsPurelyInfiniteCStarAlgebra.of_starAlgEquiv e,
    IsPurelyInfiniteCStarAlgebra.of_starAlgEquiv e.symm⟩

private lemma exists_isSelfAdjoint_not_realScalar {A : Type*} [CStarAlgebra A]
    (hns : ∃ a : A, ∀ c : ℂ, a ≠ algebraMap ℂ A c) :
    ∃ h : A, IsSelfAdjoint h ∧ ∀ r : ℝ, h ≠ algebraMap ℝ A r := by
  obtain ⟨a, ha⟩ := hns
  let x : A := a + star a
  let y : A := Complex.I • (a - star a)
  have hx : IsSelfAdjoint x := by
    change star (a + star a) = a + star a
    rw [star_add, star_star, add_comm]
  have hy : IsSelfAdjoint y := by
    change star (Complex.I • (a - star a)) = Complex.I • (a - star a)
    rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
      neg_sub]
  by_cases hxr : ∀ r : ℝ, x ≠ algebraMap ℝ A r
  · exact ⟨x, hx, hxr⟩
  · push Not at hxr
    obtain ⟨r₁, hr₁⟩ := hxr
    refine ⟨y, hy, fun r₂ hr₂ ↦ ?_⟩
    have hxy : x - Complex.I • y = (2 : ℂ) • a := by
      simp only [x, y, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
      rw [two_smul]; abel
    have h1 : (2 : ℂ) • a = algebraMap ℂ A ((r₁ : ℂ) - Complex.I * (r₂ : ℂ)) := by
      rw [← hxy, hr₁, hr₂, IsScalarTower.algebraMap_apply ℝ ℂ A r₁,
        IsScalarTower.algebraMap_apply ℝ ℂ A r₂, map_sub, map_mul,
        Algebra.algebraMap_eq_smul_one Complex.I, smul_mul_assoc, one_mul]
      rfl
    refine ha ((2 : ℂ)⁻¹ * ((r₁ : ℂ) - Complex.I * (r₂ : ℂ))) ?_
    calc
      a = (2 : ℂ)⁻¹ • ((2 : ℂ) • a) := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = (2 : ℂ)⁻¹ • algebraMap ℂ A ((r₁ : ℂ) - Complex.I * (r₂ : ℂ)) := by rw [h1]
      _ = algebraMap ℂ A ((2 : ℂ)⁻¹ * ((r₁ : ℂ) - Complex.I * (r₂ : ℂ))) := by
        rw [map_mul, Algebra.smul_def]

private lemma exists_lt_mem_spectrum_of_not_realScalar {A : Type*} [CStarAlgebra A] [Nontrivial A]
    {h : A} (hh : IsSelfAdjoint h) (hnot : ∀ r : ℝ, h ≠ algebraMap ℝ A r) :
    ∃ l₁ l₂ : ℝ, l₁ ∈ spectrum ℝ h ∧ l₂ ∈ spectrum ℝ h ∧ l₁ < l₂ := by
  obtain ⟨l₀, hl₀⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) h hh
  have hne : ∃ μ ∈ spectrum ℝ h, μ ≠ l₀ := by
    by_contra hall
    push Not at hall
    exact hnot l₀ (by
      rw [← cfc_id' ℝ h, cfc_congr (g := fun _ : ℝ ↦ l₀) fun t ht ↦ hall t ht, cfc_const l₀ h])
  obtain ⟨μ, hμ, hμne⟩ := hne
  rcases lt_or_gt_of_ne hμne with hlt | hgt
  · exact ⟨μ, l₀, hμ, hl₀, hlt⟩
  · exact ⟨l₀, μ, hl₀, hμ, hgt⟩

private lemma cfc_ne_zero_of_ne_zero_on_spectrum {A : Type*} [CStarAlgebra A] {h : A}
    {f : ℝ → ℝ} {l : ℝ} (hh : IsSelfAdjoint h) (hf : ContinuousOn f (spectrum ℝ h))
    (hl : l ∈ spectrum ℝ h) (hfl : f l ≠ 0) : cfc f h ≠ 0 := by
  intro h0
  have heq : (spectrum ℝ h).EqOn f (fun _ : ℝ ↦ (0 : ℝ)) := by
    refine (cfc_eq_cfc_iff_eqOn (a := h) (ha := hh) (hf := hf) (hg := continuousOn_const)).mp ?_
    rw [cfc_const_zero]
    exact h0
  exact hfl (heq hl)

private lemma spectrum_star_mul_self_pos_of_left_inv {A : Type*} [CStarAlgebra A]
    {z w : A} (hzw : z * w = 1) : ∀ t ∈ spectrum ℝ (star w * w), 0 < t := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hp_sa : IsSelfAdjoint (star w * w) := IsSelfAdjoint.star_mul_self w
  have h1_eq : (1 : A) = star w * (star z * z) * w := by
    calc
      (1 : A) = star (1 : A) * 1 := by simp
      _ = star (z * w) * (z * w) := by rw [hzw]
      _ = star w * (star z * z) * w := by simp [star_mul, mul_assoc]
  have hle : (1 : A) ≤ ‖star z * z‖ • (star w * w) := by
    rw [h1_eq]
    exact CStarAlgebra.star_left_conjugate_le_norm_smul w (star z * z)
      (IsSelfAdjoint.star_mul_self z)
  have hcfc_le :
      cfc (fun _ : ℝ ↦ (1 : ℝ)) (star w * w) ≤ cfc (fun t : ℝ ↦ ‖star z * z‖ * t) (star w * w) := by
    rwa [cfc_const_one ℝ (star w * w), cfc_const_mul_id ‖star z * z‖ (star w * w)]
  have hpt := (cfc_le_iff (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ ‖star z * z‖ * t) (star w * w)
    continuousOn_const (by fun_prop)).mp hcfc_le
  intro t ht
  have ht1 : 1 ≤ ‖star z * z‖ * t := hpt t ht
  nlinarith [norm_nonneg (star z * z)]

/-- Every purely infinite simple unital C*-algebra contains a non-unitary isometry $s$
($s^* s = 1$ and $s s^* \ne 1$). -/
theorem IsPurelyInfiniteCStarAlgebra.exists_nonUnitary_isometry {A : Type*} [CStarAlgebra A]
    (hA : IsPurelyInfiniteCStarAlgebra A) :
    ∃ s : A, star s * s = 1 ∧ s * star s ≠ 1 := by
  let _ := hA.nontrivial
  obtain ⟨h, hh, hnot⟩ := exists_isSelfAdjoint_not_realScalar hA.exists_not_scalar
  obtain ⟨l₁, l₂, hl₁, hl₂, hlt⟩ := exists_lt_mem_spectrum_of_not_realScalar hh hnot
  let m : ℝ := (l₁ + l₂) / 2
  let f₁ : ℝ → ℝ := fun t ↦ max 0 (m - t)
  let f₂ : ℝ → ℝ := fun t ↦ max 0 (t - m)
  let g₁ : ℝ → ℝ := fun t ↦ Real.sqrt (f₁ t)
  have hf₁_cont : ContinuousOn f₁ (spectrum ℝ h) := by fun_prop
  have hf₂_cont : ContinuousOn f₂ (spectrum ℝ h) := by fun_prop
  have hg₁_cont : ContinuousOn g₁ (spectrum ℝ h) := by fun_prop
  let x₁ : A := cfc f₁ h
  let x₂ : A := cfc f₂ h
  let r₁ : A := cfc g₁ h
  have hx₁_ne : x₁ ≠ 0 := cfc_ne_zero_of_ne_zero_on_spectrum hh hf₁_cont hl₁
    (ne_of_gt (lt_of_lt_of_le (by linarith [show m = (l₁ + l₂) / 2 from rfl]) (le_max_right 0 _)))
  have hx₂_ne : x₂ ≠ 0 := cfc_ne_zero_of_ne_zero_on_spectrum hh hf₂_cont hl₂
    (ne_of_gt (lt_of_lt_of_le (by linarith [show m = (l₁ + l₂) / 2 from rfl]) (le_max_right 0 _)))
  have hr₁_sq : r₁ * r₁ = x₁ := by
    dsimp only [r₁, x₁]
    rw [← cfc_mul g₁ g₁ h hg₁_cont hg₁_cont]
    exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (le_max_left 0 (m - t))
  have hx₂r₁ : x₂ * r₁ = 0 := by
    dsimp only [x₂, r₁]
    rw [← cfc_mul f₂ g₁ h hf₂_cont hg₁_cont, ← cfc_const_zero ℝ h]
    refine cfc_congr fun t _ ↦ ?_
    by_cases htm : t ≤ m
    · simp [f₂, max_eq_left (show t - m ≤ 0 by linarith)]
    · simp [g₁, f₁, max_eq_left (show m - t ≤ 0 by linarith)]
  obtain ⟨a, b, hab⟩ := hA.exists_mul_mul_eq_one hx₁_ne
  let z : A := a * r₁
  let w : A := r₁ * b
  have hzw : z * w = 1 := by
    calc z * w = a * (r₁ * r₁) * b := by simp only [z, w, mul_assoc]
      _ = 1 := by rw [hr₁_sq, hab]
  have hx₂w : x₂ * w = 0 := by
    calc x₂ * w = (x₂ * r₁) * b := by simp only [w, mul_assoc]
      _ = 0 := by rw [hx₂r₁, zero_mul]
  let p : A := star w * w
  have hp_sa : IsSelfAdjoint p := IsSelfAdjoint.star_mul_self w
  have hp_spec_pos : ∀ t ∈ spectrum ℝ p, 0 < t := spectrum_star_mul_self_pos_of_left_inv hzw
  let q : ℝ → ℝ := fun t ↦ (Real.sqrt t)⁻¹
  have hq_cont : ContinuousOn q (spectrum ℝ p) :=
    ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn
      fun t ht ↦ (Real.sqrt_pos.mpr (hp_spec_pos t ht)).ne'
  let u : A := cfc q p
  have hu_sa : IsSelfAdjoint u := IsSelfAdjoint.cfc
  have hupu : u * p * u = 1 := by
    have hup : u * p = cfc (fun t : ℝ ↦ q t * t) p := calc
      u * p = cfc q p * cfc (id : ℝ → ℝ) p := by rw [cfc_id ℝ p]
      _ = cfc (fun t : ℝ ↦ q t * t) p := (cfc_mul q id p hq_cont continuousOn_id).symm
    calc
      u * p * u = cfc (fun t : ℝ ↦ q t * t * q t) p := by
        rw [hup, ← cfc_mul (fun t ↦ q t * t) q p (hq_cont.mul continuousOn_id) hq_cont]
      _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) p := by
        refine cfc_congr fun t ht ↦ ?_
        have htpos : 0 < t := hp_spec_pos t ht
        have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htpos).ne'
        dsimp only [q]; field_simp [hsq]; exact (Real.sq_sqrt htpos.le).symm
      _ = 1 := cfc_const_one ℝ p
  refine ⟨w * u, ?_, ?_⟩
  · calc
      star (w * u) * (w * u) = star u * star w * (w * u) := by rw [star_mul]
      _ = u * p * u := by rw [hu_sa.star_eq]; simp only [p, mul_assoc]
      _ = 1 := hupu
  · intro hs
    apply hx₂_ne
    calc
      x₂ = x₂ * (w * u * star (w * u)) := by rw [hs, mul_one]
      _ = (x₂ * w) * (u * star (w * u)) := by simp only [mul_assoc]
      _ = 0 := by rw [hx₂w, zero_mul]

/-- No purely infinite simple unital C*-algebra is finite. -/
theorem IsPurelyInfiniteCStarAlgebra.not_isFiniteCStarAlgebra {A : Type*} [CStarAlgebra A]
    (h : IsPurelyInfiniteCStarAlgebra A) : ¬ IsFiniteCStarAlgebra A := by
  obtain ⟨s, hs1, hs2⟩ := h.exists_nonUnitary_isometry
  exact fun hfin ↦ hs2 (hfin s hs1)

/-- No purely infinite simple unital C*-algebra is subhomogeneous. -/
theorem IsPurelyInfiniteCStarAlgebra.not_isSubhomogeneous {A : Type u} [CStarAlgebra A]
    (h : IsPurelyInfiniteCStarAlgebra A) : ¬ IsSubhomogeneous A :=
  fun hsub ↦ h.not_isFiniteCStarAlgebra hsub.isFiniteCStarAlgebra

/-- Concrete nontrivial witness: $\mathbb{C}$ is not purely infinite. -/
theorem not_isPurelyInfiniteCStarAlgebra_complex : ¬ IsPurelyInfiniteCStarAlgebra ℂ :=
  fun hpi ↦ hpi.not_isFiniteCStarAlgebra isFiniteCStarAlgebra_complex

/-- For every $n \in \mathbb{N}$, $M_n(\mathbb{C})$ is not purely infinite. -/
theorem not_isPurelyInfiniteCStarAlgebra_cstarMatrix_complex (n : ℕ) :
    ¬ IsPurelyInfiniteCStarAlgebra (CStarMatrix (Fin n) (Fin n) ℂ) :=
  fun hpi ↦ hpi.not_isFiniteCStarAlgebra (isFiniteCStarAlgebra_cstarMatrix_complex n)

/-- Concrete nontrivial witness: $M_2(\mathbb{C})$ is not purely infinite. -/
theorem not_isPurelyInfiniteCStarAlgebra_cstarMatrix_two :
    ¬ IsPurelyInfiniteCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  not_isPurelyInfiniteCStarAlgebra_cstarMatrix_complex 2

/-- Concrete non-finite negative witness: $\mathcal{B}(\ell^2(\mathbb{N}))$ is not purely
infinite simple, because the rank-one defect projection $1 - S S^*$ cannot be scaled to $1$. -/
theorem not_isPurelyInfiniteCStarAlgebra_boundedOperators_l2Nat :
    ¬ IsPurelyInfiniteCStarAlgebra (L2Nat →L[ℂ] L2Nat) := by
  intro hpi
  let P : L2Nat →L[ℂ] L2Nat := 1 - unilateralShift * star unilateralShift
  have hP_ne : P ≠ 0 := by
    intro h0
    have hnorm := norm_one_sub_unilateralShiftOn_mul_star ℂ
    change ‖P‖ = 1 at hnorm
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨a, b, hab⟩ := hpi.exists_mul_mul_eq_one hP_ne
  let e₀ : L2Nat := lp.single 2 0 (1 : ℂ)
  let e₁ : L2Nat := lp.single 2 1 (1 : ℂ)
  let v : L2Nat := a e₀
  have hrank : ∀ f : L2Nat, f = ((b f) 0) • v := fun f ↦ by
    have hPf : P (b f) = ((b f) 0) • e₀ := by
      rw [one_sub_unilateralShiftOn_mul_star_apply]
      ext n; rcases n with _ | k <;> simp [e₀, lp.single_apply]
    have h1 : (a * P * b) f = f := by
      simpa using congr_arg (fun T : L2Nat →L[ℂ] L2Nat ↦ T f) hab
    calc f = a (P (b f)) := h1.symm
      _ = ((b f) 0) • v := by rw [hPf, map_smul]
  have hv0_ne : v 0 ≠ 0 := by
    have h1 : (1 : ℂ) = (b e₀) 0 * v 0 := by
      simpa [e₀, lp.single_apply] using congr_arg (fun g : L2Nat ↦ g 0) (hrank e₀)
    intro hv0; rw [hv0, mul_zero] at h1; exact one_ne_zero h1
  have hb1_zero : (b e₁) 0 = 0 := by
    have h1 : (0 : ℂ) = (b e₁) 0 * v 0 := by
      simpa [e₁, lp.single_apply] using congr_arg (fun g : L2Nat ↦ g 0) (hrank e₁)
    exact (mul_eq_zero.mp h1.symm).resolve_right hv0_ne
  have hcontra := congr_arg (fun g : L2Nat ↦ g 1) (hrank e₁)
  simp [e₁, lp.single_apply, hb1_zero] at hcontra

end PurelyInfiniteCStarAlgebra

end CStarAlgebra
