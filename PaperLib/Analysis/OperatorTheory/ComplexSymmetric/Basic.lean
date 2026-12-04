module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.OperatorTheory.OperatorTransform.MeanTransform
public import PaperLib.Analysis.InnerProductSpace.BlockOperator

/-!
# $C$-Symmetric Operators, Complex Symmetric Operators, and Symmetric Matrix Equivalence

Building on `PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation`, this module develops
$C$-symmetric and complex symmetric bounded linear operators on complete complex Hilbert spaces:

1. **$C$-symmetry and algebraic closure**: `PaperLib.ContinuousLinearMap.IsCSymmetric`,
   `PaperLib.ContinuousLinearMap.IsComplexSymmetric`, intertwining and inner-product criteria,
   linear subspace closure, adjoint/power stability, and antiunitary kernel/eigenspace symmetry.
2. **Unitary stability, direct sums, and symmetric matrix characterizations**: stability under
   unitary conjugation (`PaperLib.LinearIsometryEquiv.unitaryConj`), block-diagonal direct sums,
   and `ℓ²`-Hilbert direct sums, and equivalence of `IsComplexSymmetric` with having a symmetric
   matrix in an orthonormal `HilbertBasis`
   (`PaperLib.ContinuousLinearMap.isComplexSymmetric_iff_exists_hilbertBasis_symm`) or unitary
   equivalence to a `l2CoordConj`-symmetric operator on `ℓ²(ι, ℂ)`
   (`PaperLib.ContinuousLinearMap.isComplexSymmetric_iff_unitarily_equiv_l2_symmetric`).

## Main definitions

- `PaperLib.ContinuousLinearMap.IsCSymmetric`
- `PaperLib.ContinuousLinearMap.IsComplexSymmetric`

## Main results

- `PaperLib.InnerProductSpace.IsConjugation.isCSymmetric_iff_intertwine`,
  `PaperLib.InnerProductSpace.IsConjugation.isCSymmetric_iff_inner`,
  `PaperLib.InnerProductSpace.IsConjugation.isCSymmetric_one`.
- `PaperLib.ContinuousLinearMap.IsCSymmetric.adjoint`,
  `PaperLib.ContinuousLinearMap.IsCSymmetric.pow`,
  `PaperLib.ContinuousLinearMap.IsCSymmetric.mem_ker_iff`,
  `PaperLib.ContinuousLinearMap.IsCSymmetric.apply_eq_smul_iff`.
- `PaperLib.ContinuousLinearMap.isComplexSymmetric_unitaryConj_iff`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_blockDiag`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_lp_mapCLM`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_iff_exists_hilbertBasis_symm`,
  `PaperLib.ContinuousLinearMap.isComplexSymmetric_iff_unitarily_equiv_l2_symmetric`.

## References

- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. 358 (2006), no. 3, 1285–1315, DOI: `10.1090/s0002-9947-05-03742-6`.
- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications II*,
  Trans. Amer. Math. Soc. 359 (2007), no. 8, 3913–3931, DOI: `10.1090/s0002-9947-07-04213-4`.
- S. R. Garcia, E. Prodan, and M. Putinar, *Mathematical and physical aspects of complex symmetric
  operators*, J. Phys. A 47 (2014), no. 35, 353001, DOI: `10.1088/1751-8113/47/35/353001`.
-/

public section

open scoped ENNReal InnerProductSpace lp

namespace PaperLib

open _root_.InnerProductSpace _root_.ContinuousLinearMap
open PaperLib.InnerProductSpace
open PaperLib.LinearIsometryEquiv (unitaryConj unitaryConj_apply unitaryConj_adjoint)

section ComplexSymmetric

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace ContinuousLinearMap

/-- A bounded linear operator `T : H →L[ℂ] H` is *$C$-symmetric* with respect to `C : H ≃ₗᵢ⋆[ℂ] H`
if $T x = C(T^*(C x))$ for all $x \in H$ ($T = C T^* C$). -/
@[expose] def IsCSymmetric (C : H ≃ₗᵢ⋆[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  T = conjOp C T.adjoint

/-- Pointwise characterization of `PaperLib.ContinuousLinearMap.IsCSymmetric`. -/
@[grind =]
theorem isCSymmetric_iff {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} :
    IsCSymmetric C T ↔ ∀ x : H, T x = C (T.adjoint (C x)) :=
  _root_.ContinuousLinearMap.ext_iff

/-- Applying a $C$-symmetric operator expands as `C (T.adjoint (C x))`. -/
theorem IsCSymmetric.apply {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) (x : H) :
    T x = C (T.adjoint (C x)) :=
  isCSymmetric_iff.mp hT x

end ContinuousLinearMap

namespace InnerProductSpace

open PaperLib.ContinuousLinearMap

/-- For a conjugation `C`, `IsCSymmetric C T` is equivalent to the intertwining identity
`T (C x) = C (T.adjoint x)` ($T C = C T^*$). -/
theorem IsConjugation.isCSymmetric_iff_intertwine
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} :
    IsCSymmetric C T ↔ ∀ x : H, T (C x) = C (T.adjoint x) := by
  rw [isCSymmetric_iff]
  constructor
  · intro h x
    rw [h (C x), hC.apply_apply]
  · intro h x
    have hx := h (C x)
    rwa [hC.apply_apply] at hx

/-- Inner-product symmetry characterization of `IsCSymmetric`: for a conjugation `C`, `T` is
`C`-symmetric if and only if $\langle C x, T y \rangle = \langle C y, T x \rangle$ for all
$x, y$. -/
theorem IsConjugation.isCSymmetric_iff_inner
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C)
    {T : H →L[ℂ] H} :
    IsCSymmetric C T ↔ ∀ x y : H, ⟪C x, T y⟫_ℂ = ⟪C y, T x⟫_ℂ := by
  rw [isCSymmetric_iff]
  constructor
  · intro hT x y
    rw [hT y, inner_conjLinearIsometryEquiv, _root_.ContinuousLinearMap.adjoint_inner_left]
  · intro h x
    refine ext_inner_left ℂ fun z ↦ ?_
    rw [← hC z, h (C z) x, inner_conjLinearIsometryEquiv,
      _root_.ContinuousLinearMap.adjoint_inner_left]

/-- `1` (`ContinuousLinearMap.id ℂ H`) is $C$-symmetric for every conjugation `C`. -/
theorem IsConjugation.isCSymmetric_one
    {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) :
    IsCSymmetric C (1 : H →L[ℂ] H) := by
  rw [IsCSymmetric, show (1 : H →L[ℂ] H).adjoint = 1 from _root_.ContinuousLinearMap.adjoint_id]
  exact hC.conjOp_one.symm

end InnerProductSpace

namespace ContinuousLinearMap

/-- A bounded linear operator `T : H →L[ℂ] H` is *complex symmetric* if there exists a conjugation
`C` on `H` with respect to which `T` is $C$-symmetric. -/
@[expose] def IsComplexSymmetric (T : H →L[ℂ] H) : Prop :=
  ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsCSymmetric C T

/-- Existential characterization of `PaperLib.ContinuousLinearMap.IsComplexSymmetric`. -/
@[grind =]
theorem isComplexSymmetric_iff {T : H →L[ℂ] H} :
    IsComplexSymmetric T ↔ ∃ C : H ≃ₗᵢ⋆[ℂ] H, IsConjugation C ∧ IsCSymmetric C T := by rfl

/-- `0` is $C$-symmetric for every `C`. -/
@[simp]
theorem isCSymmetric_zero (C : H ≃ₗᵢ⋆[ℂ] H) : IsCSymmetric C (0 : H →L[ℂ] H) := by
  ext x
  simp

/-- `0` is complex symmetric on every Hilbert space. -/
theorem isComplexSymmetric_zero : IsComplexSymmetric (0 : H →L[ℂ] H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  exact ⟨conjConjugation b.repr.symm (l2CoordConj w),
    (isConjugation_l2CoordConj w).conjConjugation, isCSymmetric_zero _⟩

/-- `1` is complex symmetric on every Hilbert space. -/
theorem isComplexSymmetric_one : IsComplexSymmetric (1 : H →L[ℂ] H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have hC : IsConjugation (conjConjugation b.repr.symm (l2CoordConj w)) :=
    (isConjugation_l2CoordConj w).conjConjugation
  exact ⟨_, hC, hC.isCSymmetric_one⟩

/-- The sum of two $C$-symmetric operators (for the same `C`) is $C$-symmetric. -/
theorem IsCSymmetric.add {C : H ≃ₗᵢ⋆[ℂ] H} {S T : H →L[ℂ] H}
    (hS : IsCSymmetric C S) (hT : IsCSymmetric C T) : IsCSymmetric C (S + T) := by
  rw [isCSymmetric_iff]
  intro x
  simp [map_add, hS.apply x, hT.apply x]

/-- Any scalar multiple `c • T` of a $C$-symmetric operator is $C$-symmetric. -/
theorem IsCSymmetric.smul {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H} (c : ℂ)
    (hT : IsCSymmetric C T) : IsCSymmetric C (c • T) := by
  rw [isCSymmetric_iff]
  intro x
  rw [smul_apply, _root_.ContinuousLinearMap.adjoint.map_smulₛₗ,
    smul_apply, map_smulₛₗ, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← IsCSymmetric.apply hT x]

/-- Subtracting $C$-symmetric operators preserves `IsCSymmetric`. -/
theorem IsCSymmetric.sub {C : H ≃ₗᵢ⋆[ℂ] H} {S T : H →L[ℂ] H}
    (hS : IsCSymmetric C S) (hT : IsCSymmetric C T) : IsCSymmetric C (S - T) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ T]
  exact hS.add (hT.smul (-1))

/-- Adding a scalar multiple of the identity `c • 1` preserves `IsCSymmetric` for a conjugation
`C`. -/
theorem IsCSymmetric.add_smul_one {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) (hC : IsConjugation C) (c : ℂ) : IsCSymmetric C (T + c • 1) :=
  hT.add (hC.isCSymmetric_one.smul c)

/-- Adding a scalar multiple of the identity preserves `IsComplexSymmetric`. -/
theorem IsComplexSymmetric.add_smul_one {T : H →L[ℂ] H} (hT : IsComplexSymmetric T) (c : ℂ) :
    IsComplexSymmetric (T + c • 1) := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨C, hC, IsCSymmetric.add_smul_one hCT hC c⟩

/-- Scalar multiples of complex symmetric operators are complex symmetric. -/
theorem IsComplexSymmetric.smul {T : H →L[ℂ] H} (hT : IsComplexSymmetric T) (c : ℂ) :
    IsComplexSymmetric (c • T) := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨C, hC, hCT.smul c⟩

/-- If `T` is $C$-symmetric for a conjugation `C`, then `T.adjoint` is also $C$-symmetric. -/
theorem IsCSymmetric.adjoint {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) (hC : IsConjugation C) : IsCSymmetric C T.adjoint := by
  rw [hC.isCSymmetric_iff_intertwine]
  intro x
  rw [_root_.ContinuousLinearMap.adjoint_adjoint]
  exact C.injective (by rw [hC (T x), ← IsCSymmetric.apply hT x])

private lemma adjoint_pow (T : H →L[ℂ] H) (n : ℕ) :
    (T ^ n).adjoint = T.adjoint ^ n := by
  simp [← _root_.ContinuousLinearMap.star_eq_adjoint, star_pow]

/-- Powers `T ^ n` of a $C$-symmetric operator are $C$-symmetric when `C` is a conjugation. -/
theorem IsCSymmetric.pow {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) (hC : IsConjugation C) (n : ℕ) : IsCSymmetric C (T ^ n) := by
  rw [IsCSymmetric, adjoint_pow, hC.conjOp_pow]
  exact congrArg (· ^ n) hT

/-- Norm identity `‖T x‖ = ‖T.adjoint (C x)‖` for a $C$-symmetric operator. -/
theorem IsCSymmetric.norm_apply_eq {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) (x : H) :
    ‖T x‖ = ‖T.adjoint (C x)‖ := by
  rw [IsCSymmetric.apply hT x, C.norm_map]

/-- Kernel intertwining: if `T` is $C$-symmetric for a conjugation `C`, then $T^n x = 0 \iff
(T^*)^n (C x) = 0$. -/
theorem IsCSymmetric.pow_apply_eq_zero_iff {C : H ≃ₗᵢ⋆[ℂ] H}
    {T : H →L[ℂ] H} (hT : IsCSymmetric C T) (hC : IsConjugation C) (n : ℕ) (x : H) :
    (T ^ n) x = 0 ↔ (T.adjoint ^ n) (C x) = 0 := by
  have hn := IsCSymmetric.apply (IsCSymmetric.pow hT hC n) x
  rw [adjoint_pow] at hn
  rw [hn]
  exact ⟨fun h ↦ C.injective (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩

/-- Kernel membership intertwining: $x \in \ker T \iff C x \in \ker T^*$. -/
theorem IsCSymmetric.mem_ker_iff {C : H ≃ₗᵢ⋆[ℂ] H}
    {T : H →L[ℂ] H} (hT : IsCSymmetric C T) (hC : IsConjugation C) (x : H) :
    x ∈ LinearMap.ker T.toLinearMap ↔ C x ∈ LinearMap.ker T.adjoint.toLinearMap := by
  simpa [LinearMap.mem_ker] using IsCSymmetric.pow_apply_eq_zero_iff hT hC 1 x

/-- Eigenspace intertwining: if `T` is $C$-symmetric for a conjugation `C`, then
$T x = \mu x \iff T^* (C x) = \overline{\mu} (C x)$. -/
theorem IsCSymmetric.apply_eq_smul_iff {C : H ≃ₗᵢ⋆[ℂ] H}
    {T : H →L[ℂ] H} (hT : IsCSymmetric C T) (hC : IsConjugation C) (μ : ℂ) (x : H) :
    T x = μ • x ↔ T.adjoint (C x) = (starRingEnd ℂ μ) • C x := by
  have hsub : IsCSymmetric C (T - μ • 1) := hT.sub (hC.isCSymmetric_one.smul μ)
  have hmem := IsCSymmetric.mem_ker_iff hsub hC x
  have hadj : (T - μ • (1 : H →L[ℂ] H)).adjoint = T.adjoint - (starRingEnd ℂ μ) • 1 := by
    rw [map_sub, _root_.ContinuousLinearMap.adjoint.map_smulₛₗ,
      show (1 : H →L[ℂ] H).adjoint = 1 from _root_.ContinuousLinearMap.adjoint_id]
  rw [hadj] at hmem
  simpa [LinearMap.mem_ker, sub_eq_zero] using hmem

end ContinuousLinearMap

end ComplexSymmetric

namespace ContinuousLinearMap

section ComplexSymmetricEquiv

universe u v

variable {H : Type u} {K : Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Adjoint of `unitaryConj U T`. -/
theorem adjoint_unitaryConj (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    (unitaryConj U T).adjoint = unitaryConj U T.adjoint :=
  (unitaryConj_adjoint U T).symm

/-- Unitary equivalence preserves `IsCSymmetric` via `conjConjugation`. -/
theorem IsCSymmetric.unitaryConj {U : H ≃ₗᵢ[ℂ] K} {C : H ≃ₗᵢ⋆[ℂ] H} {T : H →L[ℂ] H}
    (hT : IsCSymmetric C T) :
    IsCSymmetric (conjConjugation U C) (PaperLib.LinearIsometryEquiv.unitaryConj U T) := by
  rw [isCSymmetric_iff]
  intro y
  rw [adjoint_unitaryConj]
  simp only [unitaryConj_apply, conjConjugation_apply, LinearIsometryEquiv.symm_apply_apply,
    hT.apply (U.symm y)]

/-- Unitary equivalence preserves `IsComplexSymmetric`. -/
theorem isComplexSymmetric_of_unitary_equiv (U : H ≃ₗᵢ[ℂ] K) {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    IsComplexSymmetric (unitaryConj U T) := by
  obtain ⟨C, hC, hCT⟩ := hT
  exact ⟨conjConjugation U C, hC.conjConjugation, hCT.unitaryConj⟩

/-- Unitary equivalence characterization of `IsComplexSymmetric`. -/
theorem isComplexSymmetric_unitaryConj_iff (U : H ≃ₗᵢ[ℂ] K) (T : H →L[ℂ] H) :
    IsComplexSymmetric (unitaryConj U T) ↔ IsComplexSymmetric T := by
  refine ⟨fun h ↦ ?_, isComplexSymmetric_of_unitary_equiv U⟩
  have h' := isComplexSymmetric_of_unitary_equiv U.symm h
  convert h' using 1
  ext x
  simp

/-- Binary block-diagonal orthogonal direct sum of two complex symmetric operators on
`WithLp 2 (H × K)` is complex symmetric. -/
theorem isComplexSymmetric_blockDiag {T₁ : H →L[ℂ] H} {T₂ : K →L[ℂ] K}
    (h₁ : IsComplexSymmetric T₁) (h₂ : IsComplexSymmetric T₂) :
    IsComplexSymmetric (_root_.ContinuousLinearMap.blockOp T₁ 0 0 T₂) := by
  obtain ⟨C₁, hC₁, hT₁⟩ := h₁
  obtain ⟨C₂, hC₂, hT₂⟩ := h₂
  refine ⟨prodConjEquiv C₁ C₂, hC₁.prod hC₂, isCSymmetric_iff.mpr fun x ↦ ?_⟩
  rw [_root_.ContinuousLinearMap.adjoint_blockOp]
  refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
  · simp [_root_.ContinuousLinearMap.blockOp_def, IsCSymmetric.apply hT₁ x.fst]
  · simp [_root_.ContinuousLinearMap.blockOp_def, IsCSymmetric.apply hT₂ x.snd]

/-- Arbitrary $\ell^2$-Hilbert direct sum `lp.mapCLM 2 T hM hTM` of uniformly bounded complex
symmetric operators is complex symmetric. -/
theorem isComplexSymmetric_lp_mapCLM {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (T : ∀ i, E i →L[ℂ] E i) {M : ℝ} (hM : 0 ≤ M) (hTM : ∀ i, ‖T i‖ ≤ M)
    (hT : ∀ i, IsComplexSymmetric (T i)) :
    IsComplexSymmetric (lp.mapCLM 2 T hM hTM) := by
  choose C hC hCT using hT
  have hTM' : ∀ i, ‖(T i).adjoint‖ ≤ M := fun i ↦ by
    rw [_root_.ContinuousLinearMap.adjoint.norm_map]
    exact hTM i
  refine ⟨lpConjEquiv C, IsConjugation.lp hC, isCSymmetric_iff.mpr fun x ↦ ?_⟩
  rw [lp.adjoint_mapCLM T hM hTM hM hTM']
  ext i
  simp [IsCSymmetric.apply (hCT i) (x i)]

/-- On $\ell^2(\iota, \mathbb{C})$, a bounded operator `S` is `l2CoordConj ι`-symmetric if and only
if its matrix entries are symmetric: $\langle e_i, S e_j \rangle = \langle e_j, S e_i \rangle$ for
all $i, j \in \iota$. -/
theorem isCSymmetric_l2CoordConj_iff {ι : Type*} [DecidableEq ι] (S : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    IsCSymmetric (l2CoordConj ι) S ↔
      ∀ i j : ι,
        ⟪lp.single 2 i (1 : ℂ), S (lp.single 2 j 1)⟫_ℂ =
          ⟪lp.single 2 j (1 : ℂ), S (lp.single 2 i 1)⟫_ℂ := by
  have hcoord : ∀ (v : ℓ²(ι, ℂ)) (k : ι), ⟪lp.single 2 k (1 : ℂ), v⟫_ℂ = v k := by
    intro v k
    rw [lp.inner_eq_tsum, tsum_eq_single k]
    · simp
    · intro m hm
      simp [Pi.single_eq_of_ne hm]
  constructor
  · intro hS i j
    rw [hcoord, hS.apply, l2CoordConj_apply, l2CoordConj_single, map_one, ← hcoord,
      _root_.ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  · intro hsymm
    have hbasis : ∀ j i : ι, (S (lp.single 2 j 1)) i =
        (conjOp (l2CoordConj ι) S.adjoint (lp.single 2 j 1)) i := by
      intro j i
      rw [conjOp_apply, l2CoordConj_single, map_one, l2CoordConj_apply, ← hcoord, ← hcoord,
        _root_.ContinuousLinearMap.adjoint_inner_right, inner_conj_symm, hsymm i j]
    rw [IsCSymmetric]
    refine lp.ext_continuousLinearMap (by norm_num) fun j ↦
      _root_.ContinuousLinearMap.ext_ring ?_
    ext i
    simpa using hbasis j i

/-- **Hilbert-basis symmetric matrix characterization**: `T : H →L[ℂ] H` is complex symmetric if
and only if there exists an orthonormal `HilbertBasis` `b` of `H` in which `T` has symmetric matrix
entries $\langle b_i, T b_j \rangle = \langle b_j, T b_i \rangle$. -/
theorem isComplexSymmetric_iff_exists_hilbertBasis_symm (T : H →L[ℂ] H) :
    IsComplexSymmetric T ↔
      ∃ (ι : Type u) (b : HilbertBasis ι ℂ H),
        ∀ i j : ι, ⟪b i, T (b j)⟫_ℂ = ⟪b j, T (b i)⟫_ℂ := by
  classical
  constructor
  · rintro ⟨C, hC, hCT⟩
    obtain ⟨w, b, hfix, -⟩ := exists_hilbertBasis_fixed_of_isConjugation hC
    refine ⟨w, b, fun i j ↦ ?_⟩
    have h := hC.isCSymmetric_iff_inner.mp hCT (b i) (b j)
    rwa [hfix i, hfix j] at h
  · rintro ⟨ι, b, hsymm⟩
    have hS : IsCSymmetric (l2CoordConj ι) (unitaryConj b.repr T) := by
      rw [isCSymmetric_l2CoordConj_iff]
      intro i j
      rw [unitaryConj_apply, unitaryConj_apply, b.repr_symm_single, b.repr_symm_single,
        ← b.repr_self i, ← b.repr_self j, b.repr.inner_map_map, b.repr.inner_map_map, hsymm i j]
    exact (isComplexSymmetric_unitaryConj_iff b.repr T).mp
      ⟨l2CoordConj ι, isConjugation_l2CoordConj ι, hS⟩

/-- **Symmetric $\ell^2$-matrix characterization**: `T : H →L[ℂ] H` is complex symmetric if and
only if `T` is unitarily equivalent (`U : H ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)`) to an `l2CoordConj ι`-symmetric
operator on $\ell^2(\iota, \mathbb{C})$ (whose standard-basis matrix is symmetric by
`isCSymmetric_l2CoordConj_iff`). -/
theorem isComplexSymmetric_iff_unitarily_equiv_l2_symmetric (T : H →L[ℂ] H) :
    IsComplexSymmetric T ↔
      ∃ (ι : Type u) (U : H ≃ₗᵢ[ℂ] ℓ²(ι, ℂ)),
        IsCSymmetric (l2CoordConj ι) (unitaryConj U T) := by
  classical
  rw [isComplexSymmetric_iff_exists_hilbertBasis_symm]
  constructor
  · rintro ⟨ι, b, hsymm⟩
    refine ⟨ι, b.repr, (isCSymmetric_l2CoordConj_iff _).mpr fun i j ↦ ?_⟩
    rw [unitaryConj_apply, unitaryConj_apply, b.repr_symm_single, b.repr_symm_single,
      ← b.repr_self i, ← b.repr_self j, b.repr.inner_map_map, b.repr.inner_map_map, hsymm i j]
  · rintro ⟨ι, U, hS⟩
    have hCS : IsComplexSymmetric (unitaryConj U T) :=
      ⟨l2CoordConj ι, isConjugation_l2CoordConj ι, hS⟩
    rw [← isComplexSymmetric_iff_exists_hilbertBasis_symm]
    exact (isComplexSymmetric_unitaryConj_iff U T).mp hCS

private noncomputable def witnessNonSymmThreeOp :
    EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun x := WithLp.toLp 2 ![2 * x 1, x 2, 0]
      map_add' x y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_add]
      map_smul' c x := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        fin_cases i <;> simp [mul_left_comm] }

/-- Nontrivial positive and negative witnesses for
`PaperLib.ContinuousLinearMap.IsComplexSymmetric` on `EuclideanSpace ℂ (Fin 3)`. -/
private theorem exists_nontrivial_isComplexSymmetric_witnesses :
    (∃ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3), IsComplexSymmetric T) ∧
    (∃ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3), ¬ IsComplexSymmetric T) := by
  refine ⟨⟨1, isComplexSymmetric_one⟩, ⟨witnessNonSymmThreeOp, ?_⟩⟩
  rintro ⟨C, hC, hCT⟩
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  set T := witnessNonSymmThreeOp
  have hTe0 : T (e 0) = 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [T, witnessNonSymmThreeOp, e, EuclideanSpace.basisFun_apply]
  have hTe1 : T (e 1) = (2 : ℂ) • e 0 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [T, witnessNonSymmThreeOp, e, EuclideanSpace.basisFun_apply]
  have hTe2 : T (e 2) = e 1 := by
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [T, witnessNonSymmThreeOp, e, EuclideanSpace.basisFun_apply]
  have hv_decomp : ∀ v : EuclideanSpace ℂ (Fin 3), v = v 0 • e 0 + v 1 • e 1 + v 2 • e 2 := by
    intro v
    refine WithLp.ofLp_injective 2 <| funext fun i ↦ ?_
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have hTadj_e0 : T.adjoint (e 0) = (2 : ℂ) • e 1 := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [_root_.ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [hv_decomp v]
    conv_rhs => rw [hv_decomp v]
    have hc2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
    simp [map_add, map_smul, hTe0, hTe1, hTe2, inner_add_right, inner_smul_right, inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal, hc2, mul_comm]
  have hTadj_e1 : T.adjoint (e 1) = e 2 := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [_root_.ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [hv_decomp v]
    conv_rhs => rw [hv_decomp v]
    simp [map_add, map_smul, hTe0, hTe1, hTe2, inner_add_right, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
  have hTadj_e2 : T.adjoint (e 2) = 0 := by
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [_root_.ContinuousLinearMap.adjoint_inner_left]
    conv_lhs => rw [hv_decomp v]
    simp [map_add, map_smul, hTe0, hTe1, hTe2, inner_add_right, inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
  have hCe0_span : C (e 0) = (C (e 0) 2) • e 2 := by
    set u := C (e 0)
    have hCe0_ker : T.adjoint u = 0 :=
      LinearMap.mem_ker.mp
        ((IsCSymmetric.mem_ker_iff hCT hC (e 0)).mp (LinearMap.mem_ker.mpr hTe0))
    have hv := hv_decomp u
    have h0 : T.adjoint (u 0 • e 0 + u 1 • e 1 + u 2 • e 2) = 0 := hv ▸ hCe0_ker
    simp only [map_add, map_smul, hTadj_e0, hTadj_e1, hTadj_e2, smul_zero, add_zero,
      smul_smul] at h0
    have hc0 : u 0 = 0 := by
      have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 1) h0
      simpa [e, EuclideanSpace.basisFun_apply] using h1
    have hc1 : u 1 = 0 := by
      have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 3) ↦ w 2) h0
      simpa [e, EuclideanSpace.basisFun_apply] using h2
    conv_lhs => rw [hv]
    rw [hc0, hc1, zero_smul, zero_smul, add_zero, zero_add]
  have hnorm_c : ‖C (e 0) 2‖ = 1 := by
    have hn : ‖C (e 0)‖ = 1 := by rw [C.norm_map, e.orthonormal.1 0]
    rw [hCe0_span, norm_smul, e.orthonormal.1 2, mul_one] at hn
    exact hn
  have hnorm_lhs : ‖T.adjoint (e 0)‖ = 2 := by
    rw [hTadj_e0, norm_smul, e.orthonormal.1 1]
    norm_num
  have hnorm_rhs : ‖T.adjoint (e 0)‖ = 1 := by
    have heq : T (C (e 0)) = C (T.adjoint (e 0)) :=
      (hC.isCSymmetric_iff_intertwine.mp hCT) (e 0)
    have hn := congrArg norm heq
    rw [C.norm_map, hCe0_span, map_smul, hTe2, norm_smul, hnorm_c, e.orthonormal.1 1,
      one_mul] at hn
    exact hn.symm
  linarith

end ComplexSymmetricEquiv

end ContinuousLinearMap

end PaperLib
