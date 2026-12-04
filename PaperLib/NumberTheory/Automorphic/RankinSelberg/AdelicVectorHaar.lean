/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Adele.CharacterThetaEstimates
public import PaperLib.NumberTheory.Automorphic.AdelicSatake
public import PaperLib.NumberTheory.Automorphic.MatrixPoissonSummation
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import Mathlib.LinearAlgebra.Matrix.Transvection

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Gauss–Jordan Transvection Generation, Factorizable Adelic Vectors, and Haar Scaling

For a global number field $F$ and rank $n$, this module develops the linear-algebraic and
additive-Haar foundations on $\mathbb{A}_F^n$ under standard Lean axioms:

1. **Gauss–Jordan Transvection Generation and Determinant Product Formula**:
   Every $g \in \mathrm{GL}_n(K)$ over a field $K$ lies in `elementaryTransvectionDiagSubgroup`
   (`elementaryTransvectionDiagSubgroup_eq_top`), every $\gamma \in \mathrm{GL}_n(F)$ satisfies
   $\|\det \iota(\gamma)\|_{\mathbb{A}_F} = 1$ (`ideleNorm_det_rationalGLHom`,
   `adelicDetNorm_rationalGLHom`), and central scalars satisfy
   $\|\det(z I_n)\|_{\mathbb{A}_F} = \|z\|_{\mathbb{A}_F}^n$ (`ideleNorm_det_scalar`,
   `adelicDetNorm_scalar`).
2. **Factorizable $n$-Variable Adelic Test Functions and Vector Haar Scaling**:
   `AdelicFactorizedVec F n` bundles $\Phi = \Phi_\infty \otimes \Phi_{\mathrm{fin}}$ on
   $\mathbb{A}_F^n$, closed under `glAct` and `ideleScale`, with finite coset-box decomposition
   `exists_fin_coset_sum` and right $\mathrm{GL}_n(\mathbb{A}_F)$ Haar Jacobian
   $|\det g|_{\mathbb{A}_F}^{-1}$ (`integral_vecMul_vecAdelicHaar`).

## Main declarations

In `namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries`:
- `diagonalGL`, `det_diagonalGL`, `transvectionGL`, `det_transvectionGL`, `transposeGL`,
  `elementaryTransvectionDiagSubgroup`, `elementaryTransvectionDiagSubgroup_eq_top`
- `adelicDetNorm_rationalGLHom`, `ideleNorm_det_rationalGLHom`, `ideleNorm_det_scalar`,
  `adelicDetNorm_scalar`, `vecMul_scalar_eq`, `ratAdelicVec`, `ratFinVec`
- `EuclidVec`, `coordMixedToEuclid`, `uncurryEuclid`, `mixedVecToEuclid`,
  `inner_mixedVecToEuclid`, `measurePreserving_coordMixedToEuclid`,
  `measurePreserving_mixedVecToEuclid`
- `AdelicFactorizedVec`, `boxFactorizedVec`, `glAct`, `ideleScale`, `exists_fin_coset_sum`
- `vecAdelicHaar`, `adelicVecSplitEquiv`, `measurePreserving_adelicVecSplitEquiv`,
  `integral_vecMul_vecAdelicHaar`
-/

public noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Module
  NumberField NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
  Set Topology TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate ENNReal Matrix MatrixGroups NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap nonZeroDivisors NumberField.AdeleRing
  NumberField.AdelicTheta.Global

open AutomorphicForm
open PaperLib.AutomorphicForm
namespace PaperLib
open PaperLib.NumberField.AdelicTheta.Global
namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealAVH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexAVH {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### 1. Gauss–Jordan Transvection Generation and Determinant Product Formula -/

section GaussJordanAndProductFormula

/-- Determinant of `AutomorphicForm.diagonalGL d` equals $\prod_i d_i$. -/
@[simp]
theorem det_diagonalGL {n : ℕ} {R : Type*} [CommRing R] (d : Fin n → Rˣ) :
    Matrix.GeneralLinearGroup.det (AutomorphicForm.diagonalGL d) = ∏ i : Fin n, d i :=
  Units.ext <| by
    change (AutomorphicForm.diagonalGL d : Matrix (Fin n) (Fin n) R).det = ↑(∏ i : Fin n, d i)
    rw [AutomorphicForm.coe_diagonalGL, Matrix.det_diagonal, Units.coe_prod]

/-- Elementary transvection $I_n + c E_{i, j} \in \mathrm{GL}_n(R)$ for $i \ne j$. -/
@[expose] def transvectionGL {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R) :
    GL (Fin n) R :=
  ⟨Matrix.transvection i j c, Matrix.transvection i j (-c),
    by rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel,
      Matrix.transvection_zero],
    by rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel,
      Matrix.transvection_zero]⟩

/-- Determinant of `transvectionGL hij c` equals `1`. -/
@[simp]
theorem det_transvectionGL {n : ℕ} {R : Type*} [CommRing R] {i j : Fin n} (hij : i ≠ j) (c : R) :
    Matrix.GeneralLinearGroup.det (transvectionGL hij c) = 1 :=
  Units.ext (Matrix.det_transvection_of_ne i j hij c)

/-- Transpose $g^T \in \mathrm{GL}_n(R)$ of $g \in \mathrm{GL}_n(R)$. -/
@[expose] def transposeGL {n : ℕ} {R : Type*} [CommRing R] (g : GL (Fin n) R) : GL (Fin n) R :=
  ⟨(g.val)ᵀ, ((g⁻¹).val)ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

/-- Subgroup of $\mathrm{GL}_n(R)$ generated by `AutomorphicForm.diagonalGL` and
`transvectionGL`. -/
@[expose] def elementaryTransvectionDiagSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup (GL (Fin n) R) :=
  Subgroup.closure (Set.range (AutomorphicForm.diagonalGL (n := n) (R := R)) ∪
    {g | ∃ (i j : Fin n) (hij : i ≠ j) (c : R), g = transvectionGL hij c})

/-- **Gauss–Jordan Generation**: over any field $K$, $\mathrm{GL}_n(K)$ is generated by invertible
diagonal matrices and elementary transvections. -/
theorem elementaryTransvectionDiagSubgroup_eq_top (n : ℕ) (K : Type*) [Field K] :
    elementaryTransvectionDiagSubgroup n K = ⊤ := by
  classical
  rw [eq_top_iff]
  intro g _
  obtain ⟨u, hu, hval⟩ : ∃ u ∈ elementaryTransvectionDiagSubgroup n K, u.val = g.val := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero
      (fun M ↦ ∃ u ∈ elementaryTransvectionDiagSubgroup n K, u.val = M) g.val
      (Matrix.GeneralLinearGroup.det g).ne_zero ?_ ?_ ?_
    · intro D hD
      rw [Matrix.det_diagonal] at hD
      refine ⟨AutomorphicForm.diagonalGL (fun i ↦ Units.mk0 (D i) fun hi ↦
          hD (Finset.prod_eq_zero (Finset.mem_univ i) hi)),
        Subgroup.subset_closure (Or.inl ⟨_, rfl⟩), Matrix.ext fun i j ↦ ?_⟩
      simp [AutomorphicForm.coe_diagonalGL, Matrix.diagonal]
    · exact fun t ↦ ⟨transvectionGL t.hij t.c,
        Subgroup.subset_closure (Or.inr ⟨t.i, t.j, t.hij, t.c, rfl⟩), rfl⟩
    · rintro _ _ - - ⟨uA, huA, rfl⟩ ⟨uB, huB, rfl⟩
      exact ⟨uA * uB, (elementaryTransvectionDiagSubgroup n K).mul_mem huA huB, rfl⟩
  rwa [← Units.ext hval]

/-- Real-valued global determinant norm $|\det \iota(\gamma)|_{\mathbb{A}_F} = 1$. -/
theorem adelicDetNorm_rationalGLHom {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (γ : GL (Fin n) F) :
    GodementJacquet.adelicDetNorm F (AutomorphicForm.rationalGLHom (𝓞 F) F n γ) = 1 := by
  rw [show AutomorphicForm.rationalGLHom (𝓞 F) F n γ = GodementJacquet.ratToAdelicGL F γ from
    Units.ext rfl, GodementJacquet.adelicDetNorm_rat]

/-- Global idele product formula on $\mathrm{GL}_n(F)$:
$\|\det \iota(\gamma)\|_{\mathbb{A}_F} = 1$. -/
theorem ideleNorm_det_rationalGLHom {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (γ : GL (Fin n) F) :
    ideleNorm (Matrix.GeneralLinearGroup.det (AutomorphicForm.rationalGLHom (𝓞 F) F n γ)) = 1 :=
  Units.ext (NNReal.eq (adelicDetNorm_rationalGLHom n γ))

/-- Idelic determinant norm of $z I_n \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem ideleNorm_det_scalar {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (z : IdeleGroup (𝓞 F) F) :
    ideleNorm (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) z)) =
      ideleNorm z ^ n := by
  rw [show Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n) z) = z ^ n from
    Units.ext (by simp), map_pow]

/-- Real-valued determinant norm of $z I_n \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem adelicDetNorm_scalar {F : Type*} [Field F] [NumberField F] (n : ℕ)
    (z : IdeleGroup (𝓞 F) F) :
    GodementJacquet.adelicDetNorm F (Matrix.GeneralLinearGroup.scalar (Fin n) z) =
      ((ideleNorm z : ℝ≥0) : ℝ) ^ n := by
  rw [GodementJacquet.adelicDetNorm_def, ideleNorm_det_scalar]
  simp

/-- Right vector-matrix multiplication by a scalar matrix $c I_n$ scales by $c$. -/
theorem vecMul_scalar_eq {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) (c : R) :
    Matrix.vecMul x (Matrix.scalar (Fin n) c) = c • x := by
  ext j
  rw [Matrix.scalar_apply, Matrix.vecMul_diagonal]
  exact mul_comm (x j) c

/-- Diagonal rational embedding $F^n \hookrightarrow \mathbb{A}_F^n$. -/
abbrev ratAdelicVec (F : Type*) [Field F] [NumberField F] {n : ℕ} (x : Fin n → F) :
    Fin n → AdeleRing (𝓞 F) F :=
  fun i ↦ algebraMap F (AdeleRing (𝓞 F) F) (x i)

/-- Coordinate evaluation of `ratAdelicVec`. -/
@[simp]
theorem ratAdelicVec_apply (F : Type*) [Field F] [NumberField F] {n : ℕ} (x : Fin n → F)
    (i : Fin n) : ratAdelicVec F x i = algebraMap F (AdeleRing (𝓞 F) F) (x i) := rfl

/-- Diagonal rational embedding $F^n \hookrightarrow \mathbb{A}_{F,\mathrm{fin}}^n$. -/
abbrev ratFinVec (F : Type*) [Field F] [NumberField F] {n : ℕ} (q : Fin n → F) :
    Fin n → FiniteAdeleRing (𝓞 F) F :=
  fun i ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i)

/-- Coordinate evaluation of `ratFinVec`. -/
@[simp]
theorem ratFinVec_apply (F : Type*) [Field F] [NumberField F] {n : ℕ} (q : Fin n → F)
    (i : Fin n) : ratFinVec F q i = algebraMap F (FiniteAdeleRing (𝓞 F) F) (q i) := rfl

/-- Underlying compact open subset of `FiniteAdeleRing (𝓞 F) F` associated to a fractional ideal
`I`. -/
abbrev finIdealSet (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Set (FiniteAdeleRing (𝓞 F) F) :=
  (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))

/-- Definitional unfolding of `finIdealSet`. -/
theorem finIdealSet_def (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    finIdealSet F I = (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F)) := rfl

/-- Complex indicator function of the translated fractional-ideal neighborhood
$c + \widehat{\mathcal{O}}_F(I) \subset \mathbb{A}_{F,\mathrm{fin}}$. -/
abbrev finCosetInd (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c b : FiniteAdeleRing (𝓞 F) F) : ℂ :=
  (c +ᵥ finIdealSet F I).indicator (1 : FiniteAdeleRing (𝓞 F) F → ℂ) b

/-- Definitional evaluation of `finCosetInd`. -/
theorem finCosetInd_apply (F : Type*) [Field F] [NumberField F]
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (c b : FiniteAdeleRing (𝓞 F) F) :
    finCosetInd F I c b = (c +ᵥ finIdealSet F I).indicator (1 : FiniteAdeleRing (𝓞 F) F → ℂ) b :=
  rfl

/-- Standard bottom basis row vector $e_n = (0, \dots, 0, 1) \in R^n$. -/
@[expose] def stdBottomRow (n : ℕ) (R : Type*) [Zero R] [One R] : Fin n → R :=
  fun j ↦ if j.1 + 1 = n then 1 else 0

/-- Coordinate evaluation of `stdBottomRow`. -/
theorem stdBottomRow_apply (n : ℕ) (R : Type*) [Zero R] [One R] (j : Fin n) :
    stdBottomRow n R j = if j.1 + 1 = n then 1 else 0 := rfl

/-- General-rank mirabolic subgroup $P_n(R) \le \mathrm{GL}_n(R)$ stabilizing `stdBottomRow n R`. -/
@[expose]
def mirabolicBottomSubgroup (n : ℕ) (R : Type*) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {p | Matrix.vecMul (stdBottomRow n R) p.val = stdBottomRow n R}
  one_mem' := Matrix.vecMul_one (stdBottomRow n R)
  mul_mem' {p q} hp hq := by
    change Matrix.vecMul (stdBottomRow n R) (p.val * q.val) = stdBottomRow n R
    rw [← Matrix.vecMul_vecMul, hp, hq]
  inv_mem' {p} hp := by
    change Matrix.vecMul (stdBottomRow n R) (p⁻¹).val = stdBottomRow n R
    rw [← hp, Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, hp]

/-- Center-mirabolic subgroup $Z_n(F) \sqcup P_n(F) \le \mathrm{GL}_n(F)$. -/
@[expose]
def centerMirabolicBottomSubgroup (n : ℕ) (F : Type*) [Field F] : Subgroup (GL (Fin n) F) :=
  Subgroup.center (GL (Fin n) F) ⊔ mirabolicBottomSubgroup n F

/-- Definitional unfolding of `centerMirabolicBottomSubgroup`. -/
theorem centerMirabolicBottomSubgroup_def (n : ℕ) (F : Type*) [Field F] :
    centerMirabolicBottomSubgroup n F =
      Subgroup.center (GL (Fin n) F) ⊔ mirabolicBottomSubgroup n F := rfl

/-- For $n \ge 1$ over any field $F$, the bottom row $e_n \, \gamma$ of
$\gamma \in \mathrm{GL}_n(F)$ is nonzero. -/
theorem vecMul_stdBottomRow_ne_zero {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F]
    (γ : GL (Fin n) F) : Matrix.vecMul (stdBottomRow n F) γ.val ≠ 0 := fun h0 ↦ by
  let last : Fin n := ⟨n - 1, by omega⟩
  have h1 : Matrix.vecMul (Matrix.vecMul (stdBottomRow n F) γ.val) (γ⁻¹).val last =
      stdBottomRow n F last := by rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  rw [h0, Matrix.zero_vecMul, Pi.zero_apply, stdBottomRow,
    ite_eq_left (Nat.sub_add_cancel hn)] at h1
  exact zero_ne_one h1

end GaussJordanAndProductFormula

/-! ### 2. Factorizable $n$-Variable Adelic Test Functions and Vector Haar Scaling -/

section FactorizedVecAndHaar

/-- Euclidean coordinate model for $F_\infty^n$. -/
abbrev EuclidVec (F : Type*) [Field F] (n : ℕ) :=
  EuclideanSpace ℝ (Fin n × NumberField.mixedEmbedding.index F)

/-- Continuous $\mathbb{R}$-linear equivalence between `mixedSpace F` and
`EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)`. -/
@[expose] def coordMixedToEuclid (F : Type*) [Field F] [NumberField F] :
    mixedSpace F ≃L[ℝ] EuclideanSpace ℝ (NumberField.mixedEmbedding.index F) :=
  (euclidean.toMixed F).symm.trans (euclidean.stdOrthonormalBasis F).repr.toContinuousLinearEquiv

/-- Continuous $\mathbb{R}$-linear uncurrying equivalence on Euclidean vector coordinates. -/
@[expose] def uncurryEuclid (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (Fin n → EuclideanSpace ℝ (NumberField.mixedEmbedding.index F)) ≃L[ℝ] EuclidVec F n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ WithLp.toLp 2 fun p ↦ WithLp.ofLp (u p.1) p.2
      invFun := fun w i ↦ WithLp.toLp 2 fun k ↦ WithLp.ofLp w (i, k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Continuous $\mathbb{R}$-linear equivalence identifying `Fin n → mixedSpace F` with
`EuclidVec F n`. -/
@[expose] def mixedVecToEuclid (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (Fin n → mixedSpace F) ≃L[ℝ] EuclidVec F n :=
  (ContinuousLinearEquiv.piCongrRight fun _ : Fin n ↦ coordMixedToEuclid F).trans
    (uncurryEuclid F n)

/-- `mixedVecToEuclid` intertwines the coordinate sum of `mixedInner` with the Euclidean inner
product on `EuclidVec F n`. -/
theorem inner_mixedVecToEuclid {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (u v : Fin n → mixedSpace F) :
    ⟪mixedVecToEuclid F n u, mixedVecToEuclid F n v⟫ = ∑ i : Fin n, mixedInner F (u i) (v i) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (∑ k : NumberField.mixedEmbedding.index F,
      ⟪WithLp.ofLp (coordMixedToEuclid F (u i)) k,
        WithLp.ofLp (coordMixedToEuclid F (v i)) k⟫) =
      ⟪coordMixedToEuclid F (u i), coordMixedToEuclid F (v i)⟫ :=
    (PiLp.inner_apply _ _).symm
  change (∑ k, ⟪WithLp.ofLp (coordMixedToEuclid F (u i)) k,
    WithLp.ofLp (coordMixedToEuclid F (v i)) k⟫) = _
  rw [h1]
  change ⟪(euclidean.stdOrthonormalBasis F).repr ((euclidean.toMixed F).symm (u i)),
    (euclidean.stdOrthonormalBasis F).repr ((euclidean.toMixed F).symm (v i))⟫ = _
  rw [LinearIsometryEquiv.inner_map_map, ← mixedInner_toMixed F,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- `coordMixedToEuclid F` preserves Lebesgue `volume`. -/
theorem measurePreserving_coordMixedToEuclid (F : Type*) [Field F] [NumberField F] :
    MeasurePreserving (coordMixedToEuclid F) volume volume :=
  (euclidean.stdOrthonormalBasis F).repr.measurePreserving.comp
    (euclidean.volumePreserving_toMixed_symm F)

/-- `mixedVecToEuclid F n` preserves Lebesgue `volume`. -/
theorem measurePreserving_mixedVecToEuclid (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    MeasurePreserving (mixedVecToEuclid F n) volume volume := by
  have hpi : MeasurePreserving
      (fun u : Fin n → mixedSpace F ↦ fun i ↦ coordMixedToEuclid F (u i)) volume volume :=
    volume_preserving_pi fun _ ↦ measurePreserving_coordMixedToEuclid F
  have hof : MeasurePreserving
      (fun u : Fin n → EuclideanSpace ℝ (NumberField.mixedEmbedding.index F) ↦
        fun i ↦ WithLp.ofLp (u i)) volume volume :=
    volume_preserving_pi fun _ ↦ PiLp.volume_preserving_ofLp (NumberField.mixedEmbedding.index F)
  have hcur : MeasurePreserving
      (fun f : Fin n → NumberField.mixedEmbedding.index F → ℝ ↦
        fun p : Fin n × NumberField.mixedEmbedding.index F ↦ f p.1 p.2) volume volume := by
    have hm : Measurable (fun f : Fin n → NumberField.mixedEmbedding.index F → ℝ ↦
        fun p : Fin n × NumberField.mixedEmbedding.index F ↦ f p.1 p.2) :=
      measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun f : Fin n → NumberField.mixedEmbedding.index F → ℝ ↦
        fun p : Fin n × NumberField.mixedEmbedding.index F ↦ f p.1 p.2) ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i ↦ Set.univ.pi fun k ↦ s (i, k) := by
      ext f
      simp [Prod.forall]
    rw [hpre, volume_pi_pi]
    simp_rw [volume_pi_pi]
    exact (Fintype.prod_prod_type fun p ↦ volume (s p)).symm
  exact ((PiLp.volume_preserving_toLp (Fin n × NumberField.mixedEmbedding.index F)).comp
    (hcur.comp hof)).comp hpi

/-- Factorizable smooth rapid-decay test function $\Phi = \Phi_\infty \otimes \Phi_{\mathrm{fin}}$
on `Fin n → AdeleRing (𝓞 F) F`. -/
structure AdelicFactorizedVec (F : Type*) [Field F] [NumberField F] (n : ℕ) where
  /-- Archimedean Schwartz factor $\Phi_\infty \in \mathcal{S}(F_\infty^n, \mathbb{C})$. -/
  arch : 𝓢(Fin n → mixedSpace F, ℂ)
  /-- Finite-adelic factor $\Phi_{\mathrm{fin}} : \mathbb{A}_{F,\mathrm{fin}}^n \to \mathbb{C}$. -/
  fin : (Fin n → FiniteAdeleRing (𝓞 F) F) → ℂ
  /-- Compact box support and translation invariance of `fin` at fractional-ideal level `I ≤ J`. -/
  exists_fin_level : ∃ I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ, (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧
    (∀ b : Fin n → FiniteAdeleRing (𝓞 F) F,
      (∃ i : Fin n, b i ∉ finiteIdealSubgroup F J) → fin b = 0) ∧
    (∀ b y : Fin n → FiniteAdeleRing (𝓞 F) F,
      (∀ i : Fin n, y i ∈ finiteIdealSubgroup F I) → fin (b + y) = fin b)

/-- Evaluation of $\Phi = \Phi_\infty \otimes \Phi_{\mathrm{fin}}$ on
`x : Fin n → AdeleRing (𝓞 F) F`. -/
instance instCoeFunAdelicFactorizedVec {F : Type*} [Field F] [NumberField F] {n : ℕ} :
    CoeFun (AdelicFactorizedVec F n) (fun _ ↦ (Fin n → AdeleRing (𝓞 F) F) → ℂ) where
  coe Φ x := Φ.arch (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) *
    Φ.fin (fun i ↦ (x i).2)

/-- Explicit evaluation formula for `Φ : AdelicFactorizedVec F n`. -/
theorem AdelicFactorizedVec.coe_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) (x : Fin n → AdeleRing (𝓞 F) F) :
    Φ x = Φ.arch (fun i ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (x i).1) *
      Φ.fin (fun i ↦ (x i).2) := rfl

private lemma fractionalIdeal_le_of_sub {F : Type*} [Field F] [NumberField F]
    {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (h : finIdealSet F I ⊆ finIdealSet F J) :
    (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J := fun q hq ↦
  (algebraMap_mem_finiteIdealSubgroup_iff F q J).mp
    (h ((algebraMap_mem_finiteIdealSubgroup_iff F q I).mpr hq))

/-- Coset-box factorized test function $G \otimes \mathbf{1}_{c + \widehat{\mathcal{O}}_F(I)^n}$. -/
@[expose] def boxFactorizedVec {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (G : 𝓢(Fin n → mixedSpace F, ℂ)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c : Fin n → FiniteAdeleRing (𝓞 F) F) : AdelicFactorizedVec F n where
  arch := G
  fin b := ∏ i : Fin n, finCosetInd F I (c i) (b i)
  exists_fin_level := by
    obtain ⟨J, hJ⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F <|
      (isCompact_finiteIdealSubgroup F I).union
        (isCompact_iUnion fun i ↦
          (isCompact_finiteIdealSubgroup F I).image (continuous_const_vadd (c i)))
    refine ⟨I, J, fractionalIdeal_le_of_sub (Set.subset_union_left.trans hJ),
      fun b ⟨i, hi⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (fun hm ↦ hi (hJ (Or.inr (Set.mem_iUnion.mpr ⟨i, hm⟩)))) _),
      fun b y hy ↦ Finset.prod_congr rfl fun i _ ↦ ?_⟩
    have hiff : (b + y) i ∈ c i +ᵥ finIdealSet F I ↔ b i ∈ c i +ᵥ finIdealSet F I :=
      ⟨fun ⟨z, hz, hzx⟩ ↦ ⟨z - y i, (finiteIdealSubgroup F I).sub_mem hz (hy i), by
          change c i + (z - y i) = b i
          rw [← add_sub_assoc, show c i + z = b i + y i from hzx, add_sub_cancel_right]⟩,
        fun ⟨z, hz, hzx⟩ ↦ ⟨z + y i, (finiteIdealSubgroup F I).add_mem hz (hy i), by
          change c i + (z + y i) = b i + y i
          rw [← add_assoc, show c i + z = b i from hzx]⟩⟩
    by_cases hb : b i ∈ c i +ᵥ finIdealSet F I
    · rw [finCosetInd, Set.indicator_of_mem (hiff.mpr hb), finCosetInd, Set.indicator_of_mem hb]
      rfl
    · rw [finCosetInd, Set.indicator_of_notMem (mt hiff.mp hb), finCosetInd,
        Set.indicator_of_notMem hb]

/-- Archimedean factor of `boxFactorizedVec G I c`. -/
@[simp]
theorem boxFactorizedVec_arch {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (G : 𝓢(Fin n → mixedSpace F, ℂ)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c : Fin n → FiniteAdeleRing (𝓞 F) F) :
    (boxFactorizedVec G I c).arch = G := rfl

/-- Finite-adelic factor of `boxFactorizedVec G I c`. -/
@[simp]
theorem boxFactorizedVec_fin {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (G : 𝓢(Fin n → mixedSpace F, ℂ)) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (c b : Fin n → FiniteAdeleRing (𝓞 F) F) :
    (boxFactorizedVec G I c).fin b = ∏ i : Fin n, finCosetInd F I (c i) (b i) := rfl

/-- Right $\mathrm{GL}_n(\mathbb{A}_F)$-action on `AdelicFactorizedVec F n`:
$(\mathrm{glAct}\,g\,\Phi)(x) = \Phi(x \, g)$. -/
@[expose] def glAct {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (Φ : AdelicFactorizedVec F n) :
    AdelicFactorizedVec F n where
  arch :=
    let g_mix : GL (Fin n) (mixedSpace F) :=
      Matrix.GeneralLinearGroup.map
        ((InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
          (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))) g
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.toContinuousLinearEquiv
        { toFun := fun u ↦ Matrix.vecMul u g_mix.val
          invFun := fun v ↦ Matrix.vecMul v (g_mix⁻¹).val
          map_add' := fun u v ↦ Matrix.add_vecMul g_mix.val u v
          map_smul' := fun r u ↦ funext fun j ↦ by
            simp [Matrix.vecMul, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_assoc]
          left_inv := fun u ↦ by
            dsimp only
            rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
          right_inv := fun v ↦ by
            dsimp only
            rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one] }) Φ.arch
  fin b := Φ.fin (Matrix.vecMul b ((RingHom.snd _ _).mapMatrix g.val))
  exists_fin_level := by
    obtain ⟨I, J, hIJ, hsupp, hinv⟩ := Φ.exists_fin_level
    obtain ⟨M, hM⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F <|
      (isCompact_finiteIdealSubgroup F 1).union <|
        isCompact_iUnion fun i : Fin n ↦ isCompact_iUnion fun j : Fin n ↦
          (isCompact_singleton (x := (g.val i j).2)).union
            (isCompact_singleton (x := ((g⁻¹).val i j).2))
    have h1_M : (1 : F) ∈ (M : FractionalIdeal (𝓞 F)⁰ F) :=
      fractionalIdeal_le_of_sub (Set.subset_union_left.trans hM) (FractionalIdeal.one_mem_one _)
    have hgM (i j : Fin n) : (g.val i j).2 ∈ finiteIdealSubgroup F M :=
      hM (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inl rfl⟩⟩))
    have hginvM (i j : Fin n) : ((g⁻¹).val i j).2 ∈ finiteIdealSubgroup F M :=
      hM (Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Or.inr rfl⟩⟩))
    have hI' : ((I * M⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ I :=
      fun a ha ↦ by
        simpa [show I * M⁻¹ * M = I by group] using FractionalIdeal.mul_mem_mul ha h1_M
    have hJ' : (J : FractionalIdeal (𝓞 F)⁰ F) ≤ (J * M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :=
      fun a ha ↦ by simpa using FractionalIdeal.mul_mem_mul ha h1_M
    refine ⟨I * M⁻¹, J * M, (hI'.trans hIJ).trans hJ', fun b ⟨i, hi⟩ ↦ hsupp _ ?_,
      fun b y hy ↦ ?_⟩
    · by_contra hall
      push Not at hall
      apply hi
      have hv : (RingHom.snd _ _).mapMatrix g.val * (RingHom.snd _ _).mapMatrix (g⁻¹).val = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hmul : Matrix.vecMul (Matrix.vecMul b ((RingHom.snd _ _).mapMatrix g.val))
          ((RingHom.snd _ _).mapMatrix (g⁻¹).val) i = b i := by
        rw [Matrix.vecMul_vecMul, hv, Matrix.vecMul_one]
      rw [← hmul]
      exact (finiteIdealSubgroup F (J * M)).sum_mem fun k _ ↦
        mul_mem_finiteIdealSubgroup (hall k) (hginvM k i)
    · rw [Matrix.add_vecMul]
      refine hinv _ _ fun j ↦ ?_
      rw [show I = I * M⁻¹ * M by group]
      exact (finiteIdealSubgroup F (I * M⁻¹ * M)).sum_mem fun i _ ↦
        mul_mem_finiteIdealSubgroup (hy i) (hgM i j)

theorem glAct_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (g : GL (Fin n) (AdeleRing (𝓞 F) F)) (Φ : AdelicFactorizedVec F n)
    (x : Fin n → AdeleRing (𝓞 F) F) :
    glAct g Φ x = Φ (Matrix.vecMul x g.val) := by
  refine congrArg₂ (· * ·) (congrArg Φ.arch (funext fun j ↦ ?_))
    (congrArg Φ.fin (funext fun j ↦ ?_))
  · let φ₁ := (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
      (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    change (∑ i : Fin n, φ₁ (x i) * φ₁ (g.val i j)) = φ₁ (∑ i : Fin n, x i * g.val i j)
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ₁ (x i) (g.val i j)).symm
  · let φ₂ := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    change (∑ i : Fin n, φ₂ (x i) * φ₂ (g.val i j)) = φ₂ (∑ i : Fin n, x i * g.val i j)
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ₂ (x i) (g.val i j)).symm

/-- Idele dilation $(\mathrm{ideleScale}\,a\,\Phi)(x) = \Phi(a \cdot x)$ on
`AdelicFactorizedVec F n`. -/
@[expose] def ideleScale {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : IdeleGroup (𝓞 F) F) (Φ : AdelicFactorizedVec F n) : AdelicFactorizedVec F n :=
  glAct (Matrix.GeneralLinearGroup.scalar (Fin n) a) Φ

theorem ideleScale_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (a : IdeleGroup (𝓞 F) F) (Φ : AdelicFactorizedVec F n)
    (x : Fin n → AdeleRing (𝓞 F) F) :
    ideleScale a Φ x = Φ (fun i ↦ (a : AdeleRing (𝓞 F) F) * x i) := by
  rw [ideleScale, glAct_apply]
  congr 1
  change Matrix.vecMul x (Matrix.scalar (Fin n) (a : AdeleRing (𝓞 F) F)) = _
  rw [vecMul_scalar_eq]
  rfl

/-- Finite coset-box expansion of the finite-adelic factor `Φ.fin` of any
`Φ : AdelicFactorizedVec F n`. -/
theorem exists_fin_coset_sum {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicFactorizedVec F n) :
    ∃ (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (Q : Finset (Fin n → F)),
      (I : FractionalIdeal (𝓞 F)⁰ F) ≤ J ∧ (∀ q ∈ Q, ∀ i : Fin n, q i ∈ (J : Set F)) ∧
      ∀ b : Fin n → FiniteAdeleRing (𝓞 F) F,
        Φ.fin b = ∑ q ∈ Q, Φ.fin (ratFinVec F q) *
          ∏ i : Fin n,
            (ratFinVec F q i +ᵥ (finiteIdealSubgroup F I : Set (FiniteAdeleRing (𝓞 F) F))).indicator
              (1 : FiniteAdeleRing (𝓞 F) F → ℂ) (b i) := by
  classical
  obtain ⟨I, J, hIJ, hsupp, hinv⟩ := Φ.exists_fin_level
  obtain ⟨R, hRJ, hdisj, hunion⟩ := exists_finset_coset_reps hIJ
  let Q : Finset (Fin n → F) := Fintype.piFinset fun _ : Fin n ↦ R
  refine ⟨I, J, Q, hIJ, fun q hq i ↦ hRJ (q i) (Fintype.mem_piFinset.mp hq i), fun b ↦ ?_⟩
  by_cases hbJ : ∀ i : Fin n, b i ∈ finiteIdealSubgroup F J
  · choose q₀ hq₀ using fun i : Fin n ↦ Set.mem_iUnion₂.mp
      (show b i ∈ ⋃ r ∈ R, algebraMap F _ r +ᵥ finIdealSet F I by
        rw [hunion]
        exact SetLike.mem_coe.mpr (hbJ i))
    have hq₀Q : q₀ ∈ Q := Fintype.mem_piFinset.mpr fun i ↦ (hq₀ i).1
    rw [Finset.sum_eq_single q₀]
    · rw [Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hq₀ i).2 _, mul_one]
      choose z hz hzb using fun i ↦ (hq₀ i).2
      conv_lhs => rw [show b = ratFinVec F q₀ + z from funext fun i ↦ (hzb i).symm]
      exact hinv _ z fun i ↦ SetLike.mem_coe.mp (hz i)
    · intro q hqQ hne
      have hex_i : ∃ i : Fin n, q i ≠ q₀ i := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i, hi_ne⟩ := hex_i
      have hnot : b i ∉ ratFinVec F q i +ᵥ finIdealSet F I := fun hm ↦
        Set.disjoint_left.mp (hdisj (Fintype.mem_piFinset.mp hqQ i) (hq₀ i).1 hi_ne) hm (hq₀ i).2
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot _), mul_zero]
    · exact fun hnot ↦ absurd hq₀Q hnot
  · push Not at hbJ
    rw [hsupp b hbJ]
    symm
    refine Finset.sum_eq_zero fun q hqQ ↦ ?_
    obtain ⟨i, hi⟩ := hbJ
    have hnot : b i ∉ ratFinVec F q i +ᵥ finIdealSet F I := fun hm ↦ hi <| by
      change b i ∈ (finiteIdealSubgroup F J : Set (FiniteAdeleRing (𝓞 F) F))
      rw [← hunion]
      exact Set.mem_biUnion (Fintype.mem_piFinset.mp hqQ i) hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hnot _), mul_zero]

/-- Product global additive Haar measure on `Fin n → AdeleRing (𝓞 F) F`. -/
@[expose] def vecAdelicHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Measure (Fin n → AdeleRing (𝓞 F) F) :=
  Measure.pi fun _ : Fin n ↦ adelicHaar F

/-- `vecAdelicHaar F n` is a locally compact additive Haar measure on `Fin n → AdeleRing (𝓞 F) F`.
-/
instance instIsAddHaarMeasureVecAdelicHaar (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (vecAdelicHaar F n).IsAddHaarMeasure := by
  rw [vecAdelicHaar]
  infer_instance

/-- Product measure scales by the product of coordinate `ℝ≥0` factors. -/
theorem measure_pi_smul {ι α : Type*} [Fintype ι] [MeasurableSpace α] (c : ι → ℝ≥0)
    (ν : ι → Measure α) [∀ i, SigmaFinite (ν i)] :
    (Measure.pi fun i ↦ c i • ν i) = (∏ i : ι, c i) • Measure.pi ν := by
  refine Measure.pi_eq fun s _ ↦ ?_
  have hcast : ((∏ i : ι, c i : ℝ≥0) : ℝ≥0∞) = ∏ i : ι, (c i : ℝ≥0∞) := by
    push_cast
    rfl
  rw [_root_.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, hcast,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul]

/-- Measurable splitting equivalence
`(Fin n → InfiniteAdeleRing F) × (Fin n → FiniteAdeleRing (𝓞 F) F) ≃ᵐ (Fin n → AdeleRing (𝓞 F) F)`.
-/
@[expose] def adelicVecSplitEquiv (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    (Fin n → InfiniteAdeleRing F) × (Fin n → FiniteAdeleRing (𝓞 F) F) ≃ᵐ
      (Fin n → AdeleRing (𝓞 F) F) :=
  (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    (Fin n)).symm

/-- `adelicVecSplitEquiv F n` intertwines the product of archimedean and finite vector Haar
measures with `vecAdelicHaar F n`. -/
theorem measurePreserving_adelicVecSplitEquiv (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    MeasurePreserving (adelicVecSplitEquiv F n)
      ((Measure.pi fun _ : Fin n ↦ infAdeleHaar F).prod
        (Measure.pi fun _ : Fin n ↦ finAdeleHaar F)) (vecAdelicHaar F n) :=
  (measurePreserving_arrowProdEquivProdArrow (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    (Fin n) (fun _ ↦ infAdeleHaar F) (fun _ ↦ finAdeleHaar F)).symm

private def vecMulHomeo {n : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] (g : GL (Fin n) R) : (Fin n → R) ≃ₜ+ (Fin n → R) where
  toFun x := Matrix.vecMul x g.val
  invFun y := Matrix.vecMul y (g⁻¹).val
  left_inv x := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
  right_inv y := by
    dsimp only
    rw [Matrix.vecMul_vecMul, Units.inv_mul, Matrix.vecMul_one]
  map_add' x y := Matrix.add_vecMul g.val x y
  continuous_toFun := continuous_pi fun j ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const
  continuous_invFun := continuous_pi fun j ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const

private def haarScalingSubgroup (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    Subgroup (GL (Fin n) (AdeleRing (𝓞 F) F)) where
  carrier := {g | Measure.map (fun x ↦ Matrix.vecMul x g.val) (vecAdelicHaar F n) =
    ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ≥0∞)⁻¹ • vecAdelicHaar F n}
  one_mem' := by
    change Measure.map (fun x ↦ Matrix.vecMul x (1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val)
      (vecAdelicHaar F n) = _
    rw [show (fun x : Fin n → AdeleRing (𝓞 F) F ↦
      Matrix.vecMul x (1 : GL (Fin n) (AdeleRing (𝓞 F) F)).val) = id from
      funext fun x ↦ Matrix.vecMul_one x, Measure.map_id, map_one, map_one, Units.val_one,
      ENNReal.coe_one, inv_one, one_smul]
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change Measure.map (fun x ↦ Matrix.vecMul x (g₁ * g₂).val) (vecAdelicHaar F n) = _
    have hm₁ : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x g₁.val) :=
      (vecMulHomeo g₁).continuous.measurable
    have hm₂ : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x g₂.val) :=
      (vecMulHomeo g₂).continuous.measurable
    have hcomp : (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x (g₁ * g₂).val) =
        (fun x ↦ Matrix.vecMul x g₂.val) ∘ (fun x ↦ Matrix.vecMul x g₁.val) :=
      funext fun x ↦ (Matrix.vecMul_vecMul x g₁.val g₂.val).symm
    change Measure.map _ (vecAdelicHaar F n) = _ at hg₁ hg₂
    rw [hcomp, ← Measure.map_map hm₂ hm₁, hg₁, Measure.map_smul _ hm₂.aemeasurable, hg₂,
      smul_smul, map_mul, map_mul, Units.val_mul, ENNReal.coe_mul,
      ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.coe_ne_top), mul_comm]
  inv_mem' {g} hg := by
    change Measure.map (fun x ↦ Matrix.vecMul x (g⁻¹).val) (vecAdelicHaar F n) = _
    change Measure.map (fun x ↦ Matrix.vecMul x g.val) (vecAdelicHaar F n) = _ at hg
    have hm : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x g.val) :=
      (vecMulHomeo g).continuous.measurable
    have hmi : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x (g⁻¹).val) :=
      (vecMulHomeo g⁻¹).continuous.measurable
    set c : ℝ≥0∞ := ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ≥0∞)
    have hmap := congrArg (Measure.map (fun x : Fin n → AdeleRing (𝓞 F) F ↦
      Matrix.vecMul x (g⁻¹).val)) hg
    rw [Measure.map_map hmi hm,
      show ((fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x (g⁻¹).val) ∘
        fun x ↦ Matrix.vecMul x g.val) = id from funext fun x ↦ (vecMulHomeo g).left_inv x,
      Measure.map_id, Measure.map_smul _ hmi.aemeasurable] at hmap
    have hmul := congrArg (c • ·) hmap
    rw [smul_smul, ENNReal.mul_inv_cancel (by simp) ENNReal.coe_ne_top, one_smul] at hmul
    rw [← hmul, map_inv, map_inv, Units.val_inv_eq_inv_val, ENNReal.coe_inv (Units.ne_zero _),
      inv_inv]

private lemma diagonalGL_mem_haarScaling {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (d : Fin n → IdeleGroup (𝓞 F) F) :
    AutomorphicForm.diagonalGL d ∈ haarScalingSubgroup F n := by
  change Measure.map (fun x ↦ Matrix.vecMul x (AutomorphicForm.diagonalGL d).val)
    (vecAdelicHaar F n) = _
  let c : Fin n → ℝ≥0 := fun i ↦ (ideleNorm (d i) : ℝ≥0)⁻¹
  have hcoord : (fun i : Fin n ↦ c i • adelicHaar F) =
      fun i ↦ Measure.map (fun x : AdeleRing (𝓞 F) F ↦ x * (d i : _)) (adelicHaar F) := by
    funext i
    rw [map_mul_right_adelicHaar F (d i), ENNReal.smul_def]
    exact congrArg (· • adelicHaar F) (ENNReal.coe_inv (Units.ne_zero (ideleNorm (d i))))
  have hpi : Measure.map (fun x : Fin n → AdeleRing (𝓞 F) F ↦ fun i ↦ x i * (d i : _))
      (Measure.pi fun _ : Fin n ↦ adelicHaar F) = (∏ i : Fin n, c i) • vecAdelicHaar F n := by
    symm
    rw [vecAdelicHaar, ← measure_pi_smul]
    refine Measure.pi_eq fun s hs ↦ ?_
    have hF : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ fun i ↦ x i * (d i : _)) := by
      fun_prop
    rw [Measure.map_apply hF (MeasurableSet.univ_pi hs),
      show (fun x : Fin n → AdeleRing (𝓞 F) F ↦ fun i ↦ x i * (d i : _)) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i ↦ (fun x : AdeleRing (𝓞 F) F ↦ x * (d i : AdeleRing (𝓞 F) F)) ⁻¹' s i) by
          ext x
          simp,
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [congrFun hcoord i, Measure.map_apply (continuous_mul_const _).measurable (hs i)]
  rw [show (fun x : Fin n → AdeleRing (𝓞 F) F ↦
        Matrix.vecMul x (AutomorphicForm.diagonalGL d).val) =
      fun x i ↦ x i * (d i : AdeleRing (𝓞 F) F) from
    funext fun x ↦ funext fun i ↦ by
      rw [AutomorphicForm.coe_diagonalGL, Matrix.vecMul_diagonal],
    vecAdelicHaar, hpi, ← vecAdelicHaar, det_diagonalGL, map_prod]
  ext s _
  rw [_root_.smul_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [← ENNReal.coe_inv (Units.ne_zero _)]
  congr 1
  rw [Units.coe_prod, Finset.prod_inv_distrib]

private lemma transvectionGL_mem_haarScaling {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {i j : Fin n} (hij : i ≠ j) (c : AdeleRing (𝓞 F) F) :
    transvectionGL hij c ∈ haarScalingSubgroup F n := by
  change Measure.map (fun x ↦ Matrix.vecMul x (transvectionGL hij c).val) (vecAdelicHaar F n) = _
  rw [det_transvectionGL, map_one, Units.val_one, ENNReal.coe_one, inv_one, one_smul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le'
    (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ Fin.elim0 (h0 ▸ i))
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ AdeleRing (𝓞 F) F) j
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ adelicHaar F) j
  let ν := Measure.pi fun _ : Fin m ↦ adelicHaar F
  let S : AdeleRing (𝓞 F) F × (Fin m → AdeleRing (𝓞 F) F) →
      AdeleRing (𝓞 F) F × (Fin m → AdeleRing (𝓞 F) F) := fun z ↦ (z.1 + z.2 i' * c, z.2)
  have hS_cont : Continuous S := by fun_prop
  have hS_meas : Measurable S := hS_cont.measurable
  have hS : MeasurePreserving S ((adelicHaar F).prod ν) ((adelicHaar F).prod ν) := by
    refine ⟨hS_meas, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply hS_meas (hs.prod ht), Measure.prod_apply_symm (hS_meas (hs.prod ht))]
    have hslice (b : Fin m → AdeleRing (𝓞 F) F) :
        adelicHaar F ((fun a ↦ (a, b)) ⁻¹' (S ⁻¹' (s ×ˢ t))) =
          t.indicator (fun _ ↦ adelicHaar F s) b := by
      by_cases hb : b ∈ t
      · have hp : (fun a ↦ (a, b)) ⁻¹' (S ⁻¹' (s ×ˢ t)) = (· + b i' * c) ⁻¹' s := by
          ext a
          simp [S, hb]
        rw [Set.indicator_of_mem hb, hp, measure_preimage_add_right]
      · have hp : (fun a ↦ (a, b)) ⁻¹' (S ⁻¹' (s ×ˢ t)) = ∅ := by
          ext a
          simp [S, hb]
        rw [Set.indicator_of_notMem hb, hp, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator ht, lintegral_const, Measure.restrict_apply_univ]
  have hfun_eq : (fun x : Fin (m + 1) → AdeleRing (𝓞 F) F ↦
      Matrix.vecMul x (transvectionGL hij c).val) = e.symm ∘ S ∘ e := by
    funext x
    funext k
    have hsingle : Matrix.vecMul x (Matrix.single (j.succAbove i') j c) k =
        if k = j then x (j.succAbove i') * c else 0 := by
      rw [Matrix.vecMul, dotProduct]
      split_ifs with hkj
      · subst hkj
        refine (Finset.sum_eq_single (k.succAbove i') ?_ ?_).trans ?_
        · exact fun l _ hl ↦ by simp [Matrix.single, hl.symm]
        · exact fun h ↦ absurd (Finset.mem_univ _) h
        · simp [Matrix.single]
      · exact Finset.sum_eq_zero fun l _ ↦ by simp [Matrix.single, Ne.symm hkj]
    change Matrix.vecMul x (1 + Matrix.single (j.succAbove i') j c) k =
      e.symm (S (e x)) k
    rw [Matrix.vecMul_add, Matrix.vecMul_one, Pi.add_apply, hsingle]
    by_cases hkj : k = j
    · subst hkj
      simp [e, S, Fin.removeNth_apply]
    · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
      simp [e, S, Fin.succAbove_ne, Fin.removeNth_apply]
  rw [hfun_eq]
  exact (he.symm.comp (hS.comp he)).map_eq

private def ofFinGL {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (u : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) : GL (Fin n) (AdeleRing (𝓞 F) F) where
  val := Matrix.of fun i j ↦ (if i = j then 1 else 0, u.val i j)
  inv := Matrix.of fun i j ↦ (if i = j then 1 else 0, (u⁻¹).val i j)
  val_inv := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, apply_ite Prod.fst]
      simp
    · rw [Prod.snd_sum, apply_ite Prod.snd]
      change (∑ x : Fin n, u.val i x * (u⁻¹).val x j) = if i = j then 1 else 0
      have h2 := congrArg (fun M ↦ M i j) (Units.mul_inv u)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h2
  inv_val := Matrix.ext fun i j ↦ by
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum, apply_ite Prod.fst]
      simp
    · rw [Prod.snd_sum, apply_ite Prod.snd]
      change (∑ x : Fin n, (u⁻¹).val i x * u.val x j) = if i = j then 1 else 0
      have h2 := congrArg (fun M ↦ M i j) (Units.inv_mul u)
      simpa [Matrix.mul_apply, Matrix.one_apply] using h2

private lemma ofFinGL_mem_haarScaling {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (u : GL (Fin n) (FiniteAdeleRing (𝓞 F) F))
    (hu : ∀ i j, u.val i j ∈ finiteIdealSubgroup F 1)
    (hui : ∀ i j, (u⁻¹).val i j ∈ finiteIdealSubgroup F 1) :
    ofFinGL u ∈ haarScalingSubgroup F n := by
  change Measure.map (fun x ↦ Matrix.vecMul x (ofFinGL u).val) (vecAdelicHaar F n) = _
  let b : (FiniteAdeleRing (𝓞 F) F)ˣ := Matrix.GeneralLinearGroup.det u
  have hdet : Matrix.GeneralLinearGroup.det (ofFinGL u) = IdeleGroup.ofFiniteIdele (𝓞 F) F b := by
    refine Units.ext (Prod.ext ?_ ?_)
    · have h1 := (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).map_det
        (ofFinGL u).val
      have hm1 : (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix
          (ofFinGL u).val = 1 := Matrix.ext fun i j ↦ by simp [ofFinGL, Matrix.one_apply]
      rw [hm1, Matrix.det_one] at h1
      have h1_rhs : (IdeleGroup.ofFiniteIdele (𝓞 F) F b : AdeleRing (𝓞 F) F).1 = 1 :=
        funext fun w ↦ by
          rw [← InfinitePlace.coe_ideleInfiniteCoord, w.ideleInfiniteCoord_ofFiniteIdele,
            Units.val_one]
          rfl
      rw [h1_rhs]
      exact h1
    · have h2 := (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).map_det
        (ofFinGL u).val
      have hm2 : (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)).mapMatrix
          (ofFinGL u).val = u.val := Matrix.ext fun _ _ ↦ rfl
      rw [hm2] at h2
      rw [IdeleGroup.coe_ofFiniteIdele]
      exact h2
  have hb_int (M : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F))
      (hM : ∀ i j, M i j ∈ finiteIdealSubgroup F 1) :
      M.det ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [Matrix.det_apply']
    refine (FiniteAdeleRing.integralAdeles (𝓞 F) F).sum_mem fun σ _ ↦ ?_
    rw [← zsmul_eq_mul]
    refine (FiniteAdeleRing.integralAdeles (𝓞 F) F).zsmul_mem
      ((FiniteAdeleRing.integralAdeles (𝓞 F) F).prod_mem fun i _ ↦ ?_) (Equiv.Perm.sign σ : ℤ)
    have hm : M (σ i) i ∈ finIdealSet F 1 := hM (σ i) i
    rwa [finIdealSet, finiteIdealSubgroup_one F] at hm
  have hb_unit : b ∈ FiniteAdeleRing.integralUnits (𝓞 F) F := by
    rw [FiniteAdeleRing.mem_integralUnits_iff_forall_mem_adicCompletionIntegers]
    have h1 := FiniteAdeleRing.mem_integralAdeles.mp (hb_int u.val hu)
    have h2 : ((b⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) ∈
        FiniteAdeleRing.integralAdeles (𝓞 F) F := by
      rw [show b⁻¹ = Matrix.GeneralLinearGroup.det u⁻¹ from (map_inv _ u).symm]
      exact hb_int (u⁻¹).val hui
    exact fun v ↦ ⟨h1 v, FiniteAdeleRing.mem_integralAdeles.mp h2 v⟩
  have hnorm1 : ideleNorm (IdeleGroup.ofFiniteIdele (𝓞 F) F b) = 1 := by
    have hto : IdeleGroup.toFiniteIdele (𝓞 F) F (IdeleGroup.ofFiniteIdele (𝓞 F) F b) = b :=
      Units.ext (by rw [IdeleGroup.coe_toFiniteIdele, IdeleGroup.coe_ofFiniteIdele])
    have hm := mixedEmbedding_norm_eq_ideleNorm
      (z := IdeleGroup.ofFiniteIdele (𝓞 F) F b) (hto.symm ▸ hb_unit)
    have h1_inf : (IdeleGroup.ofFiniteIdele (𝓞 F) F b : AdeleRing (𝓞 F) F).1 = 1 :=
      funext fun w ↦ by
        rw [← InfinitePlace.coe_ideleInfiniteCoord, w.ideleInfiniteCoord_ofFiniteIdele,
          Units.val_one]
        rfl
    rw [h1_inf, map_one, map_one] at hm
    exact Units.ext (NNReal.eq hm.symm)
  rw [hdet, hnorm1, Units.val_one, ENNReal.coe_one, inv_one, one_smul]
  let μI := Measure.pi fun _ : Fin n ↦ infAdeleHaar F
  let μF := Measure.pi fun _ : Fin n ↦ finAdeleHaar F
  let fU : (Fin n → FiniteAdeleRing (𝓞 F) F) → (Fin n → FiniteAdeleRing (𝓞 F) F) :=
    fun x ↦ Matrix.vecMul x u.val
  have hfU_meas : Measurable fU := (vecMulHomeo u).continuous.measurable
  have hHaar : Measure.IsAddHaarMeasure (Measure.map fU μF) :=
    AddEquiv.isAddHaarMeasure_map μF (vecMulHomeo u).toAddEquiv
      (vecMulHomeo u).continuous (vecMulHomeo u).symm.continuous
  set c : ℝ≥0 := Measure.addHaarScalarFactor (Measure.map fU μF) μF
  have hc_eq : Measure.map fU μF = (c : ℝ≥0∞) • μF := Measure.isAddLeftInvariant_eq_smul _ _
  let K₀ : Set (Fin n → FiniteAdeleRing (𝓞 F) F) := Set.univ.pi fun _ : Fin n ↦ finIdealSet F 1
  have hpre : fU ⁻¹' K₀ = K₀ := by
    ext x
    simp only [K₀, fU, Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun hx i ↦ ?_, fun hx j ↦ (finiteIdealSubgroup F 1).sum_mem fun i _ ↦ ?_⟩
    · have hinv : x = Matrix.vecMul (Matrix.vecMul x u.val) (u⁻¹).val := by
        rw [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one]
      rw [hinv]
      exact (finiteIdealSubgroup F 1).sum_mem fun j _ ↦ by
        simpa only [one_mul] using mul_mem_finiteIdealSubgroup (hx j) (hui j i)
    · simpa only [one_mul] using mul_mem_finiteIdealSubgroup (hx i) (hu i j)
  have heval := congrArg (fun ν : Measure (Fin n → FiniteAdeleRing (𝓞 F) F) ↦ ν K₀) hc_eq
  rw [Measure.map_apply hfU_meas
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_finiteIdealSubgroup F 1),
    hpre, _root_.smul_apply, smul_eq_mul] at heval
  have h0_int : finAdeleHaar F (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set _) ≠ 0 := by
    rw [finAdeleHaar_integralAdeles F]
    exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.sqrt_pos.mpr
      (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))))).ne'
  have htop_int : finAdeleHaar F (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set _) ≠ ⊤ := by
    rw [finAdeleHaar_integralAdeles F]
    exact ENNReal.ofReal_ne_top
  have hμK₀_eq : μF K₀ = finAdeleHaar F (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set _) ^ n := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, finIdealSet,
      finiteIdealSubgroup_one F]
  have hc1 : (c : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj (hμK₀_eq ▸ pow_ne_zero n h0_int)
      (hμK₀_eq ▸ ENNReal.pow_ne_top htop_int)).mp (by rw [one_mul, ← heval])
  rw [hc1, one_smul] at hc_eq
  have hcomm : (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x (ofFinGL u).val) ∘
      (adelicVecSplitEquiv F n) = (adelicVecSplitEquiv F n) ∘ Prod.map id fU := by
    funext p
    ext j
    refine Prod.ext ?_ ?_
    · change (∑ i : Fin n, ((adelicVecSplitEquiv F n p i) * (ofFinGL u).val i j)).1 = p.1 j
      rw [Prod.fst_sum]
      change (∑ i : Fin n, p.1 i * (if i = j then 1 else 0)) = p.1 j
      simp
    · change (∑ i : Fin n, ((adelicVecSplitEquiv F n p i) * (ofFinGL u).val i j)).2 =
        Matrix.vecMul p.2 u.val j
      rw [Prod.snd_sum]
      rfl
  have hm_of : Measurable (fun x : Fin n → AdeleRing (𝓞 F) F ↦ Matrix.vecMul x (ofFinGL u).val) :=
    (vecMulHomeo (ofFinGL u)).continuous.measurable
  rw [← (measurePreserving_adelicVecSplitEquiv F n).map_eq,
    Measure.map_map hm_of (adelicVecSplitEquiv F n).measurable, hcomm,
    ← Measure.map_map (adelicVecSplitEquiv F n).measurable (measurable_id.prodMap hfU_meas),
    ← Measure.map_prod_map μI μF measurable_id hfU_meas, Measure.map_id, hc_eq]

private lemma mapMatrix_diagonal {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : Fin n → R) :
    φ.mapMatrix (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ φ (d i)) := by
  ext a b
  simp [Matrix.diagonal, apply_ite φ]

private lemma mapMatrix_transvection {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (i j : Fin n) (c : R) :
    φ.mapMatrix (Matrix.transvection i j c) = Matrix.transvection i j (φ c) := by
  ext a b
  simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, apply_ite φ]

private lemma list_prod_map_eq_ite {ι M : Type*} [DecidableEq ι] [Monoid M]
    (L : List ι) (hnd : L.Nodup) (a : ι) (f : ι → M) (h1 : ∀ x ∈ L, x ≠ a → f x = 1) :
    (L.map f).prod = if a ∈ L then f a else 1 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2 (fun y hy ↦ h1 y (List.mem_cons_of_mem x hy))]
    by_cases hxa : x = a
    · subst hxa
      simp [hnd.1]
    · rw [h1 x List.mem_cons_self hxa, one_mul]
      simp [Ne.symm hxa]

/-- **Adelic Vector Haar Scaling**: right multiplication by $g \in \mathrm{GL}_n(\mathbb{A}_F)$
scales Bochner integrals on $\mathbb{A}_F^n$ by $|\det g|_{\mathbb{A}_F}^{-1}$. -/
theorem integral_vecMul_vecAdelicHaar {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin n → AdeleRing (𝓞 F) F) → E) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∫ x : Fin n → AdeleRing (𝓞 F) F, f (Matrix.vecMul x g.val) ∂(vecAdelicHaar F n) =
      (GodementJacquet.adelicDetNorm F g)⁻¹ •
        ∫ x : Fin n → AdeleRing (𝓞 F) F, f x ∂(vecAdelicHaar F n) := by
  classical
  have hg_mem : g ∈ haarScalingSubgroup F n := by
    let evInf (w : InfinitePlace F) : AdeleRing (𝓞 F) F →+* w.Completion :=
      (Pi.evalRingHom (fun u : InfinitePlace F ↦ u.Completion) w).comp
        (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    let evFin (v : HeightOneSpectrum (𝓞 F)) : FiniteAdeleRing (𝓞 F) F →+* v.adicCompletion F :=
      { toFun := fun a ↦ a v
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    let evAdeleFin (v : HeightOneSpectrum (𝓞 F)) :
        AdeleRing (𝓞 F) F →+* v.adicCompletion F :=
      (evFin v).comp (RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))
    let rfst := RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    let rsnd := RingHom.snd (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)
    let glFst := Matrix.GeneralLinearGroup.map (n := Fin n) rfst
    let glSnd := Matrix.GeneralLinearGroup.map (n := Fin n) rsnd
    let glInf (w : InfinitePlace F) := Matrix.GeneralLinearGroup.map (n := Fin n) (evInf w)
    let glFin (v : HeightOneSpectrum (𝓞 F)) := Matrix.GeneralLinearGroup.map (n := Fin n) (evFin v)
    let glAdeleFin (v : HeightOneSpectrum (𝓞 F)) :=
      Matrix.GeneralLinearGroup.map (n := Fin n) (evAdeleFin v)
    have hex_inf (w : InfinitePlace F) (M : GL (Fin n) w.Completion) :
        ∃ H ∈ haarScalingSubgroup F n, glInf w H = M ∧ (∀ w' ≠ w, glInf w' H = 1) ∧
          glSnd H = 1 := by
      suffices hM : ∃ H ∈ haarScalingSubgroup F n, (evInf w).mapMatrix H.val = M.val ∧
          (∀ w' ≠ w, (evInf w').mapMatrix H.val = 1) ∧ rsnd.mapMatrix H.val = 1 by
        obtain ⟨H, hH, h1, h2, h3⟩ := hM
        exact ⟨H, hH, Units.ext h1, fun w' hw' ↦ Units.ext (h2 w' hw'), Units.ext h3⟩
      refine Matrix.diagonal_transvection_induction_of_det_ne_zero
        (fun A ↦ ∃ H ∈ haarScalingSubgroup F n, (evInf w).mapMatrix H.val = A ∧
          (∀ w' ≠ w, (evInf w').mapMatrix H.val = 1) ∧ rsnd.mapMatrix H.val = 1)
        M.val (Matrix.GeneralLinearGroup.det M).ne_zero ?_ ?_ ?_
      · intro D hD
        rw [Matrix.det_diagonal] at hD
        let d : Fin n → IdeleGroup (𝓞 F) F := fun i ↦ IdeleGroup.ofCompletion (𝓞 F) F w
          (Units.mk0 (D i) fun hi ↦ hD (Finset.prod_eq_zero (Finset.mem_univ i) hi))
        refine ⟨AutomorphicForm.diagonalGL d, diagonalGL_mem_haarScaling d,
          ?_, fun w' hw' ↦ ?_, ?_⟩
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal]
          refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
          change (d i : AdeleRing (𝓞 F) F).1 w = D i
          rw [← InfinitePlace.coe_ideleInfiniteCoord, w.ideleInfiniteCoord_ofCompletion_self]
          rfl
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal,
            show (fun i ↦ evInf w' (d i : AdeleRing (𝓞 F) F)) = fun _ ↦ 1 from funext fun i ↦ by
              change (d i : AdeleRing (𝓞 F) F).1 w' = 1
              rw [← InfinitePlace.coe_ideleInfiniteCoord,
                w'.ideleInfiniteCoord_ofCompletion_of_ne hw']
              rfl,
            Matrix.diagonal_one]
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal,
            show (fun i ↦ rsnd (d i : AdeleRing (𝓞 F) F)) = fun _ ↦ 1 from funext fun i ↦
              FiniteAdeleRing.ext F fun v ↦ by
                change (d i : AdeleRing (𝓞 F) F).2 v = 1
                rw [← HeightOneSpectrum.coe_ideleFiniteCoord, v.ideleFiniteCoord_ofCompletion]
                rfl,
            Matrix.diagonal_one]
      · rintro ⟨i, j, hij, c⟩
        let cA : AdeleRing (𝓞 F) F := (Pi.single w c, 0)
        refine ⟨transvectionGL hij cA, transvectionGL_mem_haarScaling hij cA, ?_,
          fun w' hw' ↦ ?_, ?_⟩
        · rw [Matrix.TransvectionStruct.toMatrix_mk,
            show (transvectionGL hij cA).val = Matrix.transvection i j cA from rfl,
            mapMatrix_transvection]
          change Matrix.transvection i j (Pi.single w c w) = _
          rw [Pi.single_eq_same]
        · rw [show (transvectionGL hij cA).val = Matrix.transvection i j cA from rfl,
            mapMatrix_transvection]
          change Matrix.transvection i j (Pi.single w c w') = 1
          rw [Pi.single_eq_of_ne hw', Matrix.transvection_zero]
        · rw [show (transvectionGL hij cA).val = Matrix.transvection i j cA from rfl,
            mapMatrix_transvection]
          exact Matrix.transvection_zero i j
      · rintro A B - - ⟨HA, hHA, hA1, hA2, hA3⟩ ⟨HB, hHB, hB1, hB2, hB3⟩
        exact ⟨HA * HB, (haarScalingSubgroup F n).mul_mem hHA hHB,
          by rw [Units.val_mul, map_mul, hA1, hB1],
          fun w' hw' ↦ by rw [Units.val_mul, map_mul, hA2 w' hw', hB2 w' hw', mul_one],
          by rw [Units.val_mul, map_mul, hA3, hB3, mul_one]⟩
    have hex_fin (v : HeightOneSpectrum (𝓞 F)) (M : GL (Fin n) (v.adicCompletion F)) :
        ∃ H ∈ haarScalingSubgroup F n, glFst H = 1 ∧ glAdeleFin v H = M ∧
          (∀ v' ≠ v, glAdeleFin v' H = 1) := by
      suffices hM : ∃ H ∈ haarScalingSubgroup F n, rfst.mapMatrix H.val = 1 ∧
          (evAdeleFin v).mapMatrix H.val = M.val ∧
          (∀ v' ≠ v, (evAdeleFin v').mapMatrix H.val = 1) by
        obtain ⟨H, hH, h1, h2, h3⟩ := hM
        exact ⟨H, hH, Units.ext h1, Units.ext h2, fun v' hv' ↦ Units.ext (h3 v' hv')⟩
      refine Matrix.diagonal_transvection_induction_of_det_ne_zero
        (fun A ↦ ∃ H ∈ haarScalingSubgroup F n, rfst.mapMatrix H.val = 1 ∧
          (evAdeleFin v).mapMatrix H.val = A ∧ (∀ v' ≠ v, (evAdeleFin v').mapMatrix H.val = 1))
        M.val (Matrix.GeneralLinearGroup.det M).ne_zero ?_ ?_ ?_
      · intro D hD
        rw [Matrix.det_diagonal] at hD
        let d : Fin n → IdeleGroup (𝓞 F) F := fun i ↦ IdeleGroup.ofAdicCompletion (𝓞 F) F v
          (Units.mk0 (D i) fun hi ↦ hD (Finset.prod_eq_zero (Finset.mem_univ i) hi))
        refine ⟨AutomorphicForm.diagonalGL d, diagonalGL_mem_haarScaling d,
          ?_, ?_, fun v' hv' ↦ ?_⟩
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal,
            show (fun i ↦ rfst (d i : AdeleRing (𝓞 F) F)) = fun _ ↦ 1 from funext fun i ↦
              funext fun w ↦ by
                change (d i : AdeleRing (𝓞 F) F).1 w = 1
                rw [← InfinitePlace.coe_ideleInfiniteCoord, w.ideleInfiniteCoord_ofAdicCompletion]
                rfl,
            Matrix.diagonal_one]
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal]
          refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
          change (d i : AdeleRing (𝓞 F) F).2 v = D i
          rw [← HeightOneSpectrum.coe_ideleFiniteCoord, v.ideleFiniteCoord_ofAdicCompletion_self]
          rfl
        · rw [AutomorphicForm.coe_diagonalGL d, mapMatrix_diagonal,
            show (fun i ↦ evAdeleFin v' (d i : AdeleRing (𝓞 F) F)) = fun _ ↦ 1 from
              funext fun i ↦ by
                change (d i : AdeleRing (𝓞 F) F).2 v' = 1
                rw [← HeightOneSpectrum.coe_ideleFiniteCoord,
                  v'.ideleFiniteCoord_ofAdicCompletion_of_ne hv']
                rfl,
            Matrix.diagonal_one]
      · rintro ⟨i, j, hij, c⟩
        let cF : FiniteAdeleRing (𝓞 F) F := ⟨Pi.single v c,
          Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset fun u hu ↦ by
            by_contra hne
            apply hu
            change Pi.single v c u ∈ u.adicCompletionIntegers F
            rw [Pi.single_eq_of_ne hne]
            exact (u.adicCompletionIntegers F).zero_mem)⟩
        let zF : AdeleRing (𝓞 F) F := (0, cF)
        refine ⟨transvectionGL hij zF, transvectionGL_mem_haarScaling hij zF, ?_, ?_,
          fun v' hv' ↦ ?_⟩
        · rw [show (transvectionGL hij zF).val = Matrix.transvection i j zF from rfl,
            mapMatrix_transvection]
          exact Matrix.transvection_zero i j
        · rw [Matrix.TransvectionStruct.toMatrix_mk,
            show (transvectionGL hij zF).val = Matrix.transvection i j zF from rfl,
            mapMatrix_transvection]
          change Matrix.transvection i j (Pi.single v c v) = _
          rw [Pi.single_eq_same]
        · rw [show (transvectionGL hij zF).val = Matrix.transvection i j zF from rfl,
            mapMatrix_transvection]
          change Matrix.transvection i j (Pi.single v c v') = 1
          rw [Pi.single_eq_of_ne hv', Matrix.transvection_zero]
      · rintro A B - - ⟨HA, hHA, hA1, hA2, hA3⟩ ⟨HB, hHB, hB1, hB2, hB3⟩
        exact ⟨HA * HB, (haarScalingSubgroup F n).mul_mem hHA hHB,
          by rw [Units.val_mul, map_mul, hA1, hB1, mul_one],
          by rw [Units.val_mul, map_mul, hA2, hB2],
          fun v' hv' ↦ by rw [Units.val_mul, map_mul, hA3 v' hv', hB3 v' hv', mul_one]⟩
    choose HInf hHInf_mem hHInf_eq hHInf_ne hHInf_fin using fun w : InfinitePlace F ↦
      hex_inf w (glInf w g)
    let gFin : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) := glSnd g
    have hbad : {v : HeightOneSpectrum (𝓞 F) | ∃ i j : Fin n,
        gFin.val i j v ∉ v.adicCompletionIntegers F ∨
        (gFin⁻¹).val i j v ∉ v.adicCompletionIntegers F}.Finite := by
      have hunion : {v : HeightOneSpectrum (𝓞 F) | ∃ i j : Fin n,
          gFin.val i j v ∉ v.adicCompletionIntegers F ∨
          (gFin⁻¹).val i j v ∉ v.adicCompletionIntegers F} = ⋃ (i : Fin n) (j : Fin n),
            {v | gFin.val i j v ∉ v.adicCompletionIntegers F} ∪
            {v | (gFin⁻¹).val i j v ∉ v.adicCompletionIntegers F} := by
        ext v
        simp
      rw [hunion]
      exact Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
        (Filter.eventually_cofinite.mp (gFin.val i j).cofinite_mem_adicCompletionIntegers).union
          (Filter.eventually_cofinite.mp ((gFin⁻¹).val i j).cofinite_mem_adicCompletionIntegers)
    let S : Finset (HeightOneSpectrum (𝓞 F)) := hbad.toFinset
    choose HFin hHFin_mem hHFin_inf hHFin_eq hHFin_ne using fun v : HeightOneSpectrum (𝓞 F) ↦
      hex_fin v (glFin v gFin)
    let L_inf := (Finset.univ : Finset (InfinitePlace F)).toList
    let P_inf : GL (Fin n) (AdeleRing (𝓞 F) F) := (L_inf.map HInf).prod
    let P_S : GL (Fin n) (AdeleRing (𝓞 F) F) := (S.toList.map HFin).prod
    let u_rem : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) := glSnd (P_S⁻¹ * g)
    have hP_inf_fst : glFst P_inf = glFst g := Units.ext <| Matrix.ext fun i j ↦ funext fun w ↦ by
      have hw : glInf w P_inf = glInf w g := by
        rw [map_list_prod, List.map_map,
          list_prod_map_eq_ite L_inf Finset.univ.nodup_toList w (⇑(glInf w) ∘ HInf)
            (fun u _ hu ↦ hHInf_ne u w hu.symm)]
        split_ifs with hwL
        · exact hHInf_eq w
        · exact absurd (Finset.mem_toList.mpr (Finset.mem_univ w)) hwL
      exact congrArg (fun M : GL (Fin n) w.Completion ↦ M.val i j) hw
    have hP_inf_snd : glSnd P_inf = 1 := by
      rw [map_list_prod, List.map_map]
      exact List.prod_eq_one fun x hx ↦ by
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
        exact hHInf_fin w
    have hP_S_fst : glFst P_S = 1 := by
      rw [map_list_prod, List.map_map]
      exact List.prod_eq_one fun x hx ↦ by
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
        exact hHFin_inf v
    have hP_S_fin (v : HeightOneSpectrum (𝓞 F)) :
        glFin v (glSnd P_S) = if v ∈ S then glFin v gFin else 1 := by
      change glAdeleFin v P_S = _
      rw [map_list_prod, List.map_map,
        list_prod_map_eq_ite S.toList S.nodup_toList v (⇑(glAdeleFin v) ∘ HFin)
          (fun u _ hu ↦ hHFin_ne u v hu.symm)]
      simp only [Finset.mem_toList, Function.comp_apply]
      split_ifs with hvS
      · exact hHFin_eq v
      · rfl
    have hg_eq : P_inf * P_S * ofFinGL u_rem = g := by
      have h1 : glFst (P_inf * P_S * ofFinGL u_rem) = glFst g := by
        rw [map_mul, map_mul, hP_inf_fst, hP_S_fst,
          show glFst (ofFinGL u_rem) = 1 from Units.ext (Matrix.ext fun _ _ ↦ rfl),
          mul_one, mul_one]
      have h2 : glSnd (P_inf * P_S * ofFinGL u_rem) = glSnd g := by
        rw [map_mul, map_mul, hP_inf_snd, one_mul,
          show glSnd (ofFinGL u_rem) = u_rem from Units.ext (Matrix.ext fun _ _ ↦ rfl)]
        change glSnd P_S * glSnd (P_S⁻¹ * g) = glSnd g
        rw [map_mul, map_inv, mul_inv_cancel_left]
      exact Units.ext <| Matrix.ext fun i j ↦ Prod.ext
        (congrArg (fun M ↦ M.val i j) h1) (congrArg (fun M ↦ M.val i j) h2)
    have hev_u (v : HeightOneSpectrum (𝓞 F)) :
        glFin v u_rem = if v ∈ S then 1 else glFin v gFin := by
      change glFin v (glSnd (P_S⁻¹ * g)) = _
      rw [map_mul, map_inv, map_mul, map_inv, hP_S_fin v]
      split_ifs with hvS
      · exact inv_mul_cancel _
      · rw [inv_one, one_mul]
    have hnot_S {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) (i j : Fin n) :
        gFin.val i j v ∈ v.adicCompletionIntegers F ∧
          (gFin⁻¹).val i j v ∈ v.adicCompletionIntegers F := by
      have hnot : v ∉ hbad.toFinset := hv
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_exists, not_or, not_not] at hnot
      exact hnot i j
    have hu_int (i j : Fin n) : u_rem.val i j ∈ finiteIdealSubgroup F 1 := by
      have hm : u_rem.val i j ∈ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set _) := by
        rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
        intro v
        change (glFin v u_rem).val i j ∈ _
        rw [hev_u v]
        split_ifs with hvS
        · by_cases hij : i = j
          · subst hij
            rw [Units.val_one, Matrix.one_apply_eq]
            exact (v.adicCompletionIntegers F).one_mem
          · rw [Units.val_one, Matrix.one_apply_ne hij]
            exact (v.adicCompletionIntegers F).zero_mem
        · exact (hnot_S hvS i j).1
      rwa [← finiteIdealSubgroup_one F] at hm
    have hui_int (i j : Fin n) : (u_rem⁻¹).val i j ∈ finiteIdealSubgroup F 1 := by
      have hm : (u_rem⁻¹).val i j ∈ (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set _) := by
        rw [SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
        intro v
        change ((glFin v u_rem)⁻¹).val i j ∈ _
        rw [hev_u v]
        split_ifs with hvS
        · rw [inv_one]
          by_cases hij : i = j
          · subst hij
            rw [Units.val_one, Matrix.one_apply_eq]
            exact (v.adicCompletionIntegers F).one_mem
          · rw [Units.val_one, Matrix.one_apply_ne hij]
            exact (v.adicCompletionIntegers F).zero_mem
        · rw [← map_inv]
          exact (hnot_S hvS i j).2
      rwa [← finiteIdealSubgroup_one F] at hm
    rw [← hg_eq]
    refine (haarScalingSubgroup F n).mul_mem ((haarScalingSubgroup F n).mul_mem ?_ ?_)
      (ofFinGL_mem_haarScaling u_rem hu_int hui_int)
    · refine (haarScalingSubgroup F n).list_prod_mem fun x hx ↦ ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
      exact hHInf_mem w
    · refine (haarScalingSubgroup F n).list_prod_mem fun x hx ↦ ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
      exact hHFin_mem v
  have h := (vecMulHomeo g).toHomeomorph.measurableEmbedding.integral_map (μ := vecAdelicHaar F n) f
  change ∫ y, f y ∂Measure.map (fun x ↦ Matrix.vecMul x g.val) (vecAdelicHaar F n) =
    ∫ x, f (Matrix.vecMul x g.val) ∂(vecAdelicHaar F n) at h
  rw [show Measure.map (fun x ↦ Matrix.vecMul x g.val) (vecAdelicHaar F n) =
    ((ideleNorm (Matrix.GeneralLinearGroup.det g) : ℝ≥0) : ℝ≥0∞)⁻¹ • vecAdelicHaar F n from
      hg_mem, integral_smul_measure, ENNReal.toReal_inv, ENNReal.coe_toReal,
    ← GodementJacquet.adelicDetNorm_def] at h
  exact h.symm

end FactorizedVecAndHaar

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.EpsteinSeries

end PaperLib
end
