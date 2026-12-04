module

public import PaperLib.Analysis.CStarModelTheory.Bidual
public import PaperLib.Analysis.CStarModelTheory.ContinuousEmbeddings
public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct
public import PaperLib.Analysis.CStarModelTheory.LpProduct
public import PaperLib.Analysis.CStarModelTheory.WEP

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Ultrapower Weak Expectations, Matrix Ultraproduct QWEP, and Directed-Subalgebra Permanence

This module develops the canonical weak-$*$ ultralimit map from a $C^*$-ultrapower $A^\omega$ into
the Banach-space bidual $A^{**}$, establishes the ultrapower criterion for relative weak
injectivity together with ultraroot stability of WEP, proves unconditionally that every
$C^*$-ultraproduct of finite-dimensional complex matrix algebras—in particular
$\prod_\omega M_{n+1}(\mathbb{C})$—has Kirchberg's QWEP, and proves the Brown–Ozawa permanence
principle that any class of unital $C^*$-algebras closed under $C^*$-ultraproducts and under
descent along relatively weakly injective unital $*$-homomorphisms is closed under directed unions
of closed $*$-subalgebras.

## Main declarations

- `CStarAlgebra.ultrapowerToBidual`: canonical weak-$*$ ultralimit u.c.p. bidual map
  $A^\omega \to A^{**}$ sending $[x]_\omega \mapsto \lim_{i \to \omega} \widehat{x_i}$.
- `CStarAlgebra.ultrapowerToBidual_mk_tendsto`,
  `CStarAlgebra.ultrapowerToBidual_mk_eval_tendsto`,
  `CStarAlgebra.ultrapowerToBidual_mk_apply`,
  `CStarAlgebra.ultrapowerToBidual_diag`: weak-$*$ convergence, scalar limit formula, and
  diagonal-restriction API for `ultrapowerToBidual`.
- `CStarAlgebra.isRelativelyWeaklyInjective_of_ucpMap_to_cstarUltrapower`,
  `CStarAlgebra.isRelativelyWeaklyInjective_of_ucpBidualMap_to_cstarUltrapower`,
  `CStarAlgebra.isRelativelyWeaklyInjective_ultrapowerDiag`: ultrapower criteria for relative weak
  injectivity and relative weak injectivity of $A \hookrightarrow A^\omega$.
- `CStarAlgebra.isometry_cstarUltraproduct_mapStarAlgHom`,
  `CStarAlgebra.injective_cstarUltraproduct_mapStarAlgHom`: functorial ultraproduct maps of
  injective unital $*$-homomorphisms are isometric and hence injective.
- `CStarAlgebra.hasWEP_of_cstarUltrapower_hasWEP`: WEP descends from $A^\omega$ to $A$.
- `CStarAlgebra.hasQWEP_cstarUltraproduct_cstarMatrix_complex`,
  `CStarAlgebra.hasQWEP_matrixUltraproduct`,
  `CStarAlgebra.hasQWEP_cstarUltrapower_cstarMatrix_complex`: unconditional QWEP of ultraproducts
  and ultrapowers of complex matrix $C^*$-algebras and of $\prod_\omega M_{n+1}(\mathbb{C})$.
- `CStarAlgebra.isClosedUnderDirectedSubalgebras_of_cstarUltraproduct_of_rwi`:
  closure under directed unions of closed $*$-subalgebras from closure under $C^*$-ultraproducts
  and descent along relatively weakly injective unital $*$-homomorphisms.
-/

public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace CStarAlgebra

/-! ### 1. Canonical weak-$*$ ultralimit map $A^\omega \to A^{**}$ -/

section UltrapowerToBidual

variable {I : Type*} (ω : Ultrafilter I)

private noncomputable def lpUltralimitToBidual (A : Type*) [CStarAlgebra A] :
    UCPBidualMap (CStarLpProduct (fun _ : I ↦ A)) A :=
  UCPBidualMap.ultralimit ω fun i : I ↦
    UCPBidualMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom (A := fun _ : I ↦ A) i)

private lemma lpUltralimitToBidual_eval_tendsto {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) (f : StrongDual ℂ A) :
    Tendsto (fun i : I ↦ f (x i)) (ω : Filter I) (𝓝 (lpUltralimitToBidual ω A x f)) :=
  UCPBidualMap.ultralimit_apply_eval_tendsto ω
    (fun i : I ↦ UCPBidualMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom (A := fun _ : I ↦ A) i))
    x f

private lemma norm_lpUltralimitToBidual_le {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) :
    ‖lpUltralimitToBidual ω A x‖ ≤ ultralimitNorm ω x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ultralimitNorm_nonneg ω x) fun f ↦ ?_
  refine le_of_tendsto_of_tendsto (lpUltralimitToBidual_eval_tendsto ω x f).norm
    ((tendsto_norm_ultralimitNorm ω x).mul_const ‖f‖)
    (Eventually.of_forall fun i ↦ ?_)
  exact (f.le_opNorm (x i)).trans_eq (mul_comm ‖f‖ ‖x i‖)

private lemma lpUltralimitToBidual_eq_zero_of_mem_vanishingIdeal {A : Type*} [CStarAlgebra A]
    {x : CStarLpProduct (fun _ : I ↦ A)} (hx : x ∈ vanishingIdeal ω (fun _ : I ↦ A)) :
    lpUltralimitToBidual ω A x = 0 := by
  rw [← norm_le_zero_iff]
  rw [mem_vanishingIdeal_iff] at hx
  exact (norm_lpUltralimitToBidual_le ω x).trans hx.le

private noncomputable def ultrapowerToBidualLinear (A : Type*) [CStarAlgebra A] :
    CStarUltrapower ω A →ₗ[ℂ] Bidual A :=
  ((vanishingIdeal ω (fun _ : I ↦ A)).restrictScalars ℂ).liftQ
    (lpUltralimitToBidual ω A).toContinuousLinearMap.toLinearMap
    fun _ hx ↦ LinearMap.mem_ker.mpr (lpUltralimitToBidual_eq_zero_of_mem_vanishingIdeal ω hx)

private lemma ultrapowerToBidualLinear_mk {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) :
    ultrapowerToBidualLinear ω A (CStarUltraproduct.mk ω x) = lpUltralimitToBidual ω A x :=
  rfl

private lemma norm_ultrapowerToBidualLinear_le {A : Type*} [CStarAlgebra A]
    (q : CStarUltrapower ω A) :
    ‖ultrapowerToBidualLinear ω A q‖ ≤ ‖q‖ := by
  obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective ω q
  rw [ultrapowerToBidualLinear_mk, CStarUltraproduct.norm_mk]
  exact norm_lpUltralimitToBidual_le ω x

private lemma exists_cstarMatrix_lift_mk {A : Type*} [CStarAlgebra A] (k : ℕ)
    (S : CStarMatrix (Fin k) (Fin k) (CStarUltrapower ω A)) :
    ∃ X : CStarMatrix (Fin k) (Fin k) (CStarLpProduct (fun _ : I ↦ A)),
      CStarMatrix.mapₙₐ
        (CStarUltraproduct.quotientStarAlgHom ω (fun _ : I ↦ A)).toNonUnitalStarAlgHom X = S := by
  choose X hX using fun r s : Fin k ↦ CStarUltraproduct.mk_surjective ω (S r s)
  refine ⟨CStarMatrix.ofMatrix (Matrix.of X), ?_⟩
  ext r s
  exact hX r s

private lemma isMatrixPositive_map_ultrapowerToBidualLinear {A : Type*} [CStarAlgebra A]
    [PartialOrder (CStarUltrapower ω A)] [StarOrderedRing (CStarUltrapower ω A)]
    (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarUltrapower ω A)) (hM : 0 ≤ M) :
    IsMatrixPositive k (M.map (ultrapowerToBidualLinear ω A)) := by
  rw [StarOrderedRing.nonneg_iff] at hM
  change IsMatrixPositive k (CStarMatrix.mapₗ (ultrapowerToBidualLinear ω A) M)
  induction hM using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨S, rfl⟩
    obtain ⟨X, rfl⟩ := exists_cstarMatrix_lift_mk ω k S
    let qHom := (CStarUltraproduct.quotientStarAlgHom ω (fun _ : I ↦ A)).toNonUnitalStarAlgHom
    let _ := CStarAlgebra.spectralOrder (CStarLpProduct (fun _ : I ↦ A))
    let _ := CStarAlgebra.spectralOrderedRing (CStarLpProduct (fun _ : I ↦ A))
    have hmul : star (CStarMatrix.mapₙₐ qHom X) * CStarMatrix.mapₙₐ qHom X =
        CStarMatrix.mapₙₐ qHom (star X * X) := by
      rw [← map_star, ← map_mul]
    have hmap : CStarMatrix.mapₗ (ultrapowerToBidualLinear ω A)
        (CStarMatrix.mapₙₐ qHom (star X * X)) =
        (star X * X).map (lpUltralimitToBidual ω A) := by
      ext r s
      rfl
    change IsMatrixPositive k (CStarMatrix.mapₗ (ultrapowerToBidualLinear ω A)
      (star (CStarMatrix.mapₙₐ qHom X) * CStarMatrix.mapₙₐ qHom X))
    rw [hmul, hmap]
    exact (lpUltralimitToBidual ω A).map_matrix_nonneg k (star X * X) (star_mul_self_nonneg X)
  | zero =>
    rw [map_zero]
    exact isMatrixPositive_zero k
  | add x y _ _ hx hy =>
    rw [map_add]
    exact hx.add hy

/-- The canonical weak-$*$ ultralimit unital completely positive map $A^\omega \to A^{**}$ sending
$[x]_\omega \in A^\omega$ to $\lim_{i \to \omega} \widehat{x_i} \in A^{**}$. -/
noncomputable def ultrapowerToBidual (A : Type*) [CStarAlgebra A] :
    UCPBidualMap (CStarUltrapower ω A) A where
  toContinuousLinearMap :=
    (ultrapowerToBidualLinear ω A).mkContinuous 1 fun q ↦ by
      simpa using norm_ultrapowerToBidualLinear_le ω q
  map_one' := by
    change ultrapowerToBidualLinear ω A 1 = evalBidual A 1
    rw [← CStarUltraproduct.mk_one ω, ultrapowerToBidualLinear_mk]
    exact (lpUltralimitToBidual ω A).map_one
  norm_apply_le' := norm_ultrapowerToBidualLinear_le ω
  map_matrix_nonneg' := isMatrixPositive_map_ultrapowerToBidualLinear ω

/-- Weak-$*$ convergence of $i \mapsto \widehat{x_i}$ along $\omega$ to
`ultrapowerToBidual ω A (CStarUltraproduct.mk ω x)` in `WeakBidual A`. -/
lemma ultrapowerToBidual_mk_tendsto {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) :
    Tendsto (fun i : I ↦ StrongDual.toWeakDual (evalBidual A (x i))) (ω : Filter I)
      (𝓝 (StrongDual.toWeakDual (ultrapowerToBidual ω A (CStarUltraproduct.mk ω x)))) :=
  UCPBidualMap.ultralimit_apply_tendsto ω
    (fun i : I ↦ UCPBidualMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom (A := fun _ : I ↦ A) i))
    x

/-- Scalar convergence of $i \mapsto f(x_i)$ along $\omega$ to
`ultrapowerToBidual ω A (CStarUltraproduct.mk ω x) f`. -/
lemma ultrapowerToBidual_mk_eval_tendsto {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) (f : StrongDual ℂ A) :
    Tendsto (fun i : I ↦ f (x i)) (ω : Filter I)
      (𝓝 (ultrapowerToBidual ω A (CStarUltraproduct.mk ω x) f)) :=
  lpUltralimitToBidual_eval_tendsto ω x f

/-- Evaluating `ultrapowerToBidual ω A` on `[x]_\omega` at $f \in A^*$ yields the scalar ultralimit
$\lim_{i \to \omega} f(x_i)$. -/
lemma ultrapowerToBidual_mk_apply {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) (f : StrongDual ℂ A) :
    ultrapowerToBidual ω A (CStarUltraproduct.mk ω x) f =
      limUnder (ω : Filter I) (fun i : I ↦ f (x i)) :=
  (ultrapowerToBidual_mk_eval_tendsto ω x f).limUnder_eq.symm

/-- `ultrapowerToBidual ω A` restricts along the diagonal embedding `diagStarAlgHom ω A` to the
canonical bidual embedding `evalBidual A`. -/
@[simp]
lemma ultrapowerToBidual_diag {A : Type*} [CStarAlgebra A] (a : A) :
    ultrapowerToBidual ω A (CStarUltrapower.diagStarAlgHom ω A a) = evalBidual A a :=
  UCPBidualMap.ultralimit_apply_eq_of_eventually_eq ω
    (fun i : I ↦ UCPBidualMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom (A := fun _ : I ↦ A) i))
    (CStarLpProduct.diagStarAlgHom I A a) (evalBidual A a) (Eventually.of_forall fun _ ↦ rfl)

/-- For a principal ultrafilter `pure i₀`, `ultrapowerToBidual (pure i₀) A` factors through the
principal isomorphism `CStarUltraproduct.principalEquiv i₀`. -/
lemma ultrapowerToBidual_pure (i₀ : I) {A : Type*} [CStarAlgebra A]
    (q : CStarUltrapower (pure i₀) A) :
    ultrapowerToBidual (pure i₀) A q = evalBidual A (CStarUltraproduct.principalEquiv i₀ q) := by
  obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective (pure i₀) q
  ext f
  rw [ultrapowerToBidual_mk_apply, CStarUltraproduct.principalEquiv_mk, evalBidual_apply,
    Ultrafilter.coe_pure]
  exact (tendsto_pure_nhds (fun i : I ↦ f (x i)) i₀).limUnder_eq

end UltrapowerToBidual

/-! ### 2. Ultrapower weak-injectivity criteria and ultraroot stability of WEP -/

section UltrapowerWeakInjectivity

variable {I : Type*} (ω : Ultrafilter I)

/-- If $\varphi : B \to A^\omega$ is a u.c.p. map restricting on $\iota : A \to B$ to the diagonal
embedding `diagStarAlgHom ω A`, then `(ultrapowerToBidual ω A).compUCPMap φ` is a weak conditional
expectation for $\iota$. -/
lemma isWeakConditionalExpectation_ultrapowerToBidual_compUCPMap
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (φ : UCPMap B (CStarUltrapower ω A))
    (hφ : ∀ a : A, φ (ι a) = CStarUltrapower.diagStarAlgHom ω A a) :
    IsWeakConditionalExpectation ι ((ultrapowerToBidual ω A).compUCPMap φ) :=
  fun a ↦ by simp [hφ a]

/-- If $\iota : A \to B$ is a unital $*$-homomorphism and $\varphi : B \to A^\omega$ is a u.c.p.
map restricting on $\iota$ to the diagonal embedding `diagStarAlgHom ω A`, then $\iota$ is
relatively weakly injective (for any ultrafilter $\omega$). -/
theorem isRelativelyWeaklyInjective_of_ucpMap_to_cstarUltrapower
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (φ : UCPMap B (CStarUltrapower ω A))
    (hφ : ∀ a : A, φ (ι a) = CStarUltrapower.diagStarAlgHom ω A a) :
    IsRelativelyWeaklyInjective ι :=
  ⟨(ultrapowerToBidual ω A).compUCPMap φ,
    isWeakConditionalExpectation_ultrapowerToBidual_compUCPMap ω φ hφ⟩

/-- Bidual-valued variant of the ultrapower weak-injectivity criterion: if
$\Phi : B \to (A^\omega)^{**}$ is a u.c.p. map sending $\iota(a)$ to the canonical bidual image of
`diagStarAlgHom ω A a`, then $\iota$ is relatively weakly injective. -/
theorem isRelativelyWeaklyInjective_of_ucpBidualMap_to_cstarUltrapower
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {ι : A →⋆ₐ[ℂ] B} (Φ : UCPBidualMap B (CStarUltrapower ω A))
    (hΦ : ∀ a : A,
      Φ (ι a) = evalBidual (CStarUltrapower ω A) (CStarUltrapower.diagStarAlgHom ω A a)) :
    IsRelativelyWeaklyInjective ι := by
  refine ⟨(ultrapowerToBidual ω A).compUCP Φ, fun a ↦ ?_⟩
  rw [UCPBidualMap.compUCP_eq_of_eq_evalBidual _ Φ (ι a) _ (hΦ a), ultrapowerToBidual_diag]

/-- `ultrapowerToBidual ω A` is a weak conditional expectation for the diagonal embedding
`CStarUltrapower.diagStarAlgHom ω A : A →⋆ₐ[ℂ] A^\omega`. -/
lemma isWeakConditionalExpectation_ultrapowerDiag (A : Type*) [CStarAlgebra A] :
    IsWeakConditionalExpectation (CStarUltrapower.diagStarAlgHom ω A) (ultrapowerToBidual ω A) :=
  ultrapowerToBidual_diag ω

/-- Every unital $C^*$-algebra $A$ is relatively weakly injective in its ultrapower $A^\omega$ via
`CStarUltrapower.diagStarAlgHom ω A` (for any ultrafilter $\omega$). -/
theorem isRelativelyWeaklyInjective_ultrapowerDiag (A : Type*) [CStarAlgebra A] :
    IsRelativelyWeaklyInjective (CStarUltrapower.diagStarAlgHom ω A) :=
  isRelativelyWeaklyInjective_of_ucpMap_to_cstarUltrapower ω
    (UCPMap.id (CStarUltrapower ω A)) fun _ ↦ rfl

/-- If every coordinate unital $*$-homomorphism $\varphi_i : A_i \to B_i$ is injective, then the
induced ultraproduct homomorphism `CStarUltraproduct.mapStarAlgHom ω φ` is an isometry. -/
theorem isometry_cstarUltraproduct_mapStarAlgHom
    {A B : I → Type*} [∀ i, CStarAlgebra (A i)] [∀ i, CStarAlgebra (B i)]
    {φ : ∀ i, A i →⋆ₐ[ℂ] B i} (hφ : ∀ i, Function.Injective (φ i)) :
    Isometry (CStarUltraproduct.mapStarAlgHom ω φ) := by
  refine AddMonoidHomClass.isometry_of_norm (CStarUltraproduct.mapStarAlgHom ω φ) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective ω q
  rw [CStarUltraproduct.mapStarAlgHom_mk, CStarUltraproduct.norm_mk, CStarUltraproduct.norm_mk,
    ultralimitNorm_eq_iff_tendsto]
  have hnorm : (fun i : I ↦ ‖CStarLpProduct.mapStarAlgHom φ x i‖) = fun i : I ↦ ‖x i‖ := by
    ext i
    rw [CStarLpProduct.mapStarAlgHom_apply]
    exact NonUnitalStarAlgHom.norm_map (φ i).toNonUnitalStarAlgHom (hφ i) (x i)
  rw [hnorm]
  exact tendsto_norm_ultralimitNorm ω x

/-- If every coordinate unital $*$-homomorphism $\varphi_i : A_i \to B_i$ is injective, then the
induced ultraproduct homomorphism `CStarUltraproduct.mapStarAlgHom ω φ` is injective. -/
theorem injective_cstarUltraproduct_mapStarAlgHom
    {A B : I → Type*} [∀ i, CStarAlgebra (A i)] [∀ i, CStarAlgebra (B i)]
    {φ : ∀ i, A i →⋆ₐ[ℂ] B i} (hφ : ∀ i, Function.Injective (φ i)) :
    Function.Injective (CStarUltraproduct.mapStarAlgHom ω φ) :=
  (isometry_cstarUltraproduct_mapStarAlgHom ω hφ).injective

end UltrapowerWeakInjectivity

section UltrarootWEP

universe u

/-- **Ultraroot stability of WEP**: if a $C^*$-ultrapower $A^\omega$ has the WEP, then $A$ has the
WEP. -/
theorem hasWEP_of_cstarUltrapower_hasWEP {I A : Type u} [CStarAlgebra A] (ω : Ultrafilter I)
    (hω : HasWEP (CStarUltrapower ω A)) : HasWEP A := by
  intro B _ ι hι
  let ιω : CStarUltrapower ω A →⋆ₐ[ℂ] CStarUltrapower ω B :=
    CStarUltraproduct.mapStarAlgHom ω (fun _ : I ↦ ι)
  have hιω_rwi : IsRelativelyWeaklyInjective ιω :=
    hω ιω (injective_cstarUltraproduct_mapStarAlgHom ω fun _ ↦ hι)
  have hcomp : IsRelativelyWeaklyInjective (ιω.comp (CStarUltrapower.diagStarAlgHom ω A)) :=
    (isRelativelyWeaklyInjective_ultrapowerDiag ω A).trans hιω_rwi
  have hcomm : ιω.comp (CStarUltrapower.diagStarAlgHom ω A) =
      (CStarUltrapower.diagStarAlgHom ω B).comp ι := by
    ext a
    change CStarUltraproduct.mk ω
        (CStarLpProduct.mapStarAlgHom (fun _ : I ↦ ι) (CStarLpProduct.diagStarAlgHom I A a)) =
      CStarUltraproduct.mk ω (CStarLpProduct.diagStarAlgHom I B (ι a))
    congr 1
  rw [hcomm] at hcomp
  exact hcomp.of_comp

end UltrarootWEP

/-! ### 3. Unconditional QWEP of matrix ultraproducts -/

section MatrixUltraproductQWEP

universe u

/-- Every $C^*$-ultraproduct $\prod_\omega M_{d(i)}(\mathbb{C})$ of finite-dimensional complex
matrix algebras has Kirchberg's QWEP unconditionally. -/
theorem hasQWEP_cstarUltraproduct_cstarMatrix_complex {I : Type u} (ω : Ultrafilter I)
    (d : I → ℕ) :
    HasQWEP (CStarUltraproduct ω (fun i : I ↦ CStarMatrix (Fin (d i)) (Fin (d i)) ℂ)) :=
  (hasWEP_cstarLpProduct_cstarMatrix_complex d).hasQWEP.of_surjective
    (CStarUltraproduct.quotientStarAlgHom_surjective ω _)

/-- **Unconditional QWEP of the matrix ultraproduct**: $\prod_\omega M_{n+1}(\mathbb{C})$ has
Kirchberg's QWEP for every ultrafilter $\omega$ on $\mathbb{N}$. -/
theorem hasQWEP_matrixUltraproduct (ω : Ultrafilter ℕ) : HasQWEP (MatrixUltraproduct ω) :=
  hasQWEP_cstarUltraproduct_cstarMatrix_complex ω (fun n : ℕ ↦ n + 1)

/-- Every $C^*$-ultrapower $M_k(\mathbb{C})^\omega$ of a complex matrix algebra has Kirchberg's QWEP
unconditionally. -/
theorem hasQWEP_cstarUltrapower_cstarMatrix_complex {I : Type u} (ω : Ultrafilter I) (k : ℕ) :
    HasQWEP (CStarUltrapower ω (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  hasQWEP_cstarUltraproduct_cstarMatrix_complex ω (fun _ : I ↦ k)

end MatrixUltraproductQWEP

/-! ### 4. Directed-subalgebra union permanence from ultraproducts and relative weak injectivity -/

section DirectedSubalgebraPermanence

universe u

private lemma exists_mem_approx_finset {A : Type u} [CStarAlgebra A]
    {ℱ : Set (StarSubalgebra ℂ A)} (hdir : DirectedOn (· ≤ ·) ℱ)
    (hdense : Dense (⋃ C ∈ ℱ, (C : Set A))) (G : Finset A) (n : ℕ) :
    ∃ C ∈ ℱ, ∀ a ∈ G, ∃ y : C, ‖(y : A) - a‖ < 1 / (n + 1 : ℝ) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    obtain ⟨_, hmem⟩ := hdense.nonempty
    rcases Set.mem_iUnion₂.mp hmem with ⟨C₀, hC₀, -⟩
    exact ⟨C₀, hC₀, fun _ ha ↦ by simp at ha⟩
  | insert a s _ ih =>
    obtain ⟨C₁, hC₁, hs⟩ := ih
    obtain ⟨b, hb_mem, hb_dist⟩ :=
      Metric.mem_closure_iff.mp (hdense a) (1 / (n + 1 : ℝ)) (by positivity)
    rw [dist_comm, dist_eq_norm] at hb_dist
    rcases Set.mem_iUnion₂.mp hb_mem with ⟨C₂, hC₂, hbC₂⟩
    obtain ⟨C, hC, h₁, h₂⟩ := hdir C₁ hC₁ C₂ hC₂
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ⟨⟨b, h₂ hbC₂⟩, hb_dist⟩
    · obtain ⟨y, hy⟩ := hs x hxs
      exact ⟨⟨y, h₁ y.2⟩, hy⟩

private noncomputable def approxLpLift {I A : Type u} [CStarAlgebra A]
    (Ci : I → StarSubalgebra ℂ A) [∀ i, IsClosed (Ci i : Set A)]
    (x : ∀ i : I, A → Ci i) (hx_norm : ∀ (a : A) (i : I), ‖x i a‖ ≤ ‖a‖ + 1) (a : A) :
    CStarLpProduct (fun i : I ↦ Ci i) :=
  CStarLpProduct.ofFun (fun i ↦ x i a) ⟨‖a‖ + 1, hx_norm a⟩

private lemma mk_eq_approxLpLift {I A : Type u} [CStarAlgebra A] (ω : Ultrafilter I)
    (Ci : I → StarSubalgebra ℂ A) [∀ i, IsClosed (Ci i : Set A)]
    {x : ∀ i : I, A → Ci i} (hx_norm : ∀ (a : A) (i : I), ‖x i a‖ ≤ ‖a‖ + 1)
    (hx_tendsto : ∀ a : A, Tendsto (fun i : I ↦ ‖(x i a : A) - a‖) (ω : Filter I) (𝓝 0))
    (z : CStarLpProduct (fun i : I ↦ Ci i)) (a : A)
    (hz : Tendsto (fun i : I ↦ ‖((z i : Ci i) : A) - a‖) (ω : Filter I) (𝓝 0)) :
    CStarUltraproduct.mk ω (approxLpLift Ci x hx_norm a) = CStarUltraproduct.mk ω z := by
  rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using (hx_tendsto a).add hz)
  change ‖(x i a : A) - (z i : A)‖ ≤ ‖(x i a : A) - a‖ + ‖(z i : A) - a‖
  calc
    ‖(x i a : A) - (z i : A)‖ = ‖((x i a : A) - a) - ((z i : A) - a)‖ := by
      rw [sub_sub_sub_cancel_right]
    _ ≤ ‖(x i a : A) - a‖ + ‖(z i : A) - a‖ := norm_sub_le _ _

private noncomputable def approxUltraproductHom {I A : Type u} [CStarAlgebra A]
    (ω : Ultrafilter I) (Ci : I → StarSubalgebra ℂ A) [∀ i, IsClosed (Ci i : Set A)]
    (x : ∀ i : I, A → Ci i) (hx_norm : ∀ (a : A) (i : I), ‖x i a‖ ≤ ‖a‖ + 1)
    (hx_tendsto : ∀ a : A, Tendsto (fun i : I ↦ ‖(x i a : A) - a‖) (ω : Filter I) (𝓝 0)) :
    A →⋆ₐ[ℂ] CStarUltraproduct ω (fun i : I ↦ Ci i) where
  toFun a := CStarUltraproduct.mk ω (approxLpLift Ci x hx_norm a)
  map_one' := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto 1 1 (by simp), CStarUltraproduct.mk_one]
  map_mul' a b := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto
      (approxLpLift Ci x hx_norm a * approxLpLift Ci x hx_norm b) (a * b),
      CStarUltraproduct.mk_mul]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using ((hx_tendsto a).mul_const (‖b‖ + 1)).add ((hx_tendsto b).const_mul ‖a‖))
    change ‖(x i a : A) * (x i b : A) - a * b‖ ≤
      ‖(x i a : A) - a‖ * (‖b‖ + 1) + ‖a‖ * ‖(x i b : A) - b‖
    have hdecomp : (x i a : A) * (x i b : A) - a * b =
        ((x i a : A) - a) * (x i b : A) + a * ((x i b : A) - b) := by noncomm_ring
    rw [hdecomp]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hx_norm b i) (norm_nonneg _))
  map_zero' := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto 0 0 (by simp), CStarUltraproduct.mk_zero]
  map_add' a b := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto
      (approxLpLift Ci x hx_norm a + approxLpLift Ci x hx_norm b) (a + b),
      CStarUltraproduct.mk_add]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
      (by simpa using (hx_tendsto a).add (hx_tendsto b))
    change ‖(x i a : A) + (x i b : A) - (a + b)‖ ≤ ‖(x i a : A) - a‖ + ‖(x i b : A) - b‖
    rw [add_sub_add_comm]
    exact norm_add_le _ _
  commutes' c := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto
      (algebraMap ℂ _ c) (algebraMap ℂ A c) (by simp), CStarUltraproduct.mk_algebraMap]
  map_star' a := by
    rw [mk_eq_approxLpLift ω Ci hx_norm hx_tendsto
      (star (approxLpLift Ci x hx_norm a)) (star a), CStarUltraproduct.mk_star]
    have hstar :
        (fun i : I ↦ ‖(((star (approxLpLift Ci x hx_norm a)) i : Ci i) : A) - star a‖) =
          fun i : I ↦ ‖(x i a : A) - a‖ := by
      ext i
      change ‖star (x i a : A) - star a‖ = ‖(x i a : A) - a‖
      rw [← star_sub, norm_star]
    rw [hstar]
    exact hx_tendsto a

/-- **Directed-subalgebra union permanence from ultraproducts and relative weak injectivity**: any
class `P` of unital $C^*$-algebras in `Type u` that is closed under $C^*$-ultraproducts and under
descent along relatively weakly injective unital $*$-homomorphisms is closed under directed unions
of closed $*$-subalgebras. -/
theorem isClosedUnderDirectedSubalgebras_of_cstarUltraproduct_of_rwi
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop}
    (hUltra : ∀ {I : Type u} (ω : Ultrafilter I) (C : I → Type u) [∀ i, CStarAlgebra (C i)],
      (∀ i, P (C i)) → P (CStarUltraproduct ω C))
    (hRWI : ∀ ⦃A B : Type u⦄ [CStarAlgebra A] [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B),
      IsRelativelyWeaklyInjective ι → P B → P A) :
    IsClosedUnderDirectedSubalgebras P := by
  intro A _ ℱ hdir hdense hℱ
  classical
  let I : Type u := Finset A × ULift.{u} ℕ
  have hI_ne : Nonempty I := ⟨(∅, ULift.up 0)⟩
  have hI_dir : IsDirectedOrder I :=
    ⟨fun p q ↦ ⟨(p.1 ∪ q.1, ULift.up (max p.2.down q.2.down)),
      ⟨Finset.subset_union_left, le_max_left _ _⟩,
      ⟨Finset.subset_union_right, le_max_right _ _⟩⟩⟩
  let ω : Ultrafilter I := Ultrafilter.of (Filter.atTop : Filter I)
  choose Ci hCi_mem hCi_approx using
    fun i : I ↦ exists_mem_approx_finset hdir hdense i.1 i.2.down
  choose hCi_closed hCi_P using fun i : I ↦ hℱ (Ci i) (hCi_mem i)
  have hCi_inst : ∀ i : I, IsClosed (Ci i : Set A) := hCi_closed
  let x : ∀ i : I, A → Ci i := fun i a ↦
    if ha : a ∈ i.1 then (hCi_approx i a ha).choose else 0
  have hx_norm (a : A) (i : I) : ‖x i a‖ ≤ ‖a‖ + 1 := by
    dsimp only [x]
    split_ifs with ha
    · have hlt : ‖(((hCi_approx i a ha).choose : Ci i) : A) - a‖ < 1 / (i.2.down + 1 : ℝ) :=
        (hCi_approx i a ha).choose_spec
      have hle1 : 1 / (i.2.down + 1 : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      calc
        ‖((hCi_approx i a ha).choose : Ci i)‖ =
            ‖(((hCi_approx i a ha).choose : Ci i) : A) - a + a‖ := by
          change ‖(((hCi_approx i a ha).choose : Ci i) : A)‖ = _
          rw [sub_add_cancel]
        _ ≤ ‖(((hCi_approx i a ha).choose : Ci i) : A) - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ 1 + ‖a‖ := add_le_add (hlt.le.trans hle1) le_rfl
        _ = ‖a‖ + 1 := add_comm 1 ‖a‖
    · rw [norm_zero]
      positivity
  have hx_tendsto (a : A) :
      Tendsto (fun i : I ↦ ‖(x i a : A) - a‖) (ω : Filter I) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine (Ultrafilter.of_le (Filter.atTop : Filter I))
      (Filter.eventually_atTop.mpr ⟨({a}, ULift.up N), fun i hi ↦ ?_⟩)
    have ha : a ∈ i.1 := hi.1 (Finset.mem_singleton_self a)
    have hNi : N ≤ i.2.down := hi.2
    have hlt : ‖(x i a : A) - a‖ < 1 / (i.2.down + 1 : ℝ) := by
      simpa only [x, ha, ↓reduceDIte] using (hCi_approx i a ha).choose_spec
    have hdiv : 1 / (i.2.down + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNi 1)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (hlt.trans_le hdiv).trans hN
  let ι : A →⋆ₐ[ℂ] CStarUltraproduct ω (fun i : I ↦ Ci i) :=
    approxUltraproductHom ω Ci x hx_norm hx_tendsto
  let φ : CStarUltraproduct ω (fun i : I ↦ Ci i) →⋆ₐ[ℂ] CStarUltrapower ω A :=
    CStarUltraproduct.mapStarAlgHom ω (fun i : I ↦ (Ci i).subtype)
  have hφ_diag (a : A) : φ (ι a) = CStarUltrapower.diagStarAlgHom ω A a := by
    rw [CStarUltrapower.diagStarAlgHom_apply]
    change CStarUltraproduct.mapStarAlgHom ω (fun i : I ↦ (Ci i).subtype)
        (CStarUltraproduct.mk ω (approxLpLift Ci x hx_norm a)) = _
    rw [CStarUltraproduct.mapStarAlgHom_mk, CStarUltraproduct.mk_eq_iff,
      ultralimitNorm_eq_iff_tendsto]
    exact hx_tendsto a
  have hι_rwi : IsRelativelyWeaklyInjective ι :=
    isRelativelyWeaklyInjective_of_ucpMap_to_cstarUltrapower ω (UCPMap.ofStarAlgHom φ) hφ_diag
  exact hRWI ι hι_rwi (hUltra ω (fun i : I ↦ Ci i) hCi_P)

end DirectedSubalgebraPermanence

/-! ### 5. Non-vacuity witnesses -/

section NonVacuity

universe u

/-- Concrete non-vacuity witness: $\mathbb{C}$ is relatively weakly injective in $\mathbb{C}^\omega$
for every ultrafilter $\omega$. -/
lemma isRelativelyWeaklyInjective_ultrapowerDiag_complex {I : Type*} (ω : Ultrafilter I) :
    IsRelativelyWeaklyInjective (CStarUltrapower.diagStarAlgHom ω ℂ) :=
  isRelativelyWeaklyInjective_ultrapowerDiag ω ℂ

/-- Concrete non-vacuity witness: the matrix ultraproduct along the nonprincipal hyperfilter on
$\mathbb{N}$ has Kirchberg's QWEP. -/
lemma hasQWEP_matrixUltraproduct_hyperfilter :
    HasQWEP (MatrixUltraproduct (Filter.hyperfilter ℕ)) :=
  hasQWEP_matrixUltraproduct (Filter.hyperfilter ℕ)

/-- Concrete non-vacuity witness for
`isClosedUnderDirectedSubalgebras_of_cstarUltraproduct_of_rwi`: the class
`IsCommutativeCStarAlgebra` satisfies both ultraproduct closure and descent along relatively weakly
injective unital $*$-homomorphisms. -/
lemma isClosedUnderDirectedSubalgebras_isCommutativeCStarAlgebra_via_ultraproduct :
    IsClosedUnderDirectedSubalgebras IsCommutativeCStarAlgebra.{u} :=
  isClosedUnderDirectedSubalgebras_of_cstarUltraproduct_of_rwi
    (fun ω C _ hC ↦ (isCommutativeCStarAlgebra_iff _).mpr fun q₁ q₂ ↦ by
      obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective ω q₁
      obtain ⟨y, rfl⟩ := CStarUltraproduct.mk_surjective ω q₂
      rw [← CStarUltraproduct.mk_mul, ← CStarUltraproduct.mk_mul]
      congr 1
      ext i
      exact (isCommutativeCStarAlgebra_iff (C i)).mp (hC i) (x i) (y i))
    (fun _ _ _ _ ι hι hB ↦ (isCommutativeCStarAlgebra_iff _).mpr fun a b ↦
      hι.injective <| by
        rw [map_mul, map_mul]
        exact (isCommutativeCStarAlgebra_iff _).mp hB (ι a) (ι b))

end NonVacuity

end CStarAlgebra
