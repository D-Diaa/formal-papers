module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.HolomorphicFrobenius
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.Analysis.ODE.Frobenius
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Closed Complex 1-Forms, Complex Orthonormal Extensions, and Isotropic Null Quotients

Complexified Cartan-frame and integration tools building on
`PaperLib.Analysis.ODE.HolomorphicFrobenius`:

1. **Holomorphic Poincaré lemma for 1-forms and uniqueness**:
   `ComplexSubmanifold.exists_analyticAt_hasFDerivAt_of_closed_oneForm` and
   `ComplexSubmanifold.eqOn_of_hasFDerivAt_eq_isPreconnected`.
2. **Cartan frame uniqueness up to global complex orthogonal motion**:
   `ComplexSubmanifold.exists_const_orthogonal_of_hasFDerivAt_mul` and
   `ComplexSubmanifold.exists_rigidMotion_of_cartanFrame_eq`.
3. **Orthonormal basis extension and isotropic null-quotient projections**:
   `ComplexSubmanifold.exists_bilinear_orthonormal_basis_of_nondegenerate`,
   `ComplexSubmanifold.exists_orthogonalGroup_of_orthonormal_rows`,
   `ComplexSubmanifold.nullProj`, `ComplexSubmanifold.exists_orthogonalGroup_nullQuotient`, and
   `ComplexSubmanifold.dotProduct_nullProj_eq`.

## Main declarations

- `ComplexSubmanifold.exists_analyticAt_hasFDerivAt_of_closed_oneForm`
- `ComplexSubmanifold.eqOn_of_hasFDerivAt_eq_isPreconnected`
- `ComplexSubmanifold.exists_const_orthogonal_of_hasFDerivAt_mul`
- `ComplexSubmanifold.exists_rigidMotion_of_cartanFrame_eq`
- `ComplexSubmanifold.exists_bilinear_orthonormal_basis_of_nondegenerate`
- `ComplexSubmanifold.exists_orthogonalGroup_of_orthonormal_rows`
- `ComplexSubmanifold.nullProj`
- `ComplexSubmanifold.exists_orthogonalGroup_nullQuotient`
- `ComplexSubmanifold.dotProduct_nullProj_eq`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Matrix

namespace ComplexSubmanifold

/-! ### 1. Closed Complex 1-Forms and Connected Uniqueness -/

section ClosedOneForms

/-- **Local Poincaré lemma for closed holomorphic 1-forms**: if `ω : E → E →L[ℂ] F` is analytic
at `x₀` and `Dω(x)(v)(w) = Dω(x)(w)(v)` near `x₀`, then there exists an analytic primitive
`u : E → F` near `x₀` with `u x₀ = y₀` and `Du(x) = ω(x)` near `x₀`. -/
theorem exists_analyticAt_hasFDerivAt_of_closed_oneForm
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {ω : E → E →L[ℂ] F} {x₀ : E} (y₀ : F) (hω : AnalyticAt ℂ ω x₀)
    (hclosed : ∀ᶠ x in 𝓝 x₀, ∀ v w : E, fderiv ℂ ω x v w = fderiv ℂ ω x w v) :
    ∃ u : E → F, u x₀ = y₀ ∧ AnalyticAt ℂ u x₀ ∧ ∀ᶠ x in 𝓝 x₀, HasFDerivAt u (ω x) x := by
  let f : E × F → E →L[ℂ] F := fun p ↦ ω p.1
  have hf : AnalyticAt ℂ f (x₀, y₀) := hω.comp analyticAt_fst
  have hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ ω x :=
    hω.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
  have hint : ∀ᶠ p in 𝓝 (x₀, y₀), TauCeti.IsFrobeniusIntegrableAt f p := by
    filter_upwards [continuousAt_fst.eventually (hclosed.and hdiff)] with p ⟨hpcl, hpdiff⟩
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro v w
    have hfd : fderiv ℂ f p = (fderiv ℂ ω p.1).comp (ContinuousLinearMap.fst ℂ E F) :=
      (hpdiff.hasFDerivAt.comp p hasFDerivAt_fst).fderiv
    rw [hfd]
    exact hpcl v w
  exact Complex.exists_complexAnalyticAt_hasFDerivAt_of_isFrobeniusIntegrableAt hf hint

/-- **Connected open-domain uniqueness for primitives**: if `U` is open and preconnected, `x₀ ∈ U`,
`f₁, f₂ : E → F` satisfy `HasFDerivAt f₁ (g x) x` and `HasFDerivAt f₂ (g x) x` for all `x ∈ U`,
and `f₁ x₀ = f₂ x₀`, then `Set.EqOn f₁ f₂ U`. -/
theorem eqOn_of_hasFDerivAt_eq_isPreconnected
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} {x₀ : E} {f₁ f₂ : E → F} {g : E → E →L[ℂ] F}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hx₀ : x₀ ∈ U)
    (hf₁ : ∀ x ∈ U, HasFDerivAt f₁ (g x) x) (hf₂ : ∀ x ∈ U, HasFDerivAt f₂ (g x) x)
    (h0 : f₁ x₀ = f₂ x₀) :
    Set.EqOn f₁ f₂ U := by
  have hdiff : ∀ x ∈ U, HasFDerivAt (f₁ - f₂) (0 : E →L[ℂ] F) x := fun x hx ↦ by
    simpa only [sub_self] using (hf₁ x hx).sub (hf₂ x hx)
  have hconst : Set.EqOn (f₁ - f₂) (fun _ ↦ (0 : F)) U := fun x hx ↦ by
    have h := hU.is_const_of_fderiv_eq_zero hUconn
      (fun y hy ↦ ((hdiff y hy).restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ((hdiff y hy).restrictScalars ℝ).fderiv) hx hx₀
    have hzero : (f₁ - f₂) x₀ = 0 := by simp [h0]
    rw [h, hzero]
  intro x hx
  have hsub := hconst hx
  simp only [Pi.sub_apply, sub_eq_zero] at hsub
  exact hsub

end ClosedOneForms

/-! ### 2. Cartan Frame Uniqueness up to Rigid Motion -/

section FrameUniqueness

open scoped Matrix.Norms.Operator

attribute [local instance] Matrix.linftyOpTopologicalSpace

private noncomputable def transposeCLM (m : Type*) [Fintype m] :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ Aᵀ
      map_add' := fun _ _ ↦ Matrix.transpose_add _ _
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

/-- **Cartan frame uniqueness**: if `F₁, F₂ : E → O_p(ℂ)` solve `dF = F Θ` with the same
skew-symmetric 1-form `Θ` on a connected open set `U`, then `F₂ u = Q * F₁ u` for a constant
`Q ∈ Matrix.orthogonalGroup (Fin p) ℂ`. -/
theorem exists_const_orthogonal_of_hasFDerivAt_mul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℕ}
    {U : Set E} {u₀ : E} {F₁ F₂ : E → Matrix (Fin p) (Fin p) ℂ}
    {Θ : E → E →L[ℂ] Matrix (Fin p) (Fin p) ℂ}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hu₀ : u₀ ∈ U)
    (hskew : ∀ u ∈ U, ∀ v : E, (Θ u v)ᵀ = -(Θ u v))
    (hF₁_orth : ∀ u ∈ U, F₁ u ∈ Matrix.orthogonalGroup (Fin p) ℂ)
    (hF₂_orth : ∀ u ∈ U, F₂ u ∈ Matrix.orthogonalGroup (Fin p) ℂ)
    (hF₁ : ∀ u ∈ U,
      HasFDerivAt F₁ ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ) (F₁ u)).comp (Θ u)) u)
    (hF₂ : ∀ u ∈ U,
      HasFDerivAt F₂ ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ) (F₂ u)).comp (Θ u)) u) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℂ, ∀ u ∈ U, F₂ u = Q * F₁ u := by
  let Q₀ : Matrix (Fin p) (Fin p) ℂ := F₂ u₀ * (F₁ u₀)ᵀ
  have hF₁T_orth : (F₁ u₀)ᵀ ∈ Matrix.orthogonalGroup (Fin p) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).mp (hF₁_orth u₀ hu₀)
  have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin p) ℂ :=
    Submonoid.mul_mem _ (hF₂_orth u₀ hu₀) hF₁T_orth
  have hderiv0 : ∀ u ∈ U,
      HasFDerivAt (fun y ↦ F₂ y * (F₁ y)ᵀ) (0 : E →L[ℝ] Matrix (Fin p) (Fin p) ℂ) u := by
    intro u hu
    have hdT : HasFDerivAt (fun y ↦ (F₁ y)ᵀ)
        ((transposeCLM (Fin p)).comp
          ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ) (F₁ u)).comp (Θ u))) u :=
      (transposeCLM (Fin p)).hasFDerivAt.comp u (hF₁ u hu)
    have hprod :=
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ)).isBoundedBilinearMap.hasFDerivAt
        (F₂ u, (F₁ u)ᵀ)).comp u ((hF₂ u hu).prodMk hdT)
    have hzero : HasFDerivAt (fun y ↦ F₂ y * (F₁ y)ᵀ) (0 : E →L[ℂ] Matrix (Fin p) (Fin p) ℂ) u := by
      refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change F₂ u * (F₁ u * Θ u v)ᵀ + (F₂ u * Θ u v) * (F₁ u)ᵀ = 0
      rw [Matrix.transpose_mul, hskew u hu v, neg_mul, mul_neg, Matrix.mul_assoc]
      simp [neg_add_cancel]
    exact hzero.restrictScalars ℝ
  refine ⟨Q₀, hQ₀_orth, fun u hu ↦ ?_⟩
  have hconst : F₂ u * (F₁ u)ᵀ = Q₀ :=
    hU.is_const_of_fderiv_eq_zero hUconn
      (fun y hy ↦ (hderiv0 y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hderiv0 y hy).fderiv) hu hu₀
  have hF₁_id : (F₁ u)ᵀ * F₁ u = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hF₁_orth u hu)
  calc
    F₂ u = F₂ u * ((F₁ u)ᵀ * F₁ u) := by rw [hF₁_id, Matrix.mul_one]
    _ = (F₂ u * (F₁ u)ᵀ) * F₁ u := (Matrix.mul_assoc _ _ _).symm
    _ = Q₀ * F₁ u := by rw [hconst]

/-- **Fundamental rigidity of moving frames**: if `F₁, F₂` satisfy `dF = F Θ` with skew `Θ` on
connected open `U`, and immersions `x₁, x₂` satisfy `dxᵢ = Fᵢ α` with the same frame 1-form `α`,
then `x₂ u = Q *ᵥ x₁ u + t` on `U` for a constant rigid motion `(Q, t) ∈ O_p(ℂ) ⋉ ℂ^p`. -/
theorem exists_rigidMotion_of_cartanFrame_eq {n p : ℕ}
    {U : Set (Fin n → ℂ)} {u₀ : Fin n → ℂ}
    {F₁ F₂ : (Fin n → ℂ) → Matrix (Fin p) (Fin p) ℂ}
    {Θ : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] Matrix (Fin p) (Fin p) ℂ}
    {x₁ x₂ : (Fin n → ℂ) → (Fin p → ℂ)}
    {α : (Fin n → ℂ) → (Fin n → ℂ) →L[ℂ] (Fin p → ℂ)}
    (hU : IsOpen U) (hUconn : IsPreconnected U) (hu₀ : u₀ ∈ U)
    (hskew : ∀ u ∈ U, ∀ v, (Θ u v)ᵀ = -(Θ u v))
    (hF₁_orth : ∀ u ∈ U, F₁ u ∈ Matrix.orthogonalGroup (Fin p) ℂ)
    (hF₂_orth : ∀ u ∈ U, F₂ u ∈ Matrix.orthogonalGroup (Fin p) ℂ)
    (hF₁ : ∀ u ∈ U, HasFDerivAt F₁
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ) (F₁ u)).comp (Θ u)) u)
    (hF₂ : ∀ u ∈ U, HasFDerivAt F₂
      ((ContinuousLinearMap.mul ℂ (Matrix (Fin p) (Fin p) ℂ) (F₂ u)).comp (Θ u)) u)
    (hx₁ : ∀ u ∈ U,
      HasFDerivAt x₁ ((Matrix.mulVecLin (F₁ u)).toContinuousLinearMap.comp (α u)) u)
    (hx₂ : ∀ u ∈ U,
      HasFDerivAt x₂ ((Matrix.mulVecLin (F₂ u)).toContinuousLinearMap.comp (α u)) u) :
    ∃ (Q : Matrix (Fin p) (Fin p) ℂ) (t : Fin p → ℂ),
      Q ∈ Matrix.orthogonalGroup (Fin p) ℂ ∧ ∀ u ∈ U, x₂ u = Q *ᵥ x₁ u + t := by
  obtain ⟨Q, hQ, hF_eq⟩ := exists_const_orthogonal_of_hasFDerivAt_mul hU hUconn hu₀
    hskew hF₁_orth hF₂_orth hF₁ hF₂
  let t : Fin p → ℂ := x₂ u₀ - Q *ᵥ x₁ u₀
  let QL : (Fin p → ℂ) →L[ℂ] (Fin p → ℂ) := (Matrix.mulVecLin Q).toContinuousLinearMap
  have hderiv0 : ∀ u ∈ U, HasFDerivAt (fun y ↦ x₂ y - Q *ᵥ x₁ y)
      (0 : (Fin n → ℂ) →L[ℝ] (Fin p → ℂ)) u := by
    intro u hu
    have hQx₁ : HasFDerivAt (fun y ↦ Q *ᵥ x₁ y)
        (QL.comp ((Matrix.mulVecLin (F₁ u)).toContinuousLinearMap.comp (α u))) u :=
      QL.hasFDerivAt.comp u (hx₁ u hu)
    have hsame : QL.comp ((Matrix.mulVecLin (F₁ u)).toContinuousLinearMap.comp (α u)) =
        (Matrix.mulVecLin (F₂ u)).toContinuousLinearMap.comp (α u) := by
      ext v i
      change (Q *ᵥ (F₁ u *ᵥ (α u v))) i = (F₂ u *ᵥ (α u v)) i
      rw [Matrix.mulVec_mulVec, ← hF_eq u hu]
    have hsub := (hx₂ u hu).sub hQx₁
    rw [hsame, sub_self] at hsub
    exact hsub.restrictScalars ℝ
  refine ⟨Q, t, hQ, fun u hu ↦ ?_⟩
  have hconst := hU.is_const_of_fderiv_eq_zero hUconn
    (fun y hy ↦ (hderiv0 y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hderiv0 y hy).fderiv) hu hu₀
  change x₂ u - Q *ᵥ x₁ u = t at hconst
  exact eq_add_of_sub_eq' hconst

end FrameUniqueness

/-! ### 3. Orthonormal Basis Extension and Isotropic Null-Quotient Projections -/

section NullQuotient

private lemma exists_bilinform_self_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Nontrivial V] (B : LinearMap.BilinForm ℂ V) (hBs : B.IsSymm) (hBnd : B.Nondegenerate) :
    ∃ v : V, B v v ≠ 0 := by
  by_contra h0
  push Not at h0
  obtain ⟨w, hw⟩ : ∃ w : V, w ≠ 0 := exists_ne 0
  obtain ⟨z, hz⟩ : ∃ z : V, B z w ≠ 0 := by
    by_contra hz0
    push Not at hz0
    exact hw (hBnd.2 w hz0)
  have hpol : 2 * B z w = B (z + w) (z + w) - B z z - B w w := by
    simp only [map_add, LinearMap.add_apply]
    rw [hBs.eq w z]
    ring
  rw [h0 (z + w), h0 z, h0 w] at hpol
  norm_num at hpol
  exact hz hpol

private lemma bilinform_nondegenerate_restrict_orthogonal {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (B : LinearMap.BilinForm ℂ V) (hBs : B.IsSymm)
    (hBnd : B.Nondegenerate) {W : Submodule ℂ V} (hW : (B.restrict W).Nondegenerate) :
    IsCompl W (B.orthogonal W) ∧ (B.restrict (B.orthogonal W)).Nondegenerate := by
  have hdisj : Disjoint W (B.orthogonal W) := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hxW, hxO⟩
    have hx0 : (⟨x, hxW⟩ : W) = 0 := hW.1 ⟨x, hxW⟩ fun ⟨y, hyW⟩ ↦
      hBs.eq y x ▸ (B.mem_orthogonal_iff.mp hxO) y hyW
    exact congrArg Subtype.val hx0
  have hcompl : IsCompl W (B.orthogonal W) :=
    (B.isCompl_orthogonal_iff_disjoint hBs.isRefl).mpr hdisj
  refine ⟨hcompl, ?_⟩
  have hsep : ∀ y ∈ B.orthogonal W, (∀ z ∈ B.orthogonal W, B y z = 0) → y = 0 := by
    intro y hy hyz
    refine hBnd.1 y fun v ↦ ?_
    have hv : v ∈ W ⊔ B.orthogonal W := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
    rw [map_add, hBs.eq y w, (B.mem_orthogonal_iff.mp hy) w hw, hyz z hz, add_zero]
  refine ⟨fun y hy ↦ Subtype.ext (hsep y.1 y.2 fun z hz ↦ ?_),
      fun z hz ↦ Subtype.ext (hsep z.1 z.2 fun y hy ↦ ?_)⟩
  · simpa using hy ⟨z, hz⟩
  · rw [hBs.eq]; simpa using hz ⟨y, hy⟩

/-- Every nondegenerate symmetric bilinear form on a finite-dimensional `ℂ`-vector space admits
a bilinearly orthonormal basis `b : Fin (finrank ℂ V) → V`. -/
theorem exists_bilinear_orthonormal_basis_of_nondegenerate :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n →
      ∀ (B : LinearMap.BilinForm ℂ V), B.IsSymm → B.Nondegenerate →
      ∃ b : Module.Basis (Fin n) ℂ V, ∀ i j : Fin n, B (b i) (b j) = if i = j then 1 else 0 := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hfin B _ _
    have : Subsingleton V := Module.finrank_zero_iff.mp hfin
    exact ⟨Module.Basis.empty V, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro V _ _ _ hfin B hBs hBnd
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hfin]; omega)
    obtain ⟨v₀, hv₀⟩ := exists_bilinform_self_ne_zero B hBs hBnd
    obtain ⟨α, hα⟩ := IsAlgClosed.isSquare (B v₀ v₀)⁻¹
    let e₀ : V := α • v₀
    have he₀ : B e₀ e₀ = 1 := by
      simp only [e₀, map_smul, LinearMap.smul_apply, smul_eq_mul]
      calc
        α * (α * B v₀ v₀) = (α * α) * B v₀ v₀ := by ring
        _ = (B v₀ v₀)⁻¹ * B v₀ v₀ := by rw [← hα]
        _ = 1 := inv_mul_cancel₀ hv₀
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀
    let W : Submodule ℂ V := Submodule.span ℂ {e₀}
    have hW_nd : (B.restrict W).Nondegenerate := by
      have hsep : ∀ x ∈ W, (∀ y ∈ W, B x y = 0) → x = 0 := by
        intro x hx hxy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        have h0 := hxy e₀ (Submodule.subset_span (Set.mem_singleton e₀))
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, he₀, mul_one] at h0
        simp [h0]
      refine ⟨fun x hx ↦ Subtype.ext (hsep x.1 x.2 fun y hy ↦ ?_),
          fun y hy ↦ Subtype.ext (hsep y.1 y.2 fun x hx ↦ ?_)⟩
      · simpa using hx ⟨y, hy⟩
      · rw [hBs.eq]; simpa using hy ⟨x, hx⟩
    let O := B.orthogonal W
    obtain ⟨hcompl, hO_nd⟩ := bilinform_nondegenerate_restrict_orthogonal B hBs hBnd hW_nd
    have hW_rank : Module.finrank ℂ W = 1 := finrank_span_singleton he₀_ne
    have hO_rank : Module.finrank ℂ O = k := by
      have h := B.finrank_orthogonal hBnd W
      rw [hfin, hW_rank] at h
      simpa using h
    obtain ⟨bO, hbO⟩ := ih hO_rank (B.restrict O) (hBs.restrict O) hO_nd
    let e₀W : W := ⟨e₀, Submodule.subset_span rfl⟩
    have he₀W_ne : e₀W ≠ 0 := fun h ↦ he₀_ne (congrArg Subtype.val h)
    have hli_e₀ : LinearIndependent ℂ (fun _ : Fin 1 ↦ e₀W) :=
      Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        fin_cases i
        have hc0 : c 0 • e₀W = 0 := by simpa using hc
        exact (smul_eq_zero.mp hc0).resolve_right he₀W_ne
    have hspanW : Submodule.span ℂ (Set.range (fun _ : Fin 1 ↦ e₀W)) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self (0 : Fin 1)))
    let bW : Module.Basis (Fin 1) ℂ W :=
      (Module.Basis.span hli_e₀).map (LinearEquiv.ofTop _ hspanW)
    have hbW0 : (bW 0 : V) = e₀ := by
      simp [bW, Module.Basis.span_apply, e₀W]
    let eW : (W × O) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl W O hcompl
    let e_fin : (Fin 1 ⊕ Fin k) ≃ Fin (k + 1) :=
      { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
        invFun := Fin.cases (Sum.inl 0) Sum.inr
        left_inv := by
          rintro (i | j)
          · fin_cases i; rfl
          · simp
        right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
    let b : Module.Basis (Fin (k + 1)) ℂ V := ((bW.prod bO).map eW).reindex e_fin
    have hb_zero : b 0 = e₀ := by
      have hsym : e_fin.symm 0 = Sum.inl 0 := by simp [e_fin]
      simp [b, hsym, eW, hbW0]
    have hb_succ (j : Fin k) : b j.succ = (bO j : V) := by
      have hsym : e_fin.symm j.succ = Sum.inr j := by simp [e_fin]
      simp [b, hsym, eW]
    refine ⟨b, fun i j ↦ ?_⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [hb_zero, he₀]
      | succ j =>
        simp only [(Fin.succ_ne_zero j).symm, ↓reduceIte, hb_zero, hb_succ]
        exact (B.mem_orthogonal_iff.mp (bO j).2) e₀ (Submodule.subset_span rfl)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.succ_ne_zero, ↓reduceIte, hb_succ, hb_zero]
        rw [hBs.eq]
        exact (B.mem_orthogonal_iff.mp (bO i).2) e₀ (Submodule.subset_span rfl)
      | succ j =>
        have hij : i.succ = j.succ ↔ i = j := Fin.succ_inj
        simp only [hij, hb_succ]
        simpa using hbO i j

/-- Any `k × p` matrix with complex bilinearly orthonormal rows (`B * Bᵀ = 1`, `k ≤ p`) extends
to a complex orthogonal matrix `Q ∈ Matrix.orthogonalGroup (Fin p) ℂ` whose first `k` rows
equal those of `B`. -/
theorem exists_orthogonalGroup_of_orthonormal_rows {k p : ℕ} (hk : k ≤ p)
    (B : Matrix (Fin k) (Fin p) ℂ) (hB : B * Bᵀ = 1) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin p) ℂ,
      ∀ (r : Fin k) (c : Fin p), Q (Fin.castLE hk r) c = B r c := by
  let V := Fin p → ℂ
  let Bform : LinearMap.BilinForm ℂ V := Matrix.toBilin' 1
  have hBform (x y : V) : Bform x y = x ⬝ᵥ y := by
    change Matrix.toBilin' 1 x y = x ⬝ᵥ y
    rw [Matrix.toBilin'_apply', Matrix.one_mulVec]
  have hBs : Bform.IsSymm := ⟨fun x y ↦ by rw [hBform, hBform, dotProduct_comm]⟩
  have hBnd : Bform.Nondegenerate := by
    refine ⟨fun x hx ↦ dotProduct_eq_zero x fun y ↦ ?_,
        fun y hy ↦ dotProduct_eq_zero y fun x ↦ ?_⟩
    · simpa [hBform] using hx y
    · simpa [hBform, dotProduct_comm] using hy x
  have hrow_dot (r s : Fin k) : B.row r ⬝ᵥ B.row s = if r = s then 1 else 0 := by
    have h := congrFun (congrFun hB r) s
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, Matrix.row] using h
  have hrow_li : LinearIndependent ℂ B.row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have hdot := congrArg (· ⬝ᵥ B.row r) hc
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, hrow_dot, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_dotProduct] at hdot
    exact hdot
  let W : Submodule ℂ V := Submodule.span ℂ (Set.range B.row)
  let bW : Module.Basis (Fin k) ℂ W := Module.Basis.span hrow_li
  have hbW (r : Fin k) : (bW r : V) = B.row r := by rw [Module.Basis.span_apply]
  have hW_rank : Module.finrank ℂ W = k := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hW_nd : (Bform.restrict W).Nondegenerate := by
    have hsep : ∀ x ∈ W, (∀ y ∈ W, Bform x y = 0) → x = 0 := by
      intro x hx hxy
      let xw : W := ⟨x, hx⟩
      have hcoeff (r : Fin k) : bW.repr xw r = 0 := by
        have hsum := congrArg Subtype.val (bW.sum_repr xw).symm
        simp only [xw, Submodule.coe_sum, SetLike.val_smul, hbW] at hsum
        have h0 := hxy (B.row r) (Submodule.subset_span ⟨r, rfl⟩)
        rw [hBform, hsum, sum_dotProduct] at h0
        have hcalc : (∑ i : Fin k, (bW.repr xw i • B.row i) ⬝ᵥ B.row r) = bW.repr xw r := by
          simp [smul_dotProduct, smul_eq_mul, hrow_dot]
        exact hcalc.symm.trans h0
      have hx0 : xw = 0 := bW.repr.injective (by ext r; simp [hcoeff r])
      exact congrArg Subtype.val hx0
    refine ⟨fun x hx ↦ Subtype.ext (hsep x.1 x.2 fun y hy ↦ ?_),
        fun y hy ↦ Subtype.ext (hsep y.1 y.2 fun x hx ↦ ?_)⟩
    · simpa using hx ⟨y, hy⟩
    · rw [hBs.eq]; simpa using hy ⟨x, hx⟩
  let O := Bform.orthogonal W
  obtain ⟨hcompl, hO_nd⟩ := bilinform_nondegenerate_restrict_orthogonal Bform hBs hBnd hW_nd
  have hO_rank : Module.finrank ℂ O = p - k := by
    have h := Bform.finrank_orthogonal hBnd W
    rw [Module.finrank_fin_fun, hW_rank] at h
    exact h
  obtain ⟨bO, hbO⟩ := exists_bilinear_orthonormal_basis_of_nondegenerate (p - k) hO_rank
    (Bform.restrict O) (hBs.restrict O) hO_nd
  let rows : Fin p → (Fin p → ℂ) := fun i ↦
    if hi : (i : ℕ) < k then B.row ⟨i, hi⟩
    else (bO ⟨i - k, by omega⟩ : V)
  let Q : Matrix (Fin p) (Fin p) ℂ := Matrix.of rows
  have hQ_dot (i j : Fin p) : rows i ⬝ᵥ rows j = if i = j then 1 else 0 := by
    by_cases hi : (i : ℕ) < k <;> by_cases hj : (j : ℕ) < k
    · simp only [rows, hi, hj, ↓reduceDIte]
      rw [hrow_dot]
      refine if_congr ?_ rfl rfl
      simp [Fin.ext_iff]
    · simp only [rows, hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hij, ↓reduceIte]
      rw [← hBform]
      exact (Bform.mem_orthogonal_iff.mp (bO _).2) _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · simp only [rows, hi, hj, ↓reduceDIte]
      have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
      simp only [hij, ↓reduceIte]
      rw [dotProduct_comm, ← hBform]
      exact (Bform.mem_orthogonal_iff.mp (bO _).2) _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · simp only [rows, hi, hj, ↓reduceDIte]
      have hdot := hbO ⟨i - k, by omega⟩ ⟨j - k, by omega⟩
      change Bform (bO ⟨i - k, by omega⟩ : V) (bO ⟨j - k, by omega⟩ : V) =
        if (⟨i - k, by omega⟩ : Fin (p - k)) = ⟨j - k, by omega⟩ then 1 else 0 at hdot
      rw [hBform] at hdot
      rw [hdot]
      refine if_congr ?_ rfl rfl
      simp only [Fin.ext_iff]
      omega
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin p) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h := hQ_dot i j
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  refine ⟨Q, hQ_orth, fun r c ↦ ?_⟩
  simp only [Q, Matrix.of_apply, rows, Fin.val_castLE, r.isLt, ↓reduceDIte, Matrix.row_apply]

/-- Projection from `ℂ^{m + 2}` onto the first `m` rotated coordinates `(Q *ᵥ y)_{0 .. m-1}`. -/
def nullProj {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (y : Fin (m + 2) → ℂ) : Fin m → ℂ :=
  fun i ↦ (Q *ᵥ y) i.castSucc.castSucc

theorem nullProj_def {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (y : Fin (m + 2) → ℂ) :
    nullProj Q y = fun i ↦ (Q *ᵥ y) i.castSucc.castSucc := rfl

@[simp]
theorem nullProj_add {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (y₁ y₂ : Fin (m + 2) → ℂ) :
    nullProj Q (y₁ + y₂) = nullProj Q y₁ + nullProj Q y₂ := by
  ext i
  simp [nullProj_def, Matrix.mulVec_add]

@[simp]
theorem nullProj_smul {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (a : ℂ)
    (y : Fin (m + 2) → ℂ) :
    nullProj Q (a • y) = a • nullProj Q y := by
  ext i
  simp [nullProj_def, Matrix.mulVec_smul]

@[simp]
theorem nullProj_sub {m : ℕ} (Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (y₁ y₂ : Fin (m + 2) → ℂ) :
    nullProj Q (y₁ - y₂) = nullProj Q y₁ - nullProj Q y₂ := by
  ext i
  simp [nullProj_def, Matrix.mulVec_sub]

private def finShiftTwo (m : ℕ) : Equiv.Perm (Fin (m + 2)) where
  toFun i := if h : (i : ℕ) < m then ⟨(i : ℕ) + 2, by omega⟩ else ⟨(i : ℕ) - m, by omega⟩
  invFun j := if h : (j : ℕ) < 2 then ⟨m + (j : ℕ), by omega⟩ else ⟨(j : ℕ) - 2, by omega⟩
  left_inv i := by
    by_cases h : (i : ℕ) < m
    · simp [h]
    · have hi := i.isLt
      simp [h, show (i : ℕ) - m < 2 by omega, Fin.ext_iff]
      omega
  right_inv j := by
    by_cases h : (j : ℕ) < 2
    · have hm : ¬ m + (j : ℕ) < m := by omega
      simp [h, hm]
    · have hj := j.isLt
      simp [h, show (j : ℕ) - 2 < m by omega, Fin.ext_iff]
      omega

private lemma nullQuotient_pair_dot {p : ℕ} (c d : Fin p → ℂ) (hc : c ⬝ᵥ c = 0)
    (hcd : c ⬝ᵥ d = 1) (hd : d ⬝ᵥ d = 0) (α β : ℂ) (σ₁ σ₂ : ℂ) :
    (α • (c + σ₁ • d)) ⬝ᵥ (β • (c + σ₂ • d)) = α * β * (σ₁ + σ₂) := by
  have hdc : d ⬝ᵥ c = 1 := by rw [dotProduct_comm, hcd]
  rw [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    hc, hcd, hdc, hd]
  ring

/-- **Isotropic null-quotient existence**: given any nonzero isotropic vector `c ∈ ℂ^{m + 2}`
(`c ≠ 0`, `c ⬝ᵥ c = 0`), there exists `Q ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℂ` whose
projection `nullProj Q` kills `c` (`nullProj Q c = 0`). -/
theorem exists_orthogonalGroup_nullQuotient {m : ℕ} (c : Fin (m + 2) → ℂ)
    (hc_ne : c ≠ 0) (hc_null : c ⬝ᵥ c = 0) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℂ, nullProj Q c = 0 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
  simp only [Pi.zero_apply] at hi₀
  let v₁ : Fin (m + 2) → ℂ := (c i₀)⁻¹ • Pi.single i₀ 1
  have hcv₁ : c ⬝ᵥ v₁ = 1 := by
    rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, inv_mul_cancel₀ hi₀]
  have hv₁c : v₁ ⬝ᵥ c = 1 := by rw [dotProduct_comm, hcv₁]
  let d : Fin (m + 2) → ℂ := v₁ - ((v₁ ⬝ᵥ v₁) / 2) • c
  have hcd : c ⬝ᵥ d = 1 := by
    dsimp only [d]
    rw [dotProduct_sub]
    have h2 : c ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c) = (v₁ ⬝ᵥ v₁ / 2) * (c ⬝ᵥ c) := by
      rw [dotProduct_smul]
      simp [smul_eq_mul]
    rw [h2, hcv₁, hc_null]
    ring
  have hdd : d ⬝ᵥ d = 0 := by
    have hv₁v₁ : v₁ ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c) = v₁ ⬝ᵥ v₁ / 2 * (v₁ ⬝ᵥ c) := by
      rw [dotProduct_smul]
      simp [smul_eq_mul]
    have hcv₁' : ((v₁ ⬝ᵥ v₁ / 2) • c) ⬝ᵥ v₁ = v₁ ⬝ᵥ v₁ / 2 * (c ⬝ᵥ v₁) := by
      rw [smul_dotProduct]
      simp [smul_eq_mul]
    have hcc' : ((v₁ ⬝ᵥ v₁ / 2) • c) ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c) =
        (v₁ ⬝ᵥ v₁ / 2) * (v₁ ⬝ᵥ v₁ / 2) * (c ⬝ᵥ c) := by
      have h1 : ((v₁ ⬝ᵥ v₁ / 2) • c) ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c) =
          (v₁ ⬝ᵥ v₁ / 2) * (c ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c)) := by
        rw [smul_dotProduct]
        simp [smul_eq_mul]
      have h2 : c ⬝ᵥ ((v₁ ⬝ᵥ v₁ / 2) • c) = (v₁ ⬝ᵥ v₁ / 2) * (c ⬝ᵥ c) := by
        rw [dotProduct_smul]
        simp [smul_eq_mul]
      rw [h1, h2]
      ring
    dsimp only [d]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hv₁v₁, hcv₁', hcc', hcv₁, hv₁c, hc_null]
    ring
  let s2 : ℂ := Complex.ofReal (Real.sqrt 2)
  have hs2 : s2 ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_num
  have hs2_ne : s2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs2
    exact two_ne_zero hs2.symm
  let q₁ : Fin (m + 2) → ℂ := s2⁻¹ • (c + (1 : ℂ) • d)
  let q₂ : Fin (m + 2) → ℂ := (Complex.I * s2)⁻¹ • (c + (-1 : ℂ) • d)
  have hq₁_dot : q₁ ⬝ᵥ q₁ = 1 := by
    rw [nullQuotient_pair_dot c d hc_null hcd hdd]
    have h : s2⁻¹ * s2⁻¹ * (1 + 1) = 2 * (s2 ^ 2)⁻¹ := by ring
    rw [h, hs2]
    norm_num
  have hq₂_dot : q₂ ⬝ᵥ q₂ = 1 := by
    rw [nullQuotient_pair_dot c d hc_null hcd hdd]
    have h : (Complex.I * s2)⁻¹ * (Complex.I * s2)⁻¹ * (-1 + -1) =
        (-2) * (Complex.I ^ 2 * s2 ^ 2)⁻¹ := by ring
    rw [h, Complex.I_sq, hs2]
    norm_num
  have hq₁₂_dot : q₁ ⬝ᵥ q₂ = 0 := by
    rw [nullQuotient_pair_dot c d hc_null hcd hdd]
    ring
  let B : Matrix (Fin 2) (Fin (m + 2)) ℂ := Matrix.of fun r ↦ if r = 0 then q₁ else q₂
  have hBB : B * Bᵀ = 1 := by
    ext r s
    fin_cases r <;> fin_cases s
    · simpa [B, Matrix.mul_apply, dotProduct, Function.swap] using hq₁_dot
    · simpa [B, Matrix.mul_apply, dotProduct, Function.swap] using hq₁₂_dot
    · simpa [B, Matrix.mul_apply, dotProduct, Function.swap] using
        (dotProduct_comm q₁ q₂).symm.trans hq₁₂_dot
    · simpa [B, Matrix.mul_apply, dotProduct, Function.swap] using hq₂_dot
  obtain ⟨Q₀, hQ₀, hrows⟩ :=
    exists_orthogonalGroup_of_orthonormal_rows (by omega : 2 ≤ m + 2) B hBB
  let Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := Matrix.of fun i j ↦ Q₀ (finShiftTwo m i) j
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℂ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    have hQ₀T : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₀
    ext i₁ i₂
    have h := congrFun (congrFun hQ₀T (finShiftTwo m i₁)) (finShiftTwo m i₂)
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, (finShiftTwo m).injective.eq_iff] using h
  have hc_span : c = (s2 / 2) • q₁ + ((Complex.I * s2) / 2) • q₂ := by
    have h1 : (s2 / 2) * s2⁻¹ = (2 : ℂ)⁻¹ := by field_simp [hs2_ne]
    have h2 : ((Complex.I * s2) / 2) * (Complex.I * s2)⁻¹ = (2 : ℂ)⁻¹ := by
      field_simp [Complex.I_ne_zero, hs2_ne]
    ext k
    simp only [q₁, q₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_mul, ← mul_assoc,
      h1, h2]
    ring
  have hQ₀_mul : Q₀ * Q₀ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ₀
  refine ⟨Q, hQ_orth, ?_⟩
  ext i
  rw [nullProj_def, Pi.zero_apply]
  have hshift : finShiftTwo m i.castSucc.castSucc = ⟨(i : ℕ) + 2, by omega⟩ := by
    simp [finShiftTwo]
  have hrow_i : Q.row i.castSucc.castSucc = Q₀.row ⟨(i : ℕ) + 2, by omega⟩ := by
    ext k
    change Q₀ (finShiftTwo m i.castSucc.castSucc) k = Q₀ ⟨(i : ℕ) + 2, by omega⟩ k
    rw [hshift]
  have hrow0 : Q₀.row 0 = q₁ := by
    ext k
    have h := hrows 0 k
    rw [show Fin.castLE (by omega : 2 ≤ m + 2) (0 : Fin 2) = (0 : Fin (m + 2)) from Fin.ext rfl]
      at h
    simpa [B] using h
  have hrow1 : Q₀.row 1 = q₂ := by
    ext k
    have h := hrows 1 k
    rw [show Fin.castLE (by omega : 2 ≤ m + 2) (1 : Fin 2) = (1 : Fin (m + 2)) from Fin.ext rfl]
      at h
    simpa [B] using h
  have hne0 : (⟨(i : ℕ) + 2, by omega⟩ : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have hne1 : (⟨(i : ℕ) + 2, by omega⟩ : Fin (m + 2)) ≠ 1 := by simp [Fin.ext_iff]
  have hd0 : Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₁ = 0 := by
    rw [← hrow0]
    have h := congrFun (congrFun hQ₀_mul ⟨(i : ℕ) + 2, by omega⟩) 0
    simpa [Matrix.mul_apply, Matrix.one_apply, hne0, dotProduct] using h
  have hd1 : Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₂ = 0 := by
    rw [← hrow1]
    have h := congrFun (congrFun hQ₀_mul ⟨(i : ℕ) + 2, by omega⟩) 1
    simpa [Matrix.mul_apply, Matrix.one_apply, hne1, dotProduct] using h
  have hsum : Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ
      ((s2 / 2) • q₁ + ((Complex.I * s2) / 2) • q₂) =
      (s2 / 2) * (Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₁) +
        ((Complex.I * s2) / 2) * (Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₂) := by
    have hs1 : Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ ((s2 / 2) • q₁) =
        (s2 / 2) * (Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₁) := by
      rw [dotProduct_smul, smul_eq_mul]
    have hs2' : Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ (((Complex.I * s2) / 2) • q₂) =
        ((Complex.I * s2) / 2) * (Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ q₂) := by
      rw [dotProduct_smul, smul_eq_mul]
    rw [dotProduct_add, hs1, hs2']
  calc
    (Q *ᵥ c) i.castSucc.castSucc = Q.row i.castSucc.castSucc ⬝ᵥ c := rfl
    _ = Q₀.row ⟨(i : ℕ) + 2, by omega⟩ ⬝ᵥ
          ((s2 / 2) • q₁ + ((Complex.I * s2) / 2) • q₂) := by rw [hrow_i, hc_span]
    _ = 0 := by rw [hsum, hd0, hd1]; simp

/-- **Isometry of the isotropic null-quotient projection**: if `Q ∈ O_{m+2}(ℂ)` kills the
nonzero isotropic vector `c`, then `nullProj Q` preserves all complex dot products on `c^⊥`. -/
theorem dotProduct_nullProj_eq {m : ℕ} {Q : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (m + 2)) ℂ) {c : Fin (m + 2) → ℂ}
    (hc_ne : c ≠ 0) (hc_null : c ⬝ᵥ c = 0) (hQc : nullProj Q c = 0)
    {y₁ y₂ : Fin (m + 2) → ℂ} (hy₁ : c ⬝ᵥ y₁ = 0) (hy₂ : c ⬝ᵥ y₂ = 0) :
    nullProj Q y₁ ⬝ᵥ nullProj Q y₂ = y₁ ⬝ᵥ y₂ := by
  let qc := Q *ᵥ c
  let a := qc (Fin.last m).castSucc
  let b := qc (Fin.last (m + 1))
  have hdot := Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp hQ
  have hqc_i (i : Fin m) : qc i.castSucc.castSucc = 0 := congrFun hQc i
  have hqc_dot : qc ⬝ᵥ qc = 0 := by rw [hdot c c, hc_null]
  have hab_sq : a ^ 2 + b ^ 2 = 0 := by
    rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hqc_dot
    have hsum0 : (∑ i : Fin m, qc i.castSucc.castSucc * qc i.castSucc.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hqc_i i]
    rw [hsum0, zero_add] at hqc_dot
    simpa only [a, b, sq] using hqc_dot
  have hqc_ne : qc ≠ 0 := by
    intro h0
    apply hc_ne
    have hQT : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
    calc
      c = 1 *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (Qᵀ * Q) *ᵥ c := by rw [hQT]
      _ = Qᵀ *ᵥ qc := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hb0 : b = 0 := by
      rw [ha0, zero_pow two_ne_zero, zero_add, sq_eq_zero_iff] at hab_sq
      exact hab_sq
    apply hqc_ne
    ext k
    refine Fin.lastCases hb0 (fun k' ↦ Fin.lastCases ha0 (fun i ↦ hqc_i i) k') k
  let u₁ := (Q *ᵥ y₁) (Fin.last m).castSucc
  let v₁ := (Q *ᵥ y₁) (Fin.last (m + 1))
  let u₂ := (Q *ᵥ y₂) (Fin.last m).castSucc
  let v₂ := (Q *ᵥ y₂) (Fin.last (m + 1))
  have hrel (y : Fin (m + 2) → ℂ) (hy : c ⬝ᵥ y = 0) :
      a * (Q *ᵥ y) (Fin.last m).castSucc + b * (Q *ᵥ y) (Fin.last (m + 1)) = 0 := by
    have h0 : qc ⬝ᵥ (Q *ᵥ y) = 0 := by rw [hdot c y, hy]
    rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h0
    have hsum0 : (∑ i : Fin m, qc i.castSucc.castSucc * (Q *ᵥ y) i.castSucc.castSucc) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hqc_i i]
    rw [hsum0, zero_add] at h0
    exact h0
  have h1 := hrel y₁ hy₁
  have h2 := hrel y₂ hy₂
  have huv : u₁ * u₂ + v₁ * v₂ = 0 := by
    have hmul : a ^ 2 * (u₁ * u₂ + v₁ * v₂) = 0 := by
      have h1' : a * u₁ = -b * v₁ := eq_neg_of_add_eq_zero_left h1 |>.trans (by ring)
      have h2' : a * u₂ = -b * v₂ := eq_neg_of_add_eq_zero_left h2 |>.trans (by ring)
      calc
        a ^ 2 * (u₁ * u₂ + v₁ * v₂) = (a * u₁) * (a * u₂) + a ^ 2 * v₁ * v₂ := by ring
        _ = (-b * v₁) * (-b * v₂) + a ^ 2 * v₁ * v₂ := by rw [h1', h2']
        _ = (a ^ 2 + b ^ 2) * v₁ * v₂ := by ring
        _ = 0 := by rw [hab_sq]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 ha_ne)
  have hfull : (Q *ᵥ y₁) ⬝ᵥ (Q *ᵥ y₂) = y₁ ⬝ᵥ y₂ := hdot y₁ y₂
  rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hfull
  calc
    nullProj Q y₁ ⬝ᵥ nullProj Q y₂
        = ∑ i : Fin m, (Q *ᵥ y₁) i.castSucc.castSucc * (Q *ᵥ y₂) i.castSucc.castSucc := rfl
    _ = (∑ i : Fin m, (Q *ᵥ y₁) i.castSucc.castSucc * (Q *ᵥ y₂) i.castSucc.castSucc) +
          (u₁ * u₂ + v₁ * v₂) := by rw [huv, add_zero]
    _ = y₁ ⬝ᵥ y₂ := by
          simpa only [u₁, v₁, u₂, v₂, add_assoc] using hfull

end NullQuotient

end ComplexSubmanifold
