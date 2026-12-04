module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.ODE.Frobenius

/-!
# Commuting Frame Rectification Theorem

Formalizes the local rectification (simultaneous flow-box) theorem for pointwise linearly
independent, pairwise commuting smooth vector fields on open subsets of finite-dimensional
coordinate spaces, together with an explicit constant-frame rectification theorem and sharp
counterexamples when commutativity or linear independence is dropped.

## Main declarations

- `VectorField.exists_commutingFrameRectification`: the Commuting Frame Rectification Theorem
  (Frobenius simultaneous flow-box theorem for commuting frames).
- `VectorField.exists_commutingFrameRectification_const`: explicit affine rectification for
  constant linearly independent frames.
- `VectorField.not_exists_commutingFrameRectification_noncommuting`: counterexample showing that
  pairwise commutativity cannot be omitted.
- `VectorField.not_exists_commutingFrameRectification_dependent`: counterexample showing that
  pointwise linear independence cannot be omitted.

## Source correspondence

- John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics,
  vol. 218, Springer, 2012, Theorem 9.46 (`\label{thm:cfr-rectification}`).
- Constant-frame rectification and sharpness counterexamples (`\label{thm:cfr-const}`,
  `\label{prop:cfr-noncommuting}`, `\label{prop:cfr-dependent}`).
-/

public section

namespace VectorField

universe u

private noncomputable def frameMap {ι : Type u} [Fintype ι]
    (τ : ι → (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).smulRight (τ i x)

private lemma frameMap_apply {ι : Type u} [Fintype ι]
    (τ : ι → (ι → ℝ) → (ι → ℝ)) (x v : ι → ℝ) :
    frameMap τ x v = ∑ i : ι, v i • τ i x := by
  simp [frameMap]

private lemma frameMap_single {ι : Type u} [Fintype ι] [DecidableEq ι]
    (τ : ι → (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    frameMap τ x (Pi.single i 1) = τ i x := by
  rw [frameMap_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma frameMap_isInvertible {ι : Type u} [Fintype ι]
    {τ : ι → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hτ_indep : LinearIndependent ℝ (fun i ↦ τ i x)) :
    (frameMap τ x).IsInvertible := by
  classical
  by_cases hne : Nonempty ι
  · have hcard : Fintype.card ι = Module.finrank ℝ (ι → ℝ) := by simp
    let b : Module.Basis ι ℝ (ι → ℝ) := basisOfLinearIndependentOfCardEqFinrank hτ_indep hcard
    let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := b.equivFun.toContinuousLinearEquiv.symm
    refine ⟨e, ContinuousLinearMap.ext fun v ↦ e.symm.injective ?_⟩
    have he : e.symm ((e : (ι → ℝ) →L[ℝ] (ι → ℝ)) v) = v := e.symm_apply_apply v
    rw [he, frameMap_apply]
    change v = b.equivFun (∑ i : ι, v i • τ i x)
    rw [map_sum]
    ext j
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    have hbi : ∀ i : ι, τ i x = b i := fun i ↦
      (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hτ_indep hcard) i).symm
    simp_rw [hbi, b.equivFun_self]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨ContinuousLinearEquiv.refl ℝ (ι → ℝ),
      ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩

private lemma frameMap_inverse_apply_eq {ι : Type u} [Fintype ι] [DecidableEq ι]
    {τ : ι → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hτ_indep : LinearIndependent ℝ (fun i ↦ τ i x)) (i : ι) :
    (frameMap τ x).inverse (τ i x) = Pi.single i 1 := by
  rw [← frameMap_single τ x i]
  exact ContinuousLinearMap.IsInvertible.inverse_apply_self
    (frameMap_isInvertible hτ_indep) (Pi.single i 1)

private lemma frameMap_apply_inverse {ι : Type u} [Fintype ι]
    {τ : ι → (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hτ_indep : LinearIndependent ℝ (fun i ↦ τ i x)) (v : ι → ℝ) :
    frameMap τ x ((frameMap τ x).inverse v) = v := by
  obtain ⟨e, he⟩ := frameMap_isInvertible hτ_indep
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

private lemma contDiffOn_frameMap {ι : Type u} [Fintype ι]
    {U : Set (ι → ℝ)} {τ : ι → (ι → ℝ) → (ι → ℝ)}
    (hτ_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ i) U) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (frameMap τ) U := by
  unfold frameMap
  refine ContDiffOn.sum fun i _ ↦ ?_
  let L : (ι → ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    ContinuousLinearMap.smulRightL ℝ (ι → ℝ) (ι → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
  exact L.contDiff.comp_contDiffOn (hτ_smooth i)

private lemma fderiv_frameMap_apply {ι : Type u} [Fintype ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {τ : ι → (ι → ℝ) → (ι → ℝ)}
    (hτ_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ i) U)
    {x : ι → ℝ} (hx : x ∈ U) (u w : ι → ℝ) :
    fderiv ℝ (frameMap τ) x u w = ∑ i : ι, w i • fderiv ℝ (τ i) x u := by
  have hM_diff : DifferentiableAt ℝ (frameMap τ) x :=
    ((contDiffOn_frameMap hτ_smooth).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hev : (fun y : ι → ℝ ↦ frameMap τ y w) =
      fun y : ι → ℝ ↦ ∑ i : ι, w i • τ i y := by
    funext y
    exact frameMap_apply τ y w
  have hd1 : HasFDerivAt (fun y : ι → ℝ ↦ frameMap τ y w)
      ((fderiv ℝ (frameMap τ) x).flip w) x := by
    simpa using hM_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hd2 : HasFDerivAt (fun y : ι → ℝ ↦ ∑ i : ι, w i • τ i y)
      (∑ i : ι, w i • fderiv ℝ (τ i) x) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hτi_diff : DifferentiableAt ℝ (τ i) x :=
      ((hτ_smooth i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    exact hτi_diff.hasFDerivAt.const_smul (w i)
  rw [hev] at hd1
  have h_eq := congrFun (congrArg DFunLike.coe (hd1.unique hd2)) u
  simpa using h_eq

private lemma fderiv_frameMap_single {ι : Type u} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {τ : ι → (ι → ℝ) → (ι → ℝ)}
    (hτ_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ i) U)
    {x : ι → ℝ} (hx : x ∈ U) (u : ι → ℝ) (j : ι) :
    fderiv ℝ (frameMap τ) x u (Pi.single j 1) = fderiv ℝ (τ j) x u := by
  rw [fderiv_frameMap_apply hU hτ_smooth hx u (Pi.single j 1), Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- **Commuting Frame Rectification Theorem** (Frobenius simultaneous flow-box theorem).
Given an open subset `U` of `ι → ℝ`, a point `x₀ ∈ U`, and a family `τ` of smooth vector fields
on `U` that are pointwise linearly independent on `U` and commute pairwise under the Lie bracket
`VectorField.lieBracket ℝ (τ i) (τ j)` on `U`, there exists a smooth local diffeomorphism
`φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ)` around `x₀` inside `U` rectifying every `τ i` to the
`i`-th standard coordinate vector field `Pi.single i 1`. -/
theorem exists_commutingFrameRectification
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {τ : ι → (ι → ℝ) → (ι → ℝ)}
    (hτ_smooth : ∀ i, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (τ i) U)
    (hτ_indep : ∀ x ∈ U, LinearIndependent ℝ (fun i ↦ τ i x))
    (hτ_comm : ∀ i j, ∀ x ∈ U, VectorField.lieBracket ℝ (τ i) (τ j) x = 0) :
    ∃ φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ),
      x₀ ∈ φ.source ∧
      φ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (τ i x) = Pi.single i 1 := by
  let A : (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun x ↦ (frameMap τ x).inverse
  have hA_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A U :=
    (contDiffOn_frameMap hτ_smooth).clm_inverse fun x hx ↦ frameMap_isInvertible (hτ_indep x hx)
  let f : (ι → ℝ) × (ι → ℝ) → ((ι → ℝ) →L[ℝ] (ι → ℝ)) := fun p ↦ A p.1
  have hf_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (U ×ˢ Set.univ) :=
    hA_smooth.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hU_prod : (U ×ˢ (Set.univ : Set (ι → ℝ))) ∈ nhds (x₀, (0 : ι → ℝ)) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hx₀, trivial⟩
  have hf_int : ∀ᶠ p in nhds (x₀, (0 : ι → ℝ)), TauCeti.IsFrobeniusIntegrableAt f p := by
    filter_upwards [hU_prod] with p hp
    have hxU : p.1 ∈ U := hp.1
    rw [TauCeti.isFrobeniusIntegrableAt_iff]
    intro u w
    have hM_diff : DifferentiableAt ℝ (frameMap τ) p.1 :=
      ((contDiffOn_frameMap hτ_smooth).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
    have hM_inv : (frameMap τ p.1).IsInvertible := frameMap_isInvertible (hτ_indep p.1 hxU)
    have hf_fderiv : ∀ a b : ι → ℝ,
        fderiv ℝ f p (a, f p a) b =
          -(A p.1) (fderiv ℝ (frameMap τ) p.1 a (A p.1 b)) := by
      intro a b
      have hcomp :
          fderiv ℝ f p = (fderiv ℝ A p.1).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)) := by
        have hA_at : DifferentiableAt ℝ A p.1 :=
          (hA_smooth.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
        exact (hA_at.hasFDerivAt.comp p
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ι → ℝ) (F := ι → ℝ))).fderiv
      rw [hcomp]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      have hdA := hM_diff.fderiv_clm_inverse hM_inv a
      change (fderiv ℝ A p.1 a) b = _
      rw [hdA]
      simp [A]
    rw [hf_fderiv u w, hf_fderiv w u]
    congr 2
    let a : ι → ℝ := A p.1 u
    let b : ι → ℝ := A p.1 w
    have hu_eq : u = ∑ i : ι, a i • τ i p.1 := by
      have h1 : frameMap τ p.1 a = u := frameMap_apply_inverse (hτ_indep p.1 hxU) u
      rw [← h1, frameMap_apply]
    have hw_eq : w = ∑ j : ι, b j • τ j p.1 := by
      have h1 : frameMap τ p.1 b = w := frameMap_apply_inverse (hτ_indep p.1 hxU) w
      rw [← h1, frameMap_apply]
    have h_inner : fderiv ℝ (frameMap τ) p.1 u b = fderiv ℝ (frameMap τ) p.1 w a := by
      have h1 : fderiv ℝ (frameMap τ) p.1 u b =
          ∑ i : ι, ∑ j : ι, a i • b j • fderiv ℝ (frameMap τ) p.1 (τ i p.1) (Pi.single j 1) := by
        calc fderiv ℝ (frameMap τ) p.1 u b
            = fderiv ℝ (frameMap τ) p.1 (∑ i : ι, a i • τ i p.1)
                (∑ j : ι, b j • Pi.single j 1) := by
              rw [← hu_eq]
              congr 1
              ext k
              simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ j : ι,
                b j • fderiv ℝ (frameMap τ) p.1 (∑ i : ι, a i • τ i p.1) (Pi.single j 1) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul]
          _ = ∑ j : ι, ∑ i : ι,
                a i • b j • fderiv ℝ (frameMap τ) p.1 (τ i p.1) (Pi.single j 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_sum, sum_apply, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_comm]
          _ = ∑ i : ι, ∑ j : ι, a i • b j • fderiv ℝ (frameMap τ) p.1 (τ i p.1) (Pi.single j 1) :=
              Finset.sum_comm
      have h2 : fderiv ℝ (frameMap τ) p.1 w a =
          ∑ i : ι, ∑ j : ι, a i • b j • fderiv ℝ (frameMap τ) p.1 (τ j p.1) (Pi.single i 1) := by
        calc fderiv ℝ (frameMap τ) p.1 w a
            = fderiv ℝ (frameMap τ) p.1 (∑ j : ι, b j • τ j p.1)
                (∑ i : ι, a i • Pi.single i 1) := by
              rw [← hw_eq]
              congr 1
              ext k
              simp [Finset.sum_apply, Pi.single_apply]
          _ = ∑ i : ι,
                a i • fderiv ℝ (frameMap τ) p.1 (∑ j : ι, b j • τ j p.1) (Pi.single i 1) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul]
          _ = ∑ i : ι, ∑ j : ι,
                a i • b j • fderiv ℝ (frameMap τ) p.1 (τ j p.1) (Pi.single i 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_sum, sum_apply, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_comm]
      rw [h1, h2]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_frameMap_single hU hτ_smooth hxU (τ i p.1) j,
        fderiv_frameMap_single hU hτ_smooth hxU (τ j p.1) i]
      have hc := hτ_comm i j p.1 hxU
      rw [VectorField.lieBracket_eq] at hc
      dsimp only at hc
      rw [sub_eq_zero.mp hc]
    exact h_inner
  have htop_eq : (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) = ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hf_smooth' : ContDiffOn ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) f (U ×ˢ Set.univ) := by
    rwa [htop_eq]
  obtain ⟨u_fam, W, hW_open, hp₀W, hu_fam_smooth, _, _, hu_fam_sol⟩ :=
    TauCeti.exists_contDiffOn_solution_family_of_isFrobeniusIntegrableAt hf_smooth' hU_prod hf_int
  let u : (ι → ℝ) → ι → ℝ := fun x ↦ u_fam (x, 0)
  let V : Set (ι → ℝ) := (fun x : ι → ℝ ↦ (x, (0 : ι → ℝ))) ⁻¹' W ∩ U
  have hV_open : IsOpen V :=
    (hW_open.preimage (continuous_id.prodMk continuous_const)).inter hU
  have hx₀_V : x₀ ∈ V := ⟨hp₀W, hx₀⟩
  have huV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u V := by
    have hu_fam_smooth' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u_fam W := by
      rwa [htop_eq] at hu_fam_smooth
    exact hu_fam_smooth'.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hx ↦ hx.1
  have huV_sol : ∀ x ∈ V, HasFDerivAt u (A x) x := fun x hx ↦ by
    simpa [u, f] using hu_fam_sol (x, 0) hx.1
  obtain ⟨e₀, he₀⟩ := frameMap_isInvertible (hτ_indep x₀ hx₀)
  have he₀_inv : ((e₀.symm : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (ι → ℝ) →L[ℝ] (ι → ℝ)) = fderiv ℝ u x₀ := by
    rw [(huV_sol x₀ hx₀_V).fderiv]
    dsimp [A]
    rw [← he₀, ContinuousLinearMap.inverse_equiv]
  obtain ⟨φ, hφ_eq, hx₀_φ, hφ_sub, hφ_symm⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph huV hV_open hx₀_V
      (by simp : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) he₀_inv
  refine ⟨φ, hx₀_φ, fun x hx ↦ (hφ_sub hx).2, ?_, hφ_symm, fun i x hx ↦ ?_⟩
  · rw [hφ_eq]
    exact huV.mono hφ_sub
  · have hev : (φ : (ι → ℝ) → (ι → ℝ)) =ᶠ[nhds x] u := by
      filter_upwards [φ.open_source.mem_nhds hx] with y _
      exact congrFun hφ_eq y
    rw [hev.fderiv_eq, (huV_sol x (hφ_sub hx)).fderiv]
    exact frameMap_inverse_apply_eq (hτ_indep x (hφ_sub hx).2) i

/-- Explicit rectification for a constant linearly independent frame `v : ι → (ι → ℝ)` on an
open neighborhood `U` of `x₀`. -/
theorem exists_commutingFrameRectification_const
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} (hU : IsOpen U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {v : ι → (ι → ℝ)} (hv : LinearIndependent ℝ v) :
    ∃ φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ),
      x₀ ∈ φ.source ∧
      φ.source ⊆ U ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ.symm φ.target ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (v i) = Pi.single i 1 := by
  by_cases hne : Nonempty ι
  · have hcard : Fintype.card ι = Module.finrank ℝ (ι → ℝ) := by simp
    let b : Module.Basis ι ℝ (ι → ℝ) := basisOfLinearIndependentOfCardEqFinrank hv hcard
    let e : (ι → ℝ) ≃L[ℝ] (ι → ℝ) := b.equivFun.toContinuousLinearEquiv
    let φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) :=
      e.toHomeomorph.toOpenPartialHomeomorph.restrOpen U hU
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
    · simp [φ, hx₀]
    · intro x hx
      exact hx.2
    · exact e.contDiff.contDiffOn
    · exact e.symm.contDiff.contDiffOn
    · intro i x _
      have hderiv : fderiv ℝ φ x = (e : (ι → ℝ) →L[ℝ] (ι → ℝ)) := by
        change fderiv ℝ (e : (ι → ℝ) → (ι → ℝ)) x = (e : (ι → ℝ) →L[ℝ] (ι → ℝ))
        exact e.hasFDerivAt.fderiv
      rw [hderiv]
      ext j
      have hvi : v i = b i := by simp [b]
      change b.equivFun (v i) j = (Pi.single i (1 : ℝ) : ι → ℝ) j
      rw [hvi, b.equivFun_self]
      simp [Pi.single_apply, eq_comm]
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    let φ : OpenPartialHomeomorph (ι → ℝ) (ι → ℝ) :=
      (OpenPartialHomeomorph.refl (ι → ℝ)).restrOpen U hU
    refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
    · simp [φ, hx₀]
    · intro x hx
      exact hx.2
    · exact contDiff_id.contDiffOn
    · exact contDiff_id.contDiffOn
    · intro i
      exact hemp.elim i

/-- Smooth linearly independent non-commuting frame on `ℝ²`:
`τ₀(x) = (1, 0)` and `τ₁(x) = (x₀, 1)`. -/
noncomputable def noncommutingFrame : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0, _ => ![1, 0]
  | 1, x => ![x 0, 1]

@[simp]
theorem noncommutingFrame_zero (x : Fin 2 → ℝ) :
    noncommutingFrame 0 x = ![1, 0] := by
  unfold noncommutingFrame
  rfl

@[simp]
theorem noncommutingFrame_one (x : Fin 2 → ℝ) :
    noncommutingFrame 1 x = ![x 0, 1] := by
  unfold noncommutingFrame
  rfl

private lemma noncommutingFrame_one_eq_smul_add (x : Fin 2 → ℝ) :
    noncommutingFrame 1 x = x 0 • ![1, 0] + ![0, 1] := by
  ext i
  fin_cases i <;> simp [noncommutingFrame]

/-- Sharpness counterexample: pairwise commutativity cannot be dropped from
`exists_commutingFrameRectification`. On `ℝ²`, the smooth linearly independent frame
`τ₀(x) = (1, 0)`, `τ₁(x) = (x₀, 1)` satisfies `[τ₀, τ₁] = (1, 0) ≠ 0`, and admits no local
rectifying diffeomorphism around the origin. -/
theorem not_exists_commutingFrameRectification_noncommuting :
    ¬ ∃ φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      (0 : Fin 2 → ℝ) ∈ φ.source ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ φ.source ∧
      ∀ i, ∀ x ∈ φ.source, fderiv ℝ φ x (noncommutingFrame i x) = Pi.single i 1 := by
  rintro ⟨φ, h0, hφ_smooth, hrect⟩
  have hnhds : φ.source ∈ nhds (0 : Fin 2 → ℝ) := φ.open_source.mem_nhds h0
  have hcont0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ 0 := hφ_smooth.contDiffAt hnhds
  have hsymm : IsSymmSndFDerivAt ℝ φ 0 := hcont0.isSymmSndFDerivAt (by simp)
  have hdiff_fderiv : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hcont0.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiableAt (by simp)
  have h0_ev : (fun x ↦ fderiv ℝ φ x ![1, 0]) =ᶠ[nhds 0] fun _ ↦ Pi.single 0 (1 : ℝ) := by
    filter_upwards [hnhds] with x hx
    simpa [noncommutingFrame_zero] using hrect 0 x hx
  have hd0 : fderiv ℝ (fun x ↦ fderiv ℝ φ x ![1, 0]) 0 ![0, 1] = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq h0_ev]
    simp
  have hclm0 :
      fderiv ℝ (fun x ↦ fderiv ℝ φ x ![1, 0]) 0 ![0, 1] =
        fderiv ℝ (fderiv ℝ φ) 0 ![0, 1] ![1, 0] := by
    have h1 :=
      (hdiff_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const (![1, 0] : Fin 2 → ℝ) 0)).fderiv
    simpa using congrFun (congrArg DFunLike.coe h1) (![0, 1] : Fin 2 → ℝ)
  have hcross1 : fderiv ℝ (fderiv ℝ φ) 0 ![0, 1] ![1, 0] = 0 := hclm0.symm.trans hd0
  have hcross2 : fderiv ℝ (fderiv ℝ φ) 0 ![1, 0] ![0, 1] = 0 :=
    (hsymm.eq ![1, 0] ![0, 1]).trans hcross1
  have h1_ev : (fun x ↦ fderiv ℝ φ x (noncommutingFrame 1 x)) =ᶠ[nhds 0]
      fun _ ↦ Pi.single 1 (1 : ℝ) := by
    filter_upwards [hnhds] with x hx
    exact hrect 1 x hx
  have hd1 : fderiv ℝ (fun x ↦ fderiv ℝ φ x (noncommutingFrame 1 x)) 0 ![1, 0] = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq h1_ev]
    simp
  have hdecomp :
      (fun x : Fin 2 → ℝ ↦ fderiv ℝ φ x (noncommutingFrame 1 x)) =
        ((fun x : Fin 2 → ℝ ↦ x 0) • fun x : Fin 2 → ℝ ↦ fderiv ℝ φ x ![1, 0]) +
          fun x : Fin 2 → ℝ ↦ fderiv ℝ φ x ![0, 1] := by
    ext x k
    rw [noncommutingFrame_one_eq_smul_add, map_add, map_smul]
    rfl
  have hcoord0 : HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0) (ContinuousLinearMap.proj (0 : Fin 2)) 0 :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 |>.hasFDerivAt
  have hterm1 :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ fderiv ℝ φ x ![1, 0])
        ((fderiv ℝ (fderiv ℝ φ) 0).flip ![1, 0]) 0 := by
    simpa using hdiff_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const (![1, 0] : Fin 2 → ℝ) 0)
  have hterm2 :
      HasFDerivAt (fun x : Fin 2 → ℝ ↦ fderiv ℝ φ x ![0, 1])
        ((fderiv ℝ (fderiv ℝ φ) 0).flip ![0, 1]) 0 := by
    simpa using hdiff_fderiv.hasFDerivAt.clm_apply (hasFDerivAt_const (![0, 1] : Fin 2 → ℝ) 0)
  have hprod := hcoord0.smul hterm1
  have hsum := hprod.add hterm2
  rw [hdecomp, hsum.fderiv] at hd1
  have heval := congrFun hd1 0
  simp [hcross2] at heval
  have h00 := congrFun (hrect 0 0 h0) 0
  simp [noncommutingFrame_zero] at h00
  linarith

/-- Sharpness counterexample: pointwise linear independence cannot be dropped from
`exists_commutingFrameRectification`. Two identical constant vector fields on `ℝ²` commute
everywhere, yet cannot be rectified simultaneously to distinct coordinate basis vectors. -/
theorem not_exists_commutingFrameRectification_dependent :
    ¬ ∃ φ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ),
      (0 : Fin 2 → ℝ) ∈ φ.source ∧
      ∀ i : Fin 2, ∀ x ∈ φ.source, fderiv ℝ φ x (![1, 0]) = Pi.single i 1 := by
  rintro ⟨φ, h0, hrect⟩
  have h1 := hrect 0 0 h0
  have h2 := hrect 1 0 h0
  have h12 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = Pi.single 1 1 := h1.symm.trans h2
  have heval := congrFun h12 0
  simp at heval

end VectorField
