module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Conjugation
public import PaperLib.Analysis.CStarAlgebra.Calkin
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Modulus Continuity, Compact Self-Commutator Differences, and Strong Conjugation Limits

This module establishes the operator-norm and strong-operator compactness tools needed for the
spectral and perturbation theory of $C$-normal operators under standard Lean axioms:

1. **Modulus continuity over any `RCLike` field**: `T ↦ T.modulus` is norm-continuous on
   `E →L[𝕜] F` for Hilbert spaces over any `RCLike 𝕜`
   (`PaperLib.ContinuousLinearMap.continuous_modulus_rclike`).
2. **Compact modulus power differences for essentially normal operators**: if `A : H →L[ℂ] H` is
   essentially normal ($A^* A - A A^* \in \mathcal{K}(H)$), then $|A|^m - |A^*|^m$ is compact for
   every $m \in \mathbb{N}$ (theorem
   `IsEssentiallyNormal.isCompactOperator_modulus_pow_sub_modulus_adjoint_pow` in
   `PaperLib.ContinuousLinearMap`).
3. **Separable closed range of compact operators**: for any compact operator `K : E →L[𝕜] F`,
   the norm closure of its range is separable even when `F` is non-separable
   (`PaperLib.IsCompactOperator.separableSpace_range_topologicalClosure`), and likewise for
   `M(A) = closure (Ran A + Ran A^*)`
   (`PaperLib.IsCompactOperator.separableSpace_range_sup_adjoint_range_topologicalClosure`).
4. **Guo--Ji--Zhu (2015, Corollary 7.2) strong conjugation-subsequence compactness theorem**:
   if `A : H →L[ℂ] H` is compact and conjugations `C n` satisfy $C_n A C_n + A^* \to 0$ in
   operator norm, then a subsequence `C (φ j)` converges strongly on
   $M = \overline{\mathrm{Ran}(A) + \mathrm{Ran}(A^*)}$ (and in particular
   `P ∘ C (φ j)|_M` converges strongly on $M$) to a conjugation `J` on $M$
   (`PaperLib.InnerProductSpace.exists_subseq_tendsto_isConjugation_of_compact_conjOp_add_adjoint`,
   `PaperLib.InnerProductSpace.exists_subseq_tendsto_isConjugation_of_compact_seq`).

## Main results

- `PaperLib.ContinuousLinearMap.continuous_modulus_rclike`
- `IsEssentiallyNormal.isCompactOperator_modulus_pow_sub_modulus_adjoint_pow`
  (in `PaperLib.ContinuousLinearMap`)
- `PaperLib.IsCompactOperator.separableSpace_range_topologicalClosure`
- `PaperLib.IsCompactOperator.separableSpace_range_sup_adjoint_range_topologicalClosure`
- `PaperLib.InnerProductSpace.IsConjugation.adjoint_conjOp`
- `PaperLib.InnerProductSpace.exists_subseq_tendsto_isConjugation_of_compact_conjOp_add_adjoint`
- `PaperLib.InnerProductSpace.exists_subseq_tendsto_isConjugation_of_compact_seq`

## References

- Conway, John B. (1985), *A Course in Functional Analysis*, Graduate Texts in Mathematics,
  Springer, New York, doi:10.1007/978-1-4757-3828-5.
- Conway, John B. (1999), *A Course in Operator Theory*, Graduate Studies in Mathematics,
  American Mathematical Society, doi:10.1090/gsm/021.
- Ko, Eungil; Lee, Ji Eun; Lee, Mee-Jung (2021), "On properties of C-normal operators",
  *Banach Journal of Mathematical Analysis*, doi:10.1007/s43037-021-00147-5.
- Wang, Cun; Zhao, Jiayin; Zhu, Sen (2020), "Remarks on the structure of C-normal operators",
  *Linear and Multilinear Algebra*, doi:10.1080/03081087.2020.1771254.
- Zhu, Sen (2015), "Approximation of complex symmetric operators", *Mathematische Annalen*,
  doi:10.1007/s00208-015-1221-0.
-/

public section

noncomputable section

open Filter Set Topology
open scoped CStarAlgebra InnerProduct InnerProductSpace

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ModulusContinuity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma restrictScalars_modulus_eq (T : E →L[𝕜] F) :
    let := InnerProductSpace.rclikeToReal 𝕜 E
    let := InnerProductSpace.rclikeToReal 𝕜 F
    T.modulus.restrictScalars ℝ = (T.restrictScalars ℝ).modulus := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  let := InnerProductSpace.rclikeToReal 𝕜 F
  refine (eq_modulus_iff (T := T.restrictScalars ℝ) (S := T.modulus.restrictScalars ℝ)).mpr
    ⟨?_, ?_⟩
  · refine (isPositive_iff _).mpr ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [real_inner_eq_re_inner 𝕜]
      exact congrArg RCLike.re (T.isSelfAdjoint_modulus.isSymmetric x y)
    · simp only [coe_restrictScalars', real_inner_eq_re_inner 𝕜]
      exact T.isPositive_modulus.re_inner_nonneg_left x
  · ext x
    simp [adjoint_restrictScalars, modulus_modulus_apply]

/-- For Hilbert spaces over any `RCLike 𝕜`, the operator modulus `T ↦ T.modulus` is continuous
in operator norm. -/
theorem continuous_modulus_rclike : Continuous (modulus : (E →L[𝕜] F) → E →L[𝕜] E) := by
  let := InnerProductSpace.rclikeToReal 𝕜 E
  let := InnerProductSpace.rclikeToReal 𝕜 F
  let embF : (E →L[𝕜] F) →ₗᵢ[ℝ] (E →L[ℝ] F) := restrictScalarsIsometry 𝕜 E F ℝ ℝ
  let embE : (E →L[𝕜] E) →ₗᵢ[ℝ] (E →L[ℝ] E) := restrictScalarsIsometry 𝕜 E E ℝ ℝ
  rw [embE.isometry.isClosedEmbedding.isEmbedding.continuous_iff]
  have heq : (fun T : E →L[𝕜] F ↦ embE T.modulus) = fun T : E →L[𝕜] F ↦ (embF T).modulus := by
    funext T
    exact restrictScalars_modulus_eq T
  change Continuous (fun T : E →L[𝕜] F ↦ embE T.modulus)
  rw [heq]
  exact (ContinuousLinearMap.continuous_modulus (E := E) (F := F)).comp embF.continuous

end ModulusContinuity

section EssentiallyNormalModulus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma map_modulus_eq_of_map_adjoint_mul_eq {Q : Type*} [CStarAlgebra Q]
    (π : (H →L[ℂ] H) →⋆ₐ[ℂ] Q) {A : H →L[ℂ] H}
    (hnorm : π (A.adjoint * A) = π (A * A.adjoint)) :
    π A.modulus = π A.adjoint.modulus := by
  let _ : PartialOrder Q := CStarAlgebra.spectralOrder Q
  have _ : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing Q
  have hq1 : π A.modulus = CFC.sqrt (π (A.adjoint * A)) := by
    refine (CFC.sqrt_unique ?_ (map_nonneg π A.modulus_nonneg)).symm
    rw [← map_mul, mul_def, A.modulus_comp_modulus, mul_def]
  have hq2 : π A.adjoint.modulus = CFC.sqrt (π (A * A.adjoint)) := by
    refine (CFC.sqrt_unique ?_ (map_nonneg π A.adjoint.modulus_nonneg)).symm
    rw [← map_mul, mul_def, A.adjoint.modulus_comp_modulus, adjoint_adjoint, mul_def]
  rw [hq1, hq2, hnorm]

/-- If `A : H →L[ℂ] H` is essentially normal, then $|A|^m - |A^*|^m$ is compact for every
$m \in \mathbb{N}$. -/
theorem IsEssentiallyNormal.isCompactOperator_modulus_pow_sub_modulus_adjoint_pow
    {A : H →L[ℂ] H} (hA : A.IsEssentiallyNormal) (m : ℕ) :
    IsCompactOperator ⇑(A.modulus ^ m - A.adjoint.modulus ^ m) := by
  let π : (H →L[ℂ] H) →⋆ₐ[ℂ] CalkinAlgebra ℂ H := calkinStarAlgHom H
  have hnorm : π (A.adjoint * A) = π (A * A.adjoint) := by
    have hc : IsStarNormal (calkinMk ℂ H A) :=
      isEssentiallyNormal_iff_isStarNormal_calkinMk.mp hA
    rw [← star_eq_adjoint]
    change calkinStarAlgHom H (Star.star A * A) = calkinStarAlgHom H (A * Star.star A)
    rw [calkinStarAlgHom_apply, calkinStarAlgHom_apply, map_mul, map_mul, ← star_calkinMk]
    exact hc.star_comm_self.eq
  have hmod_eq : π A.modulus = π A.adjoint.modulus :=
    map_modulus_eq_of_map_adjoint_mul_eq π hnorm
  rw [← calkinMk_eq_zero_iff, ← calkinStarAlgHom_apply, map_sub, map_pow, map_pow, hmod_eq,
    sub_self]

end EssentiallyNormalModulus

end PaperLib.ContinuousLinearMap

namespace PaperLib

section CompactRangeSeparable

/-- For any compact linear operator `K : E →L[𝕜] F`, the norm closure of its range is separable
without assuming separability of `E` or `F`. -/
theorem IsCompactOperator.separableSpace_range_topologicalClosure {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {K : E →L[𝕜] F} (hK : IsCompactOperator K) :
    TopologicalSpace.SeparableSpace ↥((LinearMap.range (K : E →ₗ[𝕜] F)).topologicalClosure) := by
  have hballs : ∀ n : ℕ, TopologicalSpace.IsSeparable (K '' Metric.closedBall 0 (n : ℝ)) :=
    fun n ↦ (hK.totallyBounded_image_closedBall (n : ℝ)).isSeparable
  have hrange :
      (LinearMap.range (K : E →ₗ[𝕜] F) : Set F) = ⋃ n : ℕ, K '' Metric.closedBall 0 (n : ℝ) := by
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, ContinuousLinearMap.coe_coe, Set.mem_iUnion,
      Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact ⟨n, x, hn, rfl⟩
    · rintro ⟨n, x, _, rfl⟩
      exact ⟨x, rfl⟩
  have hsep_range : TopologicalSpace.IsSeparable (LinearMap.range (K : E →ₗ[𝕜] F) : Set F) := by
    rw [hrange]
    exact TopologicalSpace.isSeparable_iUnion.mpr hballs
  have hsep_cl :
      TopologicalSpace.IsSeparable
        (((LinearMap.range (K : E →ₗ[𝕜] F)).topologicalClosure : Submodule 𝕜 F) : Set F) := by
    rw [Submodule.topologicalClosure_coe]
    exact hsep_range.closure
  exact hsep_cl.separableSpace

/-- For a compact operator `A : H →L[ℂ] H`, the closed subspace
$\overline{\mathrm{Ran}(A) + \mathrm{Ran}(A^*)}$ is separable. -/
theorem IsCompactOperator.separableSpace_range_sup_adjoint_range_topologicalClosure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsCompactOperator ⇑A) :
    TopologicalSpace.SeparableSpace
      ↥((LinearMap.range (A : H →ₗ[ℂ] H) ⊔
        LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure) := by
  let M₁ := (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure
  let M₂ := (LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure
  have : TopologicalSpace.SeparableSpace ↥M₁ :=
    IsCompactOperator.separableSpace_range_topologicalClosure hA
  have : TopologicalSpace.SeparableSpace ↥M₂ :=
    IsCompactOperator.separableSpace_range_topologicalClosure hA.adjoint
  have hsup_sub :
      ((LinearMap.range (A : H →ₗ[ℂ] H) ⊔
          LinearMap.range (A.adjoint : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) ⊆
        (fun p : ↥M₁ × ↥M₂ ↦ (p.1 : H) + (p.2 : H)) '' Set.univ := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u, Submodule.le_topologicalClosure _ hu⟩,
      ⟨v, Submodule.le_topologicalClosure _ hv⟩), Set.mem_univ _, rfl⟩
  have hsep_univ : TopologicalSpace.IsSeparable (Set.univ : Set (↥M₁ × ↥M₂)) :=
    TopologicalSpace.IsSeparable.of_separableSpace Set.univ
  have hsep_img :
      TopologicalSpace.IsSeparable
        ((fun p : ↥M₁ × ↥M₂ ↦ (p.1 : H) + (p.2 : H)) '' Set.univ) :=
    hsep_univ.image ((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))
  have hsep_sup :
      TopologicalSpace.IsSeparable
        ((LinearMap.range (A : H →ₗ[ℂ] H) ⊔
          LinearMap.range (A.adjoint : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) :=
    hsep_img.mono hsup_sub
  have hsep_cl :
      TopologicalSpace.IsSeparable
        (((LinearMap.range (A : H →ₗ[ℂ] H) ⊔
            LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure :
          Submodule ℂ H) : Set H) := by
    rw [Submodule.topologicalClosure_coe]
    exact hsep_sup.closure
  exact hsep_cl.separableSpace

end CompactRangeSeparable

end PaperLib

namespace PaperLib.InnerProductSpace

open _root_.InnerProductSpace

section StrongConjugationLimits

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- When `C` is a conjugation, taking the Hilbert adjoint commutes with operator conjugation:
`(conjOp C B).adjoint = conjOp C B.adjoint`. -/
@[simp]
theorem IsConjugation.adjoint_conjOp {C : H ≃ₗᵢ⋆[ℂ] H} (hC : IsConjugation C) (B : H →L[ℂ] H) :
    (conjOp C B).adjoint = conjOp C B.adjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (conjOp C B.adjoint) (conjOp C B)).mpr
    fun x y ↦ ?_).symm
  calc
    ⟪conjOp C B.adjoint x, y⟫_ℂ = ⟪C (B.adjoint (C x)), C (C y)⟫_ℂ := by rw [conjOp_apply, hC y]
    _ = ⟪C y, B.adjoint (C x)⟫_ℂ := inner_conjLinearIsometryEquiv C _ _
    _ = ⟪B (C y), C x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right B (C y) (C x)
    _ = ⟪C (C x), C (B (C y))⟫_ℂ := (inner_conjLinearIsometryEquiv C _ _).symm
    _ = ⟪x, conjOp C B y⟫_ℂ := by rw [hC x, conjOp_apply]

private lemma exists_diagonal_subseq {E : Type*} (f : ℕ → ℕ → E)
    [TopologicalSpace E]
    (hstep : ∀ (n : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : E, Tendsto (fun k ↦ f (s (ψ k)) n) atTop (𝓝 L)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, ∃ L : E, Tendsto (fun j ↦ f (φ j) n) atTop (𝓝 L) := by
  have hstep' : ∀ n s, ∃ ψ : ℕ → ℕ, StrictMono s →
      StrictMono ψ ∧ ∃ L : E, Tendsto (fun k ↦ f (s (ψ k)) n) atTop (𝓝 L) := fun n s ↦ by
    by_cases hs : StrictMono s
    · obtain ⟨ψ, hψ, L, hL⟩ := hstep n s hs
      exact ⟨ψ, fun _ ↦ ⟨hψ, L, hL⟩⟩
    · exact ⟨id, fun h ↦ absurd h hs⟩
  choose ψ hψ using hstep'
  let seq : ℕ → ℕ → ℕ := Nat.rec id fun n s ↦ s ∘ ψ n s
  have hseq_mono : ∀ n : ℕ, StrictMono (seq n) := fun n ↦ by
    induction n with
    | zero => exact strictMono_id
    | succ n ih => exact ih.comp (hψ n (seq n) ih).1
  have hseq_sub : ∀ n m : ℕ, n ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq m = seq n ∘ τ := by
    intro n m hnm
    induction hnm with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      exact ⟨τ ∘ ψ m (seq m), hτ_mono.comp (hψ m (seq m) (hseq_mono m)).1, by
        change seq m ∘ ψ m (seq m) = seq n ∘ (τ ∘ ψ m (seq m)); rw [hτ_eq]; rfl⟩
  let φ : ℕ → ℕ := fun j ↦ seq j j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    change seq j j < seq j (ψ j (seq j) (j + 1))
    exact hseq_mono j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      ((hψ j (seq j) (hseq_mono j)).1.id_le (j + 1)))
  refine ⟨φ, hφ_mono, fun n ↦ ?_⟩
  obtain ⟨L, hL⟩ := (hψ n (seq n) (hseq_mono n)).2
  refine ⟨L, tendsto_nhds.mpr fun U hU hLU ↦ ?_⟩
  have hidx : ∀ j, n + 1 ≤ j → ∃ m, j ≤ m ∧ φ j = seq (n + 1) m := fun j hj ↦ by
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hseq_sub (n + 1) j hj
    exact ⟨τ j, hτ_mono.id_le j, congrFun hτ_eq j⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hL U hU hLU)
  refine eventually_atTop.mpr ⟨max N (n + 1), fun j hj ↦ ?_⟩
  obtain ⟨m, hjm, hφj⟩ := hidx j ((le_max_right N (n + 1)).trans hj)
  change f (φ j) n ∈ U
  rw [hφj]
  exact hN m (((le_max_left N (n + 1)).trans hj).trans hjm)

private lemma exists_conjugation_of_strong_limit {M : Submodule ℂ H}
    (hM : IsClosed (M : Set H)) {C : ℕ → H ≃ₗᵢ⋆[ℂ] H} (hC : ∀ n, IsConjugation (C n))
    {φ : ℕ → ℕ}
    (hconv : ∀ x ∈ M, ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y)) :
    ∃ J : ↥M ≃ₗᵢ⋆[ℂ] ↥M, IsConjugation J ∧
      (∀ x : ↥M, Tendsto (fun j ↦ C (φ j) (x : H)) atTop (𝓝 (J x : H))) ∧
      (∀ x : ↥M, Tendsto (fun j ↦ M.orthogonalProjectionOnto (C (φ j) (x : H)))
        atTop (𝓝 (J x))) := by
  classical
  have : CompleteSpace ↥M := hM.completeSpace_coe
  choose Jval hJval_mem hJval_lim using fun x : ↥M ↦ hconv x.1 x.2
  have hJval_add : ∀ x y : ↥M, Jval (x + y) = Jval x + Jval y := fun x y ↦ by
    have h1 := hJval_lim (x + y)
    have h2 : Tendsto (fun j ↦ C (φ j) ((x + y : ↥M) : H)) atTop (𝓝 (Jval x + Jval y)) := by
      have heq :
          (fun j ↦ C (φ j) ((x + y : ↥M) : H)) = fun j ↦ C (φ j) x.1 + C (φ j) y.1 := by
        funext j; simp
      rw [heq]
      exact (hJval_lim x).add (hJval_lim y)
    exact tendsto_nhds_unique h1 h2
  have hJval_smul : ∀ (c : ℂ) (x : ↥M), Jval (c • x) = starRingEnd ℂ c • Jval x := fun c x ↦ by
    have h1 := hJval_lim (c • x)
    have h2 :
        Tendsto (fun j ↦ C (φ j) ((c • x : ↥M) : H)) atTop (𝓝 (starRingEnd ℂ c • Jval x)) := by
      have heq :
          (fun j ↦ C (φ j) ((c • x : ↥M) : H)) =
            fun j ↦ starRingEnd ℂ c • C (φ j) x.1 := by
        funext j; simp [map_smulₛₗ]
      rw [heq]
      exact tendsto_const_nhds.smul (hJval_lim x)
    exact tendsto_nhds_unique h1 h2
  let Jlin : ↥M →ₗ⋆[ℂ] ↥M :=
    { toFun := fun x ↦ ⟨Jval x, hJval_mem x⟩
      map_add' := fun x y ↦ Subtype.ext (hJval_add x y)
      map_smul' := fun c x ↦ Subtype.ext (hJval_smul c x) }
  have hJ_norm : ∀ x : ↥M, ‖Jlin x‖ = ‖x‖ := fun x ↦ by
    change ‖Jval x‖ = ‖x.1‖
    have hnorm := (hJval_lim x).norm
    have hconst : (fun j ↦ ‖C (φ j) x.1‖) = fun _ ↦ ‖x.1‖ := by
      funext j; exact (C (φ j)).norm_map x.1
    rw [hconst] at hnorm
    exact tendsto_nhds_unique hnorm tendsto_const_nhds
  have hJ_inv : Function.Involutive Jlin := fun x ↦ by
    apply Subtype.ext
    change Jval (Jlin x) = x.1
    have hsub :
        Tendsto (fun j ↦ C (φ j) (Jval x) - C (φ j) (C (φ j) x.1)) atTop
          (𝓝 (Jval (Jlin x) - x.1)) := by
      have heq :
          (fun j ↦ C (φ j) (Jval x) - C (φ j) (C (φ j) x.1)) =
            fun j ↦ C (φ j) (Jval x) - x.1 := by
        funext j; rw [hC (φ j) x.1]
      rw [heq]
      exact (hJval_lim (Jlin x)).sub tendsto_const_nhds
    have hnorm0 : Tendsto (fun j ↦ ‖C (φ j) (Jval x) - C (φ j) (C (φ j) x.1)‖) atTop (𝓝 0) := by
      have heq :
          (fun j ↦ ‖C (φ j) (Jval x) - C (φ j) (C (φ j) x.1)‖) =
            fun j ↦ ‖Jval x - C (φ j) x.1‖ := by
        funext j; rw [← map_sub, (C (φ j)).norm_map]
      rw [heq]
      simpa using ((tendsto_const_nhds (x := Jval x)).sub (hJval_lim x)).norm
    have hlim_norm : ‖Jval (Jlin x) - x.1‖ = 0 :=
      tendsto_nhds_unique hsub.norm hnorm0
    exact sub_eq_zero.mp (norm_eq_zero.mp hlim_norm)
  let J := conjugationOfInvolutiveIsometry Jlin hJ_inv hJ_norm
  refine ⟨J, isConjugation_conjugationOfInvolutiveIsometry Jlin hJ_inv hJ_norm, hJval_lim,
    fun x ↦ ?_⟩
  have hproj :
      Tendsto (fun j ↦ M.orthogonalProjectionOnto (C (φ j) (x : H))) atTop
        (𝓝 (M.orthogonalProjectionOnto (J x : H))) :=
    M.orthogonalProjectionOnto.continuous.continuousAt.tendsto.comp (hJval_lim x)
  rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hproj

/-- **Guo--Ji--Zhu (2015, Corollary 7.2), strong convergence version**: if `A : H →L[ℂ] H` is a
compact operator and `C : ℕ → H ≃ₗᵢ⋆[ℂ] H` is a sequence of conjugations satisfying
$\|C_n A C_n + A^*\| \to 0$, then for
$M = \overline{\mathrm{Ran}(A) + \mathrm{Ran}(A^*)}$
there exist a subsequence `φ` and a conjugation `J` on `M` such that `C (φ j) x → J x` and
$P_M C_{\varphi(j)} x \to J x$ strongly for every $x \in M$. -/
theorem exists_subseq_tendsto_isConjugation_of_compact_conjOp_add_adjoint
    {A : H →L[ℂ] H} (hA : IsCompactOperator ⇑A)
    {C : ℕ → H ≃ₗᵢ⋆[ℂ] H} (hC : ∀ n, IsConjugation (C n))
    (hlim : Tendsto (fun n ↦ conjOp (C n) A + A.adjoint) atTop (𝓝 0)) :
    let M : Submodule ℂ H :=
      (LinearMap.range (A : H →ₗ[ℂ] H) ⊔ LinearMap.range (A.adjoint : H →ₗ[ℂ] H)).topologicalClosure
    ∃ (φ : ℕ → ℕ) (J : ↥M ≃ₗᵢ⋆[ℂ] ↥M), StrictMono φ ∧ IsConjugation J ∧
      (∀ x : ↥M, Tendsto (fun j ↦ C (φ j) (x : H)) atTop (𝓝 (J x : H))) ∧
      (∀ x : ↥M, Tendsto (fun j ↦ M.orthogonalProjectionOnto (C (φ j) (x : H)))
        atTop (𝓝 (J x))) := by
  intro M
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace ↥M := hM_closed.completeSpace_coe
  have : TopologicalSpace.SeparableSpace ↥M :=
    PaperLib.IsCompactOperator.separableSpace_range_sup_adjoint_range_topologicalClosure hA
  let M₀ : Submodule ℂ H :=
    LinearMap.range (A : H →ₗ[ℂ] H) ⊔ LinearMap.range (A.adjoint : H →ₗ[ℂ] H)
  have hlim_adj : Tendsto (fun n ↦ conjOp (C n) A.adjoint + A) atTop (𝓝 0) := by
    have hcomp := ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hlim
    have h0 : ContinuousLinearMap.adjoint (0 : H →L[ℂ] H) = 0 := map_zero _
    rw [h0] at hcomp
    refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
    change ContinuousLinearMap.adjoint (conjOp (C n) A + A.adjoint) = conjOp (C n) A.adjoint + A
    rw [map_add, IsConjugation.adjoint_conjOp (hC n), ContinuousLinearMap.adjoint_adjoint]
  have hcompact_vec : ∀ (y : H), y ∈ M₀ → ∀ (s : ℕ → ℕ), StrictMono s →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L : H, L ∈ M ∧
        Tendsto (fun k ↦ C (s (ψ k)) y) atTop (𝓝 L) := by
    intro y hy s hs
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hy
    have hu_bdd : ∀ k : ℕ, ‖C (s k) u‖ ≤ ‖u‖ := fun k ↦ ((C (s k)).norm_map u).le
    obtain ⟨L₁, ψ₁, hψ₁, hL₁⟩ := hA.adjoint.exists_subseq_tendsto hu_bdd
    have hv_bdd : ∀ k : ℕ, ‖C (s (ψ₁ k)) v‖ ≤ ‖v‖ := fun k ↦ ((C (s (ψ₁ k))).norm_map v).le
    obtain ⟨L₂, ψ₂, hψ₂, hL₂⟩ := hA.exists_subseq_tendsto hv_bdd
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, -(L₁ + L₂), ?_, ?_⟩
    · refine M.neg_mem (M.add_mem ?_ ?_)
      · have hmem : ∀ k : ℕ, A.adjoint (C (s (ψ₁ k)) u) ∈ M := fun k ↦
          Submodule.le_topologicalClosure _ (Submodule.mem_sup_right ⟨C (s (ψ₁ k)) u, rfl⟩)
        exact hM_closed.mem_of_tendsto hL₁ (Eventually.of_forall hmem)
      · have hmem : ∀ k : ℕ, A (C (s (ψ₁ (ψ₂ k))) v) ∈ M := fun k ↦
          Submodule.le_topologicalClosure _ (Submodule.mem_sup_left ⟨C (s (ψ₁ (ψ₂ k))) v, rfl⟩)
        exact hM_closed.mem_of_tendsto hL₂ (Eventually.of_forall hmem)
    · have hid : ∀ k : ℕ, C (s (ψ₁ (ψ₂ k))) (A u + A.adjoint v) =
          ((conjOp (C (s (ψ₁ (ψ₂ k)))) A + A.adjoint) (C (s (ψ₁ (ψ₂ k))) u) +
            (conjOp (C (s (ψ₁ (ψ₂ k)))) A.adjoint + A) (C (s (ψ₁ (ψ₂ k))) v)) -
          (A.adjoint (C (s (ψ₁ (ψ₂ k))) u) + A (C (s (ψ₁ (ψ₂ k))) v)) := by
        intro k
        simp only [map_add, add_apply, conjOp_apply,
          hC (s (ψ₁ (ψ₂ k))) u, hC (s (ψ₁ (ψ₂ k))) v]
        abel
      have ht1 : Tendsto (fun k ↦
          (conjOp (C (s (ψ₁ (ψ₂ k)))) A + A.adjoint) (C (s (ψ₁ (ψ₂ k))) u)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim_sub := hlim.comp (hs.tendsto_atTop.comp (hψ₁.comp hψ₂).tendsto_atTop)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using hlim_sub.norm.mul_const ‖u‖)
        calc
          ‖(conjOp (C (s (ψ₁ (ψ₂ k)))) A + A.adjoint) (C (s (ψ₁ (ψ₂ k))) u)‖
              ≤ ‖conjOp (C (s (ψ₁ (ψ₂ k)))) A + A.adjoint‖ * ‖C (s (ψ₁ (ψ₂ k))) u‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ = ‖conjOp (C (s (ψ₁ (ψ₂ k)))) A + A.adjoint‖ * ‖u‖ := by rw [(C _).norm_map]
      have ht2 : Tendsto (fun k ↦
          (conjOp (C (s (ψ₁ (ψ₂ k)))) A.adjoint + A) (C (s (ψ₁ (ψ₂ k))) v)) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hlim_sub := hlim_adj.comp (hs.tendsto_atTop.comp (hψ₁.comp hψ₂).tendsto_atTop)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using hlim_sub.norm.mul_const ‖v‖)
        calc
          ‖(conjOp (C (s (ψ₁ (ψ₂ k)))) A.adjoint + A) (C (s (ψ₁ (ψ₂ k))) v)‖
              ≤ ‖conjOp (C (s (ψ₁ (ψ₂ k)))) A.adjoint + A‖ * ‖C (s (ψ₁ (ψ₂ k))) v‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ = ‖conjOp (C (s (ψ₁ (ψ₂ k)))) A.adjoint + A‖ * ‖v‖ := by rw [(C _).norm_map]
      have ht3 : Tendsto (fun k ↦ A.adjoint (C (s (ψ₁ (ψ₂ k))) u)) atTop (𝓝 L₁) :=
        hL₁.comp hψ₂.tendsto_atTop
      have hres := ((ht1.add ht2).sub (ht3.add hL₂))
      rw [add_zero, zero_sub] at hres
      exact hres.congr fun k ↦ (hid k).symm
  let M₀sub : Set ↥M := {x : ↥M | (x : H) ∈ M₀}
  have hM₀_dense : Dense M₀sub := by
    intro ⟨x, hx⟩
    have hx' : x ∈ closure (M₀ : Set H) := by
      change x ∈ (M : Set H) at hx
      rw [Submodule.topologicalClosure_coe] at hx
      exact hx
    rw [Metric.mem_closure_iff] at hx' ⊢
    intro ε hε
    obtain ⟨y, hyM₀, hxy⟩ := hx' ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hyM₀⟩, hyM₀, hxy⟩
  have : TopologicalSpace.SeparableSpace M₀sub := inferInstance
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := TopologicalSpace.exists_countable_dense M₀sub
  let D : Set ↥M := Subtype.val '' D₀
  have hD_cnt : D.Countable := hD₀_cnt.image _
  have hDM₀ : D ⊆ M₀sub := by rintro _ ⟨z, _, rfl⟩; exact z.2
  have hD_dense : Dense D := by
    refine Metric.dense_iff.mpr fun ⟨x, hx⟩ ε hε ↦ ?_
    obtain ⟨y, hyM₀, hxy⟩ := Metric.mem_closure_iff.mp (hM₀_dense ⟨x, hx⟩) (ε / 2) (by positivity)
    obtain ⟨z, hzD₀, hyz⟩ :=
      Metric.mem_closure_iff.mp (hD₀_dense ⟨y, hyM₀⟩) (ε / 2) (by positivity)
    refine ⟨z.1, Metric.mem_ball.mpr ?_, ⟨z, hzD₀, rfl⟩⟩
    calc
      dist z.1 ⟨x, hx⟩ ≤ dist (z : ↥M) y + dist y ⟨x, hx⟩ := dist_triangle _ _ _
      _ = dist ⟨y, hyM₀⟩ z + dist ⟨x, hx⟩ y := by
          rw [dist_comm (z : ↥M) y, dist_comm y ⟨x, hx⟩]; rfl
      _ < ε / 2 + ε / 2 := add_lt_add hyz hxy
      _ = ε := add_halves ε
  have hD_ne : D.Nonempty := by
    by_contra hDe
    rw [Set.not_nonempty_iff_eq_empty] at hDe
    have hD_cl := hD_dense.closure_eq
    rw [hDe, closure_empty] at hD_cl
    have h0 : (0 : ↥M) ∈ (Set.univ : Set ↥M) := Set.mem_univ 0
    rw [← hD_cl] at h0
    exact h0
  obtain ⟨d, hd⟩ := hD_cnt.exists_eq_range hD_ne
  have hd_mem : ∀ k : ℕ, (d k : H) ∈ M₀ := fun k ↦ hDM₀ (hd ▸ Set.mem_range_self k)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_diagonal_subseq (fun n k ↦ C n (d k : H)) fun k s hs ↦ by
    obtain ⟨ψ, hψ, L, -, hL⟩ := hcompact_vec (d k : H) (hd_mem k) s hs
    exact ⟨ψ, hψ, L, hL⟩
  have hconv_M : ∀ x ∈ M, ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y) := by
    intro x hx
    have hcauchy : CauchySeq (fun j ↦ C (φ j) x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨x, hx⟩) (ε / 3) (by positivity)
      obtain ⟨k, hk⟩ : ∃ k, d k = y := by
        have hy_range : y ∈ Set.range d := by rwa [← hd]
        exact hy_range
      obtain ⟨L, hL⟩ := hφ_lim k
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc
        dist (C (φ m) x) (C (φ n) x)
            ≤ dist (C (φ m) x) (C (φ m) (d k : H)) +
                dist (C (φ m) (d k : H)) (C (φ n) (d k : H)) +
                dist (C (φ n) (d k : H)) (C (φ n) x) := dist_triangle4 _ _ _ _
        _ = dist x (d k : H) + dist (C (φ m) (d k : H)) (C (φ n) (d k : H)) +
              dist (d k : H) x := by
            simp only [dist_eq_norm, ← map_sub, (C _).norm_map]
        _ < ε / 3 + ε / 3 + ε / 3 := by
            have h1 : dist x (d k : H) < ε / 3 := by simpa [hk, dist_eq_norm] using hxy
            have h2 : dist (C (φ m) (d k : H)) (C (φ n) (d k : H)) < ε / 3 := hN m hm n hn
            have h3 : dist (d k : H) x < ε / 3 := by rwa [dist_comm]
            linarith
        _ = ε := by ring
    have hL_mem : ∀ k : ℕ, ∃ L : H, L ∈ M ∧ Tendsto (fun j ↦ C (φ j) (d k : H)) atTop (𝓝 L) := by
      intro k
      obtain ⟨L, hL⟩ := hφ_lim k
      obtain ⟨ψ, hψ, L', hL'M, hL'⟩ := hcompact_vec (d k : H) (hd_mem k) φ hφ_mono
      have hLL' : L = L' := tendsto_nhds_unique (hL.comp hψ.tendsto_atTop) hL'
      exact ⟨L, hLL' ▸ hL'M, hL⟩
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, ?_, hy⟩
    change y ∈ (M : Set H)
    rw [← hM_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzD, hxz⟩ := Metric.mem_closure_iff.mp (hD_dense ⟨x, hx⟩) (ε / 3) (by positivity)
    obtain ⟨k, hk⟩ : ∃ k, d k = z := by
      have hz_range : z ∈ Set.range d := by rwa [← hd]
      exact hz_range
    obtain ⟨L, hLM, hL⟩ := hL_mem k
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
    let j := max N₁ N₂
    refine ⟨L, hLM, ?_⟩
    calc
      dist y L ≤ dist y (C (φ j) x) + dist (C (φ j) x) (C (φ j) (d k : H)) +
          dist (C (φ j) (d k : H)) L := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h1 : dist y (C (φ j) x) < ε / 3 := by
            rw [dist_comm]; exact hN₁ j (le_max_left _ _)
          have h2 : dist (C (φ j) x) (C (φ j) (d k : H)) < ε / 3 := by
            rw [dist_eq_norm, ← map_sub, (C (φ j)).norm_map, ← dist_eq_norm]
            simpa [hk, dist_eq_norm] using hxz
          have h3 : dist (C (φ j) (d k : H)) L < ε / 3 := hN₂ j (le_max_right _ _)
          linarith
      _ = ε := by ring
  obtain ⟨J, hJ, hJC, hJPC⟩ := exists_conjugation_of_strong_limit hM_closed hC hconv_M
  exact ⟨φ, J, hφ_mono, hJ, hJC, hJPC⟩

/-- **Countable-family Guo--Ji--Zhu diagonalization**: given a sequence `A : ℕ → H →L[ℂ] H` of
compact operators and conjugations `C : ℕ → H ≃ₗᵢ⋆[ℂ] H` satisfying
$\|C_n A_m C_n + A_m^*\| \to 0$ for each $m$, there exist a single subsequence `φ` and a
conjugation `J` on $M = \overline{\sum_m (\mathrm{Ran}(A_m) + \mathrm{Ran}(A_m^*))}$
such that `C (φ j) x → J x` strongly for every $x \in M$. -/
theorem exists_subseq_tendsto_isConjugation_of_compact_seq
    {A : ℕ → H →L[ℂ] H} (hA : ∀ m, IsCompactOperator ⇑(A m))
    {C : ℕ → H ≃ₗᵢ⋆[ℂ] H} (hC : ∀ n, IsConjugation (C n))
    (hlim : ∀ m, Tendsto (fun n ↦ conjOp (C n) (A m) + (A m).adjoint) atTop (𝓝 0)) :
    let M : Submodule ℂ H :=
      (⨆ m : ℕ, (LinearMap.range ((A m) : H →ₗ[ℂ] H) ⊔
        LinearMap.range ((A m).adjoint : H →ₗ[ℂ] H))).topologicalClosure
    ∃ (φ : ℕ → ℕ) (J : ↥M ≃ₗᵢ⋆[ℂ] ↥M), StrictMono φ ∧ IsConjugation J ∧
      ∀ x : ↥M, Tendsto (fun j ↦ C (φ j) (x : H)) atTop (𝓝 (J x : H)) := by
  intro M
  let M_loc (m : ℕ) : Submodule ℂ H :=
    (LinearMap.range ((A m) : H →ₗ[ℂ] H) ⊔
      LinearMap.range ((A m).adjoint : H →ₗ[ℂ] H)).topologicalClosure
  have hM_closed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace ↥M := hM_closed.completeSpace_coe
  have hloc_le : ∀ m : ℕ, M_loc m ≤ M := fun m ↦
    Submodule.topologicalClosure_mono
      (le_iSup (fun m ↦ LinearMap.range ((A m) : H →ₗ[ℂ] H) ⊔
        LinearMap.range ((A m).adjoint : H →ₗ[ℂ] H)) m)
  have hstep : ∀ (m : ℕ) (s : ℕ → ℕ), StrictMono s →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ∀ x ∈ M_loc m, ∃ y : H, y ∈ M_loc m ∧ Tendsto (fun k ↦ C (s (ψ k)) x) atTop (𝓝 y) := by
    intro m s hs
    let Csub : ℕ → H ≃ₗᵢ⋆[ℂ] H := fun k ↦ C (s k)
    have hCsub : ∀ k, IsConjugation (Csub k) := fun k ↦ hC (s k)
    have hlimsub : Tendsto (fun k ↦ conjOp (Csub k) (A m) + (A m).adjoint) atTop (𝓝 0) :=
      (hlim m).comp hs.tendsto_atTop
    obtain ⟨ψ, Jm, hψ, _, hJm, -⟩ :=
      exists_subseq_tendsto_isConjugation_of_compact_conjOp_add_adjoint (hA m) hCsub hlimsub
    exact ⟨ψ, hψ, fun x hx ↦ ⟨(Jm ⟨x, hx⟩ : H), (Jm ⟨x, hx⟩).2, hJm ⟨x, hx⟩⟩⟩
  have hstep' : ∀ m s, ∃ ψ : ℕ → ℕ, StrictMono s →
      StrictMono ψ ∧
        ∀ x ∈ M_loc m, ∃ y : H, y ∈ M_loc m ∧ Tendsto (fun k ↦ C (s (ψ k)) x) atTop (𝓝 y) := by
    intro m s
    by_cases hs : StrictMono s
    · obtain ⟨ψ, hψ, hconv⟩ := hstep m s hs
      exact ⟨ψ, fun _ ↦ ⟨hψ, hconv⟩⟩
    · exact ⟨id, fun h ↦ absurd h hs⟩
  choose ψ hψ using hstep'
  let seq : ℕ → ℕ → ℕ := Nat.rec id fun m s ↦ s ∘ ψ m s
  have hseq_mono : ∀ m : ℕ, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hψ m (seq m) ih).1
  have hseq_sub : ∀ m n : ℕ, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ seq n = seq m ∘ τ := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step n _ ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      exact ⟨τ ∘ ψ n (seq n), hτ_mono.comp (hψ n (seq n) (hseq_mono n)).1, by
        change seq n ∘ ψ n (seq n) = seq m ∘ (τ ∘ ψ n (seq n)); rw [hτ_eq]; rfl⟩
  let φ : ℕ → ℕ := fun j ↦ seq j j
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    change seq j j < seq j (ψ j (seq j) (j + 1))
    exact hseq_mono j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      ((hψ j (seq j) (hseq_mono j)).1.id_le (j + 1)))
  have hconv_loc : ∀ (m : ℕ) (x : H), x ∈ M_loc m →
      ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y) := by
    intro m x hx
    obtain ⟨y, hy_loc, hy_lim⟩ := (hψ m (seq m) (hseq_mono m)).2 x hx
    refine ⟨y, hloc_le m hy_loc, tendsto_nhds.mpr fun U hU hyU ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_nhds.mp hy_lim U hU hyU)
    refine eventually_atTop.mpr ⟨max N (m + 1), fun j hj ↦ ?_⟩
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hseq_sub (m + 1) j ((le_max_right N (m + 1)).trans hj)
    have hjm : j ≤ τ j := hτ_mono.id_le j
    have hφj : φ j = seq (m + 1) (τ j) := congrFun hτ_eq j
    change C (φ j) x ∈ U
    rw [hφj]
    exact hN (τ j) (((le_max_left N (m + 1)).trans hj).trans hjm)
  let M₀ : Submodule ℂ H :=
    ⨆ m : ℕ, (LinearMap.range ((A m) : H →ₗ[ℂ] H) ⊔
      LinearMap.range ((A m).adjoint : H →ₗ[ℂ] H))
  let S_conv : Submodule ℂ H :=
    { carrier := {x : H | ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y)}
      add_mem' := by
        rintro u v ⟨y₁, hy₁M, hy₁⟩ ⟨y₂, hy₂M, hy₂⟩
        refine ⟨y₁ + y₂, M.add_mem hy₁M hy₂M, ?_⟩
        simpa using hy₁.add hy₂
      zero_mem' := ⟨0, M.zero_mem, by simp⟩
      smul_mem' := by
        rintro c x ⟨y, hyM, hy⟩
        refine ⟨starRingEnd ℂ c • y, M.smul_mem _ hyM, ?_⟩
        simpa [map_smulₛₗ] using tendsto_const_nhds.smul hy }
  have hM₀_le_S : M₀ ≤ S_conv := iSup_le fun m x hx ↦
    hconv_loc m x (Submodule.le_topologicalClosure _ hx)
  have hconv_sup : ∀ x ∈ M₀, ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y) :=
    fun x hx ↦ hM₀_le_S hx
  have hconv_M : ∀ x ∈ M, ∃ y : H, y ∈ M ∧ Tendsto (fun j ↦ C (φ j) x) atTop (𝓝 y) := by
    intro x hx
    have hx_cl : x ∈ closure (M₀ : Set H) := by
      change x ∈ (M : Set H) at hx
      rwa [Submodule.topologicalClosure_coe] at hx
    have hcauchy : CauchySeq (fun j ↦ C (φ j) x) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨z, hzM₀, hxz⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 3) (by positivity)
      obtain ⟨L, -, hL⟩ := hconv_sup z hzM₀
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      calc
        dist (C (φ m) x) (C (φ n) x)
            ≤ dist (C (φ m) x) (C (φ m) z) + dist (C (φ m) z) (C (φ n) z) +
                dist (C (φ n) z) (C (φ n) x) := dist_triangle4 _ _ _ _
        _ = dist x z + dist (C (φ m) z) (C (φ n) z) + dist z x := by
            simp only [dist_eq_norm, ← map_sub, (C _).norm_map]
        _ < ε / 3 + ε / 3 + ε / 3 := by
            have h1 : dist x z < ε / 3 := hxz
            have h2 : dist (C (φ m) z) (C (φ n) z) < ε / 3 := hN m hm n hn
            have h3 : dist z x < ε / 3 := by rwa [dist_comm]
            linarith
        _ = ε := by ring
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, ?_, hy⟩
    change y ∈ (M : Set H)
    rw [← hM_closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hzM₀, hxz⟩ := Metric.mem_closure_iff.mp hx_cl (ε / 3) (by positivity)
    obtain ⟨L, hLM, hL⟩ := hconv_sup z hzM₀
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
    let j := max N₁ N₂
    refine ⟨L, hLM, ?_⟩
    calc
      dist y L ≤ dist y (C (φ j) x) + dist (C (φ j) x) (C (φ j) z) +
          dist (C (φ j) z) L := dist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          have h1 : dist y (C (φ j) x) < ε / 3 := by rw [dist_comm]; exact hN₁ j (le_max_left _ _)
          have h2 : dist (C (φ j) x) (C (φ j) z) < ε / 3 := by
            rw [dist_eq_norm, ← map_sub, (C (φ j)).norm_map, ← dist_eq_norm]; exact hxz
          have h3 : dist (C (φ j) z) L < ε / 3 := hN₂ j (le_max_right _ _)
          linarith
      _ = ε := by ring
  obtain ⟨J, hJ, hJC, -⟩ := exists_conjugation_of_strong_limit hM_closed hC hconv_M
  exact ⟨φ, J, hφ_mono, hJ, hJC⟩

end StrongConjugationLimits

end PaperLib.InnerProductSpace
