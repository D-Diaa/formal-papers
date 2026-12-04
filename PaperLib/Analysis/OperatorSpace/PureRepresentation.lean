/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorSpace.ArvesonPurity
public import PaperLib.Analysis.OperatorTheory.OperatorTransform.Uhlhorn
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt

import Mathlib.Topology.ContinuousMap.Ideals
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Irreducible Representations and Pure CP Maps on `C(X, ℂ)` and `M_n(ℂ)`

This module characterizes irreducible representations and pure completely positive maps on
commutative unital C⋆-algebras and finite-dimensional matrix algebras:

1. **Commutative C⋆-algebras**: every irreducible representation acts on a 1-dimensional Hilbert
   space via a character (`StarAlgHom.exists_characterSpace_of_isIrreducible_comm`).
2. **Continuous function algebras `C(X, ℂ)`**: pure CP maps `C(X, ℂ) →CP B(H)` are precisely the
   point-evaluation rank-one compressions `g ↦ g x • (w† ∘L w) = α g x • Q`
   (`ContinuousLinearMap.exists_rankOneProjection_of_adjoint_comp_self`,
   `ContinuousMap.exists_eval_compression_of_isPure_cp`,
   `ContinuousMap.isPure_eval_compression_cp`).
3. **Matrix algebras `CStarMatrix (Fin n) (Fin n) ℂ`**: every irreducible representation (`n ≠ 0`)
   is unitarily equivalent to `CStarMatrix.euclideanRep n`
   (`CStarMatrix.exists_unitary_intertwiner_of_isIrreducible`), and pure CP maps are precisely the
   single-Kraus compressions `x ↦ w† ∘L euclideanRep n x ∘L w`
   (`CStarMatrix.exists_compression_of_isPure`, `CStarMatrix.isPure_compression_euclideanRep`).
4. **Base-case and sharpness witnesses**.

## Main declarations

- `StarAlgHom.exists_characterSpace_of_isIrreducible_comm`.
- `ContinuousLinearMap.exists_rankOneProjection_of_adjoint_comp_self`,
  `ContinuousMap.exists_eval_compression_of_isPure_cp`,
  `ContinuousMap.evalScalarStarAlgHom`, `ContinuousMap.isPure_eval_compression_cp`.
- `CStarMatrix.euclideanRep`, `CStarMatrix.euclideanRepEquiv`,
  `CStarMatrix.exists_unitary_intertwiner_of_isIrreducible`,
  `CStarMatrix.exists_compression_of_isPure`, `CStarMatrix.isPure_compression_euclideanRep`.
- `CompletelyPositiveMap.isPure_id_cstarMatrix_fin_two`,
  `CompletelyPositiveMap.not_isPure_add_diag_cstarMatrix_fin_two`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix Topology

/-! ### 1. Irreducible Representations and Pure CP Maps on Commutative C⋆-Algebras -/

section CommutativeIrrep
variable {A K : Type*} [CommCStarAlgebra A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Every irreducible unital `⋆`-representation of a commutative C⋆-algebra acts on a
one-dimensional Hilbert space via a character `χ : characterSpace ℂ A`. -/
theorem StarAlgHom.exists_characterSpace_of_isIrreducible_comm (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (hπ : π.IsIrreducible) :
    Module.finrank ℂ K = 1 ∧ ∃ χ : WeakDual.characterSpace ℂ A,
      ∀ a : A, π a = χ a • (1 : K →L[ℂ] K) := by
  have hcomm_bot : π.toNonUnitalStarAlgHom.commutant = ⊥ :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp hπ).2
  have hscal : ∀ a : A, ∃ c : ℂ, π a = c • (1 : K →L[ℂ] K) := fun a ↦ by
    have hmem : π a ∈ π.toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro b
      change π a * π b = π b * π a; rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm_bot, VonNeumannAlgebra.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  have hnt : Nontrivial K :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot).mp
      hπ).1
  obtain ⟨ξ₀, hξ₀⟩ := exists_ne (0 : K)
  let L : Submodule ℂ K := Submodule.span ℂ {ξ₀}
  have hL_closed : IsClosed (L : Set K) := L.isClosed_of_finiteDimensional
  have hL_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace L := fun a η hη ↦ by
    obtain ⟨c, hc⟩ := hscal a
    change π a η ∈ L
    rw [hc, smul_apply, one_apply_eq_self]
    exact L.smul_mem c hη
  have hL_ne : L ≠ ⊥ := fun hbot ↦
    hξ₀ ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton ξ₀)))
  have hL_top : L = ⊤ := (hπ.2 L hL_closed hL_inv).resolve_left hL_ne
  have hfin1 : Module.finrank ℂ K = 1 := by
    rw [← finrank_top ℂ K, ← hL_top]; exact finrank_span_singleton hξ₀
  let u : K := ((‖ξ₀‖⁻¹ : ℝ) : ℂ) • ξ₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ₀)]
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  have hval (a : A) : π a = ⟪u, π a u⟫_ℂ • (1 : K →L[ℂ] K) := by
    obtain ⟨c, hc⟩ := hscal a
    have hc_eq : ⟪u, π a u⟫_ℂ = c := by
      rw [hc, smul_apply, one_apply_eq_self, inner_smul_right, hu_inner, mul_one]
    rw [hc_eq, hc]
  let χAlg : A →ₐ[ℂ] ℂ :=
    { toFun := fun a ↦ ⟪u, π a u⟫_ℂ
      map_one' := by rw [map_one, one_apply_eq_self, hu_inner]
      map_mul' := fun a b ↦ by
        obtain ⟨ca, hca⟩ := hscal a; obtain ⟨cb, hcb⟩ := hscal b
        have ha : ⟪u, π a u⟫_ℂ = ca := by
          rw [hca, smul_apply, one_apply_eq_self, inner_smul_right, hu_inner, mul_one]
        have hb : ⟪u, π b u⟫_ℂ = cb := by
          rw [hcb, smul_apply, one_apply_eq_self, inner_smul_right, hu_inner, mul_one]
        rw [ha, hb, map_mul, hca, hcb]
        change ⟪u, (ca • (1 : K →L[ℂ] K)) ((cb • (1 : K →L[ℂ] K)) u)⟫_ℂ = ca * cb
        rw [_root_.smul_apply, one_apply_eq_self, _root_.smul_apply, one_apply_eq_self,
          inner_smul_right, inner_smul_right, hu_inner, mul_one]
      map_zero' := by simp
      map_add' := fun a b ↦ by rw [map_add, add_apply, inner_add_right]
      commutes' := fun c ↦ by
        have hc : π (algebraMap ℂ A c) = c • (1 : K →L[ℂ] K) := by
          rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
        change ⟪u, π (algebraMap ℂ A c) u⟫_ℂ = c
        rw [hc, _root_.smul_apply, one_apply_eq_self, inner_smul_right, hu_inner, mul_one] }
  exact ⟨hfin1, WeakDual.CharacterSpace.equivAlgHom.symm χAlg, fun a ↦ hval a⟩

end CommutativeIrrep

section RankOneContinuousMap

/-- Every operator `w† ∘L w` for `w : H →L[ℂ] ℂ` (on nontrivial `H`) factors as `α • Q` with
`0 ≤ α` and `PaperLib.ContinuousLinearMap.IsRankOneProjection Q`. -/
theorem ContinuousLinearMap.exists_rankOneProjection_of_adjoint_comp_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (w : H →L[ℂ] ℂ) :
    ∃ (α : ℝ) (Q : H →L[ℂ] H), 0 ≤ α ∧ PaperLib.ContinuousLinearMap.IsRankOneProjection Q ∧
      w.adjoint.comp w = (α : ℂ) • Q := by
  let v : H := w.adjoint 1
  have hw_eq (ξ : H) : w ξ = ⟪v, ξ⟫_ℂ := by
    simpa [v] using (ContinuousLinearMap.adjoint_inner_left w ξ (1 : ℂ)).symm
  have hcomp_eq (ξ : H) : (w.adjoint.comp w) ξ = w ξ • v := by
    change w.adjoint (w ξ) = w ξ • v
    nth_rw 1 [← mul_one (w ξ), ← smul_eq_mul]
    rw [map_smul]
  by_cases hv0 : v = 0
  · obtain ⟨y, hy⟩ := exists_ne (0 : H)
    let e : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    refine ⟨0, InnerProductSpace.rankOne ℂ e e, le_rfl,
      PaperLib.ContinuousLinearMap.isRankOneProjection_rankOne_self he_norm, ?_⟩
    ext ξ; simp [hcomp_eq ξ, hv0]
  · let α : ℝ := ‖v‖ ^ 2
    let e : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
    refine ⟨α, InnerProductSpace.rankOne ℂ e e, sq_nonneg _,
      PaperLib.ContinuousLinearMap.isRankOneProjection_rankOne_self he_norm, ?_⟩
    ext ξ
    rw [hcomp_eq ξ, hw_eq ξ, smul_apply, InnerProductSpace.rankOne_apply]
    simp only [e, inner_smul_left, Complex.conj_ofReal, smul_smul]
    have hnorm_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0)
    have hmul : (α : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ⟪v, ξ⟫_ℂ * ((‖v‖⁻¹ : ℝ) : ℂ)) = ⟪v, ξ⟫_ℂ := by
      dsimp only [α]; push_cast; field_simp [hnorm_ne]
    rw [hmul]

/-- **Pure CP maps on `C(X, ℂ)`**: for compact Hausdorff nonempty `X` and any pure CP map
`Φ : C(X, ℂ) →CP (H →L[ℂ] H)`, there exist `x : X` and `w : H →L[ℂ] ℂ` such that
`Φ g = g x • (w.adjoint.comp w)` for all `g : C(X, ℂ)`. -/
theorem ContinuousMap.exists_eval_compression_of_isPure_cp {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Φ : C(X, ℂ) →CP (H →L[ℂ] H)} (hΦ : Φ.IsPure) :
    ∃ (x : X) (w : H →L[ℂ] ℂ), ∀ g : C(X, ℂ), Φ g = g x • (w.adjoint.comp w) := by
  by_cases h0 : Φ.toLinearMap = 0
  · refine ⟨Classical.arbitrary X, 0, fun g ↦ ?_⟩
    have hg : Φ g = 0 := LinearMap.congr_fun h0 g
    simp [hg]
  have hirr : Φ.stinespringRep.IsIrreducible :=
    (CompletelyPositiveMap.isPure_iff_isIrreducible_stinespringRep h0).mp hΦ
  obtain ⟨hfin1, χ, hχ⟩ := StarAlgHom.exists_characterSpace_of_isIrreducible_comm
    Φ.stinespringRep hirr
  let x : X := (WeakDual.CharacterSpace.homeoEval X ℂ).symm χ
  have hx_eq (g : C(X, ℂ)) : χ g = g x := by
    have h := congrArg (fun φ : WeakDual.characterSpace ℂ C(X, ℂ) ↦ φ g)
      ((WeakDual.CharacterSpace.homeoEval X ℂ).apply_symm_apply χ)
    exact h.symm
  have hnt : Nontrivial Φ.StinespringSpace := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    apply h0; ext g ξ
    change Φ g ξ = (0 : C(X, ℂ) →ₗ[ℂ] (H →L[ℂ] H)) g ξ
    rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp g]
    have hzero : Φ.stinespringRep g (Φ.stinespringOp ξ) = 0 := Subsingleton.elim _ 0
    simp only [ContinuousLinearMap.comp_apply, hzero, map_zero]; rfl
  obtain ⟨η₀, hη₀⟩ := exists_ne (0 : Φ.StinespringSpace)
  let u : Φ.StinespringSpace := ((‖η₀‖⁻¹ : ℝ) : ℂ) • η₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη₀)]
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu_norm]; norm_num
  have _ : FiniteDimensional ℂ Φ.StinespringSpace :=
    Module.finite_of_finrank_pos (hfin1 ▸ Nat.zero_lt_one)
  have hspan_top : Submodule.span ℂ {u} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)), hfin1]
  have hu_decomp (η : Φ.StinespringSpace) : η = ⟪u, η⟫_ℂ • u := by
    have hmem : η ∈ Submodule.span ℂ {u} := hspan_top ▸ Submodule.mem_top
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    rw [inner_smul_right, hu_inner, mul_one]
  let w : H →L[ℂ] ℂ := (LinearMap.mkContinuous
    { toFun := fun η ↦ ⟪u, η⟫_ℂ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun c _ ↦ inner_smul_right _ _ _ } 1 fun η ↦ by
    simpa [one_mul, hu_norm] using norm_inner_le_norm u η).comp Φ.stinespringOp
  have hw_apply (ξ : H) : w ξ = ⟪u, Φ.stinespringOp ξ⟫_ℂ := rfl
  have hw_adj (c : ℂ) : w.adjoint c = c • Φ.stinespringOp.adjoint u := by
    apply ext_inner_right ℂ; intro ξ
    rw [ContinuousLinearMap.adjoint_inner_left, hw_apply, RCLike.inner_apply, mul_comm,
      ← ContinuousLinearMap.adjoint_inner_left, ← inner_smul_left]
  refine ⟨x, w, fun g ↦ ?_⟩
  apply ContinuousLinearMap.ext; intro ξ
  rw [← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp g,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hχ g, hx_eq g,
    _root_.smul_apply, one_apply_eq_self, map_smul,
    _root_.smul_apply, ContinuousLinearMap.comp_apply]
  congr 1
  calc Φ.stinespringOp.adjoint (Φ.stinespringOp ξ)
      = Φ.stinespringOp.adjoint (⟪u, Φ.stinespringOp ξ⟫_ℂ • u) := by rw [← hu_decomp]
    _ = w.adjoint (w ξ) := by rw [map_smul, ← hw_apply, hw_adj (w ξ)]

/-- Point-evaluation `⋆`-homomorphism `g ↦ g x • 1` from `C(X, ℂ)` into `ℂ →L[ℂ] ℂ`. -/
@[expose] def ContinuousMap.evalScalarStarAlgHom {X : Type*} [TopologicalSpace X] (x : X) :
    C(X, ℂ) →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun g := g x • (1 : ℂ →L[ℂ] ℂ)
  map_one' := by simp
  map_mul' f g := by
    apply ContinuousLinearMap.ext; intro c
    simp; ring
  map_zero' := by apply ContinuousLinearMap.ext; intro c; simp
  map_add' f g := by apply ContinuousLinearMap.ext; intro c; simp; ring
  commutes' c := by
    apply ContinuousLinearMap.ext; intro z
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' g := by
    apply ContinuousLinearMap.ext; intro z
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint.map_smulₛₗ,
      ContinuousLinearMap.adjoint_one]
    simp [RCLike.star_def]

@[simp, grind =] theorem ContinuousMap.evalScalarStarAlgHom_apply {X : Type*} [TopologicalSpace X]
    (x : X) (g : C(X, ℂ)) :
    ContinuousMap.evalScalarStarAlgHom x g = g x • (1 : ℂ →L[ℂ] ℂ) := rfl

/-- Conversely, every point-evaluation compression `g ↦ g x • (w† ∘L w)` on `C(X, ℂ)` is a pure
completely positive map. -/
theorem ContinuousMap.isPure_eval_compression_cp {X H : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : X) (w : H →L[ℂ] ℂ) :
    (CStarAlgebra.compressionCP
      (ContinuousMap.evalScalarStarAlgHom x).toNonUnitalStarAlgHom w).IsPure := by
  let π := ContinuousMap.evalScalarStarAlgHom x
  refine CompletelyPositiveMap.isPure_compression_of_isIrreducible π ?_ w
  refine ⟨fun h0 ↦ ?_, fun L _ _ ↦ ?_⟩
  · have h1 : π 1 1 = 0 := by
      change π.toNonUnitalStarAlgHom 1 1 = 0
      rw [h0]; rfl
    simp [π] at h1
  · by_cases hbot : L = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨c, hcL, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      rw [Submodule.eq_top_iff']; intro z
      have heq : z = (z * c⁻¹) • c := by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
      rw [heq]; exact L.smul_mem _ hcL

end RankOneContinuousMap

/-! ### 2. Irreducible Representations and Pure CP Maps on `M_n(ℂ)` -/

section MatrixIrrep

/-- Canonical representation of `CStarMatrix (Fin n) (Fin n) ℂ` on `EuclideanSpace ℂ (Fin n)`. -/
@[expose] def CStarMatrix.euclideanRep (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toStarAlgHom.comp
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.toStarAlgHom

theorem CStarMatrix.euclideanRep_def (n : ℕ) :
    CStarMatrix.euclideanRep n =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toStarAlgHom.comp
        (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.toStarAlgHom := rfl

@[simp, grind =] theorem CStarMatrix.euclideanRep_apply (n : ℕ)
    (x : CStarMatrix (Fin n) (Fin n) ℂ) :
    CStarMatrix.euclideanRep n x =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (CStarMatrix.ofMatrix.symm x) := rfl

/-- `CStarMatrix.euclideanRep n` is a `⋆`-algebra isomorphism onto `B(EuclideanSpace ℂ (Fin n))`. -/
@[expose] def CStarMatrix.euclideanRepEquiv (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin n) (A := ℂ)).symm.trans Matrix.toEuclideanCLM

@[simp] theorem CStarMatrix.euclideanRepEquiv_apply (n : ℕ)
    (x : CStarMatrix (Fin n) (Fin n) ℂ) :
    CStarMatrix.euclideanRepEquiv n x = CStarMatrix.euclideanRep n x := rfl

/-- Every irreducible unital `⋆`-representation of `CStarMatrix (Fin n) (Fin n) ℂ` (`n ≠ 0`) is
unitarily equivalent to `CStarMatrix.euclideanRep n`. -/
theorem CStarMatrix.exists_unitary_intertwiner_of_isIrreducible {n : ℕ} [NeZero n]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : π.IsIrreducible) :
    ∃ U : K ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ (x : CStarMatrix (Fin n) (Fin n) ℂ) (η : K),
        U (π x η) = CStarMatrix.euclideanRep n x (U η) := by
  have hnt : Nontrivial K :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_isNondegenerate_and_commutant_eq_bot).mp
      hπ).1
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have h00_ne : π (CStarMatrix.stdBasis i₀ i₀) ≠ 0 := by
    intro h0
    have hall : ∀ j : Fin n, π (CStarMatrix.stdBasis j j) = 0 := fun j ↦ by
      have heq : CStarMatrix.stdBasis j j =
          CStarMatrix.stdBasis j i₀ * CStarMatrix.stdBasis i₀ i₀ * CStarMatrix.stdBasis i₀ j := by
        simp [CStarMatrix.stdBasis_mul]
      rw [heq, map_mul, map_mul, h0, mul_zero, zero_mul]
    have h1 : (1 : K →L[ℂ] K) = 0 := by
      rw [← map_one π, CStarMatrix.one_eq_sum_stdBasis, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hall j
    exact one_ne_zero h1
  obtain ⟨y, hy⟩ : ∃ y : K, π (CStarMatrix.stdBasis i₀ i₀) y ≠ 0 := by
    by_contra h; push Not at h; exact h00_ne (ContinuousLinearMap.ext h)
  let z : K := π (CStarMatrix.stdBasis i₀ i₀) y
  let v₀ : K := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  have hv₀_fix : π (CStarMatrix.stdBasis i₀ i₀) v₀ = v₀ := by
    dsimp only [v₀]; rw [map_smul]; congr 1
    dsimp only [z]
    change (π (CStarMatrix.stdBasis i₀ i₀) * π (CStarMatrix.stdBasis i₀ i₀)) y =
      π (CStarMatrix.stdBasis i₀ i₀) y
    rw [← map_mul, CStarMatrix.stdBasis_mul]; simp
  let v : Fin n → K := fun i ↦ π (CStarMatrix.stdBasis i i₀) v₀
  have hv_ortho : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪π (CStarMatrix.stdBasis i i₀) v₀, π (CStarMatrix.stdBasis j i₀) v₀⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← mul_apply_eq_comp, ← map_mul, CStarMatrix.star_stdBasis,
      CStarMatrix.stdBasis_mul]
    split_ifs with hij
    · subst hij
      rw [hv₀_fix, inner_self_eq_norm_sq_to_K, hv₀_norm]; norm_num
    · simp
  have hv_action (i j k : Fin n) :
      π (CStarMatrix.stdBasis i j) (v k) = if j = k then v i else 0 := by
    change (π (CStarMatrix.stdBasis i j) * π (CStarMatrix.stdBasis k i₀)) v₀ = _
    rw [← map_mul, CStarMatrix.stdBasis_mul]
    split_ifs <;> simp [v]
  let L : Submodule ℂ K := Submodule.span ℂ (Set.range v)
  have _ : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have hL_closed : IsClosed (L : Set K) := L.isClosed_of_finiteDimensional
  have hL_inv : π.toNonUnitalStarAlgHom.IsInvariantSubspace L := fun x η hη ↦ by
    change π x η ∈ L
    refine Submodule.span_induction (p := fun η _ ↦ π x η ∈ L) ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact L.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact L.smul_mem c ha) hη
    rintro _ ⟨k, rfl⟩
    rw [CStarMatrix.matrix_eq_sum_stdBasis x, map_sum, _root_.sum_apply]
    refine L.sum_mem fun i _ ↦ ?_
    rw [map_sum, _root_.sum_apply]
    refine L.sum_mem fun j _ ↦ ?_
    rw [map_smul, _root_.smul_apply, hv_action]
    split_ifs
    · exact L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
    · simp
  have hL_ne : L ≠ ⊥ := fun hbot ↦ by
    have hv0_mem : v i₀ ∈ L := Submodule.subset_span ⟨i₀, rfl⟩
    rw [hbot, Submodule.mem_bot] at hv0_mem
    have hnorm : ‖v i₀‖ = 1 := by
      have : v i₀ = v₀ := by simp [v, hv₀_fix]
      rw [this, hv₀_norm]
    rw [hv0_mem, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hL_top : L = ⊤ := (hπ.2 L hL_closed hL_inv).resolve_left hL_ne
  let b : OrthonormalBasis (Fin n) ℂ K := OrthonormalBasis.mk hv_ortho hL_top.ge
  refine ⟨b.repr, fun x η ↦ ?_⟩
  have hspan_top : Submodule.span ℂ (Set.range b) = ⊤ := b.toBasis.span_eq
  refine Submodule.span_induction (p := fun η _ ↦
      b.repr (π x η) = CStarMatrix.euclideanRep n x (b.repr η)) ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [map_add, ha, hb])
    (fun c _ _ ha ↦ by simp [map_smul, ha]) (hspan_top ▸ Submodule.mem_top : η ∈ _)
  rintro _ ⟨k, rfl⟩
  have hbi (i : Fin n) : b i = v i := by
    simp [b, OrthonormalBasis.coe_mk]
  rw [hbi k]
  conv_lhs =>
    rw [CStarMatrix.matrix_eq_sum_stdBasis x]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hv_action]
  ext m
  conv_lhs =>
    simp only [map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  have hrepr (i : Fin n) : (b.repr (v i)).ofLp m = if i = m then 1 else 0 := by
    rw [← hbi i, b.repr_self]
    simp [eq_comm]
  have hrepr_k (r : Fin n) : (b.repr (v k)).ofLp r = if k = r then 1 else 0 := by
    rw [← hbi k, b.repr_self]
    simp [eq_comm]
  rw [CStarMatrix.euclideanRep_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  calc ∑ i : Fin n, ∑ j : Fin n, x i j * (b.repr (if j = k then v i else 0)).ofLp m
      = ∑ i : Fin n, ∑ j : Fin n, x i j * (if j = k then if i = m then 1 else 0 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : j = k
          · simp [hjk, hrepr i]
          · simp [hjk]
    _ = ∑ i : Fin n, x i k * (if i = m then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = x m k := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    _ = ∑ j : Fin n, (CStarMatrix.ofMatrix.symm x) m j * (b.repr (v k)).ofLp j := by
          simp only [hrepr_k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, CStarMatrix.ofMatrix_symm_apply]

/-- Every pure completely positive map `Φ : CStarMatrix (Fin n) (Fin n) ℂ →CP (H →L[ℂ] H)`
(`n ≠ 0`) has the single-Kraus form `Φ x = w† ∘L euclideanRep n x ∘L w`. -/
theorem CStarMatrix.exists_compression_of_isPure {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Φ : CStarMatrix (Fin n) (Fin n) ℂ →CP (H →L[ℂ] H)} (hΦ : Φ.IsPure) :
    ∃ w : H →L[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ x : CStarMatrix (Fin n) (Fin n) ℂ,
        Φ x = w.adjoint.comp ((CStarMatrix.euclideanRep n x).comp w) := by
  by_cases h0 : Φ.toLinearMap = 0
  · refine ⟨0, fun x ↦ ?_⟩
    have hx : Φ x = 0 := LinearMap.congr_fun h0 x
    simp [hx]
  have hirr : Φ.stinespringRep.IsIrreducible :=
    (CompletelyPositiveMap.isPure_iff_isIrreducible_stinespringRep h0).mp hΦ
  obtain ⟨U, hU⟩ := CStarMatrix.exists_unitary_intertwiner_of_isIrreducible Φ.stinespringRep hirr
  let U' : Φ.StinespringSpace ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := U
  let w : H →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (U' : Φ.StinespringSpace →L[ℂ] EuclideanSpace ℂ (Fin n)).comp Φ.stinespringOp
  refine ⟨w, fun x ↦ ?_⟩
  apply ContinuousLinearMap.ext; intro ξ; refine ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪η, Φ x ξ⟫_ℂ =
    ⟪U' (Φ.stinespringOp η), CStarMatrix.euclideanRep n x (U' (Φ.stinespringOp ξ))⟫_ℂ
  rw [← hU x (Φ.stinespringOp ξ), U'.inner_map_map,
    ← Φ.stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp x]
  simp

/-- Conversely, every single-Kraus compression `x ↦ w† ∘L euclideanRep n x ∘L w` (`n ≠ 0`) is a pure
completely positive map. -/
theorem CStarMatrix.isPure_compression_euclideanRep {n : ℕ} [NeZero n] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (w : H →L[ℂ] EuclideanSpace ℂ (Fin n)) :
    (CStarAlgebra.compressionCP (CStarMatrix.euclideanRep n).toNonUnitalStarAlgHom w).IsPure := by
  refine CompletelyPositiveMap.isPure_compression_of_isIrreducible
    (CStarMatrix.euclideanRep n) ?_ w
  rw [StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin n)) := ⟨PiLp.single 2 ⟨0,
    Nat.pos_of_ne_zero (NeZero.ne n)⟩ 1, 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦
      v.ofLp ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) h⟩
  have hne0 : (CStarMatrix.euclideanRep n).toNonUnitalStarAlgHom ≠ 0 := fun h0 ↦ by
    have h1 : CStarMatrix.euclideanRep n 1 = 0 :=
      congrArg (fun f : CStarMatrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ]
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ↦ f 1) h0
    rw [map_one] at h1
    exact one_ne_zero h1
  refine ⟨hne0, le_antisymm ?_ bot_le⟩
  intro T hT
  rw [NonUnitalStarAlgHom.mem_commutant_iff] at hT
  have hT_all : ∀ S : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
      T * S = S * T := fun S ↦ by
    have hS := hT ((CStarMatrix.euclideanRepEquiv n).symm S)
    change T * CStarMatrix.euclideanRep n ((CStarMatrix.euclideanRepEquiv n).symm S) =
      CStarMatrix.euclideanRep n ((CStarMatrix.euclideanRepEquiv n).symm S) * T at hS
    rwa [← CStarMatrix.euclideanRepEquiv_apply, (CStarMatrix.euclideanRepEquiv n).apply_symm_apply]
      at hS
  have hTid : T ∈ (NonUnitalStarAlgHom.id ℂ
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))).commutant := by
    rw [NonUnitalStarAlgHom.mem_commutant_iff]; exact hT_all
  have hid_bot : (NonUnitalStarAlgHom.id ℂ
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))).commutant = ⊥ :=
    ((NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot).mp
      (NonUnitalStarAlgHom.isIrreducible_id (H := EuclideanSpace ℂ (Fin n)))).2
  rwa [hid_bot] at hTid

end MatrixIrrep

/-! ### 3. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: `CStarMatrix.euclideanRep 2` is a pure completely positive map on `M_2(ℂ)`. -/
theorem CompletelyPositiveMap.isPure_id_cstarMatrix_fin_two :
    (CStarAlgebra.compressionCP (CStarMatrix.euclideanRep 2).toNonUnitalStarAlgHom
      (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))).IsPure :=
  CStarMatrix.isPure_compression_euclideanRep 1

/-- Negative witness: `X ↦ Tr(X) • 1` (sum of orthogonal rank-1 compressions) is not pure on
`M_2(ℂ)`. -/
theorem CompletelyPositiveMap.not_isPure_add_diag_cstarMatrix_fin_two :
    ∃ (Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))), ¬ Φ.IsPure := by
  let E2 := EuclideanSpace ℂ (Fin 2)
  let e0 : E2 := PiLp.single 2 0 1
  let e1 : E2 := PiLp.single 2 1 1
  let P0 : E2 →L[ℂ] E2 := InnerProductSpace.rankOne ℂ e0 e0
  let P1 : E2 →L[ℂ] E2 := InnerProductSpace.rankOne ℂ e1 e1
  let Ψ0 := CStarAlgebra.compressionCP (CStarMatrix.euclideanRep 2).toNonUnitalStarAlgHom P0
  let Ψ1 := CStarAlgebra.compressionCP (CStarMatrix.euclideanRep 2).toNonUnitalStarAlgHom P1
  let Φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP (E2 →L[ℂ] E2) :=
    { toLinearMap := Ψ0.toLinearMap + Ψ1.toLinearMap
      map_cstarMatrix_nonneg' := fun k M hM ↦ by
        rw [show M.map (Ψ0.toLinearMap + Ψ1.toLinearMap) = M.map Ψ0 + M.map Ψ1 by ext; rfl]
        exact add_nonneg (Ψ0.map_cstarMatrix_nonneg M hM) (Ψ1.map_cstarMatrix_nonneg M hM) }
  refine ⟨Φ, fun hpure ↦ ?_⟩
  obtain ⟨s, -, hval⟩ := (CompletelyPositiveMap.isPure_iff.mp hpure) Ψ0 Ψ1 (fun _ ↦ rfl)
  have h1 := (hval (CStarMatrix.stdBasis 0 0)).1
  have h2 := (hval (CStarMatrix.stdBasis 1 1)).1
  have he0_0 : e0.ofLp 0 = 1 := by simp [e0]
  have he0_1 : e0.ofLp 1 = 0 := by simp [e0]
  have he1_0 : e1.ofLp 0 = 0 := by simp [e1]
  have he1_1 : e1.ofLp 1 = 1 := by simp [e1]
  have he0_norm : ‖e0‖ = 1 := by
    rw [show e0 = PiLp.single (2 : ENNReal) 0 (1 : ℂ) from rfl, PiLp.norm_single, norm_one]
  have he1_norm : ‖e1‖ = 1 := by
    rw [show e1 = PiLp.single (2 : ENNReal) 1 (1 : ℂ) from rfl, PiLp.norm_single, norm_one]
  have hP0_adj : P0.adjoint = P0 := InnerProductSpace.adjoint_rankOne e0 e0
  have hP1_adj : P1.adjoint = P1 := InnerProductSpace.adjoint_rankOne e1 e1
  have hP0_e0 : P0 e0 = e0 := by
    simp [P0, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he0_norm]
  have hP1_e0 : P1 e0 = 0 := by
    have hinner : ⟪(e1 : E2), e0⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [he0_0, he0_1, he1_0, he1_1]
    simp [P1, InnerProductSpace.rankOne_apply, hinner]
  have hP0_e1 : P0 e1 = 0 := by
    have hinner : ⟪(e0 : E2), e1⟫_ℂ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [he0_0, he0_1, he1_0, he1_1]
    simp [P0, InnerProductSpace.rankOne_apply, hinner]
  have hP1_e1 : P1 e1 = e1 := by
    simp [P1, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he1_norm]
  have hrep00_e0 : CStarMatrix.euclideanRep 2 (CStarMatrix.stdBasis 0 0) e0 = e0 := by
    ext i; rw [CStarMatrix.euclideanRep_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_eq_sum]
    fin_cases i <;> simp [e0]
  have hrep11_e1 : CStarMatrix.euclideanRep 2 (CStarMatrix.stdBasis 1 1) e1 = e1 := by
    ext i; rw [CStarMatrix.euclideanRep_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_eq_sum]
    fin_cases i <;> simp [e1]
  have h0_eval : (Ψ0 (CStarMatrix.stdBasis 0 0)) e0 = e0 := by
    rw [CStarAlgebra.compressionCP_apply]
    dsimp only [NonUnitalStarAlgHom.coe_ofClass, StarAlgHom.coe_toNonUnitalStarAlgHom]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP0_adj, hP0_e0,
      hrep00_e0, hP0_e0]
  have h1_eval : (Ψ1 (CStarMatrix.stdBasis 0 0)) e0 = 0 := by
    simp [Ψ1, CStarAlgebra.compressionCP_apply, hP1_e0]
  have h0_eval' : (Ψ0 (CStarMatrix.stdBasis 1 1)) e1 = 0 := by
    simp [Ψ0, CStarAlgebra.compressionCP_apply, hP0_e1]
  have h1_eval' : (Ψ1 (CStarMatrix.stdBasis 1 1)) e1 = e1 := by
    rw [CStarAlgebra.compressionCP_apply]
    dsimp only [NonUnitalStarAlgHom.coe_ofClass, StarAlgHom.coe_toNonUnitalStarAlgHom]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP1_adj, hP1_e1,
      hrep11_e1, hP1_e1]
  have heq1 := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e0) h1
  have heq2 := congrArg (fun T : E2 →L[ℂ] E2 ↦ T e1) h2
  change Ψ0 (CStarMatrix.stdBasis 0 0) e0 =
    (s : ℂ) • (Ψ0 (CStarMatrix.stdBasis 0 0) e0 + Ψ1 (CStarMatrix.stdBasis 0 0) e0) at heq1
  change Ψ0 (CStarMatrix.stdBasis 1 1) e1 =
    (s : ℂ) • (Ψ0 (CStarMatrix.stdBasis 1 1) e1 + Ψ1 (CStarMatrix.stdBasis 1 1) e1) at heq2
  rw [h0_eval, h1_eval, add_zero] at heq1
  rw [h0_eval', h1_eval', zero_add] at heq2
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : E2 ↦ v.ofLp 0) h
    simp [e0] at hc
  have he1_ne : e1 ≠ 0 := fun h ↦ by
    have hc := congrArg (fun v : E2 ↦ v.ofLp 1) h
    simp [e1] at hc
  have hs1 : (s : ℂ) = 1 :=
    smul_left_injective ℂ he0_ne (by simpa [one_smul] using heq1.symm)
  have hs0 : (s : ℂ) = 0 :=
    smul_left_injective ℂ he1_ne (by simpa [zero_smul] using heq2.symm)
  exact one_ne_zero (hs1.symm.trans hs0)

end Witnesses

end
