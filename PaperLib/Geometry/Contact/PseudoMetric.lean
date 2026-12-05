module

public import PaperLib.Geometry.Contact.CompatibleMetric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Semi-Riemannian Almost Contact Metric Structures and Canonical Flat Models

This module develops pointwise and smooth semi-Riemannian (indefinite) almost contact metric
structures `(φ, ξ, η, g)` in Takahashi's sense (`g(φ u, φ v) = g(u, v) - η(u) η(v)` with spacelike
unit Reeb field `g(ξ, ξ) = 1`), built directly on `TauCeti.AlmostContactStructure` and
`TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

- **Inertia-index parity for isometric almost complex endomorphisms (`LinearMap.BilinForm`)**:
  `even_sigPos_and_even_sigNeg_of_sq_eq_neg`, `even_sigPos_of_sq_eq_neg`,
  `even_sigNeg_of_sq_eq_neg`.
- **Pointwise semi-Riemannian almost contact metric algebra (`TauCeti.AlmostContactStructure`)**:
  `IsPseudoMetric`, `IsPseudoMetric.apply_ξ_right`, `IsPseudoMetric.apply_ξ_left`,
  `IsPseudoMetric.apply_ξ_ξ`, `IsPseudoMetric.apply_φ_left`, `IsPseudoMetric.apply_φ_right`,
  `IsPseudoMetric.apply_φ_self`, `IsPseudoMetric.ker_η_eq_orthogonal_span_ξ`,
  `IsPseudoMetric.isCompl_span_ξ_ker_η`, `IsPseudoMetric.nondegenerate_restrict_ker`,
  `IsPseudoMetric.apply_φ_self_of_null`, `IsPseudoMetric.φ_ne_zero_of_null`,
  `IsPseudoMetric.linearIndependent_pair_φ_of_null`, `IsPseudoMetric.even_sigNeg`,
  `IsPseudoMetric.odd_sigPos`, `IsPseudoMetric.exists_sigPos_sigNeg`.
- **Smooth semi-Riemannian almost contact metric manifolds (`ContactGeometry`)**:
  `PseudoAlmostContactMetricStructure`, `PseudoAlmostContactMetricStructure.φ`,
  `PseudoAlmostContactMetricStructure.ξ`, `PseudoAlmostContactMetricStructure.η`,
  `PseudoAlmostContactMetricStructure.φCLM`, `PseudoAlmostContactMetricStructure.ηCLM`,
  `PseudoAlmostContactMetricStructure.horizProj`,
  `PseudoAlmostContactMetricStructure.isPseudoMetric`,
  `PseudoAlmostContactMetricStructure.odd_finrank`,
  `PseudoAlmostContactMetricStructure.even_signature_snd`,
  `PseudoAlmostContactMetricStructure.odd_signature_fst`,
  `PseudoAlmostContactMetricStructure.IsIndefinite`,
  `PseudoAlmostContactMetricStructure.two_le_signature_snd_of_isIndefinite`.
- **Canonical flat semi-Riemannian almost contact metric models (`ContactGeometry`)**:
  `flatPseudoSign`, `flatPseudoAlmostContact`, `signature_flatPseudoAlmostContact`,
  `isIndefinite_flatPseudoAlmostContact_iff`, and coordinate evaluation lemmas on
  `Fin (2 * q + 2 * p + 1) → ℝ`.
-/

public section

open Bundle FiberBundle Manifold
open scoped BigOperators ContDiff Manifold Topology

noncomputable section

private lemma bilin_nondegenerate_of_isSymm {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hS : B.IsSymm)
    (hL : ∀ u, (∀ v, B u v = 0) → u = 0) : B.Nondegenerate :=
  ⟨hL, fun v hv ↦ hL v fun u ↦ by rw [hS.eq]; exact hv u⟩

/-! ### 1. Inertia-Index Parity for Isometric Almost Complex Endomorphisms -/

namespace LinearMap.BilinForm

/-- On a finite-dimensional real vector space `W`, if `B` is a symmetric nondegenerate bilinear
form and `J : W →ₗ[ℝ] W` satisfies `J (J w) = -w` and `B (J w₁) (J w₂) = B w₁ w₂` for all vectors,
then both inertia indices `sigPos B.toQuadraticMap` and `sigNeg B.toQuadraticMap` are even. -/
theorem even_sigPos_and_even_sigNeg_of_sq_eq_neg
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {B : LinearMap.BilinForm ℝ W} (hSymm : B.IsSymm) (hNond : B.Nondegenerate)
    {J : W →ₗ[ℝ] W} (hJ_sq : ∀ w, J (J w) = -w)
    (hJ_iso : ∀ w₁ w₂, B (J w₁) (J w₂) = B w₁ w₂) :
    Even (sigPos B.toQuadraticMap) ∧ Even (sigNeg B.toQuadraticMap) := by
  suffices ∀ (n : ℕ) {U : Type _} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
      (hn : Module.finrank ℝ U = n) {B' : LinearMap.BilinForm ℝ U}
      (hS : B'.IsSymm) (hN : B'.Nondegenerate) {J' : U →ₗ[ℝ] U}
      (hsq : ∀ u, J' (J' u) = -u) (hiso : ∀ u₁ u₂, B' (J' u₁) (J' u₂) = B' u₁ u₂),
      Even (sigPos B'.toQuadraticMap) ∧ Even (sigNeg B'.toQuadraticMap) by
    exact this (Module.finrank ℝ W) rfl hSymm hNond hJ_sq hJ_iso
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ hn B' hS hN J' hsq hiso
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hp : sigPos B'.toQuadraticMap ≤ 0 := hn ▸ sigPos_le_finrank B'.toQuadraticMap
      have hm : sigNeg B'.toQuadraticMap ≤ 0 := by
        rw [← sigPos_neg]
        exact hn ▸ sigPos_le_finrank (-B'.toQuadraticMap)
      exact ⟨Nat.eq_zero_of_le_zero hp ▸ Even.zero, Nat.eq_zero_of_le_zero hm ▸ Even.zero⟩
    · have hex : ∃ w : U, B' w w ≠ 0 := by
        by_contra! hall
        have : Nontrivial U := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
        obtain ⟨x, hx0⟩ := exists_ne (0 : U)
        have hy : ∃ y : U, B' x y ≠ 0 := by by_contra! hy0; exact hx0 (hN.1 x hy0)
        obtain ⟨y, hxy⟩ := hy
        have hsum := hall (x + y)
        simp only [map_add, LinearMap.add_apply, hall x, hall y, hS.eq y x] at hsum
        exact hxy (by linarith)
      obtain ⟨w, hw⟩ := hex
      have hwJ : B' w (J' w) = 0 := by
        have h1 := hiso w (J' w); rw [hsq w, map_neg, hS.eq (J' w) w] at h1; linarith
      have hJw : B' (J' w) w = 0 := by rw [hS.eq, hwJ]
      have hJJ : B' (J' w) (J' w) = B' w w := hiso w w
      have hskew : ∀ x y : U, B' (J' x) y = -B' x (J' y) := fun x y ↦ by
        have h1 := hiso (J' x) y; rw [hsq x, map_neg, LinearMap.neg_apply] at h1; linarith
      let P : Submodule ℝ U := (ℝ ∙ w) ⊔ (ℝ ∙ J' w)
      let Q : Submodule ℝ U := B'.orthogonal P
      have hwP : w ∈ P := Submodule.mem_sup_left (Submodule.mem_span_singleton_self w)
      have hJwP : J' w ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self (J' w))
      have hmemP : ∀ u : U, u ∈ P ↔ ∃ a b : ℝ, a • w + b • J' w = u := fun u ↦ by
        rw [Submodule.mem_sup]
        refine ⟨fun ⟨u₁, hu₁, u₂, hu₂, h⟩ ↦ ?_, fun ⟨a, b, h⟩ ↦ ⟨a • w, Submodule.smul_mem _ a
          (Submodule.mem_span_singleton_self w), b • J' w, Submodule.smul_mem _ b
          (Submodule.mem_span_singleton_self (J' w)), h⟩⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
        exact ⟨a, b, h⟩
      have hCompl : IsCompl P Q := by
        refine ⟨Submodule.disjoint_def.mpr fun u huP huQ ↦ ?_, codisjoint_iff.mpr ?_⟩
        · obtain ⟨a, b, rfl⟩ := (hmemP u).mp huP
          have h1 : B' w (a • w + b • J' w) = 0 := (B'.mem_orthogonal_iff.mp huQ) w hwP
          have h2 : B' (J' w) (a • w + b • J' w) = 0 := (B'.mem_orthogonal_iff.mp huQ) (J' w) hJwP
          simp only [map_add, map_smul, smul_eq_mul, hwJ, hJw, hJJ, mul_zero, add_zero,
            zero_add] at h1 h2
          rw [mul_eq_zero.mp h1 |>.resolve_right hw, mul_eq_zero.mp h2 |>.resolve_right hw,
            zero_smul, zero_smul, add_zero]
        · refine eq_top_iff.mpr fun z _ ↦ Submodule.mem_sup.mpr ?_
          let a : ℝ := (B' w w)⁻¹ * B' w z
          let b : ℝ := (B' w w)⁻¹ * B' (J' w) z
          refine ⟨a • w + b • J' w, (hmemP _).mpr ⟨a, b, rfl⟩, z - (a • w + b • J' w),
            B'.mem_orthogonal_iff.mpr fun p hp ↦ ?_, add_sub_cancel _ _⟩
          obtain ⟨c, d, rfl⟩ := (hmemP p).mp hp
          have hza : a * B' w w = B' w z := by
            dsimp only [a]; rw [mul_right_comm, inv_mul_cancel₀ hw, one_mul]
          have hzb : b * B' w w = B' (J' w) z := by
            dsimp only [b]; rw [mul_right_comm, inv_mul_cancel₀ hw, one_mul]
          simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hwJ, hJw, hJJ]
          rw [← hza, ← hzb]; ring
      let ePLin : (Fin 2 → ℝ) →ₗ[ℝ] P :=
        { toFun := fun c ↦ ⟨c 0 • w + c 1 • J' w, (hmemP _).mpr ⟨c 0, c 1, rfl⟩⟩
          map_add' := fun c d ↦ Subtype.ext (by simp [add_smul]; abel)
          map_smul' := fun r c ↦ Subtype.ext (by simp [mul_smul, smul_add]) }
      let eP : (Fin 2 → ℝ) ≃ₗ[ℝ] P := LinearEquiv.ofBijective ePLin
        ⟨fun c d hcd ↦ by
          have hsub : (c 0 - d 0) • w + (c 1 - d 1) • J' w = 0 := by
            have hval : c 0 • w + c 1 • J' w = d 0 • w + d 1 • J' w := congrArg Subtype.val hcd
            rw [sub_smul, sub_smul, ← add_sub_add_comm, hval, sub_self]
          have h0 : (c 0 - d 0) * B' w w = 0 := by
            simpa [map_add, map_smul, smul_eq_mul, hwJ] using congrArg (B' w) hsub
          have h1 : (c 1 - d 1) * B' w w = 0 := by
            simpa [map_add, map_smul, smul_eq_mul, hJw, hJJ] using congrArg (B' (J' w)) hsub
          have hc0 : c 0 = d 0 := sub_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_right hw)
          have hc1 : c 1 = d 1 := sub_eq_zero.mp (mul_eq_zero.mp h1 |>.resolve_right hw)
          funext i; fin_cases i <;> [exact hc0; exact hc1],
        fun ⟨u, hu⟩ ↦ by obtain ⟨a, b, rfl⟩ := (hmemP u).mp hu; exact ⟨![a, b], Subtype.ext rfl⟩⟩
      have hPdim : Module.finrank ℝ P = 2 := by rw [← eP.finrank_eq, Module.finrank_fin_fun]
      have hQdim_lt : Module.finrank ℝ Q < n := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hCompl; omega
      have hQ_inv : ∀ q ∈ Q, J' q ∈ Q := fun q hq ↦ B'.mem_orthogonal_iff.mpr fun p hp ↦ by
        obtain ⟨a, b, rfl⟩ := (hmemP p).mp hp
        have hqw : B' w q = 0 := (B'.mem_orthogonal_iff.mp hq) w hwP
        have hqJw : B' (J' w) q = 0 := (B'.mem_orthogonal_iff.mp hq) (J' w) hJwP
        have hwJq : B' w (J' q) = 0 := by linarith [hskew w q]
        have hJwJq : B' (J' w) (J' q) = 0 := by rw [hiso, hqw]
        simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hwJq, hJwJq]
      have hQ_symm : (B'.restrict Q).IsSymm := ⟨fun x y ↦ hS.eq x y⟩
      have hQ_nond : (B'.restrict Q).Nondegenerate :=
        B'.nondegenerate_restrict_orthogonal_of_isCompl hS.isRefl hN hCompl
      let JQ : Q →ₗ[ℝ] Q := J'.restrict hQ_inv
      obtain ⟨hevenQ_pos, hevenQ_neg⟩ := ih (Module.finrank ℝ Q) hQdim_lt rfl hQ_symm hQ_nond
        (J' := JQ) (fun q ↦ Subtype.ext (hsq q)) (fun q₁ q₂ ↦ hiso q₁ q₂)
      let QP : QuadraticForm ℝ P := (B'.restrict P).toQuadraticMap
      let QQ : QuadraticForm ℝ Q := (B'.restrict Q).toQuadraticMap
      have hisom : QuadraticMap.Equivalent (QP.prod QQ) B'.toQuadraticMap := by
        refine ⟨{ toLinearEquiv := Submodule.prodEquivOfIsCompl P Q hCompl
                  map_app' := fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_ }⟩
        have hpq : B' p q = 0 := (B'.mem_orthogonal_iff.mp hq) p hp
        have hqp : B' q p = 0 := by rw [hS.eq, hpq]
        change B' (p + q) (p + q) = B' p p + B' q q
        simp only [map_add, LinearMap.add_apply, hpq, hqp]; ring
      have hequivP : QuadraticMap.Equivalent QP
          (QuadraticMap.weightedSumSquares ℝ fun _ : Fin 2 ↦ B' w w) := by
        refine ⟨{ toLinearEquiv := eP.symm, map_app' := fun u ↦ ?_ }⟩
        obtain ⟨c, rfl⟩ := eP.surjective u
        change QuadraticMap.weightedSumSquares ℝ (fun _ : Fin 2 ↦ B' w w) (eP.symm (eP c)) =
          QP (eP c)
        rw [eP.symm_apply_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
        change _ = B' (c 0 • w + c 1 • J' w) (c 0 • w + c 1 • J' w)
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hwJ, hJw, hJJ]; ring
      have hevenP_pos : Even (sigPos QP) := by
        rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequivP]
        by_cases hpos : 0 < B' w w
        · rw [show {i : Fin 2 | 0 < B' w w} = Set.univ from Set.ext fun _ ↦ by simp [hpos],
            Set.ncard_univ, Nat.card_fin]; exact ⟨1, rfl⟩
        · rw [show {i : Fin 2 | 0 < B' w w} = ∅ from Set.ext fun _ ↦ by simp [hpos],
            Set.ncard_empty]; exact Even.zero
      have hevenP_neg : Even (sigNeg QP) := by
        rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequivP]
        by_cases hneg : B' w w < 0
        · rw [show {i : Fin 2 | B' w w < 0} = Set.univ from Set.ext fun _ ↦ by simp [hneg],
            Set.ncard_univ, Nat.card_fin]; exact ⟨1, rfl⟩
        · rw [show {i : Fin 2 | B' w w < 0} = ∅ from Set.ext fun _ ↦ by simp [hneg],
            Set.ncard_empty]; exact Even.zero
      rw [← hisom.sigPos_eq, QuadraticForm.sigPos_prod, ← hisom.sigNeg_eq,
        QuadraticForm.sigNeg_prod]
      exact ⟨hevenP_pos.add hevenQ_pos, hevenP_neg.add hevenQ_neg⟩

/-- Positive inertia-index parity for a symmetric nondegenerate bilinear form admitting an
isometric linear endomorphism with `J² = -id`. -/
theorem even_sigPos_of_sq_eq_neg
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {B : LinearMap.BilinForm ℝ W} (hSymm : B.IsSymm) (hNond : B.Nondegenerate)
    {J : W →ₗ[ℝ] W} (hJ_sq : ∀ w, J (J w) = -w)
    (hJ_iso : ∀ w₁ w₂, B (J w₁) (J w₂) = B w₁ w₂) :
    Even (sigPos B.toQuadraticMap) :=
  (even_sigPos_and_even_sigNeg_of_sq_eq_neg hSymm hNond hJ_sq hJ_iso).1

/-- Negative inertia-index parity for a symmetric nondegenerate bilinear form admitting an
isometric linear endomorphism with `J² = -id`. -/
theorem even_sigNeg_of_sq_eq_neg
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    {B : LinearMap.BilinForm ℝ W} (hSymm : B.IsSymm) (hNond : B.Nondegenerate)
    {J : W →ₗ[ℝ] W} (hJ_sq : ∀ w, J (J w) = -w)
    (hJ_iso : ∀ w₁ w₂, B (J w₁) (J w₂) = B w₁ w₂) :
    Even (sigNeg B.toQuadraticMap) :=
  (even_sigPos_and_even_sigNeg_of_sq_eq_neg hSymm hNond hJ_sq hJ_iso).2

end LinearMap.BilinForm

/-! ### 2. Pointwise Semi-Riemannian Almost Contact Metric Algebra -/

namespace TauCeti.AlmostContactStructure

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V] (S : AlmostContactStructure V)

/-- A real bilinear form `g` on `V` is a **semi-Riemannian (pseudo-Riemannian) metric** compatible
with an almost contact structure `S = (φ, ξ, η)` if `g` is symmetric, nondegenerate, and satisfies
Takahashi's metric compatibility identity `g (φ u) (φ v) = g u v - η u * η v`. -/
def IsPseudoMetric (g : LinearMap.BilinForm ℝ V) : Prop :=
  g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v

/-- Explicit unfolding of `AlmostContactStructure.IsPseudoMetric`. -/
theorem isPseudoMetric_def (g : LinearMap.BilinForm ℝ V) :
    S.IsPseudoMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := Iff.rfl

@[simp, grind =] theorem isPseudoMetric_iff (g : LinearMap.BilinForm ℝ V) :
    S.IsPseudoMetric g ↔
      g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := Iff.rfl

namespace IsPseudoMetric

variable {S} {g : LinearMap.BilinForm ℝ V}

/-- Symmetry of a semi-Riemannian almost contact metric `g`. -/
theorem isSymm (hg : S.IsPseudoMetric g) : g.IsSymm := hg.1

/-- Nondegeneracy of a semi-Riemannian almost contact metric `g`. -/
theorem nondegenerate (hg : S.IsPseudoMetric g) : g.Nondegenerate := hg.2.1

/-- Takahashi's compatibility identity `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
theorem apply_φ_φ (hg : S.IsPseudoMetric g) (u v : V) :
    g (S.φ u) (S.φ v) = g u v - S.η u * S.η v := hg.2.2 u v

/-- Commutativity `g u v = g v u` of a semi-Riemannian almost contact metric `g`. -/
theorem apply_comm (hg : S.IsPseudoMetric g) (u v : V) : g u v = g v u := hg.isSymm.eq u v

/-- Metric duality with the characteristic vector in the right slot: `g u ξ = η u`. -/
theorem apply_ξ_right (hg : S.IsPseudoMetric g) (u : V) : g u S.ξ = S.η u := by
  have h := hg.apply_φ_φ u S.ξ; rw [S.φ_ξ, map_zero, S.η_ξ, mul_one] at h; linarith

/-- Metric duality with the characteristic vector in the left slot: `g ξ u = η u`. -/
theorem apply_ξ_left (hg : S.IsPseudoMetric g) (u : V) : g S.ξ u = S.η u := by
  rw [hg.apply_comm, hg.apply_ξ_right]

/-- The characteristic (Reeb) vector `ξ` is spacelike of unit squared norm: `g ξ ξ = 1`. -/
theorem apply_ξ_ξ (hg : S.IsPseudoMetric g) : g S.ξ S.ξ = 1 := by rw [hg.apply_ξ_right, S.η_ξ]

/-- Every vector in the image of `φ` is `g`-orthogonal to `ξ`: `g (φ u) ξ = 0`. -/
theorem apply_φ_ξ (hg : S.IsPseudoMetric g) (u : V) : g (S.φ u) S.ξ = 0 := by
  rw [hg.apply_ξ_right, S.η_φ]

/-- Symmetric form of `φ`-orthogonality to `ξ`: `g ξ (φ u) = 0`. -/
theorem apply_ξ_φ (hg : S.IsPseudoMetric g) (u : V) : g S.ξ (S.φ u) = 0 := by
  rw [hg.apply_ξ_left, S.η_φ]

/-- Skew-adjointness of `φ` with respect to `g`: `g (φ u) v = -g u (φ v)`. -/
theorem apply_φ_left (hg : S.IsPseudoMetric g) (u v : V) : g (S.φ u) v = -g u (S.φ v) := by
  have h := hg.apply_φ_φ u (S.φ v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, map_add, map_neg, map_smul, smul_eq_mul,
    hg.apply_φ_ξ, mul_zero, add_zero] at h; linarith

/-- Skew-adjointness of `φ` in the right slot: `g u (φ v) = -g (φ u) v`. -/
theorem apply_φ_right (hg : S.IsPseudoMetric g) (u v : V) : g u (S.φ v) = -g (S.φ u) v := by
  rw [hg.apply_φ_left, neg_neg]

/-- Every vector `u` is `g`-orthogonal to `φ u`: `g (φ u) u = 0`. -/
theorem apply_φ_self (hg : S.IsPseudoMetric g) (u : V) : g (S.φ u) u = 0 := by
  have h := hg.apply_φ_left u u; rw [hg.apply_comm u (S.φ u)] at h; linarith

/-- Right-slot orthogonality `g u (φ u) = 0`. -/
theorem apply_self_φ (hg : S.IsPseudoMetric g) (u : V) : g u (S.φ u) = 0 := by
  rw [hg.apply_comm, hg.apply_φ_self]

/-- The contact hyperplane `ker η` coincides with the `g`-orthogonal complement of `ℝ ∙ ξ`. -/
theorem ker_η_eq_orthogonal_span_ξ (hg : S.IsPseudoMetric g) :
    LinearMap.ker S.η = g.orthogonal (ℝ ∙ S.ξ) := by
  ext u
  rw [LinearMap.mem_ker, g.mem_orthogonal_iff]
  constructor
  · intro hu w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.apply_ξ_left, hu, mul_zero]
  · intro h
    simpa [hg.apply_ξ_left] using h S.ξ (Submodule.mem_span_singleton_self S.ξ)

/-- The characteristic line `ℝ ∙ ξ` and contact hyperplane `ker η` form an internal direct sum
decomposition `V = (ℝ ∙ ξ) ⊕ ker η`. -/
theorem isCompl_span_ξ_ker_η (hg : S.IsPseudoMetric g) :
    IsCompl (ℝ ∙ S.ξ) (LinearMap.ker S.η) := by
  rw [hg.ker_η_eq_orthogonal_span_ξ]
  exact g.isCompl_span_singleton_orthogonal_of_isUnit S.ξ (by rw [hg.apply_ξ_ξ]; exact isUnit_one)

/-- Restricting a semi-Riemannian almost contact metric `g` to the contact hyperplane `ker η`
yields a nondegenerate bilinear form. -/
theorem nondegenerate_restrict_ker (hg : S.IsPseudoMetric g) :
    (g.restrict (LinearMap.ker S.η)).Nondegenerate := by
  have hCompl : IsCompl (ℝ ∙ S.ξ) (g.orthogonal (ℝ ∙ S.ξ)) :=
    hg.ker_η_eq_orthogonal_span_ξ ▸ hg.isCompl_span_ξ_ker_η
  rw [hg.ker_η_eq_orthogonal_span_ξ]
  exact g.nondegenerate_restrict_orthogonal_of_isCompl hg.isSymm.isRefl hg.nondegenerate hCompl

/-- If `u` is `g`-null (`g u u = 0`), then `g (φ u) (φ u) = -(η u)^2 ≤ 0` (so `φ u` is null when
`u ∈ ker η` and timelike otherwise). -/
theorem apply_φ_self_of_null (hg : S.IsPseudoMetric g) {u : V} (hu : g u u = 0) :
    g (S.φ u) (S.φ u) = -(S.η u) ^ 2 := by
  rw [hg.apply_φ_φ, hu, zero_sub, sq]

/-- No nonzero `g`-null vector lies in `ker φ`: if `u ≠ 0` and `g u u = 0`, then `φ u ≠ 0`. -/
theorem φ_ne_zero_of_null (hg : S.IsPseudoMetric g) {u : V} (hu0 : u ≠ 0) (hu : g u u = 0) :
    S.φ u ≠ 0 := by
  intro hφ
  have huξ : u = S.η u • S.ξ := by
    have h := S.φ_apply_φ u; rw [hφ, map_zero, neg_add_eq_sub, eq_comm, sub_eq_zero] at h
    exact h.symm
  have hgu : S.η u * S.η u = 0 := by
    have h : g (S.η u • S.ξ) (S.η u • S.ξ) = 0 := huξ ▸ hu
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.apply_ξ_ξ, mul_one] using h
  rw [mul_self_eq_zero.mp hgu, zero_smul] at huξ; exact hu0 huξ

/-- Every nonzero `g`-null vector `u` is linearly independent from its `φ`-image `φ u`. -/
theorem linearIndependent_pair_φ_of_null (hg : S.IsPseudoMetric g) {u : V} (hu0 : u ≠ 0)
    (hu : g u u = 0) : LinearIndependent ℝ ![u, S.φ u] := by
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hc
  have hφc : c 0 • S.φ u + c 1 • (-u + S.η u • S.ξ) = 0 := by
    simpa only [map_add, map_smul, S.φ_apply_φ, map_zero] using congrArg S.φ hc
  have hcomb : (c 0 ^ 2 + c 1 ^ 2) • u = (c 1 ^ 2 * S.η u) • S.ξ := by
    have hdiff : (c 0 ^ 2 + c 1 ^ 2) • u - (c 1 ^ 2 * S.η u) • S.ξ =
        c 0 • (c 0 • u + c 1 • S.φ u) - c 1 • (c 0 • S.φ u + c 1 • (-u + S.η u • S.ξ)) := by
      module
    rw [hc, hφc, smul_zero, smul_zero, sub_self] at hdiff; exact sub_eq_zero.mp hdiff
  have hξ0 : c 1 ^ 2 * S.η u = 0 := by
    have hq := congrArg (fun x ↦ g x x) hcomb
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu, hg.apply_ξ_ξ, mul_zero,
      mul_one] at hq
    exact mul_self_eq_zero.mp hq.symm
  rw [hξ0, zero_smul] at hcomb
  have hsq0 : c 0 ^ 2 + c 1 ^ 2 = 0 := (smul_eq_zero.mp hcomb).resolve_right hu0
  have hc0 : c 0 = 0 := by nlinarith
  have hc1 : c 1 = 0 := by nlinarith
  intro i; fin_cases i <;> [exact hc0; exact hc1]

end IsPseudoMetric
end Pointwise

section FiniteDim
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
namespace IsPseudoMetric
variable {S : AlmostContactStructure V} {g : LinearMap.BilinForm ℝ V}

private theorem sigPos_and_sigNeg_parity_aux (hg : S.IsPseudoMetric g) :
    Odd (sigPos g.toQuadraticMap) ∧ Even (sigNeg g.toQuadraticMap) := by
  let L : Submodule ℝ V := ℝ ∙ S.ξ
  let W : Submodule ℝ V := LinearMap.ker S.η
  let Qline : QuadraticForm ℝ L := (g.restrict L).toQuadraticMap
  let Qker : QuadraticForm ℝ W := (g.restrict W).toQuadraticMap
  have hisom : QuadraticMap.Equivalent (Qline.prod Qker) g.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := Submodule.prodEquivOfIsCompl L W hg.isCompl_span_ξ_ker_η
              map_app' := fun ⟨⟨x, hx⟩, ⟨w, hw⟩⟩ ↦ ?_ }⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hxw : g (c • S.ξ) w = 0 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.apply_ξ_left, LinearMap.mem_ker.mp hw,
        mul_zero]
    have hwx : g w (c • S.ξ) = 0 := by rw [hg.apply_comm, hxw]
    change g (c • S.ξ + w) (c • S.ξ + w) = g (c • S.ξ) (c • S.ξ) + g w w
    simp only [map_add, LinearMap.add_apply, hxw, hwx]; ring
  have hW_even := LinearMap.BilinForm.even_sigPos_and_even_sigNeg_of_sq_eq_neg
    (B := g.restrict W) ⟨fun u v ↦ hg.apply_comm u v⟩ hg.nondegenerate_restrict_ker
    (J := S.kerAlmostComplex.toLinearMap) (fun w ↦ S.kerAlmostComplex.apply_apply w)
    (fun ⟨w₁, hw₁⟩ ⟨w₂, _⟩ ↦ by
      change g (S.φ w₁) (S.φ w₂) = g w₁ w₂
      rw [hg.apply_φ_φ, LinearMap.mem_ker.mp hw₁, zero_mul, sub_zero])
  have hL_posDef : Qline.PosDef := by
    rintro ⟨x, hx⟩ hne; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hc : c ≠ 0 := by rintro rfl; exact hne (Subtype.ext (by simp))
    change 0 < g (c • S.ξ) (c • S.ξ)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hg.apply_ξ_ξ, mul_one]
    exact mul_self_pos.mpr hc
  have ⟨hL_neg, hL_rad⟩ :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qline).1 hL_posDef
  have hL_sum : sigPos Qline + sigNeg Qline = Module.finrank ℝ L :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qline
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hL_rad)
  have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton S.ξ_ne_zero
  have hL_pos : sigPos Qline = 1 := by omega
  rw [← hisom.sigPos_eq, QuadraticForm.sigPos_prod, hL_pos, ← hisom.sigNeg_eq,
    QuadraticForm.sigNeg_prod, hL_neg, zero_add]
  exact ⟨odd_one.add_even hW_even.1, hW_even.2⟩

/-- The negative inertia index `sigNeg` of any semi-Riemannian almost contact metric is even. -/
theorem even_sigNeg (hg : S.IsPseudoMetric g) : Even (sigNeg g.toQuadraticMap) :=
  hg.sigPos_and_sigNeg_parity_aux.2

/-- The positive inertia index `sigPos` of any semi-Riemannian almost contact metric is odd. -/
theorem odd_sigPos (hg : S.IsPseudoMetric g) : Odd (sigPos g.toQuadraticMap) :=
  hg.sigPos_and_sigNeg_parity_aux.1

/-- Every semi-Riemannian almost contact metric on a finite-dimensional real vector space has
inertia indices `sigPos = 2 * p + 1` and `sigNeg = 2 * q` for some `p, q : ℕ`. -/
theorem exists_sigPos_sigNeg (hg : S.IsPseudoMetric g) :
    ∃ p q : ℕ, sigPos g.toQuadraticMap = 2 * p + 1 ∧ sigNeg g.toQuadraticMap = 2 * q := by
  obtain ⟨p, hp⟩ := hg.odd_sigPos; obtain ⟨q, hq⟩ := hg.even_sigNeg; exact ⟨p, q, hp, by omega⟩

end IsPseudoMetric
end FiniteDim

end TauCeti.AlmostContactStructure

/-! ### 3. Smooth Semi-Riemannian Almost Contact Metric Manifolds -/

namespace ContactGeometry

open TauCeti.Manifold

section Definition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **semi-Riemannian (pseudo-Riemannian) almost contact metric structure** `(φ, ξ, η, g)`
on a finite-dimensional smooth manifold `M`, built directly on `TauCeti.AlmostContactStructure`
and `ContMDiffNondegenerateMetric` with compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
structure PseudoAlmostContactMetricStructure where
  /-- The underlying pointwise almost contact structure at each point. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- The smooth symmetric nondegenerate semi-Riemannian metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of `φ` as a section of `Hom(TM, TM)`. -/
  contMDiff_φ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (toAlmostContact x).φ.toContinuousLinearMap)
  /-- Semi-Riemannian almost contact metric compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    metric x ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      metric x u v - (toAlmostContact x).η u * (toAlmostContact x).η v

end Definition

namespace PseudoAlmostContactMetricStructure

section Core

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (S : PseudoAlmostContactMetricStructure I M)

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ

/-- The characteristic (Reeb) vector field `ξ`. -/
@[expose] def ξ (x : M) : TangentSpace I x := (S.toAlmostContact x).ξ

/-- The contact `1`-form `η` at `x : M`. -/
@[expose] def η (x : M) : Module.Dual ℝ (TangentSpace I x) := (S.toAlmostContact x).η

/-- Continuous-linear-map view of `φ` at `x : M`. -/
@[expose] def φCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (S.toAlmostContact x).φ.toContinuousLinearMap

/-- Continuous-linear-map view of `η` at `x : M`, realized via `g(ξ, ·)`. -/
def ηCLM (x : M) : TangentSpace I x →L[ℝ] ℝ := S.metric x (S.ξ x)

/-- Horizontal projection `u ↦ u - η u • ξ = -φ² u` onto `ker(η_x)` at `x : M`. -/
@[expose] def horizProj (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.id - (S.η x).smulRight (S.ξ x)

/-- Explicit definition of `PseudoAlmostContactMetricStructure.φ`. -/
theorem φ_def (x : M) : S.φ x = (S.toAlmostContact x).φ := rfl

/-- Explicit definition of `PseudoAlmostContactMetricStructure.ξ`. -/
theorem ξ_def (x : M) : S.ξ x = (S.toAlmostContact x).ξ := rfl

/-- Explicit definition of `PseudoAlmostContactMetricStructure.η`. -/
theorem η_def (x : M) : S.η x = (S.toAlmostContact x).η := rfl

/-- Explicit definition of `PseudoAlmostContactMetricStructure.φCLM`. -/
theorem φCLM_def (x : M) : S.φCLM x = (S.toAlmostContact x).φ.toContinuousLinearMap := rfl

/-- Explicit definition of `PseudoAlmostContactMetricStructure.ηCLM`. -/
theorem ηCLM_def (x : M) : S.ηCLM x = S.metric x (S.ξ x) := by rfl

/-- Explicit definition of `PseudoAlmostContactMetricStructure.horizProj`. -/
theorem horizProj_def (x : M) : S.horizProj x = LinearMap.id - (S.η x).smulRight (S.ξ x) := rfl

/-- Two semi-Riemannian almost contact metric structures with the same `(φ, ξ, η, g)` are equal. -/
@[ext]
theorem ext {S₁ S₂ : PseudoAlmostContactMetricStructure I M}
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) :
    S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨funext fun x ↦ TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x),
    ContMDiffNondegenerateMetric.ext hg⟩

/-- At every point `x : M`, `S.metric x` is a pointwise semi-Riemannian almost contact metric for
`S.toAlmostContact x`. -/
theorem isPseudoMetric (x : M) : (S.toAlmostContact x).IsPseudoMetric (S.metric x).toBilinForm :=
  ⟨S.metric.symm x, S.metric.nondegenerate x, S.metric_φ_φ x⟩

@[simp, grind =] theorem φCLM_apply (x : M) (u : TangentSpace I x) : S.φCLM x u = S.φ x u := rfl

@[simp, grind =] theorem φ_apply_φ (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u

@[simp, grind =] theorem η_ξ (x : M) : S.η x (S.ξ x) = 1 := (S.toAlmostContact x).η_ξ

@[simp, grind =] theorem φ_ξ (x : M) : S.φ x (S.ξ x) = 0 := (S.toAlmostContact x).φ_ξ

@[simp, grind =] theorem η_φ (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u

@[simp, grind =] theorem metric_apply_ξ (x : M) (u : TangentSpace I x) :
    S.metric x u (S.ξ x) = S.η x u := (S.isPseudoMetric x).apply_ξ_right u

@[simp, grind =] theorem metric_ξ_apply (x : M) (u : TangentSpace I x) :
    S.metric x (S.ξ x) u = S.η x u := (S.isPseudoMetric x).apply_ξ_left u

/-- The characteristic vector field `ξ` has unit squared length `g(ξ, ξ) = 1` at every point. -/
@[grind =] theorem metric_ξ_ξ (x : M) :
    S.metric x (S.ξ x) (S.ξ x) = 1 := (S.isPseudoMetric x).apply_ξ_ξ

/-- Skew-adjointness `g(φ u, v) = -g(u, φ v)` at every point `x : M`. -/
theorem metric_φ_left (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) v = -S.metric x u (S.φ x v) := (S.isPseudoMetric x).apply_φ_left u v

/-- Skew-adjointness in the right slot `g(u, φ v) = -g(φ u, v)` at every point `x : M`. -/
theorem metric_φ_right (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.φ x v) = -S.metric x (S.φ x u) v := (S.isPseudoMetric x).apply_φ_right u v

@[simp, grind =] theorem metric_φ_self (x : M) (u : TangentSpace I x) :
    S.metric x (S.φ x u) u = 0 := (S.isPseudoMetric x).apply_φ_self u

@[simp, grind =] theorem metric_self_φ (x : M) (u : TangentSpace I x) :
    S.metric x u (S.φ x u) = 0 := (S.isPseudoMetric x).apply_self_φ u

/-- Metric compatibility `g(φ u, φ v) = g(u, v) - η(u) η(v)` in terms of `S.φ` and `S.η`. -/
@[simp, grind =] theorem metric_φ_φ' (x : M) (u v : TangentSpace I x) :
    S.metric x (S.φ x u) (S.φ x v) = S.metric x u v - S.η x u * S.η x v := S.metric_φ_φ x u v

@[simp, grind =] theorem ηCLM_apply (x : M) (u : TangentSpace I x) :
    S.ηCLM x u = S.η x u := S.metric_ξ_apply x u

@[simp, grind =] theorem horizProj_apply (x : M) (u : TangentSpace I x) :
    S.horizProj x u = u - S.η x u • S.ξ x := rfl

@[grind =] theorem horizProj_ξ (x : M) : S.horizProj x (S.ξ x) = 0 := by simp [horizProj_apply]

@[grind =] theorem η_horizProj (x : M) (u : TangentSpace I x) :
    S.η x (S.horizProj x u) = 0 := by simp [horizProj_apply]

@[grind =] theorem φ_horizProj (x : M) (u : TangentSpace I x) :
    S.φ x (S.horizProj x u) = S.φ x u := by simp [horizProj_apply]

/-- Decomposition `horizProj u + η(u) • ξ = u` at every point `x : M`. -/
theorem horizProj_add_smul_ξ (x : M) (u : TangentSpace I x) :
    S.horizProj x u + S.η x u • S.ξ x = u := by simp [horizProj_apply]

/-- Applying `φ` to a smooth vector field yields a smooth vector field. -/
theorem contMDiff_φ_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.φ x (X x)) := S.contMDiff_φ.clm_bundle_apply hX

/-- The `1`-form `ηCLM` is a smooth section of the cotangent bundle `T*M`. -/
theorem contMDiff_ηCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.ηCLM x)) :=
  S.metric.contMDiff.clm_bundle_apply S.contMDiff_ξ

/-- Evaluating `η` on a smooth vector field yields a smooth real-valued function. -/
theorem contMDiff_η_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  rw [show (fun x ↦ S.η x (X x)) = fun x ↦ S.metric x (S.ξ x) (X x) from
    funext fun x ↦ (S.metric_ξ_apply x (X x)).symm]
  exact fun x ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((S.contMDiff_ηCLM x).clm_bundle_apply (hX x))).2

/-- At every point `x : M`, the negative inertia index `(S.metric.signature x).2` is even. -/
theorem even_signature_snd (x : M) : Even (S.metric.signature x).2 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [ContMDiffNondegenerateMetric.signature_snd]; exact (S.isPseudoMetric x).even_sigNeg

/-- At every point `x : M`, the positive inertia index `(S.metric.signature x).1` is odd. -/
theorem odd_signature_fst (x : M) : Odd (S.metric.signature x).1 := by
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [ContMDiffNondegenerateMetric.signature_fst]; exact (S.isPseudoMetric x).odd_sigPos

include S in
/-- On any nonempty semi-Riemannian almost contact metric manifold, the model dimension
`finrank ℝ E` is odd. -/
theorem odd_finrank [Nonempty M] : Odd (Module.finrank ℝ E) := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let _ : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have hsum : sigPos (S.metric x).toBilinForm.toQuadraticMap +
      sigNeg (S.metric x).toBilinForm.toQuadraticMap = Module.finrank ℝ E :=
    QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (S.metric x).toBilinForm.toQuadraticMap
      ((S.metric.nondegenerate x).toQuadraticMap
        (LinearMap.BilinForm.isSymm_iff_flip.mp (S.metric.symm x)))
  rw [← hsum]; exact (S.isPseudoMetric x).odd_sigPos.add_even (S.isPseudoMetric x).even_sigNeg

/-- A semi-Riemannian almost contact metric manifold is **indefinite** if both positive and
negative inertia indices are strictly positive at every point `x : M`. -/
def IsIndefinite (S : PseudoAlmostContactMetricStructure I M) : Prop :=
  ∀ x : M, 0 < (S.metric.signature x).1 ∧ 0 < (S.metric.signature x).2

/-- Explicit unfolding of `PseudoAlmostContactMetricStructure.IsIndefinite`. -/
theorem isIndefinite_def :
    S.IsIndefinite ↔ ∀ x : M, 0 < (S.metric.signature x).1 ∧ 0 < (S.metric.signature x).2 := Iff.rfl

@[simp, grind =] theorem isIndefinite_iff :
    S.IsIndefinite ↔ ∀ x : M, 0 < (S.metric.signature x).1 ∧ 0 < (S.metric.signature x).2 := Iff.rfl

/-- Because the negative inertia index is even, every indefinite semi-Riemannian almost contact
metric manifold has metric index `(S.metric.signature x).2 ≥ 2` at every point `x : M` (in
particular, no Lorentzian index-`1` metric can satisfy `g(φ u, φ v) = g(u, v) - η(u) η(v)` with
spacelike Reeb field). -/
theorem two_le_signature_snd_of_isIndefinite {S : PseudoAlmostContactMetricStructure I M}
    (h : S.IsIndefinite) (x : M) : 2 ≤ (S.metric.signature x).2 := by
  obtain ⟨q, hq⟩ := S.even_signature_snd x; have hpos := (h x).2; omega

end Core
end PseudoAlmostContactMetricStructure

/-! ### 4. Canonical Flat Semi-Riemannian Almost Contact Metric Models -/

section FlatModel

/-- Metric sign vector on `Fin (2 * q + 2 * p + 1)`: `-1` on the first `2 * q` timelike indices
`i < 2 * q`, and `+1` on the remaining `2 * p` horizontal spacelike indices together with the
characteristic index `Fin.last (2 * q + 2 * p)`. -/
def flatPseudoSign (p q : ℕ) (i : Fin (2 * q + 2 * p + 1)) : ℝ :=
  if (i : ℕ) < 2 * q then -1 else 1

/-- Explicit definition of `flatPseudoSign`. -/
theorem flatPseudoSign_def (p q : ℕ) (i : Fin (2 * q + 2 * p + 1)) :
    flatPseudoSign p q i = if (i : ℕ) < 2 * q then -1 else 1 := by rfl

@[simp, grind =]
theorem flatPseudoSign_apply (p q : ℕ) (i : Fin (2 * q + 2 * p + 1)) :
    flatPseudoSign p q i = if (i : ℕ) < 2 * q then -1 else 1 := by rfl

private def flatPseudoPhiLin (p q : ℕ) :
    (Fin (2 * q + 2 * p + 1) → ℝ) →ₗ[ℝ] (Fin (2 * q + 2 * p + 1) → ℝ) where
  toFun u i :=
    if h : (i : ℕ) < 2 * q + 2 * p then
      if (i : ℕ) % 2 = 0 then
        -u ⟨(i : ℕ) + 1, by omega⟩
      else
        u ⟨(i : ℕ) - 1, by omega⟩
    else
      0
  map_add' u v := by
    ext i
    by_cases h : (i : ℕ) < 2 * q + 2 * p <;> by_cases he : (i : ℕ) % 2 = 0 <;> simp [h, he]; ring
  map_smul' r u := by
    ext i
    by_cases h : (i : ℕ) < 2 * q + 2 * p <;> by_cases he : (i : ℕ) % 2 = 0 <;> simp [h, he]

private def flatAlmostContactPointwise (p q : ℕ) :
    TauCeti.AlmostContactStructure (Fin (2 * q + 2 * p + 1) → ℝ) where
  φ := flatPseudoPhiLin p q
  ξ := Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * q + 2 * p)) 1
  η := LinearMap.proj (Fin.last (2 * q + 2 * p))
  η_ξ := by simp
  φ_apply_φ u := by
    ext i
    change flatPseudoPhiLin p q (flatPseudoPhiLin p q u) i = -u i + u (Fin.last (2 * q + 2 * p)) *
      Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * q + 2 * p)) (1 : ℝ) i
    dsimp only [flatPseudoPhiLin, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hi : (i : ℕ) < 2 * q + 2 * p
    · have hne : i ≠ Fin.last (2 * q + 2 * p) := fun h ↦ by
        have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega
      rw [Pi.single_eq_of_ne hne, mul_zero, add_zero]
      by_cases he : (i : ℕ) % 2 = 0
      · have hi1 : (i : ℕ) + 1 < 2 * q + 2 * p := by omega
        have he1 : ¬ ((i : ℕ) + 1) % 2 = 0 := by omega
        simp only [hi, ↓reduceDIte, he, ↓reduceIte, hi1, he1]
        exact congrArg (fun k ↦ -u k) (Fin.ext (by dsimp only; omega))
      · have hi1 : (i : ℕ) - 1 < 2 * q + 2 * p := by omega
        have he1 : ((i : ℕ) - 1) % 2 = 0 := by omega
        simp only [hi, ↓reduceDIte, he, ↓reduceIte, hi1, he1]
        exact congrArg (fun k ↦ -u k) (Fin.ext (by dsimp only; omega))
    · have hlast : i = Fin.last (2 * q + 2 * p) := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hlast; simp only [hi, ↓reduceDIte, Pi.single_eq_same, mul_one, neg_add_cancel]

private def flatPseudoBilin (p q : ℕ) :
    LinearMap.BilinForm ℝ (Fin (2 * q + 2 * p + 1) → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∑ i : Fin (2 * q + 2 * p + 1), flatPseudoSign p q i * u i * v i)
    (fun u₁ u₂ v ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext i; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring)
    (fun u v₁ v₂ ↦ by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; ext i; ring)
    (fun c u v ↦ by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; ext i; ring)

private lemma pairSwap_invol {n : ℕ} (j : Fin (2 * n)) :
    (let k : Fin (2 * n) :=
      if h : (j : ℕ) % 2 = 0 then ⟨(j : ℕ) + 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩
    if h : (k : ℕ) % 2 = 0 then ⟨(k : ℕ) + 1, by omega⟩ else ⟨(k : ℕ) - 1, by omega⟩) = j := by
  by_cases h : (j : ℕ) % 2 = 0
  · have h1 : ¬ ((j : ℕ) + 1) % 2 = 0 := by omega
    simp only [h, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega)
  · have h1 : ((j : ℕ) - 1) % 2 = 0 := by omega
    simp only [h, ↓reduceDIte, h1]; exact Fin.ext (by dsimp only; omega)

private def pairSwapEquiv (n : ℕ) : Fin (2 * n) ≃ Fin (2 * n) where
  toFun j := if h : (j : ℕ) % 2 = 0 then ⟨(j : ℕ) + 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩
  invFun j := if h : (j : ℕ) % 2 = 0 then ⟨(j : ℕ) + 1, by omega⟩ else ⟨(j : ℕ) - 1, by omega⟩
  left_inv := pairSwap_invol
  right_inv := pairSwap_invol

private theorem isPseudoMetric_flatPseudoBilin (p q : ℕ) :
    (flatAlmostContactPointwise p q).IsPseudoMetric (flatPseudoBilin p q) := by
  have hsymm : (flatPseudoBilin p q).IsSymm := ⟨fun u v ↦ by
    dsimp only [flatPseudoBilin, LinearMap.mk₂_apply]; congr 1; ext i; ring⟩
  refine ⟨hsymm, bilin_nondegenerate_of_isSymm hsymm fun u hu ↦ ?_, fun u v ↦ ?_⟩
  · ext i
    have hi := hu (Pi.single (M := fun _ ↦ ℝ) i 1)
    dsimp only [flatPseudoBilin, LinearMap.mk₂_apply] at hi
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, mul_zero]) (by simp),
      Pi.single_eq_same, mul_one] at hi
    have hs : flatPseudoSign p q i ≠ 0 := by rw [flatPseudoSign_def]; split_ifs <;> norm_num
    exact (mul_eq_zero.mp hi).resolve_left hs
  · dsimp only [flatPseudoBilin, LinearMap.mk₂_apply, flatAlmostContactPointwise,
      LinearMap.proj_apply]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_φ (w : Fin (2 * q + 2 * p + 1) → ℝ) :
        flatPseudoPhiLin p q w (Fin.last (2 * q + 2 * p)) = 0 := by
      dsimp only [flatPseudoPhiLin, LinearMap.coe_mk, AddHom.coe_mk]
      have hnl : ¬ (Fin.last (2 * q + 2 * p) : ℕ) < 2 * q + 2 * p := by simp
      simp only [hnl, ↓reduceDIte]
    have hlast_s : flatPseudoSign p q (Fin.last (2 * q + 2 * p)) = 1 := by
      rw [flatPseudoSign_def]
      have hnl : ¬ (Fin.last (2 * q + 2 * p) : ℕ) < 2 * q := by simp only [Fin.val_last]; omega
      simp only [hnl, ↓reduceIte]
    simp only [hlast_φ, hlast_s, mul_zero, one_mul, add_zero, add_sub_cancel_right]
    let e : Fin (2 * (q + p)) ≃ Fin (2 * q + 2 * p) := finCongr (by omega)
    let σ : Fin (2 * q + 2 * p) ≃ Fin (2 * q + 2 * p) :=
      e.symm.trans ((pairSwapEquiv (q + p)).trans e)
    have hsign_eq {a b : Fin (2 * q + 2 * p + 1)} (hab : ((a : ℕ) < 2 * q) ↔ ((b : ℕ) < 2 * q)) :
        flatPseudoSign p q a = flatPseudoSign p q b := by
      rw [flatPseudoSign_def, flatPseudoSign_def]
      by_cases hlt : (a : ℕ) < 2 * q <;> [simp [hlt, hab.mp hlt]; simp [hlt, mt hab.mpr hlt]]
    have hterm (j : Fin (2 * q + 2 * p)) :
        flatPseudoSign p q j.castSucc * flatPseudoPhiLin p q u j.castSucc *
            flatPseudoPhiLin p q v j.castSucc =
          flatPseudoSign p q (σ j).castSucc * u (σ j).castSucc * v (σ j).castSucc := by
      have hj : (j : ℕ) < 2 * q + 2 * p := j.isLt
      dsimp only [flatPseudoPhiLin, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc]
      simp only [hj, ↓reduceDIte]
      by_cases he : (j : ℕ) % 2 = 0
      · have hσ : (σ j).castSucc = ⟨(j : ℕ) + 1, by omega⟩ := by ext; simp [σ, e, pairSwapEquiv, he]
        have hs := hsign_eq (a := j.castSucc) (b := ⟨(j : ℕ) + 1, by omega⟩)
          (by simp only [Fin.val_castSucc]; omega)
        simp only [he, ↓reduceIte, hσ, hs]; ring
      · have hσ : (σ j).castSucc = ⟨(j : ℕ) - 1, by omega⟩ := by ext; simp [σ, e, pairSwapEquiv, he]
        have hs := hsign_eq (a := j.castSucc) (b := ⟨(j : ℕ) - 1, by omega⟩)
          (by simp only [Fin.val_castSucc]; omega)
        simp only [he, ↓reduceIte, hσ, hs]
    exact (Finset.sum_congr rfl fun j _ ↦ hterm j).trans
      (Equiv.sum_comp σ fun j ↦ flatPseudoSign p q j.castSucc * u j.castSucc * v j.castSucc)

private def flatTangentCoord (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).continuousLinearMapAt ℝ x)

private theorem flatTangentCoord_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n)
    (u : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    flatTangentCoord n x i u = (u : Fin n → ℝ) i := by
  simp only [flatTangentCoord, TangentBundle.continuousLinearMapAt_model_space]
  rfl

private def flatPseudoModelBilin (p q : ℕ) :
    (Fin (2 * q + 2 * p + 1) → ℝ) →L[ℝ] (Fin (2 * q + 2 * p + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin (2 * q + 2 * p + 1),
    flatPseudoSign p q i • (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

private def flatPseudoTangentBilin (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ) :
    TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x →L[ℝ] ℝ :=
  ∑ i : Fin (2 * q + 2 * p + 1),
    flatPseudoSign p q i •
      (flatTangentCoord (2 * q + 2 * p + 1) x i).smulRight
        (flatTangentCoord (2 * q + 2 * p + 1) x i)

private theorem flatPseudoTangentBilin_apply (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) :
    flatPseudoTangentBilin p q x u v = flatPseudoBilin p q u v := by
  simp only [flatPseudoTangentBilin, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, flatTangentCoord_apply, smul_eq_mul, ← mul_assoc]
  rfl

private theorem flatPseudoTangentBilin_toBilinForm (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ) :
    (flatPseudoTangentBilin p q x).toBilinForm = flatPseudoBilin p q := by
  ext u v; exact flatPseudoTangentBilin_apply p q x u v

/-- The canonical flat smooth semi-Riemannian almost contact metric structure of signature
`(2 * p + 1, 2 * q)` on `Fin (2 * q + 2 * p + 1) → ℝ`: indices `i < 2 * q` carry metric sign `-1`,
indices `2 * q ≤ i < 2 * q + 2 * p` carry metric sign `+1`, the last index
`Fin.last (2 * q + 2 * p)` is the spacelike unit Reeb vector `ξ` with `η u = u (Fin.last _)`, and
on paired indices `(2 * k, 2 * k + 1)` (`k < q + p`), `φ(e_{2k}) = e_{2k+1}` and
`φ(e_{2k+1}) = -e_{2k}`. -/
def flatPseudoAlmostContact (p q : ℕ) :
    PseudoAlmostContactMetricStructure
      𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) (Fin (2 * q + 2 * p + 1) → ℝ) where
  toAlmostContact _ := flatAlmostContactPointwise p q
  metric :=
    { toContMDiffSection :=
        ⟨fun x ↦ flatPseudoTangentBilin p q x, by
          let E := Fin (2 * q + 2 * p + 1) → ℝ
          refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
            (F₁ := E) (V := TangentSpace 𝓘(ℝ, E))
            (F₂ := E →L[ℝ] ℝ) (W := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
            (c := fun _ ↦ flatPseudoModelBilin p q) fun a x hx₁ _ ↦ ?_
          ext u v
          have hsymm_triv (w : E) :
              (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm x w =
                (w : TangentSpace 𝓘(ℝ, E) x) := by
            simpa only [trivializationAt_model_space_apply] using
              (trivializationAt E (TangentSpace 𝓘(ℝ, E)) a).symm_apply_apply_mk hx₁
                (w : TangentSpace 𝓘(ℝ, E) x)
          rw [← tangentBilinFormInCoordinates_def, tangentBilinFormInCoordinates_apply a hx₁,
            hsymm_triv u, hsymm_triv v]
          exact (flatPseudoTangentBilin_apply p q x u v).trans (by
            simp only [flatPseudoModelBilin, sum_apply, smul_apply,
              ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← mul_assoc]
            rfl)⟩
      symm x := flatPseudoTangentBilin_toBilinForm p q x ▸
        (isPseudoMetric_flatPseudoBilin p q).isSymm
      nondegenerate x := flatPseudoTangentBilin_toBilinForm p q x ▸
        (isPseudoMetric_flatPseudoBilin p q).nondegenerate }
  contMDiff_ξ x := by
    rw [contMDiffAt_section_iff]
    refine (contMDiffAt_const (c := (flatAlmostContactPointwise p q).ξ)).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [trivializationAt_model_space_apply]
  contMDiff_φ := by
    let E := Fin (2 * q + 2 * p + 1) → ℝ
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (F₁ := E) (V := TangentSpace 𝓘(ℝ, E))
      (F₂ := E) (W := TangentSpace 𝓘(ℝ, E))
      (c := fun _ ↦ (flatAlmostContactPointwise p q).φ.toContinuousLinearMap) fun a x _ _ ↦ ?_
    ext u
    simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  metric_φ_φ x u v := by
    change flatPseudoTangentBilin p q x _ _ = flatPseudoTangentBilin p q x u v - _
    rw [flatPseudoTangentBilin_apply, flatPseudoTangentBilin_apply]
    exact (isPseudoMetric_flatPseudoBilin p q).apply_φ_φ u v

@[simp, grind =] theorem flatPseudoAlmostContact_metric_apply (p q : ℕ)
    (x : Fin (2 * q + 2 * p + 1) → ℝ) (u v : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) :
    (flatPseudoAlmostContact p q).metric x u v = ∑ i : Fin (2 * q + 2 * p + 1),
      (if (i : ℕ) < 2 * q then (-1 : ℝ) else 1) *
        (u : Fin (2 * q + 2 * p + 1) → ℝ) i * (v : Fin (2 * q + 2 * p + 1) → ℝ) i :=
  flatPseudoTangentBilin_apply p q x u v

/-- Reeb vector field `(flatPseudoAlmostContact p q).ξ x = Pi.single (Fin.last _) 1`. -/
@[grind =] theorem flatPseudoAlmostContact_ξ (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ) :
    ((flatPseudoAlmostContact p q).ξ x : Fin (2 * q + 2 * p + 1) → ℝ) =
      Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * q + 2 * p)) 1 := by rfl

@[simp, grind =] theorem flatPseudoAlmostContact_ξ_apply (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (i : Fin (2 * q + 2 * p + 1)) :
    ((flatPseudoAlmostContact p q).ξ x : Fin (2 * q + 2 * p + 1) → ℝ) i =
      if i = Fin.last (2 * q + 2 * p) then 1 else 0 := by
  change (Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * q + 2 * p)) (1 : ℝ)) i = _
  rw [Pi.single_apply, eq_comm]

@[simp, grind =] theorem flatPseudoAlmostContact_η_apply (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) :
    (flatPseudoAlmostContact p q).η x u =
      (u : Fin (2 * q + 2 * p + 1) → ℝ) (Fin.last (2 * q + 2 * p)) := by rfl

@[simp, grind =] theorem flatPseudoAlmostContact_φ_apply (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) (i : Fin (2 * q + 2 * p + 1)) :
    ((flatPseudoAlmostContact p q).φ x u : Fin (2 * q + 2 * p + 1) → ℝ) i =
      if h : (i : ℕ) < 2 * q + 2 * p then
        if (i : ℕ) % 2 = 0 then -(u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨(i : ℕ) + 1, by omega⟩
        else (u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨(i : ℕ) - 1, by omega⟩
      else 0 := by rfl

/-- Even-index coordinate formula `(φ u)_{2k} = -u_{2k+1}` (`k < q + p`) for
`flatPseudoAlmostContact p q`. -/
theorem flatPseudoAlmostContact_φ_even (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) {k : ℕ} (hk : k < q + p) :
    ((flatPseudoAlmostContact p q).φ x u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨2 * k, by omega⟩ =
      -(u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨2 * k + 1, by omega⟩ := by
  rw [flatPseudoAlmostContact_φ_apply]
  have hlt : 2 * k < 2 * q + 2 * p := by omega
  have hev : (2 * k) % 2 = 0 := by omega
  simp only [hlt, ↓reduceDIte, hev, ↓reduceIte]

/-- Odd-index coordinate formula `(φ u)_{2k+1} = u_{2k}` (`k < q + p`) for
`flatPseudoAlmostContact p q`. -/
theorem flatPseudoAlmostContact_φ_odd (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    (u : TangentSpace 𝓘(ℝ, Fin (2 * q + 2 * p + 1) → ℝ) x) {k : ℕ} (hk : k < q + p) :
    ((flatPseudoAlmostContact p q).φ x u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨2 * k + 1, by omega⟩ =
      (u : Fin (2 * q + 2 * p + 1) → ℝ) ⟨2 * k, by omega⟩ := by
  rw [flatPseudoAlmostContact_φ_apply]
  have hlt : 2 * k + 1 < 2 * q + 2 * p := by omega
  have hod : ¬ (2 * k + 1) % 2 = 0 := by omega
  simp only [hlt, ↓reduceDIte, hod, ↓reduceIte]; rfl

/-- Action of `flatPseudoAlmostContact p q`'s `φ` on an even standard basis vector
`e_{2k} ↦ e_{2k+1}` (`k < q + p`). -/
theorem flatPseudoAlmostContact_φ_single_even (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    {k : ℕ} (hk : k < q + p) :
    ((flatPseudoAlmostContact p q).φ x
      (Pi.single (M := fun _ ↦ ℝ) (⟨2 * k, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1) :
      Fin (2 * q + 2 * p + 1) → ℝ) =
      Pi.single (M := fun _ ↦ ℝ) (⟨2 * k + 1, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1 := by
  funext i
  change flatPseudoPhiLin p q
    (Pi.single (M := fun _ ↦ ℝ) (⟨2 * k, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1) i =
    Pi.single (M := fun _ ↦ ℝ) (⟨2 * k + 1, by omega⟩ : Fin (2 * q + 2 * p + 1)) (1 : ℝ) i
  dsimp only [flatPseudoPhiLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : (i : ℕ) < 2 * q + 2 * p <;> by_cases he : (i : ℕ) % 2 = 0 <;>
    simp only [hi, ↓reduceDIte, he, ↓reduceIte, Pi.single_apply, Fin.ext_iff] <;>
    split_ifs <;> norm_num <;> omega

/-- Action of `flatPseudoAlmostContact p q`'s `φ` on an odd standard basis vector
`e_{2k+1} ↦ -e_{2k}` (`k < q + p`). -/
theorem flatPseudoAlmostContact_φ_single_odd (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ)
    {k : ℕ} (hk : k < q + p) :
    ((flatPseudoAlmostContact p q).φ x
      (Pi.single (M := fun _ ↦ ℝ) (⟨2 * k + 1, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1) :
      Fin (2 * q + 2 * p + 1) → ℝ) =
      -Pi.single (M := fun _ ↦ ℝ) (⟨2 * k, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1 := by
  funext i
  change flatPseudoPhiLin p q
    (Pi.single (M := fun _ ↦ ℝ) (⟨2 * k + 1, by omega⟩ : Fin (2 * q + 2 * p + 1)) 1) i =
    -Pi.single (M := fun _ ↦ ℝ) (⟨2 * k, by omega⟩ : Fin (2 * q + 2 * p + 1)) (1 : ℝ) i
  dsimp only [flatPseudoPhiLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : (i : ℕ) < 2 * q + 2 * p <;> by_cases he : (i : ℕ) % 2 = 0 <;>
    simp only [hi, ↓reduceDIte, he, ↓reduceIte, Pi.single_apply, Fin.ext_iff] <;>
    split_ifs <;> norm_num <;> omega

/-- Expanded metric formula on the canonical `5`-dimensional index-`2` flat model
`flatPseudoAlmostContact 1 1` (`Fin 5 → ℝ`, signature `(3, 2)`). -/
theorem flatPseudoAlmostContact_one_one_metric_apply (x : Fin 5 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x) :
    (flatPseudoAlmostContact 1 1).metric x u v =
      -(u : Fin 5 → ℝ) 0 * (v : Fin 5 → ℝ) 0 - (u : Fin 5 → ℝ) 1 * (v : Fin 5 → ℝ) 1 +
        (u : Fin 5 → ℝ) 2 * (v : Fin 5 → ℝ) 2 + (u : Fin 5 → ℝ) 3 * (v : Fin 5 → ℝ) 3 +
        (u : Fin 5 → ℝ) 4 * (v : Fin 5 → ℝ) 4 := by
  rw [flatPseudoAlmostContact_metric_apply (p := 1) (q := 1), Fin.sum_univ_five]; norm_num; ring

/-- Expanded metric formula on the canonical `7`-dimensional index-`4` flat model
`flatPseudoAlmostContact 1 2` (`Fin 7 → ℝ`, signature `(3, 4)`). -/
theorem flatPseudoAlmostContact_one_two_metric_apply (x : Fin 7 → ℝ)
    (u v : TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) :
    (flatPseudoAlmostContact 1 2).metric x u v =
      -(u : Fin 7 → ℝ) 0 * (v : Fin 7 → ℝ) 0 - (u : Fin 7 → ℝ) 1 * (v : Fin 7 → ℝ) 1 -
        (u : Fin 7 → ℝ) 2 * (v : Fin 7 → ℝ) 2 - (u : Fin 7 → ℝ) 3 * (v : Fin 7 → ℝ) 3 +
        (u : Fin 7 → ℝ) 4 * (v : Fin 7 → ℝ) 4 + (u : Fin 7 → ℝ) 5 * (v : Fin 7 → ℝ) 5 +
        (u : Fin 7 → ℝ) 6 * (v : Fin 7 → ℝ) 6 := by
  rw [flatPseudoAlmostContact_metric_apply (p := 1) (q := 2), Fin.sum_univ_seven]; norm_num; ring

/-- At every point `x`, the canonical flat model `flatPseudoAlmostContact p q` on
`Fin (2 * q + 2 * p + 1) → ℝ` has signature `(2 * p + 1, 2 * q)`. -/
@[simp, grind =]
theorem signature_flatPseudoAlmostContact (p q : ℕ) (x : Fin (2 * q + 2 * p + 1) → ℝ) :
    (flatPseudoAlmostContact p q).metric.signature x = (2 * p + 1, 2 * q) := by
  let N := 2 * q + 2 * p + 1
  let Q : QuadraticForm ℝ (Fin N → ℝ) := (flatPseudoBilin p q).toQuadraticMap
  have hmetric : ((flatPseudoAlmostContact p q).metric x).toBilinForm = flatPseudoBilin p q :=
    flatPseudoTangentBilin_toBilinForm p q x
  have hequiv : QuadraticMap.Equivalent Q
      (QuadraticMap.weightedSumSquares ℝ (flatPseudoSign p q)) := by
    refine ⟨{ toLinearEquiv := LinearEquiv.refl ℝ (Fin N → ℝ), map_app' := fun u ↦ ?_ }⟩
    change QuadraticMap.weightedSumSquares ℝ (flatPseudoSign p q) u = Q u
    rw [QuadraticMap.weightedSumSquares_apply]
    dsimp only [Q, flatPseudoBilin, LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.mk₂_apply,
      smul_eq_mul]
    congr 1; ext i; ring
  let negSet : Set (Fin N) := {i : Fin N | (i : ℕ) < 2 * q}
  have hneg_eq : {i : Fin N | flatPseudoSign p q i < 0} = negSet := by
    ext i; simp only [Set.mem_ofPred_eq, flatPseudoSign_def, negSet]; split_ifs with h <;> simp [h]
  have hpos_eq : {i : Fin N | 0 < flatPseudoSign p q i} = negSetᶜ := by
    ext i; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, flatPseudoSign_def, negSet]
    split_ifs with h <;> simp [h]
  have hneg_card : negSet.ncard = 2 * q := by
    let emb : Fin (2 * q) → Fin N := Fin.castLE (by omega)
    have himg : Set.range emb = negSet := by
      ext i; simp only [Set.mem_range, negSet, Set.mem_ofPred_eq, emb]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hi ↦ ⟨⟨(i : ℕ), hi⟩, Fin.ext rfl⟩⟩
    rw [← himg, Set.ncard_range_of_injective (Fin.castLE_injective (by omega)), Nat.card_fin]
  have hpos_card : negSetᶜ.ncard = 2 * p + 1 := by
    have hsum := Set.ncard_add_ncard_compl negSet
    rw [hneg_card, Nat.card_fin] at hsum; dsimp only [N] at hsum; omega
  have hsigNeg : sigNeg Q = 2 * q := by
    rw [QuadraticForm.sigNeg_of_equiv_weightedSumSquares hequiv, hneg_eq, hneg_card]
  have hsigPos : sigPos Q = 2 * p + 1 := by
    rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares hequiv, hpos_eq, hpos_card]
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, hmetric]; exact hsigPos)
    (by rw [ContMDiffNondegenerateMetric.signature_snd, hmetric]; exact hsigNeg)

/-- The canonical flat semi-Riemannian almost contact metric manifold
`flatPseudoAlmostContact p q` is indefinite if and only if `0 < q`. -/
@[grind =]
theorem isIndefinite_flatPseudoAlmostContact_iff (p q : ℕ) :
    (flatPseudoAlmostContact p q).IsIndefinite ↔ 0 < q := by
  rw [PseudoAlmostContactMetricStructure.isIndefinite_iff]
  refine ⟨fun h ↦ ?_, fun hq x ↦ ?_⟩
  · have h0 := (h 0).2; rw [signature_flatPseudoAlmostContact] at h0; dsimp only at h0; omega
  · rw [signature_flatPseudoAlmostContact]; exact ⟨by omega, by omega⟩

end FlatModel

end ContactGeometry

end
