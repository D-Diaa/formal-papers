/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.AtiyahBott
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology

import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Dolbeault Invariants, Holomorphic Fixed Points, and Woods Hole Algebra

Under standard Lean axioms, primitives for the Atiyah–Bott–Woods Hole holomorphic Lefschetz
fixed-point formula:
Dolbeault Euler characteristics, holomorphic Lefschetz numbers with coefficient endomorphisms,
complex fixed-point determinants and real nondegeneracy bridges, and algebraic Woods Hole
conjugate-determinant cancellation.

## Main declarations

* `TauCeti.dolbeaultEulerChar`, `TauCeti.holomorphicEulerChar`
* `TauCeti.holomorphicLefschetzNumberCoeff`, `TauCeti.holomorphicLefschetzNumber`
* `TauCeti.holomorphicFixedPointDet`, `TauCeti.IsNondegenerateHolomorphicFixedPt`
* `TauCeti.localLefschetzDet_eq_normSq_holomorphicFixedPointDet`
* `TauCeti.woodsHole_cancellation`, `TauCeti.woodsHole_exteriorPower_cancellation`
-/

@[expose] public section

open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

section DolbeaultInvariants

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (M : Type*) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **Dolbeault Euler characteristic**
$\chi^p(M; F) = \sum_{q=0}^{\dim_{\mathbb{C}} M} (-1)^q
\dim_{\mathbb{C}} H^{p,q}_{\bar\partial}(M; F)$ in holomorphic degree $p$. -/
noncomputable def dolbeaultEulerChar (p : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
    (-1 : ℤ) ^ q * (Module.finrank ℂ (dolbeaultCohomology E M F p q) : ℤ)

theorem dolbeaultEulerChar_def (p : ℕ) :
    dolbeaultEulerChar E M F p =
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℤ) ^ q * (Module.finrank ℂ (dolbeaultCohomology E M F p q) : ℤ) := rfl

/-- The **holomorphic Euler characteristic** $\chi(M; F) = \chi^0(M; F)$. -/
noncomputable def holomorphicEulerChar : ℤ := dolbeaultEulerChar E M F 0

theorem holomorphicEulerChar_def :
    holomorphicEulerChar E M F = dolbeaultEulerChar E M F 0 := rfl

end DolbeaultInvariants

section HolomorphicLefschetzNumber

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The **holomorphic Lefschetz number with coefficient endomorphism**
$L_{\bar\partial}(f, L) = \sum_{q=0}^{\dim_{\mathbb{C}} M} (-1)^q \mathrm{tr}_{\mathbb{C}}\bigl(
L_* \circ f^* \mid H^{0,q}_{\bar\partial}(M; F)\bigr)$. -/
noncomputable def holomorphicLefschetzNumberCoeff (f : M → M)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (L : F →L[ℂ] F) : ℂ :=
  ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
    (-1 : ℂ) ^ q *
      LinearMap.trace ℂ (dolbeaultCohomology E M F 0 q)
        ((dolbeaultCohomology.mapCoeff L 0 q).comp (dolbeaultCohomology.map hf hJ 0 q))

theorem holomorphicLefschetzNumberCoeff_def (f : M → M)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (L : F →L[ℂ] F) :
    holomorphicLefschetzNumberCoeff E f hf hJ L =
      ∑ q ∈ Finset.range (Module.finrank ℂ E + 1),
        (-1 : ℂ) ^ q *
          LinearMap.trace ℂ (dolbeaultCohomology E M F 0 q)
            ((dolbeaultCohomology.mapCoeff L 0 q).comp (dolbeaultCohomology.map hf hJ 0 q)) := rfl

/-- The **scalar holomorphic Lefschetz number** $L_{\bar\partial}(f) = L_{\bar\partial}(f,
\mathrm{id}_{\mathbb{C}})$. -/
noncomputable def holomorphicLefschetzNumber (f : M → M)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) : ℂ :=
  holomorphicLefschetzNumberCoeff E f hf hJ (ContinuousLinearMap.id ℂ ℂ)

theorem holomorphicLefschetzNumber_def (f : M → M)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) :
    holomorphicLefschetzNumber E f hf hJ =
      holomorphicLefschetzNumberCoeff E f hf hJ (ContinuousLinearMap.id ℂ ℂ) := rfl

private theorem dolbeaultCohomology_mapCoeff_smul (c : ℂ) (L : F →L[ℂ] F) (p q : ℕ) :
    dolbeaultCohomology.mapCoeff (E := E) (M := M) (c • L) p q =
      c • dolbeaultCohomology.mapCoeff L p q := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨φ, rfl⟩ := dolbeaultCohomology.mk_surjective p q a
  rw [dolbeaultCohomology.mapCoeff_mk, LinearMap.smul_apply, dolbeaultCohomology.mapCoeff_mk,
    ← map_smul]
  congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; funext x; ext v
  simp [Dolbeault.closedForms.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]

private theorem dolbeaultCohomology_mapCoeff_zero (p q : ℕ) :
    dolbeaultCohomology.mapCoeff (E := E) (M := M) (0 : F →L[ℂ] F) p q = 0 := by
  simpa using dolbeaultCohomology_mapCoeff_smul (E := E) (M := M) 0 (0 : F →L[ℂ] F) p q

/-- For `(id, id)` on a complex manifold with finite-dimensional $H^{0,q}_{\bar\partial}(M; F)$
($0 \le q \le \dim_{\mathbb{C}} M$), `holomorphicLefschetzNumberCoeff` recovers $\chi(M; F)$. -/
theorem holomorphicLefschetzNumberCoeff_id
    (hfin : ∀ q ≤ Module.finrank ℂ E, FiniteDimensional ℂ (dolbeaultCohomology E M F 0 q)) :
    holomorphicLefschetzNumberCoeff E (id : M → M) contMDiff_id
        (isPseudoholomorphic_id (ofComplexManifold E M)) (ContinuousLinearMap.id ℂ F) =
      (holomorphicEulerChar E M F : ℂ) := by
  rw [holomorphicLefschetzNumberCoeff_def, holomorphicEulerChar_def, dolbeaultEulerChar_def]
  push_cast
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have _ : FiniteDimensional ℂ (dolbeaultCohomology E M F 0 q) :=
    hfin q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))
  rw [dolbeaultCohomology.map_id, dolbeaultCohomology.mapCoeff_id, LinearMap.comp_id,
    LinearMap.trace_id]

/-- For `id` on a complex manifold with finite-dimensional $H^{0,q}_{\bar\partial}(M; \mathbb{C})$
($0 \le q \le \dim_{\mathbb{C}} M$), `holomorphicLefschetzNumber` recovers $\chi(M; \mathbb{C})$. -/
theorem holomorphicLefschetzNumber_id
    (hfin : ∀ q ≤ Module.finrank ℂ E, FiniteDimensional ℂ (dolbeaultCohomology E M ℂ 0 q)) :
    holomorphicLefschetzNumber E (id : M → M) contMDiff_id
        (isPseudoholomorphic_id (ofComplexManifold E M)) =
      (holomorphicEulerChar E M ℂ : ℂ) :=
  holomorphicLefschetzNumberCoeff_id E hfin

/-- The zero coefficient endomorphism has vanishing holomorphic Lefschetz number. -/
@[simp]
theorem holomorphicLefschetzNumberCoeff_zero (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f) :
    holomorphicLefschetzNumberCoeff E f hf hJ (0 : F →L[ℂ] F) = 0 := by
  rw [holomorphicLefschetzNumberCoeff_def]
  exact Finset.sum_eq_zero fun q _ ↦ by
    rw [dolbeaultCohomology_mapCoeff_zero, LinearMap.zero_comp, map_zero, mul_zero]

/-- Scaling the coefficient endomorphism by $c \in \mathbb{C}$ scales the holomorphic Lefschetz
number by $c$. -/
theorem holomorphicLefschetzNumberCoeff_smul (f : M → M) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hJ : IsPseudoholomorphic (ofComplexManifold E M) (ofComplexManifold E M) f)
    (c : ℂ) (L : F →L[ℂ] F) :
    holomorphicLefschetzNumberCoeff E f hf hJ (c • L) =
      c * holomorphicLefschetzNumberCoeff E f hf hJ L := by
  rw [holomorphicLefschetzNumberCoeff_def, holomorphicLefschetzNumberCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [dolbeaultCohomology_mapCoeff_smul, LinearMap.smul_comp, map_smul, smul_eq_mul]; ring

end HolomorphicLefschetzNumber

section HolomorphicFixedPoint

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- The **holomorphic fixed-point determinant**
$\det_{\mathbb{C}}(\mathrm{id}_{T_x M} - \partial f_x) \in \mathbb{C}$ of $f : M \to M$ at a
fixed point $x : \{x // f\,x = x\}$ on a complex manifold modelled on `E`. -/
noncomputable def holomorphicFixedPointDet (f : M → M) (x : {x // f x = x}) : ℂ :=
  LinearMap.det (LinearMap.id - fixedPointDerivative 𝓘(ℂ, E) f x)

theorem holomorphicFixedPointDet_def (f : M → M) (x : {x // f x = x}) :
    holomorphicFixedPointDet E f x =
      LinearMap.det (LinearMap.id - fixedPointDerivative 𝓘(ℂ, E) f x) := rfl

/-- A point $x \in M$ is a **nondegenerate holomorphic fixed point** of $f : M \to M$ when
$f(x) = x$ and $\det_{\mathbb{C}}(\mathrm{id}_{T_x M} - \partial f_x) \neq 0$. -/
def IsNondegenerateHolomorphicFixedPt (f : M → M) (x : M) : Prop :=
  ∃ hx : f x = x, holomorphicFixedPointDet E f ⟨x, hx⟩ ≠ 0

theorem isNondegenerateHolomorphicFixedPt_def (f : M → M) (x : M) :
    IsNondegenerateHolomorphicFixedPt E f x =
      (∃ hx : f x = x, holomorphicFixedPointDet E f ⟨x, hx⟩ ≠ 0) := rfl

@[grind =]
theorem isNondegenerateHolomorphicFixedPt_iff (f : M → M) (x : M) :
    IsNondegenerateHolomorphicFixedPt E f x ↔
      ∃ hx : f x = x, holomorphicFixedPointDet E f ⟨x, hx⟩ ≠ 0 := Iff.rfl

/-- **Real-to-complex fixed-point determinant bridge.** At a fixed point $x$ where $f$ is complex
differentiable, $\delta_{\mathbb{R}}(f, x) = |\det_{\mathbb{C}}(\mathrm{id}_{T_x M} -
\partial f_x)|^2$. -/
theorem localLefschetzDet_eq_normSq_holomorphicFixedPointDet {f : M → M}
    (x : {x // f x = x}) (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x.1) :
    localLefschetzDet 𝓘(ℝ, E) f x = Complex.normSq (holomorphicFixedPointDet E f x) := by
  let B : E →ₗ[ℂ] E :=
    ((tangentSpaceCastModel 𝓘(ℂ, E) (f x.1) : _ →L[ℂ] E) ∘L mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) f x.1 ∘L
      ((tangentSpaceCastModel 𝓘(ℂ, E) x.1).symm : E →L[ℂ] _)).toLinearMap
  let eC : TangentSpace 𝓘(ℂ, E) x.1 ≃ₗ[ℂ] E := (tangentSpaceCastModel 𝓘(ℂ, E) x.1).toLinearEquiv
  let eR : TangentSpace 𝓘(ℝ, E) x.1 ≃ₗ[ℝ] E := (tangentSpaceCastModel 𝓘(ℝ, E) x.1).toLinearEquiv
  have hC : (eC : _ →ₗ[ℂ] _) ∘ₗ (LinearMap.id - fixedPointDerivative 𝓘(ℂ, E) f x) ∘ₗ
      (eC.symm : _ →ₗ[ℂ] _) = LinearMap.id - B := by
    ext v
    have hfx : tangentSpaceCastModel 𝓘(ℂ, E) (f x.1) = tangentSpaceCastModel 𝓘(ℂ, E) x.1 := by
      rw [x.2]
    simp [eC, B, hfx]; rfl
  have hR : (eR : _ →ₗ[ℝ] _) ∘ₗ (LinearMap.id - fixedPointDerivative 𝓘(ℝ, E) f x) ∘ₗ
      (eR.symm : _ →ₗ[ℝ] _) = (LinearMap.id : E →ₗ[ℝ] E) - B.restrictScalars ℝ := by
    ext v
    have hfx : tangentSpaceCastModel 𝓘(ℝ, E) (f x.1) = tangentSpaceCastModel 𝓘(ℝ, E) x.1 := by
      rw [x.2]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, map_sub, LinearEquiv.apply_symm_apply,
      LinearMap.sub_apply, LinearMap.id_apply]
    congr 1
    refine Eq.trans ?_ (DFunLike.congr_fun (hf.mfderiv_restrictScalars ℝ) v)
    simp [eR, hfx, fixedPointDerivative_apply]; rfl
  rw [localLefschetzDet_def, holomorphicFixedPointDet_def, ← LinearMap.det_conj _ eR, hR,
    ← LinearMap.det_conj _ eC, hC]
  exact det_id_sub_restrictScalars_real B

/-- At a nondegenerate holomorphic fixed point where $f$ is complex differentiable, the real local
Lefschetz determinant is strictly positive. -/
theorem IsNondegenerateHolomorphicFixedPt.localLefschetzDet_pos {f : M → M} {x : M}
    (hx : IsNondegenerateHolomorphicFixedPt E f x) (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) :
    0 < localLefschetzDet 𝓘(ℝ, E) f ⟨x, hx.1⟩ := by
  rw [localLefschetzDet_eq_normSq_holomorphicFixedPointDet E ⟨x, hx.1⟩ hf]
  exact Complex.normSq_pos.mpr hx.2

/-- At a nondegenerate holomorphic fixed point where $f$ is complex differentiable, the real local
Lefschetz sign equals $+1$. -/
theorem IsNondegenerateHolomorphicFixedPt.localLefschetzSign_eq_one {f : M → M} {x : M}
    (hx : IsNondegenerateHolomorphicFixedPt E f x) (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) :
    localLefschetzSign 𝓘(ℝ, E) f ⟨x, hx.1⟩ = 1 :=
  localLefschetzSign_of_pos (hx.localLefschetzDet_pos E hf)

/-- On a finite-dimensional complex manifold, every nondegenerate holomorphic fixed point where $f$
is complex differentiable is a nondegenerate fixed point of the underlying real manifold. -/
theorem IsNondegenerateHolomorphicFixedPt.isNondegenerateFixedPt_real [FiniteDimensional ℂ E]
    {f : M → M} {x : M} (hx : IsNondegenerateHolomorphicFixedPt E f x)
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) :
    IsNondegenerateFixedPt 𝓘(ℝ, E) f x := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  exact (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨x, hx.1⟩
    (hf.restrictScalars ℝ)).mpr (hx.localLefschetzDet_pos E hf).ne'

/-- On a finite-dimensional complex manifold, at any point where $f$ is complex differentiable,
holomorphic fixed-point nondegeneracy is equivalent to real fixed-point nondegeneracy. -/
theorem isNondegenerateHolomorphicFixedPt_iff_isNondegenerateFixedPt_real [FiniteDimensional ℂ E]
    {f : M → M} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) :
    IsNondegenerateHolomorphicFixedPt E f x ↔ IsNondegenerateFixedPt 𝓘(ℝ, E) f x := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine ⟨fun hx ↦ hx.isNondegenerateFixedPt_real E hf, fun hreal ↦ ?_⟩
  have hdet : localLefschetzDet 𝓘(ℝ, E) f ⟨x, hreal.isFixedPt⟩ ≠ 0 :=
    (isNondegenerateFixedPt_iff_localLefschetzDet_ne_zero ⟨x, hreal.isFixedPt⟩
      (hf.restrictScalars ℝ)).mp hreal
  rw [localLefschetzDet_eq_normSq_holomorphicFixedPointDet E ⟨x, hreal.isFixedPt⟩ hf] at hdet
  exact ⟨hreal.isFixedPt, fun h0 ↦ hdet (by rw [h0, map_zero])⟩

end HolomorphicFixedPoint

section WoodsHoleAlgebra

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Casting $\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}})$ into $\mathbb{C}$ factors as
$\det_{\mathbb{C}}(\mathrm{id}_W - B) \cdot \overline{\det_{\mathbb{C}}(\mathrm{id}_W - B)}$. -/
theorem ofReal_det_id_sub_restrictScalars_real (B : W →ₗ[ℂ] W) :
    ((LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) : ℝ) : ℂ) =
      LinearMap.det (LinearMap.id - B) * starRingEnd ℂ (LinearMap.det (LinearMap.id - B)) := by
  rw [det_id_sub_restrictScalars_real, Complex.mul_conj]

/-- **Algebraic Woods Hole cancellation**: when $\det_{\mathbb{C}}(\mathrm{id}_W - B) \neq 0$,
$\overline{\det_{\mathbb{C}}(\mathrm{id}_W - B)} / \det_{\mathbb{R}}(\mathrm{id}_W -
B_{\mathbb{R}}) = (\det_{\mathbb{C}}(\mathrm{id}_W - B))^{-1}$. -/
theorem woodsHole_cancellation (B : W →ₗ[ℂ] W) (hdet : LinearMap.det (LinearMap.id - B) ≠ 0) :
    starRingEnd ℂ (LinearMap.det (LinearMap.id - B)) /
        ((LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) : ℝ) : ℂ) =
      (LinearMap.det (LinearMap.id - B))⁻¹ := by
  rw [ofReal_det_id_sub_restrictScalars_real]
  have hconj : starRingEnd ℂ (LinearMap.det (LinearMap.id - B)) ≠ 0 := by simpa using hdet
  field_simp

/-- **Exterior-power Woods Hole cancellation**: on finite-dimensional $W$ with
$\det_{\mathbb{C}}(\mathrm{id}_W - B) \neq 0$, the alternating conjugate dual exterior-power trace
divided by $\det_{\mathbb{R}}(\mathrm{id}_W - B_{\mathbb{R}})$ equals
$(\det_{\mathbb{C}}(\mathrm{id}_W - B))^{-1}$. -/
theorem woodsHole_exteriorPower_cancellation [FiniteDimensional ℂ W] (B : W →ₗ[ℂ] W)
    (hdet : LinearMap.det (LinearMap.id - B) ≠ 0) :
    (∑ q ∈ Finset.range (Module.finrank ℂ W + 1),
        (-1 : ℂ) ^ q *
          starRingEnd ℂ (LinearMap.trace ℂ (⋀[ℂ]^q (Module.Dual ℂ W))
            (exteriorPower.map q (Module.Dual.transpose B)))) /
        ((LinearMap.det ((LinearMap.id : W →ₗ[ℝ] W) - B.restrictScalars ℝ) : ℝ) : ℂ) =
      (LinearMap.det (LinearMap.id - B))⁻¹ := by
  have hsum :
      (∑ q ∈ Finset.range (Module.finrank ℂ W + 1),
        (-1 : ℂ) ^ q *
          starRingEnd ℂ (LinearMap.trace ℂ (⋀[ℂ]^q (Module.Dual ℂ W))
            (exteriorPower.map q (Module.Dual.transpose B)))) =
        starRingEnd ℂ (LinearMap.det (LinearMap.id - B)) := by
    rw [← alternating_sum_trace_exteriorPower_dualMap B, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_mul, map_pow, map_neg, map_one]
  rw [hsum]; exact woodsHole_cancellation B hdet

end WoodsHoleAlgebra

end TauCeti
