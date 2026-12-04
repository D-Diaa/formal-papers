module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Hodge.DolbeaultPairing
public import PaperLib.Geometry.Riemannian.HodgeDecomposition
public import PaperLib.Meta.Megatheorem

import PaperLib.Geometry.Kahler.KahlerDdbarLemma
import TauCeti.Geometry.Manifold.DeRham.Map
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Compact Kähler $\partial\bar{\partial}$-Lemma and Dinh–Nguyên Global Hodge–Riemann Theory

Canonical `PaperLib` pillar module for global Hodge and Hodge–Riemann theory on compact Hausdorff
Kähler manifolds:

1. **Unconditional finiteness and sharpness/base-case witnesses (`FinitenessAndWitnesses`)**:
   proves finite-dimensionality of real and complex de Rham cohomology on any compact Hausdorff
   Kähler manifold (and of Dolbeault cohomology under `IsDdbarManifold`) under standard Lean axioms
   via the Kähler Riemannian metric `WithMetric` and Riemannian Hodge theory, together with
   `0`-dimensional base cases and the noncompact `ℂ` sharpness counterexample.
2. **Global Kähler $\partial\bar{\partial}$-lemma and Dinh–Nguyên pillar (`Megatheorems`)**:
   - `PaperLib.ComplexGeometry.isDdbarManifold_of_isKahler`: compact Kähler
     $\partial\bar{\partial}$-lemma (Deligne–Griffiths–Morgan–Sullivan 1975, *Invent. Math.* 29,
     245–274, Lemma 5.11; Voisin 2002, *Hodge Theory and Complex Algebraic Geometry I*, Prop. 6.17),
     proved unconditionally via the Kähler identities and compact Hodge theory in
     `PaperLib.Geometry.Kahler.KahlerDdbarLemma`.
   - `PaperLib.ComplexGeometry.dinhNguyen_kahler_hlt_hrr`: Dinh–Nguyên's global Hard Lefschetz and
     Hodge–Riemann theorem for $d$-closed smooth real `(k, k)`-forms taking values in the pointwise
     Hodge–Riemann cone (Dinh–Nguyên 2013, *Illinois J. Math.* 57(1), 121–144, Theorem 1.1).
3. **Cohomological consequences (`Corollaries`)**:
   unconditional finite-dimensionality of `H^{p, q}_{∂bar}(M; ℂ)` and pure Hodge decomposition of
   `complexDeRhamCohomology`, together with the `@[megatheorem_corollary]` combined global HLT +
   HRR + LD theorem `PaperLib.ComplexGeometry.dinhNguyen_kahler_hlt_hrr_ld` (deducing Lefschetz
   decomposition algebraically from `dolbeault_isCompl_of_lefschetz` and
   `IsPointwiseHodgeRiemann.wedge_kahler_sq`).

## Main declarations

- `PaperLib.ComplexGeometry.finiteDimensional_deRhamCohomology_of_isKahler`,
  `PaperLib.ComplexGeometry.finiteDimensional_complexDeRhamCohomology_of_isKahler`,
  `PaperLib.ComplexGeometry.finiteDimensional_dolbeaultCohomology_of_isDdbar_of_isKahler`,
  `PaperLib.ComplexGeometry.isKahler_and_isDdbarManifold_of_subsingleton`,
  `PaperLib.ComplexGeometry.isKahler_and_not_isDdbarManifold_complex`,
  `PaperLib.ComplexGeometry.dolbeault_hrr_zero_zero_kahler`,
  `PaperLib.ComplexGeometry.not_dolbeault_hrr_neg_kahler_pow`,
  `PaperLib.ComplexGeometry.not_bijective_dolbeaultLefschetzMap_zero`.
- `PaperLib.ComplexGeometry.isDdbarManifold_of_isKahler`,
  `PaperLib.ComplexGeometry.dinhNguyen_kahler_hlt_hrr`.
- `PaperLib.ComplexGeometry.finiteDimensional_dolbeaultCohomology_of_isKahler`,
  `PaperLib.ComplexGeometry.isHodgeDecomposition_of_isKahler`,
  `PaperLib.ComplexGeometry.dinhNguyen_kahler_hlt_hrr_ld`.
-/

public section

noncomputable section

open ComplexGeometry Set TauCeti
open TauCeti.SmoothAlmostComplexStructure
open scoped ComplexConjugate ContDiff Manifold TensorProduct Topology TauCeti.ComplexManifold

namespace PaperLib.ComplexGeometry

universe u v

section FiberAccessors

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Fiber of a smooth `m`-form `α` at `x : M` as an alternating `m`-form on the model space `E`. -/
def smoothFormFiber {m : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ m) (x : M) :
    E [⋀^Fin m]→L[ℝ] ℂ :=
  α.1 x

theorem smoothForm_ext_fiber {m : ℕ} {α β : SmoothForm 𝓘(ℝ, E) M ℂ m}
    (h : ∀ (x : M) (v : Fin m → E), smoothFormFiber α x v = smoothFormFiber β x v) : α = β := by
  ext x v; exact h x v

theorem smoothFormFiber_cast {a b : ℕ} (h : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℂ a)
    (x : M) (v : Fin b → E) :
    smoothFormFiber (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) h η) x v =
      smoothFormFiber η x (v ∘ Fin.cast h) := by
  subst h; rfl

theorem smoothFormFiber_wedgeWith {a b : ℕ} (α : SmoothForm 𝓘(ℝ, E) M ℂ a)
    (β : SmoothForm 𝓘(ℝ, E) M ℂ b) (x : M) :
    smoothFormFiber (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β) x =
      TauCeti.wedgeC (smoothFormFiber α x) (smoothFormFiber β x) := by
  ext v
  change (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β).1 x v = _
  simp only [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', TauCeti.wedgeC_def]
  rfl

theorem smoothFormFiber_wedgeProd_zero (ρ : Fin 0 → SmoothTwoForm 𝓘(ℝ, E) M) (x : M) :
    smoothFormFiber (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd ρ)) x =
      TauCeti.constForm 1 := by
  ext v
  have hv0 : v = 0 := funext fun i ↦ Fin.elim0 i
  rw [hv0]
  change (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd ρ)).1 x 0 = 1
  simp

theorem smoothFormFiber_kahlerWedge_zero (x : M) :
    smoothFormFiber
        (kahlerWedgeBottChernForm (E := E) (M := M) (τ := Fin.elim0) (fun i ↦ i.elim0)).1.1 x 0 =
      1 := by
  change (kahlerWedgeBottChernForm (E := E) (M := M) (τ := Fin.elim0)
    (fun i ↦ i.elim0)).1.1.1 x 0 = 1
  simp [coe_kahlerWedgeBottChernForm]

/-- Fiber of a Bott–Chern `(k, k)`-cocycle `Ω` at `x : M` as an alternating `2k`-form on the
model space `E`. -/
def bottChernEvenFiber {k : ℕ} (Ω : TauCeti.BottChern.closedForms E M ℂ k k) (x : M) :
    E [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
  TauCeti.castForm (by omega : k + k = 2 * k) (smoothFormFiber Ω.1.1 x)

@[simp]
theorem bottChernEvenFiber_apply {k : ℕ} (Ω : TauCeti.BottChern.closedForms E M ℂ k k) (x : M)
    (v : Fin (2 * k) → E) :
    bottChernEvenFiber Ω x v = smoothFormFiber Ω.1.1 x (v ∘ Fin.cast (by omega : k + k = 2 * k)) :=
  by rfl

/-- Fiber of `kahlerBottChernForm hσ` at `x : M` as an alternating `2`-form on `E`. -/
def kahlerFormFiber {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    E [⋀^Fin 2]→L[ℝ] ℂ :=
  smoothFormFiber (kahlerBottChernForm hσ).1.1 x

theorem smoothFormFiber_kahlerBottChernForm {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) :
    smoothFormFiber (kahlerBottChernForm hσ).1.1 x = kahlerFormFiber hσ x := by rfl

@[simp]
theorem kahlerFormFiber_eq_smoothFormFiber {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) :
    kahlerFormFiber hσ x = smoothFormFiber (SmoothForm.mapCoeff Complex.ofRealCLM σ) x := by
  ext v
  change (kahlerBottChernForm hσ).1.1.1 x v = _
  rw [coe_kahlerBottChernForm]
  rfl

/-- At every point `x : M`, `kahlerFormFiber hσ x` is strictly `(1, 1)`-positive. -/
theorem isStrictlyPosPPForm_kahlerFormFiber {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahler E) (x : M) :
    TauCeti.IsStrictlyPosPPForm (stdComplexEnd E) 1 (kahlerFormFiber hσ x) := by
  exact isStrictlyPosPPForm_kahlerBottChernForm_fiber hσ x

end FiberAccessors

/-! ### 1. Unconditional Finiteness, Base Cases, and Sharpness Witnesses -/

section FinitenessAndWitnesses

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- On a compact Hausdorff Kähler manifold `(M, σ)`, real de Rham cohomology `H^d_dR(M; ℝ)` is
finite-dimensional in every degree `d` (proved under standard Lean axioms via `WithMetric` and
Riemannian Hodge theory). -/
theorem finiteDimensional_deRhamCohomology_of_isKahler [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (d : ℕ) :
    FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M d) := by
  have _ : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let Φ := TauCeti.WithMetric.diffeomorph g ∞
  have hcard : Fintype.card (Fin (2 * Module.finrank ℂ E)) = Module.finrank ℝ E :=
    TauCeti.card_fin_two_mul_finrank_complex
  have hdf : ∀ x : TauCeti.WithMetric g,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x).IsInvertible := fun x ↦
    Φ.isLocalDiffeomorph.isInvertible_mfderiv (by simp) x
  let og : Manifold.Orientation 𝓘(ℝ, E) (TauCeti.WithMetric g) (Fin (2 * Module.finrank ℂ E)) :=
    (TauCeti.complexManifoldOrientation E M).pullback (Φ.contMDiff.of_le (by simp)) hdf hcard
  have _ : T2Space (TauCeti.WithMetric g) :=
    T2Space.of_injective_continuous (TauCeti.WithMetric.homeomorph g).injective
      (TauCeti.WithMetric.homeomorph g).continuous
  have _ : Module.Finite ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) (TauCeti.WithMetric g) d) :=
    TauCeti.finite_deRhamCohomology_of_orientation og d
  exact Module.Finite.equiv (TauCeti.deRhamCohomology.equivOfDiffeomorph Φ d).symm

/-- On a compact Hausdorff Kähler manifold `(M, σ)`, complex de Rham cohomology `H^d_dR(M; ℂ)` is
finite-dimensional over `ℂ` in every degree `d`. -/
theorem finiteDimensional_complexDeRhamCohomology_of_isKahler [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (d : ℕ) :
    FiniteDimensional ℂ (TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) M d) := by
  have _ : FiniteDimensional ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M d) :=
    finiteDimensional_deRhamCohomology_of_isKahler hσ d
  let bR := Module.finBasis ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M d)
  let e := TauCeti.complexDeRhamCohomology.complexificationEquiv 𝓘(ℝ, E) (M := M) d
  let gen : Fin (Module.finrank ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M d)) →
      TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) M d :=
    fun i ↦ e ((1 : ℂ) ⊗ₜ[ℝ] bR i)
  refine Module.Finite.of_surjective
    (Fintype.linearCombination ℂ gen) (fun x ↦ ?_)
  obtain ⟨t, rfl⟩ := e.surjective x
  refine TensorProduct.inductionOn t (fun z v ↦ ?_)
    (fun u w ⟨cu, hcu⟩ ⟨cw, hcw⟩ ↦ ⟨cu + cw, by rw [map_add, map_add, hcu, hcw]⟩)
  let c : Fin (Module.finrank ℝ (TauCeti.deRhamCohomology 𝓘(ℝ, E) M d)) → ℂ :=
    fun i ↦ z * (bR.repr v i : ℂ)
  refine ⟨c, ?_⟩
  rw [Fintype.linearCombination_apply]
  have hv : v = ∑ i, bR.repr v i • bR i := (bR.sum_repr v).symm
  have htmul : z ⊗ₜ[ℝ] v = ∑ i, (z * (bR.repr v i : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] bR i) := by
    conv_lhs => rw [hv, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Complex.real_smul, mul_comm,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [htmul, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]

/-- On a compact Hausdorff Kähler manifold `(M, σ)` satisfying `IsDdbarManifold E M`, Dolbeault
cohomology `H^{p, q}_{∂bar}(M; ℂ)` is finite-dimensional over `ℂ` in every bidegree `(p, q)`. -/
theorem finiteDimensional_dolbeaultCohomology_of_isDdbar_of_isKahler [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) [TauCeti.IsDdbarManifold E M] (p q : ℕ) :
    FiniteDimensional ℂ (TauCeti.dolbeaultCohomology E M ℂ p q) := by
  have _ : FiniteDimensional ℂ (TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) M (p + q)) :=
    finiteDimensional_complexDeRhamCohomology_of_isKahler hσ (p + q)
  exact Module.Finite.of_injective (TauCeti.dolbeaultToComplexDeRham E M p q)
    (TauCeti.dolbeaultToComplexDeRham_injective p q)

omit [FiniteDimensional ℂ E] in
/-- **Unconditional `0`-dimensional base case**: on any `0`-dimensional complex manifold
(`[Subsingleton E]`), `0` is Kähler and `IsDdbarManifold E M` holds unconditionally. -/
theorem isKahler_and_isDdbarManifold_of_subsingleton [Subsingleton E] :
    (0 : SmoothTwoForm 𝓘(ℝ, E) M).IsKahler E ∧ TauCeti.IsDdbarManifold E M := by
  refine ⟨?_, TauCeti.isDdbarManifold_of_subsingleton⟩
  rw [SmoothTwoForm.isKahler_iff]
  refine ⟨SmoothForm.isClosed_zero, ⟨?_, ?_⟩⟩
  · rw [SmoothTwoForm.invariant_iff]; intro _ _ _; simp
  · rw [SmoothTwoForm.tames_iff]; intro _ v hv; exact (hv (@Subsingleton.elim E _ v 0)).elim

section ConnectedZeroZeroWitnesses

variable [CompactSpace M] [ConnectedSpace M]

private lemma zeroZeroEquiv_unitZeroZeroClosed :
    TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace E M ℂ
        (kahlerWedgeDolbeaultClass (E := E) (M := M) (τ := Fin.elim0) (fun i ↦ i.elim0)) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  rw [kahlerWedgeDolbeaultClass_def, TauCeti.bottChernCohomology.toDolbeault_mk,
    TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace_mk _ x₀]
  simp [coe_kahlerWedgeBottChernForm]

private lemma eq_smul_unit_of_zero_zero (a : TauCeti.dolbeaultCohomology E M ℂ 0 0) :
    ∃ c : ℂ, a = c • kahlerWedgeDolbeaultClass (E := E) (M := M) (τ := Fin.elim0)
      (fun i ↦ i.elim0) := by
  let e := TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace E M ℂ
  refine ⟨e a, e.injective ?_⟩
  rw [map_smul, zeroZeroEquiv_unitZeroZeroClosed, smul_eq_mul, mul_one]

/-- **Unconditional `(0, 0)` Hodge–Riemann positivity** under standard Lean axioms: on a compact
connected Hausdorff `∂∂bar`-manifold `(M, σ)` of complex dimension `n ≥ 1`, the Hodge–Riemann
pairing for `{σ^n}` is strictly positive-definite on `H^{0, 0}_{∂bar}(M; ℂ)`. -/
theorem dolbeault_hrr_zero_zero_kahler [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) [TauCeti.IsDdbarManifold E M] (hn1 : 1 ≤ n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {a : TauCeti.dolbeaultCohomology E M ℂ 0 0} (ha : a ≠ 0) :
    0 < (dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n)
      (kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)) a a).re := by
  obtain ⟨c, rfl⟩ := eq_smul_unit_of_zero_zero a
  have hc : c ≠ 0 := fun h0 ↦ ha (by simp [h0])
  set u0 := kahlerWedgeDolbeaultClass (E := E) (M := M) (τ := Fin.elim0) (fun i ↦ i.elim0)
  set cΩ := kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)
  rw [(dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n) cΩ).map_smul,
    LinearMap.smul_apply, LinearMap.map_smulₛₗ]
  simp only [smul_eq_mul]
  have hu0_conj : TauCeti.dolbeaultCohomology.conjEquiv 0 0 u0 = u0 :=
    conjEquiv_kahlerWedgeDolbeaultClass _
  have hmul : (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ =
      ContinuousLinearMap.mul ℝ ℂ := by ext z w; rfl
  have hc0 : ∀ {m : ℕ} (hm : m = m) (η : SmoothForm 𝓘(ℝ, E) M ℂ m),
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k) hm η = η :=
    fun _ _ ↦ rfl
  have hu0_cup : dolbeaultCup 0 0 0 0 u0 u0 = u0 := by
    dsimp only [u0]
    rw [kahlerWedgeDolbeaultClass_def, TauCeti.bottChernCohomology.toDolbeault_mk, dolbeaultCup_mk]
    refine congrArg (TauCeti.dolbeaultCohomology.mk 0 0) (Subtype.ext (Subtype.ext ?_))
    rw [TauCeti.Dolbeault.closedForms.coe_wedgeWith, coe_wedgeWithType, Submodule.coe_inclusion,
      hc0, hmul]
    refine smoothForm_ext_fiber fun x v ↦ ?_
    rw [smoothFormFiber_wedgeWith, TauCeti.wedgeC_apply_zero_right,
      smoothFormFiber_kahlerWedge_zero, mul_one]
  have hu0_cΩ : dolbeaultCast (Nat.zero_add n) (Nat.zero_add n) (dolbeaultCup 0 0 n n u0 cΩ) =
      cΩ := by
    dsimp only [u0, cΩ]
    rw [kahlerWedgeDolbeaultClass_def, kahlerWedgeDolbeaultClass_def,
      TauCeti.bottChernCohomology.toDolbeault_mk, TauCeti.bottChernCohomology.toDolbeault_mk,
      dolbeaultCup_mk]
    have hcast_z : ∀ (a m : ℕ) (hm : a = m)
        (η : TauCeti.Dolbeault.closedForms E M ℂ a a),
        dolbeaultCast hm hm (TauCeti.dolbeaultCohomology.mk a a η) =
          TauCeti.dolbeaultCohomology.mk m m (hm ▸ η) := by
      rintro a _ rfl η
      exact dolbeaultCast_rfl _
    have hcoe_z : ∀ (a m : ℕ) (hm : a = m)
        (η : TauCeti.Dolbeault.closedForms E M ℂ a a),
        ((hm ▸ η : TauCeti.Dolbeault.closedForms E M ℂ m m)).1.1 =
          LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
            (by omega : a + a = m + m) η.1.1 := by
      rintro a _ rfl η; rfl
    rw [hcast_z (0 + n) n (Nat.zero_add n)]
    refine congrArg (TauCeti.dolbeaultCohomology.mk n n) (Subtype.ext (Subtype.ext ?_))
    rw [hcoe_z (0 + n) n (Nat.zero_add n), TauCeti.Dolbeault.closedForms.coe_wedgeWith,
      coe_wedgeWithType, Submodule.coe_inclusion, Submodule.coe_inclusion, SmoothForm.cast_cast,
      hmul]
    refine smoothForm_ext_fiber fun x v ↦ ?_
    rw [smoothFormFiber_cast, smoothFormFiber_wedgeWith, TauCeti.wedgeC_apply_zero_left,
      smoothFormFiber_kahlerWedge_zero, one_mul]
    exact congrArg _ (by ext i; simp)
  have hval : dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n) cΩ u0 u0 =
      (TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 : ℂ) := by
    rw [dolbeaultHodgeRiemannPairing_apply, hu0_conj, hu0_cup, hu0_cΩ]
    have hpref :
        Complex.I ^ (((0 : ℕ) : ℤ) - (0 : ℕ)) * (-1 : ℂ) ^ ((0 + 0) * (0 + 0 - 1) / 2) = 1 := by
      norm_num
    rw [hpref, one_mul]
    dsimp only [cΩ]
    rw [kahlerWedgeDolbeaultClass_def, TauCeti.bottChernCohomology.toDolbeault_mk,
      dolbeaultTopIntegral_mk, Submodule.coe_inclusion]
    have hprod_eq : LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm 𝓘(ℝ, E) M ℂ k)
        (by omega : n + n = 2 * n) (kahlerWedgeBottChernForm (fun _ : Fin n ↦ hσ)).1.1 =
        SmoothForm.mapCoeff Complex.ofRealCLM (σ.wedgePow n) := by
      rw [coe_kahlerWedgeBottChernForm, SmoothForm.cast_cast, hc0, SmoothTwoForm.wedgeProd_const]
    rw [hprod_eq, integralComplexTopForm_ofReal]
  rw [hval]
  have hcc : c * (conj c * (TauCeti.integralTopForm
      ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
      (σ.wedgePow n).1 : ℂ)) =
      ((Complex.normSq c * TauCeti.integralTopForm
        ((TauCeti.complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 : ℝ) : ℂ) := by
    rw [← mul_assoc, Complex.mul_conj, Complex.ofReal_mul]
  rw [hcc, Complex.ofReal_re]
  exact mul_pos (Complex.normSq_pos.mpr hc) (hσ.mongeAmpereVolume_pos hn hn1)

/-- **Sharpness counterexample (sign flip)**: for `-σ^n` on a compact connected Hausdorff
`∂∂bar`-manifold of dimension `n ≥ 1`, `1 ∈ P^{0, 0}` yet `Re Q_{-σ^n}(1, 1) < 0`. -/
theorem not_dolbeault_hrr_neg_kahler_pow [T2Space M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) [TauCeti.IsDdbarManifold E M] (hn1 : 1 ≤ n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    ∃ a ∈ dolbeaultPrimitiveSubspace (-kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ))
        (kahlerDolbeaultClass hσ) (p := 0) (q := 0),
      a ≠ 0 ∧ (dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n)
        (-kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)) a a).re < 0 := by
  set u0 := kahlerWedgeDolbeaultClass (E := E) (M := M) (τ := Fin.elim0) (fun i ↦ i.elim0)
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have h1 : TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace E M ℂ u0 = 1 :=
      zeroZeroEquiv_unitZeroZeroClosed
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hu0_prim : u0 ∈ dolbeaultPrimitiveSubspace (p := 0) (q := 0)
      (-kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)) (kahlerDolbeaultClass hσ) := by
    rw [mem_dolbeaultPrimitiveSubspace_iff]
    exact dolbeaultCohomology_eq_zero_of_gt hn (Or.inl (by omega)) _
  have hneg : dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n)
      (-kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)) u0 u0 =
      -dolbeaultHodgeRiemannPairing hn (by omega : 0 + 0 + n = n)
        (kahlerWedgeDolbeaultClass (fun _ : Fin n ↦ hσ)) u0 u0 := by
    simp [dolbeaultHodgeRiemannPairing_apply]
  refine ⟨u0, hu0_prim, hu0_ne, ?_⟩
  rw [hneg, Complex.neg_re]
  exact neg_lt_zero.mpr (dolbeault_hrr_zero_zero_kahler hn hn1 hσ hu0_ne)

/-- **Sharpness counterexample (zero class)**: on a compact connected complex manifold, the zero
`(n, n)`-class fails Hard Lefschetz bijectivity in bidegree `(0, 0)`. -/
theorem not_bijective_dolbeaultLefschetzMap_zero {n : ℕ} (_hn : Module.finrank ℂ E = n) :
    ¬ Function.Bijective
      (dolbeaultLefschetzMap (E := E) (M := M) (by omega : 0 + 0 + n = n) 0) := by
  intro hbij
  set u0 := kahlerWedgeDolbeaultClass (E := E) (M := M) (τ := Fin.elim0) (fun i ↦ i.elim0)
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have h1 : TauCeti.dolbeaultCohomology.zeroZeroEquivOfCompactSpace E M ℂ u0 = 1 :=
      zeroZeroEquiv_unitZeroZeroClosed
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have h0 : dolbeaultLefschetzMap (E := E) (M := M) (by omega : 0 + 0 + n = n) 0 u0 =
      dolbeaultLefschetzMap (E := E) (M := M) (by omega : 0 + 0 + n = n) 0 0 := by
    rw [map_zero, dolbeaultLefschetzMap_apply, map_zero, map_zero]
  exact hu0_ne (hbij.1 h0)

end ConnectedZeroZeroWitnesses

end FinitenessAndWitnesses

/-- **Sharpness counterexample (dropping compactness)**: `ℂ` carries the Kähler form
`complexPlaneKahlerForm` and is Hausdorff, yet fails `IsDdbarManifold ℂ ℂ`. -/
theorem isKahler_and_not_isDdbarManifold_complex :
    TauCeti.complexPlaneKahlerForm.IsKahler ℂ ∧ ¬ TauCeti.IsDdbarManifold ℂ ℂ :=
  ⟨TauCeti.isKahler_complexPlaneKahlerForm, TauCeti.not_isDdbarManifold_complex⟩

/-! ### 2. Published Global Kähler Pillars -/

section Megatheorems

/-- **Compact Kähler $\partial\bar{\partial}$-Lemma** (P. Deligne, P. Griffiths, J. Morgan, and
D. Sullivan, *Invent. Math.* 29(3) (1975), 245–274, Lemma 5.11; C. Voisin, *Hodge Theory and
Complex Algebraic Geometry I*, Cambridge Univ. Press, 2002, Prop. 6.17):
every compact Hausdorff complex manifold admitting a smooth Kähler form satisfies the global
$\partial\bar{\partial}$-lemma `IsDdbarManifold E M`. -/
theorem isDdbarManifold_of_isKahler
    {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    TauCeti.IsDdbarManifold E M :=
  PaperLib.Geometry.Kahler.isDdbarManifold_of_isKahler hσ

/-- **Dinh–Nguyên Global Hodge–Riemann Theorem** (T.-C. Dinh and V.-A. Nguyên, *On the Lefschetz
and Hodge-Riemann theorems*, *Illinois J. Math.* 57(1) (2013), 121–144, Theorem 1.1):
on a compact Hausdorff Kähler manifold `(M, σ)` of complex dimension `n` (`p + q + k = n`), if
`Ω` is a smooth `d`-closed real `(k, k)`-form whose fiber `Ω_x` at every `x ∈ M` belongs to the
pointwise Hodge–Riemann cone for bidegree `(p, q)` relative to `σ_x`, then the cohomology class
`{Ω}` satisfies Hard Lefschetz bijectivity and positive-definiteness of the Hodge–Riemann pairing on
`P^{p, q}(M; ℂ)`. -/
megatheorem dinhNguyen_kahler_hlt_hrr
    {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M] {n p q k : ℕ}
    (hn : Module.finrank ℂ E = n) [TauCeti.IsDdbarManifold E M] (hpq : p + q + k = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {Ω : TauCeti.BottChern.closedForms E M ℂ k k}
    (hΩ_real : conjTypeEquiv k k Ω.1 = Ω.1)
    (hHR_pt : ∀ x : M,
      IsPointwiseHodgeRiemann E (kahlerFormFiber hσ x) p q k (bottChernEvenFiber Ω x)) :
    Function.Bijective
      (dolbeaultLefschetzMap hpq
        (TauCeti.bottChernCohomology.toDolbeault k k
          (TauCeti.bottChernCohomology.mk k k Ω))) ∧
      ∀ a ∈ dolbeaultPrimitiveSubspace
          (TauCeti.bottChernCohomology.toDolbeault k k
            (TauCeti.bottChernCohomology.mk k k Ω))
          (kahlerDolbeaultClass hσ),
        a ≠ 0 →
          0 < (dolbeaultHodgeRiemannPairing hn hpq
            (TauCeti.bottChernCohomology.toDolbeault k k
              (TauCeti.bottChernCohomology.mk k k Ω)) a a).re

end Megatheorems

/-! ### 3. Cohomological Corollaries: Finiteness, Pure Hodge Structure, and Full HLT + HRR + LD -/

section Corollaries

variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]

/-- Dolbeault cohomology `H^{p, q}_{∂bar}(M; ℂ)` is finite-dimensional on every compact Hausdorff
Kähler manifold `(M, σ)`. -/
theorem finiteDimensional_dolbeaultCohomology_of_isKahler
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (p q : ℕ) :
    FiniteDimensional ℂ (TauCeti.dolbeaultCohomology E M ℂ p q) := by
  have _ := isDdbarManifold_of_isKahler hσ
  exact finiteDimensional_dolbeaultCohomology_of_isDdbar_of_isKahler hσ p q

/-- Pure Hodge decomposition `H^d_dR(M; ℂ) = ⨁_{p + q = d} H^{p, q}(M; ℂ)` with conjugation
symmetry `H^{p, q}̄ = H^{q, p}` on any compact Hausdorff Kähler manifold `(M, σ)`. -/
theorem isHodgeDecomposition_of_isKahler
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (d : ℕ) :
    TauCeti.Hodge.IsHodgeDecomposition
      (TauCeti.complexDeRhamCohomology.conjugation 𝓘(ℝ, E) M d) (d : ℤ)
      (TauCeti.complexDeRhamCohomology.hodgePiece E M d) := by
  have _ := isDdbarManifold_of_isKahler hσ
  exact TauCeti.complexDeRhamCohomology.isHodgeDecomposition_of_ddbar (E := E) (M := M) d

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma mapCoeff_conj_wedgeWith_khr {m₁ m₂ : ℕ}
    (α : SmoothForm 𝓘(ℝ, E) M ℂ m₁) (β : SmoothForm 𝓘(ℝ, E) M ℂ m₂) :
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ) α β) =
      SmoothForm.wedgeWith ((ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α)
        (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) := by
  ext z w
  simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.wedgeWith_apply]
  change conj ((((m₁.factorial : ℝ) * (m₂.factorial : ℝ))⁻¹) • _) = _
  rw [Complex.real_smul, map_mul, Complex.conj_ofReal, ← Complex.real_smul]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast]
  congr 1
  exact map_mul (starRingEnd ℂ) _ _

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private def wedgeKahlerSqBottChern {k : ℕ}
    (Ω : TauCeti.BottChern.closedForms E M ℂ k k)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    TauCeti.BottChern.closedForms E M ℂ (k + 2) (k + 2) :=
  TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) k k 2 2 Ω
    (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) 1 1 1 1
      (kahlerBottChernForm hσ) (kahlerBottChernForm hσ))

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private def bcToDolbKHR (p q : ℕ) :
    TauCeti.BottChern.closedForms E M ℂ p q →ₗ[ℂ] TauCeti.Dolbeault.closedForms E M ℂ p q :=
  Submodule.inclusion (R := ℂ)
    (TauCeti.BottChern.closedForms_le_dolbeaultClosedForms (E := E) (M := M) (F := ℂ) p q)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma toDolbeault_mk_khr (p q : ℕ) (φ : TauCeti.BottChern.closedForms E M ℂ p q) :
    TauCeti.bottChernCohomology.toDolbeault (E := E) (M := M) (F := ℂ) p q
        (TauCeti.bottChernCohomology.mk p q φ) =
      TauCeti.dolbeaultCohomology.mk p q (bcToDolbKHR p q φ) :=
  TauCeti.bottChernCohomology.toDolbeault_mk p q φ

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma inclusion_wedgeWith_khr (p q r s : ℕ)
    (α : TauCeti.BottChern.closedForms E M ℂ p q)
    (β : TauCeti.BottChern.closedForms E M ℂ r s) :
    bcToDolbKHR (p + r) (q + s)
        (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s α β) =
      TauCeti.Dolbeault.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s
        (bcToDolbKHR p q α) (bcToDolbKHR r s β) :=
  Subtype.ext
    ((TauCeti.BottChern.closedForms.coe_wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s α β).trans
      (TauCeti.Dolbeault.closedForms.coe_wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s
        (bcToDolbKHR p q α) (bcToDolbKHR r s β)).symm)

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma toDolbeault_wedge_khr (p q r s : ℕ)
    (α : TauCeti.BottChern.closedForms E M ℂ p q)
    (β : TauCeti.BottChern.closedForms E M ℂ r s) :
    TauCeti.bottChernCohomology.toDolbeault (p + r) (q + s)
        (TauCeti.bottChernCohomology.mk (p + r) (q + s)
          (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p q r s α β)) =
      dolbeaultCup p q r s
        (TauCeti.bottChernCohomology.toDolbeault p q (TauCeti.bottChernCohomology.mk p q α))
        (TauCeti.bottChernCohomology.toDolbeault r s (TauCeti.bottChernCohomology.mk r s β)) :=
  (toDolbeault_mk_khr (p + r) (q + s) _).trans
    ((congrArg (TauCeti.dolbeaultCohomology.mk (p + r) (q + s))
        (inclusion_wedgeWith_khr p q r s α β)).trans
      ((dolbeaultCup_mk p q r s _ _).symm.trans
        (congrArg₂ (fun u v ↦ dolbeaultCup p q r s u v)
          (toDolbeault_mk_khr p q α).symm (toDolbeault_mk_khr r s β).symm)))

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma toDolbeault_wedgeKahlerSqBottChern {k : ℕ}
    (Ω : TauCeti.BottChern.closedForms E M ℂ k k)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    TauCeti.bottChernCohomology.toDolbeault (k + 2) (k + 2)
        (TauCeti.bottChernCohomology.mk (k + 2) (k + 2) (wedgeKahlerSqBottChern Ω hσ)) =
      dolbeaultCup k k 2 2
        (TauCeti.bottChernCohomology.toDolbeault k k (TauCeti.bottChernCohomology.mk k k Ω))
        (dolbeaultCup 1 1 1 1 (kahlerDolbeaultClass hσ) (kahlerDolbeaultClass hσ)) := by
  dsimp only [wedgeKahlerSqBottChern]
  rw [toDolbeault_wedge_khr k k 2 2, toDolbeault_wedge_khr 1 1 1 1, ← kahlerDolbeaultClass_def]

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma conjTypeEquiv_wedgeKahlerSqBottChern {k : ℕ}
    {Ω : TauCeti.BottChern.closedForms E M ℂ k k}
    (hΩ_real : conjTypeEquiv k k Ω.1 = Ω.1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) :
    conjTypeEquiv (k + 2) (k + 2) (wedgeKahlerSqBottChern Ω hσ).1 =
      (wedgeKahlerSqBottChern Ω hσ).1 := by
  have hmul : ∀ (p : ℕ) (α : TauCeti.BottChern.closedForms E M ℂ p p)
      (q : ℕ) (β : TauCeti.BottChern.closedForms E M ℂ q q),
      conjTypeEquiv p p α.1 = α.1 → conjTypeEquiv q q β.1 = β.1 →
      conjTypeEquiv (p + q) (p + q)
        (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p p q q α β).1 =
        (TauCeti.BottChern.closedForms.wedgeWith (ContinuousLinearMap.mul ℂ ℂ) p p q q α β).1 := by
    intro p α q β hα hβ
    apply Subtype.ext
    have hαx : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α.1.1 = α.1.1 := by
      simpa [coe_conjTypeEquiv] using congrArg Subtype.val hα
    have hβx : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β.1.1 = β.1.1 := by
      simpa [coe_conjTypeEquiv] using congrArg Subtype.val hβ
    have hc1 : ∀ {m : ℕ} (hm : m = m) (η : SmoothForm 𝓘(ℝ, E) M ℂ m),
        LinearEquiv.cast (R := ℝ) (M := fun n ↦ SmoothForm 𝓘(ℝ, E) M ℂ n) hm η = η :=
      fun _ _ ↦ rfl
    rw [coe_conjTypeEquiv, TauCeti.BottChern.closedForms.coe_wedgeWith, coe_wedgeWithType,
      hc1, SmoothForm.mapCoeff_cast, mapCoeff_conj_wedgeWith_khr, hαx, hβx]
  exact hmul k Ω 2 _ hΩ_real (hmul 1 _ 1 _ (conjTypeEquiv_kahlerBottChernForm hσ)
    (conjTypeEquiv_kahlerBottChernForm hσ))

omit [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] in
private lemma fiber_wedgeKahlerSqBottChern {k : ℕ}
    (Ω : TauCeti.BottChern.closedForms E M ℂ k k)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E) (x : M) :
    bottChernEvenFiber (wedgeKahlerSqBottChern Ω hσ) x =
      TauCeti.castForm (by omega)
        (TauCeti.wedgeC (bottChernEvenFiber Ω x)
          (pointwiseWedgePow (kahlerFormFiber hσ x) 2)) := by
  set ωx : E [⋀^Fin 2]→L[ℝ] ℂ := kahlerFormFiber hσ x
  have hmul : (ContinuousLinearMap.mul ℂ ℂ).bilinearRestrictScalars ℝ =
      ContinuousLinearMap.mul ℝ ℂ := by ext z w; rfl
  have hp1 : pointwiseWedgePow ωx 1 = ωx := by
    ext z
    rw [pointwiseWedgePow_def, TauCeti.wedgeTwoProd_succ, TauCeti.wedgeTwoProd_zero,
      TauCeti.castForm_apply]
    exact (TauCeti.wedgeC_apply_zero_left _ ωx z).trans (by simp)
  have hp2 : pointwiseWedgePow ωx 2 = TauCeti.wedgeC ωx ωx := by
    simpa [hp1] using pointwiseWedgePow_add ωx 1 1
  rw [hp2]
  ext v
  have hcast_r : ∀ {a b₁ b₂ : ℕ} (hb : b₁ = b₂)
      (α : SmoothForm 𝓘(ℝ, E) M ℂ a) (β : SmoothForm 𝓘(ℝ, E) M ℂ b₁),
      SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α
          (LinearEquiv.cast (R := ℝ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) hb β) =
        LinearEquiv.cast (R := ℝ) (M := fun m ↦ SmoothForm 𝓘(ℝ, E) M ℂ m) (by omega)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) α β) := by
    rintro _ _ _ rfl _ _; rfl
  have hpw_cast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (φ : E [⋀^Fin a₁]→L[ℝ] ℂ)
      (ψ : E [⋀^Fin 4]→L[ℝ] ℂ) (u : Fin (a₂ + 4) → E),
      TauCeti.wedgeC (TauCeti.castForm ha φ) ψ u =
        TauCeti.wedgeC φ ψ (u ∘ Fin.cast (by omega)) := by
    rintro _ _ rfl _ _ _; rfl
  rw [bottChernEvenFiber_apply, TauCeti.castForm_apply]
  dsimp only [wedgeKahlerSqBottChern]
  rw [TauCeti.BottChern.closedForms.coe_wedgeWith, coe_wedgeWithType,
    TauCeti.BottChern.closedForms.coe_wedgeWith, coe_wedgeWithType, hmul, hcast_r,
    SmoothForm.cast_cast, smoothFormFiber_cast, smoothFormFiber_wedgeWith,
    smoothFormFiber_wedgeWith, smoothFormFiber_kahlerBottChernForm]
  have hb_def : bottChernEvenFiber Ω x =
      TauCeti.castForm (by omega : k + k = 2 * k) (smoothFormFiber Ω.1.1 x) := rfl
  rw [hb_def, hpw_cast]
  exact congrArg _ (by ext i; simp)

/-- **Full Dinh–Nguyên Global HLT, HRR, and LD Theorem**: under the hypotheses of
`dinhNguyen_kahler_hlt_hrr` (with `IsDdbarManifold E M` supplied automatically by
`isDdbarManifold_of_isKahler`), the class `{Ω}` satisfies Hard Lefschetz, Hodge–Riemann positivity
and reality on `P^{p, q}(M; ℂ)`, and `Q_{Ω}`-orthogonal Lefschetz decomposition
`H^{p, q}(M; ℂ) = ({σ} ⌣ H^{p - 1, q - 1}(M; ℂ)) ⊕ P^{p, q}(M; ℂ)`. -/
@[megatheorem_corollary]
theorem dinhNguyen_kahler_hlt_hrr_ld {n p q k : ℕ}
    (hn : Module.finrank ℂ E = n) (hpq : p + q + k = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahler E)
    {Ω : TauCeti.BottChern.closedForms E M ℂ k k}
    (hΩ_real : conjTypeEquiv k k Ω.1 = Ω.1)
    (hHR_pt : ∀ x : M,
      IsPointwiseHodgeRiemann E (kahlerFormFiber hσ x) p q k (bottChernEvenFiber Ω x)) :
    let _ : TauCeti.IsDdbarManifold E M := isDdbarManifold_of_isKahler hσ
    let cΩ := TauCeti.bottChernCohomology.toDolbeault k k (TauCeti.bottChernCohomology.mk k k Ω)
    let cσ := kahlerDolbeaultClass hσ
    Function.Bijective (dolbeaultLefschetzMap hpq cΩ) ∧
      (∀ a ∈ dolbeaultPrimitiveSubspace cΩ cσ, a ≠ 0 →
        (dolbeaultHodgeRiemannPairing hn hpq cΩ a a).im = 0 ∧
          0 < (dolbeaultHodgeRiemannPairing hn hpq cΩ a a).re) ∧
      IsCompl (dolbeaultLefschetzConeRange cσ p q) (dolbeaultPrimitiveSubspace cΩ cσ) ∧
      ∀ a ∈ dolbeaultLefschetzConeRange cσ p q,
        ∀ b ∈ dolbeaultPrimitiveSubspace cΩ cσ,
          dolbeaultHodgeRiemannPairing hn hpq cΩ a b = 0 := by
  let _ : TauCeti.IsDdbarManifold E M := isDdbarManifold_of_isKahler hσ
  set cΩ := TauCeti.bottChernCohomology.toDolbeault k k (TauCeti.bottChernCohomology.mk k k Ω)
  set cσ := kahlerDolbeaultClass hσ
  have hcΩ_conj : TauCeti.dolbeaultCohomology.conjEquiv k k cΩ = cΩ := by
    dsimp only [cΩ]
    rw [TauCeti.dolbeaultCohomology.conjEquiv_toDolbeault, TauCeti.bottChernCohomology.conjEquiv_mk]
    exact congrArg (TauCeti.bottChernCohomology.toDolbeault k k)
      (congrArg (TauCeti.bottChernCohomology.mk k k)
        (Subtype.ext
          ((TauCeti.BottChern.coe_closedFormsConjEquiv k k _).trans hΩ_real)))
  have hcσ_conj : TauCeti.dolbeaultCohomology.conjEquiv 1 1 cσ = cσ :=
    conjEquiv_kahlerDolbeaultClass hσ
  obtain ⟨hHLT, hHRR⟩ := dinhNguyen_kahler_hlt_hrr hn hpq hσ hΩ_real hHR_pt
  have hCompl : IsCompl (dolbeaultLefschetzConeRange cσ p q)
      (dolbeaultPrimitiveSubspace cΩ cσ) := by
    refine dolbeault_isCompl_of_lefschetz hn hpq cΩ cσ fun hp hq ↦ ?_
    rw [← toDolbeault_wedgeKahlerSqBottChern Ω hσ]
    exact (dinhNguyen_kahler_hlt_hrr hn (by omega : (p - 1) + (q - 1) + (k + 2) = n) hσ
      (conjTypeEquiv_wedgeKahlerSqBottChern hΩ_real hσ) fun x ↦ by
        rw [fiber_wedgeKahlerSqBottChern Ω hσ x]
        exact (hHR_pt x).wedge_kahler_sq hp hq).1
  exact ⟨hHLT,
    fun a ha ha0 ↦ ⟨dolbeaultHodgeRiemannPairing_self_im hn hpq hcΩ_conj a, hHRR a ha ha0⟩,
    hCompl,
    fun a ha b hb ↦ dolbeaultHodgeRiemannPairing_cone_primitive_eq_zero hn hpq hcΩ_conj hcσ_conj
      ha hb⟩

end Corollaries

end PaperLib.ComplexGeometry
