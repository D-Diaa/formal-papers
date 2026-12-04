module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ConditionalProbability
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Orthogonal Invariance and Uniformity on the Unit Sphere

This module characterizes the uniform probability measure on the Euclidean unit sphere
`S^{d-1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` via invariance under the orthogonal
group `O(d) = Matrix.orthogonalGroup (Fin d) ℝ` and extends this characterization to joint
product factorization and independence for orthogonally equivariant pairs.

## Main declarations

* `PaperLib.ProbabilityTheory.orthSphereAct`: action of `Matrix.orthogonalGroup (Fin d) ℝ` on
  the unit sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`, with `orthSphereAct_def`,
  `coe_orthSphereAct`, `orthSphereAct_one`, `orthSphereAct_mul`, `orthSphereAct_inv`,
  `orthSphereAct_inv_right`, `orthSphereAct_eq_smul`, `continuous_orthSphereAct`,
  `measurable_orthSphereAct`, `measurable_orthSphereAct_left`, `measurable_orthSphereAct_right`,
  and transitivity `exists_orthSphereAct_eq`.
* `PaperLib.ProbabilityTheory.orthProbMeasure`: normalized Haar probability measure on
  `Matrix.orthogonalGroup (Fin d) ℝ`, with `orthProbMeasure_def`,
  `instIsProbabilityMeasureOrthProbMeasure`, `instIsHaarMeasureOrthProbMeasure`,
  `instIsMulLeftInvariantOrthProbMeasure`, `instIsMulRightInvariantOrthProbMeasure`, and orbit
  pushforward `map_orthSphereAct_orthProbMeasure`.
* `PaperLib.ProbabilityTheory.eq_uniformSphereMeasure_of_orth_invariant`,
  `PaperLib.ProbabilityTheory.eq_uniformSphereMeasure_of_linearIsometryEquiv_invariant`:
  uniqueness of `O(d)`-invariant (and `LinearIsometryEquiv`-invariant) probability measures on
  `S^{d-1}`.
* `PaperLib.ProbabilityTheory.map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformSphereMeasure_of_orth_invariant`,
  `PaperLib.ProbabilityTheory.indepFun_of_orth_invariant`,
  `PaperLib.ProbabilityTheory.map_prod_eq_prod_uniformSphereMeasure_of_identDistrib_orth`,
* `PaperLib.ProbabilityTheory` declarations for `LinearIsometryEquiv` and `σ`-algebra
  invariance: `map_prod_eq_prod_uniformSphereMeasure_of_linearIsometryEquiv_invariant`,
  `PaperLib.ProbabilityTheory.hasLaw_uniformSphereMeasure_of_linearIsometryEquiv_invariant`,
  `PaperLib.ProbabilityTheory.indepFun_of_linearIsometryEquiv_invariant`,
  `PaperLib.ProbabilityTheory.indep_comap_of_orth_invariant`: joint product factorization, uniform
  marginal law, and independence (for pairs and sub-`σ`-algebras) under orthogonal invariance.
* `PaperLib.ProbabilityTheory.exists_orth_invariant_uniformSphereMeasure_fin_two`,
  `PaperLib.ProbabilityTheory.exists_dirac_not_orth_invariant_fin_two`: positive witness and
  sharpness counterexample on the unit circle `S¹ ⊆ ℝ²`.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, Springer (1999),
  `doi:10.1007/978-3-662-06400-9`.
* O. Kallenberg, *Foundations of Modern Probability*, Springer (2021),
  `doi:10.1007/978-3-030-61871-1`.
* J. Pitman and M. Yor, *A decomposition of Bessel Bridges*, Probability Theory and Related Fields,
  Springer (1982), `doi:10.1007/bf00532802`.
* A. Göing-Jaeschke and M. Yor, *A survey and some generalizations of Bessel processes*, Bernoulli
  (2003), `doi:10.3150/bj/1068128980`.
* T. Shiga and S. Watanabe, *Bessel diffusions as a one-parameter family of diffusion processes*,
  Probability Theory and Related Fields, Springer (1973), `doi:10.1007/bf00736006`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Orthogonal group action on the unit sphere -/

/-- Action of an orthogonal matrix `g ∈ O(d)` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` via its induced linear isometric equivalence
`Matrix.UnitaryGroup.toLinearIsometryEquiv g`. -/
@[expose]
def orthSphereAct {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin d)), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
      ← mem_sphere_zero_iff_norm]
    exact v.2⟩

/-- Definitional unfolding of `orthSphereAct`. -/
theorem orthSphereAct_def {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct g v =
      ⟨Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin d)), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          ← mem_sphere_zero_iff_norm]
        exact v.2⟩ :=
  rfl

@[simp, grind =]
theorem coe_orthSphereAct {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (orthSphereAct g v : EuclideanSpace ℝ (Fin d)) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv g (v : EuclideanSpace ℝ (Fin d)) :=
  rfl

@[simp, grind =]
theorem orthSphereAct_one {d : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct (1 : Matrix.orthogonalGroup (Fin d) ℝ) v = v :=
  Subtype.ext <| by simp [coe_orthSphereAct]

@[simp, grind =]
theorem orthSphereAct_mul {d : ℕ} (g h : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct (g * h) v = orthSphereAct g (orthSphereAct h v) :=
  Subtype.ext <| by simp [coe_orthSphereAct]

@[simp, grind =]
theorem orthSphereAct_inv {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct g⁻¹ (orthSphereAct g v) = v := by
  rw [← orthSphereAct_mul, inv_mul_cancel, orthSphereAct_one]

@[simp, grind =]
theorem orthSphereAct_inv_right {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct g (orthSphereAct g⁻¹ v) = v := by
  rw [← orthSphereAct_mul, mul_inv_cancel, orthSphereAct_one]

/-- The orthogonal action `orthSphereAct g v` coincides with the `LinearIsometryEquiv` scalar
action on the unit sphere. -/
theorem orthSphereAct_eq_smul {d : ℕ} (g : Matrix.orthogonalGroup (Fin d) ℝ)
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    orthSphereAct g v = Matrix.UnitaryGroup.toLinearIsometryEquiv g • v :=
  Subtype.ext <| by simp [coe_orthSphereAct]

/-- The action of `O(d)` on the unit sphere `S^{d-1}` is jointly continuous in `(g, v)`. -/
theorem continuous_orthSphereAct (d : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ orthSphereAct p.1 p.2) := by
  simpa only [orthSphereAct_eq_smul] using
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere
      (ι := Fin d) (𝕜 := ℝ))

/-- The action of `O(d)` on `S^{d-1}` is jointly measurable in `(g, v)`. -/
@[fun_prop]
theorem measurable_orthSphereAct (d : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ orthSphereAct p.1 p.2) :=
  (continuous_orthSphereAct d).measurable

/-- For each fixed `v ∈ S^{d-1}`, the orbit map `g ↦ orthSphereAct g v` is measurable. -/
@[fun_prop]
theorem measurable_orthSphereAct_left {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measurable (fun g : Matrix.orthogonalGroup (Fin d) ℝ ↦ orthSphereAct g v) :=
  (measurable_orthSphereAct d).comp (measurable_id.prodMk measurable_const)

/-- For each fixed `g ∈ O(d)`, the rotation `v ↦ orthSphereAct g v` is measurable. -/
@[fun_prop]
theorem measurable_orthSphereAct_right {d : ℕ}
    (g : Matrix.orthogonalGroup (Fin d) ℝ) :
    Measurable (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ orthSphereAct g v) :=
  (measurable_orthSphereAct d).comp (measurable_const.prodMk measurable_id)

/-- The orthogonal group `O(d)` acts transitively on the unit sphere `S^{d-1}`. -/
theorem exists_orthSphereAct_eq {d : ℕ}
    (u v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ g : Matrix.orthogonalGroup (Fin d) ℝ, orthSphereAct g u = v := by
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq
    (M := EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) u v
  obtain ⟨g, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective U
  exact ⟨g, by rwa [orthSphereAct_eq_smul]⟩

/-! ### Normalized Haar probability measure on `O(d)` -/

/-- Normalized Haar probability measure on the compact orthogonal group
`O(d) = Matrix.orthogonalGroup (Fin d) ℝ`, obtained by dividing `TauCeti.orthogonalGroupMeasure d`
by its finite positive total mass. -/
@[expose]
def orthProbMeasure (d : ℕ) : Measure (Matrix.orthogonalGroup (Fin d) ℝ) :=
  (TauCeti.orthogonalGroupMeasure d univ)⁻¹ • TauCeti.orthogonalGroupMeasure d

/-- Definitional unfolding of `orthProbMeasure`. -/
theorem orthProbMeasure_def (d : ℕ) :
    orthProbMeasure d =
      (TauCeti.orthogonalGroupMeasure d univ)⁻¹ • TauCeti.orthogonalGroupMeasure d :=
  rfl

private theorem orthogonalGroupMeasure_univ_ne_zero (d : ℕ) :
    TauCeti.orthogonalGroupMeasure d univ ≠ 0 := by
  intro h0
  have hvol := TauCeti.orthogonalGroupVolume_pos d
  rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero] at hvol
  exact lt_irrefl 0 hvol

/-- `orthProbMeasure d` is a probability measure on `O(d)`. -/
instance instIsProbabilityMeasureOrthProbMeasure (d : ℕ) :
    IsProbabilityMeasure (orthProbMeasure d) where
  measure_univ := by
    rw [orthProbMeasure_def, _root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero d) (measure_ne_top _ _)

/-- `orthProbMeasure d` is a Haar measure on `O(d)`. -/
instance instIsHaarMeasureOrthProbMeasure (d : ℕ) :
    (orthProbMeasure d).IsHaarMeasure := by
  rw [orthProbMeasure_def]
  exact Measure.IsHaarMeasure.smul (TauCeti.orthogonalGroupMeasure d)
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (orthogonalGroupMeasure_univ_ne_zero d))

/-- `orthProbMeasure d` is left-invariant under multiplication in `O(d)`. -/
instance instIsMulLeftInvariantOrthProbMeasure (d : ℕ) :
    (orthProbMeasure d).IsMulLeftInvariant :=
  inferInstance

/-- `orthProbMeasure d` is right-invariant under multiplication in the compact group `O(d)`. -/
instance instIsMulRightInvariantOrthProbMeasure (d : ℕ) :
    (orthProbMeasure d).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (orthProbMeasure d)

/-- Pushing the normalized Haar probability measure on `O(d)` forward along the orbit map
`g ↦ orthSphereAct g v` yields the uniform probability measure on `S^{d-1}`, for every
`v ∈ S^{d-1}`. -/
theorem map_orthSphereAct_orthProbMeasure {d : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (orthProbMeasure d).map (fun g ↦ orthSphereAct g v) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  cases d with
  | zero =>
    have h0 : (v : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    have hv := mem_sphere_zero_iff_norm.mp v.2
    rw [h0, norm_zero] at hv
    exact absurd hv zero_ne_one
  | succ n =>
    set e : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
      ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩
    -- First show the pushforward at the last standard basis vector `e` is `uniformSphereMeasure`.
    have he : (orthProbMeasure (n + 1)).map (fun g ↦ orthSphereAct g e) =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1))) := by
      have hfun : (fun g : Matrix.orthogonalGroup (Fin (n + 1)) ℝ ↦ orthSphereAct g e) =
          TauCeti.orthogonalGroupLastColumn n := by
        funext g
        exact Subtype.ext <| by simp [coe_orthSphereAct, e]
      rw [hfun, orthProbMeasure_def,
        Measure.map_smul (hf :=
          (TauCeti.continuous_orthogonalGroupLastColumn n).measurable.aemeasurable),
        TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure,
        TauCeti.orthogonalGroupMeasure_univ_succ,
        TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
        ENNReal.mul_inv (Or.inr (measure_ne_top _ _))
          (Or.inr (orthogonalGroupMeasure_univ_ne_zero n)),
        mul_assoc,
        ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero n) (measure_ne_top _ _),
        mul_one]
    -- Transport from `e` to any `v` using transitivity and right-invariance of `orthProbMeasure`.
    obtain ⟨g₀, hg₀⟩ := exists_orthSphereAct_eq e v
    have hcomp : (fun g ↦ orthSphereAct g v) =
        (fun g ↦ orthSphereAct g e) ∘ (fun g ↦ g * g₀) := by
      funext g
      simp [Function.comp_apply, ← hg₀, orthSphereAct_mul]
    rw [hcomp, ← Measure.map_map (measurable_orthSphereAct_left e) (measurable_mul_const g₀),
      map_mul_right_eq_self, he]

/-! ### Uniqueness of orthogonally invariant probability measures on `S^{d-1}` -/

/-- **Uniqueness of `O(d)`-invariant probability measures on the unit sphere.**
If `μ` is a probability measure on `S^{d-1} ⊆ ℝᵈ` preserved by every orthogonal transformation
`g ∈ O(d)`, then `μ` equals `TauCeti.Probability.uniformSphereMeasure`. (In dimension `d = 0`, the
sphere is empty so no probability measure exists.) -/
theorem eq_uniformSphereMeasure_of_orth_invariant {d : ℕ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ, μ.map (orthSphereAct g) = μ) :
    μ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  ext A hA
  set ν := orthProbMeasure d
  set E : Set (Matrix.orthogonalGroup (Fin d) ℝ ×
      sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (fun p ↦ orthSphereAct p.1 p.2) ⁻¹' A
  have hE : MeasurableSet E := (measurable_orthSphereAct d) hA
  have h_lhs : (ν.prod μ) E = μ A := by
    rw [Measure.prod_apply hE]
    have hslice : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
        μ (Prod.mk g ⁻¹' E) = μ A := fun g ↦ by
      have hpre : Prod.mk g ⁻¹' E = orthSphereAct g ⁻¹' A := rfl
      rw [hpre, ← Measure.map_apply (measurable_orthSphereAct_right g) hA, hμ g]
    simp_rw [hslice]
    rw [lintegral_const, measure_univ, mul_one]
  have h_rhs : (ν.prod μ) E =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A := by
    rw [Measure.prod_apply_symm hE]
    have hslice : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ν ((fun g ↦ (g, v)) ⁻¹' E) =
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A := fun v ↦ by
      have hpre : (fun g ↦ (g, v)) ⁻¹' E = (fun g ↦ orthSphereAct g v) ⁻¹' A := rfl
      rw [hpre, ← Measure.map_apply (measurable_orthSphereAct_left v) hA,
        map_orthSphereAct_orthProbMeasure v]
    simp_rw [hslice]
    rw [lintegral_const, measure_univ, mul_one]
  exact h_lhs.symm.trans h_rhs

/-- **Uniqueness under `LinearIsometryEquiv` invariance.**
If `μ` is a probability measure on `S^{d-1} ⊆ ℝᵈ` preserved by the restriction of every linear
isometric equivalence of `EuclideanSpace ℝ (Fin d)`, then `μ` equals
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem eq_uniformSphereMeasure_of_linearIsometryEquiv_invariant {d : ℕ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure μ]
    (hμ : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      μ.map (Subtype.map U fun x hx ↦ by
        rwa [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          ← mem_sphere_zero_iff_norm]) = μ) :
    μ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  refine eq_uniformSphereMeasure_of_orth_invariant fun g ↦ ?_
  exact hμ (Matrix.UnitaryGroup.toLinearIsometryEquiv g)

/-! ### Joint product factorization and independence for orthogonally equivariant pairs -/

section ProductFactorization

variable {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Joint product factorization under orthogonal invariance.**
If `(X, V)` takes values in `α × S^{d-1}` and the joint law of `(X, g · V)` agrees with that of
`(X, V)` for every `g ∈ O(d)`, then the joint law factors as the product of the law of `X` with
the uniform probability measure on `S^{d-1}`. -/
theorem map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ (X ω, orthSphereAct g (V ω))) = P.map (fun ω ↦ (X ω, V ω))) :
    P.map (fun ω ↦ (X ω, V ω)) =
      (P.map X).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  have hXV : Measurable (fun ω ↦ (X ω, V ω)) := hX.prodMk hV
  refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hXV (hA.prod hB), Measure.map_apply hX hA]
  have hpre : (fun ω ↦ (X ω, V ω)) ⁻¹' (A ×ˢ B) = X ⁻¹' A ∩ V ⁻¹' B := rfl
  rw [hpre]
  by_cases hPA : P (X ⁻¹' A) = 0
  · rw [hPA, zero_mul]
    exact measure_mono_null inter_subset_left hPA
  · have : IsProbabilityMeasure (P[|X ⁻¹' A]) := cond_isProbabilityMeasure hPA
    set μA : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := (P[|X ⁻¹' A]).map V
    have hμA_inv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ, μA.map (orthSphereAct g) = μA := by
      intro g
      ext C hC
      have hgV : Measurable (fun ω ↦ (X ω, orthSphereAct g (V ω))) :=
        hX.prodMk ((measurable_orthSphereAct_right g).comp hV)
      have hmapC := congrArg (fun m ↦ m (A ×ˢ C)) (hinv g)
      rw [Measure.map_apply hgV (hA.prod hC), Measure.map_apply hXV (hA.prod hC)] at hmapC
      have hpre1 : (fun ω ↦ (X ω, orthSphereAct g (V ω))) ⁻¹' (A ×ˢ C) =
          X ⁻¹' A ∩ (orthSphereAct g ∘ V) ⁻¹' C := rfl
      have hpre2 : (fun ω ↦ (X ω, V ω)) ⁻¹' (A ×ˢ C) = X ⁻¹' A ∩ V ⁻¹' C := rfl
      rw [hpre1, hpre2] at hmapC
      rw [Measure.map_apply (measurable_orthSphereAct_right g) hC,
        Measure.map_apply hV ((measurable_orthSphereAct_right g) hC),
        Measure.map_apply hV hC,
        cond_apply (hX hA), cond_apply (hX hA)]
      exact congrArg ((P (X ⁻¹' A))⁻¹ * ·) hmapC
    have hμA_eq : μA =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
      eq_uniformSphereMeasure_of_orth_invariant hμA_inv
    have hB_eval := congrArg (fun m ↦ m B) hμA_eq
    rw [Measure.map_apply hV hB, cond_apply (hX hA)] at hB_eval
    rw [← hB_eval, ← mul_assoc, ENNReal.mul_inv_cancel hPA (measure_ne_top _ _), one_mul]

/-- The spherical component `V` of an orthogonally invariant pair `(X, V)` has the uniform law on
`S^{d-1}`. -/
theorem hasLaw_uniformSphereMeasure_of_orth_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ (X ω, orthSphereAct g (V ω))) = P.map (fun ω ↦ (X ω, V ω))) :
    HasLaw V (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P := by
  refine ⟨hV.aemeasurable, ?_⟩
  have hprod := map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant hX hV hinv
  have hsnd := congrArg (Measure.map Prod.snd) hprod
  rw [Measure.map_map measurable_snd (hX.prodMk hV), Measure.map_snd_prod,
    measure_univ, one_smul] at hsnd
  exact hsnd

/-- In an orthogonally invariant pair `(X, V)`, the variables `X` and `V` are independent. -/
theorem indepFun_of_orth_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      P.map (fun ω ↦ (X ω, orthSphereAct g (V ω))) = P.map (fun ω ↦ (X ω, V ω))) :
    IndepFun X V P := by
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable,
    (hasLaw_uniformSphereMeasure_of_orth_invariant hX hV hinv).map_eq]
  exact map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant hX hV hinv

/-- Identically distributed formulation of joint product factorization under orthogonal
invariance. -/
theorem map_prod_eq_prod_uniformSphereMeasure_of_identDistrib_orth {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      IdentDistrib (fun ω ↦ (X ω, orthSphereAct g (V ω))) (fun ω ↦ (X ω, V ω)) P P) :
    P.map (fun ω ↦ (X ω, V ω)) =
      (P.map X).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant hX hV fun g ↦ (hinv g).map_eq

/-- Joint product factorization under invariance by all linear isometric equivalences of
`EuclideanSpace ℝ (Fin d)`. -/
theorem map_prod_eq_prod_uniformSphereMeasure_of_linearIsometryEquiv_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      IdentDistrib (fun ω ↦ (X ω, U • V ω)) (fun ω ↦ (X ω, V ω)) P P) :
    P.map (fun ω ↦ (X ω, V ω)) =
      (P.map X).prod (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  map_prod_eq_prod_uniformSphereMeasure_of_orth_invariant hX hV fun g ↦ by
    simpa only [orthSphereAct_eq_smul] using
      (hinv (Matrix.UnitaryGroup.toLinearIsometryEquiv g)).map_eq

/-- Uniform spherical marginal law under invariance by all linear isometric equivalences of
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasLaw_uniformSphereMeasure_of_linearIsometryEquiv_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      IdentDistrib (fun ω ↦ (X ω, U • V ω)) (fun ω ↦ (X ω, V ω)) P P) :
    HasLaw V (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) P :=
  hasLaw_uniformSphereMeasure_of_orth_invariant hX hV fun g ↦ by
    simpa only [orthSphereAct_eq_smul] using
      (hinv (Matrix.UnitaryGroup.toLinearIsometryEquiv g)).map_eq

/-- Independence under invariance by all linear isometric equivalences of
`EuclideanSpace ℝ (Fin d)`. -/
theorem indepFun_of_linearIsometryEquiv_invariant {d : ℕ}
    {X : Ω → α} {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hX : Measurable X) (hV : Measurable V)
    (hinv : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      IdentDistrib (fun ω ↦ (X ω, U • V ω)) (fun ω ↦ (X ω, V ω)) P P) :
    IndepFun X V P :=
  indepFun_of_orth_invariant hX hV fun g ↦ by
    simpa only [orthSphereAct_eq_smul] using
      (hinv (Matrix.UnitaryGroup.toLinearIsometryEquiv g)).map_eq

/-- **`σ`-algebra independence under conditional orthogonal invariance.**
If `m ≤ mΩ` is a sub-`σ`-algebra and `V : Ω → S^{d-1}` satisfies
`P (s ∩ (orthSphereAct g ∘ V) ⁻¹' B) = P (s ∩ V ⁻¹' B)` for every `m`-measurable event `s`,
every measurable `B ⊆ S^{d-1}`, and every `g ∈ O(d)`, then `m` and `σ(V)` are independent under
`P` (and `V` has the uniform spherical law). -/
theorem indep_comap_of_orth_invariant {d : ℕ}
    {V : Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hV : Measurable V)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hinv : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) (s : Set Ω),
      MeasurableSet[m] s → ∀ (B : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
        MeasurableSet B →
        P (s ∩ (orthSphereAct g ∘ V) ⁻¹' B) = P (s ∩ V ⁻¹' B)) :
    Indep m (MeasurableSpace.comap V inferInstance) P := by
  -- First identify the marginal law of `V` by taking `s = univ`.
  have hV_law : @Measure.map Ω _ mΩ _ V P =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    refine eq_uniformSphereMeasure_of_orth_invariant fun g ↦ ?_
    ext B hB
    rw [Measure.map_apply (measurable_orthSphereAct_right g) hB,
      @Measure.map_apply Ω _ mΩ _ P V hV _ ((measurable_orthSphereAct_right g) hB),
      @Measure.map_apply Ω _ mΩ _ P V hV _ hB]
    simpa [univ_inter, Set.preimage_comp] using hinv g univ MeasurableSet.univ B hB
  rw [Indep_iff]
  intro s t hs ht
  rcases ht with ⟨B, hB, rfl⟩
  have hPB : P (V ⁻¹' B) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) B := by
    rw [← @Measure.map_apply Ω _ mΩ _ P V hV _ hB, hV_law]
  rw [hPB]
  by_cases hPs : P s = 0
  · rw [hPs, zero_mul]
    exact measure_mono_null inter_subset_left hPs
  · have : IsProbabilityMeasure (P[|s]) := cond_isProbabilityMeasure hPs
    set μs : Measure (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      @Measure.map Ω _ mΩ _ V (P[|s])
    have hμs_inv : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ, μs.map (orthSphereAct g) = μs := by
      intro g
      ext C hC
      rw [Measure.map_apply (measurable_orthSphereAct_right g) hC,
        @Measure.map_apply Ω _ mΩ _ (P[|s]) V hV _ ((measurable_orthSphereAct_right g) hC),
        @Measure.map_apply Ω _ mΩ _ (P[|s]) V hV _ hC,
        cond_apply (hm s hs), cond_apply (hm s hs)]
      exact congrArg ((P s)⁻¹ * ·) (hinv g s hs C hC)
    have hμs_eq : μs =
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
      eq_uniformSphereMeasure_of_orth_invariant hμs_inv
    have hB_eval := congrArg (fun μ ↦ μ B) hμs_eq
    rw [@Measure.map_apply Ω _ mΩ _ (P[|s]) V hV _ hB, cond_apply (hm s hs)] at hB_eval
    rw [← hB_eval, ← mul_assoc, ENNReal.mul_inv_cancel hPs (measure_ne_top _ _), one_mul]

end ProductFactorization

/-! ### Positive witness and sharpness counterexample on `S¹ ⊆ ℝ²` -/

/-- **Positive witness on `S¹ ⊆ ℝ²`.**
The uniform probability measure on the unit circle `S¹ ⊆ ℝ²` is a probability measure preserved
by every `g ∈ O(2)`. -/
theorem exists_orth_invariant_uniformSphereMeasure_fin_two :
    ∃ μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsProbabilityMeasure μ ∧
        (∀ g : Matrix.orthogonalGroup (Fin 2) ℝ, μ.map (orthSphereAct g) = μ) ∧
        μ = TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)),
    inferInstance, fun g ↦ ?_, rfl⟩
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv g).map_uniformSphereMeasure

/-- **Sharpness counterexample on `S¹ ⊆ ℝ²`.**
Without orthogonal invariance, uniqueness fails: the Dirac mass at `e₀ ∈ S¹` is a probability
measure on `S¹` that is neither `O(2)`-invariant nor equal to the uniform measure on `S¹`. -/
theorem exists_dirac_not_orth_invariant_fin_two :
    ∃ μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsProbabilityMeasure μ ∧
        (¬ ∀ g : Matrix.orthogonalGroup (Fin 2) ℝ, μ.map (orthSphereAct g) = μ) ∧
        μ ≠ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  set e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single (0 : Fin 2) 1, by simp⟩
  set e₁ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨EuclideanSpace.single (1 : Fin 2) 1, by simp⟩
  have hne : e₀ ≠ e₁ := by
    intro h
    have h0 := congrArg (fun v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      (v : EuclideanSpace ℝ (Fin 2)) 0) h
    simp [e₀, e₁] at h0
  have hnotinv : ¬ ∀ g : Matrix.orthogonalGroup (Fin 2) ℝ,
      (Measure.dirac e₀).map (orthSphereAct g) = Measure.dirac e₀ := by
    intro hinv
    obtain ⟨g, hg⟩ := exists_orthSphereAct_eq e₀ e₁
    have hmap := hinv g
    rw [Measure.map_dirac' (measurable_orthSphereAct_right g), hg] at hmap
    have heval := congrArg (fun m ↦ m {e₀}) hmap
    simp [Measure.dirac_apply' _ (measurableSet_singleton _), hne.symm] at heval
  refine ⟨Measure.dirac e₀, inferInstance, hnotinv, fun heq ↦ hnotinv fun g ↦ ?_⟩
  rw [heq]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv g).map_uniformSphereMeasure

end PaperLib.ProbabilityTheory

end
