module

public import PaperLib.AlgebraicGeometry.Curves.BrillNoether
public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism

import Mathlib.Data.Sym.Card
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.AntiEquivalence
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Genus

/-!
# Function-Field and Two-Chart Bridges for Maximal Quadric Rank

This module provides algebraic bridges reducing maximal quadric rank existence statements on
`TauCeti.AlgebraicGeometry.RegularProperCurveCat k` to constructions on function fields and pairs
of integrally closed affine coordinate rings:

1. `PaperLib.AlgebraicGeometry.finrank_range_riemannRochMulLinearMap_eq_finrank_span` and
   `PaperLib.AlgebraicGeometry.finrank_range_mul_self_le`: identify the rank of the quadratic
   Riemann–Roch multiplication map `L(D) ⊗_k L(D) → L(2D)` with the dimension of the pairwise
   product span `riemannRochMulSpan (TauCeti.riemannRochSpace D)` and bound it above by
   `min ((r + 2).choose 2) (TauCeti.Divisor.dim (D + D))`.
2. `PaperLib.AlgebraicGeometry.exists_regularProperCurve_of_functionField`: transports a function
   field `F / k` and a divisor `D : TauCeti.Divisor k F` of arbitrary genus `g`, degree `d`,
   Riemann–Roch dimensions `ℓ(D) = r + 1`, `ℓ(2D) = m`, and maximal quadratic multiplication
   lower bound to a regular proper curve `C : RegularProperCurveCat k` via
   `TauCeti.AlgebraicGeometry.twoChartModel`.
3. `PaperLib.AlgebraicGeometry.riemannRochSpace_nsmul_poles_eq_twoChartGlobalSections`,
   `PaperLib.AlgebraicGeometry.genus_eq_of_twoChartGlobalSections_hilbertPoly`, and
   `PaperLib.AlgebraicGeometry.exists_regularProperCurve_of_twoChartSubalgebras`: identify
   `L(n (t)_∞)` with `{f ∈ A₀ | t⁻¹ ^ n * f ∈ A₁}` for two integrally closed chart subalgebras
   `A₀, A₁ ⊆ F` integral over `k[t]` and `k[t⁻¹]` with fraction field `F`, read off the genus
   from the asymptotic Hilbert polynomial via high-degree Riemann–Roch, and lift a maximal
   quadric rank witness to `RegularProperCurveCat k`.

## Main definitions

* `PaperLib.AlgebraicGeometry.riemannRochMulSpan`
* `PaperLib.AlgebraicGeometry.twoChartGlobalSections`

## Main results

* `PaperLib.AlgebraicGeometry.finrank_range_riemannRochMulLinearMap_eq_finrank_span`
* `PaperLib.AlgebraicGeometry.finrank_range_mul_self_le`
* `PaperLib.AlgebraicGeometry.exists_regularProperCurve_of_functionField`
* `PaperLib.AlgebraicGeometry.riemannRochSpace_nsmul_poles_eq_twoChartGlobalSections`
* `PaperLib.AlgebraicGeometry.genus_eq_of_twoChartGlobalSections_hilbertPoly`
* `PaperLib.AlgebraicGeometry.exists_regularProperCurve_of_twoChartSubalgebras`

## References

* E. Arbarello, M. Cornalba, P. A. Griffiths, and J. Harris, *Geometry of Algebraic Curves*,
  Vol. I, Grundlehren der mathematischen Wissenschaften **267**, Springer, New York, 1985,
  DOI `10.1007/978-1-4757-5323-3`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  **254**, Springer, Berlin, 2009, DOI `10.1007/978-3-540-76878-4`.
* M. L. Green, *Koszul cohomology and the geometry of projective varieties*, J. Differential Geom.
  **19** (1984), no. 1, 125–171, DOI `10.4310/jdg/1214438426`.
* G. Farkas, *Koszul divisors on moduli spaces of curves*, Amer. J. Math. **131** (2009), no. 3,
  819–867, DOI `10.1353/ajm.0.0053`.
-/

public section

open scoped IntermediateField TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

open scoped PaperLib.AlgebraicGeometry.Curves

section QuadricSpanBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `k`-linear span in `F` of pairwise products of sections in a `k`-subspace `V ⊆ F`. -/
noncomputable def riemannRochMulSpan (V : Submodule k F) : Submodule k F :=
  Submodule.span k {z : F | ∃ f ∈ V, ∃ g ∈ V, z = f * g}

/-- Definitional expansion of `riemannRochMulSpan V` as the `k`-linear span of pairwise products
from `V`. -/
theorem riemannRochMulSpan_def (V : Submodule k F) :
    riemannRochMulSpan V = Submodule.span k {z : F | ∃ f ∈ V, ∃ g ∈ V, z = f * g} := by
  rfl

/-- The image of the quadratic Riemann–Roch multiplication map `L(D) ⊗_k L(D) → L(2D)` has the
same `k`-dimension as the subspace of `F` spanned by pairwise products of functions in `L(D)`. -/
theorem finrank_range_riemannRochMulLinearMap_eq_finrank_span (D : TauCeti.Divisor k F) :
    Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
      Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace D)) := by
  have hmap :
      Submodule.map (TauCeti.riemannRochSpace (D + D)).subtype
          (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        riemannRochMulSpan (TauCeti.riemannRochSpace D) := by
    rw [riemannRochMulSpan_def]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine TensorProduct.inductionOn t
        (fun f g ↦ Submodule.subset_span ⟨f, f.2, g, g.2, rfl⟩)
        (fun x y hx hy ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ hx hy)
    · rw [Submodule.span_le]
      rintro z ⟨f, hf, g, hg, rfl⟩
      exact ⟨TauCeti.Divisor.riemannRochMulLinearMap D D (⟨f, hf⟩ ⊗ₜ[k] ⟨g, hg⟩),
        ⟨⟨f, hf⟩ ⊗ₜ[k] ⟨g, hg⟩, rfl⟩, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq

/-- Symmetric upper bound for quadratic Riemann–Roch multiplication rank via `Sym2`: for an
algebraic function field `F / k` and a divisor `D` with `ℓ(D) = r + 1`, the image of
`L(D) ⊗_k L(D) → L(2D)` has dimension at most `min ((r + 2).choose 2) (ℓ(2D))`. -/
theorem finrank_range_mul_self_le (hF : TauCeti.IsFunctionField k F)
    (D : TauCeti.Divisor k F) {r : ℕ} (hD : TauCeti.Divisor.dim D = r + 1) :
    Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) ≤
      min ((r + 2).choose 2) (TauCeti.Divisor.dim (D + D)) := by
  have := TauCeti.finiteDimensional_riemannRochSpace hF D
  have := TauCeti.finiteDimensional_riemannRochSpace hF (D + D)
  refine le_min ?_ (by rw [TauCeti.Divisor.dim_def]; exact Submodule.finrank_le _)
  let b : Module.Basis (Fin (r + 1)) k (TauCeti.riemannRochSpace D) :=
    Module.finBasisOfFinrankEq k _ (by rwa [← TauCeti.Divisor.dim_def])
  let pairVal : Sym2 (Fin (r + 1)) → TauCeti.riemannRochSpace (D + D) :=
    Sym2.lift ⟨fun i j ↦ TauCeti.Divisor.riemannRochMulLinearMap D D (b i ⊗ₜ[k] b j),
      fun i j ↦ Subtype.ext (mul_comm (b i : F) (b j : F))⟩
  let φ : (Sym2 (Fin (r + 1)) → k) →ₗ[k] TauCeti.riemannRochSpace (D + D) :=
    { toFun := fun v ↦ ∑ p : Sym2 (Fin (r + 1)), v p • pairVal p
      map_add' := fun v w ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by simp [mul_smul, Finset.smul_sum] }
  have hmem_pair : ∀ i j : Fin (r + 1),
      TauCeti.Divisor.riemannRochMulLinearMap D D (b i ⊗ₜ[k] b j) ∈ LinearMap.range φ := by
    intro i j
    classical
    refine ⟨fun q ↦ if q = s(i, j) then 1 else 0, ?_⟩
    simp [φ, pairVal]
  have hle : LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D) ≤ LinearMap.range φ := by
    rintro _ ⟨t, rfl⟩
    refine TensorProduct.inductionOn t (fun f g ↦ ?_)
      (fun x y hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
    rw [← b.sum_repr f, ← b.sum_repr g, TensorProduct.sum_tmul, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    have hterm : TauCeti.Divisor.riemannRochMulLinearMap D D
        (((b.repr f) i • b i) ⊗ₜ[k] ((b.repr g) j • b j)) =
        ((b.repr f) i * (b.repr g) j) •
          TauCeti.Divisor.riemannRochMulLinearMap D D (b i ⊗ₜ[k] b j) := by
      ext
      simp only [TauCeti.Divisor.riemannRochMulLinearMap_tmul, SetLike.val_smul,
        Algebra.smul_def, map_mul]
      ring
    rw [hterm]
    exact Submodule.smul_mem _ _ (hmem_pair i j)
  calc Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D))
      ≤ Module.finrank k (LinearMap.range φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (Sym2 (Fin (r + 1)) → k) := LinearMap.finrank_range_le φ
    _ = Fintype.card (Sym2 (Fin (r + 1))) := Module.finrank_fintype_fun_eq_card k
    _ = (r + 2).choose 2 := by rw [Sym2.card, Fintype.card_fin]

end QuadricSpanBridge

section CurveModelBridge

/-- **Function-field to regular-proper-curve bridge**: given an algebraic function field `F / k`
over an algebraically closed field `k` and a divisor `D` of genus `g`, degree `d`, `ℓ(D) = r + 1`,
`ℓ(2D) = m`, and quadratic multiplication rank at least `min ((r + 2).choose 2) m`, the two-chart
model of `F` realizes a regular proper curve `C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k`
with a divisor `D_C` having the same invariants and maximal quadratic multiplication rank
`min ((r + 2).choose 2) m`. -/
theorem exists_regularProperCurve_of_functionField
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type u} [Field F] [Algebra k F] (hF : TauCeti.IsFunctionField k F)
    {g d r m : ℕ} (D : TauCeti.Divisor k F)
    (hgen : TauCeti.genus k F = g)
    (hdeg : TauCeti.Divisor.degree D = (d : ℤ))
    (hdimD : TauCeti.Divisor.dim D = r + 1)
    (hdim2D : TauCeti.Divisor.dim (D + D) = m)
    (hrk : min ((r + 2).choose 2) m ≤
      Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace D))) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D_C : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = g ∧
      TauCeti.Divisor.degree D_C = (d : ℤ) ∧
      TauCeti.Divisor.dim D_C = r + 1 ∧
      TauCeti.Divisor.dim (D_C + D_C) = m ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D_C D_C)) =
        min ((r + 2).choose 2) m := by
  obtain ⟨x, hxt⟩ := hF.exists_transcendental
  have hx : x ≠ 0 := hxt.ne_zero
  let C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k :=
    { toScheme := TauCeti.AlgebraicGeometry.twoChartModel hF hx
      isCurveOver := TauCeti.AlgebraicGeometry.twoChartModel.isCurveOver hxt }
  have hk : IsIntegrallyClosedIn k F :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F))
  have := TauCeti.AlgebraicGeometry.twoChartModel.isProper (hF := hF) (hx := hx)
  have := TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_trivial_of_isProper k
    (X := TauCeti.AlgebraicGeometry.twoChartModel hF hx)
    (TauCeti.AlgebraicGeometry.twoChartModel.topologicalKrullDim_eq_one hxt)
  have hgenC : C.toScheme.genus k = g :=
    (TauCeti.AlgebraicGeometry.twoChartModel.genus_eq_genus hxt hk).trans hgen
  let e : C.toScheme.functionField ≃ₐ[k] F :=
    TauCeti.AlgebraicGeometry.twoChartModel.functionFieldEquiv hxt
  let τ : F ≃+* C.toScheme.functionField := e.symm.toRingEquiv
  have hτ : ∀ c : k, τ (algebraMap k F c) =
      algebraMap k C.toScheme.functionField ((RingEquiv.refl k) c) := e.symm.commutes
  let π := TauCeti.Place.equivOfRingEquiv (RingEquiv.refl k) τ hτ
  let D_C : TauCeti.Divisor k C.toScheme.functionField := Finsupp.domCongr π D
  have hD_add : D_C + D_C = Finsupp.domCongr π (D + D) := (map_add (Finsupp.domCongr π) D D).symm
  have hdegC : TauCeti.Divisor.degree D_C = (d : ℤ) :=
    (TauCeti.Divisor.degree_domCongr_equivOfRingEquiv (RingEquiv.refl k) τ hτ D).trans hdeg
  have hdimDC : TauCeti.Divisor.dim D_C = r + 1 :=
    (TauCeti.Divisor.dim_domCongr_equivOfRingEquiv (RingEquiv.refl k) τ hτ D).trans hdimD
  have hdim2DC : TauCeti.Divisor.dim (D_C + D_C) = m := by
    rw [hD_add]
    exact (TauCeti.Divisor.dim_domCongr_equivOfRingEquiv (RingEquiv.refl k) τ hτ (D + D)).trans
      hdim2D
  have hspan_eq :
      Submodule.map e.symm.toLinearMap (riemannRochMulSpan (TauCeti.riemannRochSpace D)) =
        riemannRochMulSpan (TauCeti.riemannRochSpace D_C) := by
    rw [riemannRochMulSpan_def, riemannRochMulSpan_def, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
      refine ⟨e.symm f, ?_, e.symm g, ?_, map_mul e.symm f g⟩
      · exact (TauCeti.mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff
          (RingEquiv.refl k) τ hτ D f).mpr hf
      · exact (TauCeti.mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff
          (RingEquiv.refl k) τ hτ D g).mpr hg
    · rintro ⟨f', hf', g', hg', rfl⟩
      refine ⟨e f' * e g', ⟨e f', ?_, e g', ?_, rfl⟩, ?_⟩
      · have hf'' : τ (e f') ∈ TauCeti.riemannRochSpace D_C := by
          change e.symm (e f') ∈ TauCeti.riemannRochSpace D_C
          simpa using hf'
        exact (TauCeti.mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff
          (RingEquiv.refl k) τ hτ D (e f')).mp hf''
      · have hg'' : τ (e g') ∈ TauCeti.riemannRochSpace D_C := by
          change e.symm (e g') ∈ TauCeti.riemannRochSpace D_C
          simpa using hg'
        exact (TauCeti.mem_riemannRochSpace_domCongr_equivOfRingEquiv_iff
          (RingEquiv.refl k) τ hτ D (e g')).mp hg''
      · simp
  have hrk_eq :
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D_C D_C)) =
        Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace D)) := by
    rw [finrank_range_riemannRochMulLinearMap_eq_finrank_span, ← hspan_eq]
    exact LinearEquiv.finrank_map_eq e.symm.toLinearEquiv _
  have hle : Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D_C D_C)) ≤
      min ((r + 2).choose 2) m := by
    rw [← hdim2DC]
    exact finrank_range_mul_self_le C.isCurveOver.isFunctionField D_C hdimDC
  have hge : min ((r + 2).choose 2) m ≤
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D_C D_C)) := by
    rw [hrk_eq]
    exact hrk
  exact ⟨C, D_C, hgenC, hdegC, hdimDC, hdim2DC, le_antisymm hle hge⟩

end CurveModelBridge

section TwoChartSubalgebraBridge

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `k`-vector space `{f ∈ A₀ | t⁻¹ ^ n * f ∈ A₁}` of global sections of `𝒪(n (t)_∞)`
associated with two chart subalgebras `A₀, A₁ ⊆ F`. -/
def twoChartGlobalSections (t : F) (A₀ A₁ : Subalgebra k F) (n : ℕ) : Submodule k F where
  carrier := {f : F | f ∈ A₀ ∧ t⁻¹ ^ n * f ∈ A₁}
  add_mem' {a b} ha hb := ⟨A₀.add_mem ha.1 hb.1, by rw [mul_add]; exact A₁.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨A₀.zero_mem, by rw [mul_zero]; exact A₁.zero_mem⟩
  smul_mem' c {a} ha :=
    ⟨A₀.smul_mem ha.1 c, by rw [mul_smul_comm]; exact A₁.smul_mem ha.2 c⟩

/-- Membership characterization for `twoChartGlobalSections t A₀ A₁ n`: `f ∈ A₀` and
`t⁻¹ ^ n * f ∈ A₁`. -/
theorem mem_twoChartGlobalSections_iff {t : F} {A₀ A₁ : Subalgebra k F} {n : ℕ} {f : F} :
    f ∈ twoChartGlobalSections t A₀ A₁ n ↔ f ∈ A₀ ∧ t⁻¹ ^ n * f ∈ A₁ := by
  rfl

/-- An integrally closed subalgebra `A ⊆ F` with fraction field `F` that contains `k[x]` and is
integral over `k[x]` coincides with `integralClosure k[x] F`. -/
private theorem mem_subalgebra_iff_mem_integralClosure_adjoin {x : F} {A : Subalgebra k F}
    (hxA : x ∈ A) (hA_int : ∀ a ∈ A, _root_.IsIntegral (Algebra.adjoin k {x}) a)
    (hA_ic : IsIntegrallyClosed A) (hA_frac : IsFractionRing A F) (f : F) :
    f ∈ A ↔ f ∈ integralClosure (Algebra.adjoin k {x}) F := by
  constructor
  · exact hA_int f
  · intro hf
    have hle : Algebra.adjoin k {x} ≤ A := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hxA)
    let : Algebra (Algebra.adjoin k {x}) A := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin k {x}) A F := .of_algebraMap_eq fun _ ↦ rfl
    have hfA : _root_.IsIntegral A f := hf.tower_top
    have : IsIntegrallyClosed A := hA_ic
    have : IsFractionRing A F := hA_frac
    obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := F) (x := f)).mp hfA
    rw [← ha]
    exact a.2

/-- **Two-chart Riemann–Roch space identification**: if `F / k` is an algebraic function field and
`A₀, A₁ ⊆ F` are integrally closed `k`-subalgebras with fraction field `F` containing and integral
over `k[t]` and `k[t⁻¹]` respectively (for a nonzero `t : F`), then for every `n : ℕ` the
Riemann–Roch space `L(n (t)_∞)` equals `twoChartGlobalSections t A₀ A₁ n`. -/
theorem riemannRochSpace_nsmul_poles_eq_twoChartGlobalSections
    (hF : TauCeti.IsFunctionField k F) {t : F} (ht0_ne : t ≠ 0)
    (A₀ A₁ : Subalgebra k F)
    (ht0 : t ∈ A₀) (ht1 : t⁻¹ ∈ A₁)
    (hA0_int : ∀ a ∈ A₀, _root_.IsIntegral (Algebra.adjoin k {t}) a)
    (hA1_int : ∀ a ∈ A₁, _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) a)
    (hA0_ic : IsIntegrallyClosed A₀) (hA1_ic : IsIntegrallyClosed A₁)
    (hA0_frac : IsFractionRing A₀ F) (hA1_frac : IsFractionRing A₁ F) (n : ℕ) :
    TauCeti.riemannRochSpace (n • TauCeti.Divisor.poles hF (Units.mk0 t ht0_ne)) =
      twoChartGlobalSections t A₀ A₁ n := by
  have hA0_place : ∀ f : F, f ∈ A₀ ↔ ∀ P : TauCeti.Place k F, t ∈ P.integers → f ∈ P.integers :=
    fun f ↦ (mem_subalgebra_iff_mem_integralClosure_adjoin ht0 hA0_int hA0_ic hA0_frac f).trans
      (TauCeti.mem_integralClosure_adjoin_iff hF)
  have hA1_place : ∀ f : F, f ∈ A₁ ↔ ∀ P : TauCeti.Place k F, t⁻¹ ∈ P.integers → f ∈ P.integers :=
    fun f ↦ (mem_subalgebra_iff_mem_integralClosure_adjoin ht1 hA1_int hA1_ic hA1_frac f).trans
      (TauCeti.mem_integralClosure_adjoin_iff hF)
  ext f
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf, mem_twoChartGlobalSections_iff,
      hA0_place, hA1_place]
    constructor
    · intro h
      refine ⟨fun P hPt ↦ ?_, fun P hPtinv ↦ ?_⟩
      · have hP := h P
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul, TauCeti.Divisor.coeff_poles,
          Units.val_mk0] at hP
        have hordt : 0 ≤ P.ord t := P.mem_integers_iff_ord_nonneg.mp hPt
        have hmax : -P.ord t ⊔ 0 = 0 := max_eq_right (by omega)
        rw [hmax, mul_zero, neg_zero] at hP
        exact P.mem_integers_iff_ord_nonneg.mpr hP
      · have hP := h P
        rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul, TauCeti.Divisor.coeff_poles,
          Units.val_mk0] at hP
        have hordt : P.ord t ≤ 0 := by
          have := P.mem_integers_iff_ord_nonneg.mp hPtinv
          rw [P.ord_inv] at this
          omega
        have hmax : -P.ord t ⊔ 0 = -P.ord t := max_eq_left (by omega)
        rw [hmax] at hP
        rw [P.mem_integers_iff_ord_nonneg, P.ord_mul (pow_ne_zero n (inv_ne_zero ht0_ne)) hf,
          P.ord_pow, P.ord_inv]
        linarith
    · rintro ⟨h0, h1⟩ P
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_nsmul, TauCeti.Divisor.coeff_poles,
        Units.val_mk0]
      rcases le_or_gt 0 (P.ord t) with hordt | hordt
      · have hmax : -P.ord t ⊔ 0 = 0 := max_eq_right (by omega)
        rw [hmax, mul_zero, neg_zero]
        exact P.mem_integers_iff_ord_nonneg.mp (h0 P (P.mem_integers_iff_ord_nonneg.mpr hordt))
      · have hmax : -P.ord t ⊔ 0 = -P.ord t := max_eq_left (by omega)
        rw [hmax]
        have hinv : t⁻¹ ∈ P.integers := by
          rw [P.mem_integers_iff_ord_nonneg, P.ord_inv]
          omega
        have hord := P.mem_integers_iff_ord_nonneg.mp (h1 P hinv)
        rw [P.ord_mul (pow_ne_zero n (inv_ne_zero ht0_ne)) hf, P.ord_pow, P.ord_inv] at hord
        linarith

/-- **Asymptotic Hilbert-polynomial genus determination**: for a two-chart pair of integrally
closed subalgebras `A₀, A₁ ⊆ F` integral over `k[t]` and `k[t⁻¹]` with fraction field `F`, where
`k` is integrally closed in `F`, `t` is transcendental over `k`, and `[F : k(t)] = d < ∞`, if
`dim_k (twoChartGlobalSections t A₀ A₁ n) = n * d + 1 - g` for all sufficiently large `n`, then
`TauCeti.genus k F = g`. -/
theorem genus_eq_of_twoChartGlobalSections_hilbertPoly
    (hk : IsIntegrallyClosedIn k F)
    {g d : ℕ} (t : F) (ht : Transcendental k t)
    (A₀ A₁ : Subalgebra k F)
    (ht0 : t ∈ A₀) (ht1 : t⁻¹ ∈ A₁)
    (hA0_int : ∀ a ∈ A₀, _root_.IsIntegral (Algebra.adjoin k {t}) a)
    (hA1_int : ∀ a ∈ A₁, _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) a)
    (hA0_ic : IsIntegrallyClosed A₀) (hA1_ic : IsIntegrallyClosed A₁)
    (hA0_frac : IsFractionRing A₀ F) (hA1_frac : IsFractionRing A₁ F)
    (hfin : FiniteDimensional k⟮t⟯ F)
    (hrank : Module.finrank k⟮t⟯ F = d)
    (hHilb : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Module.finrank k (twoChartGlobalSections t A₀ A₁ n) = n * d + 1 - g) :
    TauCeti.genus k F = g := by
  have hF : TauCeti.IsFunctionField k F :=
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin ht
  have ht0_ne : t ≠ 0 := ht.ne_zero
  let D : TauCeti.Divisor k F := TauCeti.Divisor.poles hF (Units.mk0 t ht0_ne)
  have hRR : ∀ n : ℕ, TauCeti.riemannRochSpace (n • D) = twoChartGlobalSections t A₀ A₁ n :=
    riemannRochSpace_nsmul_poles_eq_twoChartGlobalSections hF ht0_ne A₀ A₁ ht0 ht1
      hA0_int hA1_int hA0_ic hA1_ic hA0_frac hA1_frac
  have hdegD : TauCeti.Divisor.degree D = (d : ℤ) := by
    have h := TauCeti.Divisor.degree_poles hF (Units.mk0 t ht0_ne) ht
    rw [Units.val_mk0, hrank] at h
    exact h
  have hdeg_pos : 1 ≤ d := by
    rw [← hrank]
    exact Module.finrank_pos
  obtain ⟨N₀, hN₀⟩ := hHilb
  let n : ℕ := max N₀ (max (2 * TauCeti.genus k F + 1) (g + 1))
  have hn0 : N₀ ≤ n := le_max_left _ _
  have hn1 : 2 * TauCeti.genus k F + 1 ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2 : g + 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hdegn : TauCeti.Divisor.degree (n • D) = (n : ℤ) * (d : ℤ) := by
    rw [map_nsmul, hdegD, nsmul_eq_mul]
  have hhigh : 2 * (TauCeti.genus k F : ℤ) - 1 ≤ TauCeti.Divisor.degree (n • D) := by
    rw [hdegn]
    have h1' : (n : ℤ) ≤ (n : ℤ) * (d : ℤ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg n) (by exact_mod_cast hdeg_pos)
    omega
  have hdim_high :=
    TauCeti.Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hk hhigh
  rw [hdegn, TauCeti.Divisor.dim_def, hRR n, hN₀ n hn0] at hdim_high
  have hgle : g ≤ n * d + 1 := by
    have : n ≤ n * d := Nat.le_mul_of_pos_right n hdeg_pos
    omega
  have hcast : ((n * d + 1 - g : ℕ) : ℤ) = (n : ℤ) * (d : ℤ) + 1 - (g : ℤ) := by
    omega
  omega

end TwoChartSubalgebraBridge

section TwoChartModelBridge

/-- **Two-chart normal subalgebra bridge**: if `A₀, A₁ ⊆ F` are integrally closed `k`-subalgebras
integral over `k[t]` and `k[t⁻¹]` with fraction field `F`, where `k` is algebraically closed, `t`
is transcendental over `k`, and `[F : k(t)] = d < ∞`, then the Riemann–Roch space `L(n (t)_∞)`
equals `twoChartGlobalSections t A₀ A₁ n`, the genus `g` is determined by the asymptotic Hilbert
polynomial `n * d + 1 - g`, and maximal quadric rank on `twoChartGlobalSections t A₀ A₁ 1` yields
a regular proper curve witness on `RegularProperCurveCat k` with `ℓ(D) = r + 1`, `ℓ(2D) = m`, and
quadratic multiplication rank `min ((r + 2).choose 2) m`. -/
theorem exists_regularProperCurve_of_twoChartSubalgebras
    {k : Type u} [Field k] [IsAlgClosed k]
    {F : Type u} [Field F] [Algebra k F]
    {g d r m : ℕ}
    (t : F) (ht : Transcendental k t)
    (A₀ A₁ : Subalgebra k F)
    (ht0 : t ∈ A₀) (ht1 : t⁻¹ ∈ A₁)
    (hA0_int : ∀ a ∈ A₀, _root_.IsIntegral (Algebra.adjoin k {t}) a)
    (hA1_int : ∀ a ∈ A₁, _root_.IsIntegral (Algebra.adjoin k {t⁻¹}) a)
    (hA0_ic : IsIntegrallyClosed A₀) (hA1_ic : IsIntegrallyClosed A₁)
    (hA0_frac : IsFractionRing A₀ F) (hA1_frac : IsFractionRing A₁ F)
    (hfin : FiniteDimensional k⟮t⟯ F)
    (hrank : Module.finrank k⟮t⟯ F = d)
    (hHilb : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      Module.finrank k (twoChartGlobalSections t A₀ A₁ n) = n * d + 1 - g)
    (h1 : Module.finrank k (twoChartGlobalSections t A₀ A₁ 1) = r + 1)
    (h2 : Module.finrank k (twoChartGlobalSections t A₀ A₁ 2) = m)
    (hrk : min ((r + 2).choose 2) m ≤
      Module.finrank k (riemannRochMulSpan (twoChartGlobalSections t A₀ A₁ 1))) :
    ∃ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat k)
        (D : TauCeti.Divisor k C.toScheme.functionField),
      C.toScheme.genus k = g ∧
      TauCeti.Divisor.degree D = (d : ℤ) ∧
      TauCeti.Divisor.dim D = r + 1 ∧
      TauCeti.Divisor.dim (D + D) = m ∧
      Module.finrank k (LinearMap.range (TauCeti.Divisor.riemannRochMulLinearMap D D)) =
        min ((r + 2).choose 2) m := by
  have hF : TauCeti.IsFunctionField k F :=
    TauCeti.IsFunctionField.of_finiteDimensional_adjoin ht
  have ht0_ne : t ≠ 0 := ht.ne_zero
  let D : TauCeti.Divisor k F := TauCeti.Divisor.poles hF (Units.mk0 t ht0_ne)
  have hRR : ∀ n : ℕ, TauCeti.riemannRochSpace (n • D) = twoChartGlobalSections t A₀ A₁ n :=
    riemannRochSpace_nsmul_poles_eq_twoChartGlobalSections hF ht0_ne A₀ A₁ ht0 ht1
      hA0_int hA1_int hA0_ic hA1_ic hA0_frac hA1_frac
  have hdegD : TauCeti.Divisor.degree D = (d : ℤ) := by
    have h := TauCeti.Divisor.degree_poles hF (Units.mk0 t ht0_ne) ht
    rw [Units.val_mk0, hrank] at h
    exact h
  have hk : IsIntegrallyClosedIn k F :=
    TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F))
  have hgen : TauCeti.genus k F = g :=
    genus_eq_of_twoChartGlobalSections_hilbertPoly hk t ht A₀ A₁ ht0 ht1
      hA0_int hA1_int hA0_ic hA1_ic hA0_frac hA1_frac hfin hrank hHilb
  have hdimD : TauCeti.Divisor.dim D = r + 1 := by
    rw [TauCeti.Divisor.dim_def, ← one_nsmul D, hRR 1, h1]
  have hdim2D : TauCeti.Divisor.dim (D + D) = m := by
    rw [TauCeti.Divisor.dim_def, ← two_nsmul D, hRR 2, h2]
  have hrkD : min ((r + 2).choose 2) m ≤
      Module.finrank k (riemannRochMulSpan (TauCeti.riemannRochSpace D)) := by
    rw [← one_nsmul D, hRR 1]
    exact hrk
  exact exists_regularProperCurve_of_functionField hF D hgen hdegD hdimD hdim2D hrkD

end TwoChartModelBridge

end PaperLib.AlgebraicGeometry
