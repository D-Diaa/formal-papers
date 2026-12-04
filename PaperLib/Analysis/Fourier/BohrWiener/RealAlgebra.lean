/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DistinguishedLog
public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra

import PaperLib.Analysis.BanachAlgebra.ExponentialSurjectivity
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# The Bohr–Wiener Algebra `AddLpOneAlgebra ℝ` and the Pitt–Wiener $1/f$ Theorem

This module develops the harmonic and Banach-algebraic theory of the Bohr–Wiener algebra
`DiscreteConvolution.AddLpOneAlgebra ℝ` (absolutely convergent trigonometric series with arbitrary
real frequencies):

1. **Fun pushforward along additive group homomorphisms (`AddLpOneAlgebra.mapAddMonoidHom`)**:
   fiberwise summation yields a contractive unital $\star$-algebra homomorphism
   `AddLpOneAlgebra G →⋆ₐ[ℂ] AddLpOneAlgebra H` for any `φ : G →+ H`, isometric when `φ` is
   injective and commuting with `NormedSpace.exp`.
2. **Real-line Fourier synthesis (`realFourierEval`, `realFourierEvalStarAlgHom`)**:
   bounded continuous evaluation `t ↦ ∑' x : ℝ, a.ofConv x * exp (i * t * x)` bundled as a
   $\star$-algebra homomorphism, intertwining `mapAddMonoidHom φ` for `φ : (Fin d → ℤ) →+ ℝ` with
   `torusFourierEval` along the frequency ray `t ↦ t • freqVec φ`.
3. **Bohr–Fourier ergodic inversion (`tendsto_bohrMean_exp`, `tendsto_bohrMean_realFourierEval`)**:
   symmetric mean integration $\frac{1}{2T} \int_{-T}^{T} \mathrm{realFourierEval}\, a\, t \,
   e^{-i t v}\, dt \to a.\mathrm{ofConv}\, v$ as $T \to \infty$, yielding injectivity of
   `realFourierEval`.
4. **Free $\mathbb{Z}$-basis and continuous-time Kronecker density (`exists_fin_addEquiv_closure`,
   `denseRange_smul_sub_intCast`, `closure_range_realFourierEval_mapAddMonoidHom`)**:
   any finite frequency set generates a finitely generated torsion-free additive subgroup isomorphic
   to `Fin d → ℤ`, and the continuous diagonal ray `t ↦ t • α` modulo `ℤ^d` is dense in `ℝ^d`
   whenever `α` is `ℤ`-linearly independent, identifying the closure of the range of
   `realFourierEval (mapAddMonoidHom φ p)` with `Set.range (torusFourierEval p)`.
5. **Pitt–Wiener $1/f$ theorem and small-perturbation logarithm (`isUnit_addLpOneAlgebra_real_iff`,
   `spectrum_addLpOneAlgebra_real_eq_closure_range`,
   `exists_exp_eq_of_norm_realFourierEval_sub_one_le`)**:
   an element `a : AddLpOneAlgebra ℝ` is invertible if and only if `realFourierEval a` is
   uniformly bounded away from zero, its spectrum equals `closure (Set.range (realFourierEval a))`,
   and uniform sub-unit perturbations of `1` admit an internal logarithm `b : AddLpOneAlgebra ℝ`
   whose real-line Fourier synthesis equals `PaperLib.Complex.continuousLog (realFourierEval a)`.
6. **Separating witnesses (`pittWienerWitness`, `realFourierEval_pittWienerWitness_ne_zero`,
   `not_isUnit_pittWienerWitness`, `isUnit_two_add_single_real`)**:
   `1/2 * δ₀ + 1/4 * δ_{√2} + 1/4 * δ₁` vanishes nowhere on `ℝ` yet fails to be a unit in
   `AddLpOneAlgebra ℝ` because its range accumulates at `0`, contrasting `AddLpOneAlgebra ℝ` with
   `AddLpOneAlgebra ℤ` and `AddLpOneAlgebra (Fin d → ℤ)`.

## Main definitions

* `PaperLib.DiscreteConvolution.AddLpOneAlgebra.mapAddMonoidHom`: functorial pushforward on
  `AddLpOneAlgebra`.
* `PaperLib.DiscreteConvolution.realFourierEval`,
  `PaperLib.DiscreteConvolution.realFourierEvalStarAlgHom`,
  `PaperLib.DiscreteConvolution.freqVec`: real-line Bohr–Fourier synthesis and frequency vectors.
* `PaperLib.DiscreteConvolution.pittWienerWitness`: explicit pointwise-nonvanishing non-unit in
  `AddLpOneAlgebra ℝ`.

## Main results

* `PaperLib.DiscreteConvolution.AddLpOneAlgebra.norm_mapAddMonoidHom_eq_of_injective`,
  `PaperLib.DiscreteConvolution.AddLpOneAlgebra.mapAddMonoidHom_exp`: isometry and exponential
  commutation of functorial pushforwards.
* `PaperLib.DiscreteConvolution.realFourierEval_mapAddMonoidHom`: torus compatibility of real-line
  Bohr–Fourier synthesis.
* `PaperLib.DiscreteConvolution.tendsto_bohrMean_exp`,
  `PaperLib.DiscreteConvolution.tendsto_bohrMean_realFourierEval`,
  `PaperLib.DiscreteConvolution.realFourierEval_injective`,
  `PaperLib.DiscreteConvolution.realFourierEval_inj`: Bohr ergodic inversion and uniqueness of
  coefficients.
* `PaperLib.DiscreteConvolution.exists_fin_addEquiv_closure`,
  `PaperLib.DiscreteConvolution.denseRange_smul_sub_intCast`,
  `PaperLib.DiscreteConvolution.closure_range_realFourierEval_mapAddMonoidHom`: free `ℤ`-basis
  extraction and continuous-time Kronecker density.
* `PaperLib.DiscreteConvolution.isUnit_addLpOneAlgebra_real_iff`,
  `PaperLib.DiscreteConvolution.spectrum_addLpOneAlgebra_real_eq_closure_range`,
  `PaperLib.DiscreteConvolution.exists_exp_eq_of_norm_realFourierEval_sub_one_le`: Pitt–Wiener
  $1/f$ invertibility, spectrum characterization, and small-perturbation internal logarithm.
* `PaperLib.DiscreteConvolution.realFourierEval_pittWienerWitness_ne_zero`,
  `PaperLib.DiscreteConvolution.not_isUnit_pittWienerWitness`,
  `PaperLib.DiscreteConvolution.exists_forall_realFourierEval_ne_zero_not_isUnit`,
  `PaperLib.DiscreteConvolution.isUnit_two_add_single_real`: explicit separating witnesses.

## References

* N. Wiener, *Tauberian Theorems*, Annals of Mathematics 33 (1932), 1–100,
  DOI `10.2307/1968102`.
* H. R. Pitt, *A Theorem on Absolutely Convergent Trigonometrical Series*, Studies in Applied
  Mathematics 16 (1937), 191–195, DOI `10.1002/sapm1937161191`.
* E. Kaniuth, *A Course in Commutative Banach Algebras*, Springer, 2008,
  DOI `10.1007/978-0-387-72476-8`.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990, DOI `10.1002/9781118165621`.
* C. Corduneanu, *Almost Periodic Oscillations and Waves*, Springer, 2009,
  DOI `10.1007/978-0-387-09819-7`.
-/

public section
noncomputable section

open DiscreteConvolution Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace

namespace PaperLib.DiscreteConvolution

/-! ### Functorial pushforward on `AddLpOneAlgebra` along `G →+ H` -/

namespace AddLpOneAlgebra

open _root_.DiscreteConvolution.AddLpOneAlgebra

section MapAddMonoidHom
variable {G H : Type*} [AddGroup G] [AddGroup H]

private lemma hasSum_norm_fiber (φ : G →+ H) (a : AddLpOneAlgebra G) :
    HasSum (fun h : H ↦ ∑' g : φ ⁻¹' {h}, ‖a.ofConv g.1‖) ‖a‖ :=
  (hasSum_norm a).tsum_fiberwise φ

private lemma summable_ofConv_fiber (φ : G →+ H) (a : AddLpOneAlgebra G) (h : H) :
    Summable fun g : φ ⁻¹' {h} ↦ a.ofConv g.1 :=
  (a.summable_norm_ofConv.subtype (fun g ↦ g ∈ φ ⁻¹' {h})).of_norm

private lemma memℓp_mapAddMonoidHom (φ : G →+ H) (a : AddLpOneAlgebra G) :
    Memℓp (fun h : H ↦ ∑' g : φ ⁻¹' {h}, a.ofConv g.1) 1 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun h ↦ ?_)
    (hasSum_norm_fiber φ a).summable
  exact norm_tsum_le_tsum_norm (a.summable_norm_ofConv.subtype (fun g ↦ g ∈ φ ⁻¹' {h}))

private def mapAddMonoidHomFun (φ : G →+ H) (a : AddLpOneAlgebra G) : AddLpOneAlgebra H :=
  toConv ⟨fun h : H ↦ ∑' g : φ ⁻¹' {h}, a.ofConv g.1, memℓp_mapAddMonoidHom φ a⟩

private lemma ofConv_mapAddMonoidHomFun (φ : G →+ H) (a : AddLpOneAlgebra G) (h : H) :
    (mapAddMonoidHomFun φ a).ofConv h = ∑' g : φ ⁻¹' {h}, a.ofConv g.1 := (rfl)

private lemma norm_mapAddMonoidHomFun_le (φ : G →+ H) (a : AddLpOneAlgebra G) :
    ‖mapAddMonoidHomFun φ a‖ ≤ ‖a‖ := by
  refine hasSum_le (fun h ↦ ?_) (hasSum_norm (mapAddMonoidHomFun φ a)) (hasSum_norm_fiber φ a)
  rw [ofConv_mapAddMonoidHomFun]
  exact norm_tsum_le_tsum_norm (a.summable_norm_ofConv.subtype (fun g ↦ g ∈ φ ⁻¹' {h}))

private lemma mapAddMonoidHomFun_single (φ : G →+ H) (g : G) (c : ℂ) :
    mapAddMonoidHomFun φ (single g c) = single (φ g) c := by
  ext h
  rw [ofConv_mapAddMonoidHomFun]
  by_cases hgh : h = φ g
  · subst hgh
    have hmem : g ∈ φ ⁻¹' {φ g} := Set.mem_singleton_iff.mpr rfl
    rw [tsum_eq_single ⟨g, hmem⟩ fun x hx ↦ ?_]
    · simp
    · have hne : x.1 ≠ g := fun hxeq ↦ hx (Subtype.ext hxeq)
      exact ofConv_single_of_ne c hne
  · rw [ofConv_single_of_ne c hgh]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    have hne : x.1 ≠ g :=
      fun hxeq ↦ hgh ((Set.mem_singleton_iff.mp x.2).symm.trans (congrArg φ hxeq))
    exact ofConv_single_of_ne c hne

private lemma mapAddMonoidHomFun_add (φ : G →+ H) (a b : AddLpOneAlgebra G) :
    mapAddMonoidHomFun φ (a + b) = mapAddMonoidHomFun φ a + mapAddMonoidHomFun φ b := by
  ext h
  simp only [ofConv_mapAddMonoidHomFun, ofConv_add_apply]
  exact (summable_ofConv_fiber φ a h).tsum_add (summable_ofConv_fiber φ b h)

private lemma mapAddMonoidHomFun_smul (φ : G →+ H) (c : ℂ) (a : AddLpOneAlgebra G) :
    mapAddMonoidHomFun φ (c • a) = c • mapAddMonoidHomFun φ a := by
  ext h
  simp only [ofConv_mapAddMonoidHomFun, ofConv_smul_apply]
  exact (summable_ofConv_fiber φ a h).tsum_mul_left c

private lemma continuous_mapAddMonoidHomFun (φ : G →+ H) :
    Continuous (mapAddMonoidHomFun φ) := by
  let L : AddLpOneAlgebra G →+ AddLpOneAlgebra H :=
    { toFun := mapAddMonoidHomFun φ
      map_zero' := by simpa using mapAddMonoidHomFun_smul φ 0 0
      map_add' := mapAddMonoidHomFun_add φ }
  refine AddMonoidHomClass.continuous_of_bound L 1 fun a ↦ ?_
  rw [one_mul]
  exact norm_mapAddMonoidHomFun_le φ a

private lemma mapAddMonoidHomFun_mul (φ : G →+ H) (a b : AddLpOneAlgebra G) :
    mapAddMonoidHomFun φ (a * b) = mapAddMonoidHomFun φ a * mapAddMonoidHomFun φ b := by
  have hzero : mapAddMonoidHomFun φ 0 = 0 := by simpa using mapAddMonoidHomFun_smul φ 0 0
  have hsingle (g₁ g₂ : G) (c₁ c₂ : ℂ) :
      mapAddMonoidHomFun φ (single g₁ c₁ * single g₂ c₂) =
        mapAddMonoidHomFun φ (single g₁ c₁) * mapAddMonoidHomFun φ (single g₂ c₂) := by
    rw [single_mul_single_rev, mapAddMonoidHomFun_single, mapAddMonoidHomFun_single,
      mapAddMonoidHomFun_single, single_mul_single_rev, map_add]
  have hstep1 (g₂ : G) (c₂ : ℂ) :
      mapAddMonoidHomFun φ (a * single g₂ c₂) =
        mapAddMonoidHomFun φ a * mapAddMonoidHomFun φ (single g₂ c₂) := by
    let L₁ : AddLpOneAlgebra G →+ AddLpOneAlgebra H :=
      { toFun x := mapAddMonoidHomFun φ (x * single g₂ c₂)
        map_zero' := by rw [zero_mul, hzero]
        map_add' x y := by rw [add_mul, mapAddMonoidHomFun_add] }
    let L₂ : AddLpOneAlgebra G →+ AddLpOneAlgebra H :=
      { toFun x := mapAddMonoidHomFun φ x * mapAddMonoidHomFun φ (single g₂ c₂)
        map_zero' := by rw [hzero, zero_mul]
        map_add' x y := by rw [mapAddMonoidHomFun_add, add_mul] }
    have hL₁ : Continuous L₁ :=
      (continuous_mapAddMonoidHomFun φ).comp (continuous_id.mul continuous_const)
    have hL₂ : Continuous L₂ := (continuous_mapAddMonoidHomFun φ).mul continuous_const
    have h1 := (hasSum_single a).map L₁ hL₁
    have h2 := (hasSum_single a).map L₂ hL₂
    have hcongr : (L₁ ∘ fun g ↦ single g (a.ofConv g)) = L₂ ∘ fun g ↦ single g (a.ofConv g) :=
      funext fun g ↦ hsingle g g₂ (a.ofConv g) c₂
    rw [hcongr] at h1
    exact h1.unique h2
  let R₁ : AddLpOneAlgebra G →+ AddLpOneAlgebra H :=
    { toFun y := mapAddMonoidHomFun φ (a * y)
      map_zero' := by rw [mul_zero, hzero]
      map_add' x y := by rw [mul_add, mapAddMonoidHomFun_add] }
  let R₂ : AddLpOneAlgebra G →+ AddLpOneAlgebra H :=
    { toFun y := mapAddMonoidHomFun φ a * mapAddMonoidHomFun φ y
      map_zero' := by rw [hzero, mul_zero]
      map_add' x y := by rw [mapAddMonoidHomFun_add, mul_add] }
  have hR₁ : Continuous R₁ :=
    (continuous_mapAddMonoidHomFun φ).comp (continuous_const.mul continuous_id)
  have hR₂ : Continuous R₂ := continuous_const.mul (continuous_mapAddMonoidHomFun φ)
  have h1 := (hasSum_single b).map R₁ hR₁
  have h2 := (hasSum_single b).map R₂ hR₂
  have hcongr : (R₁ ∘ fun g ↦ single g (b.ofConv g)) = R₂ ∘ fun g ↦ single g (b.ofConv g) :=
    funext fun g ↦ hstep1 g (b.ofConv g)
  rw [hcongr] at h1
  exact h1.unique h2

private lemma mapAddMonoidHomFun_star (φ : G →+ H) (a : AddLpOneAlgebra G) :
    mapAddMonoidHomFun φ (star a) = star (mapAddMonoidHomFun φ a) := by
  ext h
  rw [ofConv_mapAddMonoidHomFun, ofConv_star_apply, ofConv_mapAddMonoidHomFun]
  change (∑' g : φ ⁻¹' {h}, starRingEnd ℂ (a.ofConv (-g.1))) =
    starRingEnd ℂ (∑' g : φ ⁻¹' {-h}, a.ofConv g.1)
  let e : φ ⁻¹' {h} ≃ φ ⁻¹' {-h} :=
    { toFun g := ⟨-g.1, by
        have hg : φ g.1 = h := Set.mem_singleton_iff.mp g.2
        change φ (-g.1) = -h
        rw [map_neg, hg]⟩
      invFun g := ⟨-g.1, by
        have hg : φ g.1 = -h := Set.mem_singleton_iff.mp g.2
        change φ (-g.1) = h
        rw [map_neg, hg, neg_neg]⟩
      left_inv g := Subtype.ext (neg_neg g.1)
      right_inv g := Subtype.ext (neg_neg g.1) }
  refine Eq.symm <| (Complex.conj_tsum _).trans <| (e.tsum_eq _).symm.trans ?_
  exact tsum_congr fun _ ↦ rfl

/-- Functorial pushforward `AddLpOneAlgebra G →⋆ₐ[ℂ] AddLpOneAlgebra H` induced by an additive
group homomorphism `φ : G →+ H`, defined coordinatewise by fiberwise summation. -/
def mapAddMonoidHom (φ : G →+ H) : AddLpOneAlgebra G →⋆ₐ[ℂ] AddLpOneAlgebra H where
  toFun := mapAddMonoidHomFun φ
  map_one' := by rw [one_def, mapAddMonoidHomFun_single, map_zero, ← one_def]
  map_mul' := mapAddMonoidHomFun_mul φ
  map_zero' := by simpa using mapAddMonoidHomFun_smul φ 0 0
  map_add' := mapAddMonoidHomFun_add φ
  commutes' c := by
    rw [algebraMap_eq_single, mapAddMonoidHomFun_single, map_zero, algebraMap_eq_single]
  map_star' := mapAddMonoidHomFun_star φ

/-- Coordinatewise fiber-sum definition of `AddLpOneAlgebra.mapAddMonoidHom`. -/
theorem ofConv_mapAddMonoidHom_def (φ : G →+ H) (a : AddLpOneAlgebra G) (h : H) :
    (mapAddMonoidHom φ a).ofConv h = ∑' g : φ ⁻¹' {h}, a.ofConv g.1 := (rfl)

/-- `AddLpOneAlgebra.mapAddMonoidHom φ` maps the point mass `single g c` to `single (φ g) c`. -/
@[simp] theorem mapAddMonoidHom_single (φ : G →+ H) (g : G) (c : ℂ) :
    mapAddMonoidHom φ (single g c) = single (φ g) c :=
  mapAddMonoidHomFun_single φ g c

/-- `AddLpOneAlgebra.mapAddMonoidHom (AddMonoidHom.id G)` is the identity homomorphism. -/
@[simp] theorem mapAddMonoidHom_id (a : AddLpOneAlgebra G) :
    mapAddMonoidHom (AddMonoidHom.id G) a = a := by
  ext g
  rw [ofConv_mapAddMonoidHom_def]
  have hmem : g ∈ (AddMonoidHom.id G) ⁻¹' {g} := Set.mem_singleton_iff.mpr rfl
  rw [tsum_eq_single (⟨g, hmem⟩ : (AddMonoidHom.id G) ⁻¹' {g}) fun x hx ↦
    False.elim (hx (Subtype.ext (Set.mem_singleton_iff.mp (Set.mem_preimage.mp x.2))))]

/-- Functoriality of `AddLpOneAlgebra.mapAddMonoidHom` under composition of additive group
homomorphisms. -/
theorem mapAddMonoidHom_comp {K : Type*} [AddGroup K] (ψ : H →+ K) (φ : G →+ H)
    (a : AddLpOneAlgebra G) :
    mapAddMonoidHom (ψ.comp φ) a = mapAddMonoidHom ψ (mapAddMonoidHom φ a) := by
  let L₁ : AddLpOneAlgebra G →+ AddLpOneAlgebra K := (mapAddMonoidHom (ψ.comp φ)).toAddMonoidHom
  let L₂ : AddLpOneAlgebra G →+ AddLpOneAlgebra K :=
    ((mapAddMonoidHom ψ).comp (mapAddMonoidHom φ)).toAddMonoidHom
  have hL₁ : Continuous L₁ := continuous_mapAddMonoidHomFun (ψ.comp φ)
  have hL₂ : Continuous L₂ :=
    (continuous_mapAddMonoidHomFun ψ).comp (continuous_mapAddMonoidHomFun φ)
  have h1 := (hasSum_single a).map L₁ hL₁
  have h2 := (hasSum_single a).map L₂ hL₂
  have heq : (L₁ ∘ fun g ↦ single g (a.ofConv g)) = L₂ ∘ fun g ↦ single g (a.ofConv g) :=
    funext fun g ↦ by
      change mapAddMonoidHom (ψ.comp φ) (single g (a.ofConv g)) =
        mapAddMonoidHom ψ (mapAddMonoidHom φ (single g (a.ofConv g)))
      simp
  rw [heq] at h1
  exact h1.unique h2

/-- `AddLpOneAlgebra.mapAddMonoidHom φ` is contractive in the $\ell^1$ norm. -/
theorem norm_mapAddMonoidHom_le (φ : G →+ H) (a : AddLpOneAlgebra G) :
    ‖mapAddMonoidHom φ a‖ ≤ ‖a‖ :=
  norm_mapAddMonoidHomFun_le φ a

/-- `AddLpOneAlgebra.mapAddMonoidHom φ` is continuous. -/
theorem continuous_mapAddMonoidHom (φ : G →+ H) : Continuous (mapAddMonoidHom φ) :=
  continuous_mapAddMonoidHomFun φ

/-- When `φ : G →+ H` is injective, `(mapAddMonoidHom φ a).ofConv (φ g) = a.ofConv g`. -/
@[simp] theorem ofConv_mapAddMonoidHom_apply {φ : G →+ H} (hφ : Function.Injective φ)
    (a : AddLpOneAlgebra G) (g : G) :
    (mapAddMonoidHom φ a).ofConv (φ g) = a.ofConv g := by
  rw [ofConv_mapAddMonoidHom_def]
  have hmem : g ∈ φ ⁻¹' {φ g} := Set.mem_singleton_iff.mpr rfl
  rw [tsum_eq_single (⟨g, hmem⟩ : φ ⁻¹' {φ g}) fun x hx ↦
    False.elim (hx (Subtype.ext (hφ (Set.mem_singleton_iff.mp x.2))))]

/-- Outside `Set.range φ`, every coordinate of `mapAddMonoidHom φ a` vanishes. -/
theorem ofConv_mapAddMonoidHom_eq_zero_of_notMem_range (φ : G →+ H) (a : AddLpOneAlgebra G)
    {h : H} (hh : h ∉ Set.range φ) :
    (mapAddMonoidHom φ a).ofConv h = 0 := by
  rw [ofConv_mapAddMonoidHom_def]
  have : IsEmpty (φ ⁻¹' {h}) := ⟨fun x ↦ hh ⟨x.1, Set.mem_singleton_iff.mp x.2⟩⟩
  exact tsum_empty

/-- When `φ : G →+ H` is injective, `AddLpOneAlgebra.mapAddMonoidHom φ` is isometric. -/
theorem norm_mapAddMonoidHom_eq_of_injective {φ : G →+ H} (hφ : Function.Injective φ)
    (a : AddLpOneAlgebra G) :
    ‖mapAddMonoidHom φ a‖ = ‖a‖ := by
  have hsum : HasSum (fun h : H ↦ ‖(mapAddMonoidHom φ a).ofConv h‖) ‖a‖ := by
    refine (hφ.hasSum_iff (f := fun h : H ↦ ‖(mapAddMonoidHom φ a).ofConv h‖) ?_).mp ?_
    · intro h hh
      rw [ofConv_mapAddMonoidHom_eq_zero_of_notMem_range φ a hh, norm_zero]
    · simpa only [Function.comp_def, ofConv_mapAddMonoidHom_apply hφ] using hasSum_norm a
  exact (hasSum_norm (mapAddMonoidHom φ a)).unique hsum

/-- `AddLpOneAlgebra.mapAddMonoidHom φ` commutes with `NormedSpace.exp`. -/
theorem mapAddMonoidHom_exp (φ : G →+ H) (a : AddLpOneAlgebra G) :
    mapAddMonoidHom φ (NormedSpace.exp a) = NormedSpace.exp (mapAddMonoidHom φ a) := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra G) := .restrictScalars ℚ ℂ (AddLpOneAlgebra G)
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra H) := .restrictScalars ℚ ℂ (AddLpOneAlgebra H)
  exact NormedSpace.map_exp (mapAddMonoidHom φ) (continuous_mapAddMonoidHom φ) a

end MapAddMonoidHom

end AddLpOneAlgebra

/-! ### Real-line Bohr–Fourier synthesis on `AddLpOneAlgebra ℝ` -/

section RealFourier

/-- Real-line Bohr–Fourier synthesis of `a : AddLpOneAlgebra ℝ` at `t : ℝ`:
`realFourierEval a t = ∑' x : ℝ, a.ofConv x * Complex.exp (Complex.I * t * x)`. -/
def realFourierEval (a : AddLpOneAlgebra ℝ) (t : ℝ) : ℂ :=
  ∑' x : ℝ, a.ofConv x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))

/-- Definitional equation for `realFourierEval`. -/
theorem realFourierEval_def (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval a t = ∑' x : ℝ, a.ofConv x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
  (rfl)

private theorem norm_exp_I_mul_real (t x : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
  rw [mul_assoc, ← Complex.ofReal_mul, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I (t * x)

/-- The terms defining `realFourierEval a t` are absolutely summable. -/
theorem summable_realFourierEval_term (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    Summable fun x : ℝ ↦ a.ofConv x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_exp_I_mul_real, mul_one] using a.summable_norm_ofConv

/-- Uniform sup-norm bound: `‖realFourierEval a t‖ ≤ ‖a‖` for all `t : ℝ`. -/
theorem norm_realFourierEval_le (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    ‖realFourierEval a t‖ ≤ ‖a‖ := by
  rw [realFourierEval_def, ← a.tsum_norm_ofConv]
  exact (norm_tsum_le_tsum_norm (summable_realFourierEval_term a t).norm).trans_eq <|
    tsum_congr fun _ ↦ by rw [norm_mul, norm_exp_I_mul_real, mul_one]

/-- `realFourierEval a` is continuous on `ℝ`. -/
theorem continuous_realFourierEval (a : AddLpOneAlgebra ℝ) : Continuous (realFourierEval a) :=
  continuous_tsum (fun _ ↦ by fun_prop) a.summable_norm_ofConv
    (fun _ _ ↦ by rw [norm_mul, norm_exp_I_mul_real, mul_one])

/-- `realFourierEval 0 t = 0`. -/
@[simp] theorem realFourierEval_zero (t : ℝ) :
    realFourierEval (0 : AddLpOneAlgebra ℝ) t = 0 := by
  simp [realFourierEval_def]

/-- Evaluation of `realFourierEval` at a point mass `single x c`. -/
@[simp] theorem realFourierEval_single (x : ℝ) (c : ℂ) (t : ℝ) :
    realFourierEval (AddLpOneAlgebra.single x c) t =
      c * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  rw [realFourierEval_def, tsum_eq_single x
    (fun y hy ↦ by rw [AddLpOneAlgebra.ofConv_single_of_ne c hy, zero_mul]),
    AddLpOneAlgebra.ofConv_single_self]

/-- `realFourierEval 1 t = 1`. -/
@[simp] theorem realFourierEval_one (t : ℝ) :
    realFourierEval (1 : AddLpOneAlgebra ℝ) t = 1 := by
  rw [AddLpOneAlgebra.one_def, realFourierEval_single]; simp

/-- `realFourierEval` preserves addition. -/
@[simp] theorem realFourierEval_add (a b : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (a + b) t = realFourierEval a t + realFourierEval b t := by
  simp only [realFourierEval_def, AddLpOneAlgebra.ofConv_add_apply, add_mul]
  exact (summable_realFourierEval_term a t).tsum_add (summable_realFourierEval_term b t)

/-- `realFourierEval` preserves negation. -/
@[simp] theorem realFourierEval_neg (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (-a) t = -realFourierEval a t := by
  simp only [realFourierEval_def, AddLpOneAlgebra.ofConv_neg_apply, neg_mul]
  exact tsum_neg

/-- `realFourierEval` preserves subtraction. -/
@[simp] theorem realFourierEval_sub (a b : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (a - b) t = realFourierEval a t - realFourierEval b t := by
  rw [sub_eq_add_neg, realFourierEval_add, realFourierEval_neg, ← sub_eq_add_neg]

/-- `realFourierEval` preserves complex scalar multiplication. -/
@[simp] theorem realFourierEval_smul (c : ℂ) (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (c • a) t = c * realFourierEval a t := by
  simp only [realFourierEval_def, AddLpOneAlgebra.ofConv_smul_apply]
  rw [← (summable_realFourierEval_term a t).tsum_mul_left c]
  exact tsum_congr fun x ↦ by ring

/-- `realFourierEval` turns discrete convolution on `ℝ` into pointwise multiplication. -/
@[simp] theorem realFourierEval_mul (a b : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (a * b) t = realFourierEval a t * realFourierEval b t := by
  rw [realFourierEval_def, realFourierEval_def, realFourierEval_def]
  have ha : Summable fun u : ℝ ↦ ‖a.ofConv u * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_mul_real, mul_one] using a.summable_norm_ofConv
  have hb : Summable fun v : ℝ ↦ ‖b.ofConv v * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))‖ := by
    simpa only [norm_mul, norm_exp_I_mul_real, mul_one] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun x ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  rw [AddLpOneAlgebra.ofConv_mul_apply]
  refine ((a.summable_ofConv_mul_sub b x).tsum_mul_right _).symm.trans (tsum_congr fun u ↦ ?_)
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
      Complex.exp (Complex.I * (t : ℂ) * ((x - u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← hexp]; ring

/-- `realFourierEval` preserves natural-number powers. -/
@[simp] theorem realFourierEval_pow (a : AddLpOneAlgebra ℝ) (n : ℕ) (t : ℝ) :
    realFourierEval (a ^ n) t = realFourierEval a t ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, realFourierEval_mul, ih]

/-- `realFourierEval` intertwines the group involution with complex conjugation. -/
@[simp] theorem realFourierEval_star (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (star a) t = star (realFourierEval a t) := by
  change (∑' x : ℝ, star (a.ofConv (-x)) * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) =
    starRingEnd ℂ (∑' x : ℝ, a.ofConv x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg ℝ).tsum_eq _).symm.trans (tsum_congr fun x ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1; ring

/-- Point evaluation `realFourierEval · t` bundled as a unital $\star$-algebra homomorphism
`AddLpOneAlgebra ℝ →⋆ₐ[ℂ] ℂ`. -/
def realFourierEvalStarAlgHom (t : ℝ) : AddLpOneAlgebra ℝ →⋆ₐ[ℂ] ℂ where
  toFun a := realFourierEval a t
  map_one' := realFourierEval_one t
  map_mul' a b := realFourierEval_mul a b t
  map_zero' := realFourierEval_zero t
  map_add' a b := realFourierEval_add a b t
  commutes' c := by rw [AddLpOneAlgebra.algebraMap_eq_single, realFourierEval_single]; simp
  map_star' a := realFourierEval_star a t

/-- Evaluation of `realFourierEvalStarAlgHom t` equals `realFourierEval · t`. -/
@[simp, grind =] theorem realFourierEvalStarAlgHom_apply (t : ℝ) (a : AddLpOneAlgebra ℝ) :
    realFourierEvalStarAlgHom t a = realFourierEval a t := (rfl)

/-- `realFourierEval` intertwines the Banach-algebra exponential with `Complex.exp`. -/
@[simp] theorem realFourierEval_exp (a : AddLpOneAlgebra ℝ) (t : ℝ) :
    realFourierEval (NormedSpace.exp a) t = Complex.exp (realFourierEval a t) := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra ℝ) := .restrictScalars ℚ ℂ (AddLpOneAlgebra ℝ)
  let L : AddLpOneAlgebra ℝ →+ ℂ := (realFourierEvalStarAlgHom t).toAddMonoidHom
  have hcont : Continuous (realFourierEvalStarAlgHom t) :=
    AddMonoidHomClass.continuous_of_bound L 1 fun b ↦ by
      change ‖realFourierEval b t‖ ≤ 1 * ‖b‖
      rw [one_mul]
      exact norm_realFourierEval_le b t
  simpa only [realFourierEvalStarAlgHom_apply, Complex.exp_eq_exp_ℂ] using
    NormedSpace.map_exp (realFourierEvalStarAlgHom t) hcont a

/-- Frequency direction vector in `EuclideanSpace ℝ (Fin d)` associated to an additive group
homomorphism `φ : (Fin d → ℤ) →+ ℝ`, whose `j`-th coordinate is `φ (Pi.single j 1)`. -/
def freqVec {d : ℕ} (φ : (Fin d → ℤ) →+ ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ φ (Pi.single j 1))

/-- Definitional equation for `freqVec`. -/
theorem freqVec_def {d : ℕ} (φ : (Fin d → ℤ) →+ ℝ) :
    freqVec φ = WithLp.toLp 2 (fun j : Fin d ↦ φ (Pi.single j 1)) := (rfl)

/-- Coordinate evaluation `(freqVec φ) j = φ (Pi.single j 1)`. -/
@[simp, grind =] theorem freqVec_apply {d : ℕ} (φ : (Fin d → ℤ) →+ ℝ) (j : Fin d) :
    freqVec φ j = φ (Pi.single j 1) := (rfl)

private lemma inner_intVec_freqVec {d : ℕ} (φ : (Fin d → ℤ) →+ ℝ) (k : Fin d → ℤ) :
    ⟪intVec k, freqVec φ⟫_ℝ = φ k := by
  rw [inner_intVec]
  have hk : k = ∑ j : Fin d, k j • Pi.single j (1 : ℤ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hk, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [freqVec_apply, map_zsmul, zsmul_eq_mul]

/-- Compatibility between `realFourierEval` along `AddLpOneAlgebra.mapAddMonoidHom φ` and
`torusFourierEval` along the linear ray `t ↦ t • freqVec φ`. -/
theorem realFourierEval_mapAddMonoidHom {d : ℕ} (φ : (Fin d → ℤ) →+ ℝ)
    (p : AddLpOneAlgebra (Fin d → ℤ)) (t : ℝ) :
    realFourierEval (AddLpOneAlgebra.mapAddMonoidHom φ p) t =
      torusFourierEval p (t • freqVec φ) := by
  let L₁ : AddLpOneAlgebra (Fin d → ℤ) →+ ℂ :=
    ((realFourierEvalStarAlgHom t).toAlgHom.comp
      (AddLpOneAlgebra.mapAddMonoidHom φ).toAlgHom).toAddMonoidHom
  let L₂ : AddLpOneAlgebra (Fin d → ℤ) →+ ℂ :=
    (torusFourierEvalStarAlgHom (t • freqVec φ)).toAddMonoidHom
  have hL₁ : Continuous L₁ := by
    refine AddMonoidHomClass.continuous_of_bound L₁ 1 fun b ↦ ?_
    change ‖realFourierEval (AddLpOneAlgebra.mapAddMonoidHom φ b) t‖ ≤ 1 * ‖b‖
    rw [one_mul]
    exact (norm_realFourierEval_le _ t).trans (AddLpOneAlgebra.norm_mapAddMonoidHom_le φ b)
  have hL₂ : Continuous L₂ := by
    refine AddMonoidHomClass.continuous_of_bound L₂ 1 fun b ↦ ?_
    change ‖torusFourierEvalStarAlgHom (t • freqVec φ) b‖ ≤ 1 * ‖b‖
    rw [one_mul, torusFourierEvalStarAlgHom_apply]
    exact norm_torusFourierEval_le b _
  have h1 := (AddLpOneAlgebra.hasSum_single p).map L₁ hL₁
  have h2 := (AddLpOneAlgebra.hasSum_single p).map L₂ hL₂
  have hcongr : (L₁ ∘ fun k ↦ AddLpOneAlgebra.single k (p.ofConv k)) =
      L₂ ∘ fun k ↦ AddLpOneAlgebra.single k (p.ofConv k) := by
    ext k
    change (realFourierEvalStarAlgHom t)
        ((AddLpOneAlgebra.mapAddMonoidHom φ) (AddLpOneAlgebra.single k (p.ofConv k))) =
      (torusFourierEvalStarAlgHom (t • freqVec φ)) (AddLpOneAlgebra.single k (p.ofConv k))
    rw [AddLpOneAlgebra.mapAddMonoidHom_single, realFourierEvalStarAlgHom_apply,
      realFourierEval_single, torusFourierEvalStarAlgHom_apply, torusFourierEval_single,
      real_inner_smul_right, inner_intVec_freqVec]
    congr 2
    push_cast
    ring
  rw [hcongr] at h1
  rw [← realFourierEvalStarAlgHom_apply, ← torusFourierEvalStarAlgHom_apply]
  exact h1.unique h2

end RealFourier

/-! ### Bohr–Fourier ergodic coefficient recovery and uniqueness -/

section BohrErgodic

/-- Orthogonality of imaginary exponentials under symmetric Bohr ergodic averaging:
`((2 * T)⁻¹) * ∫ t in (-T)..T, exp (i * t * u) * exp (-(i * t * v)) dt → if u = v then 1 else 0`. -/
theorem tendsto_bohrMean_exp (u v : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * T : ℂ))⁻¹ *
        ∫ t in (-T)..T, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))))
      atTop (𝓝 (if u = v then (1 : ℂ) else 0)) := by
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hev : (fun T : ℝ ↦ ((2 * T : ℂ))⁻¹ *
        ∫ t in (-T)..T, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ)))) =ᶠ[atTop] fun _ ↦ (1 : ℂ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hexp (t : ℝ) :
          Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (u : ℂ))) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      simp_rw [hexp, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul,
        Complex.real_smul, mul_one]
      have h2T : (2 : ℂ) * (T : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne')
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_cancel₀ h2T]
    exact tendsto_const_nhds.congr' hev.symm
  · simp only [huv, ↓reduceIte]
    let c : ℂ := Complex.I * ((u - v : ℝ) : ℂ)
    have hc : c ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv))
    have heq (t : ℝ) :
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) = Complex.exp (c * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; simp only [c]; push_cast; ring
    simp_rw [heq, integral_exp_mul_complex hc]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun T : ℝ ↦ (T * ‖c‖)⁻¹)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hnorm1 : ‖Complex.exp (c * (T : ℂ))‖ = 1 := by
        rw [show c * (T : ℂ) = (((u - v) * T : ℝ) : ℂ) * Complex.I by
          simp only [c]; push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hnorm2 : ‖Complex.exp (c * ((-T : ℝ) : ℂ))‖ = 1 := by
        rw [show c * ((-T : ℝ) : ℂ) = (((u - v) * (-T) : ℝ) : ℂ) * Complex.I by
          simp only [c]; push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hT.le,
        norm_div]
      have hnum : ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ ≤ 2 := by
        calc ‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖
            ≤ ‖Complex.exp (c * (T : ℂ))‖ + ‖Complex.exp (c * ((-T : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [hnorm1, hnorm2]; norm_num
      have hle : (2 * T)⁻¹ *
          (‖Complex.exp (c * (T : ℂ)) - Complex.exp (c * ((-T : ℝ) : ℂ))‖ / ‖c‖) ≤
          (2 * T)⁻¹ * (2 / ‖c‖) := by gcongr
      refine hle.trans_eq ?_
      field_simp
    · simpa [mul_inv_rev] using
        (tendsto_const_nhds (x := ‖c‖⁻¹)).mul tendsto_inv_atTop_zero

/-- **Bohr–Fourier ergodic coefficient recovery**: for any `a : AddLpOneAlgebra ℝ` and `v : ℝ`,
the symmetric mean integral of `realFourierEval a t * exp (-i * t * v)` converges to `a.ofConv v`
as `T → +∞`. -/
theorem tendsto_bohrMean_realFourierEval (a : AddLpOneAlgebra ℝ) (v : ℝ) :
    Tendsto
      (fun T : ℝ ↦ ((2 * T : ℂ))⁻¹ *
        ∫ t in (-T)..T, realFourierEval a t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))))
      atTop (𝓝 (a.ofConv v)) := by
  let mean (b : AddLpOneAlgebra ℝ) (T : ℝ) : ℂ :=
    ((2 * T : ℂ))⁻¹ *
      ∫ t in (-T)..T, realFourierEval b t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))
  change Tendsto (mean a) atTop (𝓝 (a.ofConv v))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨S₀, hS₀⟩ := (Metric.tendsto_atTop.mp (AddLpOneAlgebra.hasSum_single a)) (ε / 3) hε3
  let S : Finset ℝ := insert v S₀
  let aS : AddLpOneAlgebra ℝ := ∑ x ∈ S, AddLpOneAlgebra.single x (a.ofConv x)
  let r : AddLpOneAlgebra ℝ := a - aS
  have hr_norm : ‖r‖ < ε / 3 := by
    simpa only [r, aS, dist_eq_norm, norm_sub_rev] using hS₀ S (Finset.subset_insert v S₀)
  have haS_eval (t : ℝ) :
      realFourierEval aS t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) =
        ∑ x ∈ S, a.ofConv x *
          (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))) := by
    have hsum : realFourierEval aS t =
        ∑ x ∈ S, a.ofConv x * Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
      have hmap : realFourierEval aS t = realFourierEvalStarAlgHom t aS := rfl
      rw [hmap]
      simp only [aS, map_sum, realFourierEvalStarAlgHom_apply, realFourierEval_single]
    rw [hsum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hmean_aS : Tendsto (mean aS) atTop (𝓝 (a.ofConv v)) := by
    have hrewrite (T : ℝ) :
        mean aS T = ∑ x ∈ S, a.ofConv x * (((2 * T : ℂ))⁻¹ *
          ∫ t in (-T)..T, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))) := by
      dsimp only [mean]
      simp_rw [haS_eval]
      rw [intervalIntegral.integral_finsetSum fun x _ ↦
        (Continuous.intervalIntegrable (by fun_prop) _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_left_comm]
    have hlim : Tendsto (fun T : ℝ ↦ ∑ x ∈ S, a.ofConv x * (((2 * T : ℂ))⁻¹ *
        ∫ t in (-T)..T, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))))) atTop
        (𝓝 (∑ x ∈ S, a.ofConv x * (if x = v then (1 : ℂ) else 0))) :=
      tendsto_finsetSum S fun x _ ↦
        tendsto_const_nhds.mul (tendsto_bohrMean_exp x v)
    have hsum_val : (∑ x ∈ S, a.ofConv x * (if x = v then (1 : ℂ) else 0)) = a.ofConv v := by
      rw [Finset.sum_eq_single v
          (fun x _ hxv ↦ by rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hxv h), mul_zero])
          (fun hv ↦ False.elim (hv (Finset.mem_insert_self v S₀))),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), mul_one]
    rw [hsum_val] at hlim
    exact hlim.congr fun T ↦ (hrewrite T).symm
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hmean_aS) (ε / 3) hε3
  refine ⟨max T₁ 1, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right T₁ 1) hT)
  have hT1 : T₁ ≤ T := le_trans (le_max_left T₁ 1) hT
  have hsplit : mean a T = mean aS T + mean r T := by
    dsimp only [mean]
    have ha_eq : a = aS + r := by simp [r]
    have hfn : (fun t : ℝ ↦ realFourierEval a t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))) =
        fun t : ℝ ↦ realFourierEval aS t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) +
          realFourierEval r t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))) := by
      ext t; rw [ha_eq, realFourierEval_add, add_mul]
    have hi1 : IntervalIntegrable
        (fun t : ℝ ↦ realFourierEval aS t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))))
        volume (-T) T :=
      ((continuous_realFourierEval aS).mul (by fun_prop)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ realFourierEval r t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ))))
        volume (-T) T :=
      ((continuous_realFourierEval r).mul (by fun_prop)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2, mul_add]
  have hrem_norm : ‖mean r T‖ ≤ ‖r‖ := by
    have hbd : ∀ t ∈ Set.uIoc (-T) T,
        ‖realFourierEval r t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))‖ ≤ ‖r‖ :=
      fun t _ ↦ by
        have hexp_norm : ‖Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))‖ = 1 := by
          rw [show -(Complex.I * (t : ℂ) * (v : ℂ)) = ((-(t * v) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, hexp_norm, mul_one]
        exact norm_realFourierEval_le r t
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)] at hint
    dsimp only [mean]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hT_pos.le]
    calc (2 * T)⁻¹ *
          ‖∫ t in (-T)..T, realFourierEval r t * Complex.exp (-(Complex.I * (t : ℂ) * (v : ℂ)))‖
        ≤ (2 * T)⁻¹ * (‖r‖ * (2 * T)) := by gcongr
      _ = ‖r‖ := by field_simp
  rw [hsplit, dist_eq_norm]
  calc ‖mean aS T + mean r T - a.ofConv v‖
      = ‖(mean aS T - a.ofConv v) + mean r T‖ := by ring_nf
    _ ≤ ‖mean aS T - a.ofConv v‖ + ‖mean r T‖ := norm_add_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add (by simpa [dist_eq_norm] using hT₁ T hT1)
        (lt_of_le_of_lt hrem_norm hr_norm)
    _ < ε := by linarith

/-- Real-line Bohr–Fourier synthesis `realFourierEval : AddLpOneAlgebra ℝ → (ℝ → ℂ)` is
injective. -/
theorem realFourierEval_injective : Function.Injective realFourierEval := by
  intro a b hab
  ext v
  have h1 := tendsto_bohrMean_realFourierEval a v
  have h2 := tendsto_bohrMean_realFourierEval b v
  rw [hab] at h1
  exact tendsto_nhds_unique h1 h2

/-- Two elements of `AddLpOneAlgebra ℝ` have identical `realFourierEval` iff they are equal. -/
theorem realFourierEval_inj {a b : AddLpOneAlgebra ℝ} :
    realFourierEval a = realFourierEval b ↔ a = b :=
  realFourierEval_injective.eq_iff

end BohrErgodic

/-! ### Free `ℤ`-bases and continuous-time Kronecker density -/

section KroneckerDensity

/-- Any finite subset `S : Finset ℝ` generates a finitely generated torsion-free additive subgroup
isomorphic to `Fin d → ℤ` for some `d ≤ S.card`. -/
theorem exists_fin_addEquiv_closure (S : Finset ℝ) :
    ∃ d ≤ S.card, Nonempty ((Fin d → ℤ) ≃+ ↥(AddSubgroup.closure (S : Set ℝ))) := by
  classical
  let H : AddSubgroup ℝ := AddSubgroup.closure (S : Set ℝ)
  have hmfree : IsMulTorsionFree (Multiplicative ↥H) := ⟨fun n hn a b _ hab ↦ by
    have h1 :
        (n : ℝ) * ((Multiplicative.toAdd a : ↥H) : ℝ) =
          (n : ℝ) * ((Multiplicative.toAdd b : ↥H) : ℝ) := by
      have hpow :
          ((Multiplicative.toAdd (a ^ n) : ↥H) : ℝ) =
            ((Multiplicative.toAdd (b ^ n) : ↥H) : ℝ) :=
        congrArg (fun x : Multiplicative ↥H ↦ ((Multiplicative.toAdd x : ↥H) : ℝ)) hab
      simp only [toAdd_pow, AddSubgroup.coe_nsmul, nsmul_eq_mul] at hpow
      exact hpow
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hadd : Multiplicative.toAdd a = Multiplicative.toAdd b :=
      Subtype.ext (mul_left_cancel₀ hn_ne h1)
    exact Multiplicative.toAdd.injective hadd⟩
  let s : Finset (Multiplicative ↥H) :=
    S.attach.image fun x ↦ Multiplicative.ofAdd ⟨x.1, AddSubgroup.subset_closure x.2⟩
  have hcard : s.card ≤ S.card := Finset.card_image_le.trans (by simp)
  have hgen : Subgroup.closure (s : Set (Multiplicative ↥H)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let K : AddSubgroup ℝ :=
      { carrier := {y : ℝ | ∃ hy : y ∈ H,
          Multiplicative.ofAdd ⟨y, hy⟩ ∈ Subgroup.closure (s : Set (Multiplicative ↥H))}
        add_mem' := by
          rintro a b ⟨ha, haK⟩ ⟨hb, hbK⟩
          refine ⟨H.add_mem ha hb, ?_⟩
          have hmem : Multiplicative.ofAdd (⟨a, ha⟩ + ⟨b, hb⟩) ∈
              Subgroup.closure (s : Set (Multiplicative ↥H)) := by
            rw [ofAdd_add]
            exact (Subgroup.closure (s : Set (Multiplicative ↥H))).mul_mem haK hbK
          exact hmem
        zero_mem' := ⟨H.zero_mem, by
          have hmem : Multiplicative.ofAdd (0 : ↥H) ∈
              Subgroup.closure (s : Set (Multiplicative ↥H)) := by
            rw [ofAdd_zero]
            exact (Subgroup.closure (s : Set (Multiplicative ↥H))).one_mem
          exact hmem⟩
        neg_mem' := by
          rintro a ⟨ha, haK⟩
          refine ⟨H.neg_mem ha, ?_⟩
          have hmem : Multiplicative.ofAdd (-⟨a, ha⟩) ∈
              Subgroup.closure (s : Set (Multiplicative ↥H)) := by
            rw [ofAdd_neg]
            exact (Subgroup.closure (s : Set (Multiplicative ↥H))).inv_mem haK
          exact hmem }
    have hSK : (S : Set ℝ) ⊆ K := fun y hy ↦ by
      refine ⟨AddSubgroup.subset_closure hy, Subgroup.subset_closure ?_⟩
      exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach S _, rfl⟩
    have hHK : H ≤ K := (AddSubgroup.closure_le K).mpr hSK
    obtain ⟨hxH, hxK⟩ := hHK (Multiplicative.toAdd x).2
    have hsub : (⟨((Multiplicative.toAdd x : ↥H) : ℝ), hxH⟩ : ↥H) = Multiplicative.toAdd x :=
      Subtype.ext rfl
    rw [hsub] at hxK
    simpa using hxK
  obtain ⟨d, hd, ⟨e⟩⟩ :=
    @CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree (Multiplicative ↥H) _ hmfree s hgen
  let eAdd : (Fin d → ℤ) ≃+ ↥H :=
    { toFun k := Multiplicative.toAdd (e.symm (Multiplicative.ofAdd k))
      invFun h := Multiplicative.toAdd (e (Multiplicative.ofAdd h))
      left_inv k := by simp
      right_inv h := by simp
      map_add' k₁ k₂ := by simp [ofAdd_add, map_mul, toAdd_mul] }
  exact ⟨d, hd.trans hcard, ⟨eAdd⟩⟩

/-- **Continuous-time Kronecker density**: if `(α i)_{i : ι}` satisfies no nontrivial `ℤ`-linear
relation, then `(p.2 * α i - p.1 i)_{i : ι}` as `p` ranges over `(ι → ℤ) × ℝ` is dense in
`ι → ℝ`. -/
theorem denseRange_smul_sub_intCast {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : ∀ k : ι → ℤ, (∑ i, (k i : ℝ) * α i = 0) → k = 0) :
    DenseRange (fun p : (ι → ℤ) × ℝ ↦ fun i : ι ↦ p.2 * α i - (p.1 i : ℝ)) := by
  classical
  let F : (ι → ℤ) × ℝ →+ (ι → ℝ) :=
    AddMonoidHom.mk' (fun p i ↦ p.2 * α i - (p.1 i : ℝ)) fun p q ↦ by
      ext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Int.cast_add]
      ring
  have hF : ∀ p, F p = fun i ↦ p.2 * α i - (p.1 i : ℝ) := fun _ ↦ rfl
  rw [DenseRange, ← funext hF, ← AddMonoidHom.coe_range, AddSubgroup.dense_iff_forall_dual_eq_zero]
  intro f hf
  have hval (p : (ι → ℤ) × ℝ) : ∃ m : ℤ, f (F p) = m := hf _ ⟨p, rfl⟩
  choose k hk using fun j : ι ↦ hval (-Pi.single j 1, 0)
  have he (j : ι) : F (-Pi.single j 1, 0) = Pi.single j 1 := by
    ext i
    by_cases h : i = j <;> simp [hF, h]
  have hfα : f α = 0 := by
    by_contra hne
    obtain ⟨m, hm⟩ := hval (0, (2 * f α)⁻¹)
    have hF0 : F (0, (2 * f α)⁻¹) = (2 * f α)⁻¹ • α := by
      ext i; simp [hF, smul_eq_mul]
    rw [hF0, map_smul, smul_eq_mul] at hm
    have h2inv : (2 * f α)⁻¹ * f α = (2 : ℝ)⁻¹ := by field_simp
    have hhalf : (m : ℝ) * 2 = 1 := by linarith
    have hint : (m * 2 : ℤ) = 1 := by exact_mod_cast hhalf
    omega
  have hrel : ∑ j : ι, (k j : ℝ) * α j = 0 := by
    have hα_sum := congrArg f (pi_eq_sum_univ' α)
    rw [map_sum] at hα_sum
    simp_rw [map_smul, ← he, hk, smul_eq_mul, mul_comm (α _)] at hα_sum
    rw [← hα_sum, hfα]
  have hk0 : k = 0 := hα k hrel
  refine (Pi.basisFun ℝ ι).ext fun j ↦ ?_
  simpa [he, hk0] using hk j

/-- The closure of the image of `realFourierEval (mapAddMonoidHom φ p)` for injective
`φ : (Fin d → ℤ) →+ ℝ` equals the full torus image `Set.range (torusFourierEval p)`. -/
theorem closure_range_realFourierEval_mapAddMonoidHom {d : ℕ} {φ : (Fin d → ℤ) →+ ℝ}
    (hφ : Function.Injective φ) (p : AddLpOneAlgebra (Fin d → ℤ)) :
    closure (Set.range (realFourierEval (AddLpOneAlgebra.mapAddMonoidHom φ p))) =
      Set.range (torusFourierEval p) := by
  have hsub : Set.range (realFourierEval (AddLpOneAlgebra.mapAddMonoidHom φ p)) ⊆
      Set.range (torusFourierEval p) := by
    rintro z ⟨t, rfl⟩
    exact ⟨t • freqVec φ, (realFourierEval_mapAddMonoidHom φ p t).symm⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm ''
      (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  have hrange_eq : Set.range (torusFourierEval p) = (torusFourierEval p) '' K := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro z ⟨ξ, rfl⟩
    let m : Fin d → ℤ := fun j ↦ -⌊ξ j / (2 * Real.pi)⌋
    let η : EuclideanSpace ℝ (Fin d) := ξ + (2 * Real.pi) • intVec m
    have hη_mem : η ∈ K := by
      refine ⟨WithLp.equiv 2 (Fin d → ℝ) η, fun j _ ↦ ?_, rfl⟩
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : (⌊ξ j / (2 * Real.pi)⌋ : ℝ) ≤ ξ j / (2 * Real.pi) := Int.floor_le _
      have h2 : ξ j / (2 * Real.pi) < (⌊ξ j / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hcoord : WithLp.equiv 2 (Fin d → ℝ) η j =
          ξ j - (⌊ξ j / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
        change η j = _
        simp only [η, m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply, Int.cast_neg]
        ring
      have hmul1 : (⌊ξ j / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ ξ j :=
        (le_div_iff₀ h2pi).mp h1
      have hmul2 : ξ j < ((⌊ξ j / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp h2
      rw [hcoord]
      constructor
      · linarith
      · linarith
    exact ⟨η, hη_mem, torusFourierEval_periodic p ξ m⟩
  have hclosed : IsClosed (Set.range (torusFourierEval p)) := by
    rw [hrange_eq]
    exact (hK_compact.image (continuous_torusFourierEval p)).isClosed
  refine Subset.antisymm (closure_minimal hsub hclosed) ?_
  rintro _ ⟨ξ, rfl⟩
  let α : Fin d → ℝ := fun j ↦ freqVec φ j / (2 * Real.pi)
  have hα : ∀ k : Fin d → ℤ, (∑ j, (k j : ℝ) * α j = 0) → k = 0 := by
    intro k hk
    have hsum : ∑ j, (k j : ℝ) * α j = (2 * Real.pi)⁻¹ * φ k := by
      have hk_sum : k = ∑ j : Fin d, k j • Pi.single j (1 : ℤ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hk_sum, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul]
      simp only [α, freqVec_apply]
      ring
    rw [hsum, mul_eq_zero] at hk
    rcases hk with h2pi | hφk
    · exfalso; exact (inv_ne_zero (by positivity : 2 * Real.pi ≠ 0)) h2pi
    · exact hφ (hφk.trans (map_zero φ).symm)
  have hdense := denseRange_smul_sub_intCast hα
  let Ψ : (Fin d → ℝ) → ℂ := fun x ↦
    torusFourierEval p (WithLp.toLp 2 (fun j : Fin d ↦ (2 * Real.pi) * x j))
  have hΨ_cont : Continuous Ψ :=
    (continuous_torusFourierEval p).comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)))
  let x₀ : Fin d → ℝ := fun j ↦ ξ j / (2 * Real.pi)
  have hΨx₀ : Ψ x₀ = torusFourierEval p ξ := by
    dsimp only [Ψ]
    congr 1
    ext j
    simp [x₀, mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
  rw [← hΨx₀]
  have hmem : Ψ x₀ ∈ closure (Ψ '' Set.range (fun q : (Fin d → ℤ) × ℝ ↦
      fun j : Fin d ↦ q.2 * α j - (q.1 j : ℝ))) := by
    have hx₀_mem : x₀ ∈ closure (Set.range (fun q : (Fin d → ℤ) × ℝ ↦
        fun j : Fin d ↦ q.2 * α j - (q.1 j : ℝ))) := by
      rw [hdense.closure_range]; exact Set.mem_univ _
    exact mem_closure_image hΨ_cont.continuousAt hx₀_mem
  refine closure_mono ?_ hmem
  rintro z ⟨_, ⟨⟨m, t⟩, rfl⟩, rfl⟩
  refine ⟨t, ?_⟩
  rw [realFourierEval_mapAddMonoidHom]
  have hshift : (WithLp.toLp 2 fun j : Fin d ↦ (2 * Real.pi) * (t * α j - (m j : ℝ))) =
      t • freqVec φ + (2 * Real.pi) • intVec (-m) := by
    ext j
    simp only [α, freqVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intVec_apply,
      Pi.neg_apply, Int.cast_neg]
    have h2pi : (2 * Real.pi) ≠ 0 := by positivity
    calc (2 * Real.pi) * (t * (φ (Pi.single j 1) / (2 * Real.pi)) - (m j : ℝ))
        = t * φ (Pi.single j 1) + (2 * Real.pi) * -(m j : ℝ) := by
          rw [mul_sub, mul_left_comm, mul_div_cancel₀ _ h2pi]; ring
      _ = t * (freqVec φ) j + (2 * Real.pi) * -(m j : ℝ) := by rw [freqVec_apply]
  have hΨm : Ψ (fun j ↦ t * α j - (m j : ℝ)) = torusFourierEval p (t • freqVec φ) := by
    dsimp only [Ψ]
    rw [hshift, torusFourierEval_periodic]
  exact hΨm.symm

end KroneckerDensity

/-! ### The Pitt–Wiener $1/f$ theorem, spectrum, and small-perturbation logarithm -/

section PittWiener

private lemma exists_fin_mapAddMonoidHom_eq_sum (a : AddLpOneAlgebra ℝ) (S : Finset ℝ) :
    ∃ (d : ℕ) (φ : (Fin d → ℤ) →+ ℝ) (p : AddLpOneAlgebra (Fin d → ℤ)),
      Function.Injective φ ∧
        AddLpOneAlgebra.mapAddMonoidHom φ p = ∑ x ∈ S, AddLpOneAlgebra.single x (a.ofConv x) := by
  classical
  obtain ⟨d, _, ⟨e⟩⟩ := exists_fin_addEquiv_closure S
  let φ : (Fin d → ℤ) →+ ℝ :=
    (AddSubgroup.subtype (AddSubgroup.closure (S : Set ℝ))).comp e.toAddMonoidHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  let p : AddLpOneAlgebra (Fin d → ℤ) :=
    ∑ x ∈ S.attach,
      AddLpOneAlgebra.single (e.symm ⟨x.1, AddSubgroup.subset_closure x.2⟩) (a.ofConv x.1)
  refine ⟨d, φ, p, hφ, ?_⟩
  simp only [p, map_sum, AddLpOneAlgebra.mapAddMonoidHom_single]
  have hterm (x : {x : ℝ // x ∈ S}) :
      φ (e.symm ⟨x.1, AddSubgroup.subset_closure x.2⟩) = x.1 := by
    change ((e (e.symm ⟨x.1, AddSubgroup.subset_closure x.2⟩) :
      ↥(AddSubgroup.closure (S : Set ℝ))) : ℝ) = x.1
    rw [e.apply_symm_apply]
  simp_rw [hterm]
  exact Finset.sum_attach S fun x ↦ AddLpOneAlgebra.single x (a.ofConv x)

/-- **Pitt–Wiener $1/f$ invertibility theorem on `AddLpOneAlgebra ℝ`**: an element `a` is
invertible in `AddLpOneAlgebra ℝ` if and only if `realFourierEval a` is bounded away from zero on
`ℝ`. -/
theorem isUnit_addLpOneAlgebra_real_iff {a : AddLpOneAlgebra ℝ} :
    IsUnit a ↔ ∃ c > 0, ∀ t : ℝ, c ≤ ‖realFourierEval a t‖ := by
  refine ⟨fun ha ↦ ?_, fun ⟨c, hc, hbound⟩ ↦ ?_⟩
  · let u := ha.unit
    let b : AddLpOneAlgebra ℝ := (↑u⁻¹ : AddLpOneAlgebra ℝ)
    have hmul : a * b = 1 := Units.mul_inv u
    refine ⟨(‖b‖ + 1)⁻¹, by positivity, fun t ↦ ?_⟩
    have hprod : realFourierEval a t * realFourierEval b t = 1 := by
      rw [← realFourierEval_mul, hmul, realFourierEval_one]
    have h1 : 1 ≤ ‖realFourierEval a t‖ * (‖b‖ + 1) := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖realFourierEval a t‖ * ‖realFourierEval b t‖ := by rw [← hprod, norm_mul]
        _ ≤ ‖realFourierEval a t‖ * ‖b‖ :=
          mul_le_mul_of_nonneg_left (norm_realFourierEval_le b t) (norm_nonneg _)
        _ ≤ ‖realFourierEval a t‖ * (‖b‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    exact (inv_le_iff_one_le_mul₀' (by positivity : 0 < ‖b‖ + 1)).mpr
      (by simpa [mul_comm] using h1)
  · by_contra ha
    obtain ⟨χ₀, hχ₀⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
    let χ : AddLpOneAlgebra ℝ →ₐ[ℂ] ℂ := WeakDual.CharacterSpace.equivAlgHom χ₀
    have hχa : χ a = 0 := hχ₀
    have hc3 : 0 < c / 3 := by positivity
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp (AddLpOneAlgebra.hasSum_single a)) (c / 3) hc3
    let aS : AddLpOneAlgebra ℝ := ∑ x ∈ S, AddLpOneAlgebra.single x (a.ofConv x)
    have hdiff : ‖a - aS‖ < c / 3 := by
      simpa only [aS, dist_eq_norm, norm_sub_rev] using hS S le_rfl
    have hχ_aS : ‖χ aS‖ < c / 3 := by
      have h1 : ‖χ aS‖ = ‖χ (aS - a)‖ := by rw [map_sub, hχa, sub_zero]
      rw [h1]
      exact (AddLpOneAlgebra.norm_algHom_le χ (aS - a)).trans_lt
        (by simpa [norm_sub_rev] using hdiff)
    have haS_low (t : ℝ) : 2 * c / 3 ≤ ‖realFourierEval aS t‖ := by
      have htri : ‖realFourierEval a t‖ ≤
          ‖realFourierEval aS t‖ + ‖realFourierEval (a - aS) t‖ := by
        calc ‖realFourierEval a t‖
            = ‖realFourierEval aS t + realFourierEval (a - aS) t‖ := by
              rw [← realFourierEval_add, add_sub_cancel]
          _ ≤ ‖realFourierEval aS t‖ + ‖realFourierEval (a - aS) t‖ := norm_add_le _ _
      have h2 := (norm_realFourierEval_le (a - aS) t).trans_lt hdiff
      linarith [hbound t]
    obtain ⟨d, φ, p, hφ, hp⟩ := exists_fin_mapAddMonoidHom_eq_sum a S
    let ψ : AddLpOneAlgebra (Fin d → ℤ) →ₐ[ℂ] ℂ :=
      χ.comp (AddLpOneAlgebra.mapAddMonoidHom φ).toAlgHom
    obtain ⟨ξ, hξ⟩ := exists_torusFourierEval_eq_algHom ψ
    have hχ_torus : χ aS = torusFourierEval p ξ := by
      change χ (∑ x ∈ S, AddLpOneAlgebra.single x (a.ofConv x)) = torusFourierEval p ξ
      rw [← hp]
      exact hξ p
    have hmem_clos : torusFourierEval p ξ ∈ closure (Set.range (realFourierEval aS)) := by
      change torusFourierEval p ξ ∈
        closure (Set.range (realFourierEval (∑ x ∈ S, AddLpOneAlgebra.single x (a.ofConv x))))
      rw [← hp, closure_range_realFourierEval_mapAddMonoidHom hφ p]
      exact ⟨ξ, rfl⟩
    have hclos_bound : ∀ z ∈ closure (Set.range (realFourierEval aS)), 2 * c / 3 ≤ ‖z‖ := by
      refine (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr ?_
      rintro _ ⟨t, rfl⟩
      exact haS_low t
    have hcontra := hclos_bound (torusFourierEval p ξ) hmem_clos
    rw [← hχ_torus] at hcontra
    linarith

/-- The complex spectrum of `a : AddLpOneAlgebra ℝ` equals the closure of the range of
`realFourierEval a`. -/
theorem spectrum_addLpOneAlgebra_real_eq_closure_range (a : AddLpOneAlgebra ℝ) :
    spectrum ℂ a = closure (Set.range (realFourierEval a)) := by
  have hmap (z : ℂ) (t : ℝ) :
      realFourierEval (algebraMap ℂ (AddLpOneAlgebra ℝ) z - a) t = z - realFourierEval a t := by
    rw [← realFourierEvalStarAlgHom_apply, map_sub, AlgHomClass.commutes]; rfl
  ext z
  rw [spectrum.mem_iff, isUnit_addLpOneAlgebra_real_iff]
  push Not
  simp only [hmap z, Metric.mem_closure_range_iff, dist_eq_norm]

/-- **Small-perturbation internal logarithm on `AddLpOneAlgebra ℝ`**: if `realFourierEval a 0 = 1`
and `‖realFourierEval a t - 1‖ ≤ r` for all `t : ℝ` with `r < 1`, then `a = NormedSpace.exp b` for
some `b : AddLpOneAlgebra ℝ` whose real-line Fourier synthesis equals
`PaperLib.Complex.continuousLog (realFourierEval a)`. -/
theorem exists_exp_eq_of_norm_realFourierEval_sub_one_le {a : AddLpOneAlgebra ℝ}
    (h0 : realFourierEval a 0 = 1) {r : ℝ} (hr : r < 1)
    (hb : ∀ t : ℝ, ‖realFourierEval a t - 1‖ ≤ r) :
    ∃ b : AddLpOneAlgebra ℝ,
      a = NormedSpace.exp b ∧
        ∀ t : ℝ, realFourierEval b t = PaperLib.Complex.continuousLog (realFourierEval a) t := by
  let +nondep : NormedAlgebra ℚ (AddLpOneAlgebra ℝ) := .restrictScalars ℚ ℂ (AddLpOneAlgebra ℝ)
  have hspec : spectrum ℂ a ⊆ Metric.closedBall (1 : ℂ) r := by
    rw [spectrum_addLpOneAlgebra_real_eq_closure_range]
    refine Metric.isClosed_closedBall.closure_subset_iff.mpr ?_
    rintro _ ⟨t, rfl⟩
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hb t)
  have h0_hull : (0 : ℂ) ∉ TauCeti.filledHull (spectrum ℂ a) := by
    let ray : Set ℂ := (fun t : ℝ ↦ (-t : ℂ)) '' Set.Ici 0
    have hray_conn : IsPreconnected ray :=
      isPreconnected_Ici.image _ (Complex.continuous_ofReal.neg).continuousOn
    have hray_sub : ray ⊆ (spectrum ℂ a)ᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      have hball := Metric.mem_closedBall.mp (hspec hmem)
      rw [dist_eq_norm, show (-t : ℂ) - 1 = -(((t + 1 : ℝ) : ℂ)) by push_cast; ring, norm_neg,
        Complex.norm_of_nonneg (by linarith [Set.mem_Ici.mp ht])] at hball
      linarith [Set.mem_Ici.mp ht]
    have hsub_comp : ray ⊆ connectedComponentIn (spectrum ℂ a)ᶜ 0 :=
      hray_conn.subset_connectedComponentIn ⟨0, Set.self_mem_Ici, by simp⟩ hray_sub
    intro hmem
    obtain ⟨C, hC⟩ :=
      (TauCeti.mem_filledHull_iff.mp hmem).subset hsub_comp |>.subset_closedBall (0 : ℂ)
    let t : ℝ := max (|C| + 1) 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have hCmem : ‖(-t : ℂ)‖ ≤ C := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hC ⟨t, ht0, rfl⟩
    rw [norm_neg, Complex.norm_of_nonneg ht0] at hCmem
    linarith [le_max_left (|C| + 1) 0, le_abs_self C]
  obtain ⟨b', hb'⟩ := NormedSpace.mem_range_exp_of_notMem_filledHull_spectrum h0_hull
  let c₀ : ℂ := realFourierEval b' 0
  let b : AddLpOneAlgebra ℝ := b' - AddLpOneAlgebra.single 0 c₀
  have hhexp_c₀ : Complex.exp c₀ = 1 := by
    simpa only [c₀, ← realFourierEval_exp, hb'] using h0
  have ha_exp : a = NormedSpace.exp b := by
    have hsub : NormedSpace.exp b =
        NormedSpace.exp b' * NormedSpace.exp (-AddLpOneAlgebra.single (0 : ℝ) c₀) := by
      dsimp only [b]; rw [sub_eq_add_neg, NormedSpace.exp_add]
    have hinv : NormedSpace.exp (-AddLpOneAlgebra.single (0 : ℝ) c₀) = 1 := by
      rw [← AddLpOneAlgebra.algebraMap_eq_single, ← map_neg, ← NormedSpace.algebraMap_exp_comm,
        ← Complex.exp_eq_exp_ℂ, Complex.exp_neg, hhexp_c₀, inv_one, map_one]
    rw [hsub, hinv, mul_one, hb']
  have hlog_eq : PaperLib.Complex.continuousLog (realFourierEval a) = realFourierEval b := by
    refine PaperLib.Complex.continuousLog_eq_of_continuous_of_exp_eq
      (continuous_realFourierEval b) ?_ (fun t ↦ by rw [← realFourierEval_exp, ← ha_exp])
    simp [b, c₀]
  exact ⟨b, ha_exp, fun t ↦ (congrFun hlog_eq t).symm⟩

end PittWiener

/-! ### Explicit separating witnesses on `AddLpOneAlgebra ℝ` -/

section Witnesses

/-- Pointwise-nonvanishing non-unit witness in `AddLpOneAlgebra ℝ`:
`1/2 * δ₀ + 1/4 * δ_{√2} + 1/4 * δ₁`. -/
def pittWienerWitness : AddLpOneAlgebra ℝ :=
  AddLpOneAlgebra.single (0 : ℝ) (1 / 2 : ℂ) +
    AddLpOneAlgebra.single (Real.sqrt 2) (1 / 4 : ℂ) +
    AddLpOneAlgebra.single 1 (1 / 4 : ℂ)

/-- Definitional expansion of `pittWienerWitness`. -/
theorem pittWienerWitness_def :
    pittWienerWitness =
      AddLpOneAlgebra.single (0 : ℝ) (1 / 2 : ℂ) +
        AddLpOneAlgebra.single (Real.sqrt 2) (1 / 4 : ℂ) +
        AddLpOneAlgebra.single 1 (1 / 4 : ℂ) := (rfl)

/-- Real-line Fourier evaluation of `pittWienerWitness`. -/
@[simp] theorem realFourierEval_pittWienerWitness (t : ℝ) :
    realFourierEval pittWienerWitness t =
      (1 / 2 : ℂ) + (1 / 4 : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ)) +
        (1 / 4 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) := by
  rw [pittWienerWitness_def, realFourierEval_add, realFourierEval_add,
    realFourierEval_single, realFourierEval_single, realFourierEval_single]
  simp

/-- `realFourierEval pittWienerWitness` vanishes nowhere on `ℝ`. -/
theorem realFourierEval_pittWienerWitness_ne_zero (t : ℝ) :
    realFourierEval pittWienerWitness t ≠ 0 := by
  intro h0
  have hre : (realFourierEval pittWienerWitness t).re = 0 := by rw [h0, Complex.zero_re]
  rw [realFourierEval_pittWienerWitness] at hre
  have hre_exp (x : ℝ) : (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))).re = Real.cos (t * x) := by
    rw [show Complex.I * (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hre_exp1 : (Complex.exp (Complex.I * (t : ℂ))).re = Real.cos t := by
    simpa using hre_exp 1
  simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
    Complex.div_ofNat_im, Complex.one_im, hre_exp, hre_exp1] at hre
  have hcos1 : Real.cos t = -1 := by
    linarith [Real.neg_one_le_cos (t * Real.sqrt 2), Real.neg_one_le_cos t]
  have hcos2 : Real.cos (t * Real.sqrt 2) = -1 := by linarith
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.mp hcos1
  obtain ⟨n, hn⟩ := Real.cos_eq_neg_one_iff.mp hcos2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm_eq : t = ((1 + 2 * m : ℤ) : ℝ) * Real.pi := by
    rw [← hm]; push_cast; ring
  have hn_eq : t * Real.sqrt 2 = ((1 + 2 * n : ℤ) : ℝ) * Real.pi := by
    rw [← hn]; push_cast; ring
  rw [hm_eq, mul_assoc, mul_comm Real.pi (Real.sqrt 2), ← mul_assoc] at hn_eq
  have hq_real : ((1 + 2 * m : ℤ) : ℝ) * Real.sqrt 2 = ((1 + 2 * n : ℤ) : ℝ) :=
    mul_right_cancel₀ hpi hn_eq
  have hm_ne : (1 + 2 * m : ℤ) ≠ 0 := by omega
  have hrat : Real.sqrt 2 = (((1 + 2 * n : ℤ) / (1 + 2 * m : ℤ) : ℚ) : ℝ) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff (Int.cast_ne_zero.mpr hm_ne),
      mul_comm, hq_real]
  exact irrational_sqrt_two.ne_rat ((1 + 2 * n : ℤ) / (1 + 2 * m : ℤ)) hrat

/-- `pittWienerWitness` is not invertible in `AddLpOneAlgebra ℝ` because its Fourier transform
comes arbitrarily close to `0` at odd multiples of `π`. -/
theorem not_isUnit_pittWienerWitness : ¬ IsUnit pittWienerWitness := by
  rw [isUnit_addLpOneAlgebra_real_iff]
  rintro ⟨c, hc, hbound⟩
  have hα : ∀ x : ℤ × (Fin 1 → ℤ),
      (x.1 : ℝ) + ∑ i : Fin 1, (x.2 i : ℝ) * Real.sqrt 2 = 0 → x = 0 := by
    rintro ⟨a, b⟩ hab
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hab
    have hb0 : b 0 = 0 := by
      by_contra hne
      have hrat : Real.sqrt 2 = ((-a / b 0 : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast,
          eq_div_iff (Int.cast_ne_zero.mpr hne)]
        linarith
      exact irrational_sqrt_two.ne_rat (-a / b 0) hrat
    have ha0 : a = 0 := by
      rw [hb0, Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at hab
      exact hab
    exact Prod.ext ha0 (funext fun i ↦ by fin_cases i; exact hb0)
  let ε : ℝ := c / (2 * Real.pi)
  have hε : 0 < ε := by positivity
  obtain ⟨⟨k, m⟩, hkm⟩ :=
    (TauCeti.kronecker_approximation hα (fun _ ↦ (1 - Real.sqrt 2) / 2) hε).nonempty
  have hkm0 := hkm 0
  dsimp only at hkm0
  let t : ℝ := (2 * (m : ℝ) + 1) * Real.pi
  let δ : ℝ := 2 * Real.pi * (Real.sqrt 2 * (m : ℝ) - (k 0 : ℝ) - (1 - Real.sqrt 2) / 2)
  have hδ : |δ| ≤ c := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc 2 * Real.pi * |Real.sqrt 2 * (m : ℝ) - (k 0 : ℝ) - (1 - Real.sqrt 2) / 2|
        ≤ 2 * Real.pi * ε := by gcongr
      _ = c := by simp only [ε]; field_simp
  have hexp1 : Complex.exp (Complex.I * (t : ℂ)) = -1 := by
    have hsplit : Complex.I * (t : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      simp only [t]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I m, one_mul, Complex.exp_pi_mul_I]
  have hexp2 :
      Complex.exp (Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ)) =
        -Complex.exp (Complex.I * (δ : ℂ)) := by
    have hsplit : Complex.I * (t : ℂ) * (Real.sqrt 2 : ℂ) =
        Complex.I * (δ : ℂ) + ((k 0 : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
      simp only [t, δ]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (k 0), one_mul,
      Complex.exp_pi_mul_I, mul_neg_one]
  have heval : realFourierEval pittWienerWitness t =
      (1 / 4 : ℂ) * (1 - Complex.exp (Complex.I * (δ : ℂ))) := by
    rw [realFourierEval_pittWienerWitness, hexp1, hexp2]; ring
  have hnorm_lt : ‖realFourierEval pittWienerWitness t‖ < c := by
    rw [heval, norm_mul, show ‖(1 / 4 : ℂ)‖ = (1 / 4 : ℝ) by norm_num, norm_sub_rev]
    calc (1 / 4 : ℝ) * ‖Complex.exp (Complex.I * (δ : ℂ)) - 1‖
        ≤ (1 / 4 : ℝ) * ‖δ‖ := by
          gcongr; exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ ≤ (1 / 4 : ℝ) * c := by rw [Real.norm_eq_abs]; gcongr
      _ < c := by linarith
  exact hnorm_lt.not_ge (hbound t)

/-- Existential separation witness: there exists an element of `AddLpOneAlgebra ℝ` whose
real-line Fourier evaluation vanishes nowhere on `ℝ`, yet is not a unit. -/
theorem exists_forall_realFourierEval_ne_zero_not_isUnit :
    ∃ a : AddLpOneAlgebra ℝ, (∀ t : ℝ, realFourierEval a t ≠ 0) ∧ ¬ IsUnit a :=
  ⟨pittWienerWitness, realFourierEval_pittWienerWitness_ne_zero, not_isUnit_pittWienerWitness⟩

/-- Positive unit witness on `AddLpOneAlgebra ℝ`: `2 + single 1 1` is a unit because its
real-line Fourier evaluation has norm at least `1` everywhere on `ℝ`. -/
theorem isUnit_two_add_single_real :
    IsUnit ((2 : AddLpOneAlgebra ℝ) + AddLpOneAlgebra.single (1 : ℝ) 1) := by
  rw [isUnit_addLpOneAlgebra_real_iff]
  refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
  have heval : realFourierEval ((2 : AddLpOneAlgebra ℝ) + AddLpOneAlgebra.single (1 : ℝ) 1) t =
      (2 : ℂ) + Complex.exp (Complex.I * (t : ℂ)) := by
    rw [realFourierEval_add, show (2 : AddLpOneAlgebra ℝ) = 1 + 1 from one_add_one_eq_two.symm,
      realFourierEval_add, realFourierEval_one, realFourierEval_single, one_add_one_eq_two,
      one_mul, Complex.ofReal_one, mul_one]
  rw [heval]
  have h1 : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have htri := norm_sub_le ((2 : ℂ) + Complex.exp (Complex.I * (t : ℂ)))
    (Complex.exp (Complex.I * (t : ℂ)))
  rw [add_sub_cancel_right, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, h1] at htri
  linarith

end Witnesses

end PaperLib.DiscreteConvolution
