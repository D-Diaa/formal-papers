/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.LinearHaarMeasure

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.HeckeRing.LinearExtension
import TauCeti.NumberTheory.HeckeRing.Multiplicity.Support

/-!
# Spherical Haar-Convolution Hecke Algebra for `GL_n(F)`

Over a nonarchimedean local field `F` with integers `𝒪[F]` and maximal compact open subgroup
`K₀ = integralSubgroup (Fin n) 𝒪[F]` of `GL_n(F)`, this module connects the combinatorial
spherical Hecke algebra `𝕋 ⊤ K₀ ℂ` to Haar convolution on `GL_n(F)` (`glHaarMeasure F n`):

* **Double-coset Haar volumes and finite-coset integration**: `isOpen_doubleCoset_integralSubgroup`,
  `isCompact_doubleCoset_integralSubgroup`, `isClopen_doubleCoset_integralSubgroup`,
  `glHaarMeasure_doubleCoset_eq_card`, `glHaarMeasure_compact_open_index`, and
  `integral_glHaarMeasure_of_rightInvariant`.
* **Haar convolution helpers**: `glConvolution`, `hasCompactSupport_glConvolution`,
  `glConvolution_biinv`, `glConvolution_assoc`, `glConvolution_add_right`,
  `glConvolution_add_left`, `glConvolution_smul_left`, and `glConvolution_smul_right`.
* **Spherical Haar-convolution algebra `SphericalHeckeConv`**: `SphericalHeckeConv`,
  `SphericalHeckeConv.instRing`, `SphericalHeckeConv.instAlgebraComplex`,
  `SphericalHeckeConv.doubleCosetIndicator`, and the canonical `ℂ`-algebra isomorphism
  `sphericalHeckeConvAlgEquiv : 𝕋 ⊤ K₀ ℂ ≃ₐ[ℂ] SphericalHeckeConv F n`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* P. Cartier, *Representations of $\mathfrak{p}$-adic groups: a survey*, Automorphic Forms,
  Representations and $L$-Functions, Proc. Sympos. Pure Math. 33 (1979), part 1, 111–155.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField MeasureTheory Matrix.GeneralLinearGroup
open scoped Pointwise ENNReal Topology HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

/-! ### 1. Coset and Double-Coset Haar-Integral Formulas -/

section DoubleCosetHaar

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The compact open integral subgroup `integralOpenSubgroup F n` is compact as a subset of
`GL (Fin n) F`. -/
theorem isCompact_integralOpenSubgroup (n : ℕ) :
    IsCompact (integralOpenSubgroup F n : Set (GL (Fin n) F)) := by
  change IsCompact ((integralOpenSubgroup F n).toSubgroup : Set (GL (Fin n) F))
  rw [integralOpenSubgroup_toSubgroup]; exact isCompact_integralSubgroup (F := F) n

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma mem_leftCoset_iff_mk_bot_eq {n : ℕ} {K : Subgroup (GL (Fin n) F)}
    (z : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K) (x : GL (Fin n) F) :
    x ∈ (z.rep : GL (Fin n) F) • (K : Set (GL (Fin n) F)) ↔
      HeckeCoset.mk ⊥ K ⟨x, Submonoid.mem_top x⟩ = z := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
  exact ⟨fun hx ↦
      ((HeckeCoset.mk_bot_eq_mk_bot (H := K)).mpr hx).symm.trans (HeckeCoset.mk_rep z),
    fun hx ↦ (HeckeCoset.mk_bot_eq_mk_bot (H := K)).mp ((HeckeCoset.mk_rep z).trans hx.symm)⟩

private lemma doubleCoset_eq_biUnion_smulOrbit (n : ℕ) (g : GL (Fin n) F) :
    DoubleCoset.doubleCoset g (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
        (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) =
      ⋃ z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ 1,
        (z.rep : GL (Fin n) F) • (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) := by
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; ext x; simp only [Set.mem_iUnion, exists_prop]
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hxz⟩ ↦ ?_⟩
  · let q := HeckeCoset.mk ⊥ K₀ ⟨x, Submonoid.mem_top x⟩
    refine ⟨q, ?_, (mem_leftCoset_iff_mk_bot_eq F q x).mpr rfl⟩
    rw [← HeckeCoset.mk_rep q, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one,
      inv_one, one_mul]
    obtain ⟨k₁, hk₁, k₂, hk₂, hxeq⟩ := DoubleCoset.mem_doubleCoset.mp hx
    have hq_mem : (x : GL (Fin n) F)⁻¹ * q.rep ∈ K₀ := by
      simpa [q] using K₀.inv_mem (HeckeCoset.inv_rep_mul_mem ⟨x, Submonoid.mem_top x⟩)
    exact DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂ * ((x : GL (Fin n) F)⁻¹ * q.rep),
      K₀.mul_mem hk₂ hq_mem, by rw [hxeq]; group⟩
  · rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one,
      inv_one, one_mul] at hz
    obtain ⟨k₁, hk₁, k₂, hk₂, hzrep⟩ := DoubleCoset.mem_doubleCoset.mp hz
    obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hxz
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨k₁, hk₁, k₂ * k, K₀.mul_mem hk₂ hk, by rw [smul_eq_mul, hzrep]; group⟩

/-- Every `K₀`-double coset in `GL_n(F)` is open. -/
theorem isOpen_doubleCoset_integralSubgroup (n : ℕ) (g : GL (Fin n) F) :
    IsOpen (DoubleCoset.doubleCoset g (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) :=
  doubleCoset_eq_biUnion_smulOrbit F n g ▸
    isOpen_biUnion fun z _ ↦ isOpen_leftCoset_integralSubgroup F n z.rep

/-- Every `K₀`-double coset in `GL_n(F)` is compact. -/
theorem isCompact_doubleCoset_integralSubgroup (n : ℕ) (g : GL (Fin n) F) :
    IsCompact (DoubleCoset.doubleCoset g (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) :=
  doubleCoset_eq_biUnion_smulOrbit F n g ▸ (HeckeCoset.smulOrbit _ _ _).isCompact_biUnion
    fun z _ ↦ isCompact_leftCoset_integralSubgroup F n z.rep

/-- Every `K₀`-double coset in `GL_n(F)` is clopen. -/
theorem isClopen_doubleCoset_integralSubgroup (n : ℕ) (g : GL (Fin n) F) :
    IsClopen (DoubleCoset.doubleCoset g (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) :=
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  ⟨(isCompact_doubleCoset_integralSubgroup F n g).isClosed,
    isOpen_doubleCoset_integralSubgroup F n g⟩

/-- The constant indicator function on a double coset `K₀ g K₀` is continuous. -/
theorem continuous_doubleCoset_indicator {E : Type*} [TopologicalSpace E] [Zero E]
    (n : ℕ) (g : GL (Fin n) F) (c : E) :
    Continuous ((DoubleCoset.doubleCoset g (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))).indicator fun _ ↦ c) :=
  continuous_indicator_const_of_isClopen (isClopen_doubleCoset_integralSubgroup F n g) c

/-- The constant indicator function on a double coset `K₀ g K₀` has compact support. -/
theorem hasCompactSupport_doubleCoset_indicator {E : Type*} [Zero E]
    (n : ℕ) (g : GL (Fin n) F) (c : E) :
    HasCompactSupport ((DoubleCoset.doubleCoset g
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))).indicator fun _ ↦ c) :=
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  HasCompactSupport.of_support_subset_isCompact (isCompact_doubleCoset_integralSubgroup F n g)
    fun _ hx ↦ by_contra fun hnx ↦ hx (Set.indicator_of_notMem hnx _)

/-- The normalized Haar measure of a double coset `K₀ D.rep K₀` equals the number of left
`K₀`-cosets in `HeckeCoset.smulOrbit K₀ D.rep 1`. -/
theorem glHaarMeasure_doubleCoset_eq_card (n : ℕ)
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    glHaarMeasure F n (DoubleCoset.doubleCoset (D.rep : GL (Fin n) F)
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))) =
      ((HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F]) D.rep 1).card : ℝ≥0∞) := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; rw [doubleCoset_eq_biUnion_smulOrbit F n (D.rep : _)]
  let S := HeckeCoset.smulOrbit K₀ ⟨(D.rep : GL (Fin n) F), Submonoid.mem_top _⟩ 1
  have hdisj : Set.PairwiseDisjoint (S : Set (HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ K₀))
      fun z ↦ (z.rep : GL (Fin n) F) • (K₀ : Set (GL (Fin n) F)) := fun z₁ _ z₂ _ hne ↦
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [mem_leftCoset_iff_mk_bot_eq] at hx₁ hx₂; exact hne (hx₁.symm.trans hx₂)
  change glHaarMeasure F n (⋃ z ∈ S, (z.rep : GL (Fin n) F) • (K₀ : Set (GL (Fin n) F))) = _
  rw [MeasureTheory.measure_biUnion_finset hdisj fun z _ ↦
      (isOpen_leftCoset_integralSubgroup F n z.rep).measurableSet,
    Finset.sum_congr rfl fun z _ ↦ glHaarMeasure_leftCoset F n z.rep,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Finite-index Haar volume scaling `μ(U₀) = [U₀ : K] · μ(K)` for open subgroups `K ≤ U₀`
with finite quotient. -/
theorem glHaarMeasure_compact_open_index {n : ℕ} {U₀ K : OpenSubgroup (GL (Fin n) F)}
    (hK_le : K ≤ U₀) [Fintype (U₀.toSubgroup ⧸ K.toSubgroup.subgroupOf U₀.toSubgroup)] :
    glHaarMeasure F n (U₀ : Set (GL (Fin n) F)) =
      (Fintype.card (U₀.toSubgroup ⧸ K.toSubgroup.subgroupOf U₀.toSubgroup) : ℝ≥0∞) *
        glHaarMeasure F n (K : Set (GL (Fin n) F)) := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  have := isHaarMeasure_glHaarMeasure F n; let N := K.toSubgroup.subgroupOf U₀.toSubgroup
  have hUeq : (U₀ : Set (GL (Fin n) F)) = ⋃ c ∈ (Finset.univ : Finset (U₀.toSubgroup ⧸ N)),
      (c.out : GL (Fin n) F) • (K : Set (GL (Fin n) F)) := by
    ext x; simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]; constructor
    · intro hx; let c : U₀.toSubgroup ⧸ N := QuotientGroup.mk ⟨x, hx⟩
      refine ⟨c, Set.mem_smul_set.mpr ⟨(c.out : GL (Fin n) F)⁻¹ * x, ?_,
        by rw [smul_eq_mul, mul_inv_cancel_left]⟩⟩
      simpa [N, Subgroup.mem_subgroupOf, c] using QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
    · rintro ⟨c, k, hk, rfl⟩; exact U₀.mul_mem c.out.2 (hK_le hk)
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (U₀.toSubgroup ⧸ N)) : Set (U₀.toSubgroup ⧸ N))
      fun c : U₀.toSubgroup ⧸ N ↦ (c.out : GL (Fin n) F) • (K : Set (GL (Fin n) F)) :=
    fun c₁ _ c₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne <| by
      obtain ⟨k₁, hk₁, rfl⟩ := Set.mem_smul_set.mp hx₁
      obtain ⟨k₂, hk₂, hxk⟩ := Set.mem_smul_set.mp hx₂
      rw [← QuotientGroup.out_eq' c₁, ← QuotientGroup.out_eq' c₂, QuotientGroup.eq]
      change ((c₁.out⁻¹ * c₂.out : U₀.toSubgroup) : GL (Fin n) F) ∈ K
      rw [Subgroup.coe_mul, Subgroup.coe_inv, show (c₁.out : GL (Fin n) F)⁻¹ * c₂.out = k₁ * k₂⁻¹
        by simp_rw [smul_eq_mul] at hxk ⊢
           rw [← mul_inv_cancel_right (c₂.out : GL (Fin n) F) k₂, hxk]; group]
      exact K.mul_mem hk₁ (K.inv_mem hk₂)
  rw [hUeq, MeasureTheory.measure_biUnion_finset hdisj fun c _ ↦
      ((Homeomorph.mulLeft (c.out : GL (Fin n) F)).isOpenMap _ K.isOpen).measurableSet]
  simp only [MeasureTheory.measure_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl

/-- Integration of a right-`K`-invariant function supported on finitely many left `K`-cosets
reduces to `∑ i ∈ S, μ(K) * φ(rep i)` under `glHaarMeasure F n`. -/
theorem integral_glHaarMeasure_of_right_coset_finset {n : ℕ} {ι : Type*}
    (K : OpenSubgroup (GL (Fin n) F)) (hK : IsCompact (K : Set (GL (Fin n) F)))
    (rep : ι → GL (Fin n) F) (coset : GL (Fin n) F → ι)
    (hcoset : ∀ i g, g ∈ rep i • (K : Set (GL (Fin n) F)) ↔ coset g = i)
    (φ : GL (Fin n) F → ℂ) (hφ_inv : ∀ g : GL (Fin n) F, ∀ k ∈ K, φ (g * k) = φ g)
    (S : Finset ι) (hφ_supp : ∀ g : GL (Fin n) F, φ g ≠ 0 → coset g ∈ S) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) φ =
      ∑ i ∈ S, ((glHaarMeasure F n (K : Set (GL (Fin n) F))).toReal : ℂ) * φ (rep i) := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have := isHaarMeasure_glHaarMeasure F n
  have hopen (i : ι) : IsOpen (rep i • (K : Set (GL (Fin n) F))) :=
    (Homeomorph.mulLeft (rep i)).isOpenMap _ K.isOpen
  have hsum_eq : φ = fun g ↦ ∑ i ∈ S,
      (rep i • (K : Set (GL (Fin n) F))).indicator (fun _ ↦ φ (rep i)) g := funext fun g ↦ by
    by_cases hq : coset g ∈ S
    · rw [Finset.sum_eq_single (coset g) (fun i _ hne ↦ Set.indicator_of_notMem
          (fun hg ↦ hne ((hcoset i g).mp hg).symm) _) (fun h ↦ absurd hq h),
        Set.indicator_of_mem ((hcoset _ g).mpr rfl)]
      obtain ⟨k, hk, hgk⟩ := Set.mem_smul_set.mp ((hcoset (coset g) g).mpr rfl)
      conv_lhs => rw [← hgk, smul_eq_mul, hφ_inv _ k hk]
    · rw [by_contra fun hne ↦ hq (hφ_supp g hne), Eq.comm]
      exact Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (fun hg ↦ hq (by rw [(hcoset i g).mp hg]; exact hi)) _
  have hint : ∀ i ∈ S, Integrable (fun g ↦
      (rep i • (K : Set (GL (Fin n) F))).indicator (fun _ ↦ φ (rep i)) g) (glHaarMeasure F n) :=
    fun i _ ↦ Continuous.integrable_of_hasCompactSupport
      (continuous_indicator_const_of_isClopen ⟨(hK.smul (rep i)).isClosed, hopen i⟩ (φ (rep i)))
      (HasCompactSupport.of_support_subset_isCompact (hK.smul (rep i))
        fun _ hx ↦ by_contra fun hnx ↦ hx (Set.indicator_of_notMem hnx _))
  conv_lhs => rw [hsum_eq, MeasureTheory.integral_finsetSum S hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_indicator_const (φ (rep i)) (hopen i).measurableSet]
  simp [Measure.real, Complex.real_smul, mul_comm]

/-- Integration of a right-`K₀`-invariant function supported on a finite union `S` of left
`K₀`-cosets reduces to the finite sum `∑ z ∈ S, φ z.rep` under `glHaarMeasure F n`. -/
theorem integral_glHaarMeasure_of_rightInvariant (n : ℕ) (φ : GL (Fin n) F → ℂ)
    (hφ_inv : ∀ g : GL (Fin n) F, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], φ (g * k) = φ g)
    (S : Finset (HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) ⊥ (integralSubgroup (Fin n) 𝒪[F])))
    (hφ_supp : ∀ g : GL (Fin n) F, φ g ≠ 0 →
      HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩ ∈ S) :
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) φ = ∑ z ∈ S, φ z.rep := by
  have hcoe : (integralOpenSubgroup F n : Set (GL (Fin n) F)) =
      (integralSubgroup (Fin n) 𝒪[F] : Set _) := Set.ext fun _ ↦ mem_integralOpenSubgroup_iff n _
  have h := integral_glHaarMeasure_of_right_coset_finset F (integralOpenSubgroup F n)
    (isCompact_integralOpenSubgroup F n) (fun z ↦ (z.rep : GL (Fin n) F))
    (fun g ↦ HeckeCoset.mk ⊥ (integralSubgroup (Fin n) 𝒪[F]) ⟨g, Submonoid.mem_top g⟩)
    (fun z g ↦ by rw [hcoe]; exact mem_leftCoset_iff_mk_bot_eq F z g)
    φ (fun g k hk ↦ hφ_inv g k ((mem_integralOpenSubgroup_iff (F := F) n k).mp hk)) S hφ_supp
  rw [hcoe, glHaarMeasure_integralSubgroup, ENNReal.toReal_one] at h; simpa using h

end DoubleCosetHaar

/-! ### 2. Haar Convolution on `GL_n(F)` and `SphericalHeckeConv` -/

section GlConv

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Every function on `GL_n(F)` invariant under right translation by an open subgroup is
continuous. -/
theorem continuous_of_right_openSubgroup_invariant {f : GL (Fin n) F → ℂ}
    {K : OpenSubgroup (GL (Fin n) F)} (hf : ∀ g : GL (Fin n) F, ∀ k ∈ K, f (g * k) = f g) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun g₀ ↦ (continuousAt_const (y := f g₀)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (((Homeomorph.mulLeft g₀).isOpenMap _ K.isOpen).mem_nhds
      ⟨1, K.one_mem, by simp⟩) fun g ⟨k, hk, hgk⟩ ↦ hgk ▸ hf g₀ k hk)

/-- Haar convolution `(f₁ * f₂)(x) = ∫_G f₁(y) f₂(y⁻¹ x) dμ_G(y)` on `GL_n(F)`. -/
noncomputable def glConvolution (n : ℕ) (f₁ f₂ : GL (Fin n) F → ℂ) (x : GL (Fin n) F) : ℂ :=
  @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) (fun y ↦ f₁ y * f₂ (y⁻¹ * x))

/-- Definitional unfolding of `glConvolution`. -/
theorem glConvolution_def (f₁ f₂ : GL (Fin n) F → ℂ) (x : GL (Fin n) F) :
    glConvolution (F := F) n f₁ f₂ x =
      @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        (fun y ↦ f₁ y * f₂ (y⁻¹ * x)) := by dsimp only [glConvolution]

private lemma glConvolution_integrable {f₁ f₂ : GL (Fin n) F → ℂ} (hc₁ : Continuous f₁)
    (hs₁ : HasCompactSupport f₁) (hc₂ : Continuous f₂) (x : GL (Fin n) F) :
    let _ : MeasurableSpace (GL (Fin n) F) := borel _
    Integrable (fun y ↦ f₁ y * f₂ (y⁻¹ * x)) (glHaarMeasure F n) :=
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ := isHaarMeasure_glHaarMeasure F n
  (hc₁.mul (hc₂.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport
    hs₁.mul_right

/-- Convolution of two compactly supported functions on `GL_n(F)` has compact support. -/
theorem hasCompactSupport_glConvolution {f₁ f₂ : GL (Fin n) F → ℂ}
    (hf₁ : HasCompactSupport f₁) (hf₂ : HasCompactSupport f₂) :
    HasCompactSupport (glConvolution (F := F) n f₁ f₂) := by
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  refine HasCompactSupport.of_support_subset_isCompact (hf₁.isCompact.mul hf₂.isCompact)
    fun x hx ↦ by_contra fun hnx ↦ hx ?_
  dsimp only [glConvolution]
  rw [show (fun y : GL (Fin n) F ↦ f₁ y * f₂ (y⁻¹ * x)) = 0 from funext fun y ↦ by
    by_cases hy₁ : y ∈ tsupport f₁ <;>
      [simp [by_contra fun h ↦ hnx ⟨y, hy₁, y⁻¹ * x, subset_tsupport _ h, by simp⟩];
        simp [by_contra fun h ↦ hy₁ (subset_tsupport _ h)]]]; simp

/-- Biinvariance preservation for Haar convolution under left invariance of `f₁` and right
invariance of `f₂`. -/
theorem glConvolution_biinv {f₁ f₂ : GL (Fin n) F → ℂ} {k₁ k₂ : GL (Fin n) F}
    (h₁ : ∀ y, f₁ (k₁ * y) = f₁ y) (h₂ : ∀ y, f₂ (y * k₂) = f₂ y) (g : GL (Fin n) F) :
    glConvolution (F := F) n f₁ f₂ (k₁ * g * k₂) = glConvolution (F := F) n f₁ f₂ g := by
  dsimp only [glConvolution]
  rw [← integral_glHaarMeasure_mul_left F n (fun y ↦ f₁ y * f₂ (y⁻¹ * (k₁ * g * k₂))) k₁]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
    dsimp only; rw [h₁ y, show (k₁ * y)⁻¹ * (k₁ * g * k₂) = y⁻¹ * g * k₂ by group, h₂ (y⁻¹ * g)])

/-- Associativity of Haar convolution on compactly supported continuous functions on `GL_n(F)`. -/
theorem glConvolution_assoc {f₁ f₂ f₃ : GL (Fin n) F → ℂ} (hc₁ : Continuous f₁)
    (hs₁ : HasCompactSupport f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃)
    (hs₃ : HasCompactSupport f₃) (x : GL (Fin n) F) :
    glConvolution (F := F) n (glConvolution (F := F) n f₁ f₂) f₃ x =
      glConvolution (F := F) n f₁ (glConvolution (F := F) n f₂ f₃) x := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have := isHaarMeasure_glHaarMeasure F n; dsimp only [glConvolution]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w ↦
    (MeasureTheory.integral_mul_const (f₃ (w⁻¹ * x)) (fun y ↦ f₁ y * f₂ (y⁻¹ * w))).symm)]
  let Φ : GL (Fin n) F → GL (Fin n) F → ℂ := fun w y ↦ f₁ y * f₂ (y⁻¹ * w) * f₃ (w⁻¹ * x)
  have hsuppΦ : HasCompactSupport Φ.uncurry := HasCompactSupport.of_support_subset_isCompact
    ((hs₃.isCompact.image (f := fun t : GL (Fin n) F ↦ x * t⁻¹)
      (continuous_const.mul continuous_inv)).prod hs₁.isCompact) fun ⟨w, y⟩ hne ↦ by
    simp only [Function.mem_support, Function.uncurry_apply_pair, Φ] at hne
    exact ⟨⟨w⁻¹ * x, subset_tsupport _ fun h ↦ hne (by simp [h]), by group⟩,
      subset_tsupport _ fun h ↦ hne (by simp [h])⟩
  rw [MeasureTheory.integral_integral_swap_of_hasCompactSupport
    (((hc₁.comp continuous_snd).mul (hc₂.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hc₃.comp (continuous_fst.inv.mul continuous_const))) hsuppΦ]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change (∫ w, Φ w y ∂glHaarMeasure F n) =
    f₁ y * ∫ z, f₂ z * f₃ (z⁻¹ * (y⁻¹ * x)) ∂glHaarMeasure F n
  rw [← integral_glHaarMeasure_mul_left F n (fun w ↦ Φ w y) y,
    show (fun z : GL (Fin n) F ↦ Φ (y * z) y) =
      fun z : GL (Fin n) F ↦ f₁ y * (f₂ z * f₃ (z⁻¹ * (y⁻¹ * x))) from
        funext fun z ↦ by dsimp only [Φ]; simp [mul_assoc], MeasureTheory.integral_const_mul]

/-- Right additivity of Haar convolution. -/
theorem glConvolution_add_right {f₁ f₂ f₃ : GL (Fin n) F → ℂ} (hc₁ : Continuous f₁)
    (hs₁ : HasCompactSupport f₁) (hc₂ : Continuous f₂) (hc₃ : Continuous f₃) (x : GL (Fin n) F) :
    glConvolution (F := F) n f₁ (f₂ + f₃) x =
      glConvolution (F := F) n f₁ f₂ x + glConvolution (F := F) n f₁ f₃ x := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; dsimp only [glConvolution]
  simp_rw [Pi.add_apply, mul_add]
  exact MeasureTheory.integral_add
    (glConvolution_integrable hc₁ hs₁ hc₂ x) (glConvolution_integrable hc₁ hs₁ hc₃ x)

/-- Left additivity of Haar convolution. -/
theorem glConvolution_add_left {f₁ f₂ f₃ : GL (Fin n) F → ℂ} (hc₁ : Continuous f₁)
    (hs₁ : HasCompactSupport f₁) (hc₂ : Continuous f₂) (hs₂ : HasCompactSupport f₂)
    (hc₃ : Continuous f₃) (x : GL (Fin n) F) :
    glConvolution (F := F) n (f₁ + f₂) f₃ x =
      glConvolution (F := F) n f₁ f₃ x + glConvolution (F := F) n f₂ f₃ x := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; dsimp only [glConvolution]
  simp_rw [Pi.add_apply, add_mul]
  exact MeasureTheory.integral_add
    (glConvolution_integrable hc₁ hs₁ hc₃ x) (glConvolution_integrable hc₂ hs₂ hc₃ x)

/-- Left `ℂ`-linearity of Haar convolution. -/
theorem glConvolution_smul_left (c : ℂ) (f₁ f₂ : GL (Fin n) F → ℂ) (x : GL (Fin n) F) :
    glConvolution (F := F) n (fun g ↦ c * f₁ g) f₂ x = c * glConvolution (F := F) n f₁ f₂ x := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; dsimp only [glConvolution]
  simpa [mul_assoc] using MeasureTheory.integral_const_mul c (fun y ↦ f₁ y * f₂ (y⁻¹ * x))

/-- Right `ℂ`-linearity of Haar convolution. -/
theorem glConvolution_smul_right (c : ℂ) (f₁ f₂ : GL (Fin n) F → ℂ) (x : GL (Fin n) F) :
    glConvolution (F := F) n f₁ (fun g ↦ c * f₂ g) x = c * glConvolution (F := F) n f₁ f₂ x := by
  let _ : MeasurableSpace (GL (Fin n) F) := borel _; dsimp only [glConvolution]
  simpa [mul_left_comm] using MeasureTheory.integral_const_mul c (fun y ↦ f₁ y * f₂ (y⁻¹ * x))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma mem_doubleCoset_biinv_iff {K : Subgroup (GL (Fin n) F)}
    {g₀ k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (x : GL (Fin n) F) :
    k₁ * x * k₂ ∈ DoubleCoset.doubleCoset g₀ (K : Set _) (K : Set _) ↔
      x ∈ DoubleCoset.doubleCoset g₀ (K : Set _) (K : Set _) := by
  simp only [DoubleCoset.mem_doubleCoset]; exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦
    ⟨k₁⁻¹ * a, K.mul_mem (K.inv_mem hk₁) ha, b * k₂⁻¹, K.mul_mem hb (K.inv_mem hk₂),
      by rw [show x = k₁⁻¹ * (k₁ * x * k₂) * k₂⁻¹ by group, h]; group⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦
      ⟨k₁ * a, K.mul_mem hk₁ ha, b * k₂, K.mul_mem hb hk₂, by rw [h]; group⟩⟩

end GlConv

/-- The spherical Haar-convolution algebra `𝒞_c(K₀ \ GL_n(F) / K₀)` of compactly supported,
`K₀`-biinvariant `ℂ`-valued functions on `GL_n(F)`. -/
structure SphericalHeckeConv (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) where
  /-- Underlying `ℂ`-valued function on `GL_n(F)`. -/
  toFun : GL (Fin n) F → ℂ
  /-- Left and right invariance under `K₀ = integralSubgroup (Fin n) 𝒪[F]`. -/
  biinvariant' : ∀ k₁ ∈ integralSubgroup (Fin n) 𝒪[F],
    ∀ k₂ ∈ integralSubgroup (Fin n) 𝒪[F], ∀ g : GL (Fin n) F, toFun (k₁ * g * k₂) = toFun g
  /-- Compact support in `GL_n(F)`. -/
  hasCompactSupport' : HasCompactSupport toFun

section SphericalHeckeConvSection

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

namespace SphericalHeckeConv

/-- `DFunLike` coercion from `SphericalHeckeConv F n` to functions `GL (Fin n) F → ℂ`. -/
instance instFunLike : DFunLike (SphericalHeckeConv F n) (GL (Fin n) F) (fun _ ↦ ℂ) where
  coe := SphericalHeckeConv.toFun; coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SphericalHeckeConv`. -/
@[ext] theorem ext {f g : SphericalHeckeConv F n} (h : ∀ x : GL (Fin n) F, f x = g x) :
    f = g := DFunLike.ext f g h

/-- Evaluation of a `SphericalHeckeConv` constructed via `mk`. -/
@[simp] theorem coe_mk (f : GL (Fin n) F → ℂ)
    (hinv : ∀ k₁ ∈ integralSubgroup (Fin n) 𝒪[F],
      ∀ k₂ ∈ integralSubgroup (Fin n) 𝒪[F], ∀ g : GL (Fin n) F, f (k₁ * g * k₂) = f g)
    (hsupp : HasCompactSupport f) :
    ((⟨f, hinv, hsupp⟩ : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = f := by rfl

/-- Left and right `K₀`-biinvariance of `f : SphericalHeckeConv F n`. -/
theorem biinvariant (f : SphericalHeckeConv F n) {k₁ k₂ : GL (Fin n) F}
    (hk₁ : k₁ ∈ integralSubgroup (Fin n) 𝒪[F]) (hk₂ : k₂ ∈ integralSubgroup (Fin n) 𝒪[F])
    (g : GL (Fin n) F) : f (k₁ * g * k₂) = f g := f.biinvariant' k₁ hk₁ k₂ hk₂ g

/-- Left `K₀`-invariance of `f : SphericalHeckeConv F n`. -/
theorem left_invariant (f : SphericalHeckeConv F n) {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F) : f (k * g) = f g := by
  simpa using f.biinvariant hk (integralSubgroup (Fin n) 𝒪[F]).one_mem g

/-- Right `K₀`-invariance of `f : SphericalHeckeConv F n`. -/
theorem right_invariant (f : SphericalHeckeConv F n) {k : GL (Fin n) F}
    (hk : k ∈ integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F) : f (g * k) = f g := by
  simpa using f.biinvariant (integralSubgroup (Fin n) 𝒪[F]).one_mem hk g

/-- Compact support of `f : SphericalHeckeConv F n`. -/
theorem hasCompactSupport (f : SphericalHeckeConv F n) :
    HasCompactSupport (f : GL (Fin n) F → ℂ) := f.hasCompactSupport'

/-- Continuity of `f : SphericalHeckeConv F n`. -/
theorem continuous (f : SphericalHeckeConv F n) : Continuous (f : GL (Fin n) F → ℂ) :=
  continuous_of_right_openSubgroup_invariant (K := integralOpenSubgroup F n)
    fun g k hk ↦ f.right_invariant ((mem_integralOpenSubgroup_iff n k).mp hk) g

/-- Unital associative ring structure on `SphericalHeckeConv F n` under Haar convolution. -/
noncomputable instance instRing : Ring (SphericalHeckeConv F n) :=
  let _ : Zero (SphericalHeckeConv F n) := ⟨⟨0, fun _ _ _ _ _ ↦ rfl, HasCompactSupport.zero⟩⟩
  let _ : Add (SphericalHeckeConv F n) := ⟨fun a b ↦ ⟨a + b, fun _ h₁ _ h₂ g ↦ by
    simp [a.biinvariant h₁ h₂ g, b.biinvariant h₁ h₂ g], a.3.add b.3⟩⟩
  let _ : Neg (SphericalHeckeConv F n) :=
    ⟨fun a ↦ ⟨-a, fun _ h₁ _ h₂ g ↦ by simp [a.biinvariant h₁ h₂ g], a.3.neg⟩⟩
  let _ : Sub (SphericalHeckeConv F n) := ⟨fun a b ↦ ⟨a - b, fun _ h₁ _ h₂ g ↦ by
    simp [a.biinvariant h₁ h₂ g, b.biinvariant h₁ h₂ g], a.3.sub b.3⟩⟩
  let _ : SMul ℕ (SphericalHeckeConv F n) := ⟨fun m a ↦ ⟨fun g ↦ m • a g,
    fun _ h₁ _ h₂ g ↦ by simp [a.biinvariant h₁ h₂ g], a.3.comp_left (smul_zero m)⟩⟩
  let _ : SMul ℤ (SphericalHeckeConv F n) := ⟨fun m a ↦ ⟨fun g ↦ m • a g,
    fun _ h₁ _ h₂ g ↦ by simp [a.biinvariant h₁ h₂ g], a.3.comp_left (smul_zero m)⟩⟩
  let _ : AddCommGroup (SphericalHeckeConv F n) := DFunLike.coe_injective.addCommGroup _ rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  { __ := ‹AddCommGroup (SphericalHeckeConv F n)›
    mul f₁ f₂ := ⟨fun x ↦ @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
      (fun y ↦ f₁ y * f₂ (y⁻¹ * x)), fun k₁ hk₁ k₂ hk₂ g ↦ by
        exact glConvolution_biinv (f₁.left_invariant hk₁) (f₂.right_invariant hk₂) g,
      by exact hasCompactSupport_glConvolution f₁.3 f₂.3⟩
    one := ⟨(integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)).indicator fun _ ↦ (1 : ℂ), by
      intro k₁ hk₁ k₂ hk₂ g; let K₀ := integralSubgroup (Fin n) 𝒪[F]
      have hm : k₁ * g * k₂ ∈ (K₀ : Set (GL (Fin n) F)) ↔ g ∈ (K₀ : Set (GL (Fin n) F)) :=
        ⟨fun h ↦ by have h' := K₀.mul_mem (K₀.mul_mem (K₀.inv_mem hk₁) h) (K₀.inv_mem hk₂)
                    rwa [show k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ = g by group] at h',
          fun h ↦ K₀.mul_mem (K₀.mul_mem hk₁ h) hk₂⟩
      by_cases hg : g ∈ (K₀ : Set (GL (Fin n) F)) <;> simp [K₀, hm, hg],
      by let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
         exact HasCompactSupport.of_support_subset_isCompact
           (isCompact_integralSubgroup (F := F) n)
           fun _ hx ↦ by_contra fun hnx ↦ hx (Set.indicator_of_notMem hnx _)⟩
    left_distrib f g h := ext fun x ↦ by
      exact glConvolution_add_right f.continuous f.hasCompactSupport g.continuous h.continuous x
    right_distrib f g h := ext fun x ↦ by
      exact glConvolution_add_left f.continuous f.hasCompactSupport g.continuous
        g.hasCompactSupport h.continuous x
    zero_mul f := ext fun x ↦ by
      let _ : MeasurableSpace (GL (Fin n) F) := borel _
      change (@MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        fun y ↦ (0 : ℂ) * f (y⁻¹ * x)) = 0; simp
    mul_zero f := ext fun x ↦ by
      let _ : MeasurableSpace (GL (Fin n) F) := borel _
      change (@MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n)
        fun y ↦ f y * (0 : ℂ)) = 0; simp
    mul_assoc f g h := ext fun x ↦ by
      exact glConvolution_assoc f.continuous f.hasCompactSupport g.continuous h.continuous
        h.hasCompactSupport x
    one_mul f := ext fun x ↦ by
      let _ : MeasurableSpace (GL (Fin n) F) := borel _
      let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩; have := isHaarMeasure_glHaarMeasure F n
      let K₀ := integralSubgroup (Fin n) 𝒪[F]
      have hfun : (fun y ↦ (K₀ : Set (GL (Fin n) F)).indicator (fun _ ↦ (1 : ℂ)) y *
          f (y⁻¹ * x)) = (K₀ : Set (GL (Fin n) F)).indicator fun _ ↦ f x := funext fun y ↦ by
        by_cases hy : y ∈ (K₀ : Set (GL (Fin n) F)) <;>
          [simp [hy, f.left_invariant (K₀.inv_mem hy)]; simp [hy]]
      change (∫ y, (K₀ : Set (GL (Fin n) F)).indicator (fun _ ↦ (1 : ℂ)) y *
        f (y⁻¹ * x) ∂glHaarMeasure F n) = f x
      rw [hfun, MeasureTheory.integral_indicator_const (f x)
        (isOpen_integralSubgroup (F := F) n).measurableSet]
      simp only [Measure.real, glHaarMeasure_integralSubgroup, ENNReal.toReal_one, one_smul]
    mul_one f := ext fun x ↦ by
      let _ : MeasurableSpace (GL (Fin n) F) := borel _
      let _ : BorelSpace (GL (Fin n) F) := ⟨rfl⟩; have := isHaarMeasure_glHaarMeasure F n
      let K₀ := integralSubgroup (Fin n) 𝒪[F]
      have hm (y : GL (Fin n) F) :
          y ∈ x • (K₀ : Set (GL (Fin n) F)) ↔ y⁻¹ * x ∈ (K₀ : Set (GL (Fin n) F)) := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, SetLike.mem_coe]
        exact ⟨fun h ↦ by simpa using K₀.inv_mem h, fun h ↦ by simpa using K₀.inv_mem h⟩
      have hfun : (fun y ↦ f y * (K₀ : Set (GL (Fin n) F)).indicator (fun _ ↦ (1 : ℂ))
          (y⁻¹ * x)) = (x • (K₀ : Set (GL (Fin n) F))).indicator fun _ ↦ f x :=
        funext fun y ↦ by
          by_cases hy : y ∈ x • (K₀ : Set (GL (Fin n) F))
          · obtain ⟨k, hk, hxy⟩ := Set.mem_smul_set.mp hy; rw [smul_eq_mul] at hxy
            rw [Set.indicator_of_mem ((hm y).mp hy), Set.indicator_of_mem hy, mul_one, ← hxy,
              f.right_invariant hk]
          · simp [mt (hm y).mpr hy, hy]
      change (∫ y, f y * (K₀ : Set (GL (Fin n) F)).indicator (fun _ ↦ (1 : ℂ))
        (y⁻¹ * x) ∂glHaarMeasure F n) = f x
      rw [hfun, MeasureTheory.integral_indicator_const (f x)
        (isOpen_leftCoset_integralSubgroup F n x).measurableSet]
      simp only [Measure.real, glHaarMeasure_leftCoset, ENNReal.toReal_one, one_smul] }

/-- Coercion of `0 : SphericalHeckeConv F n` to `GL (Fin n) F → ℂ`. -/
theorem coe_zero : ((0 : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = 0 := by rfl

/-- Evaluation of `0 : SphericalHeckeConv F n`. -/
@[simp] theorem zero_apply (x : GL (Fin n) F) : (0 : SphericalHeckeConv F n) x = 0 := by rfl

/-- Coercion of addition on `SphericalHeckeConv F n`. -/
theorem coe_add (f₁ f₂ : SphericalHeckeConv F n) :
    ((f₁ + f₂ : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = f₁ + f₂ := by rfl

/-- Evaluation of addition on `SphericalHeckeConv F n`. -/
@[simp] theorem add_apply (f₁ f₂ : SphericalHeckeConv F n) (x : GL (Fin n) F) :
    (f₁ + f₂) x = f₁ x + f₂ x := by rfl

/-- Coercion of negation on `SphericalHeckeConv F n`. -/
theorem coe_neg (f : SphericalHeckeConv F n) :
    ((-f : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = -f := by rfl

/-- Evaluation of negation on `SphericalHeckeConv F n`. -/
@[simp] theorem neg_apply (f : SphericalHeckeConv F n) (x : GL (Fin n) F) :
    (-f) x = -f x := by rfl

/-- Coercion of subtraction on `SphericalHeckeConv F n`. -/
theorem coe_sub (f₁ f₂ : SphericalHeckeConv F n) :
    ((f₁ - f₂ : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = f₁ - f₂ := by rfl

/-- Evaluation of subtraction on `SphericalHeckeConv F n`. -/
@[simp] theorem sub_apply (f₁ f₂ : SphericalHeckeConv F n) (x : GL (Fin n) F) :
    (f₁ - f₂) x = f₁ x - f₂ x := by rfl

/-- Definitional unfolding of `1 : SphericalHeckeConv F n`. -/
theorem one_def : (1 : SphericalHeckeConv F n).toFun =
    (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)).indicator fun _ ↦ (1 : ℂ) := by rfl

/-- Evaluation of `1 : SphericalHeckeConv F n`. -/
@[simp] theorem one_apply (x : GL (Fin n) F) : (1 : SphericalHeckeConv F n) x =
    (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)).indicator (fun _ ↦ (1 : ℂ)) x := by rfl

/-- Haar-integral formula for multiplication in `SphericalHeckeConv F n`. -/
@[simp] theorem mul_apply (f₁ f₂ : SphericalHeckeConv F n) (x : GL (Fin n) F) : (f₁ * f₂) x =
    @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) (fun y ↦ f₁ y * f₂ (y⁻¹ * x)) :=
  by rfl

/-- Pointwise complex scalar multiplication on `SphericalHeckeConv F n`. -/
instance instSMulComplex : SMul ℂ (SphericalHeckeConv F n) where
  smul c f := ⟨fun g ↦ c * f g,
    fun _ hk₁ _ hk₂ g ↦ by simp [f.biinvariant hk₁ hk₂ g], f.3.comp_left (mul_zero c)⟩

/-- Coercion of scalar multiplication on `SphericalHeckeConv F n`. -/
theorem coe_smul (c : ℂ) (f : SphericalHeckeConv F n) :
    ((c • f : SphericalHeckeConv F n) : GL (Fin n) F → ℂ) = fun g ↦ c * f g := by rfl

/-- Evaluation of scalar multiplication on `SphericalHeckeConv F n`. -/
@[simp] theorem smul_apply (c : ℂ) (f : SphericalHeckeConv F n) (x : GL (Fin n) F) :
    (c • f) x = c * f x := by rfl

/-- Complex module structure on `SphericalHeckeConv F n`. -/
instance instModuleComplex : Module ℂ (SphericalHeckeConv F n) :=
  { one_smul _ := ext fun _ ↦ (by simp), mul_smul _ _ _ := ext fun _ ↦ (by simp [mul_assoc]),
    smul_zero _ := ext fun _ ↦ (by simp), smul_add _ _ _ := ext fun _ ↦ (by simp [mul_add]),
    add_smul _ _ _ := ext fun _ ↦ (by simp [add_mul]), zero_smul _ := ext fun _ ↦ (by simp) }

/-- Unital associative `ℂ`-algebra structure on `SphericalHeckeConv F n`. -/
noncomputable instance instAlgebraComplex : Algebra ℂ (SphericalHeckeConv F n) :=
  Algebra.ofModule'
    (fun c f ↦ ext fun x ↦ by
      change glConvolution n (fun y ↦ c * (1 : SphericalHeckeConv F n) y) f x = c * f x
      rw [glConvolution_smul_left]; change c * ((1 : SphericalHeckeConv F n) * f) x = _
      rw [_root_.one_mul])
    (fun c f ↦ ext fun x ↦ by
      change glConvolution n f (fun y ↦ c * (1 : SphericalHeckeConv F n) y) x = c * f x
      rw [glConvolution_smul_right]; change c * (f * (1 : SphericalHeckeConv F n)) x = _
      rw [_root_.mul_one])

variable (F n) in
/-- Indicator function `1_{K₀ D.rep K₀}` of a double coset `D : HeckeCoset ⊤ K₀ K₀` in
`SphericalHeckeConv F n`. -/
noncomputable def doubleCosetIndicator
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    SphericalHeckeConv F n where
  toFun := (DoubleCoset.doubleCoset (D.rep : GL (Fin n) F)
    (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
    (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))).indicator fun _ ↦ 1
  biinvariant' k₁ hk₁ k₂ hk₂ g := by
    have hmem := mem_doubleCoset_biinv_iff (g₀ := (D.rep : GL (Fin n) F)) hk₁ hk₂ g
    by_cases hg : g ∈ DoubleCoset.doubleCoset (D.rep : GL (Fin n) F)
        (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
        (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) <;> simp [hmem, hg]
  hasCompactSupport' := hasCompactSupport_doubleCoset_indicator F n (D.rep : GL (Fin n) F) 1

/-- Evaluation of `SphericalHeckeConv.doubleCosetIndicator`. -/
@[simp] theorem doubleCosetIndicator_apply
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) (x : GL (Fin n) F) :
    doubleCosetIndicator F n D x = (DoubleCoset.doubleCoset (D.rep : GL (Fin n) F)
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F))).indicator (fun _ ↦ (1 : ℂ)) x := by
  dsimp only [doubleCosetIndicator]; rfl

/-- The double-coset indicator of `1` equals `1 : SphericalHeckeConv F n`. -/
@[simp] theorem doubleCosetIndicator_one :
    doubleCosetIndicator F n (1 : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) = 1 := by
  ext x; rw [doubleCosetIndicator_apply, one_apply, ← HeckeCoset.toSet_eq_doubleCoset_rep,
    HeckeCoset.toSet_one]

end SphericalHeckeConv

private lemma finset_sum_apply_conv {ι : Type*} (s : Finset ι) (g : ι → SphericalHeckeConv F n)
    (x : GL (Fin n) F) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on <;> simp [*]

private lemma eval_finsupp_sum_sphericalHeckeConv
    (t : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
    (x : GL (Fin n) F) :
    (t.sum fun D c ↦ c • SphericalHeckeConv.doubleCosetIndicator F n D) x =
      t (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
        ⟨x, Submonoid.mem_top x⟩) := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; let D₀ := HeckeCoset.mk K₀ K₀ ⟨x, Submonoid.mem_top x⟩
  change (∑ D ∈ t.support, t D • SphericalHeckeConv.doubleCosetIndicator F n D) x = t D₀
  rw [finset_sum_apply_conv]
  simp_rw [show ∀ D, (t D • SphericalHeckeConv.doubleCosetIndicator F n D) x =
    if D = D₀ then t D else 0 from fun D ↦ by
    rw [SphericalHeckeConv.smul_apply, SphericalHeckeConv.doubleCosetIndicator_apply]
    have hmem : x ∈ DoubleCoset.doubleCoset (D.rep : GL (Fin n) F) (K₀ : Set _) K₀ ↔ D = D₀ :=
      (HeckeCoset.toSet_eq_doubleCoset_rep D).symm ▸
        (HeckeCoset.mem_toSet_iff (D := D) (g := ⟨x, Submonoid.mem_top x⟩)).trans eq_comm
    split_ifs with hD <;> [rw [Set.indicator_of_mem (hmem.mpr hD), mul_one];
      rw [Set.indicator_of_notMem (mt hmem.mp hD), mul_zero]]]
  simp only [Finset.sum_ite_eq']
  split_ifs with hD₀ <;> [rfl; exact (Finsupp.notMem_support_iff.mp hD₀).symm]

variable (F n) in
private noncomputable def sphericalHeckeLinearMap :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₗ[ℂ]
      SphericalHeckeConv F n where
  toFun t := t.sum fun D c ↦ c • SphericalHeckeConv.doubleCosetIndicator F n D
  map_add' _ _ := SphericalHeckeConv.ext fun x ↦ by simp [eval_finsupp_sum_sphericalHeckeConv]
  map_smul' _ _ := SphericalHeckeConv.ext fun x ↦ by simp [eval_finsupp_sum_sphericalHeckeConv]

private lemma sphericalHeckeLinearMap_single (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) (c : ℂ) :
    sphericalHeckeLinearMap F n (HeckeCosetModule.single ℂ D c) =
      c • SphericalHeckeConv.doubleCosetIndicator F n D := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; ext y
  dsimp only [sphericalHeckeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eval_finsupp_sum_sphericalHeckeConv, SphericalHeckeConv.smul_apply,
    SphericalHeckeConv.doubleCosetIndicator_apply, HeckeCosetModule.single_apply,
    ← HeckeCoset.toSet_eq_doubleCoset_rep]
  have hmem : y ∈ D.toSet ↔ D = HeckeCoset.mk K₀ K₀ ⟨y, Submonoid.mem_top y⟩ :=
    (HeckeCoset.mem_toSet_iff (D := D) (g := ⟨y, Submonoid.mem_top y⟩)).trans eq_comm
  split_ifs with hD <;> [rw [Set.indicator_of_mem (hmem.mpr hD), mul_one];
    rw [Set.indicator_of_notMem (mt hmem.mp hD), mul_zero]]

private lemma sphericalHeckeLinearMap_map_one :
    sphericalHeckeLinearMap F n (1 : 𝕋 (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) ℂ) = 1 := by
  rw [HeckeCosetModule.one_def, sphericalHeckeLinearMap_single, one_smul,
    SphericalHeckeConv.doubleCosetIndicator_one]

private lemma sphericalHeckeLinearMap_map_mul_single
    (D₁ D₂ : HeckeCoset (⊤ : Submonoid (GL (Fin n) F))
      (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])) :
    sphericalHeckeLinearMap F n (HeckeCosetModule.single ℂ D₁ 1 *
      HeckeCosetModule.single ℂ D₂ 1) =
    sphericalHeckeLinearMap F n (HeckeCosetModule.single ℂ D₁ 1) *
      sphericalHeckeLinearMap F n (HeckeCosetModule.single ℂ D₂ 1) := by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]; ext x
  conv_lhs => dsimp only [sphericalHeckeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eval_finsupp_sum_sphericalHeckeConv, HeckeCosetModule.single_mul_single, one_smul, one_smul,
    HeckeCosetModule.structureConstants_apply, ← DoubleCoset.multiplicity_doubleCoset_congr
      (D₁.rep : GL (Fin n) F) (D₂.rep : GL (Fin n) F)
      (HeckeCoset.mem_doubleCoset_rep_mk ⟨x, Submonoid.mem_top x⟩),
    sphericalHeckeLinearMap_single, sphericalHeckeLinearMap_single, one_smul, one_smul,
    SphericalHeckeConv.mul_apply]
  let f₁ := SphericalHeckeConv.doubleCosetIndicator F n D₁
  let f₂ := SphericalHeckeConv.doubleCosetIndicator F n D₂
  rw [integral_glHaarMeasure_of_rightInvariant F n (fun y ↦ f₁ y * f₂ (y⁻¹ * x))
    (fun y k hk ↦ by rw [f₁.right_invariant hk y, show (y * k)⁻¹ * x = k⁻¹ * (y⁻¹ * x) by group,
      f₂.left_invariant (K₀.inv_mem hk) (y⁻¹ * x)]) (HeckeCoset.smulOrbit K₀ D₁.rep 1)
    (fun y hy ↦ by
      rw [HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one, inv_one, one_mul]
      by_contra hny; exact hy (mul_eq_zero_of_left (Set.indicator_of_notMem hny _) _))]
  have hcard := HeckeCoset.card_filter_smulOrbit_eq_multiplicity (H := K₀)
    D₁.rep D₂.rep 1 ⟨x, Submonoid.mem_top x⟩
  simp only [Submonoid.coe_one, inv_one, one_mul] at hcard
  rw [← congrArg ((↑) : ℕ → ℂ) hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← HeckeCoset.mk_rep z, HeckeCoset.mk_bot_mem_smulOrbit_iff, Submonoid.coe_one,
    inv_one, one_mul] at hz
  have hz2 := (HeckeCoset.mk_bot_mem_smulOrbit_iff (H := K₀) (g := D₂.rep) (w := z.rep)
    (ξ := ⟨x, Submonoid.mem_top x⟩)).symm
  rw [show f₁ z.rep = 1 from by
      dsimp only [f₁]; rw [SphericalHeckeConv.doubleCosetIndicator_apply]
      exact Set.indicator_of_mem hz _, one_mul]
  dsimp only [f₂]; rw [SphericalHeckeConv.doubleCosetIndicator_apply]
  split_ifs with hzm <;> [rw [Set.indicator_of_mem (hz2.mpr hzm), Nat.cast_one];
    rw [Set.indicator_of_notMem (mt hz2.mp hzm), Nat.cast_zero]]

private lemma sphericalHeckeLinearMap_injective :
    Function.Injective (sphericalHeckeLinearMap F n) := fun t₁ t₂ h ↦ by
  ext D; have hx := DFunLike.congr_fun h (D.rep : GL (Fin n) F)
  change (t₁.sum fun D c ↦ c • SphericalHeckeConv.doubleCosetIndicator F n D) (D.rep : _) =
    (t₂.sum fun D c ↦ c • SphericalHeckeConv.doubleCosetIndicator F n D) (D.rep : _) at hx
  rwa [eval_finsupp_sum_sphericalHeckeConv, eval_finsupp_sum_sphericalHeckeConv,
    HeckeCoset.mk_rep] at hx

private lemma sphericalHeckeLinearMap_surjective :
    Function.Surjective (sphericalHeckeLinearMap F n) := fun f ↦ by
  classical
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  obtain ⟨t₀, _, ht₀_fin, ht₀_cov⟩ := f.hasCompactSupport.isCompact.elim_finite_subcover_image
    (fun g _ ↦ isOpen_leftCoset_integralSubgroup F n g)
    (fun g hg ↦ Set.mem_biUnion hg ⟨1, K₀.one_mem, by simp⟩)
  let S₀ := ht₀_fin.toFinset.image fun g ↦ HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩
  refine ⟨∑ D ∈ S₀, HeckeCosetModule.single ℂ D (f (D.rep : GL (Fin n) F)), SphericalHeckeConv.ext
    fun x ↦ ?_⟩
  let D₀ := HeckeCoset.mk K₀ K₀ ⟨x, Submonoid.mem_top x⟩
  have hsum (s : Finset (HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) K₀ K₀))
      (g : _ → 𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ ℂ) : (∑ i ∈ s, g i) D₀ = ∑ i ∈ s, g i D₀ := by
    induction s using Finset.induction_on <;> simp [*]
  dsimp only [sphericalHeckeLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [eval_finsupp_sum_sphericalHeckeConv, hsum]
  simp_rw [HeckeCosetModule.single_apply]; by_cases hD₀ : D₀ ∈ S₀
  · rw [Finset.sum_eq_single D₀ (fun _ _ h ↦ ite_eq_right_iff.mpr fun e ↦ absurd e h)
      (fun h ↦ absurd hD₀ h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    obtain ⟨k₁, hk₁, k₂, hk₂, hxeq⟩ := DoubleCoset.mem_doubleCoset.mp
      ((HeckeCoset.toSet_eq_doubleCoset_rep D₀).symm ▸
        (HeckeCoset.mem_toSet_iff (D := D₀) (g := ⟨x, Submonoid.mem_top x⟩)).mpr rfl)
    change x = k₁ * (D₀.rep : GL (Fin n) F) * k₂ at hxeq; rw [hxeq, f.biinvariant hk₁ hk₂]
  · rw [Finset.sum_eq_zero (fun D hD ↦ ite_eq_right_iff.mpr fun (h : D = D₀) ↦
        absurd (h ▸ hD) hD₀), Eq.comm]
    by_contra hfx
    obtain ⟨g, hg, k, hk, hgx⟩ := Set.mem_iUnion₂.mp (ht₀_cov (subset_tsupport _ hfx))
    have hmk : D₀ = HeckeCoset.mk K₀ K₀ ⟨g, Submonoid.mem_top g⟩ :=
      HeckeCoset.mk_eq_mk_of_mem (DoubleCoset.mem_doubleCoset.mpr ⟨1, K₀.one_mem, k, hk, by
        dsimp only at hgx; change x = 1 * g * k; rw [← hgx, smul_eq_mul, one_mul]⟩)
    exact hD₀ (hmk.symm ▸ Finset.mem_image_of_mem _ (ht₀_fin.mem_toFinset.mpr hg))

variable (F n) in
/-- The canonical `ℂ`-algebra isomorphism between the combinatorial spherical Hecke ring
`𝕋 (⊤ : Submonoid (GL (Fin n) F)) K₀ ℂ` and the Haar-convolution algebra
`SphericalHeckeConv F n`, sending `single ℂ D 1 ↦ doubleCosetIndicator F n D`. -/
noncomputable def sphericalHeckeConvAlgEquiv :
    𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ ≃ₐ[ℂ]
      SphericalHeckeConv F n :=
  AlgEquiv.ofBijective
    { toFun := sphericalHeckeLinearMap F n, map_zero' := map_zero _, map_add' := map_add _,
      map_one' := sphericalHeckeLinearMap_map_one
      map_mul' := LinearMap.map_mul_of_basis _ sphericalHeckeLinearMap_map_mul_single
      commutes' _ := by simp [Algebra.algebraMap_eq_smul_one, sphericalHeckeLinearMap_map_one] }
    ⟨sphericalHeckeLinearMap_injective, sphericalHeckeLinearMap_surjective⟩

/-- Image of a single double-coset basis element under `sphericalHeckeConvAlgEquiv`. -/
@[simp] theorem sphericalHeckeConvAlgEquiv_single
    (D : HeckeCoset (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F])
      (integralSubgroup (Fin n) 𝒪[F])) (c : ℂ) :
    sphericalHeckeConvAlgEquiv F n (HeckeCosetModule.single ℂ D c) =
      c • SphericalHeckeConv.doubleCosetIndicator F n D := sphericalHeckeLinearMap_single D c

end SphericalHeckeConvSection

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
