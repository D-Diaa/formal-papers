/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.SatakeOrbitParameterization
public import PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke.TamagawaZetaOperators

/-!
# Satake Isomorphism, Unramified Classification, and Tamagawa Operators for `GL_n(F)`

Primary entry module synthesizing the full `GL_n(F)` spherical Hecke and Satake theory over a
nonarchimedean local field `F`:

1. `cartan_iwasawa_hecke_convolution_summary`: Cartan double-coset decomposition, unimodularity of
   `GL_n(F)` and normalized Haar measures, Iwasawa unipotent fiber counts `q^{⟨2ρ, λ⟩}`, and
   isomorphisms `𝕋 ⊤ K₀ ℂ ≃ₐ[ℂ] SphericalHeckeConv F n` and `1_{K₀} ℋ(GL_n(F)) 1_{K₀} ≃ₐ[ℂ] 𝕋`.
2. `haarSatake_iwasawa_invariance_triangularity`: Iwasawa Haar integration, compatibility and
   Haar--Fubini multiplicativity of `haarSatakeTransform`, full `S_n`-Weyl invariance, and
   unconditional dominance-order triangularity.
3. `satakeIsomorphism_minuscule_tamagawa_classification`: Satake isomorphisms for both `𝕋 ⊤ K₀ ℂ`
   and `SphericalHeckeConv F n`, commutativity and finite-type generation, unconditional minuscule
   formulas `S(T_k) = (√q)^{k(n-k)} e_k(X)`, invertibility of `T_n`, and formal/analytic Tamagawa
   Euler factor identities.
4. `unramifiedSphericalClassification_and_gindikinKarpelevich`: bijection with `SatakeParameter`,
   multiplicity one `dim_ℂ(V^{K₀}) = 1`, realization/uniqueness and Satake-parameter classification
   for unramified irreducible `GL_n(F)`-representations and `Unitization ℂ (SmoothHeckeConv F n)`
   simple modules, principal series eigenvectors, and the rank-1 Gindikin--Karpelevich formula.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over $p$-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
* T. Tamagawa, *On the $\zeta$-functions of a division algebra*, Ann. of Math. (2) 77 (1963),
  387–405.
* J. A. Shalika, *The multiplicity one theorem for $GL_n$*, Ann. of Math. (2) 100 (1974),
  171–193.
* P. Cartier, *Representations of $\mathfrak{p}$-adic groups: a survey*, Automorphic Forms,
  Representations and $L$-Functions, Proc. Sympos. Pure Math. 33 (1979), part 1, 111–155.
* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. 103 (1981), 499–558 & 777–815.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open Matrix.GeneralLinearGroup (integralSubgroup exists_iwasawa_upper coweightHom
  integralSubgroup_le_ker_coweightHom cartanDiag minusculeHeckeElem)
open scoped Pointwise HeckeCosetModule

namespace PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke

universe u v w

/-! ### 1. Cartan, Iwasawa, Haar Normalization, and Spherical Convolution -/

/-- **Cartan--Iwasawa decomposition, Haar normalization, and Hecke convolution equivalence** for
`GL_n(F)` over a nonarchimedean local field `F` with uniformizer `π`:
(1) Cartan double-coset disjointness and full `GL_n(F)` covering;
(2) unimodularity `Measure.modularCharacter g = 1` for all `g ∈ GL_n(F)`;
(3) normalized Haar measures `μ_G(K₀) = 1` and `μ_N(N₀) = 1`;
(4) Iwasawa unipotent fiber count `q^{⟨2ρ, λ⟩}` on `K₀ π^λ K₀`;
(5) canonical `ℂ`-algebra isomorphisms `𝕋 ⊤ K₀ ℂ ≃ₐ[ℂ] SphericalHeckeConv F n` and
    `1_{K₀} ℋ(GL_n(F)) 1_{K₀} ≃ₐ[ℂ] 𝕋 ⊤ K₀ ℂ`. -/
theorem cartan_iwasawa_hecke_convolution_summary (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    (Set.univ.PairwiseDisjoint (cartanDoubleCosetSet (n := n) π) ∧
        ⋃ lam : HeckeCosetModule.DominantCoweight n, cartanDoubleCosetSet (n := n) π lam =
          Set.univ) ∧
      (∀ g : GL (Fin n) F,
        let _ : LocallyCompactSpace (GL (Fin n) F) := (isLocallyProfinite_gl F n).2.1
        MeasureTheory.Measure.modularCharacter g = 1) ∧
      (glHaarMeasure F n (integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) = 1 ∧
        unipotentHaarMeasure F n (integralUpperUnitriangularSubgroup F n :
          Set (TauCeti.upperUnitriangularGroup (Fin n) F)) = 1) ∧
      (∀ lam : HeckeCosetModule.DominantCoweight n,
        {z ∈ HeckeCoset.smulOrbit (integralSubgroup (Fin n) 𝒪[F])
            ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩ 1 |
          HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper F n) (coweightHom F n) z =
            lam.val}.card =
          Nat.card 𝓀[F] ^ (twoRhoPairing lam.val).toNat) ∧
      Nonempty
        ((𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ ≃ₐ[ℂ]
            SphericalHeckeConv F n) ×
          ((isIdempotentElem_sphericalIdempotent (F := F) (n := n)).Corner ≃ₐ[ℂ]
            𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)) :=
  ⟨⟨pairwiseDisjoint_cartanDoubleCosetSet hπ, iUnion_cartanDoubleCosetSet_eq_univ hπ⟩,
    fun g ↦ modularCharacter_gl_eq_one F n g,
    ⟨glHaarMeasure_integralSubgroup F n, unipotentHaarMeasure_integral F n⟩,
    fun lam ↦ card_iwasawa_fiber_cartanDoubleCoset_self hπ lam,
    ⟨⟨sphericalHeckeConvAlgEquiv F n, sphericalCornerAlgEquiv F n⟩⟩⟩

/-! ### 2. Haar Satake Transform, Weyl Invariance, and Dominance Triangularity -/

/-- **Iwasawa Haar integration, Haar--Fubini multiplicativity, full `S_n` Weyl invariance, and
unconditional dominance-order triangularity** for `GL_n(F)`:
(1) Iwasawa Haar integration formula `∫_G φ = ∑'_ν ∫_N φ(π^ν u) du` for right-`K₀`-invariant `φ`;
(2) identification `haarSatakeTransform = satakeTransform` and convolution multiplicativity;
(3) `S_n` Weyl invariance of `haarSatakeTransform`;
(4) `S_n` Weyl invariance of `HeckeCosetModule.satakeTransform` on `𝕋 ⊤ K₀ ℂ`;
(5) unconditional dominance-order triangularity of `satakeTransform` on `[K₀ π^λ K₀]`. -/
theorem haarSatake_iwasawa_invariance_triangularity (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    (∀ (φ : GL (Fin n) F → ℂ),
        (∀ g : GL (Fin n) F, ∀ k ∈ integralSubgroup (Fin n) 𝒪[F], φ (g * k) = φ g) →
        HasCompactSupport φ →
        @MeasureTheory.integral _ ℂ _ _ (borel _) (glHaarMeasure F n) φ =
          ∑' ν : Multiplicative (Fin n → ℤ),
            @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F n)
              (fun u ↦ φ (cartanDiag π ν * (u : GL (Fin n) F)))) ∧
      ((∀ f : SphericalHeckeConv F n,
          haarSatakeTransform hπ f =
            HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
              (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
              ((sphericalHeckeConvAlgEquiv F n).symm f)) ∧
        ∀ f₁ f₂ : SphericalHeckeConv F n,
          haarSatakeTransform hπ (f₁ * f₂) =
            haarSatakeTransform hπ f₁ * haarSatakeTransform hπ f₂) ∧
      (∀ f : SphericalHeckeConv F n,
        haarSatakeTransform hπ f ∈
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
            (Multiplicative (Fin n → ℤ))) ∧
      (∀ f : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ,
        HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
            (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n) f ∈
          HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
            (Multiplicative (Fin n → ℤ))) ∧
      (∀ lam : HeckeCosetModule.DominantCoweight n,
        let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
          (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
        let Tlam : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ :=
          HeckeCosetModule.single ℂ
            (HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F]) (integralSubgroup (Fin n) 𝒪[F])
              ⟨cartanDiag π lam.val, Submonoid.mem_top _⟩) 1
        S Tlam =
          ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (twoRhoPairing lam.val)) •
            (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ lam.val :
              MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ))) +
          ∑ μ ∈ ((HeckeCosetModule.finite_dominantCoweight_le lam).subset
              (show {μ : HeckeCosetModule.DominantCoweight n | μ < lam} ⊆ _ from by
                intro μ h; rw [Set.mem_ofPred_eq] at h ⊢; exact le_of_lt h)).toFinset,
            ((S Tlam).coeff μ.val) •
              (HeckeCosetModule.orbitSum (Equiv.Perm (Fin n)) ℂ μ.val :
                MonoidAlgebra ℂ (Multiplicative (Fin n → ℤ)))) :=
  ⟨fun φ hinv hsupp ↦ integral_glHaarMeasure_iwasawa hπ φ hinv hsupp,
    ⟨fun f ↦ haarSatakeTransform_eq_satakeTransform hπ f,
      fun f₁ f₂ ↦ haarSatakeTransform_mul hπ f₁ f₂⟩,
    fun f ↦ haarSatakeTransform_mem_wInvariantSubalgebra hπ f,
    fun f ↦ glSatakeTransform_mem_wInvariantSubalgebra f,
    fun lam ↦ satakeTransform_cartanBasis_expansion hπ lam⟩

/-! ### 3. Satake Isomorphism, Minuscule Operators, and Tamagawa Euler Factors -/

/-- **Satake isomorphism, minuscule operators, and Tamagawa Euler factor classification**:
(1) `ℂ`-algebra isomorphisms `𝕋 ⊤ K₀ ℂ ≃ₐ[ℂ] ℂ[ℤ^n]^{S_n}` and
    `SphericalHeckeConv F n ≃ₐ[ℂ] ℂ[ℤ^n]^{S_n}`;
(2) commutativity of `𝕋 ⊤ K₀ ℂ` and `SphericalHeckeConv F n` and finite-type generation of `𝕋`;
(3) unconditional minuscule formula `S(T_k) = (√q)^{k(n-k)} e_k(X)` and invertibility of `T_n`;
(4) formal Tamagawa power-series identity `∏ (1 - q^{(n-1)/2} α_i X) · ∑ λ_d X^d = 1`;
(5) analytic Tamagawa Euler product `∑' d, λ_d(α) q^{-ds} = det(I - q^{(n-1)/2 - s} diag(α))⁻¹`.
-/
theorem satakeIsomorphism_minuscule_tamagawa_classification (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    Nonempty
        ((𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ ≃ₐ[ℂ]
            HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
              (Multiplicative (Fin n → ℤ))) ×
          (SphericalHeckeConv F n ≃ₐ[ℂ]
            HeckeCosetModule.wInvariantSubalgebra (Equiv.Perm (Fin n)) ℂ
              (Multiplicative (Fin n → ℤ)))) ∧
      ((∀ f₁ f₂ : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ,
          f₁ * f₂ = f₂ * f₁) ∧
        (∀ f₁ f₂ : SphericalHeckeConv F n, f₁ * f₂ = f₂ * f₁) ∧
        Algebra.FiniteType ℂ
          (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)) ∧
      ((∀ {k : ℕ}, k ≤ n →
          HeckeCosetModule.satakeTransform (exists_iwasawa_upper F n)
              (integralSubgroup_le_ker_coweightHom (F := F) n) (modularHalfChar F n)
              (minusculeHeckeElem F ℂ (n := n) π k) =
            ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (k * (n - k))) •
              laurentOfMvPoly n ℂ (MvPolynomial.esymm (Fin n) ℂ k)) ∧
        IsUnit (minusculeHeckeElem F ℂ (n := n) π n)) ∧
      (∀ α : Fin n → ℂˣ,
        (∏ i : Fin n,
          (1 - PowerSeries.C ((Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ)) *
            PowerSeries.X)) * PowerSeries.mk (tamagawaZetaCoeff F n π α) = 1) ∧
      (∀ (α : Fin n → ℂˣ) (s : ℂ),
        (∀ i : Fin n, ‖(Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ) *
            (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) →
        ∑' d : ℕ, tamagawaZetaCoeff F n π α d * (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s) =
          (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) • Matrix.diagonal fun i ↦
            (Real.sqrt (Nat.card 𝓀[F] : ℝ) : ℂ) ^ (n - 1) * (α i : ℂ)).det⁻¹) :=
  ⟨⟨⟨glHeckeSatakeAlgEquiv F n, sphericalHeckeConvSatakeAlgEquiv F n⟩⟩,
    ⟨fun f₁ f₂ ↦ heckeRing_gl_mul_comm f₁ f₂,
      fun f₁ f₂ ↦ sphericalHeckeConv_mul_comm f₁ f₂, finiteType_glHeckeRing F n⟩,
    ⟨fun hk ↦ satakeTransform_minusculeHecke_eq_esymm hπ hk,
      Matrix.GeneralLinearGroup.isUnit_minusculeHeckeElem_top F ℂ (n := n) π⟩,
    fun α ↦ tamagawaEulerFactor_powerSeries_mul_eq_one hπ α,
    fun α s hs ↦ tamagawaEulerFactor_tsum_eq_det_inv hπ α s hs⟩

section IntegralDetConvolution

private lemma integralDetSet_biinvariant {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n d : ℕ}
    {k₁ k₂ : GL (Fin n) F} (hk₁ : k₁ ∈ integralSubgroup (Fin n) 𝒪[F])
    (hk₂ : k₂ ∈ integralSubgroup (Fin n) 𝒪[F]) (g : GL (Fin n) F) :
    k₁ * g * k₂ ∈ integralDetSet F n d ↔ g ∈ integralDetSet F n d := by
  let K₀ := integralSubgroup (Fin n) 𝒪[F]
  simp only [mem_integralDetSet_iff, map_mul, normalizedValuation_det_integral_eq_one hk₁,
    normalizedValuation_det_integral_eq_one hk₂, one_mul, mul_one]
  refine ⟨fun ⟨hm, hd⟩ ↦ ⟨?_, hd⟩, fun ⟨hm, hd⟩ ↦ ⟨?_, hd⟩⟩
  · have hmul : (g : Matrix (Fin n) (Fin n) F) =
        ((↑k₁⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          ((k₁ * g * k₂ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) *
          ((↑k₂⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
      simp only [← Units.val_mul]; congr 1; group
    rw [hmul]
    exact (Matrix.GeneralLinearGroup.integralMatrixSubring F n).mul_mem
      ((Matrix.GeneralLinearGroup.integralMatrixSubring F n).mul_mem
        (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr (K₀.inv_mem hk₁).1) hm)
      (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr (K₀.inv_mem hk₂).1)
  · simp only [Units.val_mul]
    exact (Matrix.GeneralLinearGroup.integralMatrixSubring F n).mul_mem
      ((Matrix.GeneralLinearGroup.integralMatrixSubring F n).mul_mem
        (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr hk₁.1) hm)
      (Matrix.GeneralLinearGroup.mem_integralMatrixSubring_iff.mpr hk₂.1)

private lemma hasCompactSupport_integralDetSet_indicator {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n d : ℕ) :
    HasCompactSupport ((integralDetSet F n d).indicator fun _ ↦ (1 : ℂ)) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer (K := F)
  let _ : T2Space (GL (Fin n) F) := (isLocallyProfinite_gl F n).1
  have hcomp : IsCompact (⋃ lam ∈ (integralDetCoweights n d : Set _),
      cartanDoubleCosetSet (n := n) π lam) :=
    (integralDetCoweights n d).finite_toSet.isCompact_biUnion fun lam _ ↦
      cartanDoubleCosetSet_def (n := n) π lam ▸
        isCompact_doubleCoset_integralSubgroup F n (cartanDiag π lam.val)
  refine HasCompactSupport.of_support_subset_isCompact hcomp fun g hg ↦ ?_
  have hmem : g ∈ integralDetSet F n d :=
    by_contra fun hnot ↦ hg (Set.indicator_of_notMem hnot _)
  obtain ⟨lam, hlam, hdc⟩ := (mem_integralDetSet_iff_exists_cartan hπ g).mp hmem
  exact Set.mem_iUnion₂.mpr ⟨lam, hlam, hdc⟩

/-- The indicator function `1_{M_n(𝒪_F) ∩ GL_n(F), v_F(det) = d}` in `SphericalHeckeConv F n`. -/
noncomputable def integralDetIndicator (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n d : ℕ) : SphericalHeckeConv F n where
  toFun := (integralDetSet F n d).indicator fun _ ↦ (1 : ℂ)
  biinvariant' k₁ hk₁ k₂ hk₂ g := by
    by_cases hg : g ∈ integralDetSet F n d
    · rw [Set.indicator_of_mem ((integralDetSet_biinvariant hk₁ hk₂ g).mpr hg),
        Set.indicator_of_mem hg]
    · rw [Set.indicator_of_notMem (mt (integralDetSet_biinvariant hk₁ hk₂ g).mp hg),
        Set.indicator_of_notMem hg]
  hasCompactSupport' := hasCompactSupport_integralDetSet_indicator n d

/-- Pointwise evaluation of `integralDetIndicator`. -/
@[simp, grind =]
theorem integralDetIndicator_apply {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n d : ℕ) (g : GL (Fin n) F) :
    integralDetIndicator F n d g = (integralDetSet F n d).indicator (fun _ ↦ (1 : ℂ)) g := by
  dsimp only [integralDetIndicator]; rfl

private lemma finset_sum_sphericalHeckeConv_apply {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → SphericalHeckeConv F n) (g : GL (Fin n) F) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
      SphericalHeckeConv.add_apply, ih]

/-- Under `sphericalHeckeConvAlgEquiv`, the combinatorial operator `integralDetHecke F n ℂ π d`
corresponds to `integralDetIndicator F n d = 1_{M_n(𝒪_F) ∩ GL_n(F), v_F(det) = d}`. -/
theorem sphericalHeckeConvAlgEquiv_integralDetHecke {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n d : ℕ} (π : Fˣ)
    (hπ : TauCeti.IsUniformizer (K := F) π) :
    sphericalHeckeConvAlgEquiv F n (integralDetHecke F n ℂ π d) = integralDetIndicator F n d := by
  classical
  ext g
  rw [integralDetHecke_def, map_sum, finset_sum_sphericalHeckeConv_apply]
  simp_rw [sphericalHeckeConvAlgEquiv_single, one_smul,
    SphericalHeckeConv.doubleCosetIndicator_apply]
  rw [integralDetIndicator_apply]
  have hsum :
      (∑ lam ∈ integralDetCoweights n d,
        (DoubleCoset.doubleCoset ((HeckeCoset.mk (integralSubgroup (Fin n) 𝒪[F])
            (integralSubgroup (Fin n) 𝒪[F]) ⟨cartanDiag π lam.val,
            Submonoid.mem_top _⟩).rep : GL (Fin n) F)
            (integralSubgroup (Fin n) 𝒪[F] : Set _)
            (integralSubgroup (Fin n) 𝒪[F])).indicator
          (fun _ ↦ (1 : ℂ)) g) =
        ∑ lam ∈ integralDetCoweights n d,
          (cartanDoubleCosetSet π lam).indicator (fun _ ↦ (1 : ℂ)) g := by
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [← HeckeCoset.toSet_eq_doubleCoset_rep, HeckeCoset.toSet_mk, cartanDoubleCosetSet_def]
  rw [hsum]
  by_cases hg : g ∈ integralDetSet F n d
  · rw [Set.indicator_of_mem hg]
    obtain ⟨lam₀, hlam₀, hg_lam⟩ := (mem_integralDetSet_iff_exists_cartan hπ g).mp hg
    rw [Finset.sum_eq_single lam₀
      (fun lam _ hne ↦ Set.indicator_of_notMem (Set.disjoint_right.mp
        (pairwiseDisjoint_cartanDoubleCosetSet hπ (Set.mem_univ lam) (Set.mem_univ lam₀) hne)
        hg_lam) (fun _ ↦ (1 : ℂ)))
      (fun h ↦ absurd hlam₀ h), Set.indicator_of_mem hg_lam]
  · rw [Set.indicator_of_notMem hg]
    refine Finset.sum_eq_zero fun lam hlam ↦ Set.indicator_of_notMem (fun hmem ↦ hg ?_) _
    exact (mem_integralDetSet_iff_exists_cartan hπ g).mpr ⟨lam, hlam, hmem⟩

/-- Evaluation of `haarSatakeTransform hπ (integralDetIndicator F n d)` at `α` equals
`tamagawaZetaCoeff F n π α d`. -/
theorem haarSatakeTransform_integralDetIndicator_eval {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n d : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) :
    MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
        ((Units.coeHom ℂ).comp (unramifiedTorusChar α))
        (haarSatakeTransform hπ (integralDetIndicator F n d)) =
      tamagawaZetaCoeff F n π α d := by
  rw [← sphericalHeckeConvAlgEquiv_integralDetHecke π hπ,
    haarSatakeTransform_eq_satakeTransform hπ, AlgEquiv.symm_apply_apply, tamagawaZetaCoeff_def]
  exact congrArg (fun φ ↦ MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ)) φ _)
    (MonoidHom.ext fun ν ↦ unramifiedTorusChar_apply α ν)

/-- **Unramified standard Euler factor identity for `integralDetIndicator`** via
`haarSatakeTransform`:
`∑_{d ≥ 0} q^{-d(n-1)/2} S(1_{M_n(𝒪_F) ∩ GL_n(F), v_F(det) = d})(α) q^{-ds} =
∏ (1 - α_i q^{-s})⁻¹ = det(I_n - q^{-s} diag(α))⁻¹`. -/
theorem normalizedTamagawaEulerFactor_haarSatake_tsum_eq_det_inv {F : Type*} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (α : Fin n → ℂˣ) (s : ℂ)
    (hs : ∀ i : Fin n, ‖(α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s)‖ < 1) :
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
        MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
          ((Units.coeHom ℂ).comp (unramifiedTorusChar α))
          (haarSatakeTransform hπ (integralDetIndicator F n d)) *
        (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      ∏ i : Fin n, (1 - (α i : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ ∧
    (∑' d : ℕ, (Nat.card 𝓀[F] : ℂ) ^ (-((d : ℂ) * ((n - 1 : ℕ) : ℂ) / 2)) *
        MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin n → ℤ))
          ((Units.coeHom ℂ).comp (unramifiedTorusChar α))
          (haarSatakeTransform hπ (integralDetIndicator F n d)) *
        (Nat.card 𝓀[F] : ℂ) ^ (-(d : ℂ) * s)) =
      (Matrix.det (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) •
        Matrix.diagonal (fun i : Fin n ↦ (α i : ℂ))))⁻¹ := by
  simp_rw [haarSatakeTransform_integralDetIndicator_eval hπ α]
  exact ⟨normalizedTamagawaEulerFactor_tsum_eq hπ α s hs,
    normalizedTamagawaEulerFactor_tsum_eq_det_inv hπ α s hs⟩

end IntegralDetConvolution

/-! ### 4. Unramified Classification and Gindikin--Karpelevich Intertwiner -/

/-- **Unramified spherical representation classification and Gindikin--Karpelevich formula**:
(1) bijection `SatakeParameter ≃ (𝕋 ⊤ K₀ ℂ →ₐ[ℂ] ℂ)`;
(2) multiplicity one `dim_ℂ(V^{K₀}) = 1` for smooth irreducible unramified `GL_n(F)`-modules;
(3) realization and uniqueness of unramified irreducible representations for every Satake parameter;
(4) classification `ρ₁ ≃ ρ₂ ↔ satakeParameterOfSphericalRep ρ₁ = satakeParameterOfSphericalRep ρ₂`;
(5) isomorphism criterion for simple `Unitization ℂ (SmoothHeckeConv F n)`-modules;
(6) normalized principal series eigenvalues and rank-1 Gindikin--Karpelevich intertwiner. -/
theorem unramifiedSphericalClassification_and_gindikinKarpelevich (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    Nonempty
        (HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ ≃
          (𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ →ₐ[ℂ] ℂ)) ∧
      (∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin n) F) V}
          (_ : ρ.IsSmooth) [ρ.IsIrreducible]
          [Nontrivial (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))],
        Module.finrank ℂ
          (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) = 1) ∧
      (∀ s : HeckeCosetModule.SatakeParameter (Equiv.Perm (Fin n)) (Multiplicative (Fin n → ℤ)) ℂ,
        ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V)
          (ρ : Representation ℂ (GL (Fin n) F) V),
          ρ.IsSmooth ∧ ρ.IsIrreducible ∧
          Nontrivial
            (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) ∧
          Module.finrank ℂ
            (Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)) = 1 ∧
          (∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
              (v : Representation.invariants (ρ.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)),
            h • v = (satakeParameterToHeckeAlgHom F n s h) • v) ∧
          ∀ {V' : Type v} [AddCommGroup V'] [Module ℂ V'] {ρ' : Representation ℂ (GL (Fin n) F) V'}
            (_ : ρ'.IsSmooth) [ρ'.IsIrreducible]
            [Nontrivial
              (Representation.invariants (ρ'.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))],
            (∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ)
                (v : Representation.invariants (ρ'.comp (integralSubgroup (Fin n) 𝒪[F]).subtype)),
              h • v = (satakeParameterToHeckeAlgHom F n s h) • v) →
            Nonempty (ρ.Equiv ρ')) ∧
      (∀ {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁]
          [AddCommGroup V₂] [Module ℂ V₂]
          {ρ₁ : Representation ℂ (GL (Fin n) F) V₁} {ρ₂ : Representation ℂ (GL (Fin n) F) V₂}
          (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) [ρ₁.IsIrreducible] [ρ₂.IsIrreducible]
          [Nontrivial
            (Representation.invariants (ρ₁.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))]
          [Nontrivial
            (Representation.invariants (ρ₂.comp (integralSubgroup (Fin n) 𝒪[F]).subtype))],
        Nonempty (ρ₁.Equiv ρ₂) ↔
          satakeParameterOfSphericalRep ρ₁ hρ₁ = satakeParameterOfSphericalRep ρ₂ hρ₂) ∧
      (∀ {V₁ : Type v} {V₂ : Type w} [AddCommGroup V₁] [Module ℂ V₁]
          [Module (Unitization ℂ (SmoothHeckeConv F n)) V₁]
          [IsScalarTower ℂ (Unitization ℂ (SmoothHeckeConv F n)) V₁]
          [AddCommGroup V₂] [Module ℂ V₂]
          [Module (Unitization ℂ (SmoothHeckeConv F n)) V₂]
          [IsScalarTower ℂ (Unitization ℂ (SmoothHeckeConv F n)) V₂]
          [IsSimpleModule (Unitization ℂ (SmoothHeckeConv F n)) V₁]
          [IsSimpleModule (Unitization ℂ (SmoothHeckeConv F n)) V₂]
          [Nontrivial (IsIdempotentElem.sphericalSubmodule ℂ (sphericalIdempotent F n) V₁)]
          [Nontrivial (IsIdempotentElem.sphericalSubmodule ℂ (sphericalIdempotent F n) V₂)],
        let he := isIdempotentElem_sphericalIdempotent (F := F) (n := n)
        let _ : Algebra.FiniteType ℂ he.Corner :=
          (finiteType_glHeckeRing F n).equiv (sphericalCornerAlgEquiv F n).symm
        let hcomm : ∀ a b : he.Corner, a * b = b * a := fun a b ↦
          (sphericalCornerAlgEquiv F n).injective (by rw [map_mul, map_mul, heckeRing_gl_mul_comm])
        Nonempty (V₁ ≃ₗ[Unitization ℂ (SmoothHeckeConv F n)] V₂) ↔
          (satakeParameterToHeckeAlgHom F n).symm
              ((IsIdempotentElem.sphericalChar ℂ he hcomm V₁).comp
                (sphericalCornerAlgEquiv F n).symm.toAlgHom) =
            (satakeParameterToHeckeAlgHom F n).symm
              ((IsIdempotentElem.sphericalChar ℂ he hcomm V₂).comp
                (sphericalCornerAlgEquiv F n).symm.toAlgHom)) ∧
      ((∀ (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
            (h : 𝕋 (⊤ : Submonoid (GL (Fin n) F)) (integralSubgroup (Fin n) 𝒪[F]) ℂ),
          h • sphericalSection F χ =
            (satakeParameterToHeckeAlgHom F n (HeckeCosetModule.SatakeParameter.mk χ) h) •
              sphericalSection F χ) ∧
        ∀ {k : Fin n} (hk : k.1 + 1 < n) (χ : Multiplicative (Fin n → ℤ) →* ℂˣ)
            (_ : ‖(χ (simpleCoroot n k hk) : ℂ)‖ < 1) (g : GL (Fin n) F),
          @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure F 2)
              (fun u₂ ↦ sphericalSectionFun F χ
                (simpleWeylGL hk * simpleRootUnipotent hk u₂ * g)) =
            ((1 - (Nat.card 𝓀[F] : ℂ)⁻¹ * (χ (simpleCoroot n k hk) : ℂ)) /
              (1 - (χ (simpleCoroot n k hk) : ℂ))) *
              sphericalSectionFun F
                (HeckeCosetModule.wOrbitChar (Equiv.swap k ⟨k.1 + 1, hk⟩) χ) g) :=
  ⟨⟨satakeParameterToHeckeAlgHom F n⟩,
    fun hρ ↦ finrank_invariants_eq_one_of_isSmooth_isIrreducible hρ,
    fun s ↦ exists_smooth_irreducible_of_satakeParameter s,
    fun hρ₁ hρ₂ ↦ equiv_of_satakeParameter_eq hρ₁ hρ₂,
    fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _} ↦
      nonempty_linearEquiv_unitization_iff_satakeParameter_eq,
    ⟨fun χ h ↦ unramifiedPrincipalSeries_realizes_satakeParameter χ h,
      fun hk χ hχ g ↦ integral_sphericalSectionFun_simpleWeyl_mul_right hk χ hχ g⟩⟩

/-! ### 5. Multi-Rank `ℚ_[2]` / `ℚ_[p]` Non-Degenerate Master Witness -/

/-- **Concrete multi-rank `GL_2(ℚ_[2])` / `GL_3(ℚ_[p])` / `ℚ_[2]` master witness**:
(1) `GL_2(ℚ_[2])` double-coset Haar volume `= 3`, unipotent Haar integral `= 2`, and rank-1
    Gindikin--Karpelevich integral `= 5/4`;
(2) `GL_3(ℚ_[p])` (`∀` prime `p`) minuscule Satake values `S(T_1) = p·e_1`, `S(T_2) = p·e_2`,
    `S(T_3) = e_3`, and `T_1 * T_2 = T_2 * T_1`;
(3) `GL_3(ℚ_[2])` `S_3`-invariant minuscule values `2·e_1`, `2·e_2`, `e_3` and Haar Satake
    coefficient `= 2`;
(4) `GL_3(ℚ_[2])` `SatakeParameter` eigenvalue separation `12 ≠ 14` and smooth irreducible
    realization with `dim_ℂ(V^{K₀}) = 1`;
(5) `GL_3(ℚ_[2])` principal series action `T_1 • f_0 = 12 f_0` and
    `integralDetHecke ℚ_[2] 3 ℂ 2 1 • f_0 = 12 f_0`;
(6) `ℚ_[2]` Tamagawa Euler factor evaluations for `n = 1` (`16 / 15`), `n = 2` (analytic Euler
    factor), and `n = 3` (`256 / 105` at `s = 4`). -/
private theorem exists_gln_satake_isomorphism_master_witness :
    let π₂ : ℚ_[2]ˣ := Units.mk0 (2 : ℚ_[2]) (by norm_num)
    let hπ₂ : TauCeti.IsUniformizer (K := ℚ_[2]) π₂ := TauCeti.Padic.isUniformizer_natCast_self 2
    let α₂ : Fin 2 → ℂˣ := ![Units.mk0 (1 / 3 : ℂ) (by norm_num), 1]
    let α₃ : Fin 3 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)]
    let β₃ : Fin 3 → ℂˣ := ![1, 1, Units.mk0 (5 : ℂ) (by norm_num)]
    let f₂₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 2 (minusculeDoubleCoset π₂ 1)
    let f₃₁ := SphericalHeckeConv.doubleCosetIndicator ℚ_[2] 3 (minusculeDoubleCoset π₂ 1)
    (glHaarMeasure ℚ_[2] 2 (DoubleCoset.doubleCoset
          (cartanDiag π₂ (minusculeDominantCoweight 2 1).val)
          (integralSubgroup (Fin 2) 𝒪[ℚ_[2]]) (integralSubgroup (Fin 2) 𝒪[ℚ_[2]])) = 3 ∧
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
          (fun u ↦ f₂₁ (cartanDiag π₂ (minusculeDominantCoweight 2 1).val *
            (u : GL (Fin 2) ℚ_[2]))) = 2 ∧
        @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
          (fun u₂ ↦ sphericalSectionFun ℚ_[2] (unramifiedTorusChar α₂)
            (simpleWeylGL (n := 2) (k := 0) (by decide) *
              simpleRootUnipotent (n := 2) (k := 0) (by decide) u₂)) = 5 / 4) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        let π_p : ℚ_[p]ˣ :=
          Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
        S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) =
            (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) ∧
          S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) =
            (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) ∧
          S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) =
            laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) ∧
          minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1 *
              minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2 =
            minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2 *
              minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) ∧
      (HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
          (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) =
          (2 : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) ∧
        HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
          (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 2) =
          (2 : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) ∧
        HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
          (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
          (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 3) =
          laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) ∧
        (haarSatakeTransform hπ₂ f₃₁).coeff (minusculeDominantCoweight 3 1).val = 2) ∧
      (satakeParameterToHeckeAlgHom ℚ_[2] 3
            (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar α₃))
            (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) = 12 ∧
        satakeParameterToHeckeAlgHom ℚ_[2] 3
            (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar β₃))
            (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) = 14 ∧
        HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) (unramifiedTorusChar α₃) ≠
          HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) (unramifiedTorusChar β₃) ∧
        ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
            (ρ : Representation ℂ (GL (Fin 3) ℚ_[2]) V),
          ρ.IsSmooth ∧ ρ.IsIrreducible ∧
          Module.finrank ℂ
            (Representation.invariants (ρ.comp (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)) = 1 ∧
          ∀ (h : 𝕋 (⊤ : Submonoid (GL (Fin 3) ℚ_[2])) (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]) ℂ)
            (v : Representation.invariants (ρ.comp (integralSubgroup (Fin 3) 𝒪[ℚ_[2]]).subtype)),
            h • v = (satakeParameterToHeckeAlgHom ℚ_[2] 3
              (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar α₃)) h) • v) ∧
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1 •
          sphericalSection ℚ_[2] (unramifiedTorusChar α₃) =
          (12 : ℂ) • sphericalSection ℚ_[2] (unramifiedTorusChar α₃) ∧
        integralDetHecke ℚ_[2] 3 ℂ π₂ 1 • sphericalSection ℚ_[2] (unramifiedTorusChar α₃) =
          (12 : ℂ) • sphericalSection ℚ_[2] (unramifiedTorusChar α₃)) ∧
      ((∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 1 π₂ ![1] d *
            (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (16 / 15 : ℂ) ∧
        (∀ (γ : Fin 2 → ℂˣ) (s : ℂ),
          (∀ i : Fin 2, ‖(Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) * (γ i : ℂ) *
            (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-s)‖ < 1) →
          ∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 2 π₂ γ d * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * s) =
            (1 - (Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) * ((γ 0 : ℂ) + (γ 1 : ℂ)) *
              (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-s) + (Nat.card 𝓀[ℚ_[2]] : ℂ) * (γ 0 : ℂ) * (γ 1 : ℂ) *
                (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-2 * s))⁻¹) ∧
        (∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 3 π₂ α₃ d *
          (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (256 / 105 : ℂ) ∧
        (∑' d : ℕ, (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((d : ℂ) * ((3 - 1 : ℕ) : ℂ) / 2)) *
          MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 3 → ℤ))
            ((Units.coeHom ℂ).comp (unramifiedTorusChar α₃))
            (haarSatakeTransform hπ₂ (integralDetIndicator ℚ_[2] 3 d)) *
          (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (2048 / 1365 : ℂ)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  extract_lets π₂ hπ₂ α₂ α₃ β₃ f₂₁ f₃₁
  let K₂ := integralSubgroup (Fin 2) 𝒪[ℚ_[2]]
  let D₂₁ := minusculeDoubleCoset (F := ℚ_[2]) (n := 2) π₂ 1
  have hD₂₁ : D₂₁ = HeckeCoset.mk K₂ K₂
      ⟨cartanDiag π₂ (minusculeDominantCoweight 2 1).val, Submonoid.mem_top _⟩ :=
    minusculeDoubleCoset_def (F := ℚ_[2]) (n := 2) π₂ 1
  have hcard2 : Nat.card 𝓀[ℚ_[2]] = 2 := _root_.Padic.natCard_residueField 2
  have hvol2 : glHaarMeasure ℚ_[2] 2 (DoubleCoset.doubleCoset
      (cartanDiag π₂ (minusculeDominantCoweight 2 1).val) K₂ K₂) = 3 := by
    rw [show DoubleCoset.doubleCoset (cartanDiag π₂ (minusculeDominantCoweight 2 1).val :
        GL (Fin 2) ℚ_[2]) (K₂ : Set _) K₂ =
        DoubleCoset.doubleCoset (D₂₁.rep : GL (Fin 2) ℚ_[2]) (K₂ : Set _) K₂ by
      rw [← HeckeCoset.toSet_eq_doubleCoset_rep, hD₂₁, HeckeCoset.toSet_mk],
      glHaarMeasure_doubleCoset_eq_card,
      HeckeCoset.smulOrbit_congr_left 1 ((HeckeCoset.mk_rep D₂₁).trans hD₂₁),
      gl2_card_smulOrbit_minusculeOne hπ₂, hcard2]
    norm_num
  have hint2 : @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
      (fun u ↦ f₂₁ (cartanDiag π₂ (minusculeDominantCoweight 2 1).val *
        (u : GL (Fin 2) ℚ_[2]))) = 2 := by
    have hf := congrArg (fun p : MonoidAlgebra ℂ (Multiplicative (Fin 2 → ℤ)) ↦
      p.coeff (minusculeDominantCoweight 2 1).val)
        (haarSatakeTransform_doubleCosetIndicator hπ₂ D₂₁)
    have hfib : ((HeckeCoset.smulOrbit K₂ D₂₁.rep 1).filter
        fun z ↦ HeckeCosetModule.iwasawaWeight (exists_iwasawa_upper ℚ_[2] 2)
          (coweightHom ℚ_[2] 2) z = (minusculeDominantCoweight 2 1).val).card = 2 := by
      rw [HeckeCoset.smulOrbit_congr_left 1 ((HeckeCoset.mk_rep D₂₁).trans hD₂₁),
        card_iwasawa_fiber_minuscule hπ₂ (by decide), hcard2]
      norm_num
    rw [haarSatakeTransform_apply_coeff] at hf
    conv_rhs at hf =>
      rw [← HeckeCoset.mk_rep D₂₁, satakeTransform_single_coeff_eq, hfib, Nat.cast_ofNat, mul_comm]
    exact mul_left_cancel₀ (Units.ne_zero _) hf
  have hgk : @MeasureTheory.integral _ ℂ _ _ (borel _) (unipotentHaarMeasure ℚ_[2] 2)
      (fun u₂ ↦ sphericalSectionFun ℚ_[2] (unramifiedTorusChar α₂)
        (simpleWeylGL (n := 2) (k := 0) (by decide) *
          simpleRootUnipotent (n := 2) (k := 0) (by decide) u₂)) = 5 / 4 := by
    have hz₂ : (unramifiedTorusChar α₂ (simpleCoroot 2 0 (by decide)) : ℂ) = 1 / 3 := by
      rw [unramifiedTorusChar_apply, Fin.prod_univ_two]; simp [simpleCoroot_def, α₂]
    rw [integral_sphericalSectionFun_simpleWeyl (by decide) (unramifiedTorusChar α₂)
      (by rw [hz₂]; norm_num), hz₂, hcard2]; norm_num
  have hp_min : ∀ (p : ℕ) [Fact p.Prime],
      let π_p : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      let S := HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[p] 3)
        (integralSubgroup_le_ker_coweightHom (F := ℚ_[p]) 3) (modularHalfChar ℚ_[p] 3)
      S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1) =
          (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) ∧
        S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2) =
          (p : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 2) ∧
        S (minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 3) =
          laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 3) ∧
        minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1 *
            minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2 =
          minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 2 *
            minusculeHeckeElem ℚ_[p] ℂ (n := 3) π_p 1 := by
    intro p _; obtain ⟨h1, h2, h3, _, _, _, _, hcomm, _⟩ := gl3_padic_satake_formulas p
    exact ⟨h1, h2, h3, hcomm⟩
  have h2_min := hp_min 2
  dsimp only at h2_min
  have hsq2 : (Real.sqrt (Nat.card 𝓀[ℚ_[2]] : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast, hcard2]
    norm_num
  have hT₁_2 : HeckeCosetModule.satakeTransform (exists_iwasawa_upper ℚ_[2] 3)
      (integralSubgroup_le_ker_coweightHom (F := ℚ_[2]) 3) (modularHalfChar ℚ_[2] 3)
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) =
      (2 : ℂ) • laurentOfMvPoly 3 ℂ (MvPolynomial.esymm (Fin 3) ℂ 1) := by
    have h := satakeTransform_minusculeHecke_eq_esymm (F := ℚ_[2]) (n := 3) (k := 1) hπ₂
      (by decide)
    rwa [show 1 * (3 - 1) = 2 by decide, hsq2] at h
  have hhaar3 : (haarSatakeTransform hπ₂ f₃₁).coeff (minusculeDominantCoweight 3 1).val = 2 := by
    rw [haarSatakeTransform_doubleCosetIndicator,
      ← minusculeHeckeElem_eq_single_minusculeDoubleCoset 3 ℂ π₂ (by decide), hT₁_2,
      laurentOfMvPoly_esymm_eq_orbitSum ℂ (by decide), MonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, smul_eq_mul, HeckeCosetModule.coeff_orbitSum_self, mul_one]
  have hevalT1 (γ : Fin 3 → ℂˣ) : satakeParameterToHeckeAlgHom ℚ_[2] 3
      (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar γ))
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) =
      2 * ((γ 0 : ℂ) + (γ 1 : ℂ) + (γ 2 : ℂ)) := by
    rw [satakeParameterToHeckeAlgHom_mk, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      ← unramifiedSatakeEval_wInvariantSubalgebra, coe_glHeckeSatakeAlgEquiv_apply,
      hT₁_2, map_smul, smul_eq_mul, MvPolynomial.esymm_one, map_sum, map_sum, Fin.sum_univ_three]
    simp only [laurentOfMvPoly_X, unramifiedSatakeEval_single, _root_.one_mul,
      unramifiedTorusChar_ofAdd_single, zpow_one]
  have hsat12 : satakeParameterToHeckeAlgHom ℚ_[2] 3
      (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar α₃))
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) = 12 := by
    rw [hevalT1]; norm_num [α₃]
  have hsat14 : satakeParameterToHeckeAlgHom ℚ_[2] 3
      (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar β₃))
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1) = 14 := by
    rw [hevalT1]; norm_num [β₃]
  have hsat_ne : HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3))
      (unramifiedTorusChar α₃) ≠
      HeckeCosetModule.SatakeParameter.mk (W := Equiv.Perm (Fin 3)) (unramifiedTorusChar β₃) := by
    intro h
    have he := congrArg (fun s ↦ satakeParameterToHeckeAlgHom ℚ_[2] 3 s
      (minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1)) h
    rw [hsat12, hsat14] at he; norm_num at he
  obtain ⟨V, instA, instM, ρ, hsm, hirr, _, hfin, hsmul, -⟩ :=
    exists_smooth_irreducible_of_satakeParameter.{0, 0} (F := ℚ_[2]) (n := 3)
      (HeckeCosetModule.SatakeParameter.mk (unramifiedTorusChar α₃))
  have hps1 : minusculeHeckeElem ℚ_[2] ℂ (n := 3) π₂ 1 •
      sphericalSection ℚ_[2] (unramifiedTorusChar α₃) =
      (12 : ℂ) • sphericalSection ℚ_[2] (unramifiedTorusChar α₃) := by
    rw [unramifiedPrincipalSeries_realizes_satakeParameter, hsat12]
  have hps_tam : integralDetHecke ℚ_[2] 3 ℂ π₂ 1 •
      sphericalSection ℚ_[2] (unramifiedTorusChar α₃) =
      (12 : ℂ) • sphericalSection ℚ_[2] (unramifiedTorusChar α₃) := by
    rw [unramifiedPrincipalSeries_integralDetHecke_eigenvalue 3 π₂ α₃ 1,
      tamagawaZetaCoeff_eq hπ₂ α₃ 1, show 1 * (3 - 1) = 2 by decide, hsq2,
      MvPolynomial.hsymm_one, map_sum, Fin.sum_univ_three]
    simp only [MvPolynomial.eval_X]; norm_num [α₃]
  have hpow2 : (2 : ℂ) ^ (-(4 : ℂ)) = (1 / 16 : ℂ) := by
    rw [show -(4 : ℂ) = ((-4 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast]; norm_num
  have htam1 : (∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 1 π₂ ![1] d *
      (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (16 / 15 : ℂ) := by
    have hs1 : ‖((![1] : Fin 1 → ℂˣ) 0 : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(4 : ℂ))‖ < 1 := by
      rw [hcard2, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; norm_num
    rw [tamagawaEulerFactor_fin_one hπ₂ ![1] 4 hs1, hcard2,
      show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; norm_num
  have htam3 : (∑' d : ℕ, tamagawaZetaCoeff ℚ_[2] 3 π₂ α₃ d *
      (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (256 / 105 : ℂ) := by
    have hs3 : ∀ i : Fin 3, ‖(Nat.card 𝓀[ℚ_[2]] : ℂ) * (α₃ i : ℂ) *
        (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(4 : ℂ))‖ < 1 := fun i ↦ by
      rw [hcard2, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; fin_cases i <;> norm_num [α₃]
    rw [tamagawaEulerFactor_fin_three hπ₂ α₃ 4 hs3, hcard2,
      show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]; norm_num [α₃]
  have htam3_norm :
      (∑' d : ℕ, (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-((d : ℂ) * ((3 - 1 : ℕ) : ℂ) / 2)) *
        MonoidAlgebra.lift ℂ ℂ (Multiplicative (Fin 3 → ℤ))
          ((Units.coeHom ℂ).comp (unramifiedTorusChar α₃))
          (haarSatakeTransform hπ₂ (integralDetIndicator ℚ_[2] 3 d)) *
        (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(d : ℂ) * 4)) = (2048 / 1365 : ℂ) := by
    have hs3_n : ∀ i : Fin 3, ‖(α₃ i : ℂ) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (-(4 : ℂ))‖ < 1 :=
      fun i ↦ by
        rw [hcard2, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]
        fin_cases i <;> norm_num [α₃]
    rw [(normalizedTamagawaEulerFactor_haarSatake_tsum_eq_det_inv hπ₂ α₃ 4 hs3_n).1,
      Fin.prod_univ_three, hcard2, show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num, hpow2]
    norm_num [α₃]
  exact ⟨⟨hvol2, hint2, hgk⟩, hp_min,
    ⟨h2_min.1, h2_min.2.1, h2_min.2.2.1, hhaar3⟩,
    ⟨hsat12, hsat14, hsat_ne, ⟨V, instA, instM, ρ, hsm, hirr, hfin, hsmul⟩⟩,
    ⟨hps1, hps_tam⟩,
    ⟨htam1, fun γ s hs ↦ tamagawaEulerFactor_fin_two hπ₂ γ s hs, htam3, htam3_norm⟩⟩

end PaperLib.RepresentationTheory.Padic.GeneralLinearSatakeHecke
