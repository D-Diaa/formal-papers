/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient

/-!
# Moore Complexes, Cohomology Duals, and Non-Naturality of Universal Coefficient Splittings

For a nonzero integer $m$ and a degree $n \in \mathbb{Z}$, a cellular *Moore complex*
$M(\mathbb{Z}/m\mathbb{Z}, n)$ is a two-term complex of free $\mathbb{Z}$-modules concentrated in
degrees $n$ and $n + 1$ with boundary map $d_{n+1} = m \cdot \mathrm{id}_{\mathbb{Z}}$.
Topologically, for $n \ge 1$ and $m \ge 2$, this models the reduced cellular chain complex of the
Moore space obtained from $S^n$ by attaching an $(n+1)$-cell via a degree-$m$ map $S^n \to S^n$,
sitting in the cofiber sequence
$S^n \xrightarrow{\iota} M(\mathbb{Z}/m\mathbb{Z}, n) \xrightarrow{q} S^{n+1}$.

This module develops both the general cellular homology/cohomology theorems and concrete canonical
chain/cochain realizations:

1. **General Moore homology and cohomology theorems**
   (`PaperLib.HomologicalComplex.moore_chain_homology`,
   `PaperLib.HomologicalComplex.moore_cochain_cohomology`, and the combined statement
   `PaperLib.HomologicalComplex.moore_homology_cohomology_and_uct_nonnaturality`): for any nonzero
   non-unit $m \in \mathbb{Z}$ (in particular $m \ge 2$) and any chain or cochain triple isomorphic
   to the cellular Moore data in degrees $n$ and $n + 1$:
   - **(a)** the quotient chain map $q$ induces the zero map on homology in every degree
     ($q_* = 0$), while the cochain map $q^*$ modeling its dual is nonzero in cohomology degree
     $n + 1$; consequently no pair of isomorphisms can intertwine $q^*$ with the zero morphism,
     obstructing any natural splitting of the cohomology Universal Coefficient Theorem;
   - **(b)** the cochain map $\iota^*$ modeling the dual of $\iota$ induces the zero map on
     cohomology in every degree, while $\iota_*$ is nonzero in homology degree $n$.
2. **Canonical concrete Moore chain and cochain complexes**
   (`PaperLib.HomologicalComplex.mooreChainComplex`,
   `PaperLib.HomologicalComplex.mooreCochainComplex`,
   `PaperLib.HomologicalComplex.sphereChainComplex`,
   `PaperLib.HomologicalComplex.sphereCochainComplex`): explicit integral chain complexes and maps
   `mooreIncl`, `mooreQuot`, together with explicit cochain complexes and cochain maps
   `mooreQuotDual`, `mooreInclDual` defined directly by degreewise formulas modeling the
   $\mathrm{Hom}_{\mathbb{Z}}(-, \mathbb{Z})$ duals. These compute
   $H_n(M(\mathbb{Z}/m\mathbb{Z}, n)) \cong \mathbb{Z}/m\mathbb{Z}$,
   $H^{n+1}(M(\mathbb{Z}/m\mathbb{Z}, n)) \cong \mathbb{Z}/m\mathbb{Z}$, and vanishing in all other
   degrees, covering every nonzero non-unit $m$ (in particular $m = 2$, $n = 1$, modeling
   $\mathbb{R}\mathrm{P}^2$) and verifying sharpness at $m = 1$, where both complexes are acyclic
   and both $q^*$ and $\iota_*$ vanish.
3. **Non-naturality of the homology Universal Coefficient Theorem splitting**
   (`PaperLib.HomologicalComplex.chainUniversalCoefficientSplitting_not_natural`): specializing to
   $\mathbb{N}$-graded Moore chain complexes `mooreNatChainComplex m n` and coefficient module
   $M = \mathrm{coker}(m \cdot \mathrm{id}_{\mathbb{Z}}) \cong \mathbb{Z}/m\mathbb{Z}$, the
   quotient map `mooreNatQuot m n` induces zero on both outer terms of
   `chainUniversalCoefficientShortComplex` ($H_{n+1}(q) \otimes_{\mathbb{Z}} M = 0$ and
   $\mathrm{Tor}_1^{\mathbb{Z}}(M, H_n(q)) = 0$) yet a nonzero isomorphism on the middle term
   $H_{n+1}(- \otimes_{\mathbb{Z}} M)$. By
   `PaperLib.HomologicalComplex.splitting_not_natural_of_outer_zero`, neither the retraction, nor
   the section, nor the direct-sum isomorphism of any splitting of
   `chainUniversalCoefficientShortComplex` can be natural.

## Main definitions

* `PaperLib.HomologicalComplex.sphereObj`, `PaperLib.HomologicalComplex.mooreObj`: degreewise
  objects of $\mathbb{Z}$-graded reduced sphere and Moore complexes.
* `PaperLib.HomologicalComplex.sphereChainComplex`,
  `PaperLib.HomologicalComplex.mooreChainComplex`, `PaperLib.HomologicalComplex.mooreIncl`,
  `PaperLib.HomologicalComplex.mooreQuot`: canonical $\mathbb{Z}$-graded sphere and Moore chain
  complexes and maps.
* `PaperLib.HomologicalComplex.sphereCochainComplex`,
  `PaperLib.HomologicalComplex.mooreCochainComplex`, `PaperLib.HomologicalComplex.mooreQuotDual`,
  `PaperLib.HomologicalComplex.mooreInclDual`: explicit $\mathbb{Z}$-graded sphere and Moore
  cochain complexes and maps defined directly by degreewise formulas modeling the
  $\mathrm{Hom}_{\mathbb{Z}}(-, \mathbb{Z})$ duals.
* `PaperLib.HomologicalComplex.mooreChainComplexHomologyIso`,
  `PaperLib.HomologicalComplex.mooreCochainComplexHomologyIso`: explicit identifications
  $H_n(M(\mathbb{Z}/m\mathbb{Z}, n)) \cong \mathbb{Z}/m\mathbb{Z}$ and
  $H^{n+1}(M(\mathbb{Z}/m\mathbb{Z}, n)) \cong \mathbb{Z}/m\mathbb{Z}$.
* `PaperLib.HomologicalComplex.sphereNatObj`, `PaperLib.HomologicalComplex.mooreNatObj`,
  `PaperLib.HomologicalComplex.sphereNatChainComplex`,
  `PaperLib.HomologicalComplex.mooreNatChainComplex`,
  `PaperLib.HomologicalComplex.mooreNatQuot`: canonical $\mathbb{N}$-graded sphere and Moore chain
  complexes and quotient chain map.

## Main results

* `PaperLib.HomologicalComplex.splitting_not_natural_of_outer_zero`: general categorical
  obstruction showing that a short-complex morphism with vanishing outer components and nonzero
  middle component obstructs naturality of both retractions and sections of any splittings.
* `PaperLib.HomologicalComplex.moore_homology_cohomology_and_uct_nonnaturality`,
  `PaperLib.HomologicalComplex.moore_homology_cohomology_and_uct_nonnaturality_of_two_le`: general
  homology, cohomology, and cohomology UCT non-naturality theorems for cellular Moore triples.
* `PaperLib.HomologicalComplex.isZero_mooreChainComplex_homology_of_ne`,
  `PaperLib.HomologicalComplex.isZero_mooreCochainComplex_homology_of_ne`: vanishing of homology
  and cohomology of canonical Moore complexes outside the nontrivial degree.
* `PaperLib.HomologicalComplex.mooreChainComplex_homology_cohomology_and_uct_nonnaturality`,
  `PaperLib.HomologicalComplex.rp2_mooreChainComplex_uct_nonnaturality`: concrete instantiations
  for all nonzero non-units $m \in \mathbb{Z}$ and the $\mathbb{R}\mathrm{P}^2$ specialization
  $m = 2, n = 1$.
* `PaperLib.HomologicalComplex.isZero_mooreChainComplex_one_homology`,
  `PaperLib.HomologicalComplex.isZero_mooreCochainComplex_one_homology`,
  `PaperLib.HomologicalComplex.homologyMap_mooreQuotDual_one`,
  `PaperLib.HomologicalComplex.homologyMap_mooreIncl_one`: acyclicity and vanishing at $m = 1$,
  showing sharpness of the non-unit hypothesis.
* `PaperLib.HomologicalComplex.homologyMap_mooreNatQuot_eq_zero`,
  `PaperLib.HomologicalComplex.homologyMap_mooreNatQuot_tensor_ne_zero`,
  `PaperLib.HomologicalComplex.chainUniversalCoefficientSplitting_not_natural`: non-naturality of
  the retraction, section, and direct-sum decomposition of `chainUniversalCoefficientShortComplex`
  with $\mathbb{Z}/m\mathbb{Z}$ coefficients.

## References

* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press, Ch.
  3, Section 3.1 (pp. 195–196, Exercise 3.1.1) and Section 3.A (Exercise 3A.1),
  ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

Moore space, Moore complex, universal coefficient theorem, non-naturality, homology, cohomology
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped ZeroObject

namespace PaperLib

namespace HomologicalComplex

section GeneralHomologyLemmas

/-- Multiplication by any nonzero integer `m : ℤ` on `ModuleCat.of ℤ ℤ` is a monomorphism. -/
theorem mono_zsmul_id_int {m : ℤ} (hm : m ≠ 0) :
    Mono (m • 𝟙 (ModuleCat.of ℤ ℤ)) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  change m * x = m * y at hxy
  exact mul_left_cancel₀ hm hxy

/-- For any non-unit integer `m : ℤ`, the cokernel projection
`ℤ ⟶ cokernel (m • 𝟙 ℤ)` is nonzero. -/
theorem cokernel_pi_zsmul_id_int_ne_zero {m : ℤ} (hm : ¬ IsUnit m) :
    cokernel.π (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≠ 0 := by
  intro hπ
  have hepi : Epi (m • 𝟙 (ModuleCat.of ℤ ℤ)) := by
    refine ⟨fun {Z} g₁ g₂ hg ↦ ?_⟩
    rw [← sub_eq_zero]
    have hcond : (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ (g₁ - g₂) = 0 := by
      rw [Preadditive.comp_sub, hg, sub_self]
    rw [← cokernel.π_desc (m • 𝟙 (ModuleCat.of ℤ ℤ)) (g₁ - g₂) hcond, hπ, zero_comp]
  rw [ModuleCat.epi_iff_surjective] at hepi
  obtain ⟨x, hx⟩ := hepi (1 : ℤ)
  change m * (x : ℤ) = 1 at hx
  exact hm (isUnit_iff_exists_inv.mpr ⟨x, hx⟩)

/-- Multiplication by `m` vanishes on `cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))`. -/
theorem zsmul_id_cokernel_zsmul_id_int (m : ℤ) :
    m • 𝟙 (cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))) = 0 := by
  rw [← cancel_epi (cokernel.π (m • 𝟙 (ModuleCat.of ℤ ℤ))), comp_zero,
    Preadditive.comp_zsmul, Category.comp_id, ← Category.id_comp (cokernel.π _),
    ← Preadditive.zsmul_comp, cokernel.condition]

/-- For a non-unit integer `m : ℤ`, the identity morphism of
`cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))` is nonzero. -/
theorem id_cokernel_zsmul_id_int_ne_zero {m : ℤ} (hm : ¬ IsUnit m) :
    𝟙 (cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))) ≠ 0 := by
  intro h
  apply cokernel_pi_zsmul_id_int_ne_zero hm
  rw [← Category.comp_id (cokernel.π _), h, comp_zero]

/-- If `K.X i` is a zero object, then `K.homology i` is a zero object. -/
theorem isZero_homology_of_isZero_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} ℤ) c) (i : ι) (hK : IsZero (K.X i)) :
    IsZero (K.homology i) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : K.iCycles i = 0 := hK.eq_of_tgt _ _
  have h2 : 𝟙 (K.cycles i) = 0 := by
    rw [← cancel_mono (K.iCycles i), Category.id_comp, zero_comp, h1]
  have h3 : K.homologyπ i = 0 := by
    rw [← Category.id_comp (K.homologyπ i), h2, zero_comp]
  rw [← cancel_epi (K.homologyπ i), Category.comp_id, comp_zero, h3]

/-- If the outgoing differential `L.d k k_next` is isomorphic to multiplication by a nonzero integer
`m` on `ℤ`, then `L.cycles k` is a zero object. -/
theorem isZero_cycles_of_zsmul_d {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex (ModuleCat.{0} ℤ) c) {k k_next : ι} {m : ℤ} (hm : m ≠ 0)
    (eL_k : L.X k ≅ ModuleCat.of ℤ ℤ) (eL_next : L.X k_next ≅ ModuleCat.of ℤ ℤ)
    (h_dL : eL_k.inv ≫ L.d k k_next ≫ eL_next.hom = m • 𝟙 (ModuleCat.of ℤ ℤ)) :
    IsZero (L.cycles k) := by
  have : Mono (m • 𝟙 (ModuleCat.of ℤ ℤ)) := mono_zsmul_id_int hm
  rw [IsZero.iff_id_eq_zero]
  have h1 : (L.iCycles k ≫ eL_k.hom) ≫ (m • 𝟙 (ModuleCat.of ℤ ℤ)) = 0 := by
    rw [← h_dL, Category.assoc, eL_k.hom_inv_id_assoc, ← Category.assoc, L.iCycles_d, zero_comp]
  have h2 : L.iCycles k ≫ eL_k.hom = 0 := by
    rw [← cancel_mono (m • 𝟙 (ModuleCat.of ℤ ℤ)), zero_comp, h1]
  have h3 : L.iCycles k = 0 := by
    rw [← cancel_mono eL_k.hom, zero_comp, h2]
  rw [← cancel_mono (L.iCycles k), Category.id_comp, zero_comp, h3]

/-- If the outgoing differential `L.d k k_next` is isomorphic to multiplication by a nonzero integer
`m` on `ℤ`, then `L.homology k` is a zero object. -/
theorem isZero_homology_of_zsmul_d {ι : Type*} {c : ComplexShape ι}
    (L : HomologicalComplex (ModuleCat.{0} ℤ) c) {k k_next : ι} {m : ℤ} (hm : m ≠ 0)
    (eL_k : L.X k ≅ ModuleCat.of ℤ ℤ) (eL_next : L.X k_next ≅ ModuleCat.of ℤ ℤ)
    (h_dL : eL_k.inv ≫ L.d k k_next ≫ eL_next.hom = m • 𝟙 (ModuleCat.of ℤ ℤ)) :
    IsZero (L.homology k) := by
  have hc := isZero_cycles_of_zsmul_d L hm eL_k eL_next h_dL
  rw [IsZero.iff_id_eq_zero]
  have hπ : L.homologyπ k = 0 := by
    rw [← Category.id_comp (L.homologyπ k), hc.eq_of_src (𝟙 _) 0, zero_comp]
  rw [← cancel_epi (L.homologyπ k), Category.comp_id, comp_zero, hπ]

/-- If `K` is concentrated in degree `k` with `K.X k ≅ ℤ`, `L` is concentrated in degrees `k` and
`k_prev` with incoming differential `L.d k_prev k` isomorphic to `m • 𝟙 ℤ` (`¬ IsUnit m`), and
`φ : K ⟶ L` is an isomorphism in degree `k`, then `homologyMap φ k ≠ 0`. -/
theorem homologyMap_ne_zero_of_moore_degree {c : ComplexShape ℤ}
    (h_norel : ∀ j : ℤ, ¬ c.Rel j j)
    (K L : HomologicalComplex (ModuleCat.{0} ℤ) c) (φ : K ⟶ L)
    (k k_prev : ℤ) {m : ℤ} (hm : ¬ IsUnit m)
    (eK : K.X k ≅ ModuleCat.of ℤ ℤ)
    (hK_other : ∀ j : ℤ, j ≠ k → IsZero (K.X j))
    (eL_k : L.X k ≅ ModuleCat.of ℤ ℤ)
    (eL_prev : L.X k_prev ≅ ModuleCat.of ℤ ℤ)
    (hL_other : ∀ j : ℤ, j ≠ k → j ≠ k_prev → IsZero (L.X j))
    (h_dL : eL_prev.inv ≫ L.d k_prev k ≫ eL_k.hom = m • 𝟙 (ModuleCat.of ℤ ℤ))
    (h_φ : eK.inv ≫ φ.f k ≫ eL_k.hom = 𝟙 (ModuleCat.of ℤ ℤ)) :
    homologyMap φ k ≠ 0 := by
  intro h_zero
  let π := cokernel.π (m • 𝟙 (ModuleCat.of ℤ ℤ))
  let g := eL_k.hom ≫ π
  have hKd : 𝟙 (K.X k) ≫ K.d k (c.next k) = 0 := by
    rw [Category.id_comp]
    by_cases hj : c.next k = k
    · rw [hj]
      exact K.shape k k (h_norel k)
    · exact (hK_other (c.next k) hj).eq_of_tgt _ _
  have hLd : L.d (c.prev k) k ≫ g = 0 := by
    by_cases hj1 : c.prev k = k
    · rw [hj1, L.shape k k (h_norel k), zero_comp]
    · by_cases hj2 : c.prev k = k_prev
      · rw [hj2]
        have h1 : eL_prev.inv ≫ L.d k_prev k ≫ g = 0 := by
          change eL_prev.inv ≫ L.d k_prev k ≫ eL_k.hom ≫ π = 0
          rw [← Category.assoc (L.d k_prev k), ← Category.assoc, h_dL, cokernel.condition]
        rw [← cancel_epi eL_prev.inv, comp_zero, h1]
      · rw [(hL_other (c.prev k) hj1 hj2).eq_of_src (L.d (c.prev k) k) 0, zero_comp]
  let s := K.liftCycles (𝟙 (K.X k)) (c.next k) rfl hKd
  have hs : s ≫ K.iCycles k = 𝟙 (K.X k) := K.liftCycles_i _ _ _ _
  let r := L.descOpcycles g (c.prev k) rfl hLd
  have hr : L.pOpcycles k ≫ r = g := L.p_descOpcycles _ _ _ _
  have h_comp : K.iCycles k ≫ φ.f k ≫ L.pOpcycles k = 0 := by
    rw [← Category.assoc, ← cyclesMap_i, Category.assoc, ← homology_π_ι, ← Category.assoc,
      ← homologyπ_naturality, h_zero, comp_zero, zero_comp]
  have h_comp2 : φ.f k ≫ L.pOpcycles k = 0 := by
    rw [← Category.id_comp (φ.f k ≫ L.pOpcycles k), ← hs, Category.assoc, h_comp, comp_zero]
  have h_comp3 : φ.f k ≫ g = 0 := by
    rw [← hr, ← Category.assoc, h_comp2, zero_comp]
  have h_π_zero : π = 0 := calc
    π = 𝟙 (ModuleCat.of ℤ ℤ) ≫ π := (Category.id_comp π).symm
    _ = (eK.inv ≫ φ.f k ≫ eL_k.hom) ≫ π := by rw [h_φ]
    _ = eK.inv ≫ φ.f k ≫ g := by simp only [g, Category.assoc]
    _ = eK.inv ≫ 0 := by rw [h_comp3]
    _ = 0 := comp_zero
  exact cokernel_pi_zsmul_id_int_ne_zero hm h_π_zero

/-- **General splitting non-naturality obstruction**: if a morphism `φ : S₁ ⟶ S₂` of short
complexes in a preadditive category has vanishing outer components (`φ.τ₁ = 0`, `φ.τ₃ = 0`) and
nonzero middle component (`φ.τ₂ ≠ 0`), then for any two splittings `sp₁ : S₁.Splitting` and
`sp₂ : S₂.Splitting`, neither the retraction `r` nor the section `s` commutes with `φ`. -/
theorem splitting_not_natural_of_outer_zero {C : Type*} [Category C] [Preadditive C]
    {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    (h₁ : φ.τ₁ = 0) (h₃ : φ.τ₃ = 0) (h₂ : φ.τ₂ ≠ 0)
    (sp₁ : S₁.Splitting) (sp₂ : S₂.Splitting) :
    φ.τ₂ ≫ sp₂.r ≠ sp₁.r ≫ φ.τ₁ ∧ sp₁.s ≫ φ.τ₂ ≠ φ.τ₃ ≫ sp₂.s := by
  refine ⟨fun hr ↦ h₂ ?_, fun hs ↦ h₂ ?_⟩
  · calc
      φ.τ₂ = φ.τ₂ ≫ 𝟙 S₂.X₂ := (Category.comp_id _).symm
      _ = φ.τ₂ ≫ (sp₂.r ≫ S₂.f + S₂.g ≫ sp₂.s) := by rw [sp₂.id]
      _ = (φ.τ₂ ≫ sp₂.r) ≫ S₂.f + (φ.τ₂ ≫ S₂.g) ≫ sp₂.s := by
            rw [Preadditive.comp_add, Category.assoc, Category.assoc]
      _ = (sp₁.r ≫ φ.τ₁) ≫ S₂.f + (S₁.g ≫ φ.τ₃) ≫ sp₂.s := by rw [hr, ← φ.comm₂₃]
      _ = 0 := by rw [h₁, h₃, comp_zero, zero_comp, comp_zero, zero_comp, add_zero]
  · calc
      φ.τ₂ = 𝟙 S₁.X₂ ≫ φ.τ₂ := (Category.id_comp _).symm
      _ = (sp₁.r ≫ S₁.f + S₁.g ≫ sp₁.s) ≫ φ.τ₂ := by rw [sp₁.id]
      _ = sp₁.r ≫ (S₁.f ≫ φ.τ₂) + S₁.g ≫ (sp₁.s ≫ φ.τ₂) := by
            rw [Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = sp₁.r ≫ (φ.τ₁ ≫ S₂.f) + S₁.g ≫ (φ.τ₃ ≫ sp₂.s) := by rw [φ.comm₁₂, hs]
      _ = 0 := by rw [h₁, h₃, zero_comp, comp_zero, zero_comp, comp_zero, add_zero]

end GeneralHomologyLemmas

section GeneralMooreTheorem

/-- **Moore space homology/cohomology and cohomology UCT non-naturality theorem**:
Given a nonzero non-unit integer `m : ℤ` (in particular `2 ≤ m`), a degree `n : ℤ`, and cellular
chain and cochain triples modeling `S^n ↪ M(ℤ/mℤ, n) ↠ S^{n+1}`:
- **(a)** the quotient map `q` induces the zero map on homology in every degree, while its cochain
  dual `q_co` induces a nonzero map in cohomology degree `n + 1`; hence no pair of isomorphisms
  `e₁`, `e₂` can intertwine `homologyMap q_co (n + 1)` with the zero map `0 : A ⟶ B` (showing
  that the Universal Coefficient Theorem cohomology splitting cannot be natural);
- **(b)** the inclusion cochain map `ι_co` induces the zero map on cohomology in every degree,
  while the inclusion chain map `ι` induces a nonzero map in homology degree `n`. -/
theorem moore_homology_cohomology_and_uct_nonnaturality
    {m : ℤ} (hm_ne : m ≠ 0) (hm_nu : ¬ IsUnit m) (n : ℤ)
    (C_Sn C_X C_Sn1 : ChainComplex (ModuleCat.{0} ℤ) ℤ)
    (D_Sn D_X D_Sn1 : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (ι : C_Sn ⟶ C_X) (q : C_X ⟶ C_Sn1)
    (q_co : D_Sn1 ⟶ D_X) (ι_co : D_X ⟶ D_Sn)
    (e_Sn : C_Sn.X n ≅ ModuleCat.of ℤ ℤ)
    (h_Sn : ∀ i : ℤ, i ≠ n → IsZero (C_Sn.X i))
    (h_Sn1 : ∀ i : ℤ, i ≠ n + 1 → IsZero (C_Sn1.X i))
    (e_X_n : C_X.X n ≅ ModuleCat.of ℤ ℤ)
    (e_X_n1 : C_X.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_X : ∀ i : ℤ, i ≠ n → i ≠ n + 1 → IsZero (C_X.X i))
    (h_dX : e_X_n1.inv ≫ C_X.d (n + 1) n ≫ e_X_n.hom = m • 𝟙 (ModuleCat.of ℤ ℤ))
    (h_ι : e_Sn.inv ≫ ι.f n ≫ e_X_n.hom = 𝟙 (ModuleCat.of ℤ ℤ))
    (h_DSn : ∀ i : ℤ, i ≠ n → IsZero (D_Sn.X i))
    (e_DSn1 : D_Sn1.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_DSn1 : ∀ i : ℤ, i ≠ n + 1 → IsZero (D_Sn1.X i))
    (e_DX_n : D_X.X n ≅ ModuleCat.of ℤ ℤ)
    (e_DX_n1 : D_X.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_DX : ∀ i : ℤ, i ≠ n → i ≠ n + 1 → IsZero (D_X.X i))
    (h_dDX : e_DX_n.inv ≫ D_X.d n (n + 1) ≫ e_DX_n1.hom = m • 𝟙 (ModuleCat.of ℤ ℤ))
    (h_q_co : e_DSn1.inv ≫ q_co.f (n + 1) ≫ e_DX_n1.hom = 𝟙 (ModuleCat.of ℤ ℤ)) :
    ((∀ i : ℤ, homologyMap q i = 0) ∧
      homologyMap q_co (n + 1) ≠ 0 ∧
      ∀ (A B : ModuleCat.{0} ℤ)
        (e₁ : D_Sn1.homology (n + 1) ≅ A) (e₂ : D_X.homology (n + 1) ≅ B),
        homologyMap q_co (n + 1) ≫ e₂.hom ≠ e₁.hom ≫ (0 : A ⟶ B)) ∧
    ((∀ i : ℤ, homologyMap ι_co i = 0) ∧
      homologyMap ι n ≠ 0) := by
  have hq_co_ne : homologyMap q_co (n + 1) ≠ 0 :=
    homologyMap_ne_zero_of_moore_degree
      (by intro j hj; change j + 1 = j at hj; omega)
      D_Sn1 D_X q_co (n + 1) n hm_nu e_DSn1 h_DSn1 e_DX_n1 e_DX_n
      (fun j hj1 hj2 ↦ h_DX j hj2 hj1) h_dDX h_q_co
  have hι_ne : homologyMap ι n ≠ 0 :=
    homologyMap_ne_zero_of_moore_degree
      (by intro j hj; change j + 1 = j at hj; omega)
      C_Sn C_X ι n (n + 1) hm_nu e_Sn h_Sn e_X_n e_X_n1 h_X h_dX h_ι
  refine ⟨⟨?_, hq_co_ne, ?_⟩, ⟨?_, hι_ne⟩⟩
  · intro i
    by_cases hi : i = n + 1
    · rw [hi]
      exact (isZero_homology_of_zsmul_d C_X hm_ne e_X_n1 e_X_n h_dX).eq_of_src _ _
    · exact (isZero_homology_of_isZero_X C_Sn1 i (h_Sn1 i hi)).eq_of_tgt _ _
  · intro A B e₁ e₂ h
    rw [comp_zero] at h
    have : homologyMap q_co (n + 1) = 0 := by
      rw [← cancel_mono e₂.hom, zero_comp, h]
    exact hq_co_ne this
  · intro i
    by_cases hi : i = n
    · rw [hi]
      exact (isZero_homology_of_zsmul_d D_X hm_ne e_DX_n e_DX_n1 h_dDX).eq_of_src _ _
    · exact (isZero_homology_of_isZero_X D_Sn i (h_DSn i hi)).eq_of_tgt _ _

/-- Convenience specialization of `moore_homology_cohomology_and_uct_nonnaturality` to `2 ≤ m`. -/
theorem moore_homology_cohomology_and_uct_nonnaturality_of_two_le
    {m : ℤ} (hm : 2 ≤ m) (n : ℤ)
    (C_Sn C_X C_Sn1 : ChainComplex (ModuleCat.{0} ℤ) ℤ)
    (D_Sn D_X D_Sn1 : CochainComplex (ModuleCat.{0} ℤ) ℤ)
    (ι : C_Sn ⟶ C_X) (q : C_X ⟶ C_Sn1)
    (q_co : D_Sn1 ⟶ D_X) (ι_co : D_X ⟶ D_Sn)
    (e_Sn : C_Sn.X n ≅ ModuleCat.of ℤ ℤ)
    (h_Sn : ∀ i : ℤ, i ≠ n → IsZero (C_Sn.X i))
    (h_Sn1 : ∀ i : ℤ, i ≠ n + 1 → IsZero (C_Sn1.X i))
    (e_X_n : C_X.X n ≅ ModuleCat.of ℤ ℤ)
    (e_X_n1 : C_X.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_X : ∀ i : ℤ, i ≠ n → i ≠ n + 1 → IsZero (C_X.X i))
    (h_dX : e_X_n1.inv ≫ C_X.d (n + 1) n ≫ e_X_n.hom = m • 𝟙 (ModuleCat.of ℤ ℤ))
    (h_ι : e_Sn.inv ≫ ι.f n ≫ e_X_n.hom = 𝟙 (ModuleCat.of ℤ ℤ))
    (h_DSn : ∀ i : ℤ, i ≠ n → IsZero (D_Sn.X i))
    (e_DSn1 : D_Sn1.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_DSn1 : ∀ i : ℤ, i ≠ n + 1 → IsZero (D_Sn1.X i))
    (e_DX_n : D_X.X n ≅ ModuleCat.of ℤ ℤ)
    (e_DX_n1 : D_X.X (n + 1) ≅ ModuleCat.of ℤ ℤ)
    (h_DX : ∀ i : ℤ, i ≠ n → i ≠ n + 1 → IsZero (D_X.X i))
    (h_dDX : e_DX_n.inv ≫ D_X.d n (n + 1) ≫ e_DX_n1.hom = m • 𝟙 (ModuleCat.of ℤ ℤ))
    (h_q_co : e_DSn1.inv ≫ q_co.f (n + 1) ≫ e_DX_n1.hom = 𝟙 (ModuleCat.of ℤ ℤ)) :
    ((∀ i : ℤ, homologyMap q i = 0) ∧
      homologyMap q_co (n + 1) ≠ 0 ∧
      ∀ (A B : ModuleCat.{0} ℤ)
        (e₁ : D_Sn1.homology (n + 1) ≅ A) (e₂ : D_X.homology (n + 1) ≅ B),
        homologyMap q_co (n + 1) ≫ e₂.hom ≠ e₁.hom ≫ (0 : A ⟶ B)) ∧
    ((∀ i : ℤ, homologyMap ι_co i = 0) ∧
      homologyMap ι n ≠ 0) :=
  moore_homology_cohomology_and_uct_nonnaturality (by omega)
    (by
      rw [Int.isUnit_iff]
      omega)
    n C_Sn C_X C_Sn1 D_Sn D_X D_Sn1 ι q q_co ι_co e_Sn h_Sn h_Sn1 e_X_n e_X_n1 h_X h_dX h_ι
    h_DSn e_DSn1 h_DSn1 e_DX_n e_DX_n1 h_DX h_dDX h_q_co

end GeneralMooreTheorem

section ConcreteMooreComplexes

/-- Degree-`i` term of a reduced sphere complex concentrated in degree `n`. -/
def sphereObj (n i : ℤ) : ModuleCat.{0} ℤ :=
  if i = n then ModuleCat.of ℤ ℤ else 0

/-- Degree-`i` term of a two-term Moore complex concentrated in degrees `n` and `n + 1`. -/
def mooreObj (n i : ℤ) : ModuleCat.{0} ℤ :=
  if i = n ∨ i = n + 1 then ModuleCat.of ℤ ℤ else 0

/-- In degree `n`, `sphereObj n n` equals `ModuleCat.of ℤ ℤ`. -/
lemma sphereObj_eq_self (n : ℤ) : sphereObj n n = ModuleCat.of ℤ ℤ := by
  simp [sphereObj]

/-- Away from degree `n`, `sphereObj n i` is a zero object. -/
lemma isZero_sphereObj {n i : ℤ} (h : i ≠ n) : IsZero (sphereObj n i) := by
  simp only [sphereObj, h, ↓reduceIte]
  exact Limits.isZero_zero _

/-- In degree `n`, `mooreObj n n` equals `ModuleCat.of ℤ ℤ`. -/
lemma mooreObj_eq_left (n : ℤ) : mooreObj n n = ModuleCat.of ℤ ℤ := by
  simp [mooreObj]

/-- In degree `n + 1`, `mooreObj n (n + 1)` equals `ModuleCat.of ℤ ℤ`. -/
lemma mooreObj_eq_right (n : ℤ) : mooreObj n (n + 1) = ModuleCat.of ℤ ℤ := by
  simp [mooreObj]

/-- Outside degrees `n` and `n + 1`, `mooreObj n i` is a zero object. -/
lemma isZero_mooreObj {n i : ℤ} (h₁ : i ≠ n) (h₂ : i ≠ n + 1) : IsZero (mooreObj n i) := by
  simp only [mooreObj, h₁, h₂, or_self, ↓reduceIte]
  exact Limits.isZero_zero _

/-- Canonical reduced sphere chain complex `C̃_•(S^n)` with `ℤ` in degree `n` and `0` elsewhere. -/
def sphereChainComplex (n : ℤ) : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := sphereObj n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

/-- Canonical reduced Moore chain complex `C̃_•(M(ℤ/mℤ, n))` with `ℤ` in degrees `n` and `n + 1`
and differential `d_{n+1} = m • 𝟙 ℤ`. -/
def mooreChainComplex (m n : ℤ) : ChainComplex (ModuleCat.{0} ℤ) ℤ where
  X := mooreObj n
  d i j :=
    if h : i = n + 1 ∧ j = n then
      eqToHom (by rw [h.1, mooreObj_eq_right]) ≫
        (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (by rw [h.2, mooreObj_eq_left])
    else 0
  shape i j hij := by
    split_ifs with h
    · exact absurd (by rw [h.1, h.2]; rfl) hij
    · rfl
  d_comp_d' i j k _ _ := by
    split_ifs with h1 h2 <;> first | omega | simp

/-- Canonical cellular inclusion chain map `ι : C̃_•(S^n) ⟶ C̃_•(M(ℤ/mℤ, n))`. -/
def mooreIncl (m n : ℤ) : sphereChainComplex n ⟶ mooreChainComplex m n where
  f i :=
    if h : i = n then
      eqToHom (show (sphereChainComplex n).X i = (mooreChainComplex m n).X i by
        change sphereObj n i = mooreObj n i
        rw [h, sphereObj_eq_self, mooreObj_eq_left])
    else 0
  comm' i j _ := by
    change (if h : i = n then _ else 0) ≫ (mooreChainComplex m n).d i j =
      0 ≫ (if h : j = n then _ else 0)
    rw [zero_comp]
    split_ifs with h1
    · have hd : (mooreChainComplex m n).d i j = 0 := by
        change (if h : i = n + 1 ∧ j = n then _ else 0) = 0
        have hne : ¬ (i = n + 1 ∧ j = n) := by omega
        simp only [hne, ↓reduceDIte]
      rw [hd, comp_zero]
    · exact zero_comp

/-- Canonical cellular quotient chain map `q : C̃_•(M(ℤ/mℤ, n)) ⟶ C̃_•(S^{n+1})`. -/
def mooreQuot (m n : ℤ) : mooreChainComplex m n ⟶ sphereChainComplex (n + 1) where
  f i :=
    if h : i = n + 1 then
      eqToHom (show (mooreChainComplex m n).X i = (sphereChainComplex (n + 1)).X i by
        change mooreObj n i = sphereObj (n + 1) i
        rw [h, mooreObj_eq_right, sphereObj_eq_self])
    else 0
  comm' i j _ := by
    change (if h : i = n + 1 then _ else 0) ≫ 0 =
      (mooreChainComplex m n).d i j ≫ (if h : j = n + 1 then _ else 0)
    rw [comp_zero]
    split_ifs with h1
    · have hd : (mooreChainComplex m n).d i j = 0 := by
        change (if h : i = n + 1 ∧ j = n then _ else 0) = 0
        have hne : ¬ (i = n + 1 ∧ j = n) := by omega
        simp only [hne, ↓reduceDIte]
      rw [hd, zero_comp]
    · exact comp_zero.symm

/-- The composite `mooreIncl m n ≫ mooreQuot m n` vanishes because the two maps are supported in
distinct degrees `n` and `n + 1`. -/
@[simp, grind =]
theorem mooreIncl_comp_mooreQuot (m n : ℤ) :
    mooreIncl m n ≫ mooreQuot m n = 0 := by
  ext i : 1
  change (mooreIncl m n).f i ≫ (mooreQuot m n).f i = 0
  dsimp only [mooreIncl, mooreQuot]
  split_ifs with h1 h2 <;> first | omega | simp

/-- Canonical reduced sphere cochain complex `C̃^•(S^n)` with `ℤ` in degree `n` and `0`
elsewhere. -/
def sphereCochainComplex (n : ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := sphereObj n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

/-- Canonical reduced Moore cochain complex `C̃^•(M(ℤ/mℤ, n))` with `ℤ` in degrees `n` and `n + 1`
and coboundary `d^n = m • 𝟙 ℤ`. -/
def mooreCochainComplex (m n : ℤ) : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X := mooreObj n
  d i j :=
    if h : i = n ∧ j = n + 1 then
      eqToHom (by rw [h.1, mooreObj_eq_left]) ≫
        (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (by rw [h.2, mooreObj_eq_right])
    else 0
  shape i j hij := by
    split_ifs with h
    · exact absurd (by rw [h.1, h.2]; rfl) hij
    · rfl
  d_comp_d' i j k _ _ := by
    split_ifs with h1 h2 <;> first | omega | simp

/-- Canonical dual quotient cochain map `q^* : C̃^•(S^{n+1}) ⟶ C̃^•(M(ℤ/mℤ, n))`. -/
def mooreQuotDual (m n : ℤ) : sphereCochainComplex (n + 1) ⟶ mooreCochainComplex m n where
  f i :=
    if h : i = n + 1 then
      eqToHom (show (sphereCochainComplex (n + 1)).X i = (mooreCochainComplex m n).X i by
        change sphereObj (n + 1) i = mooreObj n i
        rw [h, sphereObj_eq_self, mooreObj_eq_right])
    else 0
  comm' i j _ := by
    change (if h : i = n + 1 then _ else 0) ≫ (mooreCochainComplex m n).d i j =
      0 ≫ (if h : j = n + 1 then _ else 0)
    rw [zero_comp]
    split_ifs with h1
    · have hd : (mooreCochainComplex m n).d i j = 0 := by
        change (if h : i = n ∧ j = n + 1 then _ else 0) = 0
        have hne : ¬ (i = n ∧ j = n + 1) := by omega
        simp only [hne, ↓reduceDIte]
      rw [hd, comp_zero]
    · exact zero_comp

/-- Canonical dual inclusion cochain map `ι^* : C̃^•(M(ℤ/mℤ, n)) ⟶ C̃^•(S^n)`. -/
def mooreInclDual (m n : ℤ) : mooreCochainComplex m n ⟶ sphereCochainComplex n where
  f i :=
    if h : i = n then
      eqToHom (show (mooreCochainComplex m n).X i = (sphereCochainComplex n).X i by
        change mooreObj n i = sphereObj n i
        rw [h, mooreObj_eq_left, sphereObj_eq_self])
    else 0
  comm' i j _ := by
    change (if h : i = n then _ else 0) ≫ 0 =
      (mooreCochainComplex m n).d i j ≫ (if h : j = n then _ else 0)
    rw [comp_zero]
    split_ifs with h1
    · have hd : (mooreCochainComplex m n).d i j = 0 := by
        change (if h : i = n ∧ j = n + 1 then _ else 0) = 0
        have hne : ¬ (i = n ∧ j = n + 1) := by omega
        simp only [hne, ↓reduceDIte]
      rw [hd, zero_comp]
    · exact comp_zero.symm

/-- The composite `mooreQuotDual m n ≫ mooreInclDual m n` vanishes because the two cochain maps
are supported in distinct degrees `n + 1` and `n`. -/
@[simp, grind =]
theorem mooreQuotDual_comp_mooreInclDual (m n : ℤ) :
    mooreQuotDual m n ≫ mooreInclDual m n = 0 := by
  ext i : 1
  change (mooreQuotDual m n).f i ≫ (mooreInclDual m n).f i = 0
  dsimp only [mooreQuotDual, mooreInclDual]
  split_ifs with h1 h2 <;> first | omega | simp

/-- Degree-`n` identification for `sphereChainComplex n`. -/
def sphereChainComplexIso (n : ℤ) : (sphereChainComplex n).X n ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (sphereObj_eq_self n)

/-- Degree-`n` identification for `mooreChainComplex m n`. -/
def mooreChainComplexIsoLeft (m n : ℤ) : (mooreChainComplex m n).X n ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (mooreObj_eq_left n)

/-- Degree-`(n + 1)` identification for `mooreChainComplex m n`. -/
def mooreChainComplexIsoRight (m n : ℤ) :
    (mooreChainComplex m n).X (n + 1) ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (mooreObj_eq_right n)

/-- Degree-`n` identification for `sphereCochainComplex n`. -/
def sphereCochainComplexIso (n : ℤ) : (sphereCochainComplex n).X n ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (sphereObj_eq_self n)

/-- Degree-`n` identification for `mooreCochainComplex m n`. -/
def mooreCochainComplexIsoLeft (m n : ℤ) : (mooreCochainComplex m n).X n ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (mooreObj_eq_left n)

/-- Degree-`(n + 1)` identification for `mooreCochainComplex m n`. -/
def mooreCochainComplexIsoRight (m n : ℤ) :
    (mooreCochainComplex m n).X (n + 1) ≅ ModuleCat.of ℤ ℤ :=
  eqToIso (mooreObj_eq_right n)

/-- Under the degreewise identifications with `ℤ`, the nontrivial differential of
`mooreChainComplex m n` is multiplication by `m`. -/
lemma mooreChainComplex_d_eq (m n : ℤ) :
    (mooreChainComplexIsoRight m n).inv ≫ (mooreChainComplex m n).d (n + 1) n ≫
      (mooreChainComplexIsoLeft m n).hom = m • 𝟙 (ModuleCat.of ℤ ℤ) := by
  have hd : (mooreChainComplex m n).d (n + 1) n =
      eqToHom (mooreObj_eq_right n) ≫ (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (mooreObj_eq_left n).symm := by
    change (if h : n + 1 = n + 1 ∧ n = n then _ else 0) = _
    simp only [and_self, ↓reduceDIte]
    rfl
  rw [hd]
  change eqToHom (mooreObj_eq_right n).symm ≫
      (eqToHom (mooreObj_eq_right n) ≫ (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (mooreObj_eq_left n).symm) ≫
      eqToHom (mooreObj_eq_left n) = m • 𝟙 (ModuleCat.of ℤ ℤ)
  simp

/-- Under the degree-`n` identifications with `ℤ`, `mooreIncl m n` is the identity on `ℤ`. -/
lemma mooreIncl_f_eq (m n : ℤ) :
    (sphereChainComplexIso n).inv ≫ (mooreIncl m n).f n ≫ (mooreChainComplexIsoLeft m n).hom =
      𝟙 (ModuleCat.of ℤ ℤ) := by
  have hf : (mooreIncl m n).f n =
      eqToHom (show (sphereChainComplex n).X n = (mooreChainComplex m n).X n by
        change sphereObj n n = mooreObj n n
        rw [sphereObj_eq_self, mooreObj_eq_left]) := by
    change (if h : n = n then _ else 0) = _
    simp only [↓reduceDIte]
  rw [hf]
  change eqToHom (sphereObj_eq_self n).symm ≫
      eqToHom (show sphereObj n n = mooreObj n n by rw [sphereObj_eq_self, mooreObj_eq_left]) ≫
      eqToHom (mooreObj_eq_left n) = 𝟙 (ModuleCat.of ℤ ℤ)
  simp

/-- Under the degreewise identifications with `ℤ`, the nontrivial coboundary of
`mooreCochainComplex m n` is multiplication by `m`. -/
lemma mooreCochainComplex_d_eq (m n : ℤ) :
    (mooreCochainComplexIsoLeft m n).inv ≫ (mooreCochainComplex m n).d n (n + 1) ≫
      (mooreCochainComplexIsoRight m n).hom = m • 𝟙 (ModuleCat.of ℤ ℤ) := by
  have hd : (mooreCochainComplex m n).d n (n + 1) =
      eqToHom (mooreObj_eq_left n) ≫ (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (mooreObj_eq_right n).symm := by
    change (if h : n = n ∧ n + 1 = n + 1 then _ else 0) = _
    simp only [and_self, ↓reduceDIte]
    rfl
  rw [hd]
  change eqToHom (mooreObj_eq_left n).symm ≫
      (eqToHom (mooreObj_eq_left n) ≫ (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (mooreObj_eq_right n).symm) ≫
      eqToHom (mooreObj_eq_right n) = m • 𝟙 (ModuleCat.of ℤ ℤ)
  simp

/-- Under the degree-`(n + 1)` identifications with `ℤ`, `mooreQuotDual m n` is the identity on
`ℤ`. -/
lemma mooreQuotDual_f_eq (m n : ℤ) :
    (sphereCochainComplexIso (n + 1)).inv ≫ (mooreQuotDual m n).f (n + 1) ≫
      (mooreCochainComplexIsoRight m n).hom = 𝟙 (ModuleCat.of ℤ ℤ) := by
  have hf : (mooreQuotDual m n).f (n + 1) =
      eqToHom (show (sphereCochainComplex (n + 1)).X (n + 1) =
          (mooreCochainComplex m n).X (n + 1) by
        change sphereObj (n + 1) (n + 1) = mooreObj n (n + 1)
        rw [sphereObj_eq_self, mooreObj_eq_right]) := by
    change (if h : n + 1 = n + 1 then _ else 0) = _
    simp only [↓reduceDIte]
  rw [hf]
  change eqToHom (sphereObj_eq_self (n + 1)).symm ≫
      eqToHom (show sphereObj (n + 1) (n + 1) = mooreObj n (n + 1) by
        rw [sphereObj_eq_self, mooreObj_eq_right]) ≫
      eqToHom (mooreObj_eq_right n) = 𝟙 (ModuleCat.of ℤ ℤ)
  simp

/-- For `m ≠ 0`, `mooreChainComplex m n` has vanishing homology in every degree `i ≠ n`. -/
theorem isZero_mooreChainComplex_homology_of_ne {m : ℤ} (hm : m ≠ 0) (n i : ℤ) (hi : i ≠ n) :
    IsZero ((mooreChainComplex m n).homology i) := by
  by_cases hi1 : i = n + 1
  · rw [hi1]
    exact isZero_homology_of_zsmul_d (mooreChainComplex m n) hm
      (mooreChainComplexIsoRight m n) (mooreChainComplexIsoLeft m n)
      (mooreChainComplex_d_eq m n)
  · exact isZero_homology_of_isZero_X (mooreChainComplex m n) i (isZero_mooreObj hi hi1)

/-- For `m ≠ 0`, `mooreCochainComplex m n` has vanishing cohomology in every degree `i ≠ n + 1`. -/
theorem isZero_mooreCochainComplex_homology_of_ne {m : ℤ} (hm : m ≠ 0) (n i : ℤ)
    (hi : i ≠ n + 1) :
    IsZero ((mooreCochainComplex m n).homology i) := by
  by_cases hi0 : i = n
  · rw [hi0]
    exact isZero_homology_of_zsmul_d (mooreCochainComplex m n) hm
      (mooreCochainComplexIsoLeft m n) (mooreCochainComplexIsoRight m n)
      (mooreCochainComplex_d_eq m n)
  · exact isZero_homology_of_isZero_X (mooreCochainComplex m n) i (isZero_mooreObj hi0 hi)

/-- Explicit homology isomorphism `H_n(M(ℤ/mℤ, n)) ≅ cokernel (m • 𝟙 ℤ) ≅ ℤ/mℤ`. -/
def mooreChainComplexHomologyIso (m n : ℤ) :
    (mooreChainComplex m n).homology n ≅ cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ)) := by
  have hd_out : (mooreChainComplex m n).d n ((ComplexShape.down ℤ).next n) = 0 := by
    dsimp only [mooreChainComplex]
    split_ifs with h
    · omega
    · rfl
  have : IsIso ((mooreChainComplex m n).homologyι n) :=
    (mooreChainComplex m n).isIso_homologyι n _ rfl hd_out
  have hprev : (ComplexShape.down ℤ).prev n = n + 1 :=
    (ComplexShape.down ℤ).prev_eq' rfl
  refine (asIso ((mooreChainComplex m n).homologyι n)).trans ?_
  let eOp : (mooreChainComplex m n).opcycles n ≅
      cokernel ((mooreChainComplex m n).d (n + 1) n) :=
    ((mooreChainComplex m n).opcyclesIsCokernel (n + 1) n hprev).coconePointUniqueUpToIso
      (colimit.isColimit _)
  refine eOp.trans ?_
  refine cokernel.mapIso ((mooreChainComplex m n).d (n + 1) n) (m • 𝟙 (ModuleCat.of ℤ ℤ))
    (mooreChainComplexIsoRight m n) (mooreChainComplexIsoLeft m n) ?_
  rw [← mooreChainComplex_d_eq m n, Iso.hom_inv_id_assoc]

/-- Explicit cohomology isomorphism `H^{n+1}(M(ℤ/mℤ, n)) ≅ cokernel (m • 𝟙 ℤ) ≅ ℤ/mℤ`. -/
def mooreCochainComplexHomologyIso (m n : ℤ) :
    (mooreCochainComplex m n).homology (n + 1) ≅ cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ)) := by
  have hd_out : (mooreCochainComplex m n).d (n + 1) ((ComplexShape.up ℤ).next (n + 1)) = 0 := by
    dsimp only [mooreCochainComplex]
    split_ifs with h
    · omega
    · rfl
  have : IsIso ((mooreCochainComplex m n).homologyι (n + 1)) :=
    (mooreCochainComplex m n).isIso_homologyι (n + 1) _ rfl hd_out
  have hprev : (ComplexShape.up ℤ).prev (n + 1) = n :=
    (ComplexShape.up ℤ).prev_eq' rfl
  refine (asIso ((mooreCochainComplex m n).homologyι (n + 1))).trans ?_
  let eOp : (mooreCochainComplex m n).opcycles (n + 1) ≅
      cokernel ((mooreCochainComplex m n).d n (n + 1)) :=
    ((mooreCochainComplex m n).opcyclesIsCokernel n (n + 1) hprev).coconePointUniqueUpToIso
      (colimit.isColimit _)
  refine eOp.trans ?_
  refine cokernel.mapIso ((mooreCochainComplex m n).d n (n + 1)) (m • 𝟙 (ModuleCat.of ℤ ℤ))
    (mooreCochainComplexIsoLeft m n) (mooreCochainComplexIsoRight m n) ?_
  rw [← mooreCochainComplex_d_eq m n, Iso.hom_inv_id_assoc]

/-- **Positive witness (every nonzero non-unit `m : ℤ` and `n : ℤ`)**: the concrete canonical Moore
chain and cochain complexes satisfy all conclusions of
`moore_homology_cohomology_and_uct_nonnaturality`. -/
theorem mooreChainComplex_homology_cohomology_and_uct_nonnaturality
    {m : ℤ} (hm_ne : m ≠ 0) (hm_nu : ¬ IsUnit m) (n : ℤ) :
    ((∀ i : ℤ, homologyMap (mooreQuot m n) i = 0) ∧
      homologyMap (mooreQuotDual m n) (n + 1) ≠ 0 ∧
      ∀ (A B : ModuleCat.{0} ℤ)
        (e₁ : (sphereCochainComplex (n + 1)).homology (n + 1) ≅ A)
        (e₂ : (mooreCochainComplex m n).homology (n + 1) ≅ B),
        homologyMap (mooreQuotDual m n) (n + 1) ≫ e₂.hom ≠ e₁.hom ≫ (0 : A ⟶ B)) ∧
    ((∀ i : ℤ, homologyMap (mooreInclDual m n) i = 0) ∧
      homologyMap (mooreIncl m n) n ≠ 0) :=
  moore_homology_cohomology_and_uct_nonnaturality hm_ne hm_nu n
    (sphereChainComplex n) (mooreChainComplex m n) (sphereChainComplex (n + 1))
    (sphereCochainComplex n) (mooreCochainComplex m n) (sphereCochainComplex (n + 1))
    (mooreIncl m n) (mooreQuot m n) (mooreQuotDual m n) (mooreInclDual m n)
    (sphereChainComplexIso n) (fun _ h ↦ isZero_sphereObj h)
    (fun _ h ↦ isZero_sphereObj h)
    (mooreChainComplexIsoLeft m n) (mooreChainComplexIsoRight m n)
    (fun _ h1 h2 ↦ isZero_mooreObj h1 h2)
    (mooreChainComplex_d_eq m n) (mooreIncl_f_eq m n)
    (fun _ h ↦ isZero_sphereObj h) (sphereCochainComplexIso (n + 1))
    (fun _ h ↦ isZero_sphereObj h)
    (mooreCochainComplexIsoLeft m n) (mooreCochainComplexIsoRight m n)
    (fun _ h1 h2 ↦ isZero_mooreObj h1 h2)
    (mooreCochainComplex_d_eq m n) (mooreQuotDual_f_eq m n)

/-- Concrete positive witness at `m = 2`, `n = 1` (the reduced cellular complex of
`ℝP² = M(ℤ/2ℤ, 1)`). -/
theorem rp2_mooreChainComplex_uct_nonnaturality :
    ((∀ i : ℤ, homologyMap (mooreQuot 2 1) i = 0) ∧
      homologyMap (mooreQuotDual 2 1) 2 ≠ 0 ∧
      ∀ (A B : ModuleCat.{0} ℤ)
        (e₁ : (sphereCochainComplex 2).homology 2 ≅ A)
        (e₂ : (mooreCochainComplex 2 1).homology 2 ≅ B),
        homologyMap (mooreQuotDual 2 1) 2 ≫ e₂.hom ≠ e₁.hom ≫ (0 : A ⟶ B)) ∧
    ((∀ i : ℤ, homologyMap (mooreInclDual 2 1) i = 0) ∧
      homologyMap (mooreIncl 2 1) 1 ≠ 0) :=
  mooreChainComplex_homology_cohomology_and_uct_nonnaturality (by norm_num)
    (by rw [Int.isUnit_iff]; omega) 1

/-- **Negative sharpness witness (`m = 1`)**: when `m = 1` (a unit), `mooreChainComplex 1 n` is
acyclic in every degree `i : ℤ`. -/
theorem isZero_mooreChainComplex_one_homology (n i : ℤ) :
    IsZero ((mooreChainComplex 1 n).homology i) := by
  by_cases hi : i = n
  · rw [hi]
    refine IsZero.of_iso ?_ (mooreChainComplexHomologyIso 1 n)
    rw [one_zsmul]
    exact Limits.isZero_cokernel_of_epi (𝟙 (ModuleCat.of ℤ ℤ))
  · exact isZero_mooreChainComplex_homology_of_ne one_ne_zero n i hi

/-- **Negative sharpness witness (`m = 1`)**: when `m = 1`, `mooreCochainComplex 1 n` is acyclic
in every degree `i : ℤ`. -/
theorem isZero_mooreCochainComplex_one_homology (n i : ℤ) :
    IsZero ((mooreCochainComplex 1 n).homology i) := by
  by_cases hi : i = n + 1
  · rw [hi]
    refine IsZero.of_iso ?_ (mooreCochainComplexHomologyIso 1 n)
    rw [one_zsmul]
    exact Limits.isZero_cokernel_of_epi (𝟙 (ModuleCat.of ℤ ℤ))
  · exact isZero_mooreCochainComplex_homology_of_ne one_ne_zero n i hi

/-- **Negative sharpness witness (`m = 1`)**: at `m = 1`, `q^*` vanishes on `H^{n+1}`. -/
@[simp, grind =]
theorem homologyMap_mooreQuotDual_one (n : ℤ) :
    homologyMap (mooreQuotDual 1 n) (n + 1) = 0 :=
  (isZero_mooreCochainComplex_one_homology n (n + 1)).eq_of_tgt _ _

/-- **Negative sharpness witness (`m = 1`)**: at `m = 1`, `ι_*` vanishes on `H_n`. -/
@[simp, grind =]
theorem homologyMap_mooreIncl_one (n : ℤ) :
    homologyMap (mooreIncl 1 n) n = 0 :=
  (isZero_mooreChainComplex_one_homology n n).eq_of_tgt _ _

end ConcreteMooreComplexes

section HomologyUCTNonNaturality

/-- `ℕ`-graded sphere chain complex term. -/
def sphereNatObj (n i : ℕ) : ModuleCat.{0} ℤ :=
  if i = n then ModuleCat.of ℤ ℤ else 0

/-- `ℕ`-graded Moore chain complex term. -/
def mooreNatObj (n i : ℕ) : ModuleCat.{0} ℤ :=
  if i = n ∨ i = n + 1 then ModuleCat.of ℤ ℤ else 0

/-- In degree `n`, `sphereNatObj n n` equals `ModuleCat.of ℤ ℤ`. -/
lemma sphereNatObj_eq_self (n : ℕ) : sphereNatObj n n = ModuleCat.of ℤ ℤ := by
  simp [sphereNatObj]

/-- Away from degree `n`, `sphereNatObj n i` is a zero object. -/
lemma isZero_sphereNatObj {n i : ℕ} (h : i ≠ n) : IsZero (sphereNatObj n i) := by
  simp only [sphereNatObj, h, ↓reduceIte]
  exact Limits.isZero_zero _

/-- In degree `n`, `mooreNatObj n n` equals `ModuleCat.of ℤ ℤ`. -/
lemma mooreNatObj_eq_left (n : ℕ) : mooreNatObj n n = ModuleCat.of ℤ ℤ := by
  simp [mooreNatObj]

/-- In degree `n + 1`, `mooreNatObj n (n + 1)` equals `ModuleCat.of ℤ ℤ`. -/
lemma mooreNatObj_eq_right (n : ℕ) : mooreNatObj n (n + 1) = ModuleCat.of ℤ ℤ := by
  simp [mooreNatObj]

/-- Outside degrees `n` and `n + 1`, `mooreNatObj n i` is a zero object. -/
lemma isZero_mooreNatObj {n i : ℕ} (h₁ : i ≠ n) (h₂ : i ≠ n + 1) : IsZero (mooreNatObj n i) := by
  simp only [mooreNatObj, h₁, h₂, or_self, ↓reduceIte]
  exact Limits.isZero_zero _

/-- Canonical `ℕ`-graded reduced sphere chain complex `C̃_•(S^n)`. -/
def sphereNatChainComplex (n : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ where
  X := sphereNatObj n
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

/-- Canonical `ℕ`-graded reduced Moore chain complex `C̃_•(M(ℤ/mℤ, n))`. -/
def mooreNatChainComplex (m : ℤ) (n : ℕ) : ChainComplex (ModuleCat.{0} ℤ) ℕ where
  X := mooreNatObj n
  d i j :=
    if h : i = n + 1 ∧ j = n then
      eqToHom (by rw [h.1, mooreNatObj_eq_right]) ≫
        (m • 𝟙 (ModuleCat.of ℤ ℤ)) ≫
        eqToHom (by rw [h.2, mooreNatObj_eq_left])
    else 0
  shape i j hij := by
    split_ifs with h
    · exact absurd (by rw [h.1, h.2]; rfl) hij
    · rfl
  d_comp_d' i j k _ _ := by
    split_ifs with h1 h2 <;> first | omega | simp

/-- Canonical `ℕ`-graded quotient chain map `q : C̃_•(M(ℤ/mℤ, n)) ⟶ C̃_•(S^{n+1})`. -/
def mooreNatQuot (m : ℤ) (n : ℕ) : mooreNatChainComplex m n ⟶ sphereNatChainComplex (n + 1) where
  f i :=
    if h : i = n + 1 then
      eqToHom (show (mooreNatChainComplex m n).X i = (sphereNatChainComplex (n + 1)).X i by
        change mooreNatObj n i = sphereNatObj (n + 1) i
        rw [h, mooreNatObj_eq_right, sphereNatObj_eq_self])
    else 0
  comm' i j _ := by
    change (if h : i = n + 1 then _ else 0) ≫ 0 =
      (mooreNatChainComplex m n).d i j ≫ (if h : j = n + 1 then _ else 0)
    rw [comp_zero]
    split_ifs with h1
    · have hd : (mooreNatChainComplex m n).d i j = 0 := by
        change (if h : i = n + 1 ∧ j = n then _ else 0) = 0
        have hne : ¬ (i = n + 1 ∧ j = n) := by omega
        simp only [hne, ↓reduceDIte]
      rw [hd, zero_comp]
    · exact comp_zero.symm

private theorem projective_of_isZero {Z : ModuleCat.{0} ℤ} (hZ : IsZero Z) : Projective Z :=
  Projective.of_iso hZ.isoZero.symm inferInstance

private lemma mooreNatChainComplex_d_eq (m : ℤ) (n : ℕ) :
    (eqToIso (mooreNatObj_eq_right n)).inv ≫ (mooreNatChainComplex m n).d (n + 1) n ≫
      (eqToIso (mooreNatObj_eq_left n)).hom = m • 𝟙 (ModuleCat.of ℤ ℤ) := by
  dsimp only [mooreNatChainComplex, eqToIso]
  simp [eqToHom_trans]

private lemma isIso_mooreNatChainComplex_iCycles_of_ne (m : ℤ) {n q : ℕ} (hq : q ≠ n + 1) :
    IsIso ((mooreNatChainComplex m n).iCycles q) := by
  have hd : (mooreNatChainComplex m n).d q ((ComplexShape.down ℕ).next q) = 0 := by
    dsimp only [mooreNatChainComplex]
    split_ifs with h
    · exact absurd h.1 hq
    · rfl
  exact (mooreNatChainComplex m n).isIso_iCycles q _ rfl hd

/-- Every cycle module of `sphereNatChainComplex n` is projective. -/
theorem projective_sphereNatChainComplex_cycles (n q : ℕ) :
    Projective ((sphereNatChainComplex n).cycles q) := by
  have : IsIso ((sphereNatChainComplex n).iCycles q) :=
    (sphereNatChainComplex n).isIso_iCycles q _ rfl rfl
  refine Projective.of_iso (asIso ((sphereNatChainComplex n).iCycles q)).symm ?_
  by_cases hq : q = n
  · refine Projective.of_iso
      (eqToIso (show sphereNatObj n q = ModuleCat.of ℤ ℤ by rw [hq, sphereNatObj_eq_self])).symm
      inferInstance
  · exact projective_of_isZero (isZero_sphereNatObj hq)

/-- Every cycle cokernel of `sphereNatChainComplex n` is projective (in fact zero). -/
theorem projective_sphereNatChainComplex_cokernel_iCycles (n q : ℕ) :
    Projective (cokernel ((sphereNatChainComplex n).iCycles q)) := by
  have : IsIso ((sphereNatChainComplex n).iCycles q) :=
    (sphereNatChainComplex n).isIso_iCycles q _ rfl rfl
  exact projective_of_isZero (Limits.isZero_cokernel_of_epi _)

/-- Every cycle module of `mooreNatChainComplex m n` (`m ≠ 0`) is projective. -/
theorem projective_mooreNatChainComplex_cycles {m : ℤ} (hm : m ≠ 0) (n q : ℕ) :
    Projective ((mooreNatChainComplex m n).cycles q) := by
  by_cases hq1 : q = n + 1
  · rw [hq1]
    exact projective_of_isZero (isZero_cycles_of_zsmul_d (mooreNatChainComplex m n) hm
      (eqToIso (mooreNatObj_eq_right n)) (eqToIso (mooreNatObj_eq_left n))
      (mooreNatChainComplex_d_eq m n))
  · have : IsIso ((mooreNatChainComplex m n).iCycles q) :=
      isIso_mooreNatChainComplex_iCycles_of_ne m hq1
    refine Projective.of_iso (asIso ((mooreNatChainComplex m n).iCycles q)).symm ?_
    by_cases hq0 : q = n
    · refine Projective.of_iso
        (eqToIso (show mooreNatObj n q = ModuleCat.of ℤ ℤ by rw [hq0, mooreNatObj_eq_left])).symm
        inferInstance
    · exact projective_of_isZero (isZero_mooreNatObj hq0 hq1)

/-- Every cycle cokernel of `mooreNatChainComplex m n` (`m ≠ 0`) is projective. -/
theorem projective_mooreNatChainComplex_cokernel_iCycles {m : ℤ} (hm : m ≠ 0) (n q : ℕ) :
    Projective (cokernel ((mooreNatChainComplex m n).iCycles q)) := by
  by_cases hq1 : q = n + 1
  · rw [hq1]
    have hcz : IsZero ((mooreNatChainComplex m n).cycles (n + 1)) :=
      isZero_cycles_of_zsmul_d (mooreNatChainComplex m n) hm
        (eqToIso (mooreNatObj_eq_right n)) (eqToIso (mooreNatObj_eq_left n))
        (mooreNatChainComplex_d_eq m n)
    have hi0 : (mooreNatChainComplex m n).iCycles (n + 1) = 0 := hcz.eq_of_src _ _
    have : IsIso (cokernel.π ((mooreNatChainComplex m n).iCycles (n + 1))) :=
      ⟨cokernel.desc _ (𝟙 _) (by rw [hi0, zero_comp]),
        by simp,
        by apply coequalizer.hom_ext; simp⟩
    refine Projective.of_iso (asIso (cokernel.π _)) ?_
    exact Projective.of_iso (eqToIso (mooreNatObj_eq_right n)).symm inferInstance
  · have : IsIso ((mooreNatChainComplex m n).iCycles q) :=
      isIso_mooreNatChainComplex_iCycles_of_ne m hq1
    exact projective_of_isZero (Limits.isZero_cokernel_of_epi _)

/-- For `m ≠ 0`, `mooreNatQuot m n` induces the zero morphism on integral homology in every degree
`i : ℕ`. -/
theorem homologyMap_mooreNatQuot_eq_zero {m : ℤ} (hm : m ≠ 0) (n i : ℕ) :
    homologyMap (mooreNatQuot m n) i = 0 := by
  by_cases hi : i = n + 1
  · rw [hi]
    exact (isZero_homology_of_zsmul_d (mooreNatChainComplex m n) hm
      (eqToIso (mooreNatObj_eq_right n)) (eqToIso (mooreNatObj_eq_left n))
      (mooreNatChainComplex_d_eq m n)).eq_of_src _ _
  · exact (isZero_homology_of_isZero_X (sphereNatChainComplex (n + 1)) i
      (isZero_sphereNatObj hi)).eq_of_tgt _ _

/-- After tensoring with `M = cokernel (m • 𝟙 ℤ) ≅ ℤ/mℤ`, the differential of
`mooreNatChainComplex m n ⊗ M` vanishes identically, so `mooreNatQuot m n ⊗ 𝟙 M` induces a nonzero
isomorphism on degree-`(n + 1)` homology whenever `¬ IsUnit m`. -/
theorem homologyMap_mooreNatQuot_tensor_ne_zero {m : ℤ} (hm_nu : ¬ IsUnit m) (n : ℕ) :
    homologyMap
      (((tensorRight (cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ)))).mapHomologicalComplex (.down ℕ)).map
        (mooreNatQuot m n))
      (n + 1) ≠ 0 := by
  let M := cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))
  let T₁ := ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj (mooreNatChainComplex m n)
  let T₂ := ((tensorRight M).mapHomologicalComplex (.down ℕ)).obj (sphereNatChainComplex (n + 1))
  let ψ : T₁ ⟶ T₂ := ((tensorRight M).mapHomologicalComplex (.down ℕ)).map (mooreNatQuot m n)
  -- Step 1: Both tensored complexes have zero differentials because `m • 𝟙 M = 0`.
  have hT₁_d : ∀ i j, T₁.d i j = 0 := by
    intro i j
    change ((mooreNatChainComplex m n).d i j) ▷ M = 0
    dsimp only [mooreNatChainComplex]
    split_ifs with h
    · rw [comp_whiskerRight, comp_whiskerRight]
      have hmid : (m • 𝟙 (ModuleCat.of ℤ ℤ)) ▷ M = 0 := by
        change (tensorRight M).map (m • 𝟙 (ModuleCat.of ℤ ℤ)) = 0
        rw [Functor.map_zsmul]
        change m • (𝟙 (ModuleCat.of ℤ ℤ) ▷ M) = 0
        rw [id_whiskerRight]
        have hleft : (ModuleCat.of ℤ ℤ) ◁ (m • 𝟙 M) = m • 𝟙 (ModuleCat.of ℤ ℤ ⊗ M) := by
          change (tensorLeft (ModuleCat.of ℤ ℤ)).map (m • 𝟙 M) = _
          rw [Functor.map_zsmul]
          change m • (ModuleCat.of ℤ ℤ ◁ 𝟙 M) = _
          rw [whiskerLeft_id]
        rw [← hleft, zsmul_id_cokernel_zsmul_id_int, MonoidalPreadditive.whiskerLeft_zero]
      rw [hmid, zero_comp, comp_zero]
      rfl
    · exact MonoidalPreadditive.zero_whiskerRight
  have hT₂_d : ∀ i j, T₂.d i j = 0 := fun _ _ ↦ MonoidalPreadditive.zero_whiskerRight
  -- Step 2: `ψ` is an isomorphism in degree `n + 1`, hence induces an isomorphism on `H_{n+1}`.
  have hprev : (ComplexShape.down ℕ).prev (n + 1) = n + 2 :=
    (ComplexShape.down ℕ).prev_eq' rfl
  have : IsIso (T₁.iCycles (n + 1)) := T₁.isIso_iCycles (n + 1) _ rfl (hT₁_d _ _)
  have : IsIso (T₁.homologyπ (n + 1)) := T₁.isIso_homologyπ (n + 2) (n + 1) hprev (hT₁_d _ _)
  have : IsIso (T₂.iCycles (n + 1)) := T₂.isIso_iCycles (n + 1) _ rfl (hT₂_d _ _)
  have : IsIso (T₂.homologyπ (n + 1)) := T₂.isIso_homologyπ (n + 2) (n + 1) hprev (hT₂_d _ _)
  have : IsIso (ψ.f (n + 1)) := by
    change IsIso (((mooreNatQuot m n).f (n + 1)) ▷ M)
    have : IsIso ((mooreNatQuot m n).f (n + 1)) := by
      dsimp only [mooreNatQuot]
      simp only [↓reduceDIte]
      infer_instance
    exact Functor.map_isIso (tensorRight M) _
  have : IsIso (cyclesMap ψ (n + 1)) := by
    have hcomm : cyclesMap ψ (n + 1) ≫ T₂.iCycles (n + 1) = T₁.iCycles (n + 1) ≫ ψ.f (n + 1) :=
      cyclesMap_i ψ (n + 1)
    have : IsIso (cyclesMap ψ (n + 1) ≫ T₂.iCycles (n + 1)) := by
      rw [hcomm]
      infer_instance
    exact IsIso.of_isIso_comp_right (cyclesMap ψ (n + 1)) (T₂.iCycles (n + 1))
  have : IsIso (homologyMap ψ (n + 1)) := by
    have hcomm : T₁.homologyπ (n + 1) ≫ homologyMap ψ (n + 1) =
        cyclesMap ψ (n + 1) ≫ T₂.homologyπ (n + 1) := homologyπ_naturality ψ (n + 1)
    have : IsIso (T₁.homologyπ (n + 1) ≫ homologyMap ψ (n + 1)) := by
      rw [hcomm]
      infer_instance
    exact IsIso.of_isIso_comp_left (T₁.homologyπ (n + 1)) (homologyMap ψ (n + 1))
  -- Step 3: Since `T₁.homology (n + 1) ≅ M` and `𝟙 M ≠ 0`, `homologyMap ψ (n + 1)` cannot vanish.
  intro hzero
  have hT₁_id : 𝟙 (T₁.homology (n + 1)) = 0 := by
    rw [← cancel_mono (homologyMap ψ (n + 1)), Category.id_comp, zero_comp, hzero]
  have hX_iso : T₁.X (n + 1) ≅ M :=
    ((tensorRight M).mapIso (eqToIso (mooreNatObj_eq_right n))).trans
      (ModuleCat.monoidalCategory.leftUnitor M)
  have hH_iso : T₁.homology (n + 1) ≅ M :=
    (asIso (T₁.homologyπ (n + 1))).symm.trans <|
      (asIso (T₁.iCycles (n + 1))).trans hX_iso
  apply id_cokernel_zsmul_id_int_ne_zero hm_nu
  calc
    𝟙 M = hH_iso.inv ≫ 𝟙 (T₁.homology (n + 1)) ≫ hH_iso.hom := by simp
    _ = hH_iso.inv ≫ 0 ≫ hH_iso.hom := by rw [hT₁_id]
    _ = 0 := by simp

/-- **Non-naturality of the homology Universal Coefficient Theorem splitting**:
For every nonzero non-unit `m : ℤ` (in particular `m ≥ 2`), every degree `n : ℕ`, and
`M = cokernel (m • 𝟙 ℤ) ≅ ℤ/mℤ`, let `φ` be the natural UCT short-complex morphism
`chainUniversalCoefficientShortComplex (mooreNatChainComplex m n) M n ⟶`
`chainUniversalCoefficientShortComplex (sphereNatChainComplex (n + 1)) M n`
induced by `mooreNatQuot m n`. Then `φ.τ₁ = 0` and `φ.τ₃ = 0`, yet `φ.τ₂ ≠ 0`, so for **any** two
splittings `sp₁` and `sp₂` of these UCT short exact sequences, neither the retraction `r`, nor the
section `s`, nor the direct-sum isomorphism `isoBinaryBiproduct` is natural with respect to
`mooreNatQuot m n`. -/
theorem chainUniversalCoefficientSplitting_not_natural {m : ℤ} (hm_ne : m ≠ 0) (hm_nu : ¬ IsUnit m)
    (n : ℕ) :
    let M : ModuleCat.{0} ℤ := cokernel (m • 𝟙 (ModuleCat.of ℤ ℤ))
    let _ : ∀ q, Projective ((mooreNatChainComplex m n).cycles q) :=
      projective_mooreNatChainComplex_cycles hm_ne n
    let _ : ∀ q, Projective (cokernel ((mooreNatChainComplex m n).iCycles q)) :=
      projective_mooreNatChainComplex_cokernel_iCycles hm_ne n
    let _ : ∀ q, Projective ((sphereNatChainComplex (n + 1)).cycles q) :=
      projective_sphereNatChainComplex_cycles (n + 1)
    let _ : ∀ q, Projective (cokernel ((sphereNatChainComplex (n + 1)).iCycles q)) :=
      projective_sphereNatChainComplex_cokernel_iCycles (n + 1)
    let φ := chainUniversalCoefficientShortComplexMap (mooreNatChainComplex m n) M
      (mooreNatQuot m n) (𝟙 M) n
    φ.τ₁ = 0 ∧ φ.τ₃ = 0 ∧ φ.τ₂ ≠ 0 ∧
      ∀ (sp₁ : (chainUniversalCoefficientShortComplex (mooreNatChainComplex m n) M n).Splitting)
        (sp₂ :
          (chainUniversalCoefficientShortComplex (sphereNatChainComplex (n + 1)) M n).Splitting),
        φ.τ₂ ≫ sp₂.r ≠ sp₁.r ≫ φ.τ₁ ∧
        sp₁.s ≫ φ.τ₂ ≠ φ.τ₃ ≫ sp₂.s ∧
        φ.τ₂ ≫ sp₂.isoBinaryBiproduct.hom ≠
          sp₁.isoBinaryBiproduct.hom ≫ biprod.map φ.τ₁ φ.τ₃ := by
  intro M _ _ _ _ φ
  have hτ₁ : φ.τ₁ = 0 := by
    simp only [φ, chainUniversalCoefficientShortComplexMap_τ₁,
      homologyMap_mooreNatQuot_eq_zero hm_ne n (n + 1), tensorHom_id]
    exact MonoidalPreadditive.zero_whiskerRight
  have hτ₃ : φ.τ₃ = 0 := by
    have : Projective ((sphereNatChainComplex (n + 1)).homology n) :=
      projective_of_isZero (isZero_homology_of_isZero_X (sphereNatChainComplex (n + 1)) n
        (isZero_sphereNatObj (by omega)))
    exact (isZero_Tor_succ_of_projective (C := ModuleCat.{0} ℤ) M
      ((sphereNatChainComplex (n + 1)).homology n) 0).eq_of_tgt _ _
  have hτ₂ : φ.τ₂ ≠ 0 := by
    have heq : φ.τ₂ =
        homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map (mooreNatQuot m n))
          (n + 1) := by
      simp only [φ, chainUniversalCoefficientShortComplexMap_τ₂]
      have hnat : (NatTrans.mapHomologicalComplex ((tensoringRight _).map (𝟙 M)) (.down ℕ)).app
          (sphereNatChainComplex (n + 1)) = 𝟙 _ := by
        ext i : 1
        change (sphereNatChainComplex (n + 1)).X i ◁ 𝟙 M = 𝟙 _
        exact whiskerLeft_id _ _
      rw [hnat, Category.comp_id]
    rw [heq]
    exact homologyMap_mooreNatQuot_tensor_ne_zero hm_nu n
  refine ⟨hτ₁, hτ₃, hτ₂, fun sp₁ sp₂ ↦ ?_⟩
  obtain ⟨hr, hs⟩ := splitting_not_natural_of_outer_zero φ hτ₁ hτ₃ hτ₂ sp₁ sp₂
  refine ⟨hr, hs, fun hb ↦ hτ₂ ?_⟩
  have hzero : biprod.map φ.τ₁ φ.τ₃ = 0 := by
    rw [hτ₁, hτ₃]
    exact biprod.hom_ext' _ _ (by simp) (by simp)
  rw [hzero, comp_zero] at hb
  rw [← cancel_mono sp₂.isoBinaryBiproduct.hom, zero_comp, hb]

end HomologyUCTNonNaturality

end HomologicalComplex

end PaperLib
