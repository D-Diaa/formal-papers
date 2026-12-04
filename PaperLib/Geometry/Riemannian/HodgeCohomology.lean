/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hodge.SelfDual
public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import PaperLib.Geometry.Riemannian.HodgeDecomposition
public import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
public import TauCeti.Geometry.Symplectic.AlmostComplex

import TauCeti.Geometry.Manifold.DeRham.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Poincaré Duality, Betti Numbers, Odd-Dimensional Euler Vanishing, and Hodge Signature

On a compact Hausdorff boundaryless oriented smooth manifold $(M, o)$ of dimension $m = k + l$,
compactly supported and ordinary de Rham cohomology coincide via a canonical $\mathbb{R}$-linear
equivalence `TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv`, inducing the
closed-manifold Poincaré pairing
$\langle \cdot, \cdot \rangle_M \colon H^k_{\mathrm{dR}}(M) \times H^l_{\mathrm{dR}}(M) \to
\mathbb{R}$, $([\alpha], [\beta]) \mapsto \int_M \alpha \wedge \beta$.

Every individual Poincaré duality, Betti-number, Euler-characteristic, parity, and signature
construction in this module is proved in **proved under standard Lean axioms** parameterized by
the canonical Hodge
spanning hypothesis $\mathcal{H}^p(M) \sqcup B^p(M) \sqcup B^*_p(M) = \Omega^p(M)$ and
finite-dimensionality $\dim_{\mathbb{R}} \mathcal{H}^p(M) < \infty$. Two unconditional
`@[megatheorem_corollary]` headline theorems then instantiate the entire suite on every compact
Hausdorff boundaryless oriented smooth Riemannian manifold via
`TauCeti.hodgeDecomposition_sup_eq_top` and `TauCeti.finite_harmonicForms`:

1. **Foundations (under standard Lean axioms)**: the closed-manifold Poincaré pairing
   `TauCeti.poincarePairingClosed`
   with graded commutativity `TauCeti.poincarePairingClosed_swap`, the (under standard Lean axioms)
   top-degree
   integration isomorphism `TauCeti.deRhamCohomology.integralTopFormEquiv` and extreme-degree
   Betti evaluations on connected closed manifolds, the Weil almost complex structure on
   odd-middle-degree harmonic forms (`TauCeti.harmonicForms.middleAlmostComplexStructure`) forcing
   even real dimension, and the middle-degree Hodge signature `TauCeti.hodgeSignature` with
   orientation-reversal negation.
2. **standard Lean axioms Hodge-parametrized Poincaré duality**: the (Lean with standard
   axioms) Hodge isomorphism
   `TauCeti.harmonicForms.toDeRhamCohomologyEquivOfSupEqTop`, left and right nondegeneracy of both
   `TauCeti.poincarePairing` and `TauCeti.poincarePairingClosed` in every dimension
   $m \in \mathbb{N}$ (including $m = 0$), and the canonical dual isomorphisms
   $H^k_{\mathrm{dR}}(M) \simeq (H^l_{\mathrm{dR}}(M))^*$,
   $H^l_{\mathrm{dR}}(M) \simeq (H^k_{\mathrm{dR}}(M))^*$, and
   $H^k_{\mathrm{dR}}(M) \simeq (H^l_c(M))^*$.
3. **standard Lean axioms Hodge-parametrized Betti numbers, Euler characteristic, parity, and
   signature**:
   $b_k(M) = \dim_{\mathbb{R}} \mathcal{H}^k(M)$, Betti symmetry $b_k(M) = b_{m - k}(M)$,
   vanishing of the de Rham Euler characteristic $\chi_{\mathrm{dR}}(M) = 0$ in odd dimension,
   evenness of the middle Betti number $b_{2r + 1}(M)$ in dimension $4r + 2$ (and in particular
   evenness of $b_1(\Sigma)$ for every closed oriented surface), and the $4r$-dimensional signature
   identities $b_{2r}(M) = b^+_{2r}(M) + b^-_{2r}(M)$, $|\sigma(M)| \le b_{2r}(M)$,
   $b_{2r}(M) \equiv \sigma(M) \pmod 2$, and $\chi_{\mathrm{dR}}(M) \equiv \sigma(M) \pmod 2$.
4. **Unconditional compact-manifold headline corollary (`@[megatheorem_corollary]`)**:
   `TauCeti.deRhamCohomology_hodge_corollaries_of_compact`.
5. **Base-case and sharpness witnesses (under standard Lean axioms)**: explicit Betti numbers and
   nondegenerate
   closed Poincaré pairing on the unit circle $S^1$, together with the non-compact $1$-manifold
   $\mathbb{R}$ satisfying $b_0(\mathbb{R}) = 1 \neq 0 = b_1(\mathbb{R})$ and
   $\chi_{\mathrm{dR}}(\mathbb{R}) = 1 \neq 0$, witnessing that compactness is strictly necessary
   for Poincaré duality, Betti symmetry, and odd-dimensional Euler vanishing.

## Main declarations

- `TauCeti.compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv`,
  `TauCeti.poincarePairingClosed`, `TauCeti.poincarePairingClosed_mk`,
  `TauCeti.poincarePairingClosed_swap`, `TauCeti.deRhamCohomology.integralTopFormEquiv`,
  `TauCeti.deRhamBetti_zero_eq_one`, `TauCeti.deRhamBetti_top_eq_one`,
  `TauCeti.deRhamBetti_eq_zero_of_gt`, `TauCeti.harmonicForms.middleAlmostComplexStructure`,
  `TauCeti.even_finrank_harmonicForms_middle`, `TauCeti.hodgeSignature`,
  `TauCeti.hodgeSignature_neg_orientation`: proved under standard Lean axioms, closed-manifold
  pairing, integration,
  middle-degree almost complex structure, and signature API.
- `TauCeti.harmonicForms.toDeRhamCohomologyEquivOfSupEqTop`,
  `TauCeti.poincarePairingClosed_left_nondegenerate`,
  `TauCeti.poincarePairingClosed_right_nondegenerate`,
  `TauCeti.poincarePairing_left_nondegenerate`, `TauCeti.poincarePairing_right_nondegenerate`,
  `TauCeti.deRhamCohomology.poincareDualityClosedEquiv`,
  `TauCeti.deRhamCohomology.poincareDualityEquivRight`,
  `TauCeti.deRhamCohomology.poincareDualityEquiv`: proved under standard Lean axioms,
  Hodge-parametrized Poincaré duality
  nondegeneracy and dual isomorphisms.
- `TauCeti.deRhamBetti_eq_finrank_harmonicForms`, `TauCeti.deRhamBetti_symm`,
  `TauCeti.deRhamEulerChar_eq_zero_of_odd_hodge`, `TauCeti.even_deRhamBetti_middle_of_odd`,
  `TauCeti.even_deRhamBetti_middle_of_eq_four_mul_add_two`,
  `TauCeti.even_deRhamBetti_middle_of_four_mul_add_two`, `TauCeti.even_deRhamBetti_one_of_dim_two`,
  `TauCeti.deRhamBetti_middle_eq_add_selfDual`, `TauCeti.hodgeSignature_natAbs_le_deRhamBetti`,
  `TauCeti.even_deRhamBetti_sub_hodgeSignature`, `TauCeti.deRhamBetti_middle_modEq_hodgeSignature`,
  `TauCeti.deRhamEulerChar_eq_middle_add_two_mul_sum`,
  `TauCeti.even_deRhamEulerChar_sub_hodgeSignature`,
  `TauCeti.deRhamEulerChar_modEq_hodgeSignature`: proved under standard Lean axioms,
  Hodge-parametrized Betti-number,
  Euler-characteristic, parity, and signature theorems.
- `TauCeti.deRhamCohomology_hodge_corollaries_of_compact`: unconditional compact-manifold
  `@[megatheorem_corollary]` headline theorem bundling Poincaré duality, Betti-number symmetry,
  Euler-characteristic vanishing, middle-degree parity, and signature identities.
- `TauCeti.deRhamBetti_circle_zero`, `TauCeti.deRhamBetti_circle_one`,
  `TauCeti.poincarePairingClosed_circle_const_one_angular`,
  `TauCeti.poincarePairingClosed_circle_left_nondegenerate`,
  `TauCeti.poincarePairingClosed_circle_right_nondegenerate`,
  `TauCeti.poincarePairingClosed_circle_one_zero_left_nondegenerate`,
  `TauCeti.poincarePairingClosed_circle_one_zero_right_nondegenerate`,
  `TauCeti.deRhamBetti_real_zero`, `TauCeti.deRhamBetti_real_one`,
  `TauCeti.deRhamBetti_real_zero_ne_one`, `TauCeti.deRhamEulerChar_real_ne_zero`: proved under
  standard Lean axioms, `Circle` base-case and non-compact `ℝ` sharpness witnesses.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-! ### 1. Under standard Lean axioms, closed-manifold Poincaré pairing, top integration, and
middle-degree parity -/

section CompactComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- On a compact `C²` manifold, the canonical comparison `H^k_c(M) → H^k_dR(M)` upgrades to an
`ℝ`-linear equivalence `H^k_c(M) ≃ₗ[ℝ] H^k_dR(M)`. -/
def compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv [CompactSpace M] (k : ℕ) :
    compactlySupportedDeRhamCohomology I M k ≃ₗ[ℝ] deRhamCohomology I M k :=
  LinearEquiv.ofBijective (compactlySupportedDeRhamCohomology.toDeRhamCohomology I M k)
    (compactlySupportedDeRhamCohomology.toDeRhamCohomology_bijective I k)

/-- The underlying map of `toDeRhamCohomologyEquiv` is `toDeRhamCohomology`. -/
@[simp, grind =]
theorem compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_apply [CompactSpace M]
    (k : ℕ) (x : compactlySupportedDeRhamCohomology I M k) :
    compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M k x =
      compactlySupportedDeRhamCohomology.toDeRhamCohomology I M k x := by
  rfl

/-- Evaluating `toDeRhamCohomologyEquiv` on the class of a compactly supported closed `k`-form
forgets the compact-support condition. -/
@[grind =]
theorem compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_mk [CompactSpace M]
    (k : ℕ) (φ : compactlySupportedClosedForms I M k) :
    compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M k
        (compactlySupportedDeRhamCohomology.mk I k φ) =
      deRhamCohomology.mk I k ⟨φ.1, compactlySupportedClosedForms_le_closedForms I k φ.2⟩ :=
  compactlySupportedDeRhamCohomology.toDeRhamCohomology_mk I k φ

/-- On a compact `C²` manifold, the inverse of `toDeRhamCohomologyEquiv` sends the class of a closed
`k`-form to the corresponding compactly supported de Rham cohomology class. -/
@[simp, grind =]
theorem compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_symm_mk [CompactSpace M]
    (k : ℕ) (φ : closedForms I M k) :
    (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M k).symm
        (deRhamCohomology.mk I k φ) =
      compactlySupportedDeRhamCohomology.mk I k
        ⟨φ.1, (mem_compactlySupportedClosedForms I).2 ⟨by simp, φ.2⟩⟩ := by
  apply (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M k).injective
  rw [LinearEquiv.apply_symm_apply, compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_mk]

/-- On a connected `C²` manifold, the zeroth de Rham Betti number equals `1`. -/
theorem deRhamBetti_zero_eq_one [ConnectedSpace M] :
    deRhamBetti I M 0 = 1 := by
  rw [deRhamBetti_def]
  exact finrank_deRhamCohomology_zero I M

/-- On an oriented `C²` manifold of dimension `m`, every de Rham Betti number in degree `k > m`
vanishes. -/
theorem deRhamBetti_eq_zero_of_gt [FiniteDimensional ℝ E] {m k : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hmk : m < k) :
    deRhamBetti I M k = 0 :=
  deRhamBetti_eq_zero_of_lt I M (by simpa [o.card_eq.symm] using hmk)

end CompactComparison

section ClosedPoincarePairing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ}

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
private theorem orientation_reindex_neg {a b : ℕ} (o : Manifold.Orientation I M (Fin a))
    (e : Fin a ≃ Fin b) :
    (-o).reindex e = -(o.reindex e) := by
  ext x
  simp

omit [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
private theorem integralTopForm_cast_rough {a b : ℕ} (hab : a = b)
    (o : Manifold.Orientation I M (Fin b)) (η : RoughForm I M ℝ a) (η' : RoughForm I M ℝ b)
    (h : ∀ x v, η' x v = η x (v ∘ Fin.cast hab)) :
    integralTopForm (o.reindex (finCongr hab.symm)) η = integralTopForm o η' := by
  subst hab
  have hrefl : o.reindex (finCongr rfl) = o := by
    ext x
    simp
  rw [hrefl]
  congr 1
  funext x
  ext v
  exact (h x v).symm

/-- The **closed-manifold Poincaré pairing** `H^k_dR(M) →ₗ[ℝ] H^l_dR(M) →ₗ[ℝ] ℝ` on a compact
Hausdorff boundaryless oriented smooth manifold of dimension `m = k + l`, obtained by composing
`TauCeti.poincarePairing` with `(toDeRhamCohomologyEquiv I M l).symm` on the second factor. -/
def poincarePairingClosed (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M l →ₗ[ℝ] ℝ :=
  (poincarePairing I M (o.reindex (finCongr hkl.symm))).compl₂
    (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).symm.toLinearMap

/-- Definitional unfolding of `poincarePairingClosed` in terms of `TauCeti.poincarePairing` and the
inverse of `compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv`. -/
theorem poincarePairingClosed_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    poincarePairingClosed o hkl =
      (poincarePairing I M (o.reindex (finCongr hkl.symm))).compl₂
        (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).symm.toLinearMap := by
  rfl

/-- Evaluation of `poincarePairingClosed` on cohomology classes via `TauCeti.poincarePairing`. -/
theorem poincarePairingClosed_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    poincarePairingClosed o hkl x y =
      poincarePairing I M (o.reindex (finCongr hkl.symm)) x
        ((compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).symm y) := by
  rfl

/-- Evaluation of `poincarePairingClosed` on classes of closed smooth forms:
`⟨[φ], [ψ]⟩_M = ∫_M φ ∧ ψ`. -/
@[simp]
theorem poincarePairingClosed_mk (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (φ : closedForms I M k) (ψ : closedForms I M l) :
    poincarePairingClosed o hkl (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      integralTopForm (o.reindex (finCongr hkl.symm)) (RoughForm.wedge φ.1.1 ψ.1.1) := by
  rw [poincarePairingClosed_apply,
    compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_symm_mk, poincarePairing_mk]

/-- Reversing the orientation negates the closed-manifold Poincaré pairing. -/
@[simp]
theorem poincarePairingClosed_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    poincarePairingClosed (-o) hkl x y = -poincarePairingClosed o hkl x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I l y
  rw [poincarePairingClosed_mk, poincarePairingClosed_mk, orientation_reindex_neg,
    integralTopForm_neg]

/-- **Graded commutativity of the closed-manifold Poincaré pairing**: for `k + l = m`,
`⟨y, x⟩_M = (-1)^(k * l) ⟨x, y⟩_M`. -/
theorem poincarePairingClosed_swap (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    poincarePairingClosed o hlk y x = (-1 : ℝ) ^ (k * l) * poincarePairingClosed o hkl x y := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k x
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective I l y
  rw [poincarePairingClosed_mk, poincarePairingClosed_mk]
  subst hkl
  have h1 : integralTopForm (o.reindex (finCongr (rfl : k + l = k + l)))
      (RoughForm.wedge φ.1.1 ψ.1.1) = integralTopForm o (RoughForm.wedge φ.1.1 ψ.1.1) := by
    have hrefl : o.reindex (finCongr (rfl : k + l = k + l)) = o := by
      ext p
      simp
    rw [hrefl]
  rw [h1, integralTopForm_cast_rough hlk o (RoughForm.wedge ψ.1.1 φ.1.1)
      ((-1 : ℝ) ^ (k * l) • RoughForm.wedge φ.1.1 ψ.1.1) (fun p v ↦ ?_),
    integralTopForm_smul]
  have hcomm := RoughForm.wedge_comm φ.1.1 ψ.1.1 p v
  have hsq : (-1 : ℝ) ^ (k * l) * (-1 : ℝ) ^ (k * l) = 1 := by
    rw [← mul_pow]
    norm_num
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hcomm, smul_eq_mul, ← mul_assoc, hsq, one_mul]

/-- **Top-degree integration isomorphism on a compact connected oriented smooth manifold** (in Lean
with standard axioms): integration `H^m_dR(M) ≃ₗ[ℝ] ℝ` via the compact comparison isomorphism. -/
def deRhamCohomology.integralTopFormEquiv [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamCohomology I M m ≃ₗ[ℝ] ℝ :=
  (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M m).symm ≪≫ₗ
    compactlySupportedDeRhamCohomologyIntegralEquiv o

/-- Definitional unfolding of `deRhamCohomology.integralTopFormEquiv` via the compact comparison
isomorphism and compactly supported top-form integration. -/
theorem deRhamCohomology.integralTopFormEquiv_def [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamCohomology.integralTopFormEquiv o =
      (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M m).symm ≪≫ₗ
        compactlySupportedDeRhamCohomologyIntegralEquiv o := by
  rfl

/-- Evaluating `deRhamCohomology.integralTopFormEquiv` on the class of a closed top form computes
its oriented integral `∫_M φ`. -/
@[simp]
theorem deRhamCohomology.integralTopFormEquiv_mk [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (φ : closedForms I M m) :
    deRhamCohomology.integralTopFormEquiv o (deRhamCohomology.mk I m φ) =
      integralTopForm o φ.1.1 := by
  rw [deRhamCohomology.integralTopFormEquiv_def, LinearEquiv.trans_apply,
    compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_symm_mk,
    compactlySupportedDeRhamCohomologyIntegralEquiv_apply,
    compactlySupportedDeRhamCohomology.integral_mk]

/-- Reversing the orientation negates `deRhamCohomology.integralTopFormEquiv`. -/
@[simp]
theorem deRhamCohomology.integralTopFormEquiv_neg_orientation [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) (c : deRhamCohomology I M m) :
    deRhamCohomology.integralTopFormEquiv (-o) c =
      -deRhamCohomology.integralTopFormEquiv o c := by
  obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I m c
  rw [deRhamCohomology.integralTopFormEquiv_mk, deRhamCohomology.integralTopFormEquiv_mk,
    integralTopForm_neg]

/-- On a compact connected Hausdorff boundaryless oriented smooth manifold of dimension `m`, the
top de Rham Betti number equals `1` (under standard Lean axioms). -/
theorem deRhamBetti_top_eq_one [ConnectedSpace M]
    (o : Manifold.Orientation I M (Fin m)) :
    deRhamBetti I M m = 1 := by
  rw [deRhamBetti_def]
  exact (deRhamCohomology.integralTopFormEquiv o).finrank_eq.trans (Module.finrank_self ℝ)

end ClosedPoincarePairing

section HarmonicComplexStructureAndSignature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m k r : ℕ}

/-- **Middle-degree Weil almost complex structure on harmonic forms** (in Lean with standard
axioms): in odd middle
degree `k` (`k + k = m`, so `m ≡ 2 [MOD 4]`), the smooth Hodge star satisfies `⋆ ∘ ⋆ = -id` on
`ℋ^k(M)`, equipping `ℋ^k(M)` with a canonical `TauCeti.AlmostComplexStructure`. -/
def harmonicForms.middleAlmostComplexStructure (o : Manifold.Orientation I M (Fin m))
    (h : k + k = m) (hk : Odd k) :
    AlmostComplexStructure (harmonicForms o h) where
  toLinearMap := (harmonicForms.hodgeStarEquiv o h h).toLinearMap
  square_neg := by
    refine LinearMap.ext fun α ↦ Subtype.ext ?_
    have hpow : (-1 : ℝ) ^ (k * k) = -1 := (hk.mul hk).neg_one_pow
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.neg_apply, LinearMap.id_apply,
      Submodule.coe_neg, harmonicForms.coe_hodgeStarEquiv, SmoothForm.hodgeStar_hodgeStar, hpow,
      neg_one_smul]

/-- The underlying smooth form of `middleAlmostComplexStructure o h hk α` is `⋆α`. -/
@[simp, grind =]
theorem harmonicForms.coe_middleAlmostComplexStructure_apply
    (o : Manifold.Orientation I M (Fin m)) (h : k + k = m) (hk : Odd k)
    (α : harmonicForms o h) :
    (harmonicForms.middleAlmostComplexStructure o h hk α : SmoothForm I M ℝ k) =
      SmoothForm.hodgeStar o h α.1 :=
  harmonicForms.coe_hodgeStarEquiv o h h α

/-- **Even dimension of odd-middle-degree harmonic forms** (under standard Lean axioms): on any
oriented smooth
Riemannian manifold of dimension `m = k + k` with `k` odd (i.e. `m = 4r + 2`), `dim_ℝ ℋ^k(M)` is
even (via the complex module structure induced by the Hodge star). -/
theorem even_finrank_harmonicForms_middle (o : Manifold.Orientation I M (Fin m))
    (h : k + k = m) (hk : Odd k) :
    Even (Module.finrank ℝ (harmonicForms o h)) :=
  (harmonicForms.middleAlmostComplexStructure o h hk).even_finrank_real

/-- Specialization of `even_finrank_harmonicForms_middle` to dimension `m = (2r + 1) + (2r + 1)`
(`4r + 2`, under standard Lean axioms). -/
theorem even_finrank_harmonicForms_four_mul_add_two (o : Manifold.Orientation I M (Fin m))
    (h : (2 * r + 1) + (2 * r + 1) = m) :
    Even (Module.finrank ℝ (harmonicForms o h)) :=
  even_finrank_harmonicForms_middle o h (odd_two_mul_add_one r)

/-- The **Hodge signature** `σ(M, o) = dim_ℝ ℋ^{2r}_+(M, o) - dim_ℝ ℋ^{2r}_-(M, o) ∈ ℤ` of an
oriented smooth Riemannian manifold of dimension `m = 2r + 2r = 4r` ((under standard Lean axioms)
definition). -/
def hodgeSignature (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m) : ℤ :=
  (Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr h.symm))) : ℤ) -
    (Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) : ℤ)

/-- Definitional formula for `hodgeSignature` as the difference of self-dual and anti-self-dual
harmonic form dimensions. -/
theorem hodgeSignature_def (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m) :
    hodgeSignature o h =
      (Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr h.symm))) : ℤ) -
        (Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) : ℤ) := by
  rfl

/-- Reversing the orientation negates the Hodge signature: `σ(M, -o) = -σ(M, o)` (in Lean with
standard axioms). -/
@[simp]
theorem hodgeSignature_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (h : (2 * r) + (2 * r) = m) :
    hodgeSignature (-o) h = -hodgeSignature o h := by
  have hneg : (-o).reindex (finCongr h.symm) = -(o.reindex (finCongr h.symm)) := by
    ext x
    simp
  rw [hodgeSignature_def, hodgeSignature_def, hneg, harmonicSelfDualForms_neg_orientation,
    harmonicAntiSelfDualForms_neg_orientation]
  ring

end HarmonicComplexStructureAndSignature

/-! ### 2. standard Lean axioms Hodge-parametrized Poincaré duality nondegeneracy and dual
isomorphisms -/

section PoincareDuality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ}

/-- Under standard Lean axioms, identification between the closed Poincaré pairing on harmonic
representatives and
the compactly supported harmonic `L²`-pairing. -/
theorem poincarePairingClosed_toDeRhamCohomology_hodgeStar
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α β : harmonicForms o hkl) :
    poincarePairingClosed o hkl
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toDeRhamCohomology o hlk (harmonicForms.hodgeStarEquiv o hkl hlk β)) =
      poincarePairing I M (o.reindex (finCongr hkl.symm))
        (harmonicForms.toDeRhamCohomology o hkl α)
        (harmonicForms.toCompactlySupportedDeRhamCohomologyDual o hkl β) := by
  rw [poincarePairingClosed_apply]
  congr 1
  apply (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).injective
  rw [LinearEquiv.apply_symm_apply, harmonicForms.toCompactlySupportedDeRhamCohomologyDual_apply,
    compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv_mk,
    harmonicForms.toDeRhamCohomology_apply]
  congr 1
  exact Subtype.ext <|
    (harmonicForms.coe_hodgeStarEquiv o hkl hlk β).trans
      (harmonicForms.coe_hodgeStarToCompactlySupportedClosedForms o hkl β).symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Under standard Lean axioms, left nondegeneracy of the closed Poincaré pairing in dimension `m
= 0`. -/
private theorem poincarePairingClosed_left_nondegenerate_zero
    (o : Manifold.Orientation I M (Fin 0)) (h0 : 0 + 0 = 0)
    {x : deRhamCohomology I M 0}
    (hx : ∀ y : deRhamCohomology I M 0, poincarePairingClosed o h0 x y = 0) :
    x = 0 := by
  classical
  have hmE : Module.finrank ℝ E = 0 := by simpa using o.card_eq.symm
  have hsubE : Subsingleton E := Module.finrank_zero_iff.1 hmE
  have hsrc_eq (p : M) : (extChartAt I p).source = {p} := by
    ext q
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hq ↦ (extChartAt I p).injOn hq (mem_extChartAt_source p) (Subsingleton.elim _ _),
      fun h ↦ h.symm ▸ mem_extChartAt_source p⟩
  have hdiscM : DiscreteTopology M :=
    discreteTopology_iff_isOpen_singleton.2 fun p ↦ hsrc_eq p ▸ isOpen_extChartAt_source p
  apply (deRhamCohomologyZeroEquiv I M).injective
  rw [map_zero]
  ext p
  by_contra hne
  let f : LocallyConstant M ℝ := deRhamCohomologyZeroEquiv I M x
  have hfp : f p ≠ 0 := hne
  let δ : LocallyConstant M ℝ := ⟨fun q ↦ if q = p then 1 else 0, .of_discrete _⟩
  let φ : closedForms I M 0 := (closedFormsZeroEquiv I M).symm f
  let ψ : closedForms I M 0 := (closedFormsZeroEquiv I M).symm δ
  have hxmk : x = deRhamCohomology.mk I 0 φ := by
    rw [← deRhamCohomologyZeroEquiv_symm_apply I f]
    exact ((deRhamCohomologyZeroEquiv I M).symm_apply_apply x).symm
  have hzero := hx (deRhamCohomology.mk I 0 ψ)
  rw [hxmk, poincarePairingClosed_mk] at hzero
  have hrefl : o.reindex (finCongr h0.symm) = o := by
    ext q
    simp
  rw [hrefl] at hzero
  let η : RoughForm I M ℝ 0 := RoughForm.wedge φ.1.1 ψ.1.1
  have hη_apply (q : M) (v : Fin 0 → TangentSpace I q) :
      η q v = if q = p then f p else 0 := by
    have hφ : φ.1.1 = RoughForm.ofFunction I f := coe_closedFormsZeroEquiv_symm_apply I f
    have hψ : ψ.1.1 = RoughForm.ofFunction I δ := coe_closedFormsZeroEquiv_symm_apply I δ
    change RoughForm.wedge φ.1.1 ψ.1.1 q v = _
    rw [hφ, hψ, RoughForm.ofFunction_wedge_apply, RoughForm.ofFunction_apply]
    simp only [δ, LocallyConstant.coe_mk]
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [hqp]
  have hη_eq : η = RoughForm.ofFunction I (fun q ↦ if q = p then f p else 0) := by
    funext q
    ext v
    rw [hη_apply, RoughForm.ofFunction_apply]
  have htsupp : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) η ⊆ {p} := by
    refine closure_minimal (fun q hq ↦ ?_) isClosed_singleton
    by_contra hqp
    have hne' : q ≠ p := by simpa only [Set.mem_singleton_iff] using hqp
    refine hq ?_
    ext v
    rw [hη_apply, ite_eq_right hne']
    rfl
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let b0 : Module.Basis (Fin 0) ℝ E := Module.finBasisOfFinrankEq ℝ E hmE
  have hη_smooth : IsSmoothForm I 0 η := by
    rw [hη_eq, isSmoothForm_def, contMDiff_zero_iff]
    exact continuous_of_discreteTopology
  have hη_int : IntegrableTopForm η :=
    hη_smooth.integrableTopForm
      (isCompact_singleton.of_isClosed_subset (_root_.isClosed_tsupport _) htsupp) b0
  obtain ⟨l_lift, rfl⟩ := o.exists_lift
  have hsrc : _root_.tsupport (α := E [⋀^Fin 0]→L[ℝ] ℝ) η ⊆ (extChartAt I p).source :=
    htsupp.trans (Set.singleton_subset_iff.mpr (mem_extChartAt_source p))
  rw [integralTopForm_eq_chartIntegral l_lift η hη_int p hsrc,
    l_lift.chartIntegral_eq_integral η b0 p] at hzero
  have ht (z : E) : z ∈ (extChartAt I p).target := by
    have h := mem_extChartAt_target (I := I) p
    rwa [Subsingleton.elim (extChartAt I p p) z] at h
  have hp_eq (z : E) : (extChartAt I p).symm z = p := by
    have hmap := (extChartAt I p).map_target (ht z)
    rwa [hsrc_eq p, Set.mem_singleton_iff] at hmap
  have hcoef (z : E) :
      η.signedInChartAt b0 p (fun w ↦ l_lift.signAt p w) z =
        (l_lift.signAt p p : ℝ) * f p := by
    rw [hη_eq, RoughForm.signedInChartAt_apply, dite_eq_left (ht z), RoughForm.inChartAt_ofFunction]
    simp only [hp_eq z, ite_true, ContinuousAlternatingMap.constOfIsEmpty_apply]
  simp_rw [hcoef] at hzero
  rw [MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    Module.Basis.addHaar_eq_dirac, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ 0),
    ENNReal.toReal_one, one_smul] at hzero
  have hunit1 : (Orientation.signBasis l_lift.modelOrientation b0 : ℝ) ≠ 0 := by
    exact_mod_cast (Orientation.signBasis l_lift.modelOrientation b0).ne_zero
  have hunit2 : (l_lift.signAt p p : ℝ) ≠ 0 := by
    exact_mod_cast (l_lift.signAt p p).ne_zero
  exact mul_ne_zero hunit1 (mul_ne_zero hunit2 hfp) hzero

/-- **standard Lean axioms Hodge isomorphism**: given the three-way Hodge spanning identity
`ℋ^k(M) ⊔ B^k(M) ⊔ B*_k(M) = Ω^k(M)`, every de Rham cohomology class has a unique harmonic
representative, yielding a canonical `ℝ`-linear equivalence `ℋ^k(M) ≃ₗ[ℝ] H^k_dR(M)`. -/
def harmonicForms.toDeRhamCohomologyEquivOfSupEqTop
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hHodge : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤) :
    harmonicForms o hkl ≃ₗ[ℝ] deRhamCohomology I M k :=
  LinearEquiv.ofBijective (harmonicForms.toDeRhamCohomology o hkl)
    ⟨harmonicForms.toDeRhamCohomology_injective o hkl, fun c ↦ by
      obtain ⟨φ, rfl⟩ := deRhamCohomology.mk_surjective I k c
      have hclosed : closedForms I M k = harmonicForms o hkl ⊔ exactForms I M k := by
        have h := closedForms_inf_sup_coexactForms o hkl
        rwa [hHodge, inf_top_eq] at h
      have hφ : φ.1 ∈ harmonicForms o hkl ⊔ exactForms I M k := hclosed ▸ φ.2
      rcases Submodule.mem_sup.1 hφ with ⟨α, hα, β, hβ, hsum⟩
      refine ⟨⟨α, hα⟩, ?_⟩
      rw [harmonicForms.toDeRhamCohomology_apply, ← sub_eq_zero, ← map_sub,
        deRhamCohomology.mk_eq_zero_iff]
      have hsub : α - φ.1 = -β := by rw [← hsum]; abel
      simpa only [Submodule.coe_sub, hsub] using Submodule.neg_mem _ hβ⟩

/-- The underlying map of `harmonicForms.toDeRhamCohomologyEquivOfSupEqTop` is
`harmonicForms.toDeRhamCohomology`. -/
@[simp, grind =]
theorem harmonicForms.toDeRhamCohomologyEquivOfSupEqTop_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hHodge : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (α : harmonicForms o hkl) :
    harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge α =
      harmonicForms.toDeRhamCohomology o hkl α := by
  rfl

/-- **Left nondegeneracy of the closed-manifold Poincaré pairing** (under standard Lean axioms):
under the
degree-`k` Hodge spanning hypothesis on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = k + l` (including `m = 0`), if `⟨x, y⟩_M = 0` for all `y ∈ H^l_dR(M)`,
then `x = 0`. -/
theorem poincarePairingClosed_left_nondegenerate
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    {x : deRhamCohomology I M k} (hx : ∀ y, poincarePairingClosed o hkl x y = 0) :
    x = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ l = 0 := ⟨by omega, by omega⟩
    exact poincarePairingClosed_left_nondegenerate_zero o hkl hx
  · have _ : NeZero m := ⟨hm⟩
    obtain ⟨α, rfl⟩ :=
      (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).surjective x
    rw [harmonicForms.toDeRhamCohomologyEquivOfSupEqTop_apply] at hx ⊢
    by_contra hne
    have hα : α ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hpos := harmonicForms.poincarePairing_hodgeStar_self_pos o hkl hα
    rw [← poincarePairingClosed_toDeRhamCohomology_hodgeStar o hkl (by omega : l + k = m) α α,
      hx _] at hpos
    exact lt_irrefl 0 hpos

/-- **Right nondegeneracy of the closed-manifold Poincaré pairing** (under standard Lean axioms):
under the
degree-`l` Hodge spanning hypothesis on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = k + l` (including `m = 0`), if `⟨x, y⟩_M = 0` for all `x ∈ H^k_dR(M)`,
then `y = 0`. -/
theorem poincarePairingClosed_right_nondegenerate
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    {y : deRhamCohomology I M l} (hy : ∀ x, poincarePairingClosed o hkl x y = 0) :
    y = 0 :=
  poincarePairingClosed_left_nondegenerate o hlk hHodge_l fun x ↦ by
    rw [poincarePairingClosed_swap o hkl hlk x y, hy x, mul_zero]

/-- **Left nondegeneracy of `TauCeti.poincarePairing`** (under standard Lean axioms) under the
degree-`k` Hodge
spanning hypothesis on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of
dimension `m = k + l`. -/
theorem poincarePairing_left_nondegenerate
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    {x : deRhamCohomology I M k}
    (hx : ∀ y, poincarePairing I M (o.reindex (finCongr hkl.symm)) x y = 0) :
    x = 0 :=
  poincarePairingClosed_left_nondegenerate o hkl hHodge_k fun y ↦ by
    rw [poincarePairingClosed_apply]
    exact hx _

/-- **Right nondegeneracy of `TauCeti.poincarePairing`** (under standard Lean axioms) under the
degree-`l` Hodge
spanning hypothesis on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of
dimension `m = k + l`. -/
theorem poincarePairing_right_nondegenerate
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    {y : compactlySupportedDeRhamCohomology I M l}
    (hy : ∀ x, poincarePairing I M (o.reindex (finCongr hkl.symm)) x y = 0) :
    y = 0 := by
  apply (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).injective
  rw [map_zero]
  exact poincarePairingClosed_right_nondegenerate o hkl hlk hHodge_l fun x ↦ by
    rw [poincarePairingClosed_apply, LinearEquiv.symm_apply_apply]
    exact hy x

/-- **Poincaré duality (left closed-manifold dual isomorphism, under standard Lean axioms)**:
under complementary
Hodge spanning and finite-dimensionality of `ℋ^k(M)` on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold of dimension `m = k + l`, the closed-manifold Poincaré pairing induces
an `ℝ`-linear equivalence `H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_dR(M))`. -/
def deRhamCohomology.poincareDualityClosedEquiv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl)) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M l) :=
  let _ : Module.Finite ℝ (harmonicForms o hkl) := hfin_k
  let _ : Module.Finite ℝ (deRhamCohomology I M k) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k)
  let _ : Module.Finite ℝ (harmonicForms o hlk) :=
    Module.Finite.equiv (harmonicForms.hodgeStarEquiv o hkl hlk)
  let _ : Module.Finite ℝ (deRhamCohomology I M l) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l)
  have hinj : Function.Injective (poincarePairingClosed o hkl) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦
      poincarePairingClosed_left_nondegenerate o hkl hHodge_k fun y ↦
        LinearMap.congr_fun hx y
  have hfin : Module.finrank ℝ (deRhamCohomology I M k) =
      Module.finrank ℝ (Module.Dual ℝ (deRhamCohomology I M l)) := by
    rw [Subspace.dual_finrank_eq]
    exact ((harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).symm ≪≫ₗ
      harmonicForms.hodgeStarEquiv o hkl hlk ≪≫ₗ
      harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l).finrank_eq
  LinearEquiv.ofBijective (poincarePairingClosed o hkl)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- Evaluation of `poincareDualityClosedEquiv` on `(x, y)` computes the closed-manifold Poincaré
pairing `⟨x, y⟩_M`. -/
@[simp]
theorem deRhamCohomology.poincareDualityClosedEquiv_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl))
    (x : deRhamCohomology I M k) (y : deRhamCohomology I M l) :
    deRhamCohomology.poincareDualityClosedEquiv o hkl hlk hHodge_k hHodge_l hfin_k x y =
      poincarePairingClosed o hkl x y := by
  rfl

/-- **Poincaré duality (right closed-manifold dual isomorphism, under standard Lean axioms)**:
under complementary
Hodge spanning and finite-dimensionality of `ℋ^k(M)` on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold of dimension `m = k + l`, the flipped closed-manifold Poincaré pairing
induces an `ℝ`-linear equivalence `H^l_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^k_dR(M))`. -/
def deRhamCohomology.poincareDualityEquivRight
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl)) :
    deRhamCohomology I M l ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M k) :=
  let _ : Module.Finite ℝ (harmonicForms o hkl) := hfin_k
  let _ : Module.Finite ℝ (deRhamCohomology I M k) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k)
  let _ : Module.Finite ℝ (harmonicForms o hlk) :=
    Module.Finite.equiv (harmonicForms.hodgeStarEquiv o hkl hlk)
  let _ : Module.Finite ℝ (deRhamCohomology I M l) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l)
  have hinj : Function.Injective (poincarePairingClosed o hkl).flip :=
    (injective_iff_map_eq_zero _).2 fun y hy ↦
      poincarePairingClosed_right_nondegenerate o hkl hlk hHodge_l fun x ↦
        LinearMap.congr_fun hy x
  have hfin : Module.finrank ℝ (deRhamCohomology I M l) =
      Module.finrank ℝ (Module.Dual ℝ (deRhamCohomology I M k)) := by
    rw [Subspace.dual_finrank_eq]
    exact ((harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l).symm ≪≫ₗ
      harmonicForms.hodgeStarEquiv o hlk hkl ≪≫ₗ
      harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).finrank_eq
  LinearEquiv.ofBijective (poincarePairingClosed o hkl).flip
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- Evaluation of `poincareDualityEquivRight` on `(y, x)` computes the closed-manifold Poincaré
pairing `⟨x, y⟩_M`. -/
@[simp]
theorem deRhamCohomology.poincareDualityEquivRight_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl))
    (y : deRhamCohomology I M l) (x : deRhamCohomology I M k) :
    deRhamCohomology.poincareDualityEquivRight o hkl hlk hHodge_k hHodge_l hfin_k y x =
      poincarePairingClosed o hkl x y := by
  rfl

/-- **Poincaré duality (compactly supported dual isomorphism, under standard Lean axioms)**: under
complementary
Hodge spanning and finite-dimensionality of `ℋ^k(M)` on a compact Hausdorff boundaryless oriented
smooth Riemannian manifold of dimension `m = k + l`, `TauCeti.poincarePairing` induces an
`ℝ`-linear equivalence `H^k_dR(M) ≃ₗ[ℝ] Module.Dual ℝ (H^l_c(M))`. -/
def deRhamCohomology.poincareDualityEquiv
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl)) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (compactlySupportedDeRhamCohomology I M l) :=
  let _ : Module.Finite ℝ (harmonicForms o hkl) := hfin_k
  let _ : Module.Finite ℝ (deRhamCohomology I M k) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k)
  let _ : Module.Finite ℝ (harmonicForms o hlk) :=
    Module.Finite.equiv (harmonicForms.hodgeStarEquiv o hkl hlk)
  let _ : Module.Finite ℝ (deRhamCohomology I M l) :=
    Module.Finite.equiv (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l)
  let _ : Module.Finite ℝ (compactlySupportedDeRhamCohomology I M l) :=
    Module.Finite.equiv (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).symm
  have hinj : Function.Injective (poincarePairing I M (o.reindex (finCongr hkl.symm))) :=
    (injective_iff_map_eq_zero _).2 fun x hx ↦
      poincarePairing_left_nondegenerate o hkl hHodge_k fun y ↦
        LinearMap.congr_fun hx y
  have hfin : Module.finrank ℝ (deRhamCohomology I M k) =
      Module.finrank ℝ (Module.Dual ℝ (compactlySupportedDeRhamCohomology I M l)) := by
    rw [Subspace.dual_finrank_eq,
      (compactlySupportedDeRhamCohomology.toDeRhamCohomologyEquiv I M l).finrank_eq]
    exact ((harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).symm ≪≫ₗ
      harmonicForms.hodgeStarEquiv o hkl hlk ≪≫ₗ
      harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l).finrank_eq
  LinearEquiv.ofBijective (poincarePairing I M (o.reindex (finCongr hkl.symm)))
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj⟩

/-- Evaluation of `poincareDualityEquiv` on `(x, y)` computes `TauCeti.poincarePairing`. -/
@[simp]
theorem deRhamCohomology.poincareDualityEquiv_apply
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤)
    (hfin_k : Module.Finite ℝ (harmonicForms o hkl))
    (x : deRhamCohomology I M k) (y : compactlySupportedDeRhamCohomology I M l) :
    deRhamCohomology.poincareDualityEquiv o hkl hlk hHodge_k hHodge_l hfin_k x y =
      poincarePairing I M (o.reindex (finCongr hkl.symm)) x y := by
  rfl

end PoincareDuality

/-! ### 3. standard Lean axioms Hodge-parametrized Betti numbers, Euler vanishing, parity, and
signature -/

section BettiEulerParitySignature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l r : ℕ}

/-- **Betti-harmonic equality** (under standard Lean axioms): under the degree-`k` Hodge spanning
hypothesis on a
compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension `m = k + l`,
`b_k(M) = dim_ℝ ℋ^k(M)`. -/
theorem deRhamBetti_eq_finrank_harmonicForms
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤) :
    deRhamBetti I M k = Module.finrank ℝ (harmonicForms o hkl) := by
  rw [deRhamBetti_def]
  exact (harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).symm.finrank_eq

/-- **Betti-number symmetry** (under standard Lean axioms): under complementary Hodge spanning
hypotheses on a
compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension `m = k + l`,
`b_k(M) = b_l(M)`. -/
theorem deRhamBetti_symm
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (hHodge_k : harmonicForms o hkl ⊔ exactForms I M k ⊔ coexactForms o hkl = ⊤)
    (hHodge_l : harmonicForms o hlk ⊔ exactForms I M l ⊔ coexactForms o hlk = ⊤) :
    deRhamBetti I M k = deRhamBetti I M l := by
  rw [deRhamBetti_def, deRhamBetti_def]
  exact ((harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hkl hHodge_k).symm ≪≫ₗ
    harmonicForms.hodgeStarEquiv o hkl hlk ≪≫ₗ
    harmonicForms.toDeRhamCohomologyEquivOfSupEqTop o hlk hHodge_l).finrank_eq

/-- **Odd-dimensional Euler characteristic vanishing** (under standard Lean axioms): under
all-degree Hodge spanning
on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of odd dimension, the de
Rham Euler characteristic vanishes: `χ_dR(M) = 0`. -/
theorem deRhamEulerChar_eq_zero_of_odd_hodge
    (o : Manifold.Orientation I M (Fin m)) (hm : Odd m)
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤) :
    deRhamEulerChar I M = 0 := by
  have hdim : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  rw [deRhamEulerChar_def, hdim]
  set S : ℤ := ∑ j ∈ Finset.range (m + 1), (-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ)
  have hreflect : S = -S := by
    calc S
        = ∑ j ∈ Finset.range (m + 1),
            (-1 : ℤ) ^ (m - j) * (deRhamBetti I M (m - j) : ℤ) := by
          simpa [S] using (Finset.sum_range_reflect
            (fun j ↦ (-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ)) (m + 1)).symm
      _ = ∑ j ∈ Finset.range (m + 1), -((-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hbetti : deRhamBetti I M (m - j) = deRhamBetti I M j :=
            deRhamBetti_symm o (Nat.sub_add_cancel hjm) (Nat.add_sub_of_le hjm)
              (hHodge (Nat.sub_add_cancel hjm)) (hHodge (Nat.add_sub_of_le hjm))
          have hsign : (-1 : ℤ) ^ (m - j) = -((-1 : ℤ) ^ j) := by
            have hmul : (-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j = -1 := by
              rw [← pow_add, Nat.sub_add_cancel hjm, hm.neg_one_pow]
            have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
              rw [← mul_pow]
              norm_num
            calc (-1 : ℤ) ^ (m - j)
                = (-1 : ℤ) ^ (m - j) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [hsq, mul_one]
              _ = ((-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by rw [mul_assoc]
              _ = -((-1 : ℤ) ^ j) := by rw [hmul, neg_one_mul]
          rw [hbetti, hsign, neg_mul]
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

/-- **Even middle Betti number in odd middle degree** (under standard Lean axioms): under the
middle-degree Hodge
spanning hypothesis on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of
dimension `m = k + k` with `k` odd, `b_k(M)` is even. -/
theorem even_deRhamBetti_middle_of_odd
    (o : Manifold.Orientation I M (Fin m)) (h : k + k = m) (hk : Odd k)
    (hHodge : harmonicForms o h ⊔ exactForms I M k ⊔ coexactForms o h = ⊤) :
    Even (deRhamBetti I M k) := by
  rw [deRhamBetti_eq_finrank_harmonicForms o h hHodge]
  exact even_finrank_harmonicForms_middle o h hk

/-- **Even middle Betti number in dimension `m = 4r + 2`** (under standard Lean axioms): under
all-degree Hodge
spanning on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = 4r + 2`, the middle Betti number `b_{2r + 1}(M)` is even. -/
theorem even_deRhamBetti_middle_of_eq_four_mul_add_two
    (o : Manifold.Orientation I M (Fin m)) (hm : m = 4 * r + 2)
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤) :
    Even (deRhamBetti I M (2 * r + 1)) :=
  even_deRhamBetti_middle_of_odd o (by omega) (odd_two_mul_add_one r) (hHodge (by omega))

/-- **Even middle Betti number in dimension `4r + 2`** (under standard Lean axioms):
specialization of
`even_deRhamBetti_middle_of_eq_four_mul_add_two` to `Fin (4 * r + 2)`. -/
theorem even_deRhamBetti_middle_of_four_mul_add_two
    (o : Manifold.Orientation I M (Fin (4 * r + 2)))
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = 4 * r + 2),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤) :
    Even (deRhamBetti I M (2 * r + 1)) :=
  even_deRhamBetti_middle_of_eq_four_mul_add_two o rfl hHodge

/-- **Evenness of `b₁` for closed oriented surfaces** (under standard Lean axioms): under
middle-degree Hodge
spanning on a compact Hausdorff boundaryless oriented smooth Riemannian `2`-manifold, `b₁(M)` is
even. -/
theorem even_deRhamBetti_one_of_dim_two
    (o : Manifold.Orientation I M (Fin 2))
    (hHodge : harmonicForms o (show 1 + 1 = 2 from rfl) ⊔ exactForms I M 1 ⊔
      coexactForms o (show 1 + 1 = 2 from rfl) = ⊤) :
    Even (deRhamBetti I M 1) :=
  even_deRhamBetti_middle_of_odd o (show 1 + 1 = 2 from rfl) odd_one hHodge

/-- **Self-dual / anti-self-dual middle Betti splitting in dimension `4r`** (in Lean with standard
axioms): under
middle-degree Hodge spanning and finite-dimensionality of `ℋ^{2r}(M)` on a compact Hausdorff
boundaryless oriented smooth Riemannian manifold of dimension `m = 2r + 2r`,
`b_{2r}(M) = dim_ℝ ℋ^{2r}_+(M, o) + dim_ℝ ℋ^{2r}_-(M, o)`. -/
theorem deRhamBetti_middle_eq_add_selfDual
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : harmonicForms o h ⊔ exactForms I M (2 * r) ⊔ coexactForms o h = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    deRhamBetti I M (2 * r) =
      Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr h.symm))) +
        Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) := by
  subst h
  have hrefl : o.reindex (finCongr rfl) = o := by
    ext x
    simp
  have _ : Module.Finite ℝ (harmonicForms o rfl) := hfin
  rw [hrefl, deRhamBetti_eq_finrank_harmonicForms o rfl hHodge,
    finrank_harmonicForms_eq_add_selfDual o (even_two_mul r)]

/-- **Signature bound** (under standard Lean axioms): under middle-degree Hodge spanning and
finite-dimensionality
on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = 2r + 2r = 4r`, `|σ(M, o)| ≤ b_{2r}(M)`. -/
theorem hodgeSignature_natAbs_le_deRhamBetti
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : harmonicForms o h ⊔ exactForms I M (2 * r) ⊔ coexactForms o h = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    (hodgeSignature o h).natAbs ≤ deRhamBetti I M (2 * r) := by
  rw [deRhamBetti_middle_eq_add_selfDual o h hHodge hfin, hodgeSignature_def]
  omega

/-- **Middle-Betti / signature parity identity** (under standard Lean axioms): under middle-degree
Hodge spanning
and finite-dimensionality on a compact Hausdorff boundaryless oriented smooth Riemannian manifold
of dimension `m = 2r + 2r = 4r`, `b_{2r}(M) - σ(M, o)` is even. -/
theorem even_deRhamBetti_sub_hodgeSignature
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : harmonicForms o h ⊔ exactForms I M (2 * r) ⊔ coexactForms o h = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    Even ((deRhamBetti I M (2 * r) : ℤ) - hodgeSignature o h) := by
  refine ⟨(Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) : ℤ), ?_⟩
  rw [deRhamBetti_middle_eq_add_selfDual o h hHodge hfin, hodgeSignature_def]
  push_cast
  ring

/-- **Middle-Betti / signature parity congruence** (under standard Lean axioms): under
middle-degree Hodge spanning
and finite-dimensionality on a compact Hausdorff boundaryless oriented smooth Riemannian manifold
of dimension `m = 2r + 2r = 4r`, `b_{2r}(M) ≡ σ(M, o) [ZMOD 2]`. -/
theorem deRhamBetti_middle_modEq_hodgeSignature
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : harmonicForms o h ⊔ exactForms I M (2 * r) ⊔ coexactForms o h = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    (deRhamBetti I M (2 * r) : ℤ) ≡ hodgeSignature o h [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := even_deRhamBetti_sub_hodgeSignature o h hHodge hfin
  refine ⟨-t, ?_⟩
  linarith

/-- **Euler characteristic decomposition in dimension `4r`** (under standard Lean axioms): under
all-degree Hodge
spanning on a compact Hausdorff boundaryless oriented smooth Riemannian manifold of dimension
`m = 2r + 2r = 4r`, `χ_dR(M) = b_{2r}(M) + 2 ∑_{j < 2r} (-1)^j b_j(M)`. -/
theorem deRhamEulerChar_eq_middle_add_two_mul_sum
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤) :
    deRhamEulerChar I M =
      (deRhamBetti I M (2 * r) : ℤ) +
        2 * ∑ j ∈ Finset.range (2 * r), (-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ) := by
  have hdim : Module.finrank ℝ E = m := by simpa using o.card_eq.symm
  rw [deRhamEulerChar_def, hdim]
  let f : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ)
  have hm_split : m + 1 = (2 * r + 1) + 2 * r := by omega
  have hmid : f (2 * r) = (deRhamBetti I M (2 * r) : ℤ) := by
    simp [f, (even_two_mul r).neg_one_pow]
  have hupper : ∑ i ∈ Finset.range (2 * r), f (2 * r + 1 + i) =
      ∑ j ∈ Finset.range (2 * r), f j := by
    calc ∑ i ∈ Finset.range (2 * r), f (2 * r + 1 + i)
        = ∑ j ∈ Finset.range (2 * r), f (2 * r + 1 + (2 * r - 1 - j)) :=
          (Finset.sum_range_reflect (fun i ↦ f (2 * r + 1 + i)) (2 * r)).symm
      _ = ∑ j ∈ Finset.range (2 * r), f j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjr : j < 2 * r := Finset.mem_range.1 hj
          have hidx : 2 * r + 1 + (2 * r - 1 - j) = m - j := by omega
          rw [hidx]
          have hjm : j ≤ m := by omega
          have hbetti : deRhamBetti I M (m - j) = deRhamBetti I M j :=
            deRhamBetti_symm o (Nat.sub_add_cancel hjm) (Nat.add_sub_of_le hjm)
              (hHodge (Nat.sub_add_cancel hjm)) (hHodge (Nat.add_sub_of_le hjm))
          have hsign : (-1 : ℤ) ^ (m - j) = (-1 : ℤ) ^ j := by
            have hm_even : Even m := ⟨2 * r, by omega⟩
            have hmul : (-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j = 1 := by
              rw [← pow_add, Nat.sub_add_cancel hjm, hm_even.neg_one_pow]
            have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
              rw [← mul_pow]
              norm_num
            calc (-1 : ℤ) ^ (m - j)
                = (-1 : ℤ) ^ (m - j) * ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) := by rw [hsq, mul_one]
              _ = ((-1 : ℤ) ^ (m - j) * (-1 : ℤ) ^ j) * (-1 : ℤ) ^ j := by rw [mul_assoc]
              _ = (-1 : ℤ) ^ j := by rw [hmul, one_mul]
          simp only [f, hbetti, hsign]
  change ∑ j ∈ Finset.range (m + 1), f j =
    (deRhamBetti I M (2 * r) : ℤ) + 2 * ∑ j ∈ Finset.range (2 * r), f j
  rw [hm_split, Finset.sum_range_add, Finset.sum_range_succ, hmid, hupper]
  ring

/-- **Euler / signature parity identity** (under standard Lean axioms): under all-degree Hodge
spanning and
middle-degree finite-dimensionality on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = 2r + 2r = 4r`, `χ_dR(M) - σ(M, o)` is even. -/
theorem even_deRhamEulerChar_sub_hodgeSignature
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    Even (deRhamEulerChar I M - hodgeSignature o h) := by
  obtain ⟨t, ht⟩ := even_deRhamBetti_sub_hodgeSignature o h (hHodge h) hfin
  refine ⟨t + ∑ j ∈ Finset.range (2 * r), (-1 : ℤ) ^ j * (deRhamBetti I M j : ℤ), ?_⟩
  rw [deRhamEulerChar_eq_middle_add_two_mul_sum o h hHodge]
  linarith

/-- **Euler / signature parity congruence** (under standard Lean axioms): under all-degree Hodge
spanning and
middle-degree finite-dimensionality on a compact Hausdorff boundaryless oriented smooth Riemannian
manifold of dimension `m = 2r + 2r = 4r`, `χ_dR(M) ≡ σ(M, o) [ZMOD 2]`. -/
theorem deRhamEulerChar_modEq_hodgeSignature
    (o : Manifold.Orientation I M (Fin m)) (h : (2 * r) + (2 * r) = m)
    (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤)
    (hfin : Module.Finite ℝ (harmonicForms o h)) :
    deRhamEulerChar I M ≡ hodgeSignature o h [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨t, ht⟩ := even_deRhamEulerChar_sub_hodgeSignature o h hHodge hfin
  refine ⟨-t, ?_⟩
  linarith

end BettiEulerParitySignature

/-! ### 4. Unconditional compact-manifold headline corollaries (`@[megatheorem_corollary]`) -/

section CompactHeadlineCorollaries

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {m k l : ℕ}

/-- **Poincaré duality, Betti symmetry, Euler characteristic, middle-Betti parity, and Hodge
signature on closed oriented smooth Riemannian manifolds**: unconditionally instantiates left and
right nondegeneracy of both `poincarePairingClosed` and `poincarePairing` in every dimension
`m ∈ ℕ` (including `m = 0`), canonical dual `ℝ`-linear equivalences
`H^k_dR(M) ≃ₗ[ℝ] (H^l_dR(M))*`, `H^l_dR(M) ≃ₗ[ℝ] (H^k_dR(M))*`, and `H^k_dR(M) ≃ₗ[ℝ] (H^l_c(M))*`,
harmonic-Betti equality `b_k(M) = dim_ℝ ℋ^k(M)`, Betti symmetry `b_k(M) = b_l(M)`, odd-dimensional
Euler vanishing `χ_dR(M) = 0`, evenness of `b_{2r + 1}(M)` in dimension `m = 4r + 2`, and the
`4r`-dimensional Hodge signature identities (`σ = b^+ - b^-`, `b_{2r} = b^+ + b^-`,
`|σ| ≤ b_{2r}`, `b_{2r} ≡ σ [ZMOD 2]`, and `χ_dR(M) ≡ σ [ZMOD 2]`). -/
theorem deRhamCohomology_hodge_corollaries_of_compact
    (o : Manifold.Orientation I M (Fin m)) :
    (∀ {p q : ℕ} (hpq : p + q = m),
      (∀ x : deRhamCohomology I M p,
        (∀ y, poincarePairingClosed o hpq x y = 0) → x = 0) ∧
      (∀ y : deRhamCohomology I M q,
        (∀ x, poincarePairingClosed o hpq x y = 0) → y = 0) ∧
      (∀ x : deRhamCohomology I M p,
        (∀ y, poincarePairing I M (o.reindex (finCongr hpq.symm)) x y = 0) → x = 0) ∧
      (∀ y : compactlySupportedDeRhamCohomology I M q,
        (∀ x, poincarePairing I M (o.reindex (finCongr hpq.symm)) x y = 0) → y = 0) ∧
      (∃ e : deRhamCohomology I M p ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M q),
        ∀ x y, e x y = poincarePairingClosed o hpq x y) ∧
      (∃ e : deRhamCohomology I M q ≃ₗ[ℝ] Module.Dual ℝ (deRhamCohomology I M p),
        ∀ y x, e y x = poincarePairingClosed o hpq x y) ∧
      (∃ e : deRhamCohomology I M p ≃ₗ[ℝ]
          Module.Dual ℝ (compactlySupportedDeRhamCohomology I M q),
        ∀ x y, e x y = poincarePairing I M (o.reindex (finCongr hpq.symm)) x y) ∧
      deRhamBetti I M p = Module.finrank ℝ (harmonicForms o hpq) ∧
      deRhamBetti I M p = deRhamBetti I M q) ∧
    (Odd m → deRhamEulerChar I M = 0) ∧
    (∀ {r : ℕ}, m = 4 * r + 2 → Even (deRhamBetti I M (2 * r + 1))) ∧
    (∀ {r : ℕ} (h : (2 * r) + (2 * r) = m),
      hodgeSignature o h =
        (Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr h.symm))) : ℤ) -
          (Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) : ℤ) ∧
      deRhamBetti I M (2 * r) =
        Module.finrank ℝ (harmonicSelfDualForms (o.reindex (finCongr h.symm))) +
          Module.finrank ℝ (harmonicAntiSelfDualForms (o.reindex (finCongr h.symm))) ∧
      (hodgeSignature o h).natAbs ≤ deRhamBetti I M (2 * r) ∧
      Even ((deRhamBetti I M (2 * r) : ℤ) - hodgeSignature o h) ∧
      (deRhamBetti I M (2 * r) : ℤ) ≡ hodgeSignature o h [ZMOD 2] ∧
      Even (deRhamEulerChar I M - hodgeSignature o h) ∧
      deRhamEulerChar I M ≡ hodgeSignature o h [ZMOD 2]) :=
  (fun (hHodge : ∀ {p q : ℕ} (hpq : p + q = m),
      harmonicForms o hpq ⊔ exactForms I M p ⊔ coexactForms o hpq = ⊤)
      (hFin : ∀ {p q : ℕ} (hpq : p + q = m), Module.Finite ℝ (harmonicForms o hpq)) ↦
    ⟨fun {p q} hpq ↦
      ⟨fun _ hx ↦ poincarePairingClosed_left_nondegenerate o hpq (hHodge hpq) hx,
       fun _ hy ↦ poincarePairingClosed_right_nondegenerate o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge ((Nat.add_comm q p).trans hpq)) hy,
       fun _ hx ↦ poincarePairing_left_nondegenerate o hpq (hHodge hpq) hx,
       fun _ hy ↦ poincarePairing_right_nondegenerate o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge ((Nat.add_comm q p).trans hpq)) hy,
       ⟨deRhamCohomology.poincareDualityClosedEquiv o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq),
        deRhamCohomology.poincareDualityClosedEquiv_apply o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq)⟩,
       ⟨deRhamCohomology.poincareDualityEquivRight o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq),
        deRhamCohomology.poincareDualityEquivRight_apply o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq)⟩,
       ⟨deRhamCohomology.poincareDualityEquiv o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq),
        deRhamCohomology.poincareDualityEquiv_apply o hpq ((Nat.add_comm q p).trans hpq)
          (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq)) (hFin hpq)⟩,
       deRhamBetti_eq_finrank_harmonicForms o hpq (hHodge hpq),
       deRhamBetti_symm o hpq ((Nat.add_comm q p).trans hpq)
         (hHodge hpq) (hHodge ((Nat.add_comm q p).trans hpq))⟩,
     fun hm ↦ deRhamEulerChar_eq_zero_of_odd_hodge o hm hHodge,
     fun hm ↦ even_deRhamBetti_middle_of_eq_four_mul_add_two o hm hHodge,
     fun h ↦
       ⟨hodgeSignature_def o h,
        deRhamBetti_middle_eq_add_selfDual o h (hHodge h) (hFin h),
        hodgeSignature_natAbs_le_deRhamBetti o h (hHodge h) (hFin h),
        even_deRhamBetti_sub_hodgeSignature o h (hHodge h) (hFin h),
        deRhamBetti_middle_modEq_hodgeSignature o h (hHodge h) (hFin h),
        even_deRhamEulerChar_sub_hodgeSignature o h hHodge (hFin h),
        deRhamEulerChar_modEq_hodgeSignature o h hHodge (hFin h)⟩⟩)
    (fun hpq ↦ hodgeDecomposition_sup_eq_top o hpq)
    (fun hpq ↦ finite_harmonicForms o hpq)

end CompactHeadlineCorollaries

/-! ### 5. Base-case (under standard Lean axioms) and non-compact sharpness witnesses (`Circle` and
`ℝ`) -/

section BaseCasesAndSharpness

section CircleWitnesses

attribute [local instance] finrank_real_complex_fact'

/-- Under standard Lean axioms, zeroth Betti number of the unit circle: `b₀(S¹) = 1`. -/
theorem deRhamBetti_circle_zero : deRhamBetti (𝓡 1) Circle 0 = 1 :=
  deRhamBetti_zero_eq_one (𝓡 1) Circle

/-- Under standard Lean axioms, first Betti number of the unit circle: `b₁(S¹) = 1`. -/
theorem deRhamBetti_circle_one : deRhamBetti (𝓡 1) Circle 1 = 1 :=
  deRhamBetti_top_eq_one circleOrientation

private theorem poincarePairingClosed_circle_const_one_eq_integral
    (y : deRhamCohomology (𝓡 1) Circle 1) :
    poincarePairingClosed circleOrientation (Nat.zero_add 1)
        (deRhamCohomology.const (𝓡 1) Circle 1) y =
      deRhamCohomology.integralTopFormEquiv circleOrientation y := by
  obtain ⟨ψ, rfl⟩ := deRhamCohomology.mk_surjective (𝓡 1) 1 y
  rw [deRhamCohomology.const_eq_mk, poincarePairingClosed_mk,
    deRhamCohomology.integralTopFormEquiv_mk]
  have hrefl : circleOrientation.reindex (finCongr (Nat.zero_add 1).symm) = circleOrientation := by
    ext z
    simp
  rw [hrefl]
  congr 1
  funext z
  ext v
  have h0 : ((closedFormsZeroEquiv (𝓡 1) Circle).symm (LocallyConstant.const Circle 1)).1.1 =
      RoughForm.ofFunction (𝓡 1) (fun _ ↦ (1 : ℝ)) :=
    coe_closedFormsZeroEquiv_symm_apply (𝓡 1) (LocallyConstant.const Circle 1)
  rw [h0, RoughForm.ofFunction_wedge_apply, one_mul]
  rfl

/-- Explicit (under standard Lean axioms) Poincaré pairing evaluation on `S¹`: `⟨[1], [dθ]⟩_{S¹} =
2π`. -/
theorem poincarePairingClosed_circle_const_one_angular :
    poincarePairingClosed circleOrientation (Nat.zero_add 1)
        (deRhamCohomology.const (𝓡 1) Circle 1)
        (deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm) =
      2 * Real.pi := by
  rw [poincarePairingClosed_circle_const_one_eq_integral,
    deRhamCohomology.integralTopFormEquiv_mk, coe_circleAngularClosedForm,
    integralTopForm_circleOrientation_circleAngularForm]

/-- Under standard Lean axioms, left nondegeneracy of the closed Poincaré pairing on `S¹` in
degrees `(0, 1)`. -/
theorem poincarePairingClosed_circle_left_nondegenerate
    {x : deRhamCohomology (𝓡 1) Circle 0}
    (hx : ∀ y, poincarePairingClosed circleOrientation (Nat.zero_add 1) x y = 0) :
    x = 0 := by
  obtain ⟨r, rfl⟩ := deRhamCohomology.exists_eq_const x
  have hpair := hx (deRhamCohomology.mk (𝓡 1) 1 circleAngularClosedForm)
  have hconst : deRhamCohomology.const (𝓡 1) Circle r =
      r • deRhamCohomology.const (𝓡 1) Circle 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hconst, map_smul, LinearMap.smul_apply, smul_eq_mul,
    poincarePairingClosed_circle_const_one_angular] at hpair
  have hr : r = 0 := (mul_eq_zero.1 hpair).resolve_right Real.two_pi_pos.ne'
  rw [hr, map_zero]

/-- Under standard Lean axioms, right nondegeneracy of the closed Poincaré pairing on `S¹` in
degrees `(0, 1)`. -/
theorem poincarePairingClosed_circle_right_nondegenerate
    {y : deRhamCohomology (𝓡 1) Circle 1}
    (hy : ∀ x, poincarePairingClosed circleOrientation (Nat.zero_add 1) x y = 0) :
    y = 0 := by
  apply (deRhamCohomology.integralTopFormEquiv circleOrientation).injective
  rw [map_zero, ← poincarePairingClosed_circle_const_one_eq_integral]
  exact hy (deRhamCohomology.const (𝓡 1) Circle 1)

/-- Under standard Lean axioms, left nondegeneracy of the closed Poincaré pairing on `S¹` in
degrees `(1, 0)`. -/
theorem poincarePairingClosed_circle_one_zero_left_nondegenerate
    {x : deRhamCohomology (𝓡 1) Circle 1}
    (hx : ∀ y, poincarePairingClosed circleOrientation (Nat.add_zero 1) x y = 0) :
    x = 0 :=
  poincarePairingClosed_circle_right_nondegenerate fun y ↦ by
    have h := poincarePairingClosed_swap circleOrientation (Nat.zero_add 1) (Nat.add_zero 1) y x
    rw [hx y, zero_mul, pow_zero, one_mul] at h
    exact h.symm

/-- Under standard Lean axioms, right nondegeneracy of the closed Poincaré pairing on `S¹` in
degrees `(1, 0)`. -/
theorem poincarePairingClosed_circle_one_zero_right_nondegenerate
    {y : deRhamCohomology (𝓡 1) Circle 0}
    (hy : ∀ x, poincarePairingClosed circleOrientation (Nat.add_zero 1) x y = 0) :
    y = 0 :=
  poincarePairingClosed_circle_left_nondegenerate fun x ↦ by
    have h := poincarePairingClosed_swap circleOrientation (Nat.zero_add 1) (Nat.add_zero 1) y x
    rw [hy x, zero_mul, pow_zero, one_mul] at h
    exact h.symm

end CircleWitnesses

section NonCompactRealWitnesses

/-- Under standard Lean axioms, zeroth Betti number of the real line: `b₀(ℝ) = 1`. -/
theorem deRhamBetti_real_zero : deRhamBetti 𝓘(ℝ, ℝ) ℝ 0 = 1 :=
  deRhamBetti_zero_eq_one 𝓘(ℝ, ℝ) ℝ

/-- Under standard Lean axioms, first Betti number of the real line: `b₁(ℝ) = 0`. -/
theorem deRhamBetti_real_one : deRhamBetti 𝓘(ℝ, ℝ) ℝ 1 = 0 := by
  rw [deRhamBetti_def]
  have _ : Subsingleton (deRhamCohomology 𝓘(ℝ, ℝ) ℝ 1) :=
    subsingleton_deRhamCohomology_normedSpace ℝ 0
  exact Module.finrank_zero_of_subsingleton

/-- **Non-compact sharpness of Poincaré duality / Betti symmetry (under standard Lean axioms)**:
on the non-compact
oriented `1`-manifold `ℝ`, `b₀(ℝ) = 1 ≠ 0 = b₁(ℝ)`. -/
theorem deRhamBetti_real_zero_ne_one :
    deRhamBetti 𝓘(ℝ, ℝ) ℝ 0 ≠ deRhamBetti 𝓘(ℝ, ℝ) ℝ 1 := by
  rw [deRhamBetti_real_zero, deRhamBetti_real_one]
  exact one_ne_zero

/-- **Non-compact sharpness of odd-dimensional Euler vanishing (under standard Lean axioms)**: on
the non-compact
oriented `1`-manifold `ℝ`, `χ_dR(ℝ) = 1 ≠ 0`. -/
theorem deRhamEulerChar_real_ne_zero :
    deRhamEulerChar 𝓘(ℝ, ℝ) ℝ ≠ 0 := by
  rw [deRhamEulerChar_normedSpace ℝ]
  exact one_ne_zero

end NonCompactRealWitnesses

end BaseCasesAndSharpness

end TauCeti
