module

public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.LogPair.Divisors
public import PaperLib.AlgebraicGeometry.Positivity.BaseLocus
public import PaperLib.AlgebraicGeometry.Positivity.Volume
public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
import PaperLib.NumberTheory.FaltingsMordell.CurveFiniteness

/-!
# Ample Modulo a Subset, General Type, and the Bombieri--Lang Conjecture

This module develops three interconnected pieces of algebraic positivity and Diophantine geometry,
all proved under standard Lean axioms:

1. **Ampleness modulo a subset (`PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo`)**:
   - Rational Picard pullback `PaperLib.AlgebraicGeometry.LineBundleClass.qPullback f` and
     pullback containment for `qStableBaseLocus` and `augmentedBaseLocus`.
   - The predicate `IsAmpleModulo ξ E` ($\mathbf{B}_+(\xi) \subseteq E$), its monotonicity,
     positive scaling invariance, subadditivity, and pullback stability along closed immersions
     and finite morphisms.
   - Noetherian stabilization of $\mathbf{B}_+(\xi) = \mathbf{B}(\xi - \varepsilon A)$ for
     sufficiently small $\varepsilon > 0$, yielding openness / small-twist stability of
     `IsAmpleModulo` under rational perturbations $\xi + t \eta$.
   - Restriction bigness: if $L$ is ample modulo $E$ and $f : Y \to X$ is a morphism from an
     integral $k$-scheme not landing inside $E$ (with an ample class pulling back to an ample big
     class), then $f^* L$ is big on $Y$, and the same holds for small integral twists
     $f^*(L^m \cdot b^{\pm 1})$.
2. **General type and the canonical Bombieri--Lang Conjecture (`Prop`)**:
   - `PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType k X d`: bigness of the canonical
     Picard class $[\omega_{X/k}] \in \mathrm{Pic}(X)$ in dimension $d$, with compatibility for
     canonical Weil divisors on smooth varieties.
   - `PaperLib.AlgebraicGeometry.rationalPointSet`,
     `PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints`,
     `PaperLib.AlgebraicGeometry.BombieriLangFor`,
     `PaperLib.AlgebraicGeometry.StrongBombieriLangFor`,
     `PaperLib.AlgebraicGeometry.BombieriLangConjecture`, and
     `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture`, together with
     `PaperLib.AlgebraicGeometry.StrongBombieriLangFor.bombieriLangFor`,
     `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture.bombieriLangConjecture`, and the
     exact curve ($d = 1$) equivalences `BombieriLangFor K X ↔ Finite (X(K))` and
     `StrongBombieriLangFor K X ↔ ∀ L / K finite, Finite (X(L))`.
3. **Domain-authentic `[Nontrivial]` witnesses on $\mathbb{P}^1_K$ and
   $\mathbb{P}^1_{\mathbb{Q}}$**:
   - Positive and negative witnesses for `IsAmpleModulo` ($\mathcal{O}(1)$ ample modulo $\emptyset$,
     $\mathcal{O}(0)$ and $\mathcal{O}(-1)$ not ample modulo any proper subset).
   - Sharpness of the general-type hypothesis in Bombieri--Lang: $\mathbb{P}^1_{\mathbb{Q}}$ is
     not of general type and fails both `BombieriLangFor` and `StrongBombieriLangFor`.

## Main declarations

Inside `namespace PaperLib.AlgebraicGeometry.LineBundleClass`:

* `PaperLib.AlgebraicGeometry.LineBundleClass.qPullback`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.qPullback_tmul`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.qStableBaseLocus_qPullback_subset`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.augmentedBaseLocusWith_qPullback_subset`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.augmentedBaseLocus_qPullback_subset`:
  rational Picard pullback and asymptotic base-locus functoriality.
* `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_def`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_iff`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.mono`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_empty_iff`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_tmul_of_isAmple`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.isAmpleModulo_smul_of_pos_iff`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.add`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.pullback`,
  `exists_pos_qStableBaseLocus_sub_eq_augmentedBaseLocus`,
  `exists_pos_forall_abs_lt_augmentedBaseLocus_add_smul_subset`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.exists_pos_forall_abs_lt_add_smul`:
  ampleness modulo a subset, Noetherian stabilization of $\mathbf{B}_+$, and small-twist openness.
* `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmple.isBig_pow`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsBig.mul_of_exists_ne_zero`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmple.hasBoundedSectionGrowth_of_isBig`,
  `IsAmpleModulo.exists_pow_mul_inv_exists_ne_zero_pullback`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.isBig_pullback`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.isBig_pullback_closedImmersion`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.isBig_pullback_of_isClosedImmersion`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.isBig_pullback_of_isFinite`,
  `PaperLib.AlgebraicGeometry.LineBundleClass.IsAmpleModulo.exists_pos_isAmpleModulo_pow_mul`:
  restriction bigness and small-twist bigness from ampleness modulo $E$.
* `PaperLib.AlgebraicGeometry.Scheme.IsOfGeneralType`,
  `PaperLib.AlgebraicGeometry.Scheme.isOfGeneralType_def`,
  `PaperLib.AlgebraicGeometry.Scheme.isOfGeneralType_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.isOfGeneralType_iff_of_isCanonicalDivisor`,
  `PaperLib.AlgebraicGeometry.rationalPointSet`,
  `PaperLib.AlgebraicGeometry.NotZariskiDenseRationalPoints`,
  `PaperLib.AlgebraicGeometry.BombieriLangFor`,
  `PaperLib.AlgebraicGeometry.StrongBombieriLangFor`,
  `PaperLib.AlgebraicGeometry.BombieriLangConjecture`,
  `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture`,
  `PaperLib.AlgebraicGeometry.StrongBombieriLangFor.bombieriLangFor`,
  `PaperLib.AlgebraicGeometry.StrongBombieriLangConjecture.bombieriLangConjecture`,
  `PaperLib.AlgebraicGeometry.Scheme.finite_of_isClosed_ne_univ_of_topologicalKrullDim_le_one`,
  `PaperLib.AlgebraicGeometry.bombieriLangFor_iff_finite_rationalPoint_of_isCurveOver`,
  `PaperLib.AlgebraicGeometry.strongBombieriLangFor_iff_forall_finite_rationalPoint_of_isCurveOver`:
  general-type predicate, canonical open Bombieri--Lang conjectures, and curve specialization.
* `PaperLib.AlgebraicGeometry.projectiveLine.isAmpleModulo_twistingSheaf_one`,
  `PaperLib.AlgebraicGeometry.projectiveLine.not_isAmpleModulo_zero_of_ne_univ`,
  `PaperLib.AlgebraicGeometry.projectiveLine.not_isAmpleModulo_twistingSheaf_neg_one_of_ne_univ`,
  `PaperLib.AlgebraicGeometry.not_isOfGeneralType_projectiveLine`,
  `PaperLib.AlgebraicGeometry.not_notZariskiDenseRationalPoints_projectiveLine`,
  `PaperLib.AlgebraicGeometry.not_bombieriLangFor_projectiveLine_rat`,
  `PaperLib.AlgebraicGeometry.not_strongBombieriLangFor_projectiveLine_rat`:
  `[Nontrivial]` witnesses and sharpness counterexamples on $\mathbb{P}^1_K$ and
  $\mathbb{P}^1_{\mathbb{Q}}$.
## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete **49**, Springer-Verlag, Berlin, 2004, DOI `10.1007/978-3-642-18810-7`.
* L. Ein, R. Lazarsfeld, M. Mustață, M. Nakamaye, and M. Popa, *Asymptotic invariants of base
  loci*, Ann. Inst. Fourier **56**(6), 2006, 1701--1734, DOI `10.5802/aif.2225`.
* P. Vojta, *Diophantine Approximations and Value Distribution Theory*, Lecture Notes in
  Mathematics **1239**, Springer-Verlag, Berlin, 1987, DOI `10.1007/bfb0072989`.
* S. Lang, *Fundamentals of Diophantine Geometry*, Springer-Verlag, New York, 1983,
  DOI `10.1007/978-1-4757-1810-2`.
* M. Hindry and J. H. Silverman, *Diophantine Geometry*, Graduate Texts in Mathematics **201**,
  Springer-Verlag, New York, 2000, DOI `10.1007/978-1-4612-1210-2`.
-/

public section

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.LineBundleClass
open scoped TensorProduct ENNReal

universe u

/-! ### Part 1: Rational Picard Pullback and Ampleness Modulo a Subset -/

namespace PaperLib.AlgebraicGeometry.LineBundleClass

section QPullback

variable {X Y Z : Scheme.{u}}

/-- The $\mathbb{Q}$-linear pullback map
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X) \to
\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(Y)$
induced by a scheme morphism $f : Y \to X$. -/
noncomputable def qPullback (f : Y ⟶ X) :
    (ℚ ⊗[ℤ] Additive (LineBundleClass X)) →ₗ[ℚ]
      (ℚ ⊗[ℤ] Additive (LineBundleClass Y)) :=
  LinearMap.baseChange ℚ (MonoidHom.toAdditive (pullbackHom f)).toIntLinearMap

/-- Unfolded formula for `qPullback`. -/
theorem qPullback_def (f : Y ⟶ X) :
    qPullback f =
      LinearMap.baseChange ℚ (MonoidHom.toAdditive (pullbackHom f)).toIntLinearMap := by
  rfl

/-- Action of `qPullback f` on a pure tensor $q \otimes [L]$. -/
@[simp, grind =]
theorem qPullback_tmul (f : Y ⟶ X) (q : ℚ) (a : LineBundleClass X) :
    qPullback f (q ⊗ₜ[ℤ] Additive.ofMul a) = q ⊗ₜ[ℤ] Additive.ofMul (pullback f a) := by
  rw [qPullback_def, LinearMap.baseChange_tmul]
  congr 1
  exact congrArg Additive.ofMul (pullbackHom_apply f a)

/-- Rational Picard pullback along the identity morphism is the identity map. -/
@[simp]
theorem qPullback_id (X : Scheme.{u}) :
    qPullback (𝟙 X) = LinearMap.id (R := ℚ) := by
  apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'
  intro q g
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective g
  change qPullback (𝟙 X) (q ⊗ₜ[ℤ] Additive.ofMul a) = q ⊗ₜ[ℤ] Additive.ofMul a
  simp [qPullback_tmul, pullback_id]

/-- Contravariant functoriality of rational Picard pullback under composition. -/
theorem qPullback_comp (f : Z ⟶ Y) (g : Y ⟶ X) :
    qPullback (f ≫ g) = (qPullback f).comp (qPullback g) := by
  apply LinearMap.restrictScalars_injective ℤ
  apply TensorProduct.ext'
  intro q h
  obtain ⟨a, rfl⟩ := Additive.ofMul.surjective h
  change qPullback (f ≫ g) (q ⊗ₜ[ℤ] Additive.ofMul a) =
    qPullback f (qPullback g (q ⊗ₜ[ℤ] Additive.ofMul a))
  simp [qPullback_tmul, pullback_comp]

/-- Pullback functoriality of the rational stable base locus:
$\mathbf{B}(f^* \xi) \subseteq f^{-1}(\mathbf{B}(\xi))$. -/
theorem qStableBaseLocus_qPullback_subset (f : Y ⟶ X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    qStableBaseLocus (qPullback f ξ) ⊆ f ⁻¹' qStableBaseLocus ξ := by
  obtain ⟨m, hm, a, h⟩ := exists_pos_nsmul_eq_tmul_one ξ
  have hpb : m • qPullback f ξ = (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (pullback f a) := by
    rw [← map_nsmul, h, qPullback_tmul]
  rw [qStableBaseLocus_eq_of_nsmul_eq hm hpb, qStableBaseLocus_eq_of_nsmul_eq hm h]
  exact stableBaseLocus_pullback_subset f a

/-- Pullback functoriality of the $A$-polarized augmented base locus:
$\mathbf{B}_{+, f^* A}(f^* \xi) \subseteq f^{-1}(\mathbf{B}_{+, A}(\xi))$. -/
theorem augmentedBaseLocusWith_qPullback_subset (f : Y ⟶ X) (A : LineBundleClass X)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocusWith (pullback f A) (qPullback f ξ) ⊆
      f ⁻¹' augmentedBaseLocusWith A ξ := by
  intro y hy
  refine mem_augmentedBaseLocusWith_iff.mpr fun ε hε ↦ ?_
  have hyε := mem_augmentedBaseLocusWith_iff.mp hy ε hε
  have hmap : qPullback f (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) =
      qPullback f ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (pullback f A)) := by
    rw [map_sub, map_smul, qPullback_tmul]
  rw [← hmap] at hyε
  exact qStableBaseLocus_qPullback_subset f _ hyε

/-- Pullback functoriality of the intrinsic augmented base locus $\mathbf{B}_+$ whenever an ample
class $A$ on $X$ pulls back to an ample class $f^* A$ on $Y$. -/
theorem augmentedBaseLocus_qPullback_subset (f : Y ⟶ X) {A : LineBundleClass X}
    (hA : A.IsAmple) (hAf : (pullback f A).IsAmple)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    augmentedBaseLocus (qPullback f ξ) ⊆ f ⁻¹' augmentedBaseLocus ξ := by
  rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hAf,
    augmentedBaseLocus_eq_augmentedBaseLocusWith hA]
  exact augmentedBaseLocusWith_qPullback_subset f A ξ

end QPullback

section AmpleModulo

variable {X Y : Scheme.{u}}

/-- A rational line-bundle class $\xi \in \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$ is
**ample modulo** a subset $E \subseteq X$ if its augmented base locus satisfies
$\mathbf{B}_+(\xi) \subseteq E$. -/
def IsAmpleModulo (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) (E : Set X) : Prop :=
  augmentedBaseLocus ξ ⊆ E

/-- Unfolded equality for `IsAmpleModulo`. -/
theorem isAmpleModulo_def (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) (E : Set X) :
    IsAmpleModulo ξ E = (augmentedBaseLocus ξ ⊆ E) := by
  rw [IsAmpleModulo]

/-- Unfolding characterization of `IsAmpleModulo`. -/
@[grind =]
theorem isAmpleModulo_iff {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E : Set X} :
    IsAmpleModulo ξ E ↔ augmentedBaseLocus ξ ⊆ E :=
  Iff.rfl

/-- Extract the inclusion $\mathbf{B}_+(\xi) \subseteq E$ from `IsAmpleModulo ξ E`. -/
theorem IsAmpleModulo.subset {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E : Set X}
    (h : IsAmpleModulo ξ E) :
    augmentedBaseLocus ξ ⊆ E :=
  h

/-- Monotonicity of `IsAmpleModulo` under enlarging the exceptional locus $E$. -/
theorem IsAmpleModulo.mono {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E E' : Set X}
    (h : IsAmpleModulo ξ E) (hEE' : E ⊆ E') :
    IsAmpleModulo ξ E' :=
  h.trans hEE'

/-- A class $\xi$ is ample modulo $\emptyset$ iff $\mathbf{B}_+(\xi) = \emptyset$. -/
@[simp]
theorem isAmpleModulo_empty_iff {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} :
    IsAmpleModulo ξ ∅ ↔ augmentedBaseLocus ξ = ∅ :=
  Set.subset_empty_iff

/-- Every rational line-bundle class is trivially ample modulo `Set.univ`. -/
@[simp]
theorem isAmpleModulo_univ (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsAmpleModulo ξ Set.univ :=
  Set.subset_univ _

/-- Every rational line-bundle class is ample modulo its own augmented base locus. -/
theorem isAmpleModulo_augmentedBaseLocus (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    IsAmpleModulo ξ (augmentedBaseLocus ξ) :=
  Set.Subset.rfl

/-- Every ample line-bundle class $A \in \mathrm{Pic}(X)$ is ample modulo any subset $E \subseteq X$
(in particular modulo $\emptyset$). -/
theorem isAmpleModulo_tmul_of_isAmple {A : LineBundleClass X} (hA : A.IsAmple) (E : Set X) :
    IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) E := by
  rw [isAmpleModulo_iff, augmentedBaseLocus_tmul_of_isAmple hA]
  exact Set.empty_subset E

/-- Positive rational scaling invariance of `IsAmpleModulo`. -/
theorem isAmpleModulo_smul_of_pos_iff {q : ℚ} (hq : 0 < q)
    {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E : Set X} :
    IsAmpleModulo (q • ξ) E ↔ IsAmpleModulo ξ E := by
  rw [isAmpleModulo_iff, isAmpleModulo_iff, augmentedBaseLocus_smul_of_pos hq]

/-- Positive rational scaling preserves `IsAmpleModulo`. -/
theorem IsAmpleModulo.smul_of_pos {q : ℚ} (hq : 0 < q)
    {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E : Set X} (h : IsAmpleModulo ξ E) :
    IsAmpleModulo (q • ξ) E :=
  (isAmpleModulo_smul_of_pos_iff hq).mpr h

/-- Subadditivity of `IsAmpleModulo`: adding classes ample modulo $E_1$ and $E_2$ yields a class
ample modulo $E_1 \cup E_2$. -/
theorem IsAmpleModulo.add {ξ₁ ξ₂ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {E₁ E₂ : Set X}
    (h₁ : IsAmpleModulo ξ₁ E₁) (h₂ : IsAmpleModulo ξ₂ E₂) :
    IsAmpleModulo (ξ₁ + ξ₂) (E₁ ∪ E₂) :=
  (augmentedBaseLocus_add_subset ξ₁ ξ₂).trans (Set.union_subset_union h₁ h₂)

/-- Adding two classes ample modulo the same subset $E$ yields a class ample modulo $E$. -/
theorem IsAmpleModulo.add_same {ξ₁ ξ₂ : ℚ ⊗[ℤ] Additive (LineBundleClass X)} {E : Set X}
    (h₁ : IsAmpleModulo ξ₁ E) (h₂ : IsAmpleModulo ξ₂ E) :
    IsAmpleModulo (ξ₁ + ξ₂) E := by
  simpa only [Set.union_self] using h₁.add h₂

/-- Pullback of `IsAmpleModulo` along any morphism $f : Y \to X$ for which some ample class on $X$
pulls back to an ample class on $Y$. -/
theorem IsAmpleModulo.pullback (f : Y ⟶ X) {A : LineBundleClass X} (hA : A.IsAmple)
    (hAf : (pullback f A).IsAmple) {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {E : Set X} (h : IsAmpleModulo ξ E) :
    IsAmpleModulo (qPullback f ξ) (f ⁻¹' E) :=
  (augmentedBaseLocus_qPullback_subset f hA hAf ξ).trans (Set.preimage_mono h)

/-- Pullback of `IsAmpleModulo` along a closed immersion when $X$ admits an ample class. -/
theorem IsAmpleModulo.pullback_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f]
    {A : LineBundleClass X} (hA : A.IsAmple) {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {E : Set X} (h : IsAmpleModulo ξ E) :
    IsAmpleModulo (qPullback f ξ) (f ⁻¹' E) :=
  h.pullback f hA (hA.pullback_of_isClosedImmersion f)

/-- Pullback of `IsAmpleModulo` along a finite morphism when $X$ admits an ample class. -/
theorem IsAmpleModulo.pullback_of_isFinite (f : Y ⟶ X) [IsFinite f]
    {A : LineBundleClass X} (hA : A.IsAmple) {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {E : Set X} (h : IsAmpleModulo ξ E) :
    IsAmpleModulo (qPullback f ξ) (f ⁻¹' E) :=
  h.pullback f hA (hA.pullback_of_isFinite f)

end AmpleModulo

/-! ### Part 2: Noetherian Stabilization of $\mathbf{B}_+$ and Small-Twist Openness -/

section StabilizationAndPerturbation

variable {X : Scheme.{u}}

private lemma exists_pos_pow_mul_inv_isSemiample_aux (b : LineBundleClass X)
    {A : LineBundleClass X} (hA : A.IsAmple) :
    ∃ N : ℕ, 0 < N ∧ (A ^ N * b⁻¹).IsSemiample := by
  obtain ⟨F, hF⟩ := mk_surjective b⁻¹
  obtain ⟨N, hN, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
  refine ⟨N, hN,
    isSemiample_iff_exists_isGloballyGenerated.mpr ⟨1, Nat.one_pos, fun E hE ↦ ?_⟩⟩
  rw [pow_one, ← hF] at hE
  exact (hgen N le_rfl E hE).1

/-- Monotonicity of $\mathbf{B}(\xi - \varepsilon A)$ in $\varepsilon > 0$ for an ample class $A$:
smaller $\varepsilon$ gives a smaller rational stable base locus. -/
theorem qStableBaseLocus_sub_subset_of_le {A : LineBundleClass X} (hA : A.IsAmple)
    (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) {ε₁ ε₂ : ℚ}
    (hε₁₂ : ε₁ ≤ ε₂) :
    qStableBaseLocus (ξ - ε₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) ⊆
      qStableBaseLocus (ξ - ε₂ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) := by
  rcases eq_or_lt_of_le hε₁₂ with rfl | hlt
  · exact Set.Subset.rfl
  · have hpos : 0 < ε₂ - ε₁ := sub_pos.mpr hlt
    have hsplit : ξ - ε₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (ξ - ε₂ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
          (ε₂ - ε₁) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) := by
      rw [sub_smul]; abel
    intro x hx
    rw [hsplit] at hx
    rcases qStableBaseLocus_add_subset _ _ hx with hx₂ | hxA
    · exact hx₂
    · rw [qStableBaseLocus_smul_of_pos hpos,
        hA.isSemiample.qStableBaseLocus_tmul_eq_empty] at hxA
      exact False.elim hxA

/-- **Noetherian stabilization of the augmented base locus**: on a Noetherian topological space $X$
carrying an ample class $A$, there exists $\varepsilon_0 \in \mathbb{Q}_{>0}$ such that
$\mathbf{B}(\xi - \varepsilon A) = \mathbf{B}_+(\xi)$ whenever
$0 < \varepsilon \le \varepsilon_0$. -/
theorem exists_pos_qStableBaseLocus_sub_eq_augmentedBaseLocus [NoetherianSpace X]
    {A : LineBundleClass X} (hA : A.IsAmple) (ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ ε₀ : ℚ, 0 < ε₀ ∧
      ∀ ε : ℚ, 0 < ε → ε ≤ ε₀ →
        qStableBaseLocus (ξ - ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) =
          augmentedBaseLocus ξ := by
  classical
  let S : Set X := (augmentedBaseLocusWith A ξ)ᶜ
  let U : {q : ℚ // 0 < q} → Set X := fun i ↦
    (qStableBaseLocus (ξ - i.1 • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)))ᶜ
  have hcov : S ⊆ ⋃ i : {q : ℚ // 0 < q}, U i := fun x hx ↦ by
    simp only [S, U, augmentedBaseLocusWith_def, Set.compl_iInter, Set.mem_iUnion] at hx ⊢
    obtain ⟨q, hq, hxq⟩ := hx
    exact ⟨⟨q, hq⟩, hxq⟩
  obtain ⟨F, hF⟩ := (NoetherianSpace.isCompact S).elim_finite_subcover U
    (fun i ↦ (isClosed_qStableBaseLocus _).isOpen_compl) hcov
  let G : Finset ℚ := insert (1 : ℚ) (F.image Subtype.val)
  have hG_ne : G.Nonempty := Finset.insert_nonempty _ _
  let ε₀ : ℚ := G.min' hG_ne
  have hε₀_mem : ε₀ ∈ G := Finset.min'_mem G hG_ne
  have hε₀_pos : 0 < ε₀ := by
    rcases Finset.mem_insert.mp hε₀_mem with h1 | hmem
    · rw [h1]; exact zero_lt_one
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
      exact hi ▸ i.2
  refine ⟨ε₀, hε₀_pos, fun ε hε hε_le ↦ ?_⟩
  rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA]
  refine Set.Subset.antisymm ?_ (fun x hx ↦ mem_augmentedBaseLocusWith_iff.mp hx ε hε)
  intro x hx
  by_contra hxS
  obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF hxS)
  have hiG : i.1 ∈ G := Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hiF)
  have hε_le_i : ε ≤ i.1 := hε_le.trans (Finset.min'_le G i.1 hiG)
  exact hxi (qStableBaseLocus_sub_subset_of_le hA ξ hε_le_i hx)

/-- **Upper semicontinuity / small-twist stability of $\mathbf{B}_+$**: on a Noetherian scheme $X$
carrying an ample class $A$, for any $\xi, \eta \in \mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X)$
there exists $\delta \in \mathbb{Q}_{>0}$ such that
$\mathbf{B}_+(\xi + t \eta) \subseteq \mathbf{B}_+(\xi)$ for all $t \in \mathbb{Q}$ with
$|t| < \delta$. -/
theorem exists_pos_forall_abs_lt_augmentedBaseLocus_add_smul_subset [NoetherianSpace X]
    {A : LineBundleClass X} (hA : A.IsAmple)
    (ξ η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ δ : ℚ, 0 < δ ∧
      ∀ t : ℚ, |t| < δ → augmentedBaseLocus (ξ + t • η) ⊆ augmentedBaseLocus ξ := by
  obtain ⟨ε₀, hε₀, hstab⟩ := exists_pos_qStableBaseLocus_sub_eq_augmentedBaseLocus hA ξ
  obtain ⟨m, hm, b, hmb⟩ := exists_pos_nsmul_eq_tmul_one η
  obtain ⟨N₁, hN₁, hS₁⟩ := exists_pos_pow_mul_inv_isSemiample_aux b hA
  obtain ⟨N₂, _, hS₂⟩ := exists_pos_pow_mul_inv_isSemiample_aux b⁻¹ hA
  let N : ℕ := max N₁ N₂
  have hN_pos : 0 < N := lt_of_lt_of_le hN₁ (le_max_left N₁ N₂)
  have hSubSemi : (A ^ N * b⁻¹).IsSemiample := by
    have hsplit : A ^ N * b⁻¹ = A ^ (N - N₁) * (A ^ N₁ * b⁻¹) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left N₁ N₂)]
    rw [hsplit]
    exact (hA.isSemiample.pow (N - N₁)).mul hS₁
  have hAddSemi : (A ^ N * b).IsSemiample := by
    have hsplit : A ^ N * b = A ^ (N - N₂) * (A ^ N₂ * b⁻¹⁻¹) := by
      rw [inv_inv, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right N₁ N₂)]
    rw [hsplit]
    exact (hA.isSemiample.pow (N - N₂)).mul hS₂
  let C : ℚ := (N : ℚ) / (m : ℚ)
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hC_pos : 0 < C := div_pos (Nat.cast_pos.mpr hN_pos) hm_pos
  have hCA_sub : qStableBaseLocus (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) - η) = ∅ := by
    have hclear : m • (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) - η) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A ^ N * b⁻¹) := by
      have hmC : (m : ℚ) * C = (N : ℚ) := mul_div_cancel₀ (N : ℚ) hm_pos.ne'
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ m (C • _), smul_smul, hmC,
        Nat.cast_smul_eq_nsmul, hmb, ofMul_mul, ofMul_pow, ofMul_inv, TensorProduct.tmul_add,
        TensorProduct.tmul_neg, TensorProduct.tmul_smul, sub_eq_add_neg]
    rw [qStableBaseLocus_eq_of_nsmul_eq hm hclear, hSubSemi.stableBaseLocus_eq_empty]
  have hCA_add : qStableBaseLocus (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) + η) = ∅ := by
    have hclear : m • (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) + η) =
        (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (A ^ N * b) := by
      have hmC : (m : ℚ) * C = (N : ℚ) := mul_div_cancel₀ (N : ℚ) hm_pos.ne'
      rw [smul_add, ← Nat.cast_smul_eq_nsmul ℚ m (C • _), smul_smul, hmC,
        Nat.cast_smul_eq_nsmul, hmb, ofMul_mul, ofMul_pow, TensorProduct.tmul_add,
        TensorProduct.tmul_smul]
    rw [qStableBaseLocus_eq_of_nsmul_eq hm hclear, hAddSemi.stableBaseLocus_eq_empty]
  let δ : ℚ := ε₀ / (2 * C)
  have hδ_pos : 0 < δ := div_pos hε₀ (mul_pos two_pos hC_pos)
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hmt_pos : 0 < -t := neg_pos.mpr ht_neg
    have hmtC : (-t) * C < ε₀ / 2 := by
      have h1 : -t < ε₀ / (2 * C) := by rwa [abs_of_neg ht_neg] at ht
      have h2 : (-t) * (2 * C) < ε₀ := (lt_div_iff₀ (mul_pos two_pos hC_pos)).mp h1
      linarith
    let ε₁ : ℚ := ε₀ / 2 - (-t) * C
    have hε₁_pos : 0 < ε₁ := sub_pos.mpr hmtC
    rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA (ξ + t • η),
      ← hstab (ε₀ / 2) (half_pos hε₀) (half_le_self hε₀.le)]
    intro x hx
    have hx₁ := mem_augmentedBaseLocusWith_iff.mp hx ε₁ hε₁_pos
    have hsplit : (ξ + t • η) - ε₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (ξ - (ε₀ / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
          (-t) • (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) - η) := by
      dsimp only [ε₁]
      rw [sub_smul, smul_sub, smul_smul, neg_smul]
      abel
    rw [hsplit] at hx₁
    rcases qStableBaseLocus_add_subset _ _ hx₁ with hxξ | hxη
    · exact hxξ
    · rw [qStableBaseLocus_smul_of_pos hmt_pos, hCA_sub] at hxη
      exact False.elim hxη
  · simp
  · have htC : t * C < ε₀ / 2 := by
      have h1 : t < ε₀ / (2 * C) := by rwa [abs_of_pos ht_pos] at ht
      have h2 : t * (2 * C) < ε₀ := (lt_div_iff₀ (mul_pos two_pos hC_pos)).mp h1
      linarith
    let ε₁ : ℚ := ε₀ / 2 - t * C
    have hε₁_pos : 0 < ε₁ := sub_pos.mpr htC
    rw [augmentedBaseLocus_eq_augmentedBaseLocusWith hA (ξ + t • η),
      ← hstab (ε₀ / 2) (half_pos hε₀) (half_le_self hε₀.le)]
    intro x hx
    have hx₁ := mem_augmentedBaseLocusWith_iff.mp hx ε₁ hε₁_pos
    have hsplit : (ξ + t • η) - ε₁ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) =
        (ξ - (ε₀ / 2) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A)) +
          t • (C • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul A) + η) := by
      dsimp only [ε₁]
      rw [sub_smul, smul_add, smul_smul]
      abel
    rw [hsplit] at hx₁
    rcases qStableBaseLocus_add_subset _ _ hx₁ with hxξ | hxη
    · exact hxξ
    · rw [qStableBaseLocus_smul_of_pos ht_pos, hCA_add] at hxη
      exact False.elim hxη

/-- **Openness / small-twist stability of ampleness modulo $E$**: on a Noetherian scheme $X$ with
an ample class $A$, if $\xi$ is ample modulo $E$, then for any $\eta$ there exists $\delta > 0$
such that $\xi + t \eta$ remains ample modulo $E$ for all $t \in \mathbb{Q}$ with $|t| < \delta$. -/
theorem IsAmpleModulo.exists_pos_forall_abs_lt_add_smul [NoetherianSpace X]
    {A : LineBundleClass X} (hA : A.IsAmple) {ξ : ℚ ⊗[ℤ] Additive (LineBundleClass X)}
    {E : Set X} (h : IsAmpleModulo ξ E) (η : ℚ ⊗[ℤ] Additive (LineBundleClass X)) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ t : ℚ, |t| < δ → IsAmpleModulo (ξ + t • η) E := by
  obtain ⟨δ, hδ, hsub⟩ := exists_pos_forall_abs_lt_augmentedBaseLocus_add_smul_subset hA ξ η
  exact ⟨δ, hδ, fun t ht ↦ (hsub t ht).trans h⟩

/-- Integral small-twist stability of ampleness modulo $E$: if $1 \otimes a$ is ample modulo $E$ on
a Noetherian scheme $X$ with an ample class $A$, then for every $b \in \mathrm{Pic}(X)$ there
exists $m_0 \ge 1$ such that $1 \otimes (a^m \cdot b)$ and $1 \otimes (a^m \cdot b^{-1})$ are both
ample modulo $E$ for all $m \ge m_0$. -/
theorem IsAmpleModulo.exists_pos_isAmpleModulo_pow_mul [NoetherianSpace X]
    {A : LineBundleClass X} (hA : A.IsAmple) {a : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E) (b : LineBundleClass X) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m * b)) E ∧
        IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m * b⁻¹)) E := by
  obtain ⟨δ, hδ, hpert⟩ :=
    h.exists_pos_forall_abs_lt_add_smul hA ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt δ⁻¹
  refine ⟨m₀ + 1, Nat.succ_pos m₀, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hm_gt : δ⁻¹ < (m : ℚ) := lt_of_lt_of_le hm₀ (by exact_mod_cast Nat.le_of_succ_le hm)
  have hinv_lt : (m : ℚ)⁻¹ < δ := by
    have h1 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ.ne'
    have h2 : 1 < δ * (m : ℚ) := by nlinarith
    have h3 : (m : ℚ) * (m : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hm_pos.ne'
    nlinarith
  have hpos_t : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a +
      (m : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b)) E :=
    hpert (m : ℚ)⁻¹ (by rwa [abs_of_pos (inv_pos.mpr hm_pos)])
  have hneg_t : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a +
      (-(m : ℚ)⁻¹) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b)) E :=
    hpert (-(m : ℚ)⁻¹) (by rwa [abs_neg, abs_of_pos (inv_pos.mpr hm_pos)])
  have hscale_pos : (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a +
      (m : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b)) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m * b) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul, Nat.cast_smul_eq_nsmul,
      ofMul_mul, ofMul_pow, TensorProduct.tmul_add, TensorProduct.tmul_smul]
  have hscale_neg : (m : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a +
      (-(m : ℚ)⁻¹) • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul b)) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (a ^ m * b⁻¹) := by
    rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hm_pos.ne', neg_one_smul,
      Nat.cast_smul_eq_nsmul, ofMul_mul, ofMul_pow, ofMul_inv, TensorProduct.tmul_add,
      TensorProduct.tmul_neg, TensorProduct.tmul_smul]
  exact ⟨hscale_pos ▸ hpos_t.smul_of_pos hm_pos, hscale_neg ▸ hneg_t.smul_of_pos hm_pos⟩

end StabilizationAndPerturbation

/-! ### Part 3: Restriction Bigness from Ampleness Modulo $E$ -/

section RestrictionBigness

variable {X Y : Scheme.{u}}

/-- **Section criterion for restriction of an ample-modulo-$E$ class**: if $1 \otimes a$ is ample
modulo $E$, $A$ is ample on $X$ with $f^* A$ ample on $Y$, and $f(Y) \not\subseteq E$, then there
exist positive integers $p, r \ge 1$ such that $(f^* a)^p \cdot ((f^* A)^r)^{-1}$ admits a nonzero
global section on $Y$. -/
theorem IsAmpleModulo.exists_pow_mul_inv_exists_ne_zero_pullback (f : Y ⟶ X)
    {a A : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E)
    (hA : A.IsAmple)
    (hAf : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A).IsAmple)
    (hnot : ∃ y : Y, f y ∉ E) :
    ∃ (p r : ℕ), 0 < p ∧ 0 < r ∧
      ∃ L : InvertibleSheaf Y,
        mk L = (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) ^ p *
            ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A) ^ r)⁻¹ ∧
          ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
  obtain ⟨y, hyE⟩ := hnot
  have hpb : IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a)) (f ⁻¹' E) := by
    simpa only [qPullback_tmul] using h.pullback f hA hAf
  have hyB : y ∉ augmentedBaseLocusWith
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A)
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a)) := fun hyA ↦
    hyE (hpb (augmentedBaseLocus_eq_augmentedBaseLocusWith hAf _ ▸ hyA))
  rw [mem_augmentedBaseLocusWith_iff] at hyB
  push Not at hyB
  obtain ⟨ε, hε, hyε⟩ := hyB
  have hnum_pos : 0 < ε.num := Rat.num_pos.mpr hε
  lift ε.num to ℕ using hnum_pos.le with q hq
  have hq_pos : 0 < q := Int.natCast_pos.mp hnum_pos
  have hclear : ε.den • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) -
      ε • ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A))) =
      (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
        ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) ^ ε.den *
          ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A) ^ q)⁻¹) := by
    have hmul : (ε.den : ℚ) * ε = (q : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num, ← hq, Int.cast_natCast]
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℚ ε.den (ε • _), smul_smul, hmul,
      Nat.cast_smul_eq_nsmul, ofMul_mul, ofMul_pow, ofMul_inv, ofMul_pow,
      TensorProduct.tmul_add, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, sub_eq_add_neg]
  rw [qStableBaseLocus_eq_of_nsmul_eq ε.pos hclear, mem_stableBaseLocus_iff] at hyε
  push Not at hyε
  obtain ⟨m, hm, hym⟩ := hyε
  have hpow : ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) ^ ε.den *
      ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A) ^ q)⁻¹) ^ m =
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) ^ (ε.den * m) *
        ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A) ^ (q * m))⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul]
  rw [hpow] at hym
  obtain ⟨L, hL⟩ := mk_surjective
    ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) ^ (ε.den * m) *
      ((TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A) ^ (q * m))⁻¹)
  rw [← hL, baseLocus_mk, InvertibleSheaf.notMem_baseLocus_iff] at hym
  obtain ⟨s, hs⟩ := hym
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  exact ⟨ε.den * m, q * m, Nat.mul_pos ε.pos hm, Nat.mul_pos hq_pos hm, L, hL, s, hs0⟩

/-- On an integral $k$-scheme $Y$, every positive tensor power of a big ample line-bundle class
is again big. -/
theorem IsAmple.isBig_pow {k : Type u} [Field k] [Y.Over (Spec (.of k))] [IsIntegral Y]
    {d : ℕ} {H : LineBundleClass Y} (hAmp : H.IsAmple) (hBig : IsBig k d H)
    {r : ℕ} (hr : 0 < r) :
    IsBig k d (H ^ r) := by
  rw [isBig_iff]
  refine ⟨hBig.hasBoundedSectionGrowth.pow hr, ?_⟩
  obtain ⟨N₀, _, hgen⟩ :=
    hAmp.exists_forall_ge_isGloballyGenerated (InvertibleSheaf.trivial Y)
  have hsec : ∀ n ≥ N₀,
      ∃ L : InvertibleSheaf Y, mk L = H ^ n ∧ ∃ s : Γ(L.obj, ⊤), s ≠ 0 := by
    intro n hn
    obtain ⟨L, hL⟩ := mk_surjective (H ^ n)
    have hgg : L.IsGloballyGenerated :=
      (hgen n hn L (by rw [mk_trivial, mul_one, hL])).1
    obtain ⟨s, hs⟩ := (InvertibleSheaf.isGloballyGenerated_iff.mp hgg) (genericPoint Y)
    refine ⟨L, hL, s, fun h0 ↦ ?_⟩
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  have hvol := ennrealVolume_pow k d H hr (Or.inr
    ⟨(Filter.eventually_ge_atTop 1).mono fun n hn ↦
      hBig.hasBoundedSectionGrowth.finiteCohomology hn, N₀, hsec⟩)
  rw [hvol]
  have hrpos : (0 : ℝ≥0∞) < ((r : ℝ≥0∞) ^ d) :=
    ENNReal.pow_pos (Nat.cast_pos.mpr hr) d
  exact ENNReal.mul_pos hrpos.ne' hBig.ennrealVolume_pos.ne'

/-- On an integral $k$-scheme $Y$, twisting a big class by one admitting a nonzero global section
preserves bigness (under bounded section growth of the product) and does not decrease volume. -/
theorem IsBig.mul_of_exists_ne_zero {k : Type u} [Field k] [Y.Over (Spec (.of k))]
    [IsIntegral Y] {d : ℕ} {a e : LineBundleClass Y}
    (ha : IsBig k d a)
    (he : ∃ E : InvertibleSheaf Y, mk E = e ∧ ∃ t : Γ(E.obj, ⊤), t ≠ 0)
    (hae : HasBoundedSectionGrowth k d (a * e)) :
    IsBig k d (a * e) ∧ volume k d a ≤ volume k d (a * e) := by
  have hle := (volume_le_of_mul_exists_ne_zero he hae).2
  exact ⟨(isBig_iff_volume_pos k).mpr ⟨hae, lt_of_lt_of_le ha.volume_pos hle⟩, hle⟩

/-- On an integral $k$-scheme $Y$ carrying an ample class $A \in \mathrm{Pic}(Y)$ that is big of
dimension $d$, every line-bundle class $b \in \mathrm{Pic}(Y)$ has bounded degree-$d$ section
growth: for sufficiently large $N \ge 1$, $A^N \cdot b^{-1}$ is globally generated and hence
admits a nonzero global section, so $b$ is dominated in $H^0$ by $A^N$. -/
theorem IsAmple.hasBoundedSectionGrowth_of_isBig {k : Type u} [Field k] [Y.Over (Spec (.of k))]
    [IsIntegral Y] {d : ℕ} {A : LineBundleClass Y}
    (hA : A.IsAmple) (hABig : IsBig k d A) (b : LineBundleClass Y) :
    HasBoundedSectionGrowth k d b := by
  obtain ⟨F, hF⟩ := mk_surjective b⁻¹
  obtain ⟨N, hN, hgen⟩ := hA.exists_forall_ge_isGloballyGenerated F
  obtain ⟨E, hE⟩ := mk_surjective (A ^ N * b⁻¹)
  have hEeq : mk E = A ^ N * mk F := by rw [hE, hF]
  obtain ⟨s, hs, _⟩ := (hgen N le_rfl E hEeq).2 (genericPoint Y)
  have hs0 : s ≠ 0 := fun h0 ↦ by
    rw [h0, Scheme.Modules.nonvanishingLocus_zero] at hs
    exact hs
  have he : ∃ E : InvertibleSheaf Y, mk E = A ^ N * b⁻¹ ∧
      ∃ t : Γ(E.obj, ⊤), t ≠ 0 := ⟨E, hE, s, hs0⟩
  have hAN : HasBoundedSectionGrowth k d (A ^ N) :=
    (IsAmple.isBig_pow hA hABig (Nat.pos_of_ne_zero (by omega))).hasBoundedSectionGrowth
  have hmul : b * (A ^ N * b⁻¹) = A ^ N := by rw [mul_left_comm, mul_inv_cancel, mul_one]
  rw [← hmul] at hAN
  exact (volume_le_of_mul_exists_ne_zero he hAN).1

/-- **Restriction of an ample-modulo-$E$ line bundle is big**: let $f : Y \to X$ be a morphism from
an integral $k$-scheme $Y$ not factoring through $E$, and let $A \in \mathrm{Pic}(X)$ be ample such
that $f^* A$ is ample and big of dimension $d$ on $Y$. If $1 \otimes a$ is ample modulo $E$, then
$f^* a$ is big of dimension $d$ on $Y$. -/
theorem IsAmpleModulo.isBig_pullback {k : Type u} [Field k] [Y.Over (Spec (.of k))]
    [IsIntegral Y] (f : Y ⟶ X) {d : ℕ} {a A : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E)
    (hA : A.IsAmple)
    (hAf : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A).IsAmple)
    (hAfBig : IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A))
    (hnot : ∃ y : Y, f y ∉ E) :
    IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) := by
  obtain ⟨p, r, hp, hr, he⟩ := h.exists_pow_mul_inv_exists_ne_zero_pullback f hA hAf hnot
  have hafGrowth := IsAmple.hasBoundedSectionGrowth_of_isBig hAf hAfBig
    (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a)
  exact (isBig_and_volume_le_of_mul_inv_exists_ne_zero
    (IsAmple.isBig_pow hAf hAfBig hr) hafGrowth hp he).1

/-- Closed-immersion specialization of `IsAmpleModulo.isBig_pullback`. -/
theorem IsAmpleModulo.isBig_pullback_closedImmersion {k : Type u} [Field k]
    [Y.Over (Spec (.of k))] [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f] {d : ℕ}
    {a A : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E)
    (hA : A.IsAmple)
    (hAfBig : IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A))
    (hnot : ∃ y : Y, f y ∉ E) :
    IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) :=
  h.isBig_pullback f hA (hA.pullback_of_isClosedImmersion f) hAfBig hnot

/-- Closed-immersion specialization of `IsAmpleModulo.isBig_pullback` taking an explicit
`HasBoundedSectionGrowth` witness on `f^* a` (see `IsAmpleModulo.isBig_pullback_closedImmersion`
for the automatic version deriving bounded growth from ampleness and bigness of `f^* A`). -/
theorem IsAmpleModulo.isBig_pullback_of_isClosedImmersion {k : Type u} [Field k]
    [Y.Over (Spec (.of k))] [IsIntegral Y] (f : Y ⟶ X) [IsClosedImmersion f] {d : ℕ}
    {a A : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E)
    (hA : A.IsAmple)
    (hAfBig : IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A))
    (hafGrowth : HasBoundedSectionGrowth k d
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a))
    (hnot : ∃ y : Y, f y ∉ E) :
    IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) := by
  have hAf := hA.pullback_of_isClosedImmersion f
  obtain ⟨p, r, hp, hr, he⟩ := h.exists_pow_mul_inv_exists_ne_zero_pullback f hA hAf hnot
  exact (isBig_and_volume_le_of_mul_inv_exists_ne_zero
    (IsAmple.isBig_pow hAf hAfBig hr) hafGrowth hp he).1

/-- Finite-morphism specialization of `IsAmpleModulo.isBig_pullback`. -/
theorem IsAmpleModulo.isBig_pullback_of_isFinite {k : Type u} [Field k]
    [Y.Over (Spec (.of k))] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] {d : ℕ}
    {a A : LineBundleClass X} {E : Set X}
    (h : IsAmpleModulo ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul a) E)
    (hA : A.IsAmple)
    (hAfBig : IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f A))
    (hnot : ∃ y : Y, f y ∉ E) :
    IsBig k d (TauCeti.AlgebraicGeometry.LineBundleClass.pullback f a) :=
  h.isBig_pullback f hA (hA.pullback_of_isFinite f) hAfBig hnot

end RestrictionBigness

end PaperLib.AlgebraicGeometry.LineBundleClass

/-! ### Part 4: General Type and the Canonical Bombieri--Lang Conjecture -/

namespace PaperLib.AlgebraicGeometry

section GeneralType

/-- A smooth scheme $X$ over a field $k$ is **of general type of dimension $d$** if its canonical
line-bundle class $[\omega_{X/k}] \in \mathrm{Pic}(X)$ is big of dimension $d$ over $k$. -/
def Scheme.IsOfGeneralType (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (d : ℕ) [Smooth (X ↘ Spec (.of k))] : Prop :=
  LineBundleClass.IsBig k d (mk (_root_.AlgebraicGeometry.canonicalSheaf k X))

/-- Unfolded equality for `Scheme.IsOfGeneralType`. -/
theorem Scheme.isOfGeneralType_def (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (d : ℕ) [Smooth (X ↘ Spec (.of k))] :
    Scheme.IsOfGeneralType k X d =
      LineBundleClass.IsBig k d (mk (_root_.AlgebraicGeometry.canonicalSheaf k X)) := by
  rw [Scheme.IsOfGeneralType]

/-- Unfolding characterization of `Scheme.IsOfGeneralType`. -/
@[grind =]
theorem Scheme.isOfGeneralType_iff (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (d : ℕ) [Smooth (X ↘ Spec (.of k))] :
    Scheme.IsOfGeneralType k X d ↔
      LineBundleClass.IsBig k d (mk (_root_.AlgebraicGeometry.canonicalSheaf k X)) :=
  Iff.rfl

/-- `Scheme.IsOfGeneralType k X d` is equivalent to bigness of
`_root_.AlgebraicGeometry.canonicalClass k X`. -/
theorem Scheme.isOfGeneralType_iff_canonicalClass_isBig (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))] :
    Scheme.IsOfGeneralType k X d ↔
      LineBundleClass.IsBig k d (_root_.AlgebraicGeometry.canonicalClass k X) :=
  Iff.rfl

/-- If an invertible sheaf `L` on a smooth $k$-scheme `X` is isomorphic to $\omega_{X/k}$, then
`X` is of general type of dimension `d` iff `[L]` is big of dimension `d`. -/
theorem Scheme.isOfGeneralType_iff_of_canonicalIso (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] (d : ℕ) [Smooth (X ↘ Spec (.of k))]
    {L : InvertibleSheaf X}
    (hiso : Nonempty (L.obj ≅ (_root_.AlgebraicGeometry.canonicalSheaf k X).obj)) :
    Scheme.IsOfGeneralType k X d ↔ LineBundleClass.IsBig k d (mk L) := by
  have hmk : mk L = mk (_root_.AlgebraicGeometry.canonicalSheaf k X) :=
    mk_eq_mk_iff.mpr hiso
  rw [Scheme.isOfGeneralType_iff, hmk]

/-- Compatibility of `Scheme.IsOfGeneralType` with `SchemeWeilDivisor.IsCanonicalDivisor`: on a
smooth integral normal locally Noetherian $k$-variety $X$, if a canonical Weil divisor $K$ has
associated sheaf isomorphic to an invertible sheaf $L$, then `Scheme.IsOfGeneralType k X d` holds
iff `[L]` is big of dimension `d`. -/
theorem Scheme.isOfGeneralType_iff_of_isCanonicalDivisor (k : Type u) [Field k] (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [Smooth (X ↘ Spec (.of k))] (d : ℕ)
    {K : SchemeWeilDivisor X} (hK : K.IsCanonicalDivisor k)
    {L : InvertibleSheaf X} (hLK : Nonempty (L.obj ≅ K.sheaf)) :
    Scheme.IsOfGeneralType k X d ↔ LineBundleClass.IsBig k d (mk L) := by
  obtain ⟨e₁⟩ := hLK
  obtain ⟨e₂⟩ := (SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth k K).mp hK
  exact Scheme.isOfGeneralType_iff_of_canonicalIso k X d ⟨e₁ ≪≫ e₂⟩

end GeneralType

section BombieriLang

/-- The set of underlying topological points in $X$ coming from $K$-rational points of $X / K$. -/
noncomputable def rationalPointSet (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Set X :=
  Set.range fun p : (X ↘ Spec (.of K)).RationalPoint K ↦ p.hom (IsLocalRing.closedPoint K)

/-- Unfolded equality for `rationalPointSet`. -/
theorem rationalPointSet_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    rationalPointSet K X =
      Set.range fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
        p.hom (IsLocalRing.closedPoint K) := by
  rw [rationalPointSet]

/-- Membership in `rationalPointSet K X` holds iff a point is the image of some $K$-rational
point of $X / K$. -/
@[grind =]
theorem mem_rationalPointSet_iff {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {x : X} :
    x ∈ rationalPointSet K X ↔
      ∃ p : (X ↘ Spec (.of K)).RationalPoint K, p.hom (IsLocalRing.closedPoint K) = x :=
  Iff.rfl

/-- Predicate that the $K$-rational points of $X$ are **not Zariski dense** in $X$: there exists a
proper closed subset $Z \subsetneq X$ containing every $K$-rational point of $X$. -/
def NotZariskiDenseRationalPoints (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ rationalPointSet K X ⊆ Z

/-- Unfolded equality for `NotZariskiDenseRationalPoints`. -/
theorem notZariskiDenseRationalPoints_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    NotZariskiDenseRationalPoints K X =
      (∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ rationalPointSet K X ⊆ Z) := by
  rw [NotZariskiDenseRationalPoints]

/-- Unfolding characterization of `NotZariskiDenseRationalPoints`. -/
@[grind =]
theorem notZariskiDenseRationalPoints_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    NotZariskiDenseRationalPoints K X ↔
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ rationalPointSet K X ⊆ Z :=
  Iff.rfl

/-- `NotZariskiDenseRationalPoints K X` holds iff the Zariski closure of `rationalPointSet K X`
is a proper subset of `X`. -/
theorem notZariskiDenseRationalPoints_iff_closure_ne_univ (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    NotZariskiDenseRationalPoints K X ↔ closure (rationalPointSet K X) ≠ Set.univ := by
  constructor
  · rintro ⟨Z, hZcl, hZne, hsub⟩ hcl
    exact hZne (Set.eq_univ_of_univ_subset (hcl ▸ closure_minimal hsub hZcl))
  · intro hne
    exact ⟨closure (rationalPointSet K X), isClosed_closure, hne, subset_closure⟩

/-- Object-wise **Bombieri--Lang property** for a $K$-scheme $X$: the $K$-rational points of $X$
are not Zariski dense in $X$. -/
def BombieriLangFor (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] : Prop :=
  NotZariskiDenseRationalPoints K X

/-- Unfolded equality for `BombieriLangFor`. -/
theorem bombieriLangFor_def (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    BombieriLangFor K X = NotZariskiDenseRationalPoints K X := by
  rw [BombieriLangFor]

/-- Unfolding characterization of `BombieriLangFor`. -/
@[grind =]
theorem bombieriLangFor_iff (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    BombieriLangFor K X ↔ NotZariskiDenseRationalPoints K X :=
  Iff.rfl

/-- Object-wise **Strong Bombieri--Lang property** for a $K$-scheme $X$: there exists a proper
closed subset $Z \subsetneq X$ such that for every finite field extension $L / K$, $X \setminus Z$
contains only finitely many $L$-rational points. -/
def StrongBombieriLangFor (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] : Prop :=
  ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
    ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
      {p : (X ↘ Spec (.of K)).RationalPoint L |
        p.hom (IsLocalRing.closedPoint L) ∉ Z}.Finite

/-- Unfolded equality for `StrongBombieriLangFor`. -/
theorem strongBombieriLangFor_def (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    StrongBombieriLangFor K X =
      (∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
          {p : (X ↘ Spec (.of K)).RationalPoint L |
            p.hom (IsLocalRing.closedPoint L) ∉ Z}.Finite) :=
  by rw [StrongBombieriLangFor]

/-- Unfolding characterization of `StrongBombieriLangFor`. -/
@[grind =]
theorem strongBombieriLangFor_iff (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] :
    StrongBombieriLangFor K X ↔
      ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧
        ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
          {p : (X ↘ Spec (.of K)).RationalPoint L |
            p.hom (IsLocalRing.closedPoint L) ∉ Z}.Finite :=
  Iff.rfl

/-- **Bombieri--Lang Conjecture** (open for $d \ge 2$): for every algebraic number field $K$ and
every proper, smooth of relative dimension $d \ge 1$, geometrically integral variety $X / K$ of
general type, the $K$-rational points of $X$ are not Zariski dense in $X$. -/
def BombieriLangConjecture : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
      [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
      [GeometricallyIntegral (X ↘ Spec (.of K))],
      @Scheme.IsOfGeneralType K _ X _ d
        (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
      BombieriLangFor K X

/-- Unfolded equality for `BombieriLangConjecture`. -/
theorem bombieriLangConjecture_def :
    BombieriLangConjecture.{u} =
      (∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
          [GeometricallyIntegral (X ↘ Spec (.of K))],
          @Scheme.IsOfGeneralType K _ X _ d
            (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
          BombieriLangFor K X) := by
  rw [BombieriLangConjecture]

/-- Unfolding characterization of `BombieriLangConjecture`. -/
@[grind =]
theorem bombieriLangConjecture_iff :
    BombieriLangConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
          [GeometricallyIntegral (X ↘ Spec (.of K))],
          @Scheme.IsOfGeneralType K _ X _ d
            (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
          BombieriLangFor K X :=
  Iff.rfl

/-- **Strong Bombieri--Lang Conjecture** (open for $d \ge 2$): for every algebraic number field $K$
and every proper, smooth of relative dimension $d \ge 1$, geometrically integral variety $X / K$ of
general type, there exists a proper closed subset $Z \subsetneq X$ such that for every finite
extension $L / K$, $X \setminus Z$ has only finitely many $L$-rational points. -/
def StrongBombieriLangConjecture : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
    ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
      [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
      [GeometricallyIntegral (X ↘ Spec (.of K))],
      @Scheme.IsOfGeneralType K _ X _ d
        (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
      StrongBombieriLangFor K X

/-- Unfolded equality for `StrongBombieriLangConjecture`. -/
theorem strongBombieriLangConjecture_def :
    StrongBombieriLangConjecture.{u} =
      (∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
          [GeometricallyIntegral (X ↘ Spec (.of K))],
          @Scheme.IsOfGeneralType K _ X _ d
            (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
          StrongBombieriLangFor K X) := by
  rw [StrongBombieriLangConjecture]

/-- Unfolding characterization of `StrongBombieriLangConjecture`. -/
@[grind =]
theorem strongBombieriLangConjecture_iff :
    StrongBombieriLangConjecture.{u} ↔
      ∀ (K : Type u) [Field K] [NumberField K] (d : ℕ), 1 ≤ d →
        ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))]
          [SmoothOfRelativeDimension d (X ↘ Spec (.of K))]
          [GeometricallyIntegral (X ↘ Spec (.of K))],
          @Scheme.IsOfGeneralType K _ X _ d
            (SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of K))) →
          StrongBombieriLangFor K X :=
  Iff.rfl

private lemma isClosed_and_ne_univ_union_finite_closedPoints {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [IrreducibleSpace X] [Nontrivial X]
    {Z : Set X} (hZcl : IsClosed Z) (hZne : Z ≠ Set.univ)
    {S : Set ((X ↘ Spec (.of K)).RationalPoint K)} (hS : S.Finite) :
    IsClosed (Z ∪ (fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
        p.hom (IsLocalRing.closedPoint K)) '' S) ∧
      Z ∪ (fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
        p.hom (IsLocalRing.closedPoint K)) '' S ≠ Set.univ := by
  classical
  have hcl_pt : ∀ p : (X ↘ Spec (.of K)).RationalPoint K,
      IsClosed ({p.hom (IsLocalRing.closedPoint K)} : Set X) :=
    fun p ↦ p.isClosed_singleton_of_isAlgebraic
  have hne_pt : ∀ p : (X ↘ Spec (.of K)).RationalPoint K,
      ({p.hom (IsLocalRing.closedPoint K)} : Set X) ≠ Set.univ := fun p huniv ↦ by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hx : x = p.hom (IsLocalRing.closedPoint K) :=
      Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ x)
    have hy : y = p.hom (IsLocalRing.closedPoint K) :=
      Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)
    exact hxy (hx.trans hy.symm)
  obtain ⟨F, rfl⟩ := hS.exists_finset_coe
  clear hS
  induction F using Finset.induction_on with
  | empty => simpa using ⟨hZcl, hZne⟩
  | @insert p F _hp ih =>
    have hunion :
        Z ∪ (fun q : (X ↘ Spec (.of K)).RationalPoint K ↦
            q.hom (IsLocalRing.closedPoint K)) '' (↑(insert p F) : Set _) =
          (Z ∪ (fun q : (X ↘ Spec (.of K)).RationalPoint K ↦
            q.hom (IsLocalRing.closedPoint K)) '' (F : Set _)) ∪
            {p.hom (IsLocalRing.closedPoint K)} := by
      ext x; simp [or_left_comm]
    rw [hunion]
    refine ⟨ih.1.union (hcl_pt p), fun hcov ↦ ?_⟩
    have hpre : IsPreirreducible (Set.univ : Set X) :=
      (IrreducibleSpace.isIrreducible_univ (X := X)).isPreirreducible
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp hpre _ _ ih.1 (hcl_pt p) hcov.symm.subset
      with h1 | h2
    · exact ih.2 (Set.eq_univ_of_univ_subset h1)
    · exact hne_pt p (Set.eq_univ_of_univ_subset h2)

/-- On an irreducible nontrivial $K$-scheme $X$, `StrongBombieriLangFor K X` implies
`BombieriLangFor K X` (by specializing to the trivial finite extension $L = K$). -/
theorem StrongBombieriLangFor.bombieriLangFor {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [IrreducibleSpace X] [Nontrivial X]
    (h : StrongBombieriLangFor K X) :
    BombieriLangFor K X := by
  obtain ⟨Z, hZcl, hZne, hfin⟩ := h
  set S : Set ((X ↘ Spec (.of K)).RationalPoint K) :=
    {p | p.hom (IsLocalRing.closedPoint K) ∉ Z}
  obtain ⟨hWcl, hWne⟩ := isClosed_and_ne_univ_union_finite_closedPoints hZcl hZne (hfin K)
  refine ⟨Z ∪ (fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
      p.hom (IsLocalRing.closedPoint K)) '' S, hWcl, hWne, ?_⟩
  rintro x ⟨p, rfl⟩
  by_cases hp : p.hom (IsLocalRing.closedPoint K) ∈ Z
  · exact Or.inl hp
  · exact Or.inr ⟨p, hp, rfl⟩

private lemma nontrivial_of_topologicalKrullDim_eq_pos {X : Scheme.{u}} {d : ℕ} (hd : 1 ≤ d)
    (hdim : topologicalKrullDim X = d) : Nontrivial X := by
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hle : topologicalKrullDim X ≤ 0 := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun x ↦ by
      rw [Order.coheight_eq_zero.mpr fun y _ ↦ (hsub.elim y x).le]
      rfl
  rw [hdim] at hle
  have h1le : (1 : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by exact_mod_cast hd
  exact absurd (h1le.trans hle) (by decide)

/-- The Strong Bombieri--Lang Conjecture implies the standard Bombieri--Lang Conjecture. -/
theorem StrongBombieriLangConjecture.bombieriLangConjecture
    (h : StrongBombieriLangConjecture.{u}) :
    BombieriLangConjecture.{u} := by
  intro K _ _ d hd X _ _ _ _ hGT
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  have hdim : topologicalKrullDim X = d :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (X ↘ Spec (.of K))
  have : Nontrivial X := nontrivial_of_topologicalKrullDim_eq_pos hd hdim
  exact (h K d hd X hGT).bombieriLangFor

/-- Every proper closed subset of a Noetherian integral scheme of Krull dimension at most `1` is
finite. -/
theorem Scheme.finite_of_isClosed_ne_univ_of_topologicalKrullDim_le_one {X : Scheme.{u}}
    [IsNoetherian X] [IsIntegral X] (hdim : topologicalKrullDim X ≤ 1)
    {Z : Set X} (hZcl : IsClosed Z) (hZne : Z ≠ Set.univ) :
    Z.Finite := by
  have hfin_comp : (irreducibleComponents Z).Finite :=
    NoetherianSpace.finite_irreducibleComponents
  have hZ_eq : Z = ⋃ C ∈ irreducibleComponents Z, Subtype.val '' C := by
    ext x
    constructor
    · intro hx
      have hmem : (⟨x, hx⟩ : Z) ∈ ⋃₀ irreducibleComponents Z := by
        rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
      obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hmem
      exact Set.mem_iUnion₂.mpr ⟨C, hC, ⟨x, hx⟩, hxC, rfl⟩
    · intro hx
      obtain ⟨C, _, y, _, rfl⟩ := Set.mem_iUnion₂.mp hx
      exact y.2
  rw [hZ_eq]
  refine hfin_comp.biUnion fun C hC ↦ ?_
  have hC_irred : IsIrreducible (Subtype.val '' C : Set X) :=
    hC.1.image Subtype.val continuous_subtype_val.continuousOn
  have hC_closed : IsClosed (Subtype.val '' C : Set X) :=
    hZcl.isClosedEmbedding_subtypeVal.isClosedMap C (isClosed_of_mem_irreducibleComponents C hC)
  have hC_sub : Subtype.val '' C ⊆ Z := fun x ⟨y, _, hy⟩ ↦ hy ▸ y.2
  obtain ⟨c, hc⟩ := QuasiSober.sober hC_irred hC_closed
  have hC_eq : (Subtype.val '' C : Set X) = {c} := by
    have hc_ne_gen : c ≠ genericPoint X := fun hcg ↦ by
      have huniv : (Subtype.val '' C : Set X) = Set.univ := by
        rw [← hc, hcg, genericPoint_spec X]
      exact hZne (Set.eq_univ_of_univ_subset (huniv ▸ hC_sub))
    have hcoheight_le (y : X) : Order.coheight y ≤ 1 := by
      exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hdim
    have hcoheight_c : Order.coheight c = 1 :=
      (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim).mpr hc_ne_gen
    have hcl_c : IsClosed ({c} : Set X) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        hcoheight_le hcoheight_c
    exact hc.symm.trans hcl_c.closure_eq
  rw [hC_eq]
  exact Set.finite_singleton c

/-- **Curve ($d = 1$) specialization of Bombieri--Lang**: on any curve $X / K$ (`X.IsCurveOver K`),
non-Zariski-density of $K$-rational points (`BombieriLangFor K X`) is equivalent to finiteness of
$X(K)$. -/
theorem bombieriLangFor_iff_finite_rationalPoint_of_isCurveOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K] :
    BombieriLangFor K X ↔ Finite ((X ↘ Spec (.of K)).RationalPoint K) := by
  have : IsNoetherian X := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian K X
  have hdim : topologicalKrullDim X = 1 :=
    _root_.AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  have : Nontrivial X := nontrivial_of_topologicalKrullDim_eq_pos le_rfl hdim
  constructor
  · rintro ⟨Z, hZcl, hZne, hsub⟩
    have hZfin : Z.Finite :=
      Scheme.finite_of_isClosed_ne_univ_of_topologicalKrullDim_le_one hdim.le hZcl hZne
    have hsub_fin : (rationalPointSet K X).Finite := hZfin.subset hsub
    have hinj : Function.Injective (fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
        p.hom (IsLocalRing.closedPoint K)) :=
      fun _ _ h ↦ _root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.eq_iff_closedPoint_eq.mpr h
    exact @Finite.of_injective _ _ hsub_fin.to_subtype (Set.rangeFactorization _)
      (fun _ _ h ↦ hinj (congrArg Subtype.val h))
  · intro hfin
    have hSfin : (Set.univ : Set ((X ↘ Spec (.of K)).RationalPoint K)).Finite := Set.finite_univ
    obtain ⟨hWcl, hWne⟩ :=
      isClosed_and_ne_univ_union_finite_closedPoints isClosed_empty
        (Set.empty_ne_univ (α := X)) hSfin
    refine ⟨∅ ∪ (fun p : (X ↘ Spec (.of K)).RationalPoint K ↦
        p.hom (IsLocalRing.closedPoint K)) '' Set.univ, hWcl, hWne, ?_⟩
    rintro x ⟨p, rfl⟩
    exact Or.inr ⟨p, Set.mem_univ p, rfl⟩

private lemma finite_rationalPoint_fiber_of_locallyOfFiniteType (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (L : Type u) [Field L] [Algebra K L] [Module.Finite K L] (z : X) :
    {p : (X ↘ Spec (.of K)).RationalPoint L |
      p.hom (IsLocalRing.closedPoint L) = z}.Finite := by
  by_cases hne : ∃ p₀ : (X ↘ Spec (.of K)).RationalPoint L,
      p₀.hom (IsLocalRing.closedPoint L) = z
  · obtain ⟨p₀, hp₀⟩ := hne
    have hfin_res : FiniteDimensional K
        (X.residueField (p₀.hom (IsLocalRing.closedPoint L))) :=
      p₀.finiteDimensional_residueField_of_isAlgebraic
    let z₀ : X := p₀.hom (IsLocalRing.closedPoint L)
    let ψ : (X.residueField z₀ →ₐ[K] L) → (X ↘ Spec (.of K)).RationalPoint L :=
      fun φ ↦ Scheme.rationalPointEquivSigmaAlgHom.symm ⟨z₀, φ⟩
    refine (Set.finite_range ψ).subset fun p hp ↦ ?_
    have hpz : p.hom (IsLocalRing.closedPoint L) = z₀ := hp.trans hp₀.symm
    let σ := Scheme.rationalPointEquivSigmaAlgHom p
    have hσ : σ.1 = z₀ := hpz
    have hpair : (⟨z₀, hσ ▸ σ.2⟩ : Σ q : X, (X.residueField q →ₐ[K] L)) = σ := by
      rcases σ with ⟨q, φ⟩
      dsimp at hσ
      subst hσ
      rfl
    refine ⟨hσ ▸ σ.2, ?_⟩
    dsimp [ψ]
    rw [hpair]
    exact Scheme.rationalPointEquivSigmaAlgHom.symm_apply_apply p
  · have hzero :
        ({p : (X ↘ Spec (.of K)).RationalPoint L |
          p.hom (IsLocalRing.closedPoint L) = z} : Set _) = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ hne ⟨p, hp⟩
    rw [hzero]
    exact Set.finite_empty

/-- **Curve ($d = 1$) specialization of Strong Bombieri--Lang**: on any curve $X / K$
(`X.IsCurveOver K`), `StrongBombieriLangFor K X` is equivalent to finiteness of $X(L)$ for every
finite extension $L / K$. -/
theorem strongBombieriLangFor_iff_forall_finite_rationalPoint_of_isCurveOver (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K] :
    StrongBombieriLangFor K X ↔
      ∀ (L : Type u) [Field L] [Algebra K L] [Module.Finite K L],
        Finite ((X ↘ Spec (.of K)).RationalPoint L) := by
  have : IsNoetherian X := _root_.AlgebraicGeometry.Scheme.IsCurveOver.isNoetherian K X
  have hdim : topologicalKrullDim X = 1 :=
    _root_.AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one K
  constructor
  · rintro ⟨Z, hZcl, hZne, hfin⟩ L _ _ _
    have hZfin : Z.Finite :=
      Scheme.finite_of_isClosed_ne_univ_of_topologicalKrullDim_le_one hdim.le hZcl hZne
    have hmemZ :
        {p : (X ↘ Spec (.of K)).RationalPoint L |
          p.hom (IsLocalRing.closedPoint L) ∈ Z}.Finite :=
      (hZfin.biUnion fun z _ ↦ finite_rationalPoint_fiber_of_locallyOfFiniteType K X L z).subset
        fun p hp ↦ Set.mem_biUnion hp rfl
    rw [← Set.finite_univ_iff]
    exact (hmemZ.union (hfin L)).subset fun p _ ↦ em _
  · intro _
    exact ⟨∅, isClosed_empty, Set.empty_ne_univ, fun _ _ _ _ ↦ Set.toFinite _⟩

end BombieriLang

end PaperLib.AlgebraicGeometry

/-! ### Part 5: Domain-Authentic `[Nontrivial]` Witnesses on $\mathbb{P}^1$ -/

namespace PaperLib.AlgebraicGeometry.projectiveLine

section AmpleModuloWitnesses

open TauCeti.AlgebraicGeometry.projectiveLine

variable (K : Type u) [Field K]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- Positive `[Nontrivial]` witness on $\mathbb{P}^1_K$: $1 \otimes [\mathcal{O}(1)]$ is ample
modulo $\emptyset$ (hence modulo any subset $E$). -/
theorem isAmpleModulo_twistingSheaf_one (E : Set (projectiveLine K)) :
    LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (mk
        (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K)))) E :=
  LineBundleClass.isAmpleModulo_tmul_of_isAmple (isAmple_twistingSheaf_one K) E

/-- Boundary negative witness on $\mathbb{P}^1_K$: the trivial class
$0 = 1 \otimes [\mathcal{O}(0)]$ is not ample modulo any proper subset
$E \subsetneq \mathbb{P}^1_K$. -/
theorem not_isAmpleModulo_zero_of_ne_univ {E : Set (projectiveLine K)} (hE : E ≠ Set.univ) :
    ¬ LineBundleClass.IsAmpleModulo
      (0 : ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) E := by
  intro h
  rw [LineBundleClass.isAmpleModulo_iff, augmentedBaseLocus_zero] at h
  exact hE (Set.eq_univ_of_univ_subset h)

/-- Negative witness on $\mathbb{P}^1_K$: $1 \otimes [\mathcal{O}(-1)]$ is not ample modulo any
proper subset $E \subsetneq \mathbb{P}^1_K$. -/
theorem not_isAmpleModulo_twistingSheaf_neg_one_of_ne_univ {E : Set (projectiveLine K)}
    (hE : E ≠ Set.univ) :
    ¬ LineBundleClass.IsAmpleModulo
      ((1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (mk
        (⟨Proj.twistingSheaf 𝒜 (-1), inferInstance⟩ :
          InvertibleSheaf (projectiveLine K)))) E := by
  intro h
  rw [LineBundleClass.isAmpleModulo_iff, augmentedBaseLocus_twistingSheaf_neg_one] at h
  exact hE (Set.eq_univ_of_univ_subset h)

end AmpleModuloWitnesses

end PaperLib.AlgebraicGeometry.projectiveLine

namespace PaperLib.AlgebraicGeometry

section ProjectiveLineSharpness

/-- Over any field $K$, $\mathbb{P}^1_K$ is **not** of general type of dimension $1$ (since its
canonical class is $[\mathcal{O}(-2)]$, which has volume $0$). -/
theorem not_isOfGeneralType_projectiveLine (K : Type u) [Field K] :
    ¬ Scheme.IsOfGeneralType K (projectiveLine K) 1 := by
  rw [Scheme.isOfGeneralType_iff_canonicalClass_isBig,
    _root_.AlgebraicGeometry.canonicalClass_projectiveLine K]
  have hcls : mk
      (⟨Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) (-2),
        inferInstance⟩ : InvertibleSheaf (projectiveLine K)) =
      LineBundleClass.projTwistingClass K (Fin 2 → K) (-2) :=
    (LineBundleClass.projTwistingClass_def K (Fin 2 → K) (-2)).symm
  rw [hcls, LineBundleClass.isBig_projTwistingClass_iff K (Pi.basisFun K (Fin 2)) (le_rfl : 1 ≤ 1)
    (by simp : Fintype.card (Fin 2) = 1 + 1) (-2)]
  omega

/-- **Sharpness of the general-type hypothesis in Bombieri--Lang**: over any infinite field $K$,
the $K$-rational points of $\mathbb{P}^1_K$ are Zariski dense, so `NotZariskiDenseRationalPoints`
(and hence `BombieriLangFor` and `StrongBombieriLangFor`) fails. -/
theorem not_notZariskiDenseRationalPoints_projectiveLine (K : Type u) [Field K] [Infinite K] :
    ¬ NotZariskiDenseRationalPoints K (projectiveLine K) := by
  intro h
  have hfin : Finite ((projectiveLine K ↘ Spec (.of K)).RationalPoint K) :=
    (bombieriLangFor_iff_finite_rationalPoint_of_isCurveOver K (projectiveLine K)).mp h
  have hinf : Infinite ((projectiveLine K ↘ Spec (.of K)).RationalPoint K) :=
    _root_.AlgebraicGeometry.infinite_rationalPoint_projectiveLine K
  exact not_finite ((projectiveLine K ↘ Spec (.of K)).RationalPoint K)

/-- Over $\mathbb{Q}$, $\mathbb{P}^1_{\mathbb{Q}}$ fails `BombieriLangFor`. -/
theorem not_bombieriLangFor_projectiveLine_rat :
    ¬ BombieriLangFor ℚ (projectiveLine ℚ) :=
  not_notZariskiDenseRationalPoints_projectiveLine ℚ

/-- Over $\mathbb{Q}$, $\mathbb{P}^1_{\mathbb{Q}}$ fails `StrongBombieriLangFor`. -/
theorem not_strongBombieriLangFor_projectiveLine_rat :
    ¬ StrongBombieriLangFor ℚ (projectiveLine ℚ) := by
  intro h
  have hfin : Finite ((projectiveLine ℚ ↘ Spec (.of ℚ)).RationalPoint ℚ) :=
    (strongBombieriLangFor_iff_forall_finite_rationalPoint_of_isCurveOver ℚ
      (projectiveLine ℚ)).mp h ℚ
  have hinf : Infinite ((projectiveLine ℚ ↘ Spec (.of ℚ)).RationalPoint ℚ) :=
    _root_.AlgebraicGeometry.infinite_rationalPoint_projectiveLine ℚ
  exact not_finite ((projectiveLine ℚ ↘ Spec (.of ℚ)).RationalPoint ℚ)

end ProjectiveLineSharpness

end PaperLib.AlgebraicGeometry
