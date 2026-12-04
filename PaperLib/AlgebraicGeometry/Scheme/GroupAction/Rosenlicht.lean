module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen
public import PaperLib.Topology.Constructions.Quotient.GeometricQuotient
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.RingTheory.FiniteType.PointSeparation

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Subfield Finite Generation and Rosenlicht's Rational Quotient Theorem

This module develops the algebraic and geometric core of Rosenlicht's rational quotient theorem:

1. **Subfield finite generation**: every intermediate field $E$ of a finitely generated field
   extension $K / k$ (`Algebra.EssFiniteType k K`) is itself finitely generated over $k$
   (`PaperLib.IntermediateField.fg_of_essFiniteType`,
   `PaperLib.Algebra.EssFiniteType.of_intermediateField`). Consequently, for any monoid $M$ acting
   on $K$ by $k$-algebra endomorphisms, the invariant function field $K^M$
   (`FixedPoints.intermediateField`) is finitely generated over $k$
   (`PaperLib.FixedPoints.fg_intermediateField_of_essFiniteType`).
2. **Algebraic geometric quotients**:
   `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient` captures a $G$-invariant
   surjective open (hence Zariski-quotient) morphism $\pi \colon X \to Y$ of schemes whose fibers
   are single $G$-orbits and whose pullback identifies $\Gamma(Y, V)$ with the $G$-invariants of
   $\Gamma(X, \pi^{-1}(V))$ on every open $V \subseteq Y$, together with its topological
   quotient-map, orbit-homeomorphism, dominance, and invariant-function-field consequences.
3. **Invariant subspace descent, echelon rational invariants, and Rosenlicht separation**:
   - **Invariant subspace descent**
     (`PaperLib.Submodule.exists_span_eq_fixedPoints_of_smul_invariant`): for any group $G$ acting
     on a field extension $K / k$ by $k$-algebra automorphisms and any $G$-invariant $K$-subspace
     $J \subseteq K \otimes_k M$ (with respect to the base-change action on $K$), $J$ is spanned
     over $K$ by $J \cap (K^G \otimes_k M)$.
   - **Matrix echelon rational invariants** (`PaperLib.Matrix.echelonRatio`): for any matrix $M$
     over an integral domain $A$ with generic rank $r$ and a nonvanishing $r \times r$ minor
     $\Delta = \det M_{I, J} \neq 0$, the reduced row-echelon ratios over $\mathrm{Frac}(A)$
     completely classify the kernel $\ker M(\varphi)$ at every field specialization
     $\varphi \colon A \to k$ with $\varphi(\Delta) \neq 0$
     (`PaperLib.Matrix.ker_mulVecLin_eq_iff_echelonRatio_eq`).
   - **Orbit-annihilator invariants and Rosenlicht rational quotients**: for an algebraic action of
     a reduced finite-type affine $k$-group $H = \mathrm{Spec}\,B$ on an affine $k$-variety
     $X = \mathrm{Spec}\,A$ over an algebraically closed field $k$ (given by a coaction
     $\rho \colon A \to B \otimes_k A$ compatible with $G \curvearrowright A$), the echelon ratios
     associated to any finite family of regular functions lie in $\mathrm{Frac}(A)^G$ and separate
     orbit-annihilator subspaces on $D(\Delta)$; combining this with subfield finite generation
     produces a finitely generated invariant subalgebra $A_0 \subseteq \mathrm{Frac}(A)^G$ with
     $\mathrm{Frac}(A_0) = \mathrm{Frac}(A)^G$ and a nonempty $G$-invariant Zariski-open subset
     on which the rational quotient map separates generic orbit-annihilator subspaces.
4. **Positive and negative witnesses**:
   - The scaling action of $k^\times$ on $\mathbb{A}^2_k$ admits no global geometric quotient into
     any $T_1$ space (when $k$ is a topological field whose units accumulate at $0$, e.g.
     $\mathbb{R}$ or $\mathbb{C}$), while on the dense $k^\times$-invariant open
     $\Omega = \{(x, y) \mid y \neq 0\}$ the ratio map $(x, y) \mapsto x / y$ is an open
     geometric quotient onto $k$ with explicit section $q \mapsto (q, 1)$.
   - For the non-algebraic action of $\mathbb{Z}$ on $k(X)$ by $n \cdot f(X) = f(2^n X)$ over a
     field $k$ of characteristic zero, the invariant function field is trivial
     ($k(X)^{\mathbb{Z}} = k$), whereas every cofinite subset of $k$ meets infinitely many
     $\mathbb{Z}$-orbits under $n \cdot z = 2^n z$.

## Main definitions

- `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient.orbitHomeomorph`: algebraic
  geometric quotients of schemes and their induced Zariski orbit-space homeomorphism.
- `PaperLib.Matrix.echelonNumer`, `PaperLib.Matrix.echelonRatio`: reduced row-echelon numerator
  and rational echelon matrices over an integral domain.
- `PaperLib.AlgebraicGeometry.orbitAnnihilator`: orbit-annihilator subspaces for finite tuples of
  regular functions.
- `PaperLib.MulAction.unitsScalingChart`, `PaperLib.MulAction.zpowTwoAction`: scaling chart on
  $\mathbb{A}^2_k$ and non-algebraic dyadic scaling action of $\mathbb{Z}$.

## Main results

- `PaperLib.IntermediateField.fg_of_essFiniteType`,
  `PaperLib.Algebra.EssFiniteType.of_intermediateField`,
  `PaperLib.FixedPoints.fg_intermediateField_of_essFiniteType`,
  `PaperLib.IntermediateField.fg_fixedField_of_essFiniteType`: finite generation of arbitrary
  intermediate fields and invariant subfields of finitely generated field extensions.
- `PaperLib.AlgebraicGeometry.Scheme.isAlgebraicGeometricQuotient_def`,
  `PaperLib.AlgebraicGeometry.Scheme.isAlgebraicGeometricQuotient_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient.isQuotientMap`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient.isDominant`,
  `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient.functionFieldMap_fixed`:
  quotient-map, dominance, and invariant function-field properties of algebraic geometric quotients.
- `PaperLib.Submodule.exists_span_eq_fixedPoints_of_smul_invariant`: invariant subspace descent
  for $G$-invariant $K$-subspaces of $K \otimes_k M$.
- `PaperLib.Matrix.ker_mulVecLin_eq_iff_echelonRatio_eq`: reduced echelon rational invariants
  classifying specialization kernels away from a maximal minor.
- `PaperLib.AlgebraicGeometry.exists_echelon_invariants_separating_orbitAnnihilator`,
  `PaperLib.AlgebraicGeometry.exists_rosenlicht_invariant_subalgebra`: orbit-annihilator echelon
  invariants and Rosenlicht rational quotient subalgebras.
- `PaperLib.MulAction.isGeometricQuotient_unitsScaling_ratio`,
  `PaperLib.MulAction.isOpenMap_unitsScaling_ratio`,
  `PaperLib.MulAction.not_exists_continuous_isGeometricQuotient_unitsScaling_t1`,
  `PaperLib.RatFunc.eq_C_of_smul_two_invariant`,
  `PaperLib.MulAction.infinite_orbits_zpow_two_of_cofinite`: positive and negative Rosenlicht
  witnesses.

## References

* M. Rosenlicht, *Some Basic Theorems on Algebraic Groups*, Amer. J. Math. **78** (1956),
  401–443, doi:10.2307/2372523.
* T. A. Springer, *Linear Algebraic Groups*, Birkhäuser, Boston, 1998,
  doi:10.1007/978-0-8176-4840-4.
* A. Borel, *Linear Algebraic Groups*, Springer, New York, 1991,
  doi:10.1007/978-1-4612-0941-6.
* I. Dolgachev, *Lectures on Invariant Theory*, Cambridge University Press, 2003,
  doi:10.1017/cbo9780511615436.
-/

public section

open IntermediateField CategoryTheory TopologicalSpace TensorProduct
open AlgebraicGeometry hiding IsReduced
open MulAction
open scoped Matrix

namespace PaperLib

section SubfieldFiniteGeneration

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private lemma finTrdeg_of_intermediateField [FinTrdeg k K] (E : IntermediateField k K) :
    FinTrdeg k E := by
  rw [finTrdeg_iff_trdeg, ← Cardinal.lift_lt_aleph0]
  exact (lift_trdeg_le_of_injective E.val E.val.injective).trans_lt
    (Cardinal.lift_lt_aleph0.mpr (trdeg_lt_aleph0 k K))

/-- If `E` is an intermediate field of `K / k` and `E / k` is algebraic while `K / k` is
essentially of finite type, then `E` is finitely generated over `k`. -/
private theorem fg_of_essFiniteType_of_isAlgebraic [Algebra.EssFiniteType k K]
    (E : IntermediateField k K) [Algebra.IsAlgebraic k E] : E.FG := by
  classical
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp k E K
  obtain ⟨T, hT⟩ := exists_finset_isTranscendenceBasis E K
  let F₀ : IntermediateField k K := adjoin k (T : Set K)
  let F : IntermediateField F₀ K := adjoin F₀ (E : Set K)
  let ET : IntermediateField E K := adjoin E (Set.range ((↑) : T → K))
  have hET_mem : ∀ x : K, x ∈ ET ↔ x ∈ F := fun x ↦ by
    have h₁ : ET.restrictScalars k = E ⊔ F₀ := by
      dsimp only [ET]; rw [Subtype.range_coe, IntermediateField.restrictScalars_adjoin_eq_sup]
    have h₂ : F.restrictScalars k = E ⊔ F₀ := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup, sup_comm, adjoin_self]
    change x ∈ ET.restrictScalars k ↔ x ∈ F.restrictScalars k; rw [h₁, h₂]
  have : Algebra.IsAlgebraic F₀ F := IntermediateField.isAlgebraic_adjoin fun y hy ↦
    (((IntermediateField.isAlgebraic_iff (x := (⟨y, hy⟩ : E))).mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨y, hy⟩ : E))).tower_top F₀).isIntegral
  have : Algebra.IsAlgebraic F K := by
    have halg_ET : Algebra.IsAlgebraic ET K := hT.isAlgebraic_field
    let e : ET ≃+* F :=
      { toFun := fun y ↦ ⟨y.1, (hET_mem y.1).mp y.2⟩, invFun := fun y ↦ ⟨y.1, (hET_mem y.1).mpr y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hp⟩ := halg_ET.isAlgebraic x
    exact ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hp⟩
  have : Algebra.IsAlgebraic F₀ K := Algebra.IsAlgebraic.trans F₀ F K
  have : Algebra.EssFiniteType F₀ K := Algebra.EssFiniteType.of_comp k F₀ K
  have : Module.Finite F₀ K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨Y, hY⟩ := IntermediateField.fg_of_noetherian F
  have hY_ratio : ∀ y : Y, ∃ (P Q : MvPolynomial T E),
      (y : K) = MvPolynomial.aeval ((↑) : T → K) P / MvPolynomial.aeval ((↑) : T → K) Q := fun y ↦
    (IntermediateField.mem_adjoin_range_iff E ((↑) : T → K) y.1).mp
      ((hET_mem y.1).mpr (hY ▸ subset_adjoin F₀ (Y : Set K) y.2))
  choose P Q hPQ using hY_ratio
  let coeffs (p : MvPolynomial T E) : Finset K := p.support.image fun m ↦ (p.coeff m : K)
  let S : Finset K := Y.attach.biUnion fun y ↦ coeffs (P y) ∪ coeffs (Q y)
  let E₁ : IntermediateField k K := adjoin k (S : Set K)
  have hE₁_le_E : E₁ ≤ E := adjoin_le_iff.mpr fun x hx ↦ by
    simp only [Finset.coe_biUnion, Finset.coe_union, Set.mem_iUnion, Finset.mem_coe,
      Set.mem_union, coeffs, Finset.mem_image, S] at hx
    rcases hx with ⟨y, _, ⟨m, _, rfl⟩ | ⟨m, _, rfl⟩⟩
    · exact ((P y).coeff m).2
    · exact ((Q y).coeff m).2
  have haeval_mem : ∀ (p : MvPolynomial T E), (∀ m ∈ p.support, (p.coeff m : K) ∈ E₁) →
      MvPolynomial.aeval ((↑) : T → K) p ∈ adjoin E₁ (T : Set K) := fun p hp ↦ by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    exact sum_mem fun m hm ↦ mul_mem
      (IntermediateField.algebraMap_mem (adjoin E₁ (T : Set K)) ⟨(p.coeff m : K), hp m hm⟩)
      (prod_mem fun t _ ↦ pow_mem (subset_adjoin E₁ (T : Set K) t.2) _)
  have hY_sub : (Y : Set K) ⊆ adjoin E₁ (T : Set K) := fun y hy ↦ by
    have hyeq : y = MvPolynomial.aeval ((↑) : T → K) (P ⟨y, hy⟩) /
        MvPolynomial.aeval ((↑) : T → K) (Q ⟨y, hy⟩) := hPQ ⟨y, hy⟩
    change y ∈ adjoin E₁ (T : Set K); rw [hyeq]
    refine div_mem (haeval_mem (P ⟨y, hy⟩) fun m hm ↦ subset_adjoin k (S : Set K) ?_)
      (haeval_mem (Q ⟨y, hy⟩) fun m hm ↦ subset_adjoin k (S : Set K) ?_)
    · simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_union, coeffs, Finset.mem_image]; exact ⟨⟨y, hy⟩, Or.inl ⟨m, hm, rfl⟩⟩
    · simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_attach, true_and,
        Finset.mem_union, coeffs, Finset.mem_image]; exact ⟨⟨y, hy⟩, Or.inr ⟨m, hm, rfl⟩⟩
  have hF_sub_E₁T : ∀ x : K, x ∈ F → x ∈ adjoin E₁ (T : Set K) := by
    have hF₀_le : F₀ ≤ (adjoin E₁ (T : Set K)).restrictScalars k :=
      adjoin_le_iff.mpr (subset_adjoin E₁ (T : Set K))
    exact fun x hx ↦ (show F ≤ IntermediateField.extendScalars hF₀_le by
      rw [← hY, adjoin_le_iff]; exact hY_sub) hx
  have hE_le_E₁ : E ≤ E₁ := fun e he ↦ by
    have he' : e ∈ adjoin E₁ (Set.range ((↑) : T → K)) := by
      simpa [Subtype.range_coe] using hF_sub_E₁T e (subset_adjoin F₀ (E : Set K) he)
    obtain ⟨R, D, hRD⟩ := (IntermediateField.mem_adjoin_range_iff E₁ ((↑) : T → K) e).mp he'
    by_cases hD : MvPolynomial.aeval ((↑) : T → K) D = 0
    · rw [hD, div_zero] at hRD; exact hRD ▸ E₁.zero_mem
    · have hD_ne : D ≠ 0 := fun h0 ↦ hD (by simp [h0])
      let inc : E₁ →+* E := (IntermediateField.inclusion hE₁_le_E).toRingHom
      have haeval_map : ∀ p : MvPolynomial T E₁,
          MvPolynomial.aeval ((↑) : T → K) (MvPolynomial.map inc p) =
            MvPolynomial.aeval ((↑) : T → K) p := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C a => simp [inc]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p t hp => simp [map_mul, hp]
      have h_eq_poly : MvPolynomial.C (⟨e, he⟩ : E) * MvPolynomial.map inc D =
          MvPolynomial.map inc R := hT.1 <| by
        rw [map_mul, MvPolynomial.aeval_C, haeval_map, haeval_map]
        change e * MvPolynomial.aeval ((↑) : T → K) D = MvPolynomial.aeval ((↑) : T → K) R
        rw [hRD, div_mul_cancel₀ _ hD]
      obtain ⟨m, hm⟩ : ∃ m, D.coeff m ≠ 0 := by
        by_contra! hall; exact hD_ne (MvPolynomial.ext D 0 fun m ↦ by simpa using hall m)
      have hcoeff := congrArg (fun p ↦ p.coeff m) h_eq_poly
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at hcoeff
      have he_eq : e = (R.coeff m : K) / (D.coeff m : K) :=
        (eq_div_iff (fun h0 ↦ hm (Subtype.ext h0))).mpr (congrArg Subtype.val hcoeff)
      exact he_eq ▸ E₁.div_mem (R.coeff m).2 (D.coeff m).2
  exact le_antisymm hE_le_E₁ hE₁_le_E ▸ ⟨S, rfl⟩

/-- **Subfield finite generation**: every intermediate field of a finitely generated field
extension $K / k$ is itself finitely generated over $k$. -/
theorem IntermediateField.fg_of_essFiniteType [Algebra.EssFiniteType k K]
    (E : IntermediateField k K) : E.FG := by
  classical
  have : FinTrdeg k E := finTrdeg_of_intermediateField E
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis k E
  let k₀ : IntermediateField k K := adjoin k ((↑) '' (B : Set E) : Set K)
  have hk₀_le_E : k₀ ≤ E := adjoin_le_iff.mpr fun _ ⟨b, _, h⟩ ↦ h ▸ b.2
  have : Algebra.EssFiniteType k₀ K := Algebra.EssFiniteType.of_comp k k₀ K
  let E_over_k₀ : IntermediateField k₀ K := IntermediateField.extendScalars hk₀_le_E
  let kB : IntermediateField k E := adjoin k (Set.range ((↑) : B → E))
  have hkB_map : ∀ y : E, y ∈ kB ↔ (y : K) ∈ k₀ := fun y ↦ by
    have hmap : kB.map E.val = k₀ := by
      dsimp only [kB]; rw [IntermediateField.adjoin_map, Subtype.range_coe]; rfl
    rw [← hmap]; exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz⟩
  have : Algebra.IsAlgebraic k₀ E_over_k₀ := by
    have halg_E : Algebra.IsAlgebraic kB E := hB.isAlgebraic_field
    let e : kB ≃+* k₀ :=
      { toFun := fun x ↦ ⟨x.1.1, (hkB_map x.1).mp x.2⟩
        invFun := fun x ↦ ⟨⟨x.1, hk₀_le_E x.2⟩, (hkB_map ⟨x.1, hk₀_le_E x.2⟩).mpr x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hp⟩ := halg_E.isAlgebraic (⟨x.1, x.2⟩ : E)
    refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, Subtype.ext ?_⟩
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range, e] using
      congrArg Subtype.val hp
  obtain ⟨S, hS⟩ := fg_of_essFiniteType_of_isAlgebraic E_over_k₀
  refine ⟨B.image Subtype.val ∪ S, ?_⟩
  calc adjoin k ((B.image Subtype.val ∪ S : Finset K) : Set K)
      = adjoin k (((↑) '' (B : Set E) : Set K) ∪ (S : Set K)) := by
          rw [Finset.coe_union, Finset.coe_image]
    _ = adjoin k ((k₀ : Set K) ∪ (S : Set K)) := by
          rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union, adjoin_self]
    _ = (adjoin k₀ (S : Set K)).restrictScalars k :=
          (IntermediateField.restrictScalars_adjoin k k₀ (S : Set K)).symm
    _ = E_over_k₀.restrictScalars k := by rw [hS]
    _ = E := rfl

/-- Every intermediate field of a field extension essentially of finite type is itself essentially
of finite type over the base field. -/
theorem Algebra.EssFiniteType.of_intermediateField [Algebra.EssFiniteType k K]
    (E : IntermediateField k K) : Algebra.EssFiniteType k E :=
  IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_of_essFiniteType E)

/-- For any monoid acting by $k$-algebra endomorphisms on a finitely generated field extension
$K / k$, the fixed intermediate field $K^M$ is finitely generated over $k$. -/
theorem FixedPoints.fg_intermediateField_of_essFiniteType [Algebra.EssFiniteType k K]
    (M : Type*) [Monoid M] [MulSemiringAction M K] [SMulCommClass M k K] :
    (FixedPoints.intermediateField (F := k) (E := K) M).FG :=
  IntermediateField.fg_of_essFiniteType _

/-- For any subgroup $H \le \mathrm{Aut}_k(K)$ of $k$-automorphisms of a finitely generated field
extension $K / k$, the fixed field $K^H$ is finitely generated over $k$. -/
theorem IntermediateField.fg_fixedField_of_essFiniteType [Algebra.EssFiniteType k K]
    (H : Subgroup (K ≃ₐ[k] K)) : (IntermediateField.fixedField H).FG :=
  IntermediateField.fg_of_essFiniteType _

end SubfieldFiniteGeneration

/-! ### Algebraic geometric quotients of schemes -/

namespace AlgebraicGeometry

section AlgebraicGeometricQuotient

universe u v

variable {X Y : Scheme.{u}} {G : Type v} [Group G] (σ : G →* Aut X)

/-- The preimage of any open subset of $Y$ under a $G$-invariant scheme morphism $\pi : X \to Y$ is
a $G$-invariant open subset of $X$. -/
theorem Scheme.Opens.isInvariant_preimage_of_invariant {π : X ⟶ Y}
    (hinv : ∀ g : G, (σ g).asIso.hom ≫ π = π) (V : Y.Opens) :
    (π ⁻¹ᵁ V).IsInvariant σ := by
  refine Scheme.Opens.isInvariant_iff.mpr fun g ↦ ?_
  rw [← Scheme.Hom.comp_preimage, hinv g]

/-- A morphism of schemes $\pi : X \to Y$ is an **algebraic geometric quotient** for a group action
$\sigma : G \to \mathrm{Aut}(X)$ if:
1. $\pi$ is $G$-invariant ($\pi \circ \sigma(g) = \pi$ for all $g \in G$),
2. $\pi$ is an open map on underlying Zariski spaces,
3. on underlying points with the action `TauCeti.SchemeInertia.pointMulAction σ`, $\pi$ is a
   geometric quotient (surjective, with fibers equal to single $G$-orbits), and
4. for every open $V \subseteq Y$, pullback $\pi^\# : \Gamma(Y, V) \to \Gamma(X, \pi^{-1}(V))$ is
   injective with image equal to the fixed subring $\Gamma(X, \pi^{-1}(V))^G$. -/
@[expose] def Scheme.IsAlgebraicGeometricQuotient (π : X ⟶ Y) : Prop :=
  ∃ hinv : ∀ g : G, (σ g).asIso.hom ≫ π = π,
    IsOpenMap π ∧
    (let _ := TauCeti.SchemeInertia.pointMulAction σ;
      MulAction.IsGeometricQuotient G π) ∧
    ∀ V : Y.Opens,
      Function.Injective (π.app V).hom ∧
      (π.app V).hom.range =
        let _ := Scheme.sectionsMulSemiringAction σ
          (Scheme.Opens.isInvariant_preimage_of_invariant σ hinv V)
        FixedPoints.subring Γ(X, π ⁻¹ᵁ V) G

/-- Explicit equational unfolding of
`PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient`. -/
theorem Scheme.isAlgebraicGeometricQuotient_def (π : X ⟶ Y) :
    Scheme.IsAlgebraicGeometricQuotient σ π =
      (∃ hinv : ∀ g : G, (σ g).asIso.hom ≫ π = π,
        IsOpenMap π ∧
        (let _ := TauCeti.SchemeInertia.pointMulAction σ;
          MulAction.IsGeometricQuotient G π) ∧
        ∀ V : Y.Opens,
          Function.Injective (π.app V).hom ∧
          (π.app V).hom.range =
            let _ := Scheme.sectionsMulSemiringAction σ
              (Scheme.Opens.isInvariant_preimage_of_invariant σ hinv V)
            FixedPoints.subring Γ(X, π ⁻¹ᵁ V) G) :=
  rfl

/-- Characterization of `PaperLib.AlgebraicGeometry.Scheme.IsAlgebraicGeometricQuotient`. -/
theorem Scheme.isAlgebraicGeometricQuotient_iff {π : X ⟶ Y} :
    Scheme.IsAlgebraicGeometricQuotient σ π ↔
      ∃ hinv : ∀ g : G, (σ g).asIso.hom ≫ π = π,
        IsOpenMap π ∧
        (let _ := TauCeti.SchemeInertia.pointMulAction σ;
          MulAction.IsGeometricQuotient G π) ∧
        ∀ V : Y.Opens,
          Function.Injective (π.app V).hom ∧
          (π.app V).hom.range =
            let _ := Scheme.sectionsMulSemiringAction σ
              (Scheme.Opens.isInvariant_preimage_of_invariant σ hinv V)
            FixedPoints.subring Γ(X, π ⁻¹ᵁ V) G :=
  Iff.rfl

namespace Scheme.IsAlgebraicGeometricQuotient

variable {σ} {π : X ⟶ Y}

/-- An algebraic geometric quotient morphism is $G$-invariant. -/
theorem comp_eq (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) (g : G) :
    (σ g).asIso.hom ≫ π = π :=
  hπ.elim fun hinv _ ↦ hinv g

/-- An algebraic geometric quotient morphism is open on underlying Zariski spaces. -/
theorem isOpenMap (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) : IsOpenMap π :=
  hπ.elim fun _ h ↦ h.1

/-- The underlying map of an algebraic geometric quotient is a set-theoretic geometric quotient. -/
theorem isGeometricQuotient (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) :
    let _ := TauCeti.SchemeInertia.pointMulAction σ
    MulAction.IsGeometricQuotient G π :=
  hπ.elim fun _ h ↦ h.2.1

/-- An algebraic geometric quotient is surjective on underlying points. -/
theorem surjective (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) : Function.Surjective π :=
  let _ := TauCeti.SchemeInertia.pointMulAction σ
  hπ.isGeometricQuotient.surjective

/-- An algebraic geometric quotient is a Zariski topological quotient map. -/
theorem isQuotientMap (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) :
    Topology.IsQuotientMap π :=
  hπ.isOpenMap.isQuotientMap π.continuous hπ.surjective

/-- An algebraic geometric quotient induces a canonical homeomorphism $X / G \simeq_t Y$ for the
Zariski quotient topology. -/
noncomputable def orbitHomeomorph (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) :
    let _ := TauCeti.SchemeInertia.pointMulAction σ
    orbitRel.Quotient G X ≃ₜ Y :=
  let _ := TauCeti.SchemeInertia.pointMulAction σ
  hπ.isGeometricQuotient.orbitHomeomorph hπ.isQuotientMap

/-- Evaluating `orbitHomeomorph` on an orbit class recovers $\pi(x)$. -/
@[simp]
theorem orbitHomeomorph_mk (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) (x : X) :
    let _ := TauCeti.SchemeInertia.pointMulAction σ
    hπ.orbitHomeomorph ⟦x⟧ = π x :=
  let _ := TauCeti.SchemeInertia.pointMulAction σ
  hπ.isGeometricQuotient.orbitHomeomorph_mk hπ.isQuotientMap x

/-- An algebraic geometric quotient is a dominant morphism of schemes. -/
theorem isDominant (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) : IsDominant π :=
  ⟨hπ.surjective.denseRange⟩

/-- Pullback of sections along an algebraic geometric quotient is injective on every open. -/
theorem app_injective (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) (V : Y.Opens) :
    Function.Injective (π.app V).hom :=
  hπ.elim fun _ h ↦ (h.2.2 V).1

/-- Pullback of sections along an algebraic geometric quotient identifies $\Gamma(Y, V)$ with the
$G$-invariant sections on $\pi^{-1}(V)$. -/
theorem app_range (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) (V : Y.Opens) :
    (π.app V).hom.range =
      let _ := Scheme.sectionsMulSemiringAction σ
        (Scheme.Opens.isInvariant_preimage_of_invariant σ hπ.comp_eq V)
      FixedPoints.subring Γ(X, π ⁻¹ᵁ V) G := by
  obtain ⟨_, _, _, hsec⟩ := hπ
  exact (hsec V).2

/-- For an integral scheme $X$ with $G$-action $\sigma$, every algebraic geometric quotient
$\pi : X \to Y$ into an integral scheme $Y$ sends $K(Y)$ into the $G$-fixed subfield of $K(X)$
(under the action of $\sigma$ on the function field). -/
theorem functionFieldMap_fixed [IsIntegral X] [IsIntegral Y]
    (hπ : Scheme.IsAlgebraicGeometricQuotient σ π) (g : G) (f : Y.functionField) :
    have : IsDominant π := hπ.isDominant
    have : IsDominant (σ g).asIso.hom := ⟨(σ g).asIso.schemeIsoToHomeo.surjective.denseRange⟩
    (σ g).asIso.hom.functionFieldMap (π.functionFieldMap f) = π.functionFieldMap f := by
  have : IsDominant π := hπ.isDominant
  have : IsDominant (σ g).asIso.hom := ⟨(σ g).asIso.schemeIsoToHomeo.surjective.denseRange⟩
  have hcomp : ((σ g).asIso.hom ≫ π).functionFieldMap =
      π.functionFieldMap ≫ (σ g).asIso.hom.functionFieldMap :=
    Scheme.Hom.functionFieldMap_comp (σ g).asIso.hom π
  have heq : ((σ g).asIso.hom ≫ π).functionFieldMap = π.functionFieldMap :=
    (Scheme.Hom.eq_functionFieldMap_iff π _).mpr <|
      (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk ((σ g).asIso.hom ≫ π)).trans
        (by rw [hπ.comp_eq g])
  exact congr($(hcomp.symm.trans heq) f)

end Scheme.IsAlgebraicGeometricQuotient

end AlgebraicGeometricQuotient

end AlgebraicGeometry

/-! ### Invariant subspace descent and reduced echelon rational invariants -/

section InvariantSubspaceDescent

open TensorProduct

/-- **Invariant subspace descent**: let a group $G$ act by $k$-algebra automorphisms on a field
extension $K / k$, and let $M$ be any $k$-vector space. If $J \subseteq K \otimes_k M$ is a
$K$-subspace stable under the base-change action $(g \otimes \mathrm{id}_M)$ of $G$, then $J$ is
spanned over $K$ by its $G$-invariant elements
$J \cap \mathrm{im}(K^G \otimes_k M \to K \otimes_k M)$. -/
theorem Submodule.exists_span_eq_fixedPoints_of_smul_invariant
    {k K M G : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup M] [Module k M] [Group G] [MulSemiringAction G K] [SMulCommClass G k K]
    (J : Submodule K (K ⊗[k] M))
    (hJ : ∀ (g : G) (x : K ⊗[k] M), x ∈ J →
      (TensorProduct.map (MulSemiringAction.toAlgHom k K g).toLinearMap LinearMap.id) x ∈ J) :
    Submodule.span K
      {w : K ⊗[k] M | w ∈ J ∧
        ∀ g : G,
          (TensorProduct.map (MulSemiringAction.toAlgHom k K g).toLinearMap LinearMap.id) w =
            w} = J := by
  classical
  let gMap (g : G) : (K ⊗[k] M) →ₗ[k] (K ⊗[k] M) :=
    TensorProduct.map (MulSemiringAction.toAlgHom k K g).toLinearMap LinearMap.id
  have hgMap_tmul : ∀ (g : G) (c : K) (m : M), gMap g (c ⊗ₜ[k] m) = (g • c) ⊗ₜ[k] m :=
    fun _ _ _ ↦ rfl
  let bM := Module.Basis.ofVectorSpace k M
  let bKM : Module.Basis (Module.Basis.ofVectorSpaceIndex k M) K (K ⊗[k] M) := bM.baseChange K
  let q : (K ⊗[k] M) →ₗ[K] (K ⊗[k] M) ⧸ J := J.mkQ
  have hspanQ : ⊤ ≤ Submodule.span K (Set.range (q ∘ bKM)) := by
    intro y _
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
    rw [Set.range_comp]
    exact Submodule.apply_mem_span_image_of_mem_span q (by rw [bKM.span_eq]; trivial)
  obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent K (Set.range (q ∘ bKM))
  let bQ : Module.Basis I K ((K ⊗[k] M) ⧸ J) := Module.Basis.mk hI_li
    (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span]; exact hspanQ)
  choose idx hidx using (fun i : I ↦ hI_sub i.2 : ∀ i : I, ∃ a, q (bKM a) = i.1)
  have hbQ_apply : ∀ i : I, bQ i = q (bKM (idx i)) := fun i ↦ by
    rw [Module.Basis.mk_apply]; exact (hidx i).symm
  let w (α : Module.Basis.ofVectorSpaceIndex k M) : K ⊗[k] M :=
    bKM α - ∑ i ∈ (bQ.repr (q (bKM α))).support, (bQ.repr (q (bKM α)) i) • bKM (idx i)
  have hw_mem : ∀ α, w α ∈ J := fun α ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change q (w α) = 0
    simp only [w, map_sub, map_sum, map_smul, ← hbQ_apply]
    have hsum := bQ.linearCombination_repr (q (bKM α))
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
    rw [hsum, sub_self]
  have hgMap_bKM : ∀ (g : G) (α), gMap g (bKM α) = bKM α := fun g α ↦ by
    simp only [bKM, Module.Basis.baseChange_apply, hgMap_tmul, smul_one]
  have hgMap_smul_bKM : ∀ (g : G) (c : K) (α), gMap g (c • bKM α) = (g • c) • bKM α :=
    fun g c α ↦ by
      simp only [bKM, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        hgMap_tmul]
  have hw_fixed : ∀ (α) (g : G), gMap g (w α) = w α := by
    intro α g
    let coeffs := bQ.repr (q (bKM α))
    have hgw_eq : gMap g (w α) = bKM α - ∑ i ∈ coeffs.support, (g • coeffs i) • bKM (idx i) := by
      simp only [w, map_sub, map_sum, hgMap_bKM, hgMap_smul_bKM, coeffs]
    have hdiff_eq : w α - gMap g (w α) =
        ∑ i ∈ coeffs.support, (g • coeffs i - coeffs i) • bKM (idx i) := by
      rw [hgw_eq]; dsimp only [w, coeffs]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm
    have hq_zero : q (w α - gMap g (w α)) = 0 :=
      (Submodule.Quotient.mk_eq_zero J).mpr (J.sub_mem (hw_mem α) (hJ g (w α) (hw_mem α)))
    rw [hdiff_eq, map_sum] at hq_zero
    simp only [map_smul, ← hbQ_apply] at hq_zero
    have hcoeff_zero := linearIndependent_iff'.mp bQ.linearIndependent coeffs.support _ hq_zero
    rw [hgw_eq]; dsimp only [w, coeffs]
    exact congrArg (bKM α - ·) (Finset.sum_congr rfl fun i hi ↦ by
      rw [sub_eq_zero.mp (hcoeff_zero i hi)])
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ hx.1) fun x hx ↦ ?_
  have hx_repr : x = ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • bKM α := by
    have h := bKM.linearCombination_repr x
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
    exact h.symm
  have hsub_in_span :
      ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • w α ∈
        Submodule.span K {u : K ⊗[k] M | u ∈ J ∧ ∀ g : G, gMap g u = u} :=
    Submodule.sum_mem _ fun α _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨hw_mem α, hw_fixed α⟩)
  suffices hxeq : x = ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • w α by rwa [hxeq]
  have hrem_mem : x - ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • w α ∈ J :=
    J.sub_mem hx (J.sum_mem fun α _ ↦ J.smul_mem _ (hw_mem α))
  let F : Finset I := (bKM.repr x).support.biUnion fun α ↦ (bQ.repr (q (bKM α))).support
  have hrem_eq : x - ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • w α =
      ∑ i ∈ F, (∑ α ∈ (bKM.repr x).support,
        (bKM.repr x α) * (bQ.repr (q (bKM α)) i)) • bKM (idx i) := by
    nth_rw 1 [hx_repr]; rw [← Finset.sum_sub_distrib]
    have hinner : ∀ α ∈ (bKM.repr x).support,
        (bKM.repr x α) • bKM α - (bKM.repr x α) • w α =
          ∑ i ∈ F, ((bKM.repr x α) * (bQ.repr (q (bKM α)) i)) • bKM (idx i) := by
      intro α hα; dsimp only [w]
      rw [smul_sub, sub_sub_cancel, Finset.smul_sum]
      refine (Finset.sum_subset
        (Finset.subset_biUnion_of_mem (fun β ↦ (bQ.repr (q (bKM β))).support) hα) ?_).trans ?_
      · intro i _ hi; simp [Finsupp.notMem_support_iff.mp hi]
      · exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul.symm
  have hq_rem : q (x - ∑ α ∈ (bKM.repr x).support, (bKM.repr x α) • w α) = 0 :=
    (Submodule.Quotient.mk_eq_zero J).mpr hrem_mem
  rw [hrem_eq, map_sum] at hq_rem
  simp only [map_smul, ← hbQ_apply] at hq_rem
  have hrem_coeffs_zero := linearIndependent_iff'.mp bQ.linearIndependent F _ hq_rem
  exact sub_eq_zero.mp <| hrem_eq.trans <|
    Finset.sum_eq_zero fun i hi ↦ by rw [hrem_coeffs_zero i hi, zero_smul]

end InvariantSubspaceDescent

section MatrixEchelonInvariants

namespace Matrix

section Basic

variable {A m n : Type*} [CommRing A]

/-- Given a matrix $M \in M_{m \times n}(A)$ over a commutative ring $A$ and embeddings
$r : \mathrm{Fin}\,p \hookrightarrow m$, $c : \mathrm{Fin}\,p \hookrightarrow n$, the
**echelon numerator matrix** is $\mathrm{adj}(M_{r, c}) M_{r, \cdot} \in M_{p \times n}(A)$. -/
@[expose] def echelonNumer {p : ℕ} (M : Matrix m n A) (r : Fin p ↪ m) (c : Fin p ↪ n) :
    Matrix (Fin p) n A :=
  (M.submatrix r c).adjugate * M.submatrix r id

/-- Explicit equational unfolding of `PaperLib.Matrix.echelonNumer`. -/
theorem echelonNumer_def {p : ℕ} (M : Matrix m n A) (r : Fin p ↪ m) (c : Fin p ↪ n) :
    echelonNumer M r c = (M.submatrix r c).adjugate * M.submatrix r id :=
  rfl

/-- The **echelon rational matrix** in $M_{p \times n}(\mathrm{Frac}(A))$ obtained by dividing
`PaperLib.Matrix.echelonNumer M r c` by the minor $\Delta = \det(M_{r, c})$. -/
@[expose] noncomputable def echelonRatio [IsDomain A] {p : ℕ} (M : Matrix m n A)
    (r : Fin p ↪ m) (c : Fin p ↪ n) : Matrix (Fin p) n (FractionRing A) :=
  (algebraMap A (FractionRing A) (M.submatrix r c).det)⁻¹ •
    (echelonNumer M r c).map (algebraMap A (FractionRing A))

/-- Explicit equational unfolding of `PaperLib.Matrix.echelonRatio`. -/
theorem echelonRatio_def [IsDomain A] {p : ℕ} (M : Matrix m n A)
    (r : Fin p ↪ m) (c : Fin p ↪ n) :
    echelonRatio M r c =
      (algebraMap A (FractionRing A) (M.submatrix r c).det)⁻¹ •
        (echelonNumer M r c).map (algebraMap A (FractionRing A)) :=
  rfl

/-- On pivot columns $c(j)$, `PaperLib.Matrix.echelonNumer M r c` is the scalar matrix
$\det(M_{r, c}) I_p$. -/
@[simp]
theorem echelonNumer_apply_col {p : ℕ} (M : Matrix m n A) (r : Fin p ↪ m) (c : Fin p ↪ n)
    (i j : Fin p) :
    echelonNumer M r c i (c j) = if i = j then (M.submatrix r c).det else 0 := by
  have hsub : (echelonNumer M r c).submatrix id c =
      (M.submatrix r c).adjugate * M.submatrix r c := by
    ext a b
    simp [echelonNumer, Matrix.mul_apply, Matrix.submatrix_apply]
  have h1 : echelonNumer M r c i (c j) =
      ((M.submatrix r c).adjugate * M.submatrix r c) i j := by
    simpa [Matrix.submatrix_apply] using congrFun (congrFun hsub i) j
  rw [h1, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

/-- Under any ring homomorphism $\varphi : A \to k$ into a field $k$, mapping `echelonNumer`
commutes with $\varphi$. -/
theorem echelonNumer_map {k : Type*} [Field k] {p : ℕ} (M : Matrix m n A)
    (r : Fin p ↪ m) (c : Fin p ↪ n) (φ : A →+* k) :
    (echelonNumer M r c).map φ =
      ((M.map φ).submatrix r c).adjugate * (M.map φ).submatrix r id := by
  rw [echelonNumer, Matrix.map_mul, ← RingHom.mapMatrix_apply, RingHom.map_adjugate,
    RingHom.mapMatrix_apply, ← Matrix.submatrix_map, ← Matrix.submatrix_map]

end Basic

section Specialization

variable {A m n : Type*} [CommRing A] [IsDomain A] [Finite m] [Fintype n]

/-- At any specialization $\varphi : A \to k$ into a field $k$ at which a maximal minor
$\Delta = \det(M_{r, c})$ of size $p = \mathrm{rank}(M_{\mathrm{Frac}(A)})$ does not vanish, the
specialized matrix $M(\varphi)$ has rank $p$. -/
theorem rank_map_eq_of_det_ne_zero {k : Type*} [Field k] (M : Matrix m n A)
    (r : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ m)
    (c : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ n)
    (φ : A →+* k) (hΔ : φ (M.submatrix r c).det ≠ 0) :
    (M.map φ).rank = (M.map (algebraMap A (FractionRing A))).rank := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
    intro r' c'
    have hzeroK : ((M.map (algebraMap A (FractionRing A))).submatrix r' c').det = 0 :=
      (Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp le_rfl) r' c'
    have hzeroA : (M.submatrix r' c').det = 0 := by
      apply IsFractionRing.injective A (FractionRing A)
      rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
      exact hzeroK
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hzeroA, map_zero]
  · rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨r, c, ?_⟩
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hΔ

/-- **Kernel characterization by reduced row-echelon ratios**: if $M \in M_{m \times n}(A)$ has
generic rank $p$ and $\Delta = \det(M_{r, c}) \neq 0$ does not vanish under $\varphi : A \to k$,
then $v \in \ker M(\varphi)$ iff
$\sum_j \varphi(\mathrm{echelonNumer}(M, r, c)_{i, j}) v_j = 0$ for all $i \in \mathrm{Fin}\,p$. -/
theorem mem_ker_mulVecLin_map_iff_echelonNumer {k : Type*} [Field k] (M : Matrix m n A)
    (r : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ m)
    (c : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ n)
    (φ : A →+* k) (hΔ : φ (M.submatrix r c).det ≠ 0) (v : n → k) :
    v ∈ LinearMap.ker (M.map φ).mulVecLin ↔
      ((echelonNumer M r c).map φ).mulVec v = 0 := by
  classical
  have hdetφ : ((M.map φ).submatrix r c).det ≠ 0 := by
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hΔ
  have hrank : (M.map φ).rank = (M.map (algebraMap A (FractionRing A))).rank :=
    rank_map_eq_of_det_ne_zero M r c φ hΔ
  have hsub_le : LinearMap.ker (M.map φ).mulVecLin ≤
      LinearMap.ker ((M.map φ).submatrix r id).mulVecLin := by
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    ext i
    have hi := congrFun hw (r i)
    simpa [Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using hi
  have hli_rows : LinearIndependent k ((M.map φ).submatrix r id).row :=
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mpr
      ⟨c, by rwa [Matrix.submatrix_submatrix]⟩
  have hfin_eq : Module.finrank k (LinearMap.ker (M.map φ).mulVecLin) =
      Module.finrank k (LinearMap.ker ((M.map φ).submatrix r id).mulVecLin) := by
    rw [Matrix.finrank_ker_mulVecLin_of_linearIndependent_rows hli_rows, Fintype.card_fin]
    have hnull := (M.map φ).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, hrank, Module.finrank_fintype_fun_eq_card] at hnull
    omega
  have hker_eq : LinearMap.ker (M.map φ).mulVecLin =
      LinearMap.ker ((M.map φ).submatrix r id).mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hsub_le hfin_eq
  rw [hker_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, echelonNumer_map]
  constructor
  · intro hv
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  · intro hv
    have hmul : ((M.map φ).submatrix r c * ((M.map φ).submatrix r c).adjugate) *ᵥ
        (((M.map φ).submatrix r id) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hdetφ

/-- **Uniqueness and separation by reduced echelon ratios**: at any two specializations
$\varphi_1, \varphi_2 : A \to k$ where $\Delta = \det(M_{r, c})$ is nonzero, the kernels
$\ker M(\varphi_1)$ and $\ker M(\varphi_2)$ coincide if and only if the specialized reduced
echelon ratios $(\varphi_1 \Delta)^{-1} \varphi_1(\mathrm{echelonNumer}_{i, j})$ and
$(\varphi_2 \Delta)^{-1} \varphi_2(\mathrm{echelonNumer}_{i, j})$ agree for all $i, j$. -/
theorem ker_mulVecLin_eq_iff_echelonRatio_eq {k : Type*} [Field k] (M : Matrix m n A)
    (r : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ m)
    (c : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ n)
    (φ₁ φ₂ : A →+* k)
    (hΔ₁ : φ₁ (M.submatrix r c).det ≠ 0) (hΔ₂ : φ₂ (M.submatrix r c).det ≠ 0) :
    LinearMap.ker (M.map φ₁).mulVecLin = LinearMap.ker (M.map φ₂).mulVecLin ↔
      ∀ (i : Fin (M.map (algebraMap A (FractionRing A))).rank) (j : n),
        (φ₁ (M.submatrix r c).det)⁻¹ * φ₁ (echelonNumer M r c i j) =
          (φ₂ (M.submatrix r c).det)⁻¹ * φ₂ (echelonNumer M r c i j) := by
  classical
  let E (φ : A →+* k) (i : Fin (M.map (algebraMap A (FractionRing A))).rank) (j : n) : k :=
    (φ (M.submatrix r c).det)⁻¹ * φ (echelonNumer M r c i j)
  have hE_pivot : ∀ (φ : A →+* k), φ (M.submatrix r c).det ≠ 0 →
      ∀ (i l : Fin (M.map (algebraMap A (FractionRing A))).rank),
        E φ i (c l) = if i = l then 1 else 0 := fun φ hΔ i l ↦ by
    dsimp only [E]; rw [echelonNumer_apply_col]; split_ifs <;> simp [inv_mul_cancel₀ hΔ]
  have hker_E : ∀ (φ : A →+* k), φ (M.submatrix r c).det ≠ 0 → ∀ (v : n → k),
      v ∈ LinearMap.ker (M.map φ).mulVecLin ↔
        ∀ i : Fin (M.map (algebraMap A (FractionRing A))).rank, ∑ j : n, E φ i j * v j = 0 := by
    intro φ hΔ v
    rw [mem_ker_mulVecLin_map_iff_echelonNumer M r c φ hΔ v]
    refine ⟨fun hv i ↦ ?_, fun hv ↦ ?_⟩
    · have hi := congrFun hv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi
      dsimp only [E]; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [hi, mul_zero]
    · ext i; have hi := hv i; dsimp only [E] at hi; simp_rw [mul_assoc, ← Finset.mul_sum] at hi
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using
        (mul_eq_zero.mp hi).resolve_left (inv_ne_zero hΔ)
  refine ⟨fun hker i j ↦ ?_, fun hE ↦ ?_⟩
  · by_cases hj : ∃ l : Fin (M.map (algebraMap A (FractionRing A))).rank, c l = j
    · obtain ⟨l, rfl⟩ := hj; change E φ₁ i (c l) = E φ₂ i (c l)
      rw [hE_pivot φ₁ hΔ₁, hE_pivot φ₂ hΔ₂]
    · let v : n → k := fun t ↦ if t = j then 1
        else if ht : ∃ l : Fin (M.map (algebraMap A (FractionRing A))).rank, c l = t then
          -E φ₁ ht.choose j else 0
      have hv_col : ∀ l, v (c l) = -E φ₁ l j := fun l ↦ by
        have hne : c l ≠ j := fun h ↦ hj ⟨l, h⟩
        have hex : ∃ l', c l' = c l := ⟨l, rfl⟩
        have hch : hex.choose = l := c.injective hex.choose_spec
        simp only [v, hne, ↓reduceIte, hex, ↓reduceDIte, hch]
      have hsum_v : ∀ (φ : A →+* k), φ (M.submatrix r c).det ≠ 0 →
          ∀ i₀, ∑ t : n, E φ i₀ t * v t = E φ i₀ j - E φ₁ i₀ j := fun φ hΔ i₀ ↦ by
        have hsplit : ∑ t : n, E φ i₀ t * v t = E φ i₀ j * v j + ∑ l, E φ i₀ (c l) * v (c l) := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert j (Finset.univ.image c)))]
          · rw [Finset.sum_insert (by simpa using hj),
              Finset.sum_image (fun a _ b _ h ↦ c.injective h)]
          · intro t _ ht
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
              not_or] at ht
            simp [v, ht.1, ht.2]
        rw [hsplit, show v j = 1 by simp [v], mul_one, sub_eq_add_neg]
        congr 1
        rw [Finset.sum_eq_single i₀]
        · simp [hE_pivot φ hΔ, hv_col]
        · intro l _ hne; simp [hE_pivot φ hΔ, hne.symm]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      have hv₂ : v ∈ LinearMap.ker (M.map φ₂).mulVecLin :=
        hker ▸ (hker_E φ₁ hΔ₁ v).mpr fun i₀ ↦ by rw [hsum_v φ₁ hΔ₁ i₀, sub_self]
      have h0 := (hker_E φ₂ hΔ₂ v).mp hv₂ i
      rw [hsum_v φ₂ hΔ₂ i, sub_eq_zero] at h0; exact h0.symm
  · ext v; rw [hker_E φ₁ hΔ₁ v, hker_E φ₂ hΔ₂ v]
    refine forall_congr' fun i ↦ ?_
    have hsum : ∑ j : n, E φ₁ i j * v j = ∑ j : n, E φ₂ i j * v j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [E]; rw [hE i j]
    rw [hsum]

/-- Existence of a maximal minor $\Delta = \det(M_{r, c}) \neq 0$ in $A$ realizing the generic
rank of $M$ over $\mathrm{Frac}(A)$. -/
theorem exists_max_minor_ne_zero (M : Matrix m n A) :
    ∃ (r : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ m)
      (c : Fin (M.map (algebraMap A (FractionRing A))).rank ↪ n),
      (M.submatrix r c).det ≠ 0 := by
  obtain ⟨r, c, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
    (le_refl (M.map (algebraMap A (FractionRing A))).rank)
  refine ⟨r, c, fun h0 ↦ hdet ?_⟩
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

end Specialization

end Matrix

end MatrixEchelonInvariants

/-! ### Orbit-annihilator invariants and Rosenlicht's rational quotient theorem -/

namespace AlgebraicGeometry

open TensorProduct

section RosenlichtRationalQuotient

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- Given a $G$-action on a $k$-algebra $A$ and a finite family of regular functions
$v : \mathrm{Fin}\,N \to A$, the **orbit-annihilator subspace** at a $k$-point $x : A \to_k k$ is
the subspace of linear relations $c \in k^N$ whose combination $\sum_j c_j v_j$ vanishes along the
entire $G$-orbit of $x$. -/
def orbitAnnihilator (G : Type*) [Group G] [MulSemiringAction G A]
    {N : ℕ} (v : Fin N → A) (x : A →ₐ[k] k) : Submodule k (Fin N → k) where
  carrier := {c | ∀ g : G, ∑ j : Fin N, c j * x (g • v j) = 0}
  add_mem' {c₁ c₂} h₁ h₂ g := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ g, h₂ g, add_zero]
  zero_mem' g := by simp
  smul_mem' r {c} hc g := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc g, mul_zero]

variable {G : Type*} [Group G] [MulSemiringAction G A]

/-- Explicit membership characterization of `PaperLib.AlgebraicGeometry.orbitAnnihilator`. -/
@[simp]
theorem mem_orbitAnnihilator {N : ℕ} (v : Fin N → A) (x : A →ₐ[k] k) (c : Fin N → k) :
    c ∈ orbitAnnihilator G v x ↔ ∀ g : G, ∑ j : Fin N, c j * x (g • v j) = 0 :=
  Iff.rfl

/-- The orbit-annihilator subspace is $G$-invariant in the base point $x$. -/
theorem orbitAnnihilator_comp_smul [SMulCommClass G k A] {N : ℕ} (v : Fin N → A)
    (x : A →ₐ[k] k) (g : G) :
    orbitAnnihilator G v (x.comp (MulSemiringAction.toAlgHom k A g)) =
      orbitAnnihilator G v x := by
  ext c
  simp only [mem_orbitAnnihilator, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply]
  constructor
  · intro hc h
    simpa [← mul_smul] using hc (g⁻¹ * h)
  · intro hc h
    simpa [← mul_smul] using hc (g * h)

/-- **Echelon rational invariants separating orbit-annihilator subspaces**:
Let $k$ be an algebraically closed field, $B$ a reduced finite-type $k$-algebra (coordinate ring
of an affine algebraic group $H$), and $A$ a finite-type $k$-domain (coordinate ring of an
irreducible affine $k$-variety $X$) with fraction field $K = \mathrm{Frac}(A)$. Suppose a group
$G$ acts on $A$ by $k$-algebra automorphisms compatibly with an algebraic coaction
$\rho : A \to_k B \otimes_k A$ on $k$-points (meaning every $h : B \to_k k$ induces the action of
some $g \in G$ and conversely). Then for every finite family $v : \mathrm{Fin}\,N \to A$, there
exist a nonzero element $\Delta \in A$ and finitely many $G$-invariant rational functions
$f_1, \dots, f_s \in K^G$, each regular on $D(\Delta)$ (of the form $a_i / \Delta$, $a_i \in A$),
such that for all $k$-points $x, y : A \to_k k$ with $x(\Delta) \neq 0$ and $y(\Delta) \neq 0$,
their orbit-annihilator subspaces coincide if and only if $(x(\Delta))^{-1} x(a_i) =
(y(\Delta))^{-1} y(a_i)$ for every $i$. -/
theorem exists_echelon_invariants_separating_orbitAnnihilator
    [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [IsReduced B] [Algebra.FiniteType k B] [SMulCommClass G k A]
    (ρ : A →ₐ[k] B ⊗[k] A)
    (hρ_to : ∀ h : B →ₐ[k] k, ∃ g : G, ∀ a : A,
      (Algebra.TensorProduct.lid k A).toAlgHom
        (Algebra.TensorProduct.map h (AlgHom.id k A) (ρ a)) = g • a)
    (hρ_from : ∀ g : G, ∃ h : B →ₐ[k] k, ∀ a : A,
      (Algebra.TensorProduct.lid k A).toAlgHom
        (Algebra.TensorProduct.map h (AlgHom.id k A) (ρ a)) = g • a)
    {N : ℕ} (v : Fin N → A) :
    let _ := IsFractionRing.mulSemiringAction G A (FractionRing A)
    have : SMulCommClass G k (FractionRing A) :=
      IsFractionRing.smulCommClass G k A k (FractionRing A)
    ∃ (Δ : A) (_ : Δ ≠ 0) (ι : Type) (_ : Fintype ι) (num : ι → A),
      (∀ i : ι,
        algebraMap A (FractionRing A) (num i) / algebraMap A (FractionRing A) Δ ∈
          FixedPoints.intermediateField (F := k) (E := FractionRing A) G) ∧
      ∀ (x y : A →ₐ[k] k), x Δ ≠ 0 → y Δ ≠ 0 →
        (orbitAnnihilator G v x = orbitAnnihilator G v y ↔
          ∀ i : ι, (x Δ)⁻¹ * x (num i) = (y Δ)⁻¹ * y (num i)) := by
  classical
  let bB := Module.Basis.ofVectorSpace k B
  let bAB : Module.Basis (Module.Basis.ofVectorSpaceIndex k B) A (A ⊗[k] B) := bB.baseChange A
  let sw : (B ⊗[k] A) ≃ₗ[k] (A ⊗[k] B) := TensorProduct.comm k B A
  let S_idx : Finset (Module.Basis.ofVectorSpaceIndex k B) :=
    Finset.univ.biUnion fun j : Fin N ↦ (bAB.repr (sw (ρ (v j)))).support
  let M : Matrix S_idx (Fin N) A := fun α j ↦ bAB.repr (sw (ρ (v j))) α.1
  have hρ_expand : ∀ j : Fin N,
      ρ (v j) = ∑ α : S_idx, bB α.1 ⊗ₜ[k] M α j := by
    intro j
    have hrepr := bAB.linearCombination_repr (sw (ρ (v j)))
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hsub : (bAB.repr (sw (ρ (v j)))).support ⊆ S_idx :=
      Finset.subset_biUnion_of_mem (fun j' ↦ (bAB.repr (sw (ρ (v j')))).support)
        (Finset.mem_univ j)
    have hsw : sw (ρ (v j)) = ∑ α : S_idx, M α j ⊗ₜ[k] bB α.1 := by
      rw [← hrepr, Finset.sum_subset hsub]
      · rw [← Finset.sum_coe_sort S_idx]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [bAB, Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one, M]
      · intro α _ hα
        rw [Finsupp.notMem_support_iff.mp hα, zero_smul]
    calc ρ (v j) = sw.symm (sw (ρ (v j))) := (sw.symm_apply_apply _).symm
      _ = sw.symm (∑ α : S_idx, M α j ⊗ₜ[k] bB α.1) := by rw [hsw]
      _ = ∑ α : S_idx, bB α.1 ⊗ₜ[k] M α j := by
        rw [map_sum]
        rfl
  have hker_eq_orb : ∀ x : A →ₐ[k] k,
      orbitAnnihilator G v x = LinearMap.ker (M.map x.toRingHom).mulVecLin := fun x ↦ by
    ext c
    rw [mem_orbitAnnihilator, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have heval : ∀ (h : B →ₐ[k] k) (j : Fin N),
        x ((Algebra.TensorProduct.lid k A).toAlgHom
          (Algebra.TensorProduct.map h (AlgHom.id k A) (ρ (v j)))) =
          ∑ α : S_idx, h (bB α.1) * x (M α j) := fun h j ↦ by
      rw [hρ_expand j, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by
        simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
    refine ⟨fun hc ↦ ?_, fun hc g ↦ ?_⟩
    · have hB_zero : ∀ h : B →ₐ[k] k,
          h (∑ α : S_idx, (∑ j : Fin N, x (M α j) * c j) • bB α.1) = 0 := fun h ↦ by
        obtain ⟨g, hg⟩ := hρ_to h
        rw [map_sum]
        calc ∑ α : S_idx, h ((∑ j : Fin N, x (M α j) * c j) • bB α.1)
            = ∑ α : S_idx, (∑ j : Fin N, x (M α j) * c j) * h (bB α.1) :=
                Finset.sum_congr rfl fun α _ ↦ by rw [map_smul, smul_eq_mul]
          _ = ∑ j : Fin N, c j * (∑ α : S_idx, h (bB α.1) * x (M α j)) := by
                simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
          _ = ∑ j : Fin N, c j * x (g • v j) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [← heval h j, hg (v j)]
          _ = 0 := hc g
      have hcomb_zero : ∑ α : S_idx, (∑ j : Fin N, x (M α j) * c j) • bB α.1 = 0 :=
        TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k) fun h ↦ by
          rw [hB_zero h, map_zero]
      have hli := Fintype.linearIndependent_iff.mp
        (bB.linearIndependent.comp (Subtype.val : S_idx → _) Subtype.val_injective)
      ext α; simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hli _ hcomb_zero α
    · obtain ⟨h, hh⟩ := hρ_from g
      calc ∑ j : Fin N, c j * x (g • v j)
          = ∑ j : Fin N, c j * (∑ α : S_idx, h (bB α.1) * x (M α j)) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [← hh (v j), heval h j]
        _ = ∑ α : S_idx, h (bB α.1) * (∑ j : Fin N, x (M α j) * c j) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := Finset.sum_eq_zero fun α _ ↦ by
              have hα := congrFun hc α
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
                AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hα
              rw [hα, mul_zero]
  obtain ⟨r, cIdx, hΔ⟩ := Matrix.exists_max_minor_ne_zero M
  let p := (M.map (algebraMap A (FractionRing A))).rank
  let Δ : A := (M.submatrix r cIdx).det
  let num : Fin p × Fin N → A := fun ij ↦ Matrix.echelonNumer M r cIdx ij.1 ij.2
  have hsep : ∀ (x y : A →ₐ[k] k), x Δ ≠ 0 → y Δ ≠ 0 →
      (orbitAnnihilator G v x = orbitAnnihilator G v y ↔
        ∀ ij : Fin p × Fin N, (x Δ)⁻¹ * x (num ij) = (y Δ)⁻¹ * y (num ij)) := fun x y hx hy ↦ by
    rw [hker_eq_orb x, hker_eq_orb y,
      Matrix.ker_mulVecLin_eq_iff_echelonRatio_eq M r cIdx x.toRingHom y.toRingHom hx hy]
    exact ⟨fun h ij ↦ h ij.1 ij.2, fun h i j ↦ h (i, j)⟩
  let _ : MulSemiringAction G (FractionRing A) :=
    IsFractionRing.mulSemiringAction G A (FractionRing A)
  have : SMulCommClass G k (FractionRing A) :=
    IsFractionRing.smulCommClass G k A k (FractionRing A)
  have hinv : ∀ (ij : Fin p × Fin N),
      algebraMap A (FractionRing A) (num ij) / algebraMap A (FractionRing A) Δ ∈
        FixedPoints.intermediateField (F := k) (E := FractionRing A) G := fun ij g ↦ by
    change g • (algebraMap A (FractionRing A) (num ij) / algebraMap A (FractionRing A) Δ) =
      algebraMap A (FractionRing A) (num ij) / algebraMap A (FractionRing A) Δ
    rw [smul_div₀', ← algebraMap.coe_smul', ← algebraMap.coe_smul']
    have hΔK := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hΔ
    have hgΔ_ne : g • Δ ≠ 0 := fun h0 ↦ hΔ (by simpa [Δ] using congrArg (g⁻¹ • ·) h0)
    have hgΔK := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hgΔ_ne
    rw [div_eq_div_iff hgΔK hΔK, ← map_mul, ← map_mul]
    congr 1
    have hdiff_mul : ((g • num ij) * Δ - num ij * (g • Δ)) * (Δ * (g • Δ)) = 0 := by
      apply TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k)
      intro x
      rw [map_zero, map_mul, map_sub, map_mul, map_mul, map_mul]
      by_cases hxΔ : x Δ = 0
      · simp [hxΔ]
      · by_cases hxgΔ : x (g • Δ) = 0
        · simp [hxgΔ]
        · let y : A →ₐ[k] k := x.comp (MulSemiringAction.toAlgHom k A g)
          have hrat : (y Δ)⁻¹ * y (num ij) = (x Δ)⁻¹ * x (num ij) :=
            (hsep y x hxgΔ hxΔ).mp (orbitAnnihilator_comp_smul v x g) ij
          have hcross : y (num ij) * x Δ = x (num ij) * y Δ := by
            have hyΔ : y Δ ≠ 0 := hxgΔ; field_simp [hyΔ, hxΔ] at hrat; linear_combination hrat
          change (y (num ij) * x Δ - x (num ij) * y Δ) * (x Δ * y Δ) = 0
          rw [hcross, sub_self, zero_mul]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff_mul).resolve_right (mul_ne_zero hΔ hgΔ_ne))
  exact ⟨Δ, hΔ, Fin p × Fin N, inferInstance, num, hinv, hsep⟩

/-- **Rosenlicht rational quotient invariant subalgebra**:
Under the hypotheses of
`PaperLib.AlgebraicGeometry.exists_echelon_invariants_separating_orbitAnnihilator`, for every
finite family $v : \mathrm{Fin}\,N \to A$ there exist a finitely generated $k$-subalgebra
$A_0 \subseteq \mathrm{Frac}(A)^G$ with $\mathrm{Frac}(A_0) = \mathrm{Frac}(A)^G$, a nonzero
element $f \in A$, and a $k$-algebra map $\psi : A_0 \to_k A_f$ lifting the inclusion
$A_0 \hookrightarrow \mathrm{Frac}(A)$ such that the rational quotient evaluation on $k$-points of
$D(f)$ separates orbit-annihilator subspaces and is $G$-invariant wherever $x$ and $g \cdot x$ both
lie in $D(f)$. -/
theorem exists_rosenlicht_invariant_subalgebra
    [IsAlgClosed k] [IsDomain A] [Algebra.FiniteType k A]
    [IsReduced B] [Algebra.FiniteType k B] [SMulCommClass G k A]
    (ρ : A →ₐ[k] B ⊗[k] A)
    (hρ_to : ∀ h : B →ₐ[k] k, ∃ g : G, ∀ a : A,
      (Algebra.TensorProduct.lid k A).toAlgHom
        (Algebra.TensorProduct.map h (AlgHom.id k A) (ρ a)) = g • a)
    (hρ_from : ∀ g : G, ∃ h : B →ₐ[k] k, ∀ a : A,
      (Algebra.TensorProduct.lid k A).toAlgHom
        (Algebra.TensorProduct.map h (AlgHom.id k A) (ρ a)) = g • a)
    {N : ℕ} (v : Fin N → A) :
    let _ := IsFractionRing.mulSemiringAction G A (FractionRing A)
    have : SMulCommClass G k (FractionRing A) :=
      IsFractionRing.smulCommClass G k A k (FractionRing A)
    ∃ (A₀ : Subalgebra k (FractionRing A)) (f : A) (hf : f ≠ 0)
      (ψ : A₀ →ₐ[k] Localization.Away f),
      A₀.FG ∧
      (A₀ : Set (FractionRing A)) ⊆
        (FixedPoints.intermediateField (F := k) (E := FractionRing A) G : Set (FractionRing A)) ∧
      IntermediateField.adjoin k (A₀ : Set (FractionRing A)) =
        FixedPoints.intermediateField (F := k) (E := FractionRing A) G ∧
      (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f)
        (f := IsScalarTower.toAlgHom k A (FractionRing A)) f
        (isUnit_iff_ne_zero.mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hf))).comp ψ =
        A₀.val ∧
      (∀ (x y : A →ₐ[k] k) (hx : IsUnit (x f)) (hy : IsUnit (y f)),
        (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hx).comp ψ =
          (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hy).comp ψ →
          orbitAnnihilator G v x = orbitAnnihilator G v y) ∧
      (∀ (x : A →ₐ[k] k) (g : G) (hx : IsUnit (x f)) (hgx : IsUnit (x (g • f))),
        (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f)
          (f := x.comp (MulSemiringAction.toAlgHom k A g)) f hgx).comp ψ =
          (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hx).comp ψ) := by
  classical
  let _ : MulSemiringAction G (FractionRing A) :=
    IsFractionRing.mulSemiringAction G A (FractionRing A)
  have : SMulCommClass G k (FractionRing A) :=
    IsFractionRing.smulCommClass G k A k (FractionRing A)
  have : Algebra.EssFiniteType A (FractionRing A) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing A) (nonZeroDivisors A)
  have : Algebra.EssFiniteType k (FractionRing A) := Algebra.EssFiniteType.comp k A (FractionRing A)
  obtain ⟨S, hS⟩ :=
    FixedPoints.fg_intermediateField_of_essFiniteType (k := k) (K := FractionRing A) G
  obtain ⟨Δ, hΔ, ι, hι, num, hinv_num, hsep⟩ :=
    exists_echelon_invariants_separating_orbitAnnihilator (k := k) (A := A) (B := B) (G := G)
      ρ hρ_to hρ_from v
  have hS_frac : ∀ s : S, ∃ a d : A, d ≠ 0 ∧
      s.1 = algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) d := fun s ↦ by
    obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := A) s.1
    exact ⟨a, d, nonZeroDivisors.ne_zero hd, h.symm⟩
  choose aS dS hdS hs_eq using hS_frac
  let f : A := Δ * ∏ s : S, dS s
  have hf : f ≠ 0 := mul_ne_zero hΔ (Finset.prod_ne_zero_iff.mpr fun s _ ↦ hdS s)
  have hΔ_dvd : Δ ∣ f := dvd_mul_right Δ _
  let toK : Localization.Away f →ₐ[k] FractionRing A :=
    IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f)
      (f := IsScalarTower.toAlgHom k A (FractionRing A)) f
      (isUnit_iff_ne_zero.mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hf))
  have htoK_alg : ∀ a : A, toK (algebraMap A (Localization.Away f) a) =
      algebraMap A (FractionRing A) a := fun a ↦ by
    simp [toK, IsLocalization.Away.liftAlgHom_apply]
  have htoK_inj : Function.Injective toK := fun z₁ z₂ hz ↦ by
    obtain ⟨⟨b₁, ⟨_, n₁, rfl⟩⟩, hz₁⟩ := IsLocalization.surj (Submonoid.powers f) z₁
    obtain ⟨⟨b₂, ⟨_, n₂, rfl⟩⟩, hz₂⟩ := IsLocalization.surj (Submonoid.powers f) z₂
    have h1 : algebraMap A (Localization.Away f) (f ^ n₁ * f ^ n₂) * z₁ =
        algebraMap A (Localization.Away f) (b₁ * f ^ n₂) := by
      rw [map_mul, map_mul]; linear_combination algebraMap A (Localization.Away f) (f ^ n₂) * hz₁
    have h2 : algebraMap A (Localization.Away f) (f ^ n₁ * f ^ n₂) * z₂ =
        algebraMap A (Localization.Away f) (b₂ * f ^ n₁) := by
      rw [map_mul, map_mul]; linear_combination algebraMap A (Localization.Away f) (f ^ n₁) * hz₂
    have heq_b : b₁ * f ^ n₂ = b₂ * f ^ n₁ := by
      apply IsFractionRing.injective A (FractionRing A)
      have h1K := congrArg toK h1
      have h2K := congrArg toK h2
      simp only [map_mul, htoK_alg] at h1K h2K
      rw [map_mul, map_mul, ← h1K, ← h2K, hz]
    have hu : IsUnit (algebraMap A (Localization.Away f) (f ^ n₁ * f ^ n₂)) := by
      rw [map_mul, map_pow, map_pow]
      exact ((IsLocalization.Away.algebraMap_isUnit f).pow n₁).mul
        ((IsLocalization.Away.algebraMap_isUnit f).pow n₂)
    exact hu.mul_left_cancel (by rw [h1, h2, heq_b])
  let genFin : Finset (FractionRing A) :=
    S ∪ Finset.univ.image fun i : ι ↦
      algebraMap A (FractionRing A) (num i) / algebraMap A (FractionRing A) Δ
  let A₀ : Subalgebra k (FractionRing A) := Algebra.adjoin k (genFin : Set (FractionRing A))
  have hA₀_sub_fix : (A₀ : Set (FractionRing A)) ⊆
      (FixedPoints.intermediateField (F := k) (E := FractionRing A) G : Set (FractionRing A)) := by
    change A₀ ≤ (FixedPoints.intermediateField (F := k) (E := FractionRing A) G).toSubalgebra
    refine Algebra.adjoin_le fun z hz ↦ ?_
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Finset.mem_coe, Set.mem_range, genFin] at hz
    rcases hz with hzS | ⟨i, rfl⟩
    · rw [← hS]; exact IntermediateField.subset_adjoin k (S : Set (FractionRing A)) hzS
    · exact hinv_num i
  have hA₀_adjoin : IntermediateField.adjoin k (A₀ : Set (FractionRing A)) =
      FixedPoints.intermediateField (F := k) (E := FractionRing A) G := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr hA₀_sub_fix) ?_
    rw [← hS, IntermediateField.adjoin_le_iff]
    exact fun s hs ↦ IntermediateField.subset_adjoin k (A₀ : Set (FractionRing A))
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_left _ hs)))
  have hA₀_le_range : A₀ ≤ toK.range := by
    refine Algebra.adjoin_le fun z hz ↦ ?_
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Finset.mem_coe, Set.mem_range, genFin] at hz
    have hdiv_mem : ∀ (a d : A), d ∣ f →
        algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) d ∈ toK.range := by
      rintro a d ⟨q, hfq⟩
      have hd0 : d ≠ 0 := fun h0 ↦ hf (by simp [hfq, h0])
      let fpow : Submonoid.powers f := ⟨f, 1, pow_one f⟩
      let zf : Localization.Away f := IsLocalization.mk' (Localization.Away f) (a * q) fpow
      refine ⟨zf, ?_⟩
      have hK := congrArg toK (show algebraMap A (Localization.Away f) f * zf =
          algebraMap A (Localization.Away f) (a * q) by
        simpa [mul_comm, zf, fpow] using IsLocalization.mk'_spec (Localization.Away f) (a * q) fpow)
      simp only [map_mul, htoK_alg] at hK
      have hfK := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hf
      have hdK := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hd0
      rw [eq_div_iff hdK]
      apply mul_left_cancel₀ hfK
      have hfqK : algebraMap A (FractionRing A) f =
          algebraMap A (FractionRing A) d * algebraMap A (FractionRing A) q := by rw [hfq, map_mul]
      linear_combination algebraMap A (FractionRing A) d * hK -
        algebraMap A (FractionRing A) a * hfqK
    rcases hz with hzS | ⟨i, rfl⟩
    · rw [show z = _ from hs_eq ⟨z, hzS⟩]
      exact hdiv_mem _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ (⟨z, hzS⟩ : S))).trans
        (dvd_mul_left _ _))
    · exact hdiv_mem _ _ hΔ_dvd
  let ψ : A₀ →ₐ[k] Localization.Away f :=
    (AlgEquiv.ofInjective toK htoK_inj).symm.toAlgHom.comp (Subalgebra.inclusion hA₀_le_range)
  have hcomp_val : toK.comp ψ = A₀.val := by
    ext a
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjective toK htoK_inj).apply_symm_apply ⟨a.1, hA₀_le_range a.2⟩)
  have hsep_eval : ∀ (x y : A →ₐ[k] k) (hx : IsUnit (x f)) (hy : IsUnit (y f)),
      (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hx).comp ψ =
        (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hy).comp ψ →
        orbitAnnihilator G v x = orbitAnnihilator G v y := by
    intro x y hx hy heq
    have hxΔ : x Δ ≠ 0 := fun h0 ↦ hx.ne_zero (by simp [f, h0])
    have hyΔ : y Δ ≠ 0 := fun h0 ↦ hy.ne_zero (by simp [f, h0])
    refine (hsep x y hxΔ hyΔ).mpr fun i ↦ ?_
    let ri : A₀ := ⟨algebraMap A (FractionRing A) (num i) / algebraMap A (FractionRing A) Δ,
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))⟩
    have hrel : algebraMap A (Localization.Away f) Δ * ψ ri =
        algebraMap A (Localization.Away f) (num i) := by
      apply htoK_inj
      have hψri : toK (ψ ri) = ri.1 := congrArg (fun φ : A₀ →ₐ[k] FractionRing A ↦ φ ri) hcomp_val
      have hΔK := (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr hΔ
      rw [map_mul, htoK_alg, htoK_alg, hψri]; exact mul_div_cancel₀ _ hΔK
    have hl : ∀ (z : A →ₐ[k] k) (hz : IsUnit (z f)) (_hzΔ : z Δ ≠ 0),
        IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hz (ψ ri) =
          (z Δ)⁻¹ * z (num i) := fun z hz hzΔ ↦ by
      have h := congrArg
        (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hz) hrel
      simp only [map_mul, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h
      exact (eq_inv_mul_iff_mul_eq₀ hzΔ).mpr h
    rw [← hl x hx hxΔ, ← hl y hy hyΔ]
    exact congrArg (fun φ : A₀ →ₐ[k] k ↦ φ ri) heq
  have hinv_eval : ∀ (x : A →ₐ[k] k) (g : G) (hx : IsUnit (x f)) (hgx : IsUnit (x (g • f))),
      (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f)
        (f := x.comp (MulSemiringAction.toAlgHom k A g)) f hgx).comp ψ =
        (IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hx).comp ψ := by
    intro x g hx hgx
    ext a
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, ha_rel⟩ := IsLocalization.surj (Submonoid.powers f) (ψ a)
    have hψa : toK (ψ a) = a.1 := congrArg (fun φ : A₀ →ₐ[k] FractionRing A ↦ φ a) hcomp_val
    have hrelK : algebraMap A (FractionRing A) (f ^ n) * a.1 = algebraMap A (FractionRing A) b := by
      have h := congrArg toK ha_rel
      rw [map_mul, htoK_alg, htoK_alg, hψa, mul_comm] at h; exact h
    have hrel_g : algebraMap A (FractionRing A) (g • (f ^ n)) * a.1 =
        algebraMap A (FractionRing A) (g • b) := by
      have h := congrArg (g • ·) hrelK
      rw [smul_mul', hA₀_sub_fix a.2 g, ← algebraMap.coe_smul', ← algebraMap.coe_smul'] at h
      exact h
    have hcross_k := congrArg x (IsFractionRing.injective A (FractionRing A) (by
      rw [map_mul, map_mul, ← hrelK, ← hrel_g]; ring :
      algebraMap A (FractionRing A) ((g • b) * f ^ n) =
        algebraMap A (FractionRing A) (b * (g • f ^ n))))
    have hgfn : g • (f ^ n) = (g • f) ^ n := (MulSemiringAction.toRingHom G A g).map_pow f n
    rw [hgfn] at hcross_k; simp only [map_mul, map_pow] at hcross_k
    let φ₁ := IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f) f hx
    let φ₂ := IsLocalization.Away.liftAlgHom (A := k) (S := Localization.Away f)
      (f := x.comp (MulSemiringAction.toAlgHom k A g)) f hgx
    have hφ₁ : ∀ u : A, φ₁ (algebraMap A (Localization.Away f) u) = x u :=
      fun u ↦ IsLocalization.Away.lift_eq f hx u
    have hφ₂ : ∀ u : A, φ₂ (algebraMap A (Localization.Away f) u) = x (g • u) :=
      fun u ↦ IsLocalization.Away.lift_eq f hgx u
    have h1 := congrArg φ₁ ha_rel
    have h2 := congrArg φ₂ ha_rel
    simp only [map_mul, hφ₁, hφ₂, map_pow] at h1 h2
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hx.ne_zero) (pow_ne_zero n hgx.ne_zero))
    change (x f) ^ n * (x (g • f)) ^ n * φ₂ (ψ a) = (x f) ^ n * (x (g • f)) ^ n * φ₁ (ψ a)
    linear_combination (x f) ^ n * h2 - (x (g • f)) ^ n * h1 + hcross_k
  exact ⟨A₀, f, hf, ψ, ⟨genFin, rfl⟩, hA₀_sub_fix, hA₀_adjoin, hcomp_val, hsep_eval, hinv_eval⟩

end RosenlichtRationalQuotient

end AlgebraicGeometry

/-! ### Positive and negative Rosenlicht quotient witnesses -/

section RosenlichtWitnesses

/-- The $k^\times$-invariant chart $\Omega = \{(x, y) \in k^2 \mid y \neq 0\}$ for the diagonal
scaling action of $k^\times$ on $k \times k$. -/
@[expose] def MulAction.unitsScalingChart (k : Type*) [Field k] : SubMulAction kˣ (k × k) where
  carrier := {p : k × k | p.2 ≠ 0}
  smul_mem' u _ hp := mul_ne_zero u.ne_zero hp

/-- Membership in `PaperLib.MulAction.unitsScalingChart k` is nonvanishing of the second
coordinate. -/
@[simp]
theorem MulAction.mem_unitsScalingChart {k : Type*} [Field k] {p : k × k} :
    p ∈ MulAction.unitsScalingChart k ↔ p.2 ≠ 0 :=
  Iff.rfl

/-- On the dense $k^\times$-invariant open $\Omega = \{(x, y) \in k^2 \mid y \neq 0\}$, the ratio
map $(x, y) \mapsto x / y$ is a geometric quotient for the diagonal scaling action of $k^\times$. -/
theorem MulAction.isGeometricQuotient_unitsScaling_ratio (k : Type*) [Field k] :
    MulAction.IsGeometricQuotient kˣ
      (fun p : MulAction.unitsScalingChart k ↦ p.1.1 / p.1.2) := by
  refine MulAction.isGeometricQuotient_iff.mpr
    ⟨fun q ↦ ⟨⟨(q, 1), one_ne_zero⟩, div_one q⟩, ?_⟩
  intro p₁ p₂
  refine ⟨fun h ↦ ⟨Units.mk0 (p₁.1.2 / p₂.1.2) (div_ne_zero p₁.2 p₂.2),
    Subtype.ext (Prod.ext ?_ (div_mul_cancel₀ _ p₂.2))⟩, ?_⟩
  · change (p₁.1.2 / p₂.1.2) * p₂.1.1 = p₁.1.1
    calc (p₁.1.2 / p₂.1.2) * p₂.1.1 = p₁.1.2 * (p₂.1.1 / p₂.1.2) := by ring
      _ = p₁.1.2 * (p₁.1.1 / p₁.1.2) := by rw [← h]
      _ = p₁.1.1 := mul_div_cancel₀ _ p₁.2
  · rintro ⟨u, h⟩
    have h1 : (u : k) * p₂.1.1 = p₁.1.1 := congrArg (·.1.1) h
    have h2 : (u : k) * p₂.1.2 = p₁.1.2 := congrArg (·.1.2) h
    rw [← h1, ← h2, mul_div_mul_left _ _ u.ne_zero]

/-- Over any field $k$ with a topology making multiplication continuous, the ratio map
$(x, y) \mapsto x / y$ on $\Omega = \{y \neq 0\}$ is an open map. -/
theorem MulAction.isOpenMap_unitsScaling_ratio (k : Type*) [Field k]
    [TopologicalSpace k] [ContinuousMul k] :
    IsOpenMap (fun p : MulAction.unitsScalingChart k ↦ p.1.1 / p.1.2) := fun U hU ↦ by
  have heq : (fun p : MulAction.unitsScalingChart k ↦ p.1.1 / p.1.2) '' U =
      ⋃ u : kˣ, (fun q : k ↦ (⟨((u : k) * q, (u : k)), u.ne_zero⟩ :
        MulAction.unitsScalingChart k)) ⁻¹' U := by
    ext q; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    refine ⟨fun ⟨p, hp, hq⟩ ↦ ⟨Units.mk0 p.1.2 p.2, ?_⟩, fun ⟨u, hu⟩ ↦
      ⟨_, hu, mul_div_cancel_left₀ q u.ne_zero⟩⟩
    subst hq; convert hp using 1; exact Subtype.ext (Prod.ext (mul_div_cancel₀ _ p.2) rfl)
  rw [heq]
  exact isOpen_iUnion fun u ↦ hU.preimage
    (((continuous_const.mul continuous_id).prodMk continuous_const).subtype_mk _)

/-- **No global $T_1$ geometric quotient for diagonal scaling on $\mathbb{A}^2_k$**: whenever
$0 \in \overline{k^\times}$ in a topological field $k$, there is no continuous geometric quotient
$\pi : k \times k \to Y$ into a $T_1$ space $Y$. -/
theorem MulAction.not_exists_continuous_isGeometricQuotient_unitsScaling_t1
    (k : Type*) [Field k] [TopologicalSpace k]
    (h0 : (0 : k) ∈ closure (Set.range ((↑) : kˣ → k)))
    (Y : Type*) [TopologicalSpace Y] [T1Space Y] :
    ¬ ∃ π : k × k → Y, Continuous π ∧ MulAction.IsGeometricQuotient kˣ π := by
  rintro ⟨π, hcont, hquot⟩
  let S : Set k := (fun x : k ↦ (x, (0 : k))) ⁻¹' (π ⁻¹' {π (1, 0)})
  have hS_closed : IsClosed S :=
    (isClosed_singleton.preimage hcont).preimage (continuous_id.prodMk continuous_const)
  have hS_sub : Set.range ((↑) : kˣ → k) ⊆ S := by
    rintro _ ⟨u, rfl⟩; change π ((u : k), 0) = π (1, 0)
    have hsmul : u • ((1 : k), (0 : k)) = ((u : k), 0) :=
      Prod.ext (by simp [Units.smul_def]) (by simp [Units.smul_def])
    rw [← hsmul]; exact hquot.isInvariantMap.map_smul u (1, 0)
  obtain ⟨u, hu⟩ := hquot.eq_iff_mem_orbit.mp ((closure_minimal hS_sub hS_closed) h0)
  have h1 : (u : k) * 1 = 0 := congrArg Prod.fst hu
  exact u.ne_zero (mul_one (u : k) ▸ h1)

/-- **Trivial rational invariants under $f(X) \mapsto f(2X)$**: over a field $k$ of characteristic
zero, every rational function $f \in k(X)$ fixed by a $k$-algebra endomorphism sending
$X \mapsto 2X$ is constant ($f \in k$). -/
theorem RatFunc.eq_C_of_smul_two_invariant {k : Type*} [Field k] [CharZero k]
    (φ : RatFunc k →ₐ[k] RatFunc k) (hφ : φ RatFunc.X = 2 * RatFunc.X)
    {f : RatFunc k} (hf : φ f = f) :
    ∃ c : k, f = RatFunc.C c := by
  let α : Polynomial k →ₐ[k] Polynomial k := Polynomial.aeval (Polynomial.C (2 : k) * Polynomial.X)
  let β : Polynomial k →ₐ[k] Polynomial k :=
    Polynomial.aeval (Polynomial.C ((2 : k)⁻¹) * Polynomial.X)
  have hβα : β.comp α = AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext; simp [α, β, ← mul_assoc, ← Polynomial.C_mul]
  have hα_inj : Function.Injective α :=
    Function.LeftInverse.injective fun p ↦ AlgHom.congr_fun hβα p
  have hφ_poly : ∀ p : Polynomial k,
      φ (algebraMap (Polynomial k) (RatFunc k) p) =
        algebraMap (Polynomial k) (RatFunc k) (α p) := by
    have hcomp : φ.comp (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)) =
        (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).comp α := by
      apply Polynomial.algHom_ext
      simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', α, Polynomial.aeval_X, map_mul,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, hφ]
      change 2 * RatFunc.X = (algebraMap k (RatFunc k) 2) * RatFunc.X; rw [map_ofNat]
    exact fun p ↦ AlgHom.congr_fun hcomp p
  have hα_coeff : ∀ (p : Polynomial k) (i : ℕ), (α p).coeff i = (2 : k) ^ i * p.coeff i := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro i; simp [map_add, hp i, hq i, mul_add]
    | monomial n a =>
      intro i
      simp only [α, Polynomial.aeval_monomial, Polynomial.algebraMap_eq, mul_pow,
        ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_monomial]
      by_cases h : i = n
      · subst h; simp [mul_comm]
      · simp [h]
  have hcop_α : IsCoprime (α f.num) (α f.denom) := f.isCoprime_num_denom.map α.toRingHom
  have hcross : α f.num * f.denom = f.num * α f.denom := by
    apply IsFractionRing.injective (Polynomial k) (RatFunc k)
    have hq0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr
      f.denom_ne_zero
    have hαq0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr
      (fun h0 ↦ f.denom_ne_zero (hα_inj (by rwa [map_zero])))
    have hrat := hf
    conv_lhs at hrat => rw [← f.num_div_denom, map_div₀, hφ_poly, hφ_poly]
    conv_rhs at hrat => rw [← f.num_div_denom]
    rw [map_mul, map_mul]; exact (div_eq_div_iff hαq0 hq0).mp hrat
  have hdvd1 : f.denom ∣ α f.denom :=
    f.isCoprime_num_denom.symm.dvd_of_dvd_mul_left ⟨α f.num, by rw [← hcross, mul_comm]⟩
  have hdvd2 : α f.denom ∣ f.denom :=
    hcop_α.symm.dvd_of_dvd_mul_left ⟨f.num, by rw [hcross, mul_comm]⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd hdvd1 hdvd2
  obtain ⟨c, _, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hαq_eq : α f.denom = Polynomial.C c * f.denom := by rw [← hu, ← hcu, mul_comm]
  let d := f.denom.natDegree
  have hc_eq : c = (2 : k) ^ d := by
    have hd := congrArg (fun p : Polynomial k ↦ p.coeff d) hαq_eq
    rw [hα_coeff, Polynomial.coeff_C_mul, f.monic_denom.coeff_natDegree, mul_one, mul_one] at hd
    exact hd.symm
  rw [hc_eq] at hαq_eq
  have hαp_eq : α f.num = Polynomial.C ((2 : k) ^ d) * f.num :=
    mul_right_cancel₀ f.denom_ne_zero (by rw [hcross, hαq_eq]; ring)
  have hpow_inj : ∀ i : ℕ, (2 : k) ^ i = (2 : k) ^ d → i = d := fun i hi ↦
    Nat.pow_right_injective (a := 2) (by norm_num)
      (Nat.cast_injective (R := k) (by simpa [Nat.cast_pow, Nat.cast_ofNat] using hi))
  have hzero_coeff : ∀ (p : Polynomial k), α p = Polynomial.C ((2 : k) ^ d) * p →
      ∀ i : ℕ, i ≠ d → p.coeff i = 0 := fun p hp i hid ↦ by
    have hi := congrArg (fun q : Polynomial k ↦ q.coeff i) hp
    rw [hα_coeff, Polynomial.coeff_C_mul] at hi
    exact (mul_eq_zero.mp (by linear_combination hi : ((2 : k) ^ i - (2 : k) ^ d) * p.coeff i = 0))
      |>.resolve_left (sub_ne_zero.mpr fun h ↦ hid (hpow_inj i h))
  have hq_eq : f.denom = Polynomial.X ^ d := by
    ext i; rw [Polynomial.coeff_X_pow]
    by_cases hid : i = d
    · subst hid; simp only [↓reduceIte]; exact f.monic_denom.coeff_natDegree
    · simp [hid, hzero_coeff _ hαq_eq i hid]
  have hp_eq : f.num = Polynomial.C (f.num.coeff d) * Polynomial.X ^ d := by
    ext i; rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hid : i = d
    · subst hid; simp
    · simp [hid, hzero_coeff _ hαp_eq i hid]
  refine ⟨f.num.coeff d, ?_⟩
  conv_lhs => rw [← f.num_div_denom, hp_eq, hq_eq, map_mul]
  have hXd : algebraMap (Polynomial k) (RatFunc k) (Polynomial.X ^ d) ≠ 0 := by
    rw [← hq_eq]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) (RatFunc k))).mpr
      f.denom_ne_zero
  rw [mul_div_cancel_right₀ _ hXd, RatFunc.algebraMap_C]

/-- The $\mathbb{Z}$-action on a field $k$ of characteristic zero given by $n \cdot z = 2^n z$. -/
@[expose, instance_reducible]
noncomputable def MulAction.zpowTwoAction (k : Type*) [Field k] [CharZero k] :
    MulAction (Multiplicative ℤ) k where
  smul n z := (2 : k) ^ (Multiplicative.toAdd n) * z
  one_smul z := by change (2 : k) ^ (0 : ℤ) * z = z; simp
  mul_smul m n z := by
    change (2 : k) ^ (Multiplicative.toAdd (m * n)) * z =
      (2 : k) ^ (Multiplicative.toAdd m) * ((2 : k) ^ (Multiplicative.toAdd n) * z)
    rw [toAdd_mul, zpow_add₀ (two_ne_zero (α := k)), mul_assoc]

/-- Under the $\mathbb{Z}$-action $n \cdot z = 2^n z$ on a field $k$ of characteristic zero, every
cofinite subset $U \subseteq k$ meets infinitely many $\mathbb{Z}$-orbits. -/
theorem MulAction.infinite_orbits_zpow_two_of_cofinite {k : Type*} [Field k] [CharZero k]
    {U : Set k} (hU : Uᶜ.Finite) :
    let _ := MulAction.zpowTwoAction k
    (Quotient.mk (orbitRel (Multiplicative ℤ) k) '' U).Infinite := by
  let _ := MulAction.zpowTwoAction k
  let oddEmb : ℕ → k := fun m ↦ ((2 * m + 1 : ℕ) : k)
  have hodd_inj : Function.Injective oddEmb := fun m₁ m₂ h ↦ by
    have := Nat.cast_injective (R := k) h; omega
  have hquot_inj : Function.Injective
      (fun m : ℕ ↦ Quotient.mk (orbitRel (Multiplicative ℤ) k) (oddEmb m)) := by
    intro m₁ m₂ h
    obtain ⟨n, hn⟩ := Quotient.exact h
    change (2 : k) ^ (Multiplicative.toAdd n) * oddEmb m₂ = oddEmb m₁ at hn
    cases ht : Multiplicative.toAdd n with
    | ofNat a =>
      rw [ht] at hn; change (2 : k) ^ (a : ℤ) * oddEmb m₂ = oddEmb m₁ at hn; rw [zpow_natCast] at hn
      have hnat : 2 ^ a * (2 * m₂ + 1) = 2 * m₁ + 1 :=
        Nat.cast_injective (R := k) (by simpa [oddEmb] using hn)
      cases a with
      | zero => omega
      | succ b => have hmod := congrArg (· % 2) hnat; simp [pow_succ', mul_assoc] at hmod
    | negSucc a =>
      rw [ht, zpow_negSucc] at hn
      have h2 : (2 : k) ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
      have hmul : oddEmb m₂ = (2 : k) ^ (a + 1) * oddEmb m₁ := by
        have := congrArg (fun t ↦ (2 : k) ^ (a + 1) * t) hn
        simpa only [← mul_assoc, mul_inv_cancel₀ h2, one_mul] using this
      have hnat : 2 * m₂ + 1 = 2 ^ (a + 1) * (2 * m₁ + 1) :=
        Nat.cast_injective (R := k) (by simpa [oddEmb] using hmul)
      have hmod := congrArg (· % 2) hnat; simp [pow_succ', mul_assoc] at hmod
  have hS_inf : (oddEmb ⁻¹' U).Infinite :=
    (Set.infinite_univ.sdiff (hU.preimage hodd_inj.injOn)).mono fun m hm ↦ by simpa using hm.2
  refine (hS_inf.image hquot_inj.injOn).mono ?_
  rintro _ ⟨m, hm, rfl⟩; exact ⟨oddEmb m, hm, rfl⟩

end RosenlichtWitnesses

end PaperLib
