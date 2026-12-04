/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarModelTheory.ContinuousEmbeddings
public import PaperLib.Analysis.CStarModelTheory.LocalLifting
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import PaperLib.Analysis.CStarModelTheory.WEP
public import PaperLib.Analysis.OperatorAlgebraClassification.QuantumCorrelations
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.CStarAlgebra.BidualMultiplier
import PaperLib.Analysis.CStarAlgebra.EnvelopingVNA
import PaperLib.Analysis.CStarAlgebra.EtaleGroupoid.FreeGroup
import PaperLib.Analysis.CStarAlgebra.FreeGroupHaagerup
import PaperLib.Analysis.CStarAlgebra.TracialUltraproduct
import PaperLib.Analysis.CStarModelTheory.ChangLosSuszko
import PaperLib.Analysis.CStarModelTheory.FreeGroupNuclearity
import PaperLib.Analysis.CStarModelTheory.KeislerShelah
import PaperLib.Analysis.CStarModelTheory.SpatialWEPBridge
import PaperLib.Analysis.CStarModelTheory.UltrapowerWEP

/-!
# Kirchberg Permanence Pillars for QWEP and LLP

This module proves Kirchberg's descent theorem for QWEP along relatively weakly injective
embeddings (`PaperLib.CStarAlgebra.hasQWEP_of_isRelativelyWeaklyInjective`) and its direct
corollaries (ultraroot stability `HasQWEP.of_cstarUltrapower` and Haagerup–Kirchberg QWEP for
countable reduced free group $C^*$-algebras $C^*_r(\mathbf{F}_S)$, including $C^*_r(\mathbb{F})$)
under standard Lean axioms, and retains the two remaining Kirchberg permanence megatheorem pillars
together with their model-theoretic and free-group corollaries:

1. **Proved under standard Lean axioms**:
   - `PaperLib.CStarAlgebra.hasQWEP_of_isRelativelyWeaklyInjective`: descent of `HasQWEP` along
     relatively weakly injective unital $*$-homomorphisms, proved via the pullback closed
     $*$-subalgebra $C = \pi^{-1}(\iota(A)) \le W$, central-projection splitting of the enveloping
     von Neumann algebra $C''$, multiplier extension on the kernel ideal $J = \ker \pi$,
     Sherman–Takeda orthogonal-block norm bounds, and SOT Kaplansky density.
   - `PaperLib.CStarAlgebra.HasQWEP.of_cstarUltrapower`: ultraroot stability of QWEP.
   - `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup`,
     `PaperLib.CStarAlgebra.hasQWEP_reducedFreeGroupCStarAlgebra`: QWEP for countable reduced free
     group $C^*$-algebras $C^*_r(\mathbf{F}_S)$ and $C^*_r(\mathbb{F})$.
   - Unconditional reductions, base cases, and sharpness witnesses:
     `PaperLib.CStarAlgebra.kirchbergQWEPConjecture_iff_hasQWEP_countableFreeGroup`,
     `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_freeGroup_of_isEmpty`,
     `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_isEmpty`,
     `PaperLib.CStarAlgebra.not_isWeakQWEPWitness_freeGroup_of_isEmpty`,
     `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct_of_isEmpty`,
     `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct_complex`,
     `PaperLib.CStarAlgebra.hasQWEP_of_isRelativelyWeaklyInjective_of_hasWEP`,
     `PaperLib.CStarAlgebra.hasQWEP_complex_of_diag_prod`,
     `PaperLib.CStarAlgebra.not_isRelativelyWeaklyInjective_fst_complex_codomain_hasQWEP`.
2. **Canonical megatheorems**:
   - `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct`: closure of `HasQWEP` under
     $\ell^\infty$-products.
   - `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_freeGroup`: `GroupCStarAlgebra (FreeGroup S)`
     has the local lifting property (`HasLLP`) for every countable generating type `S`.
3. **Standard `@[megatheorem_corollary]` consequences**:
   - `PaperLib.CStarAlgebra.HasQWEP.cstarUltraproduct`,
     `PaperLib.CStarAlgebra.isSemanticallyAxiomatizableClass_hasQWEP`,
     `PaperLib.CStarAlgebra.isAxiomatizableClass_hasQWEP`,
     `PaperLib.CStarAlgebra.HasQWEP.iff_of_elementarilyEquivalent`,
     `PaperLib.CStarAlgebra.isClosedUnderDirectedSubalgebras_hasQWEP`,
     `PaperLib.CStarAlgebra.isForallExistsAxiomatizableClass_hasQWEP`:
     $\forall\exists$-axiomatizability of the class of QWEP unital $C^*$-algebras.
   - `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_arbitrary`,
     `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_countableFreeGroup`,
     `PaperLib.CStarAlgebra.hasQWEP_and_not_isNuclear_reducedGroupCStarAlgebra_freeGroup`: QWEP for
     arbitrary reduced free group $C^*$-algebras, LLP for $C^*(\mathbb{F})$, and non-nuclear QWEP
     separation for $|S| \ge 2$.
   - `PaperLib.CStarAlgebra.kirchbergQWEPConjecture_iff_forall_separable_llp_implies_wep`,
     `PaperLib.CStarAlgebra.weakQWEPConjecture_of_kirchbergQWEPConjecture`: Kirchberg's LLP–WEP
     characterization of `KirchbergQWEPConjecture` and conditional implication to
     `WeakQWEPConjecture`.

## Main declarations

- `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct`
- `PaperLib.CStarAlgebra.hasQWEP_of_isRelativelyWeaklyInjective`
- `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_freeGroup`
- `PaperLib.CStarAlgebra.HasQWEP.cstarUltraproduct`,
  `PaperLib.CStarAlgebra.HasQWEP.of_cstarUltrapower`,
  `PaperLib.CStarAlgebra.isSemanticallyAxiomatizableClass_hasQWEP`,
  `PaperLib.CStarAlgebra.isAxiomatizableClass_hasQWEP`,
  `PaperLib.CStarAlgebra.HasQWEP.iff_of_elementarilyEquivalent`,
  `PaperLib.CStarAlgebra.isClosedUnderDirectedSubalgebras_hasQWEP`,
  `PaperLib.CStarAlgebra.isForallExistsAxiomatizableClass_hasQWEP`
- `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup`,
  `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_arbitrary`,
  `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_countableFreeGroup`,
  `PaperLib.CStarAlgebra.hasQWEP_reducedFreeGroupCStarAlgebra`,
  `PaperLib.CStarAlgebra.hasQWEP_and_not_isNuclear_reducedGroupCStarAlgebra_freeGroup`
- `PaperLib.CStarAlgebra.kirchbergQWEPConjecture_iff_forall_separable_llp_implies_wep`,
  `PaperLib.CStarAlgebra.weakQWEPConjecture_of_kirchbergQWEPConjecture`
- `PaperLib.CStarAlgebra.kirchbergQWEPConjecture_iff_hasQWEP_countableFreeGroup`,
  `PaperLib.CStarAlgebra.hasLLP_groupCStarAlgebra_freeGroup_of_isEmpty`,
  `PaperLib.CStarAlgebra.hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_isEmpty`,
  `PaperLib.CStarAlgebra.not_isWeakQWEPWitness_freeGroup_of_isEmpty`,
  `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct_of_isEmpty`,
  `PaperLib.CStarAlgebra.hasQWEP_cstarLpProduct_complex`,
  `PaperLib.CStarAlgebra.hasQWEP_of_isRelativelyWeaklyInjective_of_hasWEP`,
  `PaperLib.CStarAlgebra.hasQWEP_complex_of_diag_prod`,
  `PaperLib.CStarAlgebra.not_isRelativelyWeaklyInjective_fst_complex_codomain_hasQWEP`

## References

- E. Kirchberg, *On non-semisplit extensions, tensor products and exactness of group
  $C^*$-algebras*, Invent. Math. **112** (1993), no. 3, 449–489, Corollary 3.3(i) and (iii).
- E. Kirchberg, *Commutants of unitaries in UHF algebras and functorial properties of exactness*,
  J. Reine Angew. Math. **452** (1994), 39–77.
- G. Pisier, *A simple proof of a theorem of Kirchberg and related results on $C^*$-norms*,
  J. Operator Theory **35** (1996), no. 2, 317–335.
- G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Ser. **294**,
  Cambridge Univ. Press, 2003.
- U. Haagerup, *An example of a non nuclear $C^*$-algebra, which has the metric approximation
  property*, Invent. Math. **50** (1978/79), no. 3, 279–293, Lemmas 1.2 and 1.4.
- N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*, Graduate
  Studies in Mathematics **88**, Amer. Math. Soc., 2008, Chapter 13 (Proposition 13.1.4,
  Corollary 13.3.4, Proposition 13.3.7).
-/

public section

open CStarAlgebra
open scoped CStarAlgebra

namespace PaperLib.CStarAlgebra

universe u

/-! ### 1. Unmarked reductions (under standard Lean axioms), base cases, and sharpness witnesses -/

section StandardLeanAxioms

/-- Unconditional equivalence: `KirchbergQWEPConjecture` holds if and only if the full group
$C^*$-algebra `GroupCStarAlgebra CountableFreeGroup` ($C^*(\mathbb{F})$) has Kirchberg's QWEP. -/
theorem kirchbergQWEPConjecture_iff_hasQWEP_countableFreeGroup :
    KirchbergQWEPConjecture ↔ HasQWEP (GroupCStarAlgebra CountableFreeGroup) := by
  rw [kirchbergQWEPConjecture_iff_forall_hasQWEP]
  refine ⟨fun h ↦ h (GroupCStarAlgebra CountableFreeGroup), fun hF A _ _ ↦ ?_⟩
  obtain ⟨π, hπ⟩ := exists_surjective_starAlgHom_from_countableFreeGroup A
  exact hF.of_surjective hπ

/-- Any unital $C^*$-algebra in `Type u` unitally $*$-isomorphic to $\mathbb{C}$ has the local
lifting property (`HasLLP`). -/
private lemma hasLLP_of_starAlgEquiv_complex {A : Type u} [CStarAlgebra A]
    (e : A ≃⋆ₐ[ℂ] ℂ) : HasLLP A := by
  intro B C _ _ π _ φ E _ _
  let toB : ℂ →⋆ₐ[ℂ] B :=
    { Algebra.ofId ℂ B with
      map_star' := fun z ↦ by simp [Algebra.algebraMap_eq_smul_one] }
  let η : A →⋆ₐ[ℂ] B := toB.comp e.toStarAlgHom
  refine ⟨η.toLinearMap.comp E.subtype, IsLocalCCPLift.of_ucpMap E (UCPMap.ofStarAlgHom η) ?_⟩
  intro a
  have ha : (algebraMap ℂ A) (e a) = a := by
    have h1 : a = e.symm (e a) := (e.symm_apply_apply a).symm
    calc
      algebraMap ℂ A (e a) = (e a) • (1 : A) := Algebra.algebraMap_eq_smul_one (e a)
      _ = (e a) • (e.symm 1 : A) := by rw [map_one]
      _ = e.symm ((e a) • (1 : ℂ)) := by rw [map_smul]
      _ = e.symm (e a) := by simp
      _ = a := h1.symm
  calc
    π (UCPMap.ofStarAlgHom η a) = π (algebraMap ℂ B (e a)) := rfl
    _ = (e a) • (1 : C) := by rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    _ = φ ((e a) • (1 : A)) := by rw [map_smul, φ.map_one]
    _ = φ a := by rw [← Algebra.algebraMap_eq_smul_one, ha]

/-- Unconditional empty generating-set base case: when `S` is empty,
`GroupCStarAlgebra (FreeGroup S)` is unitally $*$-isomorphic to $\mathbb{C}$ and has `HasLLP`. -/
theorem hasLLP_groupCStarAlgebra_freeGroup_of_isEmpty (S : Type u) [IsEmpty S] :
    HasLLP (GroupCStarAlgebra (FreeGroup S)) :=
  hasLLP_of_starAlgEquiv_complex (GroupCStarAlgebra.equivComplexOfSubsingleton (FreeGroup S))

/-- Unconditional empty generating-set base case: when `S` is empty,
`ReducedGroupCStarAlgebra (FreeGroup S)` is nuclear and therefore has Kirchberg's QWEP. -/
theorem hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_isEmpty (S : Type u) [IsEmpty S] :
    HasQWEP (ReducedGroupCStarAlgebra (FreeGroup S)) :=
  (isNuclearCStarAlgebra_reducedGroupCStarAlgebra_of_subsingleton (FreeGroup S)).hasQWEP

/-- Sharpness separation: when `S` is empty, both $C^*(\mathbf{F}_S)$ and $C^*_r(\mathbf{F}_S)$
are nuclear and hence cannot witness `WeakQWEPConjecture`, in contrast to non-nuclearity when
`2 ≤ ENat.card S`. -/
theorem not_isWeakQWEPWitness_freeGroup_of_isEmpty (S : Type u) [IsEmpty S] :
    ¬ IsWeakQWEPWitness (GroupCStarAlgebra (FreeGroup S)) ∧
      ¬ IsWeakQWEPWitness (ReducedGroupCStarAlgebra (FreeGroup S)) :=
  ⟨not_isWeakQWEPWitness_of_isNuclear
      (isNuclearCStarAlgebra_groupCStarAlgebra_of_subsingleton (FreeGroup S)),
    not_isWeakQWEPWitness_of_isNuclear
      (isNuclearCStarAlgebra_reducedGroupCStarAlgebra_of_subsingleton (FreeGroup S))⟩

/-- Unconditional empty-index base case for `hasQWEP_cstarLpProduct`: when `I` is empty,
`CStarLpProduct A` is a subsingleton unital $C^*$-algebra and hence has Kirchberg's QWEP under
standard Lean axioms. -/
theorem hasQWEP_cstarLpProduct_of_isEmpty {I : Type u} [IsEmpty I] (A : I → Type u)
    [∀ i, CStarAlgebra (A i)] : HasQWEP (CStarLpProduct A) :=
  have : Subsingleton (CStarLpProduct A) := ⟨fun _ _ ↦ CStarLpProduct.ext isEmptyElim⟩
  (hasWEP_of_subsingleton (CStarLpProduct A)).hasQWEP

/-- Non-degenerate base case for `hasQWEP_cstarLpProduct` under standard Lean axioms: for every
index type `I : Type u`, the bounded $\ell^\infty$-product `CStarLpProduct fun _ : I ↦ ℂ` has
Kirchberg's QWEP. -/
theorem hasQWEP_cstarLpProduct_complex (I : Type u) :
    HasQWEP (CStarLpProduct fun _ : I ↦ ℂ) := by
  let e₁ : CStarMatrix (Fin 1) (Fin 1) ℂ ≃⋆ₐ[ℂ] ℂ := (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
  exact (hasQWEP_cstarLpProduct_cstarMatrix_complex (fun _ : I ↦ 1)).of_surjective
    (CStarLpProduct.mapStarAlgHom_surjective (φ := fun _ : I ↦ e₁.toStarAlgHom) fun _ ↦
      e₁.surjective)

/-- Unconditional WEP-codomain base case for `hasQWEP_of_isRelativelyWeaklyInjective`: if
$\iota : A \to B$ is relatively weakly injective and $B$ has Lance's WEP, then $A$ has
Kirchberg's QWEP under standard Lean axioms. -/
theorem hasQWEP_of_isRelativelyWeaklyInjective_of_hasWEP
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsRelativelyWeaklyInjective ι) (hB : HasWEP B) : HasQWEP A :=
  (HasWEP.of_isRelativelyWeaklyInjective hι hB).hasQWEP

/-- Concrete non-degenerate base-case witness for `hasQWEP_of_isRelativelyWeaklyInjective` under
standard Lean axioms: the diagonal inclusion $\mathbb{C} \hookrightarrow \mathbb{C} \times
\mathbb{C}$ is relatively weakly injective into a WEP codomain (via $\mathbb{C} \times \mathbb{C}
\cong \ell^\infty(\mathrm{Bool}; \mathbb{C})$), yielding `HasQWEP ℂ`. -/
theorem hasQWEP_complex_of_diag_prod : HasQWEP ℂ := by
  let e₁ : CStarMatrix (Fin 1) (Fin 1) ℂ ≃⋆ₐ[ℂ] ℂ := (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm
  let e : CStarLpProduct (fun _ : Bool ↦ CStarMatrix (Fin 1) (Fin 1) ℂ) →⋆ₐ[ℂ] ℂ × ℂ :=
    { toFun := fun x ↦ (e₁ (x false), e₁ (x true))
      map_one' := Prod.ext (map_one _) (map_one _)
      map_mul' := fun x y ↦ Prod.ext (map_mul _ _ _) (map_mul _ _ _)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun x y ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
      commutes' := fun c ↦ Prod.ext (e₁.toStarAlgHom.commutes c) (e₁.toStarAlgHom.commutes c)
      map_star' := fun x ↦ Prod.ext (map_star _ _) (map_star _ _) }
  have he_surj : Function.Surjective e := by
    rintro ⟨a, b⟩
    let M : Bool → CStarMatrix (Fin 1) (Fin 1) ℂ :=
      fun t ↦ if t then e₁.symm b else e₁.symm a
    have hbd : ∃ C : ℝ, ∀ t : Bool, ‖M t‖ ≤ C :=
      ⟨max ‖M false‖ ‖M true‖, fun t ↦ by cases t <;> simp⟩
    refine ⟨CStarLpProduct.ofFun M hbd, Prod.ext ?_ ?_⟩ <;> simp [e, M]
  have he_inj : Function.Injective e := fun x y hxy ↦ CStarLpProduct.ext fun t ↦
    e₁.injective <| by
      cases t
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd hxy
  have hW : HasWEP (ℂ × ℂ) :=
    (hasWEP_cstarLpProduct_cstarMatrix_complex (fun _ : Bool ↦ 1)).of_starAlgEquiv
      (StarAlgEquiv.ofBijective e ⟨he_inj, he_surj⟩)
  exact hasQWEP_of_isRelativelyWeaklyInjective_of_hasWEP
    isRelativelyWeaklyInjective_diag_prod_complex hW

/-- Sharpness witness for `hasQWEP_of_isRelativelyWeaklyInjective`: the first projection
$\mathbb{C} \times \mathbb{C} \to \mathbb{C}$ maps onto a unital $C^*$-algebra with Kirchberg's
QWEP (`HasQWEP ℂ`) yet fails `IsRelativelyWeaklyInjective`, showing that relative weak injectivity
cannot be dropped in favor of arbitrary unital $*$-homomorphisms. -/
theorem not_isRelativelyWeaklyInjective_fst_complex_codomain_hasQWEP :
    HasQWEP ℂ ∧ ¬ IsRelativelyWeaklyInjective (StarAlgHom.fst ℂ ℂ ℂ) :=
  ⟨hasQWEP_complex, not_isRelativelyWeaklyInjective_fst_complex⟩

end StandardLeanAxioms

/-! ### 2. Descent of QWEP along relatively weakly injective embeddings (standard Lean axioms) -/

section RWIDescentProof

open scoped ComplexOrder InnerProductSpace MultiplierAlgebra

private lemma continuous_finset_sum_aux {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset ι) {f : ι → X → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ i ∈ s, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact hfa.add hfs

private lemma cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom {R S : Type*}
    [NonUnitalCStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    [NonUnitalCStarAlgebra S] [PartialOrder S] [StarOrderedRing S]
    (f : R →⋆ₙₐ[ℂ] S) {k : ℕ} {M : CStarMatrix (Fin k) (Fin k) R} (hM : 0 ≤ M) :
    0 ≤ M.map f := by
  rw [StarOrderedRing.nonneg_iff] at hM ⊢
  induction hM using AddSubmonoid.closure_induction with
  | mem X hX =>
    rcases hX with ⟨T, rfl⟩
    refine AddSubmonoid.subset_closure ⟨T.map f, ?_⟩
    ext i j
    simp [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum,
      map_mul, map_star]
  | zero =>
    have h0 : (0 : CStarMatrix (Fin k) (Fin k) R).map f = 0 := by
      ext i j; exact map_zero f
    rw [h0]
    exact AddSubmonoid.zero_mem _
  | add X Y _ _ hX hY =>
    have hadd : (X + Y).map f = X.map f + Y.map f := by
      ext i j; exact map_add f (X i j) (Y i j)
    rw [hadd]
    exact AddSubmonoid.add_mem _ hX hY

private lemma envelopingDualExt_cstarMatrix_nonneg {C : Type u} [CStarAlgebra C]
    [PartialOrder C] [StarOrderedRing C] {k : ℕ} (F : CStarMatrix (Fin k) (Fin k) C →ₚ[ℂ] ℂ)
    {X : CStarMatrix (Fin k) (Fin k) (envelopingVonNeumann C)}
    (hX : @LE.le _ (let _ := CStarAlgebra.spectralOrder (envelopingVonNeumann C); inferInstance)
      0 X) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, envelopingDualExt (matrixEntryFunctional F i j) (X i j) := by
  let _ : PartialOrder (envelopingVonNeumann C) :=
    CStarAlgebra.spectralOrder (envelopingVonNeumann C)
  have _ : StarOrderedRing (envelopingVonNeumann C) :=
    CStarAlgebra.spectralOrderedRing (envelopingVonNeumann C)
  have hrank1 (x : Fin k → envelopingVonNeumann C) :
      0 ≤ ∑ i : Fin k, ∑ j : Fin k,
        envelopingDualExt (matrixEntryFunctional F i j) (star (x i) * x j) := by
    let H := EnvelopingHilbert C
    let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
    have hvec (i j : Fin k) :
        ∃ (N : ℕ) (ξ η : Fin N → H),
          ∀ c : C, matrixEntryFunctional F i j c = ∑ t : Fin N, ⟪η t, envelopingRep C c (ξ t)⟫_ℂ :=
      exists_vector_sum_strongDual (matrixEntryFunctional F i j)
    choose N ξ η hξ using hvec
    have hext (i j : Fin k) (y₁ y₂ : envelopingVonNeumann C) :
        envelopingDualExt (matrixEntryFunctional F i j) (star y₁ * y₂) =
          ∑ t : Fin (N i j),
            ⟪(y₁ : H →L[ℂ] H) (η i j t), (y₂ : H →L[ℂ] H) (ξ i j t)⟫_ℂ := by
      rw [envelopingDualExt_eq_sum_of_forall_apply_eq (hξ i j)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ⟪η i j t, (star (y₁ : H →L[ℂ] H)) ((y₂ : H →L[ℂ] H) (ξ i j t))⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    let g : (Fin k → (H →SLₚₜ[RingHom.id ℂ] H)) → ℂ := fun u ↦
      ∑ i : Fin k, ∑ j : Fin k, ∑ t : Fin (N i j), ⟪u i (η i j t), u j (ξ i j t)⟫_ℂ
    have hg_cont : Continuous g := by
      refine continuous_finset_sum_aux _ fun i _ ↦ continuous_finset_sum_aux _ fun j _ ↦
        continuous_finset_sum_aux _ fun t _ ↦ Continuous.inner ?_ ?_
      · exact ((continuous_apply (η i j t)).comp
          (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) H H).continuous).comp
            (continuous_apply i)
      · exact ((continuous_apply (ξ i j t)).comp
          (PointwiseConvergenceCLM.isEmbedding_coeFn (RingHom.id ℂ) H H).continuous).comp
            (continuous_apply j)
    have hclosed_nonneg : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
      have hset : {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
        ext z; simp [Complex.nonneg_iff, eq_comm]
      rw [hset]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq Complex.continuous_im continuous_const)
    let R : ℝ := ∑ i : Fin k, ‖x i‖
    have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ norm_nonneg (x i)
    let S₀ : Set (H →SLₚₜ[RingHom.id ℂ] H) :=
      q '' (envelopingRep C '' Metric.closedBall 0 R)
    have hx_mem : (fun i : Fin k ↦ q (x i : H →L[ℂ] H)) ∈
        closure (Set.univ.pi fun _ : Fin k ↦ S₀) := by
      rw [closure_pi_set]
      intro i _
      have hxi_le : ‖(x i : H →L[ℂ] H)‖ ≤ R :=
        Finset.single_le_sum (f := fun r : Fin k ↦ ‖x r‖)
          (fun r _ ↦ norm_nonneg (x r)) (Finset.mem_univ i)
      rw [closure_image_toPointwiseConvergenceCLM_envelopingRep_closedBall C hR]
      exact ⟨(x i : H →L[ℂ] H), ⟨(x i).2, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, rfl⟩
    have hgoal : g (fun i : Fin k ↦ q (x i : H →L[ℂ] H)) ∈ {z : ℂ | (0 : ℂ) ≤ z} := by
      refine closure_minimal ?_ (hclosed_nonneg.preimage hg_cont) hx_mem
      intro u hu
      have hu_ex : ∀ i : Fin k, ∃ c : C, q (envelopingRep C c) = u i := fun i ↦ by
        rcases hu i (Set.mem_univ i) with ⟨_, ⟨c, -, rfl⟩, hcu⟩
        exact ⟨c, hcu⟩
      choose c hc using hu_ex
      have hgu : g u = ∑ i : Fin k, ∑ j : Fin k,
          envelopingDualExt (matrixEntryFunctional F i j)
            (star (toEnveloping C (c i)) * toEnveloping C (c j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hext i j]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← hc i, ← hc j]
        rfl
      change 0 ≤ g u
      rw [hgu]
      let M₀ : CStarMatrix (Fin k) (Fin k) C :=
        CStarMatrix.ofMatrix (Matrix.of fun i j ↦ star (c i) * c j)
      have hFsum : (∑ i : Fin k, ∑ j : Fin k,
          envelopingDualExt (matrixEntryFunctional F i j)
            (star (toEnveloping C (c i)) * toEnveloping C (c j))) = F M₀ := by
        calc
          (∑ i : Fin k, ∑ j : Fin k,
              envelopingDualExt (matrixEntryFunctional F i j)
                (star (toEnveloping C (c i)) * toEnveloping C (c j)))
            = ∑ i : Fin k, ∑ j : Fin k, F (cstarMatrixSingle k i j (M₀ i j)) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← map_star, ← map_mul, envelopingDualExt_toEnveloping]
              rfl
          _ = F (∑ i : Fin k, ∑ j : Fin k, cstarMatrixSingle k i j (M₀ i j)) := by
              simp [map_sum]
          _ = F M₀ := by rw [sum_cstarMatrixSingle k M₀]
      rw [hFsum]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h0 : M₀ = 0 := by ext i; exact Fin.elim0 i
        rw [h0, map_zero]
      · let i₀ : Fin k := ⟨0, hk⟩
        let T : CStarMatrix (Fin k) (Fin k) C :=
          CStarMatrix.ofMatrix (Matrix.of fun r j ↦ if r = i₀ then c j else 0)
        have hTT : M₀ = star T * T := by
          ext i j
          simp only [M₀, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
            Matrix.of_apply]
          rw [Fintype.sum_eq_single i₀]
          · simp [T]
          · intro r hr; simp [T, hr]
        rw [hTT]
        exact F.map_nonneg (star_mul_self_nonneg T)
    have hval : g (fun i : Fin k ↦ q (x i : H →L[ℂ] H)) =
        ∑ i : Fin k, ∑ j : Fin k,
          envelopingDualExt (matrixEntryFunctional F i j) (star (x i) * x j) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hext i j]
      rfl
    rwa [hval] at hgoal
  rw [StarOrderedRing.nonneg_iff] at hX
  induction hX using AddSubmonoid.closure_induction with
  | mem Y hY =>
    rcases hY with ⟨S, rfl⟩
    have hsum : (∑ i : Fin k, ∑ j : Fin k,
        envelopingDualExt (matrixEntryFunctional F i j) ((star S * S) i j)) =
        ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
          envelopingDualExt (matrixEntryFunctional F i j) (star (S r i) * S r j) := by
      calc
        (∑ i : Fin k, ∑ j : Fin k,
            envelopingDualExt (matrixEntryFunctional F i j) ((star S * S) i j))
          = ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k,
              envelopingDualExt (matrixEntryFunctional F i j) (star (S r i) * S r j) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
        _ = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k,
              envelopingDualExt (matrixEntryFunctional F i j) (star (S r i) * S r j) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k,
              envelopingDualExt (matrixEntryFunctional F i j) (star (S r i) * S r j) :=
            Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun r _ ↦ hrank1 (fun i ↦ S r i)
  | zero => simp
  | add Y Z _ _ hY hZ =>
    simp only [CStarMatrix.add_apply, map_add, Finset.sum_add_distrib]
    exact add_nonneg hY hZ

private lemma isSelfAdjoint_starProjection_clm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    star K.starProjection = K.starProjection := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    K.inner_starProjection_left_eq_right]

private lemma comm_starProjection_of_invariant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection]
    {T : H →L[ℂ] H} (hTK : ∀ v ∈ K, T v ∈ K) (hTstarK : ∀ v ∈ K, (star T) v ∈ K) :
    T * K.starProjection = K.starProjection * T := by
  have hKorth : ∀ w ∈ Kᗮ, T w ∈ Kᗮ := fun w hw u hu ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact hw _ (hTstarK u hu)
  refine ContinuousLinearMap.ext fun v ↦ ?_
  change T (K.starProjection v) = K.starProjection (T v)
  have h1 : T (K.starProjection v) ∈ K := hTK _ (K.starProjection_apply_mem v)
  have h2 : T v - T (K.starProjection v) ∈ Kᗮ := by
    rw [← map_sub]
    exact hKorth _ (K.sub_starProjection_mem_orthogonal v)
  exact (K.eq_starProjection_of_mem_orthogonal h1 h2).symm

private lemma norm_add_le_of_orthogonal_blocks {C : Type u} [CStarAlgebra C]
    {z X₁ X₂ : envelopingVonNeumann C} (hz_idem : z * z = z) (hz_sa : star z = z)
    (hX₁_blk : z * X₁ * z = X₁) (hX₂_blk : (1 - z) * X₂ * (1 - z) = X₂)
    {r : ℝ} (hr : 0 ≤ r) (hX₁_norm : ‖X₁‖ ≤ r) (hX₂_norm : ‖X₂‖ ≤ r) :
    ‖X₁ + X₂‖ ≤ r := by
  let H := EnvelopingHilbert C
  let p₂ : envelopingVonNeumann C := 1 - z
  have hz_op_idem : (z : H →L[ℂ] H) * (z : H →L[ℂ] H) = (z : H →L[ℂ] H) :=
    congrArg Subtype.val hz_idem
  have hz_op_sa : star (z : H →L[ℂ] H) = (z : H →L[ℂ] H) := congrArg Subtype.val hz_sa
  have horth (u v : H) : ⟪(z : H →L[ℂ] H) u, (p₂ : H →L[ℂ] H) v⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hz_op_sa]
    have hzp : (z : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) v) = 0 := by
      change (z : H →L[ℂ] H) (v - (z : H →L[ℂ] H) v) = 0
      rw [map_sub]
      have hzz : (z : H →L[ℂ] H) ((z : H →L[ℂ] H) v) = (z : H →L[ℂ] H) v :=
        congrArg (fun S : H →L[ℂ] H ↦ S v) hz_op_idem
      rw [hzz, sub_self]
    rw [hzp, inner_zero_right]
  have hpyth_orth (u v : H) :
      ‖(z : H →L[ℂ] H) u + (p₂ : H →L[ℂ] H) v‖ ^ 2 =
        ‖(z : H →L[ℂ] H) u‖ ^ 2 + ‖(p₂ : H →L[ℂ] H) v‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth u v)
    simpa only [← sq] using h
  have hpyth (u : H) : ‖(z : H →L[ℂ] H) u‖ ^ 2 + ‖(p₂ : H →L[ℂ] H) u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← hpyth_orth u u]
    have hsum : (z : H →L[ℂ] H) u + (p₂ : H →L[ℂ] H) u = u := by
      change (z : H →L[ℂ] H) u + (u - (z : H →L[ℂ] H) u) = u
      exact add_sub_cancel _ _
    rw [hsum]
  have hz_le (u : H) : ‖(z : H →L[ℂ] H) u‖ ≤ ‖u‖ := by
    have hsq : ‖(z : H →L[ℂ] H) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [hpyth u, sq_nonneg ‖(p₂ : H →L[ℂ] H) u‖]
    nlinarith [norm_nonneg ((z : H →L[ℂ] H) u), norm_nonneg u]
  have hp₂_le (u : H) : ‖(p₂ : H →L[ℂ] H) u‖ ≤ ‖u‖ := by
    have hsq : ‖(p₂ : H →L[ℂ] H) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      nlinarith [hpyth u, sq_nonneg ‖(z : H →L[ℂ] H) u‖]
    nlinarith [norm_nonneg ((p₂ : H →L[ℂ] H) u), norm_nonneg u]
  change ‖((X₁ + X₂ : envelopingVonNeumann C) : H →L[ℂ] H)‖ ≤ r
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun ξ ↦ ?_
  have h1 := congrArg (fun S : envelopingVonNeumann C ↦ (S : H →L[ℂ] H) ξ) hX₁_blk
  have h2 := congrArg (fun S : envelopingVonNeumann C ↦ (S : H →L[ℂ] H) ξ) hX₂_blk
  have hsplit : ((X₁ + X₂ : envelopingVonNeumann C) : H →L[ℂ] H) ξ =
      (z : H →L[ℂ] H) ((X₁ : H →L[ℂ] H) ((z : H →L[ℂ] H) ξ)) +
      (p₂ : H →L[ℂ] H) ((X₂ : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ)) := by
    change (X₁ : H →L[ℂ] H) ξ + (X₂ : H →L[ℂ] H) ξ = _
    rw [← h1, ← h2]; rfl
  have h1_le : ‖(z : H →L[ℂ] H) ((X₁ : H →L[ℂ] H) ((z : H →L[ℂ] H) ξ))‖ ≤
      r * ‖(z : H →L[ℂ] H) ξ‖ :=
    (hz_le _).trans (((X₁ : H →L[ℂ] H).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hX₁_norm (norm_nonneg _)))
  have h2_le : ‖(p₂ : H →L[ℂ] H) ((X₂ : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ))‖ ≤
      r * ‖(p₂ : H →L[ℂ] H) ξ‖ :=
    (hp₂_le _).trans (((X₂ : H →L[ℂ] H).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hX₂_norm (norm_nonneg _)))
  have hnorm_sq : ‖((X₁ + X₂ : envelopingVonNeumann C) : H →L[ℂ] H) ξ‖ ^ 2 ≤ (r * ‖ξ‖) ^ 2 := by
    rw [hsplit, hpyth_orth]
    have hsq1 : ‖(z : H →L[ℂ] H) ((X₁ : H →L[ℂ] H) ((z : H →L[ℂ] H) ξ))‖ ^ 2 ≤
        r ^ 2 * ‖(z : H →L[ℂ] H) ξ‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1_le 2
    have hsq2 : ‖(p₂ : H →L[ℂ] H) ((X₂ : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ))‖ ^ 2 ≤
        r ^ 2 * ‖(p₂ : H →L[ℂ] H) ξ‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h2_le 2
    calc
      ‖(z : H →L[ℂ] H) ((X₁ : H →L[ℂ] H) ((z : H →L[ℂ] H) ξ))‖ ^ 2 +
          ‖(p₂ : H →L[ℂ] H) ((X₂ : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ))‖ ^ 2
        ≤ r ^ 2 * ‖(z : H →L[ℂ] H) ξ‖ ^ 2 + r ^ 2 * ‖(p₂ : H →L[ℂ] H) ξ‖ ^ 2 :=
          add_le_add hsq1 hsq2
      _ = r ^ 2 * (‖(z : H →L[ℂ] H) ξ‖ ^ 2 + ‖(p₂ : H →L[ℂ] H) ξ‖ ^ 2) := (mul_add _ _ _).symm
      _ = (r * ‖ξ‖) ^ 2 := by rw [hpyth ξ, mul_pow]
  nlinarith [norm_nonneg (((X₁ + X₂ : envelopingVonNeumann C) : H →L[ℂ] H) ξ),
    mul_nonneg hr (norm_nonneg ξ)]

private lemma exists_ideal_multiplier_rep
    {C W B : Type u} [CStarAlgebra C] [CStarAlgebra W] [CStarAlgebra B]
    (e : C →⋆ₐ[ℂ] W) (he : Function.Injective e)
    (π : W →⋆ₐ[ℂ] B) (hπ_ker : ∀ w : W, π w = 0 → ∃ c : C, e c = w) :
    ∃ (z_C : envelopingVonNeumann C) (ρ₁ : W →⋆ₙₐ[ℂ] envelopingVonNeumann C),
      z_C * z_C = z_C ∧ star z_C = z_C ∧
      (∀ c : C, z_C * toEnveloping C c = toEnveloping C c * z_C) ∧
      (∀ w : W, z_C * ρ₁ w * z_C = ρ₁ w) ∧
      (∀ c : C, ρ₁ (e c) = z_C * toEnveloping C c) ∧
      (∀ c : C, π (e c) = 0 → (1 - z_C) * toEnveloping C c = 0) := by
  let J : NonUnitalStarSubalgebra ℂ C :=
    { carrier := {c : C | π (e c) = 0}
      mul_mem' := fun {x y} hx hy ↦ by
        change π (e (x * y)) = 0; rw [map_mul, map_mul, hx, zero_mul]
      add_mem' := fun {x y} hx hy ↦ by
        change π (e (x + y)) = 0; rw [map_add, map_add, hx, hy, add_zero]
      zero_mem' := by change π (e 0) = 0; rw [map_zero, map_zero]
      smul_mem' := fun z {x} hx ↦ by
        change π (e (z • x)) = 0; rw [map_smul, map_smul, hx, smul_zero]
      star_mem' := fun {x} hx ↦ by
        change π (e (star x)) = 0; rw [map_star, map_star, hx, star_zero] }
  have hJ_closed : IsClosed (J : Set C) :=
    isClosed_eq
      ((NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous π).comp
        (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous e))
      continuous_const
  let _ : NonUnitalCStarAlgebra J :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra J (h_closed := hJ_closed)
  have hJ_left_ex (w : W) (j : J) : ∃ c : C, e c = w * e j.1 :=
    hπ_ker (w * e j.1) (by rw [map_mul, j.2, mul_zero])
  have hJ_right_ex (w : W) (j : J) : ∃ c : C, e c = e j.1 * w :=
    hπ_ker (e j.1 * w) (by rw [map_mul, j.2, zero_mul])
  choose mulLeft_val hmulLeft_val using hJ_left_ex
  choose mulRight_val hmulRight_val using hJ_right_ex
  let mulLeft (w : W) (j : J) : J :=
    ⟨mulLeft_val w j, by
      change π (e (mulLeft_val w j)) = 0; rw [hmulLeft_val, map_mul, j.2, mul_zero]⟩
  let mulRight (w : W) (j : J) : J :=
    ⟨mulRight_val w j, by
      change π (e (mulRight_val w j)) = 0; rw [hmulRight_val, map_mul, j.2, zero_mul]⟩
  have hmulLeft_e (w : W) (j : J) : e (mulLeft w j).1 = w * e j.1 := hmulLeft_val w j
  have hmulRight_e (w : W) (j : J) : e (mulRight w j).1 = e j.1 * w := hmulRight_val w j
  have hmulLeft_eq_mul (c : C) (j : J) : (mulLeft (e c) j).1 = c * j.1 :=
    he (by rw [hmulLeft_e, map_mul])
  let H := EnvelopingHilbert C
  let genSet : Set H := {v : H | ∃ (j : J) (ξ : H), v = envelopingRep C j.1 ξ}
  let K_J : Submodule ℂ H := (Submodule.span ℂ genSet).topologicalClosure
  have hKJ_closed : IsClosed (K_J : Set H) :=
    Submodule.isClosed_topologicalClosure (Submodule.span ℂ genSet)
  have _ : CompleteSpace K_J := hKJ_closed.completeSpace_coe
  have hgen_mem (j : J) (ξ : H) : envelopingRep C j.1 ξ ∈ K_J :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, ξ, rfl⟩)
  have hKJ_mapsTo_of_gen {T : H →L[ℂ] H}
      (hT : ∀ (j : J) (ξ : H), T (envelopingRep C j.1 ξ) ∈ K_J) :
      ∀ v ∈ K_J, T v ∈ K_J := fun v hv ↦ by
    have hsub : Submodule.span ℂ genSet ≤ K_J.comap T.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨j, ξ, rfl⟩
      exact hT j ξ
    exact closure_minimal hsub (hKJ_closed.preimage T.continuous) hv
  have hKJ_inv_rep (c : C) : ∀ v ∈ K_J, envelopingRep C c v ∈ K_J :=
    hKJ_mapsTo_of_gen fun j ξ ↦ by
      have hmul : envelopingRep C c (envelopingRep C j.1 ξ) =
          envelopingRep C (mulLeft (e c) j).1 ξ := by
        rw [hmulLeft_eq_mul, map_mul]; rfl
      rw [hmul]
      exact hgen_mem (mulLeft (e c) j) ξ
  have hKJ_inv_comm {T : H →L[ℂ] H}
      (hT : T ∈ (envelopingVonNeumann C : Set (H →L[ℂ] H)).centralizer) :
      ∀ v ∈ K_J, T v ∈ K_J :=
    hKJ_mapsTo_of_gen fun j ξ ↦ by
      have hcomm : envelopingRep C j.1 * T = T * envelopingRep C j.1 :=
        hT _ (toEnveloping C j.1).2
      have hpt : T (envelopingRep C j.1 ξ) = envelopingRep C j.1 (T ξ) :=
        congrArg (fun S : H →L[ℂ] H ↦ S ξ) hcomm.symm
      rw [hpt]
      exact hgen_mem j (T ξ)
  have hz_vna : K_J.starProjection ∈ envelopingVonNeumann C := by
    rw [← SetLike.mem_coe, ← (envelopingVonNeumann C).centralizer_centralizer]
    intro T hT
    have hTstar : star T ∈ (envelopingVonNeumann C : Set (H →L[ℂ] H)).centralizer := by
      intro x hx
      have h1 := congrArg star (hT (star x) (star_mem hx))
      simpa [star_mul, star_star] using h1.symm
    exact comm_starProjection_of_invariant K_J (hKJ_inv_comm hT) (hKJ_inv_comm hTstar)
  let z_C : envelopingVonNeumann C := ⟨K_J.starProjection, hz_vna⟩
  -- Nondegenerate restriction ρ_J : J →⋆ₙₐ[ℂ] (K_J →L[ℂ] K_J)
  let restrictKJ (T : H →L[ℂ] H) : K_J →L[ℂ] K_J :=
    K_J.orthogonalProjectionOnto.comp (T.comp K_J.subtypeL)
  have hrestrictKJ_apply (T : H →L[ℂ] H) (hT : ∀ v ∈ K_J, T v ∈ K_J) (v : K_J) :
      ((restrictKJ T v : K_J) : H) = T v.1 := by
    change K_J.starProjection (T v.1) = T v.1
    exact K_J.starProjection_eq_self_iff.mpr (hT v.1 v.2)
  let ρ_J : J →⋆ₙₐ[ℂ] (K_J →L[ℂ] K_J) :=
    { toFun := fun j ↦ restrictKJ (envelopingRep C j.1)
      map_zero' := by ext v; simp [restrictKJ]
      map_add' := fun j₁ j₂ ↦ by
        refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
        change ((restrictKJ (envelopingRep C (j₁ + j₂).1) v : K_J) : H) =
          ((restrictKJ (envelopingRep C j₁.1) v : K_J) : H) +
          ((restrictKJ (envelopingRep C j₂.1) v : K_J) : H)
        rw [hrestrictKJ_apply _ (hKJ_inv_rep _) v, hrestrictKJ_apply _ (hKJ_inv_rep _) v,
          hrestrictKJ_apply _ (hKJ_inv_rep _) v]
        change envelopingRep C (j₁.1 + j₂.1) v.1 = _
        rw [map_add]; rfl
      map_smul' := fun r j ↦ by
        refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
        change ((restrictKJ (envelopingRep C (r • j).1) v : K_J) : H) =
          r • ((restrictKJ (envelopingRep C j.1) v : K_J) : H)
        rw [hrestrictKJ_apply _ (hKJ_inv_rep _) v, hrestrictKJ_apply _ (hKJ_inv_rep _) v]
        change envelopingRep C (r • j.1) v.1 = _
        rw [map_smul]; rfl
      map_mul' := fun j₁ j₂ ↦ by
        refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
        change ((restrictKJ (envelopingRep C (j₁ * j₂).1) v : K_J) : H) =
          ((restrictKJ (envelopingRep C j₁.1) (restrictKJ (envelopingRep C j₂.1) v) : K_J) : H)
        rw [hrestrictKJ_apply _ (hKJ_inv_rep _) v,
          hrestrictKJ_apply _ (hKJ_inv_rep _) (restrictKJ (envelopingRep C j₂.1) v),
          hrestrictKJ_apply _ (hKJ_inv_rep _) v]
        change envelopingRep C (j₁.1 * j₂.1) v.1 = envelopingRep C j₁.1 (envelopingRep C j₂.1 v.1)
        rw [map_mul]; rfl
      map_star' := fun j ↦ by
        refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        change ⟪(u : H), ((restrictKJ (envelopingRep C (star j).1) v : K_J) : H)⟫_ℂ =
          ⟪((restrictKJ (envelopingRep C j.1) u : K_J) : H), (v : H)⟫_ℂ
        rw [hrestrictKJ_apply _ (hKJ_inv_rep _) v, hrestrictKJ_apply _ (hKJ_inv_rep _) u]
        change ⟪(u : H), envelopingRep C (star j.1) v.1⟫_ℂ = _
        rw [map_star, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right] }
  have hρJ_nondeg : ρ_J.IsNondegenerate := by
    rw [NonUnitalStarAlgHom.isNondegenerate_iff_forall_apply_eq_zero]
    intro v hv
    have horth_span : Submodule.span ℂ genSet ≤ (ℂ ∙ (v : H))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, ξ, rfl⟩
      change envelopingRep C j.1 ξ ∈ (ℂ ∙ (v : H))ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hstar : ((ρ_J (star j) v : K_J) : H) = 0 := by rw [hv (star j)]; rfl
      change ((restrictKJ (envelopingRep C (star j).1) v : K_J) : H) = 0 at hstar
      rw [hrestrictKJ_apply _ (hKJ_inv_rep _) v] at hstar
      refine inner_eq_zero_symm.mp ?_
      change ⟪envelopingRep C j.1 ξ, (v : H)⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star]
      change ⟪ξ, envelopingRep C (star j).1 (v : H)⟫_ℂ = 0
      rw [hstar, inner_zero_right]
    have hv_orth : (v : H) ∈ (ℂ ∙ (v : H))ᗮ :=
      closure_minimal horth_span (Submodule.isClosed_orthogonal _) v.2
    have hinner : ⟪(v : H), (v : H)⟫_ℂ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_orth
    exact Subtype.ext (inner_self_eq_zero.mp hinner)
  -- Multiplier homomorphism toMult : W →⋆ₐ[ℂ] 𝓜(ℂ, J)
  have hcentral (w : W) (a b : J) : mulRight w a * b = a * mulLeft w b :=
    Subtype.ext (he (by
      change e ((mulRight w a).1 * b.1) = e (a.1 * (mulLeft w b).1)
      rw [map_mul, map_mul, hmulRight_e, hmulLeft_e, mul_assoc]))
  let toMultFun (w : W) : 𝓜(ℂ, J) := DoubleCentralizer.ofCentral ℂ (mulLeft w) (mulRight w)
    (hcentral w)
  have htoMult_fst (w : W) (j : J) : (toMultFun w).fst j = mulLeft w j :=
    congrFun (DoubleCentralizer.coe_ofCentral_fst (hcentral w)) j
  have htoMult_snd (w : W) (j : J) : (toMultFun w).snd j = mulRight w j :=
    congrFun (DoubleCentralizer.coe_ofCentral_snd (hcentral w)) j
  let toMult : W →⋆ₐ[ℂ] 𝓜(ℂ, J) :=
    { toFun := toMultFun
      map_one' := DoubleCentralizer.ext_fst fun j ↦ by
        simp only [htoMult_fst, DoubleCentralizer.one_fst, one_apply_eq_self]
        exact Subtype.ext (he (by rw [hmulLeft_e, one_mul]))
      map_mul' := fun w₁ w₂ ↦ DoubleCentralizer.ext_fst fun j ↦ by
        rw [htoMult_fst, DoubleCentralizer.mul_fst]
        change mulLeft (w₁ * w₂) j = (toMultFun w₁).fst ((toMultFun w₂).fst j)
        rw [htoMult_fst, htoMult_fst]
        exact Subtype.ext (he (by rw [hmulLeft_e, hmulLeft_e, hmulLeft_e, mul_assoc]))
      map_zero' := DoubleCentralizer.ext_fst fun j ↦ by
        simp only [htoMult_fst, DoubleCentralizer.zero_fst, zero_apply]
        exact Subtype.ext (he (by rw [hmulLeft_e, zero_mul]; exact (map_zero e).symm))
      map_add' := fun w₁ w₂ ↦ DoubleCentralizer.ext_fst fun j ↦ by
        rw [htoMult_fst]
        change mulLeft (w₁ + w₂) j = (toMultFun w₁).fst j + (toMultFun w₂).fst j
        rw [htoMult_fst, htoMult_fst]
        exact Subtype.ext (he (by
          change e (mulLeft (w₁ + w₂) j).1 = e ((mulLeft w₁ j).1 + (mulLeft w₂ j).1)
          rw [map_add, hmulLeft_e, hmulLeft_e, hmulLeft_e, add_mul]))
      commutes' := fun z ↦ DoubleCentralizer.ext_fst fun j ↦ by
        rw [htoMult_fst]
        change mulLeft (algebraMap ℂ W z) j = z • j
        exact Subtype.ext (he (by
          change e (mulLeft (algebraMap ℂ W z) j).1 = e (z • j.1)
          rw [hmulLeft_e, map_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]))
      map_star' := fun w ↦ DoubleCentralizer.ext_fst fun j ↦ by
        rw [htoMult_fst, DoubleCentralizer.star_fst, htoMult_snd]
        exact Subtype.ext (he (by
          change e (mulLeft (star w) j).1 = e (star (mulRight w (star j)).1)
          rw [hmulLeft_e, map_star, hmulRight_e, star_mul]
          change star w * e j.1 = star w * star (e (star j.1))
          rw [map_star, star_star])) }
  -- Extend ρ_J.multiplierExtension ∘ toMult from K_J to H by zero-padding on K_Jᗮ
  let extKJ : (K_J →L[ℂ] K_J) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun T ↦ K_J.subtypeL.comp (T.comp K_J.orthogonalProjectionOnto)
      map_zero' := by ext ξ; simp
      map_add' := fun T₁ T₂ ↦ by ext ξ; simp
      map_smul' := fun r T ↦ by ext ξ; simp
      map_mul' := fun T₁ T₂ ↦ by
        refine ContinuousLinearMap.ext fun ξ ↦ ?_
        change ((T₁ (T₂ (K_J.orthogonalProjectionOnto ξ)) : K_J) : H) =
          ((T₁ (K_J.orthogonalProjectionOnto
            ((T₂ (K_J.orthogonalProjectionOnto ξ) : K_J) : H)) : K_J) : H)
        rw [K_J.orthogonalProjectionOnto_mem_subspace_eq_self]
      map_star' := fun T ↦ by
        refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
        conv_rhs =>
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
        change ⟪η, ((star T (K_J.orthogonalProjectionOnto ξ) : K_J) : H)⟫_ℂ =
          ⟪((T (K_J.orthogonalProjectionOnto η) : K_J) : H), ξ⟫_ℂ
        rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
              (star T (K_J.orthogonalProjectionOnto ξ)) η,
            ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
              (T (K_J.orthogonalProjectionOnto η)) ξ,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] }
  let ρ₁_op : W →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
    extKJ.comp ((ρ_J.multiplierExtension hρJ_nondeg).toNonUnitalStarAlgHom.comp
      toMult.toNonUnitalStarAlgHom)
  have horth_J (j : J) {u : H} (hu : u ∈ K_Jᗮ) : envelopingRep C j.1 u = 0 := by
    have hsq : ⟪u, envelopingRep C (star j.1 * j.1) u⟫_ℂ = 0 := by
      have hmem : envelopingRep C (star j.1 * j.1) u ∈ K_J := by
        have : star j.1 * j.1 = (star j * j).1 := rfl
        rw [this]; exact hgen_mem (star j * j) u
      exact inner_eq_zero_symm.mp (hu _ hmem)
    rw [map_mul, map_star] at hsq
    change ⟪u, (star (envelopingRep C j.1)) (envelopingRep C j.1 u)⟫_ℂ = 0 at hsq
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right] at hsq
    exact inner_self_eq_zero.mp hsq
  have hρ₁_gen (w : W) (j : J) (ξ : H) :
      ρ₁_op w (envelopingRep C j.1 ξ) = envelopingRep C (mulLeft w j).1 ξ := by
    let v : K_J := ⟨envelopingRep C j.1 ξ, hgen_mem j ξ⟩
    have hv_proj : K_J.orthogonalProjectionOnto (envelopingRep C j.1 ξ) = v :=
      K_J.orthogonalProjectionOnto_mem_subspace_eq_self v
    change (((ρ_J.multiplierExtension hρJ_nondeg (toMult w))
      (K_J.orthogonalProjectionOnto (envelopingRep C j.1 ξ)) : K_J) : H) = _
    rw [hv_proj]
    have hξ_sub : envelopingRep C j.1 (ξ - K_J.starProjection ξ) = 0 :=
      horth_J j (K_J.sub_starProjection_mem_orthogonal ξ)
    have hv_simple : v = ρ_J j (K_J.orthogonalProjectionOnto ξ) := by
      refine Subtype.ext ?_
      change envelopingRep C j.1 ξ =
        ((restrictKJ (envelopingRep C j.1) (K_J.orthogonalProjectionOnto ξ) : K_J) : H)
      rw [hrestrictKJ_apply _ (hKJ_inv_rep _) _]
      change envelopingRep C j.1 ξ = envelopingRep C j.1 (K_J.starProjection ξ)
      rw [← sub_eq_zero, ← map_sub]
      exact hξ_sub
    have hmul_ext :
        (ρ_J.multiplierExtension hρJ_nondeg (toMult w)) * ρ_J j = ρ_J (mulLeft w j) := by
      have h1 := NonUnitalStarAlgHom.multiplierExtension_mul_eq_fst hρJ_nondeg (toMult w) j
      have h2 : (toMult w).fst j = mulLeft w j := htoMult_fst w j
      rwa [h2] at h1
    have hmem_v (u : K_J) :
        ((ρ_J.multiplierExtension hρJ_nondeg (toMult w) (ρ_J j u) : K_J) : H) =
          envelopingRep C (mulLeft w j).1 u.1 := by
      have h1 := congrArg (fun S : K_J →L[ℂ] K_J ↦ ((S u : K_J) : H)) hmul_ext
      change ((ρ_J.multiplierExtension hρJ_nondeg (toMult w) (ρ_J j u) : K_J) : H) =
        ((restrictKJ (envelopingRep C (mulLeft w j).1) u : K_J) : H) at h1
      rw [h1, hrestrictKJ_apply _ (hKJ_inv_rep _) u]
    rw [hv_simple, hmem_v]
    have hmul_sub : envelopingRep C (mulLeft w j).1 (ξ - K_J.starProjection ξ) = 0 :=
      horth_J (mulLeft w j) (K_J.sub_starProjection_mem_orthogonal ξ)
    change envelopingRep C (mulLeft w j).1 (K_J.starProjection ξ) =
      envelopingRep C (mulLeft w j).1 ξ
    rw [← sub_eq_zero, ← map_sub, ← neg_sub ξ (K_J.starProjection ξ), map_neg, hmul_sub, neg_zero]
  have hρ₁_orth (w : W) {u : H} (hu : u ∈ K_Jᗮ) : ρ₁_op w u = 0 := by
    have hproj : K_J.orthogonalProjectionOnto u = 0 :=
      K_J.orthogonalProjectionOnto_eq_zero_iff.mpr hu
    change (((ρ_J.multiplierExtension hρJ_nondeg (toMult w))
      (K_J.orthogonalProjectionOnto u) : K_J) : H) = 0
    rw [hproj, map_zero, Submodule.coe_zero]
  have hρ₁_eq_on_H {S₁ S₂ : H →L[ℂ] H}
      (hgen : ∀ (j : J) (ξ : H), S₁ (envelopingRep C j.1 ξ) = S₂ (envelopingRep C j.1 ξ))
      (horth : ∀ u ∈ K_Jᗮ, S₁ u = S₂ u) : S₁ = S₂ := by
    have hKJ : ∀ v ∈ K_J, S₁ v = S₂ v := fun v hv ↦ by
      have hsub : Submodule.span ℂ genSet ≤ LinearMap.eqLocus S₁.toLinearMap S₂.toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨j, ξ, rfl⟩
        exact hgen j ξ
      exact closure_minimal hsub (isClosed_eq S₁.continuous S₂.continuous) hv
    refine ContinuousLinearMap.ext fun ξ ↦ ?_
    have h1 := hKJ _ (K_J.starProjection_apply_mem ξ)
    have h2 := horth _ (K_J.sub_starProjection_mem_orthogonal ξ)
    have hadd : ξ = K_J.starProjection ξ + (ξ - K_J.starProjection ξ) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hadd, map_add]
    conv_rhs => rw [hadd, map_add]
    rw [h1, h2]
  have hρ₁_mem_vna (w : W) : ρ₁_op w ∈ envelopingVonNeumann C := by
    rw [← SetLike.mem_coe, ← (envelopingVonNeumann C).centralizer_centralizer]
    intro T hT
    have hTstar : star T ∈ (envelopingVonNeumann C : Set (H →L[ℂ] H)).centralizer := by
      intro x hx
      have h1 := congrArg star (hT (star x) (star_mem hx))
      simpa [star_mul, star_star] using h1.symm
    have hTKorth : ∀ u ∈ K_Jᗮ, T u ∈ K_Jᗮ := fun u hu v hv ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
      exact hu _ (hKJ_inv_comm hTstar v hv)
    refine hρ₁_eq_on_H (fun j ξ ↦ ?_) (fun u hu ↦ ?_)
    · change T (ρ₁_op w (envelopingRep C j.1 ξ)) = ρ₁_op w (T (envelopingRep C j.1 ξ))
      have hcomm (c : C) (η : H) : T (envelopingRep C c η) = envelopingRep C c (T η) :=
        congrArg (fun S : H →L[ℂ] H ↦ S η) (hT _ (toEnveloping C c).2).symm
      rw [hρ₁_gen w j ξ, hcomm (mulLeft w j).1 ξ, hcomm j.1 ξ, hρ₁_gen w j (T ξ)]
    · change T (ρ₁_op w u) = ρ₁_op w (T u)
      rw [hρ₁_orth w hu, map_zero, hρ₁_orth w (hTKorth u hu)]
  let ρ₁ : W →⋆ₙₐ[ℂ] envelopingVonNeumann C :=
    { toFun := fun w ↦ ⟨ρ₁_op w, hρ₁_mem_vna w⟩
      map_zero' := Subtype.ext (map_zero ρ₁_op)
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add ρ₁_op w₁ w₂)
      map_smul' := fun r w ↦ Subtype.ext (map_smul ρ₁_op r w)
      map_mul' := fun w₁ w₂ ↦ Subtype.ext (map_mul ρ₁_op w₁ w₂)
      map_star' := fun w ↦ Subtype.ext (map_star ρ₁_op w) }
  refine ⟨z_C, ρ₁, Subtype.ext K_J.isIdempotentElem_starProjection.eq,
    Subtype.ext (isSelfAdjoint_starProjection_clm K_J), ?_, ?_, ?_, ?_⟩
  · intro c
    exact Subtype.ext (comm_starProjection_of_invariant K_J (hKJ_inv_rep c) (by
      rw [← map_star]; exact hKJ_inv_rep (star c))).symm
  · intro w
    refine Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
    change K_J.starProjection (ρ₁_op w (K_J.starProjection ξ)) = ρ₁_op w ξ
    have hmem : ρ₁_op w (K_J.starProjection ξ) ∈ K_J := Submodule.coe_mem _
    rw [K_J.starProjection_eq_self_iff.mpr hmem]
    have hdiff : ρ₁_op w (ξ - K_J.starProjection ξ) = 0 :=
      hρ₁_orth w (K_J.sub_starProjection_mem_orthogonal ξ)
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff.symm
  · intro c
    refine Subtype.ext (hρ₁_eq_on_H (fun j ξ ↦ ?_) (fun u hu ↦ ?_))
    · change ρ₁_op (e c) (envelopingRep C j.1 ξ) =
        K_J.starProjection (envelopingRep C c (envelopingRep C j.1 ξ))
      rw [hρ₁_gen (e c) j ξ]
      have hmul : envelopingRep C c (envelopingRep C j.1 ξ) =
          envelopingRep C (mulLeft (e c) j).1 ξ := by
        rw [hmulLeft_eq_mul, map_mul]; rfl
      rw [hmul, K_J.starProjection_eq_self_iff.mpr (hgen_mem (mulLeft (e c) j) ξ)]
    · change ρ₁_op (e c) u = K_J.starProjection (envelopingRep C c u)
      rw [hρ₁_orth (e c) hu]
      have hcu : envelopingRep C c u ∈ K_Jᗮ := fun v hv ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          ← map_star]
        exact hu _ (hKJ_inv_rep (star c) v hv)
      exact (K_J.starProjection_apply_eq_zero_iff.mpr hcu).symm
  · intro c hc
    refine Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
    change envelopingRep C c ξ - K_J.starProjection (envelopingRep C c ξ) = 0
    rw [sub_eq_zero]
    exact (K_J.starProjection_eq_self_iff.mpr (hgen_mem ⟨c, hc⟩ ξ)).symm

private lemma isRWI_of_pullback_abstract
    {A B W C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra W] [CStarAlgebra C]
    {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A} (hΦ : IsWeakConditionalExpectation ι Φ)
    {π : W →⋆ₐ[ℂ] B} {e : C →⋆ₐ[ℂ] W} (he : Function.Injective e)
    {q : C →⋆ₐ[ℂ] A} (hq_surj : Function.Surjective q)
    (hq_apply : ∀ c : C, ι (q c) = π (e c))
    (hπ_ker : ∀ w : W, π w = 0 → ∃ c : C, e c = w) :
    IsRelativelyWeaklyInjective e := by
  classical
  obtain ⟨z_C, ρ₁, hz_idem, hz_sa, hz_comm, hρ₁_block, hρ₁_on_C, hp₂_ker⟩ :=
    exists_ideal_multiplier_rep e he π hπ_ker
  let p₂ : envelopingVonNeumann C := 1 - z_C
  have hp₂_idem : p₂ * p₂ = p₂ := by
    simp only [p₂, mul_sub, sub_mul, mul_one, one_mul, hz_idem, sub_self, sub_zero]
  have hp₂_sa : star p₂ = p₂ := by simp only [p₂, star_sub, star_one, hz_sa]
  have hp₂_comm (c : C) : p₂ * toEnveloping C c = toEnveloping C c * p₂ := by
    simp only [p₂, sub_mul, mul_sub, one_mul, mul_one, hz_comm]
  -- Quotient representation σ : A →⋆ₙₐ[ℂ] envelopingVonNeumann C on the p₂ summand
  let σ₀ : C →⋆ₙₐ[ℂ] envelopingVonNeumann C :=
    { toFun := fun c ↦ p₂ * toEnveloping C c
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by rw [map_add, mul_add]
      map_smul' := fun r c ↦ by simp only [MonoidHom.id_apply, map_smul, mul_smul_comm]
      map_mul' := fun c₁ c₂ ↦ by
        calc p₂ * toEnveloping C (c₁ * c₂)
          _ = p₂ * (p₂ * toEnveloping C c₁) * toEnveloping C c₂ := by
              rw [← mul_assoc, hp₂_idem, map_mul, mul_assoc]
          _ = p₂ * (toEnveloping C c₁ * p₂) * toEnveloping C c₂ := by rw [hp₂_comm c₁]
          _ = (p₂ * toEnveloping C c₁) * (p₂ * toEnveloping C c₂) := by
              rw [mul_assoc, mul_assoc, ← mul_assoc]
      map_star' := fun c ↦ by
        rw [map_star, star_mul, hp₂_sa, ← map_star, hp₂_comm (star c)] }
  have hσ₀_ker {c : C} (hc : q c = 0) : σ₀ c = 0 :=
    hp₂_ker c (by rw [← hq_apply c, hc, map_zero])
  have hσ₀_eq {c₁ c₂ : C} (h : q c₁ = q c₂) : σ₀ c₁ = σ₀ c₂ := by
    have hs := hσ₀_ker (c := c₁ - c₂) (by rw [map_sub, h, sub_self])
    rw [map_sub, sub_eq_zero] at hs
    exact hs
  choose q_sec hq_sec using hq_surj
  let σ : A →⋆ₙₐ[ℂ] envelopingVonNeumann C :=
    { toFun := fun a ↦ σ₀ (q_sec a)
      map_zero' := hσ₀_ker (hq_sec 0)
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]; exact hσ₀_eq (by rw [hq_sec, map_add, hq_sec, hq_sec])
      map_smul' := fun r a ↦ by
        simp only [MonoidHom.id_apply]
        rw [← map_smul]; exact hσ₀_eq (by rw [hq_sec, map_smul, hq_sec])
      map_mul' := fun a₁ a₂ ↦ by
        rw [← map_mul]; exact hσ₀_eq (by rw [hq_sec, map_mul, hq_sec, hq_sec])
      map_star' := fun a ↦ by
        rw [← map_star]; exact hσ₀_eq (by rw [hq_sec, map_star, hq_sec]) }
  have hσ_q (c : C) : σ (q c) = p₂ * toEnveloping C c := hσ₀_eq (hq_sec (q c))
  have hσ_block (a : A) : p₂ * σ a * p₂ = σ a := by
    rw [← hq_sec a, hσ_q (q_sec a), ← mul_assoc, hp₂_idem, mul_assoc, ← hp₂_comm (q_sec a),
      ← mul_assoc, hp₂_idem]
  -- Dual pullback α : StrongDual ℂ C →L[ℂ] StrongDual ℂ A
  let σ_clm : A →L[ℂ] envelopingVonNeumann C :=
    LinearMap.mkContinuous
      { toFun := σ
        map_add' := map_add σ
        map_smul' := fun r a ↦ map_smul σ r a }
      1 fun a ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le σ a
  let α : StrongDual ℂ C →L[ℂ] StrongDual ℂ A :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ (envelopingDualExt f).comp σ_clm
        map_add' := fun f₁ f₂ ↦ by ext a; simp
        map_smul' := fun r f ↦ by ext a; simp }
      1 fun f ↦ by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun a ↦ ?_
        change ‖envelopingDualExt f (σ a)‖ ≤ ‖f‖ * ‖a‖
        calc ‖envelopingDualExt f (σ a)‖
          _ ≤ ‖envelopingDualExt f‖ * ‖σ a‖ := (envelopingDualExt f).le_opNorm (σ a)
          _ = ‖f‖ * ‖σ a‖ := by rw [norm_envelopingDualExt]
          _ ≤ ‖f‖ * ‖a‖ := mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le σ a)
              (norm_nonneg f)
  have hα_apply (f : StrongDual ℂ C) (a : A) : α f a = envelopingDualExt f (σ a) := rfl
  have hα_norm_le : ‖α‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  -- Assemble Ψ₁, Ψ₂, and Ψ = Ψ₁ + Ψ₂ : W →L[ℂ] Bidual C
  let ρ₁_clm : W →L[ℂ] envelopingVonNeumann C :=
    LinearMap.mkContinuous
      { toFun := ρ₁
        map_add' := map_add ρ₁
        map_smul' := fun r w ↦ map_smul ρ₁ r w }
      1 fun w ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le ρ₁ w
  let π_clm : W →L[ℂ] B :=
    LinearMap.mkContinuous
      { toFun := π
        map_add' := map_add π
        map_smul' := fun r w ↦ map_smul π r w }
      1 fun w ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom w
  let Ψ₁ : W →L[ℂ] Bidual C :=
    (shermanTakedaEquiv C).toLinearIsometry.toContinuousLinearMap.comp ρ₁_clm
  let Ψ₂ : W →L[ℂ] Bidual C := (dualMap α).comp (Φ.toContinuousLinearMap.comp π_clm)
  let Ψ_clm : W →L[ℂ] Bidual C := Ψ₁ + Ψ₂
  have hΨ_apply (w : W) (f : StrongDual ℂ C) :
      Ψ_clm w f = envelopingDualExt f (ρ₁ w) + Φ (π w) (α f) := by
    change shermanTakedaEquiv C (ρ₁ w) f + Φ (π w) (α f) = _
    rw [shermanTakedaEquiv_apply]
  have hΨ_fixes (c : C) : Ψ_clm (e c) = evalBidual C c := by
    ext f
    rw [hΨ_apply, hρ₁_on_C c, ← hq_apply c, hΦ (q c), evalBidual_apply, hα_apply, hσ_q c,
      ← map_add, ← add_mul]
    have hsum : z_C + p₂ = 1 := by simp [p₂]
    rw [hsum, one_mul, envelopingDualExt_toEnveloping, evalBidual_apply]
  have hΨ_norm (w : W) : ‖Ψ_clm w‖ ≤ ‖w‖ := by
    let H := EnvelopingHilbert C
    let X₁ : envelopingVonNeumann C := ρ₁ w
    let X₂ : envelopingVonNeumann C := (shermanTakedaEquiv C).symm (Ψ₂ w)
    have hX₁_norm : ‖X₁‖ ≤ ‖w‖ := NonUnitalStarAlgHom.norm_apply_le ρ₁ w
    have hX₂_norm : ‖X₂‖ ≤ ‖w‖ := by
      rw [LinearIsometryEquiv.norm_map]
      refine ((dualMap α).le_opNorm (Φ (π w))).trans ?_
      have h1 : ‖dualMap α‖ ≤ 1 := (opNorm_dualMap_le α).trans hα_norm_le
      have h2 : ‖Φ (π w)‖ ≤ ‖w‖ :=
        (Φ.norm_apply_le (π w)).trans
          (NonUnitalStarAlgHom.norm_apply_le π.toNonUnitalStarAlgHom w)
      exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (by simpa using h2)
    have hX₂_block : p₂ * X₂ * p₂ = X₂ := by
      refine Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_)
      let vecDual (u v : H) : StrongDual ℂ C :=
        LinearMap.mkContinuous
          { toFun := fun c ↦ ⟪v, envelopingRep C c u⟫_ℂ
            map_add' := fun c₁ c₂ ↦ by simp
            map_smul' := fun r c ↦ by simp }
          (‖v‖ * ‖u‖) fun c ↦ by
            calc ‖⟪v, envelopingRep C c u⟫_ℂ‖
              _ ≤ ‖v‖ * ‖envelopingRep C c u‖ := norm_inner_le_norm _ _
              _ ≤ ‖v‖ * (‖envelopingRep C c‖ * ‖u‖) := by
                  gcongr; exact (envelopingRep C c).le_opNorm u
              _ = ‖v‖ * ‖u‖ * ‖c‖ := by rw [norm_envelopingRep]; ring
      have hvec_ext (u v : H) (y : envelopingVonNeumann C) :
          envelopingDualExt (vecDual u v) y = ⟪v, (y : H →L[ℂ] H) u⟫_ℂ := by
        simpa [vecDual] using envelopingDualExt_eq_sum_of_forall_apply_eq
          (f := vecDual u v) (N := 1) (ξ := ![u]) (η := ![v]) (fun c ↦ by simp [vecDual]) y
      have hp2s : star (p₂ : H →L[ℂ] H) = (p₂ : H →L[ℂ] H) := congrArg Subtype.val hp₂_sa
      have hα_vec : α (vecDual ((p₂ : H →L[ℂ] H) ξ) ((p₂ : H →L[ℂ] H) η)) = α (vecDual ξ η) := by
        ext a
        rw [hα_apply, hα_apply, hvec_ext, hvec_ext]
        have hblk := congrArg (fun S : envelopingVonNeumann C ↦ (S : H →L[ℂ] H) ξ) (hσ_block a)
        conv_rhs => rw [← hblk]
        change ⟪(p₂ : H →L[ℂ] H) η, (σ a : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ)⟫_ℂ =
          ⟪η, (p₂ : H →L[ℂ] H) ((σ a : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ))⟫_ℂ
        conv_rhs =>
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hp2s]
      have hL : ⟪η, ((p₂ * X₂ * p₂ : envelopingVonNeumann C) : H →L[ℂ] H) ξ⟫_ℂ =
          Φ (π w) (α (vecDual ((p₂ : H →L[ℂ] H) ξ) ((p₂ : H →L[ℂ] H) η))) := by
        change ⟪η, (p₂ : H →L[ℂ] H) ((X₂ : H →L[ℂ] H) ((p₂ : H →L[ℂ] H) ξ))⟫_ℂ = _
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hp2s,
          ← hvec_ext, ← shermanTakedaEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
        rfl
      have hR : ⟪η, (X₂ : H →L[ℂ] H) ξ⟫_ℂ = Φ (π w) (α (vecDual ξ η)) := by
        rw [← hvec_ext, ← shermanTakedaEquiv_apply, LinearIsometryEquiv.apply_symm_apply]
        rfl
      rw [hL, hR, hα_vec]
    have hsum_eq : shermanTakedaEquiv C (X₁ + X₂) = Ψ_clm w := by
      rw [map_add, LinearIsometryEquiv.apply_symm_apply]; rfl
    rw [← hsum_eq, LinearIsometryEquiv.norm_map]
    exact norm_add_le_of_orthogonal_blocks hz_idem hz_sa (hρ₁_block w) hX₂_block
      (norm_nonneg w) hX₁_norm hX₂_norm
  let Ψ : UCPBidualMap W C :=
    { toContinuousLinearMap := Ψ_clm
      map_one' := by simpa [map_one] using hΨ_fixes 1
      norm_apply_le' := hΨ_norm
      map_matrix_nonneg' := fun k M hM ↦ by
        intro _ _ F
        let _ : PartialOrder (envelopingVonNeumann C) :=
          CStarAlgebra.spectralOrder (envelopingVonNeumann C)
        have _ : StarOrderedRing (envelopingVonNeumann C) :=
          CStarAlgebra.spectralOrderedRing (envelopingVonNeumann C)
        have hterm1 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
            envelopingDualExt (matrixEntryFunctional F i j) (ρ₁ (M i j)) :=
          envelopingDualExt_cstarMatrix_nonneg F
            (cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom ρ₁ hM)
        let _ : PartialOrder A := CStarAlgebra.spectralOrder A
        have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
        let _ : PartialOrder B := CStarAlgebra.spectralOrder B
        have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
        let G : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ :=
          PositiveLinearMap.mk₀
            { toFun := fun N ↦ ∑ i : Fin k, ∑ j : Fin k,
                envelopingDualExt (matrixEntryFunctional F i j) (σ (N i j))
              map_add' := fun N₁ N₂ ↦ by simp [Finset.sum_add_distrib]
              map_smul' := fun r N ↦ by simp [Finset.mul_sum] }
            fun N hN ↦ envelopingDualExt_cstarMatrix_nonneg F
              (cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom σ hN)
        have hG_entry (i j : Fin k) :
            matrixEntryFunctional G i j = α (matrixEntryFunctional F i j) := by
          ext a
          change (∑ r : Fin k, ∑ s : Fin k,
            envelopingDualExt (matrixEntryFunctional F r s)
              (σ (cstarMatrixSingle k i j a r s))) =
            envelopingDualExt (matrixEntryFunctional F i j) (σ a)
          rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
          · simp
          · intro s hs; simp [hs]
          · intro r hr; simp [hr]
        have hterm2 : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
            Φ (π (M i j)) (α (matrixEntryFunctional F i j)) := by
          have hMπ : 0 ≤ M.map π.toNonUnitalStarAlgHom :=
            cstarMatrix_map_nonneg_of_nonUnitalStarAlgHom π.toNonUnitalStarAlgHom hM
          simpa only [CStarMatrix.map_apply, StarAlgHom.coe_toNonUnitalStarAlgHom, hG_entry] using
            Φ.map_matrix_nonneg k _ hMπ G
        have hsplit_sum :
            (∑ i : Fin k, ∑ j : Fin k,
              (M.map Ψ_clm) i j (matrixEntryFunctional F i j)) =
            (∑ i : Fin k, ∑ j : Fin k,
              envelopingDualExt (matrixEntryFunctional F i j) (ρ₁ (M i j))) +
            (∑ i : Fin k, ∑ j : Fin k,
              Φ (π (M i j)) (α (matrixEntryFunctional F i j))) := by
          simp only [CStarMatrix.map_apply, hΨ_apply, Finset.sum_add_distrib]
        rw [hsplit_sum]
        exact add_nonneg hterm1 hterm2 }
  exact ⟨Ψ, hΨ_fixes⟩

private lemma hasQWEP_of_rwi_of_surjective_wep
    {A B W : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra W]
    {ι : A →⋆ₐ[ℂ] B} {Φ : UCPBidualMap B A} (hΦ : IsWeakConditionalExpectation ι Φ)
    {π : W →⋆ₐ[ℂ] B} (hW : HasWEP W) (hπ : Function.Surjective π) : HasQWEP A := by
  classical
  have hι_inj : Function.Injective ι := hΦ.injective
  have hι_iso : Isometry ι := NonUnitalStarAlgHom.isometry ι hι_inj
  have hι_closed : IsClosed (ι.range : Set B) := hι_iso.isClosedEmbedding.isClosed_range
  let C : StarSubalgebra ℂ W := ι.range.comap π
  have hC_closed : IsClosed (C : Set W) :=
    hι_closed.preimage
      (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous π)
  let _ : CStarAlgebra C := StarSubalgebra.cstarAlgebra C (h_closed := hC_closed)
  have hq_ex : ∀ c : C, ∃ a : A, ι a = π c.1 := fun c ↦ c.2
  choose q_fun hq_eq using hq_ex
  let q : C →⋆ₐ[ℂ] A :=
    { toFun := q_fun
      map_one' := hι_inj (by rw [hq_eq 1, map_one]; exact map_one π)
      map_mul' := fun c₁ c₂ ↦ hι_inj (by
        rw [hq_eq (c₁ * c₂), map_mul, hq_eq c₁, hq_eq c₂]; exact map_mul π c₁.1 c₂.1)
      map_zero' := hι_inj (by rw [hq_eq 0, map_zero]; exact map_zero π)
      map_add' := fun c₁ c₂ ↦ hι_inj (by
        rw [hq_eq (c₁ + c₂), map_add, hq_eq c₁, hq_eq c₂]; exact map_add π c₁.1 c₂.1)
      commutes' := fun z ↦ hι_inj (by
        rw [hq_eq (algebraMap ℂ C z), AlgHomClass.commutes ι z]
        exact AlgHomClass.commutes π z)
      map_star' := fun c ↦ hι_inj (by
        rw [hq_eq (star c), map_star, hq_eq c]; exact map_star π c.1) }
  have hq_surj : Function.Surjective q := fun a ↦ by
    obtain ⟨w, hw⟩ := hπ (ι a)
    refine ⟨⟨w, a, by change ι a = π w; exact hw.symm⟩, hι_inj ?_⟩
    exact (hq_eq _).trans hw
  have hC_rwi : IsRelativelyWeaklyInjective C.subtype :=
    isRWI_of_pullback_abstract hΦ Subtype.val_injective hq_surj hq_eq fun w hw ↦
      ⟨⟨w, ⟨0, by change ι 0 = π w; rw [map_zero, hw]⟩⟩, rfl⟩
  exact (HasWEP.of_isRelativelyWeaklyInjective hC_rwi hW).hasQWEP.of_surjective hq_surj

end RWIDescentProof

/-- **Descent of QWEP along relatively weakly injective embeddings** (Kirchberg 1993, Corollary
3.3(iii); Brown–Ozawa 2008, Proposition 13.3.7): if $\iota : A \to B$ is a relatively weakly
injective unital $*$-homomorphism and $B$ has Kirchberg's QWEP, then $A$ has Kirchberg's QWEP.

Proved under standard Lean axioms via the pullback closed $*$-subalgebra $C = \pi^{-1}(\iota(A))$
inside a WEP cover $\pi : W \twoheadrightarrow B$, central-projection splitting of the enveloping
von Neumann algebra $C''$, multiplier extension on the kernel ideal $J = \ker \pi$, Sherman–Takeda
orthogonal-block norm bounds, and SOT Kaplansky density. -/
theorem hasQWEP_of_isRelativelyWeaklyInjective
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsRelativelyWeaklyInjective ι) (hB : HasQWEP B) : HasQWEP A := by
  rcases hι with ⟨Φ, hΦ⟩
  rcases hB with ⟨W, _, π, hW, hπ⟩
  exact hasQWEP_of_rwi_of_surjective_wep hΦ hW hπ

/-! ### 3. Canonical megatheorems: Kirchberg permanence pillars -/

section Megatheorems

/-- **Closure of QWEP under $\ell^\infty$-products** (Kirchberg 1993, Corollary 3.3(i);
Brown–Ozawa 2008, Corollary 13.3.4): if every $A_i$ ($i \in I$) in a family of unital
$C^*$-algebras has Kirchberg's QWEP, then the bounded $\ell^\infty$-product
`CStarLpProduct A` has Kirchberg's QWEP.

In the literature proof, writing $A_i \cong W_i / J_i$ with each $W_i$ having WEP identifies
$\prod^{\ell^\infty} A_i$ as a quotient of $\prod^{\ell^\infty} W_i$, which satisfies Kirchberg's
tensor-norm criterion $(B \otimes_{\min} C^*(\mathbb{F}) = B \otimes_{\max} C^*(\mathbb{F}))$.

Justification: requires >5,000 LOC of absent operator-space minimal/maximal $C^*$-tensor-product
theory (`min = max` characterization of WEP with $C^*(\mathbb{F})$ and universal $C^*$-tensor norm
exactness for $\ell^\infty$-products of WEP algebras). Every `A i` being QWEP is sharp (coordinate
projections show QWEP passes to factors). -/
megatheorem hasQWEP_cstarLpProduct {I : Type u} (A : I → Type u) [∀ i, CStarAlgebra (A i)]
    (hA : ∀ i, HasQWEP (A i)) : HasQWEP (CStarLpProduct A)

/-- **Local lifting property for full free group $C^*$-algebras** (Kirchberg 1994; Pisier 1996;
Brown–Ozawa 2008, Proposition 13.1.4): for every countable generating type `S`, the full group
$C^*$-algebra `GroupCStarAlgebra (FreeGroup S)` has Kirchberg's local lifting property (`HasLLP`).

Justification: requires >5,000 LOC of absent operator-space duality, Pisier's CB-norm
characterizations of $C^*(\mathbf{F}_S) \otimes_{\min} \mathcal{B}(\mathcal{H}) =
C^*(\mathbf{F}_S) \otimes_{\max} \mathcal{B}(\mathcal{H})$, and the Effros–Haagerup /
Kirchberg local lifting characterization from commuting tensor representations. -/
megatheorem hasLLP_groupCStarAlgebra_freeGroup (S : Type u) [Countable S] :
    HasLLP (GroupCStarAlgebra (FreeGroup S))

end Megatheorems

/-! ### 4. Corollaries: QWEP axiomatizability, free groups, and LLP–WEP -/

section Corollaries

/-- Every $C^*$-ultraproduct $\prod_\omega A_i$ ($I : \mathrm{Type}\ u$) of QWEP unital
$C^*$-algebras has Kirchberg's QWEP. -/
@[megatheorem_corollary]
theorem HasQWEP.cstarUltraproduct {I : Type u} (ω : Ultrafilter I)
    (A : I → Type u) [∀ i, CStarAlgebra (A i)] (hA : ∀ i, HasQWEP (A i)) :
    HasQWEP (CStarUltraproduct ω A) :=
  (hasQWEP_cstarLpProduct A hA).of_surjective (CStarUltraproduct.quotientStarAlgHom_surjective ω A)

/-- Ultraroot stability of QWEP (under standard Lean axioms): if $A^\omega$ has Kirchberg's QWEP,
then $A$ has Kirchberg's QWEP. -/
theorem HasQWEP.of_cstarUltrapower {I : Type u} (ω : Ultrafilter I)
    {A : Type u} [CStarAlgebra A] (hω : HasQWEP (CStarUltrapower ω A)) : HasQWEP A :=
  hasQWEP_of_isRelativelyWeaklyInjective (isRelativelyWeaklyInjective_ultrapowerDiag ω A) hω

/-- The class of QWEP unital $C^*$-algebras in `Type u` is semantically axiomatizable. -/
@[megatheorem_corollary]
theorem isSemanticallyAxiomatizableClass_hasQWEP :
    IsSemanticallyAxiomatizableClass HasQWEP.{u} where
  of_starAlgEquiv e hA := hA.of_starAlgEquiv e
  cstarUltraproduct ω A _ hA := HasQWEP.cstarUltraproduct ω A hA
  of_cstarUltrapower ω _ _ hB := HasQWEP.of_cstarUltrapower ω hB

/-- The class of QWEP unital $C^*$-algebras in `Type u` is syntactically axiomatizable. -/
@[megatheorem_corollary]
theorem isAxiomatizableClass_hasQWEP : IsAxiomatizableClass HasQWEP.{u} :=
  isAxiomatizableClass_of_isSemanticallyAxiomatizableClass
    isSemanticallyAxiomatizableClass_hasQWEP.{u}

/-- Kirchberg's QWEP is invariant under elementary equivalence of unital $C^*$-algebras in
`Type u`. -/
@[megatheorem_corollary]
theorem HasQWEP.iff_of_elementarilyEquivalent {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hAB : ElementarilyEquivalent A B) : HasQWEP A ↔ HasQWEP B :=
  isAxiomatizableClass_hasQWEP.{u}.of_elementarilyEquivalent hAB

/-- The class of QWEP unital $C^*$-algebras in `Type u` is closed under directed unions of closed
$*$-subalgebras. -/
@[megatheorem_corollary]
theorem isClosedUnderDirectedSubalgebras_hasQWEP :
    IsClosedUnderDirectedSubalgebras HasQWEP.{u} :=
  isClosedUnderDirectedSubalgebras_of_cstarUltraproduct_of_rwi
    (fun ω C _ hC ↦ HasQWEP.cstarUltraproduct ω C hC)
    fun _ _ _ _ _ hι hB ↦ hasQWEP_of_isRelativelyWeaklyInjective hι hB

/-- The class of QWEP unital $C^*$-algebras in `Type u` is $\forall\exists$-axiomatizable. -/
@[megatheorem_corollary]
theorem isForallExistsAxiomatizableClass_hasQWEP :
    IsForallExistsAxiomatizableClass HasQWEP.{u} :=
  isForallExistsAxiomatizableClass_of_isClosedUnderDirectedSubalgebras
    isAxiomatizableClass_hasQWEP.{u} isClosedUnderDirectedSubalgebras_hasQWEP.{u}

/-- **QWEP for countable reduced free group $C^*$-algebras** (Haagerup 1978, Lemmas 1.2 and 1.4;
Kirchberg 1993, Corollary 3.3(iii); Brown–Ozawa 2008, Proposition 13.3.7): for every countable
generating type `S`, `ReducedGroupCStarAlgebra (FreeGroup S)` has Kirchberg's QWEP under standard
Lean axioms.

Proved from `hasQWEP_of_isRelativelyWeaklyInjective` and `hasWEP_cstarLpProduct_cstarMatrix_complex`
by embedding `FreeGroup S` into `FreeGroup (Fin 2)` via ping-pong, embedding
`ReducedGroupCStarAlgebra (FreeGroup (Fin 2))` into a tracial matrix ultraproduct via principal
congruence quotients of Sanov's $\mathrm{SL}_2(\mathbb{Z})$ representation, and applying
Haagerup's exponential Herz–Schur multipliers to the right-regular-commutant compression. -/
theorem hasQWEP_reducedGroupCStarAlgebra_freeGroup (S : Type u) [Countable S] :
    HasQWEP (ReducedGroupCStarAlgebra (FreeGroup S)) := by
  classical
  let I : Type u := ULift.{u} ℕ
  let F : Filter I := Filter.comap ULift.down Filter.atTop
  have : F.NeBot := Filter.comap_neBot fun s hs ↦ by
    obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.mp hs
    exact ⟨ULift.up n, hn n le_rfl⟩
  let ω : Ultrafilter I := Ultrafilter.of F
  let G : I → Type := fun i ↦
    FreeGroup (Fin 2) ⧸ EtaleGroupoid.freeGroupFinTwoCongruence i.down
  have (i : I) : Finite (G i) := EtaleGroupoid.freeGroupFinTwoCongruence_finite_quotient i.down
  let _ (i : I) : Fintype (G i) := Fintype.ofFinite (G i)
  let π : ∀ i : I, FreeGroup (Fin 2) →* G i :=
    fun i ↦ QuotientGroup.mk' (EtaleGroupoid.freeGroupFinTwoCongruence i.down)
  have hsep : ∀ g : FreeGroup (Fin 2), g ≠ 1 → ∀ᶠ i in (ω : Filter I), π i g ≠ 1 := by
    intro g hg
    have hg_not_iInter :
        g ∉ ⋂ n : ℕ, (EtaleGroupoid.freeGroupFinTwoCongruence n : Set (FreeGroup (Fin 2))) := by
      rw [EtaleGroupoid.freeGroupFinTwoCongruence_iInter]
      exact hg
    simp only [Set.mem_iInter, not_forall] at hg_not_iInter
    obtain ⟨n₀, hn₀⟩ := hg_not_iInter
    have hmem_F : {i : I | n₀ ≤ i.down} ∈ F :=
      Filter.mem_comap.mpr ⟨Set.Ici n₀, Filter.Ici_mem_atTop n₀, fun _ hi ↦ hi⟩
    have hmem_ω : {i : I | n₀ ≤ i.down} ∈ (ω : Filter I) := Ultrafilter.of_le F hmem_F
    filter_upwards [hmem_ω] with i hi hpi
    apply hn₀
    apply EtaleGroupoid.freeGroupFinTwoCongruence_antitone hi
    exact (QuotientGroup.eq_one_iff g).mp hpi
  let ι₀ := PaperLib.CStarAlgebra.reducedGroupToTracialMatrixUltraproduct ω (FreeGroup (Fin 2)) G π
    hsep
  let E₀ := PaperLib.CStarAlgebra.tracialMatrixUltraproductToL2Expectation ω (FreeGroup (Fin 2)) G π
    hsep
  have hι₀ : IsRelativelyWeaklyInjective ι₀ :=
    PaperLib.CStarAlgebra.isRelativelyWeaklyInjective_of_commute_rightRegular_ucp ι₀ E₀
      (PaperLib.CStarAlgebra.tracialMatrixUltraproductToL2Expectation_comp_emb ω
        (FreeGroup (Fin 2)) G π hsep)
      (PaperLib.CStarAlgebra.commute_rightRegular_tracialMatrixUltraproductToL2Expectation ω
        (FreeGroup (Fin 2)) G π hsep)
  obtain ⟨φ, hφ⟩ := PaperLib.CStarAlgebra.exists_injective_freeGroup_finTwo_of_countable S
  let ι₁ := PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap φ hφ
  have hι₁ : IsRelativelyWeaklyInjective ι₁ :=
    PaperLib.CStarAlgebra.isRelativelyWeaklyInjective_reducedGroupCStarAlgebraMap φ hφ
  exact hasQWEP_of_isRelativelyWeaklyInjective (hι₁.trans hι₀)
    (PaperLib.CStarAlgebra.hasQWEP_tracialMatrixUltraproduct ω (fun i ↦ Fintype.card (G i)))

/-- **QWEP for arbitrary reduced free group $C^*$-algebras** (Haagerup 1978, Lemmas 1.2 and 1.4;
Kirchberg 1993, Corollary 3.3(iii); Brown–Ozawa 2008, Proposition 13.3.7): for every generating type
`S : Type u` (without countability restrictions), `ReducedGroupCStarAlgebra (FreeGroup S)` has
Kirchberg's QWEP, proved by writing $C^*_r(\mathbf{F}_S)$ as the directed union of the closed
$*$-subalgebras $C^*_r(\mathbf{F}_T)$ over finite subsets `T : Finset S` and applying
`isClosedUnderDirectedSubalgebras_hasQWEP`. -/
@[megatheorem_corollary]
theorem hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_arbitrary (S : Type u) :
    HasQWEP (ReducedGroupCStarAlgebra (FreeGroup S)) := by
  classical
  let A := ReducedGroupCStarAlgebra (FreeGroup S)
  let emb (T : Finset S) : ReducedGroupCStarAlgebra (FreeGroup T) →⋆ₐ[ℂ] A :=
    PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap
      (FreeGroup.map (Subtype.val : T → S))
      (FreeGroup.map_injective Subtype.val_injective)
  have hemb_iso (T : Finset S) : Isometry (emb T) :=
    PaperLib.CStarAlgebra.isometry_reducedGroupCStarAlgebraMap _ _
  have hmono {T₁ T₂ : Finset S} (hT : T₁ ⊆ T₂) : (emb T₁).range ≤ (emb T₂).range := by
    let ψ : ReducedGroupCStarAlgebra (FreeGroup T₁) →⋆ₐ[ℂ]
        ReducedGroupCStarAlgebra (FreeGroup T₂) :=
      PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap
        (FreeGroup.map (Set.inclusion hT))
        (FreeGroup.map_injective (Set.inclusion_injective hT))
    have hcomp : (emb T₂).comp ψ = emb T₁ := by
      refine ReducedGroupCStarAlgebra.hom_ext fun g ↦ ?_
      rw [StarAlgHom.comp_apply]
      dsimp only [emb, ψ]
      rw [PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap_ofGroup,
        PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap_ofGroup,
        PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap_ofGroup]
      have hmap :
          (FreeGroup.map (Subtype.val : T₂ → S)).comp (FreeGroup.map (Set.inclusion hT)) =
            FreeGroup.map (Subtype.val : T₁ → S) := by
        ext x
        simp
      change (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S)
          (((FreeGroup.map (Subtype.val : T₂ → S)).comp (FreeGroup.map (Set.inclusion hT))) g) :
            A) = _
      rw [hmap]
    rintro y ⟨x, rfl⟩
    exact ⟨ψ x, DFunLike.congr_fun hcomp x⟩
  let ℱ : Set (StarSubalgebra ℂ A) := Set.range fun T : Finset S ↦ (emb T).range
  refine isClosedUnderDirectedSubalgebras_hasQWEP.{u} A ℱ ?_ ?_ ?_
  · rintro _ ⟨T₁, rfl⟩ _ ⟨T₂, rfl⟩
    exact ⟨(emb (T₁ ∪ T₂)).range, ⟨T₁ ∪ T₂, rfl⟩,
      hmono Finset.subset_union_left, hmono Finset.subset_union_right⟩
  · have hdense : DenseRange fun f : GroupAlgebra (FreeGroup S) ↦
        canonicalQuotient (FreeGroup S) (GroupCStarAlgebra.ofGroupAlgebra (FreeGroup S) f) :=
      (surjective_canonicalQuotient (FreeGroup S)).denseRange.comp
        GroupCStarAlgebra.denseRange_ofGroupAlgebra
        (NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous
          (canonicalQuotient (FreeGroup S)))
    refine hdense.mono ?_
    rintro _ ⟨f, rfl⟩
    have hof : ∀ g : FreeGroup S, ∃ T : Finset S,
        (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) g : A) ∈ ((emb T).range : Set A) := by
      intro g
      induction g using FreeGroup.induction_on with
      | one =>
        refine ⟨∅, 1, ?_⟩
        change emb ∅ 1 = _
        rw [map_one, (ReducedGroupCStarAlgebra.ofGroup (FreeGroup S)).map_one, Submonoid.coe_one]
      | of s =>
        refine ⟨{s}, (ReducedGroupCStarAlgebra.ofGroup (FreeGroup ({s} : Finset S))
            (FreeGroup.of ⟨s, Finset.mem_singleton_self s⟩) :
            ReducedGroupCStarAlgebra (FreeGroup ({s} : Finset S))), ?_⟩
        change emb {s} _ = _
        dsimp only [emb]
        rw [PaperLib.CStarAlgebra.reducedGroupCStarAlgebraMap_ofGroup, FreeGroup.map.of]
      | inv_of s ih =>
        obtain ⟨T, x, hx⟩ := ih
        refine ⟨T, star x, ?_⟩
        change emb T (star x) = _
        have hx' : emb T x = ReducedGroupCStarAlgebra.ofGroup (FreeGroup S) (FreeGroup.of s) := hx
        rw [map_star, hx']
        simp only [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
      | mul g₁ g₂ ih₁ ih₂ =>
        obtain ⟨T₁, h1⟩ := ih₁
        obtain ⟨T₂, h2⟩ := ih₂
        refine ⟨T₁ ∪ T₂, ?_⟩
        rw [map_mul, Submonoid.coe_mul]
        exact (emb (T₁ ∪ T₂)).range.mul_mem
          (hmono Finset.subset_union_left h1) (hmono Finset.subset_union_right h2)
    have hf_mem : ∃ T : Finset S,
        canonicalQuotient (FreeGroup S) (GroupCStarAlgebra.ofGroupAlgebra (FreeGroup S) f) ∈
          ((emb T).range : Set A) := by
      induction f using GroupAlgebra.induction_linear with
      | zero =>
        rw [map_zero, map_zero]
        exact ⟨∅, (emb ∅).range.zero_mem⟩
      | add x y ihx ihy =>
        obtain ⟨T₁, h1⟩ := ihx
        obtain ⟨T₂, h2⟩ := ihy
        refine ⟨T₁ ∪ T₂, ?_⟩
        rw [map_add, map_add]
        exact (emb (T₁ ∪ T₂)).range.add_mem
          (hmono Finset.subset_union_left h1) (hmono Finset.subset_union_right h2)
      | single_case g c =>
        obtain ⟨T, hg⟩ := hof g
        refine ⟨T, ?_⟩
        have hsingle : GroupAlgebra.single g c = c • GroupAlgebra.single g 1 := by simp
        rw [hsingle, map_smul, map_smul, ← GroupCStarAlgebra.coe_ofGroup,
          ← ReducedGroupCStarAlgebra.coe_ofGroup]
        exact (emb T).range.smul_mem hg c
    obtain ⟨T, hT⟩ := hf_mem
    exact Set.mem_iUnion₂.mpr ⟨(emb T).range, ⟨T, rfl⟩, hT⟩
  · rintro _ ⟨T, rfl⟩
    have hclosed : IsClosed ((emb T).range : Set A) :=
      (hemb_iso T).isClosedEmbedding.isClosed_range
    refine ⟨hclosed, ?_⟩
    have : IsClosed ((emb T).range : Set A) := hclosed
    let _ : CStarAlgebra ((emb T).range) := StarSubalgebra.cstarAlgebra _ (h_closed := hclosed)
    let eFun : ReducedGroupCStarAlgebra (FreeGroup T) →⋆ₐ[ℂ] (emb T).range :=
      { toFun := fun x ↦ ⟨emb T x, x, rfl⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y ↦ Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
        commutes' := fun c ↦ Subtype.ext ((emb T).commutes c)
        map_star' := fun x ↦ Subtype.ext (map_star _ _) }
    have he_bij : Function.Bijective eFun :=
      ⟨fun x y hxy ↦ (hemb_iso T).injective (congrArg Subtype.val hxy),
        fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
    let e : ReducedGroupCStarAlgebra (FreeGroup T) ≃⋆ₐ[ℂ] (emb T).range :=
      StarAlgEquiv.ofBijective eFun he_bij
    exact (hasQWEP_reducedGroupCStarAlgebra_freeGroup (↥T)).of_starAlgEquiv e

/-- The full group $C^*$-algebra `GroupCStarAlgebra CountableFreeGroup` ($C^*(\mathbb{F})$) has
Kirchberg's local lifting property (`HasLLP`). -/
@[megatheorem_corollary]
theorem hasLLP_groupCStarAlgebra_countableFreeGroup :
    HasLLP (GroupCStarAlgebra CountableFreeGroup) :=
  hasLLP_groupCStarAlgebra_freeGroup ℕ

/-- The reduced group $C^*$-algebra `ReducedFreeGroupCStarAlgebra` ($C^*_r(\mathbb{F})$) has
Kirchberg's QWEP under standard Lean axioms. -/
theorem hasQWEP_reducedFreeGroupCStarAlgebra :
    HasQWEP ReducedFreeGroupCStarAlgebra :=
  hasQWEP_reducedGroupCStarAlgebra_freeGroup ℕ

/-- For every generating type `S : Type u` with `2 ≤ ENat.card S`,
`ReducedGroupCStarAlgebra (FreeGroup S)` is a non-nuclear unital $C^*$-algebra having Kirchberg's
QWEP, separating `HasQWEP` from nuclearity in every universe `Type u`. -/
@[megatheorem_corollary]
theorem hasQWEP_and_not_isNuclear_reducedGroupCStarAlgebra_freeGroup
    (S : Type u) (hS : 2 ≤ ENat.card S) :
    HasQWEP (ReducedGroupCStarAlgebra (FreeGroup S)) ∧
      ¬ IsNuclearCStarAlgebra (ReducedGroupCStarAlgebra (FreeGroup S)) :=
  ⟨hasQWEP_reducedGroupCStarAlgebra_freeGroup_of_arbitrary S,
    not_isNuclearCStarAlgebra_reducedGroupCStarAlgebra_freeGroup hS⟩

/-- **Kirchberg's LLP–WEP characterization**: `KirchbergQWEPConjecture` holds if and only if
every separable unital $C^*$-algebra in `Type 0` with the LLP has the WEP. -/
@[megatheorem_corollary]
theorem kirchbergQWEPConjecture_iff_forall_separable_llp_implies_wep :
    KirchbergQWEPConjecture ↔
      ∀ (A : Type) [CStarAlgebra A] [TopologicalSpace.SeparableSpace A],
        HasLLP A → HasWEP A := by
  constructor
  · intro hQWEP A _ _ hLLP
    exact hasWEP_of_hasQWEP_of_hasLLP
      (kirchbergQWEPConjecture_iff_forall_hasQWEP.mp hQWEP A) hLLP
  · intro hImp
    exact kirchbergQWEPConjecture_iff_hasQWEP_countableFreeGroup.mpr
      (hImp (GroupCStarAlgebra CountableFreeGroup)
        hasLLP_groupCStarAlgebra_countableFreeGroup).hasQWEP

/-- `KirchbergQWEPConjecture` implies `WeakQWEPConjecture.{0}`, witnessed conditionally by the
non-nuclear unital $C^*$-algebra `GroupCStarAlgebra CountableFreeGroup` ($C^*(\mathbb{F})$). -/
@[megatheorem_corollary]
theorem weakQWEPConjecture_of_kirchbergQWEPConjecture (h : KirchbergQWEPConjecture) :
    WeakQWEPConjecture.{0} := by
  have hQ : HasQWEP (GroupCStarAlgebra CountableFreeGroup) :=
    kirchbergQWEPConjecture_iff_hasQWEP_countableFreeGroup.mp h
  have hW : HasWEP (GroupCStarAlgebra CountableFreeGroup) :=
    hasWEP_of_hasQWEP_of_hasLLP hQ hasLLP_groupCStarAlgebra_countableFreeGroup
  exact (isWeakQWEPWitness_iff.mpr
    ⟨fun hN ↦ not_isNuclearCStarAlgebra_countableFreeGroup
        ((isNuclearCStarAlgebra_congr (StarAlgEquiv.refl ℂ _)).mp hN),
      hW, hasLLP_groupCStarAlgebra_countableFreeGroup⟩).weakQWEPConjecture

end Corollaries

end PaperLib.CStarAlgebra
