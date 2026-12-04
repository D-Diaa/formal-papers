/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.Dimension
import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.Algebra.Bialgebra.TensorProduct
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Split Rank and Real Rank of Affine Linear Algebraic Groups

Let $k$ be a field and let $A$ be a commutative $k$-Hopf algebra representing an affine algebraic
group $G = \mathrm{Spec}(A)$ over $k$. A closed $k$-split torus $\mathbb{G}_m^d \hookrightarrow G$
corresponds contravariantly to a surjective $k$-bialgebra morphism
$A \to k[\mathrm{Multiplicative}(\mathrm{Fin}\,d \to_0 \mathbb{Z})]$, matching the canonical
split-torus coordinate algebra of `TauCeti.SplitTorus`. The **$k$-split rank** of $A$
(`PaperLib.HopfAlgebra.splitRank k A`) is the supremum of all dimensions $d \in \mathbb{N}$ of
closed $k$-split tori in $\mathrm{Spec}(A)$; over $k = \mathbb{R}$ this specializes to the
**real rank** (`PaperLib.HopfAlgebra.realRank A`).

Working directly on canonical commutative Hopf algebras over an arbitrary field $k$ (with zero
characteristic restrictions and no wrapper structures), all results are proved unconditionally
under standard Lean axioms:

1. Downward closure of split-torus dimensions (`PaperLib.HopfAlgebra.hasSplitTorusOfDim_of_le`)
   and the quantitative tangent-space bound
   (`PaperLib.HopfAlgebra.le_finrank_derivation_of_hasSplitTorusOfDim`,
   `PaperLib.HopfAlgebra.splitRank_le_finrank_derivation`,
   `PaperLib.HopfAlgebra.bddAbove_hasSplitTorusOfDim`) for finite-type Hopf algebras via
   `Derivation.instFiniteDimensionalDerivationCounitAlgebra`,
   `TauCeti.Bialgebra.instModuleFiniteCotangentSpace`, `TauCeti.SplitTorus.tangentLinearEquiv`,
   and `TauCeti.derivationCompLieHom_injective_of_surjective`.
2. Exact characterization `HasSplitTorusOfDim k A d ↔ d ≤ splitRank k A` for finite-type $A$.
3. **Additivity on direct products** (`PaperLib.HopfAlgebra.splitRank_tensorProduct`):
   $\mathrm{rank}_k(A \otimes_k B) = \mathrm{rank}_k(A) + \mathrm{rank}_k(B)$ for finite-type
   commutative Hopf algebras $A, B$ over any field $k$, and in particular
   `PaperLib.HopfAlgebra.realRank_tensorProduct` over $\mathbb{R}$. The lower bound tensors
   maximal split tori via `TauCeti.MonoidAlgebra.prodTensorBialgEquiv`; the upper bound projects
   any split torus in $G_1 \times G_2$ to both factors, extracts the character subgroups via
   coalgebra coefficient projections and `BialgHomClass.map_antipode`, applies the PID basis
   theorem `Submodule.basisOfPid`, and bounds the sum of ranks by linear algebra over $\mathbb{Q}$.
4. Concrete computations: $\mathrm{rank}_k(k) = 0$ for the trivial group,
   $\mathrm{rank}_k(\mathbb{G}_m^r) = r$ for every split torus, and
   $\mathrm{rank}_{\mathbb{R}}(\mathbb{G}_m^2 \times \mathbb{G}_m^3) = 5$.

## Main definitions

* `PaperLib.HopfAlgebra.HasSplitTorusOfDim`: existence of a closed $k$-split torus of dimension $d$
  in $\mathrm{Spec}(A)$.
* `PaperLib.HopfAlgebra.splitRank`: the $k$-split rank of a commutative $k$-Hopf algebra.
* `PaperLib.HopfAlgebra.realRank`: the real rank of a commutative $\mathbb{R}$-Hopf algebra.

## Main results

* `PaperLib.HopfAlgebra.hasSplitTorusOfDim_def`, `PaperLib.HopfAlgebra.splitRank_def`,
  `PaperLib.HopfAlgebra.realRank_def`: definitional characterizations of split-torus existence,
  $k$-split rank, and real rank.
* `PaperLib.HopfAlgebra.hasSplitTorusOfDim_zero`, `PaperLib.HopfAlgebra.hasSplitTorusOfDim_of_le`,
  `PaperLib.HopfAlgebra.hasSplitTorusOfDim_of_bialgEquiv`,
  `PaperLib.HopfAlgebra.splitRank_of_bialgEquiv`: basic structural properties and bialgebra
  isomorphism invariance.
* `PaperLib.HopfAlgebra.le_finrank_derivation_of_hasSplitTorusOfDim`,
  `PaperLib.HopfAlgebra.bddAbove_hasSplitTorusOfDim`,
  `PaperLib.HopfAlgebra.hasSplitTorusOfDim_splitRank`,
  `PaperLib.HopfAlgebra.splitRank_le_finrank_derivation`,
  `PaperLib.HopfAlgebra.le_splitRank_of_hasSplitTorusOfDim`,
  `PaperLib.HopfAlgebra.hasSplitTorusOfDim_iff_le_splitRank`: quantitative tangent-space dimension
  bound and exact attainment of `splitRank` for finite-type Hopf algebras.
* `PaperLib.HopfAlgebra.hasSplitTorusOfDim_tensorProduct`,
  `PaperLib.HopfAlgebra.splitRank_tensorProduct`, `PaperLib.HopfAlgebra.realRank_tensorProduct`:
  additivity of $k$-split rank and real rank under direct products (tensor products of coordinate
  Hopf algebras).
* `PaperLib.HopfAlgebra.splitRank_self`, `PaperLib.HopfAlgebra.splitRank_splitTorus`,
  `PaperLib.HopfAlgebra.realRank_splitTorus_tensorProduct`: split-rank evaluations for the trivial
  group, standard split tori, and a concrete real product.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), Graduate Texts in Mathematics 66,
  Chapters 2 and 12, doi:10.1007/978-1-4612-6217-6, ISBN 978-0-387-90421-4.
* S. Montgomery, *Hopf Algebras and Their Actions on Rings* (1993), CBMS Regional Conference Series
  in Mathematics 82, Chapters 1 and 5, doi:10.1090/cbms/082, ISBN 978-0-8218-0738-5.
* [C. Kassel, *Quantum Groups*][Kassel1995] (1995), Graduate Texts in Mathematics 155, Chapter III,
  doi:10.1007/978-1-4612-0783-2, ISBN 0-387-94370-6, MR1321145.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. III, Section 7,
  doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

hopf algebra, algebraic group, split torus, split rank, real rank, character lattice
-/

public section

open scoped TensorProduct

namespace PaperLib.HopfAlgebra

universe u v w

/-- A commutative $k$-Hopf algebra $A$ admits a closed $k$-split torus of dimension $d$ if there
exists a surjective $k$-bialgebra morphism from $A$ onto the coordinate algebra
$k[\mathrm{Multiplicative}(\mathrm{Fin}\,d \to_0 \mathbb{Z})]$ of $\mathbb{G}_m^d$. -/
def HasSplitTorusOfDim (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A]
    (d : ℕ) : Prop :=
  ∃ π : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)), Function.Surjective π

/-- Definitional characterization of `PaperLib.HopfAlgebra.HasSplitTorusOfDim`. -/
theorem hasSplitTorusOfDim_def (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A]
    (d : ℕ) :
    HasSplitTorusOfDim k A d ↔
      ∃ π : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)), Function.Surjective π :=
  Iff.rfl

/-- The **$k$-split rank** of a commutative $k$-Hopf algebra $A$: the supremum of all dimensions
of closed $k$-split tori in $\mathrm{Spec}(A)$. -/
noncomputable def splitRank (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] :
    ℕ :=
  sSup {d : ℕ | HasSplitTorusOfDim k A d}

/-- Definitional expansion of `PaperLib.HopfAlgebra.splitRank`. -/
theorem splitRank_def (k : Type u) [Field k] (A : Type v) [CommRing A] [HopfAlgebra k A] :
    splitRank k A = sSup {d : ℕ | HasSplitTorusOfDim k A d} := by
  unfold splitRank
  rfl

/-- The **real rank** of a commutative $\mathbb{R}$-Hopf algebra $A$, defined as its
$\mathbb{R}$-split rank. -/
noncomputable def realRank (A : Type v) [CommRing A] [HopfAlgebra ℝ A] : ℕ :=
  splitRank ℝ A

/-- Definitional expansion of `PaperLib.HopfAlgebra.realRank`. -/
theorem realRank_def (A : Type v) [CommRing A] [HopfAlgebra ℝ A] :
    realRank A = splitRank ℝ A := by
  unfold realRank
  rfl

section Basic

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- Every commutative $k$-Hopf algebra contains the trivial $0$-dimensional split torus. -/
@[simp]
theorem hasSplitTorusOfDim_zero : HasSplitTorusOfDim k A 0 := by
  let e := (MonoidAlgebra.bialgEquivOfSubsingleton
    (R := k) (Multiplicative (Fin 0 →₀ ℤ))).symm
  refine ⟨e.toBialgHom.comp (Bialgebra.counitBialgHom k A), e.surjective.comp fun r ↦ ?_⟩
  exact ⟨algebraMap k A r, Bialgebra.counit_algebraMap r⟩

/-- Downward closure of split-torus dimensions: if $\mathrm{Spec}(A)$ contains a closed $k$-split
torus of dimension $d_2$ and $d_1 \le d_2$, then it contains one of dimension $d_1$. -/
theorem hasSplitTorusOfDim_of_le {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : HasSplitTorusOfDim k A d₂) :
    HasSplitTorusOfDim k A d₁ := by
  obtain ⟨π, hπ⟩ := h
  let p : (Fin d₂ →₀ ℤ) →+ (Fin d₁ →₀ ℤ) :=
    Finsupp.comapDomain.addMonoidHom (Fin.castLE_injective hle)
  have hp_surj : Function.Surjective p.toMultiplicative := fun f ↦ by
    refine ⟨Multiplicative.ofAdd (Finsupp.mapDomain (Fin.castLE hle) f.toAdd), ?_⟩
    apply Multiplicative.toAdd.injective
    ext i
    exact Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hle) f.toAdd i
  let proj : MonoidAlgebra k (Multiplicative (Fin d₂ →₀ ℤ)) →ₐc[k]
      MonoidAlgebra k (Multiplicative (Fin d₁ →₀ ℤ)) :=
    MonoidAlgebra.mapDomainBialgHom k p.toMultiplicative
  exact ⟨proj.comp π, (MonoidAlgebra.mapDomain_surjective hp_surj).comp hπ⟩

/-- Split-torus existence is invariant under bialgebra isomorphism. -/
theorem hasSplitTorusOfDim_of_bialgEquiv {B : Type w} [CommRing B] [HopfAlgebra k B]
    (e : A ≃ₐc[k] B) {d : ℕ} :
    HasSplitTorusOfDim k A d ↔ HasSplitTorusOfDim k B d := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π.comp e.symm.toBialgHom, hπ.comp e.symm.surjective⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π.comp e.toBialgHom, hπ.comp e.surjective⟩

/-- The $k$-split rank is invariant under bialgebra isomorphism. -/
theorem splitRank_of_bialgEquiv {B : Type w} [CommRing B] [HopfAlgebra k B] (e : A ≃ₐc[k] B) :
    splitRank k A = splitRank k B := by
  simp only [splitRank_def]
  congr 1
  ext d
  exact hasSplitTorusOfDim_of_bialgEquiv e

end Basic

section TangentBound

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [HopfAlgebra k A]

/-- If $A$ is finitely generated as a $k$-algebra, then the dimension of any closed $k$-split
torus in $\mathrm{Spec}(A)$ is bounded above by the dimension of the identity tangent space
$\mathrm{Der}_k(A, k_\varepsilon)$. -/
theorem le_finrank_derivation_of_hasSplitTorusOfDim [Algebra.FiniteType k A] {d : ℕ}
    (h : HasSplitTorusOfDim k A d) :
    d ≤ Module.finrank k (Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) := by
  obtain ⟨π, hπ⟩ := h
  let Φ : (Fin d → k) →ₗ[k] Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k) :=
    (TauCeti.derivationCompLieHom (B := k) π).toLinearMap.comp
      (TauCeti.SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := Fin d)).symm.toLinearMap
  have hΦ_inj : Function.Injective Φ :=
    (TauCeti.derivationCompLieHom_injective_of_surjective (B := k) π hπ).comp
      (TauCeti.SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := Fin d)).symm.injective
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hΦ_inj

/-- If $A$ is finitely generated as a $k$-algebra, the set of dimensions of closed $k$-split tori
in $\mathrm{Spec}(A)$ is bounded above by $\dim_k \mathrm{Der}_k(A, k_\varepsilon)$. -/
theorem bddAbove_hasSplitTorusOfDim [Algebra.FiniteType k A] :
    BddAbove {d : ℕ | HasSplitTorusOfDim k A d} :=
  ⟨Module.finrank k (Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)),
    fun _ hd ↦ le_finrank_derivation_of_hasSplitTorusOfDim hd⟩

/-- A finite-type commutative $k$-Hopf algebra realizes its $k$-split rank by an actual closed
split torus of dimension `splitRank k A`. -/
theorem hasSplitTorusOfDim_splitRank [Algebra.FiniteType k A] :
    HasSplitTorusOfDim k A (splitRank k A) :=
  Nat.sSup_mem ⟨0, hasSplitTorusOfDim_zero⟩ bddAbove_hasSplitTorusOfDim

/-- The $k$-split rank of a finite-type commutative $k$-Hopf algebra is at most the dimension of
its identity tangent space $\mathrm{Der}_k(A, k_\varepsilon)$. -/
theorem splitRank_le_finrank_derivation [Algebra.FiniteType k A] :
    splitRank k A ≤
      Module.finrank k (Derivation k A (TauCeti.Bialgebra.CounitAlgebra k A k)) :=
  le_finrank_derivation_of_hasSplitTorusOfDim hasSplitTorusOfDim_splitRank

/-- If $A$ is of finite type over $k$, any split-torus dimension is at most `splitRank k A`. -/
theorem le_splitRank_of_hasSplitTorusOfDim [Algebra.FiniteType k A] {d : ℕ}
    (h : HasSplitTorusOfDim k A d) : d ≤ splitRank k A :=
  le_csSup bddAbove_hasSplitTorusOfDim h

/-- For a finite-type commutative $k$-Hopf algebra $A$, $\mathrm{Spec}(A)$ contains a closed
$k$-split torus of dimension $d$ if and only if $d \le \mathrm{rank}_k(A)$. -/
theorem hasSplitTorusOfDim_iff_le_splitRank [Algebra.FiniteType k A] {d : ℕ} :
    HasSplitTorusOfDim k A d ↔ d ≤ splitRank k A :=
  ⟨le_splitRank_of_hasSplitTorusOfDim, fun hle ↦
    hasSplitTorusOfDim_of_le hle hasSplitTorusOfDim_splitRank⟩

end TangentBound

section Product

variable {k : Type u} [Field k]

private lemma single_mem_range_of_coeff_ne_zero {A : Type v} [CommRing A] [Bialgebra k A]
    {G : Type*} [Monoid G] (f : A →ₐc[k] MonoidAlgebra k G) {a : A} {g : G}
    (hg : (f a).coeff g ≠ 0) :
    MonoidAlgebra.single g (1 : k) ∈ Set.range f := by
  classical
  -- Step 1: Project the right tensor slot onto the coordinate `coeff g`.
  let φ : MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G :=
    TensorProduct.lift (LinearMap.mk₂ k (fun u v ↦ (v.coeff g) • u)
      (fun u₁ u₂ v ↦ smul_add _ _ _)
      (fun c u v ↦ smul_comm _ _ _)
      (fun u v₁ v₂ ↦ by simp [add_smul])
      (fun c u v ↦ by simp [mul_smul]))
  have hφ_comul : ∀ z : MonoidAlgebra k G,
      φ (Coalgebra.comul (R := k) z) = (z.coeff g) • MonoidAlgebra.single g (1 : k) := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy, add_smul]
    | single m r =>
      rw [MonoidAlgebra.comul_single]
      by_cases hmg : m = g
      · subst hmg
        simp [φ, MonoidAlgebra.smul_single]
      · simp [φ, hmg]
  -- Step 2: Intertwine `Coalgebra.comul` with `f` via a Sweedler representation of `a`.
  let repr := Coalgebra.Repr.arbitrary k a
  have hcomul : Coalgebra.comul (R := k) (f a) =
      ∑ i ∈ repr.index, f (repr.left i) ⊗ₜ[k] f (repr.right i) := by
    have h1 := DFunLike.congr_fun f.map_comp_comul a
    change (TensorProduct.map f.toLinearMap f.toLinearMap) (Coalgebra.comul (R := k) a) =
      Coalgebra.comul (R := k) (f a) at h1
    rw [← h1, ← repr.eq, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rfl
  have hval := hφ_comul (f a)
  rw [hcomul, map_sum] at hval
  have hrhs : ∑ i ∈ repr.index, φ (f (repr.left i) ⊗ₜ[k] f (repr.right i)) =
      f (∑ i ∈ repr.index, ((f (repr.right i)).coeff g) • repr.left i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [φ, map_smul]
  rw [hrhs] at hval
  refine ⟨((f a).coeff g)⁻¹ • ∑ i ∈ repr.index, ((f (repr.right i)).coeff g) • repr.left i, ?_⟩
  rw [map_smul, hval, inv_smul_smul₀ hg]

private noncomputable def imageCharacterSubmodule {A : Type v} [CommRing A] [HopfAlgebra k A]
    {d : ℕ} (f : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ))) :
    Submodule ℤ (Fin d →₀ ℤ) :=
  AddSubgroup.toIntSubmodule
    { carrier := {m : Fin d →₀ ℤ | MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : k) ∈
        Set.range f}
      zero_mem' := ⟨1, by rw [map_one, MonoidAlgebra.one_def, ofAdd_zero]⟩
      add_mem' := by
        rintro m₁ m₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩
        refine ⟨a₁ * a₂, ?_⟩
        rw [map_mul, ha₁, ha₂, MonoidAlgebra.single_mul_single, one_mul, ofAdd_add]
      neg_mem' := by
        rintro m ⟨a, ha⟩
        refine ⟨HopfAlgebraStruct.antipode k a, ?_⟩
        have hant1 : HopfAlgebraStruct.antipode k (1 : k) = 1 := by simp
        rw [BialgHomClass.map_antipode, ha, MonoidAlgebra.antipode_single, hant1, ofAdd_neg] }

private lemma mem_span_imageCharacterSubmodule {A : Type v} [CommRing A] [HopfAlgebra k A]
    {d : ℕ} (f : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ))) (a : A) :
    f a ∈ Submodule.span k
      {MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : k) |
        n ∈ imageCharacterSubmodule f} := by
  rw [← MonoidAlgebra.sum_coeff_single (f a)]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  rw [← mul_one ((f a).coeff g), ← smul_eq_mul, ← MonoidAlgebra.smul_single]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨g.toAdd, ?_, by simp⟩
  have hcg : (f a).coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
  change MonoidAlgebra.single (Multiplicative.ofAdd g.toAdd) (1 : k) ∈ Set.range f
  simpa only [ofAdd_toAdd] using single_mem_range_of_coeff_ne_zero f hcg

private lemma hasSplitTorusOfDim_of_imageCharacterSubmodule {A : Type v} [CommRing A]
    [HopfAlgebra k A] {d : ℕ}
    (f : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)))
    {r : ℕ} (b : Module.Basis (Fin r) ℤ (imageCharacterSubmodule f)) :
    HasSplitTorusOfDim k A r := by
  classical
  -- Step 1: Embed `k[M]` into `k[ℤ^d]` and show `Set.range f ⊆ Set.range ι`.
  set M := imageCharacterSubmodule f
  let ι : MonoidAlgebra k (Multiplicative M) →ₐc[k]
      MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)) :=
    MonoidAlgebra.mapDomainBialgHom k M.subtype.toAddMonoidHom.toMultiplicative
  have hι_inj : Function.Injective ι := by
    refine MonoidAlgebra.mapDomain_injective ?_
    intro x y hxy
    exact Multiplicative.toAdd.injective (Subtype.ext (congr_arg Multiplicative.toAdd hxy))
  have hι_tensor_inj : Function.Injective (TensorProduct.map ι.toLinearMap ι.toLinearMap) := by
    have hl : Function.Injective (LinearMap.lTensor (MonoidAlgebra k (Multiplicative M))
        ι.toLinearMap) := Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
    have hr : Function.Injective (LinearMap.rTensor
        (MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ))) ι.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj
    have hcomp : TensorProduct.map ι.toLinearMap ι.toLinearMap =
        LinearMap.rTensor _ ι.toLinearMap ∘ₗ LinearMap.lTensor _ ι.toLinearMap := by
      ext x y
      simp
    rw [hcomp]
    exact hr.comp hl
  have hrange : ∀ a : A, f a ∈ Set.range ι := by
    intro a
    rw [show Set.range ι = Set.range (MonoidAlgebra.mapDomain (R := k)
        M.subtype.toAddMonoidHom.toMultiplicative) from rfl,
      MonoidAlgebra.mem_range_mapDomain_iff]
    intro g hg
    have hcg : (f a).coeff g ≠ 0 := Finsupp.mem_support_iff.mp hg
    have hm : g.toAdd ∈ M := by
      change MonoidAlgebra.single (Multiplicative.ofAdd g.toAdd) (1 : k) ∈ Set.range f
      simpa only [ofAdd_toAdd] using single_mem_range_of_coeff_ne_zero f hcg
    exact ⟨Multiplicative.ofAdd ⟨g.toAdd, hm⟩, by simp⟩
  -- Step 2: Factor `f` through a surjective bialgebra morphism `ψBialg : A →ₐc[k] k[M]`.
  choose ψ hψ using hrange
  let ψAlg : A →ₐ[k] MonoidAlgebra k (Multiplicative M) :=
    { toFun := ψ
      map_one' := hι_inj (by rw [hψ, map_one, map_one])
      map_mul' := fun x y ↦ hι_inj (by rw [hψ, map_mul, map_mul, hψ, hψ])
      map_zero' := hι_inj (by rw [hψ, map_zero, map_zero])
      map_add' := fun x y ↦ hι_inj (by rw [hψ, map_add, map_add, hψ, hψ])
      commutes' := fun r ↦ hι_inj (by
        rw [hψ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          map_smul, map_smul, map_one, map_one]) }
  let ψBialg : A →ₐc[k] MonoidAlgebra k (Multiplicative M) :=
    BialgHom.ofAlgHom ψAlg
      (by
        ext a
        have h1 : Coalgebra.counit (R := k) (ι (ψ a)) = Coalgebra.counit (R := k) (ψ a) :=
          DFunLike.congr_fun ι.counit_comp (ψ a)
        have h2 : Coalgebra.counit (R := k) (f a) = Coalgebra.counit (R := k) a :=
          DFunLike.congr_fun f.counit_comp a
        change Coalgebra.counit (R := k) (ψ a) = Coalgebra.counit (R := k) a
        rw [← h1, hψ, h2])
      (by
        ext a
        apply hι_tensor_inj
        have h1 := DFunLike.congr_fun ι.map_comp_comul (ψ a)
        have h2 := DFunLike.congr_fun f.map_comp_comul a
        change TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul (R := k) (ψ a)) =
          Coalgebra.comul (R := k) (ι (ψ a)) at h1
        change TensorProduct.map f.toLinearMap f.toLinearMap (Coalgebra.comul (R := k) a) =
          Coalgebra.comul (R := k) (f a) at h2
        change TensorProduct.map ι.toLinearMap ι.toLinearMap
            ((TensorProduct.map ψAlg.toLinearMap ψAlg.toLinearMap) (Coalgebra.comul (R := k) a)) =
          TensorProduct.map ι.toLinearMap ι.toLinearMap (Coalgebra.comul (R := k) (ψ a))
        rw [h1, hψ, ← h2]
        have hrepr := (Coalgebra.Repr.arbitrary k a).eq
        rw [← hrepr, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ι (ψ _) ⊗ₜ[k] ι (ψ _) = f _ ⊗ₜ[k] f _
        rw [hψ, hψ])
  have hψ_surj : Function.Surjective ψBialg := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero ψBialg⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a + c, map_add ψBialg a c⟩
    | single m c =>
      obtain ⟨a, ha⟩ : MonoidAlgebra.single (Multiplicative.ofAdd (m.toAdd : Fin d →₀ ℤ)) (1 : k) ∈
          Set.range f := m.toAdd.2
      refine ⟨c • a, ?_⟩
      apply hι_inj
      rw [map_smul, map_smul, show ι (ψBialg a) = f a from hψ a, ha]
      change c • MonoidAlgebra.single (Multiplicative.ofAdd (m.toAdd : Fin d →₀ ℤ)) (1 : k) =
        MonoidAlgebra.mapDomain M.subtype.toAddMonoidHom.toMultiplicative
          (MonoidAlgebra.single m c)
      rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rfl
  -- Step 3: Transport `k[M]` to `k[ℤ^r]` via the PID basis `b`.
  let e : Multiplicative M ≃* Multiplicative (Fin r →₀ ℤ) :=
    b.repr.toAddEquiv.toMultiplicative
  let eBialg : MonoidAlgebra k (Multiplicative M) ≃ₐc[k]
      MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ)) :=
    MonoidAlgebra.domCongrBialgEquiv k k e
  exact ⟨eBialg.toBialgHom.comp ψBialg, eBialg.surjective.comp hψ_surj⟩

private lemma submodule_basis_sum_repr {d r : ℕ} {M : Submodule ℤ (Fin d →₀ ℤ)}
    (b : Module.Basis (Fin r) ℤ M) {m : Fin d →₀ ℤ} (hm : m ∈ M) :
    m = ∑ i : Fin r, (b.repr ⟨m, hm⟩ i) • (b i : Fin d →₀ ℤ) := by
  have h := congr_arg M.subtype (b.sum_repr ⟨m, hm⟩)
  rw [map_sum] at h
  exact h.symm

private lemma le_add_of_sup_eq_top {d r₁ r₂ : ℕ} {M₁ M₂ : Submodule ℤ (Fin d →₀ ℤ)}
    (hsup : M₁ ⊔ M₂ = ⊤) (b₁ : Module.Basis (Fin r₁) ℤ M₁) (b₂ : Module.Basis (Fin r₂) ℤ M₂) :
    d ≤ r₁ + r₂ := by
  -- Step 1: Form the `ℚ`-linear map from the basis vectors of `M₁` and `M₂` into `Fin d → ℚ`.
  let v : Fin r₁ ⊕ Fin r₂ → (Fin d → ℚ) :=
    Sum.elim (fun i j ↦ ((b₁ i : Fin d →₀ ℤ) j : ℚ))
      (fun i j ↦ ((b₂ i : Fin d →₀ ℤ) j : ℚ))
  let L : (Fin r₁ ⊕ Fin r₂ → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun c j ↦ ∑ idx : Fin r₁ ⊕ Fin r₂, c idx * v idx j
      map_add' := fun c₁ c₂ ↦ by
        ext j
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext j
        change (∑ idx : Fin r₁ ⊕ Fin r₂, (a * c idx) * v idx j) =
          a * ∑ idx : Fin r₁ ⊕ Fin r₂, c idx * v idx j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ ↦ ?_
        rw [mul_assoc] }
  -- Step 2: Surjectivity of `L` follows because `M₁ ⊔ M₂ = ⊤` hits every unit vector.
  have hL_surj : Function.Surjective L := by
    intro w
    have hbasis_mem : ∀ j : Fin d, ∃ c : Fin r₁ ⊕ Fin r₂ → ℚ, L c = Pi.single j 1 := by
      intro j
      have hj : Finsupp.single j (1 : ℤ) ∈ M₁ ⊔ M₂ := by rw [hsup]; trivial
      obtain ⟨m₁, hm₁, m₂, hm₂, hadd⟩ := Submodule.mem_sup.mp hj
      let c₁ : Fin r₁ → ℤ := fun i ↦ b₁.repr ⟨m₁, hm₁⟩ i
      let c₂ : Fin r₂ → ℤ := fun i ↦ b₂.repr ⟨m₂, hm₂⟩ i
      refine ⟨Sum.elim (fun i ↦ (c₁ i : ℚ)) (fun i ↦ (c₂ i : ℚ)), ?_⟩
      ext j'
      have hm₁_eq : m₁ = ∑ i : Fin r₁, c₁ i • (b₁ i : Fin d →₀ ℤ) :=
        submodule_basis_sum_repr b₁ hm₁
      have hm₂_eq : m₂ = ∑ i : Fin r₂, c₂ i • (b₂ i : Fin d →₀ ℤ) :=
        submodule_basis_sum_repr b₂ hm₂
      have hcoord : (∑ i : Fin r₁, c₁ i * (b₁ i : Fin d →₀ ℤ) j') +
          (∑ i : Fin r₂, c₂ i * (b₂ i : Fin d →₀ ℤ) j') =
          (Finsupp.single j (1 : ℤ)) j' := by
        have h := congr_arg (Finsupp.applyAddHom j') hadd
        rw [hm₁_eq, hm₂_eq, map_add, map_sum, map_sum] at h
        simpa [Finsupp.applyAddHom_apply, Finsupp.smul_apply, smul_eq_mul] using h
      have hcoordQ : (∑ i : Fin r₁, (c₁ i : ℚ) * ((b₁ i : Fin d →₀ ℤ) j' : ℚ)) +
          (∑ i : Fin r₂, (c₂ i : ℚ) * ((b₂ i : Fin d →₀ ℤ) j' : ℚ)) =
          ((Finsupp.single j (1 : ℤ)) j' : ℚ) := by
        exact_mod_cast hcoord
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, v]
      rw [hcoordQ]
      by_cases hjj' : j' = j
      · subst hjj'; simp
      · simp [Finsupp.single_eq_of_ne hjj', Pi.single_eq_of_ne hjj']
    choose c hc using hbasis_mem
    refine ⟨∑ j : Fin d, w j • c j, ?_⟩
    rw [map_sum]
    ext j'
    simp only [map_smul, hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hle := LinearMap.finrank_le_finrank_of_surjective hL_surj
  simpa [Module.finrank_pi, Fintype.card_sum] using hle

/-- **Superadditivity of split tori on products**: if $\mathrm{Spec}(A)$ contains a closed
$k$-split torus of dimension $d_1$ and $\mathrm{Spec}(B)$ contains one of dimension $d_2$, then
$\mathrm{Spec}(A \otimes_k B)$ contains a closed $k$-split torus of dimension $d_1 + d_2$. -/
theorem hasSplitTorusOfDim_tensorProduct {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] {d₁ d₂ : ℕ}
    (hA : HasSplitTorusOfDim k A d₁) (hB : HasSplitTorusOfDim k B d₂) :
    HasSplitTorusOfDim k (A ⊗[k] B) (d₁ + d₂) := by
  obtain ⟨π₁, hπ₁⟩ := hA
  obtain ⟨π₂, hπ₂⟩ := hB
  let f₁ := Bialgebra.TensorProduct.map π₁ π₂
  have hf₁ : Function.Surjective f₁ :=
    TensorProduct.map_surjective hπ₁ hπ₂
  let f₂ := (TauCeti.MonoidAlgebra.prodTensorBialgEquiv k
    (G := Multiplicative (Fin d₁ →₀ ℤ)) (H := Multiplicative (Fin d₂ →₀ ℤ))).symm
  let eAdd : (Fin d₁ →₀ ℤ) × (Fin d₂ →₀ ℤ) ≃+ (Fin (d₁ + d₂) →₀ ℤ) :=
    (Finsupp.sumFinsuppAddEquivProdFinsupp (M := ℤ)).symm.trans
      (Finsupp.domCongr (M := ℤ) finSumFinEquiv)
  let eProd : Multiplicative (Fin d₁ →₀ ℤ) × Multiplicative (Fin d₂ →₀ ℤ) ≃*
      Multiplicative ((Fin d₁ →₀ ℤ) × (Fin d₂ →₀ ℤ)) :=
    { toFun := fun p ↦ Multiplicative.ofAdd (p.1.toAdd, p.2.toAdd)
      invFun := fun q ↦ (Multiplicative.ofAdd q.toAdd.1, Multiplicative.ofAdd q.toAdd.2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eMul : Multiplicative (Fin d₁ →₀ ℤ) × Multiplicative (Fin d₂ →₀ ℤ) ≃*
      Multiplicative (Fin (d₁ + d₂) →₀ ℤ) :=
    eProd.trans eAdd.toMultiplicative
  let f₃ := MonoidAlgebra.domCongrBialgEquiv k k eMul
  exact ⟨f₃.toBialgHom.comp (f₂.toBialgHom.comp f₁),
    f₃.surjective.comp (f₂.surjective.comp hf₁)⟩

/-- **Additivity of $k$-split rank on direct products**: for finite-type commutative $k$-Hopf
algebras $A$ and $B$ over any field $k$,
$\mathrm{rank}_k(A \otimes_k B) = \mathrm{rank}_k(A) + \mathrm{rank}_k(B)$. -/
theorem splitRank_tensorProduct {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B] :
    splitRank k (A ⊗[k] B) = splitRank k A + splitRank k B := by
  have : Algebra.FiniteType k (A ⊗[k] B) :=
    Algebra.FiniteType.trans (R := k) (S := A) (A := A ⊗[k] B) inferInstance inferInstance
  apply le_antisymm
  · -- Step 1: Restrict a maximal split torus of `A ⊗[k] B` to both factors.
    set d := splitRank k (A ⊗[k] B)
    obtain ⟨π, hπ⟩ := hasSplitTorusOfDim_splitRank (k := k) (A := A ⊗[k] B)
    let π₁ : A →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)) :=
      π.comp TauCeti.Bialgebra.TensorProduct.includeLeft
    let π₂ : B →ₐc[k] MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ)) :=
      π.comp TauCeti.Bialgebra.TensorProduct.includeRight
    set M₁ := imageCharacterSubmodule π₁
    set M₂ := imageCharacterSubmodule π₂
    -- Step 2: Show the two character submodules generate the entire lattice `Fin d →₀ ℤ`.
    have hsup : M₁ ⊔ M₂ = ⊤ := by
      rw [eq_top_iff]
      intro m _
      obtain ⟨x, hx⟩ := hπ (MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : k))
      let S : Submodule k (MonoidAlgebra k (Multiplicative (Fin d →₀ ℤ))) :=
        Submodule.span k {MonoidAlgebra.single (Multiplicative.ofAdd n) (1 : k) | n ∈ M₁ ⊔ M₂}
      have hmemS : ∀ z : A ⊗[k] B, π z ∈ S := by
        intro z
        induction z using TensorProduct.inductionOn with
        | add z₁ z₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
        | tmul a b =>
          have htmul : π (a ⊗ₜ[k] b) = π₁ a * π₂ b := by
            have hmul : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] b) := by
              simp [Algebra.TensorProduct.tmul_mul_tmul]
            rw [hmul, map_mul]
            simp [π₁, π₂]
          rw [htmul]
          have haS := mem_span_imageCharacterSubmodule π₁ a
          have hbS := mem_span_imageCharacterSubmodule π₂ b
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem S c h₁) haS
          rintro _ ⟨n₁, hn₁, rfl⟩
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
            (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem S c h₁) hbS
          rintro _ ⟨n₂, hn₂, rfl⟩
          rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
          exact Submodule.subset_span ⟨n₁ + n₂, Submodule.add_mem_sup hn₁ hn₂, rfl⟩
      have hmS : MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : k) ∈ S := hx ▸ hmemS x
      by_contra hm_not
      have hzero : ∀ z ∈ S, z.coeff (Multiplicative.ofAdd m) = 0 := by
        intro z hz
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
          (fun c _ _ h₁ ↦ by simp [h₁]) hz
        rintro _ ⟨n, hn, rfl⟩
        rw [MonoidAlgebra.coeff_single]
        refine Finsupp.single_eq_of_ne ?_
        intro hnm
        exact hm_not ((Multiplicative.ofAdd.injective hnm) ▸ hn)
      have := hzero _ hmS
      simp at this
    -- Step 3: Extract PID bases for `M₁`, `M₂` and conclude via `ℚ`-linear algebra.
    obtain ⟨r₁, b₁⟩ := M₁.basisOfPid (Finsupp.basisSingleOne : Module.Basis (Fin d) ℤ (Fin d →₀ ℤ))
    obtain ⟨r₂, b₂⟩ := M₂.basisOfPid (Finsupp.basisSingleOne : Module.Basis (Fin d) ℤ (Fin d →₀ ℤ))
    have hd_le : d ≤ r₁ + r₂ := le_add_of_sup_eq_top hsup b₁ b₂
    have hr₁ : r₁ ≤ splitRank k A :=
      le_splitRank_of_hasSplitTorusOfDim (hasSplitTorusOfDim_of_imageCharacterSubmodule π₁ b₁)
    have hr₂ : r₂ ≤ splitRank k B :=
      le_splitRank_of_hasSplitTorusOfDim (hasSplitTorusOfDim_of_imageCharacterSubmodule π₂ b₂)
    omega
  · exact le_splitRank_of_hasSplitTorusOfDim
      (hasSplitTorusOfDim_tensorProduct hasSplitTorusOfDim_splitRank hasSplitTorusOfDim_splitRank)

/-- **Additivity of real rank on direct products**: for finite-type commutative $\mathbb{R}$-Hopf
algebras $A$ and $B$, $\mathrm{rank}_{\mathbb{R}}(A \otimes_{\mathbb{R}} B) =
\mathrm{rank}_{\mathbb{R}}(A) + \mathrm{rank}_{\mathbb{R}}(B)$. -/
theorem realRank_tensorProduct {A : Type v} {B : Type w} [CommRing A] [CommRing B]
    [HopfAlgebra ℝ A] [HopfAlgebra ℝ B] [Algebra.FiniteType ℝ A] [Algebra.FiniteType ℝ B] :
    realRank (A ⊗[ℝ] B) = realRank A + realRank B :=
  splitRank_tensorProduct

end Product

section Examples

variable (k : Type u) [Field k]

/-- The trivial affine group $\mathrm{Spec}(k)$ has $k$-split rank $0$. -/
@[simp]
theorem splitRank_self : splitRank k k = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hsub : Subsingleton (Derivation k k (TauCeti.Bialgebra.CounitAlgebra k k k)) :=
    ⟨fun D₁ D₂ ↦ by ext x; exact (D₁.map_algebraMap x).trans (D₂.map_algebraMap x).symm⟩
  exact (splitRank_le_finrank_derivation (k := k) (A := k)).trans_eq
    (@Module.finrank_zero_of_subsingleton k _ _ _ _ _ hsub)

/-- The standard rank-$r$ split torus $\mathbb{G}_m^r$ has $k$-split rank $r$. -/
@[simp]
theorem splitRank_splitTorus (r : ℕ) :
    splitRank k (MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ))) = r := by
  let T := MonoidAlgebra k (Multiplicative (Fin r →₀ ℤ))
  have : Algebra.FiniteType k T := inferInstance
  apply le_antisymm
  · have hle := splitRank_le_finrank_derivation (k := k) (A := T)
    have hdim : Module.finrank k (Derivation k T (TauCeti.Bialgebra.CounitAlgebra k T k)) = r := by
      rw [(TauCeti.SplitTorus.tangentLinearEquiv (R := k) (B := k) (I := Fin r)).finrank_eq]
      simp
    exact hle.trans_eq hdim
  · exact le_splitRank_of_hasSplitTorusOfDim ⟨BialgHom.id k T, Function.surjective_id⟩

/-- Over $\mathbb{R}$, the product $\mathbb{G}_m^2 \times \mathbb{G}_m^3$ has real rank $5$. -/
theorem realRank_splitTorus_tensorProduct :
    realRank (MonoidAlgebra ℝ (Multiplicative (Fin 2 →₀ ℤ)) ⊗[ℝ]
      MonoidAlgebra ℝ (Multiplicative (Fin 3 →₀ ℤ))) = 5 := by
  rw [realRank_tensorProduct, realRank_def, realRank_def,
    splitRank_splitTorus, splitRank_splitTorus]

end Examples

end PaperLib.HopfAlgebra
