module

public import TauCeti.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.Normed.Ring.Quotient.Basic
public import TauCeti.RingTheory.Affinoid.Reduction
public import TauCeti.RingTheory.Huber.Uniform

import PaperLib.RingTheory.Affinoid.Product
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.Affinoid.FiniteMap
import TauCeti.RingTheory.Affinoid.MaximumModulus
import TauCeti.RingTheory.Affinoid.MinimalPolynomial
import TauCeti.RingTheory.Affinoid.NoetherNormalization
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniqueFactorization
import TauCeti.Topology.MetricSpace.Ultra.Prod

/-!
# Reduced Quotients, Canonical Reduction Invariance, and Tate's Supremum-Norm Theorem

This module develops the reduced quotient `A ⧸ nilradical A` and functorial reduction of
`K`-algebra homomorphisms and equivalences, proves canonical reduction invariance
`Huber.CanonicalReduction A ≃+* Huber.CanonicalReduction (A ⧸ nilradical A)` without reducedness
hypotheses, characterizes uniformity of completely normed affinoid `K`-algebras via equivalence of
the Banach norm and `supSeminorm K` (exhibiting the non-reduced counterexample `K⟨X₀⟩ ⧸ (X₀²)`), and
establishes Tate's characteristic-zero supremum-norm theorem via Noether normalization and
separable trace duality.

## Main declarations

- `TauCeti.ReducedQuotient`, `TauCeti.reducedQuotientMk`, `TauCeti.reducedQuotientMk_def`,
  `TauCeti.reducedQuotientMk_surjective`, `TauCeti.ker_reducedQuotientMk`, `AlgHom.reducedMap`,
  `AlgHom.reducedMap_def`, `AlgHom.eq_reducedMap_of_comp_eq`, `AlgHom.reducedMap_surjective`,
  `AlgEquiv.reducedCongr`, `AlgEquiv.reducedCongr_def`: reduced quotient `K`-algebras
  `A ⧸ nilradical A` and functorial reduction of `K`-algebra homomorphisms and equivalences.
- `TauCeti.IsAffinoidAlgebra.reducedQuotient`,
  `TauCeti.IsAffinoidAlgebra.maximalSpectrumReducedEquiv`,
  `TauCeti.IsAffinoidAlgebra.pointNorm_mk_nilradical`,
  `TauCeti.IsAffinoidAlgebra.pointNorm_reducedQuotientMk`,
  `TauCeti.IsAffinoidAlgebra.powerBoundedMap_reducedQuotientMk_surjective`,
  `TauCeti.IsAffinoidAlgebra.comap_topologicallyNilpotentIdeal_reducedQuotientMk`,
  `TauCeti.IsAffinoidAlgebra.canonicalReductionEquivReduced`: reduced affinoid quotients,
  maximal-spectrum and point-norm invariance, and canonical reduction invariance
  `Huber.CanonicalReduction A ≃+* Huber.CanonicalReduction (A ⧸ nilradical A)`.
- `TauCeti.IsAffinoidAlgebra.supSeminormedCommRing`,
  `TauCeti.IsAffinoidAlgebra.supNormedCommRing`,
  `TauCeti.IsAffinoidAlgebra.supNormedAlgebra`,
  `TauCeti.IsAffinoidAlgebra.isUltrametricDist_supSeminormedCommRing`,
  `TauCeti.IsAffinoidAlgebra.isUniform_tfae`,
  `TauCeti.IsAffinoidAlgebra.isUniform_iff_exists_norm_le_mul_supSeminorm`,
  `TauCeti.IsAffinoidAlgebra.isUniform_iff_isReduced_and_topologicalSpace_eq`,
  `TauCeti.IsAffinoidAlgebra.isUniform_iff_isReduced_and_isBounded_supSeminorm_le_one`,
  `TauCeti.IsAffinoidAlgebra.exists_norm_le_mul_supSeminorm_iff_isReduced_and_topologicalSpace_eq`,
  `TauCeti.IsAffinoidAlgebra.completeSpace_supNormedCommRing`,
  `TauCeti.IsAffinoidAlgebra.not_isUniform_tate_quotient_X_sq`: supremum-seminorm and
  supremum-norm ultrametric Banach structures, the four-way uniformity TFAE, and the non-reduced
  counterexample on `K⟨X₀⟩ ⧸ (X₀²)`.
- `TauCeti.IsAffinoidAlgebra.isUniform_of_isReduced`,
  `TauCeti.IsAffinoidAlgebra.exists_norm_le_mul_supSeminorm_of_isReduced`,
  `TauCeti.IsAffinoidAlgebra.completeSpace_supNormedCommRing_of_isReduced`,
  `TauCeti.IsAffinoidAlgebra.isUniform_prod_self`: Tate's characteristic-zero supremum-norm
  theorem, Banach completeness of `(A, supSeminorm K)` for reduced affinoid `K`-algebras, and the
  nontrivial uniform product witness `K × K`.
-/

@[expose] public section

open Filter IntermediateField Polynomial Topology _root_.MvPowerSeries
open scoped nonZeroDivisors

namespace TauCeti

section ReducedQuotient

variable (K : Type*) [CommSemiring K] (A : Type*) [CommRing A] [Algebra K A]

/-- The reduced quotient `A ⧸ nilradical A` of a commutative ring `A`. -/
abbrev ReducedQuotient : Type _ := A ⧸ nilradical A

/-- The canonical surjective `K`-algebra projection `A →ₐ[K] A ⧸ nilradical A`. -/
def reducedQuotientMk : A →ₐ[K] ReducedQuotient A := Ideal.Quotient.mkₐ K (nilradical A)

/-- Explicit formula for `TauCeti.reducedQuotientMk` as `Ideal.Quotient.mkₐ K (nilradical A)`. -/
theorem reducedQuotientMk_def : reducedQuotientMk K A = Ideal.Quotient.mkₐ K (nilradical A) := rfl

/-- Applying `reducedQuotientMk K A` sends `a` to `Ideal.Quotient.mk (nilradical A) a`. -/
@[simp, grind =]
theorem reducedQuotientMk_apply (a : A) :
    reducedQuotientMk K A a = Ideal.Quotient.mk (nilradical A) a := rfl

/-- The canonical projection `A →ₐ[K] ReducedQuotient A` is surjective. -/
theorem reducedQuotientMk_surjective : Function.Surjective (reducedQuotientMk K A) :=
  Ideal.Quotient.mkₐ_surjective K (nilradical A)

/-- The kernel of `reducedQuotientMk K A` is `nilradical A`. -/
@[simp, grind =]
theorem ker_reducedQuotientMk : RingHom.ker (reducedQuotientMk K A) = nilradical A :=
  Ideal.Quotient.mkₐ_ker K (nilradical A)

end ReducedQuotient

end TauCeti

namespace AlgHom

section ReducedMap

variable {K : Type*} [CommSemiring K]
  {A B C : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

/-- Any `K`-algebra homomorphism `φ : A →ₐ[K] B` maps `nilradical A` into `nilradical B` and
descends to a unique `K`-algebra homomorphism `A ⧸ nilradical A →ₐ[K] B ⧸ nilradical B`. -/
def reducedMap (φ : A →ₐ[K] B) : A ⧸ nilradical A →ₐ[K] B ⧸ nilradical B :=
  Ideal.Quotient.liftₐ (nilradical A) ((Ideal.Quotient.mkₐ K (nilradical B)).comp φ) fun _ ha ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ((mem_nilradical.mp ha).map φ))

/-- Explicit quotient-lift characterization of `AlgHom.reducedMap`. -/
theorem reducedMap_def (φ : A →ₐ[K] B) :
    φ.reducedMap =
      Ideal.Quotient.liftₐ (nilradical A) ((Ideal.Quotient.mkₐ K (nilradical B)).comp φ)
        (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
          (mem_nilradical.mpr ((mem_nilradical.mp ha).map φ))) := rfl

/-- Evaluating `φ.reducedMap` on a coset `Ideal.Quotient.mk (nilradical A) a` yields
`Ideal.Quotient.mk (nilradical B) (φ a)`. -/
@[simp, grind =]
theorem reducedMap_mk (φ : A →ₐ[K] B) (a : A) :
    φ.reducedMap (Ideal.Quotient.mk (nilradical A) a) =
      Ideal.Quotient.mk (nilradical B) (φ a) := rfl

/-- Naturality of `reducedQuotientMk` with respect to `AlgHom.reducedMap`. -/
@[simp, grind =]
theorem reducedMap_comp_reducedQuotientMk (φ : A →ₐ[K] B) :
    φ.reducedMap.comp (TauCeti.reducedQuotientMk K A) =
      (TauCeti.reducedQuotientMk K B).comp φ := by ext; rfl

/-- Uniqueness of the induced reduced homomorphism `φ.reducedMap`. -/
theorem eq_reducedMap_of_comp_eq {φ : A →ₐ[K] B} {ψ : A ⧸ nilradical A →ₐ[K] B ⧸ nilradical B}
    (hψ : ψ.comp (TauCeti.reducedQuotientMk K A) = (TauCeti.reducedQuotientMk K B).comp φ) :
    ψ = φ.reducedMap :=
  Ideal.Quotient.algHom_ext K (AlgHom.ext fun a ↦ DFunLike.congr_fun hψ a)

/-- Functorial identity law for `AlgHom.reducedMap`. -/
@[simp, grind =]
theorem reducedMap_id : (AlgHom.id K A).reducedMap = AlgHom.id K (A ⧸ nilradical A) := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- Functorial composition law for `AlgHom.reducedMap`. -/
@[simp, grind =]
theorem reducedMap_comp (ψ : B →ₐ[K] C) (φ : A →ₐ[K] B) :
    (ψ.comp φ).reducedMap = ψ.reducedMap.comp φ.reducedMap := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- If `φ : A →ₐ[K] B` is surjective, then `φ.reducedMap` is surjective. -/
theorem reducedMap_surjective {φ : A →ₐ[K] B} (hφ : Function.Surjective φ) :
    Function.Surjective φ.reducedMap := fun y ↦ by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨Ideal.Quotient.mk (nilradical A) a, rfl⟩

end ReducedMap

end AlgHom

namespace AlgEquiv

section ReducedCongr

variable {K : Type*} [CommSemiring K]
  {A B C : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

/-- A `K`-algebra equivalence `e : A ≃ₐ[K] B` induces a `K`-algebra equivalence on reduced quotients
`A ⧸ nilradical A ≃ₐ[K] B ⧸ nilradical B`. -/
def reducedCongr (e : A ≃ₐ[K] B) : (A ⧸ nilradical A) ≃ₐ[K] B ⧸ nilradical B :=
  AlgEquiv.ofAlgHom e.toAlgHom.reducedMap e.symm.toAlgHom.reducedMap
    (by ext x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; simp)
    (by ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp)

/-- Explicit formula for `AlgEquiv.reducedCongr` via `AlgEquiv.ofAlgHom`. -/
theorem reducedCongr_def (e : A ≃ₐ[K] B) :
    e.reducedCongr = AlgEquiv.ofAlgHom e.toAlgHom.reducedMap e.symm.toAlgHom.reducedMap
      (by ext x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x; simp)
      (by ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; simp) := rfl

/-- The underlying `K`-algebra homomorphism of `e.reducedCongr` is `e.toAlgHom.reducedMap`. -/
@[simp, grind =]
theorem toAlgHom_reducedCongr (e : A ≃ₐ[K] B) :
    e.reducedCongr.toAlgHom = e.toAlgHom.reducedMap := rfl

/-- Evaluating `e.reducedCongr` on a coset `Ideal.Quotient.mk (nilradical A) a` yields
`Ideal.Quotient.mk (nilradical B) (e a)`. -/
@[simp, grind =]
theorem reducedCongr_mk (e : A ≃ₐ[K] B) (a : A) :
    e.reducedCongr (Ideal.Quotient.mk (nilradical A) a) =
      Ideal.Quotient.mk (nilradical B) (e a) := rfl

/-- The inverse of `e.reducedCongr` is `e.symm.reducedCongr`. -/
@[simp, grind =]
theorem reducedCongr_symm (e : A ≃ₐ[K] B) : e.reducedCongr.symm = e.symm.reducedCongr := rfl

/-- `AlgEquiv.reducedCongr` sends `AlgEquiv.refl` to `AlgEquiv.refl`. -/
@[simp, grind =]
theorem reducedCongr_refl : (AlgEquiv.refl : A ≃ₐ[K] A).reducedCongr = AlgEquiv.refl := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- `AlgEquiv.reducedCongr` respects transitivity of `K`-algebra equivalences. -/
@[simp, grind =]
theorem reducedCongr_trans (e₁ : A ≃ₐ[K] B) (e₂ : B ≃ₐ[K] C) :
    (e₁.trans e₂).reducedCongr = e₁.reducedCongr.trans e₂.reducedCongr := by
  ext x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

end ReducedCongr

end AlgEquiv

namespace TauCeti.IsAffinoidAlgebra

section ReducedQuotientBasic

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- The reduced quotient `ReducedQuotient A = A ⧸ nilradical A` of an affinoid `K`-algebra `A` is a
reduced affinoid `K`-algebra. -/
theorem reducedQuotient (hA : IsAffinoidAlgebra K A) :
    IsAffinoidAlgebra K (ReducedQuotient A) := hA.quotient (nilradical A)

end ReducedQuotientBasic

section ReducedMaximalSpectrum

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- Contraction of maximal ideals along `reducedQuotientMk K A : A →ₐ[K] A ⧸ nilradical A` is a
bijection `MaximalSpectrum (A ⧸ nilradical A) ≃ MaximalSpectrum A`. -/
noncomputable def maximalSpectrumReducedEquiv (hA : IsAffinoidAlgebra K A) :
    MaximalSpectrum (A ⧸ nilradical A) ≃ MaximalSpectrum A :=
  Equiv.ofBijective (hA.reducedQuotient.maximalSpectrumComap (reducedQuotientMk K A))
    ⟨hA.reducedQuotient.maximalSpectrumComap_injective (reducedQuotientMk K A)
      (reducedQuotientMk_surjective K A),
    fun x ↦ by
      have hcomap : (x.asIdeal.map (reducedQuotientMk K A)).comap (reducedQuotientMk K A) =
          x.asIdeal := by
        rw [Ideal.comap_map_of_surjective' (reducedQuotientMk K A)
          (reducedQuotientMk_surjective K A), ker_reducedQuotientMk,
          sup_eq_left.mpr (nilradical_le_prime x.asIdeal)]
      have hmax : (x.asIdeal.map (reducedQuotientMk K A)).IsMaximal :=
        (Ideal.map_eq_top_or_isMaximal_of_surjective (reducedQuotientMk K A)
          (reducedQuotientMk_surjective K A) x.isMaximal).resolve_left fun htop ↦
          x.isMaximal.ne_top (by rw [← hcomap, htop, Ideal.comap_top])
      refine ⟨⟨_, hmax⟩, MaximalSpectrum.ext ?_⟩
      rw [hA.reducedQuotient.maximalSpectrumComap_asIdeal]; exact hcomap⟩

/-- The maximal ideal corresponding to `hA.maximalSpectrumReducedEquiv x` is the contraction of
`x.asIdeal` along `reducedQuotientMk K A`. -/
@[simp, grind =]
theorem maximalSpectrumReducedEquiv_apply_asIdeal (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum (A ⧸ nilradical A)) :
    (hA.maximalSpectrumReducedEquiv x).asIdeal = x.asIdeal.comap (reducedQuotientMk K A) :=
  hA.reducedQuotient.maximalSpectrumComap_asIdeal (reducedQuotientMk K A) x

/-- Point norms on `A ⧸ nilradical A` agree with point norms on `A` via
`maximalSpectrumReducedEquiv`. -/
@[simp, grind =]
theorem pointNorm_mk_nilradical (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum (A ⧸ nilradical A)) (f : A) :
    pointNorm K x (Ideal.Quotient.mk (nilradical A) f) =
      pointNorm K (hA.maximalSpectrumReducedEquiv x) f :=
  (hA.reducedQuotient.pointNorm_maximalSpectrumComap (reducedQuotientMk K A) x f).symm

/-- Point norms are preserved along `reducedQuotientMk K A : A →ₐ[K] A ⧸ nilradical A`. -/
theorem pointNorm_reducedQuotientMk (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum (A ⧸ nilradical A)) (f : A) :
    pointNorm K x (reducedQuotientMk K A f) =
      pointNorm K (hA.maximalSpectrumReducedEquiv x) f :=
  hA.pointNorm_mk_nilradical x f

end ReducedMaximalSpectrum

section CanonicalReductionReduced

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- When `nilradical A` is closed in `A` (which holds automatically for every completely normed
affinoid `K`-algebra via `hA.isClosed_ideal (nilradical A)`), the induced map
`A° →+* (A ⧸ nilradical A)°` on power-bounded subrings is surjective. -/
theorem powerBoundedMap_reducedQuotientMk_surjective (hA : IsAffinoidAlgebra K A)
    [IsClosed ((nilradical A : Ideal A) : Set A)] :
    Function.Surjective
      ((reducedQuotientMk K A).powerBoundedMap hA (hA.quotient (nilradical A))) := fun y ↦ by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y : A ⧸ nilradical A)
  have ha_pb : a ∈ Huber.powerBoundedSubring A := by
    rw [Huber.mem_powerBoundedSubring, hA.isPowerBounded_iff_supSeminorm_le_one,
      ← supSeminorm_mk_nilradical, ha]
    exact (hA.quotient (nilradical A)).isPowerBounded_iff_supSeminorm_le_one.mp
      (Huber.mem_powerBoundedSubring.mp y.2)
  refine ⟨⟨a, ha_pb⟩, Subtype.ext ?_⟩
  rw [AlgHom.coe_powerBoundedMap, reducedQuotientMk_apply, ha]

/-- For a completely normed affinoid `K`-algebra `A`, the preimage of `(A ⧸ nilradical A)°°` along
`A° →+* (A ⧸ nilradical A)°` equals `A°°`. -/
@[simp, grind =]
theorem comap_topologicallyNilpotentIdeal_reducedQuotientMk (hA : IsAffinoidAlgebra K A)
    [IsClosed ((nilradical A : Ideal A) : Set A)] :
    (Huber.topologicallyNilpotentIdeal (A ⧸ nilradical A)).comap
        ((reducedQuotientMk K A).powerBoundedMap hA (hA.quotient (nilradical A))) =
      Huber.topologicallyNilpotentIdeal A := by
  ext x
  rw [Ideal.mem_comap, Huber.mem_topologicallyNilpotentIdeal,
    Huber.mem_topologicallyNilpotentIdeal, AlgHom.coe_powerBoundedMap,
    (hA.quotient (nilradical A)).isTopologicallyNilpotent_iff_supSeminorm_lt_one,
    hA.isTopologicallyNilpotent_iff_supSeminorm_lt_one, reducedQuotientMk_apply,
    supSeminorm_mk_nilradical]

/-- Canonical ring isomorphism
`Huber.CanonicalReduction A ≃+* Huber.CanonicalReduction (A ⧸ nilradical A)` induced by
`reducedQuotientMk K A`, requiring no reducedness assumption on `A`. -/
noncomputable def canonicalReductionEquivReduced (hA : IsAffinoidAlgebra K A) :
    Huber.CanonicalReduction A ≃+* Huber.CanonicalReduction (A ⧸ nilradical A) :=
  have _ : IsClosed ((nilradical A : Ideal A) : Set A) := hA.isClosed_ideal (nilradical A)
  let hAred := hA.quotient (nilradical A)
  let ρ := reducedQuotientMk K A
  RingEquiv.ofBijective (ρ.reductionMap hA hAred)
    ⟨(ρ.injective_reductionMap_iff_supSeminorm_eq hA hAred).mpr fun a ↦ supSeminorm_mk_nilradical a,
      fun z ↦ by
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨x, rfl⟩ := hA.powerBoundedMap_reducedQuotientMk_surjective y
        exact ⟨Ideal.Quotient.mk _ x, ρ.reductionMap_mk hA hAred x⟩⟩

/-- Coercing `hA.canonicalReductionEquivReduced` to a ring homomorphism yields the reduction map
induced by `reducedQuotientMk K A`. -/
@[simp, grind =]
theorem coe_canonicalReductionEquivReduced (hA : IsAffinoidAlgebra K A)
    [inst : IsClosed ((nilradical A : Ideal A) : Set A)] :
    (hA.canonicalReductionEquivReduced : Huber.CanonicalReduction A →+*
        Huber.CanonicalReduction (A ⧸ nilradical A)) =
      (reducedQuotientMk K A).reductionMap hA (hA.quotient (nilradical A)) := by
  obtain rfl : inst = hA.isClosed_ideal (nilradical A) := Subsingleton.elim _ _
  rfl

/-- Evaluating `hA.canonicalReductionEquivReduced` on a residue class of a power-bounded element. -/
@[simp, grind =]
theorem canonicalReductionEquivReduced_mk (hA : IsAffinoidAlgebra K A)
    [inst : IsClosed ((nilradical A : Ideal A) : Set A)] (x : Huber.powerBoundedSubring A) :
    hA.canonicalReductionEquivReduced (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _
        ((reducedQuotientMk K A).powerBoundedMap hA (hA.quotient (nilradical A)) x) := by
  obtain rfl : inst = hA.isClosed_ideal (nilradical A) := Subsingleton.elim _ _
  have _ : IsClosed ((nilradical A : Ideal A) : Set A) := hA.isClosed_ideal (nilradical A)
  exact (reducedQuotientMk K A).reductionMap_mk hA (hA.quotient (nilradical A)) x

end CanonicalReductionReduced

section SupNormStructure

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [CommRing A] [Algebra K A]

/-- The `SeminormedCommRing` structure on an affinoid `K`-algebra `A` given by `supSeminorm K`. -/
@[instance_reducible]
noncomputable def supSeminormedCommRing (hA : IsAffinoidAlgebra K A) : SeminormedCommRing A :=
  { hA.supRingSeminorm.toSeminormedRing with mul_comm := mul_comm }

/-- The norm of `hA.supSeminormedCommRing` is `supSeminorm K`. -/
@[simp]
theorem norm_supSeminormedCommRing (hA : IsAffinoidAlgebra K A) (f : A) :
    @norm A hA.supSeminormedCommRing.toNorm f = supSeminorm K f :=
  congr_fun hA.coe_supRingSeminorm f

/-- The distance of `hA.supSeminormedCommRing` is `supSeminorm K (f - g)`. -/
@[simp]
theorem dist_supSeminormedCommRing (hA : IsAffinoidAlgebra K A) (f g : A) :
    @dist A hA.supSeminormedCommRing.toDist f g = supSeminorm K (f - g) := by
  let _ : SeminormedCommRing A := hA.supSeminormedCommRing
  rw [dist_eq_norm, norm_supSeminormedCommRing]

/-- The topology induced by `hA.supRingSeminorm` coincides with that of `hA.supSeminormedCommRing`.
-/
theorem supRingSeminorm_toTopologicalSpace_eq (hA : IsAffinoidAlgebra K A) :
    hA.supRingSeminorm.toSeminormedRing.toUniformSpace.toTopologicalSpace =
      hA.supSeminormedCommRing.toUniformSpace.toTopologicalSpace := rfl

/-- On a reduced affinoid `K`-algebra `A`, `supSeminorm K` defines a `NormedCommRing` structure. -/
@[instance_reducible]
noncomputable def supNormedCommRing [IsReduced A] (hA : IsAffinoidAlgebra K A) :
    NormedCommRing A :=
  { hA.supSeminormedCommRing with
    eq_of_dist_eq_zero := fun {x y} h ↦ by
      rw [dist_supSeminormedCommRing] at h
      exact sub_eq_zero.mp ((hA.isReduced_iff_supSeminorm_eq_zero.mp ‹_›) (x - y) h) }

/-- The norm of `hA.supNormedCommRing` is `supSeminorm K`. -/
theorem norm_supNormedCommRing [IsReduced A] (hA : IsAffinoidAlgebra K A) (f : A) :
    @norm A hA.supNormedCommRing.toNorm f = supSeminorm K f :=
  hA.norm_supSeminormedCommRing f

/-- `supSeminorm K` makes an affinoid `K`-algebra `A` into a `NormedAlgebra K A`. -/
@[instance_reducible]
noncomputable def supNormedAlgebra (hA : IsAffinoidAlgebra K A) :
    @NormedAlgebra K A _ hA.supSeminormedCommRing.toSeminormedRing :=
  @NormedAlgebra.mk K A _ hA.supSeminormedCommRing.toSeminormedRing (inferInstance : Algebra K A)
    fun c f ↦ by
      rw [norm_supSeminormedCommRing, norm_supSeminormedCommRing]
      exact (supSeminorm_smul c f).le

/-- The distance induced by `supSeminorm K` on an affinoid `K`-algebra `A` is ultrametric. -/
theorem isUltrametricDist_supSeminormedCommRing (hA : IsAffinoidAlgebra K A) :
    @IsUltrametricDist A hA.supSeminormedCommRing.toDist :=
  let _ : SeminormedCommRing A := hA.supSeminormedCommRing
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ by
    simpa only [norm_supSeminormedCommRing] using hA.supSeminorm_add_le x y

end SupNormStructure

section UniformTFAE

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

private theorem uniformSpace_eq_supSeminormedCommRing (hA : IsAffinoidAlgebra K A) {cBound : ℝ}
    (hc_pos : 0 < cBound) (hcBound : ∀ f : A, ‖f‖ ≤ cBound * supSeminorm K f) :
    (inferInstance : UniformSpace A) = hA.supSeminormedCommRing.toUniformSpace := by
  apply UniformSpace.ext; apply Filter.ext; intro s
  rw [(@Metric.uniformity_basis_dist A inferInstance).mem_iff,
    (@Metric.uniformity_basis_dist A hA.supSeminormedCommRing.toPseudoMetricSpace).mem_iff]
  refine ⟨fun ⟨ε, hε, hs⟩ ↦ ⟨ε / cBound, div_pos hε hc_pos, fun p hp ↦ hs ?_⟩,
    fun ⟨ε, hε, hs⟩ ↦ ⟨ε, hε, fun p hp ↦ hs ?_⟩⟩
  · change dist p.1 p.2 < ε; rw [dist_eq_norm]
    have hp' : supSeminorm K (p.1 - p.2) < ε / cBound := by
      simpa only [Set.mem_ofPred_eq, dist_supSeminormedCommRing] using hp
    exact (hcBound (p.1 - p.2)).trans_lt
      ((mul_lt_mul_of_pos_left hp' hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne'))
  · rw [Set.mem_ofPred_eq, dist_supSeminormedCommRing]
    exact (hA.supSeminorm_le_norm (p.1 - p.2)).trans_lt (by simpa [dist_eq_norm] using hp)

/-- Four-way characterization of uniformity for a completely normed affinoid `K`-algebra `A`:
1. `Huber.IsUniform A` (`A°` is topologically bounded);
2. `∃ C > 0, ∀ f : A, ‖f‖ ≤ C * supSeminorm K f`;
3. `A` is reduced and the Banach norm topology of `A` coincides with the topology induced by
   `hA.supRingSeminorm`;
4. `A` is reduced and `{f : A | supSeminorm K f ≤ 1}` is topologically bounded in `A`. -/
theorem isUniform_tfae (hA : IsAffinoidAlgebra K A) :
    List.TFAE
      [Huber.IsUniform A,
       ∃ C > 0, ∀ f : A, ‖f‖ ≤ C * supSeminorm K f,
       IsReduced A ∧
         (inferInstance : TopologicalSpace A) =
           hA.supRingSeminorm.toSeminormedRing.toUniformSpace.toTopologicalSpace,
       IsReduced A ∧ Huber.IsBounded {f : A | supSeminorm K f ≤ 1}] := by
  tfae_have 1 → 4
  | hU => by
    have _ : Huber.IsTateRing A := Huber.IsTateRing.of_normedAlgebra K A
    have hred : IsReduced A := Huber.IsUniform.isReduced (A := A)
    have hset : {f : A | supSeminorm K f ≤ 1} = {f : A | Huber.IsPowerBounded f} := by
      ext f; exact hA.isPowerBounded_iff_supSeminorm_le_one.symm
    rw [hset]; exact ⟨hred, hU.isBounded_setOf_isPowerBounded⟩
  tfae_have 4 → 2
  | ⟨hred, hb⟩ => by
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
    have hϖ_inv_gt : 1 < ‖ϖ⁻¹‖ := (norm_inv ϖ) ▸ (one_lt_inv₀ hϖ0).mpr hϖ1
    have hϖu : Huber.IsPseudoUniformizer (algebraMap K A ϖ) :=
      (Huber.IsPseudoUniformizer.of_norm_lt_one (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hϖ0))
        hϖ1).map (continuous_algebraMap K A)
    obtain ⟨M, hM⟩ := hϖu.isBounded_iff_forall_norm_le.mp hb
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_max_of_lt_right zero_lt_one
    refine ⟨M' * ‖ϖ⁻¹‖, mul_pos hM'_pos (zero_lt_one.trans hϖ_inv_gt), fun f ↦ ?_⟩
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · have hfsup_ne : supSeminorm K f ≠ 0 :=
        mt (hA.isReduced_iff_supSeminorm_eq_zero.mp hred f) hf
      let pSem : Seminorm K A :=
        { toFun := supSeminorm K, map_zero' := supSeminorm_zero,
          add_le' := fun x y ↦ (hA.supSeminorm_add_le x y).trans
            (max_le_add_of_nonneg (supSeminorm_nonneg x) (supSeminorm_nonneg y)),
          neg' := supSeminorm_neg, smul' := supSeminorm_smul }
      obtain ⟨δ, hδ_ne, hδ_lt, hδ_ge, _⟩ :=
        pSem.rescale_to_shell hϖ_inv_gt zero_lt_one hfsup_ne
      have hg_norm : ‖δ • f‖ ≤ M' := (hM (δ • f) hδ_lt.le).trans (le_max_left M 1)
      have hδ_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ_ne
      rw [norm_smul] at hg_norm
      have hf_le : ‖f‖ ≤ M' * ‖δ‖⁻¹ := by
        rw [mul_comm M']; exact (le_inv_mul_iff₀ hδ_pos).mpr hg_norm
      have hinv_le : ‖δ‖⁻¹ ≤ ‖ϖ⁻¹‖ * supSeminorm K f := by
        change (1 : ℝ) / ‖ϖ⁻¹‖ ≤ supSeminorm K (δ • f) at hδ_ge
        rw [supSeminorm_smul, one_div] at hδ_ge
        calc ‖δ‖⁻¹ = 1 * ‖δ‖⁻¹ := (one_mul _).symm
          _ ≤ (‖ϖ⁻¹‖ * (‖δ‖ * supSeminorm K f)) * ‖δ‖⁻¹ := by
              gcongr; exact (inv_le_iff_one_le_mul₀' (zero_lt_one.trans hϖ_inv_gt)).mp hδ_ge
          _ = ‖ϖ⁻¹‖ * supSeminorm K f := by
              rw [mul_assoc, mul_comm ‖δ‖, mul_assoc, mul_inv_cancel₀ hδ_pos.ne', mul_one]
      exact hf_le.trans ((mul_le_mul_of_nonneg_left hinv_le hM'_pos.le).trans_eq
        (mul_assoc _ _ _).symm)
  tfae_have 2 → 3
  | ⟨_, hc_pos, hcBound⟩ => by
    refine ⟨hA.isReduced_iff_supSeminorm_eq_zero.mpr fun f hf ↦
      norm_le_zero_iff.mp (by simpa [hf] using hcBound f), ?_⟩
    rw [hA.supRingSeminorm_toTopologicalSpace_eq]
    exact congrArg (@UniformSpace.toTopologicalSpace A)
      (hA.uniformSpace_eq_supSeminormedCommRing hc_pos hcBound)
  tfae_have 3 → 1
  | ⟨_, htop⟩ => by
    rw [hA.supRingSeminorm_toTopologicalSpace_eq] at htop
    have hball : @Metric.closedBall A hA.supSeminormedCommRing.toPseudoMetricSpace 0 1 =
        {f : A | supSeminorm K f ≤ 1} := by
      ext f
      rw [@Metric.mem_closedBall A hA.supSeminormedCommRing.toPseudoMetricSpace,
        dist_supSeminormedCommRing, sub_zero, Set.mem_ofPred_eq]
    have hb2 : @Huber.IsBounded A _ hA.supSeminormedCommRing.toUniformSpace.toTopologicalSpace
        {f : A | supSeminorm K f ≤ 1} :=
      hball ▸ @Huber.isBounded_closedBall_zero A hA.supSeminormedCommRing.toSeminormedRing 1
    have hb1 : Huber.IsBounded {f : A | supSeminorm K f ≤ 1} := by
      have hprop : ∀ t : TopologicalSpace A,
          t = hA.supSeminormedCommRing.toUniformSpace.toTopologicalSpace →
          @Huber.IsBounded A _ t {f : A | supSeminorm K f ≤ 1} := by rintro _ rfl; exact hb2
      exact hprop _ htop
    have hset : {f : A | Huber.IsPowerBounded f} = {f : A | supSeminorm K f ≤ 1} := by
      ext f; exact hA.isPowerBounded_iff_supSeminorm_le_one
    rw [Huber.isUniform_iff, hset]; exact hb1
  tfae_finish

/-- A completely normed affinoid `K`-algebra `A` is uniform if and only if its norm is linearly
bounded by `supSeminorm K`. -/
theorem isUniform_iff_exists_norm_le_mul_supSeminorm (hA : IsAffinoidAlgebra K A) :
    Huber.IsUniform A ↔ ∃ C > 0, ∀ f : A, ‖f‖ ≤ C * supSeminorm K f :=
  (hA.isUniform_tfae).out 1 2

/-- A completely normed affinoid `K`-algebra `A` is uniform if and only if `A` is reduced and its
norm topology coincides with the topology induced by `hA.supRingSeminorm`. -/
theorem isUniform_iff_isReduced_and_topologicalSpace_eq (hA : IsAffinoidAlgebra K A) :
    Huber.IsUniform A ↔
      IsReduced A ∧
        (inferInstance : TopologicalSpace A) =
          hA.supRingSeminorm.toSeminormedRing.toUniformSpace.toTopologicalSpace :=
  (hA.isUniform_tfae).out 1 3

/-- A completely normed affinoid `K`-algebra `A` is uniform if and only if `A` is reduced and the
closed unit ball `{f : A | supSeminorm K f ≤ 1}` is bounded in `A`. -/
theorem isUniform_iff_isReduced_and_isBounded_supSeminorm_le_one (hA : IsAffinoidAlgebra K A) :
    Huber.IsUniform A ↔ IsReduced A ∧ Huber.IsBounded {f : A | supSeminorm K f ≤ 1} :=
  (hA.isUniform_tfae).out 1 4

/-- Linear equivalence between `‖·‖` and `supSeminorm K` holds if and only if `A` is reduced and
the norm topology coincides with the supremum-seminorm topology. -/
theorem exists_norm_le_mul_supSeminorm_iff_isReduced_and_topologicalSpace_eq
    (hA : IsAffinoidAlgebra K A) :
    (∃ C > 0, ∀ f : A, ‖f‖ ≤ C * supSeminorm K f) ↔
      IsReduced A ∧
        (inferInstance : TopologicalSpace A) =
          hA.supRingSeminorm.toSeminormedRing.toUniformSpace.toTopologicalSpace :=
  (hA.isUniform_tfae).out 2 3

/-- When a completely normed affinoid `K`-algebra `A` is uniform, `(A, supSeminorm K)` is a
complete ultrametric Banach `K`-algebra. -/
theorem completeSpace_supNormedCommRing [Huber.IsUniform A] (hA : IsAffinoidAlgebra K A) :
    @CompleteSpace A hA.supSeminormedCommRing.toUniformSpace := by
  obtain ⟨_, hc_pos, hcBound⟩ := hA.isUniform_iff_exists_norm_le_mul_supSeminorm.mp ‹_›
  let u1 : UniformSpace A := inferInstance
  have hprop : ∀ u : UniformSpace A, u1 = u → @CompleteSpace A u := by rintro _ rfl; infer_instance
  exact hprop _ (hA.uniformSpace_eq_supSeminormedCommRing hc_pos hcBound)

variable (K) in
/-- Non-reducedness obstruction to uniformity: the completely normed affinoid `K`-algebra
`K⟨X₀⟩ ⧸ (X₀²)` is nontrivial and affinoid, yet is not uniform (`¬ Huber.IsUniform`). -/
theorem not_isUniform_tate_quotient_X_sq :
    let T1 := IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)
    let x0 : T1 := ⟨X (0 : Fin 1), isRestricted_X _ 0⟩
    IsAffinoidAlgebra K (T1 ⧸ Ideal.span {x0 ^ 2}) ∧
      Nontrivial (T1 ⧸ Ideal.span {x0 ^ 2}) ∧
      ¬ Huber.IsUniform (T1 ⧸ Ideal.span {x0 ^ 2}) := by
  intro T1 x0
  let J : Ideal T1 := Ideal.span {x0 ^ 2}
  have hx0_not_mem : x0 ∉ J := fun hmem ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    have hc1 := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1))
      (congrArg Subtype.val hq)
    rw [show (x0 : MvPowerSeries (Fin 1) K) = X (0 : Fin 1) from rfl,
      MvPowerSeries.coeff_index_single_self_X] at hc1
    change (1 : K) = MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1)
      ((X (0 : Fin 1) : MvPowerSeries (Fin 1) K) ^ 2 * (q : MvPowerSeries (Fin 1) K)) at hc1
    rw [MvPowerSeries.coeff_mul] at hc1
    have hsum0 : ∑ p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 1) 1),
        (MvPowerSeries.coeff p.1 ((X (0 : Fin 1) : MvPowerSeries (Fin 1) K) ^ 2)) *
          MvPowerSeries.coeff p.2 (q : MvPowerSeries (Fin 1) K) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [MvPowerSeries.coeff_X_pow]
        split_ifs with hp1
        · have h1 := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hp) 0
          simp [hp1] at h1; omega
        · rw [zero_mul]
    exact one_ne_zero (hc1.trans hsum0)
  refine ⟨isAffinoidAlgebra_tate.quotient J,
    ⟨Ideal.Quotient.mk J x0, 0, fun h0 ↦ hx0_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)⟩,
    fun hU ↦ ?_⟩
  have _ : Huber.IsTateRing (T1 ⧸ J) := Huber.IsTateRing.of_normedAlgebra K (T1 ⧸ J)
  have hred : IsReduced (T1 ⧸ J) := @Huber.IsUniform.isReduced (T1 ⧸ J) _ _ _ _ hU _
  exact hx0_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp (hred.eq_zero _
    ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩))

end UniformTFAE

section TateSupNormTheorem

private noncomputable def scaleBasis {E L ι : Type*} [Field E] [Field L] [Algebra E L]
    (b : Module.Basis ι E L) {u : L} (hu : u ≠ 0) : Module.Basis ι E L :=
  b.map { Algebra.lmul E L u with
    toFun := fun x ↦ u * x, invFun := fun x ↦ u⁻¹ * x,
    left_inv := inv_mul_cancel_left₀ hu, right_inv := mul_inv_cancel_left₀ hu }

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem supSeminorm_nextCoeff_minpoly_le_one {A : Type*} [CommRing A]
    [Algebra K A] (hA : IsAffinoidAlgebra K A)
    {T : Type*} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra K T] [Algebra T A]
    [IsScalarTower K T A] [Module.IsTorsionFree T A] [Algebra.IsIntegral T A]
    {x : A} (hx : supSeminorm K x ≤ 1) :
    supSeminorm K ((minpoly T x).nextCoeff) ≤ 1 := by
  classical
  rw [Polynomial.nextCoeff]; split_ifs with hdeg
  · simp
  · have hi : (minpoly T x).natDegree - 1 < (minpoly T x).natDegree :=
      Nat.sub_lt (Nat.pos_of_ne_zero hdeg) zero_lt_one
    have hle := (le_ciSup (Set.finite_range _).bddAbove
        (⟨(minpoly T x).natDegree - 1, hi⟩ : Fin (minpoly T x).natDegree)).trans
      ((hA.supSeminorm_eq_iSup_minpoly_coeff_rpow (A := T) x).symm.le.trans hx)
    by_contra! hgt
    exact hle.not_gt (Real.one_lt_rpow hgt (one_div_pos.mpr (sub_pos.mpr (mod_cast hi))))

variable [CharZero K]

private theorem isUniform_of_isDomain {A : Type*} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [IsDomain A] (hA : IsAffinoidAlgebra K A) :
    Huber.IsUniform A := by
  classical
  obtain ⟨d, g, hg_inj, hg_fin⟩ := hA.exists_finite_injective
  let T := IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)
  have _ := (isAffinoidAlgebra_tate (K := K) (σ := Fin d)).isNoetherianRing
  have _ := hA.isNoetherianRing
  let _ : Algebra T A := g.toRingHom.toAlgebra
  have _ : IsScalarTower K T A := IsScalarTower.of_algebraMap_eq fun c ↦ (g.commutes c).symm
  have _ : Module.Finite T A := hg_fin
  have _ : Algebra.IsIntegral T A := Algebra.IsIntegral.of_finite T A
  have _ : FaithfulSMul T A := (faithfulSMul_iff_algebraMap_injective T A).mpr hg_inj
  have _ : CharZero T := charZero_of_injective_algebraMap (algebraMap K T).injective
  let E := FractionRing T; let L := FractionRing A
  have _ : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective T E)
  let _ : Algebra E L := FractionRing.liftAlgebra T L
  have _ : FiniteDimensional E L := by
    obtain ⟨_, s_gen, hs_gen⟩ := Module.Finite.exists_fin (R := T) (M := A)
    exact Module.finite_def.mpr <|
      (span_eq_top_localization_localization E T⁰ L hs_gen) ▸ Submodule.fg_span (Set.toFinite _)
  have _ : Algebra.IsSeparable E L := inferInstance
  obtain ⟨s, b0, _⟩ := FiniteDimensional.exists_is_basis_integral T E L
  obtain ⟨⟨δ0, t0, ht0_mem, ht0_eq⟩, hb0_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Algebra.algebraMapSubmonoid A T⁰) b0
  have hδ0_ne : algebraMap E L (algebraMap T E t0) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply T E L]
    exact (map_ne_zero_iff (algebraMap T L) ((IsFractionRing.injective A L).comp hg_inj)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ht0_mem)
  let b1 : Module.Basis s E L := scaleBasis b0 hδ0_ne
  let a1 : s → A := fun i ↦ (hb0_int i).choose
  have ha1 (i : s) : algebraMap A L (a1 i) = b1 i := by
    have h : algebraMap A L (a1 i) = δ0 • b0 i := (hb0_int i).choose_spec
    rwa [← ht0_eq, algebraMap_smul A t0 (b0 i), Algebra.smul_def,
      IsScalarTower.algebraMap_apply T E L] at h
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
  have hs_ne : (Finset.univ : Finset s).Nonempty := Finset.univ_nonempty_iff.mpr <|
    Fintype.card_pos_iff.mp ((Module.finrank_eq_card_basis b0).symm.trans_gt Module.finrank_pos)
  let M_sup : ℝ := Finset.univ.sup' hs_ne (fun i : s ↦ supSeminorm K (a1 i))
  have hM_pos : 0 < M_sup + 1 := by
    linarith [(supSeminorm_nonneg (a1 hs_ne.choose)).trans
      (Finset.le_sup' (fun i : s ↦ supSeminorm K (a1 i)) (Finset.mem_univ _))]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hM_pos) hϖ1
  let c : K := ϖ ^ N
  have hcL_ne : algebraMap E L (algebraMap K E c) ≠ 0 :=
    (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr <|
      (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr
        (pow_ne_zero N (norm_pos_iff.mp hϖ0))
  let b : Module.Basis s E L := scaleBasis b1 hcL_ne
  let eA : s → A := fun i ↦ c • a1 i
  have heA_eq (i : s) : algebraMap A L (eA i) = b i := by
    change algebraMap A L (c • a1 i) = algebraMap E L (algebraMap K E c) * b1 i
    rw [Algebra.smul_def, map_mul, ha1 i, ← IsScalarTower.algebraMap_apply K A L,
      IsScalarTower.algebraMap_apply K E L]
  have heA_pb (i : s) : Huber.IsPowerBounded (eA i) := by
    rw [hA.isPowerBounded_iff_supSeminorm_le_one]
    change supSeminorm K (c • a1 i) ≤ 1; rw [supSeminorm_smul, norm_pow]
    exact (mul_le_mul_of_nonneg_left
      ((Finset.le_sup' (fun j : s ↦ supSeminorm K (a1 j)) (Finset.mem_univ i)).trans (by linarith))
      (pow_nonneg (norm_nonneg _) _)).trans
      ((mul_le_mul_of_nonneg_right hN.le hM_pos.le).trans_eq (inv_mul_cancel₀ hM_pos.ne'))
  let bDual : Module.Basis s E L := b.traceDual
  obtain ⟨⟨δ, t, ht_mem, ht_eq⟩, hbDual_int⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Algebra.algebraMapSubmonoid A T⁰) bDual
  let w : s → A := fun i ↦ (hbDual_int i).choose
  have hw (i : s) : algebraMap A L (w i) = algebraMap T L t * bDual i := by
    have h : algebraMap A L (w i) = δ • bDual i := (hbDual_int i).choose_spec
    rwa [← ht_eq, algebraMap_smul A t (bDual i), Algebra.smul_def] at h
  have htrace_pb (x : A) (hx : Huber.IsPowerBounded x) :
       ∃ y : T, ‖y‖ ≤ 1 ∧ algebraMap T E y = Algebra.trace E L (algebraMap A L x) := by
    have hx_int : IsIntegral T x := Algebra.IsIntegral.isIntegral (R := T) x
    let rnk : ℕ := Module.finrank E⟮algebraMap A L x⟯ L
    refine ⟨-(rnk • (minpoly T x).nextCoeff), ?_, ?_⟩
    · have hnc : ‖(minpoly T x).nextCoeff‖ ≤ 1 := by
        rw [← TauCeti.MvPowerSeries.supSeminorm_eq_norm]
        exact supSeminorm_nextCoeff_minpoly_le_one hA
          (hA.isPowerBounded_iff_supSeminorm_le_one.mp hx)
      exact (norm_neg _).trans_le ((IsUltrametricDist.norm_nsmul_le _ _).trans hnc)
    · rw [trace_eq_finrank_mul_minpoly_nextCoeff E (algebraMap A L x),
        minpoly.isIntegrallyClosed_eq_field_fractions E L hx_int,
        Polynomial.nextCoeff_map (IsFractionRing.injective T E)]
      simp [rnk]
  let gL : T →L[K] A := ⟨g.toLinearMap, hA.continuous_algHom g⟩
  have hgt_ne : g t ≠ 0 :=
    (map_ne_zero_iff g hg_inj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ht_mem)
  let I : Submodule K A := (Ideal.span {g t}).restrictScalars K
  have _ : CompleteSpace I := (hA.isClosed_ideal (Ideal.span {g t})).completeSpace_coe
  let μI : A →L[K] I := (ContinuousLinearMap.mul K A (g t)).codRestrict I fun x ↦
    Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  have hμI_surj : Function.Surjective μI := fun ⟨_, hz⟩ ↦ by
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.mp hz; exact ⟨x, Subtype.ext rfl⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := μI.exists_preimage_norm_le hμI_surj
  refine Huber.isUniform_iff.mpr <|
    (Huber.isBounded_closedBall_zero (C₀ * ∑ i : s, ‖gL‖ * ‖w i‖)).subset fun f hf ↦ ?_
  rw [Set.mem_ofPred_eq] at hf; rw [mem_closedBall_zero_iff]
  obtain ⟨x, hx_eq, hx_norm⟩ := hC₀ (μI f)
  obtain rfl : x = f := mul_left_cancel₀ hgt_ne (congrArg Subtype.val hx_eq)
  refine hx_norm.trans (mul_le_mul_of_nonneg_left ?_ hC₀_pos.le)
  change ‖g t * x‖ ≤ ∑ i : s, ‖gL‖ * ‖w i‖
  choose y hy_norm hy_tr using fun i : s ↦ htrace_pb (x * eA i) (hf.mul (heA_pb i))
  have hident : g t * x = ∑ i : s, g (y i) * w i := by
    apply IsFractionRing.injective A L; rw [map_mul, map_sum]
    have hsumL : algebraMap A L x = ∑ i : s, algebraMap T E (y i) • bDual i := by
      conv_lhs => rw [← bDual.sum_repr (algebraMap A L x)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [b.traceDual_repr_apply, Algebra.traceForm_apply, ← heA_eq i, ← map_mul, ← hy_tr i]
    calc algebraMap A L (g t) * algebraMap A L x
        = algebraMap T L t * ∑ i : s, algebraMap T E (y i) • bDual i := by rw [← hsumL]; rfl
      _ = ∑ i : s, algebraMap T L t * (algebraMap E L (algebraMap T E (y i)) * bDual i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Algebra.smul_def]
      _ = ∑ i : s, algebraMap A L (g (y i) * w i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [map_mul, hw i, ← IsScalarTower.algebraMap_apply T E L]
            change algebraMap T L t * (algebraMap T L (y i) * bDual i) =
              algebraMap T L (y i) * (algebraMap T L t * bDual i); ring
  rw [hident]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  calc ‖g (y i) * w i‖ ≤ (‖gL‖ * ‖y i‖) * ‖w i‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (gL.le_opNorm (y i)) (norm_nonneg _))
    _ ≤ (‖gL‖ * 1) * ‖w i‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hy_norm i) (norm_nonneg gL)) (norm_nonneg _)
    _ = ‖gL‖ * ‖w i‖ := by ring

/-- **Tate's Supremum-Norm Theorem in Characteristic Zero.** Over a characteristic-zero complete
nontrivially normed ultrametric field `K`, every reduced completely normed affinoid `K`-algebra `A`
is uniform (`Huber.IsUniform A`). -/
theorem isUniform_of_isReduced {A : Type*} [NormedCommRing A] [NormedAlgebra K A]
    [IsUltrametricDist A] [CompleteSpace A] [IsReduced A] (hA : IsAffinoidAlgebra K A) :
    Huber.IsUniform A := by
  classical
  rcases subsingleton_or_nontrivial A with _ | _
  · refine Huber.isUniform_iff.mpr <| (Huber.isBounded_closedBall_zero (0 : ℝ)).subset fun a _ ↦ ?_
    rw [mem_closedBall_zero_iff, Subsingleton.elim a 0, norm_zero]
  · have _ : IsNoetherianRing A := hA.isNoetherianRing
    have _ : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
    let _ : Fintype (minimalPrimes A) := Fintype.ofFinite (minimalPrimes A)
    have _ (𝔭 : minimalPrimes A) : IsClosed ((𝔭.1 : Ideal A) : Set A) := hA.isClosed_ideal 𝔭.1
    let B := ∀ 𝔭 : minimalPrimes A, A ⧸ 𝔭.1
    have hB_aff : IsAffinoidAlgebra K B := IsAffinoidAlgebra.pi fun 𝔭 ↦ hA.quotient 𝔭.1
    let Ψ : A →ₐ[K] B := AlgHom.pi fun 𝔭 : minimalPrimes A ↦ Ideal.Quotient.mkₐ K 𝔭.1
    have hΨ_inj : Function.Injective Ψ := by
      rw [injective_iff_map_eq_zero]; intro a ha
      have hmem : a ∈ sInf (minimalPrimes A) := Submodule.mem_sInf.mpr fun 𝔭 h𝔭 ↦
        Ideal.Quotient.eq_zero_iff_mem.mp (congr_fun ha ⟨𝔭, h𝔭⟩)
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hmem
      exact Ideal.mem_bot.mp hmem
    have hΨ_fin : Ψ.Finite := by
      change Module.Finite A B; let _ : Algebra A B := Ψ.toRingHom.toAlgebra
      exact inferInstanceAs (Module.Finite A (∀ 𝔭 : minimalPrimes A, A ⧸ 𝔭.1))
    have hΨ_emb : IsClosedEmbedding Ψ :=
      hB_aff.isClosedEmbedding_of_finite_injective Ψ hΨ_fin hΨ_inj
    obtain ⟨ϖ, hϖ0, hϖ1⟩ := NormedField.exists_norm_lt_one K
    have hdom_bound (𝔭 : minimalPrimes A) :
        ∃ M : ℝ, 0 ≤ M ∧ ∀ g : A ⧸ 𝔭.1, Huber.IsPowerBounded g → ‖g‖ ≤ M := by
      have _ : 𝔭.1.IsPrime := Ideal.IsMinimalPrime.isPrime 𝔭.2
      have hU𝔭 : Huber.IsUniform (A ⧸ 𝔭.1) := isUniform_of_isDomain (hA.quotient 𝔭.1)
      have hϖu : Huber.IsPseudoUniformizer (algebraMap K (A ⧸ 𝔭.1) ϖ) :=
        (Huber.IsPseudoUniformizer.of_norm_lt_one (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hϖ0))
          hϖ1).map (continuous_algebraMap K (A ⧸ 𝔭.1))
      obtain ⟨M, hM⟩ := hϖu.isBounded_iff_forall_norm_le.mp hU𝔭.isBounded_setOf_isPowerBounded
      exact ⟨max M 0, le_max_right M 0, fun g hg ↦ (hM g hg).trans (le_max_left M 0)⟩
    choose M hM_nonneg hM using hdom_bound
    have hne : (Finset.univ : Finset (minimalPrimes A)).Nonempty := by
      have _ : Nonempty (minimalPrimes A) := Ideal.nonempty_minimalPrimes bot_ne_top
      exact Finset.univ_nonempty
    let M_all : ℝ := Finset.univ.sup' hne M
    have hM_all_nonneg : 0 ≤ M_all :=
      (hM_nonneg hne.choose).trans (Finset.le_sup' M (Finset.mem_univ _))
    refine Huber.isUniform_iff.mpr (Huber.isBounded_iff.mpr fun U hU ↦ ?_)
    rw [hΨ_emb.isInducing.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
    obtain ⟨W, hW, hWU⟩ := hU
    obtain ⟨W₀, hW₀, hW₀_mul⟩ := Huber.isBounded_iff.mp
      (Huber.isBounded_closedBall_zero (R := B) M_all) W hW
    refine ⟨Ψ ⁻¹' W₀, (hB_aff.continuous_algHom Ψ).continuousAt.preimage_mem_nhds
      (by rwa [map_zero]), ?_⟩
    rintro _ ⟨v, hv, a, ha, rfl⟩
    refine hWU ?_; change Ψ (v * a) ∈ W; rw [map_mul]
    refine hW₀_mul ⟨Ψ v, hv, Ψ a, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM_all_nonneg]
    exact fun 𝔭 ↦
      (hM 𝔭 (Ψ a 𝔭) ((hA.quotient 𝔭.1).isPowerBounded_map (Ideal.Quotient.mkₐ K 𝔭.1) ha)).trans
        (Finset.le_sup' M (Finset.mem_univ 𝔭))

/-- Quantitative form of Tate's supremum-norm theorem in characteristic zero: for any reduced
completely normed affinoid `K`-algebra `A`, there exists `C > 0` with `‖f‖ ≤ C * supSeminorm K f`
for all `f : A`. -/
theorem exists_norm_le_mul_supSeminorm_of_isReduced {A : Type*} [NormedCommRing A]
    [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A] [IsReduced A]
    (hA : IsAffinoidAlgebra K A) :
    ∃ C > 0, ∀ f : A, ‖f‖ ≤ C * supSeminorm K f :=
  hA.isUniform_iff_exists_norm_le_mul_supSeminorm.mp hA.isUniform_of_isReduced

/-- Banach completeness of `(A, supSeminorm K)` in characteristic zero for any reduced affinoid
`K`-algebra `A`. -/
theorem completeSpace_supNormedCommRing_of_isReduced {A : Type*} [CommRing A] [Algebra K A]
    [IsReduced A] (hA : IsAffinoidAlgebra K A) :
    @CompleteSpace A hA.supSeminormedCommRing.toUniformSpace := by
  let _ : NormedCommRing A := hA.residueNormedCommRing
  let _ : NormedAlgebra K A := hA.residueNormedAlgebra
  have _ : IsUltrametricDist A := hA.isUltrametricDist_residueNormedCommRing
  have _ : CompleteSpace A := hA.completeSpace_residueNormedCommRing
  have _ : Huber.IsUniform A := hA.isUniform_of_isReduced
  exact hA.completeSpace_supNormedCommRing

/-- Non-vacuity witness: in characteristic zero, the binary product `K × K` is a nontrivial reduced
complete ultrametric affinoid `K`-algebra that is uniform (`Huber.IsUniform (K × K)`). -/
theorem isUniform_prod_self :
    IsAffinoidAlgebra K (K × K) ∧ Nontrivial (K × K) ∧ Huber.IsUniform (K × K) :=
  have hKK : IsAffinoidAlgebra K (K × K) :=
    (isAffinoidAlgebra_self (K := K)).prod isAffinoidAlgebra_self
  ⟨hKK, inferInstance, hKK.isUniform_of_isReduced⟩

end TateSupNormTheorem

end TauCeti.IsAffinoidAlgebra

end
