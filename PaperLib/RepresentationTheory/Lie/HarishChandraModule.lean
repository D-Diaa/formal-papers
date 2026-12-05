module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.Submodule
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
public import TauCeti.Geometry.Lie.Exponential.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Lie.Schur
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Module
import TauCeti.Analysis.Complex.Circle
import TauCeti.Geometry.Lie.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Harish-Chandra `(𝔤, K)`-Modules

Core theory of `K`-finiteness, `K`-admissibility, `(𝔤, K)`-compatibility (algebraic and
infinitesimal), center-finiteness (including the Schur–Dixmier lemma over uncountable
algebraically closed fields and primary central-character decomposition), Harish-Chandra
`(𝔤, K)`-modules, and the finite-dimensional adjoint `(sl₂(ℂ), SO(2))`-module witness under
standard Lean axioms.
-/

public section

universe u uK v w

namespace Representation

section KFiniteSubmodule

variable {k : Type u} {K : Type uK} {V : Type v}
  [Field k] [Monoid K] [AddCommGroup V] [Module k V]

private lemma finite_of_le_finite {P Q : Submodule k V} (hle : P ≤ Q)
    (hQ : FiniteDimensional k Q) : FiniteDimensional k P :=
  Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The `K`-finite submodule of `πK`, consisting of vectors with finite-dim `K`-orbit. -/
def kFiniteSubmodule (πK : Representation k K V) : Submodule k V where
  carrier := {v : V | FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v))}
  zero_mem' := Representation.finite_of_le_finite (Q := ⊥)
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ by simp)) inferInstance
  add_mem' {u v} hu hv := by
    have _ : FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g u)) := hu
    have _ : FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) := hv
    refine finite_of_le_finite (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ ?_))
      (Submodule.finite_sup (Submodule.span k (Set.range fun g : K ↦ πK g u))
        (Submodule.span k (Set.range fun g : K ↦ πK g v)))
    rw [SetLike.mem_coe, map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨g, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨g, rfl⟩))
  smul_mem' c {v} hv := by
    have _ : FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) := hv
    refine finite_of_le_finite (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ ?_)) ‹_›
    rw [SetLike.mem_coe, map_smul]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨g, rfl⟩)

/-- Membership in `πK.kFiniteSubmodule` means the `K`-orbit span is finite-dimensional. -/
@[simp, grind =] theorem mem_kFiniteSubmodule (πK : Representation k K V) {v : V} :
    v ∈ πK.kFiniteSubmodule ↔
      FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) := Iff.rfl

/-- The `K`-finite submodule is `K`-invariant. -/
theorem apply_mem_kFiniteSubmodule_of_mem (πK : Representation k K V) {v : V}
    (hv : v ∈ πK.kFiniteSubmodule) (h : K) : πK h v ∈ πK.kFiniteSubmodule := by
  have _ : FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) := hv
  refine finite_of_le_finite (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦ ?_)) ‹_›
  simp only [SetLike.mem_coe, ← mul_apply_eq_comp, ← map_mul]
  exact Submodule.subset_span ⟨g * h, rfl⟩

/-- The canonical `K`-subrepresentation of `K`-finite vectors inside `πK`. -/
def kFiniteSubrep (πK : Representation k K V) : Subrepresentation πK :=
  { toSubmodule := πK.kFiniteSubmodule
    apply_mem_toSubmodule := fun g _ hv ↦ πK.apply_mem_kFiniteSubmodule_of_mem hv g }

/-- Underlying submodule of `Representation.kFiniteSubrep`. -/
@[simp] theorem toSubmodule_kFiniteSubrep (πK : Representation k K V) :
    πK.kFiniteSubrep.toSubmodule = πK.kFiniteSubmodule := (rfl)

end KFiniteSubmodule

end Representation

namespace LieModule

/-! ### 1a. `K`-finiteness and `K`-admissibility -/

section KFiniteAndAdmissible

variable {k : Type u} {K : Type uK} {V : Type v}
  [Field k] [Monoid K] [AddCommGroup V] [Module k V]

/-- A representation `πK` is **`K`-finite** if every `v : V` generates a finite-dim orbit. -/
def IsKFinite (πK : Representation k K V) : Prop :=
  ∀ v : V, FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v))

/-- Orbit-span characterization of `LieModule.IsKFinite`. -/
@[simp, grind =] theorem isKFinite_iff (πK : Representation k K V) : IsKFinite πK ↔
    ∀ v : V, FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v)) := Iff.rfl

/-- A representation is `K`-finite iff its `K`-finite submodule is the whole space. -/
theorem isKFinite_iff_kFiniteSubmodule_eq_top (πK : Representation k K V) :
    IsKFinite πK ↔ πK.kFiniteSubmodule = ⊤ := by simp [IsKFinite, Submodule.eq_top_iff']

private lemma isKFinite_of_inj {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (f : Representation.IntertwiningMap τK πK) (hf : Function.Injective f)
    (h : ∀ w : W, f w ∈ πK.kFiniteSubmodule) : IsKFinite τK := fun w ↦ by
  have _ := (Representation.mem_kFiniteSubmodule πK).mp (h w)
  have hle : Submodule.map f.toLinearMap (Submodule.span k (Set.range fun g : K ↦ τK g w)) ≤
      Submodule.span k (Set.range fun g : K ↦ πK g (f w)) := by
    rw [Submodule.map_span]; refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨g, (f.isIntertwining _ _ g w).symm⟩
  exact Module.Finite.of_injective ((Submodule.inclusion hle).comp (f.toLinearMap.submoduleMap _))
    ((Submodule.inclusion_injective hle).comp fun _ _ hxy ↦
      Subtype.ext (hf (congrArg Subtype.val hxy)))

/-- The `K`-finite subrepresentation `πK.kFiniteSubrep` is itself `K`-finite. -/
theorem isKFinite_kFiniteSubrep (πK : Representation k K V) :
    IsKFinite πK.kFiniteSubrep.toRepresentation :=
  isKFinite_of_inj πK.kFiniteSubrep.subtype πK.kFiniteSubrep.subtype_injective fun v ↦ by
    simpa [Subrepresentation.coe_subtype] using v.2

/-- Every finite-dimensional representation is `K`-finite. -/
theorem isKFinite_of_finiteDimensional (πK : Representation k K V) [FiniteDimensional k V] :
    IsKFinite πK := fun _ ↦ inferInstance

/-- `K`-finiteness passes to any subrepresentation. -/
theorem isKFinite_subrepresentation {πK : Representation k K V} (h : IsKFinite πK)
    (S : Subrepresentation πK) : IsKFinite S.toRepresentation :=
  isKFinite_of_inj S.subtype S.subtype_injective fun v ↦ by
    simpa [Subrepresentation.coe_subtype] using h (v : V)

/-- `K`-finiteness passes along any surjective intertwining map. -/
theorem isKFinite_of_surjective {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (f : Representation.IntertwiningMap πK τK) (hf : Function.Surjective f) (h : IsKFinite πK) :
    IsKFinite τK := fun w ↦ by
  obtain ⟨v, rfl⟩ := hf w; have _ := h v
  exact Representation.finite_of_le_finite
    (Q := Submodule.map f.toLinearMap (Submodule.span k (Set.range fun g : K ↦ πK g v)))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦
      ⟨πK g v, Submodule.subset_span ⟨g, rfl⟩, f.isIntertwining _ _ g v⟩)) inferInstance

/-- `K`-finiteness passes to any quotient representation. -/
theorem isKFinite_quotient {πK : Representation k K V} (h : IsKFinite πK)
    (S : Subrepresentation πK) : IsKFinite S.quotient :=
  isKFinite_of_surjective { toLinearMap := S.toSubmodule.mkQ, isIntertwining' := fun _ ↦ rfl }
    S.toSubmodule.mkQ_surjective h

/-- `K`-finiteness is closed under finite direct sums (products). -/
theorem isKFinite_prod {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (hπ : IsKFinite πK) (hτ : IsKFinite τK) : IsKFinite (πK.prod τK) := fun ⟨v, w⟩ ↦ by
  have _ := hπ v; have _ := hτ w
  have _ : FiniteDimensional k ↥((Submodule.span k (Set.range fun g : K ↦ πK g v)).prod
      (Submodule.span k (Set.range fun g : K ↦ τK g w))) :=
    Module.Finite.equiv (Submodule.prodEquiv _ _).symm
  exact Representation.finite_of_le_finite
    (Q := (Submodule.span k (Set.range fun g : K ↦ πK g v)).prod
      (Submodule.span k (Set.range fun g : K ↦ τK g w)))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦
      ⟨Submodule.subset_span ⟨g, rfl⟩, Submodule.subset_span ⟨g, rfl⟩⟩)) ‹_›

/-- A representation `πK` is **`K`-admissible** if it is `K`-finite and every finite-dim
irreducible `k`-representation of `K` occurs with finite multiplicity. -/
def IsKAdmissible (πK : Representation k K V) : Prop :=
  IsKFinite πK ∧ ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (σ : Representation k K W) [σ.IsIrreducible],
    FiniteDimensional k (Representation.IntertwiningMap σ πK)

/-- Characterization of `LieModule.IsKAdmissible`. -/
@[simp, grind =] theorem isKAdmissible_iff (πK : Representation k K V) : IsKAdmissible πK ↔
    (∀ v : V, FiniteDimensional k (Submodule.span k (Set.range fun g : K ↦ πK g v))) ∧
      ∀ (W : Type u) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
        (σ : Representation k K W) [σ.IsIrreducible],
        FiniteDimensional k (Representation.IntertwiningMap σ πK) := Iff.rfl

/-- Every `K`-admissible representation is `K`-finite. -/
theorem IsKAdmissible.isKFinite {πK : Representation k K V} (h : IsKAdmissible πK) :
    IsKFinite πK := h.1

/-- An admissible representation has finite multiplicity for any finite-dim irreducible
representation in an arbitrary universe. -/
theorem IsKAdmissible.finiteDimensional_intertwiningMap
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {πK : Representation k K V} (h : IsKAdmissible πK)
    (σ : Representation k K W) [σ.IsIrreducible] :
    FiniteDimensional k (Representation.IntertwiningMap σ πK) := by
  let e := (Module.finBasis k W).equivFun
  let σ₀ : Representation k K (Fin (Module.finrank k W) → k) :=
    { toFun := fun g ↦ e.toLinearMap ∘ₗ σ g ∘ₗ e.symm.toLinearMap
      map_one' := by ext x i; simp, map_mul' := fun _ _ ↦ by ext x i; simp [map_mul] }
  have _ : σ₀.IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv (ρ := σ) (σ := σ₀) e (fun _ _ ↦ by simp [σ₀]) ‹_›
  have _ := h.2 (Fin (Module.finrank k W) → k) σ₀
  let Φ : Representation.IntertwiningMap σ πK →ₗ[k] Representation.IntertwiningMap σ₀ πK :=
    { toFun := fun f ↦
        { toLinearMap := f.toLinearMap ∘ₗ e.symm.toLinearMap,
          isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by
            simpa [σ₀] using f.isIntertwining _ _ g (e.symm x) },
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
  exact Module.Finite.of_injective Φ fun _ _ hf ↦ by
    ext w; simpa [Φ] using congrArg (fun φ : Representation.IntertwiningMap σ₀ πK ↦ φ (e w)) hf

/-- Every finite-dimensional representation is `K`-admissible. -/
theorem isKAdmissible_of_finiteDimensional (πK : Representation k K V) [FiniteDimensional k V] :
    IsKAdmissible πK :=
  ⟨isKFinite_of_finiteDimensional πK, fun _ _ _ _ σ _ ↦ Module.Finite.of_injective
    ({ toFun := Representation.IntertwiningMap.toLinearMap,
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Representation.IntertwiningMap σ πK →ₗ[k] (_ →ₗ[k] V))
    (Representation.IntertwiningMap.toLinearMap_injective σ πK)⟩

private lemma isKAdmissible_of_inj {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (f : Representation.IntertwiningMap τK πK) (hf : Function.Injective f)
    (h : IsKAdmissible πK) : IsKAdmissible τK := by
  refine ⟨isKFinite_of_inj f hf fun w ↦ h.isKFinite (f w), fun U _ _ _ σ _ ↦ ?_⟩
  have _ := h.finiteDimensional_intertwiningMap σ
  let Φ : Representation.IntertwiningMap σ τK →ₗ[k] Representation.IntertwiningMap σ πK :=
    { toFun := fun φ ↦ f.comp φ, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  exact Module.Finite.of_injective Φ fun _ _ hφ ↦ by
    ext x; exact hf (congrArg (fun ψ : Representation.IntertwiningMap σ πK ↦ ψ x) hφ)

/-- `K`-admissibility passes to any subrepresentation. -/
theorem isKAdmissible_subrepresentation {πK : Representation k K V} (h : IsKAdmissible πK)
    (S : Subrepresentation πK) : IsKAdmissible S.toRepresentation :=
  isKAdmissible_of_inj S.subtype S.subtype_injective h

private lemma isBijective_comp_of_isCompl_ker {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (f : Representation.IntertwiningMap πK τK) (hf : Function.Surjective f)
    {T : Subrepresentation πK} (hT : IsCompl f.ker T) :
    Function.Bijective (f.comp T.subtype) := by
  have hT' := Subrepresentation.isCompl_toSubmodule.mpr hT
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ Subtype.ext ?_, fun w ↦ ?_⟩
  · have hm : u - v ∈ f.ker.toSubmodule ⊓ T.toSubmodule :=
      ⟨by simpa using sub_eq_zero.mpr huv, T.toSubmodule.sub_mem hu hv⟩
    rwa [hT'.disjoint.eq_bot, Submodule.mem_bot, sub_eq_zero] at hm
  · obtain ⟨v, rfl⟩ := hf w
    obtain ⟨k', hk', t, ht, rfl⟩ :=
      Submodule.mem_sup.mp (hT'.sup_eq_top ▸ (Submodule.mem_top : v ∈ ⊤))
    exact ⟨⟨t, ht⟩, by simp [show f k' = 0 from hk']⟩

/-- `K`-admissibility passes to any quotient of a semisimple `K`-admissible representation. -/
theorem isKAdmissible_quotient_of_isSemisimple {πK : Representation k K V}
    [Representation.IsSemisimpleRepresentation πK] (h : IsKAdmissible πK)
    (S : Subrepresentation πK) : IsKAdmissible S.quotient := by
  let q : Representation.IntertwiningMap πK S.quotient :=
    { toLinearMap := S.toSubmodule.mkQ, isIntertwining' := fun _ ↦ rfl }
  obtain ⟨T, hST⟩ := exists_isCompl q.ker
  let e := Representation.IntertwiningMap.ofBijective (q.comp T.subtype)
    (isBijective_comp_of_isCompl_ker q S.toSubmodule.mkQ_surjective hST)
  exact isKAdmissible_of_inj e.symm.toIntertwiningMap e.symm.injective
    (isKAdmissible_subrepresentation h T)

/-- `K`-admissibility is closed under finite direct sums (products). -/
theorem isKAdmissible_prod {W : Type w} [AddCommGroup W] [Module k W]
    {πK : Representation k K V} {τK : Representation k K W}
    (hπ : IsKAdmissible πK) (hτ : IsKAdmissible τK) : IsKAdmissible (πK.prod τK) := by
  refine ⟨isKFinite_prod hπ.isKFinite hτ.isKFinite, fun U _ _ _ σ _ ↦ ?_⟩
  have _ := hπ.finiteDimensional_intertwiningMap σ
  have _ := hτ.finiteDimensional_intertwiningMap σ
  let Φ : Representation.IntertwiningMap σ (πK.prod τK) →ₗ[k]
      Representation.IntertwiningMap σ πK × Representation.IntertwiningMap σ τK :=
    { toFun := fun φ ↦ ((Representation.IntertwiningMap.fst (ρ := πK) (σ := τK)).comp φ,
        (Representation.IntertwiningMap.snd (ρ := πK) (σ := τK)).comp φ),
      map_add' := fun _ _ ↦ by ext <;> rfl, map_smul' := fun _ _ ↦ by ext <;> rfl }
  exact Module.Finite.of_injective Φ fun _ _ hφ ↦ by
    ext u <;> [exact congrArg (fun p ↦ p.1 u) hφ; exact congrArg (fun p ↦ p.2 u) hφ]

/-- A `K`-admissible group representation has finite-dimensional `K`-invariants. -/
theorem IsKAdmissible.finiteDimensional_invariants {G : Type uK} [Group G]
    {πG : Representation k G V} (h : IsKAdmissible πG) : FiniteDimensional k πG.invariants := by
  have _ := h.finiteDimensional_intertwiningMap (Representation.trivial k G k)
  let Φ : πG.invariants →ₗ[k] Representation.IntertwiningMap (Representation.trivial k G k) πG :=
    { toFun := fun v ↦
        { toLinearMap := LinearMap.toSpanSingleton k V (v : V),
          isIntertwining' := fun g ↦ by
            ext; simp [(Representation.mem_invariants πG v).mp v.2 g] },
      map_add' := fun _ _ ↦ by ext; simp [smul_add],
      map_smul' := fun _ _ ↦ by ext; simp [smul_smul, mul_comm] }
  exact Module.Finite.of_injective Φ fun _ _ huv ↦ Subtype.ext <| by
    simpa [Φ] using congrArg
      (fun φ : Representation.IntertwiningMap (Representation.trivial k G k) πG ↦ φ 1) huv

end KFiniteAndAdmissible

/-! ### 1b. `(𝔤, K)`-Compatibility, `K`-Finite Stability, and Infinitesimal Compatibility -/

section GKCompatibility

variable {k : Type u} {K : Type uK} {𝔤 : Type*} {V : Type v}
  [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- A `(𝔤, K)`-action `(AdK, πK)` is **`(𝔤, K)`-compatible** if
`πK g ⁅X, v⁆ = ⁅AdK g X, πK g v⁆`. -/
def IsGKCompatible (AdK : Representation k K 𝔤) (πK : Representation k K V) : Prop :=
  ∀ (g : K) (X : 𝔤) (v : V), πK g ⁅X, v⁆ = ⁅AdK g X, πK g v⁆

omit [LieModule k 𝔤 V] in
/-- Equational characterization of `LieModule.IsGKCompatible`. -/
@[simp, grind =] theorem isGKCompatible_iff (AdK : Representation k K 𝔤)
    (πK : Representation k K V) : IsGKCompatible AdK πK ↔
      ∀ (g : K) (X : 𝔤) (v : V), πK g ⁅X, v⁆ = ⁅AdK g X, πK g v⁆ := Iff.rfl

/-- **Fundamental `K`-finite stability theorem**: if `𝔤` is finite-dimensional and `(AdK, πK)`
is `(𝔤, K)`-compatible, then `𝔤` preserves `πK.kFiniteSubmodule`. -/
theorem lie_mem_kFiniteSubmodule [FiniteDimensional k 𝔤] {AdK : Representation k K 𝔤}
    {πK : Representation k K V} (hcomp : IsGKCompatible AdK πK)
    {v : V} (hv : v ∈ πK.kFiniteSubmodule) (X : 𝔤) : ⁅X, v⁆ ∈ πK.kFiniteSubmodule := by
  let W := Submodule.span k (Set.range fun g : K ↦ πK g v)
  have _ : FiniteDimensional k W := (Representation.mem_kFiniteSubmodule πK).mp hv
  let Φ : TensorProduct k 𝔤 W →ₗ[k] V := TensorProduct.lift <|
    LinearMap.mk₂ k (fun Y w ↦ ⁅Y, (w : V)⁆) (fun _ _ _ ↦ add_lie _ _ _)
      (fun _ _ _ ↦ smul_lie _ _ _) (fun _ _ _ ↦ lie_add _ _ _) fun _ _ _ ↦ lie_smul _ _ _
  have _ : FiniteDimensional k (TensorProduct k 𝔤 W) := Module.Finite.tensorProduct k 𝔤 W
  have hle : Submodule.span k (Set.range fun g : K ↦ πK g ⁅X, v⁆) ≤ LinearMap.range Φ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun g ↦
      ⟨(AdK g X) ⊗ₜ[k] ⟨πK g v, Submodule.subset_span ⟨g, rfl⟩⟩, by simp [Φ, hcomp g X v]⟩)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- The `K`-finite `𝔤`-submodule of a finite-dimensional compatible `(𝔤, K)`-module. -/
def kFiniteLieSubmodule [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) : LieSubmodule k 𝔤 V :=
  { toSubmodule := πK.kFiniteSubmodule
    lie_mem := fun {X _} hv ↦ lie_mem_kFiniteSubmodule hcomp hv X }

/-- Coercing `kFiniteLieSubmodule` to `Submodule k V` yields `πK.kFiniteSubmodule`. -/
@[simp] theorem toSubmodule_kFiniteLieSubmodule [FiniteDimensional k 𝔤]
    (AdK : Representation k K 𝔤) (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    (kFiniteLieSubmodule AdK πK hcomp).toSubmodule = πK.kFiniteSubmodule := (rfl)

/-- Canonical `K`-representation on `kFiniteLieSubmodule AdK πK hcomp`. -/
def kFiniteRepresentation [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    Representation k K (kFiniteLieSubmodule AdK πK hcomp) :=
  { toFun := fun g ↦ (πK g).restrict fun _ hv ↦ πK.apply_mem_kFiniteSubmodule_of_mem hv g
    map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp)
    map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun x ↦ Subtype.ext <| by
      change πK (g₁ * g₂) x.1 = πK g₁ (πK g₂ x.1); rw [map_mul, mul_apply_eq_comp] }

/-- Evaluation of `LieModule.kFiniteRepresentation` on a `K`-finite vector. -/
@[simp] theorem kFiniteRepresentation_apply [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) (g : K)
    (v : kFiniteLieSubmodule AdK πK hcomp) :
    ((kFiniteRepresentation AdK πK hcomp g v : kFiniteLieSubmodule AdK πK hcomp) : V) =
      πK g v := (rfl)

/-- The canonical `K`-representation on `kFiniteLieSubmodule` is `K`-finite. -/
theorem isKFinite_kFiniteRepresentation [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    IsKFinite (kFiniteRepresentation AdK πK hcomp) :=
  isKFinite_of_surjective
    { toLinearMap :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl },
      isIntertwining' := fun _ ↦ rfl }
    (fun x ↦ ⟨⟨x.1, x.2⟩, rfl⟩) (isKFinite_kFiniteSubrep πK)

/-- The `K`-finite submodule `(kFiniteLieSubmodule, kFiniteRepresentation)` is compatible. -/
theorem isGKCompatible_kFiniteRepresentation [FiniteDimensional k 𝔤] (AdK : Representation k K 𝔤)
    (πK : Representation k K V) (hcomp : IsGKCompatible AdK πK) :
    IsGKCompatible AdK (kFiniteRepresentation AdK πK hcomp) :=
  fun g X ⟨v, _⟩ ↦ Subtype.ext (hcomp g X v)

end GKCompatibility

section InfinitesimalAndAlgCompatibility

section InfinitesimalDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {k : Type u} [NontriviallyNormedField k] [NormedAlgebra ℝ k]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  [LieGroup I (minSmoothness ℝ 3) K] [T2Space K] [BoundarylessManifold I K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- Infinitesimal `(𝔤, K)`-compatibility for a smooth Lie group `K` acting via `πK` and an
`ℝ`-Lie algebra homomorphism `ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤`. -/
def IsInfinitesimalGKCompatible {V : Type v} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V]
    (ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤) (πK : Representation k K V) : Prop :=
  ∀ (X : GroupLieAlgebra I K) (v : V) (φ : Module.Dual k V),
    HasDerivAt (fun t : ℝ ↦ φ (πK (mulInvariantExp (t • X)) v)) (φ ⁅ιK X, v⁆) 0

/-- Functional-derivative characterization of `LieModule.IsInfinitesimalGKCompatible`. -/
@[simp, grind =] theorem isInfinitesimalGKCompatible_iff {V : Type v} [AddCommGroup V]
    [Module k V] [LieRingModule 𝔤 V] (ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤)
    (πK : Representation k K V) : IsInfinitesimalGKCompatible ιK πK ↔
      ∀ (X : GroupLieAlgebra I K) (v : V) (φ : Module.Dual k V),
        HasDerivAt (fun t : ℝ ↦ φ (πK (mulInvariantExp (t • X)) v)) (φ ⁅ιK X, v⁆) 0 := Iff.rfl

/-- Any `K`-invariant subspace of an infinitesimally compatible module is `ιK`-stable. -/
theorem IsInfinitesimalGKCompatible.mem_of_apply_mem {V : Type v} [AddCommGroup V] [Module k V]
    [LieRingModule 𝔤 V] {ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤} {πK : Representation k K V}
    (hinf : IsInfinitesimalGKCompatible ιK πK) {S : Submodule k V}
    (hS : ∀ (g : K) (w : V), w ∈ S → πK g w ∈ S) (X : GroupLieAlgebra I K)
    {v : V} (hv : v ∈ S) : ⁅ιK X, v⁆ ∈ S := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S ⁅ιK X, v⁆).mp fun φ hφ ↦ ?_
  have hz : (fun t : ℝ ↦ φ (πK (mulInvariantExp (t • X)) v)) = fun _ ↦ 0 :=
    funext fun t ↦ (Submodule.mem_dualAnnihilator φ).mp hφ _ (hS _ v hv)
  have hd := hinf X v φ; rw [hz] at hd; exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : k))

/-- On a finite-dim normed space over `k`, infinitesimal compatibility yields strong
`HasDerivAt`. -/
theorem IsInfinitesimalGKCompatible.hasDerivAt_finiteDimensional {V : Type v}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace k V] [IsScalarTower ℝ k V]
    [FiniteDimensional k V] [LieRingModule 𝔤 V] {ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤}
    {πK : Representation k K V} (hinf : IsInfinitesimalGKCompatible ιK πK)
    (X : GroupLieAlgebra I K) (v : V) :
    HasDerivAt (fun t : ℝ ↦ πK (mulInvariantExp (t • X)) v) ⁅ιK X, v⁆ 0 := by
  let b := Module.finBasis k V
  have hs : (fun t : ℝ ↦ πK (mulInvariantExp (t • X)) v) =
      fun t : ℝ ↦ ∑ i, b.coord i (πK (mulInvariantExp (t • X)) v) • b i :=
    funext fun t ↦ (b.sum_repr _).symm
  rw [hs, (b.sum_repr ⁅ιK X, v⁆).symm]
  exact HasDerivAt.fun_sum fun i _ ↦ (hinf X v (b.coord i)).smul_const (b i)

end InfinitesimalDefs

/-- Algebraic `(𝔤, K)`-compatibility for `𝔨 ≤ 𝔤`: `AdK` stabilizes `𝔨`, and every
finite-dim `K`-invariant subspace of `V` is stable under `𝔨`. -/
def IsAlgGKCompatible {k : Type u} {K : Type uK} {𝔤 : Type*} {V : Type v}
    [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K] [AddCommGroup V] [Module k V]
    [LieRingModule 𝔤 V] (𝔨 : LieSubalgebra k 𝔤) (AdK : Representation k K 𝔤)
    (πK : Representation k K V) : Prop :=
  (∀ (g : K) (X : 𝔤), X ∈ 𝔨 → AdK g X ∈ 𝔨) ∧
    (∀ (S : Subrepresentation πK), FiniteDimensional k S.toSubmodule →
      ∀ (X : 𝔤), X ∈ 𝔨 → ∀ v ∈ S.toSubmodule, ⁅X, v⁆ ∈ S.toSubmodule)

/-- Characterization of `LieModule.IsAlgGKCompatible`. -/
@[simp, grind =] theorem isAlgGKCompatible_iff {k : Type u} {K : Type uK} {𝔤 : Type*}
    {V : Type v} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K] [AddCommGroup V] [Module k V]
    [LieRingModule 𝔤 V] (𝔨 : LieSubalgebra k 𝔤) (AdK : Representation k K 𝔤)
    (πK : Representation k K V) : IsAlgGKCompatible 𝔨 AdK πK ↔
      (∀ (g : K) (X : 𝔤), X ∈ 𝔨 → AdK g X ∈ 𝔨) ∧
        (∀ (S : Subrepresentation πK), FiniteDimensional k S.toSubmodule →
          ∀ (X : 𝔤), X ∈ 𝔨 → ∀ v ∈ S.toSubmodule, ⁅X, v⁆ ∈ S.toSubmodule) := Iff.rfl

/-- Infinitesimal compatibility implies algebraic compatibility when `𝔨` is spanned by `ιK`. -/
theorem isAlgGKCompatible_of_isInfinitesimalGKCompatible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {k : Type u} [NontriviallyNormedField k] [NormedAlgebra ℝ k]
    {K : Type uK} [TopologicalSpace K] [ChartedSpace H K] [Group K]
    [LieGroup I (minSmoothness ℝ 3) K] [T2Space K] [BoundarylessManifold I K]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieAlgebra k 𝔤]
    {V : Type v} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
    {𝔨 : LieSubalgebra k 𝔤} {AdK : Representation k K 𝔤}
    {ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤} {πK : Representation k K V}
    (hAd : ∀ (g : K) (X : 𝔤), X ∈ 𝔨 → AdK g X ∈ 𝔨)
    (hspan : (𝔨 : Submodule k 𝔤) ≤ Submodule.span k (Set.range (ιK : GroupLieAlgebra I K → 𝔤)))
    (hinf : IsInfinitesimalGKCompatible ιK πK) : IsAlgGKCompatible 𝔨 AdK πK := by
  refine ⟨hAd, fun S _ X hX v hv ↦ ?_⟩
  let M : Submodule k 𝔤 :=
    { carrier := {Y : 𝔤 | ∀ w ∈ S.toSubmodule, ⁅Y, w⁆ ∈ S.toSubmodule},
      zero_mem' := fun _ _ ↦ by simp,
      add_mem' := fun h₁ h₂ w hw ↦ by
        rw [add_lie]; exact S.toSubmodule.add_mem (h₁ w hw) (h₂ w hw),
      smul_mem' := fun c _ hY w hw ↦ by rw [smul_lie]; exact S.toSubmodule.smul_mem c (hY w hw) }
  have hle : Submodule.span k (Set.range (ιK : GroupLieAlgebra I K → 𝔤)) ≤ M :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨Y, rfl⟩ w hw
      exact hinf.mem_of_apply_mem (fun g _ hu ↦ S.apply_mem_toSubmodule g hu) Y hw
  exact hle (hspan hX) v hv

end InfinitesimalAndAlgCompatibility

/-! ### 1c. Center-Finiteness, Central-Character Decomposition, and Harish-Chandra Modules -/

section CenterFiniteness

open TauCeti.UniversalEnvelopingAlgebra

section BasicCenterFinite

variable (K L M : Type*) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- An `L`-module `M` is **`Z(L)`-finite** if `Z(L)` acts through a finite-dim subalgebra. -/
def IsCenterFinite : Prop := FiniteDimensional K (AlgHom.range ((representation K L M).comp
  (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val))

/-- Range characterization of `LieModule.IsCenterFinite`. -/
@[simp, grind =] theorem isCenterFinite_iff : IsCenterFinite K L M ↔
    FiniteDimensional K (AlgHom.range ((representation K L M).comp
      (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val)) := Iff.rfl

/-- Every finite-dimensional `L`-module over a field `K` is center-finite. -/
theorem isCenterFinite_of_finiteDimensional [FiniteDimensional K M] : IsCenterFinite K L M :=
  Module.Finite.of_injective (AlgHom.range ((representation K L M).comp
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val)).toSubmodule.subtype
    Subtype.val_injective

variable {K L M}

/-- Any module on which every central element of `U(L)` acts by a scalar is center-finite. -/
theorem isCenterFinite_of_centralCharacter
    (h : ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L), ∃ c : K, ∀ m : M,
      representation K L M z.val m = c • m) : IsCenterFinite K L M := by
  have hle : (AlgHom.range ((representation K L M).comp
      (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val)).toSubmodule ≤
      Submodule.span K {(1 : Module.End K M)} := by
    rintro T ⟨z, hz⟩; obtain ⟨c, hc⟩ := h z
    rw [show T = c • (1 : Module.End K M) from hz.symm.trans (LinearMap.ext hc)]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma isCenterFinite_of_lin_ker_le {N W : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule L N] [LieModule K L N] [AddCommGroup W] [Module K W]
    (fM : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₗ[K] W)
    (hM : FiniteDimensional K (LinearMap.range fM))
    (hker : LinearMap.ker fM ≤ LinearMap.ker ((representation K L N).comp
      (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap) :
    IsCenterFinite K L N := by
  let fN := ((representation K L N).comp
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap
  have _ := hM
  have _ : FiniteDimensional K (↥(Subalgebra.center K (UniversalEnvelopingAlgebra K L)) ⧸
      LinearMap.ker fM) := Module.Finite.equiv fM.quotKerEquivRange.symm
  have hr : LinearMap.range fN = LinearMap.range ((LinearMap.ker fM).liftQ fN hker) := by
    ext T; simp only [LinearMap.mem_range]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨Submodule.Quotient.mk z, hz⟩, fun ⟨q, hq⟩ ↦
      let ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ q
      ⟨z, (Submodule.liftQ_apply _ _ _).symm.trans (hz.symm ▸ hq)⟩⟩
  change FiniteDimensional K (LinearMap.range fN); rw [hr]; infer_instance

/-- Center-finiteness passes to any `LieSubmodule K L M`. -/
theorem isCenterFinite_lieSubmodule (h : IsCenterFinite K L M) (N : LieSubmodule K L M) :
    IsCenterFinite K L N :=
  isCenterFinite_of_lin_ker_le (W := Module.End K M) ((representation K L M).comp
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap h fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz ⊢; ext ⟨n, hn⟩
    change (N.incl (representation K L N z.val ⟨n, hn⟩) : M) = 0
    rw [map_representation K L N M N.incl z.val ⟨n, hn⟩]
    simpa using congrArg (fun φ : Module.End K M ↦ φ n) hz

/-- Center-finiteness passes along any surjective `LieModuleHom`. -/
theorem isCenterFinite_of_surjective {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule L N] [LieModule K L N] (f : M →ₗ⁅K,L⁆ N) (hf : Function.Surjective f)
    (h : IsCenterFinite K L M) : IsCenterFinite K L N :=
  isCenterFinite_of_lin_ker_le (W := Module.End K M) ((representation K L M).comp
    (Subalgebra.center K (UniversalEnvelopingAlgebra K L)).val).toLinearMap h fun z hz ↦ by
    rw [LinearMap.mem_ker] at hz ⊢; ext n; obtain ⟨m, rfl⟩ := hf n
    have h0 : representation K L M z.val m = 0 := by
      simpa using congrArg (fun φ : Module.End K M ↦ φ m) hz
    simpa [h0] using (map_representation K L M N f z.val m).symm

/-- Center-finiteness passes to any quotient `LieModule`. -/
theorem isCenterFinite_quotient (h : IsCenterFinite K L M) (N : LieSubmodule K L M) :
    IsCenterFinite K L (M ⧸ N) :=
  isCenterFinite_of_surjective (LieSubmodule.Quotient.mk' N) (Submodule.mkQ_surjective _) h

/-- Center-finiteness is closed under finite products of `L`-modules. -/
theorem isCenterFinite_prod {N : Type*} [AddCommGroup N] [Module K N]
    [LieRingModule L N] [LieModule K L N]
    (hM : IsCenterFinite K L M) (hN : IsCenterFinite K L N) : IsCenterFinite K L (M × N) := by
  let Z := Subalgebra.center K (UniversalEnvelopingAlgebra K L)
  let repM := (representation K L M).comp Z.val; let repN := (representation K L N).comp Z.val
  have _ : FiniteDimensional K repM.range := hM; have _ : FiniteDimensional K repN.range := hN
  let fMN := repM.rangeRestrict.toLinearMap.prod repN.rangeRestrict.toLinearMap
  refine isCenterFinite_of_lin_ker_le fMN
    (Module.Finite.of_injective (LinearMap.range fMN).subtype Subtype.val_injective) fun z hz ↦ ?_
  rw [LinearMap.mem_ker] at hz ⊢; apply LinearMap.ext; rintro ⟨m, n⟩; apply Prod.ext
  · have h1 := map_representation K L (M × N) M (TauCeti.LieModuleHom.fst K L M N) z.val (m, n)
    simp only [TauCeti.LieModuleHom.fst_apply] at h1
    exact h1.trans (congrArg (fun φ : Module.End K M ↦ φ m)
      (congrArg (fun p : repM.range × repN.range ↦ p.1.1) hz))
  · have h2 := map_representation K L (M × N) N (TauCeti.LieModuleHom.snd K L M N) z.val (m, n)
    simp only [TauCeti.LieModuleHom.snd_apply] at h2
    exact h2.trans (congrArg (fun φ : Module.End K N ↦ φ n)
      (congrArg (fun p : repM.range × repN.range ↦ p.2.1) hz))

end BasicCenterFinite

private lemma aeval_lie_of_comm {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (T : M →ₗ⁅K,L⁆ M) (P : Polynomial K) (x : L) (m : M) :
    Polynomial.aeval T.toLinearMap P ⁅x, m⁆ = ⁅x, Polynomial.aeval T.toLinearMap P m⁆ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, lie_add, hp, hq]
  | monomial n a =>
    have hpow : ∀ k (v : M), (T.toLinearMap ^ k) ⁅x, v⁆ = ⁅x, (T.toLinearMap ^ k) v⁆ :=
      fun k ↦ Nat.rec (fun _ ↦ rfl) (fun _ ih v ↦ by
        simp only [pow_succ', mul_apply_eq_comp, ih]; exact T.map_lie x _) k
    rw [Polynomial.aeval_monomial, mul_apply_eq_comp, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, hpow, lie_smul]

private lemma countable_span_uea {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {s : Set L} (hs_cnt : s.Countable) (hs_span : Submodule.span K s = ⊤) :
    ∃ T : Set (UniversalEnvelopingAlgebra K L),
      T.Countable ∧ (1 : UniversalEnvelopingAlgebra K L) ∈ T ∧ Submodule.span K T = ⊤ := by
  let _ : Countable s := hs_cnt.to_subtype
  let f : List s → UniversalEnvelopingAlgebra K L :=
    fun l ↦ (l.map fun x : s ↦ UniversalEnvelopingAlgebra.ι K x.1).prod
  have hsub : (Submonoid.closure (UniversalEnvelopingAlgebra.ι K '' s) :
      Set (UniversalEnvelopingAlgebra K L)) ⊆ Set.range f := fun _ hx ↦
    Submonoid.closure_induction (fun _ ⟨y, hy, h⟩ ↦ ⟨[⟨y, hy⟩], by simpa [f] using h⟩)
      ⟨[], by simp [f]⟩ (fun _ _ _ _ ⟨la, ha⟩ ⟨lb, hb⟩ ↦
        ⟨la ++ lb, by dsimp only [f] at ha hb ⊢; rw [List.map_append, List.prod_append, ha, hb]⟩)
      hx
  have hadj : ∀ u : UniversalEnvelopingAlgebra K L,
      u ∈ Algebra.adjoin K (UniversalEnvelopingAlgebra.ι K '' s) := fun u ↦ by
    induction u using induction_ι with
    | ι x =>
      induction (hs_span ▸ Submodule.mem_top : x ∈ Submodule.span K s) using
        Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c _ _ ha => rw [map_smul]; exact Subalgebra.smul_mem _ ha c
    | algebraMap r => exact algebraMap_mem _ r
    | add _ _ ha hb => exact add_mem ha hb
    | mul _ _ ha hb => exact mul_mem ha hb
  refine ⟨Set.range f, Set.countable_range _, ⟨[], by simp [f]⟩, eq_top_iff.mpr fun u _ ↦ ?_⟩
  have hu : u ∈ (Algebra.adjoin K (UniversalEnvelopingAlgebra.ι K '' s)).toSubmodule := hadj u
  rw [Algebra.adjoin_eq_span] at hu; exact Submodule.span_mono hsub hu

/-- **Schur–Dixmier Lemma**: on an irreducible `L`-module `M` over an uncountable algebraically
closed field `K`, if `L` has a countable `K`-spanning set, then `Z(L)` acts by scalars. -/
theorem isCenterFinite_of_isIrreducible_of_countable {K L M : Type*} [Field K] [IsAlgClosed K]
    [Uncountable K] [LieRing L] [LieAlgebra K L]
    (hs : ∃ s : Set L, s.Countable ∧ Submodule.span K s = ⊤) [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M] :
    IsCenterFinite K L M := by
  classical
  by_cases hsub : Subsingleton M
  · have _ : Finite (Module.End K M) := inferInstance; exact Module.Finite.of_finite
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨s, hs_cnt, hs_span⟩ := hs
  obtain ⟨T_U, hT_cnt, h1T, hT_span⟩ := countable_span_uea (K := K) hs_cnt hs_span
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  have hgen : LieSubmodule.lieSpan K L {m₀} = ⊤ :=
    have _ : Nontrivial (LieSubmodule.lieSpan K L {m₀}) :=
      ⟨⟨⟨m₀, LieSubmodule.subset_lieSpan (by simp)⟩, 0, by simp [hm₀]⟩⟩
    LieSubmodule.eq_top_of_isIrreducible K L M _
  let S_M : Set M := (fun u ↦ representation K L M u m₀) '' T_U
  have hS_span : Submodule.span K S_M = ⊤ := Submodule.eq_top_iff'.mpr fun m ↦ by
    obtain ⟨u, rfl⟩ := exists_representation_apply_eq_of_lieSpan_eq_top hgen m
    induction (hT_span ▸ Submodule.mem_top : u ∈ Submodule.span K T_U) using
      Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
    | smul c _ _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c ha
  have _ : Countable S_M := (hT_cnt.image _).to_subtype
  have _ : Nonempty S_M := ⟨⟨m₀, 1, h1T, by simp⟩⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat S_M
  let W : ℕ → Submodule K M := fun n ↦ Submodule.span K ((fun k : ℕ ↦ (g k : M)) '' {k | k < n})
  have hW_fin : ∀ n, FiniteDimensional K (W n) :=
    fun n ↦ Module.Finite.span_of_finite K ((Set.finite_lt_nat n).image _)
  have hW_top : ⨆ n, W n = ⊤ := eq_top_iff.mpr <| hS_span ▸ Submodule.span_le.mpr fun x hx ↦
    let ⟨k, hk⟩ := hg ⟨x, hx⟩
    Submodule.mem_iSup_of_mem (k + 1)
      (Submodule.subset_span ⟨k, Nat.lt_succ_self k, congrArg Subtype.val hk⟩)
  have hW_cover : ∀ m : M, ∃ n, m ∈ W n := fun m ↦ (Submodule.mem_iSup_of_directed W
    (Monotone.directed_le fun _ _ h ↦ Submodule.span_mono (Set.image_mono fun _ hk ↦
      lt_of_lt_of_le hk h))).mp (hW_top ▸ Submodule.mem_top)
  refine isCenterFinite_of_centralCharacter fun z ↦ ?_
  let T : M →ₗ⁅K,L⁆ M :=
    { toLinearMap := representation K L M z.val,
      map_lie' := fun {x m} ↦ by
        rw [LinearMap.toFun_eq_coe]; exact representation_lie_of_mem_center K L M z.2 x m }
  by_contra! hnot
  have hscalar : ∀ c : K, T - c • LieModuleHom.id ≠ 0 := fun c hc ↦
    let ⟨m, hm⟩ := hnot c; hm (sub_eq_zero.mp (congrArg (fun f : M →ₗ⁅K,L⁆ M ↦ f m) hc))
  let v : K → M := fun c ↦
    Classical.choose ((TauCeti.LieModule.bijective_of_ne_zero (hscalar c)).2 m₀)
  have hv_eq : ∀ c : K, (T.toLinearMap - c • (1 : Module.End K M)) (v c) = m₀ := fun c ↦
    Classical.choose_spec ((TauCeti.LieModule.bijective_of_ne_zero (hscalar c)).2 m₀)
  have ⟨n, hn_inf⟩ : ∃ n : ℕ, ({c : K | v c ∈ W n}).Infinite := by
    by_contra! hfin
    exact not_countable (Set.countable_univ_iff.mp ((Set.countable_iUnion fun n ↦
      (hfin n).countable).mono fun c _ ↦ Set.mem_iUnion.mpr (hW_cover (v c))))
  have _ := hW_fin n
  obtain ⟨F, hFW, hF_card⟩ := hn_inf.exists_subset_card_eq (Module.finrank K (W n) + 1)
  have hdep : ¬ LinearIndependent K (fun c : F ↦ (⟨v c.1, hFW c.2⟩ : W n)) := fun hind ↦ by
    have hle := hind.fintype_card_le_finrank; rw [Fintype.card_coe, hF_card] at hle; omega
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
  obtain ⟨a, ha_sum, c₀, hc₀⟩ := hdep
  let a' : K → K := fun c ↦ if hc : c ∈ F then a ⟨c, hc⟩ else 0
  have ha'_sum : ∑ c ∈ F, a' c • v c = 0 := by
    have hs' : (∑ c : F, a c • (⟨v c.1, hFW c.2⟩ : W n)).1 = 0 := congrArg Subtype.val ha_sum
    simp only [Submodule.coe_sum, SetLike.val_smul] at hs'
    rw [← F.sum_coe_sort (fun c ↦ a' c • v c)]
    exact hs'.symm ▸ Finset.sum_congr rfl fun ⟨c, hc⟩ _ ↦ by simp [a', hc]
  let P : Polynomial K :=
    ∑ c ∈ F, Polynomial.C (a' c) * ∏ c' ∈ F.erase c, (Polynomial.X - Polynomial.C c')
  have hP_eval : P.eval c₀.1 ≠ 0 := by
    have h1 : P.eval c₀.1 = ∑ c ∈ F, a' c * ∏ c' ∈ F.erase c, (c₀.1 - c') := by
      dsimp only [P]; rw [← Polynomial.coe_evalRingHom, map_sum]; simp [Polynomial.eval_prod]
    rw [h1, Finset.sum_eq_single c₀.1 (fun c _ hcc ↦ mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hcc, c₀.2⟩) (sub_self c₀.1)))
      fun h ↦ (h c₀.2).elim]
    simp only [a', c₀.2, ↓reduceDIte, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_erase, sub_eq_zero]
    rintro (h0 | ⟨c', hc', rfl⟩) <;> [exact hc₀ h0; exact hc'.1 rfl]
  have hP_ne : P ≠ 0 := fun h0 ↦ hP_eval (by simp [h0])
  have hPm₀ : Polynomial.aeval T.toLinearMap P m₀ = 0 := by
    let Qpoly : Polynomial K := ∏ c' ∈ F, (Polynomial.X - Polynomial.C c')
    calc Polynomial.aeval T.toLinearMap P m₀ = ∑ c ∈ F, Polynomial.aeval T.toLinearMap
            (Polynomial.C (a' c) * ∏ c' ∈ F.erase c, (Polynomial.X - Polynomial.C c'))
            (Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C c) (v c)) := by
          simp only [P, map_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [show Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C c) (v c) = m₀ by
            simpa [Module.algebraMap_end_apply] using hv_eq c]
      _ = ∑ c ∈ F, Polynomial.aeval T.toLinearMap (Polynomial.C (a' c) * Qpoly) (v c) :=
          Finset.sum_congr rfl fun c hc ↦ by
            rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, Finset.prod_erase_mul F _ hc]
      _ = Polynomial.aeval T.toLinearMap Qpoly (∑ c ∈ F, a' c • v c) := by
          simp only [map_mul, Polynomial.aeval_C, mul_apply_eq_comp,
            Module.algebraMap_end_apply, map_sum, map_smul]
      _ = 0 := by rw [ha'_sum, map_zero]
  let Q : M →ₗ⁅K,L⁆ M :=
    { toLinearMap := Polynomial.aeval T.toLinearMap P,
      map_lie' := fun {x m} ↦ by rw [LinearMap.toFun_eq_coe]; exact aeval_lie_of_comm T P x m }
  have hQ0 : Q = 0 := by_contra fun hne ↦
    hm₀ ((TauCeti.LieModule.bijective_of_ne_zero hne).1 (by simpa [Q] using hPm₀))
  obtain ⟨rs, hrs⟩ := Quotient.exists_rep P.roots
  have hfac : P = Polynomial.C P.leadingCoeff *
      (rs.map fun r : K ↦ Polynomial.X - Polynomial.C r).prod := by
    have hs := (IsAlgClosed.splits P).eq_prod_roots
    rwa [← show (rs : Multiset K) = P.roots from hrs, Multiset.map_coe, Multiset.prod_coe] at hs
  have hprod0 : (rs.map fun r : K ↦ T.toLinearMap - r • (1 : Module.End K M)).prod = 0 := by
    have hmap : rs.map (fun r : K ↦
        Polynomial.aeval T.toLinearMap (Polynomial.X - Polynomial.C r)) =
        rs.map fun r : K ↦ T.toLinearMap - r • (1 : Module.End K M) :=
      List.map_congr_left fun r _ ↦ by ext; simp [Module.algebraMap_end_apply]
    have hev : Polynomial.aeval T.toLinearMap P =
        P.leadingCoeff • (rs.map fun r : K ↦ T.toLinearMap - r • (1 : Module.End K M)).prod := by
      conv_lhs => rw [hfac]
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, map_list_prod, List.map_map, Function.comp_def, hmap]
    rw [show Polynomial.aeval T.toLinearMap P = 0 from
      congrArg LieModuleHom.toLinearMap hQ0] at hev
    exact (smul_eq_zero.mp hev.symm).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hP_ne)
  have hbij : Function.Bijective
      ((rs.map fun r : K ↦ T.toLinearMap - r • (1 : Module.End K M)).prod) :=
    List.rec (by simpa using Function.bijective_id) (fun r rs ih ↦ by
      rw [List.map_cons, List.prod_cons]
      exact (TauCeti.LieModule.bijective_of_ne_zero (hscalar r)).comp ih) rs
  rw [hprod0] at hbij; exact hm₀ (hbij.1 (by simp))

/-- **Dixmier's Lemma over `ℂ`**: every irreducible module over a finite-dim complex Lie algebra
is center-finite. -/
theorem isCenterFinite_of_isIrreducible {L M : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
    [LieModule ℂ L M] [LieModule.IsIrreducible ℂ L M] : IsCenterFinite ℂ L M :=
  have _ : Uncountable ℂ := Function.Injective.uncountable Complex.ofReal_injective
  let b := Module.finBasis ℂ L
  isCenterFinite_of_isIrreducible_of_countable
    ⟨Set.range b, (Set.finite_range b).countable, b.span_eq⟩

/-- The generalized central-character eigenspace of `M` for `χ : Z(L) →ₐ[K] K`. -/
def genCenterCharEigenspace (K L M : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) :
    LieSubmodule K L M where
  carrier := {m : M | ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
    ∃ k : ℕ, ((representation K L M z.val - χ z • (1 : Module.End K M)) ^ k) m = 0}
  zero_mem' _ := ⟨1, by simp⟩
  add_mem' {m₁ m₂} h₁ h₂ z := by
    obtain ⟨k₁, hk₁⟩ := h₁ z; obtain ⟨k₂, hk₂⟩ := h₂ z; refine ⟨k₁ + k₂, ?_⟩
    rw [map_add, pow_add, mul_apply_eq_comp, mul_apply_eq_comp, hk₂, map_zero, add_zero,
      ← mul_apply_eq_comp, ← pow_add, add_comm k₁ k₂, pow_add, mul_apply_eq_comp, hk₁, map_zero]
  smul_mem' c {m} hm z := let ⟨k, hk⟩ := hm z; ⟨k, by simp [map_smul, hk]⟩
  lie_mem {x m} hm z := by
    obtain ⟨k, hk⟩ := hm z; refine ⟨k, ?_⟩
    set T := representation K L M z.val - χ z • (1 : Module.End K M)
    have hcomm : ∀ (n : ℕ) (v : M), (T ^ n) ⁅x, v⁆ = ⁅x, (T ^ n) v⁆ := fun n ↦
      Nat.rec (fun _ ↦ rfl) (fun _ ih v ↦ by
        rw [pow_succ', mul_apply_eq_comp, ih]
        simp [T, representation_lie_of_mem_center K L M z.2]) n
    rw [hcomm k m, hk, lie_zero]

/-- Membership in `LieModule.genCenterCharEigenspace`. -/
@[simp, grind =]
theorem mem_genCenterCharEigenspace {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (χ : Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K) {m : M} :
    m ∈ genCenterCharEigenspace K L M χ ↔
      ∀ z : Subalgebra.center K (UniversalEnvelopingAlgebra K L),
        ∃ k : ℕ, ((representation K L M z.val - χ z • (1 : Module.End K M)) ^ k) m = 0 := Iff.rfl

private def restrictAlgHom {K W A : Type*} [CommRing K] [AddCommGroup W] [Module K W]
    [Ring A] [Algebra K A] (f : A →ₐ[K] Module.End K W) (S : Submodule K W)
    (hS : ∀ a (w : W), w ∈ S → f a w ∈ S) : A →ₐ[K] Module.End K S :=
  { toFun := fun a ↦ (f a).restrict (hS a), map_one' := by ext; simp
    map_mul' := fun _ _ ↦ by ext; simp [mul_apply_eq_comp]
    map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp
    commutes' := fun _ ↦ by ext; simp [Module.algebraMap_end_apply] }

private lemma exists_common_null_of_comm_nilpotent {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [Nontrivial W] : ∀ {r : ℕ} (S : Fin r → Module.End K W),
      (Pairwise fun i j ↦ Commute (S i) (S j)) →
      (∀ i (w : W), ∃ k : ℕ, ((S i) ^ k) w = 0) → ∃ v : W, v ≠ 0 ∧ ∀ i, S i v = 0
  | 0, _, _, _ => let ⟨v, hv⟩ := exists_ne (0 : W); ⟨v, hv, fun i ↦ Fin.elim0 i⟩
  | r + 1, S, hcomm, hnil => by
    obtain ⟨u, hu0, hu⟩ := exists_common_null_of_comm_nilpotent (fun i : Fin r ↦ S i.castSucc)
      (fun i j hij ↦ hcomm ((Fin.castSucc_injective r).ne hij)) fun i w ↦ hnil i.castSucc w
    classical
    have hp := hnil (Fin.last r) u
    have hm : ((S (Fin.last r)) ^ Nat.find hp) u = 0 := Nat.find_spec hp
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hp) fun h0 ↦
      hu0 (by rw [h0, pow_zero, one_apply_eq_self] at hm; exact hm)
    refine ⟨((S (Fin.last r)) ^ k) u, Nat.find_min hp (by omega), Fin.lastCases ?_ fun j ↦ ?_⟩
    · rw [← mul_apply_eq_comp, ← pow_succ', ← Nat.succ_eq_add_one, ← hk]; exact hm
    · rw [← mul_apply_eq_comp, ((hcomm (Fin.castSucc_lt_last j).ne).pow_right k).eq,
        mul_apply_eq_comp, hu j, map_zero]

/-- **Primary central-character decomposition**: every center-finite `L`-module over an
algebraically closed field `K` is spanned by its generalized `Z(L)`-eigenspaces. -/
theorem iSup_genCenterEigenspace_eq_top_of_isCenterFinite {K L M : Type*} [Field K]
    [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M] [LieRingModule L M]
    [LieModule K L M] (hfin : IsCenterFinite K L M) :
    ⨆ χ : (Subalgebra.center K (UniversalEnvelopingAlgebra K L) →ₐ[K] K),
      genCenterCharEigenspace K L M χ = ⊤ := by
  classical
  rw [eq_top_iff]; intro m _
  let Z := Subalgebra.center K (UniversalEnvelopingAlgebra K L)
  let repZ : Z →ₐ[K] Module.End K M := (representation K L M).comp Z.val
  let A : Subalgebra K (Module.End K M) := repZ.range; have _ : FiniteDimensional K A := hfin
  let W : Submodule K M := Submodule.map (LinearMap.applyₗ m) (Subalgebra.toSubmodule A)
  have hmW : m ∈ W := ⟨(1 : Module.End K M), A.one_mem, by simp⟩
  have _ : FiniteDimensional K W := inferInstance
  let resA : A →ₐ[K] Module.End K W := restrictAlgHom A.val W <| by
    rintro a _ ⟨b, hb, rfl⟩; exact ⟨a.1 * b, A.mul_mem a.2 hb, rfl⟩
  have hA_comm : ∀ a₁ a₂ : A, a₁ * a₂ = a₂ * a₁ := by
    rintro ⟨_, z₁, rfl⟩ ⟨_, z₂, rfl⟩; exact Subtype.ext (by simp [← map_mul, mul_comm z₁ z₂])
  let b := Module.finBasis K A; let r := Module.finrank K A
  let T : Fin r → Module.End K W := fun i ↦ resA (b i)
  have hT_comm : Pairwise fun i j ↦ Commute (T i) (T j) := fun i j _ ↦ by
    change resA (b i) * resA (b j) = resA (b j) * resA (b i)
    rw [← map_mul resA, ← map_mul resA, hA_comm]
  have hdecomp :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      T hT_comm fun i ↦ Module.End.iSup_maxGenEigenspace_eq_top (T i)
  let G := ⨆ χ : (Z →ₐ[K] K), genCenterCharEigenspace K L M χ
  have hW_le : ∀ c : Fin r → K,
      (⨅ i : Fin r, (T i).maxGenEigenspace (c i)).map W.subtype ≤ G.toSubmodule := by
    intro c; let Wc := ⨅ i : Fin r, (T i).maxGenEigenspace (c i)
    by_cases hbot : Wc = ⊥; · simp [Wc, hbot]
    have _ : Nontrivial Wc := Submodule.nontrivial_iff_ne_bot.mpr hbot
    let resWc : A →ₐ[K] Module.End K Wc := restrictAlgHom resA Wc fun a w hw ↦ by
      simp only [Wc, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace] at hw ⊢
      intro i; obtain ⟨k, hk⟩ := hw i; refine ⟨k, ?_⟩
      have hTa : Commute (T i) (resA a) := by
        change resA (b i) * resA a = resA a * resA (b i)
        rw [← map_mul resA, ← map_mul resA, hA_comm]
      simpa [Algebra.algebraMap_eq_smul_one, mul_apply_eq_comp, hk] using
        congrArg (fun f : Module.End K W ↦ f w)
          ((hTa.sub_left (Algebra.commute_algebraMap_left (c i) (resA a))).pow_left k).eq
    have hresWc_pow : ∀ (x : A) (k : ℕ) (w : Wc), ((resWc x ^ k) w).1 = (resA x ^ k) w.1 :=
      fun x k ↦ Nat.rec (fun _ ↦ rfl) (fun _ ih w ↦ by
        simp only [pow_succ', mul_apply_eq_comp]; exact congrArg (resA x) (ih w)) k
    let S : Fin r → Module.End K Wc := fun i ↦ resWc (b i - algebraMap K A (c i))
    have hS_comm : ∀ i j, Commute (S i) (S j) := fun i j ↦ by
      change resWc _ * resWc _ = resWc _ * resWc _; rw [← map_mul resWc, ← map_mul resWc, hA_comm]
    have hS_nil : ∀ i (w : Wc), ∃ k : ℕ, ((S i) ^ k) w = 0 := fun i w ↦ by
      obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace (T i) (c i) w.1).mp
        ((Submodule.mem_iInf _).mp w.2 i)
      refine ⟨k, Subtype.ext ?_⟩; rw [hresWc_pow]
      simpa [T, map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] using hk
    have hS_isNilp : ∀ i, _root_.IsNilpotent (S i) := fun i ↦ by
      let bWc := Module.finBasis K Wc
      let K_i : Fin (Module.finrank K Wc) → ℕ := fun j ↦ Classical.choose (hS_nil i (bWc j))
      refine ⟨Finset.univ.sup K_i, LinearMap.ext fun w ↦ ?_⟩
      rw [← bWc.sum_repr w, map_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [map_smul]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := K_i) (Finset.mem_univ j))
      rw [hd, add_comm, pow_add, mul_apply_eq_comp,
        Classical.choose_spec (hS_nil i (bWc j)), map_zero, smul_zero]
    obtain ⟨w₀, hw₀_ne, hw₀⟩ :=
      exists_common_null_of_comm_nilpotent S (fun i j _ ↦ hS_comm i j) hS_nil
    let ψ_lin : A →ₗ[K] K := ∑ i : Fin r, c i • b.coord i
    have hres_w₀ : ∀ a : A, resWc a w₀ = ψ_lin a • w₀ := fun a ↦ by
      conv_lhs => rw [← b.sum_repr a]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        ψ_lin, smul_eq_mul, Finset.sum_smul, b.coord_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : resWc (b i) w₀ = c i • w₀ := sub_eq_zero.mp <| by
        simpa [S, map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one] using hw₀ i
      rw [hi, smul_smul, mul_comm ((b.repr a) i) (c i)]
    let ψ : A →ₐ[K] K :=
      { toFun := ψ_lin, map_zero' := map_zero ψ_lin, map_add' := map_add ψ_lin,
        map_one' := smul_left_injective K hw₀_ne (by simpa using (hres_w₀ 1).symm),
        map_mul' := fun a₁ a₂ ↦ smul_left_injective K hw₀_ne <| by
          calc ψ_lin (a₁ * a₂) • w₀ = resWc (a₁ * a₂) w₀ := (hres_w₀ _).symm
            _ = resWc a₁ (resWc a₂ w₀) := by rw [map_mul, mul_apply_eq_comp]
            _ = (ψ_lin a₁ * ψ_lin a₂) • w₀ := by
              rw [hres_w₀ a₂, map_smul, hres_w₀ a₁, smul_smul, mul_comm],
        commutes' := fun s ↦ by
          have h1 : ψ_lin 1 = 1 := smul_left_injective K hw₀_ne (by simpa using (hres_w₀ 1).symm)
          rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]; rfl }
    let χ : Z →ₐ[K] K := ψ.comp repZ.rangeRestrict
    rintro m' ⟨w, hw, rfl⟩; change W.subtype w ∈ G
    refine LieSubmodule.mem_iSup_of_mem χ fun z ↦ ?_
    let a : A := repZ.rangeRestrict z
    have hdecomp_a : a - algebraMap K A (ψ a) =
        ∑ i : Fin r, b.coord i a • (b i - algebraMap K A (c i)) := by
      have hψ_sum : ψ a = ∑ i : Fin r, b.coord i a * c i := by simp [ψ, ψ_lin, mul_comm]
      rw [hψ_sum, map_sum]; conv_lhs => rw [← b.sum_repr a]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
    have hnil_all : _root_.IsNilpotent (resWc (a - algebraMap K A (ψ a))) := by
      rw [hdecomp_a, map_sum]; simp only [map_smul]
      have hnil_s : ∀ s : Finset (Fin r),
          _root_.IsNilpotent (∑ i ∈ s, b.coord i a • S i) := fun s ↦
        Finset.induction_on s ⟨1, by simp⟩ fun i s hi ih ↦ by
          rw [Finset.sum_insert hi]
          exact (Commute.sum_left s (fun j ↦ b.coord j a • S j) (b.coord i a • S i) fun j _ ↦
            ((hS_comm j i).smul_left _).smul_right _).symm.isNilpotent_add
            (let ⟨k, hk⟩ := hS_isNilp i; ⟨k, by rw [smul_pow, hk, smul_zero]⟩) ih
      exact hnil_s Finset.univ
    obtain ⟨k, hk⟩ := hnil_all; refine ⟨k, ?_⟩
    have hpow : ∀ n, ((repZ z - χ z • (1 : Module.End K M)) ^ n) (W.subtype w) =
        ((resWc (a - algebraMap K A (ψ a)) ^ n) ⟨w, hw⟩).1.1 := fun n ↦
      Nat.rec rfl (fun n ih ↦ by
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_apply_eq_comp]; rfl) n
    change ((repZ z - χ z • (1 : Module.End K M)) ^ k) (W.subtype w) = 0; rw [hpow k, hk]; rfl
  have hm_map : m ∈ Submodule.map W.subtype
      (⨆ c : Fin r → K, (⨅ i : Fin r, (T i).maxGenEigenspace (c i))) :=
    ⟨⟨m, hmW⟩, hdecomp ▸ Submodule.mem_top, rfl⟩
  rw [Submodule.map_iSup] at hm_map; exact (iSup_le hW_le) hm_map

end CenterFiniteness

section HarishChandraDefs

section AlgHarishChandra

variable {k : Type u} {K : Type uK} {𝔤 : Type*} {V : Type v}
  [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- A **Harish-Chandra `(𝔤, K)`-module** is `(𝔤, K)`-compatible, `K`-admissible, center-finite. -/
def IsHarishChandraModule (AdK : Representation k K 𝔤) (πK : Representation k K V) : Prop :=
  IsGKCompatible AdK πK ∧ IsKAdmissible πK ∧ IsCenterFinite k 𝔤 V

/-- Characterization of `LieModule.IsHarishChandraModule`. -/
@[grind =] theorem isHarishChandraModule_iff (AdK : Representation k K 𝔤)
    (πK : Representation k K V) : IsHarishChandraModule AdK πK ↔
      IsGKCompatible AdK πK ∧ IsKAdmissible πK ∧ IsCenterFinite k 𝔤 V := Iff.rfl

/-- An **algebraic Harish-Chandra `(𝔤, K)`-module** relative to `𝔨 ≤ 𝔤` adds
`IsAlgGKCompatible 𝔨 AdK πK`. -/
def IsAlgHarishChandraModule (𝔨 : LieSubalgebra k 𝔤) (AdK : Representation k K 𝔤)
    (πK : Representation k K V) : Prop :=
  IsHarishChandraModule AdK πK ∧ IsAlgGKCompatible 𝔨 AdK πK

/-- Characterization of `LieModule.IsAlgHarishChandraModule`. -/
@[grind =] theorem isAlgHarishChandraModule_iff (𝔨 : LieSubalgebra k 𝔤)
    (AdK : Representation k K 𝔤) (πK : Representation k K V) :
    IsAlgHarishChandraModule 𝔨 AdK πK ↔
      IsHarishChandraModule AdK πK ∧ IsAlgGKCompatible 𝔨 AdK πK := Iff.rfl

end AlgHarishChandra

section InfinitesimalHarishChandra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {k : Type u} [NontriviallyNormedField k] [NormedAlgebra ℝ k]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace H K] [Group K]
  [LieGroup I (minSmoothness ℝ 3) K] [T2Space K] [BoundarylessManifold I K]
  {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [LieAlgebra k 𝔤]
  {V : Type v} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

/-- An **infinitesimal Harish-Chandra `(𝔤, K)`-module** adds infinitesimal compatibility. -/
def IsInfinitesimalHarishChandraModule (AdK : Representation k K 𝔤)
    (ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤) (πK : Representation k K V) : Prop :=
  IsHarishChandraModule AdK πK ∧ IsInfinitesimalGKCompatible ιK πK

/-- Characterization of `LieModule.IsInfinitesimalHarishChandraModule`. -/
@[grind =] theorem isInfinitesimalHarishChandraModule_iff (AdK : Representation k K 𝔤)
    (ιK : GroupLieAlgebra I K →ₗ⁅ℝ⁆ 𝔤) (πK : Representation k K V) :
    IsInfinitesimalHarishChandraModule AdK ιK πK ↔
      IsHarishChandraModule AdK πK ∧ IsInfinitesimalGKCompatible ιK πK := Iff.rfl

end InfinitesimalHarishChandra

end HarishChandraDefs

section SlTwoCircleAdWitness

open LieAlgebra TauCeti

private noncomputable def slTwoCircleDiag (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(z : ℂ), (z : ℂ)⁻¹]

private lemma slTwoCircleDiag_one : slTwoCircleDiag 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slTwoCircleDiag]

private lemma slTwoCircleDiag_mul (z w : Circle) :
    slTwoCircleDiag (z * w) = slTwoCircleDiag z * slTwoCircleDiag w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [slTwoCircleDiag, mul_inv_rev, mul_comm]

private lemma slTwoCircleDiag_mul_inv (z : Circle) :
    slTwoCircleDiag z * slTwoCircleDiag z⁻¹ = 1 := by
  rw [← slTwoCircleDiag_mul, mul_inv_cancel, slTwoCircleDiag_one]

private lemma slTwoCircleDiag_inv_mul (z : Circle) :
    slTwoCircleDiag z⁻¹ * slTwoCircleDiag z = 1 := by
  rw [← slTwoCircleDiag_mul, inv_mul_cancel, slTwoCircleDiag_one]

/-- Adjoint conjugation action of `Circle` (`SO(2)`) on `sl₂(ℂ)` via `diag(z, z⁻¹)`. -/
noncomputable def slTwoCircleAd : Representation ℂ Circle (SpecialLinear.sl (Fin 2) ℂ) where
  toFun z :=
    { toFun := fun X ↦ ⟨slTwoCircleDiag z * X.1 * slTwoCircleDiag z⁻¹, by
        change Matrix.trace (slTwoCircleDiag z * X.1 * slTwoCircleDiag z⁻¹) = 0
        simp only [Matrix.trace_fin_two, slTwoCircleDiag, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero, zero_add,
          val_one_one_eq_neg_val_zero_zero, Circle.coe_inv]
        field_simp [Circle.coe_ne_zero z]; ring⟩,
      map_add' := fun _ _ ↦ Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul]),
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext (by simp [slTwoCircleDiag_one])
  map_mul' z₁ z₂ := LinearMap.ext fun X ↦ Subtype.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, mul_inv_rev,
      slTwoCircleDiag_mul]
    noncomm_ring

/-- Matrix formula for the `Circle`-action `LieModule.slTwoCircleAd`. -/
@[simp] theorem slTwoCircleAd_apply (z : Circle) (X : SpecialLinear.sl (Fin 2) ℂ) :
    ((slTwoCircleAd z X : SpecialLinear.sl (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![(z : ℂ), (z : ℂ)⁻¹] * X.1 *
        Matrix.diagonal ![(z : ℂ)⁻¹, (z : ℂ)] := by
  simp [slTwoCircleAd, slTwoCircleDiag, Circle.coe_inv]

/-- The `Circle`-action `slTwoCircleAd` acts by Lie algebra automorphisms on `sl₂(ℂ)`. -/
theorem slTwoCircleAd_lie (z : Circle) (X Y : SpecialLinear.sl (Fin 2) ℂ) :
    slTwoCircleAd z ⁅X, Y⁆ = ⁅slTwoCircleAd z X, slTwoCircleAd z Y⁆ := Subtype.ext <| by
  simp only [SpecialLinear.sl_bracket]
  change slTwoCircleDiag z * (X.1 * Y.1 - Y.1 * X.1) * slTwoCircleDiag z⁻¹ =
    (slTwoCircleDiag z * X.1 * slTwoCircleDiag z⁻¹) *
      (slTwoCircleDiag z * Y.1 * slTwoCircleDiag z⁻¹) -
    (slTwoCircleDiag z * Y.1 * slTwoCircleDiag z⁻¹) *
      (slTwoCircleDiag z * X.1 * slTwoCircleDiag z⁻¹)
  calc slTwoCircleDiag z * (X.1 * Y.1 - Y.1 * X.1) * slTwoCircleDiag z⁻¹
      = slTwoCircleDiag z * X.1 * 1 * Y.1 * slTwoCircleDiag z⁻¹ -
        slTwoCircleDiag z * Y.1 * 1 * X.1 * slTwoCircleDiag z⁻¹ := by noncomm_ring
    _ = _ := by rw [← slTwoCircleDiag_inv_mul z]; noncomm_ring

/-- The adjoint representation `slTwoCircleAd` of `Circle` on `sl₂(ℂ)` is
`(𝔤, K)`-compatible. -/
theorem slTwoCircleAd_isGKCompatible : IsGKCompatible slTwoCircleAd slTwoCircleAd :=
  (isGKCompatible_iff slTwoCircleAd slTwoCircleAd).mpr slTwoCircleAd_lie

/-- The adjoint representation of `(sl₂(ℂ), SO(2))` on `sl₂(ℂ)` is a finite-dimensional
Harish-Chandra module. -/
theorem slTwoCircleAd_isHarishChandraModule :
    IsHarishChandraModule slTwoCircleAd slTwoCircleAd :=
  (isHarishChandraModule_iff slTwoCircleAd slTwoCircleAd).mpr
    ⟨slTwoCircleAd_isGKCompatible, isKAdmissible_of_finiteDimensional _,
      isCenterFinite_of_finiteDimensional ℂ _ _⟩

end SlTwoCircleAdWitness

end LieModule

