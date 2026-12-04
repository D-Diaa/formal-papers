module

public import PaperLib.AlgebraicTopology.PoincareDuality.ProjectiveHomotopy
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Factoring-Through-Free Ideals and Stable Endomorphism Rings

This module develops the domain-agnostic theory of morphisms factoring through free or projective
modules, the two-sided factoring ideal in `Module.End R M`, the stable endomorphism ring
$\underline{\mathrm{End}}_R(M)$, and the contraction-algebra quotient presentation:

1. **Free and projective factorization (`LinearMap.FactorsThroughFree`)**: building on
   `PaperLib.LinearMap.FactorsThroughProjective` from
   `PaperLib.AlgebraicTopology.PoincareDuality.ProjectiveHomotopy`, we define
   `LinearMap.FactorsThroughFree`, prove its unconditional equivalence with
   `PaperLib.LinearMap.FactorsThroughProjective`, establish finite-free factorization through
   `Fin n → R` under `[Module.Finite R M]` (or `[Module.Finite R N]`), bridge to `TauCeti`'s
   `ExactStructure.projectiveStableIdeal` on `ModuleCat.{v} R`, and package the factoring submodule
   `LinearMap.freeFactoringSubmodule` (over a commutative ring) and additive subgroup
   `LinearMap.freeFactoringAddSubgroup` (over any ring).
2. **Factoring endomorphism ideal and stable endomorphism ring (`Module.End.freeFactoringIdeal`,
   `Module.StableEnd`)**: we define the two-sided ideal `Module.End.freeFactoringIdeal R M` of
   `Module.End R M` and the quotient ring `Module.StableEnd R M` (with `Ring` and `Algebra k`
   structures), its universal property (`Module.stableEndMk`, `Module.stableEndLift`,
   `Module.stableEndMkₐ`, `Module.stableEndLiftₐ`), the projectivity vanishing criterion
   `Module.subsingleton_stableEnd_iff_projective`, invariance under linear equivalences
   (`Module.stableEndRingEquivOfLinearEquiv`, `Module.stableEndAlgEquivOfLinearEquiv`),
   invariance under projective direct summands (`Module.stableEndRingEquivProdProjective`,
   `Module.stableEndAlgEquivProdProjective`), and the exact ring isomorphism with endomorphisms in
   `TauCeti`'s projective stable category of `ModuleCat.{v} R`
   (`Module.stableEndRingEquivProjectiveStableEnd`).
3. **Contraction-algebra presentation (`Module.stableEndRingEquivQuotSpanIdempotent`,
   `Module.stableEndAlgEquivQuotSpanIdempotent`)**: for the projection idempotent
   `e = Module.End.projLeftIdempotent R M` on `R × M`, we prove unconditionally that
   `TwoSidedIdeal.span {e}` consists precisely of endomorphisms factoring through `Fin n → R`,
   deduce `TwoSidedIdeal.span {e} = Module.End.freeFactoringIdeal R (R × M)` under
   `[Module.Finite R M]`, and construct the contraction-algebra ring and `k`-algebra equivalences
   $\underline{\mathrm{End}}_R(M) \cong \mathrm{End}_R(R \times M) / \langle e \rangle$.
4. **Nontrivial and sharpness witnesses**: over `ℤ`, `ZMod 2` has zero factoring ideal and
   `Module.StableEnd ℤ (ZMod 2) ≃+* ZMod 2`, while `ℤ × ZMod 2` has factoring ideal strictly
   between `⊥` and `⊤` with `Module.StableEnd ℤ (ℤ × ZMod 2) ≃+* ZMod 2`; over any ring `R`,
   `Module.StableEnd R R` is subsingleton (with `freeFactoringIdeal R R = ⊤ ≠ ⊥` when
   `[Nontrivial R]`).

## Main declarations

- `LinearMap.FactorsThroughFree`, `LinearMap.factorsThroughFree_iff_factorsThroughProjective`,
  `LinearMap.factorsThroughFree_iff_exists_fin`,
  `LinearMap.factorsThroughFree_iff_mem_projectiveStableIdeal`,
  `LinearMap.freeFactoringAddSubgroup`, `LinearMap.freeFactoringSubmodule`
- `Module.End.freeFactoringIdeal`, `Module.End.mem_freeFactoringIdeal`,
  `Module.End.freeFactoringIdeal_eq_top_iff`
- `Module.StableEnd`, `Module.stableEndMk`, `Module.stableEndLift`, `Module.stableEndMkₐ`,
  `Module.stableEndLiftₐ`, `Module.subsingleton_stableEnd_iff_projective`,
  `Module.stableEndRingEquivOfLinearEquiv`, `Module.stableEndAlgEquivOfLinearEquiv`,
  `Module.stableEndRingEquivProdProjective`, `Module.stableEndAlgEquivProdProjective`,
  `Module.stableEndRingEquivProjectiveStableEnd`
- `Module.End.projLeftIdempotent`, `Module.End.mem_span_projLeftIdempotent_iff`,
  `Module.End.span_projLeftIdempotent_eq_freeFactoringIdeal`,
  `Module.stableEndRingEquivQuotSpanIdempotent`, `Module.stableEndAlgEquivQuotSpanIdempotent`
- `Module.freeFactoringIdeal_int_zmod_two`, `Module.stableEndIntZModTwoRingEquiv`,
  `Module.bot_lt_freeFactoringIdeal_int_prod_zmod_two_lt_top`,
  `Module.stableEndIntProdZModTwoRingEquiv`, `Module.subsingleton_stableEnd_self`
-/

@[expose] public section

open CategoryTheory TauCeti

/-! ### Free factorization of linear maps -/

namespace LinearMap

section FreeFactoring

universe u v w x z

variable {R : Type u} [Ring R]
  {L : Type x} [AddCommGroup L] [Module R L]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {K : Type z} [AddCommGroup K] [Module R K]

/-- A left `R`-linear map `f : M →ₗ[R] N` factors through a free `R`-module if `f = h ∘ₗ g` for
some index type `ι : Type w` and `R`-linear maps `g : M →ₗ[R] (ι →₀ R)` and
`h : (ι →₀ R) →ₗ[R] N`. -/
def FactorsThroughFree (f : M →ₗ[R] N) : Prop :=
  ∃ (ι : Type w) (g : M →ₗ[R] (ι →₀ R)) (h : (ι →₀ R) →ₗ[R] N), h.comp g = f

/-- Definitional unfolding of `LinearMap.FactorsThroughFree`. -/
theorem factorsThroughFree_def (f : M →ₗ[R] N) :
    f.FactorsThroughFree ↔
      ∃ (ι : Type w) (g : M →ₗ[R] (ι →₀ R)) (h : (ι →₀ R) →ₗ[R] N), h.comp g = f :=
  Iff.rfl

/-- A linear map factors through a free `R`-module if and only if it factors through a projective
`R`-module. -/
theorem factorsThroughFree_iff_factorsThroughProjective (f : M →ₗ[R] N) :
    f.FactorsThroughFree ↔ PaperLib.LinearMap.FactorsThroughProjective f := by
  constructor
  · rintro ⟨ι, g, h, rfl⟩
    have : Module.Projective R (ι →₀ R) := Module.Projective.of_basis Finsupp.basisSingleOne
    exact PaperLib.LinearMap.FactorsThroughProjective.of_comp g h
  · intro hf
    obtain ⟨P, _, _, _, g, h, rfl⟩ := (PaperLib.LinearMap.factorsThroughProjective_def f).mp hf
    let π : (N →₀ R) →ₗ[R] N := Finsupp.linearCombination R (_root_.id : N → N)
    obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property π h
      (Finsupp.linearCombination_surjective R Function.surjective_id)
    exact ⟨N, ℓ.comp g, π, by rw [← LinearMap.comp_assoc, hℓ]⟩

/-- Any composite through a free `R`-module `ι →₀ R` (in any universe) satisfies
`LinearMap.FactorsThroughFree`. -/
theorem FactorsThroughFree.of_comp {ι : Type*} (g : M →ₗ[R] (ι →₀ R)) (h : (ι →₀ R) →ₗ[R] N) :
    (h.comp g).FactorsThroughFree := by
  have : Module.Projective R (ι →₀ R) := Module.Projective.of_basis Finsupp.basisSingleOne
  exact (factorsThroughFree_iff_factorsThroughProjective _).mpr
    (PaperLib.LinearMap.FactorsThroughProjective.of_comp g h)

/-- Any composite through a free `R`-module `F` (in any universe) satisfies
`LinearMap.FactorsThroughFree`. -/
theorem FactorsThroughFree.of_free {F : Type*} [AddCommGroup F] [Module R F] [Module.Free R F]
    (g : M →ₗ[R] F) (h : F →ₗ[R] N) : (h.comp g).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective _).mpr
    (PaperLib.LinearMap.FactorsThroughProjective.of_comp g h)

/-- The zero linear map factors through a free module. -/
@[simp]
theorem FactorsThroughFree.zero : (0 : M →ₗ[R] N).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective 0).mpr
    PaperLib.LinearMap.FactorsThroughProjective.zero

/-- Maps factoring through free modules are closed under addition. -/
theorem FactorsThroughFree.add {f₁ f₂ : M →ₗ[R] N}
    (hf₁ : f₁.FactorsThroughFree) (hf₂ : f₂.FactorsThroughFree) :
    (f₁ + f₂).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective _).mpr
    (((factorsThroughFree_iff_factorsThroughProjective f₁).mp hf₁).add
      ((factorsThroughFree_iff_factorsThroughProjective f₂).mp hf₂))

/-- Maps factoring through free modules are closed under negation. -/
theorem FactorsThroughFree.neg {f : M →ₗ[R] N} (hf : f.FactorsThroughFree) :
    (-f).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective _).mpr
    ((factorsThroughFree_iff_factorsThroughProjective f).mp hf).neg

/-- Negating a linear map preserves and reflects `FactorsThroughFree`. -/
@[simp, grind =]
theorem factorsThroughFree_neg_iff (f : M →ₗ[R] N) :
    (-f).FactorsThroughFree ↔ f.FactorsThroughFree :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, FactorsThroughFree.neg⟩

/-- Maps factoring through free modules are closed under subtraction. -/
theorem FactorsThroughFree.sub {f₁ f₂ : M →ₗ[R] N}
    (hf₁ : f₁.FactorsThroughFree) (hf₂ : f₂.FactorsThroughFree) :
    (f₁ - f₂).FactorsThroughFree :=
  sub_eq_add_neg f₁ f₂ ▸ hf₁.add hf₂.neg

/-- Maps factoring through free modules are closed under any compatible scalar action on the
codomain. -/
theorem FactorsThroughFree.smul {S : Type*} [Semiring S] [Module S N] [SMulCommClass R S N]
    (s : S) {f : M →ₗ[R] N} (hf : f.FactorsThroughFree) :
    (s • f).FactorsThroughFree := by
  rcases hf with ⟨ι, g, h, rfl⟩
  exact ⟨ι, g, s • h, by ext x; simp⟩

/-- Postcomposing a free-factoring map with any linear map preserves `FactorsThroughFree`. -/
theorem FactorsThroughFree.comp_left {f : M →ₗ[R] N} (hf : f.FactorsThroughFree) (k : N →ₗ[R] K) :
    (k.comp f).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective _).mpr
    (((factorsThroughFree_iff_factorsThroughProjective f).mp hf).comp_left k)

/-- Precomposing a free-factoring map with any linear map preserves `FactorsThroughFree`. -/
theorem FactorsThroughFree.comp_right {f : M →ₗ[R] N} (hf : f.FactorsThroughFree) (j : L →ₗ[R] M) :
    (f.comp j).FactorsThroughFree :=
  (factorsThroughFree_iff_factorsThroughProjective _).mpr
    (((factorsThroughFree_iff_factorsThroughProjective f).mp hf).comp_right j)

/-- The identity map on `M` factors through a free module if and only if `M` is projective. -/
@[simp, grind =]
theorem factorsThroughFree_id_iff :
    (LinearMap.id : M →ₗ[R] M).FactorsThroughFree ↔ Module.Projective R M := by
  rw [factorsThroughFree_iff_factorsThroughProjective,
    PaperLib.LinearMap.factorsThroughProjective_id_iff]

/-- Postcomposing with a linear equivalence preserves and reflects `FactorsThroughFree`. -/
@[simp, grind =]
theorem factorsThroughFree_linearEquiv_comp_iff (e : N ≃ₗ[R] K) (f : M →ₗ[R] N) :
    (e.toLinearMap.comp f).FactorsThroughFree ↔ f.FactorsThroughFree := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left e.toLinearMap⟩
  have h' := h.comp_left e.symm.toLinearMap
  rwa [← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp] at h'

/-- Precomposing with a linear equivalence preserves and reflects `FactorsThroughFree`. -/
@[simp, grind =]
theorem factorsThroughFree_comp_linearEquiv_iff (f : M →ₗ[R] N) (e : L ≃ₗ[R] M) :
    (f.comp e.toLinearMap).FactorsThroughFree ↔ f.FactorsThroughFree := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_right e.toLinearMap⟩
  have h' := h.comp_right e.symm.toLinearMap
  rwa [LinearMap.comp_assoc, LinearEquiv.comp_symm, LinearMap.comp_id] at h'

/-- Every linear map out of a projective module factors through a free module. -/
theorem factorsThroughFree_of_projective_left [Module.Projective R M] (f : M →ₗ[R] N) :
    f.FactorsThroughFree := by
  simpa using (factorsThroughFree_id_iff (R := R) (M := M)).mpr inferInstance |>.comp_left f

/-- Every linear map into a projective module factors through a free module. -/
theorem factorsThroughFree_of_projective_right [Module.Projective R N] (f : M →ₗ[R] N) :
    f.FactorsThroughFree := by
  simpa using (factorsThroughFree_id_iff (R := R) (M := N)).mpr inferInstance |>.comp_right f

/-- For a finitely generated domain `M`, a linear map `f : M →ₗ[R] N` factors through a free
`R`-module if and only if it factors through a finite free module `Fin n → R`. -/
theorem factorsThroughFree_iff_exists_fin [Module.Finite R M] (f : M →ₗ[R] N) :
    f.FactorsThroughFree ↔
      ∃ (n : ℕ) (g : M →ₗ[R] (Fin n → R)) (h : (Fin n → R) →ₗ[R] N), h.comp g = f := by
  classical
  constructor
  · rintro ⟨ι, g, h, rfl⟩
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
    let t : Finset ι := s.biUnion fun m ↦ (g m).support
    have hsupp : ∀ x : M, (g x).support ⊆ t := by
      let S : Submodule R M :=
        { carrier := {x : M | (g x).support ⊆ t}
          add_mem' := fun {x y} hx hy i hi ↦ by
            rw [map_add] at hi
            rcases Finset.mem_union.mp (Finsupp.support_add hi) with hxi | hyi
            · exact hx hxi
            · exact hy hyi
          zero_mem' := by simp
          smul_mem' := fun r x hx i hi ↦ by
            rw [map_smul] at hi
            exact hx (Finsupp.support_smul hi) }
      have htop : S = ⊤ := by
        rw [eq_top_iff, ← hs, Submodule.span_le]
        intro m hm i hi
        exact Finset.mem_biUnion.mpr ⟨m, hm, hi⟩
      intro x
      exact show x ∈ S from htop ▸ Submodule.mem_top
    let e : Fin t.card ≃ t := t.equivFin.symm
    let g' : M →ₗ[R] (Fin t.card → R) :=
      { toFun := fun x k ↦ g x (e k).1
        map_add' := fun x y ↦ by ext k; simp
        map_smul' := fun r x ↦ by ext k; simp }
    let h' : (Fin t.card → R) →ₗ[R] N :=
      { toFun := fun v ↦ h (∑ k : Fin t.card, Finsupp.single (e k).1 (v k))
        map_add' := fun v₁ v₂ ↦ by
          simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib, map_add]
        map_smul' := fun r v ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finsupp.smul_single',
            ← Finset.smul_sum, map_smul] }
    refine ⟨t.card, g', h', LinearMap.ext fun x ↦ ?_⟩
    simp only [LinearMap.comp_apply, g', h', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    have hsum : ∑ k : Fin t.card, Finsupp.single (e k).1 (g x (e k).1) =
        ∑ i ∈ t, Finsupp.single i (g x i) := by
      rw [← Finset.sum_attach (s := t)]
      exact Equiv.sum_comp e (fun i : t ↦ Finsupp.single i.1 (g x i.1))
    rw [hsum, ← Finset.sum_subset (hsupp x) (fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, Finsupp.single_zero])]
    exact Finsupp.sum_single (g x)
  · rintro ⟨n, g, h, rfl⟩
    exact FactorsThroughFree.of_free g h

/-- For a finitely generated codomain `N`, a linear map `f : M →ₗ[R] N` factors through a free
`R`-module if and only if it factors through a finite free module `Fin n → R`. -/
theorem factorsThroughFree_iff_exists_fin_of_finite_codomain [Module.Finite R N] (f : M →ₗ[R] N) :
    f.FactorsThroughFree ↔
      ∃ (n : ℕ) (g : M →ₗ[R] (Fin n → R)) (h : (Fin n → R) →ₗ[R] N), h.comp g = f := by
  constructor
  · intro hf
    obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := N)
    let π : (Fin n → R) →ₗ[R] N := Fintype.linearCombination R v
    have hπ : Function.Surjective π := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      exact hv
    obtain ⟨P, _, _, _, g, h, rfl⟩ :=
      (PaperLib.LinearMap.factorsThroughProjective_def f).mp
        ((factorsThroughFree_iff_factorsThroughProjective f).mp hf)
    obtain ⟨ℓ, hℓ⟩ := Module.projective_lifting_property π h hπ
    exact ⟨n, ℓ.comp g, π, by rw [← LinearMap.comp_assoc, hℓ]⟩
  · rintro ⟨n, g, h, rfl⟩
    exact FactorsThroughFree.of_free g h

variable (R M N)

/-- The additive subgroup of `M →ₗ[R] N` consisting of linear maps factoring through a free
`R`-module. -/
def freeFactoringAddSubgroup : AddSubgroup (M →ₗ[R] N) where
  carrier := {f | f.FactorsThroughFree}
  zero_mem' := FactorsThroughFree.zero
  add_mem' := FactorsThroughFree.add
  neg_mem' := FactorsThroughFree.neg

/-- Membership in `LinearMap.freeFactoringAddSubgroup` is `LinearMap.FactorsThroughFree`. -/
@[simp, grind =]
theorem mem_freeFactoringAddSubgroup {f : M →ₗ[R] N} :
    f ∈ freeFactoringAddSubgroup R M N ↔ f.FactorsThroughFree :=
  Iff.rfl

end FreeFactoring

section CategoricalBridge

universe u v

variable {R : Type u} [Ring R] [Small.{v} R]
  {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- For a ring `R` that is small relative to `v`, a linear map `f : M →ₗ[R] N` between `Type v`
modules factors through a free `R`-module if and only if `ModuleCat.ofHom f` lies in `TauCeti`'s
projective stable ideal of `ModuleCat.{v} R`. -/
theorem factorsThroughFree_iff_mem_projectiveStableIdeal (f : M →ₗ[R] N) :
    f.FactorsThroughFree ↔
      ModuleCat.ofHom f ∈
        (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableIdeal.hom
          (ModuleCat.of R M) (ModuleCat.of R N) := by
  rw [ExactStructure.mem_projectiveStableIdeal_iff,
    ← ExactStructure.projectiveStableFunctor_map_eq_zero_iff,
    PaperLib.ModuleCat.projectiveStableFunctor_map_eq_zero_iff, ModuleCat.hom_ofHom,
    factorsThroughFree_iff_factorsThroughProjective]

end CategoricalBridge

section CommRing

universe u v w

variable (R : Type u) [CommRing R]
  (M : Type v) [AddCommGroup M] [Module R M]
  (N : Type w) [AddCommGroup N] [Module R N]

/-- Over a commutative ring `R`, the `R`-submodule of `M →ₗ[R] N` consisting of linear maps
factoring through a free `R`-module. -/
def freeFactoringSubmodule : Submodule R (M →ₗ[R] N) where
  carrier := {f | f.FactorsThroughFree}
  zero_mem' := FactorsThroughFree.zero
  add_mem' := FactorsThroughFree.add
  smul_mem' r _ hf := hf.smul r

/-- Membership in `LinearMap.freeFactoringSubmodule` is `LinearMap.FactorsThroughFree`. -/
@[simp, grind =]
theorem mem_freeFactoringSubmodule {f : M →ₗ[R] N} :
    f ∈ freeFactoringSubmodule R M N ↔ f.FactorsThroughFree :=
  Iff.rfl

/-- If the domain `M` is projective, every linear map `M →ₗ[R] N` lies in
`LinearMap.freeFactoringSubmodule R M N`. -/
theorem freeFactoringSubmodule_eq_top_of_projective_left [Module.Projective R M] :
    freeFactoringSubmodule R M N = ⊤ :=
  Submodule.eq_top_iff'.mpr fun f ↦ LinearMap.factorsThroughFree_of_projective_left f

/-- If the codomain `N` is projective, every linear map `M →ₗ[R] N` lies in
`LinearMap.freeFactoringSubmodule R M N`. -/
theorem freeFactoringSubmodule_eq_top_of_projective_right [Module.Projective R N] :
    freeFactoringSubmodule R M N = ⊤ :=
  Submodule.eq_top_iff'.mpr fun f ↦ LinearMap.factorsThroughFree_of_projective_right f

end CommRing

end LinearMap

/-! ### Factoring endomorphism ideal and stable endomorphism ring -/

namespace Module

namespace End

section FreeFactoringIdeal

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The two-sided ideal of `Module.End R M` consisting of endomorphisms factoring through a free
(equivalently, projective) `R`-module. -/
def freeFactoringIdeal : TwoSidedIdeal (Module.End R M) :=
  TwoSidedIdeal.mk'
    {f : Module.End R M | f.FactorsThroughFree}
    LinearMap.FactorsThroughFree.zero
    (fun hf₁ hf₂ ↦ hf₁.add hf₂)
    (fun hf ↦ hf.neg)
    (fun {g _} hf ↦ hf.comp_left g)
    (fun {_ g} hf ↦ hf.comp_right g)

/-- Membership in `Module.End.freeFactoringIdeal R M` is `LinearMap.FactorsThroughFree`. -/
@[simp, grind =]
theorem mem_freeFactoringIdeal {f : Module.End R M} :
    f ∈ freeFactoringIdeal R M ↔ f.FactorsThroughFree :=
  TwoSidedIdeal.mem_mk' ..

/-- The ring congruence of `freeFactoringIdeal R M` relates `f` and `g` iff `f - g` factors
through a free `R`-module. -/
theorem freeFactoringIdeal_ringCon_iff {f g : Module.End R M} :
    (freeFactoringIdeal R M).ringCon f g ↔ (f - g).FactorsThroughFree := by
  rw [(freeFactoringIdeal R M).rel_iff, mem_freeFactoringIdeal]

/-- The identity endomorphism lies in `freeFactoringIdeal R M` iff `M` is projective. -/
@[grind =]
theorem one_mem_freeFactoringIdeal_iff :
    (1 : Module.End R M) ∈ freeFactoringIdeal R M ↔ Module.Projective R M := by
  rw [mem_freeFactoringIdeal]
  exact LinearMap.factorsThroughFree_id_iff

/-- `freeFactoringIdeal R M = ⊤` if and only if `M` is projective. -/
@[simp, grind =]
theorem freeFactoringIdeal_eq_top_iff :
    freeFactoringIdeal R M = ⊤ ↔ Module.Projective R M := by
  constructor
  · intro h
    have h1 : (1 : Module.End R M) ∈ freeFactoringIdeal R M := by rw [h]; trivial
    exact (one_mem_freeFactoringIdeal_iff R M).mp h1
  · intro _
    ext f
    rw [mem_freeFactoringIdeal]
    exact ⟨fun _ ↦ trivial, fun _ ↦ LinearMap.factorsThroughFree_of_projective_left f⟩

/-- Conjugation by a linear equivalence pulls back `freeFactoringIdeal R N` to
`freeFactoringIdeal R M`. -/
theorem freeFactoringIdeal_comap_conjRingEquiv {N : Type w} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    (freeFactoringIdeal R N).comap e.conjRingEquiv = freeFactoringIdeal R M := by
  ext f
  rw [TwoSidedIdeal.mem_comap, mem_freeFactoringIdeal, mem_freeFactoringIdeal]
  change (e.toLinearMap.comp (f.comp e.symm.toLinearMap)).FactorsThroughFree ↔ f.FactorsThroughFree
  rw [LinearMap.factorsThroughFree_linearEquiv_comp_iff,
    LinearMap.factorsThroughFree_comp_linearEquiv_iff]

end FreeFactoringIdeal

end End

section StableEnd

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The **stable endomorphism ring** $\underline{\mathrm{End}}_R(M)$ of a left `R`-module `M`,
defined as the quotient of `Module.End R M` by the two-sided ideal
`Module.End.freeFactoringIdeal R M` of endomorphisms factoring through a free (equivalently,
projective) `R`-module. -/
def StableEnd : Type v :=
  (Module.End.freeFactoringIdeal R M).ringCon.Quotient

/-- Ring structure on `Module.StableEnd R M` inherited from the congruence quotient. -/
instance instRingStableEnd : Ring (StableEnd R M) :=
  inferInstanceAs (Ring (Module.End.freeFactoringIdeal R M).ringCon.Quotient)

/-- `k`-algebra structure on `Module.StableEnd R M` whenever `Module.End R M` is a `k`-algebra
(in particular, an `R`-algebra structure when `R` is commutative). -/
instance instAlgebraStableEnd {k : Type*} [CommSemiring k] [Algebra k (Module.End R M)] :
    Algebra k (StableEnd R M) :=
  inferInstanceAs (Algebra k (Module.End.freeFactoringIdeal R M).ringCon.Quotient)

/-- Canonical surjective quotient ring homomorphism `Module.End R M →+* Module.StableEnd R M`. -/
def stableEndMk : Module.End R M →+* StableEnd R M :=
  (Module.End.freeFactoringIdeal R M).ringCon.mk'

/-- Canonical surjective quotient `k`-algebra homomorphism
`Module.End R M →ₐ[k] Module.StableEnd R M`. -/
def stableEndMkₐ (k : Type*) [CommSemiring k] [Algebra k (Module.End R M)] :
    Module.End R M →ₐ[k] StableEnd R M :=
  (Module.End.freeFactoringIdeal R M).ringCon.mkₐ k

/-- The underlying ring homomorphism of `Module.stableEndMkₐ` is `Module.stableEndMk`. -/
theorem stableEndMkₐ_toRingHom (k : Type*) [CommSemiring k] [Algebra k (Module.End R M)] :
    (stableEndMkₐ R M k).toRingHom = stableEndMk R M :=
  rfl

/-- Pointwise evaluation of `Module.stableEndMkₐ` agrees with `Module.stableEndMk`. -/
@[simp]
theorem stableEndMkₐ_apply (k : Type*) [CommSemiring k] [Algebra k (Module.End R M)]
    (f : Module.End R M) :
    stableEndMkₐ R M k f = stableEndMk R M f :=
  rfl

/-- `Module.stableEndMk R M` is surjective. -/
theorem stableEndMk_surjective : Function.Surjective (stableEndMk R M) :=
  RingCon.mk'_surjective _

/-- Induction principle for elements of `Module.StableEnd R M` along `Module.stableEndMk`. -/
@[elab_as_elim]
theorem stableEnd_induction_on {p : StableEnd R M → Prop} (x : StableEnd R M)
    (h : ∀ f : Module.End R M, p (stableEndMk R M f)) : p x := by
  obtain ⟨f, rfl⟩ := stableEndMk_surjective R M x
  exact h f

/-- Two elements of `Module.End R M` have the same image in `Module.StableEnd R M` if and only if
their difference factors through a free `R`-module. -/
theorem stableEndMk_eq_iff {f g : Module.End R M} :
    stableEndMk R M f = stableEndMk R M g ↔ (f - g).FactorsThroughFree :=
  (RingCon.eq (Module.End.freeFactoringIdeal R M).ringCon).trans
    (Module.End.freeFactoringIdeal_ringCon_iff R M)

/-- An endomorphism vanishes in `Module.StableEnd R M` if and only if it factors through a free
`R`-module. -/
@[simp, grind =]
theorem stableEndMk_eq_zero_iff (f : Module.End R M) :
    stableEndMk R M f = 0 ↔ f.FactorsThroughFree := by
  rw [← map_zero (stableEndMk R M), stableEndMk_eq_iff, sub_zero]

/-- Two ring homomorphisms out of `Module.StableEnd R M` are equal if they agree after
precomposition with `Module.stableEndMk R M`. -/
@[ext]
theorem stableEnd_ringHom_ext {S : Type*} [NonAssocSemiring S] {φ ψ : StableEnd R M →+* S}
    (h : φ.comp (stableEndMk R M) = ψ.comp (stableEndMk R M)) : φ = ψ :=
  RingCon.Quotient.hom_ext h

/-- Two `k`-algebra homomorphisms out of `Module.StableEnd R M` are equal if they agree after
precomposition with `Module.stableEndMkₐ R M k`. -/
@[ext]
theorem stableEnd_algHom_ext {k S : Type*} [CommSemiring k] [Semiring S]
    [Algebra k (Module.End R M)] [Algebra k S] {φ ψ : StableEnd R M →ₐ[k] S}
    (h : φ.comp (stableEndMkₐ R M k) = ψ.comp (stableEndMkₐ R M k)) : φ = ψ :=
  RingCon.Quotient.hom_extₐ h

/-- Universal descent of a ring homomorphism `φ : Module.End R M →+* S` vanishing on all
free-factoring endomorphisms to `Module.StableEnd R M →+* S`. -/
def stableEndLift {S : Type*} [NonAssocRing S] (φ : Module.End R M →+* S)
    (hφ : ∀ f : Module.End R M, f.FactorsThroughFree → φ f = 0) :
    StableEnd R M →+* S :=
  (Module.End.freeFactoringIdeal R M).ringCon.lift φ fun f g hfg ↦ by
    rw [RingCon.ker_apply]
    have hsub : φ (f - g) = 0 := hφ (f - g) ((Module.End.freeFactoringIdeal_ringCon_iff R M).mp hfg)
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub

/-- Computation rule for `Module.stableEndLift` on classes `Module.stableEndMk R M f`. -/
@[simp]
theorem stableEndLift_mk {S : Type*} [NonAssocRing S] (φ : Module.End R M →+* S)
    (hφ : ∀ f : Module.End R M, f.FactorsThroughFree → φ f = 0) (f : Module.End R M) :
    stableEndLift R M φ hφ (stableEndMk R M f) = φ f :=
  rfl

/-- Composition of `Module.stableEndLift` with `Module.stableEndMk` recovers the original ring
homomorphism. -/
@[simp]
theorem stableEndLift_comp_mk {S : Type*} [NonAssocRing S] (φ : Module.End R M →+* S)
    (hφ : ∀ f : Module.End R M, f.FactorsThroughFree → φ f = 0) :
    (stableEndLift R M φ hφ).comp (stableEndMk R M) = φ :=
  rfl

/-- Universal descent of a `k`-algebra homomorphism `φ : Module.End R M →ₐ[k] S` vanishing on all
free-factoring endomorphisms to `Module.StableEnd R M →ₐ[k] S`. -/
def stableEndLiftₐ (k : Type*) {S : Type*} [CommSemiring k] [Ring S]
    [Algebra k (Module.End R M)] [Algebra k S] (φ : Module.End R M →ₐ[k] S)
    (hφ : ∀ f : Module.End R M, f.FactorsThroughFree → φ f = 0) :
    StableEnd R M →ₐ[k] S :=
  (Module.End.freeFactoringIdeal R M).ringCon.liftₐ φ fun f g hfg ↦ by
    rw [RingCon.ker_apply]
    have hsub : φ (f - g) = 0 := hφ (f - g) ((Module.End.freeFactoringIdeal_ringCon_iff R M).mp hfg)
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub

/-- Computation rule for `Module.stableEndLiftₐ` on classes `Module.stableEndMk R M f`. -/
@[simp]
theorem stableEndLiftₐ_mk (k : Type*) {S : Type*} [CommSemiring k] [Ring S]
    [Algebra k (Module.End R M)] [Algebra k S] (φ : Module.End R M →ₐ[k] S)
    (hφ : ∀ f : Module.End R M, f.FactorsThroughFree → φ f = 0) (f : Module.End R M) :
    stableEndLiftₐ R M k φ hφ (stableEndMk R M f) = φ f :=
  rfl

/-- `Module.StableEnd R M` is subsingleton (the zero ring) if and only if `M` is projective. -/
theorem subsingleton_stableEnd_iff_projective :
    Subsingleton (StableEnd R M) ↔ Module.Projective R M := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm, ← map_one (stableEndMk R M),
    stableEndMk_eq_zero_iff]
  exact LinearMap.factorsThroughFree_id_iff

/-- `Module.StableEnd R M` is nontrivial if and only if `M` is not projective. -/
theorem nontrivial_stableEnd_iff_not_projective :
    Nontrivial (StableEnd R M) ↔ ¬ Module.Projective R M := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_stableEnd_iff_projective]

end StableEnd

/-! ### Functoriality, projective-summand invariance, and categorical comparison -/

section LinearEquivInvariance

universe u v w z

variable {R : Type u} [Ring R]
  {M : Type v} [AddCommGroup M] [Module R M]
  {N : Type w} [AddCommGroup N] [Module R N]
  {K : Type z} [AddCommGroup K] [Module R K]

/-- A linear equivalence `e : M ≃ₗ[R] N` induces a ring equivalence
`Module.StableEnd R M ≃+* Module.StableEnd R N` via conjugation. -/
def stableEndRingEquivOfLinearEquiv (e : M ≃ₗ[R] N) : StableEnd R M ≃+* StableEnd R N :=
  RingCon.congr e.conjRingEquiv <| by
    have h := Module.End.freeFactoringIdeal_comap_conjRingEquiv R M e
    exact (congrArg TwoSidedIdeal.ringCon h).symm

/-- Action of `Module.stableEndRingEquivOfLinearEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivOfLinearEquiv_mk (e : M ≃ₗ[R] N) (f : Module.End R M) :
    stableEndRingEquivOfLinearEquiv e (stableEndMk R M f) =
      stableEndMk R N (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) :=
  rfl

/-- Inverse action of `Module.stableEndRingEquivOfLinearEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivOfLinearEquiv_symm_mk (e : M ≃ₗ[R] N) (g : Module.End R N) :
    (stableEndRingEquivOfLinearEquiv e).symm (stableEndMk R N g) =
      stableEndMk R M (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) :=
  rfl

variable (R M) in
/-- `Module.stableEndRingEquivOfLinearEquiv` sends the identity linear equivalence to the identity
ring equivalence. -/
@[simp]
theorem stableEndRingEquivOfLinearEquiv_refl :
    stableEndRingEquivOfLinearEquiv (LinearEquiv.refl R M) = RingEquiv.refl (StableEnd R M) := by
  refine RingEquiv.ext fun x ↦ ?_
  induction x using stableEnd_induction_on with | h _ => rfl

/-- `Module.stableEndRingEquivOfLinearEquiv` preserves composition of linear equivalences. -/
theorem stableEndRingEquivOfLinearEquiv_trans (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] K) :
    stableEndRingEquivOfLinearEquiv (e₁.trans e₂) =
      (stableEndRingEquivOfLinearEquiv e₁).trans (stableEndRingEquivOfLinearEquiv e₂) := by
  refine RingEquiv.ext fun x ↦ ?_
  induction x using stableEnd_induction_on with | h _ =>
    exact congrArg (stableEndMk R K) (LinearMap.ext fun _ ↦ rfl)

variable (k : Type*) [CommSemiring k]
  [Module k M] [SMulCommClass R k M] [Module k N] [SMulCommClass R k N]
  [SMul k R] [IsScalarTower k R M] [IsScalarTower k R N]

/-- A linear equivalence `e : M ≃ₗ[R] N` induces a `k`-algebra equivalence
`Module.StableEnd R M ≃ₐ[k] Module.StableEnd R N` whenever `k` acts centrally on `M` and `N`
compatibly with `R` (in particular, an `R`-algebra equivalence when `R` is commutative). -/
def stableEndAlgEquivOfLinearEquiv (e : M ≃ₗ[R] N) : StableEnd R M ≃ₐ[k] StableEnd R N :=
  RingCon.congrₐ k (e.conjAlgEquiv k) <| by
    have h := Module.End.freeFactoringIdeal_comap_conjRingEquiv R M e
    exact (congrArg TwoSidedIdeal.ringCon h).symm

/-- Action of `Module.stableEndAlgEquivOfLinearEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndAlgEquivOfLinearEquiv_mk (e : M ≃ₗ[R] N) (f : Module.End R M) :
    stableEndAlgEquivOfLinearEquiv k e (stableEndMk R M f) =
      stableEndMk R N (e.toLinearMap.comp (f.comp e.symm.toLinearMap)) :=
  rfl

/-- Inverse action of `Module.stableEndAlgEquivOfLinearEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndAlgEquivOfLinearEquiv_symm_mk (e : M ≃ₗ[R] N) (g : Module.End R N) :
    (stableEndAlgEquivOfLinearEquiv k e).symm (stableEndMk R N g) =
      stableEndMk R M (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) :=
  rfl

end LinearEquivInvariance

section ProjectiveSummandInvariance

universe u v w

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]
  (P : Type w) [AddCommGroup P] [Module R P] [Module.Projective R P]

/-- Adding a projective direct summand `P` does not change the stable endomorphism ring:
`Module.StableEnd R (P × M) ≃+* Module.StableEnd R M`. -/
def stableEndRingEquivProdProjective : StableEnd R (P × M) ≃+* StableEnd R M :=
  let cornerHom : Module.End R (P × M) →+* StableEnd R M :=
    { toFun := fun φ ↦ stableEndMk R M ((LinearMap.snd R P M).comp (φ.comp (LinearMap.inr R P M)))
      map_one' := by
        have h : (LinearMap.snd R P M).comp
            ((1 : Module.End R (P × M)).comp (LinearMap.inr R P M)) =
            (1 : Module.End R M) := LinearMap.ext fun _ ↦ rfl
        rw [h, map_one]
      map_mul' := fun φ ψ ↦ by
        rw [← map_mul, stableEndMk_eq_iff]
        have hdiff :
            (LinearMap.snd R P M).comp ((φ * ψ).comp (LinearMap.inr R P M)) -
              (LinearMap.snd R P M).comp (φ.comp (LinearMap.inr R P M)) *
                (LinearMap.snd R P M).comp (ψ.comp (LinearMap.inr R P M)) =
              ((LinearMap.snd R P M).comp (φ.comp (LinearMap.inl R P M))).comp
                ((LinearMap.fst R P M).comp (ψ.comp (LinearMap.inr R P M))) := by
          refine LinearMap.ext fun m ↦ ?_
          change (φ (ψ (0, m))).2 - (φ (0, (ψ (0, m)).2)).2 = (φ ((ψ (0, m)).1, 0)).2
          have hdecomp : ψ (0, m) = ((ψ (0, m)).1, 0) + (0, (ψ (0, m)).2) := by ext <;> simp
          conv_lhs => rw [hdecomp, map_add]
          simp
        rw [hdiff]
        exact (LinearMap.factorsThroughFree_iff_factorsThroughProjective _).mpr
          (PaperLib.LinearMap.FactorsThroughProjective.of_comp _ _)
      map_zero' := by
        have h : (LinearMap.snd R P M).comp
            ((0 : Module.End R (P × M)).comp (LinearMap.inr R P M)) = 0 :=
          LinearMap.ext fun _ ↦ rfl
        rw [h, map_zero]
      map_add' := fun φ ψ ↦ by
        rw [← map_add]
        congr 1 }
  let embedHom : Module.End R M →+* StableEnd R (P × M) :=
    { toFun := fun ψ ↦
        stableEndMk R (P × M) ((LinearMap.inr R P M).comp (ψ.comp (LinearMap.snd R P M)))
      map_one' := by
        rw [← map_one (stableEndMk R (P × M)), stableEndMk_eq_iff]
        have hdiff :
            (LinearMap.inr R P M).comp ((1 : Module.End R M).comp (LinearMap.snd R P M)) -
              (1 : Module.End R (P × M)) =
              - ((LinearMap.inl R P M).comp (LinearMap.fst R P M)) := by
          refine LinearMap.ext fun ⟨p, m⟩ ↦ ?_
          ext <;> simp
        rw [hdiff, LinearMap.factorsThroughFree_neg_iff,
          LinearMap.factorsThroughFree_iff_factorsThroughProjective]
        exact PaperLib.LinearMap.FactorsThroughProjective.of_comp _ _
      map_mul' := fun ψ₁ ψ₂ ↦ by
        rw [← map_mul]
        congr 1
      map_zero' := by
        have h : (LinearMap.inr R P M).comp
            ((0 : Module.End R M).comp (LinearMap.snd R P M)) = 0 :=
          LinearMap.ext fun _ ↦ rfl
        rw [h, map_zero]
      map_add' := fun ψ₁ ψ₂ ↦ by
        rw [← map_add]
        exact congrArg (stableEndMk R (P × M)) (LinearMap.ext fun ⟨_, _⟩ ↦ by simp) }
  let toFun : StableEnd R (P × M) →+* StableEnd R M :=
    stableEndLift R (P × M) cornerHom fun φ hφ ↦ by
      change stableEndMk R M _ = 0
      rw [stableEndMk_eq_zero_iff]
      exact (hφ.comp_right (LinearMap.inr R P M)).comp_left (LinearMap.snd R P M)
  let invFun : StableEnd R M →+* StableEnd R (P × M) :=
    stableEndLift R M embedHom fun ψ hψ ↦ by
      change stableEndMk R (P × M) _ = 0
      rw [stableEndMk_eq_zero_iff]
      exact (hψ.comp_right (LinearMap.snd R P M)).comp_left (LinearMap.inr R P M)
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      induction x using stableEnd_induction_on with | h φ =>
        change stableEndMk R (P × M) _ = stableEndMk R (P × M) φ
        rw [stableEndMk_eq_iff]
        have hdiff :
            (LinearMap.inr R P M).comp
              (((LinearMap.snd R P M).comp (φ.comp (LinearMap.inr R P M))).comp
                (LinearMap.snd R P M)) - φ =
              - (((LinearMap.inl R P M).comp (LinearMap.fst R P M)).comp φ +
                ((LinearMap.inr R P M).comp (LinearMap.snd R P M)).comp
                  (φ.comp ((LinearMap.inl R P M).comp (LinearMap.fst R P M)))) := by
          refine LinearMap.ext fun ⟨p, m⟩ ↦ ?_
          ext
          · change 0 - (φ (p, m)).1 = -((φ (p, m)).1 + 0)
            simp
          · change (φ (0, m)).2 - (φ (p, m)).2 = -(0 + (φ (p, 0)).2)
            have hpm : (p, m) = (p, 0) + (0, m) := by ext <;> simp
            conv_lhs => rw [hpm, map_add]
            simp
        rw [hdiff, LinearMap.factorsThroughFree_neg_iff]
        have hproj : ((LinearMap.inl R P M).comp (LinearMap.fst R P M)).FactorsThroughFree :=
          (LinearMap.factorsThroughFree_iff_factorsThroughProjective _).mpr
            (PaperLib.LinearMap.FactorsThroughProjective.of_comp _ _)
        exact (hproj.comp_right φ).add ((hproj.comp_left φ).comp_left _)
    right_inv := fun x ↦ by
      induction x using stableEnd_induction_on with | h ψ =>
        change stableEndMk R M _ = stableEndMk R M ψ
        congr 1
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- Action of `Module.stableEndRingEquivProdProjective` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivProdProjective_mk (φ : Module.End R (P × M)) :
    stableEndRingEquivProdProjective R M P (stableEndMk R (P × M) φ) =
      stableEndMk R M ((LinearMap.snd R P M).comp (φ.comp (LinearMap.inr R P M))) :=
  rfl

/-- Inverse action of `Module.stableEndRingEquivProdProjective` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivProdProjective_symm_mk (ψ : Module.End R M) :
    (stableEndRingEquivProdProjective R M P).symm (stableEndMk R M ψ) =
      stableEndMk R (P × M) ((LinearMap.inr R P M).comp (ψ.comp (LinearMap.snd R P M))) :=
  rfl

variable (k : Type*) [CommSemiring k] [Module k P] [SMulCommClass R k P]
  [Module k M] [SMulCommClass R k M] [SMul k R] [IsScalarTower k R P] [IsScalarTower k R M]

/-- `k`-algebra version of `Module.stableEndRingEquivProdProjective` (in particular, an
`R`-algebra equivalence when `R` is commutative). -/
def stableEndAlgEquivProdProjective : StableEnd R (P × M) ≃ₐ[k] StableEnd R M where
  __ := stableEndRingEquivProdProjective R M P
  commutes' a := by
    change stableEndRingEquivProdProjective R M P (stableEndMk R (P × M) (a • LinearMap.id)) =
      stableEndMk R M (a • LinearMap.id)
    rw [stableEndRingEquivProdProjective_mk]
    exact congrArg (stableEndMk R M) (LinearMap.ext fun m ↦ by simp)

/-- Action of `Module.stableEndAlgEquivProdProjective` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndAlgEquivProdProjective_mk (φ : Module.End R (P × M)) :
    stableEndAlgEquivProdProjective R M P k (stableEndMk R (P × M) φ) =
      stableEndMk R M ((LinearMap.snd R P M).comp (φ.comp (LinearMap.inr R P M))) :=
  rfl

/-- Inverse action of `Module.stableEndAlgEquivProdProjective` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndAlgEquivProdProjective_symm_mk (ψ : Module.End R M) :
    (stableEndAlgEquivProdProjective R M P k).symm (stableEndMk R M ψ) =
      stableEndMk R (P × M) ((LinearMap.inr R P M).comp (ψ.comp (LinearMap.snd R P M))) :=
  rfl

end ProjectiveSummandInvariance

section CategoricalEndEquiv

universe u v

variable (R : Type u) [Ring R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]

/-- Exact ring isomorphism between `Module.StableEnd R M` and the endomorphism ring of
`ModuleCat.of R M` in `TauCeti`'s projective stable category of `ModuleCat.{v} R`.
Because `CategoryTheory.End` multiplies in `Function.comp` order, no `MulOpposite` twist is
needed. -/
noncomputable def stableEndRingEquivProjectiveStableEnd :
    StableEnd R M ≃+*
      CategoryTheory.End
        ((ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.obj
          (ModuleCat.of R M)) := by
  let Φ : Module.End R M →+*
      CategoryTheory.End
        ((ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.obj
          (ModuleCat.of R M)) :=
    { toFun := fun f ↦
        CategoryTheory.End.of
          ((ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom f))
      map_one' := by
        apply CategoryTheory.End.ext
        change (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom LinearMap.id) = 𝟙 _
        rw [ModuleCat.ofHom_id, CategoryTheory.Functor.map_id]
      map_mul' := fun f g ↦ by
        apply CategoryTheory.End.ext
        change (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom (f.comp g)) =
          (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom g) ≫
          (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom f)
        rw [← CategoryTheory.Functor.map_comp, ← ModuleCat.ofHom_comp]
      map_zero' := by
        apply CategoryTheory.End.ext
        change (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom 0) = 0
        rw [ModuleCat.ofHom_zero, CategoryTheory.Functor.map_zero]
      map_add' := fun f g ↦ by
        apply CategoryTheory.End.ext
        change (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom (f + g)) =
          (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom f) +
          (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom g)
        rw [ModuleCat.ofHom_add, CategoryTheory.Functor.map_add] }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨α⟩
    obtain ⟨g, hg⟩ :=
      (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map_surjective α
    refine ⟨g.hom, CategoryTheory.End.ext ?_⟩
    simpa [Φ] using hg
  have hker : (Module.End.freeFactoringIdeal R M).ringCon = RingCon.ker Φ := by
    ext f g
    rw [Module.End.freeFactoringIdeal_ringCon_iff, RingCon.ker_apply]
    constructor
    · intro hfg
      have h0 : Φ (f - g) = 0 := by
        apply CategoryTheory.End.ext
        change (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom (f - g)) = 0
        rw [PaperLib.ModuleCat.projectiveStableFunctor_map_eq_zero_iff, ModuleCat.hom_ofHom,
          ← LinearMap.factorsThroughFree_iff_factorsThroughProjective]
        exact hfg
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    · intro hfg
      have h0 : (ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
          (ModuleCat.ofHom (f - g)) = 0 := by
        have hsub : Φ (f - g) = 0 := by rw [map_sub, hfg, sub_self]
        exact congrArg CategoryTheory.End.asHom hsub
      rw [PaperLib.ModuleCat.projectiveStableFunctor_map_eq_zero_iff, ModuleCat.hom_ofHom,
        ← LinearMap.factorsThroughFree_iff_factorsThroughProjective] at h0
      exact h0
  exact (RingCon.congr (RingEquiv.refl _) hker).trans
    (RingCon.quotientKerEquivOfSurjective Φ hsurj)

/-- Action of `Module.stableEndRingEquivProjectiveStableEnd` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivProjectiveStableEnd_mk (f : Module.End R M) :
    stableEndRingEquivProjectiveStableEnd R M (stableEndMk R M f) =
      CategoryTheory.End.of
        ((ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
          (ModuleCat.ofHom f)) :=
  rfl

/-- Inverse action of `Module.stableEndRingEquivProjectiveStableEnd` on images under
`projectiveStableFunctor`. -/
@[simp]
theorem stableEndRingEquivProjectiveStableEnd_symm_of_map (f : Module.End R M) :
    (stableEndRingEquivProjectiveStableEnd R M).symm
        (CategoryTheory.End.of
          ((ExactStructure.abelian (ModuleCat.{v} R)).projectiveStableFunctor.map
            (ModuleCat.ofHom f))) =
      stableEndMk R M f := by
  rw [← stableEndRingEquivProjectiveStableEnd_mk, RingEquiv.symm_apply_apply]

end CategoricalEndEquiv

/-! ### Contraction-algebra idempotent presentation -/

namespace End

section ContractionIdempotent

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M]

/-- The projection idempotent of `Module.End R (R × M)` onto the free rank-one summand `R`. -/
def projLeftIdempotent : Module.End R (R × M) :=
  (LinearMap.inl R R M).comp (LinearMap.fst R R M)

/-- Evaluation of `Module.End.projLeftIdempotent`. -/
@[simp]
theorem projLeftIdempotent_apply (x : R × M) : projLeftIdempotent R M x = (x.1, 0) :=
  rfl

/-- `Module.End.projLeftIdempotent R M` is an idempotent in `Module.End R (R × M)`. -/
theorem isIdempotentElem_projLeftIdempotent : IsIdempotentElem (projLeftIdempotent R M) :=
  LinearMap.ext fun ⟨_, _⟩ ↦ rfl

/-- `Module.End.projLeftIdempotent R M` factors through the free module `R`. -/
theorem projLeftIdempotent_factorsThroughFree : (projLeftIdempotent R M).FactorsThroughFree :=
  LinearMap.FactorsThroughFree.of_free (LinearMap.fst R R M) (LinearMap.inl R R M)

/-- Unconditionally (for any ring `R` and any left `R`-module `M`), the two-sided ideal of
`Module.End R (R × M)` generated by `projLeftIdempotent R M` consists precisely of endomorphisms
factoring through a finite free module `Fin n → R`. -/
theorem mem_span_projLeftIdempotent_iff (φ : Module.End R (R × M)) :
    φ ∈ TwoSidedIdeal.span {projLeftIdempotent R M} ↔
      ∃ (n : ℕ) (g : (R × M) →ₗ[R] (Fin n → R)) (h : (Fin n → R) →ₗ[R] (R × M)), h.comp g = φ := by
  constructor
  · intro hφ
    let J : TwoSidedIdeal (Module.End R (R × M)) :=
      TwoSidedIdeal.mk'
        {ψ : Module.End R (R × M) |
          ∃ (n : ℕ) (g : (R × M) →ₗ[R] (Fin n → R)) (h : (Fin n → R) →ₗ[R] (R × M)),
            h.comp g = ψ}
        ⟨0, 0, 0, LinearMap.ext fun _ ↦ rfl⟩
        (by
          rintro ψ₁ ψ₂ ⟨n₁, g₁, h₁, rfl⟩ ⟨n₂, g₂, h₂, rfl⟩
          let e : ((Fin n₁ → R) × (Fin n₂ → R)) ≃ₗ[R] (Fin (n₁ + n₂) → R) :=
            (LinearEquiv.sumArrowLequivProdArrow (Fin n₁) (Fin n₂) R R).symm.trans
              (LinearEquiv.funCongrLeft R R finSumFinEquiv.symm)
          refine ⟨n₁ + n₂, e.toLinearMap.comp (g₁.prod g₂),
            (h₁.coprod h₂).comp e.symm.toLinearMap, LinearMap.ext fun x ↦ ?_⟩
          simp)
        (by
          rintro ψ ⟨n, g, h, rfl⟩
          exact ⟨n, g, -h, LinearMap.ext fun x ↦ by simp⟩)
        (by
          rintro a ψ ⟨n, g, h, rfl⟩
          exact ⟨n, g, a.comp h, LinearMap.ext fun _ ↦ rfl⟩)
        (by
          rintro ψ b ⟨n, g, h, rfl⟩
          exact ⟨n, g.comp b, h, LinearMap.ext fun _ ↦ rfl⟩)
    have hle : TwoSidedIdeal.span {projLeftIdempotent R M} ≤ J := by
      rw [TwoSidedIdeal.span_le]
      rintro ψ hψ
      rw [Set.mem_singleton_iff] at hψ
      subst hψ
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
      let g₀ : (R × M) →ₗ[R] (Fin 1 → R) :=
        { toFun := fun x _ ↦ x.1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let h₀ : (Fin 1 → R) →ₗ[R] (R × M) :=
        { toFun := fun v ↦ (v 0, 0)
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      exact ⟨1, g₀, h₀, LinearMap.ext fun _ ↦ rfl⟩
    exact (TwoSidedIdeal.mem_mk' ..).mp (hle hφ)
  · rintro ⟨n, g, h, rfl⟩
    let a : Fin n → Module.End R (R × M) := fun i ↦
      (LinearMap.inl R R M).comp ((LinearMap.proj i).comp g)
    let b : Fin n → Module.End R (R × M) := fun i ↦
      (h.comp (LinearMap.single R (fun _ : Fin n ↦ R) i)).comp (LinearMap.fst R R M)
    have hdecomp : h.comp g = ∑ i : Fin n, b i * projLeftIdempotent R M * a i := by
      refine LinearMap.ext fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.sum_apply]
      have hsum : ∑ i : Fin n, LinearMap.single R (fun _ : Fin n ↦ R) i (g x i) = g x := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [← hsum, map_sum]
      rfl
    rw [hdecomp]
    refine sum_mem fun i _ ↦ ?_
    have he : projLeftIdempotent R M ∈ TwoSidedIdeal.span {projLeftIdempotent R M} :=
      TwoSidedIdeal.subset_span (Set.mem_singleton _)
    exact TwoSidedIdeal.mul_mem_right _ _ _ (TwoSidedIdeal.mul_mem_left _ _ _ he)

/-- For a finitely generated `R`-module `M`, the two-sided ideal of `Module.End R (R × M)`
generated by `projLeftIdempotent R M` equals `Module.End.freeFactoringIdeal R (R × M)`. -/
theorem span_projLeftIdempotent_eq_freeFactoringIdeal [Module.Finite R M] :
    TwoSidedIdeal.span {projLeftIdempotent R M} = freeFactoringIdeal R (R × M) := by
  ext φ
  rw [mem_span_projLeftIdempotent_iff, mem_freeFactoringIdeal,
    LinearMap.factorsThroughFree_iff_exists_fin]

/-- For a finitely generated `R`-module `M`, an endomorphism of `R × M` lies in
`TwoSidedIdeal.span {projLeftIdempotent R M}` if and only if it factors through a free
`R`-module. -/
theorem mem_span_projLeftIdempotent_iff_factorsThroughFree [Module.Finite R M]
    (φ : Module.End R (R × M)) :
    φ ∈ TwoSidedIdeal.span {projLeftIdempotent R M} ↔ φ.FactorsThroughFree := by
  rw [span_projLeftIdempotent_eq_freeFactoringIdeal, mem_freeFactoringIdeal]

end ContractionIdempotent

end End

section ContractionEquiv

universe u v

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- **Fundamental contraction-algebra ring isomorphism**: for any ring `R` and finitely generated
left `R`-module `M`, the stable endomorphism ring `Module.StableEnd R M` is isomorphic to
$\mathrm{End}_R(R \times M) / \langle e \rangle$, where `e = Module.End.projLeftIdempotent R M` is
the projection idempotent onto the `R`-summand. -/
def stableEndRingEquivQuotSpanIdempotent :
    StableEnd R M ≃+*
      (TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.Quotient :=
  (stableEndRingEquivProdProjective R M R).symm.trans <|
    RingCon.congr (RingEquiv.refl _) <|
      congrArg TwoSidedIdeal.ringCon
        (Module.End.span_projLeftIdempotent_eq_freeFactoringIdeal R M).symm

/-- Action of `Module.stableEndRingEquivQuotSpanIdempotent` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndRingEquivQuotSpanIdempotent_mk (ψ : Module.End R M) :
    stableEndRingEquivQuotSpanIdempotent R M (stableEndMk R M ψ) =
      (TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.mk'
        ((LinearMap.inr R R M).comp (ψ.comp (LinearMap.snd R R M))) :=
  rfl

/-- Inverse action of `Module.stableEndRingEquivQuotSpanIdempotent` on classes in
`End_R(R × M) / ⟨e⟩`. -/
theorem stableEndRingEquivQuotSpanIdempotent_symm_mk (φ : Module.End R (R × M)) :
    (stableEndRingEquivQuotSpanIdempotent R M).symm
        ((TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.mk' φ) =
      stableEndMk R M ((LinearMap.snd R R M).comp (φ.comp (LinearMap.inr R R M))) :=
  rfl

variable (k : Type*) [CommSemiring k] [Algebra k R]
  [Module k M] [SMulCommClass R k M] [IsScalarTower k R M]

/-- **Fundamental contraction-algebra `k`-algebra isomorphism**: for a commutative semiring `k`,
a `k`-algebra `R`, and a finitely generated left `R`-module `M` carrying a compatible `k`-action
(in particular `k = R` when `R` is commutative), `Module.StableEnd R M` is isomorphic as a
`k`-algebra to $\mathrm{End}_R(R \times M) / \langle e \rangle$. -/
def stableEndAlgEquivQuotSpanIdempotent :
    StableEnd R M ≃ₐ[k]
      (TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.Quotient :=
  have : SMulCommClass R k R := SMulCommClass.symm k R R
  (stableEndAlgEquivProdProjective R M R k).symm.trans <|
    RingCon.congrₐ k (AlgEquiv.refl) <|
      congrArg TwoSidedIdeal.ringCon
        (Module.End.span_projLeftIdempotent_eq_freeFactoringIdeal R M).symm

/-- Action of `Module.stableEndAlgEquivQuotSpanIdempotent` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndAlgEquivQuotSpanIdempotent_mk (ψ : Module.End R M) :
    stableEndAlgEquivQuotSpanIdempotent R M k (stableEndMk R M ψ) =
      (TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.mk'
        ((LinearMap.inr R R M).comp (ψ.comp (LinearMap.snd R R M))) :=
  rfl

/-- Inverse action of `Module.stableEndAlgEquivQuotSpanIdempotent` on classes in
`End_R(R × M) / ⟨e⟩`. -/
theorem stableEndAlgEquivQuotSpanIdempotent_symm_mk (φ : Module.End R (R × M)) :
    (stableEndAlgEquivQuotSpanIdempotent R M k).symm
        ((TwoSidedIdeal.span {Module.End.projLeftIdempotent R M}).ringCon.mk' φ) =
      stableEndMk R M ((LinearMap.snd R R M).comp (φ.comp (LinearMap.inr R R M))) :=
  rfl

end ContractionEquiv

/-! ### Nontrivial and sharpness witnesses -/

section Witnesses

/-- Over any ring `R`, the free module `R` has `freeFactoringIdeal R R = ⊤`. -/
theorem freeFactoringIdeal_self_eq_top (R : Type*) [Ring R] :
    Module.End.freeFactoringIdeal R R = ⊤ :=
  (Module.End.freeFactoringIdeal_eq_top_iff R R).mpr inferInstance

/-- Over any nontrivial ring `R`, `freeFactoringIdeal R R` is nonzero (`≠ ⊥`). -/
theorem freeFactoringIdeal_self_ne_bot (R : Type*) [Ring R] [Nontrivial R] :
    Module.End.freeFactoringIdeal R R ≠ ⊥ := by
  intro h
  have h1 : (1 : Module.End R R) ∈ (⊥ : TwoSidedIdeal (Module.End R R)) := by
    rw [← h, freeFactoringIdeal_self_eq_top]
    trivial
  have hzero : (1 : Module.End R R) = 0 := h1
  have : (1 : R) = 0 := by simpa using LinearMap.congr_fun hzero 1
  exact one_ne_zero this

/-- Over any ring `R`, the stable endomorphism ring `Module.StableEnd R R` is subsingleton. -/
theorem subsingleton_stableEnd_self (R : Type*) [Ring R] :
    Subsingleton (StableEnd R R) :=
  (subsingleton_stableEnd_iff_projective R R).mpr inferInstance

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Over `ℤ`, no nonzero endomorphism of `ZMod 2` factors through a free `ℤ`-module, so
`Module.End.freeFactoringIdeal ℤ (ZMod 2) = ⊥`. -/
theorem freeFactoringIdeal_int_zmod_two :
    Module.End.freeFactoringIdeal ℤ (ZMod 2) = ⊥ := by
  ext f
  rw [Module.End.mem_freeFactoringIdeal]
  change f.FactorsThroughFree ↔ f = 0
  constructor
  · rintro ⟨ι, g, h, rfl⟩
    have hg1 : g 1 = 0 := by
      ext i
      have h2 : (2 : ℤ) • g 1 = 0 := by
        rw [← map_smul]
        have hz : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
        rw [hz, map_zero]
      have hi : (2 : ℤ) * (g 1) i = 0 := by
        have hval := congrArg (fun v : ι →₀ ℤ ↦ v i) h2
        simpa [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hval
      exact (mul_eq_zero.mp hi).resolve_left (by decide)
    refine LinearMap.ext fun x ↦ ?_
    rcases zmod_two_eq_zero_or_one x with rfl | rfl
    · simp
    · change h (g 1) = 0
      rw [hg1, map_zero]
  · rintro rfl
    exact LinearMap.FactorsThroughFree.zero

/-- The identity on `ZMod 2` does not factor through a free `ℤ`-module. -/
theorem not_factorsThroughFree_id_int_zmod_two :
    ¬ (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2).FactorsThroughFree := by
  intro h
  have hmem : (1 : Module.End ℤ (ZMod 2)) ∈ (⊥ : TwoSidedIdeal (Module.End ℤ (ZMod 2))) := by
    rw [← freeFactoringIdeal_int_zmod_two, Module.End.mem_freeFactoringIdeal]
    exact h
  have h0 : (1 : Module.End ℤ (ZMod 2)) = 0 := hmem
  have : (1 : ZMod 2) = 0 := by simpa using LinearMap.congr_fun h0 1
  exact one_ne_zero this

/-- Explicit ring equivalence `Module.StableEnd ℤ (ZMod 2) ≃+* ZMod 2`. -/
def stableEndIntZModTwoRingEquiv : StableEnd ℤ (ZMod 2) ≃+* ZMod 2 :=
  let evalHom : Module.End ℤ (ZMod 2) →+* ZMod 2 :=
    { toFun := fun f ↦ f 1
      map_one' := rfl
      map_mul' := fun f g ↦ by
        change f (g 1) = f 1 * g 1
        rcases zmod_two_eq_zero_or_one (g 1) with h | h <;> rw [h] <;> simp
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let mulHom : ZMod 2 →+* Module.End ℤ (ZMod 2) :=
    { toFun := fun a ↦
        { toFun := fun x ↦ a * x
          map_add' := mul_add a
          map_smul' := fun n x ↦ by
            simp only [zsmul_eq_mul, RingHom.id_apply]
            ring }
      map_one' := LinearMap.ext fun x ↦ one_mul x
      map_mul' := fun a b ↦ LinearMap.ext fun x ↦ mul_assoc a b x
      map_zero' := LinearMap.ext fun x ↦ zero_mul x
      map_add' := fun a b ↦ LinearMap.ext fun x ↦ add_mul a b x }
  let toFun : StableEnd ℤ (ZMod 2) →+* ZMod 2 :=
    stableEndLift ℤ (ZMod 2) evalHom fun f hf ↦ by
      have hf0 : f = 0 := by
        have hmem : f ∈ (⊥ : TwoSidedIdeal (Module.End ℤ (ZMod 2))) := by
          rw [← freeFactoringIdeal_int_zmod_two, Module.End.mem_freeFactoringIdeal]
          exact hf
        exact hmem
      rw [hf0, map_zero]
  let invFun : ZMod 2 →+* StableEnd ℤ (ZMod 2) := (stableEndMk ℤ (ZMod 2)).comp mulHom
  { toFun := toFun
    invFun := invFun
    left_inv := fun x ↦ by
      induction x using stableEnd_induction_on with | h f =>
        change stableEndMk ℤ (ZMod 2) (mulHom (f 1)) = stableEndMk ℤ (ZMod 2) f
        congr 1
        refine LinearMap.ext fun y ↦ ?_
        rcases zmod_two_eq_zero_or_one y with rfl | rfl <;> simp [mulHom]
    right_inv := fun a ↦ by
      change (mulHom a) 1 = a
      simp [mulHom]
    map_mul' := toFun.map_mul
    map_add' := toFun.map_add }

/-- Evaluation of `Module.stableEndIntZModTwoRingEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndIntZModTwoRingEquiv_mk (f : Module.End ℤ (ZMod 2)) :
    stableEndIntZModTwoRingEquiv (stableEndMk ℤ (ZMod 2) f) = f 1 :=
  rfl

/-- `Module.StableEnd ℤ (ZMod 2)` is nontrivial. -/
theorem nontrivial_stableEnd_int_zmod_two : Nontrivial (StableEnd ℤ (ZMod 2)) :=
  stableEndIntZModTwoRingEquiv.symm.injective.nontrivial

/-- Explicit ring equivalence `Module.StableEnd ℤ (ℤ × ZMod 2) ≃+* ZMod 2`. -/
def stableEndIntProdZModTwoRingEquiv : StableEnd ℤ (ℤ × ZMod 2) ≃+* ZMod 2 :=
  (stableEndRingEquivProdProjective ℤ (ZMod 2) ℤ).trans stableEndIntZModTwoRingEquiv

/-- Evaluation of `Module.stableEndIntProdZModTwoRingEquiv` on classes `Module.stableEndMk`. -/
@[simp]
theorem stableEndIntProdZModTwoRingEquiv_mk (φ : Module.End ℤ (ℤ × ZMod 2)) :
    stableEndIntProdZModTwoRingEquiv (stableEndMk ℤ (ℤ × ZMod 2) φ) = (φ (0, 1)).2 :=
  rfl

/-- Over `ℤ`, the factoring ideal of `ℤ × ZMod 2` lies strictly between `⊥` and `⊤`. -/
theorem bot_lt_freeFactoringIdeal_int_prod_zmod_two_lt_top :
    ⊥ < Module.End.freeFactoringIdeal ℤ (ℤ × ZMod 2) ∧
      Module.End.freeFactoringIdeal ℤ (ℤ × ZMod 2) < ⊤ := by
  constructor
  · rw [bot_lt_iff_ne_bot]
    intro h
    have hmem : Module.End.projLeftIdempotent ℤ (ZMod 2) ∈
        (⊥ : TwoSidedIdeal (Module.End ℤ (ℤ × ZMod 2))) := by
      rw [← h, Module.End.mem_freeFactoringIdeal]
      exact Module.End.projLeftIdempotent_factorsThroughFree ℤ (ZMod 2)
    have h0 : Module.End.projLeftIdempotent ℤ (ZMod 2) = 0 := hmem
    have : ((1 : ℤ), (0 : ZMod 2)) = (0, 0) := by
      simpa using LinearMap.congr_fun h0 (1, 0)
    exact one_ne_zero (congrArg Prod.fst this)
  · rw [lt_top_iff_ne_top]
    intro h
    have hproj : Module.Projective ℤ (ℤ × ZMod 2) :=
      (Module.End.freeFactoringIdeal_eq_top_iff ℤ (ℤ × ZMod 2)).mp h
    have hsub : Subsingleton (StableEnd ℤ (ℤ × ZMod 2)) :=
      (subsingleton_stableEnd_iff_projective ℤ (ℤ × ZMod 2)).mpr hproj
    have hnt : Nontrivial (StableEnd ℤ (ℤ × ZMod 2)) :=
      stableEndIntProdZModTwoRingEquiv.symm.injective.nontrivial
    exact not_subsingleton (StableEnd ℤ (ℤ × ZMod 2)) hsub

end Witnesses

end Module
