module

public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LowDimTopology.Bordered.TypeD

import PaperLib.Algebra.Homology.LinearContraction

/-!
# Homotopy Category and Box-Tensor Homology Equivalences of Type `D` Structures

This module bridges `TauCeti.LowDimTopology.Bordered.TypeD` and
`TauCeti.Algebra.Homology.SquareZero` to develop chain-homotopy invariance for square-zero
endomorphisms, the morphism homotopy category and bundled `TypeDHomotopyEquiv` of bordered type `D`
structures, functoriality and homotopy invariance on restricted box tensor products `M ⊠ N`, and
Gaussian-elimination versus zero-differential witnesses over `ZMod 2`.

## Main declarations

* `LinearMap.homologyMap_eq_of_sub_eq_add`, `LinearMap.homologyMap_eq_of_add_eq_add`: chain
  homotopy invariance of `LinearMap.homologyMap` in general and in characteristic two.
* `LinearMap.homologyEquivOfChainHomotopy`, `LinearMap.homologyEquivOfChainHomotopyCharTwo`:
  `S`-linear homology equivalences induced by chain homotopy equivalences.
* `TauCeti.TypeDStructure.IsHomomorphism`, `TauCeti.TypeDStructure.AreHomotopic`,
  `TauCeti.TypeDHomotopyEquiv`: homomorphisms, chain homotopies, and bundled homotopy equivalences
  of type `D` structures, with `refl`, `symm`, and `trans`.
* `TauCeti.TypeDStructure.boxTensorMap`, `TauCeti.TypeDStructure.boxTensorHomologyMap`,
  `TauCeti.TypeDHomotopyEquiv.boxTensorHomologyEquiv`: restricted box-tensor maps, functorial
  homology maps, and induced homology equivalences.
* `TauCeti.TypeDStructure.emptyZModTwo`, `TauCeti.TypeDStructure.acyclicFinTwoZModTwo`,
  `TauCeti.TypeDStructure.zeroDiffFinTwoZModTwo`,
  `TauCeti.TypeDStructure.acyclicFinTwoZModTwoHomotopyEquivEmpty`,
  `TauCeti.TypeDStructure.not_nonempty_typeDHomotopyEquiv_zeroDiffFinTwoZModTwo_empty`,
  `TauCeti.TypeDStructure.not_nonempty_typeDHomotopyEquiv_acyclic_zeroDiffFinTwoZModTwo`,
  `TauCeti.TypeDStructure.exists_isHomomorphism_and_not_isHomomorphism_finTwo`,
  `TauCeti.TypeDStructure.exists_areHomotopic_and_not_areHomotopic_finTwo`: Gaussian-elimination
  and non-vacuity witnesses on `Fin 2` over `ZMod 2`.
-/

@[expose] public section

open MulOpposite

/-! ### Chain homotopy invariance on `LinearMap.homology` -/

namespace LinearMap

section Homotopy

variable {S M N : Type*} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {d : M →ₗ[S] M} {e : N →ₗ[S] N}

/-- Chain-homotopic chain maps `f, g : (M, d) → (N, e)` satisfying `f - g = e ∘ h + h ∘ d`
induce identical maps on homology. -/
theorem homologyMap_eq_of_sub_eq_add {f g : M →ₗ[S] N} (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0)
    (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ d = e ∘ₗ g) (h : M →ₗ[S] N)
    (hh : ∀ m, f m - g m = e (h m) + h (d m)) :
    homologyMap f hd he hf = homologyMap g hd he hg :=
  AreDiffHomotopic.homologyMap_eq hd he hf hg (areDiffHomotopic_iff.mpr ⟨h, LinearMap.ext hh⟩)

/-- Over a ring of characteristic two, chain maps `f, g : (M, d) → (N, e)` satisfying
`f + g = e ∘ h + h ∘ d` induce identical maps on homology. -/
theorem homologyMap_eq_of_add_eq_add [CharP S 2] {f g : M →ₗ[S] N} (hd : d ∘ₗ d = 0)
    (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ d = e ∘ₗ g) (h : M →ₗ[S] N)
    (hh : ∀ m, f m + g m = e (h m) + h (d m)) :
    homologyMap f hd he hf = homologyMap g hd he hg := by
  refine homologyMap_eq_of_sub_eq_add hd he hf hg h fun m ↦ ?_
  have hneg : -g m = g m :=
    (eq_neg_of_add_eq_zero_left (TauCeti.add_self_eq_zero_of_charTwo S (g m))).symm
  rw [sub_eq_add_neg, hneg, hh]

/-- The `S`-linear equivalence on homology induced by mutually chain-homotopy inverse chain maps
`f : (M, d) → (N, e)` and `g : (N, e) → (M, d)`. -/
noncomputable def homologyEquivOfChainHomotopy (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) - m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) - n = e (h₂ n) + h₂ (e n)) :
    d.homology hd ≃ₗ[S] e.homology he :=
  LinearEquiv.ofLinearMap (homologyMap f hd he hf) (homologyMap g he hd hg)
    (by
      rw [homologyMap_comp_homologyMap,
        homologyMap_eq_of_sub_eq_add (g := LinearMap.id) he he _ rfl h₂ hh₂, homologyMap_id])
    (by
      rw [homologyMap_comp_homologyMap,
        homologyMap_eq_of_sub_eq_add (g := LinearMap.id) hd hd _ rfl h₁ hh₁, homologyMap_id])

/-- Forward evaluation of `LinearMap.homologyEquivOfChainHomotopy` coincides with
`LinearMap.homologyMap f`. -/
theorem homologyEquivOfChainHomotopy_apply (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) - m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) - n = e (h₂ n) + h₂ (e n)) (c : d.homology hd) :
    homologyEquivOfChainHomotopy f g hd he hf hg h₁ h₂ hh₁ hh₂ c = homologyMap f hd he hf c := by
  simp [homologyEquivOfChainHomotopy]

/-- Action of `LinearMap.homologyEquivOfChainHomotopy` on the homology class of a cycle `z`. -/
@[simp]
theorem homologyEquivOfChainHomotopy_mk (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) - m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) - n = e (h₂ n) + h₂ (e n)) (z : ker d) :
    homologyEquivOfChainHomotopy f g hd he hf hg h₁ h₂ hh₁ hh₂ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf z.2⟩ := by
  simp [homologyEquivOfChainHomotopy_apply]

/-- Inverse evaluation of `LinearMap.homologyEquivOfChainHomotopy` coincides with
`LinearMap.homologyMap g`. -/
theorem homologyEquivOfChainHomotopy_symm_apply (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) - m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) - n = e (h₂ n) + h₂ (e n)) (c : e.homology he) :
    (homologyEquivOfChainHomotopy f g hd he hf hg h₁ h₂ hh₁ hh₂).symm c =
      homologyMap g he hd hg c := by
  simp [homologyEquivOfChainHomotopy]

/-- Action of `(LinearMap.homologyEquivOfChainHomotopy ...).symm` on the homology class of a
cycle `z`. -/
@[simp]
theorem homologyEquivOfChainHomotopy_symm_mk (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) - m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) - n = e (h₂ n) + h₂ (e n)) (z : ker e) :
    (homologyEquivOfChainHomotopy f g hd he hf hg h₁ h₂ hh₁ hh₂).symm (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨g z, map_mem_ker_of_comp_eq (d := e) (e := d) g hg z.2⟩ := by
  simp [homologyEquivOfChainHomotopy_symm_apply]

/-- Characteristic-two specialization of `LinearMap.homologyEquivOfChainHomotopy` using sign-free
chain homotopies `g (f m) + m = d (h₁ m) + h₁ (d m)` and `f (g n) + n = e (h₂ n) + h₂ (e n)`. -/
noncomputable def homologyEquivOfChainHomotopyCharTwo [CharP S 2] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) + m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) + n = e (h₂ n) + h₂ (e n)) :
    d.homology hd ≃ₗ[S] e.homology he :=
  homologyEquivOfChainHomotopy f g hd he hf hg h₁ h₂
    (fun m ↦ by
      have hneg : -m = m :=
        (eq_neg_of_add_eq_zero_left (TauCeti.add_self_eq_zero_of_charTwo S m)).symm
      rw [sub_eq_add_neg, hneg, hh₁])
    (fun n ↦ by
      have hneg : -n = n :=
        (eq_neg_of_add_eq_zero_left (TauCeti.add_self_eq_zero_of_charTwo S n)).symm
      rw [sub_eq_add_neg, hneg, hh₂])

/-- Forward evaluation of `LinearMap.homologyEquivOfChainHomotopyCharTwo` coincides with
`LinearMap.homologyMap f`. -/
theorem homologyEquivOfChainHomotopyCharTwo_apply [CharP S 2] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) + m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) + n = e (h₂ n) + h₂ (e n)) (c : d.homology hd) :
    homologyEquivOfChainHomotopyCharTwo f g hd he hf hg h₁ h₂ hh₁ hh₂ c =
      homologyMap f hd he hf c := by
  simp [homologyEquivOfChainHomotopyCharTwo, homologyEquivOfChainHomotopy_apply]

/-- Action of `LinearMap.homologyEquivOfChainHomotopyCharTwo` on the homology class of a
cycle `z`. -/
@[simp]
theorem homologyEquivOfChainHomotopyCharTwo_mk [CharP S 2] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) + m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) + n = e (h₂ n) + h₂ (e n)) (z : ker d) :
    homologyEquivOfChainHomotopyCharTwo f g hd he hf hg h₁ h₂ hh₁ hh₂ (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f z, map_mem_ker_of_comp_eq (d := d) (e := e) f hf z.2⟩ := by
  simp [homologyEquivOfChainHomotopyCharTwo_apply]

/-- Inverse evaluation of `LinearMap.homologyEquivOfChainHomotopyCharTwo` coincides with
`LinearMap.homologyMap g`. -/
theorem homologyEquivOfChainHomotopyCharTwo_symm_apply [CharP S 2] (f : M →ₗ[S] N)
    (g : N →ₗ[S] M) (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f)
    (hg : g ∘ₗ e = d ∘ₗ g) (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) + m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) + n = e (h₂ n) + h₂ (e n)) (c : e.homology he) :
    (homologyEquivOfChainHomotopyCharTwo f g hd he hf hg h₁ h₂ hh₁ hh₂).symm c =
      homologyMap g he hd hg c := by
  simp [homologyEquivOfChainHomotopyCharTwo, homologyEquivOfChainHomotopy_symm_apply]

/-- Action of `(LinearMap.homologyEquivOfChainHomotopyCharTwo ...).symm` on the homology class of
a cycle `z`. -/
@[simp]
theorem homologyEquivOfChainHomotopyCharTwo_symm_mk [CharP S 2] (f : M →ₗ[S] N) (g : N →ₗ[S] M)
    (hd : d ∘ₗ d = 0) (he : e ∘ₗ e = 0) (hf : f ∘ₗ d = e ∘ₗ f) (hg : g ∘ₗ e = d ∘ₗ g)
    (h₁ : M →ₗ[S] M) (h₂ : N →ₗ[S] N)
    (hh₁ : ∀ m, g (f m) + m = d (h₁ m) + h₁ (d m))
    (hh₂ : ∀ n, f (g n) + n = e (h₂ n) + h₂ (e n)) (z : ker e) :
    (homologyEquivOfChainHomotopyCharTwo f g hd he hf hg h₁ h₂ hh₁ hh₂).symm
        (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨g z, map_mem_ker_of_comp_eq (d := e) (e := d) g hg z.2⟩ := by
  simp [homologyEquivOfChainHomotopyCharTwo_symm_apply]

end Homotopy

end LinearMap

/-! ### Homomorphisms, homotopies, and homotopy equivalences of type `D` structures -/

namespace TauCeti

namespace TypeDStructure

section MorphismCategory

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' X'' : Type*} [Fintype X] [Fintype X'] [Fintype X'']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}

/-- A matrix `F : Matrix X X' A` is a **homomorphism** of type `D` structures from `N` to `N'` if
it is compatible with the generator idempotents (`F ∈ morphisms N N'`) and is a cycle for
`morphismDifferential N N'`. -/
def IsHomomorphism (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F : Matrix X X' A) : Prop :=
  F ∈ morphisms N N' ∧ morphismDifferential N N' F = 0

/-- Definitional equation unfolding `IsHomomorphism N N' F`. -/
theorem isHomomorphism_def (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F : Matrix X X' A) :
    IsHomomorphism N N' F = (F ∈ morphisms N N' ∧ morphismDifferential N N' F = 0) :=
  rfl

/-- Characterization of `IsHomomorphism N N' F` as membership in `morphisms N N'` together with
vanishing `morphismDifferential N N' F`. -/
@[simp, grind =]
theorem isHomomorphism_iff {F : Matrix X X' A} :
    IsHomomorphism N N' F ↔ F ∈ morphisms N N' ∧ morphismDifferential N N' F = 0 :=
  Iff.rfl

/-- A homomorphism of type `D` structures belongs to `morphisms N N'`. -/
theorem IsHomomorphism.mem_morphisms {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    F ∈ morphisms N N' :=
  hF.1

/-- A homomorphism of type `D` structures has vanishing `morphismDifferential`. -/
theorem IsHomomorphism.morphismDifferential_eq_zero {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) : morphismDifferential N N' F = 0 :=
  hF.2

/-- The zero matrix is a homomorphism of type `D` structures. -/
theorem isHomomorphism_zero (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X') :
    IsHomomorphism N N' 0 :=
  ⟨zero_mem _, map_zero _⟩

/-- Homomorphisms of type `D` structures are closed under addition. -/
theorem IsHomomorphism.add {F G : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (hG : IsHomomorphism N N' G) : IsHomomorphism N N' (F + G) :=
  ⟨add_mem hF.1 hG.1, by rw [map_add, hF.2, hG.2, add_zero]⟩

/-- Homomorphisms of type `D` structures are closed under negation. -/
theorem IsHomomorphism.neg {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    IsHomomorphism N N' (-F) :=
  ⟨neg_mem hF.1, by rw [map_neg, hF.2, neg_zero]⟩

/-- Homomorphisms of type `D` structures are closed under subtraction. -/
theorem IsHomomorphism.sub {F G : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (hG : IsHomomorphism N N' G) : IsHomomorphism N N' (F - G) :=
  ⟨sub_mem hF.1 hG.1, by rw [map_sub, hF.2, hG.2, sub_zero]⟩

/-- Homomorphisms of type `D` structures are closed under `R`-scalar multiplication. -/
theorem IsHomomorphism.smul {F : Matrix X X' A} (r : R) (hF : IsHomomorphism N N' F) :
    IsHomomorphism N N' (r • F) :=
  ⟨Submodule.smul_mem _ r hF.1, by rw [map_smul, hF.2, smul_zero]⟩

/-- When the `ι s` are idempotent cycles, the diagonal identity matrix `N.idMorphism` is a
homomorphism of type `D` structures in characteristic two. -/
theorem isHomomorphism_idMorphism [CharP R 2] [DecidableEq X] (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) :
    IsHomomorphism N N N.idMorphism :=
  ⟨idMorphism_mem_morphisms N hι_idem, morphismDifferential_idMorphism N hι_cyc⟩

/-- Homomorphisms of type `D` structures compose via matrix multiplication over an ungraded
differential algebra in characteristic two. -/
theorem IsHomomorphism.mul [CharP R 2] (hd : IsUngradedDGAlgebra d) {F : Matrix X X' A}
    {G : Matrix X' X'' A} (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N' N'' G) :
    IsHomomorphism N N'' (F * G) :=
  ⟨mul_mem_morphisms hF.1 hG.1, by
    rw [morphismDifferential_mul hd, hF.2, hG.2, Matrix.zero_mul, Matrix.mul_zero, add_zero]⟩

/-- Two matrices `F, G : Matrix X X' A` are **chain homotopic** as type `D` morphisms from `N` to
`N'` if `F + G = morphismDifferential N N' H` for some morphism `H ∈ morphisms N N'`. -/
def AreHomotopic (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F G : Matrix X X' A) : Prop :=
  ∃ H ∈ morphisms N N', morphismDifferential N N' H = F + G

/-- Definitional equation unfolding `AreHomotopic N N' F G`. -/
theorem areHomotopic_def (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F G : Matrix X X' A) :
    AreHomotopic N N' F G = ∃ H ∈ morphisms N N', morphismDifferential N N' H = F + G :=
  rfl

/-- Characterization of `AreHomotopic N N' F G` via existence of a morphism `H ∈ morphisms N N'`
satisfying `morphismDifferential N N' H = F + G`. -/
@[simp, grind =]
theorem areHomotopic_iff {F G : Matrix X X' A} :
    AreHomotopic N N' F G ↔ ∃ H ∈ morphisms N N', morphismDifferential N N' H = F + G :=
  Iff.rfl

/-- Reflexivity of `TauCeti.TypeDStructure.AreHomotopic` in characteristic two. -/
theorem AreHomotopic.refl [CharP R 2] (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X')
    (F : Matrix X X' A) : AreHomotopic N N' F F :=
  ⟨0, zero_mem _, by rw [map_zero, add_self_eq_zero_of_charTwo R]⟩

/-- Symmetry of `TauCeti.TypeDStructure.AreHomotopic`. -/
theorem AreHomotopic.symm {F G : Matrix X X' A} (h : AreHomotopic N N' F G) :
    AreHomotopic N N' G F := by
  obtain ⟨H, hHm, hHd⟩ := h
  exact ⟨H, hHm, by rw [add_comm, hHd]⟩

/-- Transitivity of `TauCeti.TypeDStructure.AreHomotopic` in characteristic two. -/
theorem AreHomotopic.trans [CharP R 2] {F G K : Matrix X X' A} (h₁ : AreHomotopic N N' F G)
    (h₂ : AreHomotopic N N' G K) : AreHomotopic N N' F K := by
  obtain ⟨H₁, hH₁m, hH₁d⟩ := h₁
  obtain ⟨H₂, hH₂m, hH₂d⟩ := h₂
  refine ⟨H₁ + H₂, add_mem hH₁m hH₂m, ?_⟩
  rw [map_add, hH₁d, hH₂d]
  calc
    (F + G) + (G + K) = (G + G) + (F + K) := by abel
    _ = F + K := by rw [add_self_eq_zero_of_charTwo R, zero_add]

/-- Addition of morphisms preserves chain homotopy. -/
theorem AreHomotopic.add {F₁ G₁ F₂ G₂ : Matrix X X' A} (h₁ : AreHomotopic N N' F₁ G₁)
    (h₂ : AreHomotopic N N' F₂ G₂) : AreHomotopic N N' (F₁ + F₂) (G₁ + G₂) := by
  obtain ⟨H₁, hH₁m, hH₁d⟩ := h₁
  obtain ⟨H₂, hH₂m, hH₂d⟩ := h₂
  refine ⟨H₁ + H₂, add_mem hH₁m hH₂m, ?_⟩
  rw [map_add, hH₁d, hH₂d]
  abel

/-- Left multiplication by a type `D` homomorphism preserves chain homotopy of morphisms. -/
theorem AreHomotopic.mul_left [CharP R 2] (hd : IsUngradedDGAlgebra d) {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) {G₁ G₂ : Matrix X' X'' A} (hG : AreHomotopic N' N'' G₁ G₂) :
    AreHomotopic N N'' (F * G₁) (F * G₂) := by
  obtain ⟨H, hHm, hHd⟩ := hG
  refine ⟨F * H, mul_mem_morphisms hF.1 hHm, ?_⟩
  rw [morphismDifferential_mul hd, hF.2, hHd, Matrix.zero_mul, zero_add, Matrix.mul_add]

/-- Right multiplication by a type `D` homomorphism preserves chain homotopy of morphisms. -/
theorem AreHomotopic.mul_right [CharP R 2] (hd : IsUngradedDGAlgebra d) {F₁ F₂ : Matrix X X' A}
    (hF : AreHomotopic N N' F₁ F₂) {G : Matrix X' X'' A} (hG : IsHomomorphism N' N'' G) :
    AreHomotopic N N'' (F₁ * G) (F₂ * G) := by
  obtain ⟨H, hHm, hHd⟩ := hF
  refine ⟨H * G, mul_mem_morphisms hHm hG.1, ?_⟩
  rw [morphismDifferential_mul hd, hHd, hG.2, Matrix.mul_zero, add_zero, Matrix.add_mul]

end MorphismCategory

end TypeDStructure

section TypeDHomotopyEquiv

open TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' X'' : Type*} [Fintype X] [Fintype X'] [Fintype X'']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}

/-- A bundled **homotopy equivalence** between type `D` structures `N` and `N'`, consisting of
mutually homotopy-inverse homomorphisms `toMatrix` and `invMatrix` together with explicit
contracting homotopies `homotopyLeft` and `homotopyRight`. -/
structure TypeDHomotopyEquiv [DecidableEq X] [DecidableEq X']
    (N : TypeDStructure d ι X) (N' : TypeDStructure d ι X') where
  /-- The forward type `D` homomorphism matrix from `N` to `N'`. -/
  toMatrix : Matrix X X' A
  /-- The inverse type `D` homomorphism matrix from `N'` to `N`. -/
  invMatrix : Matrix X' X A
  /-- The morphism witnessing the chain homotopy `toMatrix * invMatrix ≃ N.idMorphism`. -/
  homotopyLeft : Matrix X X A
  /-- The morphism witnessing the chain homotopy `invMatrix * toMatrix ≃ N'.idMorphism`. -/
  homotopyRight : Matrix X' X' A
  /-- `toMatrix` is a homomorphism of type `D` structures. -/
  isHomomorphism_toMatrix : IsHomomorphism N N' toMatrix
  /-- `invMatrix` is a homomorphism of type `D` structures. -/
  isHomomorphism_invMatrix : IsHomomorphism N' N invMatrix
  /-- `homotopyLeft` is compatible with the idempotents of `N`. -/
  homotopyLeft_mem : homotopyLeft ∈ morphisms N N
  /-- `homotopyRight` is compatible with the idempotents of `N'`. -/
  homotopyRight_mem : homotopyRight ∈ morphisms N' N'
  /-- The composite `toMatrix * invMatrix` differs from `N.idMorphism` by `∂ homotopyLeft`. -/
  mul_inv_add_id : toMatrix * invMatrix + N.idMorphism = morphismDifferential N N homotopyLeft
  /-- The composite `invMatrix * toMatrix` differs from `N'.idMorphism` by `∂ homotopyRight`. -/
  inv_mul_add_id : invMatrix * toMatrix + N'.idMorphism = morphismDifferential N' N' homotopyRight

namespace TypeDHomotopyEquiv

/-- Two homotopy equivalences of type `D` structures are equal if their forward, inverse, and
left/right homotopy matrices coincide. -/
@[ext (iff := false)]
protected theorem ext [DecidableEq X] [DecidableEq X']
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
    {x y : TypeDHomotopyEquiv N N'}
    (h₁ : x.toMatrix = y.toMatrix) (h₂ : x.invMatrix = y.invMatrix)
    (h₃ : x.homotopyLeft = y.homotopyLeft) (h₄ : x.homotopyRight = y.homotopyRight) :
    x = y := by
  cases x
  cases y
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

/-- Two homotopy equivalences of type `D` structures are equal if and only if their forward,
inverse, and left/right homotopy matrices coincide. -/
protected theorem ext_iff [DecidableEq X] [DecidableEq X']
    {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
    {x y : TypeDHomotopyEquiv N N'} :
    x = y ↔ x.toMatrix = y.toMatrix ∧ x.invMatrix = y.invMatrix ∧
      x.homotopyLeft = y.homotopyLeft ∧ x.homotopyRight = y.homotopyRight :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ TypeDHomotopyEquiv.ext h₁ h₂ h₃ h₄⟩

section Refl

variable [DecidableEq X]

/-- The identity homotopy equivalence of a type `D` structure when the `ι s` are idempotent
cycles in characteristic two. -/
def refl [CharP R 2] (N : TypeDStructure d ι X) (hι_idem : ∀ s, IsIdempotentElem (ι s))
    (hι_cyc : ∀ s, d (ι s) = 0) : TypeDHomotopyEquiv N N where
  toMatrix := N.idMorphism
  invMatrix := N.idMorphism
  homotopyLeft := 0
  homotopyRight := 0
  isHomomorphism_toMatrix := isHomomorphism_idMorphism N hι_idem hι_cyc
  isHomomorphism_invMatrix := isHomomorphism_idMorphism N hι_idem hι_cyc
  homotopyLeft_mem := zero_mem _
  homotopyRight_mem := zero_mem _
  mul_inv_add_id := by
    rw [idMorphism_mul (idMorphism_mem_morphisms N hι_idem),
      add_self_eq_zero_of_charTwo R, map_zero]
  inv_mul_add_id := by
    rw [idMorphism_mul (idMorphism_mem_morphisms N hι_idem),
      add_self_eq_zero_of_charTwo R, map_zero]

/-- The forward matrix of `TypeDHomotopyEquiv.refl` is `N.idMorphism`. -/
@[simp]
theorem refl_toMatrix [CharP R 2] (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) :
    (refl N hι_idem hι_cyc).toMatrix = N.idMorphism := rfl

/-- The inverse matrix of `TypeDHomotopyEquiv.refl` is `N.idMorphism`. -/
@[simp]
theorem refl_invMatrix [CharP R 2] (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) :
    (refl N hι_idem hι_cyc).invMatrix = N.idMorphism := rfl

/-- The left homotopy matrix of `TypeDHomotopyEquiv.refl` is `0`. -/
@[simp]
theorem refl_homotopyLeft [CharP R 2] (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) :
    (refl N hι_idem hι_cyc).homotopyLeft = 0 := rfl

/-- The right homotopy matrix of `TypeDHomotopyEquiv.refl` is `0`. -/
@[simp]
theorem refl_homotopyRight [CharP R 2] (N : TypeDStructure d ι X)
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) :
    (refl N hι_idem hι_cyc).homotopyRight = 0 := rfl

end Refl

section Symm

variable [DecidableEq X] [DecidableEq X']

/-- `e.toMatrix * e.invMatrix` is chain homotopic to `N.idMorphism`. -/
theorem areHomotopic_mul_inv (e : TypeDHomotopyEquiv N N') :
    AreHomotopic N N (e.toMatrix * e.invMatrix) N.idMorphism :=
  ⟨e.homotopyLeft, e.homotopyLeft_mem, e.mul_inv_add_id.symm⟩

/-- `e.invMatrix * e.toMatrix` is chain homotopic to `N'.idMorphism`. -/
theorem areHomotopic_inv_mul (e : TypeDHomotopyEquiv N N') :
    AreHomotopic N' N' (e.invMatrix * e.toMatrix) N'.idMorphism :=
  ⟨e.homotopyRight, e.homotopyRight_mem, e.inv_mul_add_id.symm⟩

/-- Symmetry of homotopy equivalences of type `D` structures. -/
def symm (e : TypeDHomotopyEquiv N N') : TypeDHomotopyEquiv N' N where
  toMatrix := e.invMatrix
  invMatrix := e.toMatrix
  homotopyLeft := e.homotopyRight
  homotopyRight := e.homotopyLeft
  isHomomorphism_toMatrix := e.isHomomorphism_invMatrix
  isHomomorphism_invMatrix := e.isHomomorphism_toMatrix
  homotopyLeft_mem := e.homotopyRight_mem
  homotopyRight_mem := e.homotopyLeft_mem
  mul_inv_add_id := e.inv_mul_add_id
  inv_mul_add_id := e.mul_inv_add_id

/-- The forward matrix of `e.symm` is `e.invMatrix`. -/
@[simp]
theorem symm_toMatrix (e : TypeDHomotopyEquiv N N') : e.symm.toMatrix = e.invMatrix := rfl

/-- The inverse matrix of `e.symm` is `e.toMatrix`. -/
@[simp]
theorem symm_invMatrix (e : TypeDHomotopyEquiv N N') : e.symm.invMatrix = e.toMatrix := rfl

/-- The left homotopy matrix of `e.symm` is `e.homotopyRight`. -/
@[simp]
theorem symm_homotopyLeft (e : TypeDHomotopyEquiv N N') :
    e.symm.homotopyLeft = e.homotopyRight := rfl

/-- The right homotopy matrix of `e.symm` is `e.homotopyLeft`. -/
@[simp]
theorem symm_homotopyRight (e : TypeDHomotopyEquiv N N') :
    e.symm.homotopyRight = e.homotopyLeft := rfl

/-- Symmetry of type `D` homotopy equivalences is involutive. -/
@[simp]
theorem symm_symm (e : TypeDHomotopyEquiv N N') : e.symm.symm = e := rfl

private theorem comp_homotopy_formula [CharP R 2] (hd : IsUngradedDGAlgebra d)
    {F₁ : Matrix X X' A} {G₁ : Matrix X' X A} {H₁ : Matrix X X A}
    {F₂ : Matrix X' X'' A} {G₂ : Matrix X'' X' A} {H₂ : Matrix X' X' A}
    (hF₁ : IsHomomorphism N N' F₁) (hG₁ : IsHomomorphism N' N G₁)
    (h₁ : F₁ * G₁ + N.idMorphism = morphismDifferential N N H₁)
    (h₂ : F₂ * G₂ + N'.idMorphism = morphismDifferential N' N' H₂) :
    (F₁ * F₂) * (G₂ * G₁) + N.idMorphism =
      morphismDifferential N N (F₁ * H₂ * G₁ + H₁) := by
  rw [map_add, morphismDifferential_mul hd, morphismDifferential_mul hd, hF₁.2, hG₁.2, ← h₁, ← h₂,
    Matrix.zero_mul, zero_add, Matrix.mul_zero, add_zero, Matrix.mul_add, Matrix.add_mul,
    mul_idMorphism hF₁.1, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  calc
    F₁ * (F₂ * (G₂ * G₁)) + N.idMorphism =
        (F₁ * (F₂ * (G₂ * G₁)) + F₁ * G₁) + (F₁ * G₁ + N.idMorphism) := by
      rw [add_assoc, ← add_assoc (F₁ * G₁), add_self_eq_zero_of_charTwo R, zero_add]
    _ = _ := rfl

end Symm

section Trans

variable [DecidableEq X] [DecidableEq X'] [DecidableEq X'']

/-- Composition of homotopy equivalences of type `D` structures in characteristic two. -/
def trans [CharP R 2] (hd : IsUngradedDGAlgebra d) (e₁ : TypeDHomotopyEquiv N N')
    (e₂ : TypeDHomotopyEquiv N' N'') : TypeDHomotopyEquiv N N'' where
  toMatrix := e₁.toMatrix * e₂.toMatrix
  invMatrix := e₂.invMatrix * e₁.invMatrix
  homotopyLeft := e₁.toMatrix * e₂.homotopyLeft * e₁.invMatrix + e₁.homotopyLeft
  homotopyRight := e₂.invMatrix * e₁.homotopyRight * e₂.toMatrix + e₂.homotopyRight
  isHomomorphism_toMatrix := e₁.isHomomorphism_toMatrix.mul hd e₂.isHomomorphism_toMatrix
  isHomomorphism_invMatrix := e₂.isHomomorphism_invMatrix.mul hd e₁.isHomomorphism_invMatrix
  homotopyLeft_mem := add_mem
    (mul_mem_morphisms (mul_mem_morphisms e₁.isHomomorphism_toMatrix.1 e₂.homotopyLeft_mem)
      e₁.isHomomorphism_invMatrix.1)
    e₁.homotopyLeft_mem
  homotopyRight_mem := add_mem
    (mul_mem_morphisms (mul_mem_morphisms e₂.isHomomorphism_invMatrix.1 e₁.homotopyRight_mem)
      e₂.isHomomorphism_toMatrix.1)
    e₂.homotopyRight_mem
  mul_inv_add_id := by
    exact comp_homotopy_formula hd e₁.isHomomorphism_toMatrix
      e₁.isHomomorphism_invMatrix e₁.mul_inv_add_id e₂.mul_inv_add_id
  inv_mul_add_id := by
    exact comp_homotopy_formula hd e₂.isHomomorphism_invMatrix
      e₂.isHomomorphism_toMatrix e₂.inv_mul_add_id e₁.inv_mul_add_id

/-- The forward matrix of `e₁.trans hd e₂` is `e₁.toMatrix * e₂.toMatrix`. -/
@[simp]
theorem trans_toMatrix [CharP R 2] (hd : IsUngradedDGAlgebra d) (e₁ : TypeDHomotopyEquiv N N')
    (e₂ : TypeDHomotopyEquiv N' N'') :
    (e₁.trans hd e₂).toMatrix = e₁.toMatrix * e₂.toMatrix := rfl

/-- The inverse matrix of `e₁.trans hd e₂` is `e₂.invMatrix * e₁.invMatrix`. -/
@[simp]
theorem trans_invMatrix [CharP R 2] (hd : IsUngradedDGAlgebra d) (e₁ : TypeDHomotopyEquiv N N')
    (e₂ : TypeDHomotopyEquiv N' N'') :
    (e₁.trans hd e₂).invMatrix = e₂.invMatrix * e₁.invMatrix := rfl

/-- The left homotopy matrix of `e₁.trans hd e₂`. -/
@[simp]
theorem trans_homotopyLeft [CharP R 2] (hd : IsUngradedDGAlgebra d) (e₁ : TypeDHomotopyEquiv N N')
    (e₂ : TypeDHomotopyEquiv N' N'') :
    (e₁.trans hd e₂).homotopyLeft =
      e₁.toMatrix * e₂.homotopyLeft * e₁.invMatrix + e₁.homotopyLeft := rfl

/-- The right homotopy matrix of `e₁.trans hd e₂`. -/
@[simp]
theorem trans_homotopyRight [CharP R 2] (hd : IsUngradedDGAlgebra d) (e₁ : TypeDHomotopyEquiv N N')
    (e₂ : TypeDHomotopyEquiv N' N'') :
    (e₁.trans hd e₂).homotopyRight =
      e₂.invMatrix * e₁.homotopyRight * e₂.toMatrix + e₂.homotopyRight := rfl

end Trans

end TypeDHomotopyEquiv

end TypeDHomotopyEquiv

namespace TypeDStructure

/-! ### Functoriality and homotopy invariance on restricted box tensor products -/

section BoxTensorFunctoriality

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' X'' : Type*} [Fintype X] [Fintype X'] [Fintype X'']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'} {N'' : TypeDStructure d ι X''}
  {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

variable (M) in
/-- The `R`-linear map `N.boxTensor M →ₗ[R] N'.boxTensor M` induced by a type `D` morphism
`F ∈ morphisms N N'`, restricting `continuationMap R M F`. -/
noncomputable def boxTensorMap {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    N.boxTensor M →ₗ[R] N'.boxTensor M :=
  (continuationMap R M F).restrict fun φ _ ↦ continuationMap_mem_boxTensor hF φ

/-- Definitional equation for `boxTensorMap M hF` as the restriction of `continuationMap R M F`. -/
theorem boxTensorMap_def {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    boxTensorMap M hF =
      (continuationMap R M F).restrict fun φ _ ↦ continuationMap_mem_boxTensor hF φ := rfl

/-- Coercion of `boxTensorMap M hF φ` to `X' → M` equals `continuationMap R M F φ`. -/
@[simp, grind =]
theorem coe_boxTensorMap_apply {F : Matrix X X' A} (hF : F ∈ morphisms N N')
    (φ : N.boxTensor M) :
    (boxTensorMap M hF φ : X' → M) = continuationMap R M F φ := rfl

/-- The zero type `D` morphism induces the zero map on restricted box tensor products. -/
@[simp]
theorem boxTensorMap_zero :
    boxTensorMap M (zero_mem (morphisms N N')) = 0 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp

/-- Addition of morphisms induces addition of maps on restricted box tensor products. -/
theorem boxTensorMap_add {F G : Matrix X X' A} (hF : F ∈ morphisms N N')
    (hG : G ∈ morphisms N N') :
    boxTensorMap M (add_mem hF hG) = boxTensorMap M hF + boxTensorMap M hG := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp [continuationMap_add]

/-- The diagonal identity morphism `N.idMorphism` induces `LinearMap.id` on `N.boxTensor M`. -/
@[simp]
theorem boxTensorMap_idMorphism [DecidableEq X] (hι : ∀ s, IsIdempotentElem (ι s)) :
    boxTensorMap M (idMorphism_mem_morphisms N hι) = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp [continuationMap_idMorphism φ.2]

/-- Matrix multiplication of morphisms induces composition of restricted box-tensor maps. -/
theorem boxTensorMap_mul {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : F ∈ morphisms N N')
    (hG : G ∈ morphisms N' N'') :
    boxTensorMap M (mul_mem_morphisms hF hG) = boxTensorMap M hG ∘ₗ boxTensorMap M hF := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp [continuationMap_matMul]

/-- On restricted box tensor products over `[CharP R 2]`, `∂_{N'} ∘ (· ⬝ F) + (· ⬝ F) ∘ ∂_N` is the
map induced by `morphismDifferential N N' F`. -/
theorem boxTensorDifferential_comp_boxTensorMap_add [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM)
    {F : Matrix X X' A} (hF : F ∈ morphisms N N') :
    N'.boxTensorDifferential hι hM ∘ₗ boxTensorMap M hF +
        boxTensorMap M hF ∘ₗ N.boxTensorDifferential hι hM =
      boxTensorMap M (morphismDifferential_mem_morphisms hd hι hF) := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simpa using boxDifferential_continuationMap (N := N) (N' := N') hM F φ

/-- A homomorphism of type `D` structures induces a chain map on restricted box tensor products. -/
theorem boxTensorMap_comp_boxTensorDifferential [CharP R 2] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) {F : Matrix X X' A}
    (hF : IsHomomorphism N N' F) :
    boxTensorMap M hF.1 ∘ₗ N.boxTensorDifferential hι hM =
      N'.boxTensorDifferential hι hM ∘ₗ boxTensorMap M hF.1 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, coe_boxTensorMap_apply, coe_boxTensorDifferential_apply]
  exact (boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF.2 φ).symm

/-- Operator-composition form of `boxTensorDifferential_boxTensorDifferential`: the restricted box
tensor differential squares to zero in characteristic two. -/
theorem boxTensorDifferential_comp_self [CharP R 2] (N : TypeDStructure d ι X)
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) :
    N.boxTensorDifferential hι hM ∘ₗ N.boxTensorDifferential hι hM = 0 :=
  LinearMap.ext fun φ ↦ N.boxTensorDifferential_boxTensorDifferential hι hM φ

variable (M) in
/-- The `R`-linear map on concrete box-tensor homology induced by a homomorphism `F` of type `D`
structures in characteristic two. -/
noncomputable def boxTensorHomologyMap [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    (N.boxTensorDifferential hι hM).homology (N.boxTensorDifferential_comp_self hι hM) →ₗ[R]
      (N'.boxTensorDifferential hι hM).homology (N'.boxTensorDifferential_comp_self hι hM) :=
  LinearMap.homologyMap (boxTensorMap M hF.1) (N.boxTensorDifferential_comp_self hι hM)
    (N'.boxTensorDifferential_comp_self hι hM) (boxTensorMap_comp_boxTensorDifferential hι hM hF)

/-- Definitional equation for `boxTensorHomologyMap M hι hM hF` via `LinearMap.homologyMap`. -/
theorem boxTensorHomologyMap_def [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) {F : Matrix X X' A} (hF : IsHomomorphism N N' F) :
    boxTensorHomologyMap M hι hM hF =
      LinearMap.homologyMap (boxTensorMap M hF.1) (N.boxTensorDifferential_comp_self hι hM)
        (N'.boxTensorDifferential_comp_self hι hM)
        (boxTensorMap_comp_boxTensorDifferential hι hM hF) := rfl

/-- Action of `boxTensorHomologyMap` on the homology class of a cycle `z`. -/
@[simp]
theorem boxTensorHomologyMap_mk [CharP R 2] (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) {F : Matrix X X' A} (hF : IsHomomorphism N N' F)
    (z : LinearMap.ker (N.boxTensorDifferential hι hM)) :
    boxTensorHomologyMap M hι hM hF (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨boxTensorMap M hF.1 z,
        LinearMap.map_mem_ker_of_comp_eq _ (boxTensorMap_comp_boxTensorDifferential hι hM hF)
          z.2⟩ :=
  LinearMap.homologyMap_mk (boxTensorMap M hF.1) (N.boxTensorDifferential_comp_self hι hM)
    (N'.boxTensorDifferential_comp_self hι hM)
    (boxTensorMap_comp_boxTensorDifferential hι hM hF) z

/-- The identity homomorphism `N.idMorphism` induces `LinearMap.id` on box-tensor homology. -/
@[simp]
theorem boxTensorHomologyMap_idMorphism [CharP R 2] [DecidableEq X]
    (hι_idem : ∀ s, IsIdempotentElem (ι s)) (hι_cyc : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) :
    boxTensorHomologyMap M hι_cyc hM (isHomomorphism_idMorphism N hι_idem hι_cyc) =
      LinearMap.id := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply, boxTensorHomologyMap_mk]
  congr 1
  exact Subtype.ext (Subtype.ext (by simp [continuationMap_idMorphism z.1.2]))

/-- Chain-homotopic homomorphisms of type `D` structures induce equal maps on box-tensor
homology. -/
theorem boxTensorHomologyMap_eq_of_areHomotopic [CharP R 2] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM) {F G : Matrix X X' A}
    (hF : IsHomomorphism N N' F) (hG : IsHomomorphism N N' G) (hFG : AreHomotopic N N' F G) :
    boxTensorHomologyMap M hι hM hF = boxTensorHomologyMap M hι hM hG := by
  obtain ⟨H, hHm, hHd⟩ := hFG
  refine LinearMap.homologyMap_eq_of_add_eq_add
    (N.boxTensorDifferential_comp_self hι hM) (N'.boxTensorDifferential_comp_self hι hM)
    (boxTensorMap_comp_boxTensorDifferential hι hM hF)
    (boxTensorMap_comp_boxTensorDifferential hι hM hG)
    (boxTensorMap M hHm) fun φ ↦ Subtype.ext ?_
  simp only [Submodule.coe_add, coe_boxTensorDifferential_apply, coe_boxTensorMap_apply]
  calc
    continuationMap R M F φ + continuationMap R M G φ
      = continuationMap R M (F + G) φ := by
        rw [continuationMap_add, LinearMap.add_apply]
    _ = continuationMap R M (morphismDifferential N N' H) φ := by rw [← hHd]
    _ = N'.boxDifferential dM (continuationMap R M H φ) +
          continuationMap R M H (N.boxDifferential dM φ) :=
        (boxDifferential_continuationMap (N := N) (N' := N') hM H φ).symm

/-- Functoriality of `boxTensorHomologyMap` under matrix multiplication of homomorphisms. -/
theorem boxTensorHomologyMap_mul [CharP R 2] (hd : IsUngradedDGAlgebra d)
    (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM)
    {F : Matrix X X' A} {G : Matrix X' X'' A} (hF : IsHomomorphism N N' F)
    (hG : IsHomomorphism N' N'' G) :
    boxTensorHomologyMap M hι hM (hF.mul hd hG) =
      boxTensorHomologyMap M hι hM hG ∘ₗ boxTensorHomologyMap M hι hM hF := by
  ext z
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, boxTensorHomologyMap_mk]
  congr 1
  exact Subtype.ext (Subtype.ext (by simp [continuationMap_matMul]))

private theorem boxTensor_homotopy_step [CharP R 2] [DecidableEq X] (hι : ∀ s, d (ι s) = 0)
    {dM : M →ₗ[R] M} (hM : IsUngradedDGRightModule d dM)
    {F : Matrix X X' A} {G : Matrix X' X A} {H : Matrix X X A}
    (hFm : F ∈ morphisms N N') (hGm : G ∈ morphisms N' N) (hHm : H ∈ morphisms N N)
    (hId : F * G + N.idMorphism = morphismDifferential N N H) (φ : N.boxTensor M) :
    boxTensorMap M hGm (boxTensorMap M hFm φ) + φ =
      N.boxTensorDifferential hι hM (boxTensorMap M hHm φ) +
        boxTensorMap M hHm (N.boxTensorDifferential hι hM φ) := by
  refine Subtype.ext ?_
  simp only [Submodule.coe_add, coe_boxTensorDifferential_apply, coe_boxTensorMap_apply]
  calc
    continuationMap R M G (continuationMap R M F φ) + (φ : X → M)
      = continuationMap R M (F * G) φ + continuationMap R M N.idMorphism φ := by
        rw [continuationMap_matMul, LinearMap.comp_apply, continuationMap_idMorphism φ.2]
    _ = continuationMap R M (F * G + N.idMorphism) φ := by
        rw [continuationMap_add, LinearMap.add_apply]
    _ = continuationMap R M (morphismDifferential N N H) φ := by rw [hId]
    _ = N.boxDifferential dM (continuationMap R M H φ) +
          continuationMap R M H (N.boxDifferential dM φ) :=
        (boxDifferential_continuationMap (N := N) (N' := N) hM H φ).symm

end BoxTensorFunctoriality

end TypeDStructure

section BoxTensorHomotopyEquiv

open TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {S : Type*}
  {ι : S → A} {X X' : Type*} [Fintype X] [Fintype X']
  {N : TypeDStructure d ι X} {N' : TypeDStructure d ι X'}
  {M : Type*} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M]

variable (M) in
/-- **Type `D` Box-Tensor Homology Equivalence**: a homotopy equivalence `TypeDHomotopyEquiv N N'`
of type `D` structures induces an `R`-linear isomorphism between the homologies of the restricted
box tensor products `N.boxTensor M` and `N'.boxTensor M`. -/
noncomputable def TypeDHomotopyEquiv.boxTensorHomologyEquiv [CharP R 2] [DecidableEq X]
    [DecidableEq X'] (e : TypeDHomotopyEquiv N N') (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM) :
    (N.boxTensorDifferential hι hM).homology (N.boxTensorDifferential_comp_self hι hM) ≃ₗ[R]
      (N'.boxTensorDifferential hι hM).homology (N'.boxTensorDifferential_comp_self hι hM) :=
  LinearMap.homologyEquivOfChainHomotopyCharTwo
    (boxTensorMap M e.isHomomorphism_toMatrix.1)
    (boxTensorMap M e.isHomomorphism_invMatrix.1)
    (N.boxTensorDifferential_comp_self hι hM)
    (N'.boxTensorDifferential_comp_self hι hM)
    (boxTensorMap_comp_boxTensorDifferential hι hM e.isHomomorphism_toMatrix)
    (boxTensorMap_comp_boxTensorDifferential hι hM e.isHomomorphism_invMatrix)
    (boxTensorMap M e.homotopyLeft_mem)
    (boxTensorMap M e.homotopyRight_mem)
    (by
      exact boxTensor_homotopy_step hι hM e.isHomomorphism_toMatrix.1
        e.isHomomorphism_invMatrix.1 e.homotopyLeft_mem e.mul_inv_add_id)
    (by
      exact boxTensor_homotopy_step hι hM e.isHomomorphism_invMatrix.1
        e.isHomomorphism_toMatrix.1 e.homotopyRight_mem e.inv_mul_add_id)

/-- Forward evaluation of `e.boxTensorHomologyEquiv` coincides with the box-tensor homology map
induced by `e.toMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.boxTensorHomologyEquiv_apply [CharP R 2] [DecidableEq X]
    [DecidableEq X'] (e : TypeDHomotopyEquiv N N') (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (c : (N.boxTensorDifferential hι hM).homology (N.boxTensorDifferential_comp_self hι hM)) :
    e.boxTensorHomologyEquiv M hι hM c =
      boxTensorHomologyMap M hι hM e.isHomomorphism_toMatrix c := by
  simp [TypeDHomotopyEquiv.boxTensorHomologyEquiv,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_apply, boxTensorHomologyMap_def]

/-- Inverse evaluation of `e.boxTensorHomologyEquiv` coincides with the box-tensor homology map
induced by `e.invMatrix`. -/
@[simp]
theorem TypeDHomotopyEquiv.boxTensorHomologyEquiv_symm_apply [CharP R 2] [DecidableEq X]
    [DecidableEq X'] (e : TypeDHomotopyEquiv N N') (hι : ∀ s, d (ι s) = 0) {dM : M →ₗ[R] M}
    (hM : IsUngradedDGRightModule d dM)
    (c : (N'.boxTensorDifferential hι hM).homology (N'.boxTensorDifferential_comp_self hι hM)) :
    (e.boxTensorHomologyEquiv M hι hM).symm c =
      boxTensorHomologyMap M hι hM e.isHomomorphism_invMatrix c := by
  simp [TypeDHomotopyEquiv.boxTensorHomologyEquiv,
    LinearMap.homologyEquivOfChainHomotopyCharTwo_symm_apply, boxTensorHomologyMap_def]

end BoxTensorHomotopyEquiv

namespace TypeDStructure

/-! ### Explicit `ZMod 2` Gaussian-elimination and non-vacuity witnesses -/

section Witnesses

/-- The empty (`Fin 0`) type `D` structure over `(ZMod 2, 0)` with single unit idempotent. -/
def emptyZModTwo :
    TypeDStructure (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) (fun _ : Unit ↦ (1 : ZMod 2)) (Fin 0) where
  idem _ := ()
  coeff := 0
  idem_mul_coeff i := Fin.elim0 i
  coeff_mul_idem i := Fin.elim0 i
  map_coeff_add_coeff_mul_coeff := by ext i; exact Fin.elim0 i

/-- An acyclic 2-generator type `D` structure on `Fin 2` over `(ZMod 2, 0)` with upper-triangular
differential `δ = ![![0, 1], ![0, 0]]`. -/
def acyclicFinTwoZModTwo :
    TypeDStructure (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) (fun _ : Unit ↦ (1 : ZMod 2)) (Fin 2) where
  idem _ := ()
  coeff := Matrix.of ![![0, 1], ![0, 0]]
  idem_mul_coeff _ _ := one_mul _
  coeff_mul_idem _ _ := mul_one _
  map_coeff_add_coeff_mul_coeff := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The 2-generator type `D` structure on `Fin 2` over `(ZMod 2, 0)` with zero coefficient
matrix. -/
def zeroDiffFinTwoZModTwo :
    TypeDStructure (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) (fun _ : Unit ↦ (1 : ZMod 2)) (Fin 2) where
  idem _ := ()
  coeff := 0
  idem_mul_coeff _ _ := one_mul _
  coeff_mul_idem _ _ := mul_one _
  map_coeff_add_coeff_mul_coeff := by
    ext i j
    simp

/-- Gaussian-elimination witness: `acyclicFinTwoZModTwo` is homotopy equivalent to the empty
type `D` structure `emptyZModTwo` via the contracting homotopy `![![0, 0], ![1, 0]]`. -/
def acyclicFinTwoZModTwoHomotopyEquivEmpty :
    TypeDHomotopyEquiv acyclicFinTwoZModTwo emptyZModTwo where
  toMatrix := 0
  invMatrix := 0
  homotopyLeft := Matrix.of ![![0, 0], ![1, 0]]
  homotopyRight := 0
  isHomomorphism_toMatrix := isHomomorphism_zero _ _
  isHomomorphism_invMatrix := isHomomorphism_zero _ _
  homotopyLeft_mem := mem_morphisms_iff.mpr fun _ _ ↦ ⟨one_mul _, mul_one _⟩
  homotopyRight_mem := zero_mem _
  mul_inv_add_id := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [acyclicFinTwoZModTwo, idMorphism_apply, morphismDifferential_apply]
  inv_mul_add_id := by
    ext i
    exact Fin.elim0 i

private theorem isUngradedDGRightModule_zero_zmodTwo :
    IsUngradedDGRightModule (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2)
      (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) where
  map_smul _ _ := by simp
  map_map _ := rfl

/-- Negative homotopy-equivalence witness: `zeroDiffFinTwoZModTwo` is not homotopy equivalent to
`emptyZModTwo`, detected by `TypeDHomotopyEquiv.boxTensorHomologyEquiv` with `M = ZMod 2`. -/
theorem not_nonempty_typeDHomotopyEquiv_zeroDiffFinTwoZModTwo_empty :
    ¬ Nonempty (TypeDHomotopyEquiv zeroDiffFinTwoZModTwo emptyZModTwo) := by
  rintro ⟨e⟩
  have hι : ∀ s : Unit, (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) (1 : ZMod 2) = 0 := fun _ ↦ rfl
  let E := e.boxTensorHomologyEquiv (ZMod 2) hι isUngradedDGRightModule_zero_zmodTwo
  have hdiff0 : zeroDiffFinTwoZModTwo.boxTensorDifferential hι
      isUngradedDGRightModule_zero_zmodTwo = 0 := by
    refine LinearMap.ext fun φ ↦ Subtype.ext <| funext fun i ↦ ?_
    rw [coe_boxTensorDifferential_apply, boxDifferential_apply]
    have hc : zeroDiffFinTwoZModTwo.coeff = 0 := rfl
    simp [hc]
  let v : zeroDiffFinTwoZModTwo.boxTensor (ZMod 2) :=
    ⟨![1, 0], mem_boxTensor_iff.mpr fun _ ↦ one_smul _ _⟩
  have hv_ker : v ∈ LinearMap.ker (zeroDiffFinTwoZModTwo.boxTensorDifferential hι
      isUngradedDGRightModule_zero_zmodTwo) := by
    rw [LinearMap.mem_ker, hdiff0, LinearMap.zero_apply]
  have hd0 := zeroDiffFinTwoZModTwo.boxTensorDifferential_comp_self hι
    isUngradedDGRightModule_zero_zmodTwo
  have hdE := emptyZModTwo.boxTensorDifferential_comp_self hι
    isUngradedDGRightModule_zero_zmodTwo
  have hv_ne :
      (zeroDiffFinTwoZModTwo.boxTensorDifferential hι
        isUngradedDGRightModule_zero_zmodTwo).homologyπ hd0 ⟨v, hv_ker⟩ ≠ 0 := by
    rw [ne_eq, LinearMap.homologyπ_eq_zero_iff, Submodule.coe_mk, hdiff0, LinearMap.range_zero,
      Submodule.mem_bot]
    intro hv0
    exact one_ne_zero (congrFun (congrArg Subtype.val hv0) 0)
  have hsub : Subsingleton ((emptyZModTwo.boxTensorDifferential hι
      isUngradedDGRightModule_zero_zmodTwo).homology hdE) := by
    have : Subsingleton (emptyZModTwo.boxTensor (ZMod 2)) :=
      ⟨fun a b ↦ Subtype.ext <| funext fun i ↦ Fin.elim0 i⟩
    exact inferInstance
  exact hv_ne (E.injective (Subsingleton.elim _ _))

/-- `[Nontrivial]` non-equivalence witness on `Fin 2`: `acyclicFinTwoZModTwo` and
`zeroDiffFinTwoZModTwo` are not homotopy equivalent. -/
theorem not_nonempty_typeDHomotopyEquiv_acyclic_zeroDiffFinTwoZModTwo :
    ¬ Nonempty (TypeDHomotopyEquiv acyclicFinTwoZModTwo zeroDiffFinTwoZModTwo) := by
  rintro ⟨e⟩
  have hd : IsUngradedDGAlgebra (0 : ZMod 2 →ₗ[ZMod 2] ZMod 2) := ⟨by simp, by simp⟩
  exact not_nonempty_typeDHomotopyEquiv_zeroDiffFinTwoZModTwo_empty
    ⟨e.symm.trans hd acyclicFinTwoZModTwoHomotopyEquivEmpty⟩

/-- Positive and negative witnesses for `IsHomomorphism` on the `[Nontrivial]` carrier
`Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem exists_isHomomorphism_and_not_isHomomorphism_finTwo :
    (∃ F : Matrix (Fin 2) (Fin 2) (ZMod 2),
      F ≠ 0 ∧ IsHomomorphism acyclicFinTwoZModTwo acyclicFinTwoZModTwo F) ∧
    (∃ G : Matrix (Fin 2) (Fin 2) (ZMod 2),
      G ∈ morphisms acyclicFinTwoZModTwo acyclicFinTwoZModTwo ∧
        ¬ IsHomomorphism acyclicFinTwoZModTwo acyclicFinTwoZModTwo G) := by
  refine ⟨⟨acyclicFinTwoZModTwo.idMorphism, ?_,
    isHomomorphism_idMorphism _ (fun _ ↦ IsIdempotentElem.one) (fun _ ↦ rfl)⟩,
    ⟨Matrix.of ![![1, 0], ![0, 0]],
      mem_morphisms_iff.mpr fun _ _ ↦ ⟨one_mul _, mul_one _⟩, ?_⟩⟩
  · intro h0
    have h10 : acyclicFinTwoZModTwo.idMorphism 0 0 = 0 := by rw [h0]; rfl
    simp [idMorphism_apply] at h10
  · rw [isHomomorphism_iff, not_and]
    intro _ hdiff
    have h01 := congrFun (congrFun hdiff 0) 1
    simp [morphismDifferential_apply, acyclicFinTwoZModTwo] at h01

/-- Positive and negative witnesses for `AreHomotopic` on `Fin 2` over `ZMod 2`. -/
theorem exists_areHomotopic_and_not_areHomotopic_finTwo :
    AreHomotopic acyclicFinTwoZModTwo acyclicFinTwoZModTwo
      acyclicFinTwoZModTwo.idMorphism 0 ∧
    ¬ AreHomotopic zeroDiffFinTwoZModTwo zeroDiffFinTwoZModTwo
      zeroDiffFinTwoZModTwo.idMorphism 0 := by
  refine ⟨⟨Matrix.of ![![0, 0], ![1, 0]],
    mem_morphisms_iff.mpr fun _ _ ↦ ⟨one_mul _, mul_one _⟩, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [acyclicFinTwoZModTwo, idMorphism_apply, morphismDifferential_apply]
  · rintro ⟨H, -, hH⟩
    have h00 := congrFun (congrFun hH 0) 0
    simp [morphismDifferential_apply, zeroDiffFinTwoZModTwo, idMorphism_apply] at h00

end Witnesses

end TypeDStructure

end TauCeti
