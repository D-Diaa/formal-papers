module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Shapiro
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.RepresentationTheory.FreeOfBasis
public import TauCeti.RepresentationTheory.Homological.GroupHomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.LocallyFinite
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transfer.Basic
public import TauCeti.RepresentationTheory.Rep.HomologicalComplex
public import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Homological Finite Generation, Bounded Free Resolutions, and Transfer Descent

Following A. Borel and J.-P. Serre (1973, Theorem 11.4.2), D. Quillen (1973, §1), and K. S. Brown
(*Cohomology of Groups*, Chapters VIII--IX), this module develops homological finite generation
(`IsHomologyFinGenAt`, `IsHomologyFinGen`, `IsTrivialHomologyFinGenAt`, `IsTrivialHomologyFinGen`),
bounded integral chain complexes (`BorelSerreCornerComplex`, `module_finite_chainComplex_homology`,
`module_finite_noetherian_ker_mod_range`, `finrank_baseChange_exact_add`,
`finrank_baseChange_ker_mod_range_le`), bounded `ℤ[G]`-free resolutions (`FiniteFreeResolution`,
`resFreeIso`), low-degree and finite-group finiteness (`isHomologyFinGenAt_zero`,
`module_finite_H1_trivial_of_fg`, `isHomologyFinGen_of_finite`), rational transfer descent
(`finrank_rat_groupHomology_le_of_finiteIndex`), concrete producers, and sharpness counterexamples.
-/

public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Finsupp
open scoped TensorProduct MonoidAlgebra

namespace PaperLib.Algebra.KTheory.HomologyFinGen

/-! ## 1. Homological Finite Generation Predicates and Isomorphism Invariance -/

/-- Converts an additive equivalence `e : X ≃+ Y` between `ℤ`-modules into `X ≃ₗ[ℤ] Y`. -/
def addEquivToIntLinearEquiv {X Y : Type*} [AddCommGroup X] [Module ℤ X]
    [AddCommGroup Y] [Module ℤ Y] (e : X ≃+ Y) : X ≃ₗ[ℤ] Y where
  toFun := e
  invFun := e.symm
  map_add' := map_add e
  map_smul' n x := by
    obtain rfl : ‹Module ℤ X› = AddCommGroup.toIntModule X := Subsingleton.elim _ _
    obtain rfl : ‹Module ℤ Y› = AddCommGroup.toIntModule Y := Subsingleton.elim _ _
    exact map_zsmul e n x
  left_inv := e.left_inv
  right_inv := e.right_inv

/-- Explicit-hypothesis wrapper for `Module.Finite.equiv`. -/
theorem module_finite_of_linearEquiv {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (hM : Module.Finite R M) (e : M ≃ₗ[R] N) :
    Module.Finite R N := by
  have helper : ∀ [Module.Finite R M], Module.Finite R N := fun [_] => Module.Finite.equiv e
  exact @helper hM

/-- Transports `Module.Finite ℤ` across `X ≃+ Y` regardless of `Module ℤ` instance diamonds. -/
theorem module_finite_int_of_addEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {mX : Module ℤ X} {mY : Module ℤ Y} (hX : @Module.Finite ℤ X Int.instSemiring _ mX)
    (e : X ≃+ Y) : @Module.Finite ℤ Y Int.instSemiring _ mY := by
  obtain rfl : mX = AddCommGroup.toIntModule X := Subsingleton.elim _ _
  obtain rfl : mY = AddCommGroup.toIntModule Y := Subsingleton.elim _ _
  exact module_finite_of_linearEquiv hX e.toIntLinearEquiv

/-- Canonical isomorphism `Res_H(Rep.trivial R G V) ≅ Rep.trivial R H V`. -/
def resTrivialIso (R : Type) [CommRing R] {G H : Type} [Group G] [Group H] (f : H →* G)
    (V : Type) [AddCommGroup V] [Module R V] : Rep.res f (Rep.trivial R G V) ≅ Rep.trivial R H V :=
  Rep.mkIso (Representation.Equiv.mk (LinearEquiv.refl R V) fun _ => rfl)

/-- Explicit-hypothesis wrapper for `Module.Finite.finsupp`. -/
theorem module_finite_finsupp_of {R V ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Finite ι] (hV : Module.Finite R V) : Module.Finite R (ι →₀ V) := by
  have helper : ∀ [Module.Finite R V], Module.Finite R (ι →₀ V) := fun [_] => inferInstance
  exact @helper hV

private theorem module_finite_of_surj {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (hM : Module.Finite R M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : Module.Finite R N := by
  have helper : ∀ [Module.Finite R M], Module.Finite R N :=
    fun [_] => Module.Finite.of_surjective f hf
  exact @helper hM

private theorem finrank_le_of_surj {R M N : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (hM : Module.Finite R M) (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : Module.finrank R N ≤ Module.finrank R M := by
  have helper : ∀ [Module.Finite R M], Module.finrank R N ≤ Module.finrank R M :=
    fun [_] => LinearMap.finrank_le_finrank_of_surjective hf
  exact @helper hM

private theorem finrank_eq_zero_of_subsingleton {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (h : Subsingleton V) : Module.finrank F V = 0 := by
  have _ : Subsingleton V := h
  rw [Module.finrank, rank_subsingleton']
  simp

private theorem subsingleton_tensorProduct_of_right {R A N : Type*} [CommSemiring R]
    [AddCommMonoid A] [Module R A] [AddCommMonoid N] [Module R N] (hN : Subsingleton N) :
    Subsingleton (A ⊗[R] N) := by
  refine (subsingleton_iff_forall_eq 0).mpr fun z => ?_
  induction z using TensorProduct.inductionOn with
  | tmul a n => rw [@Subsingleton.elim _ hN n 0, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

/-- Homological finite generation of `G` in degree `k` across finitely generated `ℤ[G]`-modules. -/
def IsHomologyFinGenAt (G : Type) [Group G] (k : ℕ) : Prop :=
  ∀ (M : Rep ℤ G), Module.Finite ℤ M.V → Module.Finite ℤ (groupHomology M k)

/-- Definitional characterization of `IsHomologyFinGenAt`. -/
theorem isHomologyFinGenAt_iff (G : Type) [Group G] (k : ℕ) :
    IsHomologyFinGenAt G k ↔
      ∀ (M : Rep ℤ G), Module.Finite ℤ M.V → Module.Finite ℤ (groupHomology M k) := by exact Iff.rfl

/-- Homological finite generation of `G` across all degrees `k : ℕ`. -/
def IsHomologyFinGen (G : Type) [Group G] : Prop := ∀ k : ℕ, IsHomologyFinGenAt G k

/-- Definitional characterization of `IsHomologyFinGen`. -/
theorem isHomologyFinGen_iff (G : Type) [Group G] :
    IsHomologyFinGen G ↔ ∀ k : ℕ, IsHomologyFinGenAt G k := by exact Iff.rfl

/-- Trivial-coefficient integral homology finiteness of `G` in degree `k`. -/
@[expose]
def IsTrivialHomologyFinGenAt (G : Type) [Group G] (k : ℕ) : Prop :=
  Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) k)

@[scoped simp] theorem isTrivialHomologyFinGenAt_iff (G : Type) [Group G] (k : ℕ) :
    IsTrivialHomologyFinGenAt G k ↔ Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) k) := by
  exact Iff.rfl

/-- Trivial-coefficient integral homology finiteness of `G` across all degrees `k : ℕ`. -/
@[expose]
def IsTrivialHomologyFinGen (G : Type) [Group G] : Prop := ∀ k : ℕ, IsTrivialHomologyFinGenAt G k

/-- Definitional characterization of `IsTrivialHomologyFinGen`. -/
theorem isTrivialHomologyFinGen_iff (G : Type) [Group G] :
    IsTrivialHomologyFinGen G ↔ ∀ k : ℕ, IsTrivialHomologyFinGenAt G k := by exact Iff.rfl

/-- Degreewise homological finite generation implies trivial-coefficient finite generation. -/
theorem IsHomologyFinGenAt.isTrivialHomologyFinGenAt {G : Type} [Group G] {k : ℕ}
    (h : IsHomologyFinGenAt G k) : IsTrivialHomologyFinGenAt G k :=
  h (Rep.trivial ℤ G ℤ) (inferInstanceAs (Module.Finite ℤ ℤ))

/-- Full homological finite generation implies trivial-coefficient finite generation. -/
theorem IsHomologyFinGen.isTrivialHomologyFinGen {G : Type} [Group G] (h : IsHomologyFinGen G) :
    IsTrivialHomologyFinGen G := fun k => (h k).isTrivialHomologyFinGenAt

/-- Rational base-change finiteness of `ℚ ⊗[ℤ] H_k(G, M)` from `IsHomologyFinGenAt G k`. -/
theorem IsHomologyFinGenAt.module_finite_rat_tensor {G : Type} [Group G] {k : ℕ}
    (h : IsHomologyFinGenAt G k) (M : Rep ℤ G) (hM : Module.Finite ℤ M.V) :
    Module.Finite ℚ (ℚ ⊗[ℤ] groupHomology M k) := by
  have helper : ∀ [Module.Finite ℤ (groupHomology M k)],
      Module.Finite ℚ (ℚ ⊗[ℤ] groupHomology M k) :=
    fun [_] => Module.Finite.base_change ℤ ℚ (groupHomology M k)
  exact @helper (h M hM)

/-- Transport of `IsHomologyFinGenAt` along a group isomorphism `e : G ≃* H`. -/
theorem IsHomologyFinGenAt.of_mulEquiv {G H : Type} [Group G] [Group H] {k : ℕ}
    (e : G ≃* H) (hG : IsHomologyFinGenAt G k) : IsHomologyFinGenAt H k := fun M hM =>
  let iso : groupHomology (Rep.res e.toMonoidHom M) k ≅ groupHomology M k :=
    groupHomology.mapIso e (LinearEquiv.refl ℤ M.V) (fun _ => rfl) k
  module_finite_of_linearEquiv (hG (Rep.res e.toMonoidHom M) hM) iso.toLinearEquiv

/-- Invariance of `IsHomologyFinGenAt` under group isomorphisms. -/
theorem isHomologyFinGenAt_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    IsHomologyFinGenAt G k ↔ IsHomologyFinGenAt H k :=
  ⟨fun h => h.of_mulEquiv e, fun h => h.of_mulEquiv e.symm⟩

/-- Invariance of `IsHomologyFinGen` under group isomorphisms. -/
theorem isHomologyFinGen_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    IsHomologyFinGen G ↔ IsHomologyFinGen H := forall_congr' (isHomologyFinGenAt_congr e)

/-- Invariance of `IsTrivialHomologyFinGen` under group isomorphisms. -/
theorem isTrivialHomologyFinGen_congr {G H : Type} [Group G] [Group H] (e : G ≃* H) :
    IsTrivialHomologyFinGen G ↔ IsTrivialHomologyFinGen H :=
  forall_congr' fun k => Module.Finite.equiv_iff
    (groupHomology.mapIso e (LinearEquiv.refl ℤ ℤ) (fun _ => rfl) k :
      groupHomology (Rep.trivial ℤ G ℤ) k ≅ groupHomology (Rep.trivial ℤ H ℤ) k).toLinearEquiv

/-! ## 2. Noetherian Subquotients, Flat Rational Base Change, and Euler--Poincaré Sums -/

/-- Over a commutative Noetherian ring `R`, `ker(g) ⧸ range(codRestrict f)` is `Module.Finite R`
whenever `Module.Finite R C`. -/
theorem module_finite_noetherian_ker_mod_range {R A C B : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] [AddCommGroup B] [Module R B]
    [Module.Finite R C] (f : A →ₗ[R] C) (g : C →ₗ[R] B) (hfg : g.comp f = 0) :
    Module.Finite R (LinearMap.ker g ⧸
      LinearMap.range (f.codRestrict (LinearMap.ker g) fun x => congr($hfg x))) :=
  module_finite_of_surj (inferInstanceAs (Module.Finite R (LinearMap.ker g)))
    (Submodule.mkQ _) (Submodule.mkQ_surjective _)

/-- Homology finiteness for `ShortComplex (ModuleCat R)` over a Noetherian ring `R`. -/
theorem module_finite_shortComplex_homology {R : Type*} [CommRing R] [IsNoetherianRing R]
    (S : ShortComplex (ModuleCat R)) (hX₂ : Module.Finite R S.X₂) :
    Module.Finite R S.homology := by
  have helper : ∀ [Module.Finite R S.X₂], Module.Finite R (LinearMap.ker S.g.hom) :=
    fun [_] => inferInstance
  have hQuot : Module.Finite R S.moduleCatLeftHomologyData.H :=
    module_finite_of_surj (@helper hX₂) (Submodule.mkQ (LinearMap.range S.moduleCatToCycles))
      (Submodule.mkQ_surjective _)
  exact module_finite_of_linearEquiv hQuot S.moduleCatHomologyIso.symm.toLinearEquiv

/-- Degreewise homology finiteness for `ChainComplex (ModuleCat R) ℕ` over a Noetherian ring. -/
theorem module_finite_chainComplex_homology {R : Type*} [CommRing R] [IsNoetherianRing R]
    (K : ChainComplex (ModuleCat R) ℕ) (k : ℕ) (hXk : Module.Finite R (K.X k)) :
    Module.Finite R (K.homology k) := module_finite_shortComplex_homology (K.sc k) hXk

/-- Vanishing of `S.homology` for any `ShortComplex (ModuleCat R)` with subsingleton `S.X₂`. -/
theorem subsingleton_shortComplex_homology {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat R)) (hX₂ : Subsingleton S.X₂) : Subsingleton S.homology := by
  have hKer : Subsingleton (LinearMap.ker S.g.hom) :=
    ⟨fun a b => Subtype.ext (@Subsingleton.elim _ hX₂ a.1 b.1)⟩
  have hH : Subsingleton S.moduleCatLeftHomologyData.H := ⟨fun a b => by
    rcases Submodule.mkQ_surjective _ a with ⟨xa, rfl⟩
    rcases Submodule.mkQ_surjective _ b with ⟨xb, rfl⟩
    exact congrArg _ (@Subsingleton.elim _ hKer xa xb)⟩
  exact @Equiv.subsingleton _ _ S.moduleCatHomologyIso.toLinearEquiv.toEquiv hH

/-- Additivity of `Module.finrank F (F ⊗[R] -)` across `0 → K --f--> M --g--> Q → 0` over a
Dedekind domain `R` with torsion-free field `R`-algebra `F` and `Module.Finite R M`. -/
theorem finrank_baseChange_exact_add {R F K M Q : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    [AddCommGroup K] [Module R K] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    [Module.Finite R M] (f : K →ₗ[R] M) (g : M →ₗ[R] Q)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    Module.finrank F (F ⊗[R] M) =
      Module.finrank F (F ⊗[R] K) + Module.finrank F (F ⊗[R] Q) := by
  let fF : (F ⊗[R] K) →ₗ[F] (F ⊗[R] M) := f.baseChange F
  let gF : (F ⊗[R] M) →ₗ[F] (F ⊗[R] Q) := g.baseChange F
  have hfF : Function.Injective fF := Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hKerEq : LinearMap.ker gF = LinearMap.range fF :=
    LinearMap.exact_iff.mp (Module.Flat.lTensor_exact F hfg)
  have hQuot := Submodule.finrank_quotient_add_finrank (LinearMap.ker gF)
  have hRangeQ := LinearEquiv.finrank_eq
    (gF.quotKerEquivOfSurjective (LinearMap.lTensor_surjective F hg))
  have hKerK : Module.finrank F (LinearMap.ker gF) = Module.finrank F (F ⊗[R] K) := by
    rw [hKerEq]
    exact (LinearEquiv.ofInjective fF hfF).symm.finrank_eq
  omega

private theorem finrank_baseChange_submodule_quotient_add {R F M : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (S : Submodule R M) :
    Module.finrank F (F ⊗[R] M) =
      Module.finrank F (F ⊗[R] S) + Module.finrank F (F ⊗[R] (M ⧸ S)) :=
  finrank_baseChange_exact_add S.subtype S.mkQ S.injective_subtype
    (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)

private theorem finrank_baseChange_ker_add_range {R F M N : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    (g : M →ₗ[R] N) : Module.finrank F (F ⊗[R] M) =
      Module.finrank F (F ⊗[R] LinearMap.ker g) + Module.finrank F (F ⊗[R] LinearMap.range g) :=
  finrank_baseChange_exact_add (LinearMap.ker g).subtype g.rangeRestrict
    (LinearMap.ker g).injective_subtype g.surjective_rangeRestrict
    fun x => ⟨fun hx => ⟨⟨x, Subtype.ext_iff.mp hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, h⟩ => h ▸ Subtype.ext hy⟩

/-- Subquotient Betti bound over a Dedekind domain `R` (in particular `R = ℤ`, `F = ℚ`). -/
theorem finrank_baseChange_ker_mod_range_le {R F A C B : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    [AddCommGroup A] [Module R A] [AddCommGroup C] [Module R C] [AddCommGroup B] [Module R B]
    [Module.Finite R C] (f : A →ₗ[R] C) (g : C →ₗ[R] B) (hfg : g.comp f = 0) :
    Module.finrank F (F ⊗[R] (LinearMap.ker g ⧸
      LinearMap.range (f.codRestrict (LinearMap.ker g) fun x => congr($hfg x)))) ≤
      Module.finrank F (F ⊗[R] C) := by
  have h1 := finrank_baseChange_submodule_quotient_add (F := F)
    (LinearMap.range (f.codRestrict (LinearMap.ker g) fun x => congr($hfg x)))
  have h2 := finrank_baseChange_ker_add_range (F := F) g
  omega

/-- Dimension decomposition of `S : ShortComplex (ModuleCat R)` under flat base change. -/
theorem finrank_baseChange_shortComplex_eq {R F : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (S : ShortComplex (ModuleCat R)) (hX₂ : Module.Finite R S.X₂) :
    Module.finrank F (F ⊗[R] S.X₂) = Module.finrank F (F ⊗[R] S.homology) +
      Module.finrank F (F ⊗[R] LinearMap.range S.f.hom) +
      Module.finrank F (F ⊗[R] LinearMap.range S.g.hom) := by
  have helper : ∀ [Module.Finite R S.X₂],
      Module.finrank F (F ⊗[R] S.X₂) =
        Module.finrank F (F ⊗[R] LinearMap.range S.moduleCatToCycles) +
          Module.finrank F (F ⊗[R] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)) +
          Module.finrank F (F ⊗[R] LinearMap.range S.g.hom) := fun [_] => by
    have hCyc := finrank_baseChange_ker_add_range (F := F) S.g.hom
    have hHom := finrank_baseChange_submodule_quotient_add (F := F)
      (LinearMap.range S.moduleCatToCycles)
    omega
  have hMain := @helper hX₂
  have hHIso : Module.finrank F
      (F ⊗[R] (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)) =
      Module.finrank F (F ⊗[R] S.homology) :=
    (S.moduleCatHomologyIso.symm.toLinearEquiv.baseChange R F _ _).finrank_eq
  let toRangeF : LinearMap.range S.moduleCatToCycles →ₗ[R] LinearMap.range S.f.hom :=
    LinearMap.codRestrict (LinearMap.range S.f.hom)
      ((LinearMap.ker S.g.hom).subtype.comp (LinearMap.range S.moduleCatToCycles).subtype)
      fun ⟨_, ⟨x, hx⟩⟩ => ⟨x, congrArg Subtype.val hx⟩
  let eRange : LinearMap.range S.moduleCatToCycles ≃ₗ[R] LinearMap.range S.f.hom :=
    LinearEquiv.ofBijective toRangeF
      ⟨fun u v huv => by
        have hval : (toRangeF u : S.X₂) = (toRangeF v : S.X₂) := congrArg Subtype.val huv
        exact Subtype.ext (Subtype.ext hval),
       fun ⟨_, ⟨x, hxy⟩⟩ => ⟨⟨S.moduleCatToCycles x, ⟨x, rfl⟩⟩, Subtype.ext hxy⟩⟩
  have hRangeIso := (eRange.baseChange R F _ _).finrank_eq
  omega

private theorem finrank_baseChange_shortComplex_homology_le {R F : Type*}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (S : ShortComplex (ModuleCat R)) (hX₂ : Module.Finite R S.X₂) :
    Module.finrank F (F ⊗[R] S.homology) ≤ Module.finrank F (F ⊗[R] S.X₂) := by
  have h := finrank_baseChange_shortComplex_eq (F := F) S hX₂
  omega

private theorem alternating_sum_upto {R F : Type}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (K : ChainComplex (ModuleCat R) ℕ) (hFin : ∀ k : ℕ, Module.Finite R (K.X k)) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Module.finrank F (F ⊗[R] (K.X k)) : ℤ)) =
      (∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (Module.finrank F (F ⊗[R] K.homology k) : ℤ)) +
      (-1 : ℤ) ^ n * (Module.finrank F (F ⊗[R] LinearMap.range (K.d (n + 1) n).hom) : ℤ) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one, Finset.sum_range_one, pow_zero, one_mul, one_mul, one_mul]
    have hIso0 : K.sc 0 ≅ K.sc' 1 0 0 := K.isoSc' 1 0 0 (by simp) (by simp)
    have hSc0 : Module.finrank F (F ⊗[R] (K.X 0)) =
        Module.finrank F (F ⊗[R] (K.sc' 1 0 0).homology) +
          Module.finrank F (F ⊗[R] LinearMap.range (K.d 1 0).hom) +
          Module.finrank F (F ⊗[R] LinearMap.range (K.d 0 0).hom) :=
      finrank_baseChange_shortComplex_eq (F := F) (K.sc' 1 0 0) (hFin 0)
    have hHomEq : Module.finrank F (F ⊗[R] (K.sc' 1 0 0).homology) =
        Module.finrank F (F ⊗[R] K.homology 0) :=
      ((ShortComplex.homologyMapIso hIso0).symm.toLinearEquiv.baseChange R F _ _).finrank_eq
    have hSub : Subsingleton (LinearMap.range (K.d 0 0).hom) := by
      rw [K.shape 0 0 (by simp), ModuleCat.hom_zero, LinearMap.range_zero]
      infer_instance
    have hZeroRange : Module.finrank F (F ⊗[R] LinearMap.range (K.d 0 0).hom) = 0 :=
      finrank_eq_zero_of_subsingleton (subsingleton_tensorProduct_of_right hSub)
    have h01 : K.d (0 + 1) 0 = K.d 1 0 := rfl
    rw [h01]
    omega
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), ih]
    have hIsoS : K.sc (m + 1) ≅ K.sc' (m + 2) (m + 1) m :=
      K.isoSc' (m + 2) (m + 1) m (by simp) (by simp)
    have hScS : Module.finrank F (F ⊗[R] (K.X (m + 1))) =
        Module.finrank F (F ⊗[R] (K.sc' (m + 2) (m + 1) m).homology) +
          Module.finrank F (F ⊗[R] LinearMap.range (K.d (m + 2) (m + 1)).hom) +
          Module.finrank F (F ⊗[R] LinearMap.range (K.d (m + 1) m).hom) :=
      finrank_baseChange_shortComplex_eq (F := F) (K.sc' (m + 2) (m + 1) m) (hFin (m + 1))
    have hHomEq : Module.finrank F (F ⊗[R] (K.sc' (m + 2) (m + 1) m).homology) =
        Module.finrank F (F ⊗[R] K.homology (m + 1)) :=
      ((ShortComplex.homologyMapIso hIsoS).symm.toLinearEquiv.baseChange R F _ _).finrank_eq
    have h12 : K.d (m + 1 + 1) (m + 1) = K.d (m + 2) (m + 1) := rfl
    rw [h12]
    have hCast : (Module.finrank F (F ⊗[R] (K.X (m + 1))) : ℤ) =
        (Module.finrank F (F ⊗[R] K.homology (m + 1)) : ℤ) +
          (Module.finrank F (F ⊗[R] LinearMap.range (K.d (m + 2) (m + 1)).hom) : ℤ) +
          (Module.finrank F (F ⊗[R] LinearMap.range (K.d (m + 1) m).hom) : ℤ) := by omega
    have hPow : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ, mul_neg_one]
    rw [hCast, hPow]
    ring

private theorem eulerPoincare_of_subsingleton_top {R F : Type}
    [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F] [Module.IsTorsionFree R F]
    (K : ChainComplex (ModuleCat R) ℕ) (hFin : ∀ k : ℕ, Module.Finite R (K.X k)) (d : ℕ)
    (hSubDom : Subsingleton (K.X (d + 1))) :
    (∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (Module.finrank F (F ⊗[R] K.homology k.1) : ℤ)) =
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (Module.finrank F (F ⊗[R] (K.X k.1)) : ℤ) := by
  have hEP := alternating_sum_upto (R := R) (F := F) K hFin d
  have hSubRange : Subsingleton (LinearMap.range (K.d (d + 1) d).hom) :=
    ⟨fun ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, rfl⟩⟩ =>
      Subtype.ext (congrArg (K.d (d + 1) d).hom (@Subsingleton.elim _ hSubDom x y))⟩
  have hZero : Module.finrank F (F ⊗[R] LinearMap.range (K.d (d + 1) d).hom) = 0 :=
    finrank_eq_zero_of_subsingleton (subsingleton_tensorProduct_of_right hSubRange)
  rw [hZero, Nat.cast_zero, mul_zero, add_zero] at hEP
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (-1 : ℤ) ^ k * (Module.finrank F (F ⊗[R] K.homology k) : ℤ)) (d + 1)]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (-1 : ℤ) ^ k * (Module.finrank F (F ⊗[R] (K.X k)) : ℤ)) (d + 1)]
  exact hEP.symm

/-- A bounded finite-rank `ℤ`-chain complex supported in degrees `0 ≤ k ≤ d`. -/
structure BorelSerreCornerComplex (d : ℕ) where
  /-- Underlying `ℕ`-indexed chain complex of `ℤ`-modules. -/
  complex : ChainComplex (ModuleCat ℤ) ℕ
  /-- Every chain group is finitely generated over `ℤ`. -/
  finite_X : ∀ k : ℕ, Module.Finite ℤ (complex.X k)
  /-- Vanishing of chain groups in degrees strictly above `d`. -/
  subsingleton_gt : ∀ k : ℕ, d < k → Subsingleton (complex.X k)

namespace BorelSerreCornerComplex
variable {d : ℕ} (C : BorelSerreCornerComplex d)
/-- Every homology group of a `BorelSerreCornerComplex` is finitely generated over `ℤ`. -/
theorem module_finite_homology (k : ℕ) : Module.Finite ℤ (C.complex.homology k) :=
  module_finite_chainComplex_homology C.complex k (C.finite_X k)

/-- Above degree `d`, every homology group of `C` vanishes (`Subsingleton`). -/
theorem subsingleton_homology_of_gt {k : ℕ} (hk : d < k) : Subsingleton (C.complex.homology k) :=
  subsingleton_shortComplex_homology (C.complex.sc k) (C.subsingleton_gt k hk)

/-- Degreewise rational Betti bound: `finrank ℚ (ℚ ⊗[ℤ] H_k(C)) ≤ finrank ℚ (ℚ ⊗[ℤ] C_k)`. -/
theorem finrank_rat_homology_le_chain (k : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] C.complex.homology k) ≤ Module.finrank ℚ (ℚ ⊗[ℤ] (C.complex.X k)) :=
  finrank_baseChange_shortComplex_homology_le (R := ℤ) (F := ℚ) (C.complex.sc k) (C.finite_X k)

/-- **Euler--Poincaré alternating sum identity** for bounded finite-rank `ℤ`-chain complexes. -/
theorem eulerPoincare_alternating_sum :
    (∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (Module.finrank ℚ (ℚ ⊗[ℤ] C.complex.homology k.1) : ℤ)) =
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (Module.finrank ℚ (ℚ ⊗[ℤ] (C.complex.X k.1)) : ℤ) :=
  eulerPoincare_of_subsingleton_top (R := ℤ) (F := ℚ) C.complex C.finite_X d
    (C.subsingleton_gt (d + 1) (Nat.lt_succ_self d))
end BorelSerreCornerComplex

/-! ## 3. Bounded `ℤ[G]`-Free Resolutions, Euler--Poincaré, and Serre Multiplicativity -/

/-- The `k`-th rational Betti number of a group `G`, `dim_ℚ (ℚ ⊗[ℤ] H_k(G, ℤ))`. -/
def groupBettiNumber (G : Type) [Group G] (k : ℕ) : ℕ :=
  Module.finrank ℚ (ℚ ⊗[ℤ] groupHomology (Rep.trivial ℤ G ℤ) k)

/-- Defining equation for `groupBettiNumber`. -/
theorem groupBettiNumber_def (G : Type) [Group G] (k : ℕ) :
    groupBettiNumber G k = Module.finrank ℚ (ℚ ⊗[ℤ] groupHomology (Rep.trivial ℤ G ℤ) k) := by rfl

/-- Truncated homological Euler characteristic `∑_{k=0}^d (-1)^k b_k(G)` up to degree `d`. -/
def homologicalEulerChar (G : Type) [Group G] (d : ℕ) : ℤ :=
  ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (groupBettiNumber G k.1 : ℤ)

/-- Defining equation for `homologicalEulerChar`. -/
theorem homologicalEulerChar_def (G : Type) [Group G] (d : ℕ) :
    homologicalEulerChar G d =
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (groupBettiNumber G k.1 : ℤ) := by rfl

private theorem finrank_rat_tensor_finsupp_int (n : ℕ) :
    Module.finrank ℚ (ℚ ⊗[ℤ] (Fin n →₀ ℤ)) = n := by
  let bRat : Module.Basis (Fin n) ℚ (ℚ ⊗[ℤ] (Fin n →₀ ℤ)) :=
    (Finsupp.basisSingleOne : Module.Basis (Fin n) ℤ (Fin n →₀ ℤ)).baseChange ℚ
  rw [Module.finrank_eq_card_basis bRat, Fintype.card_fin]

/-- **Coset Basis Decomposition of Free `ℤ[G]`-Modules** along `H ≤ G` of finite index. -/
def resFreeIso {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] (n : ℕ) :
    Rep.res H.subtype (Rep.free ℤ G (Fin n)) ≅ Rep.free ℤ H (Fin (H.index * n)) := by
  classical
  let _ : Fintype (G ⧸ H) := H.fintypeQuotientOfFiniteIndex
  let R₀ : Set G := (H.exists_isComplement_right 1).choose
  have hR : Subgroup.IsComplement (H : Set G) R₀ := (H.exists_isComplement_right 1).choose_spec.1
  let _ : Fintype R₀ := Fintype.ofEquiv _ hR.rightQuotientEquiv
  have hCardR : Fintype.card R₀ = H.index := by
    rw [Fintype.card_congr hR.rightQuotientEquiv.symm, QuotientGroup.card_quotient_rightRel H,
      Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let eR : Fin H.index ≃ R₀ := (Fintype.equivFinOfCardEq hCardR).symm
  let eHR : H × R₀ ≃ G := Equiv.ofBijective (fun p : H × R₀ => (p.1 : G) * (p.2 : G)) hR
  have heHR : ∀ (h : H) (r : R₀), eHR (h, r) = (h : G) * (r : G) := fun _ _ => rfl
  let eIdx : (Σ _ : Fin (H.index * n), H) ≃ (Σ _ : Fin n, G) :=
    { toFun := fun ⟨k, h⟩ => ⟨(finProdFinEquiv.symm k).2, eHR (h, eR (finProdFinEquiv.symm k).1)⟩
      invFun := fun ⟨i, g⟩ => ⟨finProdFinEquiv (eR.symm (eHR.symm g).2, i), (eHR.symm g).1⟩
      left_inv := fun ⟨_, _⟩ => by
        simp only [Prod.mk.eta, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
      right_inv := fun ⟨_, _⟩ => by
        simp only [Prod.mk.eta, Equiv.apply_symm_apply, finProdFinEquiv.symm_apply_apply] }
  let bG : Module.Basis (Σ _ : Fin n, G) ℤ (Fin n →₀ ℤ[G]) :=
    Finsupp.basis fun _ : Fin n => MonoidAlgebra.basis G ℤ
  have hbAct : ∀ (h₁ h₂ : H) (k : Fin (H.index * n)),
      (Rep.res H.subtype (Rep.free ℤ G (Fin n))).ρ h₁ (bG (eIdx ⟨k, h₂⟩)) =
        bG (eIdx ⟨k, h₁ * h₂⟩) := fun h₁ h₂ k => by
    change Representation.free ℤ G (Fin n) (h₁ : G)
      (bG ⟨(finProdFinEquiv.symm k).2, eHR (h₂, eR (finProdFinEquiv.symm k).1)⟩) =
      bG ⟨(finProdFinEquiv.symm k).2, eHR (h₁ * h₂, eR (finProdFinEquiv.symm k).1)⟩
    rw [heHR, heHR, Subgroup.coe_mul]
    simp only [bG, Finsupp.coe_basis, MonoidAlgebra.basis_apply, Representation.free_single_single,
      mul_assoc]
  exact (Rep.mkIso
    (((Rep.res H.subtype (Rep.free ℤ G (Fin n))).ρ).freeEquivOfBasis bG eIdx hbAct)).symm

/-- Bounded finite-rank `ℤ[G]`-free projective resolution of `ℤ` of length `d`. -/
structure FiniteFreeResolution (G : Type) [Group G] (d : ℕ) where
  /-- Ranks of the finitely generated free `ℤ[G]`-modules in degrees `0` through `d`. -/
  rank : Fin (d + 1) → ℕ
  /-- Underlying projective resolution of the trivial `ℤ[G]`-representation `ℤ`. -/
  resolution : ProjectiveResolution (Rep.trivial ℤ G ℤ)
  /-- Explicit `ℤ[G]`-free basis isomorphism in each active degree `k ≤ d`. -/
  basisIso : ∀ k : Fin (d + 1), resolution.complex.X k.1 ≅ Rep.free ℤ G (Fin (rank k))
  /-- Vanishing of the chain resolution strictly above degree `d`. -/
  isZero_gt : ∀ k : ℕ, d < k → IsZero (resolution.complex.X k)

namespace FiniteFreeResolution
/-- Formal alternating-rank Euler characteristic `∑_{k=0}^d (-1)^k rank_k` of `P`. -/
def eulerChar {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d) : ℤ :=
  ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (P.rank k : ℤ)

/-- Defining equation for `FiniteFreeResolution.eulerChar`. -/
theorem eulerChar_def {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d) :
    P.eulerChar = ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.1 * (P.rank k : ℤ) := by rfl

/-- Additive equivalence identifying `(M ⊗ P_k)_G` (for `k ≤ d`) with `Fin (P.rank k) →₀ M.V`. -/
def coinvariantsChainAddEquiv {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (M : Rep ℤ G) (k : Fin (d + 1)) :
    ((P.resolution.complex.coinvariantsTensorObj M).X k.1) ≃+ (Fin (P.rank k) →₀ M.V) :=
  let e1 := (((Rep.coinvariantsTensor ℤ G).obj M).mapIso (P.basisIso k)).toLinearEquiv
  let e2 := Rep.coinvariantsTensorFreeLEquiv M (Fin (P.rank k))
  { toFun := fun x => e2 (e1 x), invFun := fun y => e1.symm (e2.symm y)
    left_inv := fun x => by simp, right_inv := fun y => by simp
    map_add' := fun x y => (congrArg e2 (e1.map_add' x y)).trans (e2.map_add' (e1 x) (e1 y)) }

/-- Above degree `d`, the coinvariant chain module `(M ⊗ P_k)_G` is a categorical zero object. -/
theorem isZero_coinvariantsChain_of_gt {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (M : Rep ℤ G) {k : ℕ} (hk : d < k) :
    IsZero ((P.resolution.complex.coinvariantsTensorObj M).X k) :=
  ((Rep.coinvariantsTensor ℤ G).obj M).map_isZero (P.isZero_gt k hk)

/-- Coinvariant chain complex `(M ⊗ P_•)_G` packaged as a `BorelSerreCornerComplex d`. -/
def toBorelSerreCornerComplex {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (M : Rep ℤ G) (hM : Module.Finite ℤ M.V) : BorelSerreCornerComplex d where
  complex := P.resolution.complex.coinvariantsTensorObj M
  finite_X k := by
    by_cases hk : k ≤ d
    · exact module_finite_int_of_addEquiv (module_finite_finsupp_of hM)
        (P.coinvariantsChainAddEquiv M ⟨k, Nat.lt_succ_of_le hk⟩).symm
    · have hSub : Subsingleton ((P.resolution.complex.coinvariantsTensorObj M).X k) :=
        ModuleCat.subsingleton_of_isZero (P.isZero_coinvariantsChain_of_gt M (Nat.lt_of_not_ge hk))
      have _ : Finite ((P.resolution.complex.coinvariantsTensorObj M).X k) :=
        @Finite.of_subsingleton _ hSub
      exact inferInstance
  subsingleton_gt k hk := ModuleCat.subsingleton_of_isZero (P.isZero_coinvariantsChain_of_gt M hk)

/-- Any group `G` admitting a `FiniteFreeResolution G d` satisfies `IsHomologyFinGen G`. -/
theorem isHomologyFinGen {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d) :
    IsHomologyFinGen G := by
  classical
  intro k M hM
  exact module_finite_int_of_addEquiv ((P.toBorelSerreCornerComplex M hM).module_finite_homology k)
    (groupHomologyIso M k P.resolution).symm.toLinearEquiv.toAddEquiv

/-- Homological dimension bound: `H_k(G, M) = 0` (`Subsingleton`) in all degrees `k > d`. -/
theorem subsingleton_groupHomology_of_gt {G : Type} [Group G] {d : ℕ}
    (P : FiniteFreeResolution G d) (M : Rep ℤ G) {k : ℕ} (hk : d < k) :
    Subsingleton (groupHomology M k) := by
  classical
  have hSubHom : Subsingleton ((P.resolution.complex.coinvariantsTensorObj M).homology k) :=
    subsingleton_shortComplex_homology ((P.resolution.complex.coinvariantsTensorObj M).sc k)
      (ModuleCat.subsingleton_of_isZero (P.isZero_coinvariantsChain_of_gt M hk))
  exact @Equiv.subsingleton _ _ (groupHomologyIso M k P.resolution).toLinearEquiv.toEquiv hSubHom

/-- Degreewise Betti bound: for `k : Fin (d + 1)`, `groupBettiNumber G k.1 ≤ P.rank k`. -/
theorem groupBettiNumber_le_rank {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (k : Fin (d + 1)) : groupBettiNumber G k.1 ≤ P.rank k := by
  classical
  let M₀ : Rep ℤ G := Rep.trivial ℤ G ℤ
  let C₀ : BorelSerreCornerComplex d := P.toBorelSerreCornerComplex M₀ inferInstance
  have hIsoH : groupBettiNumber G k.1 = Module.finrank ℚ (ℚ ⊗[ℤ] C₀.complex.homology k.1) :=
    ((groupHomologyIso M₀ k.1 P.resolution).toLinearEquiv.baseChange ℤ ℚ _ _).finrank_eq
  have hIsoX : Module.finrank ℚ (ℚ ⊗[ℤ] (C₀.complex.X k.1)) = P.rank k := by
    let eLin : (C₀.complex.X k.1) ≃ₗ[ℤ] (Fin (P.rank k) →₀ ℤ) :=
      addEquivToIntLinearEquiv (P.coinvariantsChainAddEquiv M₀ k)
    rw [(eLin.baseChange ℤ ℚ _ _).finrank_eq, finrank_rat_tensor_finsupp_int]
  have hBound := C₀.finrank_rat_homology_le_chain k.1
  omega

/-- **Group-homological Euler--Poincaré Theorem**: `homologicalEulerChar G d = P.eulerChar`. -/
theorem homologicalEulerChar_eq_eulerChar {G : Type} [Group G] {d : ℕ}
    (P : FiniteFreeResolution G d) : homologicalEulerChar G d = P.eulerChar := by
  classical
  let M₀ : Rep ℤ G := Rep.trivial ℤ G ℤ
  let C₀ : BorelSerreCornerComplex d := P.toBorelSerreCornerComplex M₀ inferInstance
  have hLhs : homologicalEulerChar G d = ∑ k : Fin (d + 1),
      (-1 : ℤ) ^ k.1 * (Module.finrank ℚ (ℚ ⊗[ℤ] C₀.complex.homology k.1) : ℤ) :=
    Finset.sum_congr rfl fun k _ => by
      congr 2
      exact ((groupHomologyIso M₀ k.1 P.resolution).toLinearEquiv.baseChange ℤ ℚ _ _).finrank_eq
  have hRhs : (∑ k : Fin (d + 1),
        (-1 : ℤ) ^ k.1 * (Module.finrank ℚ (ℚ ⊗[ℤ] (C₀.complex.X k.1)) : ℤ)) = P.eulerChar :=
    Finset.sum_congr rfl fun k _ => by
      congr 2
      let eLin : (C₀.complex.X k.1) ≃ₗ[ℤ] (Fin (P.rank k) →₀ ℤ) :=
        addEquivToIntLinearEquiv (P.coinvariantsChainAddEquiv M₀ k)
      rw [(eLin.baseChange ℤ ℚ _ _).finrank_eq, finrank_rat_tensor_finsupp_int]
  rw [hLhs, C₀.eulerPoincare_alternating_sum, hRhs]

/-- Restricted augmentation morphism from `Res_H(P.complex)` to `(single₀).obj ℤ_H`. -/
def restrictedAugmentation {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (H : Subgroup G) :
    (((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj P.resolution.complex) ⟶
      (ChainComplex.single₀ (Rep ℤ H)).obj (Rep.trivial ℤ H ℤ) :=
  ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map P.resolution.π ≫
    (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor H.subtype)
      (ComplexShape.down ℕ) 0).hom.app (Rep.trivial ℤ G ℤ) ≫
    (ChainComplex.single₀ (Rep ℤ H)).map (resTrivialIso ℤ H.subtype ℤ).hom

/-- Quasi-isomorphism witness for `restrictedAugmentation`. -/
theorem quasiIso_restrictedAugmentation {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (H : Subgroup G) : QuasiIso (restrictedAugmentation P H) := by
  let F_H := (forget₂ (Rep ℤ H) (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let F_G := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)
  let m1 := ((Rep.resFunctor H.subtype).mapHomologicalComplex _).map P.resolution.π
  let m2 := (HomologicalComplex.singleMapHomologicalComplex (Rep.resFunctor H.subtype)
      (ComplexShape.down ℕ) 0).hom.app (Rep.trivial ℤ G ℤ) ≫
    (ChainComplex.single₀ (Rep ℤ H)).map (resTrivialIso ℤ H.subtype ℤ).hom
  have hPiG : QuasiIso (F_G.map P.resolution.π) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep ℤ G) (ModuleCat ℤ))).mpr P.resolution.quasiIso
  have hEq1 : F_H.map m1 =
      (P.resolution.complex.repResForget₂Iso H.subtype).hom ≫ F_G.map P.resolution.π ≫
        (((ChainComplex.single₀ (Rep ℤ G)).obj (Rep.trivial ℤ G ℤ)).repResForget₂Iso
          H.subtype).inv := by
    ext n : 2
    simp [F_H, F_G, m1]
  have hQ1 : QuasiIso (F_H.map m1) := by
    rw [hEq1]
    have hComp1 := _root_.quasiIso_comp
      (P.resolution.complex.repResForget₂Iso H.subtype).hom (F_G.map P.resolution.π)
      (hφ := inferInstance) (hφ' := hPiG)
    simpa [Category.assoc] using _root_.quasiIso_comp
      ((P.resolution.complex.repResForget₂Iso H.subtype).hom ≫ F_G.map P.resolution.π)
      (((ChainComplex.single₀ (Rep ℤ G)).obj (Rep.trivial ℤ G ℤ)).repResForget₂Iso H.subtype).inv
      (hφ := hComp1) (hφ' := inferInstance)
  have _ : IsIso m2 := by
    dsimp only [m2]
    infer_instance
  exact _root_.quasiIso_comp m1 m2
    (hφ := (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep ℤ H) (ModuleCat ℤ))).mp hQ1) (hφ' := inferInstance)

/-- **Restriction of a `FiniteFreeResolution` to a finite-index subgroup `H ≤ G`**. -/
def restrict {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d) (H : Subgroup G)
    [H.FiniteIndex] : FiniteFreeResolution H d where
  rank k := H.index * P.rank k
  resolution :=
    { complex := ((Rep.resFunctor H.subtype).mapHomologicalComplex _).obj P.resolution.complex
      projective n := by
        by_cases hn : n ≤ d
        · let nFin : Fin (d + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
          let isoN := (Rep.resFunctor H.subtype).mapIso (P.basisIso nFin) ≪≫
            resFreeIso H (P.rank nFin)
          exact Projective.of_iso isoN.symm inferInstance
        · exact ((Rep.resFunctor H.subtype).map_isZero
            (P.isZero_gt n (Nat.lt_of_not_ge hn))).projective
      π := restrictedAugmentation P H
      quasiIso := quasiIso_restrictedAugmentation P H }
  basisIso k := (Rep.resFunctor H.subtype).mapIso (P.basisIso k) ≪≫ resFreeIso H (P.rank k)
  isZero_gt k hk := (Rep.resFunctor H.subtype).map_isZero (P.isZero_gt k hk)

@[scoped simp] theorem restrict_rank {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (H : Subgroup G) [H.FiniteIndex] (k : Fin (d + 1)) :
    (P.restrict H).rank k = H.index * P.rank k := by rfl

/-- **Serre's Finite-Index Multiplicativity of the Euler Characteristic**. -/
theorem restrict_eulerChar {G : Type} [Group G] {d : ℕ} (P : FiniteFreeResolution G d)
    (H : Subgroup G) [H.FiniteIndex] : (P.restrict H).eulerChar = (H.index : ℤ) * P.eulerChar := by
  rw [eulerChar_def, eulerChar_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [restrict_rank, Nat.cast_mul]
  ring

/-- Homological Betti form of Serre's finite-index Euler characteristic formula. -/
theorem homologicalEulerChar_subgroup_eq_index_mul {G : Type} [Group G] {d : ℕ}
    (P : FiniteFreeResolution G d) (H : Subgroup G) [H.FiniteIndex] :
    homologicalEulerChar H d = (H.index : ℤ) * homologicalEulerChar G d := by
  rw [(P.restrict H).homologicalEulerChar_eq_eulerChar, P.homologicalEulerChar_eq_eulerChar,
    P.restrict_eulerChar H]

end FiniteFreeResolution

open scoped FiniteFreeResolution

/-! ## 4. Low-Degree, Finite-Group, and Rational Transfer Homology Finiteness -/

/-- **Unconditional Degree-`0` Homological Finite Generation** via `M.V ↠ H_0(G, M)`. -/
theorem isHomologyFinGenAt_zero (G : Type) [Group G] : IsHomologyFinGenAt G 0 := fun M hM =>
  module_finite_of_surj hM (groupHomology.H0π M).hom
    ((ModuleCat.epi_iff_surjective (groupHomology.H0π M)).mp inferInstance)

/-- Explicit `ℤ`-linear equivalence `H_0(G, M) ≃ₗ[ℤ] Coinvariants M.ρ`. -/
def H0CoinvariantsLinearEquiv {G : Type} [Group G] (M : Rep ℤ G) :
    groupHomology M 0 ≃ₗ[ℤ] Representation.Coinvariants M.ρ :=
  addEquivToIntLinearEquiv (groupHomology.H0Iso M).toLinearEquiv.toAddEquiv

/-- Explicit `ℤ`-linear isomorphism `H_1(G, ℤ) ≃ₗ[ℤ] Additive (Abelianization G)`. -/
def H1TrivialIntLinearEquiv (G : Type) [Group G] :
    groupHomology (Rep.trivial ℤ G ℤ) 1 ≃ₗ[ℤ] Additive (Group.Abelianization G) :=
  addEquivToIntLinearEquiv ((groupHomology.H1AddEquivOfIsTrivial (Rep.trivial ℤ G ℤ)).trans
    (_root_.TensorProduct.rid ℤ (Additive (Group.Abelianization G))).toAddEquiv)

/-- **Trivial-Coefficient `H_1(G, ℤ)` Finiteness** on any finitely generated group `G`. -/
theorem module_finite_H1_trivial_of_fg (G : Type) [Group G] [Group.FG G] :
    Module.Finite ℤ (groupHomology (Rep.trivial ℤ G ℤ) 1) := by
  have hAbFG : Group.FG (Group.Abelianization G) :=
    Monoid.fg_of_surjective Group.Abelianization.of QuotientGroup.mk_surjective
  have hFinAb : Module.Finite ℤ (Additive (Group.Abelianization G)) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp hAbFG)
  exact module_finite_int_of_addEquiv hFinAb (H1TrivialIntLinearEquiv G).symm.toAddEquiv

/-- **Schreier Descent for `H_1`** to any finite-index subgroup `H ≤ G`. -/
theorem module_finite_H1_trivial_subgroup_of_fg_of_finiteIndex (G : Type) [Group G] [Group.FG G]
    (H : Subgroup G) [H.FiniteIndex] :
    Group.FG H ∧ Module.Finite ℤ (groupHomology (Rep.trivial ℤ H ℤ) 1) :=
  have hFG : Group.FG H := Subgroup.fg_of_index_ne_zero H
  ⟨hFG, @module_finite_H1_trivial_of_fg H _ hFG⟩

/-- **Unconditional All-Degree Homology Finiteness for Finite Groups**. -/
theorem isHomologyFinGen_of_finite (G : Type) [Group G] [Finite G] : IsHomologyFinGen G :=
  fun k M hM => module_finite_chainComplex_homology (groupHomology.inhomogeneousChains M) k
    (module_finite_int_of_addEquiv (module_finite_finsupp_of (ι := Fin k → G) hM)
      (AddEquiv.refl ((Fin k → G) →₀ M.V)))

/-- **Rational Transfer Surjectivity** on corestriction `H_k(H, Res_H M) → H_k(G, M)`. -/
theorem surjective_rat_groupHomology_map_of_finiteIndex {G : Type} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (M : Rep ℚ G) (k : ℕ) :
    Function.Surjective (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) k).hom := by
  intro x
  have hIdxNe : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr H.index_ne_zero
  refine ⟨(H.index : ℚ)⁻¹ • TauCeti.groupHomology.transfer M H k x, ?_⟩
  rw [map_smul]
  have hComp := TauCeti.groupHomology.transfer_comp_map_subtype_id_apply M H k x
  change (groupHomology.map H.subtype (𝟙 (Rep.res H.subtype M)) k).hom
      (TauCeti.groupHomology.transfer M H k x) = H.index • x at hComp
  rw [hComp, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hIdxNe, one_smul]

/-- **Rational Transfer Injectivity** on `H_k(G, M) → H_k(H, Res_H M)`. -/
theorem injective_rat_transfer_of_finiteIndex {G : Type} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (M : Rep ℚ G) (k : ℕ) :
    Function.Injective (TauCeti.groupHomology.transfer M H k).hom := by
  intro x y hxy
  have hIdxNe : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr H.index_ne_zero
  have hSub : (TauCeti.groupHomology.transfer M H k) (x - y) = 0 := by
    change (TauCeti.groupHomology.transfer M H k).hom (x - y) = 0
    rw [map_sub, hxy, sub_self]
  have hKill := TauCeti.groupHomology.index_nsmul_eq_zero_of_transfer_eq_zero hSub
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hKill
  exact sub_eq_zero.mp ((smul_eq_zero.mp hKill).resolve_left hIdxNe)

/-- Trivial-coefficient specialization of rational corestriction surjectivity. -/
theorem surjective_rat_trivial_groupHomology_map_of_finiteIndex {G : Type} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (k : ℕ) :
    Function.Surjective
      (groupHomology.map H.subtype (resTrivialIso ℚ H.subtype ℚ).inv k).hom := by
  let ψ : Rep.trivial ℚ H ℚ ⟶ Rep.res H.subtype (Rep.trivial ℚ G ℚ) :=
    (resTrivialIso ℚ H.subtype ℚ).inv
  let f1 := (groupHomology.functor ℚ H k).map ψ
  let f2 := groupHomology.map H.subtype (𝟙 (Rep.res H.subtype (Rep.trivial ℚ G ℚ))) k
  have hFactor : groupHomology.map H.subtype ψ k = f1 ≫ f2 := by
    change groupHomology.map H.subtype ψ k = groupHomology.map (MonoidHom.id H) ψ k ≫ f2
    rw [← groupHomology.map_comp]
    exact groupHomology.map_congr (A := Rep.trivial ℚ H ℚ) (B := Rep.trivial ℚ G ℚ)
      (MonoidHom.comp_id H.subtype).symm (by simp [ψ]) k
  rw [hFactor]
  have _ : IsIso ψ := inferInstance
  exact (surjective_rat_groupHomology_map_of_finiteIndex H (Rep.trivial ℚ G ℚ) k).comp
    (ConcreteCategory.bijective_of_isIso f1).2

/-- **Rational Finite-Dimensionality Descent from Finite-Index Subgroups**. -/
theorem finrank_rat_groupHomology_le_of_finiteIndex {G : Type} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (k : ℕ)
    (hH : Module.Finite ℚ (groupHomology (Rep.trivial ℚ H ℚ) k)) :
    Module.Finite ℚ (groupHomology (Rep.trivial ℚ G ℚ) k) ∧
      Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) k) ≤
        Module.finrank ℚ (groupHomology (Rep.trivial ℚ H ℚ) k) :=
  let φ := (groupHomology.map H.subtype (resTrivialIso ℚ H.subtype ℚ).inv k).hom
  have hSurj := surjective_rat_trivial_groupHomology_map_of_finiteIndex H k
  ⟨module_finite_of_surj hH φ hSurj, finrank_le_of_surj hH φ hSurj⟩

/-! ## 5. Concrete `FiniteFreeResolution` Producers and Sharpness Counterexamples -/

/-- Zero object witness for any `X : Rep ℤ G` whose underlying carrier is `Subsingleton`. -/
theorem isZero_rep_of_subsingleton {G : Type} [Group G] (X : Rep ℤ G) [Subsingleton X] :
    IsZero X := by
  refine ⟨fun Y => ⟨{ default := 0, uniq := fun f => ?_ }⟩,
    fun Y => ⟨{ default := 0, uniq := fun f => ?_ }⟩⟩
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  · apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    ext y
    exact Subsingleton.elim _ _

/-- Representation isomorphism `Rep.free ℤ PUnit (Fin 1) ≅ Rep.trivial ℤ PUnit ℤ`. -/
def punitFreeOneIsoTrivial : Rep.free ℤ PUnit (Fin 1) ≅ Rep.trivial ℤ PUnit ℤ :=
  Rep.mkIso (Representation.Equiv.mk
    ((Finsupp.uniqueLinearEquiv ℤ (ℤ[PUnit]) (0 : Fin 1)).trans
      ((MonoidAlgebra.coeffLinearEquiv ℤ).trans (Finsupp.uniqueLinearEquiv ℤ ℤ (1 : PUnit))))
    fun g => by
      rw [Subsingleton.elim g 1, map_one, map_one]
      ext x
      rfl)

/-- **Producer 1 (`d = 0`, Trivial Group `PUnit`)**: length-`0` `FiniteFreeResolution` of `ℤ`. -/
def punitFiniteFreeResolution : FiniteFreeResolution PUnit 0 where
  rank := ![1]
  resolution :=
    { complex := (ChainComplex.single₀ (Rep ℤ PUnit)).obj (Rep.free ℤ PUnit (Fin 1))
      projective
        | 0 => inferInstanceAs (Projective (Rep.free ℤ PUnit (Fin 1)))
        | m + 1 => (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
            (Rep.free ℤ PUnit (Fin 1)) (m + 1) (Nat.succ_ne_zero m)).projective
      π := (ChainComplex.single₀ (Rep ℤ PUnit)).map punitFreeOneIsoTrivial.hom
      quasiIso := inferInstance }
  basisIso | ⟨0, _⟩ => Iso.refl (Rep.free ℤ PUnit (Fin 1))
  isZero_gt k hk := HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
    (Rep.free ℤ PUnit (Fin 1)) k (Nat.ne_of_gt hk)

/-- Euler characteristic verification on `PUnit`: `χ(PUnit) = 1`. -/
theorem punitFiniteFreeResolution_eulerChar :
    punitFiniteFreeResolution.eulerChar = 1 ∧ homologicalEulerChar PUnit 0 = 1 :=
  have h1 : punitFiniteFreeResolution.eulerChar = 1 := by
    simp [FiniteFreeResolution.eulerChar_def, punitFiniteFreeResolution]
  ⟨h1, punitFiniteFreeResolution.homologicalEulerChar_eq_eulerChar.trans h1⟩

/-- Length-`2` contracted free resolution constructor `0 → F₂ --d₂--> F₁ --d₁--> F₀ → ℤ`. -/
def mkFiniteFreeResolution2 {G : Type} [Group G] (r₀ r₁ r₂ : ℕ)
    (d₂ : Rep.free ℤ G (Fin r₂) ⟶ Rep.free ℤ G (Fin r₁))
    (d₁ : Rep.free ℤ G (Fin r₁) ⟶ Rep.free ℤ G (Fin r₀))
    (ε : Rep.free ℤ G (Fin r₀) ⟶ Rep.trivial ℤ G ℤ) (hd₂d₁ : d₂ ≫ d₁ = 0) (hd₁ε : d₁ ≫ ε = 0)
    (η : ℤ →ₗ[ℤ] (Fin r₀ →₀ ℤ[G])) (s₀ : (Fin r₀ →₀ ℤ[G]) →ₗ[ℤ] (Fin r₁ →₀ ℤ[G]))
    (s₁ : (Fin r₁ →₀ ℤ[G]) →ₗ[ℤ] (Fin r₂ →₀ ℤ[G])) (hηε : ∀ z : ℤ, ε.hom (η z) = z)
    (hs₀ : ∀ x : Fin r₀ →₀ ℤ[G], d₁.hom (s₀ x) + η (ε.hom x) = x)
    (hs₁ : ∀ y : Fin r₁ →₀ ℤ[G], s₀ (d₁.hom y) + d₂.hom (s₁ y) = y)
    (hs₂ : ∀ w : Fin r₂ →₀ ℤ[G], s₁ (d₂.hom w) = w) : FiniteFreeResolution G 2 :=
  let X : ℕ → Rep ℤ G
    | 0 => Rep.free ℤ G (Fin r₀) | 1 => Rep.free ℤ G (Fin r₁)
    | 2 => Rep.free ℤ G (Fin r₂) | _ + 3 => Rep.trivial ℤ G PUnit
  let dFun : ∀ n : ℕ, X (n + 1) ⟶ X n | 0 => d₁ | 1 => d₂ | _ + 2 => 0
  let C : ChainComplex (Rep ℤ G) ℕ := ChainComplex.of X dFun fun
    | 0 => hd₂d₁ | 1 | _ + 2 => zero_comp
  have hd10 : C.d 1 0 = d₁ := ChainComplex.of_d X dFun 0
  have hd21 : C.d 2 1 = d₂ := ChainComplex.of_d X dFun 1
  let π : C ⟶ (ChainComplex.single₀ (Rep ℤ G)).obj (Rep.trivial ℤ G ℤ) :=
    (C.toSingle₀Equiv (Rep.trivial ℤ G ℤ)).symm ⟨ε, hd10.symm ▸ hd₁ε⟩
  have hQuasi : QuasiIso π := by
    rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
      (forget₂ (Rep ℤ G) (ModuleCat ℤ))]
    let F := (forget₂ (Rep ℤ G) (ModuleCat ℤ)).mapHomologicalComplex (ComplexShape.down ℕ)
    let K := F.obj C
    let S₀ := (ChainComplex.single₀ (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)
    let isoS := (HomologicalComplex.singleMapHomologicalComplex (forget₂ (Rep ℤ G) (ModuleCat ℤ))
      (ComplexShape.down ℕ) 0).app (Rep.trivial ℤ G ℤ)
    let homK : K ⟶ S₀ := F.map π ≫ isoS.hom
    let invK : S₀ ⟶ K := (ChainComplex.fromSingle₀Equiv K (ModuleCat.of ℤ ℤ)).symm
      (ModuleCat.ofHom η)
    have hHom0 : homK.f 0 = ModuleCat.ofHom ε.hom.toLinearMap := by
      change (forget₂ (Rep ℤ G) (ModuleCat ℤ)).map (π.f 0) ≫ isoS.hom.f 0 = _
      rw [show π.f 0 = ε from ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    have hInvHom : invK ≫ homK = 𝟙 S₀ := HomologicalComplex.hom_ext _ _ fun
      | 0 => by
        change invK.f 0 ≫ homK.f 0 = 𝟙 _
        rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_zero, hHom0]
        apply ModuleCat.hom_ext
        exact LinearMap.ext fun z => hηε z
      | m + 1 => (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
          (ModuleCat.of ℤ ℤ) (m + 1) (Nat.succ_ne_zero m)).eq_of_src _ _
    let hMap : ∀ i j : ℕ, K.X i ⟶ K.X j
      | 0, 1 => ModuleCat.ofHom s₀ | 1, 2 => ModuleCat.ofHom s₁ | _, _ => 0
    have hKd10 : K.d 1 0 = ModuleCat.ofHom d₁.hom.toLinearMap :=
      congrArg ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).map) hd10
    have hKd21 : K.d 2 1 = ModuleCat.ofHom d₂.hom.toLinearMap :=
      congrArg ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).map) hd21
    have hIdHom : Homotopy (𝟙 K) (homK ≫ invK) :=
      { hom := hMap
        zero := fun i j hij => match i, j with
          | 0, 1 | 1, 2 => False.elim (hij rfl)
          | 0, 0 | 0, _ + 2 | 1, 0 | 1, 1 | 1, _ + 3 | _ + 2, _ => rfl
        comm := fun
          | 0 => by
            rw [_root_.dNext_eq_zero _ 0 (by simp), _root_.prevD_eq hMap (j' := 1) rfl, zero_add]
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x => ?_
            change x = (hMap 0 1 ≫ K.d 1 0) x + (homK.f 0 ≫ invK.f 0) x
            rw [hKd10, hHom0, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
            exact (hs₀ x).symm
          | 1 => by
            rw [_root_.dNext_eq hMap (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
              _root_.prevD_eq hMap (show (ComplexShape.down ℕ).Rel 2 1 from rfl)]
            have hInv1 : (homK ≫ invK).f 1 = 0 := by
              change homK.f 1 ≫ invK.f 1 = 0
              rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_succ, comp_zero]
            rw [hInv1, add_zero]
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun y => ?_
            change y = (K.d 1 0 ≫ hMap 0 1) y + (hMap 1 2 ≫ K.d 2 1) y
            rw [hKd10, hKd21]
            exact (hs₁ y).symm
          | 2 => by
            rw [_root_.dNext_eq hMap (show (ComplexShape.down ℕ).Rel 2 1 from rfl),
              _root_.prevD_eq hMap (show (ComplexShape.down ℕ).Rel 3 2 from rfl)]
            have hInv2 : (homK ≫ invK).f 2 = 0 := by
              change homK.f 2 ≫ invK.f 2 = 0
              rw [ChainComplex.fromSingle₀Equiv_symm_apply_f_succ, comp_zero]
            have hH23 : hMap 2 3 = 0 := rfl
            rw [hInv2, hH23, zero_comp, add_zero, add_zero]
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun w => ?_
            change w = (K.d 2 1 ≫ hMap 1 2) w
            rw [hKd21]
            exact (hs₂ w).symm
          | k + 3 => ((forget₂ (Rep ℤ G) (ModuleCat ℤ)).map_isZero
              (isZero_rep_of_subsingleton (Rep.trivial ℤ G PUnit))).eq_of_src _ _ }
    let heq : HomotopyEquiv K S₀ := ⟨homK, invK, hIdHom.symm, Homotopy.ofEq hInvHom⟩
    have hFactor : F.map π = heq.hom ≫ isoS.inv := by simp [heq, homK]
    rw [hFactor]
    exact _root_.quasiIso_comp heq.hom isoS.inv (hφ := heq.quasiIso_hom) (hφ' := inferInstance)
  { rank := ![r₀, r₁, r₂]
    resolution :=
      { complex := C
        projective := fun
          | 0 => inferInstanceAs (Projective (Rep.free ℤ G (Fin r₀)))
          | 1 => inferInstanceAs (Projective (Rep.free ℤ G (Fin r₁)))
          | 2 => inferInstanceAs (Projective (Rep.free ℤ G (Fin r₂)))
          | _ + 3 => (isZero_rep_of_subsingleton (Rep.trivial ℤ G PUnit)).projective
        π := π, quasiIso := hQuasi }
    basisIso := fun
      | ⟨0, _⟩ => Iso.refl (Rep.free ℤ G (Fin r₀)) | ⟨1, _⟩ => Iso.refl (Rep.free ℤ G (Fin r₁))
      | ⟨2, _⟩ => Iso.refl (Rep.free ℤ G (Fin r₂))
    isZero_gt := fun k hk => by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      exact isZero_rep_of_subsingleton (Rep.trivial ℤ G PUnit) }

/-- Length-`1` contracted free resolution constructor `0 → F₁ --d₁--> F₀ --ε--> ℤ → 0`. -/
def mkFiniteFreeResolution1 {G : Type} [Group G] (r₀ r₁ : ℕ)
    (d₁ : Rep.free ℤ G (Fin r₁) ⟶ Rep.free ℤ G (Fin r₀))
    (ε : Rep.free ℤ G (Fin r₀) ⟶ Rep.trivial ℤ G ℤ) (hd₁ε : d₁ ≫ ε = 0)
    (η : ℤ →ₗ[ℤ] (Fin r₀ →₀ ℤ[G])) (s₀ : (Fin r₀ →₀ ℤ[G]) →ₗ[ℤ] (Fin r₁ →₀ ℤ[G]))
    (hηε : ∀ z : ℤ, ε.hom (η z) = z)
    (hs₀ : ∀ x : Fin r₀ →₀ ℤ[G], d₁.hom (s₀ x) + η (ε.hom x) = x)
    (hs₁ : ∀ y : Fin r₁ →₀ ℤ[G], s₀ (d₁.hom y) = y) : FiniteFreeResolution G 1 :=
  let P2 := mkFiniteFreeResolution2 r₀ r₁ 0 0 d₁ ε zero_comp hd₁ε η s₀ 0 hηε hs₀
    (fun y => by simp [hs₁ y]) (fun _ => Subsingleton.elim _ _)
  { rank := ![r₀, r₁], resolution := P2.resolution
    basisIso := fun
      | ⟨0, _⟩ => Iso.refl (Rep.free ℤ G (Fin r₀)) | ⟨1, _⟩ => Iso.refl (Rep.free ℤ G (Fin r₁))
    isZero_gt := fun k hk => by
      by_cases hk2 : k = 2
      · subst hk2
        exact isZero_rep_of_subsingleton (Rep.free ℤ G (Fin 0))
      · exact P2.isZero_gt k (by omega) }

private theorem one_smul_int_mod {V : Type*} [AddCommGroup V] {m : Module ℤ V} (x : V) :
    @HSMul.hSMul ℤ V V (@instHSMul ℤ V m.toDistribMulAction.toDistribSMul.toSMul) 1 x = x :=
  @one_smul ℤ V _ m.toDistribMulAction.toMulAction x

private theorem rep_freeLift_single_one {G : Type} [Group G] {α : Type} (A : Rep ℤ G)
    (f : α → A) (i : α) (g : G) :
    (Rep.freeLift ℤ G A f).hom (Finsupp.single i (MonoidAlgebra.single g 1)) = A.ρ g (f i) :=
  (Representation.freeLift_single_single A.ρ i g (1 : ℤ) f).trans (one_smul_int_mod _)

/-- Basis-element extensionality on `Fin r →₀ ℤ[G]` for `ℤ`-linear maps. -/
theorem finsupp_groupRing_ext {G M : Type*} [Group G] [AddCommGroup M] [Module ℤ M] {r : ℕ}
    {f₁ f₂ : (Fin r →₀ ℤ[G]) →ₗ[ℤ] M}
    (h : ∀ (i : Fin r) (g : G), f₁ (Finsupp.single i (MonoidAlgebra.single g 1)) =
      f₂ (Finsupp.single i (MonoidAlgebra.single g 1)))
    (x : Fin r →₀ ℤ[G]) : f₁ x = f₂ x := by
  refine LinearMap.congr_fun ?_ x
  exact Finsupp.lhom_ext' fun i => MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring (h i g)

/-- Laurent telescoping sum `S(n) ∈ ℤ[Multiplicative ℤ]` with `S(n + 1) - S(n) = t^n`. -/
def intGeomSum : ℤ → ℤ[Multiplicative ℤ]
  | Int.ofNat k => ∑ j ∈ Finset.range k, MonoidAlgebra.single (Multiplicative.ofAdd (j : ℤ)) 1
  | Int.negSucc k => - ∑ j ∈ Finset.range (k + 1),
      MonoidAlgebra.single (Multiplicative.ofAdd (Int.negSucc k + (j : ℤ))) 1

@[scoped simp] theorem intGeomSum_zero : intGeomSum 0 = 0 := by simp [intGeomSum]

/-- Fundamental difference equation `intGeomSum (n + 1) - intGeomSum n = t^n`. -/
theorem intGeomSum_add_one_sub (n : ℤ) :
    intGeomSum (n + 1) - intGeomSum n = MonoidAlgebra.single (Multiplicative.ofAdd n) 1 := by
  cases n with
  | ofNat k =>
    have hk : (Int.ofNat k : ℤ) + 1 = Int.ofNat (k + 1) := rfl
    rw [hk]
    simp only [intGeomSum, Finset.sum_range_succ, Int.ofNat_eq_natCast]
    abel
  | negSucc k =>
    cases k with
    | zero =>
      have h0 : Int.negSucc 0 + 1 = 0 := rfl
      rw [h0, intGeomSum_zero]
      simp [intGeomSum]
    | succ m =>
      have hm : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [hm]
      simp only [intGeomSum]
      rw [Finset.sum_range_succ' _ (m + 1)]
      have hShift : (∑ i ∈ Finset.range (m + 1),
          MonoidAlgebra.single (Multiplicative.ofAdd (Int.negSucc (m + 1) + ↑(i + 1))) (1 : ℤ)) =
          ∑ j ∈ Finset.range (m + 1),
            MonoidAlgebra.single (Multiplicative.ofAdd (Int.negSucc m + (j : ℤ))) (1 : ℤ) :=
        Finset.sum_congr rfl fun _ _ => by
          congr 2
          omega
      rw [hShift, Nat.cast_zero, add_zero]
      abel

/-- Universal telescoping lemma for `intGeomSum`: `Φ(intGeomSum n) = u n - u 0`. -/
theorem map_intGeomSum_telescoping {M : Type*} [AddCommGroup M]
    (Φ : ℤ[Multiplicative ℤ] →+ M) (u : ℤ → M)
    (hΦ : ∀ n : ℤ, Φ (MonoidAlgebra.single (Multiplicative.ofAdd n) 1) = u (n + 1) - u n)
    (n : ℤ) : Φ (intGeomSum n) = u n - u 0 := by
  induction n using Int.induction_on with
  | zero => rw [intGeomSum_zero, map_zero, sub_self]
  | succ k ih =>
    rw [eq_add_of_sub_eq (intGeomSum_add_one_sub k), map_add, ih, hΦ]
    abel
  | pred k ih =>
    have hStep := intGeomSum_add_one_sub (-(k : ℤ) - 1)
    have hSimp : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
    rw [hSimp] at hStep
    have hSub : intGeomSum (-(k : ℤ) - 1) = intGeomSum (-(k : ℤ)) -
        MonoidAlgebra.single (Multiplicative.ofAdd (-(k : ℤ) - 1)) 1 := by
      rw [eq_add_of_sub_eq hStep, add_sub_cancel_left]
    rw [hSub, map_sub, ih, hΦ, hSimp]
    abel

/-- Standard Laurent basis element `t^n` in `Fin 1 →₀ ℤ[Multiplicative ℤ]`. -/
abbrev intBasis (n : ℤ) : Fin 1 →₀ ℤ[Multiplicative ℤ] :=
  Finsupp.single 0 (MonoidAlgebra.single (Multiplicative.ofAdd n) 1)

/-- Multiplication by `t - 1` on `Rep.free ℤ (Multiplicative ℤ) (Fin 1)`. -/
def intD1 : Rep.free ℤ (Multiplicative ℤ) (Fin 1) ⟶ Rep.free ℤ (Multiplicative ℤ) (Fin 1) :=
  Rep.freeLift ℤ (Multiplicative ℤ) (Rep.free ℤ (Multiplicative ℤ) (Fin 1)) fun _ =>
    intBasis 1 - intBasis 0

/-- Augmentation `ℤ[t^{±1}] → ℤ` sending `t^n ↦ 1`. -/
def intEps : Rep.free ℤ (Multiplicative ℤ) (Fin 1) ⟶ Rep.trivial ℤ (Multiplicative ℤ) ℤ :=
  Rep.freeLift ℤ (Multiplicative ℤ) (Rep.trivial ℤ (Multiplicative ℤ) ℤ) fun _ => (1 : ℤ)

/-- `ℤ`-linear section `1 ↦ t^0` of `intEps`. -/
def intEta : ℤ →ₗ[ℤ] (Fin 1 →₀ ℤ[Multiplicative ℤ]) := LinearMap.toSpanSingleton ℤ _ (intBasis 0)

/-- `ℤ`-linear contracting homotopy `t^n ↦ S(n)` for `intD1`. -/
def intS0 : (Fin 1 →₀ ℤ[Multiplicative ℤ]) →ₗ[ℤ] (Fin 1 →₀ ℤ[Multiplicative ℤ]) :=
  Finsupp.lsum ℤ fun _ : Fin 1 => Finsupp.lsingle (0 : Fin 1) ∘ₗ
    (Finsupp.lsum ℤ fun g : Multiplicative ℤ =>
      LinearMap.toSpanSingleton ℤ _ (intGeomSum (Multiplicative.toAdd g))) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem intD1_single (n : ℤ) : intD1.hom (intBasis n) = intBasis (n + 1) - intBasis n := by
  rw [intD1, intBasis, rep_freeLift_single_one]
  change Representation.free ℤ (Multiplicative ℤ) (Fin 1) (Multiplicative.ofAdd n)
    (intBasis 1 - intBasis 0) = _
  rw [map_sub, intBasis, intBasis, Representation.free_single_single,
    Representation.free_single_single, ← ofAdd_add, ← ofAdd_add, add_zero]

theorem intEps_single (n : ℤ) : intEps.hom (intBasis n) = 1 := by
  rw [intEps, intBasis, rep_freeLift_single_one]
  rfl

theorem intD1_comp_intEps : intD1 ≫ intEps = 0 := by
  refine Rep.free_ext ℤ (Multiplicative ℤ) _ (intD1 ≫ intEps) 0 fun i => ?_
  fin_cases i
  change intEps.hom (intD1.hom (intBasis 0)) = 0
  rw [intD1_single, map_sub, intEps_single, intEps_single, sub_self]

/-- **Producer 2 (`d = 1`, Infinite Cyclic Group `Multiplicative ℤ`)**: explicit free resolution
`0 → ℤ[t^{±1}] --(t - 1)--> ℤ[t^{±1}] --ε--> ℤ → 0` of ranks `![1, 1]` and `χ(ℤ) = 0`. -/
def intFiniteFreeResolution : FiniteFreeResolution (Multiplicative ℤ) 1 :=
  mkFiniteFreeResolution1 1 1 intD1 intEps intD1_comp_intEps intEta intS0
    (fun z => by
      change intEps.hom (z • intBasis 0) = z
      rw [map_smul, intEps_single, smul_eq_mul, mul_one])
    (fun x => by
      refine finsupp_groupRing_ext (f₁ := intD1.hom.toLinearMap.comp intS0 +
          intEta.comp intEps.hom.toLinearMap) (f₂ := LinearMap.id) (fun i g => ?_) x
      fin_cases i
      obtain ⟨n, rfl⟩ : ∃ n : ℤ, Multiplicative.ofAdd n = g := ⟨Multiplicative.toAdd g, rfl⟩
      have hs : intS0 (intBasis n) = Finsupp.single 0 (intGeomSum n) := by simp [intS0, intBasis]
      have hEta1 : intEta 1 = intBasis 0 := one_smul ℤ (intBasis 0)
      have hTel := map_intGeomSum_telescoping
        (intD1.hom.toLinearMap.comp (Finsupp.lsingle (R := ℤ) (0 : Fin 1))).toAddMonoidHom
        intBasis intD1_single n
      change intD1.hom (intS0 (intBasis n)) + intEta (intEps.hom (intBasis n)) = intBasis n
      rw [hs, intEps_single, hEta1]
      change (intD1.hom.toLinearMap.comp (Finsupp.lsingle (R := ℤ) (0 : Fin 1))).toAddMonoidHom
          (intGeomSum n) + intBasis 0 = intBasis n
      rw [hTel, sub_add_cancel])
    (fun y => by
      refine finsupp_groupRing_ext (f₁ := intS0.comp intD1.hom.toLinearMap) (f₂ := LinearMap.id)
        (fun i g => ?_) y
      fin_cases i
      obtain ⟨n, rfl⟩ : ∃ n : ℤ, Multiplicative.ofAdd n = g := ⟨Multiplicative.toAdd g, rfl⟩
      have hs : ∀ m : ℤ, intS0 (intBasis m) = Finsupp.single 0 (intGeomSum m) :=
        fun m => by simp [intS0, intBasis]
      change intS0 (intD1.hom (intBasis n)) = intBasis n
      rw [intD1_single, map_sub, hs, hs, ← Finsupp.single_sub, intGeomSum_add_one_sub])

@[scoped simp] theorem intFiniteFreeResolution_rank : intFiniteFreeResolution.rank = ![1, 1] := by
  rfl

/-- Euler characteristic of `Multiplicative ℤ`: `χ(ℤ) = 1 - 1 = 0`. -/
theorem intFiniteFreeResolution_eulerChar :
    intFiniteFreeResolution.eulerChar = 0 ∧ homologicalEulerChar (Multiplicative ℤ) 1 = 0 :=
  have h0 : intFiniteFreeResolution.eulerChar = 0 := by
    simp [FiniteFreeResolution.eulerChar_def, Fin.sum_univ_two]
  ⟨h0, intFiniteFreeResolution.homologicalEulerChar_eq_eulerChar.trans h0⟩

/-- Subgroup `mℤ ≤ Multiplicative ℤ` of integer multiples of `m : ℕ`. -/
def intMultiplesSubgroup (m : ℕ) : Subgroup (Multiplicative ℤ) :=
  (AddSubgroup.zmultiples (m : ℤ)).toSubgroup

/-- Index `[ℤ : mℤ] = m` and coset-index scaling on `mℤ ≤ ℤ` (`rank = ![m, m]`, `χ(mℤ) = 0`). -/
theorem intMultiplesSubgroup_index_and_restrict (m : ℕ) [NeZero m] :
    (intMultiplesSubgroup m).FiniteIndex ∧ (intMultiplesSubgroup m).index = m ∧
      ∀ (_ : (intMultiplesSubgroup m).FiniteIndex),
        (intFiniteFreeResolution.restrict (intMultiplesSubgroup m)).rank = ![m, m] ∧
          (intFiniteFreeResolution.restrict (intMultiplesSubgroup m)).eulerChar = 0 := by
  let φ : Multiplicative ℤ →* Multiplicative (ZMod m) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))
  have hSurj : Function.Surjective φ := fun z =>
    ⟨Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ℤ), by
      change Multiplicative.ofAdd (((Multiplicative.toAdd z).val : ℤ) : ZMod m) = z
      simp⟩
  have hKer : φ.ker = intMultiplesSubgroup m := by
    ext g
    change Multiplicative.ofAdd ((Multiplicative.toAdd g : ℤ) : ZMod m) = 1 ↔
      Multiplicative.toAdd g ∈ AddSubgroup.zmultiples (m : ℤ)
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
      AddSubgroup.mem_zmultiples_iff]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, by simp [hk, mul_comm]⟩,
      fun ⟨k, hk⟩ => ⟨k, by simp [← hk, mul_comm]⟩⟩
  have hIdx : (intMultiplesSubgroup m).index = m := by
    rw [← hKer, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hSurj,
      Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_multiplicative, ZMod.card]
  have hNe : (intMultiplesSubgroup m).index ≠ 0 := by
    rw [hIdx]
    exact NeZero.ne m
  refine ⟨⟨hNe⟩, hIdx, fun _ => ⟨?_, ?_⟩⟩
  · ext k
    fin_cases k
    · simp [hIdx]
    · simp [hIdx]
  · rw [intFiniteFreeResolution.restrict_eulerChar, intFiniteFreeResolution_eulerChar.1, mul_zero]

/-- Standard Koszul basis element `e_i · u^a v^b` in `Fin n →₀ ℤ[Multiplicative (ℤ × ℤ)]`. -/
abbrev koszulBasis {n : ℕ} (i : Fin n) (a b : ℤ) : Fin n →₀ ℤ[Multiplicative (ℤ × ℤ)] :=
  Finsupp.single i (MonoidAlgebra.single (Multiplicative.ofAdd (a, b)) 1)

/-- Second Koszul differential `(-(v - 1), u - 1)` on `ℤ[ℤ × ℤ]`. -/
def koszulD2 :
    Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1) ⟶ Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 2) :=
  Rep.freeLift ℤ (Multiplicative (ℤ × ℤ)) (Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 2)) fun _ =>
    -(koszulBasis 0 0 1 - koszulBasis 0 0 0) + (koszulBasis 1 1 0 - koszulBasis 1 0 0)

/-- First Koszul differential `(u - 1, v - 1)` on `ℤ[ℤ × ℤ]⊕²`. -/
def koszulD1 :
    Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 2) ⟶ Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1) :=
  Rep.freeLift ℤ (Multiplicative (ℤ × ℤ)) (Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1))
    ![koszulBasis 0 1 0 - koszulBasis 0 0 0, koszulBasis 0 0 1 - koszulBasis 0 0 0]

/-- Koszul augmentation `ℤ[ℤ × ℤ] → ℤ`. -/
def koszulEps :
    Rep.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1) ⟶ Rep.trivial ℤ (Multiplicative (ℤ × ℤ)) ℤ :=
  Rep.freeLift ℤ (Multiplicative (ℤ × ℤ)) (Rep.trivial ℤ (Multiplicative (ℤ × ℤ)) ℤ) fun _ => 1

/-- Embedding `t^m ↦ u^m v^b` from `ℤ[ℤ]` into `ℤ[ℤ × ℤ]` at fixed second exponent `b`. -/
def koszulLiftFst (b : ℤ) : ℤ[Multiplicative ℤ] →ₗ[ℤ] ℤ[Multiplicative (ℤ × ℤ)] :=
  (Finsupp.lsum ℤ fun x : Multiplicative ℤ => LinearMap.toSpanSingleton ℤ _
    (MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd x, b)) 1)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- Embedding `t^m ↦ v^m` from `ℤ[ℤ]` into `ℤ[ℤ × ℤ]` along the second factor. -/
def koszulLiftSnd : ℤ[Multiplicative ℤ] →ₗ[ℤ] ℤ[Multiplicative (ℤ × ℤ)] :=
  (Finsupp.lsum ℤ fun y : Multiplicative ℤ => LinearMap.toSpanSingleton ℤ _
    (MonoidAlgebra.single (Multiplicative.ofAdd (0, Multiplicative.toAdd y)) 1)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

@[scoped simp] theorem koszulLiftFst_single (b m : ℤ) :
    koszulLiftFst b (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (m, b)) 1 := by simp [koszulLiftFst]

@[scoped simp] theorem koszulLiftSnd_single (m : ℤ) :
    koszulLiftSnd (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd (0, m)) 1 := by simp [koszulLiftSnd]

/-- `ℤ`-linear section `1 ↦ u^0 v^0` of `koszulEps`. -/
def koszulEta : ℤ →ₗ[ℤ] (Fin 1 →₀ ℤ[Multiplicative (ℤ × ℤ)]) :=
  LinearMap.toSpanSingleton ℤ _ (koszulBasis 0 0 0)

/-- Degree-`0` Koszul contracting homotopy `u^a v^b ↦ (S(a) v^b, S(b))`. -/
def koszulS0 :
    (Fin 1 →₀ ℤ[Multiplicative (ℤ × ℤ)]) →ₗ[ℤ] (Fin 2 →₀ ℤ[Multiplicative (ℤ × ℤ)]) :=
  Finsupp.lsum ℤ fun _ : Fin 1 => (Finsupp.lsum ℤ fun g : Multiplicative (ℤ × ℤ) =>
    LinearMap.toSpanSingleton ℤ _
      (Finsupp.single 0 (koszulLiftFst (Multiplicative.toAdd g).2
          (intGeomSum (Multiplicative.toAdd g).1)) +
        Finsupp.single 1 (koszulLiftSnd (intGeomSum (Multiplicative.toAdd g).2)))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

/-- Degree-`1` Koszul contracting homotopy `(0, u^a v^b ↦ S(a) v^b)`. -/
def koszulS1 :
    (Fin 2 →₀ ℤ[Multiplicative (ℤ × ℤ)]) →ₗ[ℤ] (Fin 1 →₀ ℤ[Multiplicative (ℤ × ℤ)]) :=
  Finsupp.lsum ℤ ![0, (Finsupp.lsum ℤ fun g : Multiplicative (ℤ × ℤ) =>
    LinearMap.toSpanSingleton ℤ _ (Finsupp.single 0
      (koszulLiftFst (Multiplicative.toAdd g).2 (intGeomSum (Multiplicative.toAdd g).1)))) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap]

@[scoped simp] theorem koszulS0_zero (a b : ℤ) : koszulS0 (koszulBasis 0 a b) =
    Finsupp.single 0 (koszulLiftFst b (intGeomSum a)) +
      Finsupp.single 1 (koszulLiftSnd (intGeomSum b)) := by simp [koszulS0, koszulBasis]

@[scoped simp] theorem koszulS1_zero (a b : ℤ) : koszulS1 (koszulBasis 0 a b) = 0 := by
  rw [koszulS1, koszulBasis, Finsupp.lsum_single, Matrix.cons_val_zero, LinearMap.zero_apply]

@[scoped simp] theorem koszulS1_one (a b : ℤ) :
    koszulS1 (koszulBasis 1 a b) = Finsupp.single 0 (koszulLiftFst b (intGeomSum a)) := by
  rw [koszulS1, koszulBasis, Finsupp.lsum_single, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp

theorem koszulD1_0 (a b : ℤ) :
    koszulD1.hom (koszulBasis 0 a b) = koszulBasis 0 (a + 1) b - koszulBasis 0 a b := by
  rw [koszulD1, koszulBasis, rep_freeLift_single_one, Matrix.cons_val_zero]
  change Representation.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1) (Multiplicative.ofAdd (a, b))
    (koszulBasis 0 1 0 - koszulBasis 0 0 0) = _
  rw [map_sub, koszulBasis, koszulBasis, Representation.free_single_single,
    Representation.free_single_single, ← ofAdd_add, ← ofAdd_add]
  simp only [Prod.mk_add_mk, add_zero]

theorem koszulD1_1 (a b : ℤ) :
    koszulD1.hom (koszulBasis 1 a b) = koszulBasis 0 a (b + 1) - koszulBasis 0 a b := by
  rw [koszulD1, koszulBasis, rep_freeLift_single_one, Matrix.cons_val_one, Matrix.cons_val_zero]
  change Representation.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 1) (Multiplicative.ofAdd (a, b))
    (koszulBasis 0 0 1 - koszulBasis 0 0 0) = _
  rw [map_sub, koszulBasis, koszulBasis, Representation.free_single_single,
    Representation.free_single_single, ← ofAdd_add, ← ofAdd_add]
  simp only [Prod.mk_add_mk, add_zero]

theorem koszulD2_0 (a b : ℤ) :
    koszulD2.hom (koszulBasis 0 a b) = -(koszulBasis 0 a (b + 1) - koszulBasis 0 a b) +
      (koszulBasis 1 (a + 1) b - koszulBasis 1 a b) := by
  rw [koszulD2, koszulBasis, rep_freeLift_single_one]
  change Representation.free ℤ (Multiplicative (ℤ × ℤ)) (Fin 2) (Multiplicative.ofAdd (a, b))
    (-(koszulBasis 0 0 1 - koszulBasis 0 0 0) + (koszulBasis 1 1 0 - koszulBasis 1 0 0)) = _
  rw [map_add, map_neg, map_sub, map_sub, koszulBasis, koszulBasis, koszulBasis, koszulBasis,
    Representation.free_single_single, Representation.free_single_single,
    Representation.free_single_single, Representation.free_single_single,
    ← ofAdd_add, ← ofAdd_add, ← ofAdd_add]
  simp only [Prod.mk_add_mk, add_zero]

theorem koszulEps_0 (a b : ℤ) : koszulEps.hom (koszulBasis 0 a b) = 1 := by
  rw [koszulEps, koszulBasis, rep_freeLift_single_one]
  rfl

theorem koszulD2_comp_D1 : koszulD2 ≫ koszulD1 = 0 := by
  refine Rep.free_ext ℤ (Multiplicative (ℤ × ℤ)) _ (koszulD2 ≫ koszulD1) 0 fun i => ?_
  fin_cases i
  change koszulD1.hom (koszulD2.hom (koszulBasis 0 0 0)) = 0
  rw [koszulD2_0, map_add, map_neg, map_sub, map_sub, koszulD1_0, koszulD1_0, koszulD1_1,
    koszulD1_1]
  abel

theorem koszulD1_comp_Eps : koszulD1 ≫ koszulEps = 0 := by
  refine Rep.free_ext ℤ (Multiplicative (ℤ × ℤ)) _ (koszulD1 ≫ koszulEps) 0 fun i => ?_
  fin_cases i
  · change koszulEps.hom (koszulD1.hom (koszulBasis 0 0 0)) = 0
    rw [koszulD1_0, map_sub, koszulEps_0, koszulEps_0, sub_self]
  · change koszulEps.hom (koszulD1.hom (koszulBasis 1 0 0)) = 0
    rw [koszulD1_1, map_sub, koszulEps_0, koszulEps_0, sub_self]

/-- **Producer 3 (`d = 2`, Rank-`2` Free Abelian Group `Multiplicative (ℤ × ℤ)`)**: explicit
length-`2` Koszul `FiniteFreeResolution` of ranks `![1, 2, 1]` and Euler characteristic `0`. -/
def intProdFiniteFreeResolution : FiniteFreeResolution (Multiplicative (ℤ × ℤ)) 2 :=
  mkFiniteFreeResolution2 1 2 1 koszulD2 koszulD1 koszulEps koszulD2_comp_D1 koszulD1_comp_Eps
    koszulEta koszulS0 koszulS1
    (fun z => by
      change koszulEps.hom (z • koszulBasis 0 0 0) = z
      rw [map_smul, koszulEps_0, smul_eq_mul, mul_one])
    (fun x => by
      refine finsupp_groupRing_ext (f₁ := koszulD1.hom.toLinearMap.comp koszulS0 +
          koszulEta.comp koszulEps.hom.toLinearMap) (f₂ := LinearMap.id) (fun i g => ?_) x
      fin_cases i
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℤ × ℤ, Multiplicative.ofAdd p = g :=
        ⟨Multiplicative.toAdd g, rfl⟩
      have hEta1 : koszulEta 1 = koszulBasis 0 0 0 := one_smul ℤ (koszulBasis 0 0 0)
      have hTel1 := map_intGeomSum_telescoping
        (koszulD1.hom.toLinearMap.comp
          ((Finsupp.lsingle (R := ℤ) (0 : Fin 2)).comp (koszulLiftFst b))).toAddMonoidHom
        (fun m => koszulBasis 0 m b)
        (fun m => by
          change koszulD1.hom (Finsupp.single 0 (koszulLiftFst b _)) = _
          rw [koszulLiftFst_single]
          exact koszulD1_0 m b) a
      have hTel2 := map_intGeomSum_telescoping
        (koszulD1.hom.toLinearMap.comp
          ((Finsupp.lsingle (R := ℤ) (1 : Fin 2)).comp koszulLiftSnd)).toAddMonoidHom
        (fun m => koszulBasis 0 0 m)
        (fun m => by
          change koszulD1.hom (Finsupp.single 1 (koszulLiftSnd _)) = _
          rw [koszulLiftSnd_single]
          exact koszulD1_1 0 m) b
      change koszulD1.hom (koszulS0 (koszulBasis 0 a b)) +
        koszulEta (koszulEps.hom (koszulBasis 0 a b)) = koszulBasis 0 a b
      rw [koszulS0_zero, map_add, koszulEps_0, hEta1]
      change (koszulD1.hom.toLinearMap.comp
          ((Finsupp.lsingle (R := ℤ) (0 : Fin 2)).comp (koszulLiftFst b))).toAddMonoidHom
          (intGeomSum a) +
        (koszulD1.hom.toLinearMap.comp
          ((Finsupp.lsingle (R := ℤ) (1 : Fin 2)).comp koszulLiftSnd)).toAddMonoidHom
          (intGeomSum b) + koszulBasis 0 0 0 = koszulBasis 0 a b
      rw [hTel1, hTel2]
      abel)
    (fun y => by
      refine finsupp_groupRing_ext (f₁ := koszulS0.comp koszulD1.hom.toLinearMap +
          koszulD2.hom.toLinearMap.comp koszulS1) (f₂ := LinearMap.id) (fun i g => ?_) y
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℤ × ℤ, Multiplicative.ofAdd p = g :=
        ⟨Multiplicative.toAdd g, rfl⟩
      fin_cases i
      · change koszulS0 (koszulD1.hom (koszulBasis 0 a b)) +
          koszulD2.hom (koszulS1 (koszulBasis 0 a b)) = koszulBasis 0 a b
        rw [koszulD1_0, map_sub, koszulS0_zero, koszulS0_zero, koszulS1_zero, map_zero, add_zero]
        have hDiff : Finsupp.single (0 : Fin 2) (koszulLiftFst b (intGeomSum (a + 1))) -
            Finsupp.single (0 : Fin 2) (koszulLiftFst b (intGeomSum a)) = koszulBasis 0 a b := by
          rw [← Finsupp.single_sub, ← map_sub, intGeomSum_add_one_sub, koszulLiftFst_single]
        rw [eq_add_of_sub_eq hDiff]
        abel
      · let Φ : ℤ[Multiplicative ℤ] →+ (Fin 2 →₀ ℤ[Multiplicative (ℤ × ℤ)]) :=
          (koszulD2.hom.toLinearMap.comp
              ((Finsupp.lsingle (R := ℤ) (0 : Fin 1)).comp (koszulLiftFst b)) +
            (Finsupp.lsingle (R := ℤ) (0 : Fin 2)).comp
              (koszulLiftFst (b + 1) - koszulLiftFst b)).toAddMonoidHom
        have hTel := map_intGeomSum_telescoping Φ (fun m => koszulBasis 1 m b)
          (fun m => by
            change koszulD2.hom (Finsupp.single 0 (koszulLiftFst b _)) +
              Finsupp.single 0 (koszulLiftFst (b + 1) _ - koszulLiftFst b _) = _
            rw [koszulLiftFst_single, koszulLiftFst_single, koszulD2_0, Finsupp.single_sub]
            abel) a
        change koszulS0 (koszulD1.hom (koszulBasis 1 a b)) +
          koszulD2.hom (koszulS1 (koszulBasis 1 a b)) = koszulBasis 1 a b
        rw [koszulD1_1, map_sub, koszulS0_zero, koszulS0_zero, koszulS1_one]
        have hD2Eq : koszulD2.hom (Finsupp.single 0 (koszulLiftFst b (intGeomSum a))) =
            koszulBasis 1 a b - koszulBasis 1 0 b -
              (Finsupp.single 0 (koszulLiftFst (b + 1) (intGeomSum a)) -
                Finsupp.single 0 (koszulLiftFst b (intGeomSum a))) := by
          change koszulD2.hom (Finsupp.single 0 (koszulLiftFst b (intGeomSum a))) +
            Finsupp.single 0 (koszulLiftFst (b + 1) (intGeomSum a) -
              koszulLiftFst b (intGeomSum a)) = koszulBasis 1 a b - koszulBasis 1 0 b at hTel
          rw [Finsupp.single_sub] at hTel
          exact eq_sub_of_add_eq hTel
        rw [hD2Eq]
        have hDiff2 : Finsupp.single (1 : Fin 2) (koszulLiftSnd (intGeomSum (b + 1))) -
            Finsupp.single (1 : Fin 2) (koszulLiftSnd (intGeomSum b)) = koszulBasis 1 0 b := by
          rw [← Finsupp.single_sub, ← map_sub, intGeomSum_add_one_sub, koszulLiftSnd_single]
        rw [eq_add_of_sub_eq hDiff2]
        abel)
    (fun w => by
      refine finsupp_groupRing_ext (f₁ := koszulS1.comp koszulD2.hom.toLinearMap)
        (f₂ := LinearMap.id) (fun i g => ?_) w
      fin_cases i
      obtain ⟨⟨a, b⟩, rfl⟩ : ∃ p : ℤ × ℤ, Multiplicative.ofAdd p = g :=
        ⟨Multiplicative.toAdd g, rfl⟩
      change koszulS1 (koszulD2.hom (koszulBasis 0 a b)) = koszulBasis 0 a b
      rw [koszulD2_0, map_add, map_neg, map_sub, map_sub, koszulS1_zero, koszulS1_zero,
        koszulS1_one, koszulS1_one, sub_self, neg_zero, zero_add, ← Finsupp.single_sub,
        ← map_sub, intGeomSum_add_one_sub, koszulLiftFst_single])

@[scoped simp]
theorem intProdFiniteFreeResolution_rank : intProdFiniteFreeResolution.rank = ![1, 2, 1] := by
  rfl

/-- Euler characteristic of `Multiplicative (ℤ × ℤ)`: `1 - 2 + 1 = 0`. -/
theorem intProdFiniteFreeResolution_eulerChar :
    intProdFiniteFreeResolution.eulerChar = 0 ∧
      homologicalEulerChar (Multiplicative (ℤ × ℤ)) 2 = 0 :=
  have h0 : intProdFiniteFreeResolution.eulerChar = 0 := by
    simp [FiniteFreeResolution.eulerChar_def, Fin.sum_univ_three]
  ⟨h0, intProdFiniteFreeResolution.homologicalEulerChar_eq_eulerChar.trans h0⟩

/-- **Sharpness Counterexample (a1)**: `ℚ` is not a finitely generated `ℤ`-module. -/
theorem not_module_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro hFin
  rcases hFin.fg_top with ⟨s, hs⟩
  let D : ℕ := ∏ q ∈ s, q.den
  have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun q _ => q.den_pos).ne'
  let S_int : Submodule ℤ ℚ :=
    (LinearMap.range (Algebra.linearMap ℤ ℚ)).comap (LinearMap.mulLeft ℤ (D : ℚ))
  have hSub : (s : Set ℚ) ⊆ S_int := fun q hq => by
    obtain ⟨k, hk⟩ : q.den ∣ D := Finset.dvd_prod_of_mem (fun x => x.den) hq
    refine ⟨q.num * (k : ℤ), ?_⟩
    change ((q.num * (k : ℤ) : ℤ) : ℚ) = (D : ℚ) * q
    have hqEq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc
      ((q.num * (k : ℤ) : ℤ) : ℚ) = (q.num : ℚ) * (k : ℚ) := by
        push_cast
        ring
      _ = (q * (q.den : ℚ)) * (k : ℚ) := by rw [hqEq]
      _ = ((q.den * k : ℕ) : ℚ) * q := by
        push_cast
        ring
      _ = (D : ℚ) * q := by rw [hk]
  rcases (hs ▸ Submodule.span_le.mpr hSub)
    (Submodule.mem_top : ((1 : ℚ) / (2 * (D : ℚ))) ∈ ⊤) with ⟨m, hm⟩
  change (m : ℚ) = (D : ℚ) * ((1 : ℚ) / (2 * (D : ℚ))) at hm
  have hHalf : (1 : ℚ) = 2 * (m : ℚ) := by
    field_simp [hDne] at hm
    linarith
  have hInt : (1 : ℤ) = 2 * m := by exact_mod_cast hHalf
  omega

/-- **Sharpness Counterexample (a2)**: `Multiplicative ℚ` fails `Group.FG` and `H_1` finiteness. -/
theorem not_module_finite_H1_trivial_multiplicative_rat :
    ¬ Group.FG (Multiplicative ℚ) ∧
      ¬ Module.Finite ℤ (groupHomology (Rep.trivial ℤ (Multiplicative ℚ) ℤ) 1) ∧
      ¬ IsHomologyFinGen (Multiplicative ℚ) := by
  have hNotFG : ¬ Group.FG (Multiplicative ℚ) := fun hFG =>
    not_module_finite_int_rat (Module.Finite.iff_addGroup_fg.mpr (AddGroup.fg_iff_mul_fg.mpr hFG))
  let eH1 : groupHomology (Rep.trivial ℤ (Multiplicative ℚ) ℤ) 1 ≃+ ℚ :=
    (H1TrivialIntLinearEquiv (Multiplicative ℚ)).toAddEquiv.trans
      (MulEquiv.toAdditiveLeft (Group.Abelianization.equivOfComm (H := Multiplicative ℚ)).symm)
  have hNotH1 : ¬ Module.Finite ℤ (groupHomology (Rep.trivial ℤ (Multiplicative ℚ) ℤ) 1) :=
    fun hFin => not_module_finite_int_rat (module_finite_int_of_addEquiv hFin eH1)
  exact ⟨hNotFG, hNotH1, fun hAll => hNotH1 (hAll 1).isTrivialHomologyFinGenAt⟩

/-- Transport of `ZMod` as a `ℤ`-module along equality of moduli. -/
def zmodLinearEquivOfEq {a b : ℕ} (h : a = b) : ZMod a ≃ₗ[ℤ] ZMod b :=
  h ▸ LinearEquiv.refl ℤ (ZMod a)

/-- **Sharpness Counterexample (b1)**: `H_k(ZMod m, ℤ) ≃ₗ[ℤ] ZMod m` in odd degrees `k`. -/
def oddGroupHomologyZModEquiv (m : ℕ) [NeZero m] (k : ℕ) (hk : Odd k) :
    groupHomology (Rep.trivial ℤ (Multiplicative (ZMod m)) ℤ) k ≃ₗ[ℤ] ZMod m := by
  have hGen : ∀ x : Multiplicative (ZMod m),
      x ∈ Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod m)) := fun x =>
    ⟨(Multiplicative.toAdd x).val, by
      change Multiplicative.ofAdd (1 : ZMod m) ^ ((Multiplicative.toAdd x).val : ℤ) = x
      rw [← ofAdd_zsmul]
      simp⟩
  have hCard : Nat.card (Multiplicative (ZMod m)) = m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  exact (Rep.FiniteCyclicGroup.groupHomologyTrivialIntLinearEquivOdd
    (Multiplicative.ofAdd (1 : ZMod m)) hGen k hk).trans (zmodLinearEquivOfEq hCard)

/-- **Sharpness Counterexample (b2)**: `Multiplicative (ZMod m)` (`m ≥ 2`) satisfies
`IsHomologyFinGen` and `H_{n+1}(ZMod m, ℚ) = 0`, yet admits no bounded `FiniteFreeResolution`. -/
theorem cyclic_torsion_sharpness {m : ℕ} (hm : 2 ≤ m) :
    have _ : NeZero m := ⟨by omega⟩
    IsHomologyFinGen (Multiplicative (ZMod m)) ∧
      (∀ n : ℕ, Subsingleton (groupHomology (Rep.trivial ℚ (Multiplicative (ZMod m)) ℚ) (n + 1))) ∧
      (∀ k : ℕ, Odd k →
        Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod m)) ℤ) k)) ∧
      (∀ d : ℕ, IsEmpty (FiniteFreeResolution (Multiplicative (ZMod m)) d)) := by
  have _ : NeZero m := ⟨by omega⟩
  have hRatZero : ∀ n : ℕ,
      Subsingleton (groupHomology (Rep.trivial ℚ (Multiplicative (ZMod m)) ℚ) (n + 1)) := by
    intro n
    have hUnit : IsUnit (Nat.card (Multiplicative (ZMod m)) : ℚ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
      exact Ne.isUnit (Nat.cast_ne_zero.mpr (by omega))
    exact groupHomology.subsingleton_of_isUnit_natCard _ hUnit n
  have hOddNontriv : ∀ k : ℕ, Odd k →
      Nontrivial (groupHomology (Rep.trivial ℤ (Multiplicative (ZMod m)) ℤ) k) := fun k hk => by
    have _ : Fact (1 < m) := ⟨by omega⟩
    exact (oddGroupHomologyZModEquiv m k hk).toEquiv.nontrivial
  exact ⟨isHomologyFinGen_of_finite _, hRatZero, hOddNontriv, fun d =>
    ⟨fun P => @false_of_nontrivial_of_subsingleton _
      (hOddNontriv (2 * d + 1) ⟨d, rfl⟩) (P.subsingleton_groupHomology_of_gt _ (by omega))⟩⟩
end PaperLib.Algebra.KTheory.HomologyFinGen
