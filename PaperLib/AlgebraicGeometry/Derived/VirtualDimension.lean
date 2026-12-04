module

public import TauCeti.Algebra.Homology.ModuleCat.BaseChange
public import TauCeti.Algebra.Homology.ModuleCat.Perfect

import TauCeti.CategoryTheory.GrothendieckGroup.EulerCharacteristic

/-!
# Strict Perfect Amplitude `[a, b]`, Virtual Rank, and Two-Term `[-1, 0]`-Complexes

This module develops strict perfect amplitude `[a, b]` and virtual rank for cochain complexes of
modules over a commutative ring `B`, bundled two-term `[-1, 0]`-complexes (`Module.TwoTermComplex`)
and their tangent and obstruction modules, and abstract homological criteria for two-term
obstruction theories (`Module.TwoTermHom.IsObstructionTheory`).

## Main declarations

- `CochainComplex.IsStrictlyPerfectOfAmplitude`,
  `CochainComplex.IsStrictlyPerfectOfAmplitude.isPerfect`, `CochainComplex.virtualRank`,
  `CochainComplex.virtualRank_eq_virtualRank`, `CochainComplex.virtualRank_extendScalars`,
  `CochainComplex.virtualRank_eq_sum_finrank_homology`, `CochainComplex.virtualRank_eq_of_quasiIso`,
  `CochainComplex.virtualRank_eq_of_derivedIso`
- `DerivedCategory.isPerfect_iff_exists_isStrictlyPerfectOfAmplitude`
- `Module.TwoTermComplex`, `Module.TwoTermComplex.IsPerfect`, `Module.TwoTermComplex.IsFiniteFree`,
  `Module.TwoTermComplex.virtualDim`, `Module.TwoTermComplex.toCochainComplex`,
  `Module.TwoTermComplex.IsPerfect.isPerfect_Q_toCochainComplex`,
  `Module.TwoTermComplex.virtualDim_eq_of_derivedIso`, `Module.TwoTermComplex.tangentModule`,
  `Module.TwoTermComplex.obstructionModule`,
  `Module.TwoTermComplex.forall_subsingleton_obstructionModule_iff_exists_retraction`
- `Module.TwoTermHom`, `Module.TwoTermHom.h0Map`, `Module.TwoTermHom.hNegOneMap`,
  `Module.TwoTermHom.IsObstructionTheory`, `Module.TwoTermHom.IsPerfectObstructionTheory`,
  `Module.TwoTermHom.isObstructionTheory_iff_surjective_of_bijective`,
  `Module.TwoTermHom.IsObstructionTheory.tangentModuleEquiv`,
  `Module.TwoTermHom.IsObstructionTheory.obstructionMap_injective`
- `Module.exists_nontrivial_twoTerm_witnesses`
-/

public section

universe w w' u v v₁ v₀ v₁' v₀' t

open CategoryTheory CategoryTheory.Limits DerivedCategory TensorProduct TauCeti

/-! ### 1. Strict perfect amplitude `[a, b]` and virtual rank -/

namespace CochainComplex

section StrictlyPerfectAndVirtualRank

variable {B : Type u} [CommRing B]

/-- A cochain complex `E` of `B`-modules is strictly perfect of amplitude `[a, b]` (`a, b : ℤ`) if
`E` is strictly concentrated in `[a, b]` and every term `E.X i` is finitely generated projective. -/
class IsStrictlyPerfectOfAmplitude (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ) : Prop where
  /-- Vanishing of `E.X i` for `i < a`. -/
  isStrictlyGE : E.IsStrictlyGE a
  /-- Vanishing of `E.X i` for `b < i`. -/
  isStrictlyLE : E.IsStrictlyLE b
  /-- Finiteness of each module `E.X i`. -/
  finite_X (i : ℤ) : Module.Finite B (E.X i)
  /-- Projectivity of each module `E.X i`. -/
  projective_X (i : ℤ) : Module.Projective B (E.X i)

attribute [instance] IsStrictlyPerfectOfAmplitude.isStrictlyGE
  IsStrictlyPerfectOfAmplitude.isStrictlyLE IsStrictlyPerfectOfAmplitude.finite_X
  IsStrictlyPerfectOfAmplitude.projective_X

/-- Fieldwise characterization of `CochainComplex.IsStrictlyPerfectOfAmplitude`. -/
@[grind =]
theorem isStrictlyPerfectOfAmplitude_iff (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ) :
    E.IsStrictlyPerfectOfAmplitude a b ↔ E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
      (∀ i : ℤ, Module.Finite B (E.X i)) ∧ (∀ i : ℤ, Module.Projective B (E.X i)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Interval monotonicity of `IsStrictlyPerfectOfAmplitude` for `a' ≤ a` and `b ≤ b'`. -/
theorem IsStrictlyPerfectOfAmplitude.mono {E : CochainComplex (ModuleCat.{v} B) ℤ}
    {a b a' b' : ℤ} (h : E.IsStrictlyPerfectOfAmplitude a b) (ha : a' ≤ a) (hb : b ≤ b') :
    E.IsStrictlyPerfectOfAmplitude a' b' :=
  have : E.IsStrictlyPerfectOfAmplitude a b := h
  { isStrictlyGE := (CochainComplex.isStrictlyGE_iff _ _).2 fun i hi ↦
      E.isZero_of_isStrictlyGE a i (lt_of_lt_of_le hi ha)
    isStrictlyLE := (CochainComplex.isStrictlyLE_iff _ _).2 fun i hi ↦
      E.isZero_of_isStrictlyLE b i (lt_of_le_of_lt hb hi)
    finite_X := inferInstance, projective_X := inferInstance }

/-- Every cochain complex of finite free `B`-modules strictly concentrated in `[a, b]` is strictly
perfect of amplitude `[a, b]`. -/
theorem isStrictlyPerfectOfAmplitude_of_free (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] [∀ i : ℤ, Module.Free B (E.X i)]
    [∀ i : ℤ, Module.Finite B (E.X i)] : E.IsStrictlyPerfectOfAmplitude a b :=
  { isStrictlyGE := inferInstance, isStrictlyLE := inferInstance
    finite_X := inferInstance, projective_X := inferInstance }

/-- Every cochain complex of `B`-modules strictly perfect of finite amplitude `[a, b]` defines a
perfect object `Q(E)` in `D(B)`. -/
theorem IsStrictlyPerfectOfAmplitude.isPerfect [HasDerivedCategory.{w} (ModuleCat.{v} B)]
    {E : CochainComplex (ModuleCat.{v} B) ℤ} {a b : ℤ} [E.IsStrictlyPerfectOfAmplitude a b] :
    TauCeti.DerivedDeRham.IsPerfect B (Q.obj E) :=
  CochainComplex.isPerfect_Q_obj E
    ((CochainComplex.bounded_iff _ _).2 ⟨a, b, inferInstance, inferInstance⟩)

/-- Virtual rank `∑_{n ∈ S} (-1)^n rk_B(E^n) ∈ ℤ` of a cochain complex `E` of `B`-modules summed
over a finite degree set `S`. -/
noncomputable def virtualRank (E : CochainComplex (ModuleCat.{v} B) ℤ) (S : Finset ℤ) : ℤ :=
  ∑ n ∈ S, (n.negOnePow : ℤ) * (Module.finrank B (E.X n) : ℤ)

/-- Definitional unfolding of `CochainComplex.virtualRank`. -/
theorem virtualRank_def (E : CochainComplex (ModuleCat.{v} B) ℤ) (S : Finset ℤ) :
    E.virtualRank S = ∑ n ∈ S, (n.negOnePow : ℤ) * (Module.finrank B (E.X n) : ℤ) := by rfl

/-- The virtual rank over the empty degree set is `0`. -/
@[simp, grind =]
theorem virtualRank_empty (E : CochainComplex (ModuleCat.{v} B) ℤ) : E.virtualRank ∅ = 0 :=
  Finset.sum_empty

/-- Inserting a fresh degree `n ∉ S` adds `(-1)^n rk_B(E^n)` to `E.virtualRank S`. -/
@[simp, grind =]
theorem virtualRank_insert (E : CochainComplex (ModuleCat.{v} B) ℤ)
    {S : Finset ℤ} {n : ℤ} (hn : n ∉ S) :
    E.virtualRank (insert n S) =
      (n.negOnePow : ℤ) * (Module.finrank B (E.X n) : ℤ) + E.virtualRank S :=
  Finset.sum_insert hn

private theorem finrank_eq_zero_of_isZero [Nontrivial B] {M : ModuleCat.{v} B} (hM : IsZero M) :
    Module.finrank B M = 0 :=
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero hM
  Module.finrank_zero_of_subsingleton

/-- For a complex strictly supported in `[a, b]`, `virtualRank E S = virtualRank E (Icc a b)` for
every finite index set `S ⊇ Finset.Icc a b`. -/
theorem virtualRank_eq_Icc [Nontrivial B] (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] {S : Finset ℤ} (hS : Finset.Icc a b ⊆ S) :
    E.virtualRank S = E.virtualRank (Finset.Icc a b) :=
  (Finset.sum_subset hS fun n _ hn ↦ by
    rw [finrank_eq_zero_of_isZero (E.isZero_X_of_notMem_Icc a b hn), Nat.cast_zero, mul_zero]).symm

/-- Independence of `virtualRank` from the finite index set `S` once `Finset.Icc a b ⊆ S`. -/
theorem virtualRank_eq_virtualRank [Nontrivial B] (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] {S T : Finset ℤ}
    (hS : Finset.Icc a b ⊆ S) (hT : Finset.Icc a b ⊆ T) :
    E.virtualRank S = E.virtualRank T :=
  (E.virtualRank_eq_Icc a b hS).trans (E.virtualRank_eq_Icc a b hT).symm

end StrictlyPerfectAndVirtualRank

section BaseChangeAndDerivedInvariance

/-- Extending scalars along `f : B →+* C` preserves termwise freeness. -/
scoped instance instFreeExtendScalarsX {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    (f : B →+* C) (E : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i : ℤ, Module.Free B (E.X i)]
    (i : ℤ) :
    Module.Free C ((((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E).X i) := by
  let _ : Algebra B C := f.toAlgebra; have hf : f = algebraMap B C := rfl
  change Module.Free C ((ModuleCat.extendScalars f).obj (E.X i)); rw [hf]
  exact Module.Free.of_equiv
    (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := C) (E.X i)).toLinearEquiv.symm

/-- Extending scalars along `f : B →+* C` preserves termwise finite generation. -/
scoped instance instFiniteExtendScalarsX {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    (f : B →+* C) (E : CochainComplex (ModuleCat.{u} B) ℤ) [∀ i : ℤ, Module.Finite B (E.X i)]
    (i : ℤ) :
    Module.Finite C ((((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E).X i) := by
  let _ : Algebra B C := f.toAlgebra; have hf : f = algebraMap B C := rfl
  change Module.Finite C ((ModuleCat.extendScalars f).obj (E.X i)); rw [hf]
  exact Module.Finite.equiv
    (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := C) (E.X i)).toLinearEquiv.symm

/-- Extending scalars preserves strict lower bounds `IsStrictlyGE a`. -/
scoped instance instIsStrictlyGEExtendScalars {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    (f : B →+* C) (E : CochainComplex (ModuleCat.{u} B) ℤ) (a : ℤ) [IsStrictlyGE E a] :
    IsStrictlyGE (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E) a :=
  (CochainComplex.isStrictlyGE_iff (K :=
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E) a).2
    fun i hi ↦ (ModuleCat.extendScalars f).map_isZero (E.isZero_of_isStrictlyGE a i hi)

/-- Extending scalars preserves strict upper bounds `IsStrictlyLE b`. -/
scoped instance instIsStrictlyLEExtendScalars {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    (f : B →+* C) (E : CochainComplex (ModuleCat.{u} B) ℤ) (b : ℤ) [IsStrictlyLE E b] :
    IsStrictlyLE (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E) b :=
  (CochainComplex.isStrictlyLE_iff (K :=
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E) b).2
    fun i hi ↦ (ModuleCat.extendScalars f).map_isZero (E.isZero_of_isStrictlyLE b i hi)

/-- Base-change invariance of `virtualRank` along any homomorphism `f : B →+* C` into a nontrivial
commutative ring `C`. -/
theorem virtualRank_extendScalars {B : Type u} {C : Type v} [CommRing B] [CommRing C]
    [Nontrivial B] [Nontrivial C] (f : B →+* C) (E : CochainComplex (ModuleCat.{u} B) ℤ)
    [∀ i : ℤ, Module.Free B (E.X i)] (S : Finset ℤ) :
    virtualRank (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E) S =
      E.virtualRank S := by
  refine Finset.sum_congr rfl fun n _ ↦ congrArg ((n.negOnePow : ℤ) * ·) <| congrArg Nat.cast ?_
  let _ : Algebra B C := f.toAlgebra; have hf : f = algebraMap B C := rfl
  change Module.finrank C ((ModuleCat.extendScalars f).obj (E.X n)) = Module.finrank B (E.X n)
  rw [hf]
  exact (ModuleCat.extendScalarsAlgebraMapIso (R := B) (S := C) (E.X n)).toLinearEquiv.finrank_eq
    |>.trans Module.finrank_baseChange

/-- Every cohomology module `K.homology n` of a termwise finite complex over a field `κ` is
finite-dimensional. -/
scoped instance instFiniteHomologyOfField {κ : Type v} [Field κ]
    (K : CochainComplex (ModuleCat.{w} κ) ℤ) [∀ i : ℤ, Module.Finite κ (K.X i)] (n : ℤ) :
    Module.Finite κ (K.homology n : ModuleCat.{w} κ) := by
  let S := K.sc' (n - 1) n (n + 1)
  have : Module.Finite κ S.X₂ := inferInstanceAs (Module.Finite κ (K.X n))
  have : Module.Finite κ S.moduleCatLeftHomologyData.H :=
    inferInstanceAs (Module.Finite κ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles))
  exact Module.Finite.equiv
    ((K.homologyIsoSc' (n - 1) n (n + 1) (by simp) (by simp)).trans
      S.moduleCatHomologyIso).toLinearEquiv.symm

private theorem finrank_homology_rel_of_field {κ : Type v} [Field κ]
    (K : CochainComplex (ModuleCat.{w} κ) ℤ) [∀ i : ℤ, Module.Finite κ (K.X i)]
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (Module.finrank κ (Limits.kernel (K.d j k) : ModuleCat.{w} κ) : ℤ) +
      (Module.finrank κ (Limits.kernel (K.d i j) : ModuleCat.{w} κ) : ℤ) =
      (Module.finrank κ (K.homology j : ModuleCat.{w} κ) : ℤ) +
      (Module.finrank κ (K.X i) : ℤ) := by
  let S := K.sc' i j k
  have : Module.Finite κ S.X₁ := inferInstanceAs (Module.Finite κ (K.X i))
  have : Module.Finite κ S.X₂ := inferInstanceAs (Module.Finite κ (K.X j))
  have hk₁ : Module.finrank κ (Limits.kernel (K.d j k) : ModuleCat.{w} κ) =
      Module.finrank κ (LinearMap.ker S.g.hom) :=
    (ModuleCat.kernelIsoKer S.g).toLinearEquiv.finrank_eq
  have hk₂ : Module.finrank κ (Limits.kernel (K.d i j) : ModuleCat.{w} κ) =
      Module.finrank κ (LinearMap.ker S.f.hom) :=
    (ModuleCat.kernelIsoKer S.f).toLinearEquiv.finrank_eq
  have hH : Module.finrank κ (K.homology j : ModuleCat.{w} κ) =
      Module.finrank κ (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    ((K.homologyIsoSc' i j k ((ComplexShape.up ℤ).prev_eq' hij)
      ((ComplexShape.up ℤ).next_eq' hjk)).trans S.moduleCatHomologyIso).toLinearEquiv.finrank_eq
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have hrng : Module.finrank κ (LinearMap.range S.moduleCatToCycles) =
      Module.finrank κ (LinearMap.range S.f.hom) := by
    let φ : LinearMap.range S.moduleCatToCycles →ₗ[κ] LinearMap.range S.f.hom :=
      { toFun z := ⟨z.1.1, by obtain ⟨x, hx⟩ := z.2; exact ⟨x, congrArg Subtype.val hx⟩⟩
        map_add' _ _ := rfl, map_smul' _ _ := rfl }
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, ?_⟩)
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val hxy : (φ x).1 = (φ y).1))
    · rintro ⟨_, x, rfl⟩; exact ⟨⟨S.moduleCatToCycles x, x, rfl⟩, rfl⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker S.f.hom
  change _ = _ + (Module.finrank κ S.X₁ : ℤ); omega

/-- Field Euler–Poincaré formula for `virtualRank`: for any bounded finite-free complex `E` in
`[a, b]` over a nontrivial commutative ring `B`, any field homomorphism `f : B →+* κ`, and any
finite index set `S ⊇ Finset.Icc a b`, `virtualRank E S = ∑_{n ∈ S} (-1)^n dim_κ H^n(κ ⊗_B E)`. -/
theorem virtualRank_eq_sum_finrank_homology {B : Type u} {κ : Type v} [CommRing B] [Nontrivial B]
    [Field κ] (f : B →+* κ) (E : CochainComplex (ModuleCat.{u} B) ℤ) (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] [∀ i : ℤ, Module.Free B (E.X i)]
    [∀ i : ℤ, Module.Finite B (E.X i)] {S : Finset ℤ} (hS : Finset.Icc a b ⊆ S) :
    E.virtualRank S = ∑ n ∈ S, (n.negOnePow : ℤ) *
      (Module.finrank κ
        ((((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E).homology n :
          ModuleCat.{max u v} κ) : ℤ) := by
  let K : CochainComplex (ModuleCat.{max u v} κ) ℤ :=
    ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj E
  rw [← virtualRank_extendScalars f E S, virtualRank_def]
  have htel := K.sum_negOnePow_X_eq_sum_negOnePow_homology
    (w := fun M : ModuleCat.{max u v} κ ↦ (Module.finrank κ M : ℤ))
    (fun M hM ↦ by rw [finrank_eq_zero_of_isZero hM, Nat.cast_zero])
    (finrank_homology_rel_of_field K) a b hS
  exact htel.trans (Finset.sum_congr rfl fun n _ ↦
    (Units.smul_def n.negOnePow _).trans (zsmul_eq_mul _ _))

/-- Quasi-isomorphic bounded finite-free complexes over a nontrivial commutative ring `B` have
equal virtual rank. -/
theorem virtualRank_eq_of_quasiIso {B : Type u} [CommRing B] [Nontrivial B]
    {E F : CochainComplex (ModuleCat.{u} B) ℤ} (ψ : E ⟶ F) [QuasiIso ψ] (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] [IsStrictlyGE F a] [IsStrictlyLE F b]
    [∀ i : ℤ, Module.Free B (E.X i)] [∀ i : ℤ, Module.Finite B (E.X i)]
    [∀ i : ℤ, Module.Free B (F.X i)] [∀ i : ℤ, Module.Finite B (F.X i)]
    {S T : Finset ℤ} (hS : Finset.Icc a b ⊆ S) (hT : Finset.Icc a b ⊆ T) :
    E.virtualRank S = F.virtualRank T := by
  rw [E.virtualRank_eq_Icc a b hS, F.virtualRank_eq_Icc a b hT]
  obtain ⟨𝔪, h𝔪, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal B) bot_ne_top
  let _ : Field (B ⧸ 𝔪) := @Ideal.Quotient.field B _ 𝔪 h𝔪
  let q : B →+* B ⧸ 𝔪 := Ideal.Quotient.mk 𝔪
  have : QuasiIso (((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).map ψ) :=
    quasiIso_mapHomologicalComplex_extendScalars_map q ψ b (fun _ ↦ inferInstance)
      (fun _ ↦ inferInstance)
  rw [virtualRank_eq_sum_finrank_homology q E a b Finset.Subset.rfl,
    virtualRank_eq_sum_finrank_homology q F a b Finset.Subset.rfl]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg ((n.negOnePow : ℤ) * ·) <| congrArg Nat.cast ?_
  let ψq := ((ModuleCat.extendScalars q).mapHomologicalComplex (.up ℤ)).map ψ
  have : IsIso (HomologicalComplex.homologyMap ψq n) :=
    (quasiIsoAt_iff_isIso_homologyMap ψq n).1 inferInstance
  exact (asIso (HomologicalComplex.homologyMap ψq n)).toLinearEquiv.finrank_eq

/-- Derived-category isomorphism invariance of `virtualRank`: if `Q(E) ≅ Q(F)` in `D(B)` for two
strictly perfect finite-free complexes `E` and `F` of amplitude `[a, b]` over a nontrivial
commutative ring `B`, then `E.virtualRank S = F.virtualRank T`. -/
theorem virtualRank_eq_of_derivedIso {B : Type u} [CommRing B] [Nontrivial B]
    [HasDerivedCategory.{w} (ModuleCat.{u} B)]
    {E F : CochainComplex (ModuleCat.{u} B) ℤ} (hiso : Nonempty (Q.obj E ≅ Q.obj F)) (a b : ℤ)
    [IsStrictlyGE E a] [IsStrictlyLE E b] [IsStrictlyGE F a] [IsStrictlyLE F b]
    [∀ i : ℤ, Module.Free B (E.X i)] [∀ i : ℤ, Module.Finite B (E.X i)]
    [∀ i : ℤ, Module.Free B (F.X i)] [∀ i : ℤ, Module.Finite B (F.X i)]
    {S T : Finset ℤ} (hS : Finset.Icc a b ⊆ S) (hT : Finset.Icc a b ⊆ T) :
    E.virtualRank S = F.virtualRank T := by
  obtain ⟨e⟩ := hiso
  have : E.IsKProjective := CochainComplex.isKProjective_of_projective E b
  obtain ⟨ψ, hψ⟩ := CochainComplex.IsKProjective.Q_map_surjective E F e.hom
  have hisoQ : IsIso (Q.map ψ) := hψ.symm ▸ inferInstance
  have : QuasiIso ψ := (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} B) ψ).1 hisoQ
  exact virtualRank_eq_of_quasiIso ψ a b hS hT

end BaseChangeAndDerivedInvariance

end CochainComplex

namespace DerivedCategory

/-- An object `X` of `D(B)` is perfect if and only if it is isomorphic in `D(B)` to `Q(E)` for a
cochain complex `E` of `B`-modules strictly perfect of some finite amplitude `[a, b]`. -/
theorem isPerfect_iff_exists_isStrictlyPerfectOfAmplitude {B : Type u} [CommRing B]
    [HasDerivedCategory.{w} (ModuleCat.{v} B)] (X : DerivedCategory (ModuleCat.{v} B)) :
    TauCeti.DerivedDeRham.IsPerfect B X ↔
      ∃ (E : CochainComplex (ModuleCat.{v} B) ℤ) (a b : ℤ),
        E.IsStrictlyPerfectOfAmplitude a b ∧ Nonempty (Q.obj E ≅ X) := by
  simp only [DerivedCategory.isPerfect_iff, CochainComplex.isStrictlyPerfectOfAmplitude_iff,
    and_assoc]

end DerivedCategory

/-! ### 2. Two-term `[-1, 0]`-complexes, homological criteria, and virtual dimension -/

namespace Module

/-- A bundled two-term `[-1, 0]`-complex `E^{-1} →^{d_E} E^0` of `B`-modules over `B`. -/
structure TwoTermComplex (B : Type u) [CommRing B] where
  /-- Degree `-1` module `E^{-1}`. -/
  negOne : Type v₁
  [addCommGroupNegOne : AddCommGroup negOne]
  [moduleNegOne : Module B negOne]
  /-- Degree `0` module `E^0`. -/
  zero : Type v₀
  [addCommGroupZero : AddCommGroup zero]
  [moduleZero : Module B zero]
  /-- The `B`-linear differential `d_E : E^{-1} →ₗ[B] E^0`. -/
  d : negOne →ₗ[B] zero

attribute [instance] TwoTermComplex.addCommGroupNegOne TwoTermComplex.moduleNegOne
  TwoTermComplex.addCommGroupZero TwoTermComplex.moduleZero

namespace TwoTermComplex

section Basic

variable {B : Type u} [CommRing B]

/-- A two-term `[-1, 0]`-complex is perfect if `E^{-1}` and `E^0` are finite projective. -/
protected class IsPerfect (E : TwoTermComplex.{u, v₁, v₀} B) : Prop where
  /-- Finiteness of `E^{-1}`. -/
  finite_negOne : Module.Finite B E.negOne
  /-- Projectivity of `E^{-1}`. -/
  projective_negOne : Module.Projective B E.negOne
  /-- Finiteness of `E^0`. -/
  finite_zero : Module.Finite B E.zero
  /-- Projectivity of `E^0`. -/
  projective_zero : Module.Projective B E.zero

attribute [instance] TwoTermComplex.IsPerfect.finite_negOne
  TwoTermComplex.IsPerfect.projective_negOne TwoTermComplex.IsPerfect.finite_zero
  TwoTermComplex.IsPerfect.projective_zero

/-- Fieldwise characterization of `TwoTermComplex.IsPerfect`. -/
@[grind =]
theorem isPerfect_iff (E : TwoTermComplex.{u, v₁, v₀} B) :
    E.IsPerfect ↔ Module.Finite B E.negOne ∧ Module.Projective B E.negOne ∧
      Module.Finite B E.zero ∧ Module.Projective B E.zero :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- A two-term `[-1, 0]`-complex is finite free if `E^{-1}` and `E^0` are finite free modules. -/
class IsFiniteFree (E : TwoTermComplex.{u, v₁, v₀} B) : Prop where
  /-- Freeness of `E^{-1}`. -/
  free_negOne : Module.Free B E.negOne
  /-- Finiteness of `E^{-1}`. -/
  finite_negOne : Module.Finite B E.negOne
  /-- Freeness of `E^0`. -/
  free_zero : Module.Free B E.zero
  /-- Finiteness of `E^0`. -/
  finite_zero : Module.Finite B E.zero

attribute [instance] IsFiniteFree.free_negOne IsFiniteFree.finite_negOne
  IsFiniteFree.free_zero IsFiniteFree.finite_zero

/-- Fieldwise characterization of `TwoTermComplex.IsFiniteFree`. -/
@[grind =]
theorem isFiniteFree_iff (E : TwoTermComplex.{u, v₁, v₀} B) :
    E.IsFiniteFree ↔ Module.Free B E.negOne ∧ Module.Finite B E.negOne ∧
      Module.Free B E.zero ∧ Module.Finite B E.zero :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every finite free two-term `[-1, 0]`-complex is perfect. -/
instance instIsPerfectOfIsFiniteFree (E : TwoTermComplex.{u, v₁, v₀} B) [E.IsFiniteFree] :
    E.IsPerfect :=
  { finite_negOne := inferInstance, projective_negOne := inferInstance
    finite_zero := inferInstance, projective_zero := inferInstance }

/-- Virtual dimension `rk_B(E^0) - rk_B(E^{-1}) ∈ ℤ` of a two-term `[-1, 0]`-complex `E` over
`B`. -/
noncomputable def virtualDim (E : TwoTermComplex.{u, v₁, v₀} B) : ℤ :=
  (Module.finrank B E.zero : ℤ) - (Module.finrank B E.negOne : ℤ)

/-- Definitional unfolding of `TwoTermComplex.virtualDim`. -/
theorem virtualDim_def (E : TwoTermComplex.{u, v₁, v₀} B) :
    E.virtualDim = (Module.finrank B E.zero : ℤ) - (Module.finrank B E.negOne : ℤ) := by rfl

/-- Degree-`0` cohomology `H^0(E) = coker(d_E)` of a two-term `[-1, 0]`-complex `E`. -/
abbrev h0 (E : TwoTermComplex.{u, v₁, v₀} B) : Type v₀ := E.zero ⧸ LinearMap.range E.d

/-- Degree-`(-1)` cohomology `H^{-1}(E) = ker(d_E)` of a two-term `[-1, 0]`-complex `E`. -/
abbrev hNegOne (E : TwoTermComplex.{u, v₁, v₀} B) : Type v₁ := LinearMap.ker E.d

/-- Precomposition map `d_E^* : Hom_B(E^0, M) →ₗ[B] Hom_B(E^{-1}, M)` with coefficients in `M`. -/
@[expose]
def dualDiff (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t) [AddCommGroup M] [Module B M] :
    (E.zero →ₗ[B] M) →ₗ[B] (E.negOne →ₗ[B] M) :=
  LinearMap.lcomp B M E.d

/-- Pointwise evaluation of `E.dualDiff M`. -/
@[simp, grind =]
theorem dualDiff_apply (E : TwoTermComplex.{u, v₁, v₀} B) {M : Type t} [AddCommGroup M]
    [Module B M] (f : E.zero →ₗ[B] M) (e : E.negOne) : E.dualDiff M f e = f (E.d e) := by rfl

/-- Tangent module `T^0(E, M) = ker(d_E^* : Hom_B(E^0, M) → Hom_B(E^{-1}, M))`. -/
abbrev tangentModule (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t) [AddCommGroup M]
    [Module B M] : Type (max v₀ t) :=
  LinearMap.ker (E.dualDiff M)

/-- Canonical `B`-linear isomorphism `(E.h0 →ₗ[B] M) ≃ₗ[B] E.tangentModule M`. -/
@[expose] def h0DualEquivTangentModule (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t)
    [AddCommGroup M] [Module B M] : (E.h0 →ₗ[B] M) ≃ₗ[B] E.tangentModule M where
  toFun g := ⟨g ∘ₗ (LinearMap.range E.d).mkQ, LinearMap.ext fun e ↦ by
    change g (Submodule.Quotient.mk (E.d e)) = 0
    have h0 : (Submodule.Quotient.mk (E.d e) : E.h0) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨e, rfl⟩
    rw [h0, map_zero]⟩
  invFun f := (LinearMap.range E.d).liftQ f.1 <| by
    rintro _ ⟨e, rfl⟩; exact LinearMap.congr_fun f.2 e
  left_inv g := LinearMap.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
  right_inv f := by ext x; rfl
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Pointwise evaluation of `E.h0DualEquivTangentModule M`. -/
@[simp, grind =]
theorem h0DualEquivTangentModule_apply_coe (E : TwoTermComplex.{u, v₁, v₀} B)
    {M : Type t} [AddCommGroup M] [Module B M] (g : E.h0 →ₗ[B] M) (x : E.zero) :
    (E.h0DualEquivTangentModule M g).1 x = g (Submodule.Quotient.mk x) := by rfl

/-- Obstruction module `Ob(E, M) = coker(d_E^* : Hom_B(E^0, M) → Hom_B(E^{-1}, M))`. -/
abbrev obstructionModule (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t) [AddCommGroup M]
    [Module B M] : Type (max v₁ t) :=
  (E.negOne →ₗ[B] M) ⧸ LinearMap.range (E.dualDiff M)

/-- Canonical quotient map `Hom_B(E^{-1}, M) →ₗ[B] Ob(E, M)`. -/
@[expose] def obstructionMk (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t) [AddCommGroup M]
    [Module B M] : (E.negOne →ₗ[B] M) →ₗ[B] E.obstructionModule M :=
  (LinearMap.range (E.dualDiff M)).mkQ

/-- Surjectivity of the quotient map `E.obstructionMk M`. -/
theorem obstructionMk_surjective (E : TwoTermComplex.{u, v₁, v₀} B) (M : Type t) [AddCommGroup M]
    [Module B M] : Function.Surjective (E.obstructionMk M) :=
  Submodule.mkQ_surjective _

/-- An obstruction class `E.obstructionMk M α` vanishes iff `α` extends across `E.d`. -/
@[grind =]
theorem obstructionMk_eq_zero_iff (E : TwoTermComplex.{u, v₁, v₀} B) {M : Type t} [AddCommGroup M]
    [Module B M] (α : E.negOne →ₗ[B] M) :
    E.obstructionMk M α = 0 ↔ ∃ β : E.zero →ₗ[B] M, β ∘ₗ E.d = α :=
  Submodule.Quotient.mk_eq_zero _

/-- Universal vanishing of `Ob(E, M)` across all `B`-modules `M` in `Type v₁` holds if and only if
`d_E : E^{-1} →ₗ[B] E^0` admits a `B`-linear left inverse `r : E^0 →ₗ[B] E^{-1}`. -/
theorem forall_subsingleton_obstructionModule_iff_exists_retraction
    (E : TwoTermComplex.{u, v₁, v₀} B) :
    (∀ (M : Type v₁) [AddCommGroup M] [Module B M], Subsingleton (E.obstructionModule M)) ↔
      ∃ r : E.zero →ₗ[B] E.negOne, r ∘ₗ E.d = LinearMap.id := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ M _ _ ↦ ⟨fun x y ↦ ?_⟩⟩
  · have : Subsingleton (E.obstructionModule E.negOne) := h E.negOne
    exact (E.obstructionMk_eq_zero_iff LinearMap.id).1 (Subsingleton.elim _ 0)
  · obtain ⟨α, rfl⟩ := E.obstructionMk_surjective M x
    obtain ⟨β, rfl⟩ := E.obstructionMk_surjective M y
    have hα := (E.obstructionMk_eq_zero_iff α).2
      ⟨α ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
    have hβ := (E.obstructionMk_eq_zero_iff β).2
      ⟨β ∘ₗ r, by rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]⟩
    rw [hα, hβ]

/-- Whenever `E^{-1}` is a subsingleton (`E^{-1} = 0`), `Ob(E, M)` vanishes for every `B`-module. -/
theorem subsingleton_obstructionModule_of_subsingleton_negOne
    (E : TwoTermComplex.{u, v₁, v₀} B) [Subsingleton E.negOne]
    (M : Type t) [AddCommGroup M] [Module B M] : Subsingleton (E.obstructionModule M) :=
  ⟨fun x y ↦ by
    obtain ⟨α, rfl⟩ := E.obstructionMk_surjective M x
    obtain ⟨β, rfl⟩ := E.obstructionMk_surjective M y
    refine congrArg (E.obstructionMk M) (LinearMap.ext fun e ↦ ?_)
    rw [Subsingleton.elim e 0, map_zero, map_zero]⟩

end Basic

section ToCochainComplex

variable {B : Type u} [CommRing B]

private def termObj (E : TwoTermComplex.{u, v, v} B) : ℤ → ModuleCat.{v} B
  | -1 => ModuleCat.of B E.negOne
  | 0 => ModuleCat.of B E.zero
  | _ => ModuleCat.of B PUnit.{v + 1}

private def termDiff (E : TwoTermComplex.{u, v, v} B) :
    ∀ n : ℤ, termObj E n ⟶ termObj E (n + 1)
  | -1 => ModuleCat.ofHom E.d
  | 0 | .ofNat (_ + 1) | .negSucc (_ + 1) => 0

/-- Canonical realization of a two-term `[-1, 0]`-complex `E` as a `ℤ`-graded cochain complex in
`ModuleCat B` strictly supported in `[-1, 0]`. -/
def toCochainComplex (E : TwoTermComplex.{u, v, v} B) :
    CochainComplex (ModuleCat.{v} B) ℤ :=
  CochainComplex.of (termObj E) (termDiff E) fun
    | -1 => comp_zero
    | 0 | .ofNat (_ + 1) | .negSucc (_ + 1) => zero_comp

private theorem toCochainComplex_X_other (E : TwoTermComplex.{u, v, v} B) {i : ℤ}
    (h1 : i ≠ -1) (h0 : i ≠ 0) : E.toCochainComplex.X i = ModuleCat.of B PUnit.{v + 1} := by
  match i with
  | .ofNat 0 => exact absurd rfl h0
  | .ofNat (_ + 1) | .negSucc (_ + 1) => rfl
  | .negSucc 0 => exact absurd rfl h1

/-- `E.toCochainComplex` is strictly supported in degrees `≥ -1`. -/
instance instIsStrictlyGEToCochainComplex (E : TwoTermComplex.{u, v, v} B) :
    CochainComplex.IsStrictlyGE E.toCochainComplex (-1) :=
  (CochainComplex.isStrictlyGE_iff (K := E.toCochainComplex) (-1)).2 fun i hi ↦ by
    rw [toCochainComplex_X_other E (by omega) (by omega)]
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit.{v + 1})

/-- `E.toCochainComplex` is strictly supported in degrees `≤ 0`. -/
instance instIsStrictlyLEToCochainComplex (E : TwoTermComplex.{u, v, v} B) :
    CochainComplex.IsStrictlyLE E.toCochainComplex 0 :=
  (CochainComplex.isStrictlyLE_iff (K := E.toCochainComplex) 0).2 fun i hi ↦ by
    rw [toCochainComplex_X_other E (by omega) (by omega)]
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit.{v + 1})

/-- Termwise freeness of `E.toCochainComplex` when `E^{-1}` and `E^0` are free. -/
instance instFreeToCochainComplexX (E : TwoTermComplex.{u, v, v} B)
    [Module.Free B E.negOne] [Module.Free B E.zero] (i : ℤ) :
    Module.Free B (E.toCochainComplex.X i) := by
  by_cases h1 : i = -1
  · subst h1; exact inferInstanceAs (Module.Free B E.negOne)
  · by_cases h0 : i = 0
    · subst h0; exact inferInstanceAs (Module.Free B E.zero)
    · rw [toCochainComplex_X_other E h1 h0]; exact inferInstanceAs (Module.Free B PUnit.{v + 1})

/-- Termwise finite generation of `E.toCochainComplex` when `E^{-1}` and `E^0` are finite. -/
instance instFiniteToCochainComplexX (E : TwoTermComplex.{u, v, v} B)
    [Module.Finite B E.negOne] [Module.Finite B E.zero] (i : ℤ) :
    Module.Finite B (E.toCochainComplex.X i) := by
  by_cases h1 : i = -1
  · subst h1; exact inferInstanceAs (Module.Finite B E.negOne)
  · by_cases h0 : i = 0
    · subst h0; exact inferInstanceAs (Module.Finite B E.zero)
    · rw [toCochainComplex_X_other E h1 h0]; exact inferInstanceAs (Module.Finite B PUnit.{v + 1})

/-- Termwise projectivity of `E.toCochainComplex` when `E^{-1}` and `E^0` are projective. -/
instance instProjectiveToCochainComplexX (E : TwoTermComplex.{u, v, v} B)
    [Module.Projective B E.negOne] [Module.Projective B E.zero] (i : ℤ) :
    Module.Projective B (E.toCochainComplex.X i) := by
  by_cases h1 : i = -1
  · subst h1; exact inferInstanceAs (Module.Projective B E.negOne)
  · by_cases h0 : i = 0
    · subst h0; exact inferInstanceAs (Module.Projective B E.zero)
    · rw [toCochainComplex_X_other E h1 h0]
      exact inferInstanceAs (Module.Projective B PUnit.{v + 1})

/-- A perfect two-term `[-1, 0]`-complex realizes a strictly perfect cochain complex. -/
instance instIsStrictlyPerfectToCochainComplex (E : TwoTermComplex.{u, v, v} B) [E.IsPerfect] :
    E.toCochainComplex.IsStrictlyPerfectOfAmplitude (-1) 0 :=
  { isStrictlyGE := inferInstance, isStrictlyLE := inferInstance
    finite_X := inferInstance, projective_X := inferInstance }

/-- Every perfect two-term `[-1, 0]`-complex defines a perfect object `Q(E)` in `D(B)`. -/
theorem IsPerfect.isPerfect_Q_toCochainComplex [HasDerivedCategory.{w} (ModuleCat.{v} B)]
    (E : TwoTermComplex.{u, v, v} B) [E.IsPerfect] :
    TauCeti.DerivedDeRham.IsPerfect B (Q.obj E.toCochainComplex) :=
  CochainComplex.IsStrictlyPerfectOfAmplitude.isPerfect (a := -1) (b := 0)

/-- `E.toCochainComplex.virtualRank S = E.virtualDim` for every `S ⊇ Finset.Icc (-1) 0`. -/
theorem virtualRank_toCochainComplex [Nontrivial B] (E : TwoTermComplex.{u, v, v} B)
    {S : Finset ℤ} (hS : Finset.Icc (-1) 0 ⊆ S) :
    E.toCochainComplex.virtualRank S = E.virtualDim := by
  rw [E.toCochainComplex.virtualRank_eq_Icc (-1) 0 hS, CochainComplex.virtualRank_def]
  have hIcc : Finset.Icc (-1 : ℤ) 0 = {-1, 0} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hIcc, Finset.sum_pair (by decide), Int.negOnePow_neg, Int.negOnePow_one, Int.negOnePow_zero,
    virtualDim_def]
  change (-1 : ℤ) * (Module.finrank B E.negOne : ℤ) + 1 * (Module.finrank B E.zero : ℤ) =
    (Module.finrank B E.zero : ℤ) - (Module.finrank B E.negOne : ℤ)
  ring

/-- Any two finite free two-term `[-1, 0]`-complexes over a nontrivial commutative ring `B` whose
cochain complexes are isomorphic in `D(B)` have equal virtual dimension. -/
theorem virtualDim_eq_of_derivedIso [Nontrivial B] [HasDerivedCategory.{w} (ModuleCat.{u} B)]
    {E F : TwoTermComplex.{u, u, u} B}
    [Module.Free B E.negOne] [Module.Finite B E.negOne]
    [Module.Free B E.zero] [Module.Finite B E.zero]
    [Module.Free B F.negOne] [Module.Finite B F.negOne]
    [Module.Free B F.zero] [Module.Finite B F.zero]
    (hiso : Nonempty (Q.obj E.toCochainComplex ≅ Q.obj F.toCochainComplex)) :
    E.virtualDim = F.virtualDim := by
  rw [← E.virtualRank_toCochainComplex Finset.Subset.rfl,
    ← F.virtualRank_toCochainComplex Finset.Subset.rfl]
  exact CochainComplex.virtualRank_eq_of_derivedIso hiso (-1) 0 Finset.Subset.rfl Finset.Subset.rfl

end ToCochainComplex

end TwoTermComplex

/-- A morphism `φ = (φ_{-1}, φ_0) : E → F` of two-term `[-1, 0]`-complexes of `B`-modules satisfying
`F.d ∘ φ_{-1} = φ_0 ∘ E.d`. -/
@[ext]
structure TwoTermHom {B : Type u} [CommRing B]
    (E : TwoTermComplex.{u, v₁, v₀} B) (F : TwoTermComplex.{u, v₁', v₀'} B) where
  /-- Degree `-1` linear map `φ_{-1} : E^{-1} →ₗ[B] F^{-1}`. -/
  homNegOne : E.negOne →ₗ[B] F.negOne
  /-- Degree `0` linear map `φ_0 : E^0 →ₗ[B] F^0`. -/
  homZero : E.zero →ₗ[B] F.zero
  /-- Differential compatibility `F.d ∘ₗ φ_{-1} = φ_0 ∘ₗ E.d`. -/
  comm : F.d ∘ₗ homNegOne = homZero ∘ₗ E.d

namespace TwoTermHom

section Basic

variable {B : Type u} [CommRing B]
  {E : TwoTermComplex.{u, v₁, v₀} B} {F : TwoTermComplex.{u, v₁', v₀'} B}

/-- Pointwise differential compatibility `F.d (φ_{-1} e) = φ_0 (E.d e)`. -/
@[grind =]
theorem comm_apply (φ : TwoTermHom E F) (e : E.negOne) : F.d (φ.homNegOne e) = φ.homZero (E.d e) :=
  LinearMap.congr_fun φ.comm e

/-- Identity morphism on a two-term `[-1, 0]`-complex `E`. -/
@[expose]
def id (E : TwoTermComplex.{u, v₁, v₀} B) : TwoTermHom E E :=
  ⟨LinearMap.id, LinearMap.id,
    (LinearMap.comp_id E.d).trans (LinearMap.id_comp E.d).symm⟩

/-- Degree `-1` component of the identity two-term morphism. -/
@[simp, grind =]
theorem id_homNegOne (E : TwoTermComplex.{u, v₁, v₀} B) : (id E).homNegOne = LinearMap.id := by rfl

/-- Degree `0` component of the identity two-term morphism. -/
@[simp, grind =]
theorem id_homZero (E : TwoTermComplex.{u, v₁, v₀} B) : (id E).homZero = LinearMap.id := by rfl

/-- Composition of morphisms of two-term `[-1, 0]`-complexes. -/
@[expose]
def comp {G : TwoTermComplex.{u, w, w'} B} (ψ : TwoTermHom F G) (φ : TwoTermHom E F) :
    TwoTermHom E G :=
  ⟨ψ.homNegOne ∘ₗ φ.homNegOne, ψ.homZero ∘ₗ φ.homZero, by
    rw [← LinearMap.comp_assoc, ψ.comm, LinearMap.comp_assoc, φ.comm, ← LinearMap.comp_assoc]⟩

/-- Degree `-1` component of a composite two-term morphism. -/
@[simp, grind =]
theorem comp_homNegOne {G : TwoTermComplex.{u, w, w'} B} (ψ : TwoTermHom F G) (φ : TwoTermHom E F) :
    (ψ.comp φ).homNegOne = ψ.homNegOne ∘ₗ φ.homNegOne := by rfl

/-- Degree `0` component of a composite two-term morphism. -/
@[simp, grind =]
theorem comp_homZero {G : TwoTermComplex.{u, w, w'} B} (ψ : TwoTermHom F G) (φ : TwoTermHom E F) :
    (ψ.comp φ).homZero = ψ.homZero ∘ₗ φ.homZero := by rfl

/-- Induced `B`-linear map on degree-`0` cohomology `H^0(φ) : coker(E.d) →ₗ[B] coker(F.d)`. -/
@[expose] def h0Map (φ : TwoTermHom E F) : E.h0 →ₗ[B] F.h0 :=
  Submodule.mapQ (LinearMap.range E.d) (LinearMap.range F.d) φ.homZero <| by
    rintro _ ⟨e, rfl⟩; exact ⟨φ.homNegOne e, φ.comm_apply e⟩

/-- Evaluation of `φ.h0Map` on a quotient representative in `E.h0`. -/
@[simp, grind =]
theorem h0Map_mk (φ : TwoTermHom E F) (x : E.zero) :
    φ.h0Map (Submodule.Quotient.mk x) = Submodule.Quotient.mk (φ.homZero x) := by rfl

/-- Induced `B`-linear map on degree-`(-1)` cohomology `H^{-1}(φ) : ker(E.d) →ₗ[B] ker(F.d)`. -/
@[expose] def hNegOneMap (φ : TwoTermHom E F) : E.hNegOne →ₗ[B] F.hNegOne :=
  φ.homNegOne.restrict fun e he ↦ by rw [LinearMap.mem_ker] at he ⊢; rw [φ.comm_apply, he, map_zero]

/-- Underlying degree `-1` value of `φ.hNegOneMap z`. -/
@[simp, grind =]
theorem hNegOneMap_coe (φ : TwoTermHom E F) (z : E.hNegOne) :
    (φ.hNegOneMap z : F.negOne) = φ.homNegOne z.1 := by rfl

/-- Contravariant `B`-linear map `T^0(φ, M) : T^0(F, M) →ₗ[B] T^0(E, M)` on tangent modules. -/
@[expose] def tangentMap (φ : TwoTermHom E F) (M : Type t) [AddCommGroup M] [Module B M] :
    F.tangentModule M →ₗ[B] E.tangentModule M where
  toFun g := ⟨g.1 ∘ₗ φ.homZero, LinearMap.ext fun e ↦ by
    change g.1 (φ.homZero (E.d e)) = 0; rw [← φ.comm_apply]; exact LinearMap.congr_fun g.2 _⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- Pointwise evaluation of `φ.tangentMap M`. -/
@[simp, grind =]
theorem tangentMap_apply_coe (φ : TwoTermHom E F) {M : Type t} [AddCommGroup M] [Module B M]
    (g : F.tangentModule M) (x : E.zero) : (φ.tangentMap M g).1 x = g.1 (φ.homZero x) := by rfl

/-- Contravariant `B`-linear map `Ob(φ, M) : Ob(F, M) →ₗ[B] Ob(E, M)` on obstruction modules. -/
@[expose] def obstructionMap (φ : TwoTermHom E F) (M : Type t) [AddCommGroup M] [Module B M] :
    F.obstructionModule M →ₗ[B] E.obstructionModule M :=
  Submodule.mapQ (LinearMap.range (F.dualDiff M)) (LinearMap.range (E.dualDiff M))
    (LinearMap.lcomp B M φ.homNegOne) <| by
      rintro _ ⟨β, rfl⟩
      exact ⟨β ∘ₗ φ.homZero, LinearMap.ext fun e ↦ by
        change (β ∘ₗ φ.homZero) (E.d e) = β (F.d (φ.homNegOne e))
        rw [φ.comm_apply, LinearMap.comp_apply]⟩

/-- Evaluation of `φ.obstructionMap M` on an obstruction class `F.obstructionMk M α`. -/
@[simp, grind =]
theorem obstructionMap_mk (φ : TwoTermHom E F) {M : Type t} [AddCommGroup M] [Module B M]
    (α : F.negOne →ₗ[B] M) :
    φ.obstructionMap M (F.obstructionMk M α) = E.obstructionMk M (α ∘ₗ φ.homNegOne) := by rfl

/-- A morphism `φ : E → F` of two-term `[-1, 0]`-complexes is an obstruction theory if it induces
a `B`-linear bijection on `H^0` and a surjection on `H^{-1}`. -/
class IsObstructionTheory (φ : TwoTermHom E F) : Prop where
  /-- Bijectivity on `H^0`: `coker(E.d) ≃ₗ[B] coker(F.d)`. -/
  bijective_h0Map : Function.Bijective φ.h0Map
  /-- Surjectivity on `H^{-1}`: `ker(E.d) ↠ ker(F.d)`. -/
  surjective_hNegOneMap : Function.Surjective φ.hNegOneMap

/-- Fieldwise characterization of `TwoTermHom.IsObstructionTheory`. -/
@[grind =]
theorem isObstructionTheory_iff (φ : TwoTermHom E F) :
    φ.IsObstructionTheory ↔ Function.Bijective φ.h0Map ∧ Function.Surjective φ.hNegOneMap :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- A morphism `φ : E → F` is a perfect `[-1, 0]`-obstruction theory when `E` is perfect and `φ`
is an obstruction theory. -/
class IsPerfectObstructionTheory (φ : TwoTermHom E F) : Prop
    extends E.IsPerfect, φ.IsObstructionTheory

/-- Fieldwise characterization of `TwoTermHom.IsPerfectObstructionTheory`. -/
@[grind =]
theorem isPerfectObstructionTheory_iff (φ : TwoTermHom E F) :
    φ.IsPerfectObstructionTheory ↔ E.IsPerfect ∧ φ.IsObstructionTheory :=
  ⟨fun h ↦ ⟨h.toIsPerfect, h.toIsObstructionTheory⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsPerfect := h₁, toIsObstructionTheory := h₂ }⟩

/-- The identity morphism on any two-term complex is an obstruction theory. -/
instance instIsObstructionTheoryId (E : TwoTermComplex.{u, v₁, v₀} B) :
    (id E).IsObstructionTheory where
  bijective_h0Map := by
    have hid : (id E).h0Map = LinearMap.id :=
      LinearMap.ext fun q ↦ by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
    rw [hid]; exact Function.bijective_id
  surjective_hNegOneMap z := ⟨z, Subtype.ext rfl⟩

/-- Concrete morphism criterion: when `φ_0 : E^0 →ₗ[B] F^0` is bijective, `φ` is an obstruction
theory if and only if `φ_{-1} : E^{-1} →ₗ[B] F^{-1}` is surjective. -/
theorem isObstructionTheory_iff_surjective_of_bijective (φ : TwoTermHom E F)
    (hφ₀ : Function.Bijective φ.homZero) :
    φ.IsObstructionTheory ↔ Function.Surjective φ.homNegOne := by
  refine ⟨fun h y ↦ ?_, fun hsurj ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨x, hx⟩ := hφ₀.2 (F.d y)
    have hx0 : φ.h0Map (Submodule.Quotient.mk x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hx.symm⟩
    obtain ⟨e₁, he₁⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (h.bijective_h0Map.1 (hx0.trans φ.h0Map.map_zero.symm))
    have hyker : y - φ.homNegOne e₁ ∈ LinearMap.ker F.d := by
      rw [LinearMap.mem_ker, map_sub, φ.comm_apply, he₁, hx, sub_self]
    obtain ⟨e₂, he₂⟩ := h.surjective_hNegOneMap ⟨y - φ.homNegOne e₁, hyker⟩
    have he₂' : φ.homNegOne e₂.1 = y - φ.homNegOne e₁ := congrArg Subtype.val he₂
    exact ⟨e₁ + e₂.1, by rw [map_add, he₂', add_sub_cancel]⟩
  · refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
    obtain ⟨e, rfl⟩ := hsurj y
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨e, hφ₀.1 ((φ.comm_apply e).symm.trans hy)⟩
  · intro q; obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := hφ₀.2 w; exact ⟨Submodule.Quotient.mk x, rfl⟩
  · rintro ⟨z, hz⟩; obtain ⟨e, rfl⟩ := hsurj z
    exact ⟨⟨e, hφ₀.1 ((φ.comm_apply e).symm.trans (hz.trans φ.homZero.map_zero.symm))⟩, rfl⟩

/-- Any obstruction theory `φ : E → F` induces `F.tangentModule M ≃ₗ[B] E.tangentModule M`. -/
noncomputable def IsObstructionTheory.tangentModuleEquiv (φ : TwoTermHom E F)
    [hφ : φ.IsObstructionTheory] (M : Type t) [AddCommGroup M] [Module B M] :
    F.tangentModule M ≃ₗ[B] E.tangentModule M :=
  have hbij : Function.Bijective (φ.tangentMap M) := by
    let eH0 := LinearEquiv.ofBijective φ.h0Map hφ.bijective_h0Map
    let eDual : (F.h0 →ₗ[B] M) ≃ₗ[B] (E.h0 →ₗ[B] M) :=
      LinearEquiv.ofLinearMap (LinearMap.lcomp B M eH0.toLinearMap)
        (LinearMap.lcomp B M eH0.symm.toLinearMap)
        (LinearMap.ext fun g ↦ LinearMap.ext fun x ↦ congrArg g (eH0.symm_apply_apply x))
        (LinearMap.ext fun g ↦ LinearMap.ext fun y ↦ congrArg g (eH0.apply_symm_apply y))
    let iso := (F.h0DualEquivTangentModule M).symm.trans
      (eDual.trans (E.h0DualEquivTangentModule M))
    exact (show φ.tangentMap M = iso.toLinearMap by ext g x; rfl) ▸ iso.bijective
  LinearEquiv.ofBijective (φ.tangentMap M) hbij

/-- Pointwise evaluation of `IsObstructionTheory.tangentModuleEquiv φ M`. -/
@[simp, grind =]
theorem IsObstructionTheory.tangentModuleEquiv_apply_coe (φ : TwoTermHom E F)
    [φ.IsObstructionTheory] {M : Type t} [AddCommGroup M] [Module B M]
    (g : F.tangentModule M) (x : E.zero) :
    (IsObstructionTheory.tangentModuleEquiv φ M g).1 x = g.1 (φ.homZero x) := by rfl

/-- Key homological lemma: any obstruction theory `φ : E → F` induces an injective `B`-linear map
`Ob(φ, M) : Ob(F, M) →ₗ[B] Ob(E, M)` on obstruction modules for every `B`-module `M`. -/
theorem IsObstructionTheory.obstructionMap_injective (φ : TwoTermHom E F)
    [hφ : φ.IsObstructionTheory] (M : Type t) [AddCommGroup M] [Module B M] :
    Function.Injective (φ.obstructionMap M) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
  obtain ⟨α, rfl⟩ := F.obstructionMk_surjective M q
  change φ.obstructionMap M (F.obstructionMk M α) = 0 at hq
  rw [obstructionMap_mk, E.obstructionMk_eq_zero_iff] at hq
  obtain ⟨β, hβ⟩ := hq
  have hker_le : LinearMap.ker F.d ≤ LinearMap.ker α := fun z hz ↦ by
    obtain ⟨e, he⟩ := hφ.surjective_hNegOneMap ⟨z, hz⟩
    have hz' : φ.homNegOne e.1 = z := congrArg Subtype.val he
    rw [LinearMap.mem_ker, ← hz', ← LinearMap.comp_apply, ← hβ, LinearMap.comp_apply, e.2, map_zero]
  let αBar : LinearMap.range F.d →ₗ[B] M :=
    ((LinearMap.ker F.d).liftQ α hker_le) ∘ₗ F.d.quotKerEquivRange.symm.toLinearMap
  have hαBar (z : F.negOne) : αBar ⟨F.d z, z, rfl⟩ = α z := by
    have hsymm : F.d.quotKerEquivRange.symm ⟨F.d z, z, rfl⟩ = Submodule.Quotient.mk z :=
      F.d.quotKerEquivRange.symm_apply_eq.2 rfl
    change (LinearMap.ker F.d).liftQ α hker_le (F.d.quotKerEquivRange.symm ⟨F.d z, z, rfl⟩) = α z
    rw [hsymm]; rfl
  have hcompat (e : E.negOne) (he : φ.homZero (E.d e) ∈ LinearMap.range F.d) :
      β (E.d e) = αBar ⟨φ.homZero (E.d e), he⟩ := by
    have hsub : (⟨φ.homZero (E.d e), he⟩ : LinearMap.range F.d) =
        ⟨F.d (φ.homNegOne e), φ.homNegOne e, rfl⟩ := Subtype.ext (φ.comm_apply e).symm
    rw [hsub, hαBar]; exact LinearMap.congr_fun hβ e
  let S : LinearMap.range F.d × E.zero →ₗ[B] F.zero :=
    (LinearMap.range F.d).subtype.coprod φ.homZero
  have hS_surj : Function.Surjective S := fun w ↦ by
    obtain ⟨q₀, hq₀⟩ := hφ.bijective_h0Map.2 (Submodule.Quotient.mk w)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
    have hw : w - φ.homZero x ∈ LinearMap.range F.d := by
      simpa only [neg_sub] using (LinearMap.range F.d).neg_mem ((Submodule.Quotient.eq _).1 hq₀)
    exact ⟨(⟨w - φ.homZero x, hw⟩, x), sub_add_cancel w (φ.homZero x)⟩
  let N : LinearMap.range F.d × E.zero →ₗ[B] M := αBar.coprod β
  have hkerS_le : LinearMap.ker S ≤ LinearMap.ker N := by
    rintro ⟨u, x⟩ hux
    have hux' : u.1 + φ.homZero x = 0 := hux
    have hmem : φ.homZero x ∈ LinearMap.range F.d :=
      eq_neg_of_add_eq_zero_right hux' ▸ (LinearMap.range F.d).neg_mem u.2
    have hmk0 : φ.h0Map (Submodule.Quotient.mk x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
    obtain ⟨e, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1
      (hφ.bijective_h0Map.1 (hmk0.trans φ.h0Map.map_zero.symm))
    have hu_eq : u = -⟨φ.homZero (E.d e), hmem⟩ := Subtype.ext (eq_neg_of_add_eq_zero_left hux')
    change αBar u + β (E.d e) = 0; rw [hu_eq, map_neg, hcompat e hmem, neg_add_cancel]
  let γ : F.zero →ₗ[B] M :=
    ((LinearMap.ker S).liftQ N hkerS_le) ∘ₗ (S.quotKerEquivOfSurjective hS_surj).symm.toLinearMap
  refine (F.obstructionMk_eq_zero_iff α).2 ⟨γ, LinearMap.ext fun z ↦ ?_⟩
  have hSz : S (⟨F.d z, z, rfl⟩, 0) = F.d z := by change F.d z + φ.homZero 0 = F.d z; simp
  have hsymm : (S.quotKerEquivOfSurjective hS_surj).symm (F.d z) =
      Submodule.Quotient.mk (⟨F.d z, z, rfl⟩, 0) :=
    (S.quotKerEquivOfSurjective hS_surj).symm_apply_eq.2 hSz.symm
  change (LinearMap.ker S).liftQ N hkerS_le
    ((S.quotKerEquivOfSurjective hS_surj).symm (F.d z)) = α z
  rw [hsymm]; change αBar ⟨F.d z, z, rfl⟩ + β 0 = α z; rw [map_zero, add_zero, hαBar]

end Basic

end TwoTermHom

section Witnesses

private theorem not_finite_finsupp_nat_int : ¬ Module.Finite ℤ (ℕ →₀ ℤ) := by
  rintro ⟨s, hs⟩
  let U : Finset ℕ := s.biUnion Finsupp.support
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset U
  have hle : Submodule.span ℤ (s : Set (ℕ →₀ ℤ)) ≤ LinearMap.ker (Finsupp.lapply (R := ℤ) n) :=
    Submodule.span_le.2 fun f hf ↦ Finsupp.notMem_support_iff.1 fun hfn ↦
      hn (Finset.mem_biUnion.2 ⟨f, hf, hfn⟩)
  have h1 : (Finsupp.single n (1 : ℤ)) n = 0 :=
    hle (hs ▸ Submodule.mem_top : Finsupp.single n (1 : ℤ) ∈ _)
  exact one_ne_zero ((Finsupp.single_eq_same (a := n) (b := (1 : ℤ))).symm.trans h1)

/-- Non-vacuity and non-tautology witnesses on `[Nontrivial]` `ℤ`-modules for `IsFiniteFree`,
`IsPerfect`, `IsStrictlyPerfectOfAmplitude`, `IsObstructionTheory`, and
`IsPerfectObstructionTheory`. -/
theorem exists_nontrivial_twoTerm_witnesses :
    (∃ E : TwoTermComplex.{0, 0, 0} ℤ,
      Nontrivial E.negOne ∧ Nontrivial E.zero ∧ E.IsFiniteFree ∧ E.IsPerfect ∧
        E.toCochainComplex.IsStrictlyPerfectOfAmplitude (-1) 0 ∧
        (TwoTermHom.id E).IsPerfectObstructionTheory) ∧
    (∃ E : TwoTermComplex.{0, 0, 0} ℤ,
      Nontrivial E.negOne ∧ Nontrivial E.zero ∧ ¬ E.IsFiniteFree ∧ ¬ E.IsPerfect ∧
        ¬ E.toCochainComplex.IsStrictlyPerfectOfAmplitude (-1) 0) ∧
    (∃ (E : TwoTermComplex.{0, 0, 0} ℤ) (φ : TwoTermHom E E),
      Nontrivial E.negOne ∧ Nontrivial E.zero ∧ E.IsFiniteFree ∧
        ¬ φ.IsObstructionTheory ∧ ¬ φ.IsPerfectObstructionTheory) := by
  refine ⟨?_, ?_, ?_⟩
  · let E : TwoTermComplex.{0, 0, 0} ℤ := { negOne := ℤ, zero := ℤ, d := LinearMap.id }
    have hff : E.IsFiniteFree :=
      { free_negOne := inferInstanceAs (Module.Free ℤ ℤ)
        finite_negOne := inferInstanceAs (Module.Finite ℤ ℤ)
        free_zero := inferInstanceAs (Module.Free ℤ ℤ)
        finite_zero := inferInstanceAs (Module.Finite ℤ ℤ) }
    exact ⟨E, inferInstanceAs (Nontrivial ℤ), inferInstanceAs (Nontrivial ℤ), hff,
      inferInstance, inferInstance,
      { toIsPerfect := inferInstance, toIsObstructionTheory := inferInstance }⟩
  · let E : TwoTermComplex.{0, 0, 0} ℤ := { negOne := ℤ, zero := ℕ →₀ ℤ, d := 0 }
    have hnt : Nontrivial (ℕ →₀ ℤ) := ⟨Finsupp.single 0 1, 0, fun h ↦
      one_ne_zero ((Finsupp.single_eq_same (a := 0) (b := (1 : ℤ))).symm.trans
        (DFunLike.congr_fun h 0))⟩
    exact ⟨E, inferInstanceAs (Nontrivial ℤ), hnt,
      fun h ↦ not_finite_finsupp_nat_int h.finite_zero,
      fun h ↦ not_finite_finsupp_nat_int h.finite_zero,
      fun h ↦ not_finite_finsupp_nat_int (h.finite_X 0)⟩
  · let E : TwoTermComplex.{0, 0, 0} ℤ := { negOne := ℤ, zero := ℤ, d := 0 }
    let φ : TwoTermHom E E := ⟨0, 0, rfl⟩
    have hff : E.IsFiniteFree :=
      { free_negOne := inferInstanceAs (Module.Free ℤ ℤ)
        finite_negOne := inferInstanceAs (Module.Finite ℤ ℤ)
        free_zero := inferInstanceAs (Module.Free ℤ ℤ)
        finite_zero := inferInstanceAs (Module.Finite ℤ ℤ) }
    have hnot : ¬ φ.IsObstructionTheory := fun h ↦ by
      obtain ⟨q, hq⟩ := h.bijective_h0Map.2 (Submodule.Quotient.mk (1 : ℤ))
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have h0 : (Submodule.Quotient.mk (1 : ℤ) : E.h0) = 0 := hq.symm
      have hmem : (1 : ℤ) ∈ LinearMap.range (0 : ℤ →ₗ[ℤ] ℤ) :=
        (Submodule.Quotient.mk_eq_zero _).1 h0
      rw [LinearMap.range_zero, Submodule.mem_bot] at hmem
      exact one_ne_zero hmem
    exact ⟨E, φ, inferInstanceAs (Nontrivial ℤ), inferInstanceAs (Nontrivial ℤ), hff,
      hnot, fun h ↦ hnot h.toIsObstructionTheory⟩

end Witnesses

end Module
