module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import TauCeti.RingTheory.Almost.Module
public import TauCeti.RingTheory.Almost.RootSetup

import PaperLib.RingTheory.Almost.FaithfullyFlat
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.Colimit

/-!
# Almost Quasi-Isomorphisms, Torsion Induction, and Filtered Colimits

Relative to a basic setup `S = (V, m)` (`TauCeti.Almost.BasicSetup V`), this module develops the
homological and derived acyclicity toolkit of almost commutative algebra:

1. **Almost exactness, almost five lemma, and short-exact 2-out-of-3**:
   A short complex `T` of `V`-modules is *almost exact* (`IsAlmostExact`) if its homology is almost
   zero, equivalently if `S.tilde ⊗[V] -` sends `T` to an exact sequence of `V`-modules (and, in
   universe `u`, equivalently if `Almost.Module.toAlmost S` sends `T` to an exact short complex).
   Pulling back the five lemma and short-exact 2-out-of-3 along the exact functor `S.tilde ⊗[V] -`
   yields the almost five lemma (`isAlmostIso_fiveLemma`, `isAlmostIso_fiveLemma_linearMap`) and
   short-exact 2-out-of-3 for almost isomorphisms (`isAlmostIso_shortExact_left`,
   `isAlmostIso_shortExact_middle`, `isAlmostIso_shortExact_right`).
2. **Almost quasi-isomorphisms of cochain complexes**:
   A morphism `f : K ⟶ L` in `CochainComplex (ModuleCat V) ℤ` is an *almost quasi-isomorphism*
   (`IsAlmostQuasiIso`) if `HomologicalComplex.homologyMap f n` is an almost isomorphism in every
   degree `n : ℤ`. Equivalently, `S.tilde ⊗[V] f` is a quasi-isomorphism, or the mapping cone
   `CochainComplex.mappingCone f` has almost zero cohomology in every degree
   (`isAlmostQuasiIso_iff_isAlmostZero_mappingCone`). This gives 2-out-of-3 for composition,
   classical and zero specializations, and 2-out-of-3 for morphisms of short exact sequences of
   cochain complexes (`isAlmostQuasiIso_of_shortExact_left`, `_middle`, `_right`).
3. **Filtered colimits and torsion-tower induction**:
   Almost zero modules are preserved under all colimits (`isAlmostZero_colimit`), and almost
   isomorphisms and almost quasi-isomorphisms are preserved under filtered colimits
   (`isAlmostIso_colimitMap`, `isAlmostQuasiIso_colimitMap`). Combining short-exact 2-out-of-3 with
   filtered colimits yields graded torsion-tower induction on modules
   (`isAlmostIso_graded_tower_induction`), cochain-complex tower induction
   (`isAlmostQuasiIso_complex_tower_induction`), and the abstract rational-plus-torsion-tower
   almost-quasi-isomorphism criterion (`isAlmostQuasiIso_of_rational_and_torsionTower`).
4. **Concrete nontrivial separation witnesses**:
   Positive and negative witnesses over `BasicSetup.classical ℤ`, together with non-classical
   witnesses over compatible-root setups `ofCompatibleRoots hp hϖ` (and unconditionally over
   `AddMonoidAlgebra ℤ ℚ≥0`) showing that `single 0 (S.ideal.subtype)` is an almost
   quasi-isomorphism without being a quasi-isomorphism, while `single 0 (0 : 0 ⟶ V)` is not an
   almost quasi-isomorphism.

## Main declarations

* `TauCeti.Almost.BasicSetup.IsAlmostExact`,
  `TauCeti.Almost.BasicSetup.isAlmostExact_iff_lTensor_exact`,
  `TauCeti.Almost.BasicSetup.isAlmostExact_iff_toAlmost_exact`,
  `TauCeti.Almost.BasicSetup.isAlmostExact_classical_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_fiveLemma`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_fiveLemma_linearMap`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_shortExact_left`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_shortExact_middle`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_shortExact_right`
* `TauCeti.Almost.BasicSetup.IsAlmostQuasiIso`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_id`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_isIso`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_quasiIso`,
  `TauCeti.Almost.BasicSetup.IsAlmostQuasiIso.comp`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_comp_left_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_comp_right_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_classical_iff`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_iff_isAlmostZero_mappingCone`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_shortExact_left`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_shortExact_middle`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_shortExact_right`
* `TauCeti.Almost.BasicSetup.isAlmostZero_colimit`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_colimitMap`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_colimitMap`,
  `TauCeti.Almost.BasicSetup.isAlmostIso_graded_tower_induction`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_complex_tower_induction`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_of_rational_and_torsionTower`
* `TauCeti.Almost.BasicSetup.isAlmostExact_classical_int_witness`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_classical_int_witness`,
  `TauCeti.Almost.BasicSetup.isAlmostQuasiIso_single_subtype_and_not_quasiIso`,
  `TauCeti.Almost.BasicSetup.not_isAlmostQuasiIso_single_zero_to_self`,
  `TauCeti.Almost.BasicSetup.exists_compatible_roots_derivedAcyclicity_witness`
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.Almost.BasicSetup

universe u v w w'

/-! ### Internal firmification tensor functor -/

section TildeTensorFunctor

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- Internal exact functor `M ↦ S.tilde ⊗[V] M` from `ModuleCat.{v} V` to
`ModuleCat.{max u v} V`. -/
private noncomputable def tildeTensorFunctor :
    ModuleCat.{v} V ⥤ ModuleCat.{max u v} V where
  obj M := ModuleCat.of V (S.tilde ⊗[V] M)
  map f := ModuleCat.ofHom (f.hom.lTensor S.tilde)
  map_id M := ModuleCat.hom_ext (LinearMap.lTensor_id S.tilde M)
  map_comp f g := ModuleCat.hom_ext (LinearMap.lTensor_comp S.tilde g.hom f.hom)

private instance : (tildeTensorFunctor.{u, v} S).Additive where
  map_add {X Y} f g := ModuleCat.hom_ext <| TensorProduct.ext' fun t x ↦ by
    change LinearMap.lTensor S.tilde (f.hom + g.hom) (t ⊗ₜ x) =
      LinearMap.lTensor S.tilde f.hom (t ⊗ₜ x) + LinearMap.lTensor S.tilde g.hom (t ⊗ₜ x)
    simp

private lemma tildeTensorFunctor_map_exact (T : ShortComplex (ModuleCat.{v} V)) (hT : T.Exact) :
    (T.map (tildeTensorFunctor.{u, v} S)).Exact := by
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hT ⊢
  exact _root_.Module.Flat.lTensor_exact S.tilde hT

private instance : (tildeTensorFunctor.{u, v} S).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ (S.tildeTensorFunctor_map_exact)

private instance : (tildeTensorFunctor.{u, v} S).PreservesMonomorphisms :=
  Functor.preservesMonomorphisms_of_map_exact _ (S.tildeTensorFunctor_map_exact)

private instance : (tildeTensorFunctor.{u, v} S).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (S.tildeTensorFunctor_map_exact)

private theorem isAlmostZero_iff_isZero_tildeTensorFunctor (M : ModuleCat.{v} V) :
    S.IsAlmostZero M ↔ IsZero ((tildeTensorFunctor.{u, v} S).obj M) := by
  rw [S.isAlmostZero_iff_subsingleton_tilde_tensor,
    ← ModuleCat.isZero_of_iff_subsingleton (R := V)]
  rfl

private theorem isAlmostIso_iff_isIso_tildeTensorFunctor {M N : ModuleCat.{v} V} (f : M ⟶ N) :
    S.IsAlmostIso f.hom ↔ IsIso ((tildeTensorFunctor.{u, v} S).map f) := by
  rw [S.isAlmostIso_iff_lTensor_bijective, ConcreteCategory.isIso_iff_bijective]
  rfl

private theorem exact_map_tildeTensorFunctor_composableArrows {n : ℕ}
    {R : ComposableArrows (ModuleCat.{v} V) n} (hR : R.Exact) :
    ComposableArrows.Exact (R ⋙ tildeTensorFunctor.{u, v} S) where
  toIsComplex :=
    ⟨fun i hi ↦ by
      change (tildeTensorFunctor.{u, v} S).map (R.map' i (i + 1)) ≫
        (tildeTensorFunctor.{u, v} S).map (R.map' (i + 1) (i + 2)) = 0
      rw [← CategoryTheory.Functor.map_comp, hR.toIsComplex.zero i hi, Functor.map_zero]⟩
  exact i hi := S.tildeTensorFunctor_map_exact (R.sc hR.toIsComplex i hi) (hR.exact i hi)

private theorem shortExact_map_tildeTensorFunctor_complex
    {T : ShortComplex (CochainComplex (ModuleCat.{v} V) ℤ)} (hT : T.ShortExact) :
    (T.map ((tildeTensorFunctor.{u, v} S).mapHomologicalComplex
      (ComplexShape.up ℤ))).ShortExact := by
  have hdeg : ∀ n : ℤ,
      (T.map (HomologicalComplex.eval (ModuleCat.{v} V) (ComplexShape.up ℤ) n)).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact T).mp hT
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    { mono_f := by
        have : Mono (T.f.f n) := (hdeg n).mono_f
        exact (tildeTensorFunctor.{u, v} S).map_mono (T.f.f n)
      epi_g := by
        have : Epi (T.g.f n) := (hdeg n).epi_g
        exact (tildeTensorFunctor.{u, v} S).map_epi (T.g.f n)
      exact := by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        exact _root_.Module.Flat.lTensor_exact S.tilde
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hdeg n).exact) }

end TildeTensorFunctor

/-! ### Almost exactness, almost five lemma, and short-exact 2-out-of-3 -/

section AlmostExactAndFiveLemma

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- A short complex `T` of `V`-modules is *almost exact* over a basic setup `S = (V, m)` if its
homology module `T.homology` is almost zero over `S`. -/
@[expose]
def IsAlmostExact (T : ShortComplex (ModuleCat.{v} V)) : Prop :=
  S.IsAlmostZero T.homology

variable {S}

/-- Definitional unfolding of `BasicSetup.IsAlmostExact`. -/
theorem isAlmostExact_def (T : ShortComplex (ModuleCat.{v} V)) :
    S.IsAlmostExact T ↔ S.IsAlmostZero T.homology := Iff.rfl

/-- A short complex of `V`-modules is almost exact over `S` if and only if its homology is almost
zero over `S`. -/
@[simp, grind =]
theorem isAlmostExact_iff (T : ShortComplex (ModuleCat.{v} V)) :
    S.IsAlmostExact T ↔ S.IsAlmostZero T.homology := Iff.rfl

/-- Every exact short complex of `V`-modules is almost exact over any basic setup `S`. -/
theorem isAlmostExact_of_exact {T : ShortComplex (ModuleCat.{v} V)} (hT : T.Exact) :
    S.IsAlmostExact T := by
  rw [isAlmostExact_iff, S.isAlmostZero_iff_isZero_tildeTensorFunctor]
  exact (tildeTensorFunctor.{u, v} S).map_isZero ((ShortComplex.exact_iff_isZero_homology _).mp hT)

/-- A short complex `T` of `V`-modules is almost exact over `S` if and only if tensoring on the
left with the flat module `S.tilde` makes it exact. -/
theorem isAlmostExact_iff_lTensor_exact (T : ShortComplex (ModuleCat.{v} V)) :
    S.IsAlmostExact T ↔ Function.Exact (T.f.hom.lTensor S.tilde) (T.g.hom.lTensor S.tilde) := by
  rw [isAlmostExact_iff, S.isAlmostZero_iff_isZero_tildeTensorFunctor,
    (T.mapHomologyIso (tildeTensorFunctor.{u, v} S)).symm.isZero_iff,
    ← ShortComplex.exact_iff_isZero_homology,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

/-- In universe `u`, a short complex `T` of `V`-modules is almost exact over `S` if and only if its
almostification `T.map (Almost.Module.toAlmost S)` is exact in `TauCeti.Almost.Module S`. -/
theorem isAlmostExact_iff_toAlmost_exact (T : ShortComplex (ModuleCat.{u} V)) :
    S.IsAlmostExact T ↔ (T.map (Almost.Module.toAlmost S)).Exact := by
  rw [isAlmostExact_iff, ← Almost.Module.isZero_toAlmost_obj_iff,
    (T.mapHomologyIso (Almost.Module.toAlmost S)).symm.isZero_iff,
    ShortComplex.exact_iff_isZero_homology]

/-- Over the classical setup `(V, V)`, almost exactness coincides with exactness. -/
@[grind =]
theorem isAlmostExact_classical_iff (T : ShortComplex (ModuleCat.{v} V)) :
    (classical V).IsAlmostExact T ↔ T.Exact := by
  rw [isAlmostExact_iff, isAlmostZero_classical_iff,
    ← ModuleCat.isZero_of_iff_subsingleton (R := V), ShortComplex.exact_iff_isZero_homology]

/-- Over the zero setup `(V, 0)`, every short complex of `V`-modules is almost exact. -/
theorem isAlmostExact_zero (T : ShortComplex (ModuleCat.{v} V)) :
    (zero V).IsAlmostExact T :=
  isAlmostZero_zero

/-- Almost exactness is preserved under isomorphisms of short complexes. -/
theorem IsAlmostExact.of_iso {T₁ T₂ : ShortComplex (ModuleCat.{v} V)} (e : T₁ ≅ T₂)
    (h : S.IsAlmostExact T₁) : S.IsAlmostExact T₂ := by
  rw [isAlmostExact_iff] at h ⊢
  exact ((ShortComplex.homologyFunctor (ModuleCat.{v} V)).mapIso e).toLinearEquiv.isAlmostZero_iff
    S |>.mp h

/-- Almost exactness is invariant under isomorphisms of short complexes. -/
theorem isAlmostExact_iff_of_iso {T₁ T₂ : ShortComplex (ModuleCat.{v} V)} (e : T₁ ≅ T₂) :
    S.IsAlmostExact T₁ ↔ S.IsAlmostExact T₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- **Almost five lemma**: given a morphism `φ : R₁ ⟶ R₂` of exact 5-term sequences of `V`-modules,
if the outer four vertical maps are almost isomorphisms over `S`, then so is the middle map. -/
theorem isAlmostIso_fiveLemma {R₁ R₂ : ComposableArrows (ModuleCat.{v} V) 4}
    (hR₁ : R₁.Exact) (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂)
    (h₀ : S.IsAlmostIso (ComposableArrows.app' φ 0).hom)
    (h₁ : S.IsAlmostIso (ComposableArrows.app' φ 1).hom)
    (h₃ : S.IsAlmostIso (ComposableArrows.app' φ 3).hom)
    (h₄ : S.IsAlmostIso (ComposableArrows.app' φ 4).hom) :
    S.IsAlmostIso (ComposableArrows.app' φ 2).hom := by
  rw [S.isAlmostIso_iff_isIso_tildeTensorFunctor] at h₀ h₁ h₃ h₄ ⊢
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (S.exact_map_tildeTensorFunctor_composableArrows hR₁)
    (S.exact_map_tildeTensorFunctor_composableArrows hR₂)
    (Functor.whiskerRight φ (tildeTensorFunctor.{u, v} S))
    (by change Epi ((tildeTensorFunctor.{u, v} S).map (ComposableArrows.app' φ 0)); infer_instance)
    (by change IsIso ((tildeTensorFunctor.{u, v} S).map (ComposableArrows.app' φ 1)); exact h₁)
    (by change IsIso ((tildeTensorFunctor.{u, v} S).map (ComposableArrows.app' φ 3)); exact h₃)
    (by change Mono ((tildeTensorFunctor.{u, v} S).map (ComposableArrows.app' φ 4)); infer_instance)

/-- **Unbundled almost five lemma** for linear maps across arbitrary module universes. -/
theorem isAlmostIso_fiveLemma_linearMap
    {M₁ M₂ M₃ M₄ M₅ N₁ N₂ N₃ N₄ N₅ : Type*}
    [AddCommGroup M₁] [_root_.Module V M₁] [AddCommGroup M₂] [_root_.Module V M₂]
    [AddCommGroup M₃] [_root_.Module V M₃] [AddCommGroup M₄] [_root_.Module V M₄]
    [AddCommGroup M₅] [_root_.Module V M₅]
    [AddCommGroup N₁] [_root_.Module V N₁] [AddCommGroup N₂] [_root_.Module V N₂]
    [AddCommGroup N₃] [_root_.Module V N₃] [AddCommGroup N₄] [_root_.Module V N₄]
    [AddCommGroup N₅] [_root_.Module V N₅]
    {f₁ : M₁ →ₗ[V] M₂} {f₂ : M₂ →ₗ[V] M₃} {f₃ : M₃ →ₗ[V] M₄} {f₄ : M₄ →ₗ[V] M₅}
    {g₁ : N₁ →ₗ[V] N₂} {g₂ : N₂ →ₗ[V] N₃} {g₃ : N₃ →ₗ[V] N₄} {g₄ : N₄ →ₗ[V] N₅}
    {i₁ : M₁ →ₗ[V] N₁} {i₂ : M₂ →ₗ[V] N₂} {i₃ : M₃ →ₗ[V] N₃} {i₄ : M₄ →ₗ[V] N₄}
    {i₅ : M₅ →ₗ[V] N₅}
    (hc₁ : g₁.comp i₁ = i₂.comp f₁) (hc₂ : g₂.comp i₂ = i₃.comp f₂)
    (hc₃ : g₃.comp i₃ = i₄.comp f₃) (hc₄ : g₄.comp i₄ = i₅.comp f₄)
    (hf₁ : Function.Exact f₁ f₂) (hf₂ : Function.Exact f₂ f₃) (hf₃ : Function.Exact f₃ f₄)
    (hg₁ : Function.Exact g₁ g₂) (hg₂ : Function.Exact g₂ g₃) (hg₃ : Function.Exact g₃ g₄)
    (hi₁ : S.IsAlmostIso i₁) (hi₂ : S.IsAlmostIso i₂)
    (hi₄ : S.IsAlmostIso i₄) (hi₅ : S.IsAlmostIso i₅) :
    S.IsAlmostIso i₃ := by
  rw [S.isAlmostIso_iff_lTensor_bijective] at hi₁ hi₂ hi₄ hi₅ ⊢
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.lTensor S.tilde) (f₂.lTensor S.tilde) (f₃.lTensor S.tilde) (f₄.lTensor S.tilde)
    (g₁.lTensor S.tilde) (g₂.lTensor S.tilde) (g₃.lTensor S.tilde) (g₄.lTensor S.tilde)
    (i₁.lTensor S.tilde) (i₂.lTensor S.tilde) (i₃.lTensor S.tilde) (i₄.lTensor S.tilde)
    (i₅.lTensor S.tilde)
    (by rw [← LinearMap.lTensor_comp, hc₁, LinearMap.lTensor_comp])
    (by rw [← LinearMap.lTensor_comp, hc₂, LinearMap.lTensor_comp])
    (by rw [← LinearMap.lTensor_comp, hc₃, LinearMap.lTensor_comp])
    (by rw [← LinearMap.lTensor_comp, hc₄, LinearMap.lTensor_comp])
    (_root_.Module.Flat.lTensor_exact S.tilde hf₁)
    (_root_.Module.Flat.lTensor_exact S.tilde hf₂)
    (_root_.Module.Flat.lTensor_exact S.tilde hf₃)
    (_root_.Module.Flat.lTensor_exact S.tilde hg₁)
    (_root_.Module.Flat.lTensor_exact S.tilde hg₂)
    (_root_.Module.Flat.lTensor_exact S.tilde hg₃)
    hi₁.2 hi₂ hi₄ hi₅.1

/-- **Short-exact 2-out-of-3 (left map)**: for a morphism `φ : T₁ ⟶ T₂` of short exact sequences
of `V`-modules, if `φ.τ₂` and `φ.τ₃` are almost isomorphisms over `S`, so is `φ.τ₁`. -/
theorem isAlmostIso_shortExact_left {T₁ T₂ : ShortComplex (ModuleCat.{v} V)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₂ : S.IsAlmostIso φ.τ₂.hom) (h₃ : S.IsAlmostIso φ.τ₃.hom) :
    S.IsAlmostIso φ.τ₁.hom := by
  have h1ex : Function.Exact T₁.f.hom T₁.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₁).mp hT₁.exact
  have h2ex : Function.Exact T₂.f.hom T₂.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₂).mp hT₂.exact
  have h1inj : Function.Injective T₁.f.hom := (ModuleCat.mono_iff_injective T₁.f).mp hT₁.mono_f
  have h2inj : Function.Injective T₂.f.hom := (ModuleCat.mono_iff_injective T₂.f).mp hT₂.mono_f
  have hid0 : S.IsAlmostIso (LinearMap.id : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1}) :=
    S.isAlmostIso_of_bijective Function.bijective_id
  exact isAlmostIso_fiveLemma_linearMap
    (f₁ := (0 : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1})) (f₂ := (0 : PUnit.{v + 1} →ₗ[V] T₁.X₁))
    (f₃ := T₁.f.hom) (f₄ := T₁.g.hom)
    (g₁ := (0 : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1})) (g₂ := (0 : PUnit.{v + 1} →ₗ[V] T₂.X₁))
    (g₃ := T₂.f.hom) (g₄ := T₂.g.hom)
    (i₁ := LinearMap.id) (i₂ := LinearMap.id) (i₃ := φ.τ₁.hom) (i₄ := φ.τ₂.hom) (i₅ := φ.τ₃.hom)
    rfl (by ext ⟨⟩; simp) (congrArg ModuleCat.Hom.hom φ.comm₁₂)
    (congrArg ModuleCat.Hom.hom φ.comm₂₃)
    (fun _ ↦ by simp) (fun _ ↦ by simp [map_eq_zero_iff T₁.f.hom h1inj, eq_comm]) h1ex
    (fun _ ↦ by simp) (fun _ ↦ by simp [map_eq_zero_iff T₂.f.hom h2inj, eq_comm]) h2ex
    hid0 hid0 h₂ h₃

/-- **Short-exact 2-out-of-3 (middle map)**: for a morphism `φ : T₁ ⟶ T₂` of short exact sequences
of `V`-modules, if `φ.τ₁` and `φ.τ₃` are almost isomorphisms over `S`, so is `φ.τ₂`. -/
theorem isAlmostIso_shortExact_middle {T₁ T₂ : ShortComplex (ModuleCat.{v} V)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₁ : S.IsAlmostIso φ.τ₁.hom) (h₃ : S.IsAlmostIso φ.τ₃.hom) :
    S.IsAlmostIso φ.τ₂.hom := by
  have h1ex : Function.Exact T₁.f.hom T₁.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₁).mp hT₁.exact
  have h2ex : Function.Exact T₂.f.hom T₂.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₂).mp hT₂.exact
  have h1inj : Function.Injective T₁.f.hom := (ModuleCat.mono_iff_injective T₁.f).mp hT₁.mono_f
  have h2inj : Function.Injective T₂.f.hom := (ModuleCat.mono_iff_injective T₂.f).mp hT₂.mono_f
  have h1surj : Function.Surjective T₁.g.hom := (ModuleCat.epi_iff_surjective T₁.g).mp hT₁.epi_g
  have h2surj : Function.Surjective T₂.g.hom := (ModuleCat.epi_iff_surjective T₂.g).mp hT₂.epi_g
  have hid0 : S.IsAlmostIso (LinearMap.id : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1}) :=
    S.isAlmostIso_of_bijective Function.bijective_id
  exact isAlmostIso_fiveLemma_linearMap
    (f₁ := (0 : PUnit.{v + 1} →ₗ[V] T₁.X₁)) (f₂ := T₁.f.hom)
    (f₃ := T₁.g.hom) (f₄ := (0 : T₁.X₃ →ₗ[V] PUnit.{v + 1}))
    (g₁ := (0 : PUnit.{v + 1} →ₗ[V] T₂.X₁)) (g₂ := T₂.f.hom)
    (g₃ := T₂.g.hom) (g₄ := (0 : T₂.X₃ →ₗ[V] PUnit.{v + 1}))
    (i₁ := LinearMap.id) (i₂ := φ.τ₁.hom) (i₃ := φ.τ₂.hom) (i₄ := φ.τ₃.hom) (i₅ := LinearMap.id)
    (by ext ⟨⟩; simp) (congrArg ModuleCat.Hom.hom φ.comm₁₂)
    (congrArg ModuleCat.Hom.hom φ.comm₂₃) (by ext)
    (fun _ ↦ by simp [map_eq_zero_iff T₁.f.hom h1inj, eq_comm]) h1ex (fun x ↦ by simp [h1surj x])
    (fun _ ↦ by simp [map_eq_zero_iff T₂.f.hom h2inj, eq_comm]) h2ex (fun x ↦ by simp [h2surj x])
    hid0 h₁ h₃ hid0

/-- **Short-exact 2-out-of-3 (right map)**: for a morphism `φ : T₁ ⟶ T₂` of short exact sequences
of `V`-modules, if `φ.τ₁` and `φ.τ₂` are almost isomorphisms over `S`, so is `φ.τ₃`. -/
theorem isAlmostIso_shortExact_right {T₁ T₂ : ShortComplex (ModuleCat.{v} V)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₁ : S.IsAlmostIso φ.τ₁.hom) (h₂ : S.IsAlmostIso φ.τ₂.hom) :
    S.IsAlmostIso φ.τ₃.hom := by
  have h1ex : Function.Exact T₁.f.hom T₁.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₁).mp hT₁.exact
  have h2ex : Function.Exact T₂.f.hom T₂.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T₂).mp hT₂.exact
  have h1surj : Function.Surjective T₁.g.hom := (ModuleCat.epi_iff_surjective T₁.g).mp hT₁.epi_g
  have h2surj : Function.Surjective T₂.g.hom := (ModuleCat.epi_iff_surjective T₂.g).mp hT₂.epi_g
  have hid0 : S.IsAlmostIso (LinearMap.id : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1}) :=
    S.isAlmostIso_of_bijective Function.bijective_id
  exact isAlmostIso_fiveLemma_linearMap
    (f₁ := T₁.f.hom) (f₂ := T₁.g.hom)
    (f₃ := (0 : T₁.X₃ →ₗ[V] PUnit.{v + 1})) (f₄ := (0 : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1}))
    (g₁ := T₂.f.hom) (g₂ := T₂.g.hom)
    (g₃ := (0 : T₂.X₃ →ₗ[V] PUnit.{v + 1})) (g₄ := (0 : PUnit.{v + 1} →ₗ[V] PUnit.{v + 1}))
    (i₁ := φ.τ₁.hom) (i₂ := φ.τ₂.hom) (i₃ := φ.τ₃.hom) (i₄ := LinearMap.id) (i₅ := LinearMap.id)
    (congrArg ModuleCat.Hom.hom φ.comm₁₂) (congrArg ModuleCat.Hom.hom φ.comm₂₃)
    (by ext) rfl
    h1ex (fun x ↦ by simp [h1surj x]) (fun _ ↦ by simp)
    h2ex (fun x ↦ by simp [h2surj x]) (fun _ ↦ by simp)
    h₁ h₂ hid0 hid0

end AlmostExactAndFiveLemma

/-! ### Almost quasi-isomorphisms of cochain complexes -/

section AlmostQuasiIso

variable {V : Type u} [CommRing V] (S : BasicSetup V)

/-- A morphism `f : K ⟶ L` of cochain complexes of `V`-modules is an *almost quasi-isomorphism*
over `S = (V, m)` if `HomologicalComplex.homologyMap f n` is an almost isomorphism over `S` in
every degree `n : ℤ`. -/
@[expose]
def IsAlmostQuasiIso {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) : Prop :=
  ∀ n : ℤ, S.IsAlmostIso (HomologicalComplex.homologyMap f n).hom

variable {S}

/-- Definitional unfolding of `BasicSetup.IsAlmostQuasiIso`. -/
theorem isAlmostQuasiIso_def {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    S.IsAlmostQuasiIso f ↔ ∀ n : ℤ, S.IsAlmostIso (HomologicalComplex.homologyMap f n).hom :=
  Iff.rfl

/-- A morphism of cochain complexes of `V`-modules is an almost quasi-isomorphism over `S` if and
only if it induces an almost isomorphism on cohomology in every degree `n : ℤ`. -/
@[simp, grind =]
theorem isAlmostQuasiIso_iff {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    S.IsAlmostQuasiIso f ↔ ∀ n : ℤ, S.IsAlmostIso (HomologicalComplex.homologyMap f n).hom :=
  Iff.rfl

private theorem isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor
    {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    S.IsAlmostQuasiIso f ↔
      QuasiIso (((tildeTensorFunctor.{u, v} S).mapHomologicalComplex (ComplexShape.up ℤ)).map
        f) := by
  rw [isAlmostQuasiIso_iff, quasiIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [S.isAlmostIso_iff_isIso_tildeTensorFunctor, quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff
    ((tildeTensorFunctor.{u, v} S).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.up ℤ) n) f).symm

/-- The identity morphism on any cochain complex of `V`-modules is an almost quasi-isomorphism. -/
theorem isAlmostQuasiIso_id (K : CochainComplex (ModuleCat.{v} V) ℤ) :
    S.IsAlmostQuasiIso (𝟙 K) := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor, CategoryTheory.Functor.map_id]
  infer_instance

/-- Every isomorphism of cochain complexes of `V`-modules is an almost quasi-isomorphism. -/
theorem isAlmostQuasiIso_of_isIso {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L)
    [IsIso f] : S.IsAlmostQuasiIso f := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  infer_instance

/-- Every quasi-isomorphism of cochain complexes of `V`-modules is an almost quasi-isomorphism. -/
theorem isAlmostQuasiIso_of_quasiIso {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L)
    [QuasiIso f] : S.IsAlmostQuasiIso f := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  infer_instance

/-- Almost quasi-isomorphisms are closed under composition. -/
theorem IsAlmostQuasiIso.comp {K L M : CochainComplex (ModuleCat.{v} V) ℤ}
    {f : K ⟶ L} {g : L ⟶ M} (hf : S.IsAlmostQuasiIso f) (hg : S.IsAlmostQuasiIso g) :
    S.IsAlmostQuasiIso (f ≫ g) := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at hf hg ⊢
  rw [CategoryTheory.Functor.map_comp]
  exact quasiIso_comp _ _

/-- **2-out-of-3 on the left**: if `f` is an almost quasi-isomorphism, then `f ≫ g` is an almost
quasi-isomorphism if and only if `g` is. -/
theorem isAlmostQuasiIso_comp_left_iff {K L M : CochainComplex (ModuleCat.{v} V) ℤ}
    {f : K ⟶ L} (g : L ⟶ M) (hf : S.IsAlmostQuasiIso f) :
    S.IsAlmostQuasiIso (f ≫ g) ↔ S.IsAlmostQuasiIso g := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at hf ⊢
  rw [CategoryTheory.Functor.map_comp, isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  exact quasiIso_iff_comp_left _ _

/-- **2-out-of-3 on the right**: if `g` is an almost quasi-isomorphism, then `f ≫ g` is an almost
quasi-isomorphism if and only if `f` is. -/
theorem isAlmostQuasiIso_comp_right_iff {K L M : CochainComplex (ModuleCat.{v} V) ℤ}
    (f : K ⟶ L) {g : L ⟶ M} (hg : S.IsAlmostQuasiIso g) :
    S.IsAlmostQuasiIso (f ≫ g) ↔ S.IsAlmostQuasiIso f := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at hg ⊢
  rw [CategoryTheory.Functor.map_comp, isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  exact quasiIso_iff_comp_right _ _

/-- Almost quasi-isomorphisms are invariant under arrow isomorphisms. -/
theorem isAlmostQuasiIso_iff_of_arrow_mk_iso {K L K' L' : CochainComplex (ModuleCat.{v} V) ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (e : Arrow.mk f ≅ Arrow.mk g) :
    S.IsAlmostQuasiIso f ↔ S.IsAlmostQuasiIso g := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor,
    isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  exact quasiIso_iff_of_arrow_mk_iso _ _
    (((tildeTensorFunctor.{u, v} S).mapHomologicalComplex _).mapArrow.mapIso e)

/-- Over the classical setup `(V, V)`, almost quasi-isomorphisms coincide with
quasi-isomorphisms. -/
@[grind =]
theorem isAlmostQuasiIso_classical_iff {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    (classical V).IsAlmostQuasiIso f ↔ QuasiIso f := by
  rw [isAlmostQuasiIso_iff, quasiIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [isAlmostIso_classical_iff, quasiIsoAt_iff_isIso_homologyMap,
    ConcreteCategory.isIso_iff_bijective]

/-- Over the zero setup `(V, 0)`, every morphism of cochain complexes is an almost
quasi-isomorphism. -/
theorem isAlmostQuasiIso_zero {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    (zero V).IsAlmostQuasiIso f :=
  fun _ ↦ isAlmostIso_zero _

/-- In universe `u`, `f : K ⟶ L` is an almost quasi-isomorphism over `S` if and only if its
almostification in `CochainComplex (TauCeti.Almost.Module S) ℤ` is a quasi-isomorphism. -/
theorem isAlmostQuasiIso_iff_quasiIso_toAlmost {K L : CochainComplex (ModuleCat.{u} V) ℤ}
    (f : K ⟶ L) :
    S.IsAlmostQuasiIso f ↔
      QuasiIso (((Almost.Module.toAlmost S).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  rw [isAlmostQuasiIso_iff, quasiIso_iff]
  refine forall_congr' fun n ↦ ?_
  rw [← Almost.Module.isIso_toAlmost_map_iff, quasiIsoAt_iff_isIso_homologyMap]
  exact (NatIso.isIso_map_iff
    ((Almost.Module.toAlmost S).mapHomologicalComplexCompHomologyFunctorIso
      (ComplexShape.up ℤ) n) f).symm

/-- **Mapping-cone characterization of almost quasi-isomorphisms**: a morphism `f : K ⟶ L` of
cochain complexes of `V`-modules is an almost quasi-isomorphism over `S` if and only if the
cohomology of `CochainComplex.mappingCone f` is almost zero in every degree. -/
theorem isAlmostQuasiIso_iff_isAlmostZero_mappingCone
    {K L : CochainComplex (ModuleCat.{v} V) ℤ} (f : K ⟶ L) :
    S.IsAlmostQuasiIso f ↔
      ∀ n : ℤ, S.IsAlmostZero ((CochainComplex.mappingCone f).homology n) := by
  let F := tildeTensorFunctor.{u, v} S
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor]
  have hcone : QuasiIso Ff ↔ ∀ n : ℤ, IsZero ((CochainComplex.mappingCone Ff).homology n) := by
    rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff,
      HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic,
      dsimp% (HomotopyCategory.subcategoryAcyclic _).trW_iff_of_distinguished
        (CochainComplex.mappingCone.triangleh Ff)
        (HomotopyCategory.mappingCone_triangleh_distinguished Ff),
      HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_exactAt]
    exact forall_congr' fun n ↦ HomologicalComplex.exactAt_iff_isZero_homology _ n
  rw [hcone]
  refine forall_congr' fun n ↦ ?_
  rw [S.isAlmostZero_iff_isZero_tildeTensorFunctor]
  let e₁ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (CochainComplex.mappingCone f) ≅
      CochainComplex.mappingCone Ff := CochainComplex.mappingCone.mapHomologicalComplexIso f F
  let e₂ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (CochainComplex.mappingCone f)).homology n ≅
      F.obj ((CochainComplex.mappingCone f).homology n) :=
    (F.mapHomologicalComplexCompHomologyFunctorIso (ComplexShape.up ℤ) n).app
      (CochainComplex.mappingCone f)
  exact ((HomologicalComplex.homologyFunctor _ _ n).mapIso e₁.symm ≪≫ e₂).isZero_iff

/-- **Short-exact 2-out-of-3 for complexes (left map)**: given a morphism `φ : T₁ ⟶ T₂` of short
exact sequences of cochain complexes of `V`-modules, if `φ.τ₂` and `φ.τ₃` are almost
quasi-isomorphisms over `S`, so is `φ.τ₁`. -/
theorem isAlmostQuasiIso_of_shortExact_left
    {T₁ T₂ : ShortComplex (CochainComplex (ModuleCat.{v} V) ℤ)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₂ : S.IsAlmostQuasiIso φ.τ₂) (h₃ : S.IsAlmostQuasiIso φ.τ₃) :
    S.IsAlmostQuasiIso φ.τ₁ := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at h₂ h₃ ⊢
  exact HomologicalComplex.HomologySequence.quasiIso_τ₁
    (((tildeTensorFunctor.{u, v} S).mapHomologicalComplex _).mapShortComplex.map φ)
    (S.shortExact_map_tildeTensorFunctor_complex hT₁)
    (S.shortExact_map_tildeTensorFunctor_complex hT₂) h₂ h₃

/-- **Short-exact 2-out-of-3 for complexes (middle map)**: given a morphism `φ : T₁ ⟶ T₂` of short
exact sequences of cochain complexes of `V`-modules, if `φ.τ₁` and `φ.τ₃` are almost
quasi-isomorphisms over `S`, so is `φ.τ₂`. -/
theorem isAlmostQuasiIso_of_shortExact_middle
    {T₁ T₂ : ShortComplex (CochainComplex (ModuleCat.{v} V) ℤ)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₁ : S.IsAlmostQuasiIso φ.τ₁) (h₃ : S.IsAlmostQuasiIso φ.τ₃) :
    S.IsAlmostQuasiIso φ.τ₂ := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at h₁ h₃ ⊢
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂
    (((tildeTensorFunctor.{u, v} S).mapHomologicalComplex _).mapShortComplex.map φ)
    (S.shortExact_map_tildeTensorFunctor_complex hT₁)
    (S.shortExact_map_tildeTensorFunctor_complex hT₂) h₁ h₃

/-- **Short-exact 2-out-of-3 for complexes (right map)**: given a morphism `φ : T₁ ⟶ T₂` of short
exact sequences of cochain complexes of `V`-modules, if `φ.τ₁` and `φ.τ₂` are almost
quasi-isomorphisms over `S`, so is `φ.τ₃`. -/
theorem isAlmostQuasiIso_of_shortExact_right
    {T₁ T₂ : ShortComplex (CochainComplex (ModuleCat.{v} V) ℤ)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (h₁ : S.IsAlmostQuasiIso φ.τ₁) (h₂ : S.IsAlmostQuasiIso φ.τ₂) :
    S.IsAlmostQuasiIso φ.τ₃ := by
  rw [isAlmostQuasiIso_iff_quasiIso_map_tildeTensorFunctor] at h₁ h₂ ⊢
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃
    (((tildeTensorFunctor.{u, v} S).mapHomologicalComplex _).mapShortComplex.map φ)
    (S.shortExact_map_tildeTensorFunctor_complex hT₁)
    (S.shortExact_map_tildeTensorFunctor_complex hT₂) h₁ h₂

end AlmostQuasiIso

/-! ### Filtered colimits and torsion-tower induction -/

section FilteredColimitsAndTowerInduction

variable {V : Type u} [CommRing V] {S : BasicSetup V}

/-- Any colimit of almost zero `V`-modules (in particular, any filtered colimit) is almost zero. -/
theorem isAlmostZero_of_isColimit {J : Type w} [Category.{w'} J]
    {F : J ⥤ ModuleCat.{v} V} {c : Cocone F} (hc : IsColimit c)
    (hF : ∀ j, S.IsAlmostZero (F.obj j)) : S.IsAlmostZero c.pt := by
  refine isAlmostZero_iff.mpr fun ε hε x ↦ ?_
  have hzero : (ε • 𝟙 c.pt : c.pt ⟶ c.pt) = 0 := hc.hom_ext fun j ↦ by
    rw [Linear.comp_smul, Category.comp_id, Limits.comp_zero]
    ext y
    change ε • (c.ι.app j y) = 0
    rw [← map_smul, (hF j).smul_eq_zero hε y, map_zero]
  exact congrArg (fun f : c.pt ⟶ c.pt ↦ f x) hzero

/-- A colimit `colimit F` of almost zero `V`-modules (in particular, over any filtered category `J`)
is almost zero over `S`. -/
theorem isAlmostZero_colimit {J : Type w} [Category.{w'} J]
    (F : J ⥤ ModuleCat.{v} V) [HasColimit F]
    (hF : ∀ j, S.IsAlmostZero (F.obj j)) :
    S.IsAlmostZero (colimit F : ModuleCat.{v} V) :=
  isAlmostZero_of_isColimit (colimit.isColimit F) hF

/-- A morphism induced between filtered colimit cocones of `V`-modules by a natural transformation
whose components are almost isomorphisms is an almost isomorphism. -/
theorem isAlmostIso_of_isColimit {J : Type w} [Category.{w'} J] [IsFiltered J]
    {F G : J ⥤ ModuleCat.{v} V}
    [PreservesColimit F (forget (ModuleCat.{v} V))]
    [PreservesColimit G (forget (ModuleCat.{v} V))]
    {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t)
    (α : F ⟶ G) (hα : ∀ j, S.IsAlmostIso (α.app j).hom)
    (ψ : s.pt ⟶ t.pt) (hψ : ∀ j, s.ι.app j ≫ ψ = α.app j ≫ t.ι.app j) :
    S.IsAlmostIso ψ.hom := by
  rw [isAlmostIso_iff]
  refine ⟨isAlmostZero_iff.mpr fun ε hε ⟨x, hx⟩ ↦ Subtype.ext ?_,
    isAlmostZero_iff.mpr fun ε hε y ↦ ?_⟩
  · obtain ⟨j, x₀, rfl⟩ := Concrete.isColimit_exists_rep F hs x
    have hgx : t.ι.app j (α.app j x₀) = t.ι.app j 0 := by
      have h1 : ψ (s.ι.app j x₀) = t.ι.app j (α.app j x₀) := by
        simpa [ConcreteCategory.comp_apply] using
          congrArg (fun f : F.obj j ⟶ t.pt ↦ f x₀) (hψ j)
      rw [← h1, map_zero]
      exact hx
    obtain ⟨k, u, _, huv⟩ := Concrete.isColimit_exists_of_rep_eq G ht _ _ hgx
    rw [map_zero] at huv
    have hker : F.map u x₀ ∈ LinearMap.ker (α.app k).hom := by
      rw [LinearMap.mem_ker]
      have hnat := congrArg (fun f : F.obj j ⟶ G.obj k ↦ f x₀) (α.naturality u)
      simp only [ConcreteCategory.comp_apply, huv] at hnat
      exact hnat
    have hkill : ε • F.map u x₀ = 0 :=
      congrArg Subtype.val ((isAlmostIso_iff.mp (hα k)).1.smul_eq_zero hε ⟨_, hker⟩)
    change ε • s.ι.app j x₀ = 0
    have hstep : s.ι.app j x₀ = s.ι.app k (F.map u x₀) := by
      have hw := congrArg (fun f : F.obj j ⟶ s.pt ↦ f x₀) (s.w u)
      simp only [ConcreteCategory.comp_apply] at hw
      exact hw.symm
    rw [hstep, ← map_smul, hkill, map_zero]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨j, y₀, rfl⟩ := Concrete.isColimit_exists_rep G ht y
    have hq : ε • Submodule.Quotient.mk (p := LinearMap.range (α.app j).hom) y₀ = 0 :=
      (isAlmostIso_iff.mp (hα j)).2.smul_eq_zero hε _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨x₀, hx₀⟩ := hq
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨s.ι.app j x₀, ?_⟩
    have h1 : ψ (s.ι.app j x₀) = t.ι.app j (α.app j x₀) := by
      simpa [ConcreteCategory.comp_apply] using
        congrArg (fun f : F.obj j ⟶ t.pt ↦ f x₀) (hψ j)
    change ψ (s.ι.app j x₀) = ε • t.ι.app j y₀
    rw [h1, hx₀, map_smul]

private theorem preservesColimitsOfShape_forget_moduleCat
    (J : Type w) [Category.{w'} J] [IsFiltered J]
    [UnivLE.{w', v}] [UnivLE.{w, v}] :
    PreservesColimitsOfShape J (forget (ModuleCat.{v} V)) := by
  have : HasFilteredColimitsOfSize.{w', w} AddCommGrpCat.{v} :=
    Ab.hasFilteredColimitsOfSize.{w', w, v}
  have : HasColimitsOfShape J AddCommGrpCat.{v} :=
    HasFilteredColimitsOfSize.HasColimitsOfShape J
  have : PreservesFilteredColimitsOfSize.{w', w} (forget AddCommGrpCat.{v}) :=
    preservesFilteredColimitsOfSize_of_univLE.{v, v, w', w} (forget AddCommGrpCat.{v})
  exact Limits.comp_preservesColimitsOfShape (forget₂ (ModuleCat.{v} V) AddCommGrpCat.{v})
    (forget AddCommGrpCat.{v})

private theorem hasExactColimitsOfShape_moduleCat
    (J : Type w) [Category.{w'} J] [IsFiltered J]
    [UnivLE.{w', v}] [UnivLE.{w, v}] :
    HasExactColimitsOfShape J (ModuleCat.{v} V) := by
  have : HasFilteredColimitsOfSize.{w', w} AddCommGrpCat.{v} :=
    Ab.hasFilteredColimitsOfSize.{w', w, v}
  have : AB5OfSize.{w', w} AddCommGrpCat.{v} := Ab.ab5OfSize.{w', w, v}
  have : HasColimitsOfShape J AddCommGrpCat.{v} :=
    HasFilteredColimitsOfSize.HasColimitsOfShape J
  have : HasExactColimitsOfShape J AddCommGrpCat.{v} := AB5OfSize.ofShape J
  exact HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{v} V) AddCommGrpCat.{v})

/-- **Filtered colimit preservation of almost isomorphisms**: for a filtered category `J` and a
natural transformation `α : F ⟶ G` of `J`-diagrams of `V`-modules whose components are almost
isomorphisms over `S`, the induced map `colimMap α` is an almost isomorphism over `S`. -/
theorem isAlmostIso_colimitMap {J : Type w} [Category.{w'} J] [IsFiltered J]
    [UnivLE.{w', v}] [UnivLE.{w, v}] {F G : J ⥤ ModuleCat.{v} V}
    [HasColimit F] [HasColimit G] (α : F ⟶ G)
    (hα : ∀ j, S.IsAlmostIso (α.app j).hom) : S.IsAlmostIso (colimMap α).hom := by
  have : PreservesColimitsOfShape J (forget (ModuleCat.{v} V)) :=
    preservesColimitsOfShape_forget_moduleCat (V := V) J
  exact isAlmostIso_of_isColimit (colimit.isColimit F) (colimit.isColimit G) α hα
    (colimMap α) fun j ↦ ι_colimMap α j

/-- A morphism induced between filtered colimit cocones of cochain complexes of `V`-modules by a
natural transformation whose components are almost quasi-isomorphisms is an almost
quasi-isomorphism. -/
theorem isAlmostQuasiIso_of_isColimit {J : Type w} [Category.{w'} J] [IsFiltered J]
    [UnivLE.{w', v}] [UnivLE.{w, v}]
    {F G : J ⥤ CochainComplex (ModuleCat.{v} V) ℤ}
    {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t)
    (α : F ⟶ G) (hα : ∀ j, S.IsAlmostQuasiIso (α.app j))
    (ψ : s.pt ⟶ t.pt) (hψ : ∀ j, s.ι.app j ≫ ψ = α.app j ≫ t.ι.app j) :
    S.IsAlmostQuasiIso ψ := by
  have : HasFilteredColimitsOfSize.{w', w} AddCommGrpCat.{v} :=
    Ab.hasFilteredColimitsOfSize.{w', w, v}
  have : HasColimitsOfShape J AddCommGrpCat.{v} :=
    HasFilteredColimitsOfSize.HasColimitsOfShape J
  have : HasColimitsOfShape J (ModuleCat.{v} V) := inferInstance
  have : HasExactColimitsOfShape J (ModuleCat.{v} V) :=
    hasExactColimitsOfShape_moduleCat (V := V) J
  have : PreservesColimitsOfShape J (forget (ModuleCat.{v} V)) :=
    preservesColimitsOfShape_forget_moduleCat (V := V) J
  intro n
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{v} V) (ComplexShape.up ℤ) n
  have : PreservesColimitsOfShape J H :=
    TauCeti.homologicalComplexHomologyFunctor_preservesColimitsOfShape (ComplexShape.up ℤ) n
  exact isAlmostIso_of_isColimit
    (isColimitOfPreserves H hs) (isColimitOfPreserves H ht)
    (Functor.whiskerRight α H) (fun j ↦ hα j n) (H.map ψ) fun j ↦ by
      change H.map (s.ι.app j) ≫ H.map ψ = H.map (α.app j) ≫ H.map (t.ι.app j)
      rw [← H.map_comp, ← H.map_comp, hψ j]

/-- **Filtered colimit preservation of almost quasi-isomorphisms**: for a filtered category `J` and
a natural transformation `α : F ⟶ G` of `J`-diagrams of cochain complexes of `V`-modules whose
components are almost quasi-isomorphisms over `S`, `colimMap α` is an almost quasi-isomorphism. -/
theorem isAlmostQuasiIso_colimitMap {J : Type w} [Category.{w'} J] [IsFiltered J]
    [UnivLE.{w', v}] [UnivLE.{w, v}]
    {F G : J ⥤ CochainComplex (ModuleCat.{v} V) ℤ} [HasColimit F] [HasColimit G]
    (α : F ⟶ G) (hα : ∀ j, S.IsAlmostQuasiIso (α.app j)) :
    S.IsAlmostQuasiIso (colimMap α) :=
  isAlmostQuasiIso_of_isColimit (colimit.isColimit F) (colimit.isColimit G) α hα
    (colimMap α) fun j ↦ ι_colimMap α j

/-- **Graded torsion-tower induction for `V`-modules**: given towers `A n`, `B n` (`n : ℕ`) with
morphisms `f n : A n ⟶ B n` fitting into compatible short exact sequences
`0 ⟶ A n ⟶ A (n + 1) ⟶ A 1 ⟶ 0` and `0 ⟶ B n ⟶ B (n + 1) ⟶ B 1 ⟶ 0` for all `n ≥ 1`, if `f 1`
is an almost isomorphism over `S`, then `f n` is an almost isomorphism for every `n ≥ 1`. -/
theorem isAlmostIso_graded_tower_induction
    {A B : ℕ → ModuleCat.{v} V} (f : ∀ n, A n ⟶ B n)
    (iA : ∀ n, A n ⟶ A (n + 1)) (pA : ∀ n, A (n + 1) ⟶ A 1)
    (hA₀ : ∀ n, 1 ≤ n → iA n ≫ pA n = 0)
    (hA : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iA n) (pA n) (hA₀ n hn)).ShortExact)
    (iB : ∀ n, B n ⟶ B (n + 1)) (pB : ∀ n, B (n + 1) ⟶ B 1)
    (hB₀ : ∀ n, 1 ≤ n → iB n ≫ pB n = 0)
    (hB : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iB n) (pB n) (hB₀ n hn)).ShortExact)
    (hcomm₁ : ∀ n, 1 ≤ n → iA n ≫ f (n + 1) = f n ≫ iB n)
    (hcomm₂ : ∀ n, 1 ≤ n → pA n ≫ f 1 = f (n + 1) ≫ pB n)
    (hf₁ : S.IsAlmostIso (f 1).hom) :
    ∀ n, 1 ≤ n → S.IsAlmostIso (f n).hom := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ k ih =>
    cases k with
    | zero => exact hf₁
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      let φ : ShortComplex.mk (iA (m + 1)) (pA (m + 1)) (hA₀ (m + 1) hm) ⟶
          ShortComplex.mk (iB (m + 1)) (pB (m + 1)) (hB₀ (m + 1) hm) :=
        { τ₁ := f (m + 1)
          τ₂ := f (m + 2)
          τ₃ := f 1
          comm₁₂ := (hcomm₁ (m + 1) hm).symm
          comm₂₃ := (hcomm₂ (m + 1) hm).symm }
      exact isAlmostIso_shortExact_middle (hA (m + 1) hm) (hB (m + 1) hm) φ (ih hm) hf₁

/-- **Graded torsion-tower induction for cochain complexes**: given towers `K n`, `L n` (`n : ℕ`) of
cochain complexes of `V`-modules with morphisms `f n : K n ⟶ L n` fitting into compatible short
exact sequences `0 ⟶ K n ⟶ K (n + 1) ⟶ K 1 ⟶ 0` and `0 ⟶ L n ⟶ L (n + 1) ⟶ L 1 ⟶ 0` for all
`n ≥ 1`, if `f 1` is an almost quasi-isomorphism over `S`, then `f n` is an almost
quasi-isomorphism for every `n ≥ 1`. -/
theorem isAlmostQuasiIso_complex_tower_induction
    {K L : ℕ → CochainComplex (ModuleCat.{v} V) ℤ} (f : ∀ n, K n ⟶ L n)
    (iK : ∀ n, K n ⟶ K (n + 1)) (pK : ∀ n, K (n + 1) ⟶ K 1)
    (hK₀ : ∀ n, 1 ≤ n → iK n ≫ pK n = 0)
    (hK : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iK n) (pK n) (hK₀ n hn)).ShortExact)
    (iL : ∀ n, L n ⟶ L (n + 1)) (pL : ∀ n, L (n + 1) ⟶ L 1)
    (hL₀ : ∀ n, 1 ≤ n → iL n ≫ pL n = 0)
    (hL : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iL n) (pL n) (hL₀ n hn)).ShortExact)
    (hcomm₁ : ∀ n, 1 ≤ n → iK n ≫ f (n + 1) = f n ≫ iL n)
    (hcomm₂ : ∀ n, 1 ≤ n → pK n ≫ f 1 = f (n + 1) ≫ pL n)
    (hf₁ : S.IsAlmostQuasiIso (f 1)) :
    ∀ n, 1 ≤ n → S.IsAlmostQuasiIso (f n) := by
  intro n hn
  induction n with
  | zero => exact absurd hn (by omega)
  | succ k ih =>
    cases k with
    | zero => exact hf₁
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      let φ : ShortComplex.mk (iK (m + 1)) (pK (m + 1)) (hK₀ (m + 1) hm) ⟶
          ShortComplex.mk (iL (m + 1)) (pL (m + 1)) (hL₀ (m + 1) hm) :=
        { τ₁ := f (m + 1)
          τ₂ := f (m + 2)
          τ₃ := f 1
          comm₁₂ := (hcomm₁ (m + 1) hm).symm
          comm₂₃ := (hcomm₂ (m + 1) hm).symm }
      exact isAlmostQuasiIso_of_shortExact_middle (hK (m + 1) hm) (hL (m + 1) hm) φ (ih hm) hf₁

private def natSuccFunctor : ℕ ⥤ ℕ :=
  Monotone.functor (show Monotone Nat.succ from fun _ _ ↦ Nat.succ_le_succ)

private def natPredFunctor : ℕ ⥤ ℕ :=
  Monotone.functor (show Monotone Nat.pred from fun _ _ ↦ Nat.pred_le_pred)

private def natPredSuccAdj : natPredFunctor ⊣ natSuccFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun h ↦ homOfLE (Nat.le_succ_of_pred_le (leOfHom h))
          invFun := fun h ↦ homOfLE (Nat.pred_le_iff.mpr (leOfHom h))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } }

private instance : natSuccFunctor.Final :=
  Functor.final_of_adjunction natPredSuccAdj

/-- **Rational-plus-torsion-tower almost quasi-isomorphism engine**: given a morphism
`φ : T₁ ⟶ T₂` of short exact sequences `0 ⟶ K⁺ ⟶ K ⟶ K_q ⟶ 0` and `0 ⟶ L⁺ ⟶ L ⟶ L_q ⟶ 0` of
cochain complexes of `V`-modules, suppose:
1. the middle (rational) map `φ.τ₂ : K ⟶ L` is an almost quasi-isomorphism over `S`;
2. `K_q` and `L_q` are presented as colimits of `ℕ`-indexed torsion towers `F, G` compatibly with
   `α : F ⟶ G` and `φ.τ₃` for all `n ≥ 1`;
3. `F` and `G` fit into compatible short exact sequences `0 ⟶ F n ⟶ F (n + 1) ⟶ F 1 ⟶ 0` and
   `0 ⟶ G n ⟶ G (n + 1) ⟶ G 1 ⟶ 0` for all `n ≥ 1`;
4. the base step `α.app 1 : F 1 ⟶ G 1` is an almost quasi-isomorphism over `S`.
Then `φ.τ₁ : K⁺ ⟶ L⁺` is an almost quasi-isomorphism over `S`. -/
theorem isAlmostQuasiIso_of_rational_and_torsionTower
    {T₁ T₂ : ShortComplex (CochainComplex (ModuleCat.{v} V) ℤ)}
    (hT₁ : T₁.ShortExact) (hT₂ : T₂.ShortExact) (φ : T₁ ⟶ T₂)
    (hmid : S.IsAlmostQuasiIso φ.τ₂)
    {F G : ℕ ⥤ CochainComplex (ModuleCat.{v} V) ℤ} (α : F ⟶ G)
    {s : Cocone F} {t : Cocone G} (hs : IsColimit s) (ht : IsColimit t)
    (eF : s.pt ≅ T₁.X₃) (eG : t.pt ≅ T₂.X₃)
    (hcompat : ∀ n, 1 ≤ n → s.ι.app n ≫ eF.hom ≫ φ.τ₃ = α.app n ≫ t.ι.app n ≫ eG.hom)
    (iF : ∀ n, F.obj n ⟶ F.obj (n + 1)) (pF : ∀ n, F.obj (n + 1) ⟶ F.obj 1)
    (hF₀ : ∀ n, 1 ≤ n → iF n ≫ pF n = 0)
    (hF : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iF n) (pF n) (hF₀ n hn)).ShortExact)
    (iG : ∀ n, G.obj n ⟶ G.obj (n + 1)) (pG : ∀ n, G.obj (n + 1) ⟶ G.obj 1)
    (hG₀ : ∀ n, 1 ≤ n → iG n ≫ pG n = 0)
    (hG : ∀ n (hn : 1 ≤ n), (ShortComplex.mk (iG n) (pG n) (hG₀ n hn)).ShortExact)
    (hcomm₁ : ∀ n, 1 ≤ n → iF n ≫ α.app (n + 1) = α.app n ≫ iG n)
    (hcomm₂ : ∀ n, 1 ≤ n → pF n ≫ α.app 1 = α.app (n + 1) ≫ pG n)
    (hα₁ : S.IsAlmostQuasiIso (α.app 1)) :
    S.IsAlmostQuasiIso φ.τ₁ := by
  have hall : ∀ n, 1 ≤ n → S.IsAlmostQuasiIso (α.app n) :=
    isAlmostQuasiIso_complex_tower_induction (fun n ↦ α.app n) iF pF hF₀ hF iG pG hG₀ hG
      hcomm₁ hcomm₂ hα₁
  let hs' : IsColimit (s.whisker natSuccFunctor) :=
    (Functor.Final.isColimitWhiskerEquiv natSuccFunctor s).symm hs
  let ht' : IsColimit (t.whisker natSuccFunctor) :=
    (Functor.Final.isColimitWhiskerEquiv natSuccFunctor t).symm ht
  have hcolim : S.IsAlmostQuasiIso (eF.hom ≫ φ.τ₃ ≫ eG.inv) :=
    isAlmostQuasiIso_of_isColimit hs' ht' (Functor.whiskerLeft natSuccFunctor α)
      (fun n ↦ hall (n + 1) (Nat.succ_le_succ (Nat.zero_le n)))
      (eF.hom ≫ φ.τ₃ ≫ eG.inv) fun n ↦ by
        change s.ι.app (n + 1) ≫ eF.hom ≫ φ.τ₃ ≫ eG.inv =
          α.app (n + 1) ≫ t.ι.app (n + 1)
        calc
          s.ι.app (n + 1) ≫ eF.hom ≫ φ.τ₃ ≫ eG.inv
              = (s.ι.app (n + 1) ≫ eF.hom ≫ φ.τ₃) ≫ eG.inv := by simp only [Category.assoc]
          _ = (α.app (n + 1) ≫ t.ι.app (n + 1) ≫ eG.hom) ≫ eG.inv := by
              rw [hcompat (n + 1) (Nat.succ_le_succ (Nat.zero_le n))]
          _ = α.app (n + 1) ≫ t.ι.app (n + 1) := by
              simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hright : S.IsAlmostQuasiIso φ.τ₃ := by
    have h1 : S.IsAlmostQuasiIso (φ.τ₃ ≫ eG.inv) :=
      (isAlmostQuasiIso_comp_left_iff (f := eF.hom) (φ.τ₃ ≫ eG.inv)
        (isAlmostQuasiIso_of_isIso eF.hom)).mp hcolim
    exact (isAlmostQuasiIso_comp_right_iff φ.τ₃ (isAlmostQuasiIso_of_isIso eG.inv)).mp h1
  exact isAlmostQuasiIso_of_shortExact_left hT₁ hT₂ φ hmid hright

end FilteredColimitsAndTowerInduction

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- A morphism `f : M ⟶ N` of `V`-modules induces an almost quasi-isomorphism on single-degree
complexes in degree `d` if and only if `f` is an almost isomorphism over `S`. -/
theorem isAlmostQuasiIso_single_map_iff {V : Type u} [CommRing V] {S : BasicSetup V}
    {M N : ModuleCat.{v} V} (d : ℤ) (f : M ⟶ N) :
    S.IsAlmostQuasiIso
        ((HomologicalComplex.single (ModuleCat.{v} V) (ComplexShape.up ℤ) d).map f) ↔
      S.IsAlmostIso f.hom := by
  let e₁ := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d M
  let e₂ := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) d N
  have hnat : HomologicalComplex.homologyMap
        ((HomologicalComplex.single (ModuleCat.{v} V) (ComplexShape.up ℤ) d).map f) d ≫ e₂.hom =
      e₁.hom ≫ f :=
    HomologicalComplex.singleObjHomologySelfIso_hom_naturality (ComplexShape.up ℤ) d f
  refine ⟨fun h ↦ ?_, fun hf n ↦ ?_⟩
  · have hd := h d
    rw [S.isAlmostIso_iff_isIso_tildeTensorFunctor] at hd ⊢
    have hcomp : f = e₁.inv ≫ HomologicalComplex.homologyMap
        ((HomologicalComplex.single (ModuleCat.{v} V) (ComplexShape.up ℤ) d).map f) d ≫ e₂.hom := by
      rw [hnat, ← Category.assoc, e₁.inv_hom_id, Category.id_comp]
    rw [hcomp, Functor.map_comp, Functor.map_comp]
    infer_instance
  · by_cases hn : n = d
    · subst hn
      rw [S.isAlmostIso_iff_isIso_tildeTensorFunctor] at hf ⊢
      have hcomp : HomologicalComplex.homologyMap
            ((HomologicalComplex.single (ModuleCat.{v} V) (ComplexShape.up ℤ) n).map f) n =
          e₁.hom ≫ f ≫ e₂.inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, e₂.hom_inv_id, Category.comp_id]
      rw [hcomp, Functor.map_comp, Functor.map_comp]
      infer_instance
    · have h1 := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) d M n hn
      have h2 := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) d N n hn
      have : IsIso (HomologicalComplex.homologyMap
          ((HomologicalComplex.single (ModuleCat.{v} V) (ComplexShape.up ℤ) d).map f) n) :=
        ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
      rw [S.isAlmostIso_iff_isIso_tildeTensorFunctor]
      infer_instance

/-- Over `classical ℤ = (ℤ, ℤ)`, `0 ⟶ ℤ ⟶[·2] ℤ ⟶ ℤ/2ℤ ⟶ 0` is almost exact while
`0 ⟶ ℤ ⟶[0] ℤ ⟶[0] ℤ ⟶ 0` is not almost exact. -/
theorem isAlmostExact_classical_int_witness :
    (classical ℤ).IsAlmostExact
        (ShortComplex.mk
          (ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (2 : ℤ)))
          (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
          (ModuleCat.hom_ext <| LinearMap.ext fun n ↦ by
            change ((2 * n : ℤ) : ZMod 2) = 0
            rw [Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul])) ∧
      ¬ (classical ℤ).IsAlmostExact
        (ShortComplex.mk (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ)
          (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) (by simp)) := by
  constructor
  · rw [isAlmostExact_classical_iff, ShortComplex.moduleCat_exact_iff]
    intro x hx
    have h2 : (2 : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp hx
    obtain ⟨k, rfl⟩ := h2
    exact ⟨k, rfl⟩
  · rw [isAlmostExact_classical_iff, ShortComplex.moduleCat_exact_iff]
    intro h
    obtain ⟨x, hx⟩ := h (1 : ℤ) rfl
    exact zero_ne_one hx

/-- Over `classical ℤ = (ℤ, ℤ)`, the identity on the single-degree complex `ℤ[0]` is an almost
quasi-isomorphism, whereas `0 ⟶ ℤ[0]` is not. -/
theorem isAlmostQuasiIso_classical_int_witness :
    (classical ℤ).IsAlmostQuasiIso
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map
          (𝟙 (ModuleCat.of ℤ ℤ))) ∧
      ¬ (classical ℤ).IsAlmostQuasiIso
        ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).map
          (0 : ModuleCat.of ℤ PUnit ⟶ ModuleCat.of ℤ ℤ)) := by
  rw [isAlmostQuasiIso_single_map_iff, isAlmostQuasiIso_single_map_iff,
    isAlmostIso_classical_iff, isAlmostIso_classical_iff]
  refine ⟨Function.bijective_id, fun hbij ↦ ?_⟩
  obtain ⟨⟨⟩, hx⟩ := hbij.2 (1 : ℤ)
  exact zero_ne_one hx

section RootSetupWitnesses

variable {V : Type u} [CommRing V] {p : ℕ} (hp : 2 ≤ p) {ϖ : ℕ → V}
  (hϖ : ∀ n, ϖ (n + 1) ^ p = ϖ n)

/-- Over a compatible-root setup `S = ofCompatibleRoots hp hϖ` with `¬ IsUnit (ϖ 0)`, the
single-degree chain map induced by `S.ideal.subtype : S.ideal ⟶ V` is an almost quasi-isomorphism
without being a quasi-isomorphism. -/
theorem isAlmostQuasiIso_single_subtype_and_not_quasiIso (hnu : ¬ IsUnit (ϖ 0)) :
    let S := ofCompatibleRoots hp hϖ
    let φ := (HomologicalComplex.single (ModuleCat.{u} V) (ComplexShape.up ℤ) 0).map
      (ModuleCat.ofHom S.ideal.subtype)
    S.IsAlmostQuasiIso φ ∧ ¬ QuasiIso φ := by
  intro S φ
  constructor
  · exact (isAlmostQuasiIso_single_map_iff 0 _).mpr S.isAlmostIso_subtype
  · rw [← isAlmostQuasiIso_classical_iff, isAlmostQuasiIso_single_map_iff,
      isAlmostIso_classical_iff]
    intro hbij
    obtain ⟨⟨a, ha⟩, ha1⟩ := hbij.2 (1 : V)
    have hnt := nontrivial_quotient_ofCompatibleRoots_ideal hp hϖ hnu
    rw [Submodule.Quotient.nontrivial_iff, ne_eq, Ideal.eq_top_iff_one] at hnt
    exact hnt (ha1 ▸ ha)

/-- Over a compatible-root setup `S = ofCompatibleRoots hp hϖ` with `ϖ 0 ≠ 0`, the single-degree
zero map `0 ⟶ V[0]` is not an almost quasi-isomorphism over `S`. -/
theorem not_isAlmostQuasiIso_single_zero_to_self (hϖ₀ : ϖ 0 ≠ 0) :
    ¬ (ofCompatibleRoots hp hϖ).IsAlmostQuasiIso
      ((HomologicalComplex.single (ModuleCat.{u} V) (ComplexShape.up ℤ) 0).map
        (0 : ModuleCat.of V PUnit ⟶ ModuleCat.of V V)) := by
  let S := ofCompatibleRoots hp hϖ
  rw [isAlmostQuasiIso_single_map_iff]
  intro hzero
  have hcoker : S.IsAlmostZero (V ⧸ LinearMap.range (0 : PUnit →ₗ[V] V)) :=
    (isAlmostIso_iff.mp hzero).2
  have h1 : ϖ 0 • (Submodule.Quotient.mk (p := LinearMap.range (0 : PUnit →ₗ[V] V)) (1 : V)) = 0 :=
    hcoker.smul_eq_zero (root_mem_ofCompatibleRoots_ideal hp hϖ 0) _
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.range_zero,
    Submodule.mem_bot, smul_eq_mul, mul_one] at h1
  exact hϖ₀ h1

end RootSetupWitnesses

/-- Unconditional concrete non-classical derived-acyclicity witness over `AddMonoidAlgebra ℤ ℚ≥0`:
a nontrivial compatible-root setup in which `single 0 (S.ideal.subtype)` is an almost
quasi-isomorphism without being a quasi-isomorphism, while `single 0 (0 : 0 ⟶ V)` is not an almost
quasi-isomorphism. -/
theorem exists_compatible_roots_derivedAcyclicity_witness :
    ∃ (V : Type) (_ : CommRing V) (_ : Nontrivial V)
      (ϖ : ℕ → V) (hϖ : ∀ n, ϖ (n + 1) ^ 2 = ϖ n),
      let S := ofCompatibleRoots (le_refl 2) hϖ
      let φ := (HomologicalComplex.single (ModuleCat.{0} V) (ComplexShape.up ℤ) 0).map
        (ModuleCat.ofHom S.ideal.subtype)
      let ψ := (HomologicalComplex.single (ModuleCat.{0} V) (ComplexShape.up ℤ) 0).map
        (0 : ModuleCat.of V PUnit ⟶ ModuleCat.of V V)
      S.IsAlmostQuasiIso φ ∧ ¬ QuasiIso φ ∧ ¬ S.IsAlmostQuasiIso ψ := by
  obtain ⟨V, _, ϖ, hϖ, hreg, hnu, hntQ, _, _, _⟩ := exists_compatible_roots_separation_witness
  have hntV : Nontrivial V := by
    rw [Submodule.Quotient.nontrivial_iff] at hntQ
    exact ⟨0, 1, fun h01 ↦ hntQ ((Ideal.eq_top_iff_one _).mpr (h01 ▸ Submodule.zero_mem _))⟩
  have hϖ₀ : ϖ 0 ≠ 0 := fun h0 ↦ one_ne_zero (hreg (by simp [h0] : ϖ 0 * 1 = ϖ 0 * 0))
  obtain ⟨h1, h2⟩ := isAlmostQuasiIso_single_subtype_and_not_quasiIso (le_refl 2) hϖ hnu
  exact ⟨V, inferInstance, hntV, ϖ, hϖ, h1, h2,
    not_isAlmostQuasiIso_single_zero_to_self (le_refl 2) hϖ hϖ₀⟩

end Witnesses

end TauCeti.Almost.BasicSetup
