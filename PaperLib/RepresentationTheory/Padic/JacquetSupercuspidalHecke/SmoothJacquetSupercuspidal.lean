module

public import PaperLib.RepresentationTheory.SmoothAdmissible.Abelian
public import PaperLib.RepresentationTheory.SmoothAdmissible.MatrixCoefficient
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import PaperLib.RepresentationTheory.SmoothAdmissible.HeckeAlgebra.SphericalEquivalence
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Units

import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.GroupTheory.Subgroup.Center
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Smooth Contragredient, Jacquet Functor, GL₂ Supercuspidal Support, and Hecke Correspondence

Foundational pillars of the smooth representation theory of locally compact totally disconnected
groups and `GL₂(F)` over nonarchimedean local fields, proved under standard Lean axioms on
canonical `Rep.Smooth` and `Representation.smoothMatrixCoeff` carriers:

1. **Admissible biduality** (`finite_of_linearEquiv_bidual`,
   `smoothContragredient_admissibleBidual`).
2. **Exact Jacquet–parabolic induction adjunction on `Rep.Smooth`** (`jacquetFunctor`,
   `parabolicIndFunctor`, `jacquetParabolicAdjunction`, `jacquetCoinvariants_exactLeftAdjoint`).
3. **GL₂ supercuspidality and compact support modulo center** (`IsSupercuspidalGL2`,
   `supercuspidal_iff_allJacquetZero_coeff`, `compactModCenter_iff_isCompact_closure_quotient`,
   `supercuspidal_iff_isCompact_closure_quotient_coeff`).
4. **Idempotent Hecke algebra correspondence** (`SmoothIrrClass`, `HeckeSimpleClass`,
   `idempotentHeckeAlgebraSimpleModulesMap`, `idempotentHeckeAlgebra_simpleModules_bij`,
   `idempotentHeckeAlgebraSimpleModulesEquiv`).
-/

public section

namespace RepresentationTheory.JacquetGreenSchurWeyl

open CategoryTheory Representation
open scoped Pointwise HeckeCosetModule

universe u v v' w

/-! ## Section 1: Smooth Contragredient Reflexivity and Admissible Biduality -/

section SmoothContragredientBidual

variable {k : Type u} {G : Type v} {V : Type w}

/-- By the Erdős–Kaplansky theorem, any vector space linearly isomorphic to its algebraic double
dual is finite-dimensional. -/
theorem finite_of_linearEquiv_bidual {W : Type w} [Field k] [AddCommGroup W] [Module k W]
    (e : W ≃ₗ[k] Module.Dual k (Module.Dual k W)) : Module.Finite k W := by
  by_contra hnotfin
  have hinf : Cardinal.aleph0 ≤ Module.rank k W := by rwa [← not_lt, Module.rank_lt_aleph0_iff]
  have h1 := lift_rank_lt_rank_dual (K := k) hinf
  have hinf_d : Cardinal.aleph0 ≤ Module.rank k (Module.Dual k W) :=
    (Cardinal.lift_aleph0.{u, w} ▸ Cardinal.lift_le.{u}.mpr hinf).trans h1.le
  have h2 : Module.rank k (Module.Dual k W) < Module.rank k (Module.Dual k (Module.Dual k W)) := by
    have h := lift_rank_lt_rank_dual (K := k) hinf_d; rwa [Cardinal.lift_id'.{u, w}] at h
  have h4 : Cardinal.lift.{max u w, w} (Module.rank k W) <
      Cardinal.lift.{w, max u w} (Module.rank k (Module.Dual k (Module.Dual k W))) := by
    simpa only [Cardinal.lift_lift] using Cardinal.lift_lt.{max u w, w}.mpr (h1.trans h2)
  exact (ne_of_lt h4) e.lift_rank_eq

/-- For a smooth representation `ρ` of a locally compact nonarchimedean group over a field of
characteristic zero, reflexivity `ρ ≃ ρ̃̃` (either via an abstract equivalence or via the canonical
evaluation `ρ.smoothEval hρ`) is equivalent to admissibility of `ρ`. -/
theorem smoothContragredient_admissibleBidual [Field k] [CharZero k] [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G] [AddCommGroup V]
    [Module k V] {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    (Nonempty (ρ.Equiv ρ.smoothDual.smoothDual) ↔ ρ.IsAdmissible) ∧
      (Function.Bijective (ρ.smoothEval hρ) ↔ ρ.IsAdmissible) := by
  refine ⟨⟨fun ⟨e⟩ ↦ Representation.isAdmissible_iff.mpr ⟨hρ, fun K hK ↦ ?_⟩,
    fun hadm ↦ ⟨ρ.smoothBidualEquiv hadm⟩⟩, Representation.bijective_smoothEval_iff_isAdmissible hρ⟩
  let eK : invariants (ρ.comp K.toSubgroup.subtype) ≃ₗ[k]
      invariants (V := ρ.smoothDual.dual.smoothSubmodule)
        (ρ.smoothDual.smoothDual.comp K.toSubgroup.subtype) :=
    LinearEquiv.ofLinearMap
      (IntertwiningMap.invariantsMap (e.toIntertwiningMap.res K.toSubgroup.subtype))
      (IntertwiningMap.invariantsMap (e.symm.toIntertwiningMap.res K.toSubgroup.subtype))
      (by ext w; simp [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res])
      (by ext v; simp [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res])
  exact finite_of_linearEquiv_bidual (eK.trans
    ((Representation.smoothDualInvariantsEquiv ρ.isSmooth_smoothDual K hK).trans
      (Representation.smoothDualInvariantsEquiv hρ K hK).symm.dualMap))
end SmoothContragredientBidual

/-! ## Section 2: Exact Jacquet Functor and Parabolic Adjunction on `Rep.Smooth` -/

section SmoothRepAndJacquet
section JacquetFunctors

variable {k : Type u} {G : Type v} {M : Type v'} [CommRing k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Group M] [TopologicalSpace M]

/-- The normalized Jacquet functor from smooth representations `Rep.Smooth k G` to smooth
representations `Rep.Smooth k M` of the Levi quotient `M`. -/
noncomputable def jacquetFunctor (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
    (hπ_open : IsOpenMap π) (δ : M →* kˣ) (hδ_open : IsOpen (δ.ker : Set M)) :
    Rep.Smooth.{u, v, max v w} k G ⥤ Rep.Smooth.{u, v', max v w} k M where
  obj X := ⟨Rep.of (Representation.jacquet P π hπ δ X.obj.ρ), X.property.jacquet hπ hπ_open hδ_open⟩
  map f := ObjectProperty.homMk (Rep.ofHom (f.hom.hom.jacquetMap P π hπ δ))
  map_id _ := ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.jacquetMap_id P π hπ δ))
  map_comp f g := ObjectProperty.hom_ext _
    (Rep.Hom.ext (IntertwiningMap.jacquetMap_comp P π hπ δ g.hom.hom f.hom.hom))

/-- `jacquetFunctor` preserves zero morphisms. -/
instance instPreservesZeroMorphismsJacquetFunctor {P : Subgroup G} {π : P →* M}
    {hπ : Function.Surjective π} {hπ_open : IsOpenMap π} {δ : M →* kˣ}
    {hδ_open : IsOpen (δ.ker : Set M)} :
    (jacquetFunctor.{u, v, v', w} P π hπ hπ_open δ hδ_open).PreservesZeroMorphisms where
  map_zero X Y := by
    refine ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.ext (Coinvariants.hom_ext ?_)))
    ext v
    change IntertwiningMap.jacquetMap P π hπ δ (0 : IntertwiningMap X.obj.ρ Y.obj.ρ)
      (Coinvariants.mk _ v) = 0
    rw [IntertwiningMap.jacquetMap_mk]
    simp only [IntertwiningMap.coe_zero, Pi.zero_apply, map_zero]

/-- Smooth normalized parabolic induction functor from `Rep.Smooth k M` to `Rep.Smooth k G`. -/
noncomputable def parabolicIndFunctor (P : Subgroup G) (π : P →* M) (δ : M →* kˣ) :
    Rep.Smooth.{u, v', max v w} k M ⥤ Rep.Smooth.{u, v, max v w} k G where
  obj Y := ⟨Rep.of (Representation.smoothParabolicInd P π δ Y.obj.ρ),
    Representation.isSmooth_smoothParabolicInd P π δ Y.obj.ρ⟩
  map {Y₁ Y₂} g := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun f := ⟨fun x ↦ g.hom.hom ((f : G → Y₁.obj.V) x), ⟨fun p x ↦ by
            change g.hom.hom ((f : G → Y₁.obj.V) ((p : G) * x)) = _
            rw [f.2.1 p x]
            change g.hom.hom (((δ (π p) : kˣ) : k) • Y₁.obj.ρ (π p) ((f : G → Y₁.obj.V) x)) = _
            rw [map_smul, IntertwiningMap.isIntertwining _ _ g.hom.hom]; rfl,
            let ⟨K, hK⟩ := f.2.2; ⟨K, fun u hu x ↦ congrArg g.hom.hom (hK u hu x)⟩⟩⟩
          map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add g.hom.hom _ _)
          map_smul' c _ := Subtype.ext (funext fun _ ↦ map_smul g.hom.hom c _) }
      isIntertwining' _ := by ext f x; rfl }
  map_id _ := ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.ext (by ext f x; rfl)))
  map_comp _ _ := ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.ext (by ext h x; rfl)))

/-- Normalized Frobenius reciprocity expressed as a categorical adjunction between `jacquetFunctor`
and `parabolicIndFunctor`. -/
noncomputable def jacquetParabolicAdjunction (P : Subgroup G) (π : P →* M)
    (hπ : Function.Surjective π) (hπ_open : IsOpenMap π) (δ : M →* kˣ)
    (hδ_open : IsOpen (δ.ker : Set M)) :
    jacquetFunctor.{u, v, v', w} P π hπ hπ_open δ hδ_open ⊣
      parabolicIndFunctor.{u, v, v', w} P π δ :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        let e := Representation.smoothParabolicFrobeniusEquiv P π hπ δ X.property Y.obj.ρ
        { toFun ψ := ObjectProperty.homMk (Rep.ofHom (e.symm ψ.hom.hom))
          invFun Φ := ObjectProperty.homMk (Rep.ofHom (e Φ.hom.hom))
          left_inv ψ := ObjectProperty.hom_ext _ (Rep.Hom.ext (e.apply_symm_apply ψ.hom.hom))
          right_inv Φ := ObjectProperty.hom_ext _ (Rep.Hom.ext (e.symm_apply_apply Φ.hom.hom)) }
      homEquiv_naturality_left_symm {X' X Y} f Φ := by
        refine ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.ext
          (Coinvariants.hom_ext ?_)))
        ext v; have hX' : X'.obj.ρ.IsSmooth := X'.property
        have hX : X.obj.ρ.IsSmooth := X.property
        let Φ' : X.obj.ρ.IntertwiningMap (smoothParabolicInd P π δ Y.obj.ρ) := Φ.hom.hom
        change (Representation.smoothParabolicFrobeniusEquiv P π hπ δ hX' Y.obj.ρ
          (Φ'.comp f.hom.hom)) (Coinvariants.mk _ v) =
          (Representation.smoothParabolicFrobeniusEquiv P π hπ δ hX Y.obj.ρ Φ')
            ((f.hom.hom.jacquetMap P π hπ δ) (Coinvariants.mk _ v))
        rw [Representation.smoothParabolicFrobeniusEquiv_apply_mk,
          IntertwiningMap.jacquetMap_mk, Representation.smoothParabolicFrobeniusEquiv_apply_mk]; rfl
      homEquiv_naturality_right {X Y Y'} ψ g := by
        refine ObjectProperty.hom_ext _ (Rep.Hom.ext (IntertwiningMap.ext ?_))
        ext v; apply Subtype.ext; funext x; have hX : X.obj.ρ.IsSmooth := X.property
        let ψ' : (jacquet P π hπ δ X.obj.ρ).IntertwiningMap Y.obj.ρ := ψ.hom.hom
        change (((Representation.smoothParabolicFrobeniusEquiv P π hπ δ hX Y'.obj.ρ).symm
            (g.hom.hom.comp ψ') v : G → Y'.obj.V) x) =
          g.hom.hom (((Representation.smoothParabolicFrobeniusEquiv P π hπ δ hX
            Y.obj.ρ).symm ψ' v : G → Y.obj.V) x)
        rw [Representation.smoothParabolicFrobeniusEquiv_symm_apply_apply,
          Representation.smoothParabolicFrobeniusEquiv_symm_apply_apply]; rfl }
end JacquetFunctors
private lemma function_shortExact_of_smoothShortExact {k : Type u} {G : Type v} [CommRing k]
    [Group G] [TopologicalSpace G] {S : ShortComplex (Rep.Smooth.{u, v, w} k G)}
    (hS : S.ShortExact) :
    Function.Injective S.f.hom.hom ∧ Function.Exact S.f.hom.hom S.g.hom.hom ∧
      Function.Surjective S.g.hom.hom := by
  let P : ObjectProperty (Rep.{w} k G) := fun M ↦ M.ρ.IsSmooth
  have : Mono S.f := hS.mono_f; have : Epi S.g := hS.epi_g
  have : P.ι.PreservesMonomorphisms :=
    ObjectProperty.preservesMonomorphisms_ι_of_isNormalEpiCategory P
  have : P.ι.PreservesEpimorphisms :=
    ObjectProperty.preservesEpimorphisms_ι_of_isNormalMonoCategory P
  have hmono : Mono (P.ι.map S.f) := inferInstance
  have hepi : Epi (P.ι.map S.g) := inferInstance
  refine ⟨(Rep.mono_iff_injective S.f.hom).mp hmono, ?_, (Rep.epi_iff_surjective S.g.hom).mp hepi⟩
  let U : Rep.Smooth.{u, v, w} k G ⥤ ModuleCat.{w} k :=
    P.ι ⋙ forget₂ (Rep.{w} k G) (ModuleCat.{w} k)
  have _ := ObjectProperty.preservesKernels_ι P S.g
  have _ : Limits.PreservesLimit (Limits.parallelPair S.g 0) U :=
    Limits.comp_preservesLimit _ (forget₂ (Rep.{w} k G) (ModuleCat.{w} k))
  have hker := Limits.isLimitOfPreserves U hS.fIsKernel
  intro x
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ congrArg (fun h : S.X₁ ⟶ S.X₃ ↦ h.hom.hom y) S.zero⟩
  let Kx : ModuleCat.{w} k := ModuleCat.of k (Submodule.span k ({x} : Set S.X₂.obj.V))
  let φ : Kx ⟶ U.obj S.X₂ := ModuleCat.ofHom (Submodule.subtype _)
  have hφg : φ ≫ U.map S.g = 0 := by
    ext ⟨_, hy⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    change S.g.hom.hom (c • x) = 0; rw [map_smul, hx, smul_zero]
  let forkφ : Limits.Cone (Limits.parallelPair S.g 0 ⋙ U) :=
    { pt := Kx, π := { app := fun | .zero => φ | .one => 0
                       naturality := fun i j f ↦ by
                         cases i <;> cases j <;> cases f <;> simp [hφg] } }
  let x₀ : Kx := ⟨x, Submodule.subset_span (Set.mem_singleton x)⟩
  exact ⟨hker.lift forkφ x₀, congrArg (fun h : Kx ⟶ U.obj S.X₂ ↦ h x₀) (hker.fac forkφ .zero)⟩

/-- Normalized Jacquet restriction is left adjoint to smooth parabolic induction and preserves
every short exact sequence in `Rep.Smooth` whenever the unipotent radical `unipotentRad P π` is
exhausted by a directed family of compact open subgroups in characteristic zero. -/
theorem jacquetCoinvariants_exactLeftAdjoint {k : Type u} {G : Type v} {M : Type v'}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
    [TopologicalSpace M] (P : Subgroup G) (π : P →* M) (hπ : Function.Surjective π)
    (hπ_open : IsOpenMap π) (δ : M →* kˣ) (hδ_open : IsOpen (δ.ker : Set M)) :
    Nonempty (jacquetFunctor.{u, v, v', w} P π hπ hπ_open δ hδ_open ⊣
        parabolicIndFunctor.{u, v, v', w} P π δ) ∧
      ∀ {ι : Type*} [Nonempty ι] (Nα : ι → OpenSubgroup (unipotentRad P π)),
        (∀ i j, ∃ r, Nα i ≤ Nα r ∧ Nα j ≤ Nα r) →
        (∀ i, IsCompact (Nα i : Set (unipotentRad P π))) →
        (⋃ i, (Nα i : Set (unipotentRad P π))) = Set.univ →
        ∀ (S : ShortComplex (Rep.Smooth.{u, v, max v w} k G)), S.ShortExact →
          ((jacquetFunctor.{u, v, v', w} P π hπ hπ_open δ hδ_open).mapShortComplex.obj
            S).ShortExact := by
  refine ⟨⟨jacquetParabolicAdjunction P π hπ hπ_open δ hδ_open⟩, ?_⟩
  intro ι _ Nα hdir hNα hcov S hS
  obtain ⟨hinj, hex, hsurj⟩ := function_shortExact_of_smoothShortExact hS
  let UM : Rep.Smooth.{u, v', max v w} k M ⥤ ModuleCat.{max v w} k :=
    (ObjectProperty.ι (fun X : Rep.{max v w} k M ↦ X.ρ.IsSmooth)) ⋙
      forget₂ (Rep.{max v w} k M) (ModuleCat.{max v w} k)
  let JS := (jacquetFunctor.{u, v, v', w} P π hπ hπ_open δ hδ_open).mapShortComplex.obj S
  exact ShortExact.reflects_shortExact_of_faithful UM (ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff (JS.map UM)).mpr fun x₂ hx₂ ↦
      (IntertwiningMap.jacquetMap_exact hπ δ Nα hdir hNα hcov S.X₂.property S.X₃.property
        S.f.hom.hom S.g.hom.hom hex x₂).mp hx₂)
    ((ModuleCat.mono_iff_injective _).mpr (IntertwiningMap.jacquetMap_injective hπ δ Nα hdir hNα
      hcov S.X₁.property S.X₂.property S.f.hom.hom hinj))
    ((ModuleCat.epi_iff_surjective _).mpr
      (IntertwiningMap.jacquetMap_surjective P π hπ δ S.g.hom.hom hsurj)))
end SmoothRepAndJacquet

/-! ## Section 3: Supercuspidality and Compact Support Modulo Center for `GL₂(F)` -/

section SupercuspidalGL2

open ValuativeRel IsNonarchimedeanLocalField Matrix.GeneralLinearGroup

/-- A complex representation `π` of `GL₂(F)` is supercuspidal if it is smooth and its unipotent
coinvariants along the upper-triangular Borel parabolic vanish. -/
def IsSupercuspidalGL2 {F : Type u} [Field F] [TopologicalSpace F]
    {V : Type w} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 2) F) V) : Prop :=
  π.IsSmooth ∧
    Representation.IsSupercuspidalAlong
      (AutomorphicForm.blockParabolicSubgroup AutomorphicForm.borelBlockPartitionTwo F)
      (AutomorphicForm.blockLeviProj AutomorphicForm.borelBlockPartitionTwo F) π

/-- Characterization of `IsSupercuspidalGL2`. -/
@[simp, grind =]
theorem isSupercuspidalGL2_iff {F : Type u} [Field F] [TopologicalSpace F]
    {V : Type w} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin 2) F) V) :
    IsSupercuspidalGL2 π ↔
      π.IsSmooth ∧
        Representation.IsSupercuspidalAlong
          (AutomorphicForm.blockParabolicSubgroup AutomorphicForm.borelBlockPartitionTwo F)
          (AutomorphicForm.blockLeviProj AutomorphicForm.borelBlockPartitionTwo F) π := by
  rfl
section GL2ElemHelpers
variable {F : Type u} [Field F]
private def unipotentUpperGL2 (x : F) : GL (Fin 2) F :=
  ⟨Matrix.of ![![1, x], ![0, 1]], Matrix.of ![![1, -x], ![0, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private def unipotentLowerGL2 (y : F) : GL (Fin 2) F :=
  ⟨Matrix.of ![![1, 0], ![y, 1]], Matrix.of ![![1, 0], ![-y, 1]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private def diagGL2 (a b : Fˣ) : GL (Fin 2) F :=
  ⟨Matrix.of ![![(a : F), 0], ![0, (b : F)]], Matrix.of ![![(a⁻¹ : F), 0], ![0, (b⁻¹ : F)]],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

private def scalarGL2 (c : Fˣ) : GL (Fin 2) F := diagGL2 c c

private lemma scalarGL2_mem_center (c : Fˣ) : scalarGL2 c ∈ Subgroup.center (GL (Fin 2) F) :=
  Subgroup.mem_center_iff.mpr fun _ ↦ Units.ext <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL2, diagGL2, Matrix.mul_apply, mul_comm]

private lemma mem_center_gl2_iff (z : GL (Fin 2) F) :
    z ∈ Subgroup.center (GL (Fin 2) F) ↔ ∃ c : Fˣ, z = scalarGL2 c := by
  refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ scalarGL2_mem_center c⟩
  have hu := Subgroup.mem_center_iff.mp hz (unipotentUpperGL2 (1 : F))
  have hl := Subgroup.mem_center_iff.mp hz (unipotentLowerGL2 (1 : F))
  have h1 := congrArg (fun m : GL (Fin 2) F ↦ m.val 0 0) hu
  have h2 := congrArg (fun m : GL (Fin 2) F ↦ m.val 0 1) hu
  have h3 := congrArg (fun m : GL (Fin 2) F ↦ m.val 1 1) hl
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, unipotentUpperGL2,
    unipotentLowerGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
  have hz10 : z.val 1 0 = 0 := add_left_cancel (h1.trans (add_zero _).symm)
  have hz01 : z.val 0 1 = 0 := add_right_cancel (h3.trans (zero_add _).symm)
  have hz_diag : z.val 0 0 = z.val 1 1 := by rw [hz01, zero_add, add_zero] at h2; exact h2.symm
  have hz00 : z.val 0 0 ≠ 0 := fun h0 ↦ by
    have hd : z.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det z).ne_zero
    rw [Matrix.det_fin_two, hz10, hz01, h0, zero_mul, mul_zero, sub_self] at hd; exact hd rfl
  refine ⟨Units.mk0 (z.val 0 0) hz00, Units.ext ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL2, diagGL2, hz10, hz01, hz_diag]

private lemma iwahori_mul_eq {a b c d d₀ : F} (hd : d ≠ 0) (hd₀ : d₀ ≠ 0)
    (hdet : d₀ = (a * d - b * c) * d⁻¹) (k : GL (Fin 2) F)
    (h00 : k.val 0 0 = a) (h01 : k.val 0 1 = b) (h10 : k.val 1 0 = c) (h11 : k.val 1 1 = d) :
    k = unipotentUpperGL2 (b * d⁻¹) * diagGL2 (Units.mk0 d₀ hd₀) (Units.mk0 d hd) *
      unipotentLowerGL2 (d⁻¹ * c) := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [unipotentUpperGL2, diagGL2, unipotentLowerGL2, Matrix.mul_apply, Fin.sum_univ_two,
      h00, h01, h10, h11, hdet] <;> field_simp [hd]; ring
end GL2ElemHelpers
private abbrev borelP (F : Type u) [Field F] : Subgroup (GL (Fin 2) F) :=
  AutomorphicForm.blockParabolicSubgroup AutomorphicForm.borelBlockPartitionTwo F

private abbrev borelProj (F : Type u) [Field F] :
    borelP F →* AutomorphicForm.blockLeviSubgroup AutomorphicForm.borelBlockPartitionTwo F :=
  AutomorphicForm.blockLeviProj AutomorphicForm.borelBlockPartitionTwo F

private abbrev borelN (F : Type u) [Field F] : Subgroup (GL (Fin 2) F) :=
  Representation.unipotentRad (borelP F) (borelProj F)
section GL2Helpers
variable {F : Type u} [Field F]
private lemma unipotentUpperGL2_mem_blockUnipotent (x : F) :
    unipotentUpperGL2 x ∈
      AutomorphicForm.blockUnipotentSubgroup AutomorphicForm.borelBlockPartitionTwo F := by
  rw [AutomorphicForm.mem_blockUnipotentSubgroup_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    (rw [AutomorphicForm.borelBlockPartitionTwo_blockOf] at hij
     fin_cases i <;> fin_cases j <;> simp_all [unipotentUpperGL2])

private lemma mem_borelN_iff (g : GL (Fin 2) F) :
    g ∈ borelN F ↔ g.val 0 0 = 1 ∧ g.val 1 0 = 0 ∧ g.val 1 1 = 1 := by
  rw [borelN, Representation.mem_unipotentRad_iff]
  refine ⟨fun ⟨hP, h1⟩ ↦ ?_, fun ⟨h00, h10, h11⟩ ↦ ?_⟩
  · have hu := (AutomorphicForm.mem_blockUnipotentSubgroup_iff _).mp
      ((AutomorphicForm.blockLeviProj_eq_one_iff (p := ⟨g, hP⟩)).mp h1)
    have hlt : AutomorphicForm.borelBlockPartitionTwo.blockOf 0 <
        AutomorphicForm.borelBlockPartitionTwo.blockOf 1 := by
      rw [AutomorphicForm.borelBlockPartitionTwo_blockOf]; decide
    exact ⟨by simpa using hu.1 0 0 rfl, by simpa using hu.2.1 1 0 hlt, by simpa using hu.1 1 1 rfl⟩
  · have hu : g ∈ AutomorphicForm.blockUnipotentSubgroup
        AutomorphicForm.borelBlockPartitionTwo F := by
      rw [show g = unipotentUpperGL2 (g.val 0 1) from Units.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentUpperGL2, h00, h10, h11]]
      exact unipotentUpperGL2_mem_blockUnipotent (g.val 0 1)
    have hP : g ∈ borelP F := AutomorphicForm.blockUnipotentSubgroup_le_parabolic _ _ hu
    exact ⟨hP, (AutomorphicForm.blockLeviProj_eq_one_iff (p := ⟨g, hP⟩)).mpr hu⟩

private lemma unipotentUpperGL2_mem_borelN (x : F) : unipotentUpperGL2 x ∈ borelN F :=
  (mem_borelN_iff _).mpr ⟨rfl, rfl, rfl⟩

private lemma eq_unipotentUpperGL2_of_mem_borelN {g : GL (Fin 2) F} (hg : g ∈ borelN F) :
    g = unipotentUpperGL2 (g.val 0 1) := by
  obtain ⟨h00, h10, h11⟩ := (mem_borelN_iff g).mp hg
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentUpperGL2, h00, h10, h11]

private lemma diagGL2_mem_borelP (a b : Fˣ) : diagGL2 a b ∈ borelP F := by
  rw [AutomorphicForm.mem_blockParabolicSubgroup_iff]
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;>
    (rw [AutomorphicForm.borelBlockPartitionTwo_blockOf] at hij
     fin_cases i <;> fin_cases j <;> simp_all [diagGL2])

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private lemma continuous_gl2_entry (i j : Fin 2) : Continuous (fun g : GL (Fin 2) F ↦ g.val i j) :=
  (continuous_id.matrix_elem i j).comp Units.continuous_val

private lemma continuous_unipotentUpperGL2 : Continuous (unipotentUpperGL2 (F := F)) :=
  Units.continuous_iff.mpr
    ⟨continuous_pi fun i ↦ continuous_pi fun j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [unipotentUpperGL2] <;> fun_prop,
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        fin_cases i <;> fin_cases j <;> dsimp [unipotentUpperGL2] <;> fun_prop⟩

private lemma uniformizer_mem_integer {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    (ϖ : F) ∈ 𝒪[F] := by
  rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, (TauCeti.isUniformizer_def ϖ).mp hϖ]
  norm_num

private lemma one_lt_card_residueField : 1 < Nat.card 𝓀[F] := Finite.one_lt_card

private lemma normalizedAbsoluteValue_uniformizer {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    TauCeti.normalizedAbsoluteValue F (ϖ : F) = (Nat.card 𝓀[F] : ℚ≥0)⁻¹ := by
  rw [TauCeti.normalizedAbsoluteValue_coe, (TauCeti.isUniformizer_def ϖ).mp hϖ]; simp

private lemma normalizedAbsoluteValue_neg (x : F) :
    TauCeti.normalizedAbsoluteValue F (-x) = TauCeti.normalizedAbsoluteValue F x := by
  have hsq : ((TauCeti.normalizedAbsoluteValue F (-1) : ℚ≥0) : ℝ) ^ 2 = 1 := by
    exact_mod_cast (by rw [sq, ← map_mul, neg_one_mul, neg_neg, map_one] :
      TauCeti.normalizedAbsoluteValue F (-1) ^ 2 = 1)
  have hnn : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue F (-1) : ℚ≥0) := NNRat.cast_nonneg _
  have h1 : TauCeti.normalizedAbsoluteValue F (-1) = 1 :=
    NNRat.cast_injective (α := ℝ) (by rw [NNRat.cast_one]; nlinarith)
  rw [show -x = (-1 : F) * x by ring, map_mul, h1, one_mul]

private noncomputable def unipotentOpenSubgroup (ϖ : Fˣ) (k : ℕ) : OpenSubgroup (borelN F) where
  carrier := {u : borelN F | (ϖ : F) ^ k * u.1.val 0 1 ∈ 𝒪[F]}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have hu' := (mem_borelN_iff u.1).mp u.2; have hv' := (mem_borelN_iff v.1).mp v.2
    change (ϖ : F) ^ k * (u.1 * v.1).val 0 1 ∈ 𝒪[F]
    rw [show (u.1 * v.1).val 0 1 = u.1.val 0 1 + v.1.val 0 1 by
      simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hu'.1, hv'.2.2, add_comm], mul_add]
    exact Subring.add_mem _ hu hv
  inv_mem' {u} hu := by
    change (ϖ : F) ^ k * (u.1⁻¹).val 0 1 ∈ 𝒪[F]
    rw [show (u.1⁻¹).val 0 1 = -u.1.val 0 1 by
      conv_lhs => rw [eq_unipotentUpperGL2_of_mem_borelN u.2]
      simp [unipotentUpperGL2], mul_neg]
    exact Subring.neg_mem _ hu
  isOpen' := (Valuation.isOpen_integer (v := valuation F)).preimage
    (continuous_const.mul ((continuous_gl2_entry 0 1).comp continuous_subtype_val))

private lemma isCompact_unipotentOpenSubgroup (ϖ : Fˣ) (k : ℕ) :
    IsCompact (unipotentOpenSubgroup ϖ k : Set (borelN F)) := by
  have hO : IsCompact (𝒪[F] : Set F) :=
    (Set.ext fun _ ↦ Valuation.mem_integer_iff _ _ : (𝒪[F] : Set F) = {x : F | valuation F x ≤ 1}) ▸
      IsNonarchimedeanLocalField.isCompact_closedBall F 1
  let φ : F → borelN F :=
    fun y ↦ ⟨unipotentUpperGL2 (((ϖ : F) ^ k)⁻¹ * y), unipotentUpperGL2_mem_borelN _⟩
  have himg : φ '' (𝒪[F] : Set F) = (unipotentOpenSubgroup ϖ k : Set (borelN F)) := Set.ext fun u ↦
    ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by
        change (ϖ : F) ^ k * (((ϖ : F) ^ k)⁻¹ * y) ∈ 𝒪[F]
        rwa [mul_inv_cancel_left₀ (pow_ne_zero k ϖ.ne_zero)],
      fun hu ↦ ⟨(ϖ : F) ^ k * u.1.val 0 1, hu, Subtype.ext <| by
        change unipotentUpperGL2 (((ϖ : F) ^ k)⁻¹ * ((ϖ : F) ^ k * u.1.val 0 1)) = u.1
        rw [inv_mul_cancel_left₀ (pow_ne_zero k ϖ.ne_zero)]
        exact (eq_unipotentUpperGL2_of_mem_borelN u.2).symm⟩⟩
  exact himg ▸ hO.image
    ((continuous_unipotentUpperGL2.comp (continuous_const.mul continuous_id)).subtype_mk _)

private lemma unipotentOpenSubgroup_mono {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {i j : ℕ} (hij : i ≤ j) : unipotentOpenSubgroup ϖ i ≤ unipotentOpenSubgroup ϖ j := fun u hu ↦ by
  change (ϖ : F) ^ j * u.1.val 0 1 ∈ 𝒪[F]
  rw [show (ϖ : F) ^ j = (ϖ : F) ^ (j - i) * (ϖ : F) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hij], mul_assoc]
  exact Subring.mul_mem _ (Subring.pow_mem _ (uniformizer_mem_integer hϖ) _) hu

private lemma iUnion_unipotentOpenSubgroup {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    (⋃ k : ℕ, (unipotentOpenSubgroup ϖ k : Set (borelN F))) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hx : u.1.val 0 1 = 0
  · exact ⟨0, by change (ϖ : F) ^ 0 * _ ∈ 𝒪[F]; rw [hx, mul_zero]; exact Subring.zero_mem _⟩
  · let x : Fˣ := Units.mk0 (u.1.val 0 1) hx
    refine ⟨(-(TauCeti.normalizedValuation F x).toAdd).toNat, ?_⟩
    change (ϖ : F) ^ _ * (x : F) ∈ 𝒪[F]
    rw [show (ϖ : F) ^ (-(TauCeti.normalizedValuation F x).toAdd).toNat * (x : F) =
        ((ϖ ^ (-(TauCeti.normalizedValuation F x).toAdd).toNat * x : Fˣ) : F) by simp,
      TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_pow,
      (TauCeti.isUniformizer_def ϖ).mp hϖ]
    simp only [toAdd_mul, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    linarith [Int.self_le_toNat (-(TauCeti.normalizedValuation F x).toAdd)]

private noncomputable def congrOpenSubgroup (ϖ : Fˣ) (m : ℕ) : OpenSubgroup (GL (Fin 2) F) where
  carrier := {g : GL (Fin 2) F | g ∈ integralSubgroup (Fin 2) 𝒪[F] ∧
    ∀ i j : Fin 2, ((ϖ : F) ^ m)⁻¹ * (g.val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) ∈ 𝒪[F]}
  one_mem' := ⟨(integralSubgroup (Fin 2) 𝒪[F]).one_mem, fun _ _ ↦ by simp⟩
  mul_mem' {g h} hg hh := ⟨(integralSubgroup (Fin 2) 𝒪[F]).mul_mem hg.1 hh.1, fun i j ↦ by
    rw [show (g * h).val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j =
        (∑ l : Fin 2, (g.val i l - (1 : Matrix (Fin 2) (Fin 2) F) i l) * h.val l j) +
          (h.val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) by
        simp only [Units.val_mul, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib,
          Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]; ring, mul_add, Finset.mul_sum]
    exact Subring.add_mem _ (Subring.sum_mem _ fun l _ ↦ by
      rw [← mul_assoc]
      exact Subring.mul_mem _ (hg.2 i l) ((mem_integralSubgroup_iff.mp hh.1).1 l j)) (hh.2 i j)⟩
  inv_mem' {g} hg := ⟨(integralSubgroup (Fin 2) 𝒪[F]).inv_mem hg.1, fun i j ↦ by
    have hid : ((g⁻¹ : GL (Fin 2) F).val * g.val) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [Matrix.mul_apply] at hid
    rw [show (g⁻¹).val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j =
        -(∑ l : Fin 2, (g⁻¹).val i l * (g.val l j - (1 : Matrix (Fin 2) (Fin 2) F) l j)) by
        simp only [mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hid]; ring, mul_neg, Finset.mul_sum]
    exact Subring.neg_mem _ (Subring.sum_mem _ fun l _ ↦ by
      rw [mul_left_comm]
      exact Subring.mul_mem _ ((mem_integralSubgroup_iff.mp hg.1).2 i l) (hg.2 l j))⟩
  isOpen' := by
    rw [Set.ofPred_and]; refine (isOpen_integralSubgroup (F := F) 2).inter ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (Valuation.isOpen_integer (v := valuation F)).preimage
        (continuous_const.mul ((continuous_gl2_entry i j).sub continuous_const))

private lemma isCompact_congrOpenSubgroup (ϖ : Fˣ) (m : ℕ) :
    IsCompact (congrOpenSubgroup ϖ m : Set (GL (Fin 2) F)) :=
  (isCompact_integralSubgroup 2).of_isClosed_subset (congrOpenSubgroup ϖ m).isClosed fun _ h ↦ h.1

private lemma unipotentUpperGL2_mem_congrOpenSubgroup (ϖ : Fˣ) (m : ℕ) {x : F} (hx : x ∈ 𝒪[F])
    (hc : ((ϖ : F) ^ m)⁻¹ * x ∈ 𝒪[F]) : unipotentUpperGL2 x ∈ congrOpenSubgroup ϖ m :=
  ⟨mem_integralSubgroup_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentUpperGL2, hx],
       fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentUpperGL2, Subring.neg_mem _ hx]⟩,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentUpperGL2, hc]⟩

private lemma unipotentLowerGL2_mem_congrOpenSubgroup (ϖ : Fˣ) (m : ℕ) {y : F} (hy : y ∈ 𝒪[F])
    (hc : ((ϖ : F) ^ m)⁻¹ * y ∈ 𝒪[F]) : unipotentLowerGL2 y ∈ congrOpenSubgroup ϖ m :=
  ⟨mem_integralSubgroup_iff.mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentLowerGL2, hy],
       fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentLowerGL2, Subring.neg_mem _ hy]⟩,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [unipotentLowerGL2, hc]⟩

private lemma congrOpenSubgroup_anti {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) : congrOpenSubgroup ϖ m₂ ≤ congrOpenSubgroup ϖ m₁ := fun _ hg ↦
  ⟨hg.1, fun i j ↦ by
    rw [show ((ϖ : F) ^ m₁)⁻¹ = (ϖ : F) ^ (m₂ - m₁) * ((ϖ : F) ^ m₂)⁻¹ by
      rw [show (ϖ : F) ^ m₂ = (ϖ : F) ^ (m₂ - m₁) * (ϖ : F) ^ m₁ by
        rw [← pow_add, Nat.sub_add_cancel hm], mul_inv,
        mul_inv_cancel_left₀ (pow_ne_zero _ ϖ.ne_zero)], mul_assoc]
    exact Subring.mul_mem _ (Subring.pow_mem _ (uniformizer_mem_integer hϖ) _) (hg.2 i j)⟩

private lemma conj_mem_congrOpenSubgroup (ϖ : Fˣ) (m : ℕ) {k g : GL (Fin 2) F}
    (hk : k ∈ integralSubgroup (Fin 2) 𝒪[F]) (hg : g ∈ congrOpenSubgroup ϖ m) :
    k * g * k⁻¹ ∈ congrOpenSubgroup ϖ m := by
  refine ⟨(integralSubgroup (Fin 2) 𝒪[F]).mul_mem
      ((integralSubgroup (Fin 2) 𝒪[F]).mul_mem hk hg.1)
      ((integralSubgroup (Fin 2) 𝒪[F]).inv_mem hk), fun i j ↦ ?_⟩
  have hk_int := mem_integralSubgroup_iff.mp hk
  have hid : (k.val * (k⁻¹).val) i j = (1 : Matrix (Fin 2) (Fin 2) F) i j := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [show (k * g * k⁻¹).val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j = ∑ a : Fin 2, ∑ b : Fin 2,
        k.val i a * (g.val a b - (1 : Matrix (Fin 2) (Fin 2) F) a b) * (k⁻¹).val b j by
      rw [show (k * g * k⁻¹).val i j =
        ∑ a : Fin 2, ∑ b : Fin 2, k.val i a * g.val a b * (k⁻¹).val b j by
        simp only [Units.val_mul, Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm],
        ← hid, Matrix.mul_apply]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one,
        mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
      Finset.mul_sum]
  exact Subring.sum_mem _ fun a _ ↦ by
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun b _ ↦ ?_
    rw [show ((ϖ : F) ^ m)⁻¹ * (k.val i a * (g.val a b - (1 : Matrix (Fin 2) (Fin 2) F) a b) *
        (k⁻¹).val b j) = k.val i a * (((ϖ : F) ^ m)⁻¹ *
        (g.val a b - (1 : Matrix (Fin 2) (Fin 2) F) a b)) * (k⁻¹).val b j by ring]
    exact Subring.mul_mem _ (Subring.mul_mem _ (hk_int.1 i a) (hg.2 a b)) (hk_int.2 b j)

private lemma exists_congrOpenSubgroup_le {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (K : OpenSubgroup (GL (Fin 2) F)) : ∃ m : ℕ, 1 ≤ m ∧ congrOpenSubgroup ϖ m ≤ K := by
  let C : ℕ → Set (GL (Fin 2) F) :=
    fun m ↦ (congrOpenSubgroup ϖ (m + 1) : Set (GL (Fin 2) F)) \ (K : Set (GL (Fin 2) F))
  have hdisj : Disjoint (integralSubgroup (Fin 2) 𝒪[F] : Set (GL (Fin 2) F)) (⋂ m, C m) := by
    rw [Set.disjoint_iff]; rintro g ⟨_, hgi⟩; rw [Set.mem_iInter] at hgi
    have hg1 : g = 1 := by
      apply Units.ext; ext i j; by_contra hne
      let d : Fˣ := Units.mk0 (g.val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) (sub_ne_zero.mpr hne)
      let m : ℕ := (TauCeti.normalizedValuation F d).toAdd.toNat; have hm := (hgi m).1.2 i j
      rw [show ((ϖ : F) ^ (m + 1))⁻¹ * (g.val i j - (1 : Matrix (Fin 2) (Fin 2) F) i j) =
          (((ϖ ^ (m + 1))⁻¹ * d : Fˣ) : F) by simp [d],
        TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg, map_mul, map_inv, map_pow,
        (TauCeti.isUniformizer_def ϖ).mp hϖ] at hm
      simp only [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hm
      push_cast at hm; linarith [Int.self_le_toNat (TauCeti.normalizedValuation F d).toAdd]
    exact (hgi 0).2 (hg1 ▸ K.one_mem)
  obtain ⟨s, hs⟩ := (isCompact_integralSubgroup 2).elim_finite_subfamily_closed C
    (fun m ↦ (congrOpenSubgroup ϖ (m + 1)).isClosed.sdiff K.isOpen) hdisj
  refine ⟨s.sup id + 1, Nat.succ_pos _, fun g hg ↦ by_contra fun hgK ↦ ?_⟩
  exact Set.disjoint_left.mp hs hg.1 (Set.mem_iInter₂.mpr fun m hm ↦
    ⟨congrOpenSubgroup_anti hϖ (Nat.add_le_add_right (Finset.le_sup (f := id) hm) 1) hg, hgK⟩)

private lemma unit_of_congr_one {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    {m : ℕ} (hm : 1 ≤ m) {x : F} (hx : ((ϖ : F) ^ m)⁻¹ * (x - 1) ∈ 𝒪[F]) : x ≠ 0 ∧ x⁻¹ ∈ 𝒪[F] := by
  let v := TauCeti.normalizedAbsoluteValue F
  have hϖ_lt : v (ϖ : F) < 1 := by
    rw [show v (ϖ : F) = _ from normalizedAbsoluteValue_uniformizer hϖ]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_card_residueField (F := F))
  have hxm1 : v (x - 1) < 1 := by
    rw [show x - 1 = (ϖ : F) ^ m * (((ϖ : F) ^ m)⁻¹ * (x - 1)) by
      rw [mul_inv_cancel_left₀ (pow_ne_zero m ϖ.ne_zero)], map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (pow_nonneg zero_le m)
      ((TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp hx))
      (pow_lt_one₀ zero_le hϖ_lt (Nat.pos_iff_ne_zero.mp hm))
  have hx_ge : (1 : ℚ≥0) ≤ v x := by
    by_contra hlt; push Not at hlt
    have htri := TauCeti.isNonarchimedean_normalizedAbsoluteValue x (-(x - 1))
    rw [show x + -(x - 1) = (1 : F) by ring, v.map_one, normalizedAbsoluteValue_neg] at htri
    exact (le_max_iff.mp htri).elim (not_le_of_gt hlt) (not_le_of_gt hxm1)
  refine ⟨fun h0 ↦ by rw [h0, map_zero] at hx_ge; exact not_le_of_gt zero_lt_one hx_ge,
    (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mpr <| by
      change v x⁻¹ ≤ 1; rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx_ge⟩

private lemma exists_iwahori_decomp_congrOpenSubgroup {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) {m : ℕ} (hm : 1 ≤ m) {k : GL (Fin 2) F}
    (hk : k ∈ congrOpenSubgroup ϖ m) :
    ∃ (u t l : GL (Fin 2) F), u ∈ borelN F ∧
      t ∈ congrOpenSubgroup ϖ m ∧ t.val 0 1 = 0 ∧ t.val 1 0 = 0 ∧
      l ∈ congrOpenSubgroup ϖ m ∧ l.val 0 0 = 1 ∧ l.val 0 1 = 0 ∧ l.val 1 1 = 1 ∧
      k = u * t * l := by
  have hk_int := (mem_integralSubgroup_iff.mp hk.1).1
  have h00_c : ((ϖ : F) ^ m)⁻¹ * (k.val 0 0 - 1) ∈ 𝒪[F] := by simpa using hk.2 0 0
  have h01_c : ((ϖ : F) ^ m)⁻¹ * k.val 0 1 ∈ 𝒪[F] := by simpa using hk.2 0 1
  have h10_c : ((ϖ : F) ^ m)⁻¹ * k.val 1 0 ∈ 𝒪[F] := by simpa using hk.2 1 0
  have hd_c : ((ϖ : F) ^ m)⁻¹ * (k.val 1 1 - 1) ∈ 𝒪[F] := by simpa using hk.2 1 1
  obtain ⟨hd_ne, hd_inv⟩ := unit_of_congr_one hϖ hm hd_c
  have hdet_c : ((ϖ : F) ^ m)⁻¹ * (k.val.det - 1) ∈ 𝒪[F] := by
    rw [Matrix.det_fin_two,
      show ((ϖ : F) ^ m)⁻¹ * (k.val 0 0 * k.val 1 1 - k.val 0 1 * k.val 1 0 - 1) =
        (((ϖ : F) ^ m)⁻¹ * (k.val 0 0 - 1)) * k.val 1 1 + ((ϖ : F) ^ m)⁻¹ * (k.val 1 1 - 1) -
        (((ϖ : F) ^ m)⁻¹ * k.val 0 1) * k.val 1 0 by ring]
    exact Subring.sub_mem _ (Subring.add_mem _ (Subring.mul_mem _ h00_c (hk_int 1 1)) hd_c)
      (Subring.mul_mem _ h01_c (hk_int 1 0))
  let d₀ : F := k.val.det * (k.val 1 1)⁻¹
  have hd₀_c : ((ϖ : F) ^ m)⁻¹ * (d₀ - 1) ∈ 𝒪[F] := by
    rw [show ((ϖ : F) ^ m)⁻¹ * (d₀ - 1) = (k.val 1 1)⁻¹ *
        (((ϖ : F) ^ m)⁻¹ * (k.val.det - 1) - ((ϖ : F) ^ m)⁻¹ * (k.val 1 1 - 1)) by
      simp only [d₀]; field_simp [hd_ne]; ring]
    exact Subring.mul_mem _ hd_inv (Subring.sub_mem _ hdet_c hd_c)
  obtain ⟨hd₀_ne, hd₀_inv⟩ := unit_of_congr_one hϖ hm hd₀_c
  have hd₀_int : d₀ ∈ 𝒪[F] := Subring.mul_mem _ (by
    rw [Matrix.det_fin_two]
    exact Subring.sub_mem _ (Subring.mul_mem _ (hk_int 0 0) (hk_int 1 1))
      (Subring.mul_mem _ (hk_int 0 1) (hk_int 1 0))) hd_inv
  exact ⟨unipotentUpperGL2 (k.val 0 1 * (k.val 1 1)⁻¹),
    diagGL2 (Units.mk0 d₀ hd₀_ne) (Units.mk0 (k.val 1 1) hd_ne),
    unipotentLowerGL2 ((k.val 1 1)⁻¹ * k.val 1 0), unipotentUpperGL2_mem_borelN _,
    ⟨mem_integralSubgroup_iff.mpr
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL2, hd₀_int, hk_int 1 1],
         fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL2, hd₀_inv, hd_inv]⟩,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL2, hd₀_c, hd_c]⟩,
    rfl, rfl, unipotentLowerGL2_mem_congrOpenSubgroup ϖ m (Subring.mul_mem _ hd_inv (hk_int 1 0))
      (by rw [mul_left_comm]; exact Subring.mul_mem _ hd_inv h10_c), rfl, rfl, rfl,
    iwahori_mul_eq hd_ne hd₀_ne (by simp [d₀, Matrix.det_fin_two]) k rfl rfl rfl rfl⟩

private noncomputable def absReal (x : F) : ℝ :=
  ((TauCeti.normalizedAbsoluteValue F x : ℚ≥0) : ℝ)

private lemma continuous_absReal : Continuous (absReal (F := F)) := by
  rw [continuous_iff_continuousAt]; intro x; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast one_lt_card_residueField (F := F) :
      (1 : ℝ) < (Nat.card 𝓀[F] : ℝ)))
  have hU_open : IsOpen {y : F | ((ϖ : F) ^ k)⁻¹ * (y - x) ∈ 𝒪[F]} :=
    (Valuation.isOpen_integer (v := valuation F)).preimage
      (continuous_const.mul (continuous_id.sub continuous_const))
  refine Filter.mem_of_superset (hU_open.mem_nhds
    (by change ((ϖ : F) ^ k)⁻¹ * (x - x) ∈ 𝒪[F]; rw [sub_self, mul_zero]; exact Subring.zero_mem _))
    fun y hy ↦ lt_of_le_of_lt ?_ hk
  let v := TauCeti.normalizedAbsoluteValue F
  have hdiff : absReal (y - x) ≤ (Nat.card 𝓀[F] : ℝ)⁻¹ ^ k := by
    have h2 : v (y - x) ≤ (Nat.card 𝓀[F] : ℚ≥0)⁻¹ ^ k := by
      rw [show y - x = (ϖ : F) ^ k * (((ϖ : F) ^ k)⁻¹ * (y - x)) by
        rw [mul_inv_cancel_left₀ (pow_ne_zero k ϖ.ne_zero)], map_mul, map_pow,
        show v (ϖ : F) = _ from normalizedAbsoluteValue_uniformizer hϖ]
      exact mul_le_of_le_one_right (pow_nonneg zero_le k)
        ((TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp hy)
    simpa only [absReal, NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_natCast] using
      (NNRat.cast_le (K := ℝ)).mpr h2
  refine le_trans ?_ hdiff; rw [Real.dist_eq, abs_le]
  have hle1 : absReal y ≤ max (absReal x) (absReal (y - x)) := by
    have hna := TauCeti.isNonarchimedean_normalizedAbsoluteValue x (y - x)
    rw [show x + (y - x) = y by ring] at hna
    simpa only [absReal, NNRat.cast_max] using (NNRat.cast_le (K := ℝ)).mpr hna
  have hle2 : absReal x ≤ max (absReal y) (absReal (y - x)) := by
    have hna := TauCeti.isNonarchimedean_normalizedAbsoluteValue y (-(y - x))
    rw [show y + -(y - x) = x by ring, normalizedAbsoluteValue_neg] at hna
    simpa only [absReal, NNRat.cast_max] using (NNRat.cast_le (K := ℝ)).mpr hna
  obtain ⟨hx0, hy0, hd0⟩ : 0 ≤ absReal x ∧ 0 ≤ absReal y ∧ 0 ≤ absReal (y - x) :=
    ⟨NNRat.cast_nonneg _, NNRat.cast_nonneg _, NNRat.cast_nonneg _⟩
  exact ⟨by rcases le_max_iff.mp hle2 with h | h <;> linarith,
    by rcases le_max_iff.mp hle1 with h | h <;> linarith⟩

private noncomputable def gl2Height (g : GL (Fin 2) F) : ℝ :=
  (max (max (absReal (g.val 0 0)) (absReal (g.val 0 1)))
    (max (absReal (g.val 1 0)) (absReal (g.val 1 1)))) ^ 2 / absReal (g.det : F)

private lemma continuous_gl2Height : Continuous (gl2Height (F := F)) := by
  have he : ∀ i j : Fin 2, Continuous (fun g : GL (Fin 2) F ↦ absReal (g.val i j)) :=
    fun i j ↦ continuous_absReal.comp (continuous_gl2_entry i j)
  have hdet : Continuous (fun g : GL (Fin 2) F ↦ absReal (g.det : F)) :=
    (funext fun g ↦ congrArg absReal (Matrix.det_fin_two g.val) :
      (fun g : GL (Fin 2) F ↦ absReal (g.det : F)) =
        fun g ↦ absReal (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0)) ▸
      continuous_absReal.comp (((continuous_gl2_entry 0 0).mul (continuous_gl2_entry 1 1)).sub
        ((continuous_gl2_entry 0 1).mul (continuous_gl2_entry 1 0)))
  refine Continuous.div ((((he 0 0).max (he 0 1)).max ((he 1 0).max (he 1 1))).pow 2) hdet fun g ↦
    ne_of_gt <| by rw [absReal]; exact_mod_cast
      (TauCeti.normalizedAbsoluteValue F).pos (Matrix.GeneralLinearGroup.det g).ne_zero

private lemma gl2Height_center_mul {z : GL (Fin 2) F} (hz : z ∈ Subgroup.center (GL (Fin 2) F))
    (g : GL (Fin 2) F) : gl2Height (z * g) = gl2Height g := by
  obtain ⟨c, rfl⟩ := (mem_center_gl2_iff z).mp hz
  have hc_pos : 0 < absReal (c : F) := by
    rw [absReal]; exact_mod_cast (TauCeti.normalizedAbsoluteValue F).pos c.ne_zero
  have he : ∀ i j : Fin 2, absReal ((scalarGL2 c * g).val i j) =
      absReal (c : F) * absReal (g.val i j) := fun i j ↦ by
    have h1 : (scalarGL2 c * g).val i j = (c : F) * g.val i j := by
      fin_cases i <;> fin_cases j <;> simp [scalarGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [absReal, h1, map_mul, NNRat.cast_mul]
  have hdet : absReal ((scalarGL2 c * g).det : F) = absReal (c : F) ^ 2 * absReal (g.det : F) := by
    have h1 : ((scalarGL2 c * g).det : F) = (c : F) ^ 2 * (g.det : F) := by
      change (scalarGL2 c * g).val.det = (c : F) ^ 2 * g.val.det
      rw [Units.val_mul, Matrix.det_mul, Matrix.det_fin_two]; simp [scalarGL2, diagGL2, sq]
    rw [absReal, h1, map_mul, map_pow, NNRat.cast_mul, NNRat.cast_pow]; rfl
  simp only [gl2Height, he, hdet, ← mul_max_of_nonneg _ _ hc_pos.le, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hc_pos.ne')

private lemma gl2Height_diagUniformizer_pow {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ)
    (r : ℕ) : gl2Height (diagGL2 (ϖ ^ r) 1) = (Nat.card 𝓀[F] : ℝ) ^ r := by
  have hq_ge : (1 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := by
    exact_mod_cast le_of_lt (one_lt_card_residueField (F := F))
  have hϖ_abs : absReal ((ϖ ^ r : Fˣ) : F) = (Nat.card 𝓀[F] : ℝ)⁻¹ ^ r := by
    simp only [absReal, Units.val_pow_eq_pow_val, map_pow, normalizedAbsoluteValue_uniformizer hϖ,
      NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_natCast]
  have hle1 : ((Nat.card 𝓀[F] : ℝ) ^ r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hq_ge)
  have h01 : absReal (0 : F) = 0 ∧ absReal (1 : F) = 1 := by simp [absReal]
  rw [gl2Height, show ((diagGL2 (ϖ ^ r) 1).det : F) = ((ϖ ^ r : Fˣ) : F) by
    change (diagGL2 (ϖ ^ r) 1).val.det = _; rw [Matrix.det_fin_two]; simp [diagGL2]]
  simp only [diagGL2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Units.val_one, h01.1, h01.2, hϖ_abs, inv_pow]
  rw [max_eq_left (inv_nonneg.mpr (pow_nonneg (by linarith) r)),
    max_eq_right (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right hle1, one_pow, div_inv_eq_mul, one_mul]

private lemma isClosed_center_gl2 :
    IsClosed (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) :=
  (Set.ext fun z ↦ by simp [Subgroup.mem_center_iff] :
      (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) =
        ⋂ g : GL (Fin 2) F, {z : GL (Fin 2) F | g * z = z * g}) ▸ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma smoothAverage_unipotent_mono {V : Type w} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin 2) F) V} (hπ : π.IsSmooth) {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) {i j : ℕ} (hij : i ≤ j) {w : V}
    (hw : Representation.smoothAverage (π.comp (borelN F).subtype) (hπ.comp_subtype (borelN F))
      (unipotentOpenSubgroup ϖ i) (isCompact_unipotentOpenSubgroup ϖ i) w = 0) :
    Representation.smoothAverage (π.comp (borelN F).subtype) (hπ.comp_subtype (borelN F))
      (unipotentOpenSubgroup ϖ j) (isCompact_unipotentOpenSubgroup ϖ j) w = 0 := by
  rw [← LinearMap.mem_ker, Representation.ker_smoothAverage, ← Coinvariants.mk_eq_zero]
  have hz : Coinvariants.mk ((π.comp (borelN F).subtype).comp
      (unipotentOpenSubgroup ϖ i).toSubgroup.subtype) w = 0 := (Coinvariants.mk_eq_zero _).mpr
    (Representation.mem_coinvariantsKer_of_smoothAverage_eq_zero _ _ _ _ hw)
  exact (by simpa only [Coinvariants.lift_mk, map_zero] using congrArg (Coinvariants.lift _
    (Coinvariants.mk ((π.comp (borelN F).subtype).comp
      (unipotentOpenSubgroup ϖ j).toSubgroup.subtype))
    (fun g ↦ LinearMap.ext fun x ↦ (Coinvariants.mk_eq_iff _).mpr
      (Coinvariants.sub_mem_ker (ρ := (π.comp (borelN F).subtype).comp
        (unipotentOpenSubgroup ϖ j).toSubgroup.subtype)
        ⟨g.1, unipotentOpenSubgroup_mono hϖ hij g.2⟩ x))) hz)

private lemma compactModCenter_of_isSupercuspidalGL2 {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) F) V) (hsc : IsSupercuspidalGL2 π)
    (v : V) (φ : π.dual.smoothSubmodule) :
    ∃ C : Set (GL (Fin 2) F), IsCompact C ∧
      Function.support (smoothMatrixCoeff π v φ) ⊆
        (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * C := by
  have hπ : π.IsSmooth := hsc.1; obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  let Nα := unipotentOpenSubgroup ϖ
  have hdir : ∀ i j, ∃ r, Nα i ≤ Nα r ∧ Nα j ≤ Nα r := fun i j ↦
    ⟨max i j, unipotentOpenSubgroup_mono hϖ (le_max_left i j),
      unipotentOpenSubgroup_mono hϖ (le_max_right i j)⟩
  obtain ⟨K₁, hK₁⟩ := Representation.isSmooth_iff.mp hπ v
  obtain ⟨K₂, hK₂⟩ := Representation.isSmooth_iff.mp π.isSmooth_smoothDual φ
  obtain ⟨m, _, hmle⟩ := exists_congrOpenSubgroup_le hϖ (K₁ ⊓ K₂)
  let Km := congrOpenSubgroup ϖ m; let K₀ := integralOpenSubgroup F 2
  have hKm_v : ∀ x ∈ Km, π x v = v := fun x hx ↦ hK₁ x (hmle hx).1
  have hKm_φ : ∀ x ∈ Km, π.smoothDual x φ = φ := fun x hx ↦ hK₂ x (hmle hx).2
  have hK₀_comp : IsCompact (K₀ : Set (GL (Fin 2) F)) :=
    (congrArg SetLike.coe (integralOpenSubgroup_toSubgroup (F := F) 2)).symm ▸
      isCompact_integralSubgroup (F := F) 2
  let Km₀ := Km.toSubgroup.subgroupOf K₀.toSubgroup
  have _ : Km₀.FiniteIndex := Representation.finiteIndex_of_isOpen_subgroup hK₀_comp Km₀
    (Km.isOpen.preimage continuous_subtype_val)
  have _ : Finite (K₀.toSubgroup ⧸ Km₀) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (K₀.toSubgroup ⧸ Km₀) := Fintype.ofFinite _
  let repK : (K₀.toSubgroup ⧸ Km₀) → GL (Fin 2) F := fun q ↦ (Quotient.out q : K₀.toSubgroup).1
  have htop := (Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top _ _ _).mp hsc.2
  choose kq hkq using fun q : K₀.toSubgroup ⧸ Km₀ ↦
    (Representation.mem_jacquetSubmodule_iff_exists_smoothAverage_eq_zero Nα hdir
      (isCompact_unipotentOpenSubgroup ϖ) (iUnion_unipotentOpenSubgroup hϖ) hπ
      (π (repK q) v)).mp (htop ▸ Submodule.mem_top)
  let k₀ : ℕ := Finset.univ.sup kq
  have hk₀ : ∀ q : K₀.toSubgroup ⧸ Km₀,
      Representation.smoothAverage (π.comp (borelN F).subtype) (hπ.comp_subtype (borelN F))
        (Nα k₀) (isCompact_unipotentOpenSubgroup ϖ k₀) (π (repK q) v) = 0 := fun q ↦
    smoothAverage_unipotent_mono hπ hϖ (Finset.le_sup (f := kq) (Finset.mem_univ q)) (hkq q)
  refine ⟨⋃ r ∈ Finset.range (k₀ + m), (integralSubgroup (Fin 2) 𝒪[F] : Set (GL (Fin 2) F)) *
      ({diagGL2 (ϖ ^ r) 1} * (integralSubgroup (Fin 2) 𝒪[F] : Set (GL (Fin 2) F))),
    (Finset.finite_toSet _).isCompact_biUnion fun _ _ ↦
      (isCompact_integralSubgroup 2).mul (isCompact_singleton.mul (isCompact_integralSubgroup 2)),
    fun g hg ↦ ?_⟩
  rw [Function.mem_support] at hg; obtain ⟨lam, hlam⟩ := exists_cartan_decomp hϖ g
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hlam
  let a₀ : ℤ := Multiplicative.toAdd lam.val 0; let a₁ : ℤ := Multiplicative.toAdd lam.val 1
  let r : ℕ := (a₀ - a₁).toNat; let z := scalarGL2 (ϖ ^ a₁)
  have hr_eq : (r : ℤ) = a₀ - a₁ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (lam.antitone (by decide : (0 : Fin 2) ≤ 1)))
  have hz_mem : z ∈ Subgroup.center (GL (Fin 2) F) := scalarGL2_mem_center _
  have hcart : cartanDiag ϖ lam.val = z * diagGL2 (ϖ ^ r) 1 := by
    apply Units.ext; ext i j; rw [coe_cartanDiag]; fin_cases i <;> fin_cases j
    · suffices (ϖ : F) ^ a₀ = (ϖ : F) ^ a₁ * (ϖ : F) ^ r by
        simpa [z, scalarGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two, a₀]
      rw [← zpow_natCast, ← zpow_add₀ ϖ.ne_zero, hr_eq, add_sub_cancel]
    all_goals simp [z, scalarGL2, diagGL2, Matrix.mul_apply, Fin.sum_univ_two, a₁]
  have hr_lt : r < k₀ + m := by
    by_contra hge; push Not at hge
    let k₂' : K₀.toSubgroup := ⟨k₂, (mem_integralOpenSubgroup_iff 2 k₂).mpr hk₂⟩
    let q : K₀.toSubgroup ⧸ Km₀ := QuotientGroup.mk k₂'
    have hu₂ : (repK q)⁻¹ * k₂ ∈ Km :=
      (QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q)) :
        (Quotient.out q : K₀.toSubgroup)⁻¹ * k₂' ∈ Km₀)
    let a_r := diagGL2 (ϖ ^ r) 1; let g₀ := k₁ * z * a_r
    let ψ : V →ₗ[ℂ] ℂ := (φ : Module.Dual ℂ V).comp (π g₀)
    have hψ_inv : ∀ u : Nα k₀, ∀ w : V, ψ (π u.1.1 w) = ψ w := fun u w ↦ by
      have hu_int : (ϖ : F) ^ k₀ * u.1.1.val 0 1 ∈ 𝒪[F] := u.2
      have hconj_Km : a_r * u.1.1 * a_r⁻¹ ∈ Km := by
        rw [show a_r * u.1.1 * a_r⁻¹ = unipotentUpperGL2 ((ϖ : F) ^ r * u.1.1.val 0 1) by
          conv_lhs => rw [eq_unipotentUpperGL2_of_mem_borelN u.1.2]
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [a_r, diagGL2, unipotentUpperGL2, Matrix.mul_apply, Fin.sum_univ_two]]
        refine unipotentUpperGL2_mem_congrOpenSubgroup ϖ m ?_ ?_
        · rw [show (ϖ : F) ^ r = (ϖ : F) ^ (r - k₀) * (ϖ : F) ^ k₀ by
            rw [← pow_add, Nat.sub_add_cancel (le_trans (Nat.le_add_right k₀ m) hge)], mul_assoc]
          exact Subring.mul_mem _ (Subring.pow_mem _ (uniformizer_mem_integer hϖ) _) hu_int
        · rw [← mul_assoc,
            show ((ϖ : F) ^ m)⁻¹ * (ϖ : F) ^ r = (ϖ : F) ^ (r - m - k₀) * (ϖ : F) ^ k₀ by
              rw [show (ϖ : F) ^ r = (ϖ : F) ^ m * ((ϖ : F) ^ (r - m - k₀) * (ϖ : F) ^ k₀) by
                rw [← pow_add, ← pow_add]; congr 1; omega,
                inv_mul_cancel_left₀ (pow_ne_zero m ϖ.ne_zero)], mul_assoc]
          exact Subring.mul_mem _ (Subring.pow_mem _ (uniformizer_mem_integer hϖ) _) hu_int
      let h_el := k₁ * (a_r * u.1.1 * a_r⁻¹) * k₁⁻¹
      have hcomm : g₀ * u.1.1 = h_el * g₀ := by
        have hzc := (Subgroup.mem_center_iff.mp hz_mem (a_r * u.1.1 * a_r⁻¹)).symm
        calc k₁ * z * a_r * u.1.1 = k₁ * (z * (a_r * u.1.1 * a_r⁻¹)) * a_r := by group
          _ = k₁ * (a_r * u.1.1 * a_r⁻¹ * z) * a_r := by rw [hzc]
          _ = h_el * g₀ := by simp only [h_el, g₀]; group
      change (φ : Module.Dual ℂ V) (π g₀ (π u.1.1 w)) = (φ : Module.Dual ℂ V) (π g₀ w)
      rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp]
      simpa only [Representation.smoothDual_apply_apply, inv_inv] using
        congrArg (fun ξ : π.dual.smoothSubmodule ↦ (ξ : Module.Dual ℂ V) (π g₀ w))
          (hKm_φ h_el⁻¹ (Km.inv_mem (conj_mem_congrOpenSubgroup ϖ m hk₁ hconj_Km)))
    apply hg; rw [smoothMatrixCoeff_apply, hcart,
      show k₁ * (z * a_r) * k₂ = g₀ * repK q * ((repK q)⁻¹ * k₂) by simp only [g₀]; group,
      map_mul, mul_apply_eq_comp, hKm_v _ hu₂, map_mul, mul_apply_eq_comp]
    have hzero : Coinvariants.mk ((π.comp (borelN F).subtype).comp (Nα k₀).toSubgroup.subtype)
        (π (repK q) v) = 0 := (Coinvariants.mk_eq_zero _).mpr
      (Representation.mem_coinvariantsKer_of_smoothAverage_eq_zero _ _ _ _ (hk₀ q))
    exact (by simpa only [Coinvariants.lift_mk, map_zero] using
      congrArg (Coinvariants.lift _ ψ (fun u ↦ LinearMap.ext (hψ_inv u))) hzero :
        ψ (π (repK q) v) = 0)
  refine ⟨z, hz_mem, k₁ * diagGL2 (ϖ ^ r) 1 * k₂, Set.mem_iUnion₂.mpr ⟨r,
    Finset.mem_range.mpr hr_lt,
    ⟨k₁, hk₁, diagGL2 (ϖ ^ r) 1 * k₂, ⟨diagGL2 (ϖ ^ r) 1, rfl, k₂, hk₂, rfl⟩, by group⟩⟩, ?_⟩
  dsimp only; rw [hcart, ← mul_assoc, ← mul_assoc, ← Subgroup.mem_center_iff.mp hz_mem k₁]; group

private lemma isSupercuspidalGL2_of_compactModCenter {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) F) V) (hadm : π.IsAdmissible)
    (hsupp : ∀ (v : V) (φ : π.dual.smoothSubmodule), ∃ C : Set (GL (Fin 2) F), IsCompact C ∧
      Function.support (smoothMatrixCoeff π v φ) ⊆
        (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * C) : IsSupercuspidalGL2 π := by
  have hπ : π.IsSmooth := hadm.isSmooth; obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  refine ⟨hπ, ?_⟩; by_contra hnotsc
  rw [Representation.isSupercuspidalAlong_iff, not_subsingleton_iff_nontrivial] at hnotsc
  let qN := Coinvariants.mk (π.comp (borelN F).subtype)
  obtain ⟨x, hx⟩ := exists_ne (0 : Coinvariants (π.comp (borelN F).subtype))
  induction x using Coinvariants.induction_on with | h v => ?_
  obtain ⟨K₁, hK₁⟩ := Representation.isSmooth_iff.mp hπ v
  obtain ⟨m, hm1, hmle⟩ := exists_congrOpenSubgroup_le hϖ K₁
  let Km := congrOpenSubgroup ϖ m; have hKm_comp := isCompact_congrOpenSubgroup ϖ m
  have hKm_v : ∀ x ∈ Km, π x v = v := fun x hx ↦ hK₁ x (hmle hx)
  have _ := hadm.finite_invariants Km hKm_comp
  let U := LinearMap.range (qN.comp (invariants (π.comp Km.toSubgroup.subtype)).subtype)
  have _ : Module.Finite ℂ U := Module.Finite.range _
  let b := Module.finBasis ℂ U; let avgKm := Representation.smoothAverage π hπ Km hKm_comp
  let toU : V →ₗ[ℂ] U :=
    { toFun w := ⟨qN (avgKm w),
        ⟨⟨avgKm w, Representation.smoothAverage_mem_invariants π hπ Km hKm_comp w⟩, rfl⟩⟩
      map_add' _ _ := Subtype.ext (by simp only [map_add]; rfl)
      map_smul' _ _ := Subtype.ext (by simp only [map_smul, RingHom.id_apply]; rfl) }
  let φi : Fin (Module.finrank ℂ U) → π.dual.smoothSubmodule := fun i ↦
    ⟨(b.coord i).comp toU, ⟨Km, fun k hk ↦ LinearMap.ext fun w ↦ by
      change b.coord i (toU (π k⁻¹ w)) = b.coord i (toU w)
      congr 1; apply Subtype.ext; change qN (avgKm (π k⁻¹ w)) = qN (avgKm w)
      rw [Representation.smoothAverage_ρ_apply π hπ Km hKm_comp (Km.inv_mem hk) w]⟩⟩
  have hqN_avg : ∀ r : ℕ, qN (avgKm (π (diagGL2 (ϖ ^ r) 1) v)) =
      qN (π (diagGL2 (ϖ ^ r) 1) v) := fun r ↦ by
    let a_r := diagGL2 (ϖ ^ r) 1
    have hpoint : ∀ k ∈ Km, qN (π k (π a_r v)) = qN (π a_r v) := fun k hk ↦ by
      obtain ⟨u, t, l, huN, htKm, ht01, ht10, hlKm, hl00, hl01, hl11, rfl⟩ :=
        exists_iwahori_decomp_congrOpenSubgroup hϖ hm1 hk
      have hconj_t : a_r⁻¹ * t * a_r = t := by
        rw [mul_assoc, inv_mul_eq_iff_eq_mul]; apply Units.ext; ext i j
        fin_cases i <;> fin_cases j <;>
          simp [a_r, diagGL2, Matrix.mul_apply, Fin.sum_univ_two, ht01, ht10, mul_comm]
      have hconj_l : a_r⁻¹ * l * a_r ∈ Km := by
        rw [show a_r⁻¹ * l * a_r = unipotentLowerGL2 ((ϖ : F) ^ r * l.val 1 0) by
          conv_lhs => rw [show l = unipotentLowerGL2 (l.val 1 0) from Units.ext <| by
            ext i j; fin_cases i <;> fin_cases j <;> simp [unipotentLowerGL2, hl00, hl01, hl11]]
          apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;>
            simp [a_r, diagGL2, unipotentLowerGL2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]]
        have hp : (ϖ : F) ^ r ∈ 𝒪[F] := Subring.pow_mem _ (uniformizer_mem_integer hϖ) r
        have hl10 : ((ϖ : F) ^ m)⁻¹ * l.val 1 0 ∈ 𝒪[F] := by simpa using hlKm.2 1 0
        exact unipotentLowerGL2_mem_congrOpenSubgroup ϖ m
          (Subring.mul_mem _ hp ((mem_integralSubgroup_iff.mp hlKm.1).1 1 0))
          (by rw [mul_left_comm]; exact Subring.mul_mem _ hp hl10)
      have htl : a_r⁻¹ * (t * l) * a_r ∈ Km := by
        rw [show a_r⁻¹ * (t * l) * a_r = (a_r⁻¹ * t * a_r) * (a_r⁻¹ * l * a_r) by group, hconj_t]
        exact Km.mul_mem htKm hconj_l
      rw [show π (u * t * l) (π a_r v) = π u (π a_r v) by
        rw [← mul_apply_eq_comp, ← map_mul,
          show (u * t * l) * a_r = u * a_r * (a_r⁻¹ * (t * l) * a_r) by group,
          map_mul, mul_apply_eq_comp, hKm_v _ htl, map_mul, mul_apply_eq_comp]]
      exact (Coinvariants.mk_eq_iff (ρ := π.comp (borelN F).subtype)).mpr
        (Coinvariants.sub_mem_ker (ρ := π.comp (borelN F).subtype) ⟨u, huN⟩ (π a_r v))
    obtain ⟨U_v, hU_v⟩ := Representation.isSmooth_iff.mp hπ (π a_r v)
    let H₀ := U_v.toSubgroup.subgroupOf Km.toSubgroup; let H := H₀.normalCore
    have _ : H.Normal := Subgroup.normalCore_normal H₀
    have _ := Representation.finiteIndex_normalCore_of_isOpen_subgroup hKm_comp H₀
      (U_v.isOpen.preimage continuous_subtype_val)
    let _ : Fintype (Km.toSubgroup ⧸ H) := Fintype.ofFinite _
    have hH_fix : π a_r v ∈ invariants ((π.comp Km.toSubgroup.subtype).comp H.subtype) :=
      fun x ↦ hU_v x.1.1 (Subgroup.normalCore_le H₀ x.2)
    rw [Representation.smoothAverage_eq_of_fintype_quotient π hπ Km hKm_comp H hH_fix,
      map_smul, map_sum,
      show ∑ q : Km.toSubgroup ⧸ H, qN ((Representation.quotientToInvariants
          (π.comp Km.toSubgroup.subtype) H q ⟨π a_r v, hH_fix⟩ : invariants _) : V) =
          ∑ _q : Km.toSubgroup ⧸ H, qN (π a_r v) from
        Finset.sum_congr rfl fun q _ ↦ QuotientGroup.induction_on q fun k ↦ hpoint k.1 k.2,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  have hqN_ne : ∀ r : ℕ, qN (π (diagGL2 (ϖ ^ r) 1) v) ≠ 0 := fun r h0 ↦ by
    have hv_mem := Representation.ρ_mem_jacquetSubmodule π
      ⟨(diagGL2 (ϖ ^ r) 1)⁻¹, (borelP F).inv_mem (diagGL2_mem_borelP _ _)⟩
      ((Coinvariants.mk_eq_zero _).mp h0)
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at hv_mem
    exact hx ((Coinvariants.mk_eq_zero _).mpr hv_mem)
  choose Ci hCi_comp hCi_supp using fun i : Fin (Module.finrank ℂ U) ↦ hsupp v (φi i)
  have har_mem : ∀ r : ℕ, diagGL2 (ϖ ^ r) 1 ∈
      (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * ⋃ i, Ci i := fun r ↦ by
    have hex_i : ∃ i, b.coord i (toU (π (diagGL2 (ϖ ^ r) 1) v)) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : qN (avgKm (π (diagGL2 (ϖ ^ r) 1) v)) = 0 := congrArg Subtype.val
        (b.ext_elem (x := toU (π (diagGL2 (ϖ ^ r) 1) v)) (y := 0) fun i ↦ by
          simpa only [Module.Basis.coord_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
            using hall i)
      rw [hqN_avg r] at h0; exact hqN_ne r h0
    obtain ⟨i, hi⟩ := hex_i; obtain ⟨z, hz, c, hc, heq⟩ := hCi_supp i hi
    exact ⟨z, hz, c, Set.mem_iUnion.mpr ⟨i, hc⟩, heq⟩
  obtain ⟨c₀, _, hc₀_max⟩ := (isCompact_iUnion hCi_comp).exists_isMaxOn
    (by obtain ⟨_, _, c, hc, _⟩ := har_mem 0; exact ⟨c, hc⟩) continuous_gl2Height.continuousOn
  have hbound : ∀ r : ℕ, (Nat.card 𝓀[F] : ℝ) ^ r ≤ gl2Height c₀ := fun r ↦ by
    obtain ⟨z, hz, c, hc, heq⟩ := har_mem r
    rw [← gl2Height_diagUniformizer_pow hϖ r, ← heq, gl2Height_center_mul hz c]; exact hc₀_max hc
  have hq2 : (2 : ℝ) ≤ (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast one_lt_card_residueField (F := F)
  obtain ⟨r, hr⟩ := exists_nat_gt (gl2Height c₀)
  exact not_lt_of_ge (hbound r) (hr.trans <| (by exact_mod_cast Nat.lt_two_pow_self (n := r) :
    (r : ℝ) < (2 : ℝ) ^ r).trans_le (by gcongr))
end GL2Helpers
section SupercuspidalMain

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- **Supercuspidality criterion for `GL₂(F)`**: an admissible smooth complex representation `π` of
`GL₂(F)` over a nonarchimedean local field `F` is supercuspidal (its Borel Jacquet module
vanishes) if and only if every smooth matrix coefficient `smoothMatrixCoeff π v φ` has compact
support modulo the center `Z(GL₂(F))`. -/
theorem supercuspidal_iff_allJacquetZero_coeff {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin 2) F) V) (hadm : π.IsAdmissible) :
    IsSupercuspidalGL2 π ↔ ∀ (v : V) (φ : π.dual.smoothSubmodule),
      ∃ C : Set (GL (Fin 2) F), IsCompact C ∧ Function.support (smoothMatrixCoeff π v φ) ⊆
        (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * C :=
  ⟨compactModCenter_of_isSupercuspidalGL2 π, isSupercuspidalGL2_of_compactModCenter π hadm⟩

/-- Compactness modulo the center `Z(GL₂(F))` of a subset `S ⊆ GL₂(F)` is equivalent to
compactness of the closure of its image in the quotient `GL₂(F) ⧸ Z(GL₂(F))`. -/
theorem compactModCenter_iff_isCompact_closure_quotient (S : Set (GL (Fin 2) F)) :
    (∃ C : Set (GL (Fin 2) F),
        IsCompact C ∧ S ⊆ (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * C) ↔
      IsCompact (closure (QuotientGroup.mk '' S :
        Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)))) := by
  let Z := Subgroup.center (GL (Fin 2) F)
  have _ : IsClosed (Z : Set (GL (Fin 2) F)) := isClosed_center_gl2
  refine ⟨fun ⟨C, hC, hSC⟩ ↦ ?_, fun hKq ↦ ?_⟩
  · have hC_img : IsCompact (QuotientGroup.mk '' C : Set (GL (Fin 2) F ⧸ Z)) :=
      hC.image QuotientGroup.continuous_mk
    exact hC_img.of_isClosed_subset isClosed_closure (closure_minimal (by
      rintro _ ⟨g, hg, rfl⟩; obtain ⟨z, hz, c, hc, rfl⟩ := hSC hg
      exact ⟨c, hc, QuotientGroup.eq.mpr <| by
        simpa [← Subgroup.mem_center_iff.mp hz c] using hz⟩) hC_img.isClosed)
  · let K₀ := integralOpenSubgroup F 2; let K₀s : Set (GL (Fin 2) F) := K₀
    have hK₀_comp : IsCompact (K₀ : Set (GL (Fin 2) F)) :=
      (congrArg SetLike.coe (integralOpenSubgroup_toSubgroup (F := F) 2)).symm ▸
        isCompact_integralSubgroup (F := F) 2
    obtain ⟨s, hs⟩ := hKq.elim_finite_subcover
      (fun g : GL (Fin 2) F ↦ (QuotientGroup.mk '' (g • K₀s) : Set (GL (Fin 2) F ⧸ Z)))
      (fun g ↦ QuotientGroup.isOpenMap_coe _ (K₀.isOpen.smul g))
      (fun x _ ↦ let ⟨g, hg⟩ := QuotientGroup.mk_surjective x
        Set.mem_iUnion.mpr ⟨g, ⟨g, ⟨1, K₀.one_mem, mul_one g⟩, hg⟩⟩)
    refine ⟨⋃ g ∈ s, g • K₀s,
      (Finset.finite_toSet s).isCompact_biUnion fun g _ ↦ hK₀_comp.smul g, fun x hx ↦ ?_⟩
    obtain ⟨g, hg, c, hc, hcx⟩ := Set.mem_iUnion₂.mp (hs (subset_closure ⟨x, hx, rfl⟩))
    have h1 : c⁻¹ * x ∈ Z := QuotientGroup.eq.mp hcx
    have hcz : x * c⁻¹ ∈ Z := by
      rwa [show x * c⁻¹ = c⁻¹ * x by
        rw [show x * c⁻¹ = c * (c⁻¹ * x) * c⁻¹ by group, Subgroup.mem_center_iff.mp h1 c]; group]
    exact ⟨x * c⁻¹, hcz, c, Set.mem_iUnion₂.mpr ⟨g, hg, hc⟩, by group⟩

/-- Equivalent formulation of `supercuspidal_iff_allJacquetZero_coeff` using compactness of the
closure of the image of the matrix-coefficient support in `GL₂(F) ⧸ Z(GL₂(F))`. -/
theorem supercuspidal_iff_isCompact_closure_quotient_coeff {V : Type w} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GL (Fin 2) F) V) (hadm : π.IsAdmissible) :
    IsSupercuspidalGL2 π ↔ ∀ (v : V) (φ : π.dual.smoothSubmodule), IsCompact (closure
      (QuotientGroup.mk '' Function.support (smoothMatrixCoeff π v φ) :
        Set (GL (Fin 2) F ⧸ Subgroup.center (GL (Fin 2) F)))) := by
  rw [supercuspidal_iff_allJacquetZero_coeff π hadm]
  exact forall₂_congr fun _ _ ↦ compactModCenter_iff_isCompact_closure_quotient _
end SupercuspidalMain
end SupercuspidalGL2

/-! ## Section 4: Idempotent Hecke Algebra Correspondence -/

section HeckeCorrespondence
section HeckeTypes
variable (k : Type u) (G : Type v) [Field k] [Group G] [TopologicalSpace G] (K : OpenSubgroup G)

/-- Bundled representative for a smooth irreducible `k`-linear representation of `G` with
nontrivial `K`-invariants, living in universe `max u v`. -/
structure SmoothIrrRep where
  /-- Underlying `k`-vector space. -/
  Carrier : Type (max u v)
  /-- Additive group structure on `Carrier`. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- `k`-module structure on `Carrier`. -/
  [module : Module k Carrier]
  /-- The representation `G →* Carrier →ₗ[k] Carrier`. -/
  rep : Representation k G Carrier
  /-- Smoothness of `rep`. -/
  isSmooth : rep.IsSmooth
  /-- Irreducibility of `rep`. -/
  [isIrreducible : rep.IsIrreducible]
  /-- Nontriviality of the `K`-invariant subspace. -/
  [nontrivialInvariants : Nontrivial (invariants (rep.comp K.toSubgroup.subtype))]

attribute [instance] SmoothIrrRep.addCommGroup SmoothIrrRep.module
  SmoothIrrRep.isIrreducible SmoothIrrRep.nontrivialInvariants

/-- Bundled representative for a simple left module over the Hecke algebra
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`, living in universe `max u v`. -/
structure HeckeSimpleMod [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] where
  /-- Underlying carrier type. -/
  Carrier : Type (max u v)
  /-- Additive group structure on `Carrier`. -/
  [addCommGroup : AddCommGroup Carrier]
  /-- Left Hecke module structure on `Carrier`. -/
  [module : Module (𝕋 (⊤ : Submonoid G) K.toSubgroup k) Carrier]
  /-- Simplicity as a left Hecke module. -/
  [isSimple : IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k) Carrier]

attribute [instance] HeckeSimpleMod.addCommGroup HeckeSimpleMod.module HeckeSimpleMod.isSimple
private def smoothIrrSetoid : Setoid (SmoothIrrRep k G K) where
  r x y := Nonempty (x.rep.Equiv y.rep)
  iseqv :=
    ⟨fun x ↦ ⟨Representation.Equiv.refl x.rep⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of smooth irreducible `k`-linear representations of `G` with nontrivial
`K`-invariants. -/
def SmoothIrrClass : Type (max u v + 1) := Quotient (smoothIrrSetoid k G K)

private def heckeSimpleSetoid [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    Setoid (HeckeSimpleMod k G K) where
  r x y := Nonempty (x.Carrier ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k] y.Carrier)
  iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl _ _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of simple left modules over `𝕋 (⊤ : Submonoid G) K.toSubgroup k`. -/
def HeckeSimpleClass [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    Type (max u v + 1) := Quotient (heckeSimpleSetoid k G K)
end HeckeTypes
section ClassAPI
variable {k : Type u} {G : Type v} [Field k] [Group G] [TopologicalSpace G] {K : OpenSubgroup G}

/-- Quotient constructor for `SmoothIrrClass`. -/
def SmoothIrrClass.mk : SmoothIrrRep k G K → SmoothIrrClass k G K := Quotient.mk _

/-- Representative choice for `SmoothIrrClass`. -/
noncomputable def SmoothIrrClass.out : SmoothIrrClass k G K → SmoothIrrRep k G K := Quotient.out

/-- Equality criterion in `SmoothIrrClass`. -/
@[simp, grind =] theorem SmoothIrrClass.mk_eq_iff (x y : SmoothIrrRep k G K) :
    SmoothIrrClass.mk x = SmoothIrrClass.mk y ↔ Nonempty (x.rep.Equiv y.rep) :=
  Quotient.eq (r := smoothIrrSetoid k G K)

/-- Applying `mk` to `out` recovers the original class. -/
@[simp, grind =] theorem SmoothIrrClass.mk_out (c : SmoothIrrClass k G K) :
    SmoothIrrClass.mk c.out = c := Quotient.out_eq c

variable [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup]
/-- Quotient constructor for `HeckeSimpleClass`. -/
def HeckeSimpleClass.mk : HeckeSimpleMod k G K → HeckeSimpleClass k G K := Quotient.mk _

/-- Representative choice for `HeckeSimpleClass`. -/
noncomputable def HeckeSimpleClass.out (c : HeckeSimpleClass k G K) : HeckeSimpleMod k G K :=
  Quotient.out c

/-- Equality criterion in `HeckeSimpleClass`. -/
@[simp, grind =] theorem HeckeSimpleClass.mk_eq_iff (x y : HeckeSimpleMod k G K) :
    HeckeSimpleClass.mk x = HeckeSimpleClass.mk y ↔
      Nonempty (x.Carrier ≃ₗ[𝕋 (⊤ : Submonoid G) K.toSubgroup k] y.Carrier) :=
  Quotient.eq (r := heckeSimpleSetoid k G K)

/-- Applying `mk` to `out` recovers the original class. -/
@[simp, grind =] theorem HeckeSimpleClass.mk_out (c : HeckeSimpleClass k G K) :
    HeckeSimpleClass.mk c.out = c := Quotient.out_eq c
end ClassAPI

/-- Taking `K`-invariants defines the canonical map from isomorphism classes of smooth
irreducible `k`-representations of `G` with nontrivial `K`-invariants to isomorphism classes of
simple left modules over the idempotent Hecke algebra `𝕋 (⊤ : Submonoid G) K.toSubgroup k`. -/
noncomputable def idempotentHeckeAlgebraSimpleModulesMap {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    SmoothIrrClass k G K → HeckeSimpleClass k G K :=
  Quotient.lift (fun x : SmoothIrrRep k G K ↦
      have := Representation.isSimpleModule_hecke_invariants x.isSmooth K hK
      HeckeSimpleClass.mk ⟨invariants (x.rep.comp K.toSubgroup.subtype)⟩)
    (fun _ _ ⟨e⟩ ↦
      (HeckeSimpleClass.mk_eq_iff _ _).mpr ⟨e.invariantsHeckeLinearEquiv (K := K.toSubgroup)⟩)

/-- Evaluation of `idempotentHeckeAlgebraSimpleModulesMap` on a quotient class. -/
@[simp, grind =] theorem idempotentHeckeAlgebraSimpleModulesMap_mk {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] (x : SmoothIrrRep k G K)
    [IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (invariants (x.rep.comp K.toSubgroup.subtype))] :
    idempotentHeckeAlgebraSimpleModulesMap K hK (SmoothIrrClass.mk x) =
      HeckeSimpleClass.mk ⟨invariants (x.rep.comp K.toSubgroup.subtype)⟩ := by rfl

/-- **Idempotent Hecke algebra correspondence**: `idempotentHeckeAlgebraSimpleModulesMap K hK` is
a bijection between isomorphism classes of smooth irreducible `k`-representations of `G` with
nontrivial `K`-invariants and isomorphism classes of simple left modules over
`𝕋 (⊤ : Submonoid G) K.toSubgroup k`. -/
theorem idempotentHeckeAlgebra_simpleModules_bij {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    Function.Bijective (idempotentHeckeAlgebraSimpleModulesMap (k := k) K hK) := by
  refine ⟨fun c₁ c₂ h ↦ ?_, fun s ↦ ?_⟩
  · refine Quotient.inductionOn₂ c₁ c₂ (fun x y h ↦ (SmoothIrrClass.mk_eq_iff x y).mpr ?_) h
    exact (Representation.nonempty_equiv_iff_nonempty_invariants_heckeLinearEquiv
      x.isSmooth y.isSmooth K hK).mpr ((HeckeSimpleClass.mk_eq_iff _ _).mp h)
  · refine Quotient.inductionOn s fun m ↦ ?_
    obtain ⟨V, _, _, ρ, hρ, hirr, ⟨eM⟩, _⟩ :=
      Representation.exists_smooth_irreducible_invariants_heckeLinearEquiv.{v, u, max u v, max u v}
        (k := k) K hK m.Carrier
    have := IsSimpleModule.nontrivial (𝕋 (⊤ : Submonoid G) K.toSubgroup k) m.Carrier
    have := eM.toEquiv.nontrivial; have : ρ.IsIrreducible := hirr
    exact ⟨SmoothIrrClass.mk ⟨V, ρ, hρ⟩, (HeckeSimpleClass.mk_eq_iff _ _).mpr ⟨eM⟩⟩

/-- Canonical equivalence induced by `idempotentHeckeAlgebra_simpleModules_bij`. -/
noncomputable def idempotentHeckeAlgebraSimpleModulesEquiv {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] :
    SmoothIrrClass k G K ≃ HeckeSimpleClass k G K :=
  Equiv.ofBijective _ (idempotentHeckeAlgebra_simpleModules_bij K hK)

/-- Evaluation of `idempotentHeckeAlgebraSimpleModulesEquiv` agrees with
`idempotentHeckeAlgebraSimpleModulesMap`. -/
@[simp, grind =] theorem idempotentHeckeAlgebraSimpleModulesEquiv_apply {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] (c : SmoothIrrClass k G K) :
    idempotentHeckeAlgebraSimpleModulesEquiv K hK c =
      idempotentHeckeAlgebraSimpleModulesMap K hK c := by rfl

/-- Evaluation of `idempotentHeckeAlgebraSimpleModulesEquiv` on a quotient class. -/
@[grind =] theorem idempotentHeckeAlgebraSimpleModulesEquiv_mk {k : Type u} {G : Type v}
    [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    [IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup] (x : SmoothIrrRep k G K)
    [IsSimpleModule (𝕋 (⊤ : Submonoid G) K.toSubgroup k)
      (invariants (x.rep.comp K.toSubgroup.subtype))] :
    idempotentHeckeAlgebraSimpleModulesEquiv K hK (SmoothIrrClass.mk x) =
      HeckeSimpleClass.mk ⟨invariants (x.rep.comp K.toSubgroup.subtype)⟩ := by rfl
end HeckeCorrespondence

/-! ## Section 5: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete positive and negative witnesses for `smoothContragredient_admissibleBidual`: a
nontrivial admissible representation of `Multiplicative ℤ` that is reflexive (`ρ ≃ ρ̃̃`), alongside
the smooth non-admissible representation `trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)` which is not
reflexive. -/
theorem exists_nontrivial_smoothContragredient_admissibleBidual_witness :
    (∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
        (ρ : Representation ℚ (Multiplicative ℤ) V) (hρ : ρ.IsSmooth),
        ¬ ρ.IsTrivial ∧ Nonempty (ρ.Equiv ρ.smoothDual.smoothDual) ∧
          Function.Bijective (ρ.smoothEval hρ)) ∧
      (∃ hsm : (Representation.trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).IsSmooth,
        ¬ Nonempty ((Representation.trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).Equiv
          (Representation.trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).smoothDual.smoothDual) ∧
          ¬ Function.Bijective
            ((Representation.trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).smoothEval hsm)) := by
  have _ : NonarchimedeanGroup (Multiplicative ℤ) :=
    ⟨fun U hU ↦ ⟨⟨⊥, isOpen_discrete _⟩, fun x hx ↦ (hx : x = 1) ▸ mem_of_mem_nhds hU⟩⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨V, _, _, _, ρ, hadm, hntriv⟩ := Representation.exists_nontrivial_isAdmissible
    have hb := smoothContragredient_admissibleBidual hadm.isSmooth
    exact ⟨V, inferInstance, inferInstance, inferInstance, ρ, hadm.isSmooth, hntriv,
      hb.1.mpr hadm, hb.2.mpr hadm⟩
  · obtain ⟨hsm, hnotadm⟩ := Representation.not_isAdmissible_int_finsupp
    have hb := smoothContragredient_admissibleBidual hsm
    exact ⟨hsm, mt hb.1.mp hnotadm, mt hb.2.mp hnotadm⟩

/-- Concrete nontrivial witness for `jacquetCoinvariants_exactLeftAdjoint`: for the Borel
parabolic `P` of `GL₂(𝔽₂)`, the unipotent radical `unipotentRad P π` is nontrivial and the split
short exact sequence `0 → ℚ → ℚ × ℚ → ℚ → 0` in `Rep.Smooth ℚ (GL₂(𝔽₂))` is preserved by
`jacquetFunctor`. -/
theorem exists_nontrivial_jacquetCoinvariants_exactLeftAdjoint_witness :
    let G := GL (Fin 2) (ZMod 2)
    let P := AutomorphicForm.blockParabolicSubgroup AutomorphicForm.borelBlockPartitionTwo (ZMod 2)
    let M := AutomorphicForm.blockLeviSubgroup AutomorphicForm.borelBlockPartitionTwo (ZMod 2)
    let π := AutomorphicForm.blockLeviProj AutomorphicForm.borelBlockPartitionTwo (ZMod 2)
    ∃ (hπ : Function.Surjective π) (hπo : IsOpenMap π)
      (hδ : IsOpen ((1 : M →* ℚˣ).ker : Set M))
      (S : ShortComplex (Rep.Smooth.{0, 0, 0} ℚ G)),
      Nontrivial (unipotentRad P π) ∧
      Nontrivial S.X₁.obj.V ∧ Nontrivial S.X₂.obj.V ∧ Nontrivial S.X₃.obj.V ∧ S.ShortExact ∧
      ((jacquetFunctor.{0, 0, 0, 0} P π hπ hπo (1 : M →* ℚˣ) hδ).mapShortComplex.obj
        S).ShortExact := by
  intro G P M π
  have hsm : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
      (Representation.trivial ℚ G V).IsSmooth := fun _ _ _ ↦
    Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩
  let Q1 : Rep.Smooth.{0, 0, 0} ℚ G := ⟨Rep.trivial ℚ G ℚ, hsm ℚ⟩
  let Q2 : Rep.Smooth.{0, 0, 0} ℚ G := ⟨Rep.trivial ℚ G (ℚ × ℚ), hsm (ℚ × ℚ)⟩
  let f : Q1 ⟶ Q2 := ObjectProperty.homMk <|
    Rep.ofHom { toLinearMap := LinearMap.inl ℚ ℚ ℚ, isIntertwining' _ := rfl }
  let g : Q2 ⟶ Q1 := ObjectProperty.homMk <|
    Rep.ofHom { toLinearMap := LinearMap.snd ℚ ℚ ℚ, isIntertwining' _ := rfl }
  let S : ShortComplex (Rep.Smooth.{0, 0, 0} ℚ G) :=
    ShortComplex.mk f g (ObjectProperty.hom_ext _ (Rep.Hom.ext (by ext; rfl)))
  let U := (ObjectProperty.ι (fun X : Rep.{0} ℚ G ↦ X.ρ.IsSmooth)) ⋙
    forget₂ (Rep.{0} ℚ G) (ModuleCat.{0} ℚ)
  have hS : S.ShortExact :=
    ShortExact.reflects_shortExact_of_faithful U (ShortComplex.ShortExact.mk'
      ((ShortComplex.moduleCat_exact_iff (S.map U)).mpr
        fun (p : ℚ × ℚ) hy ↦ ⟨p.1, Prod.ext rfl hy.symm⟩)
      ((ModuleCat.mono_iff_injective _).mpr fun _ _ h ↦ (Prod.mk.inj h).1)
      ((ModuleCat.epi_iff_surjective _).mpr fun y ↦ ⟨(0, y), rfl⟩))
  have hπ : Function.Surjective π := fun m ↦
    ⟨⟨m.1, AutomorphicForm.blockLeviSubgroup_le_parabolic _ _ m.2⟩,
      AutomorphicForm.blockLeviProj_inl _ m⟩
  have hπo : IsOpenMap π := fun _ _ ↦ isOpen_discrete _
  have hδ : IsOpen ((1 : M →* ℚˣ).ker : Set M) := isOpen_discrete _
  have hntN : Nontrivial (unipotentRad P π) :=
    ⟨⟨⟨unipotentUpperGL2 (1 : ZMod 2), unipotentUpperGL2_mem_borelN 1⟩, 1, fun h ↦
      one_ne_zero (congrArg (fun x : unipotentRad P π ↦ x.1.val 0 1) h : (1 : ZMod 2) = 0)⟩⟩
  have hJ := (jacquetCoinvariants_exactLeftAdjoint.{0, 0, 0, 0} (k := ℚ)
    P π hπ hπo 1 hδ).2
    (fun _ : PUnit ↦ (⊤ : OpenSubgroup (unipotentRad P π)))
    (fun _ _ ↦ ⟨(), le_rfl, le_rfl⟩) (fun _ ↦ (Set.toFinite _).isCompact)
    (Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨(), trivial⟩) S hS
  exact ⟨hπ, hπo, hδ, S, hntN, inferInstance, inferInstance, inferInstance, hS, hJ⟩

/-- Concrete nontrivial witness for `supercuspidal_iff_allJacquetZero_coeff`: over any
nonarchimedean local field `F`, the trivial representation `ℂ` of `GL₂(F)` is admissible,
non-supercuspidal, and admits a smooth matrix coefficient whose support is not compact modulo the
center. -/
theorem exists_nontrivial_gl2_admissible_not_supercuspidal_witness {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    let π := Representation.trivial ℂ (GL (Fin 2) F) ℂ
    Nontrivial ℂ ∧ π.IsAdmissible ∧ ¬ IsSupercuspidalGL2 π ∧
      ∃ (v : ℂ) (φ : π.dual.smoothSubmodule),
        ∀ C : Set (GL (Fin 2) F), IsCompact C →
          ¬ (Function.support (smoothMatrixCoeff π v φ) ⊆
            (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) * C) := by
  intro π
  have hadm : π.IsAdmissible := Representation.isAdmissible_of_finite
    (Representation.isSmooth_iff.mpr fun _ ↦ ⟨⊤, fun _ _ ↦ rfl⟩)
  have hnotsc : ¬ IsSupercuspidalGL2 π := fun hsc ↦ by
    have _ := Representation.isSupercuspidalAlong_iff.mp hsc.2
    have h1 : Coinvariants.lift (π.comp (borelN F).subtype) LinearMap.id (fun _ ↦ by ext; rfl)
        (Coinvariants.mk (π.comp (borelN F).subtype) (1 : ℂ)) = 0 := by
      rw [Subsingleton.elim (Coinvariants.mk _ (1 : ℂ)) 0, map_zero]
    rw [Coinvariants.lift_mk, LinearMap.id_apply] at h1; exact one_ne_zero h1
  have hnotall := mt (supercuspidal_iff_allJacquetZero_coeff π hadm).mpr hnotsc
  push Not at hnotall; exact ⟨inferInstance, hadm, hnotsc, hnotall⟩

/-- Concrete nontrivial witness for `idempotentHeckeAlgebra_simpleModules_bij`: for `G = ℤˣ` with
the discrete topology and `K = ⊥`, both `SmoothIrrClass ℚ ℤˣ K` and `HeckeSimpleClass ℚ ℤˣ K` are
nontrivial (distinguished by the trivial and sign representations). -/
theorem exists_nontrivial_idempotentHeckeAlgebra_simpleModules_bij_witness :
    ∃ (K : OpenSubgroup ℤˣ) (hK : IsCompact (K : Set ℤˣ)),
      let _ : IsHeckeTriple (⊤ : Submonoid ℤˣ) K.toSubgroup K.toSubgroup :=
        OpenSubgroup.isHeckeTriple_top K hK
      Nontrivial (SmoothIrrClass ℚ ℤˣ K) ∧ Nontrivial (HeckeSimpleClass ℚ ℤˣ K) := by
  let K : OpenSubgroup ℤˣ := ⟨⊥, isOpen_discrete _⟩
  have hK : IsCompact (K : Set ℤˣ) := (Set.toFinite _).isCompact
  let _ := OpenSubgroup.isHeckeTriple_top K hK
  let ρ₁ : Representation ℚ ℤˣ ℚ := Representation.trivial ℚ ℤˣ ℚ
  let ρ₂ : Representation ℚ ℤˣ ℚ :=
    { toFun u := ((u : ℤ) : ℚ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' u v := by ext; simp [mul_comm] }
  have hsm₁ : ρ₁.IsSmooth := Representation.isSmooth_iff.mpr fun _ ↦ ⟨K, fun _ _ ↦ rfl⟩
  have hsm₂ : ρ₂.IsSmooth := Representation.isSmooth_iff.mpr fun _ ↦
    ⟨K, fun g hg ↦ by rw [(hg : g = 1), map_one, one_apply_eq_self]⟩
  have hirr : ∀ (ρ : Representation ℚ ℤˣ ℚ), ρ.IsIrreducible := fun ρ ↦
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ one_ne_zero ((Submodule.mem_bot ℚ).mp
        (show (1 : ℚ) ∈ (⊥ : Subrepresentation ρ) by rw [h]; trivial))⟩
      eq_bot_or_eq_top := fun N ↦ (em (N = ⊥)).imp_right fun hN ↦ le_antisymm le_top fun y _ ↦ by
        obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ (0 : ℚ) := by
          by_contra h; push Not at h
          exact hN (le_antisymm (fun z hz ↦ (Submodule.mem_bot ℚ).mpr (h z hz)) bot_le)
        simpa [smul_eq_mul, mul_assoc, hx0] using N.toSubmodule.smul_mem (y * x⁻¹) hxN }
  have _ := hirr ρ₁; have _ := hirr ρ₂
  have hinv : ∀ (ρ : Representation ℚ ℤˣ ℚ),
      Nontrivial (invariants (ρ.comp K.toSubgroup.subtype)) := fun _ ↦
    ⟨⟨⟨1, fun x ↦ by have hx : x.1 = 1 := x.2; simp [hx]⟩,
      0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
  have _ := hinv ρ₁; have _ := hinv ρ₂
  have hne : SmoothIrrClass.mk (⟨ℚ, ρ₁, hsm₁⟩ : SmoothIrrRep ℚ ℤˣ K) ≠
      SmoothIrrClass.mk (⟨ℚ, ρ₂, hsm₂⟩ : SmoothIrrRep ℚ ℤˣ K) := fun heq ↦ by
    obtain ⟨e⟩ := (SmoothIrrClass.mk_eq_iff _ _).mp heq
    have hneg : e (1 : ℚ) = -(e (1 : ℚ)) := by
      simpa [ρ₁, ρ₂] using IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (-1 : ℤˣ) 1
    exact one_ne_zero (e.injective ((by linarith : e (1 : ℚ) = 0).trans (map_zero e).symm))
  have _ : Nontrivial (SmoothIrrClass ℚ ℤˣ K) := ⟨⟨_, _, hne⟩⟩
  exact ⟨K, hK, inferInstance,
    (idempotentHeckeAlgebraSimpleModulesEquiv (k := ℚ) K hK).symm.nontrivial⟩
end NonVacuityWitnesses
end RepresentationTheory.JacquetGreenSchurWeyl
