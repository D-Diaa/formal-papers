module

public import PaperLib.NumberTheory.ModularityLifting.DeformationBridges
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Continuous Adjoint Galois Cohomology and Mazur's $\Phi_p$ Finiteness Criterion

Under standard Lean axioms, this module constructs the continuous low-degree $k$-linear cochain,
cocycle, coboundary, and cohomology spaces $Z^i_{\mathrm{cont}}(G, M)$,
$B^i_{\mathrm{cont}}(G, M)$, and $H^i_{\mathrm{cont}}(G, M)$ ($i = 1, 2$) for a topological group
$G$ acting $k$-linearly with open stabilizers on a discrete $k$-vector space $M$ (including
`GaloisDeformation.AdjointModule ρ₀`), proves covariant functoriality, tensor-product compatibility
$H^2_{\mathrm{cont}}(G, M \otimes_k I) \simeq_k H^2_{\mathrm{cont}}(G, M) \otimes_k I$ for
finite-dimensional trivial $G$-modules $I$, discrete comparison with
`NumberTheory.FirstCohomology`, the exact coboundary dimension formula, Mazur's $\Phi_p$ finiteness
theorem (Mazur 1989, Section 1.1, Lemma 1 and Böckle 2013, Proposition 3.4), coprime-order
vanishing in degrees $1$ and $2$, and the countable-product $\Phi_p$ sharpness counterexample.

## Main declarations

* `isLocallyConstant_iff_continuous_bot`, `IsDiscreteContGModule`,
  `isDiscreteContGModule_iff_isOpen_stabilizer`,
  `isDiscreteContGModule_adjointModule_of_isOpen_ker`, `adjointModuleLinearEquivMatrix`,
  `finrank_adjointModule`, `instIsDiscreteContGModuleTensor`, `trivialDistribMulAction`.
* `contOneCochainSubmodule`, `contOneCocycleSubmodule`, `ContZ1`, `contOneCoboundaryLinearMap`,
  `contOneCoboundarySubmodule`, `ContB1`, `ContH1`, `contH1Mk`, `contTwoCocycleSubmodule`,
  `ContZ2`, `contD1LinearMap`, `contTwoCoboundarySubmodule`, `ContB2`, `ContH2`, `contH2Mk`.
* `contZ1Map`, `contH1Map`, `contH1EquivOfLinearEquiv`, `contZ2Map`, `contH2Map`,
  `contH2EquivOfLinearEquiv`, `lTensor_smul_comm`, `contH2TensorHom`, `contH2TensorEquiv`,
  `contH2TensorEquiv_naturality`, `contZ1DiscreteLinearEquiv`, `contH1DiscreteLinearEquiv`.
* `invariantsSubmodule`, `ker_contOneCoboundaryLinearMap`, `contH1_fourTerm_exact`,
  `finrank_contZ1_add_finrank_invariants`, `finite_contZ1_of_satisfiesMazurPhiP`,
  `moduleFinite_contZ1_of_satisfiesMazurPhiP`, `moduleFinite_contH1_of_satisfiesMazurPhiP`,
  `moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP`,
  `moduleFinite_contH1_adjointModule_of_satisfiesMazurPhiP`,
  `subsingleton_contH1_of_isUnit_card`, `subsingleton_contH2_of_isUnit_card`,
  `not_moduleFinite_contH1_pi_zmod_of_smul_eq_self`, `not_moduleFinite_contH1_pi_zmod`,
  `not_moduleFinite_contH1_adjointModule_pi_zmod`.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  16, Springer, 1989, Sections 1.1–1.2 and 1.6.
* G. Böckle, *Deformations of Galois representations*, in *Elliptic Curves, Hilbert Modular Forms
  and Galois Deformations*, Birkhäuser, 2013, Proposition 1.5 and Proposition 3.4.
-/

@[expose] public section

open scoped TensorProduct
open Matrix (GeneralLinearGroup)

namespace MazurDeformation

/-! ### 1. Discrete Continuous $G$-Modules and Adjoint Continuity -/

/-- Left scalar commutativity `SMulCommClass R G (AdjointModule ρ₀)` enabling `M ⊗[R] I`. -/
scoped instance instSMulCommClassScalarAdjointModule {R G n : Type*} [CommRing R] [Monoid G]
    [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R) :
    SMulCommClass R G (GaloisDeformation.AdjointModule ρ₀) :=
  ⟨fun c g x ↦ (smul_comm g c x).symm⟩

/-- `AdjointModule ρ₀` is nontrivial over any nontrivial ring when `n` is nonempty. -/
scoped instance instNontrivialAdjointModule {R G n : Type*} [CommRing R] [Nontrivial R]
    [Monoid G]
    [DecidableEq n] [Fintype n] [Nonempty n] (ρ₀ : G →* GeneralLinearGroup n R) :
    Nontrivial (GaloisDeformation.AdjointModule ρ₀) :=
  ⟨⟨0⟩, ⟨1⟩, fun h ↦ one_ne_zero (congrArg GaloisDeformation.AdjointModule.toMatrix h).symm⟩

/-- A map `f : X → Y` is locally constant iff it is continuous into `(Y, ⊥)`. -/
theorem isLocallyConstant_iff_continuous_bot {X Y : Type*} [TopologicalSpace X] (f : X → Y) :
    IsLocallyConstant f ↔ @Continuous X Y _ ⊥ f :=
  @IsLocallyConstant.iff_continuous X Y _ ⊥ (discreteTopology_bot Y) f

/-- A discrete continuous `G`-module `M` has locally constant orbit maps `g ↦ g • m`. -/
class IsDiscreteContGModule (G M : Type*) [TopologicalSpace G] [SMul G M] : Prop where
  /-- Every orbit map `g ↦ g • m` is locally constant on `G`. -/
  isLocallyConstant_smul : ∀ m : M, IsLocallyConstant (fun g : G ↦ g • m)

/-- Every point stabilizer `{g : G | g • m = m}` of a discrete continuous `G`-module is open. -/
theorem IsDiscreteContGModule.isOpen_stabilizer {G M : Type*} [TopologicalSpace G] [SMul G M]
    [IsDiscreteContGModule G M] (m : M) : IsOpen {g : G | g • m = m} :=
  (IsDiscreteContGModule.isLocallyConstant_smul m).isOpen_fiber m

/-- Over a topological group `G`, `IsDiscreteContGModule G M` holds iff every stabilizer is open. -/
theorem isDiscreteContGModule_iff_isOpen_stabilizer {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M] :
    IsDiscreteContGModule G M ↔ ∀ m : M, IsOpen {g : G | g • m = m} := by
  refine ⟨fun _ m ↦ IsDiscreteContGModule.isOpen_stabilizer (G := G) m,
    fun hstab ↦ ⟨fun m ↦ IsLocallyConstant.iff_isOpen_fiber.mpr fun y ↦ ?_⟩⟩
  by_cases hy : ∃ g₀ : G, g₀ • m = y
  · obtain ⟨g₀, rfl⟩ := hy
    have hpre : (fun g : G ↦ g • m) ⁻¹' {g₀ • m} =
        (fun g : G ↦ g₀⁻¹ * g) ⁻¹' {u : G | u • m = m} :=
      Set.ext fun g ↦
        ⟨fun (hg : g • m = g₀ • m) ↦ show (g₀⁻¹ * g) • m = m by rw [mul_smul, hg, inv_smul_smul],
         fun (hu : (g₀⁻¹ * g) • m = m) ↦ show g • m = g₀ • m by
          rw [← mul_inv_cancel_left g₀ g, mul_smul, hu]⟩
    rw [hpre]
    exact (hstab m).preimage (continuous_const.mul continuous_id)
  · have hpre : (fun g : G ↦ g • m) ⁻¹' {y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g (hg : g • m = y) ↦ hy ⟨g, hg⟩
    exact hpre ▸ isOpen_empty

/-- Over a topological group `G`, open stabilizers imply `IsDiscreteContGModule G M`. -/
theorem IsDiscreteContGModule.of_isOpen_stabilizer {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulAction G M] (hstab : ∀ m : M, IsOpen {g : G | g • m = m}) :
    IsDiscreteContGModule G M :=
  isDiscreteContGModule_iff_isOpen_stabilizer.mpr hstab

/-- Every action of a discrete topological space `G` is a discrete continuous `G`-module. -/
scoped instance instIsDiscreteContGModuleOfDiscrete {G M : Type*} [TopologicalSpace G]
    [DiscreteTopology G] [SMul G M] : IsDiscreteContGModule G M :=
  ⟨fun _ ↦ IsLocallyConstant.of_discrete _⟩

/-- Any trivial `G`-action (`∀ g m, g • m = m`) defines a discrete continuous `G`-module. -/
theorem IsDiscreteContGModule.of_smul_eq_self {G M : Type*} [TopologicalSpace G] [SMul G M]
    (htriv : ∀ (g : G) (m : M), g • m = m) : IsDiscreteContGModule G M :=
  ⟨fun m ↦ by
    rw [show (fun g : G ↦ g • m) = Function.const G m from funext fun g ↦ htriv g m]
    exact IsLocallyConstant.const m⟩

/-- On a topological group `G`, `f : G →* H` is locally constant iff `f.ker` is open in `G`. -/
theorem isLocallyConstant_monoidHom_iff_isOpen_ker {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] (f : G →* H) :
    IsLocallyConstant f ↔ IsOpen (f.ker : Set G) := by
  refine ⟨fun hf ↦ hf.isOpen_fiber 1, fun hker ↦ IsLocallyConstant.iff_isOpen_fiber.mpr fun y ↦ ?_⟩
  by_cases hy : ∃ g₀ : G, f g₀ = y
  · obtain ⟨g₀, rfl⟩ := hy
    have hpre : f ⁻¹' {f g₀} = (fun g : G ↦ g₀⁻¹ * g) ⁻¹' (f.ker : Set G) :=
      Set.ext fun g ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
          map_mul, map_inv, inv_mul_eq_one]
        exact eq_comm
    rw [hpre]
    exact hker.preimage (continuous_const.mul continuous_id)
  · have hpre : f ⁻¹' {y} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun g (hg : f g = y) ↦ hy ⟨g, hg⟩
    exact hpre ▸ isOpen_empty

/-- Locally constant `ρ₀ : G →* GL_n(R)` makes `AdjointModule ρ₀` a discrete continuous module. -/
theorem isDiscreteContGModule_adjointModule_of_isLocallyConstant {R G n : Type*} [CommRing R]
    [Monoid G] [TopologicalSpace G] [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n R} (hρ₀ : IsLocallyConstant ρ₀) :
    IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀) :=
  ⟨fun x ↦ hρ₀.comp fun u : GeneralLinearGroup n R ↦
    GaloisDeformation.AdjointModule.ofMatrix (u.val * x.toMatrix * u⁻¹.val)⟩

/-- Open-kernel `ρ₀ : G →* GL_n(R)` makes `AdjointModule ρ₀` a discrete continuous `G`-module. -/
theorem isDiscreteContGModule_adjointModule_of_isOpen_ker {R G n : Type*} [CommRing R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DecidableEq n] [Fintype n]
    {ρ₀ : G →* GeneralLinearGroup n R} (hρ₀ : IsOpen (ρ₀.ker : Set G)) :
    IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀) :=
  isDiscreteContGModule_adjointModule_of_isLocallyConstant
    ((isLocallyConstant_monoidHom_iff_isOpen_ker ρ₀).mpr hρ₀)

/-- The adjoint module of `1 : G →* GL_n(R)` is a discrete continuous `G`-module. -/
scoped instance instIsDiscreteContGModuleAdjointOne {R G n : Type*} [CommRing R] [Monoid G]
    [TopologicalSpace G] [DecidableEq n] [Fintype n] :
    IsDiscreteContGModule G
      (GaloisDeformation.AdjointModule (1 : G →* GeneralLinearGroup n R)) :=
  isDiscreteContGModule_adjointModule_of_isLocallyConstant (IsLocallyConstant.const 1)

/-- Underlying `R`-linear equivalence `GaloisDeformation.AdjointModule ρ₀ ≃ₗ[R] Matrix n n R`. -/
def adjointModuleLinearEquivMatrix {R G n : Type*} [CommRing R] [Monoid G] [DecidableEq n]
    [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R) :
    GaloisDeformation.AdjointModule ρ₀ ≃ₗ[R] Matrix n n R :=
  { toFun := fun x ↦ x.toMatrix, invFun := fun X ↦ ⟨X⟩, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Forward evaluation of `adjointModuleLinearEquivMatrix`. -/
@[simp] theorem adjointModuleLinearEquivMatrix_apply {R G n : Type*} [CommRing R] [Monoid G]
    [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R)
    (x : GaloisDeformation.AdjointModule ρ₀) :
    adjointModuleLinearEquivMatrix ρ₀ x = x.toMatrix := rfl

/-- Inverse evaluation of `adjointModuleLinearEquivMatrix`. -/
@[scoped simp] theorem adjointModuleLinearEquivMatrix_symm_apply {R G n : Type*} [CommRing R]
    [Monoid G] [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R)
    (X : Matrix n n R) :
    (adjointModuleLinearEquivMatrix ρ₀).symm X = GaloisDeformation.AdjointModule.ofMatrix X := rfl

/-- `GaloisDeformation.AdjointModule ρ₀` is a finitely generated `R`-module for finite `n`. -/
scoped instance instModuleFiniteAdjointModule {R G n : Type*} [CommRing R] [Monoid G]
    [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R) :
    Module.Finite R (GaloisDeformation.AdjointModule ρ₀) :=
  Module.Finite.equiv (adjointModuleLinearEquivMatrix ρ₀).symm

/-- Over a field `k`, `GaloisDeformation.AdjointModule ρ₀` has `k`-dimension `|n|^2`. -/
theorem finrank_adjointModule {k G n : Type*} [Field k] [Monoid G] [DecidableEq n] [Fintype n]
    (ρ₀ : G →* GeneralLinearGroup n k) :
    Module.finrank k (GaloisDeformation.AdjointModule ρ₀) = Fintype.card n ^ 2 := by
  rw [(adjointModuleLinearEquivMatrix ρ₀).finrank_eq, Module.finrank_matrix, Module.finrank_self,
    mul_one, sq]

/-- Tensoring a discrete continuous `G`-module `M` over `k` with `I` preserves continuity. -/
scoped instance instIsDiscreteContGModuleTensor {k G M I : Type*} [CommSemiring k] [Monoid G]
    [TopologicalSpace G] [AddCommMonoid M] [Module k M] [DistribMulAction G M]
    [SMulCommClass k G M] [IsDiscreteContGModule G M] [AddCommMonoid I] [Module k I] :
    IsDiscreteContGModule G (M ⊗[k] I) :=
  ⟨fun x ↦ TensorProduct.inductionOn x
    (fun m i ↦ (IsDiscreteContGModule.isLocallyConstant_smul m).comp fun m' ↦ m' ⊗ₜ[k] i)
    fun u v hu hv ↦ by
      rw [show (fun g : G ↦ g • (u + v)) = (fun g : G ↦ g • u) + (fun g : G ↦ g • v) from
        funext fun g ↦ smul_add g u v]
      exact hu.add hv⟩

/-- Equip an additive monoid `M` with the trivial `DistribMulAction` of `G` (opt-in `def`). -/
@[reducible] def trivialDistribMulAction (G M : Type*) [Monoid G] [AddCommMonoid M] :
    DistribMulAction G M where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

attribute [local instance] trivialDistribMulAction in
/-- Scalar commutativity for `trivialDistribMulAction`. -/
theorem trivialSMulCommClass (G R M : Type*) [Monoid G] [AddCommMonoid M] [SMul R M] :
    SMulCommClass G R M := ⟨fun _ _ _ ↦ rfl⟩

attribute [local instance] trivialDistribMulAction in
/-- `IsDiscreteContGModule` constructor for `trivialDistribMulAction`. -/
theorem trivialIsDiscreteContGModule (G M : Type*) [Monoid G] [TopologicalSpace G]
    [AddCommMonoid M] : IsDiscreteContGModule G M :=
  IsDiscreteContGModule.of_smul_eq_self fun _ _ ↦ rfl

/-! ### 2. Continuous Low-Degree $k$-Linear Cohomology (`ContZ1`, `ContH1`, `ContZ2`, `ContH2`) -/

/-- The `k`-submodule $C^1_{\mathrm{cont}}(G, M) \le (G \to M)$ of locally constant $1$-cochains. -/
def contOneCochainSubmodule (k G M : Type*) [Field k] [TopologicalSpace G] [AddCommGroup M]
    [Module k M] : Submodule k (G → M) where
  carrier := {f : G → M | IsLocallyConstant f}
  zero_mem' := IsLocallyConstant.zero
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.comp (c • ·)

/-- Membership in `contOneCochainSubmodule k G M` is `IsLocallyConstant`. -/
@[scoped simp]
theorem mem_contOneCochainSubmodule_iff {k G M : Type*} [Field k] [TopologicalSpace G]
    [AddCommGroup M] [Module k M] {f : G → M} :
    f ∈ contOneCochainSubmodule k G M ↔ IsLocallyConstant f := Iff.rfl

section DegreeOne

variable (k G M : Type*) [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- The `k`-submodule $Z^1_{\mathrm{cont}}(G, M) \le (G \to M)$ of continuous $1$-cocycles. -/
def contOneCocycleSubmodule : Submodule k (G → M) where
  carrier := {z : G → M | IsLocallyConstant z ∧ ∀ g h : G, z (g * h) = z g + g • z h}
  zero_mem' := ⟨IsLocallyConstant.zero, fun _ _ ↦ by simp⟩
  add_mem' hz₁ hz₂ := ⟨hz₁.1.add hz₂.1, fun g h ↦ by
    simp only [Pi.add_apply, hz₁.2 g h, hz₂.2 g h, smul_add]
    abel⟩
  smul_mem' c z hz := ⟨hz.1.comp (c • ·), fun g h ↦ by
    simp only [Pi.smul_apply, hz.2 g h, smul_add, smul_comm g c (z h)]⟩

/-- Membership in `contOneCocycleSubmodule k G M`. -/
@[scoped simp]
theorem mem_contOneCocycleSubmodule_iff {z : G → M} :
    z ∈ contOneCocycleSubmodule k G M ↔
      IsLocallyConstant z ∧ ∀ g h : G, z (g * h) = z g + g • z h := Iff.rfl

/-- Space $Z^1_{\mathrm{cont}}(G, M)$ of continuous $k$-linear $1$-cocycles. -/
abbrev ContZ1 : Type _ := ↥(contOneCocycleSubmodule k G M)

variable {k G M} in
/-- Every continuous $1$-cocycle vanishes at `1 : G`. -/
@[scoped simp]
theorem ContZ1.map_one (z : ContZ1 k G M) : (z : G → M) 1 = 0 := by
  have h11 : (z : G → M) (1 * 1) = (z : G → M) 1 + (1 : G) • (z : G → M) 1 := z.2.2 1 1
  rw [mul_one, one_smul] at h11
  exact left_eq_add.mp h11

variable {k G M} in
/-- Crossed homomorphism identity for `z : ContZ1 k G M`. -/
theorem ContZ1.map_mul (z : ContZ1 k G M) (g h : G) :
    (z : G → M) (g * h) = (z : G → M) g + g • (z : G → M) h := z.2.2 g h

/-- The $k$-linear coboundary map $d^0 : M \to_k Z^1_{\mathrm{cont}}(G, M)$. -/
def contOneCoboundaryLinearMap [IsDiscreteContGModule G M] : M →ₗ[k] ContZ1 k G M where
  toFun m := ⟨fun g ↦ g • m - m,
    (IsDiscreteContGModule.isLocallyConstant_smul m).sub (IsLocallyConstant.const m),
    fun g h ↦ by
      dsimp only
      rw [mul_smul, smul_sub]
      abel⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]
    abel
  map_smul' c m := Subtype.ext <| funext fun g ↦ by
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_sub, smul_comm g c m]

/-- Pointwise evaluation of `contOneCoboundaryLinearMap`. -/
@[scoped simp]
theorem coe_contOneCoboundaryLinearMap_apply [IsDiscreteContGModule G M] (m : M) (g : G) :
    ((contOneCoboundaryLinearMap k G M m : ContZ1 k G M) : G → M) g = g • m - m := rfl

/-- The `k`-submodule $B^1_{\mathrm{cont}}(G, M) \le Z^1_{\mathrm{cont}}(G, M)$ of coboundaries. -/
def contOneCoboundarySubmodule [IsDiscreteContGModule G M] : Submodule k (ContZ1 k G M) :=
  LinearMap.range (contOneCoboundaryLinearMap k G M)

/-- Abbreviation $B^1_{\mathrm{cont}}(G, M)$ for `contOneCoboundarySubmodule k G M`. -/
abbrev ContB1 [IsDiscreteContGModule G M] : Submodule k (ContZ1 k G M) :=
  contOneCoboundarySubmodule k G M

/-- Membership in `contOneCoboundarySubmodule k G M`. -/
@[scoped simp]
theorem mem_contOneCoboundarySubmodule_iff [IsDiscreteContGModule G M] {z : ContZ1 k G M} :
    z ∈ contOneCoboundarySubmodule k G M ↔ ∃ m : M, ∀ g : G, (z : G → M) g = g • m - m := by
  change (∃ m : M, contOneCoboundaryLinearMap k G M m = z) ↔ _
  exact exists_congr fun m ↦ by
    rw [Subtype.ext_iff, funext_iff]
    exact forall_congr' fun g ↦ (coe_contOneCoboundaryLinearMap_apply k G M m g) ▸ eq_comm

/-- First continuous cohomology space $H^1_{\mathrm{cont}}(G, M)$. -/
abbrev ContH1 [IsDiscreteContGModule G M] : Type _ :=
  ContZ1 k G M ⧸ contOneCoboundarySubmodule k G M

/-- Canonical quotient map $Z^1_{\mathrm{cont}}(G, M) \to_k H^1_{\mathrm{cont}}(G, M)$. -/
def contH1Mk [IsDiscreteContGModule G M] : ContZ1 k G M →ₗ[k] ContH1 k G M :=
  (contOneCoboundarySubmodule k G M).mkQ

/-- `contH1Mk k G M` is surjective. -/
theorem contH1Mk_surjective [IsDiscreteContGModule G M] :
    Function.Surjective (contH1Mk k G M) := Submodule.mkQ_surjective _

/-- The kernel of `contH1Mk k G M` is `contOneCoboundarySubmodule k G M`. -/
theorem ker_contH1Mk [IsDiscreteContGModule G M] :
    LinearMap.ker (contH1Mk k G M) = contOneCoboundarySubmodule k G M := Submodule.ker_mkQ _

/-- A continuous $1$-cocycle represents $0 \in H^1_{\mathrm{cont}}(G, M)$ iff it is a coboundary. -/
@[simp] theorem contH1Mk_eq_zero_iff [IsDiscreteContGModule G M] {z : ContZ1 k G M} :
    contH1Mk k G M z = 0 ↔ z ∈ contOneCoboundarySubmodule k G M := Submodule.Quotient.mk_eq_zero _

/-- Two continuous $1$-cocycles have equal classes iff their difference is a coboundary. -/
theorem contH1Mk_eq_iff [IsDiscreteContGModule G M] {z₁ z₂ : ContZ1 k G M} :
    contH1Mk k G M z₁ = contH1Mk k G M z₂ ↔ z₁ - z₂ ∈ contOneCoboundarySubmodule k G M := by
  rw [← sub_eq_zero, ← map_sub, contH1Mk_eq_zero_iff]

end DegreeOne

section DegreeTwo

variable (k G M : Type*) [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- The `k`-submodule $Z^2_{\mathrm{cont}}(G, M) \le (G \times G \to M)$ of $2$-cocycles. -/
def contTwoCocycleSubmodule : Submodule k (G × G → M) where
  carrier := {c : G × G → M |
    IsLocallyConstant c ∧
      ∀ g h l : G, g • c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h) = 0}
  zero_mem' := ⟨IsLocallyConstant.zero, fun _ _ _ ↦ by simp⟩
  add_mem' {c₁ c₂} hc₁ hc₂ := ⟨hc₁.1.add hc₂.1, fun g h l ↦ by
    have hsum := congrArg₂ (· + ·) (hc₁.2 g h l) (hc₂.2 g h l)
    simp only [Pi.add_apply, smul_add, add_zero] at hsum ⊢
    exact Eq.trans (by abel) hsum⟩
  smul_mem' a c hc := ⟨hc.1.comp (a • ·), fun g h l ↦ by
    have hsm := congrArg (a • ·) (hc.2 g h l)
    simp only [Pi.smul_apply, smul_sub, smul_add, smul_comm g a, smul_zero] at hsm ⊢
    exact hsm⟩

/-- Membership in `contTwoCocycleSubmodule k G M`. -/
@[scoped simp]
theorem mem_contTwoCocycleSubmodule_iff {c : G × G → M} :
    c ∈ contTwoCocycleSubmodule k G M ↔
      IsLocallyConstant c ∧
        ∀ g h l : G, g • c (h, l) - c (g * h, l) + c (g, h * l) - c (g, h) = 0 := Iff.rfl

/-- Space $Z^2_{\mathrm{cont}}(G, M)$ of continuous $k$-linear $2$-cocycles. -/
abbrev ContZ2 : Type _ := ↥(contTwoCocycleSubmodule k G M)

/-- Differential $d^1 : C^1_{\mathrm{cont}}(G, M) \to_k Z^2_{\mathrm{cont}}(G, M)$. -/
def contD1LinearMap [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    contOneCochainSubmodule k G M →ₗ[k] ContZ2 k G M where
  toFun f :=
    ⟨fun p ↦ p.1 • f.1 p.2 - f.1 (p.1 * p.2) + f.1 p.1,
      (((IsLocallyConstant.iff_exists_open _).mpr fun p ↦
        let ⟨V, hV, hpV, hfV⟩ := f.2.exists_open p.2
        let ⟨U, hU, hpU, hgU⟩ :=
          (IsDiscreteContGModule.isLocallyConstant_smul (f.1 p.2)).exists_open p.1
        ⟨U ×ˢ V, hU.prod hV, ⟨hpU, hpV⟩, fun q hq ↦ by rw [hfV q.2 hq.2, hgU q.1 hq.1]⟩).sub
        (f.2.comp_continuous (continuous_fst.mul continuous_snd))).add
        (f.2.comp_continuous continuous_fst),
      fun g h l ↦ by
        simp only [smul_add, smul_sub, ← mul_smul, mul_assoc]
        abel⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add]
    abel
  map_smul' a f := Subtype.ext <| funext fun p ↦ by
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_sub, smul_add,
      smul_comm p.1 a (f.1 p.2)]

/-- Pointwise evaluation of `contD1LinearMap`. -/
@[scoped simp]
theorem coe_contD1LinearMap_apply [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    (f : contOneCochainSubmodule k G M) (g h : G) :
    ((contD1LinearMap k G M f : ContZ2 k G M) : G × G → M) (g, h) =
      g • f.1 h - f.1 (g * h) + f.1 g := rfl

/-- The `k`-submodule $B^2_{\mathrm{cont}}(G, M) \le Z^2_{\mathrm{cont}}(G, M)$ of coboundaries. -/
def contTwoCoboundarySubmodule [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    Submodule k (ContZ2 k G M) := LinearMap.range (contD1LinearMap k G M)

/-- Abbreviation $B^2_{\mathrm{cont}}(G, M)$ for `contTwoCoboundarySubmodule k G M`. -/
abbrev ContB2 [IsTopologicalGroup G] [IsDiscreteContGModule G M] : Submodule k (ContZ2 k G M) :=
  contTwoCoboundarySubmodule k G M

/-- Membership in `contTwoCoboundarySubmodule k G M`. -/
@[scoped simp]
theorem mem_contTwoCoboundarySubmodule_iff [IsTopologicalGroup G]
    [IsDiscreteContGModule G M] {c : ContZ2 k G M} :
    c ∈ contTwoCoboundarySubmodule k G M ↔
      ∃ f : G → M, IsLocallyConstant f ∧
        ∀ g h : G, g • f h - f (g * h) + f g = (c : G × G → M) (g, h) := by
  change (∃ f : contOneCochainSubmodule k G M, contD1LinearMap k G M f = c) ↔ _
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f.1, f.2, fun g h ↦ congrFun (congrArg Subtype.val hf) (g, h)⟩,
    fun ⟨f, hf_lc, hf_eq⟩ ↦ ⟨⟨f, hf_lc⟩, Subtype.ext <| funext fun p ↦ hf_eq p.1 p.2⟩⟩

/-- Second continuous cohomology space $H^2_{\mathrm{cont}}(G, M)$. -/
abbrev ContH2 [IsTopologicalGroup G] [IsDiscreteContGModule G M] : Type _ :=
  ContZ2 k G M ⧸ contTwoCoboundarySubmodule k G M

/-- Canonical quotient map $Z^2_{\mathrm{cont}}(G, M) \to_k H^2_{\mathrm{cont}}(G, M)$. -/
def contH2Mk [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    ContZ2 k G M →ₗ[k] ContH2 k G M := (contTwoCoboundarySubmodule k G M).mkQ

/-- `contH2Mk k G M` is surjective. -/
theorem contH2Mk_surjective [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    Function.Surjective (contH2Mk k G M) := Submodule.mkQ_surjective _

/-- The kernel of `contH2Mk k G M` is `contTwoCoboundarySubmodule k G M`. -/
theorem ker_contH2Mk [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    LinearMap.ker (contH2Mk k G M) = contTwoCoboundarySubmodule k G M := Submodule.ker_mkQ _

/-- A continuous $2$-cocycle represents $0 \in H^2_{\mathrm{cont}}(G, M)$ iff it is a coboundary. -/
@[simp] theorem contH2Mk_eq_zero_iff [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    {c : ContZ2 k G M} :
    contH2Mk k G M c = 0 ↔ c ∈ contTwoCoboundarySubmodule k G M := Submodule.Quotient.mk_eq_zero _

/-- Two continuous $2$-cocycles have equal classes iff their difference is a $2$-coboundary. -/
theorem contH2Mk_eq_iff [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    {c₁ c₂ : ContZ2 k G M} :
    contH2Mk k G M c₁ = contH2Mk k G M c₂ ↔ c₁ - c₂ ∈ contTwoCoboundarySubmodule k G M := by
  rw [← sub_eq_zero, ← map_sub, contH2Mk_eq_zero_iff]

end DegreeTwo

/-! ### 3. Functoriality, Tensor Product Equivalence, and Discrete Comparison -/

section Functoriality

variable {k G M N P : Type*} [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [AddCommGroup N] [Module k N] [DistribMulAction G N] [SMulCommClass G k N]
  [AddCommGroup P] [Module k P] [DistribMulAction G P] [SMulCommClass G k P]

/-- Pushforward of continuous $1$-cocycles along a $G$-equivariant map `φ : M →ₗ[k] N`. -/
def contZ1Map (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    ContZ1 k G M →ₗ[k] ContZ1 k G N where
  toFun z := ⟨fun g ↦ φ (z.1 g), z.2.1.comp φ, fun g h ↦ by
    dsimp only
    rw [z.2.2 g h, map_add, hφ]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add φ _ _
  map_smul' a z := Subtype.ext <| funext fun g ↦ map_smul φ a (z.1 g)

/-- Pointwise evaluation of `contZ1Map`. -/
@[scoped simp]
theorem coe_contZ1Map_apply (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (z : ContZ1 k G M) (g : G) : ((contZ1Map φ hφ z : ContZ1 k G N) : G → N) g = φ (z.1 g) := rfl

/-- Covariant functoriality of `ContH1` along a $G$-equivariant $k$-linear map `φ : M →ₗ[k] N`. -/
def contH1Map [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    ContH1 k G M →ₗ[k] ContH1 k G N :=
  Submodule.mapQ (contOneCoboundarySubmodule k G M) (contOneCoboundarySubmodule k G N)
    (contZ1Map φ hφ) fun _ hx ↦ by
      obtain ⟨m, rfl⟩ := hx
      exact Submodule.mem_comap.mpr ⟨φ m, Subtype.ext <| funext fun g ↦ by
        simp only [coe_contOneCoboundaryLinearMap_apply, coe_contZ1Map_apply, map_sub, hφ]⟩

/-- Evaluation of `contH1Map` on a cocycle class `contH1Mk k G M z`. -/
@[simp] theorem contH1Map_mk [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (z : ContZ1 k G M) :
    contH1Map φ hφ (contH1Mk k G M z) = contH1Mk k G N (contZ1Map φ hφ z) := rfl

/-- `contH1Map` sends the identity linear map to `LinearMap.id`. -/
@[simp] theorem contH1Map_id [IsDiscreteContGModule G M] :
    contH1Map (G := G) (LinearMap.id : M →ₗ[k] M) (fun _ _ ↦ rfl) = LinearMap.id :=
  LinearMap.ext fun x ↦ Quot.inductionOn x fun _ ↦ rfl

/-- `contH1Map` respects composition of $G$-equivariant $k$-linear maps. -/
theorem contH1Map_comp [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    [IsDiscreteContGModule G P] (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (ψ : N →ₗ[k] P) (hψ : ∀ (g : G) (n : N), ψ (g • n) = g • ψ n) :
    contH1Map (ψ.comp φ) (fun g m ↦ (congrArg ψ (hφ g m)).trans (hψ g (φ m))) =
      (contH1Map ψ hψ).comp (contH1Map φ hφ) :=
  LinearMap.ext fun x ↦ Quot.inductionOn x fun _ ↦ rfl

/-- `k`-linear equivalence on `ContH1` induced by a $G$-equivariant `e : M ≃ₗ[k] N`. -/
def contH1EquivOfLinearEquiv [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    (e : M ≃ₗ[k] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    ContH1 k G M ≃ₗ[k] ContH1 k G N :=
  LinearEquiv.ofLinearMap (contH1Map e.toLinearMap he)
    (contH1Map e.symm.toLinearMap fun _ _ ↦ e.injective (by
      simp only [LinearEquiv.coe_coe, he, e.apply_symm_apply]))
    (LinearMap.ext fun x ↦ Quot.inductionOn x fun z ↦
      congrArg (contH1Mk k G N) (Subtype.ext <| funext fun g ↦ e.apply_symm_apply (z.1 g)))
    (LinearMap.ext fun x ↦ Quot.inductionOn x fun z ↦
      congrArg (contH1Mk k G M) (Subtype.ext <| funext fun g ↦ e.symm_apply_apply (z.1 g)))

/-- Evaluation of `contH1EquivOfLinearEquiv` on a cocycle class. -/
@[simp] theorem contH1EquivOfLinearEquiv_mk [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    (e : M ≃ₗ[k] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) (z : ContZ1 k G M) :
    contH1EquivOfLinearEquiv e he (contH1Mk k G M z) =
      contH1Mk k G N (contZ1Map e.toLinearMap he z) := rfl

/-- Pushforward of continuous $2$-cocycles along a $G$-equivariant map `φ : M →ₗ[k] N`. -/
def contZ2Map (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    ContZ2 k G M →ₗ[k] ContZ2 k G N where
  toFun c := ⟨fun p ↦ φ (c.1 p), c.2.1.comp φ, fun g h l ↦ by
    dsimp only
    have hc := congrArg φ (c.2.2 g h l)
    simp only [map_sub, map_add, hφ, map_zero] at hc
    exact hc⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add φ _ _
  map_smul' a c := Subtype.ext <| funext fun p ↦ map_smul φ a (c.1 p)

/-- Pointwise evaluation of `contZ2Map`. -/
@[scoped simp]
theorem coe_contZ2Map_apply (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (c : ContZ2 k G M) (p : G × G) :
    ((contZ2Map φ hφ c : ContZ2 k G N) : G × G → N) p = φ (c.1 p) := rfl

/-- Covariant functoriality of `ContH2` along a $G$-equivariant $k$-linear map `φ : M →ₗ[k] N`. -/
def contH2Map [IsTopologicalGroup G] [IsDiscreteContGModule G M] [IsDiscreteContGModule G N]
    (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) :
    ContH2 k G M →ₗ[k] ContH2 k G N :=
  Submodule.mapQ (contTwoCoboundarySubmodule k G M) (contTwoCoboundarySubmodule k G N)
    (contZ2Map φ hφ) fun _ hx ↦ by
      obtain ⟨f, rfl⟩ := hx
      exact Submodule.mem_comap.mpr ⟨⟨fun g ↦ φ (f.1 g), f.2.comp φ⟩,
        Subtype.ext <| funext fun ⟨g, h⟩ ↦ by
          simp only [coe_contD1LinearMap_apply, coe_contZ2Map_apply, map_add, map_sub, hφ]⟩

/-- Evaluation of `contH2Map` on a $2$-cocycle class `contH2Mk k G M c`. -/
@[simp] theorem contH2Map_mk [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    [IsDiscreteContGModule G N] (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (c : ContZ2 k G M) :
    contH2Map φ hφ (contH2Mk k G M c) = contH2Mk k G N (contZ2Map φ hφ c) := rfl

/-- `contH2Map` sends the identity linear map to `LinearMap.id`. -/
@[simp] theorem contH2Map_id [IsTopologicalGroup G] [IsDiscreteContGModule G M] :
    contH2Map (G := G) (LinearMap.id : M →ₗ[k] M) (fun _ _ ↦ rfl) = LinearMap.id :=
  LinearMap.ext fun x ↦ Quot.inductionOn x fun _ ↦ rfl

/-- `contH2Map` respects composition of $G$-equivariant $k$-linear maps. -/
theorem contH2Map_comp [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    [IsDiscreteContGModule G N] [IsDiscreteContGModule G P]
    (φ : M →ₗ[k] N) (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m)
    (ψ : N →ₗ[k] P) (hψ : ∀ (g : G) (n : N), ψ (g • n) = g • ψ n) :
    contH2Map (ψ.comp φ) (fun g m ↦ (congrArg ψ (hφ g m)).trans (hψ g (φ m))) =
      (contH2Map ψ hψ).comp (contH2Map φ hφ) :=
  LinearMap.ext fun x ↦ Quot.inductionOn x fun _ ↦ rfl

/-- `k`-linear equivalence on `ContH2` induced by a $G$-equivariant `e : M ≃ₗ[k] N`. -/
def contH2EquivOfLinearEquiv [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    [IsDiscreteContGModule G N] (e : M ≃ₗ[k] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m) :
    ContH2 k G M ≃ₗ[k] ContH2 k G N :=
  LinearEquiv.ofLinearMap (contH2Map e.toLinearMap he)
    (contH2Map e.symm.toLinearMap fun _ _ ↦ e.injective (by
      simp only [LinearEquiv.coe_coe, he, e.apply_symm_apply]))
    (LinearMap.ext fun x ↦ Quot.inductionOn x fun c ↦
      congrArg (contH2Mk k G N) (Subtype.ext <| funext fun p ↦ e.apply_symm_apply (c.1 p)))
    (LinearMap.ext fun x ↦ Quot.inductionOn x fun c ↦
      congrArg (contH2Mk k G M) (Subtype.ext <| funext fun p ↦ e.symm_apply_apply (c.1 p)))

/-- Evaluation of `contH2EquivOfLinearEquiv` on a $2$-cocycle class. -/
@[simp] theorem contH2EquivOfLinearEquiv_mk [IsTopologicalGroup G] [IsDiscreteContGModule G M]
    [IsDiscreteContGModule G N] (e : M ≃ₗ[k] N) (he : ∀ (g : G) (m : M), e (g • m) = g • e m)
    (c : ContZ2 k G M) :
    contH2EquivOfLinearEquiv e he (contH2Mk k G M c) =
      contH2Mk k G N (contZ2Map e.toLinearMap he c) := rfl

end Functoriality

section TensorContH2

/-- `LinearMap.lTensor M ψ` commutes with the left-factor `G`-action on `M ⊗[k] I`. -/
theorem lTensor_smul_comm {k G M I J : Type*} [Field k] [Monoid G]
    [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass k G M]
    [AddCommGroup I] [Module k I] [AddCommGroup J] [Module k J]
    (ψ : I →ₗ[k] J) (g : G) (x : M ⊗[k] I) :
    LinearMap.lTensor M ψ (g • x) = g • LinearMap.lTensor M ψ x :=
  TensorProduct.inductionOn x (fun _ _ ↦ rfl) fun u v hu hv ↦ by
    rw [smul_add, map_add, map_add, smul_add, hu, hv]

variable (k G M : Type*) [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M] [SMulCommClass k G M]
  [IsDiscreteContGModule G M]

/-- Canonical basis-free $k$-linear map $H^2_{\mathrm{cont}}(G, M) \otimes_k I \to_k
H^2_{\mathrm{cont}}(G, M \otimes_k I)$ for any trivial $G$-module $I$. -/
def contH2TensorHom (I : Type*) [AddCommGroup I] [Module k I] :
    ContH2 k G M ⊗[k] I →ₗ[k] ContH2 k G (M ⊗[k] I) :=
  let tmulHom (i : I) : ContH2 k G M →ₗ[k] ContH2 k G (M ⊗[k] I) :=
    contH2Map (G := G) ((TensorProduct.mk k M I).flip i) fun _ _ ↦ rfl
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun i ↦ tmulHom i x
          map_add' := fun i₁ i₂ ↦ Quot.inductionOn x fun c ↦ by
            change contH2Mk k G (M ⊗[k] I) _ =
              contH2Mk k G (M ⊗[k] I) _ + contH2Mk k G (M ⊗[k] I) _
            rw [← map_add]
            exact congrArg (contH2Mk k G (M ⊗[k] I))
              (Subtype.ext <| funext fun p ↦ TensorProduct.tmul_add (c.1 p) i₁ i₂)
          map_smul' := fun a i ↦ Quot.inductionOn x fun c ↦ by
            change contH2Mk k G (M ⊗[k] I) _ = a • contH2Mk k G (M ⊗[k] I) _
            rw [← map_smul]
            exact congrArg (contH2Mk k G (M ⊗[k] I))
              (Subtype.ext <| funext fun p ↦ TensorProduct.tmul_smul a (c.1 p) i) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun i ↦ map_add (tmulHom i) x₁ x₂
      map_smul' := fun a x ↦ LinearMap.ext fun i ↦ map_smul (tmulHom i) a x }

/-- Evaluation of `contH2TensorHom` on a pure tensor `[c] ⊗ₜ i`. -/
@[simp] theorem contH2TensorHom_tmul_mk {I : Type*} [AddCommGroup I] [Module k I]
    (c : ContZ2 k G M) (i : I) :
    contH2TensorHom k G M I (contH2Mk k G M c ⊗ₜ[k] i) =
      contH2Mk k G (M ⊗[k] I)
        (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c) := rfl

/-- Naturality of `contH2TensorHom` in `ψ : I →ₗ[k] J`. -/
theorem contH2TensorHom_naturality {I J : Type*} [AddCommGroup I] [Module k I]
    [AddCommGroup J] [Module k J] (ψ : I →ₗ[k] J) :
    (contH2Map (LinearMap.lTensor M ψ) (lTensor_smul_comm ψ)).comp (contH2TensorHom k G M I) =
      (contH2TensorHom k G M J).comp (LinearMap.lTensor (ContH2 k G M) ψ) :=
  TensorProduct.ext' fun x _ ↦ Quot.inductionOn x fun _ ↦ rfl

/-- Canonical $k$-linear isomorphism
$H^2_{\mathrm{cont}}(G, M \otimes_k I) \simeq_k H^2_{\mathrm{cont}}(G, M) \otimes_k I$
for any finite-dimensional trivial $G$-module $I$ (`[Module.Finite k I]`), natural in $I$. -/
noncomputable def contH2TensorEquiv (I : Type*) [AddCommGroup I] [Module k I]
    [Module.Finite k I] : ContH2 k G (M ⊗[k] I) ≃ₗ[k] ContH2 k G M ⊗[k] I :=
  let b := Module.finBasis k I
  let proj (j : Fin (Module.finrank k I)) : M ⊗[k] I →ₗ[k] M :=
    (TensorProduct.rid k M).toLinearMap.comp (LinearMap.lTensor M (b.coord j))
  let hproj (j : Fin (Module.finrank k I)) (g : G) (w : M ⊗[k] I) :
      proj j (g • w) = g • proj j w :=
    TensorProduct.inductionOn w (fun m i ↦ smul_comm (b.coord j i) g m) fun u v hu hv ↦ by
      rw [smul_add, map_add, map_add, smul_add, hu, hv]
  (LinearEquiv.ofLinearMap (contH2TensorHom k G M I)
    { toFun := fun X ↦
        ∑ j : Fin (Module.finrank k I), contH2Map (G := G) (proj j) (hproj j) X ⊗ₜ[k] b j
      map_add' := fun _ _ ↦ by simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, TensorProduct.smul_tmul'] }
    (LinearMap.ext fun X ↦ Quot.inductionOn X fun c ↦ by
      change contH2TensorHom k G M I
        (∑ j : Fin (Module.finrank k I),
          contH2Mk k G M (contZ2Map (proj j) (hproj j) c) ⊗ₜ[k] b j) =
        contH2Mk k G (M ⊗[k] I) c
      rw [map_sum]
      simp only [contH2TensorHom_tmul_mk]
      rw [← map_sum]
      refine congrArg (contH2Mk k G (M ⊗[k] I)) (Subtype.ext <| funext fun p ↦ ?_)
      simp only [Submodule.coe_sum, Finset.sum_apply]
      change (∑ j : Fin (Module.finrank k I), proj j (c.1 p) ⊗ₜ[k] b j) = c.1 p
      exact TensorProduct.inductionOn (c.1 p)
        (fun m i ↦ by
          rw [show (∑ j : Fin (Module.finrank k I), proj j (m ⊗ₜ[k] i) ⊗ₜ[k] b j) =
            ∑ j : Fin (Module.finrank k I), m ⊗ₜ[k] (b.repr i j • b j) from
              Finset.sum_congr rfl fun j _ ↦ TensorProduct.smul_tmul (b.repr i j) m (b j),
            ← TensorProduct.tmul_sum, b.sum_repr i])
        fun u v hu hv ↦ by
          simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hu, hv])
    (TensorProduct.ext' fun x i ↦ Quot.inductionOn x fun c ↦ by
      change (∑ j : Fin (Module.finrank k I),
          contH2Mk k G M
            (contZ2Map (proj j) (hproj j)
              (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c)) ⊗ₜ[k] b j) =
        contH2Mk k G M c ⊗ₜ[k] i
      have hcoord (j : Fin (Module.finrank k I)) :
          contZ2Map (proj j) (hproj j)
            (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c) =
            b.repr i j • c := Subtype.ext <| funext fun _ ↦ rfl
      rw [show (∑ j : Fin (Module.finrank k I),
          contH2Mk k G M
            (contZ2Map (proj j) (hproj j)
              (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c)) ⊗ₜ[k] b j) =
          ∑ j : Fin (Module.finrank k I), contH2Mk k G M c ⊗ₜ[k] (b.repr i j • b j) from
            Finset.sum_congr rfl fun j _ ↦ by
              rw [hcoord j, map_smul, TensorProduct.smul_tmul],
        ← TensorProduct.tmul_sum, b.sum_repr i])).symm

/-- `(contH2TensorEquiv k G M I).symm` coincides pointwise with `contH2TensorHom k G M I`. -/
@[scoped simp] theorem contH2TensorEquiv_symm_apply {I : Type*} [AddCommGroup I] [Module k I]
    [Module.Finite k I] (y : ContH2 k G M ⊗[k] I) :
    (contH2TensorEquiv k G M I).symm y = contH2TensorHom k G M I y := rfl

/-- Inverse evaluation of `contH2TensorEquiv` on `[c] ⊗ₜ i`. -/
theorem contH2TensorEquiv_symm_tmul_mk {I : Type*} [AddCommGroup I] [Module k I]
    [Module.Finite k I] (c : ContZ2 k G M) (i : I) :
    (contH2TensorEquiv k G M I).symm (contH2Mk k G M c ⊗ₜ[k] i) =
      contH2Mk k G (M ⊗[k] I)
        (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c) := rfl

/-- Forward evaluation of `contH2TensorEquiv` on the class of `(g, h) ↦ c(g, h) ⊗ₜ i`. -/
theorem contH2TensorEquiv_mk_tmul {I : Type*} [AddCommGroup I] [Module k I]
    [Module.Finite k I] (c : ContZ2 k G M) (i : I) :
    contH2TensorEquiv k G M I
        (contH2Mk k G (M ⊗[k] I)
          (contZ2Map ((TensorProduct.mk k M I).flip i) (fun _ _ ↦ rfl) c)) =
      contH2Mk k G M c ⊗ₜ[k] i :=
  (contH2TensorEquiv k G M I).apply_symm_apply (contH2Mk k G M c ⊗ₜ[k] i)

/-- Naturality of `contH2TensorEquiv` in `ψ : I →ₗ[k] J` between finite-dimensional spaces. -/
theorem contH2TensorEquiv_naturality {I J : Type*} [AddCommGroup I] [Module k I]
    [Module.Finite k I] [AddCommGroup J] [Module k J] [Module.Finite k J] (ψ : I →ₗ[k] J) :
    (LinearMap.lTensor (ContH2 k G M) ψ).comp (contH2TensorEquiv k G M I).toLinearMap =
      (contH2TensorEquiv k G M J).toLinearMap.comp
        (contH2Map (LinearMap.lTensor M ψ) (lTensor_smul_comm ψ)) := by
  refine LinearMap.ext fun X ↦ (contH2TensorEquiv k G M J).symm.injective ?_
  obtain ⟨Y, rfl⟩ := (contH2TensorEquiv k G M I).symm.surjective X
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]
  rw [contH2TensorEquiv_symm_apply, contH2TensorEquiv_symm_apply]
  have hY := LinearMap.congr_fun (contH2TensorHom_naturality k G M ψ) Y
  simp only [LinearMap.comp_apply] at hY
  exact hY.symm

end TensorContH2

section DiscreteComparison

variable (k G M : Type*) [Field k] [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]

/-- Over a discrete group `G`, `ContZ1 k G M ≃ₗ[k] NumberTheory.oneCocycleSubmodule k G M`. -/
def contZ1DiscreteLinearEquiv :
    ContZ1 k G M ≃ₗ[k] NumberTheory.oneCocycleSubmodule k G M where
  toFun z := ⟨z.1, NumberTheory.mem_oneCocycleSubmodule_iff.mpr
    (NumberTheory.isOneCocycle_iff.mpr z.2.2)⟩
  invFun z := ⟨z.1, IsLocallyConstant.of_discrete z.1,
    NumberTheory.isOneCocycle_iff.mp (NumberTheory.mem_oneCocycleSubmodule_iff.mp z.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying function of `contZ1DiscreteLinearEquiv`. -/
@[scoped simp] theorem coe_contZ1DiscreteLinearEquiv_apply (z : ContZ1 k G M) :
    ((contZ1DiscreteLinearEquiv k G M z : NumberTheory.oneCocycleSubmodule k G M) : G → M) =
      z.1 := rfl

/-- Over a discrete group `G`, `ContH1 k G M ≃ₗ[k] NumberTheory.FirstCohomology G M`. -/
noncomputable def contH1DiscreteLinearEquiv :
    ContH1 k G M ≃ₗ[k] NumberTheory.FirstCohomology G M :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (contOneCoboundarySubmodule k G M)
      ((NumberTheory.firstCohomologyLinearMk k G M).comp
        (contZ1DiscreteLinearEquiv k G M).toLinearMap)
      fun _ hx ↦ by
        obtain ⟨m, rfl⟩ := hx
        rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker,
          NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
          NumberTheory.mem_oneCoboundarySubmodule_iff]
        exact ⟨m, funext fun g ↦ NumberTheory.principalOneCoboundary_apply m g⟩)
    ⟨fun x₁ x₂ hx ↦ by
      obtain ⟨z₁, rfl⟩ := contH1Mk_surjective k G M x₁
      obtain ⟨z₂, rfl⟩ := contH1Mk_surjective k G M x₂
      rw [← sub_eq_zero, ← map_sub] at hx
      change (NumberTheory.firstCohomologyLinearMk k G M)
          (contZ1DiscreteLinearEquiv k G M (z₁ - z₂)) = 0 at hx
      rw [← LinearMap.mem_ker, NumberTheory.ker_firstCohomologyLinearMk, Submodule.mem_comap,
        NumberTheory.mem_oneCoboundarySubmodule_iff] at hx
      obtain ⟨m, hm⟩ := hx
      rw [contH1Mk_eq_iff, mem_contOneCoboundarySubmodule_iff]
      exact ⟨m, fun g ↦ (congrFun hm g).symm.trans (NumberTheory.principalOneCoboundary_apply m g)⟩,
     fun y ↦ by
      obtain ⟨z, rfl⟩ := NumberTheory.firstCohomologyLinearMk_surjective (R := k) y
      refine ⟨contH1Mk k G M ((contZ1DiscreteLinearEquiv k G M).symm z), ?_⟩
      change (NumberTheory.firstCohomologyLinearMk k G M)
          (contZ1DiscreteLinearEquiv k G M ((contZ1DiscreteLinearEquiv k G M).symm z)) = _
      rw [LinearEquiv.apply_symm_apply]⟩

/-- Evaluation of `contH1DiscreteLinearEquiv` on `contH1Mk k G M z`. -/
@[simp] theorem contH1DiscreteLinearEquiv_mk (z : ContZ1 k G M) :
    contH1DiscreteLinearEquiv k G M (contH1Mk k G M z) =
      NumberTheory.firstCohomologyLinearMk k G M (contZ1DiscreteLinearEquiv k G M z) := rfl

end DiscreteComparison

/-! ### 4. Exact Coboundary Sequence and Mazur's $\Phi_p$ Finiteness Theorem -/

/-- The `k`-submodule $M^G := \{m \in M \mid \forall g \in G,\, g \cdot m = m\}$ of invariants. -/
def invariantsSubmodule (k G M : Type*) [Field k] [Group G] [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] : Submodule k M where
  carrier := {m : M | ∀ g : G, g • m = m}
  zero_mem' g := smul_zero g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  smul_mem' c m hm g := by rw [smul_comm g c m, hm g]

/-- Membership in `invariantsSubmodule k G M`. -/
@[scoped simp]
theorem mem_invariantsSubmodule_iff {k G M : Type*} [Field k] [Group G] [AddCommGroup M]
    [Module k M] [DistribMulAction G M] [SMulCommClass G k M] {m : M} :
    m ∈ invariantsSubmodule k G M ↔ ∀ g : G, g • m = m := Iff.rfl

section ExactSequenceAndDimension

variable (k G M : Type*) [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup M] [Module k M] [DistribMulAction G M] [SMulCommClass G k M]
  [IsDiscreteContGModule G M]

/-- The kernel of $d^0 : M \to_k Z^1_{\mathrm{cont}}(G, M)$ is $M^G$. -/
theorem ker_contOneCoboundaryLinearMap :
    LinearMap.ker (contOneCoboundaryLinearMap k G M) = invariantsSubmodule k G M := by
  ext m
  simp only [LinearMap.mem_ker, mem_invariantsSubmodule_iff, Subtype.ext_iff, funext_iff,
    coe_contOneCoboundaryLinearMap_apply, Submodule.coe_zero, Pi.zero_apply, sub_eq_zero]

/-- Four-term exactness of
$0 \to M^G \to M \xrightarrow{d^0} Z^1_{\mathrm{cont}} \to H^1_{\mathrm{cont}} \to 0$. -/
theorem contH1_fourTerm_exact :
    Function.Injective (invariantsSubmodule k G M).subtype ∧
      Function.Exact (invariantsSubmodule k G M).subtype (contOneCoboundaryLinearMap k G M) ∧
      Function.Exact (contOneCoboundaryLinearMap k G M) (contH1Mk k G M) ∧
      Function.Surjective (contH1Mk k G M) :=
  ⟨Submodule.subtype_injective _,
    LinearMap.exact_iff.mpr (by rw [ker_contOneCoboundaryLinearMap, Submodule.range_subtype]),
    LinearMap.exact_iff.mpr (ker_contH1Mk k G M),
    contH1Mk_surjective k G M⟩

/-- Exact coboundary dimension formula:
$\dim_k Z^1_{\mathrm{cont}}(G, M) + \dim_k M^G = \dim_k H^1_{\mathrm{cont}}(G, M) + \dim_k M$. -/
theorem finrank_contZ1_add_finrank_invariants [Module.Finite k M]
    [Module.Finite k (ContZ1 k G M)] :
    Module.finrank k (ContZ1 k G M) + Module.finrank k (invariantsSubmodule k G M) =
      Module.finrank k (ContH1 k G M) + Module.finrank k M := by
  have hd0 := (LinearMap.ker (contOneCoboundaryLinearMap k G M)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (contOneCoboundaryLinearMap k G M).quotKerEquivRange,
    ker_contOneCoboundaryLinearMap] at hd0
  have hB1 : LinearMap.range (contOneCoboundaryLinearMap k G M) =
      contOneCoboundarySubmodule k G M := rfl
  rw [hB1] at hd0
  have hquot : Module.finrank k (ContH1 k G M) +
      Module.finrank k (contOneCoboundarySubmodule k G M) =
      Module.finrank k (ContZ1 k G M) :=
    (contOneCoboundarySubmodule k G M).finrank_quotient_add_finrank
  omega

end ExactSequenceAndDimension

section MazurPhiPFiniteness

private theorem moduleFinite_of_finite {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [Finite V] : Module.Finite R V :=
  Module.Finite.of_fg_top (Submodule.fg_def.mpr ⟨Set.univ, Set.finite_univ, Submodule.span_univ⟩)

private theorem finite_of_field_moduleFinite {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] : Finite V :=
  Finite.of_surjective _ (Module.finBasis K V).equivFun.symm.surjective

private theorem nonempty_addEquiv_pi_zmod {V : Type*} [AddCommGroup V] [Finite V]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    ∃ r : ℕ, Nonempty (V ≃+ (Fin r → ZMod p)) :=
  let _ : Module.Finite (ZMod p) V := moduleFinite_of_finite
  ⟨Module.finrank (ZMod p) V, ⟨(Module.finBasis (ZMod p) V).equivFun.toAddEquiv⟩⟩

private theorem ker_smul_adjointModule_eq_self {R G n : Type*} [CommRing R] [Group G]
    [DecidableEq n] [Fintype n] (ρ₀ : G →* GeneralLinearGroup n R) {u : G} (hu : u ∈ ρ₀.ker)
    (x : GaloisDeformation.AdjointModule ρ₀) : u • x = x := by
  apply GaloisDeformation.AdjointModule.ext
  rw [GaloisDeformation.AdjointModule.smul_toMatrix, MonoidHom.mem_ker.mp hu, inv_one,
    Units.val_one, Matrix.one_mul, Matrix.mul_one]

section GeneralGModule

variable {k G M : Type*} (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
  [Group G] [TopologicalSpace G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
  [SMulCommClass G k M] [Module.Finite k M]

/-- **Mazur's $\Phi_p$ Finiteness Theorem (`Finite`)**: if $k$ is a finite field of characteristic
$p$, $\dim_k M < \infty$, $G$ satisfies $\Phi_p$, and an open finite-index subgroup $U \le G$ acts
trivially on $M$, then $Z^1_{\mathrm{cont}}(G, M)$ is finite. -/
theorem finite_contZ1_of_satisfiesMazurPhiP (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (U : Subgroup G) (hU_open : IsOpen (U : Set G)) [U.FiniteIndex]
    (hU_triv : ∀ u ∈ U, ∀ m : M, u • m = m) : Finite (ContZ1 k G M) := by
  have hfinM : Finite M := finite_of_field_moduleFinite (K := k)
  have hptors : ∀ m : M, p • m = 0 := fun m ↦ by
    rw [← Nat.cast_smul_eq_nsmul k p m, CharP.cast_eq_zero, zero_smul]
  obtain ⟨r, ⟨e⟩⟩ := @nonempty_addEquiv_pi_zmod M _ hfinM p _ (AddCommGroup.zmodModule hptors)
  have hfinHom : Finite {f : U →* Multiplicative (ZMod p) | Continuous f} :=
    GaloisDeformation.satisfiesMazurPhiP_iff.mp hPhi U hU_open
  let resCoord (z : ContZ1 k G M) (i : Fin r) :
      {f : U →* Multiplicative (ZMod p) | Continuous f} :=
    ⟨{ toFun := fun u ↦ Multiplicative.ofAdd (e (z.1 u.1) i)
       map_one' := by
         change Multiplicative.ofAdd (e ((z : G → M) 1) i) = 1
         rw [ContZ1.map_one z, map_zero, Pi.zero_apply, ofAdd_zero]
       map_mul' := fun u v ↦ by
         change Multiplicative.ofAdd (e (z.1 (u.1 * v.1)) i) = _
         rw [z.2.2 u.1 v.1, hU_triv u.1 u.2 (z.1 v.1), map_add, Pi.add_apply, ofAdd_add] },
     ((z.2.1.comp fun m ↦ Multiplicative.ofAdd (e m i)).continuous).comp continuous_subtype_val⟩
  let encode (z : ContZ1 k G M) :
      (Fin r → {f : U →* Multiplicative (ZMod p) | Continuous f}) × (G ⧸ U → M) :=
    (resCoord z, fun q ↦ z.1 (Quotient.out q))
  refine Finite.of_injective encode fun z₁ z₂ henc ↦ Subtype.ext <| funext fun g ↦ ?_
  have hres : resCoord z₁ = resCoord z₂ := congrArg Prod.fst henc
  have hcoset : (fun q : G ⧸ U ↦ z₁.1 (Quotient.out q)) =
      (fun q : G ⧸ U ↦ z₂.1 (Quotient.out q)) := congrArg Prod.snd henc
  have hU_eq : ∀ u : U, z₁.1 u.1 = z₂.1 u.1 := fun u ↦
    e.injective <| funext fun i ↦ Multiplicative.ofAdd.injective <|
      congrArg (fun φ : {f : U →* Multiplicative (ZMod p) | Continuous f} ↦ φ.1 u)
        (congrFun hres i)
  let q : G ⧸ U := QuotientGroup.mk g
  let r₀ : G := Quotient.out q
  have hu_mem : r₀⁻¹ * g ∈ U := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  rw [← mul_inv_cancel_left r₀ g, z₁.2.2 r₀ (r₀⁻¹ * g), z₂.2.2 r₀ (r₀⁻¹ * g),
    congrFun hcoset q, hU_eq ⟨r₀⁻¹ * g, hu_mem⟩]

/-- **Mazur's $\Phi_p$ Finiteness Theorem (`Module.Finite` on `ContZ1`)**. -/
theorem moduleFinite_contZ1_of_satisfiesMazurPhiP (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (U : Subgroup G) (hU_open : IsOpen (U : Set G)) [U.FiniteIndex]
    (hU_triv : ∀ u ∈ U, ∀ m : M, u • m = m) : Module.Finite k (ContZ1 k G M) :=
  let _ : Finite (ContZ1 k G M) := finite_contZ1_of_satisfiesMazurPhiP p hPhi U hU_open hU_triv
  moduleFinite_of_finite

/-- **Mazur's $\Phi_p$ Finiteness Theorem (`Finite` on `ContH1`)**. -/
theorem finite_contH1_of_satisfiesMazurPhiP [IsDiscreteContGModule G M]
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) (U : Subgroup G)
    (hU_open : IsOpen (U : Set G)) [U.FiniteIndex] (hU_triv : ∀ u ∈ U, ∀ m : M, u • m = m) :
    Finite (ContH1 k G M) :=
  let _ : Finite (ContZ1 k G M) := finite_contZ1_of_satisfiesMazurPhiP p hPhi U hU_open hU_triv
  Finite.of_surjective _ (contH1Mk_surjective k G M)

/-- **Mazur's $\Phi_p$ Finiteness Theorem (`Module.Finite` on `ContH1`)**. -/
theorem moduleFinite_contH1_of_satisfiesMazurPhiP [IsDiscreteContGModule G M]
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) (U : Subgroup G)
    (hU_open : IsOpen (U : Set G)) [U.FiniteIndex] (hU_triv : ∀ u ∈ U, ∀ m : M, u • m = m) :
    Module.Finite k (ContH1 k G M) :=
  let _ : Finite (ContH1 k G M) := finite_contH1_of_satisfiesMazurPhiP p hPhi U hU_open hU_triv
  moduleFinite_of_finite

end GeneralGModule

section AdjointSpecialization

variable {k G n : Type*} (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] [Finite k]
  [Group G] [TopologicalSpace G] [DecidableEq n] [Fintype n]

/-- Adjoint specialization of Mazur's $\Phi_p$ finiteness (`Finite` on `ContZ1`). -/
theorem finite_contZ1_adjointModule_of_satisfiesMazurPhiP
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) {ρ₀ : G →* GeneralLinearGroup n k}
    (hρ₀ : IsOpen (ρ₀.ker : Set G)) : Finite (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀)) :=
  finite_contZ1_of_satisfiesMazurPhiP p hPhi ρ₀.ker hρ₀
    fun _ hu x ↦ ker_smul_adjointModule_eq_self ρ₀ hu x

/-- Adjoint specialization of Mazur's $\Phi_p$ finiteness (`Module.Finite` on `ContZ1`). -/
theorem moduleFinite_contZ1_adjointModule_of_satisfiesMazurPhiP
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) {ρ₀ : G →* GeneralLinearGroup n k}
    (hρ₀ : IsOpen (ρ₀.ker : Set G)) :
    Module.Finite k (ContZ1 k G (GaloisDeformation.AdjointModule ρ₀)) :=
  moduleFinite_contZ1_of_satisfiesMazurPhiP p hPhi ρ₀.ker hρ₀
    fun _ hu x ↦ ker_smul_adjointModule_eq_self ρ₀ hu x

/-- Adjoint specialization of Mazur's $\Phi_p$ finiteness (`Finite` on `ContH1`). -/
theorem finite_contH1_adjointModule_of_satisfiesMazurPhiP
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) {ρ₀ : G →* GeneralLinearGroup n k}
    [IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀)]
    (hρ₀ : IsOpen (ρ₀.ker : Set G)) : Finite (ContH1 k G (GaloisDeformation.AdjointModule ρ₀)) :=
  finite_contH1_of_satisfiesMazurPhiP p hPhi ρ₀.ker hρ₀
    fun _ hu x ↦ ker_smul_adjointModule_eq_self ρ₀ hu x

/-- Adjoint specialization of Mazur's $\Phi_p$ finiteness (`Module.Finite` on `ContH1`). -/
theorem moduleFinite_contH1_adjointModule_of_satisfiesMazurPhiP
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) {ρ₀ : G →* GeneralLinearGroup n k}
    [IsDiscreteContGModule G (GaloisDeformation.AdjointModule ρ₀)]
    (hρ₀ : IsOpen (ρ₀.ker : Set G)) :
    Module.Finite k (ContH1 k G (GaloisDeformation.AdjointModule ρ₀)) :=
  moduleFinite_contH1_of_satisfiesMazurPhiP p hPhi ρ₀.ker hρ₀
    fun _ hu x ↦ ker_smul_adjointModule_eq_self ρ₀ hu x

end AdjointSpecialization

/-! ### 5. Coprime-Order Vanishing ($H^1 = H^2 = 0$) and $\Phi_p$ Sharpness Counterexample -/

/-- **Coprime-order vanishing in degree $1$**: if $|G|$ is invertible in $k$ on a finite discrete
group $G$, then `Subsingleton (ContH1 k G M)`. -/
theorem subsingleton_contH1_of_isUnit_card {k G M : Type*} [Field k] [Group G] [TopologicalSpace G]
    [Fintype G] [DiscreteTopology G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulCommClass G k M] (hcard : IsUnit (Fintype.card G : k)) : Subsingleton (ContH1 k G M) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨z, rfl⟩ := contH1Mk_surjective k G M ξ
  obtain ⟨u, hu⟩ := hcard
  let cinv : k := ↑u⁻¹
  have hcinv : cinv * (Fintype.card G : k) = 1 := hu ▸ Units.inv_mul u
  let m : M := -(cinv • ∑ x : G, z.1 x)
  rw [contH1Mk_eq_zero_iff, mem_contOneCoboundarySubmodule_iff]
  refine ⟨m, fun g ↦ ?_⟩
  have hsum_smul : g • (∑ x : G, z.1 x) = (∑ x : G, z.1 x) - (Fintype.card G : k) • z.1 g := by
    calc
      g • (∑ x : G, z.1 x) = ∑ x : G, g • z.1 x := Finset.smul_sum
      _ = ∑ x : G, (z.1 (g * x) - z.1 g) :=
        Finset.sum_congr rfl fun x _ ↦ eq_sub_of_add_eq' (z.2.2 g x).symm
      _ = (∑ x : G, z.1 (g * x)) - ∑ _x : G, z.1 g := Finset.sum_sub_distrib _ _
      _ = (∑ x : G, z.1 x) - (Fintype.card G : k) • z.1 g := by
        rw [Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ (fun _ ↦ rfl),
          Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  calc
    (z : G → M) g = (cinv * (Fintype.card G : k)) • z.1 g := by rw [hcinv, one_smul]
    _ = cinv • ((Fintype.card G : k) • z.1 g) := mul_smul cinv _ _
    _ = -(cinv • ((∑ x : G, z.1 x) - (Fintype.card G : k) • z.1 g)) -
          (-(cinv • ∑ x : G, z.1 x)) := by
      rw [smul_sub]
      abel
    _ = g • m - m := by
      dsimp only [m]
      rw [smul_neg, smul_comm g cinv, hsum_smul]

/-- **Coprime-order vanishing in degree $2$**: if $|G|$ is invertible in $k$ on a finite discrete
group $G$, then `Subsingleton (ContH2 k G M)`. -/
theorem subsingleton_contH2_of_isUnit_card {k G M : Type*} [Field k] [Group G] [TopologicalSpace G]
    [Fintype G] [DiscreteTopology G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulCommClass G k M] (hcard : IsUnit (Fintype.card G : k)) : Subsingleton (ContH2 k G M) := by
  refine subsingleton_of_forall_eq 0 fun ξ ↦ ?_
  obtain ⟨c, rfl⟩ := contH2Mk_surjective k G M ξ
  obtain ⟨u, hu⟩ := hcard
  let cinv : k := ↑u⁻¹
  have hcinv : cinv * (Fintype.card G : k) = 1 := hu ▸ Units.inv_mul u
  let f : G → M := fun g ↦ cinv • ∑ y : G, c.1 (g, y)
  rw [contH2Mk_eq_zero_iff, mem_contTwoCoboundarySubmodule_iff]
  refine ⟨f, IsLocallyConstant.of_discrete f, fun g h ↦ ?_⟩
  have hrel : (∑ y : G, g • c.1 (h, y)) - (∑ y : G, c.1 (g * h, y)) + (∑ y : G, c.1 (g, y)) =
      (Fintype.card G : k) • c.1 (g, h) := by
    have hshift : (∑ y : G, c.1 (g, h * y)) = ∑ y : G, c.1 (g, y) :=
      Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ (fun _ ↦ rfl)
    calc
      (∑ y : G, g • c.1 (h, y)) - (∑ y : G, c.1 (g * h, y)) + (∑ y : G, c.1 (g, y)) =
          (∑ y : G, g • c.1 (h, y)) - (∑ y : G, c.1 (g * h, y)) + (∑ y : G, c.1 (g, h * y)) := by
        rw [hshift]
      _ = ∑ y : G, (g • c.1 (h, y) - c.1 (g * h, y) + c.1 (g, h * y)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      _ = ∑ _y : G, c.1 (g, h) := Finset.sum_congr rfl fun y _ ↦ sub_eq_zero.mp (c.2.2 g h y)
      _ = (Fintype.card G : k) • c.1 (g, h) := by
        rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  calc
    g • f h - f (g * h) + f g =
        cinv • ((∑ y : G, g • c.1 (h, y)) - (∑ y : G, c.1 (g * h, y)) + (∑ y : G, c.1 (g, y))) := by
      dsimp only [f]
      rw [smul_comm g cinv, Finset.smul_sum, smul_add, smul_sub]
    _ = cinv • ((Fintype.card G : k) • c.1 (g, h)) := by rw [hrel]
    _ = (c : G × G → M) (g, h) := by rw [← mul_smul, hcinv, one_smul]

/-- Under a trivial $G$-action, `contOneCoboundarySubmodule` is `⊥`. -/
theorem contOneCoboundarySubmodule_eq_bot_of_smul_eq_self {k G M : Type*} [Field k] [Group G]
    [TopologicalSpace G] [AddCommGroup M] [Module k M] [DistribMulAction G M]
    [SMulCommClass G k M] [IsDiscreteContGModule G M] (htriv : ∀ (g : G) (m : M), g • m = m) :
    contOneCoboundarySubmodule k G M = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun z hz ↦ by
    obtain ⟨m, hm⟩ := (mem_contOneCoboundarySubmodule_iff k G M).mp hz
    exact Subtype.ext <| funext fun g ↦ by simp [hm g, htriv g m]

/-- **Sharpness of Mazur's $\Phi_p$ condition**: for $G = \prod_{i \in \mathbb{N}}
\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$ acting trivially on any nontrivial
$\mathbb{F}_p$-vector space $M$, $H^1_{\mathrm{cont}}(G, M)$ is infinite-dimensional. -/
theorem not_moduleFinite_contH1_pi_zmod_of_smul_eq_self (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] [Nontrivial M]
    [DistribMulAction (∀ _ : ℕ, Multiplicative (ZMod p)) M]
    [SMulCommClass (∀ _ : ℕ, Multiplicative (ZMod p)) (ZMod p) M]
    [IsDiscreteContGModule (∀ _ : ℕ, Multiplicative (ZMod p)) M]
    (htriv : ∀ (g : ∀ _ : ℕ, Multiplicative (ZMod p)) (m : M), g • m = m) :
    ¬ Module.Finite (ZMod p) (ContH1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M) := by
  intro hfinMod
  have hfin : Finite (ContH1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M) :=
    finite_of_field_moduleFinite (K := ZMod p)
  obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
  let coordCocycle (i : ℕ) : ContZ1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M :=
    ⟨fun g ↦ Multiplicative.toAdd (g i) • m₀,
      ((IsLocallyConstant.iff_continuous (fun g : ∀ _ : ℕ, Multiplicative (ZMod p) ↦ g i)).mpr
        (continuous_apply i)).comp fun x ↦ Multiplicative.toAdd x • m₀,
      fun g h ↦ by
        change Multiplicative.toAdd (g i * h i) • m₀ = _
        rw [toAdd_mul, add_smul, htriv g (Multiplicative.toAdd (h i) • m₀)]⟩
  let projClass (i : ℕ) : ContH1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M :=
    contH1Mk (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M (coordCocycle i)
  have hinj : Function.Injective projClass := by
    classical
    intro i j hij
    by_contra hne
    have hmem : coordCocycle i - coordCocycle j ∈
        contOneCoboundarySubmodule (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M :=
      (contH1Mk_eq_iff _ _ _).mp hij
    rw [contOneCoboundarySubmodule_eq_bot_of_smul_eq_self htriv, Submodule.mem_bot,
      sub_eq_zero] at hmem
    have heval := congrArg (fun z : ContZ1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) M ↦
      z.1 (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p)))) hmem
    simp only [coordCocycle, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (Ne.symm hne),
      toAdd_ofAdd, toAdd_one, one_smul, zero_smul] at heval
    exact hm₀ heval
  exact (Infinite.of_injective projClass hinj).not_finite hfin

section TrivialPiZMod

attribute [local instance] trivialDistribMulAction trivialSMulCommClass
  trivialIsDiscreteContGModule

/-- **Sharpness counterexample on trivial coefficients $\mathbb{Z}/p\mathbb{Z}$**. -/
theorem not_moduleFinite_contH1_pi_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Module.Finite (ZMod p)
      (ContH1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p)) (ZMod p)) :=
  not_moduleFinite_contH1_pi_zmod_of_smul_eq_self p fun _ _ ↦ rfl

end TrivialPiZMod

/-- **Sharpness counterexample on the $1$-dimensional trivial adjoint module**. -/
theorem not_moduleFinite_contH1_adjointModule_pi_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Module.Finite (ZMod p)
      (ContH1 (ZMod p) (∀ _ : ℕ, Multiplicative (ZMod p))
        (GaloisDeformation.AdjointModule
          (1 : (∀ _ : ℕ, Multiplicative (ZMod p)) →* GeneralLinearGroup (Fin 1) (ZMod p)))) :=
  not_moduleFinite_contH1_pi_zmod_of_smul_eq_self p fun _ x ↦
    ker_smul_adjointModule_eq_self 1 (by simp) x

end MazurPhiPFiniteness

end MazurDeformation
