/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic Modular Forms and Finite-Class Trace Formula on Definite Groups

Canonical theory of algebraic modular forms on reductive groups compact at every archimedean
place, modeled via finite double-coset class sets `I` with finite arithmetic stabilizers `Γ i`
and unitary finite-dimensional coefficient representations `ρ i : Γ i →* End ℂ V`.

## Main definitions and results

* **Class sets & forms**: `classSetMass`, `IsNeatStabilizer`, `finiteStabFixedSubmodule`,
  `finiteStabAvg`, `IsUnitaryRep`, `AlgModFormSpace`, `algModFormProjector`,
  `finrank_algModFormSpace_eq_trace_sum`.
* **Petersson pairing & trace formula**: `peterssonInner`, `peterssonCore`, `heckeCorrOp`,
  `IsPeterssonAdjointKernel`, `algModFormHeckeOp`, `trace_algModFormHeckeOp`,
  `algModFormHeckeOp_adjoint`, `trace_algModFormHeckeOp_adjoint_comp_self_re_pos_iff`.
* **Simultaneous Hecke spectrum & matching**: `heckeJointEigenspace`, `heckeSpectrumFinset`,
  `heckeJointEigenspace_directSum_isInternal`, `trace_eq_sum_heckeJointMultiplicity`,
  `trace_algModFormHeckeOp_spectral_eq_geometric`, `algModForm_multiplicity_eq_of_algHom_trace_eq`.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Ch. 6. zbMATH 1192.11035, MR2656025.
* L. Clozel, *Motifs et formes automorphes: applications du principe de fonctorialité*,
  Perspect. Math. 10, Academic Press (1990), pp. 77–159. zbMATH 0705.11029, MR1044819.
* L. Clozel, M. Harris, and J.-P. Labesse, *Construction of automorphic Galois representations,
  I*, Ch. [CHL.IV.C], pp. 497–527, in *On the Stabilization of the Trace Formula* (Vol. 1),
  International Press, Somerville, MA (2011), ISBN 978-1-57146-227-5. zbMATH 1255.11027,
  MR2856383.
* R. E. Kottwitz, *Tamagawa numbers*, Ann. of Math. (2) 127 (1988), no. 3, 629–646,
  doi:10.2307/2007007. zbMATH 0678.22012, MR0942522.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Ch. [L.IV.A], pp. 429–470, in
  *On the Stabilization of the Trace Formula* (Vol. 1), International Press, Somerville, MA
  (2011), ISBN 978-1-57146-227-5. zbMATH 1255.11027, MR2856380.
-/

public noncomputable section

open scoped ComplexConjugate Function InnerProductSpace

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

/-! ## Section 1: Finite Class Sets, Arithmetic Stabilizers, and Algebraic Modular Form Spaces -/

section ClassSetAndMass

variable {I : Type*} {Γ : I → Type*}

/-- Stabilizer-weighted arithmetic mass `∑ i : I, |Γ i|⁻¹` of a finite double-coset class set. -/
def classSetMass (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Fintype (Γ i)] : ℝ :=
  ∑ i : I, ((Fintype.card (Γ i) : ℝ)⁻¹)
/-- Neatness of stabilizers: every finite arithmetic stabilizer `Γ i` has cardinality `1`. -/
def IsNeatStabilizer (I : Type*) (Γ : I → Type*) [∀ i, Fintype (Γ i)] : Prop :=
  ∀ i : I, Fintype.card (Γ i) = 1
/-- Under a group structure on each stabilizer, neatness is equivalent to subsingletons. -/
theorem isNeatStabilizer_iff_subsingleton [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] :
    IsNeatStabilizer I Γ ↔ ∀ i : I, Subsingleton (Γ i) :=
  ⟨fun h i => Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (h i)), fun h i => by
    have : Subsingleton (Γ i) := h i; let : Unique (Γ i) := uniqueOfSubsingleton 1
    exact Fintype.card_unique⟩
/-- The arithmetic mass of a finite class set is non-negative. -/
theorem classSetMass_nonneg [Fintype I] [∀ i, Fintype (Γ i)] : 0 ≤ classSetMass I Γ :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
/-- A nonempty finite class set with finite group stabilizers has strictly positive mass. -/
theorem classSetMass_pos [Fintype I] [Nonempty I] [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] :
    0 < classSetMass I Γ := by
  obtain ⟨i₀⟩ := ‹Nonempty I›; have : Nonempty (Γ i₀) := ⟨1⟩
  exact Finset.sum_pos' (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    ⟨i₀, Finset.mem_univ _, inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)⟩
/-- Every finite group stabilizer has cardinality at least `1`, so `classSetMass I Γ ≤ |I|`. -/
theorem classSetMass_le_card [Fintype I] [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)] :
    classSetMass I Γ ≤ Fintype.card I :=
  (Finset.sum_le_sum fun i _ => have : Nonempty (Γ i) := ⟨1⟩
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)).trans (by simp)
/-- At neat level (`|Γ i| = 1`), the arithmetic mass equals the class number `|I|`. -/
theorem classSetMass_of_neat [Fintype I] [∀ i, Fintype (Γ i)] (h : IsNeatStabilizer I Γ) :
    classSetMass I Γ = Fintype.card I := by
  unfold classSetMass; have h1 : ∀ i : I, Fintype.card (Γ i) = 1 := h; simp [h1]

end ClassSetAndMass

section FiberStabilizer

/-- The `ℂ`-submodule `V^G` of vectors fixed by `π : G →* (V →ₗ[ℂ] V)`. -/
def finiteStabFixedSubmodule (G : Type*) [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) : Submodule ℂ V :=
  { carrier := {v : V | ∀ g : G, π g v = v}, add_mem' := fun hu hv g => by simp [hu g, hv g],
    zero_mem' := fun g => by simp, smul_mem' := fun _ _ hv g => by simp [hv g] }
/-- The Reynolds / stabilizer averaging operator `(1 / |G|) ∑_{g ∈ G} π g` on `V`. -/
def finiteStabAvg (G : Type*) [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) : V →ₗ[ℂ] V := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Evaluation formula for `finiteStabAvg`. -/
theorem finiteStabAvg_apply [Fintype G] (π : G →* (V →ₗ[ℂ] V)) (v : V) :
    finiteStabAvg G π v = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v := by
  simp [finiteStabAvg, LinearMap.smul_apply, LinearMap.sum_apply]
/-- Every vector in the image of `finiteStabAvg G π` is invariant under `π`. -/
theorem finiteStabAvg_map_invariant [Fintype G] (π : G →* (V →ₗ[ℂ] V)) (g : G) (v : V) :
    π g (finiteStabAvg G π v) = finiteStabAvg G π v := by
  rw [finiteStabAvg_apply, map_smul, map_sum]; congr 1
  simp_rw [show ∀ h : G, π g (π h v) = π (g * h) v from fun h => by rw [map_mul, mul_apply_eq_comp]]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
/-- `finiteStabAvg G π` fixes every `G`-invariant vector. -/
theorem finiteStabAvg_apply_of_mem [Fintype G] (π : G →* (V →ₗ[ℂ] V)) {v : V}
    (hv : v ∈ finiteStabFixedSubmodule G π) : finiteStabAvg G π v = v := by
  rw [finiteStabAvg_apply, Finset.sum_congr rfl fun g _ => hv g]; have : Nonempty G := ⟨1⟩
  simp [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
/-- `finiteStabAvg G π` is a linear projection onto `V^G`. -/
theorem finiteStabAvg_isProj [Fintype G] (π : G →* (V →ₗ[ℂ] V)) :
    LinearMap.IsProj (finiteStabFixedSubmodule G π) (finiteStabAvg G π) :=
  ⟨fun v g => finiteStabAvg_map_invariant π g v, fun _ hv => finiteStabAvg_apply_of_mem π hv⟩
/-- Exact dimension formula for `V^G` as `(1 / |G|) ∑_g Tr(π g)`. -/
theorem finrank_finiteStabFixedSubmodule [Fintype G] [FiniteDimensional ℂ V]
    (π : G →* (V →ₗ[ℂ] V)) :
    (Module.finrank ℂ (finiteStabFixedSubmodule G π) : ℂ) =
      ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, LinearMap.trace ℂ V (π g) := by
  rw [← (finiteStabAvg_isProj π).trace]; simp [finiteStabAvg, map_smul, map_sum, smul_eq_mul]

end FiberStabilizer

section UnitaryFiber

/-- Unitarity of a group representation `π : G →* (V →ₗ[ℂ] V)` on an inner-product space. -/
def IsUnitaryRep (G : Type*) [Group G] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] (π : G →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ (g : G) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- For a unitary representation, `⟪π g x, y⟫ = ⟪x, π g⁻¹ y⟫`. -/
theorem IsUnitaryRep.inner_left {π : G →* (V →ₗ[ℂ] V)} (hπ : IsUnitaryRep G π) (g : G) (x y : V) :
    ⟪π g x, y⟫_ℂ = ⟪x, π g⁻¹ y⟫_ℂ := by
  rw [← hπ g x (π g⁻¹ y), ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
    one_apply_eq_self]
/-- When `π` is unitary, `finiteStabAvg G π` is symmetric (self-adjoint). -/
theorem IsUnitaryRep.finiteStabAvg_isSymmetric [Fintype G] {π : G →* (V →ₗ[ℂ] V)}
    (hπ : IsUnitaryRep G π) : (finiteStabAvg G π).IsSymmetric := fun x y => by
  rw [finiteStabAvg_apply, finiteStabAvg_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum]; simp only [map_inv₀, map_natCast]; congr 1
  rw [Finset.sum_congr rfl fun g _ => hπ.inner_left g x y]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl

end UnitaryFiber

section AlgModFormDefs

/-- The `ℂ`-submodule of `I → V` consisting of stabilizer-invariant tuples `f`. -/
def algModFormSubmodule (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) : Submodule ℂ (I → V) :=
  { carrier := {f : I → V | ∀ (i : I) (γ : Γ i), ρ i γ (f i) = f i},
    add_mem' := fun hf hg i γ => by simp [hf i γ, hg i γ],
    zero_mem' := fun i γ => by simp, smul_mem' := fun _ _ hf i γ => by simp [hf i γ] }
/-- Space of algebraic modular forms on a class set `I` with stabilizers `Γ i` and coefficient
representations `ρ i : Γ i →* (V →ₗ[ℂ] V)`, carrying the canonical Petersson inner product. -/
@[ext]
structure AlgModFormSpace (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) where
  /-- The underlying class-indexed tuple of vectors in `V`. -/
  toFun : I → V
  /-- Invariance under each arithmetic stabilizer `Γ i`. -/
  invariant : ∀ (i : I) (γ : Γ i), ρ i γ (toFun i) = toFun i

section AlgModFormInstances

variable {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

instance instFunLikeAlgModFormSpace : FunLike (AlgModFormSpace I Γ ρ) I V where
  coe := AlgModFormSpace.toFun
  coe_injective _ _ h := AlgModFormSpace.ext h
instance instAddCommGroupAlgModFormSpace : AddCommGroup (AlgModFormSpace I Γ ρ) :=
  let : Zero (AlgModFormSpace I Γ ρ) := ⟨⟨0, fun _ _ => by simp⟩⟩
  let : Add (AlgModFormSpace I Γ ρ) :=
    ⟨fun f g => ⟨f.toFun + g.toFun, fun i γ => by simp [f.invariant i γ, g.invariant i γ]⟩⟩
  let : Neg (AlgModFormSpace I Γ ρ) := ⟨fun f => ⟨-f.toFun, fun i γ => by simp [f.invariant i γ]⟩⟩
  let : Sub (AlgModFormSpace I Γ ρ) :=
    ⟨fun f g => ⟨f.toFun - g.toFun, fun i γ => by simp [f.invariant i γ, g.invariant i γ]⟩⟩
  let : SMul ℕ (AlgModFormSpace I Γ ρ) :=
    ⟨fun n f => ⟨n • f.toFun, fun i γ => by simp [f.invariant i γ]⟩⟩
  let : SMul ℤ (AlgModFormSpace I Γ ρ) :=
    ⟨fun n f => ⟨n • f.toFun, fun i γ => by simp [f.invariant i γ]⟩⟩
  Function.Injective.addCommGroup AlgModFormSpace.toFun (fun _ _ => AlgModFormSpace.ext) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance instInhabitedAlgModFormSpace : Inhabited (AlgModFormSpace I Γ ρ) := ⟨0⟩
instance instModuleAlgModFormSpace : Module ℂ (AlgModFormSpace I Γ ρ) :=
  let : SMul ℂ (AlgModFormSpace I Γ ρ) :=
    ⟨fun c f => ⟨c • f.toFun, fun i γ => by simp [f.invariant i γ]⟩⟩
  Function.Injective.module ℂ (AddMonoidHom.mk' AlgModFormSpace.toFun fun _ _ => rfl)
    (fun _ _ => AlgModFormSpace.ext) fun _ _ => rfl
@[simp] theorem AlgModFormSpace.zero_apply (i : I) : (0 : AlgModFormSpace I Γ ρ) i = 0 := rfl

end AlgModFormInstances

/-- Canonical linear embedding `AlgModFormSpace I Γ ρ →ₗ[ℂ] (I → V)`. -/
def algModFormSpaceToPi (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    AlgModFormSpace I Γ ρ →ₗ[ℂ] (I → V) :=
  { toFun := AlgModFormSpace.toFun, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Linear equivalence `AlgModFormSpace I Γ ρ ≃ₗ[ℂ] ∀ i : I, V^{Γ_i}`. -/
def algModFormSpaceEquivPiFixed (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    AlgModFormSpace I Γ ρ ≃ₗ[ℂ] (∀ i : I, finiteStabFixedSubmodule (Γ i) (ρ i)) :=
  { toFun := fun f i => ⟨f i, f.invariant i⟩,
    invFun := fun g => ⟨fun i => (g i).1, fun i γ => (g i).2 γ⟩,
    left_inv := fun _ => rfl, right_inv := fun _ => rfl,
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

section AlgModFormDim
variable {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

instance instFiniteDimensionalAlgModFormSpace [Finite I] [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (AlgModFormSpace I Γ ρ) :=
  LinearEquiv.finiteDimensional (algModFormSpaceEquivPiFixed I Γ ρ).symm
/-- Dimension of `AlgModFormSpace I Γ ρ` as the sum of invariant fiber dimensions. -/
theorem finrank_algModFormSpace_eq_sum_fiber_finrank [Fintype I] [FiniteDimensional ℂ V] :
    Module.finrank ℂ (AlgModFormSpace I Γ ρ) =
      ∑ i : I, Module.finrank ℂ (finiteStabFixedSubmodule (Γ i) (ρ i)) := by
  rw [(algModFormSpaceEquivPiFixed I Γ ρ).finrank_eq, Module.finrank_pi_fintype]

end AlgModFormDim
end AlgModFormDefs

section GlobalProjector

/-- Global stabilizer-averaging endomorphism on `I → V`. -/
def algModFormProjector (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    (I → V) →ₗ[ℂ] (I → V) :=
  { toFun := fun f i => finiteStabAvg (Γ i) (ρ i) (f i),
    map_add' := fun _ _ => funext fun i => map_add (finiteStabAvg (Γ i) (ρ i)) _ _,
    map_smul' := fun c _ => funext fun i => map_smul (finiteStabAvg (Γ i) (ρ i)) c _ }
/-- Stabilizer invariance of `algModFormProjector`. -/
theorem algModFormProjector_invariant {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
    [∀ i, Fintype (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (f : I → V) (i : I) (γ : Γ i) :
    ρ i γ (algModFormProjector I Γ ρ f i) = algModFormProjector I Γ ρ f i :=
  finiteStabAvg_map_invariant (ρ i) γ (f i)
/-- Surjective linear projection `(I → V) →ₗ[ℂ] AlgModFormSpace I Γ ρ`. -/
def algModFormProjectorMap (I : Type*) (Γ : I → Type*) [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) :
    (I → V) →ₗ[ℂ] AlgModFormSpace I Γ ρ :=
  { toFun := fun f => ⟨algModFormProjector I Γ ρ f, algModFormProjector_invariant f⟩,
    map_add' := fun _ _ => AlgModFormSpace.ext (map_add (algModFormProjector I Γ ρ) _ _),
    map_smul' := fun _ _ => AlgModFormSpace.ext (map_smul (algModFormProjector I Γ ρ) _ _) }

variable {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

/-- `algModFormProjector` fixes every element of `algModFormSubmodule I Γ ρ`. -/
theorem algModFormProjector_apply_of_mem {f : I → V} (hf : f ∈ algModFormSubmodule I Γ ρ) :
    algModFormProjector I Γ ρ f = f := funext fun i => finiteStabAvg_apply_of_mem (ρ i) (hf i)
/-- Idempotence and exact image of `algModFormProjector`. -/
theorem algModFormProjector_idempotent_and_range :
    (algModFormProjector I Γ ρ).comp (algModFormProjector I Γ ρ) = algModFormProjector I Γ ρ ∧
      LinearMap.range (algModFormProjector I Γ ρ) = algModFormSubmodule I Γ ρ :=
  ⟨LinearMap.ext fun f => algModFormProjector_apply_of_mem (algModFormProjector_invariant f),
    Submodule.ext fun f => ⟨fun ⟨g, hg⟩ i γ => hg ▸ algModFormProjector_invariant g i γ,
      fun hf => ⟨f, algModFormProjector_apply_of_mem hf⟩⟩⟩
@[simp] theorem algModFormProjectorMap_comp_toPi :
    (algModFormProjectorMap I Γ ρ).comp (algModFormSpaceToPi I Γ ρ) = LinearMap.id :=
  LinearMap.ext fun f => AlgModFormSpace.ext (algModFormProjector_apply_of_mem f.invariant)
@[simp] theorem toPi_comp_algModFormProjectorMap :
    (algModFormSpaceToPi I Γ ρ).comp (algModFormProjectorMap I Γ ρ) =
      algModFormProjector I Γ ρ := by rfl
/-- Exact dimension and identity-trace formula for algebraic modular forms on a finite class set. -/
theorem finrank_algModFormSpace_eq_trace_sum [Fintype I] [FiniteDimensional ℂ V] :
    (Module.finrank ℂ (AlgModFormSpace I Γ ρ) : ℂ) =
      ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * ∑ γ : Γ i, LinearMap.trace ℂ V (ρ i γ) := by
  rw [finrank_algModFormSpace_eq_sum_fiber_finrank, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => finrank_finiteStabFixedSubmodule (ρ i)
/-- At neat level (`|Γ i| = 1`), `dim_ℂ (AlgModFormSpace I Γ ρ) = |I| * dim_ℂ V`. -/
theorem finrank_algModFormSpace_of_neat [Fintype I] [FiniteDimensional ℂ V]
    (h : IsNeatStabilizer I Γ) :
    Module.finrank ℂ (AlgModFormSpace I Γ ρ) = Fintype.card I * Module.finrank ℂ V := by
  have hsub := isNeatStabilizer_iff_subsingleton.mp h
  refine Nat.cast_injective (R := ℂ) ?_; rw [finrank_algModFormSpace_eq_trace_sum, Nat.cast_mul]
  have hterm : ∀ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * ∑ γ : Γ i, LinearMap.trace ℂ V (ρ i γ) =
      (Module.finrank ℂ V : ℂ) := fun i => by
    have : Subsingleton (Γ i) := hsub i
    rw [h i, show (Finset.univ : Finset (Γ i)) = {1} by ext γ; simp [Subsingleton.elim γ 1]]
    simp [LinearMap.trace_one]
  simp [hterm]

end GlobalProjector

/-! ## Section 2: Stabilizer-Weighted Petersson Inner Product and Unitary Adjointness -/

section PeterssonInner

/-- Stabilizer-weighted Petersson inner product `∑ i : I, |Γ i|⁻¹ * ⟪f i, g i⟫_ℂ`. -/
def peterssonInner (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f g : I → V) : ℂ :=
  ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) * ⟪f i, g i⟫_ℂ

variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Fintype (Γ i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Conjugate-symmetry of `peterssonInner`. -/
theorem peterssonInner_conj_symm (f g : I → V) :
    conj (peterssonInner I Γ g f) = peterssonInner I Γ f g := by
  unfold peterssonInner; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_inv₀, map_natCast, inner_conj_symm]
/-- Additivity of `peterssonInner` in both arguments. -/
theorem peterssonInner_add_left (f₁ f₂ g : I → V) :
    peterssonInner I Γ (f₁ + f₂) g = peterssonInner I Γ f₁ g + peterssonInner I Γ f₂ g := by
  unfold peterssonInner; simp_rw [Pi.add_apply, inner_add_left, mul_add]
  exact Finset.sum_add_distrib
/-- Conjugate-linearity of `peterssonInner` in the first argument and linearity in the second. -/
theorem peterssonInner_smul_left (c : ℂ) (f g : I → V) :
    peterssonInner I Γ (c • f) g = conj c * peterssonInner I Γ f g := by
  unfold peterssonInner; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, inner_smul_left]; ring
/-- Sesquilinearity in the second argument: `peterssonInner f (c • g₁ + g₂)`. -/
theorem peterssonInner_linear_right (c : ℂ) (f g₁ g₂ : I → V) :
    peterssonInner I Γ f (c • g₁ + g₂) =
      c * peterssonInner I Γ f g₁ + peterssonInner I Γ f g₂ := by
  unfold peterssonInner
  simp_rw [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right, mul_add]
  rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- Real part of the Petersson self-pairing as weighted sum of squared norms. -/
theorem peterssonInner_self_re (f : I → V) :
    (peterssonInner I Γ f f).re = ∑ i : I, ((Fintype.card (Γ i) : ℝ)⁻¹) * ‖f i‖ ^ 2 := by
  unfold peterssonInner; rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show ((Fintype.card (Γ i) : ℂ)⁻¹) = (((Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, show (⟪f i, f i⟫_ℂ).re = ‖f i‖ ^ 2 by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (f i)]
/-- Non-negativity of `(peterssonInner I Γ f f).re`. -/
theorem peterssonInner_self_re_nonneg (f : I → V) : 0 ≤ (peterssonInner I Γ f f).re := by
  rw [peterssonInner_self_re]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _)
/-- Strict positivity of `(peterssonInner I Γ f f).re` for nonzero `f`. -/
theorem peterssonInner_self_re_pos [∀ i, Group (Γ i)] {f : I → V} (hf : f ≠ 0) :
    0 < (peterssonInner I Γ f f).re := by
  rw [peterssonInner_self_re]
  obtain ⟨i₀, hi₀⟩ : ∃ i : I, f i ≠ 0 := by by_contra h; push Not at h; exact hf (funext h)
  have : Nonempty (Γ i₀) := ⟨1⟩
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
    ⟨i₀, Finset.mem_univ _, mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
      (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
/-- Positive-definiteness: `peterssonInner I Γ f f = 0 ↔ f = 0`. -/
theorem peterssonInner_self_eq_zero_iff [∀ i, Group (Γ i)] {f : I → V} :
    peterssonInner I Γ f f = 0 ↔ f = 0 :=
  ⟨fun h => by_contra fun hf => by
      have hp := peterssonInner_self_re_pos (Γ := Γ) hf
      rw [h, Complex.zero_re] at hp; exact lt_irrefl 0 hp,
    fun h => by simp [h, peterssonInner]⟩
/-- At neat level, `peterssonInner` equals the unweighted sum `∑ i, ⟪f i, g i⟫`. -/
theorem peterssonInner_of_neat (h : IsNeatStabilizer I Γ) (f g : I → V) :
    peterssonInner I Γ f g = ∑ i : I, ⟪f i, g i⟫_ℂ := by
  unfold peterssonInner; have h1 : ∀ i : I, Fintype.card (Γ i) = 1 := h; simp [h1]
/-- Cauchy–Schwarz inequality for `peterssonInner`. -/
theorem peterssonInner_cauchy_schwarz (f g : I → V) :
    ‖peterssonInner I Γ f g‖ ≤
      Real.sqrt (peterssonInner I Γ f f).re * Real.sqrt (peterssonInner I Γ g g).re := by
  let sc (h : I → V) : PiLp 2 (fun _ : I => V) :=
    WithLp.toLp 2 fun i => ((Real.sqrt (Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) • h i
  have hinner : ∀ u v : I → V, ⟪sc u, sc v⟫_ℂ = peterssonInner I Γ u v := fun u v => by
    rw [PiLp.inner_apply]; unfold peterssonInner; refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪(((Real.sqrt (Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) • u i),
      (((Real.sqrt (Fintype.card (Γ i) : ℝ)⁻¹ : ℝ) : ℂ) • v i)⟫_ℂ = _
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr (Nat.cast_nonneg _))]; push_cast; rfl
  have hnorm : ∀ u : I → V, ‖sc u‖ = Real.sqrt (peterssonInner I Γ u u).re := fun u => by
    rw [← Real.sqrt_sq (norm_nonneg _), InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner]; rfl
  rw [← hinner f g, ← hnorm f, ← hnorm g]; exact norm_inner_le_norm (sc f) (sc g)
/-- Self-adjointness of `algModFormProjector` with respect to `peterssonInner` for unitary `ρ`. -/
theorem peterssonInner_algModFormProjector_left [∀ i, Group (Γ i)]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (hρ : ∀ i, IsUnitaryRep (Γ i) (ρ i)) (f g : I → V) :
    peterssonInner I Γ (algModFormProjector I Γ ρ f) g =
      peterssonInner I Γ f (algModFormProjector I Γ ρ g) := by
  unfold peterssonInner
  exact Finset.sum_congr rfl fun i _ => congrArg _ ((hρ i).finiteStabAvg_isSymmetric (f i) (g i))

end PeterssonInner

section AlgModFormHilbertStructure

/-- The `InnerProductSpace.Core` defining the Petersson structure on `AlgModFormSpace`. -/
@[expose, instance_reducible]
def peterssonCore (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Group (Γ i)]
    [∀ i, Fintype (Γ i)] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) : InnerProductSpace.Core ℂ (AlgModFormSpace I Γ ρ) :=
  { inner := fun f g => peterssonInner I Γ f.toFun g.toFun,
    conj_inner_symm := fun f g => peterssonInner_conj_symm f.toFun g.toFun,
    re_inner_nonneg := fun f => peterssonInner_self_re_nonneg f.toFun,
    add_left := fun f₁ f₂ g => peterssonInner_add_left f₁.toFun f₂.toFun g.toFun,
    smul_left := fun f g c => peterssonInner_smul_left c f.toFun g.toFun,
    definite := fun _ hf => AlgModFormSpace.ext (peterssonInner_self_eq_zero_iff.mp hf) }

variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

instance instNormedAddCommGroupAlgModFormSpace : NormedAddCommGroup (AlgModFormSpace I Γ ρ) :=
  (peterssonCore I Γ ρ).toNormedAddCommGroup
instance instInnerProductSpaceAlgModFormSpace : InnerProductSpace ℂ (AlgModFormSpace I Γ ρ) :=
  { toModule := instModuleAlgModFormSpace,
    norm_smul_le := fun c f => le_of_eq ((peterssonCore I Γ ρ).toNormedSpaceCore.norm_smul c f),
    inner := fun f g => peterssonInner I Γ f.toFun g.toFun,
    norm_sq_eq_re_inner := fun f => Real.sq_sqrt (peterssonInner_self_re_nonneg f.toFun),
    conj_inner_symm := fun f g => peterssonInner_conj_symm f.toFun g.toFun,
    add_left := fun f₁ f₂ g => peterssonInner_add_left f₁.toFun f₂.toFun g.toFun,
    smul_left := fun f g c => peterssonInner_smul_left c f.toFun g.toFun }
/-- The inner product on `AlgModFormSpace I Γ ρ` equals `peterssonInner`. -/
theorem algModFormSpace_inner_eq (f g : AlgModFormSpace I Γ ρ) :
    ⟪f, g⟫_ℂ = peterssonInner I Γ f.toFun g.toFun := rfl
/-- Squared Petersson norm formula on `AlgModFormSpace I Γ ρ`. -/
theorem algModFormSpace_norm_sq_eq (f : AlgModFormSpace I Γ ρ) :
    ‖f‖ ^ 2 = ∑ i : I, ((Fintype.card (Γ i) : ℝ)⁻¹) * ‖f i‖ ^ 2 := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), algModFormSpace_inner_eq]
  exact peterssonInner_self_re f.toFun

end AlgModFormHilbertStructure

section HeckeCorrespondence

variable {I : Type*} {V : Type*}

/-- Block-kernel Hecke correspondence operator `(heckeCorrOp K f) i = ∑ j : I, K i j (f j)`. -/
def heckeCorrOp [Fintype I] [AddCommGroup V] [Module ℂ V]
    (K : I → I → (V →ₗ[ℂ] V)) : (I → V) →ₗ[ℂ] (I → V) :=
  { toFun := fun f i => ∑ j : I, K i j (f j),
    map_add' := fun _ _ => funext fun _ => by simp [Finset.sum_add_distrib],
    map_smul' := fun _ _ => funext fun _ => by simp [Finset.smul_sum] }
/-- Evaluation formula for `heckeCorrOp`. -/
theorem heckeCorrOp_apply [Fintype I] [AddCommGroup V] [Module ℂ V]
    (K : I → I → (V →ₗ[ℂ] V)) (f : I → V) (i : I) :
    heckeCorrOp K f i = ∑ j : I, K i j (f j) := by rfl
/-- Convolution of two Hecke correspondence kernels. -/
def heckeCorrKernelComp [Fintype I] [AddCommGroup V] [Module ℂ V]
    (K₁ K₂ : I → I → (V →ₗ[ℂ] V)) : I → I → (V →ₗ[ℂ] V) :=
  fun i j => ∑ k : I, (K₁ i k).comp (K₂ k j)
/-- Operator composition corresponds to kernel convolution. -/
theorem heckeCorrOp_comp [Fintype I] [AddCommGroup V] [Module ℂ V]
    (K₁ K₂ : I → I → (V →ₗ[ℂ] V)) :
    (heckeCorrOp K₁).comp (heckeCorrOp K₂) = heckeCorrOp (heckeCorrKernelComp K₁ K₂) :=
  LinearMap.ext fun _ => funext fun _ => by
    simp only [LinearMap.comp_apply, heckeCorrOp_apply, heckeCorrKernelComp, LinearMap.sum_apply,
      map_sum]; rw [Finset.sum_comm]
/-- Mass-balance Petersson adjointness relation `|Γ i|⁻¹ • (K i j)† = |Γ j|⁻¹ • Kstar j i`. -/
def IsPeterssonAdjointKernel (I : Type*) (Γ : I → Type*) [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (K Kstar : I → I → (V →ₗ[ℂ] V)) : Prop :=
  ∀ i j : I, ((Fintype.card (Γ i) : ℂ)⁻¹) • (K i j).adjoint =
    ((Fintype.card (Γ j) : ℂ)⁻¹) • Kstar j i
/-- Petersson self-adjointness of a Hecke kernel: `|Γ i|⁻¹ • (K i j)† = |Γ j|⁻¹ • K j i`. -/
def IsPeterssonSelfAdjointKernel (I : Type*) (Γ : I → Type*) [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (K : I → I → (V →ₗ[ℂ] V)) : Prop := IsPeterssonAdjointKernel I Γ K K
/-- Canonical mass-balanced adjoint kernel `K^*_{i,j} = (|Γ i| / |Γ j|) • (K_{j,i})†`. -/
def heckeCorrAdjointKernel (I : Type*) (Γ : I → Type*) [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (K : I → I → (V →ₗ[ℂ] V)) : I → I → (V →ₗ[ℂ] V) :=
  fun i j => ((Fintype.card (Γ i) : ℂ) / (Fintype.card (Γ j) : ℂ)) • (K j i).adjoint
/-- `heckeCorrAdjointKernel I Γ K` satisfies mass-balance Petersson adjointness. -/
theorem heckeCorrAdjointKernel_isPeterssonAdjoint {Γ : I → Type*} [∀ i, Group (Γ i)]
    [∀ i, Fintype (Γ i)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (K : I → I → (V →ₗ[ℂ] V)) :
    IsPeterssonAdjointKernel I Γ K (heckeCorrAdjointKernel I Γ K) := fun i j => by
  simp only [heckeCorrAdjointKernel, smul_smul]; have : Nonempty (Γ j) := ⟨1⟩
  congr 1; field_simp [Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Γ j))]
/-- Symmetry of `IsPeterssonAdjointKernel`. -/
theorem IsPeterssonAdjointKernel.symm {Γ : I → Type*} [∀ i, Fintype (Γ i)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K Kstar : I → I → (V →ₗ[ℂ] V)} (h : IsPeterssonAdjointKernel I Γ K Kstar) :
    IsPeterssonAdjointKernel I Γ Kstar K := fun i j => by
  have hij := congrArg LinearMap.adjoint (h j i)
  simp only [map_smulₛₗ, LinearMap.adjoint_adjoint, map_inv₀, map_natCast] at hij; exact hij.symm
/-- Exact Petersson adjointness of Hecke correspondence operators on `I → V`:
under `|Γ i|⁻¹ • (K i j)† = |Γ j|⁻¹ • K^* j i`, `⟪T_K f, g⟫ = ⟪f, T_{K^*} g⟫`. -/
theorem peterssonInner_heckeCorrOp_adjoint [Fintype I] {Γ : I → Type*} [∀ i, Fintype (Γ i)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K Kstar : I → I → (V →ₗ[ℂ] V)} (h : IsPeterssonAdjointKernel I Γ K Kstar) (f g : I → V) :
    peterssonInner I Γ (heckeCorrOp K f) g = peterssonInner I Γ f (heckeCorrOp Kstar g) := by
  unfold peterssonInner; simp only [heckeCorrOp_apply, sum_inner, inner_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij := LinearMap.congr_fun (h i j) (g i); simp only [LinearMap.smul_apply] at hij
  rw [← LinearMap.adjoint_inner_right, ← inner_smul_right, hij, inner_smul_right]
/-- Positive-semidefiniteness `0 ≤ (peterssonInner f (T^* T f)).re` of `T^* T`. -/
theorem peterssonInner_heckeCorrOp_adjoint_comp_re_nonneg [Fintype I] {Γ : I → Type*}
    [∀ i, Fintype (Γ i)] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {K Kstar : I → I → (V →ₗ[ℂ] V)} (h : IsPeterssonAdjointKernel I Γ K Kstar) (f : I → V) :
    0 ≤ (peterssonInner I Γ f (heckeCorrOp (heckeCorrKernelComp Kstar K) f)).re := by
  rw [← heckeCorrOp_comp, LinearMap.comp_apply, ← peterssonInner_heckeCorrOp_adjoint h]
  exact peterssonInner_self_re_nonneg _
/-- At neat level, Petersson self-adjointness reduces to unweighted symmetry `(K i j)† = K j i`. -/
theorem isPeterssonSelfAdjointKernel_of_neat_iff {Γ : I → Type*} [∀ i, Fintype (Γ i)]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (h : IsNeatStabilizer I Γ) (K : I → I → (V →ₗ[ℂ] V)) :
    IsPeterssonSelfAdjointKernel I Γ K ↔ ∀ i j : I, (K i j).adjoint = K j i := by
  have h1 : ∀ k : I, Fintype.card (Γ k) = 1 := h
  simp [IsPeterssonSelfAdjointKernel, IsPeterssonAdjointKernel, h1]

end HeckeCorrespondence

/-! ## Section 3: Geometric-Equals-Spectral Trace Formula for Hecke Correspondences -/

section TraceFormula

/-- Block-matrix trace identity on `I → V`: `Tr(heckeCorrOp K) = ∑ i : I, Tr_V(K i i)`. -/
theorem trace_heckeCorrOp {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (K : I → I → (V →ₗ[ℂ] V)) :
    LinearMap.trace ℂ (I → V) (heckeCorrOp K) = ∑ i : I, LinearMap.trace ℂ V (K i i) := by
  classical
  rw [show heckeCorrOp K = ∑ i : I, ((heckeCorrOp K).comp
      (LinearMap.single ℂ (fun _ : I => V) i)).comp (LinearMap.proj i) from
    LinearMap.ext fun f => funext fun j => by
      simp [heckeCorrOp_apply, Finset.sum_apply, Pi.single_apply, apply_ite], map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']; congr 1; ext v
  simp [heckeCorrOp_apply, Pi.single_apply, apply_ite]
/-- Stabilizer-equivariance: `heckeCorrOp K` preserves `AlgModFormSpace I Γ ρ`. -/
def IsStabEquivariantKernel (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Group (Γ i)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V))
    (K : I → I → (V →ₗ[ℂ] V)) : Prop :=
  ∀ (f : AlgModFormSpace I Γ ρ) (i : I) (γ : Γ i),
    ρ i γ (heckeCorrOp K f.toFun i) = heckeCorrOp K f.toFun i
/-- Projected Hecke operator on `AlgModFormSpace I Γ ρ` induced by a kernel `K`. -/
def algModFormHeckeOp (I : Type*) [Fintype I] (Γ : I → Type*) [∀ i, Group (Γ i)]
    [∀ i, Fintype (Γ i)] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)) (K : I → I → (V →ₗ[ℂ] V)) :
    AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ :=
  (algModFormProjectorMap I Γ ρ).comp ((heckeCorrOp K).comp (algModFormSpaceToPi I Γ ρ))

variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] {V : Type*}

/-- Sufficient fiberwise left-invariance criterion for `IsStabEquivariantKernel`. -/
theorem isStabEquivariantKernel_of_left_invariant [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {K : I → I → (V →ₗ[ℂ] V)}
    (h : ∀ i j (γ : Γ i), (ρ i γ).comp (K i j) = K i j) :
    IsStabEquivariantKernel I Γ ρ K := fun f i γ => by
  rw [heckeCorrOp_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (h i j γ) (f j)

variable [∀ i, Fintype (Γ i)]

/-- Evaluation formula for `algModFormHeckeOp`. -/
theorem algModFormHeckeOp_apply_toFun [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (K : I → I → (V →ₗ[ℂ] V)) (f : AlgModFormSpace I Γ ρ) :
    (algModFormHeckeOp I Γ ρ K f).toFun = algModFormProjector I Γ ρ (heckeCorrOp K f.toFun) := by
  rfl
/-- For a stabilizer-equivariant kernel `K`, `algModFormHeckeOp K` coincides with `heckeCorrOp`. -/
theorem algModFormHeckeOp_apply_toFun_of_equivariant [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {K : I → I → (V →ₗ[ℂ] V)}
    (hK : IsStabEquivariantKernel I Γ ρ K) (f : AlgModFormSpace I Γ ρ) :
    (algModFormHeckeOp I Γ ρ K f).toFun = heckeCorrOp K f.toFun :=
  algModFormProjector_apply_of_mem (hK f)
/-- Linearity of `algModFormHeckeOp` in the kernel: `algModFormHeckeOp (c • K₁ + K₂)`. -/
theorem algModFormHeckeOp_linear [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (c : ℂ) (K₁ K₂ : I → I → (V →ₗ[ℂ] V)) :
    algModFormHeckeOp I Γ ρ (c • K₁ + K₂) =
      c • algModFormHeckeOp I Γ ρ K₁ + algModFormHeckeOp I Γ ρ K₂ :=
  LinearMap.ext fun f => AlgModFormSpace.ext (by
    rw [algModFormHeckeOp_apply_toFun, show heckeCorrOp (c • K₁ + K₂) f.toFun =
      c • heckeCorrOp K₁ f.toFun + heckeCorrOp K₂ f.toFun from funext fun _ => by
        simp [heckeCorrOp_apply, Finset.sum_add_distrib, Finset.smul_sum]]; simp; rfl)
/-- Multiplicativity of `algModFormHeckeOp` when the right kernel is stabilizer-equivariant. -/
theorem algModFormHeckeOp_comp_of_equivariant [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {K₁ K₂ : I → I → (V →ₗ[ℂ] V)}
    (hK₂ : IsStabEquivariantKernel I Γ ρ K₂) :
    algModFormHeckeOp I Γ ρ (heckeCorrKernelComp K₁ K₂) =
      (algModFormHeckeOp I Γ ρ K₁).comp (algModFormHeckeOp I Γ ρ K₂) :=
  LinearMap.ext fun f => AlgModFormSpace.ext (by
    simp only [LinearMap.comp_apply, algModFormHeckeOp_apply_toFun, ← heckeCorrOp_comp,
      algModFormHeckeOp_apply_toFun_of_equivariant hK₂ f])
/-- Exact finite-class geometric-equals-spectral trace formula for Hecke correspondences on
algebraic modular forms (Labesse 2011 §5; Bellaïche–Chenevier 2009 Ch. 6):
`Tr(algModFormHeckeOp K) = ∑ i : I, |Γ i|⁻¹ * ∑ γ : Γ i, Tr_V(K i i ∘ ρ i γ)`. -/
theorem trace_algModFormHeckeOp [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (K : I → I → (V →ₗ[ℂ] V)) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K) =
      ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) *
        ∑ γ : Γ i, LinearMap.trace ℂ V ((K i i).comp (ρ i γ)) := by
  have hcyc : LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K) =
      LinearMap.trace ℂ (I → V) ((heckeCorrOp K).comp (algModFormProjector I Γ ρ)) := by
    unfold algModFormHeckeOp
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, toPi_comp_algModFormProjectorMap,
      LinearMap.trace_comp_comm']
  rw [hcyc, show (heckeCorrOp K).comp (algModFormProjector I Γ ρ) =
      heckeCorrOp (fun i j => (K i j).comp (finiteStabAvg (Γ j) (ρ j))) from
      LinearMap.ext fun f => funext fun i => by simp [heckeCorrOp_apply, algModFormProjector],
    trace_heckeCorrOp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (K i i).comp (finiteStabAvg (Γ i) (ρ i)) =
      ((Fintype.card (Γ i) : ℂ)⁻¹) • ∑ γ : Γ i, (K i i).comp (ρ i γ) from
      LinearMap.ext fun v => by simp [finiteStabAvg_apply, map_smul, map_sum, LinearMap.sum_apply],
    map_smul, map_sum, smul_eq_mul]
/-- Linearity (additivity and homogeneity) and conjugation invariance of the Hecke trace. -/
theorem trace_algModFormHeckeOp_linear_conj [AddCommGroup V] [Module ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (c : ℂ) (K₁ K₂ : I → I → (V →ₗ[ℂ] V))
    (e : AlgModFormSpace I Γ ρ ≃ₗ[ℂ] AlgModFormSpace I Γ ρ) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ (c • K₁ + K₂)) =
        c * LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K₁) +
          LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K₂) ∧
      LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (e.conj (algModFormHeckeOp I Γ ρ K₁)) =
        LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K₁) :=
  ⟨by rw [algModFormHeckeOp_linear, map_add, map_smul, smul_eq_mul],
    LinearMap.trace_conj' (algModFormHeckeOp I Γ ρ K₁) e⟩
/-- At neat level, `Tr(algModFormHeckeOp K) = ∑ i : I, Tr_V(K i i)`. -/
theorem trace_algModFormHeckeOp_of_neat [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (h : IsNeatStabilizer I Γ) (K : I → I → (V →ₗ[ℂ] V)) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (algModFormHeckeOp I Γ ρ K) =
      ∑ i : I, LinearMap.trace ℂ V (K i i) := by
  rw [trace_algModFormHeckeOp]; have hsub := isNeatStabilizer_iff_subsingleton.mp h
  refine Finset.sum_congr rfl fun i _ => ?_; have : Subsingleton (Γ i) := hsub i
  rw [h i, show (Finset.univ : Finset (Γ i)) = {1} by ext γ; simp [Subsingleton.elim γ 1]]
  simp [Module.End.one_eq_id]
/-- Petersson adjointness of projected Hecke operators on `AlgModFormSpace I Γ ρ`. -/
theorem algModFormHeckeOp_adjoint [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (hρ : ∀ i, IsUnitaryRep (Γ i) (ρ i))
    {K Kstar : I → I → (V →ₗ[ℂ] V)} (hK : IsPeterssonAdjointKernel I Γ K Kstar) :
    (algModFormHeckeOp I Γ ρ K).adjoint = algModFormHeckeOp I Γ ρ Kstar := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro f g
  rw [algModFormSpace_inner_eq, algModFormSpace_inner_eq, algModFormHeckeOp_apply_toFun,
    algModFormHeckeOp_apply_toFun, peterssonInner_algModFormProjector_left hρ,
    algModFormProjector_apply_of_mem g.invariant, peterssonInner_heckeCorrOp_adjoint hK.symm,
    ← peterssonInner_algModFormProjector_left hρ, algModFormProjector_apply_of_mem f.invariant]
/-- A Petersson self-adjoint kernel induces a symmetric operator on `AlgModFormSpace I Γ ρ`. -/
theorem algModFormHeckeOp_isSymmetric [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (hρ : ∀ i, IsUnitaryRep (Γ i) (ρ i))
    {K : I → I → (V →ₗ[ℂ] V)} (hK : IsPeterssonSelfAdjointKernel I Γ K) :
    (algModFormHeckeOp I Γ ρ K).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff']
  exact algModFormHeckeOp_adjoint hρ hK
/-- Hilbert–Schmidt trace positivity and faithfulness on a finite-dimensional complex
inner-product space: `0 ≤ (Tr(T† ∘ T)).re` and `0 < (Tr(T† ∘ T)).re ↔ T ≠ 0`. -/
theorem trace_adjoint_comp_self_pos_and_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E) :
    0 ≤ (LinearMap.trace ℂ E (T.adjoint.comp T)).re ∧
      (0 < (LinearMap.trace ℂ E (T.adjoint.comp T)).re ↔ T ≠ 0) := by
  let e := stdOrthonormalBasis ℂ E
  have htr : (LinearMap.trace ℂ E (T.adjoint.comp T)).re = ∑ b, ‖T (e b)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner (T.adjoint.comp T) e, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (T (e b))
  rw [htr]
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, fun hpos h0 => by simp [h0] at hpos,
    fun hne => ?_⟩
  obtain ⟨b₀, hb₀⟩ : ∃ b, T (e b) ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (e.toBasis.ext fun b => by simp [hall b])
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨b₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hb₀)⟩
/-- Positivity and faithfulness of the convolution-square trace on `AlgModFormSpace I Γ ρ`:
`0 ≤ (Tr((algModFormHeckeOp K)† ∘ (algModFormHeckeOp K))).re` with strict positivity iff
`algModFormHeckeOp K ≠ 0`. -/
theorem trace_algModFormHeckeOp_adjoint_comp_self_re_pos_iff [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} (K : I → I → (V →ₗ[ℂ] V)) :
    0 ≤ (LinearMap.trace ℂ (AlgModFormSpace I Γ ρ)
      ((algModFormHeckeOp I Γ ρ K).adjoint.comp (algModFormHeckeOp I Γ ρ K))).re ∧
    (0 < (LinearMap.trace ℂ (AlgModFormSpace I Γ ρ)
      ((algModFormHeckeOp I Γ ρ K).adjoint.comp (algModFormHeckeOp I Γ ρ K))).re ↔
        algModFormHeckeOp I Γ ρ K ≠ 0) :=
  trace_adjoint_comp_self_pos_and_nonneg (algModFormHeckeOp I Γ ρ K)

end TraceFormula

/-! ## Section 4: Simultaneous Hecke Eigenform Decomposition and Base-Change Matching -/

section SimultaneousHeckeSpectrumLinear
variable {I : Type*} {Γ : I → Type*} [∀ i, Group (Γ i)]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

/-- Joint Hecke eigenspace associated to `T : ℋ → End ℂ (AlgModFormSpace)` and `χ : ℋ → ℂ`. -/
def heckeJointEigenspace {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)) (χ : ℋ → ℂ) :
    Submodule ℂ (AlgModFormSpace I Γ ρ) := ⨅ h : ℋ, Module.End.eigenspace (T h) (χ h)
/-- Membership in `heckeJointEigenspace T χ` is simultaneous eigenform behavior for all `h`. -/
theorem mem_heckeJointEigenspace_iff {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    {χ : ℋ → ℂ} {f : AlgModFormSpace I Γ ρ} :
    f ∈ heckeJointEigenspace T χ ↔ ∀ h : ℋ, T h f = χ h • f := by simp [heckeJointEigenspace]
/-- Spectral multiplicity `m(χ) = dim_ℂ (E_χ)` of a Hecke eigensystem `χ : ℋ → ℂ`. -/
def heckeJointMultiplicity {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)) (χ : ℋ → ℂ) : ℕ :=
  Module.finrank ℂ (heckeJointEigenspace T χ)
/-- Polynomial annihilation: if `P(T)` kills a nonzero eigenform `f` (`T f = μ • f`), `P(μ) = 0`. -/
theorem heckeEigenform_eval_eq_zero_of_aeval_eq_zero
    {T : AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ} {μ : ℂ} {f : AlgModFormSpace I Γ ρ}
    (hf : T f = μ • f) (hf0 : f ≠ 0) (P : Polynomial ℂ) (hP : Polynomial.aeval T P f = 0) :
    P.eval μ = 0 := by
  have hev := Module.End.aeval_apply_of_mem_apply_eq_smul (p := P) hf; rw [hP] at hev
  exact (smul_eq_zero.mp hev.symm).resolve_right hf0

variable [Finite I] [FiniteDimensional ℂ V]

/-- Only finitely many joint Hecke eigensystems have nonzero eigenspace. -/
theorem heckeActiveEigensystems_finite {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)) :
    {χ : ℋ → ℂ | heckeJointEigenspace T χ ≠ ⊥}.Finite := by
  classical
  let A := {χ : ℋ → ℂ | heckeJointEigenspace T χ ≠ ⊥}
  choose v hv_mem hv_ne using fun s : A => Submodule.exists_mem_ne_zero_of_ne_bot s.2
  have hLI : LinearIndependent ℂ v := linearIndependent_iff'.mpr fun S => by
    induction S using Finset.induction_on with
    | empty => intro _ _ _ hs; simp at hs
    | insert a S ha ih =>
      intro g hg
      have hS : ∀ s₀ ∈ S, g s₀ = 0 := fun s₀ hs₀ => by
        obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℋ, s₀.1 h₀ ≠ a.1 h₀ := by
          by_contra h; push Not at h; exact ha (Subtype.ext (funext h) ▸ hs₀)
        have h0 : T h₀ (∑ s ∈ insert a S, g s • v s) -
            a.1 h₀ • (∑ s ∈ insert a S, g s • v s) = 0 := by rw [hg, map_zero, smul_zero, sub_zero]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert ha,
          show T h₀ (g a • v a) - a.1 h₀ • (g a • v a) = 0 by
            rw [map_smul, mem_heckeJointEigenspace_iff.mp (hv_mem a) h₀,
              smul_smul, smul_smul, mul_comm, sub_self], zero_add] at h0
        have hcomb : ∑ s ∈ S, (g s * (s.1 h₀ - a.1 h₀)) • v s = 0 :=
          (Finset.sum_congr rfl fun s _ => by
            rw [map_smul, mem_heckeJointEigenspace_iff.mp (hv_mem s) h₀,
              smul_smul, smul_smul, ← sub_smul]; congr 1; ring).trans h0
        exact (mul_eq_zero.mp (ih _ hcomb s₀ hs₀)).resolve_right (sub_ne_zero.mpr hh₀)
      have hga : g a = 0 := by
        rw [Finset.sum_insert ha, Finset.sum_eq_zero fun s hs => by rw [hS s hs, zero_smul],
          add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right (hv_ne a)
      exact fun s hs => (Finset.mem_insert.mp hs).elim (· ▸ hga) (hS s)
  exact Set.finite_coe_iff.mp hLI.finite
/-- The finite set of active Hecke eigensystems appearing in `AlgModFormSpace I Γ ρ`. -/
def heckeSpectrumFinset {ℋ : Type*}
    (T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)) : Finset (ℋ → ℂ) :=
  (heckeActiveEigensystems_finite T).toFinset
/-- Membership in `heckeSpectrumFinset T` characterizes nonzero joint eigenspaces. -/
theorem mem_heckeSpectrumFinset_iff {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)} {χ : ℋ → ℂ} :
    χ ∈ heckeSpectrumFinset T ↔ heckeJointEigenspace T χ ≠ ⊥ := by simp [heckeSpectrumFinset]
/-- Every eigensystem outside `heckeSpectrumFinset T` has multiplicity zero. -/
theorem heckeJointMultiplicity_eq_zero_of_not_mem {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)} {χ : ℋ → ℂ}
    (hχ : χ ∉ heckeSpectrumFinset T) : heckeJointMultiplicity T χ = 0 := by
  simp [heckeJointMultiplicity, show heckeJointEigenspace T χ = ⊥ from
    by_contra fun hne => hχ (mem_heckeSpectrumFinset_iff.mpr hne)]

end SimultaneousHeckeSpectrumLinear

section SimultaneousHeckeSpectrum
variable {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)}

/-- Eigenforms of a symmetric Hecke operator with distinct eigenvalues are Petersson orthogonal. -/
theorem heckeEigenform_orthogonal_of_ne
    {T : AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ} (hT : T.IsSymmetric)
    {μ ν : ℂ} {f g : AlgModFormSpace I Γ ρ} (hf : T f = μ • f) (hg : T g = ν • g)
    (hne : μ ≠ ν) : ⟪f, g⟫_ℂ = 0 :=
  hT.orthogonalFamily_eigenspaces hne ⟨f, Module.End.mem_eigenspace_iff.mpr hf⟩
    ⟨g, Module.End.mem_eigenspace_iff.mpr hg⟩
/-- Joint eigenspaces of a family of symmetric Hecke operators form an orthogonal family. -/
theorem heckeJointEigenspace_orthogonalFamily {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) :
    OrthogonalFamily ℂ (fun χ : ℋ → ℂ => heckeJointEigenspace T χ)
      (fun χ : ℋ → ℂ => (heckeJointEigenspace T χ).subtypeₗᵢ) :=
  LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hSymm
/-- Eigenforms belonging to distinct joint eigensystems are Petersson orthogonal. -/
theorem heckeJointEigenspace_orthogonal {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) {χ₁ χ₂ : ℋ → ℂ} (hne : χ₁ ≠ χ₂)
    {f g : AlgModFormSpace I Γ ρ} (hf : f ∈ heckeJointEigenspace T χ₁)
    (hg : g ∈ heckeJointEigenspace T χ₂) : ⟪f, g⟫_ℂ = 0 :=
  heckeJointEigenspace_orthogonalFamily hSymm hne ⟨f, hf⟩ ⟨g, hg⟩
/-- Every active eigensystem of a symmetric Hecke family takes real values. -/
theorem heckeJointEigenspace_eigenvalue_real {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) {χ : ℋ → ℂ} (hχ : heckeJointEigenspace T χ ≠ ⊥)
    (h : ℋ) : conj (χ h) = χ h :=
  let ⟨_, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  (hSymm h).conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (mem_heckeJointEigenspace_iff.mp hf h), hf0⟩)

variable [FiniteDimensional ℂ V]

/-- Simultaneous diagonalization: joint eigenspaces span `AlgModFormSpace I Γ ρ`. -/
theorem heckeJointEigenspace_iSup_eq_top {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T)) :
    (⨆ χ : ℋ → ℂ, heckeJointEigenspace T χ) = ⊤ :=
  LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hSymm hComm
/-- Internal orthogonal direct sum decomposition into simultaneous Hecke eigenspaces. -/
theorem heckeJointEigenspace_directSum_isInternal {ℋ : Type*} [DecidableEq (ℋ → ℂ)]
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T)) :
    DirectSum.IsInternal (fun χ : ℋ → ℂ => heckeJointEigenspace T χ) :=
  LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hSymm hComm
private theorem trace_pi_diag_smul {S : Type*} [Fintype S] {W : S → Type*}
    [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] [∀ s, FiniteDimensional ℂ (W s)]
    (c : S → ℂ) (D : (∀ s : S, W s) →ₗ[ℂ] (∀ s : S, W s)) (hD_apply : ∀ w s, D w s = c s • w s) :
    LinearMap.trace ℂ (∀ s : S, W s) D = ∑ s : S, (Module.finrank ℂ (W s) : ℂ) * c s := by
  classical
  rw [show D = ∑ s : S, (D.comp (LinearMap.single ℂ W s)).comp (LinearMap.proj s) from
    LinearMap.ext fun w => funext fun t => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Finset.sum_apply,
        hD_apply, LinearMap.single_apply]
      rw [Finset.sum_eq_single t (fun s _ hst => by simp [Pi.single_eq_of_ne (Ne.symm hst)])
        (fun h => absurd (Finset.mem_univ t) h), Pi.single_eq_same], map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [LinearMap.trace_comp_comm',
    show (LinearMap.proj s).comp (D.comp (LinearMap.single ℂ W s)) = c s • LinearMap.id by
      ext v; simp [hD_apply], map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
/-- Unified spectral trace formula for an operator acting by scalar `c χ` on each `E_χ`. -/
theorem trace_eq_sum_heckeJointMultiplicity_of_scalar {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T))
    (Φ : AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ) (c : (ℋ → ℂ) → ℂ)
    (hΦ : ∀ χ ∈ heckeSpectrumFinset T, ∀ f ∈ heckeJointEigenspace T χ, Φ f = c χ • f) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) Φ =
      ∑ χ ∈ heckeSpectrumFinset T, (heckeJointMultiplicity T χ : ℂ) * c χ := by
  classical
  let S := heckeSpectrumFinset T
  let W : S → Submodule ℂ (AlgModFormSpace I Γ ρ) := fun s => heckeJointEigenspace T s.1
  have hOrth : OrthogonalFamily ℂ (fun s : S => W s) (fun s : S => (W s).subtypeₗᵢ) :=
    (heckeJointEigenspace_orthogonalFamily hSymm).comp Subtype.coe_injective
  have hTop : (⨆ s : S, W s) = ⊤ := by
    rw [← heckeJointEigenspace_iSup_eq_top hSymm hComm]
    refine le_antisymm (iSup_le fun s => le_iSup (fun χ => heckeJointEigenspace T χ) s.1)
      (iSup_le fun χ => if hχ : χ ∈ S then le_iSup W ⟨χ, hχ⟩ else by
        rw [show heckeJointEigenspace T χ = ⊥ from
          by_contra fun hne => hχ (mem_heckeSpectrumFinset_iff.mpr hne)]; exact bot_le)
  have hInt : DirectSum.IsInternal W :=
    hOrth.isInternal_iff.mpr (by rw [hTop, Submodule.top_orthogonal_eq_bot])
  let e : AlgModFormSpace I Γ ρ ≃ₗ[ℂ] (∀ s : S, W s) :=
    (hInt.isometryL2OfOrthogonalFamily hOrth).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)
  have he_s : ∀ w : ∀ s : S, W s, e.symm w = ∑ s : S, (w s : AlgModFormSpace I Γ ρ) :=
    fun w => hInt.isometryL2OfOrthogonalFamily_symm_apply hOrth (WithLp.toLp 2 w)
  have hdiag : ∀ w s, e.conj Φ w s = c s.1 • w s := fun w => congrFun <| e.symm.injective <| by
    change e.symm (e (Φ (e.symm w))) = e.symm (fun s => c s.1 • w s)
    rw [LinearEquiv.symm_apply_apply, he_s, he_s, map_sum]
    exact Finset.sum_congr rfl fun s _ => hΦ s.1 s.2 (w s).1 (w s).2
  rw [← LinearMap.trace_conj' Φ e, trace_pi_diag_smul (fun s : S => c s.1) (e.conj Φ) hdiag]
  simpa [S, W, heckeJointMultiplicity] using
    (Finset.sum_attach (heckeSpectrumFinset T) (fun χ => (heckeJointMultiplicity T χ : ℂ) * c χ))
/-- Dimension of `AlgModFormSpace I Γ ρ` as the sum of spectral multiplicities. -/
theorem finrank_eq_sum_heckeJointMultiplicity {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T)) :
    Module.finrank ℂ (AlgModFormSpace I Γ ρ) =
      ∑ χ ∈ heckeSpectrumFinset T, heckeJointMultiplicity T χ := by
  have h := trace_eq_sum_heckeJointMultiplicity_of_scalar hSymm hComm LinearMap.id (fun _ => 1)
    (fun _ _ _ _ => by simp)
  rw [LinearMap.trace_id] at h; simp only [mul_one, ← Nat.cast_sum] at h; exact Nat.cast_injective h
/-- Exact spectral trace expansion: `Tr(T h) = ∑_{χ ∈ S} m(χ) * χ(h)`. -/
theorem trace_eq_sum_heckeJointMultiplicity {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T)) (h : ℋ) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (T h) =
      ∑ χ ∈ heckeSpectrumFinset T, (heckeJointMultiplicity T χ : ℂ) * χ h :=
  trace_eq_sum_heckeJointMultiplicity_of_scalar hSymm hComm (T h) (fun χ => χ h)
    (fun _ _ _ hf => mem_heckeJointEigenspace_iff.mp hf h)
/-- Spectral trace expansion for a polynomial `P(T h)` of a Hecke operator. -/
theorem trace_aeval_eq_sum_heckeJointMultiplicity {ℋ : Type*}
    {T : ℋ → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ)}
    (hSymm : ∀ h : ℋ, (T h).IsSymmetric) (hComm : Pairwise (Commute on T))
    (h : ℋ) (P : Polynomial ℂ) :
    LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (Polynomial.aeval (T h) P) =
      ∑ χ ∈ heckeSpectrumFinset T, (heckeJointMultiplicity T χ : ℂ) * P.eval (χ h) :=
  trace_eq_sum_heckeJointMultiplicity_of_scalar hSymm hComm (Polynomial.aeval (T h) P)
    (fun χ => P.eval (χ h))
    (fun _ _ _ hf => Module.End.aeval_apply_of_mem_apply_eq_smul
      (mem_heckeJointEigenspace_iff.mp hf h))
/-- Finite-class geometric-equals-spectral trace identity for commuting self-adjoint `K`. -/
theorem trace_algModFormHeckeOp_spectral_eq_geometric {ℋ : Type*}
    (hρ : ∀ i, IsUnitaryRep (Γ i) (ρ i)) (K : ℋ → I → I → (V →ₗ[ℂ] V))
    (hSA : ∀ h : ℋ, IsPeterssonSelfAdjointKernel I Γ (K h))
    (hComm : Pairwise (Commute on fun h => algModFormHeckeOp I Γ ρ (K h))) (h : ℋ) :
    ∑ χ ∈ heckeSpectrumFinset (fun h => algModFormHeckeOp I Γ ρ (K h)),
        (heckeJointMultiplicity (fun h => algModFormHeckeOp I Γ ρ (K h)) χ : ℂ) * χ h =
      ∑ i : I, ((Fintype.card (Γ i) : ℂ)⁻¹) *
        ∑ γ : Γ i, LinearMap.trace ℂ V ((K h i i).comp (ρ i γ)) := by
  rw [← trace_eq_sum_heckeJointMultiplicity (fun h => algModFormHeckeOp_isSymmetric hρ (hSA h))
    hComm h, trace_algModFormHeckeOp]

end SimultaneousHeckeSpectrum

section MultiplicityMatching

/-- Dedekind character-independence multiplicity matching over characters `𝒜 →ₐ[ℂ] ℂ`. -/
theorem heckeMultiplicity_eq_of_algHom_trace_eq {𝒜 : Type*} [Semiring 𝒜] [Algebra ℂ 𝒜]
    (S : Finset (𝒜 →ₐ[ℂ] ℂ)) (m n : (𝒜 →ₐ[ℂ] ℂ) → ℕ)
    (htr : ∀ h : 𝒜, ∑ χ ∈ S, (m χ : ℂ) * χ h = ∑ χ ∈ S, (n χ : ℂ) * χ h) :
    ∀ χ ∈ S, m χ = n χ := by
  have hli := linearIndependent_algHom_toLinearMap ℂ 𝒜 ℂ
  have hsum : ∑ χ ∈ S, ((m χ : ℂ) - (n χ : ℂ)) • χ.toLinearMap = 0 := LinearMap.ext fun h => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
      LinearMap.zero_apply, sub_mul, Finset.sum_sub_distrib, htr h, sub_self]
  exact fun χ hχ => Nat.cast_injective
    (sub_eq_zero.mp ((linearIndependent_iff'.mp hli S _ hsum) χ hχ))
/-- Multiplicity matching for a separating subalgebra `𝒜` of functions on eigensystems via
explicit Lagrange-product projectors. -/
theorem heckeMultiplicity_eq_of_separating_algebra_trace_eq {X : Type*}
    (𝒜 : Subalgebra ℂ (X → ℂ)) (S : Finset X)
    (hsep : ∀ χ₁ ∈ S, ∀ χ₂ ∈ S, χ₁ ≠ χ₂ → ∃ φ ∈ 𝒜, φ χ₁ ≠ φ χ₂) (m n : X → ℕ)
    (htr : ∀ φ ∈ 𝒜, ∑ χ ∈ S, (m χ : ℂ) * φ χ = ∑ χ ∈ S, (n χ : ℂ) * φ χ) :
    ∀ χ ∈ S, m χ = n χ := by
  classical
  intro χ₀ hχ₀
  choose φ hφ_mem hφ_ne using fun μ : {μ // μ ∈ S.erase χ₀} =>
    hsep χ₀ hχ₀ μ.1 (Finset.mem_of_mem_erase μ.2) (Finset.ne_of_mem_erase μ.2).symm
  let factor : {μ // μ ∈ S.erase χ₀} → (X → ℂ) :=
    fun μ => (φ μ χ₀ - φ μ μ.1)⁻¹ • (φ μ - algebraMap ℂ (X → ℂ) (φ μ μ.1))
  let ψ : X → ℂ := ∏ μ : {μ // μ ∈ S.erase χ₀}, factor μ
  have hψ_self : ψ χ₀ = 1 := by
    simp only [ψ, Finset.prod_apply]
    exact Finset.prod_eq_one fun μ _ => by
      simp only [factor, Pi.smul_apply, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, Pi.one_apply,
        smul_eq_mul, mul_one]; exact inv_mul_cancel₀ (sub_ne_zero.mpr (hφ_ne μ))
  have hψ_other : ∀ μ ∈ S, μ ≠ χ₀ → ψ μ = 0 := fun μ hμ hne => by
    simp only [ψ, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨μ, Finset.mem_erase.mpr ⟨hne, hμ⟩⟩)
      (by simp [factor])
  have heq := htr ψ (Subalgebra.prod_mem 𝒜 fun μ _ =>
    𝒜.smul_mem (𝒜.sub_mem (hφ_mem μ) (𝒜.algebraMap_mem _)) _)
  rw [Finset.sum_eq_single χ₀ (fun μ hμ hne => by simp [hψ_other μ hμ hne]) (absurd hχ₀),
    Finset.sum_eq_single χ₀ (fun μ hμ hne => by simp [hψ_other μ hμ hne]) (absurd hχ₀),
    hψ_self, mul_one, mul_one] at heq
  exact Nat.cast_injective heq
private theorem eigensystem_to_algHom {𝒜 E : Type*} [Semiring 𝒜] [Algebra ℂ 𝒜]
    [AddCommGroup E] [Module ℂ E] (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ E) (μ : 𝒜 → ℂ) (f : E)
    (hf0 : f ≠ 0) (hf : ∀ h : 𝒜, Φ h f = μ h • f) : ∃ ψ : 𝒜 →ₐ[ℂ] ℂ, ∀ h : 𝒜, ψ h = μ h := by
  have inj : ∀ {a b : ℂ}, a • f = b • f → a = b := fun h => smul_left_injective ℂ hf0 h
  refine ⟨⟨⟨⟨⟨μ, inj (by rw [← hf 1, map_one, one_apply_eq_self, one_smul])⟩, fun a b =>
    inj (by rw [← hf (a * b), map_mul, mul_apply_eq_comp, hf b, map_smul, hf a, smul_smul,
      mul_comm])⟩, inj (by rw [← hf 0, map_zero, LinearMap.zero_apply, zero_smul]), fun a b =>
    inj (by rw [← hf (a + b), map_add, LinearMap.add_apply, hf a, hf b, add_smul])⟩, fun c =>
    inj (by rw [← hf (algebraMap ℂ 𝒜 c), AlgHom.commutes, Module.algebraMap_end_apply]; simp)⟩,
    fun _ => rfl⟩
private theorem algHom_decomp_symmetric
    {E 𝒜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Semiring 𝒜] [Algebra ℂ 𝒜] (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ E)
    (hAdj : ∀ h : 𝒜, ∃ h' : 𝒜, (Φ h).adjoint = Φ h') (h : 𝒜) :
    ∃ a b : {x : 𝒜 // (Φ x).IsSymmetric}, Φ h = Φ a.1 + Complex.I • Φ b.1 := by
  obtain ⟨h', hh'⟩ := hAdj h
  let a₀ : 𝒜 := (2⁻¹ : ℂ) • (h + h')
  let b₀ : 𝒜 := (-(Complex.I * 2⁻¹) : ℂ) • (h + (-1 : ℂ) • h')
  have ha₀ : Φ a₀ = (2⁻¹ : ℂ) • (Φ h + (Φ h).adjoint) := by simp [a₀, hh']
  have hb₀ : Φ b₀ = (-(Complex.I * 2⁻¹) : ℂ) • (Φ h - (Φ h).adjoint) := by
    simp [b₀, hh', sub_eq_add_neg]
  refine ⟨⟨a₀, by
      rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', ha₀,
        map_smulₛₗ, map_add, LinearMap.adjoint_adjoint, add_comm]; simp [map_ofNat]⟩,
    ⟨b₀, by
      rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', hb₀,
        map_smulₛₗ, map_sub, LinearMap.adjoint_adjoint, ← neg_sub (Φ h), smul_neg, ← neg_smul]
      congr 1; simp [Complex.conj_I, map_ofNat]⟩, by
    rw [ha₀, hb₀, smul_smul, show Complex.I * -(Complex.I * 2⁻¹) = (2⁻¹ : ℂ) by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring,
      ← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num⟩
private theorem sum_algHom_heckeMultiplicity_eq_trace
    {I : Type*} [Fintype I] {Γ : I → Type*} [∀ i, Group (Γ i)] [∀ i, Fintype (Γ i)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {ρ : ∀ i, Γ i →* (V →ₗ[ℂ] V)} {𝒜 : Type*} [Semiring 𝒜] [Algebra ℂ 𝒜]
    (Φ : 𝒜 →ₐ[ℂ] Module.End ℂ (AlgModFormSpace I Γ ρ))
    (hAdj : ∀ a, ∃ a', (Φ a).adjoint = Φ a') (hComm : Pairwise (Commute on fun a => Φ a))
    (S : Finset (𝒜 →ₐ[ℂ] ℂ))
    (hsub : ∀ μ ∈ heckeSpectrumFinset (fun a => Φ a), ∃ ψ ∈ S, (ψ : 𝒜 → ℂ) = μ) (h : 𝒜) :
    ∑ ψ ∈ S, (heckeJointMultiplicity (fun a => Φ a) (fun a => ψ a) : ℂ) * ψ h =
      LinearMap.trace ℂ (AlgModFormSpace I Γ ρ) (Φ h) := by
  classical
  let 𝒮 := {x : 𝒜 // (Φ x).IsSymmetric}
  let TS : 𝒮 → (AlgModFormSpace I Γ ρ →ₗ[ℂ] AlgModFormSpace I Γ ρ) := fun x => Φ x.1
  choose aD bD hD using algHom_decomp_symmetric Φ hAdj
  let extχ : (𝒮 → ℂ) → (𝒜 → ℂ) := fun χ x => χ (aD x) + Complex.I * χ (bD x)
  have hext_act : ∀ χ f, f ∈ heckeJointEigenspace TS χ → ∀ x : 𝒜, Φ x f = extχ χ x • f :=
    fun χ f hf x => by
      rw [hD x, LinearMap.add_apply, LinearMap.smul_apply]
      change TS (aD x) f + Complex.I • TS (bD x) f = _
      rw [mem_heckeJointEigenspace_iff.mp hf (aD x), mem_heckeJointEigenspace_iff.mp hf (bD x),
        smul_smul, ← add_smul]
  have hext_restr : ∀ χ ∈ heckeSpectrumFinset TS, ∀ y : 𝒮, extχ χ y.1 = χ y := fun χ hχ y => by
    obtain ⟨f, hf, hf0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mem_heckeSpectrumFinset_iff.mp hχ)
    exact smul_left_injective ℂ hf0
      ((hext_act χ f hf y.1).symm.trans (mem_heckeJointEigenspace_iff.mp hf y))
  have hext_eig : ∀ χ ∈ heckeSpectrumFinset TS,
      heckeJointEigenspace TS χ = heckeJointEigenspace (fun x => Φ x) (extχ χ) := fun χ hχ =>
    le_antisymm (fun f hf => mem_heckeJointEigenspace_iff.mpr (hext_act χ f hf))
      (fun f hf => mem_heckeJointEigenspace_iff.mpr fun y => by
        rw [← hext_restr χ hχ y]; exact mem_heckeJointEigenspace_iff.mp hf y.1)
  rw [trace_eq_sum_heckeJointMultiplicity_of_scalar (T := TS) (fun x => x.2)
      (fun a b hab => hComm (Subtype.coe_ne_coe.mpr hab)) (Φ h) (fun χ => extχ χ h)
      (fun χ _ f hf => hext_act χ f hf h),
    ← Finset.sum_image (g := fun ψ : 𝒜 →ₐ[ℂ] ℂ => (ψ : 𝒜 → ℂ))
      (f := fun μ => (heckeJointMultiplicity (fun a => Φ a) μ : ℂ) * μ h)
      (fun _ _ _ _ heq => AlgHom.ext (congrFun heq)),
    show ∑ χ ∈ heckeSpectrumFinset TS, (heckeJointMultiplicity TS χ : ℂ) * extχ χ h =
      ∑ μ ∈ (heckeSpectrumFinset TS).image extχ,
        (heckeJointMultiplicity (fun a => Φ a) μ : ℂ) * μ h from by
      rw [Finset.sum_image (fun χ₁ h₁ χ₂ h₂ heq => funext fun y => by
        rw [← hext_restr χ₁ h₁ y, ← hext_restr χ₂ h₂ y, heq])]
      exact Finset.sum_congr rfl fun χ hχ => by
        rw [heckeJointMultiplicity, heckeJointMultiplicity, hext_eig χ hχ]]; symm
  refine Finset.sum_subset (fun μ hμ => ?_) (fun μ _ hnot => ?_)
  · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp hμ
    obtain ⟨ψ, hψ, heq⟩ := hsub (extχ χ) (mem_heckeSpectrumFinset_iff.mpr
      (hext_eig χ hχ ▸ mem_heckeSpectrumFinset_iff.mp hχ))
    exact heq ▸ Finset.mem_image_of_mem _ hψ
  · suffices heckeJointEigenspace (fun a => Φ a) μ = ⊥ by simp [heckeJointMultiplicity, this]
    by_contra hne; obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    let χ : 𝒮 → ℂ := fun y => μ y.1
    have hfS : f ∈ heckeJointEigenspace TS χ :=
      mem_heckeJointEigenspace_iff.mpr fun y => mem_heckeJointEigenspace_iff.mp hf y.1
    exact hnot (Finset.mem_image.mpr ⟨χ, mem_heckeSpectrumFinset_iff.mpr fun hbot =>
      hf0 (by simpa [hbot] using hfS), funext fun x => smul_left_injective ℂ hf0
      ((hext_act χ f hfS x).symm.trans (mem_heckeJointEigenspace_iff.mp hf x))⟩)
/-- Base-change spectral multiplicity matching: equal traces of two commuting adjoint-closed
`ℂ`-algebra representations of `𝒜` on two algebraic modular form spaces force identical spectral
multiplicities for every character `χ₀ : 𝒜 →ₐ[ℂ] ℂ`. -/
theorem algModForm_multiplicity_eq_of_algHom_trace_eq
    {I₁ : Type*} [Fintype I₁] {Γ₁ : I₁ → Type*} [∀ i, Group (Γ₁ i)] [∀ i, Fintype (Γ₁ i)]
    {V₁ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁] [FiniteDimensional ℂ V₁]
    {ρ₁ : ∀ i, Γ₁ i →* (V₁ →ₗ[ℂ] V₁)}
    {I₂ : Type*} [Fintype I₂] {Γ₂ : I₂ → Type*} [∀ i, Group (Γ₂ i)] [∀ i, Fintype (Γ₂ i)]
    {V₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρ₂ : ∀ i, Γ₂ i →* (V₂ →ₗ[ℂ] V₂)} {𝒜 : Type*} [Semiring 𝒜] [Algebra ℂ 𝒜]
    (Φ₁ : 𝒜 →ₐ[ℂ] Module.End ℂ (AlgModFormSpace I₁ Γ₁ ρ₁))
    (Φ₂ : 𝒜 →ₐ[ℂ] Module.End ℂ (AlgModFormSpace I₂ Γ₂ ρ₂))
    (hAdj₁ : ∀ h : 𝒜, ∃ h' : 𝒜, (Φ₁ h).adjoint = Φ₁ h')
    (hAdj₂ : ∀ h : 𝒜, ∃ h' : 𝒜, (Φ₂ h).adjoint = Φ₂ h')
    (hComm₁ : Pairwise (Commute on fun h => Φ₁ h)) (hComm₂ : Pairwise (Commute on fun h => Φ₂ h))
    (htr : ∀ h : 𝒜, LinearMap.trace ℂ (AlgModFormSpace I₁ Γ₁ ρ₁) (Φ₁ h) =
      LinearMap.trace ℂ (AlgModFormSpace I₂ Γ₂ ρ₂) (Φ₂ h)) (χ₀ : 𝒜 →ₐ[ℂ] ℂ) :
    heckeJointMultiplicity (fun h => Φ₁ h) (fun h => χ₀ h) =
      heckeJointMultiplicity (fun h => Φ₂ h) (fun h => χ₀ h) := by
  classical
  choose ψ₁ hψ₁ using fun s : {μ // μ ∈ heckeSpectrumFinset (fun h => Φ₁ h)} =>
    let ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_heckeSpectrumFinset_iff.mp s.2)
    eigensystem_to_algHom Φ₁ s.1 f hf0 (mem_heckeJointEigenspace_iff.mp hf)
  choose ψ₂ hψ₂ using fun s : {μ // μ ∈ heckeSpectrumFinset (fun h => Φ₂ h)} =>
    let ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mem_heckeSpectrumFinset_iff.mp s.2)
    eigensystem_to_algHom Φ₂ s.1 f hf0 (mem_heckeJointEigenspace_iff.mp hf)
  let S : Finset (𝒜 →ₐ[ℂ] ℂ) := insert χ₀ (Finset.univ.image ψ₁ ∪ Finset.univ.image ψ₂)
  refine heckeMultiplicity_eq_of_algHom_trace_eq S
    (fun ψ => heckeJointMultiplicity (fun a => Φ₁ a) (fun a => ψ a))
    (fun ψ => heckeJointMultiplicity (fun a => Φ₂ a) (fun a => ψ a))
    (fun h => ?_) χ₀ (Finset.mem_insert_self _ _)
  rw [sum_algHom_heckeMultiplicity_eq_trace Φ₁ hAdj₁ hComm₁ S (fun μ hμ =>
      ⟨ψ₁ ⟨μ, hμ⟩, Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))), funext (hψ₁ ⟨μ, hμ⟩)⟩) h,
    sum_algHom_heckeMultiplicity_eq_trace Φ₂ hAdj₂ hComm₂ S (fun μ hμ =>
      ⟨ψ₂ ⟨μ, hμ⟩, Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))), funext (hψ₂ ⟨μ, hμ⟩)⟩) h, htr h]

end MultiplicityMatching

/-! ## Section 5: Concrete Non-Vacuity and Hypothesis Sharpness Witnesses -/

section ConcreteWitnesses

private abbrev E2 := EuclideanSpace ℂ (Fin 2)
private def e0Vec : E2 := WithLp.toLp 2 ![1, 0]
private def twoClassStab : Bool → Type | false => ℤˣ | true => PUnit
private local instance instGroupTwoClassStab : ∀ i : Bool, Group (twoClassStab i)
  | false => inferInstanceAs (Group ℤˣ) | true => inferInstanceAs (Group PUnit)
private local instance instFintypeTwoClassStab : ∀ i : Bool, Fintype (twoClassStab i)
  | false => inferInstanceAs (Fintype ℤˣ) | true => inferInstanceAs (Fintype PUnit)
private lemma units_int_one_ne_neg_one : (1 : ℤˣ) ≠ -1 := fun h => by
  have h1 := congrArg Units.val h; norm_num at h1
private lemma units_int_univ : (Finset.univ : Finset ℤˣ) = {1, -1} := by
  ext u; simp [Int.units_eq_one_or u]
private def diagE2 (a b : ℂ) : E2 →ₗ[ℂ] E2 :=
  { toFun := fun v => WithLp.toLp 2 ![a * v 0, b * v 1],
    map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add],
    map_smul' := fun _ _ => by ext i; fin_cases i <;> (simp; ring) }
private def reflectionRep : ℤˣ →* (E2 →ₗ[ℂ] E2) :=
  { toFun := fun u => diagE2 1 ((u : ℤ) : ℂ),
    map_one' := by ext v i; fin_cases i <;> simp [diagE2],
    map_mul' := fun _ _ => by ext v i; fin_cases i <;> simp [diagE2, mul_apply_eq_comp, mul_assoc] }
private def twoClassRep : ∀ i : Bool, twoClassStab i →* (E2 →ₗ[ℂ] E2)
  | false => reflectionRep | true => 1
private lemma twoClassRep_false (u : twoClassStab false) :
    twoClassRep false u = diagE2 1 ((Units.val (α := ℤ) u : ℤ) : ℂ) := rfl
private lemma twoClassRep_unitary : ∀ i : Bool, IsUnitaryRep (twoClassStab i) (twoClassRep i) := by
  intro i; cases i
  · intro u x y
    rw [twoClassRep_false, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases Int.units_eq_one_or (u : ℤˣ) with hu | hu <;> simp [diagE2, hu]
  · intro _ _ _; rfl
private def projZeroLin : E2 →ₗ[ℂ] E2 := diagE2 1 0
private lemma diagE2_adjoint (a b : ℂ) : (diagE2 a b).adjoint = diagE2 (conj a) (conj b) := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [diagE2, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, map_mul, starRingEnd_apply,
    star_star]; ring
private lemma projZeroLin_adjoint : projZeroLin.adjoint = projZeroLin := by
  simpa [projZeroLin] using diagE2_adjoint 1 0
private lemma diagE2_trace (a b : ℂ) : LinearMap.trace ℂ E2 (diagE2 a b) = a + b := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℂ), Fin.sum_univ_two]
  simp [EuclideanSpace.basisFun_apply, diagE2, PiLp.inner_apply]
private def twoClassE0Form (a b : ℂ) : AlgModFormSpace Bool twoClassStab twoClassRep :=
  ⟨fun i => Bool.casesOn i (a • e0Vec) (b • e0Vec), fun i γ => by
    cases i
    · rw [twoClassRep_false]; ext k; fin_cases k <;> simp [diagE2, e0Vec]
    · rfl⟩
private def balancedHeckeKernel : Bool → Bool → (E2 →ₗ[ℂ] E2)
  | false, true => (2 : ℂ) • projZeroLin | true, false => projZeroLin | _, _ => 0
private lemma balancedHeckeKernel_selfAdjoint :
    IsPeterssonSelfAdjointKernel Bool twoClassStab balancedHeckeKernel := fun i j => by
  cases i <;> cases j
  · simp [balancedHeckeKernel]
  · change ((Fintype.card ℤˣ : ℂ)⁻¹) • ((2 : ℂ) • projZeroLin).adjoint =
      ((Fintype.card PUnit : ℂ)⁻¹) • projZeroLin
    rw [map_smulₛₗ, projZeroLin_adjoint, Fintype.card_units_int, Fintype.card_punit,
      smul_smul, map_ofNat]; norm_num
  · change ((Fintype.card PUnit : ℂ)⁻¹) • projZeroLin.adjoint =
      ((Fintype.card ℤˣ : ℂ)⁻¹) • ((2 : ℂ) • projZeroLin)
    rw [projZeroLin_adjoint, Fintype.card_units_int, Fintype.card_punit, smul_smul]; norm_num
  · simp [balancedHeckeKernel]
private lemma balancedHeckeKernel_equivariant :
    IsStabEquivariantKernel Bool twoClassStab twoClassRep balancedHeckeKernel :=
  isStabEquivariantKernel_of_left_invariant fun i j γ => by
    cases i <;> cases j
    · simp [balancedHeckeKernel]
    · rw [twoClassRep_false]; ext v k
      fin_cases k <;> simp [balancedHeckeKernel, diagE2, projZeroLin]
    · simp [balancedHeckeKernel, twoClassRep, Module.End.one_eq_id]
    · simp [balancedHeckeKernel]
/-- Concrete non-vacuity realization on a two-class definite space with stabilizers `ℤˣ` and
`PUnit`, mass `3/2`, dimension `3`, and a mass-balanced Petersson self-adjoint Hecke correspondence
exhibiting Petersson-orthogonal eigenforms for `±√2`, norm squared `2`, and trace `0`. -/
theorem exists_definite_twoClass_spectral_trace :
    ∃ (Γ : Bool → Type) (_ : ∀ i, Group (Γ i)) (_ : ∀ i, Fintype (Γ i))
      (ρ : ∀ i, Γ i →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (K : Bool → Bool → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (f₁ f₂ : AlgModFormSpace Bool Γ ρ),
      (∀ i, IsUnitaryRep (Γ i) (ρ i)) ∧ IsPeterssonSelfAdjointKernel Bool Γ K ∧
      IsStabEquivariantKernel Bool Γ ρ K ∧ classSetMass Bool Γ = 3 / 2 ∧
      Module.finrank ℂ (AlgModFormSpace Bool Γ ρ) = 3 ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧
      algModFormHeckeOp Bool Γ ρ K f₁ = ((Real.sqrt 2 : ℝ) : ℂ) • f₁ ∧
      algModFormHeckeOp Bool Γ ρ K f₂ = (-((Real.sqrt 2 : ℝ) : ℂ)) • f₂ ∧
      ⟪f₁, f₂⟫_ℂ = 0 ∧ ‖f₁‖ ^ 2 = 2 ∧
      LinearMap.trace ℂ (AlgModFormSpace Bool Γ ρ) (algModFormHeckeOp Bool Γ ρ K) = 0 := by
  have hmass : classSetMass Bool twoClassStab = 3 / 2 := by
    unfold classSetMass; rw [Fintype.sum_bool]
    change (Fintype.card PUnit : ℝ)⁻¹ + (Fintype.card ℤˣ : ℝ)⁻¹ = 3 / 2
    rw [Fintype.card_punit, Fintype.card_units_int]; norm_num
  have hdim : Module.finrank ℂ (AlgModFormSpace Bool twoClassStab twoClassRep) = 3 := by
    have htr := finrank_algModFormSpace_eq_trace_sum (I := Bool) (Γ := twoClassStab)
      (ρ := twoClassRep)
    rw [Fintype.sum_bool, show ∑ γ : twoClassStab false,
        LinearMap.trace ℂ E2 (twoClassRep false γ) = 2 by
      change ∑ u : ℤˣ, LinearMap.trace ℂ E2 (diagE2 1 ((u : ℤ) : ℂ)) = 2
      simp_rw [diagE2_trace]
      rw [units_int_univ, Finset.sum_pair units_int_one_ne_neg_one]; norm_num,
      show ∑ γ : twoClassStab true, LinearMap.trace ℂ E2 (twoClassRep true γ) = 2 by
        change ∑ _u : PUnit, LinearMap.trace ℂ E2 1 = 2; simp [LinearMap.trace_one]] at htr
    change (Module.finrank ℂ (AlgModFormSpace Bool twoClassStab twoClassRep) : ℂ) =
      (Fintype.card PUnit : ℂ)⁻¹ * 2 + (Fintype.card ℤˣ : ℂ)⁻¹ * 2 at htr
    rw [Fintype.card_punit, Fintype.card_units_int] at htr
    exact Nat.cast_injective (by rw [htr]; norm_num :
      (Module.finrank ℂ (AlgModFormSpace Bool twoClassStab twoClassRep) : ℂ) = (3 : ℕ))
  let s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
  let f₁ := twoClassE0Form s2 1; let f₂ := twoClassE0Form (-s2) 1
  have hsq2 : s2 * s2 = 2 := by
    simp only [s2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hne : ∀ a : ℂ, twoClassE0Form a 1 ≠ 0 := fun a h => by
    have h1 := congrArg (fun g : AlgModFormSpace Bool twoClassStab twoClassRep => g.toFun true 0) h
    change ((1 : ℂ) • e0Vec).ofLp 0 = 0 at h1; simp [e0Vec] at h1
  have heig : ∀ c : ℂ, c * c = 2 →
      algModFormHeckeOp Bool twoClassStab twoClassRep balancedHeckeKernel (twoClassE0Form c 1) =
        c • twoClassE0Form c 1 := fun c hc => AlgModFormSpace.ext <| by
    rw [algModFormHeckeOp_apply_toFun_of_equivariant balancedHeckeKernel_equivariant]
    funext i; change heckeCorrOp balancedHeckeKernel (twoClassE0Form c 1).toFun i =
      c • (twoClassE0Form c 1).toFun i
    ext k; cases i <;> fin_cases k <;>
      simp [heckeCorrOp_apply, balancedHeckeKernel, projZeroLin, diagE2, twoClassE0Form, e0Vec, hc]
  have heig₁ := heig s2 hsq2; have heig₂ := heig (-s2) (by rw [neg_mul_neg, hsq2])
  have horth : ⟪f₁, f₂⟫_ℂ = 0 := heckeEigenform_orthogonal_of_ne
    (algModFormHeckeOp_isSymmetric twoClassRep_unitary balancedHeckeKernel_selfAdjoint)
    heig₁ heig₂ (fun h => by
      have hre := congrArg Complex.re h; simp only [s2, Complex.ofReal_re, Complex.neg_re] at hre
      linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)])
  have hnorm : ‖f₁‖ ^ 2 = 2 := by
    rw [algModFormSpace_norm_sq_eq, Fintype.sum_bool]
    have he0 : ‖e0Vec‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e0Vec]
    change (Fintype.card PUnit : ℝ)⁻¹ * ‖(1 : ℂ) • e0Vec‖ ^ 2 +
      (Fintype.card ℤˣ : ℝ)⁻¹ * ‖s2 • e0Vec‖ ^ 2 = 2
    rw [Fintype.card_punit, Fintype.card_units_int, one_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num), he0]; norm_num
  exact ⟨twoClassStab, instGroupTwoClassStab, instFintypeTwoClassStab, twoClassRep,
    balancedHeckeKernel, f₁, f₂, twoClassRep_unitary, balancedHeckeKernel_selfAdjoint,
    balancedHeckeKernel_equivariant, hmass, hdim, hne s2, hne (-s2), heig₁, heig₂,
    horth, hnorm, by rw [trace_algModFormHeckeOp, Fintype.sum_bool]; simp [balancedHeckeKernel]⟩
/-- Non-vacuity witness for `algModForm_multiplicity_eq_of_algHom_trace_eq`: two distinct
2-dimensional spaces (`Bool` over `ℂ` and `Unit` over `ℂ²`) carrying commuting adjoint-closed
`(ℂ × ℂ)`-actions with equal traces and matching nonzero multiplicities `1` at both projections. -/
theorem exists_twoSpace_algHom_multiplicity_matching :
    ∃ (Φ₁ : (ℂ × ℂ) →ₐ[ℂ] Module.End ℂ
        (AlgModFormSpace Bool (fun _ => Unit) (fun _ => (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)))))
      (Φ₂ : (ℂ × ℂ) →ₐ[ℂ] Module.End ℂ
        (AlgModFormSpace Unit (fun _ => Unit)
          (fun _ => (1 : Unit →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))))),
      Module.finrank ℂ (AlgModFormSpace Bool (fun _ => Unit)
        (fun _ => (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)))) = 2 ∧
      Module.finrank ℂ (AlgModFormSpace Unit (fun _ => Unit)
        (fun _ => (1 : Unit →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))))) = 2 ∧
      (∀ h, ∃ h', (Φ₁ h).adjoint = Φ₁ h') ∧ (∀ h, ∃ h', (Φ₂ h).adjoint = Φ₂ h') ∧
      Pairwise (Commute on fun h => Φ₁ h) ∧ Pairwise (Commute on fun h => Φ₂ h) ∧
      (∀ h, LinearMap.trace ℂ _ (Φ₁ h) = LinearMap.trace ℂ _ (Φ₂ h)) ∧
      heckeJointMultiplicity (fun h => Φ₁ h) (fun h => AlgHom.fst ℂ ℂ ℂ h) = 1 ∧
      heckeJointMultiplicity (fun h => Φ₂ h) (fun h => AlgHom.fst ℂ ℂ ℂ h) = 1 ∧
      heckeJointMultiplicity (fun h => Φ₁ h) (fun h => AlgHom.snd ℂ ℂ ℂ h) = 1 ∧
      heckeJointMultiplicity (fun h => Φ₂ h) (fun h => AlgHom.snd ℂ ℂ ℂ h) = 1 := by
  let E₁ := AlgModFormSpace Bool (fun _ => Unit) (fun _ => (1 : Unit →* (ℂ →ₗ[ℂ] ℂ)))
  let E₂ := AlgModFormSpace Unit (fun _ => Unit) (fun _ => (1 : Unit →* (E2 →ₗ[ℂ] E2)))
  let K₁ (p : ℂ × ℂ) : Bool → Bool → (ℂ →ₗ[ℂ] ℂ) :=
    fun i j => if i = j then (if i then p.2 else p.1) • LinearMap.id else 0
  let K₂ (p : ℂ × ℂ) : Unit → Unit → (E2 →ₗ[ℂ] E2) := fun _ _ => diagE2 p.1 p.2
  let T₁ (p : ℂ × ℂ) : Module.End ℂ E₁ := algModFormHeckeOp Bool (fun _ => Unit) (fun _ => 1) (K₁ p)
  let T₂ (p : ℂ × ℂ) : Module.End ℂ E₂ := algModFormHeckeOp Unit (fun _ => Unit) (fun _ => 1) (K₂ p)
  have hT₁ : ∀ p (f : E₁) i, (T₁ p f).toFun i = (if i then p.2 else p.1) * f.toFun i :=
    fun p f i => by
      rw [show (T₁ p f).toFun = heckeCorrOp (K₁ p) f.toFun from
        algModFormHeckeOp_apply_toFun_of_equivariant (fun _ _ _ => rfl) f,
        heckeCorrOp_apply, Fintype.sum_bool]; cases i <;> simp [K₁]
  have hT₂ : ∀ p (f : E₂), (T₂ p f).toFun () = diagE2 p.1 p.2 (f.toFun ()) := fun p f => by
    rw [show (T₂ p f).toFun = heckeCorrOp (K₂ p) f.toFun from
      algModFormHeckeOp_apply_toFun_of_equivariant (fun _ _ _ => rfl) f, heckeCorrOp_apply]
    simp [K₂]
  let mk₁ {A B : Module.End ℂ E₁} (h : ∀ f i, (A f).toFun i = (B f).toFun i) : A = B :=
    LinearMap.ext fun f => AlgModFormSpace.ext (funext (h f))
  let mk₂ {A B : Module.End ℂ E₂} (h : ∀ f, (A f).toFun () = (B f).toFun ()) : A = B :=
    LinearMap.ext fun f => AlgModFormSpace.ext (funext fun () => h f)
  let Φ₁ : (ℂ × ℂ) →ₐ[ℂ] Module.End ℂ E₁ :=
    { toFun := T₁, map_one' := mk₁ fun f i => by rw [hT₁]; cases i <;> simp,
      map_mul' := fun p q => mk₁ fun f i => by
        change (T₁ (p * q) f).toFun i = (T₁ p (T₁ q f)).toFun i
        rw [hT₁, hT₁, hT₁]; cases i <;> (simp; ring),
      map_zero' := mk₁ fun f i => by change (T₁ 0 f).toFun i = 0; rw [hT₁]; cases i <;> simp,
      map_add' := fun p q => mk₁ fun f i => by
        change (T₁ (p + q) f).toFun i = (T₁ p f).toFun i + (T₁ q f).toFun i
        rw [hT₁, hT₁, hT₁]; cases i <;> (simp; ring),
      commutes' := fun c => mk₁ fun f i => by
        change (T₁ (c, c) f).toFun i = c * f.toFun i; rw [hT₁]; cases i <;> simp }
  let Φ₂ : (ℂ × ℂ) →ₐ[ℂ] Module.End ℂ E₂ :=
    { toFun := T₂, map_one' := mk₂ fun f => by rw [hT₂]; ext k; fin_cases k <;> simp [diagE2],
      map_mul' := fun p q => mk₂ fun f => by
        change (T₂ (p * q) f).toFun () = (T₂ p (T₂ q f)).toFun ()
        rw [hT₂, hT₂, hT₂]; ext k; fin_cases k <;> (simp [diagE2]; ring),
      map_zero' := mk₂ fun f => by
        change (T₂ 0 f).toFun () = 0; rw [hT₂]; ext k; fin_cases k <;> simp [diagE2],
      map_add' := fun p q => mk₂ fun f => by
        change (T₂ (p + q) f).toFun () = (T₂ p f).toFun () + (T₂ q f).toFun ()
        rw [hT₂, hT₂, hT₂]; ext k; fin_cases k <;> (simp [diagE2]; ring),
      commutes' := fun c => mk₂ fun f => by
        change (T₂ (c, c) f).toFun () = c • f.toFun ()
        rw [hT₂]; ext k; fin_cases k <;> simp [diagE2] }
  have hAdj₁ : ∀ p, ∃ p', (Φ₁ p).adjoint = Φ₁ p' := fun p => ⟨(conj p.1, conj p.2),
    algModFormHeckeOp_adjoint (fun _ _ _ _ => rfl) fun i j => by
      cases i <;> cases j <;> simp [K₁, map_smulₛₗ]⟩
  have hAdj₂ : ∀ p, ∃ p', (Φ₂ p).adjoint = Φ₂ p' := fun p => ⟨(conj p.1, conj p.2),
    algModFormHeckeOp_adjoint (fun _ _ _ _ => rfl) fun _ _ => by simp [K₂, diagE2_adjoint]⟩
  have hC₁ : Pairwise (Commute on fun h => Φ₁ h) := fun p q _ => by
    change Φ₁ p * Φ₁ q = Φ₁ q * Φ₁ p; rw [← map_mul, ← map_mul, mul_comm]
  have hC₂ : Pairwise (Commute on fun h => Φ₂ h) := fun p q _ => by
    change Φ₂ p * Φ₂ q = Φ₂ q * Φ₂ p; rw [← map_mul, ← map_mul, mul_comm]
  have htr : ∀ p, LinearMap.trace ℂ E₁ (Φ₁ p) = LinearMap.trace ℂ E₂ (Φ₂ p) := fun p => by
    change LinearMap.trace ℂ E₁ (T₁ p) = LinearMap.trace ℂ E₂ (T₂ p)
    rw [trace_algModFormHeckeOp_of_neat (fun _ => Fintype.card_punit),
      trace_algModFormHeckeOp_of_neat (fun _ => Fintype.card_punit), Fintype.sum_bool]
    simp [K₁, K₂, diagE2_trace, LinearMap.trace_id, add_comm]
  have hm₁ : ∀ b : Bool, heckeJointMultiplicity (fun h => Φ₁ h)
      (fun h => (if b then AlgHom.snd ℂ ℂ ℂ else AlgHom.fst ℂ ℂ ℂ) h) = 1 := fun b => by
    let e : heckeJointEigenspace (fun h => Φ₁ h)
        (fun h => (if b then AlgHom.snd ℂ ℂ ℂ else AlgHom.fst ℂ ℂ ℂ) h) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f.1.toFun b,
        invFun := fun c => ⟨⟨fun i => if i = b then c else 0, fun _ _ => rfl⟩,
          mem_heckeJointEigenspace_iff.mpr fun p => AlgModFormSpace.ext <| funext fun i => by
            cases b
            · change (T₁ p _).toFun i = p.1 * (if i = false then c else 0)
              rw [hT₁]; cases i <;> simp
            · change (T₁ p _).toFun i = p.2 * (if i = true then c else 0)
              rw [hT₁]; cases i <;> simp⟩,
        left_inv := fun f => Subtype.ext <| AlgModFormSpace.ext <| funext fun i => by
          have h0 := congrArg (fun g : E₁ => g.toFun (!b))
            (mem_heckeJointEigenspace_iff.mp f.2 (if b then (1, 0) else (0, 1)))
          cases b <;> cases i
          · rfl
          · change (T₁ (0, 1) f.1).toFun true = (0 : ℂ) * f.1.toFun true at h0
            rw [hT₁] at h0; simpa using h0.symm
          · change (T₁ (1, 0) f.1).toFun false = (0 : ℂ) * f.1.toFun false at h0
            rw [hT₁] at h0; simpa using h0.symm
          · rfl,
        right_inv := fun _ => by simp, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    simpa [heckeJointMultiplicity] using e.finrank_eq
  have hM := algModForm_multiplicity_eq_of_algHom_trace_eq Φ₁ Φ₂ hAdj₁ hAdj₂ hC₁ hC₂ htr
  exact ⟨Φ₁, Φ₂, by rw [finrank_algModFormSpace_of_neat (fun _ => Fintype.card_punit)]; simp,
    by rw [finrank_algModFormSpace_of_neat (fun _ => Fintype.card_punit)]; simp,
    hAdj₁, hAdj₂, hC₁, hC₂, htr, hm₁ false, (hM (AlgHom.fst ℂ ℂ ℂ)).symm.trans (hm₁ false),
    hm₁ true, (hM (AlgHom.snd ℂ ℂ ℂ)).symm.trans (hm₁ true)⟩
/-- Sharpness of mass balance: on a class set with unequal stabilizer orders, naïve unweighted
Hermitian symmetry `(K i j)† = K j i` plus equivariance does not imply Petersson symmetry. -/
theorem exists_not_isSymmetric_of_unweighted_hermitian :
    ∃ (Γ : Bool → Type) (_ : ∀ i, Group (Γ i)) (_ : ∀ i, Fintype (Γ i))
      (ρ : ∀ i, Γ i →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (K : Bool → Bool → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))),
      (∀ i, IsUnitaryRep (Γ i) (ρ i)) ∧ (∀ i j, (K i j).adjoint = K j i) ∧
      IsStabEquivariantKernel Bool Γ ρ K ∧ ¬ (algModFormHeckeOp Bool Γ ρ K).IsSymmetric := by
  let K : Bool → Bool → (E2 →ₗ[ℂ] E2) := fun i j => if i ≠ j then projZeroLin else 0
  have hEq : IsStabEquivariantKernel Bool twoClassStab twoClassRep K :=
    isStabEquivariantKernel_of_left_invariant fun i j γ => by
      cases i <;> cases j
      · simp [K]
      · rw [twoClassRep_false]; ext v k; fin_cases k <;> simp [K, diagE2, projZeroLin]
      · simp [K, twoClassRep, Module.End.one_eq_id]
      · simp [K]
  refine ⟨twoClassStab, instGroupTwoClassStab, instFintypeTwoClassStab, twoClassRep, K,
    twoClassRep_unitary, fun i j => by cases i <;> cases j <;> simp [K, projZeroLin_adjoint],
    hEq, fun hSymm => ?_⟩
  let f₀ := twoClassE0Form 1 0; let f₁ := twoClassE0Form 0 1; have h := hSymm f₀ f₁
  rw [algModFormSpace_inner_eq, algModFormSpace_inner_eq,
    algModFormHeckeOp_apply_toFun_of_equivariant hEq f₀,
    algModFormHeckeOp_apply_toFun_of_equivariant hEq f₁] at h
  unfold peterssonInner at h; rw [Fintype.sum_bool, Fintype.sum_bool] at h
  have hK : ∀ a b : ℂ, heckeCorrOp K (twoClassE0Form a b).toFun false = b • e0Vec ∧
      heckeCorrOp K (twoClassE0Form a b).toFun true = a • e0Vec := fun a b =>
    ⟨by ext k; fin_cases k <;> simp [heckeCorrOp_apply, K, projZeroLin, diagE2,
        twoClassE0Form, e0Vec],
     by ext k; fin_cases k <;> simp [heckeCorrOp_apply, K, projZeroLin, diagE2,
        twoClassE0Form, e0Vec]⟩
  rw [(hK 1 0).1, (hK 1 0).2, (hK 0 1).1, (hK 0 1).2] at h
  change (Fintype.card PUnit : ℂ)⁻¹ * ⟪(1 : ℂ) • e0Vec, (1 : ℂ) • e0Vec⟫_ℂ +
      (Fintype.card ℤˣ : ℂ)⁻¹ * ⟪(0 : ℂ) • e0Vec, (0 : ℂ) • e0Vec⟫_ℂ =
    (Fintype.card PUnit : ℂ)⁻¹ * ⟪(0 : ℂ) • e0Vec, (0 : ℂ) • e0Vec⟫_ℂ +
      (Fintype.card ℤˣ : ℂ)⁻¹ * ⟪(1 : ℂ) • e0Vec, (1 : ℂ) • e0Vec⟫_ℂ at h
  rw [Fintype.card_punit, Fintype.card_units_int, one_smul, zero_smul, inner_zero_left,
    show ⟪e0Vec, e0Vec⟫_ℂ = 1 by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0Vec]] at h
  norm_num at h
/-- Sharpness of stabilizer equivariance: dropping `IsStabEquivariantKernel` allows `heckeCorrOp K`
to map an algebraic modular form outside `algModFormSubmodule`. -/
theorem exists_not_equivariant_heckeCorrOp :
    ∃ (Γ : Bool → Type) (_ : ∀ i, Group (Γ i)) (_ : ∀ i, Fintype (Γ i))
      (ρ : ∀ i, Γ i →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (K : Bool → Bool → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)))
      (f : AlgModFormSpace Bool Γ ρ),
      (algModFormHeckeOp Bool Γ ρ K f).toFun ≠ heckeCorrOp K f.toFun := by
  let swapLin : E2 →ₗ[ℂ] E2 :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0],
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp,
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp }
  let K : Bool → Bool → (E2 →ₗ[ℂ] E2) := fun i j => if i = false ∧ j = false then swapLin else 0
  let f := twoClassE0Form 1 0
  refine ⟨twoClassStab, instGroupTwoClassStab, instFintypeTwoClassStab, twoClassRep, K, f,
    fun h => ?_⟩
  have hinv := (algModFormHeckeOp Bool twoClassStab twoClassRep K f).invariant false (-1 : ℤˣ)
  rw [h] at hinv
  change diagE2 1 ((-1 : ℤˣ) : ℤ) (heckeCorrOp K f.toFun false) =
    heckeCorrOp K f.toFun false at hinv
  have h1 := congrArg (fun v : E2 => v 1) hinv
  simp [heckeCorrOp_apply, K, swapLin, diagE2, f, twoClassE0Form, e0Vec] at h1; norm_num at h1
/-- Sharpness of unitarity: for a non-unitary finite group representation `π : ℤˣ →* End ℂ ℂ²`,
the Reynolds averaging projector `finiteStabAvg ℤˣ π` is not self-adjoint. -/
theorem exists_not_isSymmetric_finiteStabAvg_of_nonunitary :
    ∃ π : ℤˣ →* (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      ¬ (finiteStabAvg ℤˣ π).IsSymmetric := by
  let shearLin : ℤˣ → (E2 →ₗ[ℂ] E2) := fun u =>
    if u = 1 then LinearMap.id else
      { toFun := fun v => WithLp.toLp 2 ![v 0 + v 1, -v 1],
        map_add' := fun _ _ => by ext i; fin_cases i <;> (simp; ring),
        map_smul' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add] }
  let π : ℤˣ →* (E2 →ₗ[ℂ] E2) :=
    { toFun := shearLin, map_one' := by simp [shearLin, Module.End.one_eq_id],
      map_mul' := fun u w => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or w with rfl | rfl <;>
          (ext v i; fin_cases i <;> simp [shearLin, mul_apply_eq_comp]) }
  refine ⟨π, fun hSymm => ?_⟩
  let e₁ : E2 := WithLp.toLp 2 ![0, 1]; have h := hSymm e0Vec e₁
  rw [finiteStabAvg_apply, finiteStabAvg_apply, Fintype.card_units_int, units_int_univ,
    Finset.sum_pair units_int_one_ne_neg_one, Finset.sum_pair units_int_one_ne_neg_one,
    inner_smul_left, inner_smul_right, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at h
  simp [π, shearLin, e0Vec, e₁] at h

end ConcreteWitnesses

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
