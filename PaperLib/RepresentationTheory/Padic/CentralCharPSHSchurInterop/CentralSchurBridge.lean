/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.SmoothAdmissible.Schur
public import PaperLib.RepresentationTheory.PSHAlgebra.SchurElement
public import PaperLib.RepresentationTheory.PSHAlgebra.GLParabolic
public import TauCeti.Combinatorics.Young.HookLength.Formula
public import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic
public import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Trichotomy
public import TauCeti.RepresentationTheory.RealForm

import PaperLib.RepresentationTheory.PSHAlgebra.Basic
import PaperLib.RepresentationTheory.PSHAlgebra.SinglePrimitive
import PaperLib.RepresentationTheory.PSHAlgebra.JacobiTrudi
import PaperLib.RepresentationTheory.PSHAlgebra.GLMackey
import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
import TauCeti.CategoryTheory.Simple.Classes
import TauCeti.Combinatorics.Young.Corner
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Combinatorics.Young.StandardTableau.Corner
import TauCeti.LinearAlgebra.Complex.Conjugation
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.Basic
import TauCeti.RepresentationTheory.CharacterTable.FrobeniusSchur.RealForm
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Tensor.External
import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Central Characters, Frobenius–Schur Sign Rigidity, and PSH Schur Bridges

Interoperability theorems connecting smooth/admissible Schur rigidity, central characters,
invariant bilinear forms, real structures/forms, and positive self-adjoint Hopf (PSH) Schur bases,
Littlewood–Richardson expansions, Pieri branching, and hook-length multiplicities under standard
Lean axioms:
- Central-character scalar rigidity for admissible and uncountable smooth irreducible
  representations, external tensors, and parabolic induction constituents.
- Sign (`±1`) and reality (`Im = 0`) constraints on central characters (`IsInvariantForm`,
  `smoothDual`, `frobeniusSchurIndicator`, `IsRealStructure`, `IsRealForm`).
- PSH Schur basis orthonormality, Cauchy row pairing, full Littlewood–Richardson multiplication,
  Pieri corner branching, and general/degree-$2,3$ hook-length formulas, with non-vacuity witnesses.
-/

public section

namespace RepresentationTheory.H3SplittingCyclicInterop

section CentralCharRigidity

/-- Central scalar matrix $c \cdot I_n \in Z(\mathrm{GL}_n(R))$ attached to a unit
$c \in R^\times$. -/
def glScalarCenter (n : ℕ) {R : Type*} [CommRing R] (c : Rˣ) :
    Subgroup.center (Matrix.GeneralLinearGroup (Fin n) R) :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) c,
    Subgroup.mem_center_iff.mpr fun g ↦ (Matrix.GeneralLinearGroup.scalar_commute c g).symm⟩

theorem glScalarCenter_def (n : ℕ) {R : Type*} [CommRing R] (c : Rˣ) :
    glScalarCenter n c =
      ⟨Matrix.GeneralLinearGroup.scalar (Fin n) c, Subgroup.mem_center_iff.mpr
        fun g ↦ (Matrix.GeneralLinearGroup.scalar_commute c g).symm⟩ := by
  simp only [glScalarCenter]

@[simp, grind =]
theorem coe_glScalarCenter (n : ℕ) {R : Type*} [CommRing R] (c : Rˣ) :
    (glScalarCenter n c : Matrix.GeneralLinearGroup (Fin n) R) =
      Matrix.GeneralLinearGroup.scalar (Fin n) c := by simp only [glScalarCenter]

/-- Admissible irreducible central Schur lemma over an algebraically closed field on a locally
compact nonarchimedean group: every central element acts by a scalar unit. -/
theorem centerIntertwining_scalarOnIrreducible {k G V : Type*} [Field k] [IsAlgClosed k] [Group G]
    [TopologicalSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]
    (hadm : ρ.IsAdmissible) (z : Subgroup.center G) :
    ∃ c : kˣ, ρ.centerIntertwiningMap z = algebraMap k (ρ.IntertwiningMap ρ) (c : k) ∧
      ∀ v : V, ρ (z : G) v = (c : k) • v := by
  have hbij :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible hadm
  exact ⟨ρ.centralChar hbij z, (ρ.centralChar_def hbij z).symm,
    ρ.apply_center_eq_centralChar_smul hbij z⟩

/-- Identification of the central intertwining endomorphism of a real-type representation with the
scalar image of `hreal.centralChar`. -/
theorem centerIntertwining_eq_algebraMap_centralChar {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hreal : ρ.IsOfRealType)
    (z : Subgroup.center G) :
    ρ.centerIntertwiningMap z =
      algebraMap k (ρ.IntertwiningMap ρ) (hreal.centralChar z : k) := by
  rw [hreal.centralChar_def]; exact (ρ.centralChar_def _ z).symm

/-- Jacquet–Dixmier uncountable smooth central Schur lemma on a second-countable topological
group: every central element acts by a scalar unit without assuming admissibility. -/
theorem centerIntertwining_scalarOnIrreducible_of_uncountable {k G V : Type*} [Field k]
    [IsAlgClosed k] [Uncountable k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
    [SecondCountableTopology G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    [ρ.IsIrreducible] (hsmooth : ρ.IsSmooth) (z : Subgroup.center G) :
    ∃ c : kˣ, ρ.centerIntertwiningMap z = algebraMap k (ρ.IntertwiningMap ρ) (c : k) ∧
      ∀ v : V, ρ (z : G) v = (c : k) • v := by
  have hbij :=
    Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable hsmooth
  exact ⟨ρ.centralChar hbij z, (ρ.centralChar_def hbij z).symm,
    ρ.apply_center_eq_centralChar_smul hbij z⟩

/-- Central character of a product pair `(z₁, z₂)` in `Subgroup.center (G₁ × G₂)` under
`Representation.externalTensor` (bijective-commutant form). -/
theorem centralChar_externalTensor_apply {k G₁ G₂ V₁ V₂ : Type*} [Field k] [Group G₁] [Group G₂]
    [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hbij₁ : Function.Bijective (algebraMap k (ρ₁.IntertwiningMap ρ₁)))
    (hbij₂ : Function.Bijective (algebraMap k (ρ₂.IntertwiningMap ρ₂)))
    (hbij₁₂ : Function.Bijective
      (algebraMap k ((ρ₁.externalTensor ρ₂).IntertwiningMap (ρ₁.externalTensor ρ₂))))
    (z₁ : Subgroup.center G₁) (z₂ : Subgroup.center G₂)
    (hz : ((z₁ : G₁), (z₂ : G₂)) ∈ Subgroup.center (G₁ × G₂)) :
    (ρ₁.externalTensor ρ₂).centralChar hbij₁₂ ⟨((z₁ : G₁), (z₂ : G₂)), hz⟩ =
      ρ₁.centralChar hbij₁ z₁ * ρ₂.centralChar hbij₂ z₂ := by
  have : Nontrivial V₁ :=
    ((Representation.bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ₁).mp hbij₁).nontrivial
  have : Nontrivial V₂ :=
    ((Representation.bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ₂).mp hbij₂).nontrivial
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V₁); obtain ⟨v₂, hv₂⟩ := exists_ne (0 : V₂)
  refine Units.ext ((Representation.centralChar_eq_iff_apply_eq_smul hbij₁₂
    (TauCeti.tmul_ne_zero hv₁ hv₂)).mpr ?_)
  dsimp only
  rw [Representation.externalTensor_apply_tmul, ρ₁.apply_center_eq_centralChar_smul hbij₁ z₁ v₁,
    ρ₂.apply_center_eq_centralChar_smul hbij₂ z₂ v₂]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, Units.val_mul,
    mul_comm]

/-- Central character of a product pair `(z₁, z₂)` under `Representation.externalTensor`
(`IsOfRealType` form). -/
theorem centralChar_externalTensor_of_isOfRealType {k G₁ G₂ V₁ V₂ : Type*} [Field k] [Group G₁]
    [Group G₂] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (h₁ : ρ₁.IsOfRealType) (h₂ : ρ₂.IsOfRealType)
    (h₁₂ : (ρ₁.externalTensor ρ₂).IsOfRealType)
    (z₁ : Subgroup.center G₁) (z₂ : Subgroup.center G₂)
    (hz : ((z₁ : G₁), (z₂ : G₂)) ∈ Subgroup.center (G₁ × G₂)) :
    h₁₂.centralChar ⟨((z₁ : G₁), (z₂ : G₂)), hz⟩ = h₁.centralChar z₁ * h₂.centralChar z₂ := by
  rw [h₁₂.centralChar_def, h₁.centralChar_def, h₂.centralChar_def]
  exact centralChar_externalTensor_apply _ _ _ z₁ z₂ hz

private lemma glScalarCenter_mem_glParabolic (Fq : Type*) [Field Fq] (a b : ℕ) (c : Fqˣ) :
    (glScalarCenter (a + b) c : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) ∈
      PSHAlgebra.glParabolic Fq a b := by
  rw [PSHAlgebra.mem_glParabolic_iff]; intro i j
  simp only [coe_glScalarCenter, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  refine ite_eq_right_iff.mpr fun heq ↦ ?_; have hi := i.2; have hj := j.2
  have hval := congrArg Fin.val heq; simp only [Fin.val_natAdd, Fin.val_castAdd] at hval; omega

private lemma glLeviProj_glScalarCenter_fst (Fq : Type*) [Field Fq] (a b : ℕ) (c : Fqˣ)
    (hzP : (glScalarCenter (a + b) c : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) ∈
      PSHAlgebra.glParabolic Fq a b) :
    (PSHAlgebra.glLeviProj Fq a b ⟨_, hzP⟩).1 =
      (glScalarCenter a c : Matrix.GeneralLinearGroup (Fin a) Fq) := by
  ext i j; rw [PSHAlgebra.glLeviProj_fst_coe]
  simp only [coe_glScalarCenter, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : Fin.castAdd b i ≠ Fin.castAdd b j := fun h ↦ hij (Fin.castAdd_injective a b h)
    simp [hij, hij']

private lemma glLeviProj_glScalarCenter_snd (Fq : Type*) [Field Fq] (a b : ℕ) (c : Fqˣ)
    (hzP : (glScalarCenter (a + b) c : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) ∈
      PSHAlgebra.glParabolic Fq a b) :
    (PSHAlgebra.glLeviProj Fq a b ⟨_, hzP⟩).2 =
      (glScalarCenter b c : Matrix.GeneralLinearGroup (Fin b) Fq) := by
  ext i j; rw [PSHAlgebra.glLeviProj_snd_coe]
  simp only [coe_glScalarCenter, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : Fin.natAdd a i ≠ Fin.natAdd a j := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this; omega))
    simp [hij, hij']

private lemma outerTensor_glScalarCenter_act {Fq K : Type*} [Field Fq] [Field K] {a b : ℕ}
    {V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)}
    {V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)}
    (h₁ : Representation.IsOfRealType V₁.ρ) (h₂ : Representation.IsOfRealType V₂.ρ) (c : Fqˣ)
    (hzP : (glScalarCenter (a + b) c : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) ∈
      PSHAlgebra.glParabolic Fq a b)
    (x : TensorProduct K V₁.V V₂.V) :
    (Representation.externalTensor V₁.ρ V₂.ρ) (PSHAlgebra.glLeviProj Fq a b ⟨_, hzP⟩) x =
      ((h₁.centralChar (glScalarCenter a c) * h₂.centralChar (glScalarCenter b c) : Kˣ) : K) •
        x := by
  refine TensorProduct.inductionOn x (fun u w ↦ ?_) (fun x y hx hy ↦ by
    rw [map_add, hx, hy, smul_add])
  rw [Representation.externalTensor_apply_tmul, glLeviProj_glScalarCenter_fst,
    glLeviProj_glScalarCenter_snd, ← h₁.centralChar_smul (glScalarCenter a c) u,
    ← h₂.centralChar_smul (glScalarCenter b c) w]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, Units.val_mul,
    mul_comm]

/-- Central character of an irreducible/real-type constituent `V₃` inside a Harish-Chandra
parabolically induced representation `glParabolicInd Fq V₁ V₂` on scalar matrices `c • 1`. -/
theorem centralChar_glParabolicInd_constituent {Fq K : Type*} [Field Fq] [Fintype Fq]
    [Field K] {a b : ℕ}
    {V₁ : FDRep K (Matrix.GeneralLinearGroup (Fin a) Fq)}
    {V₂ : FDRep K (Matrix.GeneralLinearGroup (Fin b) Fq)}
    {V₃ : FDRep K (Matrix.GeneralLinearGroup (Fin (a + b)) Fq)}
    (h₁ : Representation.IsOfRealType V₁.ρ) (h₂ : Representation.IsOfRealType V₂.ρ)
    (h₃ : Representation.IsOfRealType V₃.ρ)
    (f : V₃ ⟶ PSHAlgebra.glParabolicInd Fq V₁ V₂) (hf : f ≠ 0) (c : Fqˣ) :
    h₃.centralChar (glScalarCenter (a + b) c) =
      h₁.centralChar (glScalarCenter a c) * h₂.centralChar (glScalarCenter b c) := by
  revert f hf; rw [PSHAlgebra.glParabolicInd_def]; intro f hf
  let A : FDRep K (PSHAlgebra.glParabolic Fq a b) :=
    (Action.res (FGModuleCat K) (PSHAlgebra.glLeviProj Fq a b)).obj (PSHAlgebra.outerTensor V₁ V₂)
  let g : Subgroup.resFDRep (PSHAlgebra.glParabolic Fq a b) V₃ ⟶ A :=
    (FDRep.resIndFDRepHomEquiv A V₃).symm f
  have hg : g ≠ 0 := fun h0 ↦ hf <| by
    have h1 := congrArg (FDRep.resIndFDRepHomEquiv A V₃) h0
    dsimp only [g] at h1; rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
  have hlin_ne : g.hom.hom.hom ≠ 0 := fun h0 ↦ hg (Action.Hom.ext (FGModuleCat.hom_ext h0))
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V₃, g.hom.hom.hom v₀ ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hlin_ne (LinearMap.ext hnone)
  let hzP := glScalarCenter_mem_glParabolic Fq a b c
  let zP : PSHAlgebra.glParabolic Fq a b := ⟨_, hzP⟩
  have hcomm : g.hom.hom.hom (V₃.ρ (zP : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) v₀) =
      A.ρ zP (g.hom.hom.hom v₀) := LinearMap.congr_fun (FDRep.hom_hom_hom_comm g zP) v₀
  have hLHS : g.hom.hom.hom (V₃.ρ (zP : Matrix.GeneralLinearGroup (Fin (a + b)) Fq) v₀) =
      (h₃.centralChar (glScalarCenter (a + b) c) : K) • g.hom.hom.hom v₀ := by
    change g.hom.hom.hom (V₃.ρ (glScalarCenter (a + b) c :
      Matrix.GeneralLinearGroup (Fin (a + b)) Fq) v₀) = _
    rw [← h₃.centralChar_smul (glScalarCenter (a + b) c) v₀]
    exact g.hom.hom.hom.map_smul _ _
  have hRHS : A.ρ zP (g.hom.hom.hom v₀) =
      ((h₁.centralChar (glScalarCenter a c) * h₂.centralChar (glScalarCenter b c) : Kˣ) : K) •
        g.hom.hom.hom v₀ := by
    change (PSHAlgebra.outerTensor V₁ V₂).ρ (PSHAlgebra.glLeviProj Fq a b zP)
      (g.hom.hom.hom v₀) = _
    rw [FDRep.externalTensor_ρ]; exact outerTensor_glScalarCenter_act h₁ h₂ c hzP _
  have hsub : ((h₃.centralChar (glScalarCenter (a + b) c) : K) -
      ((h₁.centralChar (glScalarCenter a c) * h₂.centralChar (glScalarCenter b c) : Kˣ) : K)) •
        g.hom.hom.hom v₀ = 0 := by rw [sub_smul, ← hLHS, hcomm, hRHS, sub_self]
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀))

end CentralCharRigidity

/-! ### Sign and real central characters -/

section SignAndRealCentralChar

/-- If $z^2 = 1$ in the center of $G$, the central character at $z$ over any field $k$ takes values
in $\{\pm 1\}$. -/
theorem centralChar_eq_one_or_neg_one_of_sq_eq_one {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsOfRealType)
    {z : Subgroup.center G} (hz : z ^ 2 = 1) :
    (hρ.centralChar z : k) = 1 ∨ (hρ.centralChar z : k) = -1 := by
  have hsq : (hρ.centralChar z : k) ^ 2 = 1 := by
    have hz' : hρ.centralChar (z ^ 2) = 1 := by rw [hz, map_one]
    rw [map_pow] at hz'; simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hz'
  exact sq_eq_one_iff.mp hsq

/-- If a real-type representation $\rho$ preserves a nonzero bilinear form $B$ over any field $k$,
its central character takes values in $\{\pm 1\}$. -/
theorem centralChar_eq_one_or_neg_one_of_isInvariantForm {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (hρ : ρ.IsOfRealType)
    {B : LinearMap.BilinForm k V} (hB : TauCeti.Representation.IsInvariantForm ρ B)
    (hB0 : B ≠ 0) (z : Subgroup.center G) :
    (hρ.centralChar z : k) = 1 ∨ (hρ.centralChar z : k) = -1 := by
  obtain ⟨x, y, hxy⟩ : ∃ x y : V, B x y ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hB0 (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ hnone x y)
  have hinv := hB.apply (z : G) x y
  rw [← hρ.centralChar_smul z x, ← hρ.centralChar_smul z y, LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right, ← mul_assoc] at hinv
  have hsq : (hρ.centralChar z : k) * (hρ.centralChar z : k) = 1 :=
    mul_right_cancel₀ hxy (by simpa only [one_mul] using hinv)
  exact sq_eq_one_iff.mp (by simpa only [sq] using hsq)

/-- If a smooth real-type representation $\rho$ is equivalent to its smooth contragredient
$\rho^{\vee}$, its central character takes values in $\{\pm 1\}$. -/
theorem centralChar_eq_one_or_neg_one_of_equiv_smoothDual {k G V : Type*} [Field k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsOfRealType) (e : ρ.Equiv ρ.smoothDual)
    (z : Subgroup.center G) :
    (hρ.centralChar z : k) = 1 ∨ (hρ.centralChar z : k) = -1 := by
  have hbij := (Representation.bijective_algebraMap_intertwiningMap_iff_isOfRealType ρ).mpr hρ
  have heqv := e.centralChar_eq hbij
  have hdual := ρ.centralChar_smoothDual hbij (e.bijective_algebraMap_intertwiningMap hbij)
  have hinv : ρ.centralChar hbij z = (ρ.centralChar hbij z)⁻¹ := by
    have := congrArg (fun φ : Subgroup.center G →* kˣ ↦ φ z) (heqv.symm.trans hdual)
    simpa only [MonoidHom.inv_apply] using this
  have hsq : (ρ.centralChar hbij z : k) ^ 2 = 1 := by
    simpa only [Units.val_mul, Units.val_one, sq] using
      congrArg Units.val (mul_eq_one_iff_eq_inv.mpr hinv)
  rw [hρ.centralChar_def]; exact sq_eq_one_iff.mp hsq

/-- For a finite group $G$ and a real-type representation $\rho$ with nonzero Frobenius–Schur
indicator, the central character takes values in $\{\pm 1\}$. -/
theorem centralChar_eq_one_or_neg_one_of_frobeniusSchurIndicator_ne_zero {k : Type} {G V : Type*}
    [Field k] [Group G] [Fintype G] [AddCommGroup V] [Module k V]
    {ρ : Representation k G V} (hρ : ρ.IsOfRealType)
    (hfs : TauCeti.Representation.frobeniusSchurIndicator ρ ≠ 0) (z : Subgroup.center G) :
    (hρ.centralChar z : k) = 1 ∨ (hρ.centralChar z : k) = -1 := by
  have hne : TauCeti.Representation.invariantForms ρ ≠ ⊥ := fun hbot ↦
    hfs (TauCeti.Representation.frobeniusSchurIndicator_eq_zero_of_invariantForms_eq_bot ρ hbot)
  obtain ⟨B, hBmem, hB0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact centralChar_eq_one_or_neg_one_of_isInvariantForm hρ
    (TauCeti.Representation.mem_invariantForms.mp hBmem) hB0 z

/-- Irreducible algebraically closed variant of
`centralChar_eq_one_or_neg_one_of_frobeniusSchurIndicator_ne_zero`. -/
theorem centralChar_eq_one_or_neg_one_of_isIrreducible_frobeniusSchurIndicator_ne_zero
    {k : Type} {G V : Type*} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsIrreducible]
    (hfs : TauCeti.Representation.frobeniusSchurIndicator ρ ≠ 0) (z : Subgroup.center G) :
    let _ : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
    ((Representation.IsIrreducible.isOfRealType_of_isAlgClosed ρ).centralChar z : k) = 1 ∨
    ((Representation.IsIrreducible.isOfRealType_of_isAlgClosed ρ).centralChar z : k) = -1 := by
  let _ : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  exact centralChar_eq_one_or_neg_one_of_frobeniusSchurIndicator_ne_zero
    (Representation.IsIrreducible.isOfRealType_of_isAlgClosed ρ) hfs z

/-- If a complex representation $\rho$ of real type admits a real structure $K$, then its central
character is real-valued ($\mathrm{Im}\,\omega_\rho(z) = 0$). -/
theorem centralChar_im_eq_zero_of_isRealStructure {G V : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] {ρ : Representation ℂ G V} (hρ : ρ.IsOfRealType)
    {K : V →ₛₗ[starRingEnd ℂ] V} (hK : ρ.IsRealStructure K) (z : Subgroup.center G) :
    (hρ.centralChar z : ℂ).im = 0 := by
  have : Nontrivial V := hρ.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hex : ∃ w : V, w ≠ 0 ∧ K w = w := by
    by_cases hre : TauCeti.conjRealPart K v₀ = 0
    · refine ⟨TauCeti.conjImaginaryPart K v₀, fun him ↦ hv₀ ?_,
        TauCeti.mem_realPoints.mp (TauCeti.conjImaginaryPart_mem hK.involutive v₀)⟩
      rw [← TauCeti.conjRealPart_add_I_smul_conjImaginaryPart (K := K) v₀, hre, him, smul_zero,
        add_zero]
    · exact ⟨TauCeti.conjRealPart K v₀, hre,
        TauCeti.mem_realPoints.mp (TauCeti.conjRealPart_mem hK.involutive v₀)⟩
  obtain ⟨w, hw0, hwK⟩ := hex
  have hact : K (ρ (z : G) w) = ρ (z : G) w := by rw [hK.isIntertwining (z : G) w, hwK]
  rw [← hρ.centralChar_smul z w, map_smulₛₗ, hwK] at hact
  have hsub : (starRingEnd ℂ (hρ.centralChar z : ℂ) - (hρ.centralChar z : ℂ)) • w = 0 := by
    rw [sub_smul, hact, sub_self]
  exact Complex.conj_eq_iff_im.mp (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw0))

/-- If a complex representation $\rho$ of real type admits a real form $\sigma$, then its central
character is real-valued ($\mathrm{Im}\,\omega_\rho(z) = 0$). -/
theorem centralChar_im_eq_zero_of_isRealForm {G V W : Type*} [Group G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℝ W] {ρ : Representation ℂ G V} (hρ : ρ.IsOfRealType)
    {σ : Representation ℝ G W} (hform : ρ.IsRealForm σ) (z : Subgroup.center G) :
    (hρ.centralChar z : ℂ).im = 0 := by
  obtain ⟨K, hK⟩ := hform.exists_isRealStructure
  exact centralChar_im_eq_zero_of_isRealStructure hρ hK z

/-- Dichotomy for complex representations of real type carrying either a nonzero invariant bilinear
form or a real structure: the central character is either sign-valued ($\pm 1$) or real-valued
($\mathrm{Im} = 0$). -/
theorem centralChar_realType_takesSignOrReal {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (hρ : ρ.IsOfRealType)
    (hreal : (∃ B : LinearMap.BilinForm ℂ V, TauCeti.Representation.IsInvariantForm ρ B ∧ B ≠ 0) ∨
      (∃ K : V →ₛₗ[starRingEnd ℂ] V, ρ.IsRealStructure K))
    (z : Subgroup.center G) :
    ((hρ.centralChar z : ℂ) = 1 ∨ (hρ.centralChar z : ℂ) = -1) ∨
      (hρ.centralChar z : ℂ).im = 0 := by
  rcases hreal with ⟨B, hB, hB0⟩ | ⟨K, hK⟩
  · exact Or.inl (centralChar_eq_one_or_neg_one_of_isInvariantForm hρ hB hB0 z)
  · exact Or.inr (centralChar_im_eq_zero_of_isRealStructure hρ hK z)

end SignAndRealCentralChar

/-! ### PSH Schur basis orthonormality, Cauchy row pairing, Littlewood–Richardson, and Pieri -/

section PSHSchurBridge

/-- Hall orthonormality on PSH Schur basis elements:
$\langle e_{\omega_{\rho, d_1}}, e_{\omega_{\rho, d_2}} \rangle = \delta_{d_1, d_2}$. -/
theorem pshSchurBasis_orthonormality_identity {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d₁ d₂ : YoungDiagram) [Decidable (d₁ = d₂)] :
    P.inner (P.ofBasis ⟨d₁.card * ρ.1.1, PSHAlgebra.schurBasis s d₁⟩)
        (P.ofBasis ⟨d₂.card * ρ.1.1, PSHAlgebra.schurBasis s d₂⟩) =
      if d₁ = d₂ then 1 else 0 := by
  rw [PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.inner_schurElem]

/-- Single-row identification of `schurBasis` with `compGen`. -/
theorem schurBasis_of_colLen_le_one {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    {d : YoungDiagram} (hd : d.colLen 0 ≤ 1) :
    P.ofBasis ⟨d.card * ρ.1.1, PSHAlgebra.schurBasis s d⟩ = PSHAlgebra.compGen s (d.rowLen 0) := by
  rw [PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.schurElem_of_colLen_le_one s hd]

/-- Single-column identification of `schurBasis` with `elemGen`. -/
theorem schurBasis_of_rowLen_le_one {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    {d : YoungDiagram} (hd : d.rowLen 0 ≤ 1) :
    P.ofBasis ⟨d.card * ρ.1.1, PSHAlgebra.schurBasis s d⟩ = PSHAlgebra.elemGen s (d.colLen 0) := by
  rw [PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.schurElem_of_rowLen_le_one s hd]

/-- Cauchy $0$-$1$ pairing of a product of elementary generators against a single-row Schur basis
element. -/
theorem inner_prod_elemGen_schurBasis_row {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    {r : ℕ} (α : Fin r → ℕ) {d : YoungDiagram} (hd : d.colLen 0 ≤ 1) :
    P.inner (∏ i : Fin r, PSHAlgebra.elemGen s (α i))
        (P.ofBasis ⟨d.card * ρ.1.1, PSHAlgebra.schurBasis s d⟩) =
      (PSHAlgebra.zeroOneMatrixCount α (fun _ : Fin 1 ↦ d.rowLen 0) : ℤ) := by
  rw [schurBasis_of_colLen_le_one s hd, ← PSHAlgebra.inner_prod_elemGen_compGen s α
    (fun _ : Fin 1 ↦ d.rowLen 0), Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]

/-- Cauchy $0$-$1$ pairing of a product of elementary generators against a product of single-row
Schur basis elements. -/
theorem inner_prod_elemGen_prod_schurBasis_row {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) {r m : ℕ} (α : Fin r → ℕ) (d : Fin m → YoungDiagram)
    (hd : ∀ j, (d j).colLen 0 ≤ 1) :
    P.inner (∏ i : Fin r, PSHAlgebra.elemGen s (α i))
        (∏ j : Fin m, P.ofBasis ⟨(d j).card * ρ.1.1, PSHAlgebra.schurBasis s (d j)⟩) =
      (PSHAlgebra.zeroOneMatrixCount α (fun j ↦ (d j).rowLen 0) : ℤ) := by
  have hprod : (∏ j : Fin m, P.ofBasis ⟨(d j).card * ρ.1.1, PSHAlgebra.schurBasis s (d j)⟩) =
      ∏ j : Fin m, PSHAlgebra.compGen s ((d j).rowLen 0) :=
    Finset.prod_congr rfl fun j _ ↦ schurBasis_of_colLen_le_one s (hd j)
  rw [hprod, PSHAlgebra.inner_prod_elemGen_compGen]

private lemma colLen_zero_le_card (d : YoungDiagram) : d.colLen 0 ≤ d.card := by
  have hsub : (Finset.range (d.colLen 0)).image (fun i ↦ (i, 0)) ⊆ d.cells := fun c hc ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    exact (YoungDiagram.mem_cells _).mpr (d.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi))
  calc d.colLen 0 = (Finset.range (d.colLen 0)).card := (Finset.card_range _).symm
    _ = ((Finset.range (d.colLen 0)).image (fun i ↦ (i, 0))).card :=
        (Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.ext_iff.mp h).1).symm
    _ ≤ d.cells.card := Finset.card_le_card hsub

private noncomputable def jtVar (m : ℕ) (d : YoungDiagram) : MvPolynomial (Fin m) ℤ :=
  PSHAlgebra.jacobiTrudi
    (fun k ↦ if hk0 : k = 0 then 1 else if hk : k ≤ m then MvPolynomial.X ⟨k - 1, by omega⟩ else 0)
    d

private lemma aeval_jtVar_eq_jacobiTrudi {R : Type*} [CommRing R] {m : ℕ} (f : Fin m → R)
    (g : ℕ → R) (hg0 : g 0 = 1) (hg : ∀ k : Fin m, f k = g (k.1 + 1))
    {d : YoungDiagram} (hd : d.card ≤ m) :
    MvPolynomial.aeval f (jtVar m d) = PSHAlgebra.jacobiTrudi g d := by
  change (MvPolynomial.aeval f).toRingHom (jtVar m d) = PSHAlgebra.jacobiTrudi g d
  rw [jtVar, PSHAlgebra.map_jacobiTrudi, PSHAlgebra.jacobiTrudi_def, PSHAlgebra.jacobiTrudi_def]
  congr 1; refine Matrix.ext fun i j ↦ ?_
  dsimp only [Matrix.of_apply, Function.comp_apply]
  by_cases hidx : 0 ≤ (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
  · simp only [hidx, ↓reduceIte]
    set idx : ℕ := ((d.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)).toNat
    have hbd : idx ≤ m := by
      have h0 := YoungDiagram.rowLen_zero_add_colLen_zero_le d
      have hi := d.rowLen_anti 0 i.1 (Nat.zero_le _)
      have hi2 := i.2; have hj := j.2; omega
    by_cases h0 : idx = 0
    · simp [h0, hg0]
    · have hpos : 0 < idx := Nat.pos_of_ne_zero h0
      simp [h0, hbd, hg, Nat.sub_add_cancel hpos]
  · simp [hidx]

private lemma isWeightedHomogeneous_jtVar (m : ℕ) {d : YoungDiagram} (hd : d.card ≤ m) :
    (jtVar m d).IsWeightedHomogeneous (fun k : Fin m ↦ k.1 + 1) d.card := by
  classical
  let w : Fin m → ℕ := fun k ↦ k.1 + 1
  let vf : ℕ → MvPolynomial (Fin m) ℤ := fun k ↦
    if hk0 : k = 0 then 1 else if hk : k ≤ m then MvPolynomial.X ⟨k - 1, by omega⟩ else 0
  rw [jtVar, PSHAlgebra.jacobiTrudi_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, MvPolynomial.smul_eq_C_mul]
  refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hall : ∀ i : Fin (d.colLen 0), 0 ≤ (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)
  · let idx : Fin (d.colLen 0) → ℕ :=
      fun i ↦ ((d.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ)).toNat
    have hprod_eq :
        (∏ i : Fin (d.colLen 0),
          if 0 ≤ (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then vf (idx i) else 0) =
        ∏ i : Fin (d.colLen 0), vf (idx i) :=
      Finset.prod_congr rfl fun i _ ↦ by simp only [hall i, ↓reduceIte]
    have hsum_idx : ∑ i : Fin (d.colLen 0), idx i = d.card := by
      have hz : (∑ i : Fin (d.colLen 0), (idx i : ℤ)) = (d.card : ℤ) := by
        simp_rw [show ∀ i : Fin (d.colLen 0),
            (idx i : ℤ) = (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) from
          fun i ↦ by have := hall i; dsimp only [idx]; omega,
          Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Equiv.sum_comp σ (fun i : Fin (d.colLen 0) ↦ (i.1 : ℤ)), sub_add_cancel,
          d.card_eq_sum_range_rowLen le_rfl, ← Fin.sum_univ_eq_sum_range]
        push_cast; rfl
      exact_mod_cast hz
    change MvPolynomial.IsWeightedHomogeneous w
      (∏ i : Fin (d.colLen 0),
        if 0 ≤ (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + ((σ i).1 : ℤ) then vf (idx i) else 0) d.card
    rw [hprod_eq, ← hsum_idx]
    refine MvPolynomial.IsWeightedHomogeneous.prod _ _ _ fun i _ ↦ ?_
    have hbd : idx i ≤ m := by
      have h0 := YoungDiagram.rowLen_zero_add_colLen_zero_le d
      have hi := d.rowLen_anti 0 i.1 (Nat.zero_le _)
      have hi2 := i.2; have hσ := (σ i).2; have hai := hall i; dsimp only [idx]; omega
    by_cases h0 : idx i = 0
    · dsimp only [vf]; simp only [h0, ↓reduceDIte]
      exact MvPolynomial.isWeightedHomogeneous_one ℤ w
    · simp only [vf, h0, hbd, ↓reduceDIte]
      convert MvPolynomial.isWeightedHomogeneous_X (R := ℤ) w ⟨idx i - 1, by omega⟩ using 1
      dsimp only [w]; exact (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)).symm
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [not_le.mpr hi₀, ↓reduceIte])]
    exact MvPolynomial.isWeightedHomogeneous_zero ℤ w d.card

private lemma altPoly_eq_alternant (N : ℕ) (d : YoungDiagram) :
    PSHAlgebra.altPoly N d = TauCeti.alternant (Fin N) ℤ (fun j ↦ d.betaNumber N j) := by
  rw [PSHAlgebra.altPoly_def, ← Matrix.det_transpose, TauCeti.alternant_def]
  congr 1; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, YoungDiagram.betaNumber_def]
  have hj := j.2; congr 1; omega

private lemma jacobiTrudi_compSymPoly_eq_diagramSchurPoly (N : ℕ) {d : YoungDiagram}
    (hN : d.colLen 0 ≤ N) :
    PSHAlgebra.jacobiTrudi (PSHAlgebra.compSymPoly N) d = TauCeti.diagramSchurPoly N ℤ d := by
  have hvand : PSHAlgebra.vandermondePoly N =
      TauCeti.alternant (Fin N) ℤ (fun j ↦ N - 1 - (j : ℕ)) := by
    rw [PSHAlgebra.vandermondePoly_def, altPoly_eq_alternant]
    congr 1; funext j; simp only [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot, zero_add]
  refine mul_right_cancel₀
    (TauCeti.alternant_ne_zero_of_injective (TauCeti.injective_staircase N)) ?_
  calc PSHAlgebra.jacobiTrudi (PSHAlgebra.compSymPoly N) d *
        TauCeti.alternant (Fin N) ℤ (fun j ↦ N - 1 - (j : ℕ))
      = PSHAlgebra.jacobiTrudi (PSHAlgebra.compSymPoly N) d * PSHAlgebra.vandermondePoly N := by
        rw [hvand]
    _ = PSHAlgebra.altPoly N d := PSHAlgebra.jacobiTrudi_mul_vandermondePoly hN
    _ = TauCeti.alternant (Fin N) ℤ (fun j ↦ d.betaNumber N j) := altPoly_eq_alternant N d
    _ = TauCeti.diagramSchurPoly N ℤ d *
          TauCeti.alternant (Fin N) ℤ (fun j ↦ N - 1 - (j : ℕ)) :=
        (TauCeti.diagramSchurPoly_mul_alternant N d hN).symm

private noncomputable def partOfWeight {m : ℕ} (α : Fin m →₀ ℕ)
    (hα : Finsupp.weight (fun k : Fin m ↦ k.1 + 1) α = m) : m.Partition where
  parts := ∑ k : Fin m, Multiset.replicate (α k) (k.1 + 1)
  parts_pos := by
    intro x hx; obtain ⟨k, _, hxk⟩ := Multiset.mem_sum.mp hx
    rw [Multiset.mem_replicate] at hxk; omega
  parts_sum := by
    rw [Multiset.sum_sum]; simp_rw [Multiset.sum_replicate, smul_eq_mul]
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_comm] using hα

private lemma partOfWeight_card_le {m : ℕ} (α : Fin m →₀ ℕ)
    (hα : Finsupp.weight (fun k : Fin m ↦ k.1 + 1) α = m) :
    (partOfWeight α hα).parts.card ≤ Fintype.card (Fin m) := by
  dsimp only [partOfWeight]; rw [Multiset.card_sum,
    Fintype.card_fin]; simp_rw [Multiset.card_replicate]
  calc ∑ k : Fin m, α k ≤ ∑ k : Fin m, α k * (k.1 + 1) :=
        Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    _ = m := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, smul_eq_mul, mul_comm] using hα

private lemma partOfWeight_injective {m : ℕ} {α₁ α₂ : Fin m →₀ ℕ}
    {h₁ : Finsupp.weight (fun k : Fin m ↦ k.1 + 1) α₁ = m}
    {h₂ : Finsupp.weight (fun k : Fin m ↦ k.1 + 1) α₂ = m}
    (heq : partOfWeight α₁ h₁ = partOfWeight α₂ h₂) : α₁ = α₂ := by
  ext k; have hcnt := congrArg (fun p : m.Partition ↦ p.parts.count (k.1 + 1)) heq
  have hcount : ∀ α : Fin m →₀ ℕ,
      (∑ j : Fin m, Multiset.replicate (α j) (j.1 + 1)).count (k.1 + 1) = α k := fun α ↦ by
    rw [Multiset.count_sum']; simp_rw [Multiset.count_replicate]; rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; exact ite_eq_right_iff.mpr fun heq' ↦ absurd (Fin.ext (by omega)) hjk
    · intro hk; exact absurd (Finset.mem_univ k) hk
  dsimp only [partOfWeight] at hcnt; rw [hcount α₁, hcount α₂] at hcnt; exact hcnt

private lemma aeval_compSymPoly_monomial {m : ℕ} (α : Fin m →₀ ℕ)
    (hα : Finsupp.weight (fun k : Fin m ↦ k.1 + 1) α = m) :
    MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1))
        (MvPolynomial.monomial α (1 : ℤ)) =
      MvPolynomial.hsymmPart (Fin m) ℤ (partOfWeight α hα) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.hsymmPart]
  dsimp only [partOfWeight]; simp_rw [PSHAlgebra.compSymPoly_def]
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod : ∀ s : Finset (Fin m),
      ((∑ k ∈ s, Multiset.replicate (α k) (k.1 + 1)).map (MvPolynomial.hsymm (Fin m) ℤ)).prod =
        ∏ k ∈ s, MvPolynomial.hsymm (Fin m) ℤ (k.1 + 1) ^ α k := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih,
        Multiset.map_replicate, Multiset.prod_replicate, Finset.prod_insert ha]
  exact (hprod Finset.univ).symm

private lemma eq_zero_of_isWeightedHomogeneous_of_aeval_compSymPoly_eq_zero {m : ℕ}
    {Q : MvPolynomial (Fin m) ℤ}
    (hQ : Q.IsWeightedHomogeneous (fun k : Fin m ↦ k.1 + 1) m)
    (hmap : MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1)) Q = 0) :
    Q = 0 := by
  classical
  have hsupp : Q.support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro α₀ hα₀
    let ν₀ := partOfWeight α₀ (hQ (Finsupp.mem_support_iff.mp hα₀))
    let f : ↥Q.support → TauCeti.symmetricHomogeneousSubmodule (Fin m) ℤ m := fun α ↦
      Q.coeff α.1 • ⟨MvPolynomial.hsymmPart (Fin m) ℤ
        (partOfWeight α.1 (hQ (Finsupp.mem_support_iff.mp α.2))),
        TauCeti.hsymmPart_mem_symmetricHomogeneousSubmodule _⟩
    have hcoeff_sum : (∑ α ∈ Q.support.attach, f α) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum, Submodule.coe_zero]; simp_rw [f, Submodule.coe_smul]
      have hsum_eq : (∑ α ∈ Q.support.attach, Q.coeff α.1 • MvPolynomial.hsymmPart (Fin m) ℤ
              (partOfWeight α.1 (hQ (Finsupp.mem_support_iff.mp α.2)))) =
          MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1)) Q := by
        conv_rhs => rw [Q.as_sum, map_sum, ← Finset.sum_attach Q.support]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [show MvPolynomial.monomial α.1 (Q.coeff α.1) =
            Q.coeff α.1 • MvPolynomial.monomial α.1 (1 : ℤ) by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
          map_zsmul, aeval_compSymPoly_monomial]
      rw [hsum_eq, hmap]
    have hpair := congrArg (fun p ↦ TauCeti.hallInner (Fin m) ℤ m p
      ⟨MvPolynomial.msymm (Fin m) ℤ ν₀, TauCeti.msymm_mem_symmetricHomogeneousSubmodule ν₀⟩)
      hcoeff_sum
    rw [map_sum, map_zero, LinearMap.zero_apply, LinearMap.sum_apply] at hpair
    have hinner : ∀ α ∈ Q.support.attach, TauCeti.hallInner (Fin m) ℤ m (f α)
          ⟨MvPolynomial.msymm (Fin m) ℤ ν₀, TauCeti.msymm_mem_symmetricHomogeneousSubmodule ν₀⟩ =
        if α.1 = α₀ then Q.coeff α₀ else 0 := fun α _ ↦ by
      dsimp only [f]
      rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, TauCeti.hallInner_hsymmPart_msymm
        _ ν₀ (partOfWeight_card_le α.1 (hQ (Finsupp.mem_support_iff.mp α.2)))]
      by_cases heq : α.1 = α₀
      · have hpart : partOfWeight α.1 (hQ (Finsupp.mem_support_iff.mp α.2)) = ν₀ := by congr 1
        rw [hpart, heq]; simp
      · have hpart : partOfWeight α.1 (hQ (Finsupp.mem_support_iff.mp α.2)) ≠ ν₀ :=
          fun hp ↦ heq (partOfWeight_injective hp)
        simp [hpart, heq]
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single ⟨α₀, hα₀⟩] at hpair
    · simp only [↓reduceIte] at hpair; exact Finsupp.mem_support_iff.mp hα₀ hpair
    · intro α _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hne
    · intro hm; exact absurd (Finset.mem_univ _) hm
  exact MvPolynomial.support_eq_empty.mp hsupp

/-- **Littlewood–Richardson multiplication rule for PSH Schur elements**:
$w_{\rho, d_1} \cdot w_{\rho, d_2} =
  \sum_{\nu \vdash |d_1| + |d_2|} c^\nu_{d_1, d_2}\, w_{\rho, \nu}$. -/
theorem schurElem_mul_schurElem_eq_sum_lr {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d₁ d₂ : YoungDiagram) :
    PSHAlgebra.schurElem s d₁ * PSHAlgebra.schurElem s d₂ =
      ∑ ν : (d₁.card + d₂.card).Partition,
        (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) d₂) : ℤ) •
          PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) := by
  let m := d₁.card + d₂.card
  let Q₁ : MvPolynomial (Fin m) ℤ := jtVar m d₁ * jtVar m d₂
  let Q₂ : MvPolynomial (Fin m) ℤ := ∑ ν : m.Partition,
    (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) d₂) : ℤ) •
      jtVar m (YoungDiagram.ofPartition ν)
  have hQ₁ : Q₁.IsWeightedHomogeneous (fun k : Fin m ↦ k.1 + 1) m :=
    (isWeightedHomogeneous_jtVar m (Nat.le_add_right d₁.card d₂.card)).mul
      (isWeightedHomogeneous_jtVar m (Nat.le_add_left d₂.card d₁.card))
  have hQ₂ : Q₂.IsWeightedHomogeneous (fun k : Fin m ↦ k.1 + 1) m := by
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun ν _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (by simpa [YoungDiagram.card_ofPartition] using
      isWeightedHomogeneous_jtVar m (YoungDiagram.card_ofPartition ν).le :
      (jtVar m (YoungDiagram.ofPartition ν)).IsWeightedHomogeneous
        (fun k : Fin m ↦ k.1 + 1) m).C_mul _
  have haeval_d : ∀ d : YoungDiagram, d.card ≤ m →
      MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1)) (jtVar m d) =
        TauCeti.diagramSchurPoly m ℤ d := fun d hd ↦
    (aeval_jtVar_eq_jacobiTrudi (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1))
      (PSHAlgebra.compSymPoly m) (PSHAlgebra.compSymPoly_zero m) (fun _ ↦ rfl) hd).trans
      (jacobiTrudi_compSymPoly_eq_diagramSchurPoly m ((colLen_zero_le_card d).trans hd))
  have hmap : MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1))
      (Q₁ - Q₂) = 0 := by
    rw [map_sub, sub_eq_zero]
    change MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1))
        (jtVar m d₁ * jtVar m d₂) =
      MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compSymPoly m (k.1 + 1)) Q₂
    rw [map_mul, haeval_d d₁ (Nat.le_add_right _ _), haeval_d d₂ (Nat.le_add_left _ _)]
    dsimp only [Q₂]; rw [map_sum]
    simp_rw [map_zsmul, haeval_d (YoungDiagram.ofPartition _) (YoungDiagram.card_ofPartition _).le,
      natCast_zsmul]
    exact TauCeti.diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau d₁ d₂
  have hQ : Q₁ = Q₂ := sub_eq_zero.mp
    (eq_zero_of_isWeightedHomogeneous_of_aeval_compSymPoly_eq_zero (hQ₁.sub hQ₂) hmap)
  have hψ := congrArg (MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compGen s (k.1 + 1))) hQ
  have hψ_d : ∀ d : YoungDiagram, d.card ≤ m →
      MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compGen s (k.1 + 1)) (jtVar m d) =
        PSHAlgebra.schurElem s d := fun d hd ↦ by
    rw [PSHAlgebra.schurElem_def]
    exact aeval_jtVar_eq_jacobiTrudi (fun k : Fin m ↦ PSHAlgebra.compGen s (k.1 + 1))
      (PSHAlgebra.compGen s) (PSHAlgebra.compGen_zero s) (fun _ ↦ rfl) hd
  change MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compGen s (k.1 + 1))
      (jtVar m d₁ * jtVar m d₂) =
    MvPolynomial.aeval (fun k : Fin m ↦ PSHAlgebra.compGen s (k.1 + 1)) Q₂ at hψ
  rw [map_mul, hψ_d d₁ (Nat.le_add_right _ _), hψ_d d₂ (Nat.le_add_left _ _)] at hψ
  dsimp only [Q₂] at hψ; rw [map_sum] at hψ
  simp_rw [map_zsmul, hψ_d (YoungDiagram.ofPartition _) (YoungDiagram.card_ofPartition _).le]
    at hψ
  exact hψ

/-- Inner product of a product of PSH Schur basis elements with a Schur basis element indexed by a
partition $\nu$ equals the Littlewood–Richardson coefficient $c^\nu_{d_1, d_2}$. -/
theorem inner_schurBasis_mul_schurBasis_eq_lr {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d₁ d₂ : YoungDiagram) (ν : (d₁.card + d₂.card).Partition) :
    P.inner (P.ofBasis ⟨d₁.card * ρ.1.1, PSHAlgebra.schurBasis s d₁⟩ *
        P.ofBasis ⟨d₂.card * ρ.1.1, PSHAlgebra.schurBasis s d₂⟩)
        (P.ofBasis ⟨(YoungDiagram.ofPartition ν).card * ρ.1.1,
          PSHAlgebra.schurBasis s (YoungDiagram.ofPartition ν)⟩) =
      (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) d₂) : ℤ) := by
  classical
  rw [PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.ofBasis_schurBasis,
    schurElem_mul_schurElem_eq_sum_lr, PSHAlgebra.inner_sum_left]
  simp_rw [PSHAlgebra.inner_zsmul_left, PSHAlgebra.inner_schurElem]; rw [Finset.sum_eq_single ν]
  · simp
  · intro ν' _ hne; simp [show YoungDiagram.ofPartition ν' ≠ YoungDiagram.ofPartition ν from
      fun h ↦ hne (YoungDiagram.ofPartition_injective h)]
  · intro hmem; exact absurd (Finset.mem_univ ν) hmem

private lemma derivation_prod {R ι : Type*} [CommRing R] [DecidableEq ι] (D : R →+ R)
    (hD_mul : ∀ x y, D (x * y) = D x * y + x * D y) (hD_one : D 1 = 0)
    (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s, if j = i then D (f j) else f j) := by
  induction s using Finset.induction_on with
  | empty => simp [hD_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hD_mul, ih, Finset.sum_insert ha, Finset.mul_sum]; congr 1
    · rw [Finset.prod_insert ha]; simp only [↓reduceIte]
      exact congrArg (D (f a) * ·) (Finset.prod_congr rfl fun j hj ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hj) ha).symm)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_insert ha, ite_eq_right_iff.mpr fun (h : a = i) ↦ absurd (h.symm ▸ hi) ha]

private lemma derivation_det {R : Type*} [CommRing R] {r : ℕ} (D : R →+ R)
    (hD_mul : ∀ x y, D (x * y) = D x * y + x * D y) (hD_one : D 1 = 0)
    (M : Matrix (Fin r) (Fin r) R) :
    D M.det = ∑ i : Fin r, (M.updateRow i (fun j ↦ D (M i j))).det := by
  classical
  conv_lhs => rw [← Matrix.det_transpose M, Matrix.det_apply]
              simp only [map_sum, Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  have hD_zsmul : ∀ (n : ℤ) (x : R), D (n * x) = n * D x :=
    fun n x ↦ by rw [← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul]
  simp_rw [hD_zsmul, derivation_prod D hD_mul hD_one Finset.univ, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.det_transpose (M.updateRow i (fun j ↦ D (M i j))), Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]; congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [Matrix.updateRow_self]
  · simp [hj]

/-- Adjoint of the primitive generator $e_\rho$ on a Schur element $w_{\rho, d}$ is the sum of the
Schur elements of diagrams obtained by removing one corner of $d$. -/
theorem adj_ofBasis_schurElem {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    (d : YoungDiagram) :
    P.adj (P.ofBasis ρ.1) (PSHAlgebra.schurElem s d) =
      ∑ c ∈ d.corners, PSHAlgebra.schurElem s (YoungDiagram.erase d c) := by
  classical
  have hD_mul := P.adj_ofBasis_mul_of_isPrimitive ρ.2; have hD_one := P.adj_ofBasis_unit ρ.2.1
  let r := d.colLen 0
  let M : Matrix (Fin r) (Fin r) P.Carrier := Matrix.of fun i j : Fin r ↦
    let idx : ℤ := (d.rowLen i.1 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)
    if 0 ≤ idx then PSHAlgebra.compGen s idx.toNat else 0
  rw [show PSHAlgebra.schurElem s d = M.det by
      rw [PSHAlgebra.schurElem_def, PSHAlgebra.jacobiTrudi_def],
    derivation_det (P.adj (P.ofBasis ρ.1)) hD_mul hD_one M]
  have hrow_D : ∀ (i₀ j : Fin r), P.adj (P.ofBasis ρ.1) (M i₀ j) =
      let idx : ℤ := ((d.rowLen i₀.1 - 1 : ℕ) : ℤ) - (i₀.1 : ℤ) + (j.1 : ℤ)
      if 0 ≤ idx then PSHAlgebra.compGen s idx.toNat else 0 := fun i₀ j ↦ by
    have hrow_pos : 1 ≤ d.rowLen i₀.1 := d.mem_iff_lt_rowLen.mp (d.mem_iff_lt_colLen.mpr i₀.2)
    dsimp only [M, Matrix.of_apply]; set idx : ℤ := (d.rowLen i₀.1 : ℤ) - (i₀.1 : ℤ) + (j.1 : ℤ)
    by_cases h0 : 0 ≤ idx
    · simp only [h0, ↓reduceIte]
      rcases eq_or_ne idx.toNat 0 with hz | hpos
      · simp only [hz, PSHAlgebra.compGen_zero, hD_one]; symm; exact ite_eq_right_iff.mpr (by omega)
      · have hge1 : 1 ≤ idx.toNat := Nat.one_le_iff_ne_zero.mpr hpos
        rw [show idx.toNat = (idx.toNat - 1) + 1 by omega, PSHAlgebra.adj_ofBasis_compGen_succ]
        simp only [show (0 : ℤ) ≤ ((d.rowLen i₀.1 - 1 : ℕ) : ℤ) - i₀.1 + j.1 by omega, ↓reduceIte]
        congr 1; omega
    · simp only [h0, ↓reduceIte, map_zero]; symm; exact ite_eq_right_iff.mpr (by omega)
  have hrow_eq_zero : ∀ i₀ : Fin r, d.rowLen i₀.1 ≤ d.rowLen (i₀.1 + 1) →
      (M.updateRow i₀ (fun j ↦ P.adj (P.ofBasis ρ.1) (M i₀ j))).det = 0 := fun i₀ hle ↦ by
    have hrow_pos : 1 ≤ d.rowLen i₀.1 := d.mem_iff_lt_rowLen.mp (d.mem_iff_lt_colLen.mpr i₀.2)
    have hanti : d.rowLen (i₀.1 + 1) ≤ d.rowLen i₀.1 := d.rowLen_anti _ _ (Nat.le_succ _)
    have hi1 : i₀.1 + 1 < r := d.mem_iff_lt_colLen.mp (d.mem_iff_lt_rowLen.mpr (by omega))
    let i₁ : Fin r := ⟨i₀.1 + 1, hi1⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm, hrow_D i₀ j]
    dsimp only [M, Matrix.of_apply, i₁]
    rw [show ((d.rowLen i₀.1 - 1 : ℕ) : ℤ) - (i₀.1 : ℤ) + (j.1 : ℤ) =
        (d.rowLen (i₀.1 + 1) : ℤ) - ((i₀.1 + 1 : ℕ) : ℤ) + (j.1 : ℤ) by omega]
  have hsplit : (∑ i₀ : Fin r, (M.updateRow i₀ (fun j ↦ P.adj (P.ofBasis ρ.1) (M i₀ j))).det) =
      ∑ i₀ ∈ Finset.univ.filter (fun i₀ : Fin r ↦ d.rowLen (i₀.1 + 1) < d.rowLen i₀.1),
        (M.updateRow i₀ (fun j ↦ P.adj (P.ofBasis ρ.1) (M i₀ j))).det := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    by_cases hlt : d.rowLen (i₀.1 + 1) < d.rowLen i₀.1
    · simp [hlt]
    · simp [hlt, hrow_eq_zero i₀ (not_lt.mp hlt)]
  rw [hsplit]
  refine Finset.sum_bij (fun i₀ _ ↦ (i₀.1, d.rowLen i₀.1 - 1))
    (fun i₀ hi₀ ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Prod.ext_iff.mp h).1)
    (fun c hc ↦ ?_) (fun i₀ hi₀ ↦ ?_)
  · have hlt := (Finset.mem_filter.mp hi₀).2
    have hrow_pos : 1 ≤ d.rowLen i₀.1 := d.mem_iff_lt_rowLen.mp (d.mem_iff_lt_colLen.mpr i₀.2)
    rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
    refine ⟨d.mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩ <;>
      · rw [d.mem_iff_lt_rowLen]; dsimp only; omega
  · have hcorn := YoungDiagram.mem_corners.mp hc
    refine ⟨⟨c.1, hcorn.fst_lt_colLen_zero⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have h1 := hcorn.rowLen_eq_snd_add_one
      have h2 : ¬ c.2 < d.rowLen (c.1 + 1) := by
        rw [← d.mem_iff_lt_rowLen]; exact hcorn.below_notMem
      dsimp only; omega
    · have h1 := hcorn.rowLen_eq_snd_add_one; exact Prod.ext rfl (by dsimp only; omega)
  · have hlt := (Finset.mem_filter.mp hi₀).2
    have hrow_pos : 1 ≤ d.rowLen i₀.1 := d.mem_iff_lt_rowLen.mp (d.mem_iff_lt_colLen.mpr i₀.2)
    let c : ℕ × ℕ := (i₀.1, d.rowLen i₀.1 - 1)
    have hcorn : d.IsCorner c := by
      rw [YoungDiagram.isCorner_def]
      refine ⟨d.mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩ <;>
        · rw [d.mem_iff_lt_rowLen]; dsimp only [c]; omega
    rw [PSHAlgebra.schurElem_def, PSHAlgebra.jacobiTrudi_eq_det_of_le (PSHAlgebra.compGen_zero s)
      (YoungDiagram.colLen_le_of_le (YoungDiagram.erase_le d c) 0)]
    congr 1; refine Matrix.ext fun i j ↦ ?_
    by_cases hi : i = i₀
    · subst hi; rw [Matrix.updateRow_self, hrow_D i j]
      simp only [Matrix.of_apply, hcorn.rowLen_erase, c, ↓reduceIte]
    · have hne : i.1 ≠ c.1 := fun h ↦ hi (Fin.ext h)
      rw [Matrix.updateRow_ne hi]
      simp only [M, Matrix.of_apply, hcorn.rowLen_erase, c, hne.symm, ↓reduceIte]

/-- Adjoint of `P.ofBasis ρ.1` on `schurBasis s d`. -/
theorem adj_ofBasis_schurBasis {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    (d : YoungDiagram) :
    P.adj (P.ofBasis ρ.1) (P.ofBasis ⟨d.card * ρ.1.1, PSHAlgebra.schurBasis s d⟩) =
      ∑ c ∈ d.corners,
        P.ofBasis ⟨(YoungDiagram.erase d c).card * ρ.1.1,
          PSHAlgebra.schurBasis s (YoungDiagram.erase d c)⟩ := by
  rw [PSHAlgebra.ofBasis_schurBasis, adj_ofBasis_schurElem]
  exact Finset.sum_congr rfl fun c _ ↦ (PSHAlgebra.ofBasis_schurBasis s _).symm

/-- **Pieri corner branching rule**: pairing $e_\rho \cdot w_{\rho, d_1}$ with $w_{\rho, d_2}$
is $1$ when $d_2$ is obtained from $d_1$ by adding one cell ($d_1 \le d_2$ and
$|d_2| = |d_1| + 1$), and $0$ otherwise. -/
theorem inner_ofBasis_mul_schurBasis_eq_corner {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d₁ d₂ : YoungDiagram) [Decidable (d₁ ≤ d₂ ∧ d₂.card = d₁.card + 1)] :
    P.inner (P.ofBasis ρ.1 * P.ofBasis ⟨d₁.card * ρ.1.1, PSHAlgebra.schurBasis s d₁⟩)
        (P.ofBasis ⟨d₂.card * ρ.1.1, PSHAlgebra.schurBasis s d₂⟩) =
      if d₁ ≤ d₂ ∧ d₂.card = d₁.card + 1 then 1 else 0 := by
  classical
  rw [PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.ofBasis_schurBasis, PSHAlgebra.inner_comm,
    ← PSHAlgebra.inner_adj, adj_ofBasis_schurElem, PSHAlgebra.inner_sum_left]
  simp_rw [PSHAlgebra.inner_schurElem]
  by_cases h : d₁ ≤ d₂ ∧ d₂.card = d₁.card + 1
  · simp only [h]
    have hdiff : (d₂.cells \ d₁.cells).card = 1 := by
      have hcard := h.2; simp only [YoungDiagram.card] at hcard
      rw [Finset.card_sdiff_of_subset h.1]; omega
    obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hdiff
    have hc₀_sdiff : c₀ ∈ d₂.cells \ d₁.cells := by rw [hc₀_eq]; exact Finset.mem_singleton_self _
    have hc₀_mem : c₀ ∈ d₂ := (Finset.mem_sdiff.mp hc₀_sdiff).1
    have hc₀_not : c₀ ∉ d₁ := (Finset.mem_sdiff.mp hc₀_sdiff).2
    have huniq : ∀ d ∈ d₂.cells, d ∉ d₁ → d = c₀ := fun d hd2 hd1 ↦ by
      have := Finset.mem_sdiff.mpr ⟨hd2, hd1⟩; rw [hc₀_eq, Finset.mem_singleton] at this; exact this
    have hc₀_corn : c₀ ∈ d₂.corners := by
      rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def]
      refine ⟨hc₀_mem, fun hright ↦ ?_, fun hbelow ↦ ?_⟩
      · have hnot : (c₀.1, c₀.2 + 1) ∉ d₁ :=
          fun hm ↦ hc₀_not (d₁.up_left_mem le_rfl (Nat.le_succ _) hm)
        have := congrArg Prod.snd (huniq _ hright hnot); dsimp only at this; omega
      · have hnot : (c₀.1 + 1, c₀.2) ∉ d₁ :=
          fun hm ↦ hc₀_not (d₁.up_left_mem (Nat.le_succ _) le_rfl hm)
        have := congrArg Prod.fst (huniq _ hbelow hnot); dsimp only at this; omega
    have herase : YoungDiagram.erase d₂ c₀ = d₁ := by
      ext c; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
        (YoungDiagram.mem_corners.mp hc₀_corn).mem_erase_iff]
      refine ⟨fun ⟨hc2, hne⟩ ↦ ?_, fun hc1 ↦ ⟨h.1 hc1, fun heq ↦ hc₀_not (heq ▸ hc1)⟩⟩
      by_contra hc1; exact hne (huniq c hc2 hc1)
    rw [Finset.sum_eq_single c₀]
    · simp [herase]
    · intro c' hc' hne; refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
      have hc0_in : c₀ ∈ YoungDiagram.erase d₂ c' := by
        rw [(YoungDiagram.mem_corners.mp hc').mem_erase_iff]; exact ⟨hc₀_mem, hne.symm⟩
      rw [heq] at hc0_in; exact hc₀_not hc0_in
    · intro hmem; exact absurd hc₀_corn hmem
  · simp only [h]
    refine Finset.sum_eq_zero fun c hc ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim <| h ?_
    have hcorn := YoungDiagram.mem_corners.mp hc; subst heq
    exact ⟨YoungDiagram.erase_le d₂ c, hcorn.card_erase.symm⟩

private lemma inner_schurElem_mul_schurElem_eq_lr_of_eq {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) {d₁ d₂ : YoungDiagram} {m : ℕ} (hm : d₁.card + d₂.card = m)
    (ν : m.Partition) :
    P.inner (PSHAlgebra.schurElem s d₁ * PSHAlgebra.schurElem s d₂)
        (PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν)) =
      (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) d₂) : ℤ) := by
  subst hm; rw [← PSHAlgebra.ofBasis_schurBasis s d₁, ← PSHAlgebra.ofBasis_schurBasis s d₂,
    ← PSHAlgebra.ofBasis_schurBasis s (YoungDiagram.ofPartition ν)]
  exact inner_schurBasis_mul_schurBasis_eq_lr s d₁ d₂ ν

/-- Forward Pieri expansion for multiplying a Schur element by $e_\rho$:
$e_\rho \cdot w_{\rho, d_1} = \sum_{\nu \vdash |d_1| + 1,\, d_1 \le \nu} w_{\rho, \nu}$. -/
theorem ofBasis_mul_schurElem_eq_sum_pieri {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d₁ : YoungDiagram)
    [DecidablePred (fun ν : (d₁.card + 1).Partition ↦ d₁ ≤ YoungDiagram.ofPartition ν)] :
    P.ofBasis ρ.1 * PSHAlgebra.schurElem s d₁ =
      ∑ ν ∈ Finset.univ.filter (fun ν : (d₁.card + 1).Partition ↦
          d₁ ≤ YoungDiagram.ofPartition ν),
        PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) := by
  let box1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  have hbox1_cells : box1.cells = {(0, 0)} := by
    ext ⟨i, j⟩
    rcases i with _ | i <;> simp [box1, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  have hbox1_card : box1.card = 1 := by rw [YoungDiagram.card, hbox1_cells, Finset.card_singleton]
  have hbox1_col : box1.colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_eq_card]
    exact le_trans (Finset.card_le_card fun c hc ↦
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_col_iff.mp hc).1) hbox1_card.le
  have hbox1_row : box1.rowLen 0 = 1 := by
    simpa [box1] using YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
  have hbox1_schur : PSHAlgebra.schurElem s box1 = P.ofBasis ρ.1 := by
    rw [PSHAlgebra.schurElem_of_colLen_le_one s hbox1_col, hbox1_row, PSHAlgebra.compGen_one]
  have hsum_cast : ∀ {k : ℕ} (hk : box1.card = k),
      (∑ ν : (d₁.card + box1.card).Partition,
        (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) box1) : ℤ) •
          PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν)) =
      ∑ ν : (d₁.card + k).Partition,
        (Nat.card (TauCeti.LRTableau d₁ (YoungDiagram.ofPartition ν) box1) : ℤ) •
          PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) := fun hk ↦ by subst hk; rfl
  rw [mul_comm, ← hbox1_schur, schurElem_mul_schurElem_eq_sum_lr, hsum_cast hbox1_card,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hpair_lr := inner_schurElem_mul_schurElem_eq_lr_of_eq s (d₁ := d₁) (d₂ := box1)
    (by rw [hbox1_card]) ν
  have hpair_pieri : P.inner (PSHAlgebra.schurElem s d₁ * PSHAlgebra.schurElem s box1)
        (PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν)) =
      @ite ℤ (d₁ ≤ YoungDiagram.ofPartition ν) (Classical.propDecidable _) 1 0 := by
    classical
    rw [hbox1_schur, mul_comm, ← PSHAlgebra.ofBasis_schurBasis s d₁,
      ← PSHAlgebra.ofBasis_schurBasis s (YoungDiagram.ofPartition ν),
      inner_ofBasis_mul_schurBasis_eq_corner s d₁ (YoungDiagram.ofPartition ν)]
    simp [YoungDiagram.card_ofPartition]
  rw [hpair_lr.symm.trans hpair_pieri]
  by_cases hle : d₁ ≤ YoungDiagram.ofPartition ν <;> simp [hle]

end PSHSchurBridge

/-! ### General and degree-2/3 hook-length formulas for PSH Schur multiplicities -/

section HookLengthFormula

private lemma standardCount_bot : TauCeti.standardCount ⊥ = 1 := by
  rw [TauCeti.standardCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨fun c ↦ absurd c.2 (YoungDiagram.notMem_bot _), fun i ↦ Fin.elim0 (i.cast (by simp)),
      fun c ↦ absurd c.2 (YoungDiagram.notMem_bot _), fun i ↦ Fin.elim0 (i.cast (by simp))⟩,
    fun {i _ j₂} _ h ↦ absurd h (YoungDiagram.notMem_bot _),
    fun {i₁ _ j} _ h ↦ absurd h (YoungDiagram.notMem_bot _)⟩, fun T ↦
      TauCeti.StandardYoungTableau.ext fun c ↦ absurd c.2 (YoungDiagram.notMem_bot _)⟩

/-- For every Young diagram $d$, the inner product multiplicity of $w_{\rho, d}$ inside
$e_\rho^{|d|}$ equals the number of standard Young tableaux `TauCeti.standardCount d`. -/
theorem inner_pow_ofBasis_schurElem_eq_standardCount {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.inner (P.ofBasis ρ.1 ^ d.card) (PSHAlgebra.schurElem s d) =
      (TauCeti.standardCount d : ℤ) := by
  suffices h : ∀ (n : ℕ) (d : YoungDiagram), d.card = n →
      P.inner (P.ofBasis ρ.1 ^ n) (PSHAlgebra.schurElem s d) = (TauCeti.standardCount d : ℤ) from
    h d.card d rfl
  intro n
  induction n with
  | zero =>
    intro d hd; have hbot : d = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.mp hd); subst hbot
    rw [pow_zero, PSHAlgebra.schurElem_bot, ← PSHAlgebra.ofBasis_unit,
      PSHAlgebra.inner_ofBasis_ofBasis]; simp [standardCount_bot]
  | succ n ih =>
    intro d hd; have hpos : 0 < d.card := by omega
    rw [pow_succ', PSHAlgebra.inner_comm, ← PSHAlgebra.inner_adj, PSHAlgebra.inner_comm,
      adj_ofBasis_schurElem, PSHAlgebra.inner_sum_right]
    have hterm : ∀ c ∈ d.corners,
        P.inner (P.ofBasis ρ.1 ^ n) (PSHAlgebra.schurElem s (YoungDiagram.erase d c)) =
          (TauCeti.standardCount (YoungDiagram.erase d c) : ℤ) := fun c hc ↦
      ih _ (by have := (YoungDiagram.mem_corners.mp hc).card_erase; omega)
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum, TauCeti.standardCount_eq_sum_corners hpos]

/-- Multiplicative hook-length formula inside any PSH algebra:
$\langle e_\rho^{|d|}, w_{\rho, d} \rangle \cdot \prod_{c \in d} h_d(c) = |d|!$. -/
theorem inner_pow_ofBasis_schurElem_mul_prod_hookLength {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.inner (P.ofBasis ρ.1 ^ d.card) (PSHAlgebra.schurElem s d) *
        ∏ c ∈ d.cells, (d.hookLength c : ℤ) = ((Nat.factorial d.card : ℕ) : ℤ) := by
  rw [inner_pow_ofBasis_schurElem_eq_standardCount, ← Nat.cast_prod, ← Nat.cast_mul]
  exact_mod_cast TauCeti.standardCount_mul_prod_hookLength d

/-- Full Schur expansion of $e_\rho^n$ weighted by standard Young tableau counts. -/
theorem pow_ofBasis_eq_sum_standardCount_smul_schurElem {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) (n : ℕ) :
    P.ofBasis ρ.1 ^ n =
      ∑ ν : n.Partition,
        (TauCeti.standardCount (YoungDiagram.ofPartition ν) : ℤ) •
          PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) := by
  classical
  have hex : ∀ k : ℕ, ∃ c : k.Partition → ℤ, P.ofBasis ρ.1 ^ k =
      ∑ ν : k.Partition, c ν • PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ 1, ?_⟩; rw [pow_zero]
      have hbot : YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
        YoungDiagram.ext (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _))
      have huniq : (Finset.univ : Finset (Nat.Partition 0)) = {Nat.Partition.indiscrete 0} := by
        ext ν; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact YoungDiagram.ofPartition_injective (YoungDiagram.ext <|
          (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition ν)).trans
            (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition (.indiscrete 0))).symm)
      rw [huniq, Finset.sum_singleton, one_smul, hbot, PSHAlgebra.schurElem_bot]
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      let c' : (k + 1).Partition → ℤ := fun ν ↦ ∑ μ ∈ Finset.univ.filter (fun μ : k.Partition ↦
        YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν), c μ
      refine ⟨c', ?_⟩; rw [pow_succ', hc, Finset.mul_sum]
      simp_rw [mul_smul_comm, ofBasis_mul_schurElem_eq_sum_pieri s (YoungDiagram.ofPartition _)]
      have hsubst : ∀ μ : k.Partition, ∀ {m : ℕ} (hm : (YoungDiagram.ofPartition μ).card + 1 = m),
          c μ • ∑ ν ∈ Finset.univ.filter (fun ν : ((YoungDiagram.ofPartition μ).card +
            1).Partition ↦ YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν),
              PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) =
          ∑ ν : m.Partition, if YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν then
            c μ • PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν) else 0 := fun μ {m} hm ↦ by
        cases hm; rw [Finset.smul_sum, Finset.sum_filter]
      simp_rw [hsubst _ (congrArg (· + 1) (YoungDiagram.card_ofPartition _))]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
      dsimp only [c']; rw [Finset.sum_filter, Finset.sum_smul]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      by_cases h : YoungDiagram.ofPartition μ ≤ YoungDiagram.ofPartition ν <;> simp [h]
  obtain ⟨c, hc⟩ := hex n; rw [hc]; refine Finset.sum_congr rfl fun ν _ ↦ ?_; congr 1
  have hinner := congrArg (fun x ↦ P.inner x (PSHAlgebra.schurElem s (YoungDiagram.ofPartition ν)))
    hc.symm
  rw [PSHAlgebra.inner_sum_left] at hinner
  simp_rw [PSHAlgebra.inner_zsmul_left, PSHAlgebra.inner_schurElem] at hinner
  rw [Finset.sum_eq_single ν] at hinner
  · simp only [↓reduceIte, mul_one] at hinner
    have hd := inner_pow_ofBasis_schurElem_eq_standardCount s (YoungDiagram.ofPartition ν)
    rw [YoungDiagram.card_ofPartition] at hd; exact hinner.trans hd
  · intro ν' _ hne; simp [show YoungDiagram.ofPartition ν' ≠ YoungDiagram.ofPartition ν from
      fun h ↦ hne (YoungDiagram.ofPartition_injective h)]
  · intro hmem; exact absurd (Finset.mem_univ ν) hmem

/-- Concrete two-box single-row Young diagram $(2)$. -/
def ydTwoRow : YoungDiagram := YoungDiagram.ofRowLens [2] (by decide)

theorem ydTwoRow_def : ydTwoRow = YoungDiagram.ofRowLens [2] (by decide) := by simp only [ydTwoRow]

/-- Concrete two-box single-column Young diagram $(1, 1)$. -/
def ydTwoCol : YoungDiagram := YoungDiagram.ofRowLens [1, 1] (by decide)

theorem ydTwoCol_def : ydTwoCol = YoungDiagram.ofRowLens [1, 1] (by decide) := by
  simp only [ydTwoCol]

/-- Concrete three-box single-row Young diagram $(3)$. -/
def ydThreeRow : YoungDiagram := YoungDiagram.ofRowLens [3] (by decide)

theorem ydThreeRow_def : ydThreeRow = YoungDiagram.ofRowLens [3] (by decide) := by
  simp only [ydThreeRow]

/-- Concrete three-box hook Young diagram $(2, 1)$. -/
def ydTwoOne : YoungDiagram := YoungDiagram.ofRowLens [2, 1] (by decide)

theorem ydTwoOne_def : ydTwoOne = YoungDiagram.ofRowLens [2, 1] (by decide) := by
  simp only [ydTwoOne]

/-- Concrete three-box single-column Young diagram $(1, 1, 1)$. -/
def ydThreeCol : YoungDiagram := YoungDiagram.ofRowLens [1, 1, 1] (by decide)

theorem ydThreeCol_def : ydThreeCol = YoungDiagram.ofRowLens [1, 1, 1] (by decide) := by
  simp only [ydThreeCol]

private lemma ydTwoRow_cells : ydTwoRow.cells = {(0, 0), (0, 1)} := by
  ext ⟨i, j⟩
  rcases i with _ | i <;> simp [ydTwoRow_def, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  omega

private lemma ydTwoCol_cells : ydTwoCol.cells = {(0, 0), (1, 0)} := by
  ext ⟨i, j⟩
  rcases i with _ | _ | i <;> simp [ydTwoCol_def, YoungDiagram.mem_cells,
    YoungDiagram.mem_ofRowLens]

private lemma ydThreeRow_cells : ydThreeRow.cells = {(0, 0), (0, 1), (0, 2)} := by
  ext ⟨i, j⟩
  rcases i with _ | i <;> simp [ydThreeRow_def, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]
  omega

private lemma ydTwoOne_cells : ydTwoOne.cells = {(0, 0), (0, 1), (1, 0)} := by
  ext ⟨i, j⟩
  rcases i with _ | _ | i <;> simp [ydTwoOne_def, YoungDiagram.mem_cells,
    YoungDiagram.mem_ofRowLens]
  omega

private lemma ydThreeCol_cells : ydThreeCol.cells = {(0, 0), (1, 0), (2, 0)} := by
  ext ⟨i, j⟩
  rcases i with _ | _ | _ | i <;>
    simp [ydThreeCol_def, YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens]

private lemma rowLen_eq_of_mem_iff {d : YoungDiagram} {i n : ℕ}
    (hiff : ∀ j : ℕ, (i, j) ∈ d ↔ j < n) : d.rowLen i = n := by
  refine le_antisymm ?_ (YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ (hiff j).mpr hj)
  by_contra hlt
  exact Nat.lt_irrefl n ((hiff n).mp (d.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_le hlt)))

private lemma colLen_eq_of_mem_iff {d : YoungDiagram} {j n : ℕ}
    (hiff : ∀ i : ℕ, (i, j) ∈ d ↔ i < n) : d.colLen j = n := by
  have htr : d.transpose.rowLen j = n :=
    rowLen_eq_of_mem_iff fun i ↦ by simpa [YoungDiagram.mem_transpose] using hiff i
  simpa [d.rowLen_transpose] using htr

private lemma rowLen_zero_eq_of_cells {d : YoungDiagram} {n : ℕ}
    (h : ∀ j, (0, j) ∈ d.cells ↔ j < n) : d.rowLen 0 = n :=
  rowLen_eq_of_mem_iff fun j ↦ by rw [← YoungDiagram.mem_cells]; exact h j

private lemma colLen_zero_eq_of_cells {d : YoungDiagram} {n : ℕ}
    (h : ∀ i, (i, 0) ∈ d.cells ↔ i < n) : d.colLen 0 = n :=
  colLen_eq_of_mem_iff fun i ↦ by rw [← YoungDiagram.mem_cells]; exact h i

private lemma ne_of_mem_notMem {d₁ d₂ : YoungDiagram} (c : ℕ × ℕ)
    (h₁ : c ∈ d₁.cells) (h₂ : c ∉ d₂.cells) : d₁ ≠ d₂ := fun h ↦ h₂ (h ▸ h₁)

private lemma prod_hookLength_single_row (d : YoungDiagram) (n : ℕ)
    (hc : ∀ i, (i, 0) ∈ d.cells ↔ i < 1) (hd : d.card = n) :
    ∏ c ∈ d.cells, d.hookLength c = Nat.factorial n := by
  rw [YoungDiagram.prod_hookLength_eq_factorial_of_colLen_le_one
    (colLen_zero_eq_of_cells hc).le, hd]

private lemma prod_hookLength_single_col (d : YoungDiagram) (n : ℕ)
    (hr : ∀ j, (0, j) ∈ d.cells ↔ j < 1) (hd : d.card = n) :
    ∏ c ∈ d.cells, d.hookLength c = Nat.factorial n := by
  rw [YoungDiagram.prod_hookLength_eq_factorial_of_rowLen_le_one
    (rowLen_zero_eq_of_cells hr).le, hd]

private lemma schurElem_single_row {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    (d : YoungDiagram) (n : ℕ) (hc : ∀ i, (i, 0) ∈ d.cells ↔ i < 1)
    (hr : ∀ j, (0, j) ∈ d.cells ↔ j < n) : PSHAlgebra.schurElem s d = PSHAlgebra.compGen s n := by
  rw [PSHAlgebra.schurElem_of_colLen_le_one s (colLen_zero_eq_of_cells hc).le,
    rowLen_zero_eq_of_cells hr]

private lemma schurElem_single_col {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ)
    (d : YoungDiagram) (n : ℕ) (hr : ∀ j, (0, j) ∈ d.cells ↔ j < 1)
    (hc : ∀ i, (i, 0) ∈ d.cells ↔ i < n) : PSHAlgebra.schurElem s d = PSHAlgebra.elemGen s n := by
  rw [PSHAlgebra.schurElem_of_rowLen_le_one s (rowLen_zero_eq_of_cells hr).le,
    colLen_zero_eq_of_cells hc]

private lemma prod_hookLength_ydTwoOne : ∏ c ∈ ydTwoOne.cells, ydTwoOne.hookLength c = 3 := by
  have hr0 : ydTwoOne.rowLen 0 = 2 :=
    rowLen_zero_eq_of_cells fun j ↦ by simp [ydTwoOne_cells]; omega
  have hr1 : ydTwoOne.rowLen 1 = 1 :=
    rowLen_eq_of_mem_iff fun j ↦ by rw [← YoungDiagram.mem_cells, ydTwoOne_cells]; simp
  have hc0 : ydTwoOne.colLen 0 = 2 :=
    colLen_zero_eq_of_cells fun i ↦ by simp [ydTwoOne_cells]; omega
  have hc1 : ydTwoOne.colLen 1 = 1 :=
    colLen_eq_of_mem_iff fun i ↦ by rw [← YoungDiagram.mem_cells, ydTwoOne_cells]; simp
  rw [ydTwoOne_cells, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    hr0, hr1, hc0, hc1]

private lemma schurElem_ydTwoOne {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ) :
    PSHAlgebra.schurElem s ydTwoOne =
      PSHAlgebra.compGen s 2 * P.ofBasis ρ.1 - PSHAlgebra.compGen s 3 := by
  have hc : ydTwoOne.colLen 0 = 2 :=
    colLen_zero_eq_of_cells fun i ↦ by simp [ydTwoOne_cells]; omega
  have hr0 : ydTwoOne.rowLen 0 = 2 :=
    rowLen_zero_eq_of_cells fun j ↦ by simp [ydTwoOne_cells]; omega
  have hr1 : ydTwoOne.rowLen 1 = 1 :=
    rowLen_eq_of_mem_iff fun j ↦ by rw [← YoungDiagram.mem_cells, ydTwoOne_cells]; simp
  rw [PSHAlgebra.schurElem_def, PSHAlgebra.jacobiTrudi_eq_det_of_le (PSHAlgebra.compGen_zero s)
    hc.le, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, hr0, hr1]
  norm_num [PSHAlgebra.compGen_zero, PSHAlgebra.compGen_one]

/-- Degree-2 Schur expansion of $e_\rho^2$. -/
theorem ofBasis_sq_eq_schurElem {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ) :
    P.ofBasis ρ.1 ^ 2 = PSHAlgebra.schurElem s ydTwoRow + PSHAlgebra.schurElem s ydTwoCol := by
  rw [s.sq_eq, schurElem_single_row s ydTwoRow 2 (fun i ↦ by simp [ydTwoRow_cells])
      (fun j ↦ by simp [ydTwoRow_cells]; omega),
    schurElem_single_col s ydTwoCol 2 (fun j ↦ by simp [ydTwoCol_cells])
      (fun i ↦ by simp [ydTwoCol_cells]; omega),
    PSHAlgebra.compGen_two, PSHAlgebra.elemGen_two, add_comm]

/-- Degree-3 Schur expansion of $e_\rho^3$. -/
theorem ofBasis_cube_eq_schurElem {P : PSHAlgebra} {ρ : P.Primitive} (s : P.PrimSplit ρ) :
    P.ofBasis ρ.1 ^ 3 =
      PSHAlgebra.schurElem s ydThreeRow + (2 : ℤ) • PSHAlgebra.schurElem s ydTwoOne +
        PSHAlgebra.schurElem s ydThreeCol := by
  have halt3 := PSHAlgebra.sum_alternating_elemGen_mul_compGen s 3
  have h3 : (3 : ℕ) ≠ 0 := by decide
  simp only [h3, ↓reduceIte, Finset.sum_range_succ, pow_zero, one_smul, pow_one, neg_smul,
    neg_one_pow_two, show (-1 : ℤ) ^ 3 = -1 by norm_num, PSHAlgebra.elemGen_zero,
    PSHAlgebra.elemGen_one, PSHAlgebra.compGen_zero, PSHAlgebra.compGen_one, one_mul, mul_one,
    Nat.reduceSub] at halt3
  have helem3 : PSHAlgebra.elemGen s 3 = PSHAlgebra.compGen s 3 -
      P.ofBasis ρ.1 * PSHAlgebra.compGen s 2 + PSHAlgebra.elemGen s 2 * P.ofBasis ρ.1 := by
    linear_combination -halt3
  rw [pow_succ, ofBasis_sq_eq_schurElem,
    schurElem_single_row s ydTwoRow 2 (fun i ↦ by simp [ydTwoRow_cells])
      (fun j ↦ by simp [ydTwoRow_cells]; omega),
    schurElem_single_col s ydTwoCol 2 (fun j ↦ by simp [ydTwoCol_cells])
      (fun i ↦ by simp [ydTwoCol_cells]; omega),
    schurElem_single_row s ydThreeRow 3 (fun i ↦ by simp [ydThreeRow_cells])
      (fun j ↦ by simp [ydThreeRow_cells]; omega), schurElem_ydTwoOne,
    schurElem_single_col s ydThreeCol 3 (fun j ↦ by simp [ydThreeCol_cells])
      (fun i ↦ by simp [ydThreeCol_cells]; omega), helem3, two_smul]
  ring

/-- Complete degree-$2$ and degree-$3$ hook-length and Schur multiplicity theorem inside any PSH
algebra: exact Schur expansions of $e_\rho^2$ and $e_\rho^3$, exact hook-length products
($2, 2$ and $6, 3, 6$), exact inner-product multiplicities ($1, 1$ and $1, 2, 1$), and exact
equality with $|d|! / \prod_{c \in d} h_d(c)$. -/
theorem pshSchurElem_hookLength_degreeTwo_three {P : PSHAlgebra} {ρ : P.Primitive}
    (s : P.PrimSplit ρ) :
    P.ofBasis ρ.1 ^ 2 = PSHAlgebra.schurElem s ydTwoRow + PSHAlgebra.schurElem s ydTwoCol ∧
    P.ofBasis ρ.1 ^ 3 = PSHAlgebra.schurElem s ydThreeRow +
      (2 : ℤ) • PSHAlgebra.schurElem s ydTwoOne + PSHAlgebra.schurElem s ydThreeCol ∧
    ((∏ c ∈ ydTwoRow.cells, ydTwoRow.hookLength c = 2 ∧
        ∏ c ∈ ydTwoCol.cells, ydTwoCol.hookLength c = 2) ∧
      (∏ c ∈ ydThreeRow.cells, ydThreeRow.hookLength c = 6 ∧
        ∏ c ∈ ydTwoOne.cells, ydTwoOne.hookLength c = 3 ∧
        ∏ c ∈ ydThreeCol.cells, ydThreeCol.hookLength c = 6)) ∧
    ((P.inner (P.ofBasis ρ.1 ^ 2) (PSHAlgebra.schurElem s ydTwoRow) = 1 ∧
        P.inner (P.ofBasis ρ.1 ^ 2) (PSHAlgebra.schurElem s ydTwoCol) = 1) ∧
      (P.inner (P.ofBasis ρ.1 ^ 3) (PSHAlgebra.schurElem s ydThreeRow) = 1 ∧
        P.inner (P.ofBasis ρ.1 ^ 3) (PSHAlgebra.schurElem s ydTwoOne) = 2 ∧
        P.inner (P.ofBasis ρ.1 ^ 3) (PSHAlgebra.schurElem s ydThreeCol) = 1)) ∧
    (((Nat.factorial ydTwoRow.card) / ∏ c ∈ ydTwoRow.cells, ydTwoRow.hookLength c = 1 ∧
        (Nat.factorial ydTwoCol.card) / ∏ c ∈ ydTwoCol.cells, ydTwoCol.hookLength c = 1) ∧
      ((Nat.factorial ydThreeRow.card) / ∏ c ∈ ydThreeRow.cells, ydThreeRow.hookLength c = 1 ∧
        (Nat.factorial ydTwoOne.card) / ∏ c ∈ ydTwoOne.cells, ydTwoOne.hookLength c = 2 ∧
        (Nat.factorial ydThreeCol.card) / ∏ c ∈ ydThreeCol.cells, ydThreeCol.hookLength c =
          1)) := by
  classical
  have h2r := prod_hookLength_single_row ydTwoRow 2 (fun i ↦ by simp [ydTwoRow_cells])
    (by rw [YoungDiagram.card, ydTwoRow_cells]; decide)
  have h2c := prod_hookLength_single_col ydTwoCol 2 (fun j ↦ by simp [ydTwoCol_cells])
    (by rw [YoungDiagram.card, ydTwoCol_cells]; decide)
  have h3r := prod_hookLength_single_row ydThreeRow 3 (fun i ↦ by simp [ydThreeRow_cells])
    (by rw [YoungDiagram.card, ydThreeRow_cells]; decide)
  have h3c := prod_hookLength_single_col ydThreeCol 3 (fun j ↦ by simp [ydThreeCol_cells])
    (by rw [YoungDiagram.card, ydThreeCol_cells]; decide)
  have hne2r := ne_of_mem_notMem (0, 1) (by rw [ydTwoRow_cells]; decide)
    (by rw [ydTwoCol_cells]; decide)
  have hne3rc := ne_of_mem_notMem (0, 2) (by rw [ydThreeRow_cells]; decide)
    (by rw [ydThreeCol_cells]; decide)
  have hne3rh := ne_of_mem_notMem (0, 2) (by rw [ydThreeRow_cells]; decide)
    (by rw [ydTwoOne_cells]; decide)
  have hne3hc := ne_of_mem_notMem (0, 1) (by rw [ydTwoOne_cells]; decide)
    (by rw [ydThreeCol_cells]; decide)
  have hsq : ∀ d : YoungDiagram, P.inner (P.ofBasis ρ.1 ^ 2) (PSHAlgebra.schurElem s d) =
      (if ydTwoRow = d then 1 else 0) + if ydTwoCol = d then 1 else 0 := fun d ↦ by
    rw [ofBasis_sq_eq_schurElem, map_add, AddMonoidHom.add_apply, PSHAlgebra.inner_schurElem,
      PSHAlgebra.inner_schurElem]
  have hcb : ∀ d : YoungDiagram, P.inner (P.ofBasis ρ.1 ^ 3) (PSHAlgebra.schurElem s d) =
      (if ydThreeRow = d then 1 else 0) + 2 * (if ydTwoOne = d then 1 else 0) +
        if ydThreeCol = d then 1 else 0 := fun d ↦ by
    rw [ofBasis_cube_eq_schurElem, map_add, map_add, AddMonoidHom.add_apply,
      AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply, PSHAlgebra.inner_schurElem,
      PSHAlgebra.inner_schurElem, PSHAlgebra.inner_schurElem]; rfl
  refine ⟨ofBasis_sq_eq_schurElem s, ofBasis_cube_eq_schurElem s,
    ⟨⟨h2r, h2c⟩, ⟨h3r, prod_hookLength_ydTwoOne, h3c⟩⟩,
    ⟨⟨by simp [hsq, hne2r.symm], by simp [hsq, hne2r]⟩,
      ⟨by simp [hcb, hne3rh.symm, hne3rc.symm], by simp [hcb, hne3rh, hne3hc.symm],
        by simp [hcb, hne3rc, hne3hc]⟩⟩,
    ⟨⟨by rw [h2r, YoungDiagram.card, ydTwoRow_cells]; decide,
        by rw [h2c, YoungDiagram.card, ydTwoCol_cells]; decide⟩,
      ⟨by rw [h3r, YoungDiagram.card, ydThreeRow_cells]; decide,
        by rw [prod_hookLength_ydTwoOne, YoungDiagram.card, ydTwoOne_cells]; decide,
        by rw [h3c, YoungDiagram.card, ydThreeCol_cells]; decide⟩⟩⟩

end HookLengthFormula

section NonVacuityWitnesses

private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun g := (-1 : ℂˣ) ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' a b := by
    have hmod : ∀ n : ℕ, (-1 : ℂˣ) ^ (n % 2) = (-1 : ℂˣ) ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    change (-1 : ℂˣ) ^ ((Multiplicative.toAdd a + Multiplicative.toAdd b).val) =
      (-1 : ℂˣ) ^ (Multiplicative.toAdd a).val * (-1 : ℂˣ) ^ (Multiplicative.toAdd b).val
    rw [ZMod.val_add, hmod, pow_add]

/-- Non-vacuity witness for sign-valued central characters via an invariant bilinear form on
`Multiplicative (ZMod 2)` over `ℂ`, yielding central character value `-1`. -/
theorem exists_centralChar_invariantForm_neg_one :
    ∃ (G V : Type) (_ : Group G) (_ : Nontrivial G) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Nontrivial V) (ρ : Representation ℂ G V) (hρ : ρ.IsOfRealType)
      (B : LinearMap.BilinForm ℂ V) (z : Subgroup.center G),
      TauCeti.Representation.IsInvariantForm ρ B ∧ B ≠ 0 ∧ (hρ.centralChar z : ℂ) = -1 ∧
        (((hρ.centralChar z : ℂ) = 1 ∨ (hρ.centralChar z : ℂ) = -1) ∨
          (hρ.centralChar z : ℂ).im = 0) := by
  let ρ := Representation.ofLinearCharacter zmodTwoSignChar
  have hρ : ρ.IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one ρ (Module.finrank_self ℂ)
  let B : LinearMap.BilinForm ℂ ℂ := LinearMap.mul ℂ ℂ
  have hB : TauCeti.Representation.IsInvariantForm ρ B := by
    rw [TauCeti.Representation.isInvariantForm_iff]; intro g x y; dsimp only [ρ]
    rw [Representation.ofLinearCharacter_apply, Representation.ofLinearCharacter_apply]
    have hg : zmodTwoSignChar g ^ 2 = 1 := by
      dsimp only [zmodTwoSignChar, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]
    have hsq : (zmodTwoSignChar g : ℂ) * (zmodTwoSignChar g : ℂ) = 1 := by
      simpa [sq] using congrArg Units.val hg
    calc B ((zmodTwoSignChar g : ℂ) * x) ((zmodTwoSignChar g : ℂ) * y)
        = ((zmodTwoSignChar g : ℂ) * (zmodTwoSignChar g : ℂ)) * (x * y) := by
          dsimp only [B]; simp only [LinearMap.mul_apply']; ring
      _ = B x y := by rw [hsq, one_mul]; rfl
  have hB0 : B ≠ 0 := fun h ↦ by
    have := congrArg (fun f : LinearMap.BilinForm ℂ ℂ ↦ f 1 1) h; norm_num [B] at this
  let z : Subgroup.center (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  have hval : (hρ.centralChar z : ℂ) = -1 := by
    rw [hρ.centralChar_def]
    refine (Representation.centralChar_eq_iff_apply_eq_smul _ one_ne_zero).mpr ?_
    dsimp only [ρ, z]; rw [Representation.ofLinearCharacter_apply]
    simp [zmodTwoSignChar, ZMod.val_one]
  exact ⟨Multiplicative (ZMod 2), ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ρ, hρ, B, z, hB, hB0, hval,
    centralChar_realType_takesSignOrReal hρ (Or.inl ⟨B, hB, hB0⟩) z⟩

private noncomputable def twoPowChar (F : Type*) [Field F] [CharZero F] :
    Multiplicative ℤ →* Fˣ where
  toFun g := (Units.mk0 (2 : F) two_ne_zero) ^ Multiplicative.toAdd g
  map_one' := zpow_zero _
  map_mul' a b := zpow_add _ (Multiplicative.toAdd a) (Multiplicative.toAdd b)

/-- Non-vacuity witness for real-valued non-sign central characters via a real form $2^n$ on
`Multiplicative ℤ` over `ℂ`, yielding central character value `2` with `.im = 0`. -/
theorem exists_centralChar_realForm_two :
    ∃ (G V W : Type) (_ : Group G) (_ : Nontrivial G) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : Nontrivial V) (_ : AddCommGroup W) (_ : Module ℝ W)
      (ρ : Representation ℂ G V) (hρ : ρ.IsOfRealType) (σ : Representation ℝ G W)
      (z : Subgroup.center G),
      ρ.IsRealForm σ ∧ (hρ.centralChar z : ℂ) = 2 ∧ (hρ.centralChar z : ℂ).im = 0 ∧
        (hρ.centralChar z : ℂ) ≠ 1 ∧ (hρ.centralChar z : ℂ) ≠ -1 := by
  let ρ := Representation.ofLinearCharacter (twoPowChar ℂ)
  let σ := Representation.ofLinearCharacter (twoPowChar ℝ)
  have hρ : ρ.IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one ρ (Module.finrank_self ℂ)
  have hform : ρ.IsRealForm σ := by
    rw [Representation.isRealForm_iff]
    refine ⟨TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ, fun g w ↦ ?_⟩; dsimp only [ρ, σ]
    simp only [TensorProduct.AlgebraTensorModule.rid_tmul, Representation.ofLinearCharacter_apply,
      Complex.real_smul, twoPowChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
      Units.val_mk0, Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_ofNat, mul_one]
  let z : Subgroup.center (Multiplicative ℤ) :=
    ⟨Multiplicative.ofAdd (1 : ℤ), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  have hval : (hρ.centralChar z : ℂ) = 2 := by
    rw [hρ.centralChar_def]
    refine (Representation.centralChar_eq_iff_apply_eq_smul _ one_ne_zero).mpr ?_
    dsimp only [ρ, z]; rw [Representation.ofLinearCharacter_apply]; simp [twoPowChar]
  have him : (hρ.centralChar z : ℂ).im = 0 := centralChar_im_eq_zero_of_isRealForm hρ hform z
  exact ⟨Multiplicative ℤ, ℂ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ρ, hρ, σ, z, hform, hval, him,
    by rw [hval]; norm_num, by rw [hval]; norm_num⟩

/-- Non-vacuity witness instantiating the PSH Schur bridge theorems on the nontrivial finite-field
GL PSH algebra `glPSHAlgebra (ZMod 2) ℂ`. -/
theorem exists_glPSHAlgebra_schurBridge_witness :
    ∃ (P : PSHAlgebra.{1}) (ρ : P.Primitive) (s : P.PrimSplit ρ),
      ρ.1.1 = 1 ∧
      P.inner (P.ofBasis ⟨ydTwoRow.card * ρ.1.1, PSHAlgebra.schurBasis s ydTwoRow⟩)
        (P.ofBasis ⟨ydTwoCol.card * ρ.1.1, PSHAlgebra.schurBasis s ydTwoCol⟩) = 0 ∧
      P.inner (P.ofBasis ⟨ydTwoOne.card * ρ.1.1, PSHAlgebra.schurBasis s ydTwoOne⟩)
        (P.ofBasis ⟨ydTwoOne.card * ρ.1.1, PSHAlgebra.schurBasis s ydTwoOne⟩) = 1 ∧
      P.inner (P.ofBasis ρ.1 ^ 3) (PSHAlgebra.schurElem s ydTwoOne) = 2 := by
  classical
  let _ := PSHAlgebra.simple_tensorUnit_fdRep ℂ (Matrix.GeneralLinearGroup (Fin 1) (ZMod 2))
  let P := PSHAlgebra.glPSHAlgebra (ZMod 2) ℂ
  let ω₁ : P.Ω 1 := TauCeti.SimpleClasses.classOf
    (CategoryTheory.MonoidalCategoryStruct.tensorUnit
      (FDRep ℂ (Matrix.GeneralLinearGroup (Fin 1) (ZMod 2))))
  have hprim : P.IsPrimitive ⟨1, ω₁⟩ := by
    rw [PSHAlgebra.isPrimitive_iff]
    refine ⟨le_rfl, fun a b ha hb α β ↦ P.structConst_eq_zero_of_ne (by dsimp; omega)⟩
  let ρ : P.Primitive := ⟨⟨1, ω₁⟩, hprim⟩; let s : P.PrimSplit ρ := P.defaultPrimSplit ρ
  have h2ne := ne_of_mem_notMem (0, 1) (by rw [ydTwoRow_cells]; decide)
    (by rw [ydTwoCol_cells]; decide)
  refine ⟨P, ρ, s, rfl, by rw [pshSchurBasis_orthonormality_identity]; simp [h2ne],
    by rw [pshSchurBasis_orthonormality_identity]; simp,
    (pshSchurElem_hookLength_degreeTwo_three s).2.2.2.1.2.2.1⟩

end NonVacuityWitnesses
end RepresentationTheory.H3SplittingCyclicInterop
