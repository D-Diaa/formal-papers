/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticDefBase
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational

/-!
# Framed Fixed-Similitude $\mathrm{GSp}_4$-Deformation Rings and Complete Obstruction Theory

Constructs the fixed-similitude framed $\mathrm{GSp}_4$-Galois deformation functor
$D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}}$ and universal complete Noetherian local deformation
ring $R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})$ via Schlessinger's criterion, proves
Cayley--Hensel small-extension lifting and complete $H^2_{\mathrm{cont}}(G, \mathfrak{sp}_4)$
obstruction theory, and deduces cohomological power-series presentations, DVR Krull dimension
bounds, and unobstructed formal smoothness under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Cyclotomic Similitude and Framed Functor**: defines `symplecticCyclotomicSimilitude`
   ($\nu_m = \chi_{\mathrm{cyc}}^{2m+2}$), `IsAdicContinuousSimilitude`, `SymplecticFramedLift`,
   `symplecticFramedDeformationFunctor`, Schlessinger `(H0)` and pullback preservation, the exact
   tangent equivalence `symplecticFramedTangentEquiv` into
   $Z^1_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho}))$, `(H3)` under Mazur's $\Phi_p$, the
   universal ring `symplecticFramedDeformationRing`, `symplecticFramedDeformationIso`, and the
   closed-immersion morphism `mazurToSymplecticFramedCNLHom`.
2. **Cayley--Hensel Lifting, Obstruction Presentations, and Krull Bounds**: proves
   `exists_symplecticLift_of_annihilated`, constructs `symplecticFramedObstructionTheory` and
   proves completeness `isComplete_symplecticFramedObstructionTheory`, and deduces
   `exists_presentation_symplecticFramedDeformationRing`, `symplecticKlingen_krullDim_lower_bound`,
   and `symplecticFramed_unobstructed_smooth`.

## References

* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$
  Galois representations*, *Publ. Math. Inst. Hautes Études Sci.* **108** (2008), 1--181.
* A. Genestier and J. Tilouine, *Systèmes de Taylor--Wiles pour $\mathrm{GSp}_4$*, *Astérisque*
  **302** (2005), 177--290.
* B. Mazur, *Deforming Galois representations*, in *Galois Groups over $\mathbb{Q}$*, MSRI Publ.
  **16**, Springer, 1989, pp. 385--437.
* M. Schlessinger, *Functors of Artin rings*, *Trans. Amer. Math. Soc.* **130** (1968), 208--222.
-/

public section

noncomputable section

universe u

open CategoryTheory DualNumber IsLocalRing Matrix TrivSqZeroExt
open TauCeti TauCeti.ContCohomology TauCeti.Deformation
open MazurDeformation SchlessingerHull
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SiegelBorelContraction
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.SymplecticSpinorCharpoly
open scoped BigOperators DualNumber MazurDeformation TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticDeformationRing

/-! ### 1. Fixed-Similitude Framed $\mathrm{GSp}_4$-Deformation Functor and Universal Ring -/

section FramedSymplecticDeformation

variable {O k : Type u} [CommRing O] [Field k] [Algebra O k] {G : Type u} [Group G]

/-- Fixed cyclotomic similitude character $\nu_m = \chi_{\mathrm{cyc}}^{2m + 2} : G_{\mathbb{Q}} \to
\mathbb{Z}_\ell^\times$ at regular Siegel weight $(2m + 2, 3)$. -/
@[expose]
def symplecticCyclotomicSimilitude (ℓ m : ℕ) [Fact ℓ.Prime] :
    Field.absoluteGaloisGroup ℚ →* ℤ_[ℓ]ˣ :=
  (powMonoidHom (2 * m + 2)).comp (localCyclotomicCharacter ℓ ℚ)

@[simp]
theorem symplecticCyclotomicSimilitude_apply (ℓ m : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ) :
    symplecticCyclotomicSimilitude ℓ m g = (localCyclotomicCharacter ℓ ℚ g) ^ (2 * m + 2) := rfl

variable (O k) in
/-- Residual mod-$\mathfrak{m}_O$ reduction of a similitude character `ν : G →* Oˣ`. -/
@[expose]
def residualSimilitude (ν : G →* Oˣ) : G →* kˣ :=
  (Units.map (algebraMap O k).toMonoidHom).comp ν

@[simp]
theorem residualSimilitude_apply (ν : G →* Oˣ) (g : G) :
    ((residualSimilitude O k ν g : kˣ) : k) = algebraMap O k (ν g : O) := rfl

variable [TopologicalSpace G]

/-- $\mathfrak{m}_O$-adic continuity predicate on a similitude character `ν : G →* Oˣ`. -/
@[expose]
def IsAdicContinuousSimilitude [IsLocalRing O] (ν : G →* Oˣ) : Prop :=
  ∀ n : ℕ, IsOpen {g : G | (ν g : O) - 1 ∈ maximalIdeal O ^ n}

/-- Every character on a discrete group is $\mathfrak{m}_O$-adically continuous. -/
theorem isAdicContinuousSimilitude_of_discrete [IsLocalRing O] [DiscreteTopology G]
    (ν : G →* Oˣ) : IsAdicContinuousSimilitude ν := fun _ ↦ isOpen_discrete _

/-- `symplecticCyclotomicSimilitude ℓ m` is $(\ell)$-adically continuous on $G_{\mathbb{Q}}$. -/
theorem isAdicContinuousSimilitude_cyclotomic (ℓ m : ℕ) [Fact ℓ.Prime] :
    IsAdicContinuousSimilitude (O := ℤ_[ℓ]) (symplecticCyclotomicSimilitude ℓ m) := by
  intro n
  let φ : Field.absoluteGaloisGroup ℚ → ℤ_[ℓ] :=
    fun g ↦ ((symplecticCyclotomicSimilitude ℓ m g : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hφ : Continuous φ := Units.continuous_val.comp ((continuous_pow (2 * m + 2)).comp
    (localCyclotomicCharacter_continuous (p := ℓ) (K := ℚ)))
  have hne : ((ℓ : ℝ) ^ (-(n : ℤ))) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)
  have heq : {g : Field.absoluteGaloisGroup ℚ |
      φ g - 1 ∈ maximalIdeal ℤ_[ℓ] ^ n} = φ ⁻¹' Metric.closedBall 1 ((ℓ : ℝ) ^ (-(n : ℤ))) := by
    ext g
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm,
      PadicInt.norm_le_pow_iff_mem_span_pow, PadicInt.maximalIdeal_eq_span_p,
      Ideal.span_singleton_pow]
    rfl
  rw [show {g : Field.absoluteGaloisGroup ℚ |
      ((symplecticCyclotomicSimilitude ℓ m g : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 ∈
        maximalIdeal ℤ_[ℓ] ^ n} = φ ⁻¹' Metric.closedBall 1 ((ℓ : ℝ) ^ (-(n : ℤ))) from heq]
  exact (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[ℓ]) hne).preimage hφ

/-- A continuous framed lift of `ρ₀` over `A : ArtinLocalAlg O k` with fixed similitude `ν`. -/
@[ext]
structure SymplecticFramedLift (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (A : ArtinLocalAlg O k) where
  /-- Underlying continuous framed lift in `GL_4(A)`. -/
  toContFramedLift : ContFramedLift ρ₀ A
  /-- Fixed-similitude symplectic relation $\rho(g)^{\mathsf{T}} J_4 \rho(g) = \nu(g) J_4$. -/
  isSymplectic : ∀ g : G,
    IsSymplecticSimilitude4 (toContFramedLift.hom g : Matrix (Fin 4) (Fin 4) A.obj.left)
      (algebraMap O A.obj.left (ν g : O))

/-- Functorial pushforward of `SymplecticFramedLift` along `f : A ⟶ B`. -/
@[expose]
def SymplecticFramedLift.map [IsTopologicalGroup G] {ρ₀ : ContinuousResidualRep G (Fin 4) k}
    {ν : G →* Oˣ} {A B : ArtinLocalAlg O k} (f : A ⟶ B) (ρ : SymplecticFramedLift ρ₀ ν A) :
    SymplecticFramedLift ρ₀ ν B where
  toContFramedLift := ContFramedLift.map f ρ.toContFramedLift
  isSymplectic g := by
    have h := isSymplecticSimilitude4_map f.hom.left.hom.toRingHom (ρ.isSymplectic g)
    have hcomm : f.hom.left.hom.toRingHom (algebraMap O A.obj.left (ν g : O)) =
        algebraMap O B.obj.left (ν g : O) := f.hom.left.hom.commutes (ν g : O)
    have hmat : ((ContFramedLift.map f ρ.toContFramedLift).hom g :
        Matrix (Fin 4) (Fin 4) B.obj.left) =
        f.hom.left.hom.toRingHom.mapMatrix
          (ρ.toContFramedLift.hom g : Matrix (Fin 4) (Fin 4) A.obj.left) :=
      congrArg Units.val (ContFramedLift.map_hom_apply f ρ.toContFramedLift g)
    rw [hmat, ← hcomm]; exact h

@[simp]
theorem SymplecticFramedLift.map_toContFramedLift [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G (Fin 4) k} {ν : G →* Oˣ} {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (ρ : SymplecticFramedLift ρ₀ ν A) :
    (SymplecticFramedLift.map f ρ).toContFramedLift = ContFramedLift.map f ρ.toContFramedLift := rfl

@[simp]
theorem SymplecticFramedLift.map_id [IsTopologicalGroup G] {ρ₀ : ContinuousResidualRep G (Fin 4) k}
    {ν : G →* Oˣ} {A : ArtinLocalAlg O k} (ρ : SymplecticFramedLift ρ₀ ν A) :
    SymplecticFramedLift.map (𝟙 A) ρ = ρ :=
  SymplecticFramedLift.ext (ContFramedLift.map_id ρ.toContFramedLift)

@[simp]
theorem SymplecticFramedLift.map_comp [IsTopologicalGroup G]
    {ρ₀ : ContinuousResidualRep G (Fin 4) k} {ν : G →* Oˣ} {A B C : ArtinLocalAlg O k}
    (f : A ⟶ B) (f' : B ⟶ C) (ρ : SymplecticFramedLift ρ₀ ν A) :
    SymplecticFramedLift.map (f ≫ f') ρ =
      SymplecticFramedLift.map f' (SymplecticFramedLift.map f ρ) :=
  SymplecticFramedLift.ext (ContFramedLift.map_comp f f' ρ.toContFramedLift)

variable (O) in
/-- **Fixed-Similitude Framed $\mathrm{GSp}_4$-Deformation Functor**
$D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}} : \mathrm{ArtinLocalAlg}\ O\ k \to \mathbf{Type}$. -/
@[expose]
def symplecticFramedDeformationFunctor [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ) : ArtinLocalAlg O k ⥤ Type u where
  obj A := SymplecticFramedLift ρ₀ ν A
  map f := TypeCat.ofHom (SymplecticFramedLift.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ SymplecticFramedLift.map_id
  map_comp f f' := ConcreteCategory.hom_ext _ _ (SymplecticFramedLift.map_comp f f')

theorem symplecticFramedDeformationFunctor_obj [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ) (A : ArtinLocalAlg O k) :
    (symplecticFramedDeformationFunctor O ρ₀ ν).obj A = SymplecticFramedLift ρ₀ ν A := rfl

@[simp]
theorem symplecticFramedDeformationFunctor_map_apply [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ) {A B : ArtinLocalAlg O k}
    (f : A ⟶ B) (ρ : SymplecticFramedLift ρ₀ ν A) :
    (symplecticFramedDeformationFunctor O ρ₀ ν).map f ρ = SymplecticFramedLift.map f ρ := rfl

variable (O) in
/-- Forgetful natural transformation $D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}} \to
D^{\square, \mathrm{GL}_4}_{\bar{\rho}}$. -/
@[expose]
def symplecticToGL4FramedNatTrans [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ) :
    symplecticFramedDeformationFunctor O ρ₀ ν ⟶ contFramedDeformationFunctor O ρ₀ where
  app _ := TypeCat.ofHom SymplecticFramedLift.toContFramedLift

variable (O) in
/-- Unconditional Schlessinger `(H0)` for `symplecticFramedDeformationFunctor`. -/
theorem hasSchlessingerH0_symplecticFramed [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k)) :
    HasSchlessingerH0 (symplecticFramedDeformationFunctor O ρ₀ ν) :=
  ⟨⟨⟨⟨residueContFramedLift O ρ₀, fun g ↦ by
    let toRes : k →+* (ArtinLocalAlg.residue O k).obj.left :=
      { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hmap := isSymplecticSimilitude4_map toRes (hρ₀ g)
    have hmat : ((residueContFramedLift O ρ₀).hom g :
        Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.residue O k).obj.left) =
        toRes.mapMatrix (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) := by
      refine Matrix.ext fun i j ↦ ?_
      exact congrFun (congrFun (congrArg (fun X : Matrix.GeneralLinearGroup (Fin 4) k ↦
        (X : Matrix (Fin 4) (Fin 4) k)) (residueContFramedLift_hom_apply O ρ₀ g)) i) j
    rw [hmat]
    exact hmap⟩,
    fun _ ↦ SymplecticFramedLift.ext (Subsingleton.elim _ _)⟩⟩⟩

/-- Pullback criterion for `IsSymplecticSimilitude4` on `ArtinLocalAlg.pullback f g hg`. -/
theorem isSymplecticSimilitude4_of_pullback {A' A'' A : ArtinLocalAlg O k}
    (f : A' ⟶ A) (g : A'' ⟶ A) (hg : Function.Surjective g.hom.left.hom)
    (M : Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.pullback f g hg).obj.left)
    (μ : (ArtinLocalAlg.pullback f g hg).obj.left)
    (h1 : IsSymplecticSimilitude4
      ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.mapMatrix M)
      ((ArtinLocalAlg.pullbackFst f g hg).hom.left.hom μ))
    (h2 : IsSymplecticSimilitude4
      ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.mapMatrix M)
      ((ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom μ)) :
    IsSymplecticSimilitude4 M μ := by
  let P := (ArtinLocalAlg.pullback f g hg).obj.left
  let p1 := (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom
  let p2 := (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom
  change M.transpose * symplecticJ4 P * M = μ • symplecticJ4 P
  ext i j; apply Subtype.ext; apply Prod.ext
  · have htr : p1.mapMatrix M.transpose = (p1.mapMatrix M).transpose := by
      ext a b; simp [RingHom.mapMatrix_apply]
    have hL : p1.mapMatrix (M.transpose * symplecticJ4 P * M) =
        (p1.mapMatrix M).transpose * symplecticJ4 A'.obj.left * p1.mapMatrix M := by
      rw [map_mul, map_mul, htr, map_symplecticJ4]
    have hR : p1.mapMatrix (μ • symplecticJ4 P) = p1 μ • symplecticJ4 A'.obj.left := by
      rw [← map_symplecticJ4 p1]; refine Matrix.ext fun a b ↦ ?_
      simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; rfl
    have hEq : p1 ((M.transpose * symplecticJ4 P * M) i j) = p1 ((μ • symplecticJ4 P) i j) :=
      (congrFun (congrFun hL i) j).trans
        ((congrFun (congrFun h1 i) j).trans (congrFun (congrFun hR i) j).symm)
    exact (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _).symm.trans
      (hEq.trans (ArtinLocalAlg.pullbackFst_hom_left_hom_apply f g hg _))
  · have htr : p2.mapMatrix M.transpose = (p2.mapMatrix M).transpose := by
      ext a b; simp [RingHom.mapMatrix_apply]
    have hL : p2.mapMatrix (M.transpose * symplecticJ4 P * M) =
        (p2.mapMatrix M).transpose * symplecticJ4 A''.obj.left * p2.mapMatrix M := by
      rw [map_mul, map_mul, htr, map_symplecticJ4]
    have hR : p2.mapMatrix (μ • symplecticJ4 P) = p2 μ • symplecticJ4 A''.obj.left := by
      rw [← map_symplecticJ4 p2]; refine Matrix.ext fun a b ↦ ?_
      simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul]; rfl
    have hEq : p2 ((M.transpose * symplecticJ4 P * M) i j) = p2 ((μ • symplecticJ4 P) i j) :=
      (congrFun (congrFun hL i) j).trans
        ((congrFun (congrFun h2 i) j).trans (congrFun (congrFun hR i) j).symm)
    exact (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _).symm.trans
      (hEq.trans (ArtinLocalAlg.pullbackSnd_hom_left_hom_apply f g hg _))

variable (O) in
/-- Unconditional pullback preservation (giving `(H1)`, `(H2)`, `(H4)`) for
`symplecticFramedDeformationFunctor`. -/
theorem preservesSchlessingerPullbacks_symplecticFramed [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ) :
    PreservesSchlessingerPullbacks (symplecticFramedDeformationFunctor O ρ₀ ν) where
  bijective_pullback {A' A'' A} f g hg := by
    let eGL := contFramedPullbackEquiv (O := O) ρ₀ f g hg
    let eSp : SymplecticFramedLift ρ₀ ν (ArtinLocalAlg.pullback f g hg) ≃
        { p : SymplecticFramedLift ρ₀ ν A' × SymplecticFramedLift ρ₀ ν A'' //
          SymplecticFramedLift.map f p.1 = SymplecticFramedLift.map g p.2 } :=
      { toFun := schlessingerPullbackMap (symplecticFramedDeformationFunctor O ρ₀ ν) f g hg
        invFun := fun p ↦
          let z := eGL.symm ⟨(p.1.1.toContFramedLift, p.1.2.toContFramedLift),
            congrArg SymplecticFramedLift.toContFramedLift p.2⟩
          ⟨z, fun γ ↦ isSymplecticSimilitude4_of_pullback f g hg _ _
            (by
              have hz1 := congrArg
                (fun ρ : ContFramedLift ρ₀ A' ↦ (ρ.hom γ).1)
                (contFramedPullbackEquiv_symm_fst ρ₀ f g hg ⟨(p.1.1.toContFramedLift,
                  p.1.2.toContFramedLift), congrArg SymplecticFramedLift.toContFramedLift p.2⟩)
              have hmap1 : ((ContFramedLift.map (ArtinLocalAlg.pullbackFst f g hg) z).hom γ :
                  Matrix (Fin 4) (Fin 4) A'.obj.left) =
                  (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.toRingHom.mapMatrix
                    (z.hom γ : Matrix (Fin 4) (Fin 4) _) :=
                congrArg Units.val (ContFramedLift.map_hom_apply _ z γ)
              rw [← hmap1, hz1, (ArtinLocalAlg.pullbackFst f g hg).hom.left.hom.commutes]
              exact p.1.1.isSymplectic γ)
            (by
              have hz2 := congrArg
                (fun ρ : ContFramedLift ρ₀ A'' ↦ (ρ.hom γ).1)
                (contFramedPullbackEquiv_symm_snd ρ₀ f g hg ⟨(p.1.1.toContFramedLift,
                  p.1.2.toContFramedLift), congrArg SymplecticFramedLift.toContFramedLift p.2⟩)
              have hmap2 : ((ContFramedLift.map (ArtinLocalAlg.pullbackSnd f g hg) z).hom γ :
                  Matrix (Fin 4) (Fin 4) A''.obj.left) =
                  (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.toRingHom.mapMatrix
                    (z.hom γ : Matrix (Fin 4) (Fin 4) _) :=
                congrArg Units.val (ContFramedLift.map_hom_apply _ z γ)
              rw [← hmap2, hz2, (ArtinLocalAlg.pullbackSnd f g hg).hom.left.hom.commutes]
              exact p.1.2.isSymplectic γ)⟩
        left_inv := fun z ↦ SymplecticFramedLift.ext (eGL.symm_apply_apply z.toContFramedLift)
        right_inv := fun p ↦ Subtype.ext <| Prod.ext
          (SymplecticFramedLift.ext (contFramedPullbackEquiv_symm_fst ρ₀ f g hg _))
          (SymplecticFramedLift.ext (contFramedPullbackEquiv_symm_snd ρ₀ f g hg _)) }
    exact eSp.bijective

/-- **Schlessinger Tangent Presentation of $D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}}$**:
$Z^1_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho})) \simeq_k
t_{D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}}}$. -/
@[expose]
def symplecticFramedTangentEquiv [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k)) :
    let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
    let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
    ContZ1 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀) ≃ₗ[k]
      TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν) := by
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  have hdual_iff : ∀ z : ContZ1 k G (GaloisDeformation.AdjointModule ρ₀.hom),
      (∀ g : G, IsSymplecticSimilitude4
        ((contFramedDualLiftOfCocycle O ρ₀ z).hom g :
          Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.dualNumbers O k).obj.left)
        (algebraMap O (ArtinLocalAlg.dualNumbers O k).obj.left (ν g : O))) ↔
      ∀ g : G, (z.1 g).toMatrix ∈ sp4LieSubmodule k := fun z ↦ by
    refine forall_congr' fun g ↦ ?_
    let toDual : k[ε] →+* (ArtinLocalAlg.dualNumbers O k).obj.left :=
      { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let ofDual : (ArtinLocalAlg.dualNumbers O k).obj.left →+* k[ε] :=
      { toFun := id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    let M_gl : Matrix.GeneralLinearGroup (Fin 4) k := ρ₀.hom g
    let M_inl : Matrix.GeneralLinearGroup (Fin 4) k[ε] :=
      Matrix.GeneralLinearGroup.map (TrivSqZeroExt.inlHom k k) M_gl
    let U : Matrix.GeneralLinearGroup (Fin 4) k[ε] :=
      Matrix.GeneralLinearGroup.oneAddEps (z.1 g).toMatrix
    have hJ : symplecticJ4 k[ε] = (symplecticJ4 k).map TrivSqZeroExt.inl :=
      (map_symplecticJ4 (TrivSqZeroExt.inlHom k k)).symm
    have hMinl : IsSymplecticSimilitude4 (M_inl : Matrix (Fin 4) (Fin 4) k[ε])
        (TrivSqZeroExt.inl (residualSimilitude O k ν g : k)) :=
      isSymplecticSimilitude4_map (TrivSqZeroExt.inlHom k k) (hρ₀ g)
    have hMinv : IsSymplecticSimilitude4 (↑M_inl⁻¹ : Matrix (Fin 4) (Fin 4) k[ε])
        (↑(Units.map (TrivSqZeroExt.inlHom k k).toMonoidHom
          (residualSimilitude O k ν g))⁻¹ : k[ε]) :=
      isSymplecticSimilitude4_inv M_inl _ hMinl
    have hmat_of : ofDual.mapMatrix ((contFramedDualLiftOfCocycle O ρ₀ z).hom g :
          Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.dualNumbers O k).obj.left) =
        (U : Matrix (Fin 4) (Fin 4) k[ε]) * (M_inl : Matrix (Fin 4) (Fin 4) k[ε]) :=
      Matrix.ext fun i j ↦ congrFun (congrFun (congrArg
        (fun X : Matrix.GeneralLinearGroup (Fin 4) k[ε] ↦ (X : Matrix (Fin 4) (Fin 4) k[ε]))
        (contFramedDualLiftOfCocycle_hom_apply O ρ₀ z g)) i) j
    have hmat_to : ((contFramedDualLiftOfCocycle O ρ₀ z).hom g :
          Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.dualNumbers O k).obj.left) =
        toDual.mapMatrix
          ((U : Matrix (Fin 4) (Fin 4) k[ε]) * (M_inl : Matrix (Fin 4) (Fin 4) k[ε])) :=
      Matrix.ext fun i j ↦ congrFun (congrFun (congrArg
        (fun X : Matrix.GeneralLinearGroup (Fin 4) k[ε] ↦ (X : Matrix (Fin 4) (Fin 4) k[ε]))
        (contFramedDualLiftOfCocycle_hom_apply O ρ₀ z g)) i) j
    have hμ_of : ofDual (algebraMap O (ArtinLocalAlg.dualNumbers O k).obj.left (ν g : O)) =
        TrivSqZeroExt.inl (residualSimilitude O k ν g : k) := rfl
    have hμ_to : toDual (TrivSqZeroExt.inl (residualSimilitude O k ν g : k)) =
        algebraMap O (ArtinLocalAlg.dualNumbers O k).obj.left (ν g : O) := rfl
    have hbridge : IsSymplecticSimilitude4
        ((contFramedDualLiftOfCocycle O ρ₀ z).hom g :
          Matrix (Fin 4) (Fin 4) (ArtinLocalAlg.dualNumbers O k).obj.left)
        (algebraMap O (ArtinLocalAlg.dualNumbers O k).obj.left (ν g : O)) ↔
        IsSymplecticSimilitude4
          ((U : Matrix (Fin 4) (Fin 4) k[ε]) * (M_inl : Matrix (Fin 4) (Fin 4) k[ε]))
          (TrivSqZeroExt.inl (residualSimilitude O k ν g : k)) :=
      ⟨fun h ↦ by simpa only [hmat_of, hμ_of] using isSymplecticSimilitude4_map ofDual h,
       fun h ↦ by simpa only [← hmat_to, hμ_to] using isSymplecticSimilitude4_map toDual h⟩
    rw [hbridge]
    change IsSymplecticSimilitude4 ((U : Matrix (Fin 4) (Fin 4) k[ε]) *
        (M_inl : Matrix (Fin 4) (Fin 4) k[ε]))
      (TrivSqZeroExt.inl (residualSimilitude O k ν g : k)) ↔
      (z.1 g).toMatrix.transpose * symplecticJ4 k + symplecticJ4 k * (z.1 g).toMatrix = 0
    rw [← Matrix.GeneralLinearGroup.transpose_oneAddEps_mul_inl_mul_eq_iff (symplecticJ4 k)
      (z.1 g).toMatrix]
    constructor
    · intro h
      have hmul := isSymplecticSimilitude4_mul h hMinv
      have h1 : (TrivSqZeroExt.inl (residualSimilitude O k ν g : k) : k[ε]) *
          (↑(Units.map (TrivSqZeroExt.inlHom k k).toMonoidHom
            (residualSimilitude O k ν g))⁻¹ : k[ε]) = 1 :=
        Units.mul_inv (Units.map (TrivSqZeroExt.inlHom k k).toMonoidHom
          (residualSimilitude O k ν g))
      have hUM : (U : Matrix (Fin 4) (Fin 4) k[ε]) * (M_inl : Matrix (Fin 4) (Fin 4) k[ε]) *
          (↑M_inl⁻¹ : Matrix (Fin 4) (Fin 4) k[ε]) = (U : Matrix (Fin 4) (Fin 4) k[ε]) := by
        rw [Matrix.mul_assoc, show (M_inl : Matrix (Fin 4) (Fin 4) k[ε]) *
          (↑M_inl⁻¹ : Matrix (Fin 4) (Fin 4) k[ε]) = 1 from Units.mul_inv M_inl, Matrix.mul_one]
      rw [hUM, h1] at hmul
      change (U : Matrix (Fin 4) (Fin 4) k[ε]).transpose * symplecticJ4 k[ε] *
          (U : Matrix (Fin 4) (Fin 4) k[ε]) = (1 : k[ε]) • symplecticJ4 k[ε] at hmul
      rw [one_smul, hJ] at hmul
      exact hmul
    · intro h
      have hU : IsSymplecticSimilitude4 (U : Matrix (Fin 4) (Fin 4) k[ε]) 1 := by
        change (U : Matrix (Fin 4) (Fin 4) k[ε]).transpose * symplecticJ4 k[ε] *
          (U : Matrix (Fin 4) (Fin 4) k[ε]) = (1 : k[ε]) • symplecticJ4 k[ε]
        rw [one_smul, hJ]; exact h
      simpa only [one_mul] using isSymplecticSimilitude4_mul hU hMinl
  let ιZ := contZ1Map (G := G) (sp4AdjointIncl ρ₀.hom (residualSimilitude O k ν) hρ₀)
    (sp4AdjointIncl_smul (hρ₀ := hρ₀))
  let tanIncl := TangentSpace.mapLinear (symplecticToGL4FramedNatTrans O ρ₀ ν)
  have htanInj : Function.Injective tanIncl := fun _ _ h ↦
    TangentSpace.ext (SymplecticFramedLift.ext (congrArg TangentSpace.val h))
  let toFun : ContZ1 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀) →
      TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν) := fun z ↦
    ⟨⟨contFramedDualLiftOfCocycle O ρ₀ (ιZ z), (hdual_iff (ιZ z)).mpr fun g ↦ (z.1 g).mem⟩⟩
  have hcomm : ∀ z, tanIncl (toFun z) = contFramedTangentLinearEquiv O ρ₀ (ιZ z) := fun _ ↦ rfl
  let invFun : TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν) →
      ContZ1 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀) := fun v ↦
    let z := (contFramedTangentLinearEquiv O ρ₀).symm (tanIncl v)
    have hmem : ∀ g, (z.1 g).toMatrix ∈ sp4LieSubmodule k := by
      have hz_eq : contFramedDualLiftOfCocycle O ρ₀ z = v.val.toContFramedLift :=
        congrArg TangentSpace.val ((contFramedTangentLinearEquiv O ρ₀).apply_symm_apply (tanIncl v))
      exact (hdual_iff z).mp (fun g ↦ hz_eq.symm ▸ v.val.isSymplectic g)
    ⟨fun g ↦ ⟨z.1 g, hmem g⟩,
      (IsLocallyConstant.iff_exists_open _).mpr fun g ↦ by
        obtain ⟨U, hU, hgU, hconst⟩ := z.2.1.exists_open g
        exact ⟨U, hU, hgU, fun g' hg' ↦ Sp4AdjointModule.ext (hconst g' hg')⟩,
      fun g h ↦ Sp4AdjointModule.ext (z.2.2 g h)⟩
  exact
    { toFun := toFun, invFun := invFun
      map_add' := fun z₁ z₂ ↦ htanInj <| by
        rw [map_add, hcomm, hcomm, hcomm, map_add, map_add]
      map_smul' := fun c z ↦ htanInj <| by
        rw [RingHom.id_apply, map_smul, hcomm, hcomm, map_smul, map_smul]
      left_inv := fun z ↦ Subtype.ext <| funext fun g ↦ Sp4AdjointModule.ext <| by
        have h : (contFramedTangentLinearEquiv O ρ₀).symm (tanIncl (toFun z)) = ιZ z := by
          rw [hcomm, LinearEquiv.symm_apply_apply]
        exact congrFun (congrArg Subtype.val h) g
      right_inv := fun v ↦ htanInj <| by
        rw [hcomm, show ιZ (invFun v) = (contFramedTangentLinearEquiv O ρ₀).symm (tanIncl v) from
          Subtype.ext <| funext fun _ ↦ rfl, LinearEquiv.apply_symm_apply] }

/-- Schlessinger `(H3)` for `symplecticFramedDeformationFunctor` under Mazur's $\Phi_p$. -/
theorem hasSchlessingerH3_symplecticFramed [Finite k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [IsTopologicalGroup G] (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
    let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
    HasSchlessingerH3 (symplecticFramedDeformationFunctor O ρ₀ ν) := by
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  have _ := moduleFinite_contZ1_sp4 p ρ₀ (residualSimilitude O k ν) hρ₀ hPhi
  exact ⟨Module.Finite.equiv (symplecticFramedTangentEquiv ρ₀ ν hρ₀)⟩

variable (O) in
/-- **Universal Fixed-Similitude Framed $\mathrm{GSp}_4$-Deformation Ring**
$R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho}) \in \widehat{\mathcal{C}}_{\mathcal{O}}$. -/
@[expose]
def symplecticFramedDeformationRing [IsNoetherianRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsResidueAlgebra O k] [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) : CNLAlg O k :=
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  schlessingerHullCNLAlg (symplecticFramedDeformationFunctor O ρ₀ ν)

variable (O) in
/-- **Universal Fixed-Similitude Framed Pro-Representing Isomorphism**
$h_{R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})} \cong
D^{\square, \mathrm{GSp}_4, \nu}_{\bar{\rho}}$. -/
@[expose]
def symplecticFramedDeformationIso [IsNoetherianRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsResidueAlgebra O k] [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    proRepFunctor (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi) ≅
      symplecticFramedDeformationFunctor O ρ₀ ν :=
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  schlessingerHullNatIso (symplecticFramedDeformationFunctor O ρ₀ ν)

/-- Reduced $\mathcal{O}$-cotangent dimension of `symplecticFramedDeformationRing` equals
$\dim_k Z^1_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho}))$. -/
@[simp]
theorem finrank_reducedCotangent_symplecticFramedDeformationRing [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [IsResidueAlgebra O k] [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    Module.finrank k (ReducedCotangent O (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)) =
      symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ := by
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  exact (finrank_reducedCotangent_schlessingerHullCNLAlg _).trans
    (symplecticFramedTangentEquiv ρ₀ ν hρ₀).symm.finrank_eq

end FramedSymplecticDeformation

section MazurFramedQuotient

/-- Canonical closed-immersion quotient morphism
$R^{\square, \mathrm{GL}_4}(\bar{\rho}) \to R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})$. -/
@[expose]
def mazurToSymplecticFramedCNLHom (O : Type) {k G : Type} [CommRing O] [IsNoetherianRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [Field k] [Finite k] [Algebra O k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [IsResidueAlgebra O k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G) :
    CNLHom (mazurUniversalFramedRing O p ρ₀ hPhi)
      (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi) :=
  cnlHomOfNatTrans ((symplecticFramedDeformationIso O p ρ₀ ν hρ₀ hPhi).hom ≫
    symplecticToGL4FramedNatTrans O ρ₀ ν ≫ (mazurUniversalFramedIso O p ρ₀ hPhi).inv)

end MazurFramedQuotient

/-! ### 2. Cayley--Hensel Lifting, Obstruction Theory, Presentations, and Krull Bounds -/

section SymplecticObstructionTheory

variable {O k : Type u} [CommRing O] [Field k] [Algebra O k] {G : Type u} [Group G]
  [TopologicalSpace G]

private theorem ker_matrix_mul_J4_mul_eq_zero {A' A : ArtinLocalAlg O k} (p : A' ⟶ A)
    [hp : ArtinLocalAlg.IsAnnihilatedHom p] (W : Matrix (Fin 4) (Fin 4) A'.obj.left)
    (hW : ∀ i j, W i j ∈ RingHom.ker p.hom.left.hom) :
    W.transpose * symplecticJ4 A'.obj.left * W = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun r _ ↦ Ideal.mem_bot.mp <| hp.maximalIdeal_mul_ker ▸
    Ideal.mul_mem_mul (ArtinLocalAlg.ker_hom_le_maximalIdeal p
      (Ideal.mul_mem_right _ _ (hW r i))) (hW l j)

/-- **Cayley--Hensel Symplectic Small-Extension Lifting**: along any annihilated extension
`p : A' ⟶ A` with `2 ≠ 0` in `k`, any `M ∈ GL_4(A)` with $M^{\mathsf{T}} J_4 M = p(\mu') J_4$
lifts to `M'' ∈ GL_4(A')` with exact similitude $\mu'$. -/
theorem exists_symplecticLift_of_annihilated (h2 : (2 : k) ≠ 0) {A' A : ArtinLocalAlg O k}
    (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (M : Matrix.GeneralLinearGroup (Fin 4) A.obj.left) (μ' : A'.obj.left)
    (hM : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) A.obj.left) (p.hom.left.hom μ')) :
    ∃ M'' : Matrix.GeneralLinearGroup (Fin 4) A'.obj.left,
      Matrix.GeneralLinearGroup.map p.hom.left.hom.toRingHom M'' = M ∧
      IsSymplecticSimilitude4 (M'' : Matrix (Fin 4) (Fin 4) A'.obj.left) μ' := by
  obtain ⟨M', hM'⟩ := generalLinearGroup_map_surjective p M
  have h2u : IsUnit (2 : A'.obj.left) :=
    (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A')).mpr (by rw [map_ofNat]; exact h2)
  let inv2 : A'.obj.left := ((h2u.unit⁻¹ : (A'.obj.left)ˣ) : A'.obj.left)
  have h2_inv2 : (2 : A'.obj.left) * inv2 = 1 := h2u.mul_val_inv
  let E : Matrix (Fin 4) (Fin 4) A'.obj.left :=
    M'.1.transpose * symplecticJ4 A'.obj.left * M'.1 - μ' • symplecticJ4 A'.obj.left
  have hE_ker : ∀ i j : Fin 4, E i j ∈ RingHom.ker p.hom.left.hom := fun i j ↦ by
    rw [RingHom.mem_ker]
    have hmap : p.hom.left.hom.toRingHom.mapMatrix E = 0 := by
      dsimp only [E]
      rw [map_sub, map_mul, map_mul, map_symplecticJ4]
      have htr : p.hom.left.hom.toRingHom.mapMatrix M'.1.transpose =
          (p.hom.left.hom.toRingHom.mapMatrix M'.1).transpose := by
        ext a b; simp [RingHom.mapMatrix_apply]
      have hM'val : p.hom.left.hom.toRingHom.mapMatrix M'.1 = M.1 :=
        congrArg (fun X : Matrix.GeneralLinearGroup (Fin 4) A.obj.left ↦
          (X : Matrix (Fin 4) (Fin 4) A.obj.left)) hM'
      have hsm : p.hom.left.hom.toRingHom.mapMatrix (μ' • symplecticJ4 A'.obj.left) =
          p.hom.left.hom μ' • symplecticJ4 A.obj.left := by
        rw [← map_symplecticJ4 p.hom.left.hom.toRingHom]
        ext a b; simp [RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [htr, hM'val, hsm, hM, sub_self]
    exact congrFun (congrFun hmap i) j
  have hE_skew : E.transpose = -E := by
    dsimp only [E]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, symplecticJ4_transpose, Matrix.transpose_smul,
      symplecticJ4_transpose, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]; abel
  let Δ : Matrix (Fin 4) (Fin 4) A'.obj.left :=
    inv2 • (symplecticJ4 A'.obj.left * (↑M'⁻¹ : Matrix (Fin 4) (Fin 4) A'.obj.left).transpose * E)
  have hΔ_ker : ∀ i j : Fin 4, Δ i j ∈ RingHom.ker p.hom.left.hom := fun i j ↦
    Ideal.mul_mem_left _ inv2 <| by
      rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun l _ ↦ Ideal.mul_mem_left _ _ (hE_ker l j)
  have hΔJΔ : Δ.transpose * symplecticJ4 A'.obj.left * Δ = 0 :=
    ker_matrix_mul_J4_mul_eq_zero p Δ hΔ_ker
  have hM'JΔ : M'.1.transpose * symplecticJ4 A'.obj.left * Δ = -(inv2 • E) := by
    dsimp only [Δ]
    have hMt : M'.1.transpose * (↑M'⁻¹ : Matrix (Fin 4) (Fin 4) A'.obj.left).transpose = 1 := by
      rw [← Matrix.transpose_mul, show (↑M'⁻¹ : Matrix (Fin 4) (Fin 4) A'.obj.left) * M'.1 = 1 from
        Units.inv_mul M', Matrix.transpose_one]
    calc _ = inv2 • (M'.1.transpose * (symplecticJ4 A'.obj.left * symplecticJ4 A'.obj.left) *
              (↑M'⁻¹ : Matrix (Fin 4) (Fin 4) A'.obj.left).transpose * E) := by
              simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = -(inv2 • ((M'.1.transpose *
              (↑M'⁻¹ : Matrix (Fin 4) (Fin 4) A'.obj.left).transpose) * E)) := by
            rw [symplecticJ4_mul_self, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul,
              Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
      _ = -(inv2 • E) := by rw [hMt, Matrix.one_mul]
  have hΔJM' : Δ.transpose * symplecticJ4 A'.obj.left * M'.1 = -(inv2 • E) := by
    have h := congrArg Matrix.transpose hM'JΔ
    have hR : (-(inv2 • E)).transpose = inv2 • E := by
      rw [Matrix.transpose_neg, Matrix.transpose_smul, hE_skew, smul_neg, neg_neg]
    rw [hR, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      symplecticJ4_transpose, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc] at h
    exact neg_eq_iff_eq_neg.mp h
  let M''_mat : Matrix (Fin 4) (Fin 4) A'.obj.left := M'.1 + Δ
  have hmap_M'' : p.hom.left.hom.toRingHom.mapMatrix M''_mat = M.1 := by
    ext i j; change p.hom.left.hom (M'.1 i j + Δ i j) = M.1 i j
    rw [map_add, RingHom.mem_ker.mp (hΔ_ker i j), add_zero]
    exact congrFun (congrFun (congrArg
      (fun X : Matrix.GeneralLinearGroup (Fin 4) A.obj.left ↦
        (X : Matrix (Fin 4) (Fin 4) A.obj.left)) hM') i) j
  have hdet_unit : IsUnit M''_mat.det := by
    refine (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A')).mpr ?_
    rw [← ArtinLocalAlg.augmentation_hom_apply p M''_mat.det,
      show p.hom.left.hom M''_mat.det = M.1.det by
        change p.hom.left.hom.toRingHom M''_mat.det = M.1.det; rw [RingHom.map_det, hmap_M'']]
    exact (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A)).mp
      ((Matrix.isUnit_iff_isUnit_det M.1).mp M.isUnit)
  refine ⟨Matrix.GeneralLinearGroup.mk'' M''_mat hdet_unit, Units.ext hmap_M'', ?_⟩
  change M''_mat.transpose * symplecticJ4 A'.obj.left * M''_mat = μ' • symplecticJ4 A'.obj.left
  dsimp only [M''_mat]
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    hM'JΔ, hΔJM', hΔJΔ]
  have htwo : inv2 • E + inv2 • E = E := by rw [← add_smul, ← two_mul, h2_inv2, one_smul]
  have hE_def : M'.1.transpose * symplecticJ4 A'.obj.left * M'.1 =
      μ' • symplecticJ4 A'.obj.left + E := eq_add_of_sub_eq' rfl
  calc _ = μ' • symplecticJ4 A'.obj.left + E - (inv2 • E + inv2 • E) := by rw [hE_def]; abel
    _ = μ' • symplecticJ4 A'.obj.left := by rw [htwo, add_sub_cancel_right]

private theorem annihilatedTensorMatrix_sp4_lie {ρ₀ : ContinuousResidualRep G (Fin 4) k}
    {ν₀ : G →* kˣ}
    {hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)}
    {A' A : ArtinLocalAlg O k} (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : Sp4AdjointModule ρ₀.hom ν₀ hρ₀ ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    let W := annihilatedTensorMatrix p
      (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀) w)
    W.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W = 0 := by
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    have hL_k := mul_symplecticJ4_apply x.val.toMatrix.transpose
    have hR_k := symplecticJ4_mul_apply x.val.toMatrix
    let W := annihilatedTensorMatrix p
      (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀)
        (x ⊗ₜ[k] y))
    have hW : ∀ a b, W a b = (x.val.toMatrix a b • y).val := fun a b ↦ by
      simp [W, annihilatedTensorMatrix_apply, LinearMap.rTensor_tmul, sp4AdjointIncl_apply]
    have hL_A := mul_symplecticJ4_apply W.transpose
    have hR_A := symplecticJ4_mul_apply W
    have hadd_v : ∀ z₁ z₂ : ArtinLocalAlg.AnnihilatedKer p, (z₁ + z₂).val = z₁.val + z₂.val :=
      fun _ _ ↦ rfl
    have hneg_v : ∀ z : ArtinLocalAlg.AnnihilatedKer p, (-z).val = -z.val := fun _ ↦ rfl
    ext i j
    change (W.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W) i j = 0
    have hij := congrFun (congrFun x.mem i) j
    have hsm : (((x.val.toMatrix.transpose * symplecticJ4 k +
        symplecticJ4 k * x.val.toMatrix) i j) • y).val = 0 := by
      rw [hij, Matrix.zero_apply, zero_smul]; rfl
    refine Eq.trans ?_ hsm
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.add_apply, Matrix.transpose_apply, hL_A.1, hL_A.2.1, hL_A.2.2.1, hL_A.2.2.2,
        hR_A.1, hR_A.2.1, hR_A.2.2.1, hR_A.2.2.2, hL_k.1, hL_k.2.1, hL_k.2.2.1, hL_k.2.2.2,
        hR_k.1, hR_k.2.1, hR_k.2.2.1, hR_k.2.2.2, hW, add_smul, neg_smul, hadd_v, hneg_v]
  | add w₁ w₂ ih₁ ih₂ =>
    have hadd : ∀ u v : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p,
        annihilatedTensorMatrix p (u + v) =
          annihilatedTensorMatrix p u + annihilatedTensorMatrix p v :=
      fun _ _ ↦ Matrix.ext fun _ _ ↦ by simp
    let W₁ := annihilatedTensorMatrix p
      (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀) w₁)
    let W₂ := annihilatedTensorMatrix p
      (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀) w₂)
    change (annihilatedTensorMatrix p
        (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀)
          (w₁ + w₂))).transpose * symplecticJ4 A'.obj.left +
      symplecticJ4 A'.obj.left * annihilatedTensorMatrix p
        (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀)
          (w₁ + w₂)) = 0
    rw [map_add, hadd, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc _ = (W₁.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W₁) +
             (W₂.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W₂) := by abel
      _ = 0 := by rw [ih₁, ih₂, add_zero]

private theorem isSymplecticSimilitude4_oneAddAdjointTensor_sp4
    {ρ₀ : ContinuousResidualRep G (Fin 4) k} {ν₀ : G →* kˣ}
    {hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)}
    {A' A : ArtinLocalAlg O k} (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : Sp4AdjointModule ρ₀.hom ν₀ hρ₀ ⊗[k] ArtinLocalAlg.AnnihilatedKer p) :
    IsSymplecticSimilitude4
      ((oneAddAdjointTensor p (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p)
          (sp4AdjointIncl ρ₀.hom ν₀ hρ₀) w) :
        Matrix.GeneralLinearGroup (Fin 4) A'.obj.left) : Matrix (Fin 4) (Fin 4) A'.obj.left)
      (1 : A'.obj.left) := by
  let W := annihilatedTensorMatrix p
    (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) (sp4AdjointIncl ρ₀.hom ν₀ hρ₀) w)
  have hWJ : W.transpose * symplecticJ4 A'.obj.left * W = 0 :=
    ker_matrix_mul_J4_mul_eq_zero p W fun i j ↦
      (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) _ i j).property
  change (1 + W).transpose * symplecticJ4 A'.obj.left * (1 + W) = (1 : A'.obj.left) •
    symplecticJ4 A'.obj.left
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, one_smul, hWJ, add_zero]
  have hlie := annihilatedTensorMatrix_sp4_lie (hρ₀ := hρ₀) p w
  calc _ = symplecticJ4 A'.obj.left +
            (W.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W) := by abel
    _ = symplecticJ4 A'.obj.left := by rw [hlie, add_zero]

private theorem exists_symplecticNormalizedSection [IsLocalRing O] [IsResidueAlgebra O k]
    [IsTopologicalGroup G] (h2 : (2 : k) ≠ 0) {ρ₀ : ContinuousResidualRep G (Fin 4) k}
    {ν : G →* Oˣ} (hν_cont : IsAdicContinuousSimilitude ν)
    {A' A : ArtinLocalAlg O k} (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (ρ : SymplecticFramedLift ρ₀ ν A) :
    ∃ s : G → Matrix.GeneralLinearGroup (Fin 4) A'.obj.left,
      IsContNormalizedGLSection p ρ.toContFramedLift s ∧
      ∀ g : G, IsSymplecticSimilitude4 (s g : Matrix (Fin 4) (Fin 4) A'.obj.left)
        (algebraMap O A'.obj.left (ν g : O)) := by
  classical
  have hν_lc : IsLocallyConstant (fun g : G ↦ algebraMap O A'.obj.left (ν g : O)) := by
    obtain ⟨N, hN⟩ := MazurDeformation.exists_maximalIdeal_pow_eq_bot A'
    refine (IsLocallyConstant.iff_exists_open _).mpr fun g₀ ↦ ?_
    refine ⟨(fun g ↦ g₀⁻¹ * g) ⁻¹' {g : G | (ν g : O) - 1 ∈ maximalIdeal O ^ N},
      (hν_cont N).preimage (continuous_const.mul continuous_id), by simp [zero_mem], fun g hg ↦ ?_⟩
    have hle : Ideal.map (algebraMap O A'.obj.left) (maximalIdeal O) ≤
        maximalIdeal A'.obj.left :=
      Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
        rw [Ideal.mem_comap, ← ArtinLocalAlg.augmentation_eq_zero_iff, A'.augmentation.commutes]
        rwa [← IsResidueAlgebra.ker_eq (O := O) (k := k)] at ha
    have hpow := Ideal.pow_right_mono hle N
    rw [← Ideal.map_pow] at hpow
    have hmem := hpow (Ideal.mem_map_of_mem _ hg)
    rw [hN, Ideal.mem_bot, map_sub, map_one, sub_eq_zero] at hmem
    have hmul : algebraMap O A'.obj.left (ν g : O) =
        algebraMap O A'.obj.left (ν g₀ : O) * algebraMap O A'.obj.left (ν (g₀⁻¹ * g) : O) := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    rw [hmul, hmem, mul_one]
  let pick : Matrix.GeneralLinearGroup (Fin 4) A.obj.left → A'.obj.left →
      Matrix.GeneralLinearGroup (Fin 4) A'.obj.left := fun M μ' ↦
    if h : M = 1 ∧ μ' = 1 then 1
    else if hS : IsSymplecticSimilitude4 (M : Matrix (Fin 4) (Fin 4) A.obj.left) (p.hom.left.hom μ')
      then (exists_symplecticLift_of_annihilated h2 p M μ' hS).choose else 1
  let s := fun g ↦ pick (ρ.toContFramedLift.hom g) (algebraMap O A'.obj.left (ν g : O))
  have hs_props : ∀ g : G,
      Matrix.GeneralLinearGroup.map p.hom.left.hom.toRingHom (s g) = ρ.toContFramedLift.hom g ∧
      IsSymplecticSimilitude4 (s g : Matrix (Fin 4) (Fin 4) A'.obj.left)
        (algebraMap O A'.obj.left (ν g : O)) := fun g ↦ by
    dsimp only [s, pick]
    by_cases h1 : ρ.toContFramedLift.hom g = 1 ∧ algebraMap O A'.obj.left (ν g : O) = 1
    · rw [dite_eq_left h1, map_one, h1.1, h1.2]; exact ⟨rfl, isSymplecticSimilitude4_one _⟩
    · have hS : IsSymplecticSimilitude4 (ρ.toContFramedLift.hom g : Matrix (Fin 4) (Fin 4) _)
          (p.hom.left.hom (algebraMap O A'.obj.left (ν g : O))) := by
        rw [p.hom.left.hom.commutes]; exact ρ.isSymplectic g
      rw [dite_eq_right h1, dite_eq_left hS]
      exact (exists_symplecticLift_of_annihilated h2 p _ _ hS).choose_spec
  have hs_lc : IsLocallyConstant s := by
    have hρ_lc := (isLocallyConstant_monoidHom_iff_isOpen_ker _).mpr ρ.toContFramedLift.isOpen_ker
    refine (IsLocallyConstant.iff_exists_open _).mpr fun g₀ ↦ ?_
    obtain ⟨U, hU, hgU, hUeq⟩ := hρ_lc.exists_open g₀
    obtain ⟨V, hV, hgV, hVeq⟩ := hν_lc.exists_open g₀
    exact ⟨U ∩ V, hU.inter hV, ⟨hgU, hgV⟩, fun g ⟨hg1, hg2⟩ ↦ by
      dsimp only [s]; rw [hUeq g hg1, hVeq g hg2]⟩
  exact ⟨s, ⟨by dsimp only [s, pick]; simp [map_one], fun g ↦ (hs_props g).1, hs_lc⟩,
    fun g ↦ (hs_props g).2⟩

private theorem sp4Proj_fixes_symp_kernel_elem (h2 : (2 : k) ≠ 0)
    {ρ₀ : ContinuousResidualRep G (Fin 4) k} {ν₀ : G →* kˣ}
    {hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k) (ν₀ g : k)}
    {A' A : ArtinLocalAlg O k} (p : A' ⟶ A) [ArtinLocalAlg.IsAnnihilatedHom p]
    (w : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p)
    (hsym : IsSymplecticSimilitude4
      ((oneAddAdjointTensor p w : Matrix.GeneralLinearGroup (Fin 4) A'.obj.left) :
        Matrix (Fin 4) (Fin 4) A'.obj.left) (1 : A'.obj.left)) :
    LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p)
        ((sp4AdjointIncl ρ₀.hom ν₀ hρ₀).comp (sp4AdjointProj ρ₀.hom ν₀ hρ₀)) w = w := by
  let W := annihilatedTensorMatrix p w
  have hWJ : W.transpose * symplecticJ4 A'.obj.left * W = 0 :=
    ker_matrix_mul_J4_mul_eq_zero p W fun i j ↦
      (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p) w i j).property
  have hlie : W.transpose * symplecticJ4 A'.obj.left + symplecticJ4 A'.obj.left * W = 0 := by
    have h1 : (1 + W).transpose * symplecticJ4 A'.obj.left * (1 + W) =
        symplecticJ4 A'.obj.left := by
      change (1 + W).transpose * symplecticJ4 A'.obj.left * (1 + W) =
        (1 : A'.obj.left) • symplecticJ4 A'.obj.left at hsym
      rwa [one_smul] at hsym
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hWJ, add_zero] at h1
    calc _ = (symplecticJ4 A'.obj.left + W.transpose * symplecticJ4 A'.obj.left +
              symplecticJ4 A'.obj.left * W) - symplecticJ4 A'.obj.left := by abel
      _ = 0 := by rw [h1, sub_self]
  have hcht : symplecticJ4 A'.obj.left * W.transpose * symplecticJ4 A'.obj.left = W := by
    have hmul := congrArg (fun M ↦ symplecticJ4 A'.obj.left * M) hlie
    rw [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc (symplecticJ4 A'.obj.left)
      (symplecticJ4 A'.obj.left), symplecticJ4_mul_self, Matrix.neg_mul, Matrix.one_mul,
      ← Matrix.mul_assoc] at hmul
    exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hmul)
  have h2u : IsUnit (2 : A'.obj.left) :=
    (ArtinLocalAlg.isUnit_iff_augmentation_ne_zero (A := A')).mpr (by rw [map_ofNat]; exact h2)
  have hproj_eq : ∀ u : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k] ArtinLocalAlg.AnnihilatedKer p,
      (2 : A'.obj.left) • annihilatedTensorMatrix p (LinearMap.rTensor
        (ArtinLocalAlg.AnnihilatedKer p)
        ((sp4AdjointIncl ρ₀.hom ν₀ hρ₀).comp (sp4AdjointProj ρ₀.hom ν₀ hρ₀)) u) =
      annihilatedTensorMatrix p u +
        symplecticJ4 A'.obj.left * (annihilatedTensorMatrix p u).transpose *
          symplecticJ4 A'.obj.left := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul x y =>
      let M : Matrix (Fin 4) (Fin 4) k := x.toMatrix
      have hU : ∀ a b, annihilatedTensorMatrix p (x ⊗ₜ[k] y) a b = (M a b • y).val := fun a b ↦ by
        simp [annihilatedTensorMatrix_apply, M]
      have hP : ∀ a b, (2 : A'.obj.left) * annihilatedTensorMatrix p (LinearMap.rTensor
          (ArtinLocalAlg.AnnihilatedKer p)
          ((sp4AdjointIncl ρ₀.hom ν₀ hρ₀).comp (sp4AdjointProj ρ₀.hom ν₀ hρ₀))
          (x ⊗ₜ[k] y)) a b = ((M a b + (symplecticJ4 k * M.transpose * symplecticJ4 k) a b) •
            y).val := fun a b ↦ by
        have hstep : ∀ c : k, (2 : A'.obj.left) * (((2 : k)⁻¹ * c) • y).val = (c • y).val :=
          fun c ↦ by
            have h1 : (2 : A'.obj.left) * (((2 : k)⁻¹ * c) • y).val =
                ((2 : k) • (((2 : k)⁻¹ * c) • y)).val := by
              rw [two_smul, two_mul]; rfl
            rw [h1, smul_smul, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
        simpa only [LinearMap.rTensor_tmul, LinearMap.comp_apply, sp4AdjointIncl_apply,
          sp4AdjointProj_apply_toMatrix, annihilatedTensorMatrix_apply,
          adjointTensorEquivMatrix_tmul_apply, Matrix.smul_apply, Matrix.add_apply,
          smul_eq_mul, M] using
            hstep (M a b + (symplecticJ4 k * M.transpose * symplecticJ4 k) a b)
      have hLk := symplecticJ4_mul_apply M.transpose
      have hRk := mul_symplecticJ4_apply (symplecticJ4 k * M.transpose)
      have hLA := symplecticJ4_mul_apply (annihilatedTensorMatrix p (x ⊗ₜ[k] y)).transpose
      have hRA := mul_symplecticJ4_apply (symplecticJ4 A'.obj.left *
        (annihilatedTensorMatrix p (x ⊗ₜ[k] y)).transpose)
      have hneg_v : ∀ z : ArtinLocalAlg.AnnihilatedKer p, (-z).val = -z.val := fun _ ↦ rfl
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, hP i j, Matrix.add_apply, hU i j, add_smul]
      change (M i j • y).val + (((symplecticJ4 k * M.transpose * symplecticJ4 k) i j) • y).val = _
      congr 1
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
          Matrix.transpose_apply, hRk.1, hRk.2.1, hRk.2.2.1, hRk.2.2.2,
          hLk.1, hLk.2.1, hLk.2.2.1, hLk.2.2.2, hRA.1, hRA.2.1, hRA.2.2.1, hRA.2.2.2,
          hLA.1, hLA.2.1, hLA.2.2.1, hLA.2.2.2, hU, neg_smul, hneg_v, neg_neg]
    | add u₁ u₂ ih₁ ih₂ =>
      have hadd : ∀ a b : GaloisDeformation.AdjointModule ρ₀.hom ⊗[k]
          ArtinLocalAlg.AnnihilatedKer p, annihilatedTensorMatrix p (a + b) =
          annihilatedTensorMatrix p a + annihilatedTensorMatrix p b :=
        fun _ _ ↦ Matrix.ext fun _ _ ↦ by simp
      simp only [map_add, hadd, smul_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
        ih₁, ih₂]
      abel
  have h2W : (2 : A'.obj.left) • annihilatedTensorMatrix p (LinearMap.rTensor
      (ArtinLocalAlg.AnnihilatedKer p)
      ((sp4AdjointIncl ρ₀.hom ν₀ hρ₀).comp (sp4AdjointProj ρ₀.hom ν₀ hρ₀)) w) =
      (2 : A'.obj.left) • W := by
    rw [hproj_eq w, hcht, two_smul]
  have hmat_eq : annihilatedTensorMatrix p (LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p)
      ((sp4AdjointIncl ρ₀.hom ν₀ hρ₀).comp (sp4AdjointProj ρ₀.hom ν₀ hρ₀)) w) = W := by
    have hmul := congrArg (fun M ↦ ((h2u.unit⁻¹ : (A'.obj.left)ˣ) : A'.obj.left) • M) h2W
    rwa [smul_smul, smul_smul, h2u.val_inv_mul, one_smul, one_smul] at hmul
  apply (adjointTensorEquivMatrix ρ₀.hom (ArtinLocalAlg.AnnihilatedKer p)).injective
  ext i j : 2
  exact congrFun (congrFun hmat_eq i) j

/-- **Complete Symplectic Fantechi--Manetti Obstruction Theory** on
`symplecticFramedDeformationFunctor` valued in
$H^2_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho}))$. -/
@[expose]
def symplecticFramedObstructionTheory [IsTopologicalGroup G]
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k)) :
    let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
    ObstructionTheory (symplecticFramedDeformationFunctor O ρ₀ ν)
      (ContH2 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀)) := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  let _ := isDiscreteContGModule_adjointModule_of_isOpen_ker ρ₀.isOpen_ker
  let P_H2 := contH2Map (G := G) (sp4AdjointProj ρ₀.hom (residualSimilitude O k ν) hρ₀)
    (sp4AdjointProj_smul (hρ₀ := hρ₀))
  exact
    { ob := fun p _ ρ ↦
        LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer p) P_H2
          (contFramedObstruction p ρ.toContFramedLift)
      naturality := fun p q _ _ φ' φ hcomm ρ ↦ by
        change LinearMap.rTensor (ArtinLocalAlg.AnnihilatedKer q) P_H2
            (contFramedObstruction q (ContFramedLift.map φ ρ.toContFramedLift)) = _
        rw [contFramedObstruction_naturality p q φ' φ hcomm ρ.toContFramedLift]
        induction contFramedObstruction p ρ.toContFramedLift using TensorProduct.inductionOn with
        | tmul a b => rfl
        | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
      ob_map_eq_zero := fun p _ ρ' ↦ by
        change LinearMap.rTensor _ P_H2
          (contFramedObstruction p (ContFramedLift.map p ρ'.toContFramedLift)) = 0
        rw [contFramedObstruction_map_eq_zero, map_zero] }

/-- **Completeness of `symplecticFramedObstructionTheory`**: vanishing of the
$H^2_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho}))$ obstruction guarantees a fixed-similitude
symplectic lift across every annihilated extension. -/
theorem isComplete_symplecticFramedObstructionTheory [IsLocalRing O] [IsResidueAlgebra O k]
    [IsTopologicalGroup G] (h2 : (2 : k) ≠ 0)
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hν_cont : IsAdicContinuousSimilitude ν) :
    let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
    (symplecticFramedObstructionTheory ρ₀ ν hρ₀).IsComplete := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  let _ := isDiscreteContGModule_adjointModule_of_isOpen_ker ρ₀.isOpen_ker
  dsimp only
  intro A' A p _ ρ
  refine ⟨fun hob ↦ ?_, (symplecticFramedObstructionTheory ρ₀ ν hρ₀).ob_eq_zero_of_exists_map_eq p⟩
  obtain ⟨s, hs, hs_symp⟩ := exists_symplecticNormalizedSection h2 hν_cont p ρ
  let I := ArtinLocalAlg.AnnihilatedKer p
  let M_sp4 := Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀
  let M_ad := GaloisDeformation.AdjointModule ρ₀.hom
  let ι := sp4AdjointIncl ρ₀.hom (residualSimilitude O k ν) hρ₀
  let P := sp4AdjointProj ρ₀.hom (residualSimilitude O k ν) hρ₀
  have hP_smul : ∀ (g : G) (x : M_ad), P (g • x) = g • P x := sp4AdjointProj_smul (hρ₀ := hρ₀)
  have hι_smul : ∀ (g : G) (x : M_sp4), ι (g • x) = g • ι x := sp4AdjointIncl_smul (hρ₀ := hρ₀)
  have hrT_P : ∀ (g : G) (x : M_ad ⊗[k] I),
      LinearMap.rTensor I P (g • x) = g • LinearMap.rTensor I P x := fun g x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact congrArg (· ⊗ₜ[k] b) (hP_smul g a)
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hrT_ι : ∀ (g : G) (x : M_sp4 ⊗[k] I),
      LinearMap.rTensor I ι (g • x) = g • LinearMap.rTensor I ι x := fun g x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => exact congrArg (· ⊗ₜ[k] b) (hι_smul g a)
    | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  have hcomm_P : LinearMap.rTensor I (contH2Map P hP_smul) ∘ₗ
      (contH2TensorEquiv k G M_ad I).toLinearMap =
      (contH2TensorEquiv k G M_sp4 I).toLinearMap ∘ₗ
        contH2Map (LinearMap.rTensor I P) hrT_P := by
    apply LinearMap.ext; intro x
    obtain ⟨y, rfl⟩ := (contH2TensorEquiv k G M_ad I).symm.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    induction y using TensorProduct.inductionOn with
    | tmul h i =>
      obtain ⟨c, rfl⟩ := contH2Mk_surjective k G M_ad h
      rw [LinearMap.rTensor_tmul, contH2Map_mk, contH2TensorEquiv_symm_tmul_mk, contH2Map_mk]
      have hcz : contZ2Map (LinearMap.rTensor I P) hrT_P
          (contZ2Map ((TensorProduct.mk k M_ad I).flip i) (fun _ _ ↦ rfl) c) =
          contZ2Map ((TensorProduct.mk k M_sp4 I).flip i) (fun _ _ ↦ rfl)
            (contZ2Map P hP_smul c) := Subtype.ext <| funext fun _ ↦ rfl
      rw [hcz, contH2TensorEquiv_mk_tmul]
    | add _ _ hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  change LinearMap.rTensor I (contH2Map P hP_smul)
      (contFramedObstruction p ρ.toContFramedLift) = 0 at hob
  rw [contFramedObstruction_eq_of_section p hs] at hob
  have hob_raw := LinearMap.congr_fun hcomm_P
    (contH2Mk k G (M_ad ⊗[k] I) (contSectionCocycle p hs))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hob_raw
  rw [hob_raw, LinearEquiv.map_eq_zero_iff, contH2Map_mk, contH2Mk_eq_zero_iff,
    mem_contTwoCoboundarySubmodule_iff] at hob
  obtain ⟨b, hb_lc, hb_eq⟩ := hob
  have hcs_fixed : ∀ q : G × G,
      LinearMap.rTensor I (ι.comp P) ((contSectionCocycle p hs).1 q) =
        (contSectionCocycle p hs).1 q := fun q ↦ by
    have hdef : oneAddAdjointTensor p ((contSectionCocycle p hs).1 q) =
        s q.1 * s q.2 * (s (q.1 * q.2))⁻¹ := by
      rw [mul_eq_oneAddAdjointTensor_contSectionCocycle p hs q.1 q.2, mul_inv_cancel_right]
    refine sp4Proj_fixes_symp_kernel_elem h2 p _ ?_
    rw [hdef]
    let μ1 : (A'.obj.left)ˣ := Units.map (algebraMap O A'.obj.left).toMonoidHom (ν q.1)
    let μ2 : (A'.obj.left)ˣ := Units.map (algebraMap O A'.obj.left).toMonoidHom (ν q.2)
    let μ12 : (A'.obj.left)ˣ := Units.map (algebraMap O A'.obj.left).toMonoidHom (ν (q.1 * q.2))
    have h12 : μ1 * μ2 * μ12⁻¹ = 1 := by
      dsimp only [μ1, μ2, μ12]; rw [← map_mul, ← map_mul, mul_inv_cancel]
    have hprod := isSymplecticSimilitude4_mul
      (isSymplecticSimilitude4_mul (hs_symp q.1) (hs_symp q.2))
      (isSymplecticSimilitude4_inv (s (q.1 * q.2)) μ12 (hs_symp (q.1 * q.2)))
    have hval1 : algebraMap O A'.obj.left (ν q.1 : O) * algebraMap O A'.obj.left (ν q.2 : O) *
        (↑μ12⁻¹ : A'.obj.left) = 1 := by
      change (μ1 : A'.obj.left) * (μ2 : A'.obj.left) * (↑μ12⁻¹ : A'.obj.left) = 1
      rw [← Units.val_mul, ← Units.val_mul, h12, Units.val_one]
    simpa only [Units.val_mul, hval1] using hprod
  let b_ad : G → M_ad ⊗[k] I := fun g ↦ LinearMap.rTensor I ι (b g)
  have hb_ad_eq : ∀ g h : G, g • b_ad h - b_ad (g * h) + b_ad g =
      (contSectionCocycle p hs).1 (g, h) := fun g h ↦ by
    have h0 := congrArg (LinearMap.rTensor I ι) (hb_eq g h)
    rw [map_add, map_sub, hrT_ι] at h0
    have hcomp : ∀ u : M_ad ⊗[k] I,
        LinearMap.rTensor I ι (LinearMap.rTensor I P u) = LinearMap.rTensor I (ι.comp P) u := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul a c => rfl
      | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
    exact h0.trans ((hcomp _).trans (hcs_fixed (g, h)))
  have hb1 : b_ad 1 = 0 := by
    have h11 := hb_ad_eq 1 1; rw [one_smul, mul_one, sub_self, zero_add] at h11
    exact h11.trans (contSectionCocycle_one_left p hs 1)
  let f : G → Matrix.GeneralLinearGroup (Fin 4) A'.obj.left :=
    fun g ↦ oneAddAdjointTensor p (-b_ad g) * s g
  let hom' : G →* Matrix.GeneralLinearGroup (Fin 4) A'.obj.left :=
    { toFun := f
      map_one' := by
        dsimp only [f]; rw [hb1, neg_zero, oneAddAdjointTensor_zero, hs.map_one, one_mul]
      map_mul' := fun g h ↦ by
        have hsum : -b_ad (g * h) = -b_ad g + g • (-b_ad h) +
            (contSectionCocycle p hs).1 (g, h) := by rw [← hb_ad_eq g h, smul_neg]; abel
        dsimp only [f]
        rw [oneAddAdjointTensor_mul_section_mul p hs g (-b_ad g) (-b_ad h) (s h),
          mul_eq_oneAddAdjointTensor_contSectionCocycle p hs g h, ← mul_assoc,
          ← oneAddAdjointTensor_add, ← hsum] }
  have hmap_p (g : G) :
      Matrix.GeneralLinearGroup.map p.hom.left.hom.toRingHom (hom' g) =
        ρ.toContFramedLift.hom g := by
    change Matrix.GeneralLinearGroup.map p.hom.left.hom.toRingHom
      (oneAddAdjointTensor p (-b_ad g) * s g) = _
    rw [map_mul, map_oneAddAdjointTensor_eq_one, one_mul, hs.map_eq g]
  have haug' (g : G) :
      Matrix.GeneralLinearGroup.map (A'.augmentation : A'.obj.left →+* k) (hom' g) = ρ₀.hom g := by
    have hcomp : (A.augmentation : A.obj.left →+* k).comp p.hom.left.hom.toRingHom =
        (A'.augmentation : A'.obj.left →+* k) :=
      RingHom.ext fun x ↦ ArtinLocalAlg.augmentation_hom_apply p x
    rw [← hcomp, Matrix.GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hmap_p g,
      ρ.toContFramedLift.map_augmentation_hom g]
  have hf_lc : IsLocallyConstant hom' :=
    (IsLocallyConstant.iff_exists_open _).mpr fun g₀ ↦ by
      obtain ⟨U, hU, hgU, hUb⟩ := hb_lc.exists_open g₀
      obtain ⟨V, hV, hgV, hVs⟩ := hs.isLocallyConstant.exists_open g₀
      exact ⟨U ∩ V, hU.inter hV, ⟨hgU, hgV⟩, fun g ⟨h1, h2⟩ ↦ by
        change oneAddAdjointTensor p (-LinearMap.rTensor I ι (b g)) * s g =
          oneAddAdjointTensor p (-LinearMap.rTensor I ι (b g₀)) * s g₀
        rw [hUb g h1, hVs g h2]⟩
  have hsym' (g : G) : IsSymplecticSimilitude4 (hom' g : Matrix (Fin 4) (Fin 4) A'.obj.left)
      (algebraMap O A'.obj.left (ν g : O)) := by
    have h1 := isSymplecticSimilitude4_oneAddAdjointTensor_sp4 (hρ₀ := hρ₀) p (-b g)
    rw [map_neg] at h1
    change IsSymplecticSimilitude4
      ((oneAddAdjointTensor p (-LinearMap.rTensor I ι (b g)) :
          Matrix (Fin 4) (Fin 4) A'.obj.left) *
        (s g : Matrix (Fin 4) (Fin 4) A'.obj.left))
      (algebraMap O A'.obj.left (ν g : O))
    simpa only [one_mul] using isSymplecticSimilitude4_mul h1 (hs_symp g)
  exact ⟨⟨{ toFramedLift := { hom := hom', augmentation_map := haug' }
            isOpen_ker := (isLocallyConstant_monoidHom_iff_isOpen_ker hom').mp hf_lc }, hsym'⟩,
    SymplecticFramedLift.ext (ContFramedLift.ext (MonoidHom.ext fun g ↦
      (ContFramedLift.map_hom_apply p _ g).trans (hmap_p g)))⟩

/-- **Cohomological Power-Series Presentation** of $R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})$
as $\mathcal{O}\llbracket X_1, \dots, X_{d_1^{\square}} \rrbracket / (f_1, \dots, f_{d_2})$. -/
theorem exists_presentation_symplecticFramedDeformationRing [IsNoetherianRing O] [IsLocalRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsResidueAlgebra O k] [IsTopologicalGroup G] (h2 : (2 : k) ≠ 0)
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hν_cont : IsAdicContinuousSimilitude ν) (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hH2_fin : let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
      Module.Finite k (ContH2 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀))) :
    let d₁ := symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀
    let d₂ := symplecticObstructionDim ρ₀ (residualSimilitude O k ν) hρ₀
    ∃ (f : Fin d₂ → MvPowerSeries (Fin d₁) O) (hf : ∀ j, f j ∈ firstOrderMvIdeal O d₁),
      Nonempty (CNLEquiv (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
        (mvPowerSeriesQuotCNLAlg O k d₁ (Ideal.span (Set.range f))
          ((span_range_le_firstOrderMvIdeal hf).trans
            (firstOrderMvIdeal_le_maximalIdeal O d₁)))) := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  let _ := hH2_fin
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  have htan : Module.finrank k (TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν)) =
      symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ :=
    (symplecticFramedTangentEquiv ρ₀ ν hρ₀).symm.finrank_eq
  obtain ⟨f, hf, hEq⟩ := exists_proRepresentable_obstruction_presentation
    (symplecticFramedObstructionTheory ρ₀ ν hρ₀)
    (isComplete_symplecticFramedObstructionTheory h2 ρ₀ ν hρ₀ hν_cont)
    (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
    (symplecticFramedDeformationIso O p ρ₀ ν hρ₀ hPhi)
  exact htan ▸ ⟨f, hf, hEq⟩

/-- **Symplectic Klingen Krull Dimension Lower Bound**: over a complete DVR `O` with finite
residue field `k` (`2 ≠ 0`),
$d_1^{\square, \mathrm{sp}_4} - d_2^{\mathrm{sp}_4} + 1 \le
\dim R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})$. -/
theorem symplecticKlingen_krullDim_lower_bound [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsResidueAlgebra O k] [IsTopologicalGroup G] (h2 : (2 : k) ≠ 0)
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hν_cont : IsAdicContinuousSimilitude ν) (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hH2_fin : let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
      Module.Finite k (ContH2 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀))) :
    (symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ : ℤ) -
        (symplecticObstructionDim ρ₀ (residualSimilitude O k ν) hρ₀ : ℤ) + 1 ≤
      (krullDimNat (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi).carrier : ℤ) := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  let _ := hH2_fin
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  have htan : Module.finrank k (TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν)) =
      symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ :=
    (symplecticFramedTangentEquiv ρ₀ ν hρ₀).symm.finrank_eq
  have hbd := krullDimNat_dvr_sub_add_one_le_of_proRepresentable
    (symplecticFramedObstructionTheory ρ₀ ν hρ₀)
    (isComplete_symplecticFramedObstructionTheory h2 ρ₀ ν hρ₀ hν_cont)
    (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
    (symplecticFramedDeformationIso O p ρ₀ ν hρ₀ hPhi)
  dsimp only at hbd
  rwa [htan] at hbd

/-- **Unobstructed Formal Smoothness of $R^{\square, \mathrm{GSp}_4, \nu}(\bar{\rho})$**: when
$H^2_{\mathrm{cont}}(G, \mathfrak{sp}_4(\bar{\rho})) = 0$, the universal framed symplectic ring
is isomorphic to `O⟦X_1, ..., X_{d_1^□}⟧` of exact Krull dimension $d_1^{\square} + 1$. -/
theorem symplecticFramed_unobstructed_smooth [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    [IsResidueAlgebra O k] [IsTopologicalGroup G] (h2 : (2 : k) ≠ 0)
    (ρ₀ : ContinuousResidualRep G (Fin 4) k) (ν : G →* Oˣ)
    (hρ₀ : ∀ g : G, IsSymplecticSimilitude4 (ρ₀.hom g : Matrix (Fin 4) (Fin 4) k)
      (residualSimilitude O k ν g : k))
    (hν_cont : IsAdicContinuousSimilitude ν) (hPhi : GaloisDeformation.SatisfiesMazurPhiP p G)
    (hH2_sub : let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
      Subsingleton (ContH2 k G (Sp4AdjointModule ρ₀.hom (residualSimilitude O k ν) hρ₀))) :
    Nonempty (CNLEquiv (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
      (mvPowerSeriesCNLAlg O k (symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀))) ∧
    krullDimNat (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi).carrier =
      symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ + 1 := by
  let _ := isDiscreteContGModule_sp4AdjointModule (hρ₀ := hρ₀) ρ₀.isOpen_ker
  let _ := hH2_sub
  let _ := hasSchlessingerH0_symplecticFramed O ρ₀ ν hρ₀
  let _ := preservesSchlessingerPullbacks_symplecticFramed O ρ₀ ν
  let _ := hasSchlessingerH3_symplecticFramed p ρ₀ ν hρ₀ hPhi
  let _ := isMiniversalHull_of_natIso (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
    (symplecticFramedDeformationIso O p ρ₀ ν hρ₀ hPhi)
  have htan : Module.finrank k (TangentSpace (symplecticFramedDeformationFunctor O ρ₀ ν)) =
      symplecticFramedTangentDim ρ₀ (residualSimilitude O k ν) hρ₀ :=
    (symplecticFramedTangentEquiv ρ₀ ν hρ₀).symm.finrank_eq
  let e := (unobstructedMiniversalHullCNLEquiv
    (symplecticFramedObstructionTheory ρ₀ ν hρ₀)
    (isComplete_symplecticFramedObstructionTheory h2 ρ₀ ν hρ₀ hν_cont)
    (symplecticFramedDeformationRing O p ρ₀ ν hρ₀ hPhi)
    (symplecticFramedDeformationIso O p ρ₀ ν hρ₀ hPhi).hom).trans (cnlEquivMvPowerSeriesOfEq htan)
  exact ⟨⟨e⟩, (krullDimNat_eq_of_ringEquiv e.equiv.toRingEquiv).trans
    (krullDimNat_mvPowerSeries_dvr O _)⟩

end SymplecticObstructionTheory

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SymplecticDeformationRing
