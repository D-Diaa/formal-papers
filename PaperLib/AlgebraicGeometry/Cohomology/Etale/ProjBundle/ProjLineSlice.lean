/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.ProjHyperplanePurity
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom

import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Projective-Line Slices, Stabilization Algebra, and Relative Pullback

Unconditional geometric, algebraic, and small-étale cohomology infrastructure under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Projective-line slices** (`ProjLineSlice`): the line slice
   $\iota_L : \mathbb{P}^1_{\Omega'} \to \mathbb{P}^d_\Omega$ through $[0:\dots:0:1]$ and
   $[c_0:\dots:c_{d-1}:0]$ ($c_k = 1$), pullback of $\mathcal{O}(1)$ and $\xi$, and affine/punctured
   chart factorizations.
2. **Algebraic stabilization & block-diagonal Whitney sum** (`EquivHyperplaneGysinAlgebra`):
   deduction of $c_k(E_N \oplus 1) = c_k(E_N)$, $c_{N+1}(E_N \oplus 1) = 0$,
   $c_{k+1}(E_N \oplus L) = c_{k+1}(E_N) + c_1(L) c_k(E_N)$, and
   $c_{N+1}(E_N \oplus L) = c_1(L) c_N(E_N)$ from Grothendieck projective-bundle bases and the
   hyperplane-Gysin projection formula.
3. **Relative cohomology pullback & open-immersion excision** (`RelativePullback`): functorial
   pullback on `Sheaf.relativeH'` compatible with restriction `Sheaf.relativeH'.map`, forgetting
   support `toH'`, composition $g^* \circ f^* \cong (f \circ g)^*$, and open-immersion bijectivity
   via extension by zero $j_! \dashv j^*$.

## References
* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2–3, LNM **270, 305**, 1972–1973.
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. III & Ch. VI §5.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  *Invent. Math.* **55** (1979), 251–295.
-/

public noncomputable section
open CategoryTheory Abelian Limits Opposite AlgebraicGeometry MonoidalCategory TopologicalSpace
open HomogeneousLocalization TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme
open TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
open scoped Polynomial TensorProduct PaperLib ZeroObject BigOperators
universe u
namespace PaperLib

/-! ### 1. Projective-Line Slices through $[0:\dots:0:1]$ -/
section ProjLineSlice

/-- Graded ring hom $\mathrm{Sym}_\Omega(\Omega^{d+1}) \to \mathrm{Sym}_{\Omega'}((\Omega')^2)$
defining the projective-line slice through $[0:\dots:0:1]$ and $[c_0:\dots:c_{d-1}:0]$. -/
@[expose] def projSpaceLineSliceGradedHom {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (c : Fin d → Ω') :
    projSpaceGrading Ω (d + 1) →+*ᵍ projSpaceGrading Ω' 2 :=
  let L : (Fin (d + 1) → Ω) →ₗ[Ω] SymmetricAlgebra Ω' (Fin 2 → Ω') :=
    (SymmetricAlgebra.ι Ω' (Fin 2 → Ω')).restrictScalars Ω ∘ₗ
      { toFun := fun v ↦ ![∑ j : Fin d, algebraMap Ω Ω' (v j.castSucc) * c j,
            algebraMap Ω Ω' (v (Fin.last d))]
        map_add' := fun v w ↦ by
          ext i; fin_cases i <;> simp [map_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by
          ext i; fin_cases i <;> simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] }
  { toRingHom := (SymmetricAlgebra.lift (R := Ω) L).toRingHom
    map_mem := fun {m x} hx ↦ by
      induction hx using Submodule.pow_induction_on_left' with
      | algebraMap a =>
        change SymmetricAlgebra.lift (R := Ω) L (algebraMap Ω _ a) ∈ projSpaceGrading Ω' 2 0
        rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω Ω', Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _)
      | add u v _ _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
      | mem_mul u hu n v hv ihv =>
        obtain ⟨w, rfl⟩ := hu; rw [map_mul]
        have hw : (SymmetricAlgebra.lift (R := Ω) L).toRingHom (SymmetricAlgebra.ι Ω _ w) ∈
            projSpaceGrading Ω' 2 1 := by
          change SymmetricAlgebra.lift (R := Ω) L (SymmetricAlgebra.ι Ω _ w) ∈ _
          rw [SymmetricAlgebra.lift_ι_apply]
          exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω' _ _
        simpa only [add_comm 1 n] using SetLike.mul_mem_graded hw ihv }

/-- Evaluating `projSpaceLineSliceGradedHom` on $X_j$ ($j < d$) yields $c_j X_0$. -/
@[simp] lemma projSpaceLineSliceGradedHom_coord_castSucc {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [Algebra Ω Ω'] (d : ℕ) (c : Fin d → Ω') (j : Fin d) :
    projSpaceLineSliceGradedHom d c (projSpaceCoord Ω (d + 1) j.castSucc) =
      c j • projectiveLine.coord Ω' 0 := by
  change SymmetricAlgebra.lift (R := Ω) _ (SymmetricAlgebra.ι Ω _ (Pi.single j.castSucc 1)) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  change SymmetricAlgebra.ι Ω' (Fin 2 → Ω')
      ![∑ m : Fin d, algebraMap Ω Ω' ((Pi.single j.castSucc (1 : Ω) :
          Fin (d + 1) → Ω) m.castSucc) * c m,
        algebraMap Ω Ω' ((Pi.single j.castSucc (1 : Ω) : Fin (d + 1) → Ω) (Fin.last d))] = _
  rw [projectiveLine.ι_eq_smul_coord_add_smul_coord Ω' 0]
  have h0 : ∑ m : Fin d, algebraMap Ω Ω' ((Pi.single j.castSucc (1 : Ω) :
        Fin (d + 1) → Ω) m.castSucc) * c m = c j := by
    rw [Finset.sum_eq_single j (fun m _ hmj ↦ by
        simp [Pi.single_eq_of_ne (fun h ↦ hmj (Fin.castSucc_injective d h))])
      (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, map_one, one_mul]
  have h1 : algebraMap Ω Ω'
      ((Pi.single j.castSucc (1 : Ω) : Fin (d + 1) → Ω) (Fin.last d)) = 0 := by
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last j).symm, map_zero]
  have hrev : (Fin.rev 0 : Fin 2) = 1 := rfl
  simp only [hrev, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_smul, add_zero]

/-- Evaluating `projSpaceLineSliceGradedHom` on the last coordinate $X_d$ yields $X_1$. -/
@[simp] lemma projSpaceLineSliceGradedHom_lastCoord {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [Algebra Ω Ω'] (d : ℕ) (c : Fin d → Ω') :
    projSpaceLineSliceGradedHom d c (projSpaceLastCoord Ω d) = projectiveLine.coord Ω' 1 := by
  change SymmetricAlgebra.lift (R := Ω) _ (SymmetricAlgebra.ι Ω _ (Pi.single (Fin.last d) 1)) = _
  rw [SymmetricAlgebra.lift_ι_apply]
  change SymmetricAlgebra.ι Ω' (Fin 2 → Ω')
      ![∑ m : Fin d, algebraMap Ω Ω' ((Pi.single (Fin.last d) (1 : Ω) :
          Fin (d + 1) → Ω) m.castSucc) * c m,
        algebraMap Ω Ω' ((Pi.single (Fin.last d) (1 : Ω) : Fin (d + 1) → Ω) (Fin.last d))] = _
  rw [projectiveLine.ι_eq_smul_coord_add_smul_coord Ω' 0]
  have h0 : ∑ m : Fin d, algebraMap Ω Ω' ((Pi.single (Fin.last d) (1 : Ω) :
        Fin (d + 1) → Ω) m.castSucc) * c m = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last m), map_zero, zero_mul]
  have h1 : algebraMap Ω Ω' ((Pi.single (Fin.last d) (1 : Ω) : Fin (d + 1) → Ω) (Fin.last d)) =
      1 := by
    rw [Pi.single_eq_same, map_one]
  have hrev : (Fin.rev 0 : Fin 2) = 1 := rfl
  simp only [hrev, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_smul, zero_add, one_smul]

/-- The graded hom `projSpaceLineSliceGradedHom` preserves the irrelevant ideal when $c_k = 1$. -/
lemma projSpaceLineSlice_irrel {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    HomogeneousIdeal.irrelevant (projSpaceGrading Ω' 2) ≤
      (HomogeneousIdeal.irrelevant (projSpaceGrading Ω (d + 1))).map
        (projSpaceLineSliceGradedHom (Ω := Ω) d c) := by
  have h0 : projectiveLine.coord Ω' 0 ∈
      ((HomogeneousIdeal.irrelevant (projSpaceGrading Ω (d + 1))).map
        (projSpaceLineSliceGradedHom (Ω := Ω) d c)).toIdeal := by
    have hv : projSpaceLineSliceGradedHom (Ω := Ω) d c (projSpaceCoord Ω (d + 1) k.castSucc) =
        projectiveLine.coord Ω' 0 := by
      rw [projSpaceLineSliceGradedHom_coord_castSucc, hck, one_smul]
    rw [← hv]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (projSpaceCoord_mem Ω (d + 1) k.castSucc))
  have h1 : projectiveLine.coord Ω' 1 ∈
      ((HomogeneousIdeal.irrelevant (projSpaceGrading Ω (d + 1))).map
        (projSpaceLineSliceGradedHom (Ω := Ω) d c)).toIdeal := by
    rw [← projSpaceLineSliceGradedHom_lastCoord (Ω := Ω) d c]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      (projSpaceLastCoord_mem Ω d))
  change (HomogeneousIdeal.irrelevant (projSpaceGrading Ω' 2)).toIdeal ≤ _
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]; intro m hm p hp
  rcases m with _ | m
  · exact absurd hm (Nat.lt_irrefl 0)
  · change p ∈ LinearMap.range (SymmetricAlgebra.ι Ω' (Fin 2 → Ω')) ^ (m + 1) at hp
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on hp (fun u hu v _ ↦ ?_) (fun _ _ h₁ h₂ ↦ Ideal.add_mem _ h₁ h₂)
    obtain ⟨w, rfl⟩ := hu; rw [projectiveLine.ι_eq_smul_coord_add_smul_coord Ω' 0 w]
    exact Ideal.mul_mem_right _ _ (Ideal.add_mem _
      (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h0)
      (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ h1))

/-- The projective-line slice $\iota_L : \mathbb{P}^1_{\Omega'} \to \mathbb{P}^d_\Omega$ through
$[0:\dots:0:1]$ and $[c_0 : \dots : c_{d-1} : 0]$ (with $c_k = 1$). -/
@[expose] def projSpaceLineSlice {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    projectiveLine Ω' ⟶ projSpaceScheme Ω (d + 1) :=
  Proj.map (projSpaceLineSliceGradedHom (Ω := Ω) d c) (projSpaceLineSlice_irrel d k c hck)

/-- Pulling back $\mathcal{O}_{\mathbb{P}^d_\Omega}(1)$ along `projSpaceLineSlice` recovers
$\mathcal{O}_{\mathbb{P}^1_{\Omega'}}(1)$. -/
@[expose] def projSpaceLineSliceO1Iso {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    (InvertibleSheaf.pullback (projSpaceLineSlice d k c hck)).obj (projSpaceO1Scheme Ω (d + 1)) ≅
      projSpaceO1Scheme Ω' 2 :=
  ObjectProperty.isoMk (SheafOfModules.isInvertible _)
    (eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap _ _ 1)
        (TauCeti.SymmetricAlgebra.isIso_pullbackTwistingSheafMap _ _ 1))

/-- Pulling back $\xi_{\mathbb{P}^d_\Omega}$ along `projSpaceLineSlice` recovers
$\xi_{\mathbb{P}^1_{\Omega'}}$. -/
theorem projSpaceLineSlice_pullback_hyperplaneClass {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [Algebra Ω Ω'] (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) (n : ℕ)
    (hn : IsUnit (n : Ω)) :
    smallEtaleMuCohomologyPullback (projSpaceLineSlice d k c hck) n 2
        (projSpaceHyperplaneClassScheme Ω (d + 1) n hn) =
      projSpaceHyperplaneClassScheme Ω' 2 n
        (by simpa only [map_natCast] using hn.map (algebraMap Ω Ω')) := by
  change smallEtaleMuCohomologyPullback (projSpaceLineSlice d k c hck) n 2
      (etaleFirstChernClass (projSpaceScheme Ω (d + 1)) n _
        (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme Ω (d + 1))))) =
    etaleFirstChernClass (projectiveLine Ω') n _
      (Additive.ofMul (LineBundleClass.mk (projSpaceO1Scheme Ω' 2)))
  rw [etaleFirstChernClass_pullback, toMul_ofMul, LineBundleClass.pullback_mk]; congr 1
  exact congrArg Additive.ofMul (LineBundleClass.mk_eq_mk_iff.mpr
    ⟨((SheafOfModules.isInvertible _).ι).mapIso (projSpaceLineSliceO1Iso d k c hck)⟩)

/-- Evaluation algebra hom $\mathrm{Sym}_\Omega(\Omega^d) \to \Omega'$ sending $Y_j \mapsto c_j$. -/
@[expose] def projSpaceLineSliceEvalAlg {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (c : Fin d → Ω') : SymmetricAlgebra Ω (Fin d → Ω) →ₐ[Ω] Ω' :=
  SymmetricAlgebra.lift (R := Ω)
    { toFun := fun v ↦ ∑ j : Fin d, algebraMap Ω Ω' (v j) * c j
      map_add' := fun v w ↦ by simp [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by simp [Algebra.smul_def, mul_assoc, Finset.mul_sum] }

private lemma projSpaceLineSliceEvalAlg_coord {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (c : Fin d → Ω') (j : Fin d) :
    projSpaceLineSliceEvalAlg d c (projSpaceCoord Ω d j) = c j := by
  change SymmetricAlgebra.lift (R := Ω) _
      (SymmetricAlgebra.ι Ω (Fin d → Ω) (Pi.single (M := fun _ ↦ Ω) j 1)) = c j
  rw [SymmetricAlgebra.lift_ι_apply]
  change ∑ m : Fin d, algebraMap Ω Ω' ((Pi.single j (1 : Ω) : Fin d → Ω) m) * c m = c j
  rw [Finset.sum_eq_single j (fun m _ hmj ↦ by simp [Pi.single_eq_of_ne hmj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj), Pi.single_eq_same, map_one, one_mul]

/-- Evaluation ring hom $(\mathrm{Sym}_\Omega(\Omega^d))_{(Y_k)} \to \Omega'$ sending
$Y_j / Y_k \mapsto c_j$. -/
@[expose] def projSpaceLineSliceEval {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    Away (projSpaceGrading Ω d) (projSpaceCoord Ω d k) →+* Ω' :=
  Away.lift (projSpaceGrading Ω d) (projSpaceLineSliceEvalAlg d c).toRingHom (by
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, projSpaceLineSliceEvalAlg_coord, hck]
    exact isUnit_one)

/-- `projSpaceLineSliceEval` maps $Y_j / Y_k$ to $c_j$. -/
@[simp] lemma projSpaceLineSliceEval_mk_coord {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) (j : Fin d) :
    projSpaceLineSliceEval d k c hck (Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) 1
        (projSpaceCoord Ω d j) (by rw [one_smul]; exact projSpaceCoord_mem Ω d j)) = c j := by
  dsimp only [projSpaceLineSliceEval]
  rw [Away.lift_mk]; simp [projSpaceLineSliceEvalAlg_coord, hck]

private lemma awayMk_add_local {R : Type u} [CommRing R] {d : ℕ} {k : Fin d} {m : ℕ}
    {a b : SymmetricAlgebra R (Fin d → R)} (ha : a ∈ projSpaceGrading R d (m • 1))
    (hb : b ∈ projSpaceGrading R d (m • 1)) :
    Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) m (a + b) (add_mem ha hb) =
      Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) m a ha +
      Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) m b hb := by
  apply HomogeneousLocalization.val_injective
  simp [Away.val_mk, HomogeneousLocalization.val_add, Localization.add_mk_self]

private lemma awayMk_mul_local {R : Type u} [CommRing R] {d : ℕ} {k : Fin d} {m₁ m₂ : ℕ}
    {a b : SymmetricAlgebra R (Fin d → R)} (ha : a ∈ projSpaceGrading R d (m₁ • 1))
    (hb : b ∈ projSpaceGrading R d (m₂ • 1)) :
    Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) (m₁ + m₂) (a * b)
        (by simpa [add_smul] using SetLike.mul_mem_graded ha hb) =
      Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) m₁ a ha *
      Away.mk (projSpaceGrading R d) (projSpaceCoord_mem R d k) m₂ b hb := by
  apply HomogeneousLocalization.val_injective
  simp [Away.val_mk, HomogeneousLocalization.val_mul, Localization.mk_mul, pow_add]

/-- Any ring hom $e : (\mathrm{Sym}_\Omega(\Omega^d))_{(Y_k)} \to \Omega'$ over $\Omega$ agrees
with `projSpaceLineSliceEval` at $c_j = e(Y_j / Y_k)$. -/
theorem projSpaceLineSliceEval_eq_of_eval {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (e : Away (projSpaceGrading Ω d) (projSpaceCoord Ω d k) →+* Ω')
    (halg : ∀ a : Ω, e (algebraMap Ω _ a) = algebraMap Ω Ω' a) (c : Fin d → Ω')
    (hc : ∀ j, c j = e (Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) 1
      (projSpaceCoord Ω d j) (by rw [one_smul]; exact projSpaceCoord_mem Ω d j))) (hck : c k = 1) :
    projSpaceLineSliceEval d k c hck = e := by
  ext z; obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective (projSpaceGrading Ω d)
    (projSpaceCoord_mem Ω d k) z
  have hstep : ∀ {r : ℕ} {x : SymmetricAlgebra Ω (Fin d → Ω)} (hx : x ∈ projSpaceGrading Ω d r),
      projSpaceLineSliceEvalAlg d c x =
        e (Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) r x (by simpa using hx)) := by
    intro r x hx
    induction hx using Submodule.pow_induction_on_left' with
    | algebraMap s =>
      rw [AlgHom.commutes, ← halg s]; congr 1; apply HomogeneousLocalization.val_injective
      simp only [Away.val_mk, HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
        HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap, pow_zero]
      exact (Localization.mk_one_eq_algebraMap _).symm
    | add u v _ _ _ ihu ihv => rw [map_add, awayMk_add_local, map_add, ihu, ihv]
    | mem_mul u hu n v hv ihv =>
      obtain ⟨w, rfl⟩ := hu
      rw [map_mul, show Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) (n + 1)
            (SymmetricAlgebra.ι Ω (Fin d → Ω) w * v) _ =
          Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) 1
            (SymmetricAlgebra.ι Ω (Fin d → Ω) w)
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ _) *
          Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) n v (by simpa using hv) by
        simpa [add_comm 1 n] using awayMk_mul_local (k := k) (m₁ := 1) (m₂ := n)
          (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ _)
          (by simpa using hv), map_mul, ihv]; congr 1
      have hmkw : Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) 1
            (SymmetricAlgebra.ι Ω (Fin d → Ω) w)
            (by rw [one_smul]; exact TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule Ω _ _) =
          ∑ j : Fin d, algebraMap Ω _ (w j) * Away.mk (projSpaceGrading Ω d)
            (projSpaceCoord_mem Ω d k) 1 (projSpaceCoord Ω d j)
            (by rw [one_smul]; exact projSpaceCoord_mem Ω d j) := by
        apply HomogeneousLocalization.val_injective
        have hvalSum : ∀ (s : Finset (Fin d))
            (f : Fin d → Away (projSpaceGrading Ω d) (projSpaceCoord Ω d k)),
            (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := fun s f ↦ by
          classical
          induction s using Finset.induction_on with
          | empty => simp [HomogeneousLocalization.val_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
        rw [hvalSum, Away.val_mk]
        conv_lhs => rw [show w = ∑ j : Fin d, w j • Pi.single j (1 : Ω) from by
          ext i; simp [Finset.sum_apply, Pi.single_apply]]
        rw [map_sum]
        let dk : Submonoid.powers (projSpaceCoord Ω d k) := ⟨projSpaceCoord Ω d k ^ 1, ⟨1, rfl⟩⟩
        have hsum_mk : ∀ (s : Finset (Fin d)) (g : Fin d → SymmetricAlgebra Ω (Fin d → Ω)),
            Localization.mk (∑ j ∈ s, g j) dk = ∑ j ∈ s, Localization.mk (g j) dk := by
          intro s g; classical
          induction s using Finset.induction_on with
          | empty => simp [Localization.mk_zero]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Localization.add_mk_self]
        rw [hsum_mk]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [HomogeneousLocalization.val_mul, Away.val_mk,
          HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
          HomogeneousLocalization.val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
          ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, map_smul,
          Algebra.smul_def]; rfl
      rw [hmkw, map_sum]; dsimp only [projSpaceLineSliceEvalAlg]
      rw [SymmetricAlgebra.lift_ι_apply]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, halg, hc]
  dsimp only [projSpaceLineSliceEval]; rw [Away.lift_mk]
  simp [projSpaceLineSliceEvalAlg_coord, hck, hstep (by simpa using ha)]

/-- Affine-line chart restriction $\mathbb{A}^1_{\Omega'} \to W$ of `projSpaceLineSlice`. -/
@[expose] def projSpaceLineSliceChart0 {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    Spec (.of Ω'[X]) ⟶ (projSpacePuncturedOpen Ω d).toScheme :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (projSpaceLineSliceEval d k c hck))) ≫
    Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingEquiv Ω d k).toRingHom) ≫
    projSpacePuncturedChartIncl Ω d k

/-- Restricting `projSpaceLineSlice` to $D_+(X_0) \cong \mathbb{A}^1_{\Omega'}$ factors through
`projSpaceLineSliceChart0`. -/
@[reassoc] theorem projSpaceLineSlice_chart0_comp {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [Algebra Ω Ω'] (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    projectiveLine.polynomialChartι Ω' 0 ≫ projSpaceLineSlice d k c hck =
      projSpaceLineSliceChart0 d k c hck ≫ (projSpacePuncturedOpen Ω d).ι := by
  let ℬ := projSpaceGrading Ω (d + 1); let Xk := projSpaceCoord Ω (d + 1) k.castSucc
  have hkB := projSpaceCoord_mem Ω (d + 1) k.castSucc
  let g := projSpaceLineSliceGradedHom (Ω := Ω) d c
  have hgk : g Xk = projectiveLine.coord Ω' 0 := by
    rw [projSpaceLineSliceGradedHom_coord_castSucc, hck, one_smul]
  rw [projSpaceLineSliceChart0, Category.assoc, Category.assoc,
    projSpacePuncturedChartIncl_comp_ι Ω d k,
    projectiveLine.polynomialChartι_def, Category.assoc, projSpaceLineSlice]
  let hgPow : Submonoid.powers Xk ≤
      Submonoid.comap g (Submonoid.powers (projectiveLine.coord Ω' 0)) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, by
      change projectiveLine.coord Ω' 0 ^ m = g.toRingHom (Xk ^ m)
      rw [map_pow, ← hgk]; rfl⟩
  let gMap : Away ℬ Xk →+* Away (projSpaceGrading Ω' 2) (projectiveLine.coord Ω' 0) :=
    HomogeneousLocalization.map g hgPow
  have haway : projectiveLine.awayι Ω' 0 ≫ Proj.map g (projSpaceLineSlice_irrel d k c hck) =
      Spec.map (CommRingCat.ofHom gMap) ≫ Proj.awayι ℬ Xk hkB one_pos := by
    have h0 : ∀ {b : SymmetricAlgebra Ω' (Fin 2 → Ω')} (hb : b ∈ projSpaceGrading Ω' 2 1)
        (hgb : g Xk = b),
        Proj.awayι (projSpaceGrading Ω' 2) b hb one_pos ≫
          Proj.map g (projSpaceLineSlice_irrel d k c hck) =
        Spec.map (CommRingCat.ofHom (HomogeneousLocalization.map g
          (by
            rintro _ ⟨m, rfl⟩
            exact ⟨m, by change b ^ m = g.toRingHom (Xk ^ m); rw [map_pow, ← hgb]; rfl⟩) :
            Away ℬ Xk →+* Away (projSpaceGrading Ω' 2) b)) ≫ Proj.awayι ℬ Xk hkB one_pos := by
      rintro _ _ rfl
      exact Proj.awayι_comp_map g (projSpaceLineSlice_irrel d k c hck) one_pos Xk hkB
    exact h0 (projectiveLine.coord_mem Ω' 0) hgk
  rw [haway, ← Category.assoc, ← Spec.map_comp, ← Category.assoc (Spec.map _), ← Spec.map_comp]
  refine congrArg (· ≫ Proj.awayι ℬ Xk hkB one_pos) (congrArg Spec.map (CommRingCat.hom_ext ?_))
  have hdehom : ∀ a : SymmetricAlgebra Ω (Fin d → Ω),
      projectiveLine.dehomogenize Ω' 0 (g (projSpaceCoordInclGradedHom Ω d a)) =
        Polynomial.C (projSpaceLineSliceEvalAlg d c a) := by
    let lhsAlg : SymmetricAlgebra Ω (Fin d → Ω) →ₐ[Ω] Ω'[X] :=
      { toRingHom := (projectiveLine.dehomogenize Ω' 0).toRingHom.comp
          (g.toRingHom.comp (projSpaceCoordInclGradedHom Ω d).toRingHom)
        commutes' := fun s ↦ by
          change projectiveLine.dehomogenize Ω' 0 (g (projSpaceCoordInclGradedHom Ω d
            (algebraMap Ω _ s))) = Polynomial.C (algebraMap Ω Ω' s)
          rw [show projSpaceCoordInclGradedHom Ω d (algebraMap Ω _ s) = algebraMap Ω _ s from
            (SymmetricAlgebra.gradedMap_apply Ω _ _).trans (AlgHom.commutes _ _)]
          change projectiveLine.dehomogenize Ω' 0 (SymmetricAlgebra.lift (R := Ω) _
            (algebraMap Ω _ s)) = _
          rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω Ω', AlgHom.commutes,
            Polynomial.algebraMap_eq] }
    let rhsAlg : SymmetricAlgebra Ω (Fin d → Ω) →ₐ[Ω] Ω'[X] :=
      (Polynomial.CAlgHom (R := Ω')).restrictScalars Ω |>.comp (projSpaceLineSliceEvalAlg d c)
    have heq : lhsAlg = rhsAlg := SymmetricAlgebra.algHom_ext (LinearMap.ext fun w ↦ by
      change projectiveLine.dehomogenize Ω' 0 (g (projSpaceCoordInclGradedHom Ω d
        (SymmetricAlgebra.ι Ω _ w))) = Polynomial.C (projSpaceLineSliceEvalAlg d c
        (SymmetricAlgebra.ι Ω _ w))
      rw [show projSpaceCoordInclGradedHom Ω d (SymmetricAlgebra.ι Ω (Fin d → Ω) w) =
          SymmetricAlgebra.ι Ω (Fin (d + 1) → Ω) (Fin.snoc (α := fun _ ↦ Ω) w 0) from
        (SymmetricAlgebra.gradedMap_apply Ω _ _).trans (SymmetricAlgebra.map_apply_ι Ω _ _)]
      change projectiveLine.dehomogenize Ω' 0 (SymmetricAlgebra.lift (R := Ω) _
        (SymmetricAlgebra.ι Ω _ (Fin.snoc (α := fun _ ↦ Ω) w 0))) = _
      rw [SymmetricAlgebra.lift_ι_apply]
      dsimp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.coe_mk,
        AddHom.coe_mk]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, map_zero]
      rw [projectiveLine.ι_eq_smul_coord_add_smul_coord Ω' 0]
      have hrev : (Fin.rev 0 : Fin 2) = 1 := rfl
      simp only [hrev, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
      rw [map_smul, projectiveLine.dehomogenize_coord_self, Algebra.smul_def, mul_one,
        Polynomial.algebraMap_eq]
      congr 1; dsimp only [projSpaceLineSliceEvalAlg]
      rw [SymmetricAlgebra.lift_ι_apply]; rfl)
    exact fun a ↦ AlgHom.congr_fun heq a
  have hgMap_mk : ∀ (m : ℕ) (b : SymmetricAlgebra Ω (Fin (d + 1) → Ω)) (hb : b ∈ ℬ (m • 1)),
      gMap (Away.mk ℬ hkB m b hb) = Away.mk (projSpaceGrading Ω' 2) (projectiveLine.coord_mem Ω' 0)
        m (g b) (g.map_mem hb) := fun m b hb ↦ by
    apply HomogeneousLocalization.val_injective
    change (HomogeneousLocalization.map g hgPow (HomogeneousLocalization.mk _)).val = _
    rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
    exact congrArg (Localization.mk _) (Subtype.ext (by
      change g.toRingHom (Xk ^ m) = projectiveLine.coord Ω' 0 ^ m
      rw [map_pow]; exact congrArg (· ^ m) hgk))
  have hring : ((projectiveLine.awayEquivPolynomial Ω' 0).toRingHom.comp gMap).comp
        (projSpacePuncturedChartRingEquiv Ω d k).symm.toRingHom =
      Polynomial.mapRingHom (projSpaceLineSliceEval d k c hck) := by
    refine Polynomial.ringHom_ext (fun z ↦ ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change (projectiveLine.awayEquivPolynomial Ω' 0) (gMap
          ((projSpacePuncturedChartRingEquiv Ω d k).symm (Polynomial.C z))) =
        Polynomial.C (projSpaceLineSliceEval d k c hck z)
      rw [show (projSpacePuncturedChartRingEquiv Ω d k).symm (Polynomial.C z) =
          projSpacePuncturedChartRingHom Ω d k z from
        (projSpacePuncturedChartRingEquiv Ω d k).injective (by simp)]
      obtain ⟨m, a, ha, rfl⟩ := Away.mk_surjective (projSpaceGrading Ω d)
        (projSpaceCoord_mem Ω d k) z
      have hchart_mk : projSpacePuncturedChartRingHom Ω d k
            (Away.mk (projSpaceGrading Ω d) (projSpaceCoord_mem Ω d k) m a ha) =
          Away.mk ℬ hkB m (projSpaceCoordInclGradedHom Ω d a)
            ((projSpaceCoordInclGradedHom Ω d).map_mem ha) := by
        apply HomogeneousLocalization.val_injective
        change (HomogeneousLocalization.map (projSpaceCoordInclGradedHom Ω d) _
          (HomogeneousLocalization.mk _)).val = _
        rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Away.val_mk]
        exact congrArg (Localization.mk _) (Subtype.ext (by
          simp [projSpaceCoordInclGradedHom_coord]))
      rw [hchart_mk, hgMap_mk, projectiveLine.awayEquivPolynomial_mk, hdehom a]
      congr 1; dsimp only [projSpaceLineSliceEval]; rw [Away.lift_mk]
      simp [projSpaceLineSliceEvalAlg_coord, hck]
    · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
      change (projectiveLine.awayEquivPolynomial Ω' 0) (gMap
          ((projSpacePuncturedChartRingEquiv Ω d k).symm Polynomial.X)) = Polynomial.X
      rw [show (projSpacePuncturedChartRingEquiv Ω d k).symm Polynomial.X =
          Away.mk ℬ hkB 1 (projSpaceLastCoord Ω d)
            (by rw [one_smul]; exact projSpaceLastCoord_mem Ω d) from
        (projSpacePuncturedChartRingEquiv Ω d k).injective
          ((RingEquiv.apply_symm_apply _ _).trans
            (projSpacePuncturedChartRingEquiv_lastOver Ω d k).symm),
        hgMap_mk, projectiveLine.awayEquivPolynomial_mk]
      have hlast : g (projSpaceLastCoord Ω d) = projectiveLine.coord Ω' (Fin.rev 0) :=
        projSpaceLineSliceGradedHom_lastCoord d c
      rw [hlast, projectiveLine.dehomogenize_coord_rev]
  refine RingHom.ext fun z ↦ ?_
  simpa using RingHom.congr_fun hring (projSpacePuncturedChartRingEquiv Ω d k z)

/-- Composing $\pi_p : W \to \mathbb{P}^{d-1}_\Omega$ with `projSpaceLineSliceChart0` factors
through the geometric point `projSpaceLineSliceEval`. -/
@[reassoc] theorem projSpaceLineSliceChart0_comp_proj {Ω Ω' : Type u} [Field Ω] [Field Ω']
    [Algebra Ω Ω'] (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    projSpaceLineSliceChart0 d k c hck ≫ projSpacePuncturedProj Ω d =
      Spec.map (CommRingCat.ofHom Polynomial.C) ≫
        Spec.map (CommRingCat.ofHom (projSpaceLineSliceEval d k c hck)) ≫
        Proj.awayι (projSpaceGrading Ω d) (projSpaceCoord Ω d k)
          (projSpaceCoord_mem Ω d k) one_pos := by
  rw [projSpaceLineSliceChart0, Category.assoc, Category.assoc,
    projSpacePuncturedChartIncl_comp_proj, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← Category.assoc (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; ext z; simp

/-- Restricting `projSpaceLineSliceChart0` to $\mathbb{G}_{m,\Omega'}$ lands inside $W^\circ$. -/
@[expose] def projSpaceLineSliceOverlap {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra Ω Ω']
    (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    Spec (.of (Localization.Away (Polynomial.X : Ω'[X]))) ⟶
      (projSpacePuncturedExcisionSquare Ω d).openComplPullback.toScheme :=
  IsOpenImmersion.lift (projSpacePuncturedExcisionSquare Ω d).openComplPullback.ι
    (Spec.map (CommRingCat.ofHom
        (algebraMap Ω'[X] (Localization.Away (Polynomial.X : Ω'[X])))) ≫
      projSpaceLineSliceChart0 d k c hck) <| by
    rintro _ ⟨q, rfl⟩; rw [Scheme.Opens.range_ι]
    change ((Spec.map (CommRingCat.ofHom
          (algebraMap Ω'[X] (Localization.Away (Polynomial.X : Ω'[X])))) ≫
        projSpaceLineSliceChart0 d k c hck) ≫ (projSpacePuncturedOpen Ω d).ι) q ∈
      (projSpacePuncturedExcisionSquare Ω d).openCompl
    rw [projSpacePuncturedExcisionSquare_openCompl, projSpaceLineSliceChart0, Category.assoc,
      Category.assoc, Category.assoc, projSpacePuncturedChartIncl_comp_ι Ω d k]
    change q ∈ (Spec.map (CommRingCat.ofHom
          (algebraMap Ω'[X] (Localization.Away (Polynomial.X : Ω'[X])))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (projSpaceLineSliceEval d k c hck))) ≫
        Spec.map (CommRingCat.ofHom (projSpacePuncturedChartRingEquiv Ω d k).toRingHom) ≫
        Proj.awayι (projSpaceGrading Ω (d + 1)) (projSpaceCoord Ω (d + 1) k.castSucc)
          (projSpaceCoord_mem Ω (d + 1) k.castSucc) one_pos) ⁻¹ᵁ
      Proj.basicOpen (projSpaceGrading Ω (d + 1)) (projSpaceLastCoord Ω d)
    simp only [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen _
      (projSpaceCoord_mem Ω (d + 1) k.castSucc) one_pos (projSpaceLastCoord_mem Ω d) one_pos]
    have hX : projSpacePuncturedChartRingEquiv Ω d k (Away.isLocalizationElem
        (projSpaceCoord_mem Ω (d + 1) k.castSucc) (projSpaceLastCoord_mem Ω d)) =
        Polynomial.X := by
      have h1 : Away.isLocalizationElem (projSpaceCoord_mem Ω (d + 1) k.castSucc)
            (projSpaceLastCoord_mem Ω d) =
          Away.mk (projSpaceGrading Ω (d + 1)) (projSpaceCoord_mem Ω (d + 1) k.castSucc) 1
            (projSpaceLastCoord Ω d) (by rw [one_smul]; exact projSpaceLastCoord_mem Ω d) := by
        apply HomogeneousLocalization.val_injective
        simp [Away.isLocalizationElem, Away.val_mk, pow_one]
      rw [h1, projSpacePuncturedChartRingEquiv_lastOver]
    change algebraMap Ω'[X] (Localization.Away (Polynomial.X : Ω'[X]))
      (Polynomial.mapRingHom (projSpaceLineSliceEval d k c hck)
        (projSpacePuncturedChartRingEquiv Ω d k _)) ∉ q.asIdeal
    rw [hX, Polynomial.coe_mapRingHom, Polynomial.map_X]
    exact fun hmem ↦ q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
      (IsLocalization.Away.algebraMap_isUnit (Polynomial.X : Ω'[X])))

/-- Compatibility of `projSpaceLineSliceOverlap` with `projSpaceLineSliceChart0`. -/
@[reassoc (attr := simp)] theorem projSpaceLineSliceOverlap_comp_ι {Ω Ω' : Type u} [Field Ω]
    [Field Ω'] [Algebra Ω Ω'] (d : ℕ) (k : Fin d) (c : Fin d → Ω') (hck : c k = 1) :
    projSpaceLineSliceOverlap d k c hck ≫
        (projSpacePuncturedExcisionSquare Ω d).openComplPullback.ι =
      Spec.map (CommRingCat.ofHom
          (algebraMap Ω'[X] (Localization.Away (Polynomial.X : Ω'[X])))) ≫
        projSpaceLineSliceChart0 d k c hck :=
  IsOpenImmersion.lift_fac _ _ _

end ProjLineSlice

/-! ### 2. Algebraic Hyperplane-Gysin Stabilization and Block-Diagonal Whitney Sum -/
section EquivHyperplaneGysinAlgebra

/-- **Chern-class rank stabilization $c_k(E_N \oplus 1) = c_k(E_N)$**: given projective-bundle
bases of ranks $N$ and $N + 1$ linked by a hyperplane restriction $i^*$ and an additive
pushforward $j_*$ satisfying $j_*(i^*(z)) = \xi_{N+1} \cdot z$, the Grothendieck Chern classes
stabilize identically. -/
theorem grothendieckChern_eq_of_hyperplaneGysin {A B B₁ : Type u} [CommRing A] [CommRing B]
    [CommRing B₁] {N : ℕ} {π : A →+* B} {π₁ : A →+* B₁} {iStar : B₁ →+* B}
    (hcomp : iStar.comp π₁ = π) {ξ : B} {ξ₁ : B₁} (hξ : iStar ξ₁ = ξ)
    (hB : IsProjBundleBasis π ξ N) (hB₁ : IsProjBundleBasis π₁ ξ₁ (N + 1))
    (jPush : B →+ B₁) (hproj : ∀ z : B₁, jPush (iStar z) = ξ₁ * z) (k : ℕ) :
    grothendieckChern hB₁ k = grothendieckChern hB k := by
  let P : B₁ := ξ₁ ^ N + ∑ j ∈ Finset.Icc 1 N,
    (-1 : B₁) ^ j * π₁ (grothendieckChern hB j) * ξ₁ ^ (N - j)
  have hiP : iStar P = 0 := by
    dsimp only [P]; rw [map_add, map_pow, hξ, map_sum]
    have hsum : ∑ j ∈ Finset.Icc 1 N,
        iStar ((-1 : B₁) ^ j * π₁ (grothendieckChern hB j) * ξ₁ ^ (N - j)) =
        ∑ j ∈ Finset.Icc 1 N, (-1 : B) ^ j * π (grothendieckChern hB j) * ξ ^ (N - j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hξ, ← RingHom.comp_apply, hcomp]
    rw [hsum]; exact grothendieckChern_relation hB
  have hfac : ξ₁ * P = 0 := by rw [← hproj P, hiP, map_zero]
  exact congrFun (grothendieckChern_stabilize hB₁ (grothendieckChern_zero hB)
    (fun j hj ↦ grothendieckChern_eq_zero_of_lt hB hj) hfac) k

/-- **Top Chern-class vanishing $c_{N+1}(E_N \oplus 1) = 0$** under hyperplane-Gysin rank
stabilization. -/
theorem grothendieckChern_top_eq_zero_of_hyperplaneGysin {A B B₁ : Type u} [CommRing A]
    [CommRing B] [CommRing B₁] {N : ℕ} {π : A →+* B} {π₁ : A →+* B₁} {iStar : B₁ →+* B}
    (hcomp : iStar.comp π₁ = π) {ξ : B} {ξ₁ : B₁} (hξ : iStar ξ₁ = ξ)
    (hB : IsProjBundleBasis π ξ N) (hB₁ : IsProjBundleBasis π₁ ξ₁ (N + 1))
    (jPush : B →+ B₁) (hproj : ∀ z : B₁, jPush (iStar z) = ξ₁ * z) :
    grothendieckChern hB₁ (N + 1) = 0 :=
  (grothendieckChern_eq_of_hyperplaneGysin hcomp hξ hB hB₁ jPush hproj (N + 1)).trans
    (grothendieckChern_eq_zero_of_lt hB (Nat.lt_succ_self N))

/-- **Whitney sum formula $c_{k+1}(E_N \oplus L) = c_{k+1}(E_N) + c_1(L) c_k(E_N)$**: given
projective-bundle bases of ranks $N$ and $N + 1$ linked by a hyperplane restriction $i^*$ and an
additive pushforward $j_*$ satisfying $j_*(i^*(z)) = (\xi_{N+1} - \pi_{N+1}^* c_1(L)) \cdot z$,
the Grothendieck Chern classes satisfy the block-diagonal Whitney sum law. -/
theorem grothendieckChern_whitney_sum_of_hyperplaneGysin {A B B₁ : Type u} [CommRing A]
    [CommRing B] [CommRing B₁] {N : ℕ} {π : A →+* B} {π₁ : A →+* B₁} {iStar : B₁ →+* B}
    (hcomp : iStar.comp π₁ = π) {ξ : B} {ξ₁ : B₁} (hξ : iStar ξ₁ = ξ) (c1L : A)
    (hB : IsProjBundleBasis π ξ N) (hB₁ : IsProjBundleBasis π₁ ξ₁ (N + 1))
    (jPush : B →+ B₁) (hproj : ∀ z : B₁, jPush (iStar z) = (ξ₁ - π₁ c1L) * z) (k : ℕ) :
    grothendieckChern hB₁ (k + 1) =
      grothendieckChern hB (k + 1) + c1L * grothendieckChern hB k := by
  let c := grothendieckChern hB
  let d : ℕ → A := fun m ↦ match m with | 0 => 1 | r + 1 => c (r + 1) + c1L * c r
  let P : B₁ := ξ₁ ^ N + ∑ j ∈ Finset.Icc 1 N, (-1 : B₁) ^ j * π₁ (c j) * ξ₁ ^ (N - j)
  have hiP : iStar P = 0 := by
    dsimp only [P, c]; rw [map_add, map_pow, hξ, map_sum]
    have hsum : ∑ j ∈ Finset.Icc 1 N,
        iStar ((-1 : B₁) ^ j * π₁ (grothendieckChern hB j) * ξ₁ ^ (N - j)) =
        ∑ j ∈ Finset.Icc 1 N, (-1 : B) ^ j * π (grothendieckChern hB j) * ξ ^ (N - j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, map_mul, map_pow, map_neg, map_one, map_pow, hξ, ← RingHom.comp_apply, hcomp]
    rw [hsum]; exact grothendieckChern_relation hB
  have hfac : (ξ₁ - π₁ c1L) * P = 0 := by rw [← hproj P, hiP, map_zero]
  have hrel : ξ₁ ^ (N + 1) + ∑ m ∈ Finset.Icc 1 (N + 1),
      (-1 : B₁) ^ m * π₁ (d m) * ξ₁ ^ (N + 1 - m) = 0 := by
    have hsum_d : ∑ m ∈ Finset.Icc 1 (N + 1),
        (-1 : B₁) ^ m * π₁ (d m) * ξ₁ ^ (N + 1 - m) =
        (∑ m ∈ Finset.Icc 1 N, (-1 : B₁) ^ m * π₁ (c m) * ξ₁ ^ (N + 1 - m)) -
          π₁ c1L * (ξ₁ ^ N + ∑ j ∈ Finset.Icc 1 N,
            (-1 : B₁) ^ j * π₁ (c j) * ξ₁ ^ (N - j)) := by
      have h1 : ∑ m ∈ Finset.Icc 1 (N + 1), (-1 : B₁) ^ m * π₁ (d m) * ξ₁ ^ (N + 1 - m) =
          ∑ r ∈ Finset.range (N + 1),
            (-1 : B₁) ^ (r + 1) * π₁ (c (r + 1) + c1L * c r) * ξ₁ ^ (N - r) := by
        refine Finset.sum_bij (fun m _ ↦ m - 1) (fun m hm ↦ Finset.mem_range.mpr (by
          have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2; omega))
          (fun m₁ hm₁ m₂ hm₂ h ↦ by
            have := (Finset.mem_Icc.mp hm₁).1; have := (Finset.mem_Icc.mp hm₂).1; omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
          fun m hm ↦ by
            have h1 := (Finset.mem_Icc.mp hm).1
            obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
            simp [d]
      rw [h1]
      have hsplit : ∑ r ∈ Finset.range (N + 1),
            (-1 : B₁) ^ (r + 1) * π₁ (c (r + 1) + c1L * c r) * ξ₁ ^ (N - r) =
          (∑ r ∈ Finset.range (N + 1), (-1 : B₁) ^ (r + 1) * π₁ (c (r + 1)) * ξ₁ ^ (N - r)) +
          (∑ r ∈ Finset.range (N + 1),
            (-1 : B₁) ^ (r + 1) * π₁ (c1L * c r) * ξ₁ ^ (N - r)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [map_add]; ring
      rw [hsplit]
      have hA : ∑ r ∈ Finset.range (N + 1),
            (-1 : B₁) ^ (r + 1) * π₁ (c (r + 1)) * ξ₁ ^ (N - r) =
          ∑ m ∈ Finset.Icc 1 N, (-1 : B₁) ^ m * π₁ (c m) * ξ₁ ^ (N + 1 - m) := by
        rw [Finset.sum_range_succ]
        have hcN : c (N + 1) = 0 := grothendieckChern_eq_zero_of_lt hB (Nat.lt_succ_self N)
        rw [hcN, map_zero, mul_zero, zero_mul, add_zero]
        refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by
          have := Finset.mem_range.mp hr; omega⟩) (fun _ _ _ _ h ↦ by omega)
          (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by
            have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2; omega), by
            have := (Finset.mem_Icc.mp hm).1; omega⟩) fun r _ ↦ by simp
      have hB : ∑ r ∈ Finset.range (N + 1),
            (-1 : B₁) ^ (r + 1) * π₁ (c1L * c r) * ξ₁ ^ (N - r) =
          -(π₁ c1L * (ξ₁ ^ N + ∑ j ∈ Finset.Icc 1 N,
            (-1 : B₁) ^ j * π₁ (c j) * ξ₁ ^ (N - j))) := by
        rw [Finset.sum_range_succ']
        have hc0 : c 0 = 1 := grothendieckChern_zero hB
        have htail : ∑ r ∈ Finset.range N,
              (-1 : B₁) ^ (r + 1 + 1) * π₁ (c1L * c (r + 1)) * ξ₁ ^ (N - (r + 1)) =
            -(π₁ c1L * ∑ j ∈ Finset.Icc 1 N, (-1 : B₁) ^ j * π₁ (c j) * ξ₁ ^ (N - j)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun r _ ↦ r + 1) (fun r hr ↦ Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hr; omega⟩) (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by
              have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega), by
              have := (Finset.mem_Icc.mp hj).1; omega⟩) fun r _ ↦ by
              rw [map_mul, pow_succ (-1 : B₁) (r + 1)]; ring
        rw [htail, hc0, mul_one, Nat.sub_zero, pow_one]; ring
      rw [hA, hB, sub_eq_add_neg]
    rw [hsum_d]
    have hmul : ξ₁ * P = ξ₁ ^ (N + 1) +
        ∑ m ∈ Finset.Icc 1 N, (-1 : B₁) ^ m * π₁ (c m) * ξ₁ ^ (N + 1 - m) := by
      dsimp only [P]; rw [mul_add, ← pow_succ', Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
      rw [show N + 1 - m = (N - m) + 1 by omega, pow_succ]; ring
    calc ξ₁ ^ (N + 1) + ((∑ m ∈ Finset.Icc 1 N,
            (-1 : B₁) ^ m * π₁ (c m) * ξ₁ ^ (N + 1 - m)) - π₁ c1L * P)
        = (ξ₁ ^ (N + 1) + ∑ m ∈ Finset.Icc 1 N,
            (-1 : B₁) ^ m * π₁ (c m) * ξ₁ ^ (N + 1 - m)) - π₁ c1L * P := by ring
      _ = ξ₁ * P - π₁ c1L * P := by rw [hmul]
      _ = (ξ₁ - π₁ c1L) * P := by ring
      _ = 0 := hfac
  have huniq := grothendieckChern_unique hB₁ rfl (fun m hm ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
    change grothendieckChern hB (r + 1) + c1L * grothendieckChern hB r = 0
    rw [grothendieckChern_eq_zero_of_lt hB (by omega),
      grothendieckChern_eq_zero_of_lt hB (by omega), mul_zero, add_zero]) hrel
  exact (congrFun huniq (k + 1)).symm

/-- **Top Chern class $c_{N+1}(E_N \oplus L) = c_1(L) c_N(E_N)$** from block-diagonal Whitney
sum. -/
theorem grothendieckChern_top_of_hyperplaneGysin {A B B₁ : Type u} [CommRing A] [CommRing B]
    [CommRing B₁] {N : ℕ} {π : A →+* B} {π₁ : A →+* B₁} {iStar : B₁ →+* B}
    (hcomp : iStar.comp π₁ = π) {ξ : B} {ξ₁ : B₁} (hξ : iStar ξ₁ = ξ) (c1L : A)
    (hB : IsProjBundleBasis π ξ N) (hB₁ : IsProjBundleBasis π₁ ξ₁ (N + 1))
    (jPush : B →+ B₁) (hproj : ∀ z : B₁, jPush (iStar z) = (ξ₁ - π₁ c1L) * z) :
    grothendieckChern hB₁ (N + 1) = c1L * grothendieckChern hB N := by
  rw [grothendieckChern_whitney_sum_of_hyperplaneGysin hcomp hξ c1L hB hB₁ jPush hproj N,
    grothendieckChern_eq_zero_of_lt hB (Nat.lt_succ_self N), zero_add]

end EquivHyperplaneGysinAlgebra

/-! ### 3. Relative Cohomology Pullback and Open-Immersion Excision -/
section RelativePullback

/-- Canonical comparison $\mathbb{Z}[f^*(-)] \to f^* \mathbb{Z}[-]$ for any morphism
$f : X \to Y$ of schemes. -/
@[expose] def smallEtaleFreeYonedaToPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.smallEtaleBaseChange ⋙ freeYonedaSheafFunctor X.smallEtaleTopology ⟶
      freeYonedaSheafFunctor Y.smallEtaleTopology ⋙ f.smallEtalePullback AddCommGrpCat.{u} :=
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  f.smallEtaleBaseChange.freeYonedaSheafToSheafPullback Y.smallEtaleTopology X.smallEtaleTopology

private lemma smallEtaleFreeYonedaToPullback_sec {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Etale) :
    freeYonedaSheafSectionsEquiv X.smallEtaleTopology (f.smallEtaleBaseChange.obj W)
        ((f.smallEtalePullback AddCommGrpCat.{u}).obj
          ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj W))
        ((smallEtaleFreeYonedaToPullback f).app W) =
      ((f.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj W)).hom.app (op W)
        (freeYonedaSheafSectionsEquiv Y.smallEtaleTopology W
          ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj W) (𝟙 _)) := by
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  rw [f.smallEtaleAdjunction_def AddCommGrpCat.{u}]
  exact Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
    Y.smallEtaleTopology X.smallEtaleTopology f.smallEtaleBaseChange W

/-- Comparison morphism $\mathbb{Z}_{V_X, U_X} \to f^* \mathbb{Z}_{V_Y, U_Y}$ of relative free
abelian sheaves induced by a morphism $f : X \to Y$ and a commuting square $(u, v)$ from
$i_X : U_X \to V_X$ to $f^* i_Y : f^* U_Y \to f^* V_Y$. -/
@[expose] def relativeFreeYonedaPullbackHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y) :
    relativeFreeYonedaSheaf X.smallEtaleTopology i_X ⟶
      (f.smallEtalePullback AddCommGrpCat.{u}).obj
        (relativeFreeYonedaSheaf Y.smallEtaleTopology i_Y) :=
  let c := smallEtaleFreeYonedaToPullback f
  let pb := f.smallEtalePullback AddCommGrpCat.{u}
  cokernel.desc ((freeYonedaSheafFunctor X.smallEtaleTopology).map i_X)
    ((freeYonedaSheafFunctor X.smallEtaleTopology).map v ≫ c.app V_Y ≫
      pb.map (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y))) <| by
    rw [← Functor.map_comp_assoc, w, Functor.map_comp_assoc]
    have hnat := c.naturality i_Y; dsimp only [Functor.comp_map] at hnat
    rw [reassoc_of% hnat, ← pb.map_comp, cokernel.condition, pb.map_zero, Limits.comp_zero,
      Limits.comp_zero]

/-- Compatibility of `relativeFreeYonedaPullbackHom` with `cokernel.π`. -/
@[reassoc (attr := simp)] theorem cokernel_π_relativeFreeYonedaPullbackHom {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y) :
    cokernel.π ((freeYonedaSheafFunctor X.smallEtaleTopology).map i_X) ≫
        relativeFreeYonedaPullbackHom f i_X i_Y u v w =
      (freeYonedaSheafFunctor X.smallEtaleTopology).map v ≫
        (smallEtaleFreeYonedaToPullback f).app V_Y ≫
        (f.smallEtalePullback AddCommGrpCat.{u}).map
          (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y)) :=
  cokernel.π_desc _ _ _

/-- Functorial pullback $H^q(V_Y, U_Y; F) \to+ H^q(V_X, U_X; K)$ on relative small-étale
cohomology along a morphism $f : X \to Y$, a square $(u, v)$, and a coefficient map
$\varphi : f^* F \to K$. -/
@[expose] def relativeH'Pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (f.smallEtalePullback AddCommGrpCat.{u}).obj F ⟶ K) (q : ℕ) :
    F.relativeH' i_Y q →+ K.relativeH' i_X q :=
  ((Ext.mk₀ (relativeFreeYonedaPullbackHom f i_X i_Y u v w)).precomp K (zero_add q)).comp <|
    ((Ext.mk₀ φ).postcomp _ (add_zero q)).comp <|
      (f.smallEtalePullback AddCommGrpCat.{u}).mapExtAddHom _ F q

/-- Explicit `Ext` formula for `relativeH'Pullback`. -/
lemma relativeH'Pullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (f.smallEtalePullback AddCommGrpCat.{u}).obj F ⟶ K) (q : ℕ) (x : F.relativeH' i_Y q) :
    relativeH'Pullback f i_X i_Y u v w φ q x =
      (Ext.mk₀ (relativeFreeYonedaPullbackHom f i_X i_Y u v w)).comp
        ((x.mapExactFunctor (f.smallEtalePullback AddCommGrpCat.{u})).comp
          (Ext.mk₀ φ) (add_zero q)) (zero_add q) := rfl

/-- Naturality of `relativeH'Pullback` with respect to restriction `Sheaf.relativeH'.map` on the
target scheme $Y$. -/
theorem relativeH'Pullback_map_right {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U_X V_X : X.Etale} {U_Y V_Y U_Y' V_Y' : Y.Etale} (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (i_Y' : U_Y' ⟶ V_Y') (a : U_Y' ⟶ U_Y) (b : V_Y' ⟶ V_Y) (hab : i_Y' ≫ b = a ≫ i_Y)
    (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y') (v : V_X ⟶ f.smallEtaleBaseChange.obj V_Y')
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y')
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (f.smallEtalePullback AddCommGrpCat.{u}).obj F ⟶ K) (q : ℕ) (x : F.relativeH' i_Y q) :
    relativeH'Pullback f i_X i_Y' u v w φ q (Sheaf.relativeH'.map F i_Y i_Y' a b hab q x) =
      relativeH'Pullback f i_X i_Y (u ≫ f.smallEtaleBaseChange.map a)
        (v ≫ f.smallEtaleBaseChange.map b)
        (by rw [← Category.assoc, w, Category.assoc, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, hab]) φ q x := by
  let pb := f.smallEtalePullback AddCommGrpCat.{u}
  let c := smallEtaleFreeYonedaToPullback f
  have hrel : relativeFreeYonedaPullbackHom f i_X i_Y' u v w ≫
        pb.map (relativeFreeYonedaSheafMap Y.smallEtaleTopology i_Y' i_Y a b hab) =
      relativeFreeYonedaPullbackHom f i_X i_Y (u ≫ f.smallEtaleBaseChange.map a)
        (v ≫ f.smallEtaleBaseChange.map b)
        (by rw [← Category.assoc, w, Category.assoc, Category.assoc, ← Functor.map_comp,
          ← Functor.map_comp, hab]) := by
    apply (cancel_epi (cokernel.π ((freeYonedaSheafFunctor X.smallEtaleTopology).map i_X))).mp
    rw [cokernel_π_relativeFreeYonedaPullbackHom_assoc, cokernel_π_relativeFreeYonedaPullbackHom,
      ← pb.map_comp, cokernel_π_relativeFreeYonedaSheafMap, pb.map_comp,
      ← Category.assoc (c.app V_Y')]
    have hnat := c.naturality b; dsimp only [Functor.comp_map] at hnat
    rw [← hnat, Category.assoc, ← Functor.map_comp_assoc]
  rw [relativeH'Pullback_apply, relativeH'Pullback_apply, Sheaf.relativeH'.map_apply,
    Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hrel,
    Ext.comp_assoc_of_third_deg_zero]

/-- Compatibility of `relativeH'Pullback` with forgetting support `toH'` and global small-étale
cohomology pullback. -/
theorem relativeH'Pullback_toH' {X Y : Scheme.{u}} (f : X ⟶ Y)
    {U_X : X.Etale} {U_Y : Y.Etale} (i_X : U_X ⟶ Scheme.Etale.mk (𝟙 X))
    (i_Y : U_Y ⟶ Scheme.Etale.mk (𝟙 Y)) (u : U_X ⟶ f.smallEtaleBaseChange.obj U_Y)
    (v : Scheme.Etale.mk (𝟙 X) ⟶ f.smallEtaleBaseChange.obj (Scheme.Etale.mk (𝟙 Y)))
    (w : i_X ≫ v = u ≫ f.smallEtaleBaseChange.map i_Y)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (φ : (f.smallEtalePullback AddCommGrpCat.{u}).obj F ⟶ K) (q : ℕ) (x : F.relativeH' i_Y q) :
    (K.cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal X)).hom
        (Sheaf.relativeH'.toH' K i_X q (relativeH'Pullback f i_X i_Y u v w φ q x)) =
      Sheaf.H.map φ q (f.smallEtaleCohomologyPullback F q
        ((F.cohomologyPresheafObjIsoH q (Scheme.Etale.mkIdTerminal Y)).hom
          (Sheaf.relativeH'.toH' F i_Y q x))) := by
  let TX := Scheme.Etale.mk (𝟙 X); let TY := Scheme.Etale.mk (𝟙 Y)
  let hTX := Scheme.Etale.mkIdTerminal X; let hTY := Scheme.Etale.mkIdTerminal Y
  let pb := f.smallEtalePullback AddCommGrpCat.{u}
  let adj := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let c := smallEtaleFreeYonedaToPullback f
  have hconst : hTX.freeYonedaSheafIsoConstant.inv ≫
        (freeYonedaSheafFunctor X.smallEtaleTopology).map v ≫ c.app TY =
      f.smallEtaleConstantSheafComparison ≫ pb.map hTY.freeYonedaSheafIsoConstant.inv := by
    have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
        Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
      f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
    rw [Scheme.Hom.smallEtaleConstantSheafComparison_def]
    let Z0 : AddCommGrpCat.{u} := AddCommGrpCat.of (ULift.{u} ℤ)
    let cX := (Functor.const X.Etaleᵒᵖ).obj Z0
    let cY := (Functor.const Y.Etaleᵒᵖ).obj Z0
    let P := f.smallEtaleBaseChange.sheafPullback AddCommGrpCat.{u} Y.smallEtaleTopology
      X.smallEtaleTopology
    let adjC := f.smallEtaleBaseChange.sheafAdjunctionContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology
    let G := P.obj ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj TY)
    apply ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} hTX).homEquiv Z0 G).injective
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
    let lhs1 : (freeYonedaSheafFunctor X.smallEtaleTopology).obj TX ⟶ G :=
      (freeYonedaSheafFunctor X.smallEtaleTopology).map v ≫ c.app TY
    have hlhs : AddCommGrpCat.uliftZMultiplesAddEquiv _
        ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} hTX).homEquiv Z0 G
          (hTX.freeYonedaSheafIsoConstant.inv ≫ lhs1)) =
        G.obj.map v.op ((adjC.unit.app _).hom.app (op TY)
          (freeYonedaSheafSectionsEquiv Y.smallEtaleTopology TY _ (𝟙 _))) := by
      rw [hTX.freeYonedaSheafSectionsEquiv_inv_comp G lhs1]
      dsimp only [lhs1, c, smallEtaleFreeYonedaToPullback]
      rw [freeYonedaSheafSectionsEquiv_naturality_left]
      exact congrArg (G.obj.map v.op)
        (Functor.freeYonedaSheafSectionsEquiv_freeYonedaSheafToSheafPullback_app
          Y.smallEtaleTopology X.smallEtaleTopology f.smallEtaleBaseChange TY)
    refine hlhs.trans (Eq.symm ?_)
    have h1 := hTY.freeYonedaSheafSectionsEquiv_inv_comp
      ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj TY) (𝟙 _)
    rw [Category.comp_id] at h1
    have hunit := ConcreteCategory.congr_hom (NatTrans.congr_app
      (f.smallEtaleBaseChange.whiskerLeft_toSheafify_comp_sheafPullbackConstantSheafIso_inv
        AddCommGrpCat.{u} Y.smallEtaleTopology X.smallEtaleTopology Z0) (op TY)) (ULift.up 1)
    have hto := ConcreteCategory.congr_hom ((toSheafify X.smallEtaleTopology cX).naturality v.op)
      (ULift.up 1)
    let fConst := (f.smallEtaleBaseChange.sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology Z0).inv
    have hnat := ConcreteCategory.congr_hom
      ((fConst ≫ P.map hTY.freeYonedaSheafIsoConstant.inv).hom.naturality v.op)
      ((toSheafify X.smallEtaleTopology cX).app (op (f.smallEtaleBaseChange.obj TY)) (ULift.up 1))
    have hunat := ConcreteCategory.congr_hom
      (congrArg (fun α ↦ α.hom.app (op TY))
        (adjC.unit.naturality hTY.freeYonedaSheafIsoConstant.inv))
      ((toSheafify Y.smallEtaleTopology cY).app (op TY) (ULift.up 1))
    change ((fConst ≫ P.map hTY.freeYonedaSheafIsoConstant.inv).hom.app (op TX)
      ((toSheafify X.smallEtaleTopology cX).app (op TX) (ULift.up 1))) = _
    refine (congrArg _ hto).trans <| (ConcreteCategory.comp_apply ..).symm.trans <|
      hnat.trans <| (ConcreteCategory.comp_apply ..).trans <|
      congrArg (G.obj.map v.op) <| (ConcreteCategory.comp_apply ..).trans <|
      (congrArg ((P.map hTY.freeYonedaSheafIsoConstant.inv).hom.app _) hunit).trans <|
      (ConcreteCategory.comp_apply ..).symm.trans <| hunat.symm.trans <|
      (ConcreteCategory.comp_apply ..).trans <|
        congrArg ((adjC.unit.app _).hom.app (op TY)) h1
  have htoK : (Sheaf.relativeH'.toH' K i_X q (relativeH'Pullback f i_X i_Y u v w φ q x) :
        Ext ((freeYonedaSheafFunctor X.smallEtaleTopology).obj TX) K q) =
      (Ext.mk₀ (cokernel.π ((freeYonedaSheafFunctor X.smallEtaleTopology).map i_X))).comp
        (relativeH'Pullback f i_X i_Y u v w φ q x) (zero_add q) :=
    Sheaf.relativeH'.H'AddEquivExt_toH' K i_X (relativeH'Pullback f i_X i_Y u v w φ q x)
  have htoF : (Sheaf.relativeH'.toH' F i_Y q x :
        Ext ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj TY) F q) =
      (Ext.mk₀ (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y))).comp
        x (zero_add q) :=
    Sheaf.relativeH'.H'AddEquivExt_toH' F i_Y x
  rw [Sheaf.cohomologyPresheafObjIsoH_hom_apply, Sheaf.cohomologyPresheafObjIsoH_hom_apply,
    htoK, htoF, relativeH'Pullback_apply, Scheme.Hom.smallEtaleCohomologyPullback_apply,
    Sheaf.H.map_apply]
  have hL_eq : hTX.freeYonedaSheafIsoConstant.inv ≫
        cokernel.π ((freeYonedaSheafFunctor X.smallEtaleTopology).map i_X) ≫
        relativeFreeYonedaPullbackHom f i_X i_Y u v w =
      f.smallEtaleConstantSheafComparison ≫
        pb.map (hTY.freeYonedaSheafIsoConstant.inv ≫
          cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y)) := by
    rw [cokernel_π_relativeFreeYonedaPullbackHom, ← Category.assoc, ← Category.assoc,
      Category.assoc hTX.freeYonedaSheafIsoConstant.inv, hconst, Category.assoc, pb.map_comp]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (pb.map _)),
    Ext.mk₀_comp_mk₀, ← pb.map_comp, ← Ext.comp_assoc_of_second_deg_zero
      (Ext.mk₀ f.smallEtaleConstantSheafComparison), Ext.mk₀_comp_mk₀, ← hL_eq,
    ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ hTX.freeYonedaSheafIsoConstant.inv),
    Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ _), Ext.mk₀_comp_mk₀,
    Category.assoc, Ext.comp_assoc_of_third_deg_zero]

private def smallEtalePushforwardCompIsoAb {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    g.smallEtalePushforward AddCommGrpCat.{u} ⋙ f.smallEtalePushforward AddCommGrpCat.{u} ≅
      (g ≫ f).smallEtalePushforward AddCommGrpCat.{u} :=
  NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun U ↦ F.obj.mapIso ((Scheme.Hom.smallEtaleBaseChangeComp g f).app
        U.unop).op) (fun {_ _} h ↦ ((F.obj.map_comp _ _).symm.trans
          (congrArg (fun k ↦ F.obj.map k.op)
            ((Scheme.Hom.smallEtaleBaseChangeComp g f).hom.naturality h.unop).symm)).trans
          (F.obj.map_comp _ _)))
    (fun {_ _} α ↦ Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦
      (α.hom.naturality ((Scheme.Hom.smallEtaleBaseChangeComp g f).hom.app U.unop).op).symm)

/-- Canonical pullback composition isomorphism $g^* \circ f^* \cong (f \circ g)^*$ on abelian
small-étale sheaves (for $g : Z \to X$ and $f : X \to Y$). -/
def smallEtalePullbackCompIsoAb {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y) :
    f.smallEtalePullback AddCommGrpCat.{u} ⋙ g.smallEtalePullback AddCommGrpCat.{u} ≅
      (g ≫ f).smallEtalePullback AddCommGrpCat.{u} :=
  (((f.smallEtaleAdjunction AddCommGrpCat.{u}).comp
    (g.smallEtaleAdjunction AddCommGrpCat.{u})).ofNatIsoRight
      (smallEtalePushforwardCompIsoAb g f)).leftAdjointUniq
    ((g ≫ f).smallEtaleAdjunction AddCommGrpCat.{u})

/-- `smallEtalePullbackCompIsoAb` is characterized on free Yoneda sheaves by compatibility with
`smallEtaleFreeYonedaToPullback` and `Scheme.Hom.smallEtaleBaseChangeComp`. -/
theorem freeYonedaSheafToSheafPullback_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    (W : Y.Etale) :
    (freeYonedaSheafFunctor Z.smallEtaleTopology).map
        ((Scheme.Hom.smallEtaleBaseChangeComp g f).hom.app W) ≫
      (smallEtaleFreeYonedaToPullback g).app (f.smallEtaleBaseChange.obj W) ≫
      (g.smallEtalePullback AddCommGrpCat.{u}).map ((smallEtaleFreeYonedaToPullback f).app W) ≫
      (smallEtalePullbackCompIsoAb g f).hom.app
        ((freeYonedaSheafFunctor Y.smallEtaleTopology).obj W) =
      (smallEtaleFreeYonedaToPullback (g ≫ f)).app W := by
  have _ : (g.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint :=
    g.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : (f.smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology X.smallEtaleTopology).IsRightAdjoint :=
    f.instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  have _ : ((g ≫ f).smallEtaleBaseChange.sheafPushforwardContinuous AddCommGrpCat.{u}
      Y.smallEtaleTopology Z.smallEtaleTopology).IsRightAdjoint :=
    (g ≫ f).instIsRightAdjointSmallEtalePushforward AddCommGrpCat.{u}
  let eBC := Scheme.Hom.smallEtaleBaseChangeComp g f
  let adjF := f.smallEtaleAdjunction AddCommGrpCat.{u}
  let adjG := g.smallEtaleAdjunction AddCommGrpCat.{u}
  let adjGF := (g ≫ f).smallEtaleAdjunction AddCommGrpCat.{u}
  let ePF := smallEtalePushforwardCompIsoAb g f
  let ePB := smallEtalePullbackCompIsoAb g f
  let FW := (freeYonedaSheafFunctor Y.smallEtaleTopology).obj W
  let sW := freeYonedaSheafSectionsEquiv Y.smallEtaleTopology W FW (𝟙 FW)
  apply (freeYonedaSheafSectionsEquiv Z.smallEtaleTopology ((g ≫ f).smallEtaleBaseChange.obj W)
    _).injective
  rw [freeYonedaSheafSectionsEquiv_naturality_left, freeYonedaSheafSectionsEquiv_naturality_right]
  dsimp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  rw [smallEtaleFreeYonedaToPullback_sec g (f.smallEtaleBaseChange.obj W),
    smallEtaleFreeYonedaToPullback_sec (g ≫ f) W]
  have hnatG := ConcreteCategory.congr_hom
    (congrArg (fun τ ↦ τ.hom.app (op (f.smallEtaleBaseChange.obj W)))
      (adjG.unit.naturality ((smallEtaleFreeYonedaToPullback f).app W)))
    (freeYonedaSheafSectionsEquiv X.smallEtaleTopology (f.smallEtaleBaseChange.obj W) _ (𝟙 _))
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.smallEtalePushforward_map_hom_app] at hnatG
  have hsecF : ((smallEtaleFreeYonedaToPullback f).app W).hom.app
        (op (f.smallEtaleBaseChange.obj W))
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology (f.smallEtaleBaseChange.obj W) _
          (𝟙 _)) = (adjF.unit.app FW).hom.app (op W) sW := by
    rw [← freeYonedaSheafSectionsEquiv_naturality_right, Category.id_comp]
    exact smallEtaleFreeYonedaToPullback_sec f W
  have hmid : (((g.smallEtalePullback AddCommGrpCat.{u}).map
          ((smallEtaleFreeYonedaToPullback f).app W)).hom.app
        (op (g.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj W))) ≫
      (ePB.hom.app FW).hom.app (op (g.smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj W))))
        ((adjG.unit.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj
            (f.smallEtaleBaseChange.obj W))).hom.app (op (f.smallEtaleBaseChange.obj W))
          (freeYonedaSheafSectionsEquiv X.smallEtaleTopology (f.smallEtaleBaseChange.obj W)
            ((freeYonedaSheafFunctor X.smallEtaleTopology).obj (f.smallEtaleBaseChange.obj W))
            (𝟙 _))) =
      ((adjF.comp adjG).unit.app FW ≫
        ((g.smallEtalePushforward AddCommGrpCat.{u} ⋙
          f.smallEtalePushforward AddCommGrpCat.{u}).map (ePB.hom.app FW))).hom.app (op W) sW :=
    (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg ((ePB.hom.app FW).hom.app _) (hnatG.symm.trans
        (congrArg ((adjG.unit.app _).hom.app _) hsecF))
  have hsheaf : ((adjF.comp adjG).unit.app FW ≫
        ((g.smallEtalePushforward AddCommGrpCat.{u} ⋙
          f.smallEtalePushforward AddCommGrpCat.{u}).map (ePB.hom.app FW))) ≫
        ePF.hom.app ((g ≫ f).smallEtalePullback AddCommGrpCat.{u} |>.obj FW) =
      adjGF.unit.app FW := by
    have htri := Adjunction.homEquiv_leftAdjointUniq_hom_app
      ((adjF.comp adjG).ofNatIsoRight ePF) adjGF FW
    rw [Adjunction.homEquiv_unit] at htri
    change ((adjF.comp adjG).unit.app FW ≫ ePF.hom.app _) ≫
        ((g ≫ f).smallEtalePushforward AddCommGrpCat.{u}).map (ePB.hom.app FW) =
      adjGF.unit.app FW at htri
    rw [Category.assoc, ePF.hom.naturality (ePB.hom.app FW), ← Category.assoc]
    exact htri
  have happ := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app (op W)) hsheaf) sW
  exact (congrArg (((g ≫ f).smallEtalePullback AddCommGrpCat.{u} |>.obj FW).obj.map
    (eBC.hom.app W).op) hmid).trans ((ConcreteCategory.comp_apply _ _ sW).symm.trans happ)

/-- Composition functoriality of `relativeH'Pullback` along $g : Z \to X$ and $f : X \to Y$. -/
theorem relativeH'Pullback_comp {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
    {U_Z V_Z : Z.Etale} {U_X V_X : X.Etale} {U_Y V_Y : Y.Etale}
    (i_Z : U_Z ⟶ V_Z) (i_X : U_X ⟶ V_X) (i_Y : U_Y ⟶ V_Y)
    (u_X : U_X ⟶ f.smallEtaleBaseChange.obj U_Y) (v_X : V_X ⟶ f.smallEtaleBaseChange.obj V_Y)
    (w_X : i_X ≫ v_X = u_X ≫ f.smallEtaleBaseChange.map i_Y)
    (u_Z : U_Z ⟶ g.smallEtaleBaseChange.obj U_X) (v_Z : V_Z ⟶ g.smallEtaleBaseChange.obj V_X)
    (w_Z : i_Z ≫ v_Z = u_Z ≫ g.smallEtaleBaseChange.map i_X)
    {F : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {K : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {L : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}}
    (φ_f : (f.smallEtalePullback AddCommGrpCat.{u}).obj F ⟶ K)
    (φ_g : (g.smallEtalePullback AddCommGrpCat.{u}).obj K ⟶ L)
    (q : ℕ) (x : F.relativeH' i_Y q) :
    relativeH'Pullback g i_Z i_X u_Z v_Z w_Z φ_g q
        (relativeH'Pullback f i_X i_Y u_X v_X w_X φ_f q x) =
      relativeH'Pullback (g ≫ f) i_Z i_Y
        (u_Z ≫ g.smallEtaleBaseChange.map u_X ≫
          (Scheme.Hom.smallEtaleBaseChangeComp g f).inv.app U_Y)
        (v_Z ≫ g.smallEtaleBaseChange.map v_X ≫
          (Scheme.Hom.smallEtaleBaseChangeComp g f).inv.app V_Y)
        (by
          rw [← Category.assoc, w_Z, Category.assoc, ← Functor.map_comp_assoc, w_X,
            Functor.map_comp_assoc, Category.assoc, Category.assoc]
          have hnat := (Scheme.Hom.smallEtaleBaseChangeComp g f).inv.naturality i_Y
          dsimp only [Functor.comp_map] at hnat; rw [hnat])
        ((smallEtalePullbackCompIsoAb g f).inv.app F ≫
          (g.smallEtalePullback AddCommGrpCat.{u}).map φ_f ≫ φ_g) q x := by
  let pbF := f.smallEtalePullback AddCommGrpCat.{u}
  let pbG := g.smallEtalePullback AddCommGrpCat.{u}
  let pbGF := (g ≫ f).smallEtalePullback AddCommGrpCat.{u}
  let ePB := smallEtalePullbackCompIsoAb g f
  let eBC := Scheme.Hom.smallEtaleBaseChangeComp g f
  let u_GF := u_Z ≫ g.smallEtaleBaseChange.map u_X ≫ eBC.inv.app U_Y
  let v_GF := v_Z ≫ g.smallEtaleBaseChange.map v_X ≫ eBC.inv.app V_Y
  have w_GF : i_Z ≫ v_GF = u_GF ≫ (g ≫ f).smallEtaleBaseChange.map i_Y := by
    dsimp only [u_GF, v_GF]
    rw [← Category.assoc, w_Z, Category.assoc, ← Functor.map_comp_assoc, w_X,
      Functor.map_comp_assoc, Category.assoc, Category.assoc]
    have hnat := eBC.inv.naturality i_Y; dsimp only [Functor.comp_map] at hnat; rw [hnat]
  have hrel : relativeFreeYonedaPullbackHom g i_Z i_X u_Z v_Z w_Z ≫
        pbG.map (relativeFreeYonedaPullbackHom f i_X i_Y u_X v_X w_X) ≫
        ePB.hom.app (relativeFreeYonedaSheaf Y.smallEtaleTopology i_Y) =
      relativeFreeYonedaPullbackHom (g ≫ f) i_Z i_Y u_GF v_GF w_GF := by
    apply (cancel_epi (cokernel.π ((freeYonedaSheafFunctor Z.smallEtaleTopology).map i_Z))).mp
    rw [cokernel_π_relativeFreeYonedaPullbackHom_assoc, cokernel_π_relativeFreeYonedaPullbackHom,
      ← pbG.map_comp_assoc, cokernel_π_relativeFreeYonedaPullbackHom, pbG.map_comp, pbG.map_comp]
    have hnatC := (smallEtaleFreeYonedaToPullback g).naturality v_X
    dsimp only [Functor.comp_map] at hnatC
    have hnatE := ePB.hom.naturality
      (cokernel.π ((freeYonedaSheafFunctor Y.smallEtaleTopology).map i_Y))
    dsimp only [Functor.comp_map] at hnatE
    simp only [Category.assoc] at hnatE ⊢
    rw [hnatE, ← Category.assoc ((smallEtaleFreeYonedaToPullback g).app V_X), ← hnatC]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc,
      show v_Z ≫ g.smallEtaleBaseChange.map v_X = v_GF ≫ eBC.hom.app V_Y by
        dsimp only [v_GF]; simp [Category.assoc],
      Functor.map_comp_assoc]
    rw [reassoc_of% (freeYonedaSheafToSheafPullback_comp g f V_Y)]
  rw [relativeH'Pullback_apply, relativeH'Pullback_apply, relativeH'Pullback_apply]
  have hnatE := Ext.mapExactFunctor_comp_mk₀_natTransApp x ePB.hom
  rw [Ext.comp_mapExactFunctor] at hnatE
  have hmid : (x.mapExactFunctor pbF).mapExactFunctor pbG =
      (Ext.mk₀ (ePB.hom.app _)).comp
        ((x.mapExactFunctor pbGF).comp (Ext.mk₀ (ePB.inv.app F)) (add_zero q)) (zero_add q) :=
    calc (x.mapExactFunctor pbF).mapExactFunctor pbG
        = ((x.mapExactFunctor pbF).mapExactFunctor pbG).comp
            (Ext.mk₀ (ePB.hom.app F ≫ ePB.inv.app F)) (add_zero q) := by
          rw [Iso.hom_inv_id_app]; dsimp only [Functor.comp_obj]; rw [Ext.comp_mk₀_id]
      _ = (((x.mapExactFunctor pbF).mapExactFunctor pbG).comp
            (Ext.mk₀ (ePB.hom.app F)) (add_zero q)).comp
            (Ext.mk₀ (ePB.inv.app F)) (add_zero q) := by
          rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
      _ = (Ext.mk₀ (ePB.hom.app _)).comp
            ((x.mapExactFunctor pbGF).comp (Ext.mk₀ (ePB.inv.app F)) (add_zero q))
            (zero_add q) := by
          rw [hnatE, Ext.comp_assoc_of_third_deg_zero]
  let rG := relativeFreeYonedaPullbackHom g i_Z i_X u_Z v_Z w_Z
  let rF := relativeFreeYonedaPullbackHom f i_X i_Y u_X v_X w_X
  let pxGF := x.mapExactFunctor pbGF
  calc (Ext.mk₀ rG).comp ((((Ext.mk₀ rF).comp ((x.mapExactFunctor pbF).comp (Ext.mk₀ φ_f)
          (add_zero q)) (zero_add q)).mapExactFunctor pbG).comp (Ext.mk₀ φ_g) (add_zero q))
          (zero_add q)
      = (Ext.mk₀ rG).comp (((Ext.mk₀ (pbG.map rF)).comp
          (((x.mapExactFunctor pbF).mapExactFunctor pbG).comp (Ext.mk₀ (pbG.map φ_f)) (add_zero q))
          (zero_add q)).comp (Ext.mk₀ φ_g) (add_zero q)) (zero_add q) := by
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
          Ext.mapExactFunctor_mk₀]
    _ = ((Ext.mk₀ (rG ≫ pbG.map rF)).comp
          ((x.mapExactFunctor pbF).mapExactFunctor pbG) (zero_add q)).comp
          (Ext.mk₀ (pbG.map φ_f ≫ φ_g)) (add_zero q) := by
        rw [← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (pbG.map rF)),
          Ext.comp_assoc_of_third_deg_zero _ (Ext.mk₀ (pbG.map φ_f)) (Ext.mk₀ φ_g),
          Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ rG),
          ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ rG), Ext.mk₀_comp_mk₀]
    _ = ((Ext.mk₀ (rG ≫ pbG.map rF ≫ ePB.hom.app _)).comp
          (pxGF.comp (Ext.mk₀ (ePB.inv.app F)) (add_zero q)) (zero_add q)).comp
          (Ext.mk₀ (pbG.map φ_f ≫ φ_g)) (add_zero q) := by
        rw [hmid, ← Ext.comp_assoc_of_second_deg_zero (Ext.mk₀ (rG ≫ pbG.map rF)),
          Ext.mk₀_comp_mk₀, Category.assoc]
    _ = (Ext.mk₀ (relativeFreeYonedaPullbackHom (g ≫ f) i_Z i_Y u_GF v_GF w_GF)).comp
          (pxGF.comp (Ext.mk₀ (ePB.inv.app F ≫ pbG.map φ_f ≫ φ_g)) (add_zero q)) (zero_add q) := by
        rw [hrel, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
          Ext.mk₀_comp_mk₀]

private def etaleSheafRestrictAdjLocal {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) AddCommGrpCat.{u} ⊣
      j.smallEtalePushforward AddCommGrpCat.{u} :=
  (Adjunction.whiskerLeft AddCommGrpCat.{u}
    (etaleSheafRestrictSiteAdj j).op).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (fullyFaithfulSheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u})
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)

private def etaleSheafRestrictIsoPullbackLocal {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) AddCommGrpCat.{u} ≅
      j.smallEtalePullback AddCommGrpCat.{u} :=
  (etaleSheafRestrictAdjLocal j).leftAdjointUniq (j.smallEtaleAdjunction AddCommGrpCat.{u})

private def smallEtaleExtendByZeroFreeYonedaHomEquiv {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (W : U.Etale) (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    ((smallEtaleExtendByZero j).obj ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ⟶ G) ≃
      ((freeYonedaSheafFunctor X.smallEtaleTopology).obj
        (((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
          Over.forget (Scheme.Etale.mk j)).obj W) ⟶ G) :=
  ((smallEtaleExtendByZeroAdjunction j).homEquiv _ G).trans <|
    (Iso.homCongr (Iso.refl _)
      ((etaleSheafRestrictIsoPullbackLocal j).app G).symm).trans <|
      (freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _).toEquiv.trans
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology _ G).toEquiv.symm

private lemma smallEtaleExtendByZeroFreeYonedaHomEquiv_naturality {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (W : U.Etale) {G₁ G₂ : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (f : G₁ ⟶ G₂)
    (g : (smallEtaleExtendByZero j).obj
      ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ⟶ G₁) :
    smallEtaleExtendByZeroFreeYonedaHomEquiv j W G₂ (g ≫ f) =
      smallEtaleExtendByZeroFreeYonedaHomEquiv j W G₁ g ≫ f := by
  let sU := U.smallEtaleTopology; let sX := X.smallEtaleTopology; let Ab := AddCommGrpCat.{u}
  let W_X : X.Etale := ((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
    Over.forget (Scheme.Etale.mk j)).obj W
  let adj0 := smallEtaleExtendByZeroAdjunction j
  let eR := etaleSheafRestrictIsoPullbackLocal j
  apply (freeYonedaSheafSectionsEquiv sX W_X G₂).injective
  let u := adj0.homEquiv ((freeYonedaSheafFunctor sU).obj W) G₁ g
  have h1 : adj0.homEquiv _ G₂ (g ≫ f) ≫ eR.inv.app G₂ =
      (u ≫ eR.inv.app G₁) ≫ ((Scheme.Etale.mk j).sheafRestrict Ab).map f :=
    (congrArg (· ≫ eR.inv.app G₂) (adj0.homEquiv_naturality_right g f)).trans <|
      (Category.assoc u _ (eR.inv.app G₂)).trans <|
        (congrArg (u ≫ ·) (eR.inv.naturality f)).trans (Category.assoc u (eR.inv.app G₁) _).symm
  have hL := (freeYonedaSheafSectionsEquiv sX W_X G₂).apply_symm_apply
    ((freeYonedaSheafSectionsEquiv sU W _) (adj0.homEquiv _ G₂ (g ≫ f) ≫ eR.inv.app G₂))
  have hR : (freeYonedaSheafSectionsEquiv sX W_X G₂)
        (smallEtaleExtendByZeroFreeYonedaHomEquiv j W G₁ g ≫ f) =
      f.hom.app (op W_X) ((freeYonedaSheafSectionsEquiv sU W _) (u ≫ eR.inv.app G₁)) := by
    rw [freeYonedaSheafSectionsEquiv_naturality_right]
    exact congrArg (f.hom.app (op W_X))
      ((freeYonedaSheafSectionsEquiv sX W_X G₁).apply_symm_apply _)
  exact hL.trans ((congrArg (freeYonedaSheafSectionsEquiv sU W _) h1).trans
    ((freeYonedaSheafSectionsEquiv_naturality_right sU (u ≫ eR.inv.app G₁)
      (((Scheme.Etale.mk j).sheafRestrict Ab).map f)).trans hR.symm))

/-- For an open immersion $j : U \hookrightarrow X$ and $W \in U_{\mathrm{ét}}$, extension by zero
of $\mathbb{Z}_W$ is canonically isomorphic to $\mathbb{Z}_{j_* W}$. -/
def smallEtaleExtendByZeroFreeYonedaIso {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (W : U.Etale) :
    (smallEtaleExtendByZero j).obj ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ≅
      (freeYonedaSheafFunctor X.smallEtaleTopology).obj
        (((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
          Over.forget (Scheme.Etale.mk j)).obj W) :=
  (Coyoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun G ↦ Equiv.toIso (smallEtaleExtendByZeroFreeYonedaHomEquiv j W G))
    fun f ↦ by ext g; exact smallEtaleExtendByZeroFreeYonedaHomEquiv_naturality j W f g)).unop.symm

private lemma smallEtaleExtendByZeroFreeYonedaIso_hom_sec {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (W : U.Etale) :
    freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _
        ((smallEtaleExtendByZeroAdjunction j).homEquiv _ _
            (smallEtaleExtendByZeroFreeYonedaIso j W).hom ≫
          (etaleSheafRestrictIsoPullbackLocal j).inv.app
            ((freeYonedaSheafFunctor X.smallEtaleTopology).obj
              (((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
                Over.forget (Scheme.Etale.mk j)).obj W))) =
      freeYonedaSheafSectionsEquiv X.smallEtaleTopology
        (((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
          Over.forget (Scheme.Etale.mk j)).obj W) _ (𝟙 _) := by
  let W_X : X.Etale := ((Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
    Over.forget (Scheme.Etale.mk j)).obj W
  let α : coyoneda.obj (op ((smallEtaleExtendByZero j).obj
        ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W))) ≅
      coyoneda.obj (op ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)) :=
    NatIso.ofComponents
      (fun G ↦ Equiv.toIso (smallEtaleExtendByZeroFreeYonedaHomEquiv j W G))
      fun f ↦ by ext g; exact smallEtaleExtendByZeroFreeYonedaHomEquiv_naturality j W f g
  have hpre := Coyoneda.fullyFaithful.map_preimage α.hom
  have happ := congrArg (fun τ ↦ τ.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)
    (smallEtaleExtendByZeroFreeYonedaIso j W).hom) hpre
  have hL : (coyoneda.map (Coyoneda.fullyFaithful.preimage α.hom)).app
      ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)
      (smallEtaleExtendByZeroFreeYonedaIso j W).hom = 𝟙 _ :=
    (smallEtaleExtendByZeroFreeYonedaIso j W).inv_hom_id
  have hEq : smallEtaleExtendByZeroFreeYonedaHomEquiv j W
      ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)
      (smallEtaleExtendByZeroFreeYonedaIso j W).hom = 𝟙 _ := happ.symm.trans hL
  have hsec := congrArg (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X _) hEq
  have hLsec : freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X _
        (smallEtaleExtendByZeroFreeYonedaHomEquiv j W
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)
          (smallEtaleExtendByZeroFreeYonedaIso j W).hom) =
      freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _
        ((smallEtaleExtendByZeroAdjunction j).homEquiv _ _
            (smallEtaleExtendByZeroFreeYonedaIso j W).hom ≫
          (etaleSheafRestrictIsoPullbackLocal j).inv.app
            ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)) :=
    ((freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X _).apply_symm_apply _).trans
      (congrArg (freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _)
        ((Iso.homCongr_apply _ _ _).trans (Category.id_comp _)))
  exact hLsec.symm.trans hsec

/-- `smallEtaleExtendByZeroFreeYonedaIso` is uniquely characterized via the $j_! \dashv j^*$
adjunction unit by compatibility with the restriction site unit and
`smallEtaleFreeYonedaToPullback`. -/
theorem smallEtaleExtendByZeroFreeYonedaIso_unit_comp {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (W : U.Etale) :
    let L : U.Etale ⥤ X.Etale := (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
      Over.forget (Scheme.Etale.mk j)
    let η : 𝟭 U.Etale ⟶ L ⋙ j.smallEtaleBaseChange := (etaleSheafRestrictSiteAdj j).unit
    (smallEtaleExtendByZeroAdjunction j).unit.app
        ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ≫
      (j.smallEtalePullback AddCommGrpCat.{u}).map
        (smallEtaleExtendByZeroFreeYonedaIso j W).hom =
      (freeYonedaSheafFunctor U.smallEtaleTopology).map (η.app W) ≫
        (smallEtaleFreeYonedaToPullback j).app (L.obj W) := by
  intro L η
  let adj0 := smallEtaleExtendByZeroAdjunction j
  let eR := etaleSheafRestrictIsoPullbackLocal j
  let hpb : (smallEtaleExtendByZero j).obj
        ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ⟶
      (freeYonedaSheafFunctor X.smallEtaleTopology).obj (L.obj W) :=
    (smallEtaleExtendByZeroFreeYonedaIso j W).hom
  change adj0.unit.app ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W) ≫
    (j.smallEtalePullback AddCommGrpCat.{u}).map hpb = _
  rw [← adj0.homEquiv_unit ((freeYonedaSheafFunctor U.smallEtaleTopology).obj W)
    ((freeYonedaSheafFunctor X.smallEtaleTopology).obj (L.obj W)) hpb]
  apply (freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _).injective
  let W_X : X.Etale := L.obj W
  have h1 := smallEtaleExtendByZeroFreeYonedaIso_hom_sec j W
  have hLsec : freeYonedaSheafSectionsEquiv U.smallEtaleTopology W
        ((j.smallEtalePullback AddCommGrpCat.{u}).obj
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X))
        ((freeYonedaSheafFunctor U.smallEtaleTopology).map (η.app W) ≫
          (smallEtaleFreeYonedaToPullback j).app W_X) =
      ((j.smallEtalePullback AddCommGrpCat.{u}).obj
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).obj.map (η.app W).op
        (freeYonedaSheafSectionsEquiv U.smallEtaleTopology (j.smallEtaleBaseChange.obj W_X)
          ((j.smallEtalePullback AddCommGrpCat.{u}).obj
            ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X))
          ((smallEtaleFreeYonedaToPullback j).app W_X)) :=
    freeYonedaSheafSectionsEquiv_naturality_left U.smallEtaleTopology (η.app W)
      ((j.smallEtalePullback AddCommGrpCat.{u}).obj
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X))
      ((smallEtaleFreeYonedaToPullback j).app W_X)
  have hcomp_R : ((j.smallEtalePullback AddCommGrpCat.{u}).obj
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).obj.map (η.app W).op
      (((j.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W_X)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _))) =
    (eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W)
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _)) := by
    let adjS := etaleSheafRestrictAdjLocal j
    have hfac : adjS.unit.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) ≫
          (j.smallEtalePushforward AddCommGrpCat.{u}).map
            (eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)) =
        (j.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) :=
      (adjS.homEquiv_unit _ _ _).symm.trans (Adjunction.homEquiv_leftAdjointUniq_hom_app adjS
        (j.smallEtaleAdjunction AddCommGrpCat.{u})
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X))
    have happ := ConcreteCategory.congr_hom (congrArg (fun τ ↦ τ.hom.app (op W_X)) hfac)
      (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _))
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at happ
    have hnat := ConcreteCategory.congr_hom
      ((eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.naturality
        (η.app W).op)
      ((adjS.unit.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W_X)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _)))
    have hunitS : (adjS.unit.app
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W_X) =
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj.map
          ((etaleSheafRestrictSiteAdj j).counit.app W_X).op := by
      let comm1 : sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
          (Functor.whiskeringLeft _ _ _).obj L.op ≅
          Scheme.Etale.sheafRestrict (Scheme.Etale.mk j) AddCommGrpCat.{u} ⋙
            sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u} :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm
      let comm2 : sheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u} ⋙
          (Functor.whiskeringLeft _ _ _).obj j.smallEtaleBaseChange.op ≅
          j.smallEtalePushforward AddCommGrpCat.{u} ⋙
            sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
        NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
          (Category.comp_id _).trans (Category.id_comp _).symm
      have h := congrArg (fun τ : ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj ⟶
          _ ↦ τ.app (op W_X))
        (Adjunction.map_restrictFullyFaithful_unit_app
          (Adjunction.whiskerLeft AddCommGrpCat.{u} (etaleSheafRestrictSiteAdj j).op)
          (fullyFaithfulSheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u})
          (fullyFaithfulSheafToPresheaf U.smallEtaleTopology AddCommGrpCat.{u})
          comm1 comm2 ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X))
      change (adjS.unit.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app
          (op W_X) =
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj.map
          ((etaleSheafRestrictSiteAdj j).counit.app W_X).op ≫ (𝟙 _ ≫ 𝟙 _) at h
      exact h.trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _))
    have htri : (((Scheme.Etale.mk j).sheafRestrict AddCommGrpCat.{u} |>.obj
            ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).obj.map (η.app W).op)
          ((adjS.unit.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app
            (op W_X) (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
              ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _))) =
        freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _) := by
      rw [hunitS]
      have hop : (L.map (η.app W) ≫ (etaleSheafRestrictSiteAdj j).counit.app W_X).op =
          𝟙 (op W_X) :=
        congrArg Quiver.Hom.op ((etaleSheafRestrictSiteAdj j).left_triangle_components W)
      change (((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj.map
          ((etaleSheafRestrictSiteAdj j).counit.app W_X).op ≫
        ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj.map (L.map (η.app W)).op)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X _ (𝟙 _)) = _
      rw [← Functor.map_comp, ← op_comp]
      exact (congrArg (fun k ↦ ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X).obj.map k
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X _ (𝟙 _))) hop).trans
          (by rw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply])
    exact (congrArg _ happ.symm).trans <| (ConcreteCategory.comp_apply ..).symm.trans <|
      hnat.symm.trans <| (ConcreteCategory.comp_apply ..).trans <|
        congrArg ((eR.hom.app _).hom.app (op W)) htri
  have hR_eq : freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _
        ((freeYonedaSheafFunctor U.smallEtaleTopology).map (η.app W) ≫
          (smallEtaleFreeYonedaToPullback j).app W_X) =
      (eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W)
        (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _)) :=
    hLsec.trans ((congrArg _ (smallEtaleFreeYonedaToPullback_sec j W_X)).trans hcomp_R)
  have hL_eq : (eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app
        (op W) (freeYonedaSheafSectionsEquiv X.smallEtaleTopology W_X
          ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X) (𝟙 _)) =
      freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _
        (adj0.homEquiv _ _ hpb) := by
    have h3 : (eR.hom.app ((freeYonedaSheafFunctor X.smallEtaleTopology).obj W_X)).hom.app (op W)
          (freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _
            (adj0.homEquiv _ _ hpb ≫ eR.inv.app _)) =
        freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _ (adj0.homEquiv _ _ hpb) :=
      (freeYonedaSheafSectionsEquiv_naturality_right U.smallEtaleTopology
        (adj0.homEquiv _ _ hpb ≫ eR.inv.app _) (eR.hom.app _)).symm.trans <|
          congrArg (freeYonedaSheafSectionsEquiv U.smallEtaleTopology W _) <|
            (Category.assoc _ _ _).trans <|
              (congrArg (_ ≫ ·) (eR.inv_hom_id_app _)).trans (Category.comp_id _)
    exact (congrArg _ h1).symm.trans h3
  exact hL_eq.symm.trans hR_eq.symm

/-- Open-immersion isomorphism on relative cohomology
$H^q(j_* V_U, j_* U_U; F) \simeq+ H^q(V_U, U_U; j^* F)$, agreeing with `relativeH'Pullback` along
$j : U \hookrightarrow X$. -/
theorem openImmersion_relativeH'Pullback_bijective {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] {U₀ V₀ : U.Etale} (i₀ : U₀ ⟶ V₀)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    let L : U.Etale ⥤ X.Etale := (Scheme.Etale.overEquivalence (Scheme.Etale.mk j)).inverse ⋙
      Over.forget (Scheme.Etale.mk j)
    let η : 𝟭 U.Etale ⟶ L ⋙ j.smallEtaleBaseChange := (etaleSheafRestrictSiteAdj j).unit
    Function.Bijective (relativeH'Pullback j i₀ (L.map i₀) (η.app U₀) (η.app V₀)
      (η.naturality i₀) (𝟙 ((j.smallEtalePullback AddCommGrpCat.{u}).obj F)) q) := by
  intro L η
  let adj0 := smallEtaleExtendByZeroAdjunction j
  have hunit (W : U.Etale) := smallEtaleExtendByZeroFreeYonedaIso_unit_comp j W
  have hnat_ext : (smallEtaleExtendByZero j).map
        ((freeYonedaSheafFunctor U.smallEtaleTopology).map i₀) ≫
        (smallEtaleExtendByZeroFreeYonedaIso j V₀).hom =
      (smallEtaleExtendByZeroFreeYonedaIso j U₀).hom ≫
        (freeYonedaSheafFunctor X.smallEtaleTopology).map (L.map i₀) := by
    apply (adj0.homEquiv _ _).injective
    rw [adj0.homEquiv_naturality_left, adj0.homEquiv_unit, adj0.homEquiv_unit]
    change (freeYonedaSheafFunctor U.smallEtaleTopology).map i₀ ≫
        adj0.unit.app ((freeYonedaSheafFunctor U.smallEtaleTopology).obj V₀) ≫
        (j.smallEtalePullback AddCommGrpCat.{u}).map
          (smallEtaleExtendByZeroFreeYonedaIso j V₀).hom =
      adj0.unit.app ((freeYonedaSheafFunctor U.smallEtaleTopology).obj U₀) ≫
        (j.smallEtalePullback AddCommGrpCat.{u}).map
          ((smallEtaleExtendByZeroFreeYonedaIso j U₀).hom ≫
            (freeYonedaSheafFunctor X.smallEtaleTopology).map (L.map i₀))
    rw [Functor.map_comp, hunit V₀, ← Category.assoc (adj0.unit.app _), hunit U₀,
      ← Functor.map_comp_assoc, Category.assoc]
    have hnatC := (smallEtaleFreeYonedaToPullback j).naturality (L.map i₀)
    dsimp only [Functor.comp_map] at hnatC
    rw [← hnatC, ← Functor.map_comp_assoc]; congr 2; exact η.naturality i₀
  let eCok : (smallEtaleExtendByZero j).obj (relativeFreeYonedaSheaf U.smallEtaleTopology i₀) ≅
      relativeFreeYonedaSheaf X.smallEtaleTopology (L.map i₀) :=
    PreservesCokernel.iso (smallEtaleExtendByZero j)
        ((freeYonedaSheafFunctor U.smallEtaleTopology).map i₀) ≪≫
      cokernel.mapIso _ _ (smallEtaleExtendByZeroFreeYonedaIso j U₀)
        (smallEtaleExtendByZeroFreeYonedaIso j V₀) hnat_ext
  have hrel : adj0.unit.app (relativeFreeYonedaSheaf U.smallEtaleTopology i₀) ≫
        (j.smallEtalePullback AddCommGrpCat.{u}).map eCok.hom =
      relativeFreeYonedaPullbackHom j i₀ (L.map i₀) (η.app U₀) (η.app V₀) (η.naturality i₀) := by
    apply (cancel_epi (cokernel.π ((freeYonedaSheafFunctor U.smallEtaleTopology).map i₀))).mp
    rw [cokernel_π_relativeFreeYonedaPullbackHom]
    have hnatU := adj0.unit.naturality
      (cokernel.π ((freeYonedaSheafFunctor U.smallEtaleTopology).map i₀))
    dsimp only [Functor.id_map, Functor.comp_map] at hnatU
    rw [← Category.assoc, hnatU, Category.assoc, ← Functor.map_comp]
    have heC : (smallEtaleExtendByZero j).map
          (cokernel.π ((freeYonedaSheafFunctor U.smallEtaleTopology).map i₀)) ≫ eCok.hom =
        (smallEtaleExtendByZeroFreeYonedaIso j V₀).hom ≫
          cokernel.π ((freeYonedaSheafFunctor X.smallEtaleTopology).map (L.map i₀)) := by
      dsimp only [eCok, Iso.trans_hom]
      rw [← Category.assoc, PreservesCokernel.π_iso_hom]; exact cokernel.π_desc _ _ _
    rw [heC, Functor.map_comp, ← Category.assoc, hunit V₀, Category.assoc]
  have heq : ⇑(relativeH'Pullback j i₀ (L.map i₀) (η.app U₀) (η.app V₀) (η.naturality i₀)
        (𝟙 ((j.smallEtalePullback AddCommGrpCat.{u}).obj F)) q) =
      ⇑((TauCeti.extAddEquivOfIso eCok.symm (Iso.refl F) q).trans
        (adj0.extEquiv (X := relativeFreeYonedaSheaf U.smallEtaleTopology i₀) (Y := F)
          (n := q))) := funext fun x ↦ by
    rw [relativeH'Pullback_apply, Ext.comp_mk₀_id, AddEquiv.trans_apply,
      Adjunction.extEquiv_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_hom, Ext.comp_mk₀_id,
      Iso.symm_inv, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hrel]
  exact heq ▸
    ((TauCeti.extAddEquivOfIso eCok.symm (Iso.refl F) q).trans adj0.extEquiv).bijective

end RelativePullback

-- Concrete unconditional ground witness over `ℚ`
private theorem projSpaceLineSlice_rat_witness :
    let c : Fin 1 → ℚ := fun _ ↦ 1
    projSpaceLineSliceGradedHom (Ω := ℚ) (Ω' := ℚ) 1 c (projSpaceLastCoord ℚ 1) =
      projectiveLine.coord ℚ 1 :=
  projSpaceLineSliceGradedHom_lastCoord 1 (fun _ ↦ 1)

end PaperLib
