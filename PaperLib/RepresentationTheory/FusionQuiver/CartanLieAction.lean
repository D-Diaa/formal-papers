module

public import PaperLib.RepresentationTheory.FusionQuiver.CyclicCartan
public import PaperLib.RingTheory.CyclicCohomology.LieDerivative
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Chain and Homology Lie Actions of Derivations on Hochschild and Cyclic Complexes

For a commutative ring `R` and an associative unital `R`-algebra `A`, this module constructs the
chain-level Lie derivative `chainLieDeriv R A D n : C_n(A) →ₗ[R] C_n(A)` of a derivation
`D ∈ Der_R(A, A)` (`TauCeti.derivationLieAlgebra R A`) dual to the cochain Lie derivative of
`PaperLib.RingTheory.CyclicCohomology.LieDerivative`, proves that it defines a Lie algebra
homomorphism `chainLieDerivLieHom : Der_R(A, A) →ₗ⁅R⁆ End_R(C_n(A))` commuting with `t_n`, `N_n`,
`d_i`, `b_n`, `b'_n`, `s_n`, and `B_n`, and induces `Der_R(A, A)`-actions on `HH_n(A)`, `HC_n(A)`,
`HH^{\mathbb{Z}}_m(A)`, `HC^-_m(A)`, `HP_m(A)`, and `HC^{bic}_m(A)` compatible with
`hochschildHomologyIntEquiv`, Connes' maps `I`, `B`, `u^-`, and Hood–Jones' maps `u`, `π`, `∂`, and
`2`-periodicity under standard Lean axioms.
-/

public section
noncomputable section

open PiTensorProduct TauCeti
open scoped BigOperators DirectSum

namespace Hochschild
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

/-! ### 1. Chain-level Lie derivative and Lie algebra representation -/

section ChainLieDeriv
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

/-- Slot-`i` derivation action `C_n(A) →ₗ[R] C_n(A)` applying `f` at tensor factor `i`. -/
def chainSlotMap (f : Module.End R A) (n : ℕ) (i : Fin (n + 1)) :
    Module.End R (hochschildChains R A n) :=
  PiTensorProduct.lift
    (cochainSlotMap (R := R) (A := A) (M := hochschildChains R A n) f n i (tprod R))

theorem chainSlotMap_def (f : Module.End R A) (n : ℕ) (i : Fin (n + 1)) :
    chainSlotMap R A f n i = PiTensorProduct.lift
      (cochainSlotMap (R := R) (A := A) (M := hochschildChains R A n) f n i (tprod R)) :=
  (rfl)

@[simp] theorem chainSlotMap_tprod (f : Module.End R A) {n : ℕ} (i : Fin (n + 1))
    (a : Fin (n + 1) → A) :
    chainSlotMap R A f n i (tprod R a) = tprod R (Function.update a i (f (a i))) := by
  rw [chainSlotMap_def, PiTensorProduct.lift.tprod, cochainSlotMap_apply]

/-- Chain-level Lie derivative `L_D : C_n(A) →ₗ[R] C_n(A)` for `D ∈ Der_R(A, A)`. -/
def chainLieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (hochschildChains R A n) :=
  PiTensorProduct.lift
    (cochainLieDeriv (R := R) (A := A) (M := hochschildChains R A n) D n (tprod R))

theorem chainLieDeriv_def (D : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDeriv R A D n = PiTensorProduct.lift
      (cochainLieDeriv (R := R) (A := A) (M := hochschildChains R A n) D n (tprod R)) :=
  (rfl)

theorem chainLieDeriv_eq_sum_chainSlotMap (D : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDeriv R A D n = ∑ i : Fin (n + 1), chainSlotMap R A (D : Module.End R A) n i := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, chainLieDeriv_def, PiTensorProduct.lift.tprod,
    cochainLieDeriv_apply, LinearMap.sum_apply, chainSlotMap_tprod]

@[simp] theorem chainLieDeriv_tprod (D : derivationLieAlgebra R A) {n : ℕ}
    (a : Fin (n + 1) → A) :
    chainLieDeriv R A D n (tprod R a) =
      ∑ i : Fin (n + 1), tprod R (Function.update a i ((D : Module.End R A) (a i))) := by
  rw [chainLieDeriv_def, PiTensorProduct.lift.tprod, cochainLieDeriv_apply]

@[simp] theorem chainLieDeriv_zero (n : ℕ) : chainLieDeriv R A 0 n = 0 := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, chainLieDeriv_tprod, ZeroMemClass.coe_zero,
    LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  exact (tprod R).map_update_zero a i

@[simp] theorem chainLieDeriv_add (D₁ D₂ : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDeriv R A (D₁ + D₂) n = chainLieDeriv R A D₁ n + chainLieDeriv R A D₂ n := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, chainLieDeriv_tprod, LinearMap.add_apply,
    AddMemClass.coe_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (tprod R).map_update_add a i ((D₁ : Module.End R A) (a i)) ((D₂ : Module.End R A) (a i))

@[simp] theorem chainLieDeriv_smul (r : R) (D : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDeriv R A (r • D) n = r • chainLieDeriv R A D n := by
  apply PiTensorProduct.ext; ext a
  simp only [LinearMap.compMultilinearMap_apply, chainLieDeriv_tprod, LinearMap.smul_apply,
    SetLike.val_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (tprod R).map_update_smul a i r ((D : Module.End R A) (a i))

theorem chainLieDeriv_lie (D₁ D₂ : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDeriv R A ⁅D₁, D₂⁆ n = ⁅chainLieDeriv R A D₁ n, chainLieDeriv R A D₂ n⁆ := by
  apply PiTensorProduct.ext; ext a
  rw [Ring.lie_def]
  simp only [LinearMap.compMultilinearMap_apply, chainLieDeriv_tprod, LinearMap.sub_apply,
    _root_.mul_apply_eq_comp, map_sum, chainLieDeriv_tprod, LieSubalgebra.coe_bracket,
    Ring.lie_def, LinearMap.sub_apply]
  have hcomp (E₁ E₂ : derivationLieAlgebra R A) :
      (∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
        tprod R (Function.update (Function.update a j ((E₂ : Module.End R A) (a j))) i
          ((E₁ : Module.End R A) (Function.update a j ((E₂ : Module.End R A) (a j)) i)))) =
      (∑ i : Fin (n + 1), tprod R (Function.update a i
          ((E₁ : Module.End R A) ((E₂ : Module.End R A) (a i))))) +
        ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
          tprod R (Function.update (Function.update a j ((E₂ : Module.End R A) (a j))) i
            ((E₁ : Module.End R A) (a i))) := by
    have hsplit (j : Fin (n + 1)) :
        (∑ i : Fin (n + 1), tprod R (Function.update (Function.update a j
            ((E₂ : Module.End R A) (a j))) i
            ((E₁ : Module.End R A) (Function.update a j ((E₂ : Module.End R A) (a j)) i)))) =
        tprod R (Function.update a j ((E₁ : Module.End R A) ((E₂ : Module.End R A) (a j)))) +
          ∑ i ∈ Finset.univ.erase j,
            tprod R (Function.update (Function.update a j ((E₂ : Module.End R A) (a j))) i
              ((E₁ : Module.End R A) (a i))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · rw [Function.update_self, Function.update_idem]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.1 hi).1]
    simp_rw [hsplit, Finset.sum_add_distrib]
  rw [hcomp D₁ D₂, hcomp D₂ D₁]
  have hoff :
      (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
        tprod R (Function.update (Function.update a j ((D₂ : Module.End R A) (a j))) i
          ((D₁ : Module.End R A) (a i)))) =
      (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
        tprod R (Function.update (Function.update a j ((D₁ : Module.End R A) (a j))) i
          ((D₂ : Module.End R A) (a i)))) := by
    let S := Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 ≠ p.2)
    have hsum (E₁ E₂ : derivationLieAlgebra R A) :
        (∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
          tprod R (Function.update (Function.update a j ((E₂ : Module.End R A) (a j))) i
            ((E₁ : Module.End R A) (a i)))) =
        ∑ p ∈ S, tprod R (Function.update (Function.update a p.1 ((E₂ : Module.End R A) (a p.1)))
          p.2 ((E₁ : Module.End R A) (a p.2))) := by
      have hsig := (Finset.sum_sigma' Finset.univ (fun j : Fin (n + 1) ↦ Finset.univ.erase j)
        (fun j i ↦ tprod R (Function.update (Function.update a j ((E₂ : Module.End R A) (a j))) i
          ((E₁ : Module.End R A) (a i))))).symm
      rw [← hsig]
      refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦
          Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
        (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.symm⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_erase.2
          ⟨hq.symm, Finset.mem_univ _⟩⟩, rfl⟩
    rw [hsum D₁ D₂, hsum D₂ D₁]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq ↦ ⟨(q.2, q.1), by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm, rfl⟩)
      (fun p hp ↦ ?_)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Function.update_comm hp]
  rw [hoff, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (tprod R).map_update_sub a i ((D₁ : Module.End R A) ((D₂ : Module.End R A) (a i)))
    ((D₂ : Module.End R A) ((D₁ : Module.End R A) (a i)))

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(C_n(A))` given by `D ↦ L_D`. -/
def chainLieDerivLieHom (n : ℕ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (hochschildChains R A n) where
  toFun D := chainLieDeriv R A D n
  map_add' D₁ D₂ := chainLieDeriv_add R A D₁ D₂ n
  map_smul' r D := chainLieDeriv_smul R A r D n
  map_lie' {D₁ D₂} := chainLieDeriv_lie R A D₁ D₂ n

@[simp] theorem coe_chainLieDerivLieHom (n : ℕ) (D : derivationLieAlgebra R A) :
    (chainLieDerivLieHom R A n D : Module.End R (hochschildChains R A n)) =
      chainLieDeriv R A D n := (rfl)

end ChainLieDeriv

/-! ### 2. Commutation with cyclic, face, boundary, bar, and Connes operators -/

section Commutation
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

theorem chainLieDeriv_cyclicChainOperator (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A n) :
    chainLieDeriv R A D n (cyclicChainOperator R A n x) =
      cyclicChainOperator R A n (chainLieDeriv R A D n x) := by
  have hcomp :
      (chainLieDeriv R A D n ∘ₗ cyclicChainOperator R A n).compMultilinearMap (tprod R) =
        (cyclicChainOperator R A n ∘ₗ chainLieDeriv R A D n).compMultilinearMap (tprod R) := by
    ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      cyclicChainOperator_tprod, chainLieDeriv_tprod, map_zsmul, map_sum]
    rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ n), Finset.smul_sum]
    simp_rw [Int.cast_smul_eq_zsmul R]
    refine Fintype.sum_equiv (finRotate (n + 1)).symm _ _ fun i ↦ ?_
    congr 2; ext j
    simp only [Function.comp_apply, Function.update_apply]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainLieDeriv_cyclicChainOperator_pow (D : derivationLieAlgebra R A) (n k : ℕ)
    (x : hochschildChains R A n) :
    chainLieDeriv R A D n ((cyclicChainOperator R A n ^ k) x) =
      (cyclicChainOperator R A n ^ k) (chainLieDeriv R A D n x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, chainLieDeriv_cyclicChainOperator, ih,
      ← _root_.mul_apply_eq_comp, ← pow_succ']

theorem chainLieDeriv_cyclicChainNorm (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A n) :
    chainLieDeriv R A D n (cyclicChainNorm R A n x) =
      cyclicChainNorm R A n (chainLieDeriv R A D n x) := by
  simp only [cyclicChainNorm_def, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ chainLieDeriv_cyclicChainOperator_pow R A D n k x

theorem chainLieDeriv_hochschildChainFace (D : derivationLieAlgebra R A) (n : ℕ)
    (i : Fin (n + 2)) (x : hochschildChains R A (n + 1)) :
    chainLieDeriv R A D n (hochschildChainFace R A n i x) =
      hochschildChainFace R A n i (chainLieDeriv R A D (n + 1) x) := by
  have hcomp :
      (chainLieDeriv R A D n ∘ₗ hochschildChainFace R A n i).compMultilinearMap (tprod R) =
        (hochschildChainFace R A n i ∘ₗ chainLieDeriv R A D (n + 1)).compMultilinearMap
          (tprod R) := by
    have hL : (chainLieDeriv R A D n ∘ₗ hochschildChainFace R A n i).compMultilinearMap
        (tprod R) =
        hochschildCoface R A (hochschildChains R A n) i (cochainLieDeriv D n (tprod R)) := by
      ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        hochschildChainFace_tprod, chainLieDeriv_tprod, cochainLieDeriv_apply,
        hochschildCoface_apply]
    have hR : (hochschildChainFace R A n i ∘ₗ chainLieDeriv R A D (n + 1)).compMultilinearMap
        (tprod R) =
        cochainLieDeriv D (n + 1)
          (hochschildCoface R A (hochschildChains R A n) i (tprod R)) := by
      ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, chainLieDeriv_tprod,
        map_sum, hochschildChainFace_tprod, hochschildCoface_apply, cochainLieDeriv_apply]
    rw [hL, hR, cochainLieDeriv_hochschildCoface]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainLieDeriv_hochschildBoundary (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A (n + 1)) :
    chainLieDeriv R A D n (hochschildBoundary R A n x) =
      hochschildBoundary R A n (chainLieDeriv R A D (n + 1) x) := by
  have hcomp :
      (chainLieDeriv R A D n ∘ₗ hochschildBoundary R A n).compMultilinearMap (tprod R) =
        (hochschildBoundary R A n ∘ₗ chainLieDeriv R A D (n + 1)).compMultilinearMap
          (tprod R) := by
    ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      hochschildBoundary_tprod, map_sum, map_zsmul, chainLieDeriv_tprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hface := chainLieDeriv_hochschildChainFace R A D n i (tprod R a)
    simp only [hochschildChainFace_tprod, chainLieDeriv_tprod, map_sum] at hface
    calc
      (-1 : ℤ) ^ (i : ℕ) • ∑ k, tprod R (Function.update (hochschildFace i a) k
          ((D : Module.End R A) (hochschildFace i a k)))
        = (-1 : ℤ) ^ (i : ℕ) • ∑ k, tprod R (hochschildFace i
            (Function.update a k ((D : Module.End R A) (a k)))) := by rw [hface]
      _ = ∑ k, (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i
            (Function.update a k ((D : Module.End R A) (a k)))) := by
          rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (i : ℕ)), Finset.smul_sum]
          simp_rw [Int.cast_smul_eq_zsmul R]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainLieDeriv_barBoundary (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A (n + 1)) :
    chainLieDeriv R A D n (barBoundary R A n x) =
      barBoundary R A n (chainLieDeriv R A D (n + 1) x) := by
  have hcomp :
      (chainLieDeriv R A D n ∘ₗ barBoundary R A n).compMultilinearMap (tprod R) =
        (barBoundary R A n ∘ₗ chainLieDeriv R A D (n + 1)).compMultilinearMap (tprod R) := by
    ext a
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      barBoundary_tprod, map_sum, map_zsmul, chainLieDeriv_tprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hface := chainLieDeriv_hochschildChainFace R A D n i.castSucc (tprod R a)
    simp only [hochschildChainFace_tprod, chainLieDeriv_tprod, map_sum] at hface
    calc
      (-1 : ℤ) ^ (i : ℕ) • ∑ k, tprod R (Function.update (hochschildFace i.castSucc a) k
          ((D : Module.End R A) (hochschildFace i.castSucc a k)))
        = (-1 : ℤ) ^ (i : ℕ) • ∑ k, tprod R (hochschildFace i.castSucc
            (Function.update a k ((D : Module.End R A) (a k)))) := by rw [hface]
      _ = ∑ k, (-1 : ℤ) ^ (i : ℕ) • tprod R (hochschildFace i.castSucc
            (Function.update a k ((D : Module.End R A) (a k)))) := by
          rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ (i : ℕ)), Finset.smul_sum]
          simp_rw [Int.cast_smul_eq_zsmul R]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainLieDeriv_barChainContraction (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A n) :
    chainLieDeriv R A D (n + 1) (barChainContraction R A n x) =
      barChainContraction R A n (chainLieDeriv R A D n x) := by
  have hcomp :
      (chainLieDeriv R A D (n + 1) ∘ₗ barChainContraction R A n).compMultilinearMap (tprod R) =
        (barChainContraction R A n ∘ₗ chainLieDeriv R A D n).compMultilinearMap (tprod R) := by
    have hL : (chainLieDeriv R A D (n + 1) ∘ₗ barChainContraction R A n).compMultilinearMap
        (tprod R) =
        barContraction R A (hochschildChains R A (n + 1)) n
          (cochainLieDeriv D (n + 1) (tprod R)) := by
      ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
        barChainContraction_tprod, chainLieDeriv_tprod, barContraction_apply,
        cochainLieDeriv_apply]
    have hR : (barChainContraction R A n ∘ₗ chainLieDeriv R A D n).compMultilinearMap (tprod R) =
        cochainLieDeriv D n (barContraction R A (hochschildChains R A (n + 1)) n (tprod R)) := by
      ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, chainLieDeriv_tprod,
        map_sum, barChainContraction_tprod, cochainLieDeriv_apply, barContraction_apply]
    rw [hL, hR, cochainLieDeriv_barContraction]
  exact LinearMap.congr_fun (PiTensorProduct.ext hcomp) x

theorem chainLieDeriv_connesChainB (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A n) :
    chainLieDeriv R A D (n + 1) (connesChainB R A n x) =
      connesChainB R A n (chainLieDeriv R A D n x) := by
  simp only [connesChainB_def, LinearMap.comp_apply, LinearMap.sub_apply, _root_.one_apply_eq_self,
    map_sub, chainLieDeriv_cyclicChainOperator, chainLieDeriv_barChainContraction,
    chainLieDeriv_cyclicChainNorm]

end Commutation

/-! ### 3. Homology Lie derivatives across `HH`, `HC`, `HH^ℤ`, `HC^-`, `HP`, `HC^{bic}` -/

section HomologyActions
variable (R : Type u) (A : Type v) [CommRing R] [Ring A] [Algebra R A]

theorem chainLieDeriv_mem_hochschildCycles (D : derivationLieAlgebra R A) {n : ℕ}
    {x : hochschildChains R A n} (hx : x ∈ hochschildCycles R A n) :
    chainLieDeriv R A D n x ∈ hochschildCycles R A n := by
  cases n with
  | zero => rw [hochschildCycles_zero]; trivial
  | succ m =>
    rw [hochschildCycles_succ, LinearMap.mem_ker] at hx ⊢
    rw [← chainLieDeriv_hochschildBoundary, hx, map_zero]

/-- Induced Lie derivative `HH_n(A) →ₗ[R] HH_n(A)` for `D ∈ Der_R(A, A)`. -/
def hochschildHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (TauCeti.hochschildHomology R A n) :=
  TauCeti.hochschildHomology.desc
    { toFun := fun z ↦ TauCeti.hochschildHomology.mk
        ⟨chainLieDeriv R A D n z.1, chainLieDeriv_mem_hochschildCycles R A D z.2⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← TauCeti.hochschildHomology.mk_add]; congr 1; apply Subtype.ext; simp [map_add]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, ← TauCeti.hochschildHomology.mk_smul]
        congr 1; apply Subtype.ext; simp [map_smul] }
    fun y ↦ (TauCeti.hochschildHomology.mk_eq_zero_iff _).2
      ⟨chainLieDeriv R A D (n + 1) y, (chainLieDeriv_hochschildBoundary R A D n y).symm⟩

@[simp] theorem hochschildHomologyLieDeriv_mk (D : derivationLieAlgebra R A) {n : ℕ}
    (z : hochschildCycles R A n) :
    hochschildHomologyLieDeriv R A D n (TauCeti.hochschildHomology.mk z) =
      TauCeti.hochschildHomology.mk
        ⟨chainLieDeriv R A D n z.1, chainLieDeriv_mem_hochschildCycles R A D z.2⟩ := by
  rw [hochschildHomologyLieDeriv, TauCeti.hochschildHomology.desc_mk]; rfl

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HH_n(A))`. -/
def hochschildHomologyLieDerivLieHom (n : ℕ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (TauCeti.hochschildHomology R A n) where
  toFun D := hochschildHomologyLieDeriv R A D n
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
    simp only [LinearMap.add_apply, hochschildHomologyLieDeriv_mk,
      ← TauCeti.hochschildHomology.mk_add]
    congr 1; apply Subtype.ext; simp [chainLieDeriv_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
    simp only [RingHom.id_apply, LinearMap.smul_apply, hochschildHomologyLieDeriv_mk,
      ← TauCeti.hochschildHomology.mk_smul]
    congr 1; apply Subtype.ext; simp [chainLieDeriv_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [hochschildHomologyLieDeriv_mk, ← TauCeti.hochschildHomology.mk_sub]
    congr 1; apply Subtype.ext
    change chainLieDeriv R A ⁅D₁, D₂⁆ n z.1 =
      chainLieDeriv R A D₁ n (chainLieDeriv R A D₂ n z.1) -
        chainLieDeriv R A D₂ n (chainLieDeriv R A D₁ n z.1)
    rw [chainLieDeriv_lie, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      _root_.mul_apply_eq_comp]

@[simp] theorem coe_hochschildHomologyLieDerivLieHom (n : ℕ) (D : derivationLieAlgebra R A) :
    (hochschildHomologyLieDerivLieHom R A n D : Module.End R (TauCeti.hochschildHomology R A n)) =
      hochschildHomologyLieDeriv R A D n := (rfl)

theorem chainLieDeriv_mem_cyclicRelSubmodule (D : derivationLieAlgebra R A) (n : ℕ)
    {x : hochschildChains R A n} (hx : x ∈ cyclicRelSubmodule R A n) :
    chainLieDeriv R A D n x ∈ cyclicRelSubmodule R A n := by
  rcases (mem_cyclicRelSubmodule_iff R A).1 hx with ⟨u, rfl⟩
  refine (mem_cyclicRelSubmodule_iff R A).2 ⟨chainLieDeriv R A D n u, ?_⟩
  simp only [LinearMap.sub_apply, _root_.one_apply_eq_self, map_sub,
    chainLieDeriv_cyclicChainOperator]

/-- Lie derivative descended to cyclic chains `C^λ_n(A) →ₗ[R] C^λ_n(A)`. -/
def cyclicChainLieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (cyclicChains R A n) :=
  (cyclicRelSubmodule R A n).liftQ ((cyclicRelSubmodule R A n).mkQ ∘ₗ chainLieDeriv R A D n)
    fun _ hx ↦ LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
      (chainLieDeriv_mem_cyclicRelSubmodule R A D n hx))

@[simp] theorem cyclicChainLieDeriv_mk (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildChains R A n) :
    cyclicChainLieDeriv R A D n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (chainLieDeriv R A D n x) := (rfl)

theorem cyclicChainLieDeriv_cyclicBoundary (D : derivationLieAlgebra R A) (n : ℕ)
    (x : cyclicChains R A (n + 1)) :
    cyclicChainLieDeriv R A D n (cyclicBoundary R A n x) =
      cyclicBoundary R A n (cyclicChainLieDeriv R A D (n + 1) x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [cyclicBoundary_mk, cyclicChainLieDeriv_mk, chainLieDeriv_hochschildBoundary]

theorem cyclicChainLieDeriv_mem_cyclicCycles (D : derivationLieAlgebra R A) {n : ℕ}
    {x : cyclicChains R A n} (hx : x ∈ cyclicCycles R A n) :
    cyclicChainLieDeriv R A D n x ∈ cyclicCycles R A n := by
  cases n with
  | zero => rw [cyclicCycles_zero]; trivial
  | succ m =>
    rw [cyclicCycles_succ, LinearMap.mem_ker] at hx ⊢
    rw [← cyclicChainLieDeriv_cyclicBoundary, hx, map_zero]

/-- Induced Lie derivative `HC_n(A) →ₗ[R] HC_n(A)` for `D ∈ Der_R(A, A)`. -/
def cyclicHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℕ) :
    Module.End R (TauCeti.cyclicHomology R A n) :=
  TauCeti.cyclicHomology.desc
    { toFun := fun z ↦ TauCeti.cyclicHomology.mk
        ⟨cyclicChainLieDeriv R A D n z.1, cyclicChainLieDeriv_mem_cyclicCycles R A D z.2⟩
      map_add' := fun z₁ z₂ ↦ by
        rw [← TauCeti.cyclicHomology.mk_add]; congr 1; apply Subtype.ext; simp [map_add]
      map_smul' := fun r z ↦ by
        rw [RingHom.id_apply, ← TauCeti.cyclicHomology.mk_smul]
        congr 1; apply Subtype.ext; simp [map_smul] }
    fun y ↦ (TauCeti.cyclicHomology.mk_eq_zero_iff _).2
      ⟨cyclicChainLieDeriv R A D (n + 1) y, (cyclicChainLieDeriv_cyclicBoundary R A D n y).symm⟩

@[simp] theorem cyclicHomologyLieDeriv_mk (D : derivationLieAlgebra R A) {n : ℕ}
    (z : cyclicCycles R A n) :
    cyclicHomologyLieDeriv R A D n (TauCeti.cyclicHomology.mk z) =
      TauCeti.cyclicHomology.mk
        ⟨cyclicChainLieDeriv R A D n z.1, cyclicChainLieDeriv_mem_cyclicCycles R A D z.2⟩ := by
  rw [cyclicHomologyLieDeriv, TauCeti.cyclicHomology.desc_mk]; rfl

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HC_n(A))`. -/
def cyclicHomologyLieDerivLieHom (n : ℕ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (TauCeti.cyclicHomology R A n) where
  toFun D := cyclicHomologyLieDeriv R A D n
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases TauCeti.cyclicHomology.mk_surjective n x with ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) z.1
    simp only [LinearMap.add_apply, cyclicHomologyLieDeriv_mk, ← TauCeti.cyclicHomology.mk_add]
    congr 1; apply Subtype.ext
    rw [Submodule.coe_add]
    change cyclicChainLieDeriv R A (D₁ + D₂) n z.1 =
      cyclicChainLieDeriv R A D₁ n z.1 + cyclicChainLieDeriv R A D₂ n z.1
    rw [← hu]; simp [chainLieDeriv_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases TauCeti.cyclicHomology.mk_surjective n x with ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) z.1
    simp only [RingHom.id_apply, LinearMap.smul_apply, cyclicHomologyLieDeriv_mk,
      ← TauCeti.cyclicHomology.mk_smul]
    congr 1; apply Subtype.ext
    rw [Submodule.coe_smul_of_tower]
    change cyclicChainLieDeriv R A (r • D) n z.1 = r • cyclicChainLieDeriv R A D n z.1
    rw [← hu]; simp [chainLieDeriv_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases TauCeti.cyclicHomology.mk_surjective n x with ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) z.1
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [cyclicHomologyLieDeriv_mk, ← TauCeti.cyclicHomology.mk_sub]
    congr 1; apply Subtype.ext
    change cyclicChainLieDeriv R A ⁅D₁, D₂⁆ n z.1 =
      cyclicChainLieDeriv R A D₁ n (cyclicChainLieDeriv R A D₂ n z.1) -
        cyclicChainLieDeriv R A D₂ n (cyclicChainLieDeriv R A D₁ n z.1)
    rw [← hu]
    simp only [cyclicChainLieDeriv_mk, ← Submodule.Quotient.mk_sub, chainLieDeriv_lie,
      Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp]

@[simp] theorem coe_cyclicHomologyLieDerivLieHom (n : ℕ) (D : derivationLieAlgebra R A) :
    (cyclicHomologyLieDerivLieHom R A n D : Module.End R (TauCeti.cyclicHomology R A n)) =
      cyclicHomologyLieDeriv R A D n := (rfl)

theorem toCyclic_hochschildHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℕ)
    (x : TauCeti.hochschildHomology R A n) :
    TauCeti.hochschildHomology.toCyclic R A n (hochschildHomologyLieDeriv R A D n x) =
      cyclicHomologyLieDeriv R A D n (TauCeti.hochschildHomology.toCyclic R A n x) := by
  rcases TauCeti.hochschildHomology.mk_surjective n x with ⟨z, rfl⟩
  rw [hochschildHomologyLieDeriv_mk, TauCeti.hochschildHomology.toCyclic_mk,
    TauCeti.hochschildHomology.toCyclic_mk, cyclicHomologyLieDeriv_mk]
  congr 1

theorem connesB_cyclicHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℕ)
    (x : TauCeti.cyclicHomology R A n) :
    TauCeti.cyclicHomology.connesB R A n (cyclicHomologyLieDeriv R A D n x) =
      hochschildHomologyLieDeriv R A D (n + 1) (TauCeti.cyclicHomology.connesB R A n x) := by
  rcases TauCeti.cyclicHomology.mk_surjective n x with ⟨z, rfl⟩
  obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective (cyclicRelSubmodule R A n) z.1
  simp only [cyclicHomologyLieDeriv_mk, TauCeti.cyclicHomology.connesB_mk,
    hochschildHomologyLieDeriv_mk]
  congr 1; apply Subtype.ext
  change cyclicChainConnesB R A n (cyclicChainLieDeriv R A D n z.1) =
    chainLieDeriv R A D (n + 1) (cyclicChainConnesB R A n z.1)
  rw [← hu, cyclicChainLieDeriv_mk, cyclicChainConnesB_mk, cyclicChainConnesB_mk,
    chainLieDeriv_connesChainB]

/-- `ℤ`-indexed Lie derivative `L_D : C_m^{ℤ}(A) →ₗ[R] C_m^{ℤ}(A)`. -/
def chainLieDerivInt (D : derivationLieAlgebra R A) (m : ℤ) :
    Module.End R (hochschildChainsInt R A m) :=
  match m with
  | Int.ofNat n => chainLieDeriv R A D n
  | Int.negSucc _ => 0

@[simp] theorem chainLieDerivInt_ofNat (D : derivationLieAlgebra R A) (n : ℕ) :
    chainLieDerivInt R A D (n : ℤ) = chainLieDeriv R A D n := (rfl)

@[simp] theorem chainLieDerivInt_negSucc (D : derivationLieAlgebra R A) (k : ℕ) :
    chainLieDerivInt R A D (Int.negSucc k) = 0 := (rfl)

theorem chainLieDerivInt_cast (D : derivationLieAlgebra R A) {m n : ℤ} (h : m = n)
    (x : hochschildChainsInt R A m) :
    chainLieDerivInt R A D n (hochschildIntCast R A h x) =
      hochschildIntCast R A h (chainLieDerivInt R A D m x) := by
  subst h; simp [gradedCast_refl]

theorem chainLieDerivInt_zero (m : ℤ) : chainLieDerivInt R A 0 m = 0 := by
  cases m with | ofNat n => exact chainLieDeriv_zero R A n | negSucc => rfl

theorem chainLieDerivInt_add (D₁ D₂ : derivationLieAlgebra R A) (m : ℤ) :
    chainLieDerivInt R A (D₁ + D₂) m =
      chainLieDerivInt R A D₁ m + chainLieDerivInt R A D₂ m := by
  cases m with
  | ofNat n => exact chainLieDeriv_add R A D₁ D₂ n
  | negSucc => simp

theorem chainLieDerivInt_smul (r : R) (D : derivationLieAlgebra R A) (m : ℤ) :
    chainLieDerivInt R A (r • D) m = r • chainLieDerivInt R A D m := by
  cases m with
  | ofNat n => exact chainLieDeriv_smul R A r D n
  | negSucc => simp

theorem chainLieDerivInt_lie (D₁ D₂ : derivationLieAlgebra R A) (m : ℤ) :
    chainLieDerivInt R A ⁅D₁, D₂⁆ m =
      ⁅chainLieDerivInt R A D₁ m, chainLieDerivInt R A D₂ m⁆ := by
  cases m with
  | ofNat n => exact chainLieDeriv_lie R A D₁ D₂ n
  | negSucc => simp

theorem chainLieDerivInt_hochschildBoundaryInt (D : derivationLieAlgebra R A) (m : ℤ)
    (x : hochschildChainsInt R A m) :
    chainLieDerivInt R A D (m - 1) (hochschildBoundaryInt R A m x) =
      hochschildBoundaryInt R A m (chainLieDerivInt R A D m x) := by
  cases m with
  | negSucc =>
    exact (hochschildChainsInt_eq_zero_of_neg R A (by omega) _).trans
      (hochschildChainsInt_eq_zero_of_neg R A (by omega) _).symm
  | ofNat n =>
    cases n with
    | zero =>
      exact (hochschildChainsInt_eq_zero_of_neg R A (by decide : (Int.ofNat 0 : ℤ) - 1 < 0)
        _).trans
        (hochschildChainsInt_eq_zero_of_neg R A (by decide : (Int.ofNat 0 : ℤ) - 1 < 0) _).symm
    | succ k =>
      let x' : hochschildChains R A (k + 1) := x
      change chainLieDerivInt R A D (((k + 1 : ℕ) : ℤ) - 1)
          (hochschildBoundaryInt R A ((k + 1 : ℕ) : ℤ) x') =
        hochschildBoundaryInt R A ((k + 1 : ℕ) : ℤ) (chainLieDeriv R A D (k + 1) x')
      rw [hochschildBoundaryInt_ofNat_succ, hochschildBoundaryInt_ofNat_succ,
        chainLieDerivInt_cast, chainLieDerivInt_ofNat, chainLieDeriv_hochschildBoundary]

theorem chainLieDerivInt_connesChainBInt (D : derivationLieAlgebra R A) (m : ℤ)
    (x : hochschildChainsInt R A m) :
    chainLieDerivInt R A D (m + 1) (connesChainBInt R A m x) =
      connesChainBInt R A m (chainLieDerivInt R A D m x) := by
  cases m with
  | negSucc => simp
  | ofNat n =>
    let x' : hochschildChains R A n := x
    change chainLieDerivInt R A D ((n : ℤ) + 1) (connesChainBInt R A (n : ℤ) x') =
      connesChainBInt R A (n : ℤ) (chainLieDeriv R A D n x')
    rw [connesChainBInt_ofNat, connesChainBInt_ofNat, chainLieDerivInt_cast,
      chainLieDerivInt_ofNat, chainLieDeriv_connesChainB]

/-- Induced Lie derivative on `HH^{\mathbb{Z}}_m(A)`. -/
def hochschildHomologyIntLieDeriv (D : derivationLieAlgebra R A) (m : ℤ) :
    Module.End R (hochschildHomologyInt R A m) :=
  gradedHomology.liftMap (hochschildBoundaryInt R A) (hochschildBoundaryInt R A)
    (chainLieDerivInt R A D m)
    (fun x hx ↦ by rw [← chainLieDerivInt_hochschildBoundaryInt, hx, map_zero])
    fun z hz ↦ by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      refine ⟨chainLieDerivInt R A D (m + 1) y, ?_⟩
      rw [← chainLieDerivInt_hochschildBoundaryInt, ← chainLieDerivInt_cast, hy]

@[simp] theorem hochschildHomologyIntLieDeriv_mk (D : derivationLieAlgebra R A) (m : ℤ)
    (z : hochschildCyclesInt R A m) :
    hochschildHomologyIntLieDeriv R A D m (gradedHomology.mk z) =
      gradedHomology.mk ⟨chainLieDerivInt R A D m z.1,
        (mem_gradedCycles_iff R _).2 (by
          rw [← chainLieDerivInt_hochschildBoundaryInt,
            (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ := by
  rw [hochschildHomologyIntLieDeriv, gradedHomology.liftMap_mk]

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HH^{\mathbb{Z}}_m(A))`. -/
def hochschildHomologyIntLieDerivLieHom (m : ℤ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (hochschildHomologyInt R A m) where
  toFun D := hochschildHomologyIntLieDeriv R A D m
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ m x with ⟨z, rfl⟩
    simp only [LinearMap.add_apply, hochschildHomologyIntLieDeriv_mk, ← gradedHomology.mk_add]
    congr 1; apply Subtype.ext; simp [chainLieDerivInt_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ m x with ⟨z, rfl⟩
    simp only [RingHom.id_apply, LinearMap.smul_apply, hochschildHomologyIntLieDeriv_mk,
      ← gradedHomology.mk_smul]
    congr 1; apply Subtype.ext; simp [chainLieDerivInt_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ m x with ⟨z, rfl⟩
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [hochschildHomologyIntLieDeriv_mk, ← gradedHomology.mk_sub]
    congr 1; apply Subtype.ext
    change chainLieDerivInt R A ⁅D₁, D₂⁆ m z.1 =
      chainLieDerivInt R A D₁ m (chainLieDerivInt R A D₂ m z.1) -
        chainLieDerivInt R A D₂ m (chainLieDerivInt R A D₁ m z.1)
    rw [chainLieDerivInt_lie, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      _root_.mul_apply_eq_comp]

@[simp] theorem coe_hochschildHomologyIntLieDerivLieHom (m : ℤ) (D : derivationLieAlgebra R A) :
    (hochschildHomologyIntLieDerivLieHom R A m D : Module.End R (hochschildHomologyInt R A m)) =
      hochschildHomologyIntLieDeriv R A D m := (rfl)

theorem hochschildHomologyIntEquiv_lieDeriv (D : derivationLieAlgebra R A) (n : ℕ)
    (x : hochschildHomologyInt R A (n : ℤ)) :
    hochschildHomologyIntEquiv R A n (hochschildHomologyIntLieDeriv R A D (n : ℤ) x) =
      hochschildHomologyLieDeriv R A D n (hochschildHomologyIntEquiv R A n x) := by
  rcases gradedHomology.mk_surjective _ (n : ℤ) x with ⟨z, rfl⟩
  rw [hochschildHomologyIntLieDeriv_mk, hochschildHomologyIntEquiv_mk,
    hochschildHomologyIntEquiv_mk, hochschildHomologyLieDeriv_mk]
  congr 1

/-- Chain-level Lie derivative on negative cyclic chains `CC^-_n(A)`. -/
def negativeCyclicChainLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (negativeCyclicChains R A n) where
  toFun x k := chainLieDerivInt R A D (n + 2 * (k : ℤ)) (x k)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem negativeCyclicChainLieDeriv_apply (D : derivationLieAlgebra R A) (n : ℤ)
    (x : negativeCyclicChains R A n) (k : ℕ) :
    negativeCyclicChainLieDeriv R A D n x k =
      chainLieDerivInt R A D (n + 2 * (k : ℤ)) (x k) := (rfl)

theorem negativeCyclicChainLieDeriv_differential (D : derivationLieAlgebra R A) (n : ℤ)
    (x : negativeCyclicChains R A n) :
    negativeCyclicChainLieDeriv R A D (n - 1) (negativeCyclicDifferential R A n x) =
      negativeCyclicDifferential R A n (negativeCyclicChainLieDeriv R A D n x) := by
  ext k; cases k with
  | zero =>
    change chainLieDerivInt R A D (n - 1 + 2 * (0 : ℤ))
        (negativeCyclicDifferential R A n x 0) =
      negativeCyclicDifferential R A n (negativeCyclicChainLieDeriv R A D n x) 0
    rw [negativeCyclicDifferential_apply_zero, negativeCyclicDifferential_apply_zero,
      negativeCyclicChainLieDeriv_apply, chainLieDerivInt_cast,
      chainLieDerivInt_hochschildBoundaryInt]
    rfl
  | succ k =>
    simp only [negativeCyclicChainLieDeriv_apply, negativeCyclicDifferential_apply_succ,
      map_add, chainLieDerivInt_cast, chainLieDerivInt_hochschildBoundaryInt,
      chainLieDerivInt_connesChainBInt]

/-- Induced Lie derivative on negative cyclic homology `HC^-_n(A)`. -/
def negativeCyclicHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (negativeCyclicHomology R A n) :=
  gradedHomology.liftMap (negativeCyclicDifferential R A) (negativeCyclicDifferential R A)
    (negativeCyclicChainLieDeriv R A D n)
    (fun x hx ↦ by rw [← negativeCyclicChainLieDeriv_differential, hx, map_zero])
    fun z hz ↦ by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      refine ⟨negativeCyclicChainLieDeriv R A D (n + 1) y, ?_⟩
      rw [← negativeCyclicChainLieDeriv_differential]
      have hcast : ∀ {a b : ℤ} (h : a = b) (u : negativeCyclicChains R A a),
          negativeCyclicChainLieDeriv R A D b (gradedCast R (negativeCyclicChains R A) h u) =
            gradedCast R (negativeCyclicChains R A) h (negativeCyclicChainLieDeriv R A D a u) :=
        fun h u ↦ by subst h; simp [gradedCast_refl]
      rw [← hcast, hy]

@[simp] theorem negativeCyclicHomologyLieDeriv_mk (D : derivationLieAlgebra R A) (n : ℤ)
    (z : negativeCyclicCycles R A n) :
    negativeCyclicHomologyLieDeriv R A D n (gradedHomology.mk z) =
      gradedHomology.mk ⟨negativeCyclicChainLieDeriv R A D n z.1,
        (mem_gradedCycles_iff R _).2 (by
          rw [← negativeCyclicChainLieDeriv_differential,
            (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ := by
  rw [negativeCyclicHomologyLieDeriv, gradedHomology.liftMap_mk]

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HC^-_n(A))`. -/
def negativeCyclicHomologyLieDerivLieHom (n : ℤ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (negativeCyclicHomology R A n) where
  toFun D := negativeCyclicHomologyLieDeriv R A D n
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [LinearMap.add_apply, negativeCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_add]
    congr 1; apply Subtype.ext; ext k; simp [chainLieDerivInt_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [RingHom.id_apply, LinearMap.smul_apply, negativeCyclicHomologyLieDeriv_mk,
      ← gradedHomology.mk_smul]
    congr 1; apply Subtype.ext; ext k; simp [chainLieDerivInt_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [negativeCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_sub]
    congr 1; apply Subtype.ext; ext k
    change chainLieDerivInt R A ⁅D₁, D₂⁆ (n + 2 * (k : ℤ)) (z.1 k) =
      chainLieDerivInt R A D₁ (n + 2 * (k : ℤ))
          (chainLieDerivInt R A D₂ (n + 2 * (k : ℤ)) (z.1 k)) -
        chainLieDerivInt R A D₂ (n + 2 * (k : ℤ))
          (chainLieDerivInt R A D₁ (n + 2 * (k : ℤ)) (z.1 k))
    rw [chainLieDerivInt_lie, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      _root_.mul_apply_eq_comp]

@[simp] theorem coe_negativeCyclicHomologyLieDerivLieHom (n : ℤ) (D : derivationLieAlgebra R A) :
    (negativeCyclicHomologyLieDerivLieHom R A n D : Module.End R (negativeCyclicHomology R A n)) =
      negativeCyclicHomologyLieDeriv R A D n := (rfl)

/-- Chain-level Lie derivative on periodic cyclic chains `CC^{per}_n(A)`. -/
def periodicCyclicChainLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (periodicCyclicChains R A n) where
  toFun x k := chainLieDerivInt R A D (n + 2 * k) (x k)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

@[simp] theorem periodicCyclicChainLieDeriv_apply (D : derivationLieAlgebra R A) (n : ℤ)
    (x : periodicCyclicChains R A n) (k : ℤ) :
    periodicCyclicChainLieDeriv R A D n x k = chainLieDerivInt R A D (n + 2 * k) (x k) := (rfl)

theorem periodicCyclicChainLieDeriv_differential (D : derivationLieAlgebra R A) (n : ℤ)
    (x : periodicCyclicChains R A n) :
    periodicCyclicChainLieDeriv R A D (n - 1) (periodicCyclicDifferential R A n x) =
      periodicCyclicDifferential R A n (periodicCyclicChainLieDeriv R A D n x) := by
  ext k
  simp only [periodicCyclicChainLieDeriv_apply, periodicCyclicDifferential_apply, map_add,
    chainLieDerivInt_cast, chainLieDerivInt_hochschildBoundaryInt,
    chainLieDerivInt_connesChainBInt]

/-- Induced Lie derivative on periodic cyclic homology `HP_n(A)`. -/
def periodicCyclicHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (periodicCyclicHomology R A n) :=
  gradedHomology.liftMap (periodicCyclicDifferential R A) (periodicCyclicDifferential R A)
    (periodicCyclicChainLieDeriv R A D n)
    (fun x hx ↦ by rw [← periodicCyclicChainLieDeriv_differential, hx, map_zero])
    fun z hz ↦ by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      refine ⟨periodicCyclicChainLieDeriv R A D (n + 1) y, ?_⟩
      rw [← periodicCyclicChainLieDeriv_differential]
      have hcast : ∀ {a b : ℤ} (h : a = b) (u : periodicCyclicChains R A a),
          periodicCyclicChainLieDeriv R A D b (gradedCast R (periodicCyclicChains R A) h u) =
            gradedCast R (periodicCyclicChains R A) h (periodicCyclicChainLieDeriv R A D a u) :=
        fun h u ↦ by subst h; simp [gradedCast_refl]
      rw [← hcast, hy]

@[simp] theorem periodicCyclicHomologyLieDeriv_mk (D : derivationLieAlgebra R A) (n : ℤ)
    (z : periodicCyclicCycles R A n) :
    periodicCyclicHomologyLieDeriv R A D n (gradedHomology.mk z) =
      gradedHomology.mk ⟨periodicCyclicChainLieDeriv R A D n z.1,
        (mem_gradedCycles_iff R _).2 (by
          rw [← periodicCyclicChainLieDeriv_differential,
            (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ := by
  rw [periodicCyclicHomologyLieDeriv, gradedHomology.liftMap_mk]

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HP_n(A))`. -/
def periodicCyclicHomologyLieDerivLieHom (n : ℤ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (periodicCyclicHomology R A n) where
  toFun D := periodicCyclicHomologyLieDeriv R A D n
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [LinearMap.add_apply, periodicCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_add]
    congr 1; apply Subtype.ext; ext k; simp [chainLieDerivInt_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [RingHom.id_apply, LinearMap.smul_apply, periodicCyclicHomologyLieDeriv_mk,
      ← gradedHomology.mk_smul]
    congr 1; apply Subtype.ext; ext k; simp [chainLieDerivInt_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [periodicCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_sub]
    congr 1; apply Subtype.ext; ext k
    change chainLieDerivInt R A ⁅D₁, D₂⁆ (n + 2 * k) (z.1 k) =
      chainLieDerivInt R A D₁ (n + 2 * k) (chainLieDerivInt R A D₂ (n + 2 * k) (z.1 k)) -
        chainLieDerivInt R A D₂ (n + 2 * k) (chainLieDerivInt R A D₁ (n + 2 * k) (z.1 k))
    rw [chainLieDerivInt_lie, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      _root_.mul_apply_eq_comp]

@[simp] theorem coe_periodicCyclicHomologyLieDerivLieHom (n : ℤ) (D : derivationLieAlgebra R A) :
    (periodicCyclicHomologyLieDerivLieHom R A n D : Module.End R (periodicCyclicHomology R A n)) =
      periodicCyclicHomologyLieDeriv R A D n := (rfl)

/-- Chain-level Lie derivative on positive `(b, B)` cyclic chains `CC^+_n(A)`. -/
def positiveCyclicChainLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (positiveCyclicChains R A n) :=
  DirectSum.toModule R ℕ (positiveCyclicChains R A n) fun j ↦
    DirectSum.lof R ℕ (fun k ↦ hochschildChainsInt R A (n - 2 * (k : ℤ))) j ∘ₗ
      chainLieDerivInt R A D (n - 2 * (j : ℤ))

@[simp] theorem positiveCyclicChainLieDeriv_apply (D : derivationLieAlgebra R A) (n : ℤ)
    (y : positiveCyclicChains R A n) (j : ℕ) :
    positiveCyclicChainLieDeriv R A D n y j =
      chainLieDerivInt R A D (n - 2 * (j : ℤ)) (y j) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of k v =>
    rw [← DirectSum.lof_eq_of (R := R), positiveCyclicChainLieDeriv, DirectSum.toModule_lof,
      LinearMap.comp_apply]
    by_cases hjk : k = j
    · subst hjk; simp [DirectSum.lof_eq_of, DirectSum.of_eq_same]
    · simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k j _ (Ne.symm hjk), map_zero]
  | add y₁ y₂ h₁ h₂ => simp only [map_add, DirectSum.add_apply, h₁, h₂]

theorem positiveCyclicChainLieDeriv_differential (D : derivationLieAlgebra R A) (n : ℤ)
    (y : positiveCyclicChains R A n) :
    positiveCyclicChainLieDeriv R A D (n - 1) (positiveCyclicDifferential R A n y) =
      positiveCyclicDifferential R A n (positiveCyclicChainLieDeriv R A D n y) := by
  apply DFinsupp.ext; intro j
  simp only [positiveCyclicChainLieDeriv_apply, positiveCyclicDifferential_apply, map_add,
    chainLieDerivInt_cast, chainLieDerivInt_hochschildBoundaryInt,
    chainLieDerivInt_connesChainBInt]

/-- Induced Lie derivative on bicomplex cyclic homology `HC^{bic}_n(A)`. -/
def bicomplexCyclicHomologyLieDeriv (D : derivationLieAlgebra R A) (n : ℤ) :
    Module.End R (bicomplexCyclicHomology R A n) :=
  gradedHomology.liftMap (positiveCyclicDifferential R A) (positiveCyclicDifferential R A)
    (positiveCyclicChainLieDeriv R A D n)
    (fun x hx ↦ by rw [← positiveCyclicChainLieDeriv_differential, hx, map_zero])
    fun z hz ↦ by
      rcases (mem_gradedBoundaries_iff R _ z).1 hz with ⟨y, hy⟩
      refine ⟨positiveCyclicChainLieDeriv R A D (n + 1) y, ?_⟩
      rw [← positiveCyclicChainLieDeriv_differential]
      have hcast : ∀ {a b : ℤ} (h : a = b) (u : positiveCyclicChains R A a),
          positiveCyclicChainLieDeriv R A D b (gradedCast R (positiveCyclicChains R A) h u) =
            gradedCast R (positiveCyclicChains R A) h (positiveCyclicChainLieDeriv R A D a u) :=
        fun h u ↦ by subst h; simp [gradedCast_refl]
      rw [← hcast, hy]

@[simp] theorem bicomplexCyclicHomologyLieDeriv_mk (D : derivationLieAlgebra R A) (n : ℤ)
    (z : positiveCyclicCycles R A n) :
    bicomplexCyclicHomologyLieDeriv R A D n (gradedHomology.mk z) =
      gradedHomology.mk ⟨positiveCyclicChainLieDeriv R A D n z.1,
        (mem_gradedCycles_iff R _).2 (by
          rw [← positiveCyclicChainLieDeriv_differential,
            (mem_gradedCycles_iff R _).1 z.2, map_zero])⟩ := by
  rw [bicomplexCyclicHomologyLieDeriv, gradedHomology.liftMap_mk]

/-- Lie algebra homomorphism `Der_R(A, A) →ₗ⁅R⁆ End_R(HC^{bic}_n(A))`. -/
def bicomplexCyclicHomologyLieDerivLieHom (n : ℤ) :
    derivationLieAlgebra R A →ₗ⁅R⁆ Module.End R (bicomplexCyclicHomology R A n) where
  toFun D := bicomplexCyclicHomologyLieDeriv R A D n
  map_add' D₁ D₂ := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [LinearMap.add_apply, bicomplexCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_add]
    congr 1; apply Subtype.ext; apply DFinsupp.ext; intro j; simp [chainLieDerivInt_add]
  map_smul' r D := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    simp only [RingHom.id_apply, LinearMap.smul_apply, bicomplexCyclicHomologyLieDeriv_mk,
      ← gradedHomology.mk_smul]
    congr 1; apply Subtype.ext; apply DFinsupp.ext; intro j
    simp [DirectSum.smul_apply, chainLieDerivInt_smul]
  map_lie' {D₁ D₂} := LinearMap.ext fun x ↦ by
    rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
    rw [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, _root_.mul_apply_eq_comp]
    simp only [bicomplexCyclicHomologyLieDeriv_mk, ← gradedHomology.mk_sub]
    congr 1; apply Subtype.ext; apply DFinsupp.ext; intro j
    simp only [Submodule.coe_sub, DirectSum.sub_apply, positiveCyclicChainLieDeriv_apply]
    change chainLieDerivInt R A ⁅D₁, D₂⁆ (n - 2 * (j : ℤ)) (z.1 j) =
      chainLieDerivInt R A D₁ (n - 2 * (j : ℤ))
          (chainLieDerivInt R A D₂ (n - 2 * (j : ℤ)) (z.1 j)) -
        chainLieDerivInt R A D₂ (n - 2 * (j : ℤ))
          (chainLieDerivInt R A D₁ (n - 2 * (j : ℤ)) (z.1 j))
    rw [chainLieDerivInt_lie, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      _root_.mul_apply_eq_comp]

@[simp] theorem coe_bicomplexCyclicHomologyLieDerivLieHom (n : ℤ)
    (D : derivationLieAlgebra R A) :
    (bicomplexCyclicHomologyLieDerivLieHom R A n D : Module.End R (bicomplexCyclicHomology R A n)) =
      bicomplexCyclicHomologyLieDeriv R A D n := (rfl)

theorem negativeCyclicShiftHomology_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : negativeCyclicHomology R A (n + 2)) :
    negativeCyclicShiftHomology R A n (negativeCyclicHomologyLieDeriv R A D (n + 2) x) =
      negativeCyclicHomologyLieDeriv R A D n (negativeCyclicShiftHomology R A n x) := by
  rcases gradedHomology.mk_surjective _ (n + 2) x with ⟨z, rfl⟩
  simp only [negativeCyclicHomologyLieDeriv_mk, negativeCyclicShiftHomology_mk]
  congr 1; apply Subtype.ext; ext k
  rcases k with _ | k
  · simp
  · simp [chainLieDerivInt_cast]

theorem negativeCyclicToHochschildInt_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : negativeCyclicHomology R A n) :
    negativeCyclicToHochschildInt R A n (negativeCyclicHomologyLieDeriv R A D n x) =
      hochschildHomologyIntLieDeriv R A D n (negativeCyclicToHochschildInt R A n x) := by
  rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
  simp only [negativeCyclicHomologyLieDeriv_mk, negativeCyclicToHochschildInt_mk,
    hochschildHomologyIntLieDeriv_mk]
  congr 1; apply Subtype.ext
  simp [negativeCyclicEdgeProj_apply, chainLieDerivInt_cast]

theorem hochschildIntToNegativeCyclic_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : hochschildHomologyInt R A n) :
    hochschildIntToNegativeCyclic R A n (hochschildHomologyIntLieDeriv R A D n x) =
      negativeCyclicHomologyLieDeriv R A D (n + 1) (hochschildIntToNegativeCyclic R A n x) := by
  rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
  simp only [hochschildHomologyIntLieDeriv_mk, hochschildIntToNegativeCyclic_mk,
    negativeCyclicHomologyLieDeriv_mk]
  congr 1; apply Subtype.ext; ext k
  rcases k with _ | k
  · simp [chainLieDerivInt_cast, chainLieDerivInt_connesChainBInt]
  · simp

theorem negativeCyclicToHochschild_lieDeriv (D : derivationLieAlgebra R A) (n : ℕ)
    (x : negativeCyclicHomology R A (n : ℤ)) :
    negativeCyclicToHochschild R A n (negativeCyclicHomologyLieDeriv R A D (n : ℤ) x) =
      hochschildHomologyLieDeriv R A D n (negativeCyclicToHochschild R A n x) := by
  rw [negativeCyclicToHochschild_apply, negativeCyclicToHochschild_apply,
    negativeCyclicToHochschildInt_lieDeriv, hochschildHomologyIntEquiv_lieDeriv]

theorem hochschildToNegativeCyclic_lieDeriv (D : derivationLieAlgebra R A) (n : ℕ)
    (x : TauCeti.hochschildHomology R A n) :
    hochschildToNegativeCyclic R A n (hochschildHomologyLieDeriv R A D n x) =
      negativeCyclicHomologyLieDeriv R A D ((n : ℤ) + 1) (hochschildToNegativeCyclic R A n x) := by
  rw [hochschildToNegativeCyclic_apply, hochschildToNegativeCyclic_apply,
    ← hochschildIntToNegativeCyclic_lieDeriv]
  congr 1
  exact ((hochschildHomologyIntEquiv R A n).eq_symm_apply.2
    ((hochschildHomologyIntEquiv_lieDeriv R A D n _).trans (by simp))).symm

theorem periodicCyclicHomologyPeriodicity_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : periodicCyclicHomology R A (n + 2)) :
    periodicCyclicHomologyPeriodicity R A n (periodicCyclicHomologyLieDeriv R A D (n + 2) x) =
      periodicCyclicHomologyLieDeriv R A D n (periodicCyclicHomologyPeriodicity R A n x) := by
  rcases gradedHomology.mk_surjective _ (n + 2) x with ⟨z, rfl⟩
  simp only [periodicCyclicHomologyLieDeriv_mk, periodicCyclicHomologyPeriodicity_mk]
  congr 1; apply Subtype.ext; ext k
  simp [periodicCyclicChainsPeriodicity_apply, chainLieDerivInt_cast]

theorem negativeToPeriodicHomology_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : negativeCyclicHomology R A (n + 2)) :
    negativeToPeriodicHomology R A n (negativeCyclicHomologyLieDeriv R A D (n + 2) x) =
      periodicCyclicHomologyLieDeriv R A D n (negativeToPeriodicHomology R A n x) := by
  rcases gradedHomology.mk_surjective _ (n + 2) x with ⟨z, rfl⟩
  simp only [negativeCyclicHomologyLieDeriv_mk, negativeToPeriodicHomology_mk,
    periodicCyclicHomologyLieDeriv_mk]
  congr 1; apply Subtype.ext; ext k
  rcases le_or_gt k 0 with hk | hk
  · simp [hk]
  · simp [hk, chainLieDerivInt_cast]

theorem periodicToPositiveHomology_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : periodicCyclicHomology R A n) :
    periodicToPositiveHomology R A n (periodicCyclicHomologyLieDeriv R A D n x) =
      bicomplexCyclicHomologyLieDeriv R A D n (periodicToPositiveHomology R A n x) := by
  rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
  simp only [periodicCyclicHomologyLieDeriv_mk, periodicToPositiveHomology_mk,
    bicomplexCyclicHomologyLieDeriv_mk]
  congr 1; apply Subtype.ext; apply DFinsupp.ext; intro j
  simp [chainLieDerivInt_cast]

theorem hoodJonesConnecting_lieDeriv (D : derivationLieAlgebra R A) (n : ℤ)
    (x : bicomplexCyclicHomology R A n) :
    hoodJonesConnecting R A n (bicomplexCyclicHomologyLieDeriv R A D n x) =
      negativeCyclicHomologyLieDeriv R A D (n + 1) (hoodJonesConnecting R A n x) := by
  rcases gradedHomology.mk_surjective _ n x with ⟨z, rfl⟩
  simp only [bicomplexCyclicHomologyLieDeriv_mk, hoodJonesConnecting_mk,
    negativeCyclicHomologyLieDeriv_mk]
  congr 1; apply Subtype.ext; ext k
  rcases k with _ | k
  · simp [hoodJonesConnectingChain_def, chainLieDerivInt_cast, chainLieDerivInt_connesChainBInt]
  · simp [hoodJonesConnectingChain_def]

end HomologyActions

end Hochschild
